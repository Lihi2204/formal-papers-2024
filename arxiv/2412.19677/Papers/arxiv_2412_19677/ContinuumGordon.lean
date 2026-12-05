module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Deep ReLU networks --
   injectivity capacity upper bounds", arXiv:2412.19677 (v1), https://arxiv.org/abs/2412.19677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19677.Defs

import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Probability.RandomMatrix.GordonLiftedMinimax
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Continuum Gordon Minimax Comparison and Gaussian Concentration

Extends the finite-domain Gordon minimax inequalities (`GordonLiftedMinimax.lean`) to compact metric
domains via finite `ε`-nets and dominated convergence, providing expectation comparison, Markov
lower-tail comparison, `O(1 / √n)` Gaussian Lipschitz concentration, and lifted exponential-moment
comparison with variance gap.

## Source Correspondence

- Continuum Gordon expectation, lower-tail, and `O(1 / √n)` concentration: Mihailo Stojnic,
  *"Deep ReLU networks -- injectivity capacity upper bounds"*, `arXiv:2412.19677v1`, Theorem 1
  (`thm:thm1`, `(eq:ta15)`–`(eq:ta17)`) and Theorem 3 (`thm:3laythm1`,
  `(eq:3layta16)`–`(eq:3layta17)`).
- Continuum lifted Gordon comparison with variance gap: Theorem 2 (`thm:thm2`,
  `(eq:plta16)`–`(eq:plta17)`).
-/

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_19677

/-! ### Part 1: Finite-Net Approximation and Compact-Domain Dominated Convergence -/

private lemma exists_finset_net_of_compact (X : Type*) [PseudoMetricSpace X] [CompactSpace X]
    [Nonempty X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset X, s.Nonempty ∧ ∀ x : X, ∃ y ∈ s, dist x y < δ := by
  obtain ⟨t, _, hfin, hcov⟩ :=
    Metric.finite_approx_of_totallyBounded (isCompact_univ (X := X)).totallyBounded δ hδ
  refine ⟨hfin.toFinset, ?_, fun x ↦ ?_⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨y, hy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x₀))
    exact ⟨y, hfin.mem_toFinset.mpr hy.1⟩
  · obtain ⟨y, hy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    exact ⟨y, hfin.mem_toFinset.mpr hy.1, Metric.mem_ball.mp hy.2⟩

private lemma inf'_sup'_coe_univ_eq {X Y : Type*} (s : Finset X) (hs : s.Nonempty) [Nonempty ↥s]
    (t : Finset Y) (ht : t.Nonempty) [Nonempty ↥t] (Φ : X → Y → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : ↥s ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : ↥t ↦ Φ i.1 j.1) =
    s.inf' hs fun i ↦ t.sup' ht (Φ i) := by
  have hJ (i : ↥s) :
      (Finset.univ.sup' Finset.univ_nonempty fun j : ↥t ↦ Φ i.1 j.1) = t.sup' ht (Φ i.1) := by
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ Finset.le_sup' (Φ i.1) y.2) ?_
    obtain ⟨y₀, hy₀, heq⟩ := Finset.exists_mem_eq_sup' ht (Φ i.1)
    exact heq ▸ Finset.le_sup' (fun y : ↥t ↦ Φ i.1 y.1) (Finset.mem_univ ⟨y₀, hy₀⟩)
  simp_rw [hJ]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun x _ ↦ Finset.inf'_le _ x.2)
  obtain ⟨x₀, hx₀, heq⟩ := Finset.exists_mem_eq_inf' hs (fun i ↦ t.sup' ht (Φ i))
  exact heq ▸ Finset.inf'_le (fun x : ↥s ↦ t.sup' ht (Φ x.1)) (Finset.mem_univ ⟨x₀, hx₀⟩)

private lemma tendsto_net_inf'_sup' {X Y : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [Nonempty X] [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (I : ℕ → Finset X) (hI_ne : ∀ k, (I k).Nonempty)
    (hI_net : ∀ k (x : X), ∃ i ∈ I k, dist x i < 1 / ((k : ℝ) + 1))
    (J : ℕ → Finset Y) (hJ_ne : ∀ k, (J k).Nonempty)
    (hJ_net : ∀ k (y : Y), ∃ j ∈ J k, dist y j < 1 / ((k : ℝ) + 1))
    {Φ : X → Y → ℝ} (hΦ : Continuous (Function.uncurry Φ)) :
    Tendsto (fun k ↦ (I k).inf' (hI_ne k) fun i ↦ (J k).sup' (hJ_ne k) (Φ i))
      atTop (nhds (⨅ x : X, ⨆ y : Y, Φ x y)) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuousOn
  have hΦ_bdd (x : X) (y : Y) : |Φ x y| ≤ B := by
    simpa [Real.norm_eq_abs] using hB (x, y) (Set.mem_univ _)
  have hB_sup (x : X) : BddAbove (Set.range (Φ x)) :=
    ⟨B, by rintro _ ⟨y, rfl⟩; exact (le_abs_self _).trans (hΦ_bdd x y)⟩
  have hB_inf : BddBelow (Set.range fun x : X ↦ ⨆ y : Y, Φ x y) := by
    refine ⟨-B, ?_⟩; rintro _ ⟨x, rfl⟩; obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact (neg_le_of_abs_le (hΦ_bdd x y₀)).trans (le_ciSup (hB_sup x) y₀)
  have huc := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hΦ)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ); refine ⟨K, fun k hk ↦ ?_⟩
  have hstep : 1 / ((k : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
    have h2 : (K : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk
    nlinarith
  set Mk := (I k).inf' (hI_ne k) fun i ↦ (J k).sup' (hJ_ne k) (Φ i)
  set M := ⨅ x : X, ⨆ y : Y, Φ x y
  rw [Real.dist_eq, abs_lt]; constructor
  · obtain ⟨i₀, _, hi₀_eq⟩ :=
      Finset.exists_mem_eq_inf' (hI_ne k) (fun i ↦ (J k).sup' (hJ_ne k) (Φ i))
    have hM_le : M ≤ ⨆ y : Y, Φ i₀ y := ciInf_le hB_inf i₀
    have hsup_le : (⨆ y : Y, Φ i₀ y) ≤ Mk + ε / 2 := by
      refine ciSup_le fun y ↦ ?_; obtain ⟨j, hj, hdj⟩ := hJ_net k y
      have hclose : dist (Φ i₀ y) (Φ i₀ j) < ε / 2 := by
        refine hmod (a := (i₀, y)) (b := (i₀, j)) ?_
        rw [Prod.dist_eq, dist_self]; exact max_lt hδ (hdj.trans hstep)
      have hj_le : Φ i₀ j ≤ Mk := by
        dsimp only [Mk]; rw [hi₀_eq]; exact Finset.le_sup' (Φ i₀) hj
      rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).2]
    linarith
  · have hMk_le : Mk - ε / 2 ≤ M := by
      refine le_ciInf fun x ↦ ?_; obtain ⟨i, hi, hdi⟩ := hI_net k x
      have hi_le : Mk ≤ (J k).sup' (hJ_ne k) (Φ i) :=
        Finset.inf'_le (fun i' ↦ (J k).sup' (hJ_ne k) (Φ i')) hi
      have hJ_le : (J k).sup' (hJ_ne k) (Φ i) ≤ (⨆ y : Y, Φ x y) + ε / 2 := by
        refine Finset.sup'_le _ _ fun j _ ↦ ?_
        have hclose : dist (Φ i j) (Φ x j) < ε / 2 := by
          refine hmod (a := (i, j)) (b := (x, j)) ?_
          rw [Prod.dist_eq]; dsimp only; rw [dist_comm i x, dist_self]
          exact max_lt (hdi.trans hstep) hδ
        have hx_le : Φ x j ≤ ⨆ y : Y, Φ x y := le_ciSup (hB_sup x) j
        rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).2]
      linarith
    linarith

private lemma integrable_exp_mul_abs_gaussianReal (K : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (K * |x|)) (gaussianReal 0 1) :=
  ProbabilityTheory.integrable_exp_mul_abs
    (ProbabilityTheory.integrable_exp_mul_gaussianReal K)
    (ProbabilityTheory.integrable_exp_mul_gaussianReal (-K))

private lemma integrable_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  refine (integrable_linear_pi_gaussianReal (Pi.single a (1 : ℝ))).congr (ae_of_all _ fun x ↦ ?_)
  simp [Pi.single_apply]

private lemma tendsto_integral_net_linear_pi_gaussianReal
    {X Y ι : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty Y] [Fintype ι]
    (I : ℕ → Finset X) (hI_ne : ∀ k, (I k).Nonempty)
    (hI_net : ∀ k (x : X), ∃ i ∈ I k, dist x i < 1 / ((k : ℝ) + 1))
    (J : ℕ → Finset Y) (hJ_ne : ∀ k, (J k).Nonempty)
    (hJ_net : ∀ k (y : Y), ∃ j ∈ J k, dist y j < 1 / ((k : ℝ) + 1))
    (C : X → Y → ι → ℝ) (d : X → Y → ℝ)
    (hC_cont : ∀ a, Continuous (Function.uncurry fun x y ↦ C x y a))
    (hd_cont : Continuous (Function.uncurry d)) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let F : ℕ → (ι → ℝ) → ℝ := fun k g ↦
      (I k).inf' (hI_ne k) fun i ↦ (J k).sup' (hJ_ne k) fun j ↦ (∑ a : ι, C i j a * g a) + d i j
    let M : (ι → ℝ) → ℝ := fun g ↦ ⨅ x : X, ⨆ y : Y, ((∑ a : ι, C x y a * g a) + d x y)
    Integrable M μ ∧
      Tendsto (fun k ↦ ∫ g, F k g ∂μ) atTop (nhds (∫ g, M g ∂μ)) ∧
      (∀ lam : ℝ, Tendsto (fun k ↦ ∫ g, max 0 (lam - F k g) ∂μ) atTop
        (nhds (∫ g, max 0 (lam - M g) ∂μ))) ∧
      (∀ c : ℝ, 0 ≤ c → Tendsto (fun k ↦ ∫ g, Real.exp (-c * F k g) ∂μ) atTop
        (nhds (∫ g, Real.exp (-c * M g) ∂μ))) := by
  intro μ F M
  obtain ⟨M_d, hMd0⟩ := isCompact_univ.exists_bound_of_continuousOn hd_cont.continuousOn
  have hMd (x : X) (y : Y) : |d x y| ≤ max M_d 0 :=
    (by simpa [Real.norm_eq_abs] using hMd0 (x, y) (Set.mem_univ _) : |d x y| ≤ M_d).trans
      (le_max_left _ _)
  have hMC_ex (a : ι) := isCompact_univ.exists_bound_of_continuousOn (hC_cont a).continuousOn
  choose M_C_fn hMC_fn using hMC_ex
  let M_C : ℝ := ∑ a : ι, max (M_C_fn a) 0
  have hMC (x : X) (y : Y) (a : ι) : |C x y a| ≤ M_C :=
    ((by simpa [Real.norm_eq_abs] using hMC_fn a (x, y) (Set.mem_univ _) :
        |C x y a| ≤ M_C_fn a).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun a' _ ↦ le_max_right (M_C_fn a') 0) (Finset.mem_univ a))
  let Dom : (ι → ℝ) → ℝ := fun g ↦ M_C * (∑ a : ι, |g a|) + max M_d 0
  have hDom_int : Integrable Dom μ :=
    ((integrable_finsetSum Finset.univ fun a _ ↦
      integrable_eval_pi_gaussianReal a).const_mul M_C).add (integrable_const _)
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) μ :=
    (Continuous.finset_inf'_apply (hI_ne k) fun i _ ↦
      Continuous.finset_sup'_apply (hJ_ne k) fun j _ ↦ by fun_prop).aestronglyMeasurable
  have hF_bdd (k : ℕ) (g : ι → ℝ) : |F k g| ≤ Dom g := by
    obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf' (hI_ne k)
      (fun i ↦ (J k).sup' (hJ_ne k) fun j ↦ (∑ a : ι, C i j a * g a) + d i j)
    obtain ⟨j₀, _, hj₀_eq⟩ := Finset.exists_mem_eq_sup' (hJ_ne k)
      (fun j ↦ (∑ a : ι, C i₀ j a * g a) + d i₀ j)
    dsimp only [F, Dom]; rw [hi₀_eq, hj₀_eq]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hMd i₀ j₀))
    calc |∑ a : ι, C i₀ j₀ a * g a|
        ≤ ∑ a : ι, M_C * |g a| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun a _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMC i₀ j₀ a) (abs_nonneg _))
      _ = M_C * ∑ a : ι, |g a| := (Finset.mul_sum _ _ _).symm
  have hF_lim (g : ι → ℝ) : Tendsto (fun k ↦ F k g) atTop (nhds (M g)) := by
    refine tendsto_net_inf'_sup' I hI_ne hI_net J hJ_ne hJ_net ?_
    have h1 : (Function.uncurry fun x y ↦ (∑ a : ι, C x y a * g a) + d x y) =
        fun p : X × Y ↦ (∑ a : ι, Function.uncurry (fun x y ↦ C x y a) p * g a) +
          Function.uncurry d p := rfl
    rw [h1]; fun_prop
  have hM_meas : AEStronglyMeasurable M μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hF_meas (ae_of_all _ hF_lim)
  have hM_int : Integrable M μ := hDom_int.mono' hM_meas (ae_of_all _ fun g ↦ by
    rw [Real.norm_eq_abs]; exact le_of_tendsto ((continuous_abs.tendsto (M g)).comp (hF_lim g))
      (Eventually.of_forall fun k ↦ hF_bdd k g))
  refine ⟨hM_int, tendsto_integral_of_dominated_convergence Dom hF_meas hDom_int
      (fun k ↦ ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs]; exact hF_bdd k g)
      (ae_of_all _ hF_lim), fun lam ↦ ?_, fun c hc ↦ ?_⟩
  · refine tendsto_integral_of_dominated_convergence (fun g ↦ |lam| + Dom g)
      (fun k ↦ (continuous_const.max (continuous_const.sub continuous_id)).comp_aestronglyMeasurable
        (hF_meas k))
      ((integrable_const |lam|).add hDom_int) (fun k ↦ ae_of_all _ fun g ↦ ?_)
      (ae_of_all _ fun g ↦ (continuous_const.max
        (continuous_const.sub continuous_id)).tendsto (M g) |>.comp (hF_lim g))
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
    exact max_le (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hF_bdd k g)))
      ((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add le_rfl (hF_bdd k g))))
  · let DomExp : (ι → ℝ) → ℝ := fun g ↦
      Real.exp (c * max M_d 0) * ∏ a : ι, Real.exp (c * M_C * |g a|)
    have hDomExp_int : Integrable DomExp μ :=
      (MeasureTheory.Integrable.fintype_prod (f := fun _ : ι ↦ fun x : ℝ ↦
        Real.exp (c * M_C * |x|)) fun _ ↦ integrable_exp_mul_abs_gaussianReal _).const_mul _
    refine tendsto_integral_of_dominated_convergence DomExp
      (fun k ↦ (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).comp_aestronglyMeasurable (hF_meas k))
      hDomExp_int (fun k ↦ ae_of_all _ fun g ↦ ?_)
      (ae_of_all _ fun g ↦ (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).tendsto (M g) |>.comp (hF_lim g))
    dsimp only [DomExp]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hneg : -c * F k g ≤ c * |F k g| := by
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs (F k g)) hc
    have hsum_eq : c * (M_C * ∑ a : ι, |g a| + max M_d 0) =
        c * max M_d 0 + ∑ a : ι, c * M_C * |g a| := by
      rw [mul_add, ← mul_assoc, Finset.mul_sum, add_comm]
    exact hneg.trans ((mul_le_mul_of_nonneg_left (hF_bdd k g) hc).trans_eq hsum_eq)

private lemma coe_net_inf'_sup'_linear {X Y ι : Type*} [Fintype ι]
    (s : Finset X) (hs : s.Nonempty) [Nonempty ↥s]
    (t : Finset Y) (ht : t.Nonempty) [Nonempty ↥t] (C : X → Y → ι → ℝ)
    (d : X → Y → ℝ) (g : ι → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : ↥s ↦ Finset.univ.sup' Finset.univ_nonempty
      fun j : ↥t ↦ (∑ a : ι, C i.1 j.1 a * g a) + d i.1 j.1) =
    s.inf' hs fun i ↦ t.sup' ht fun j ↦ (∑ a : ι, C i j a * g a) + d i j :=
  inf'_sup'_coe_univ_eq s hs t ht (fun i j ↦ (∑ a : ι, C i j a * g a) + d i j)

/-! ### Part 2: Continuum Gordon Comparison and Lipschitz Concentration -/

public section

/-- Expectation comparison for compact-domain continuum minimax Gaussian processes. -/
theorem integral_iInf_iSup_le_pi_gaussianReal
    {X Y ι₁ ι₂ : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty Y] [Fintype ι₁] [Fintype ι₂]
    (A : X → Y → ι₁ → ℝ) (B : X → Y → ι₂ → ℝ) (d : X → Y → ℝ)
    (hA_cont : ∀ a, Continuous (Function.uncurry fun x y ↦ A x y a))
    (hB_cont : ∀ b, Continuous (Function.uncurry fun x y ↦ B x y b))
    (hd_cont : Continuous (Function.uncurry d))
    (hcross : ∀ x x' : X, ∀ y y' : Y,
      ∑ a : ι₁, (A x y a - A x' y' a) ^ 2 ≤ ∑ b : ι₂, (B x y b - B x' y' b) ^ 2)
    (hrow : ∀ x : X, ∀ y y' : Y,
      ∑ b : ι₂, (B x y b - B x y' b) ^ 2 ≤ ∑ a : ι₁, (A x y a - A x y' a) ^ 2) :
    ∫ h, (⨅ x : X, ⨆ y : Y, ((∑ b : ι₂, B x y b * h b) + d x y))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (⨅ x : X, ⨆ y : Y, ((∑ a : ι₁, A x y a * g a) + d x y))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  classical
  choose I hI_ne hI_net using
    fun k : ℕ ↦ exists_finset_net_of_compact X (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  choose J hJ_ne hJ_net using
    fun k : ℕ ↦ exists_finset_net_of_compact Y (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  have hTA := (tendsto_integral_net_linear_pi_gaussianReal I hI_ne hI_net J hJ_ne hJ_net
    A d hA_cont hd_cont).2.1
  have hTB := (tendsto_integral_net_linear_pi_gaussianReal I hI_ne hI_net J hJ_ne hJ_net
    B d hB_cont hd_cont).2.1
  refine le_of_tendsto_of_tendsto hTB hTA (Eventually.of_forall fun k ↦ ?_)
  have : Nonempty ↥(I k) := (hI_ne k).to_subtype
  have : Nonempty ↥(J k) := (hJ_ne k).to_subtype
  have hcmp := integral_inf'_sup'_le_pi_gaussianReal
    (fun (i : ↥(I k)) (j : ↥(J k)) a ↦ A i.1 j.1 a)
    (fun (i : ↥(I k)) (j : ↥(J k)) b ↦ B i.1 j.1 b)
    (fun (i : ↥(I k)) (j : ↥(J k)) ↦ d i.1 j.1)
    (fun i i' j j' ↦ hcross i.1 i'.1 j.1 j'.1) (fun i j j' ↦ hrow i.1 j.1 j'.1)
  have hrewA := coe_net_inf'_sup'_linear (I k) (hI_ne k) (J k) (hJ_ne k) A d
  have hrewB := coe_net_inf'_sup'_linear (I k) (hI_ne k) (J k) (hJ_ne k) B d
  simpa only [hrewA, hrewB] using hcmp

/-- Lower-tail probability comparison for compact-domain continuum minimax Gaussian processes. -/
theorem measureReal_iInf_iSup_le_sub_le_pi_gaussianReal
    {X Y ι₁ ι₂ : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty Y] [Fintype ι₁] [Fintype ι₂]
    (A : X → Y → ι₁ → ℝ) (B : X → Y → ι₂ → ℝ) (d : X → Y → ℝ) (lam : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hA_cont : ∀ a, Continuous (Function.uncurry fun x y ↦ A x y a))
    (hB_cont : ∀ b, Continuous (Function.uncurry fun x y ↦ B x y b))
    (hd_cont : Continuous (Function.uncurry d))
    (hdiag : ∀ x : X, ∀ y : Y, ∑ a : ι₁, A x y a ^ 2 ≤ ∑ b : ι₂, B x y b ^ 2)
    (hcross : ∀ x x' : X, ∀ y y' : Y,
      ∑ a : ι₁, (A x y a - A x' y' a) ^ 2 ≤ ∑ b : ι₂, (B x y b - B x' y' b) ^ 2)
    (hrow : ∀ x : X, ∀ y y' : Y,
      ∑ b : ι₂, (B x y b - B x y' b) ^ 2 ≤ ∑ a : ι₁, (A x y a - A x y' a) ^ 2) :
    (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | (⨅ x : X, ⨆ y : Y, ((∑ a : ι₁, A x y a * g a) + d x y)) ≤ lam - ε} ≤
      ε⁻¹ * ∫ h, max 0 (lam - (⨅ x : X, ⨆ y : Y, ((∑ b : ι₂, B x y b * h b) + d x y)))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  choose I hI_ne hI_net using
    fun k : ℕ ↦ exists_finset_net_of_compact X (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  choose J hJ_ne hJ_net using
    fun k : ℕ ↦ exists_finset_net_of_compact Y (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨hMA_int, _, hTA, _⟩ := tendsto_integral_net_linear_pi_gaussianReal
    I hI_ne hI_net J hJ_ne hJ_net A d hA_cont hd_cont
  have hTB := (tendsto_integral_net_linear_pi_gaussianReal
    I hI_ne hI_net J hJ_ne hJ_net B d hB_cont hd_cont).2.2.1 lam
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set M_A : (ι₁ → ℝ) → ℝ := fun g ↦ ⨅ x : X, ⨆ y : Y, ((∑ a : ι₁, A x y a * g a) + d x y)
  have hmax_le : ∫ g, max 0 (lam - M_A g) ∂μ₁ ≤
      ∫ h, max 0 (lam - (⨅ x : X, ⨆ y : Y, ((∑ b : ι₂, B x y b * h b) + d x y)))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
    refine le_of_tendsto_of_tendsto (hTA lam) hTB (Eventually.of_forall fun k ↦ ?_)
    have : Nonempty ↥(I k) := (hI_ne k).to_subtype
    have : Nonempty ↥(J k) := (hJ_ne k).to_subtype
    have hcmp := integral_max_zero_sub_inf'_sup'_le_pi_gaussianReal
      (fun (i : ↥(I k)) (j : ↥(J k)) a ↦ A i.1 j.1 a)
      (fun (i : ↥(I k)) (j : ↥(J k)) b ↦ B i.1 j.1 b)
      (fun (i : ↥(I k)) (j : ↥(J k)) ↦ d i.1 j.1) lam
      (fun i j ↦ hdiag i.1 j.1) (fun i i' j j' ↦ hcross i.1 i'.1 j.1 j'.1)
      (fun i j j' ↦ hrow i.1 j.1 j'.1)
    have hrewA := coe_net_inf'_sup'_linear (I k) (hI_ne k) (J k) (hJ_ne k) A d
    have hrewB := coe_net_inf'_sup'_linear (I k) (hI_ne k) (J k) (hJ_ne k) B d
    simpa only [hrewA, hrewB] using hcmp
  have hint_max : Integrable (fun g ↦ max 0 (lam - M_A g)) μ₁ :=
    (integrable_const (0 : ℝ)).sup ((integrable_const lam).sub hMA_int)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ le_max_left 0 _)
    hint_max ε
  have hsub : {g | M_A g ≤ lam - ε} ⊆ {g | ε ≤ max 0 (lam - M_A g)} := fun g hg ↦ by
    simp only [Set.mem_ofPred_eq, le_max_iff] at hg ⊢; exact Or.inr (by linarith)
  rw [le_inv_mul_iff₀ hε]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hε.le).trans (hmarkov.trans hmax_le)

/-- **Continuum Lifted Gordon Minimax Comparison Theorem with Variance Gap**:
`𝔼[exp (-c inf_x sup_y (X_{x,y} + d_{x,y}))] ≤`
`exp(-c² v / 2) 𝔼[exp (-c inf_x sup_y (Y_{x,y} + d_{x,y}))]`
on compact metric domains `X, Y`. -/
theorem integral_exp_neg_iInf_iSup_le_mul_exp_pi_gaussianReal
    {X Y ι₁ ι₂ : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty Y] [Fintype ι₁] [Fintype ι₂]
    (A : X → Y → ι₁ → ℝ) (B : X → Y → ι₂ → ℝ) (d : X → Y → ℝ) (v c : ℝ) (hc : 0 ≤ c)
    (hA_cont : ∀ a, Continuous (Function.uncurry fun x y ↦ A x y a))
    (hB_cont : ∀ b, Continuous (Function.uncurry fun x y ↦ B x y b))
    (hd_cont : Continuous (Function.uncurry d))
    (hcov : ∀ x x' : X, ∀ y y' : Y,
      (∑ b : ι₂, B x y b * B x' y' b) - (∑ a : ι₁, A x y a * A x' y' a) ≤ v)
    (hdiag : ∀ x : X, ∀ y : Y,
      v ≤ (∑ b : ι₂, B x y b ^ 2) - (∑ a : ι₁, A x y a ^ 2))
    (hrow : ∀ x : X, ∀ y y' : Y,
      ∑ b : ι₂, (B x y b - B x y' b) ^ 2 ≤ ∑ a : ι₁, (A x y a - A x y' a) ^ 2) :
    ∫ g, Real.exp (-c * (⨅ x : X, ⨆ y : Y, ((∑ a : ι₁, A x y a * g a) + d x y)))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      Real.exp (-c ^ 2 * v / 2) *
        ∫ h, Real.exp (-c * (⨅ x : X, ⨆ y : Y, ((∑ b : ι₂, B x y b * h b) + d x y)))
          ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  choose I hI_ne hI_net using
    fun k : ℕ ↦ exists_finset_net_of_compact X (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  choose J hJ_ne hJ_net using
    fun k : ℕ ↦ exists_finset_net_of_compact Y (δ := 1 / ((k : ℝ) + 1)) (by positivity)
  have hTA := (tendsto_integral_net_linear_pi_gaussianReal I hI_ne hI_net J hJ_ne hJ_net
    A d hA_cont hd_cont).2.2.2 c hc
  have hTB := (tendsto_integral_net_linear_pi_gaussianReal I hI_ne hI_net J hJ_ne hJ_net
    B d hB_cont hd_cont).2.2.2 c hc
  refine le_of_tendsto_of_tendsto hTA (hTB.const_mul _) (Eventually.of_forall fun k ↦ ?_)
  have : Nonempty ↥(I k) := (hI_ne k).to_subtype
  have : Nonempty ↥(J k) := (hJ_ne k).to_subtype
  have hcmp := integral_exp_neg_inf'_sup'_le_mul_exp_pi_gaussianReal
    (fun (i : ↥(I k)) (j : ↥(J k)) a ↦ A i.1 j.1 a)
    (fun (i : ↥(I k)) (j : ↥(J k)) b ↦ B i.1 j.1 b)
    (fun (i : ↥(I k)) (j : ↥(J k)) ↦ d i.1 j.1) v c hc
    (fun i i' j j' ↦ hcov i.1 i'.1 j.1 j'.1)
    (fun i j ↦ hdiag i.1 j.1) (fun i j j' ↦ hrow i.1 j.1 j'.1)
  have hrewA := coe_net_inf'_sup'_linear (I k) (hI_ne k) (J k) (hJ_ne k) A d
  have hrewB := coe_net_inf'_sup'_linear (I k) (hI_ne k) (J k) (hJ_ne k) B d
  simpa only [hrewA, hrewB] using hcmp

/-- Lipschitz bound on `u ↦ s * inf_x sup_y (⟨B x y, u⟩ + d x y)` when `∑_b B x y b ^ 2 ≤ V`. -/
theorem lipschitzWith_iInf_iSup_linear
    {X Y ι : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y] [Fintype ι]
    (B : X → Y → ι → ℝ) (d : X → Y → ℝ) (hd_cont : Continuous (Function.uncurry d))
    {s V : ℝ} (hs : 0 ≤ s) (hV : 0 ≤ V) (hbnd : ∀ x y, ∑ b : ι, B x y b ^ 2 ≤ V) :
    LipschitzWith (⟨s * √V, mul_nonneg hs (Real.sqrt_nonneg V)⟩ : ℝ≥0)
      (fun u : EuclideanSpace ℝ ι ↦
        s * (⨅ x : X, ⨆ y : Y, ((∑ b : ι, B x y b * u.ofLp b) + d x y))) := by
  obtain ⟨M_d, hMd0⟩ := isCompact_univ.exists_bound_of_continuousOn hd_cont.continuousOn
  have hMd (x : X) (y : Y) : |d x y| ≤ max M_d 0 :=
    (by simpa [Real.norm_eq_abs] using hMd0 (x, y) (Set.mem_univ _) : |d x y| ≤ M_d).trans
      (le_max_left _ _)
  have hB_abs (x : X) (y : Y) (b : ι) : |B x y b| ≤ √V :=
    (Real.sqrt_sq_eq_abs (B x y b)) ▸ Real.sqrt_le_sqrt
      ((Finset.single_le_sum (fun b' _ ↦ sq_nonneg (B x y b')) (Finset.mem_univ b)).trans
        (hbnd x y))
  let M : (ι → ℝ) → ℝ := fun h ↦ ⨅ x : X, ⨆ y : Y, ((∑ b : ι, B x y b * h b) + d x y)
  have hrow_bnd (h : ι → ℝ) (x : X) (y : Y) :
      |(∑ b : ι, B x y b * h b) + d x y| ≤ √V * (∑ b : ι, |h b|) + max M_d 0 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (hMd x y))
    calc |∑ b : ι, B x y b * h b|
        ≤ ∑ b : ι, √V * |h b| := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun b _ ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hB_abs x y b) (abs_nonneg _))
      _ = √V * ∑ b : ι, |h b| := (Finset.mul_sum _ _ _).symm
  have hsup_bdd (h : ι → ℝ) (x : X) :
      BddAbove (Set.range fun y : Y ↦ (∑ b : ι, B x y b * h b) + d x y) :=
    ⟨√V * (∑ b : ι, |h b|) + max M_d 0, by
      rintro _ ⟨y, rfl⟩; exact (le_abs_self _).trans (hrow_bnd h x y)⟩
  have hinf_bdd (h : ι → ℝ) :
      BddBelow (Set.range fun x : X ↦ ⨆ y : Y, ((∑ b : ι, B x y b * h b) + d x y)) := by
    refine ⟨-(√V * (∑ b : ι, |h b|) + max M_d 0), ?_⟩
    rintro _ ⟨x, rfl⟩; obtain ⟨y₀⟩ := ‹Nonempty Y›
    exact (neg_le_of_abs_le (hrow_bnd h x y₀)).trans (le_ciSup (hsup_bdd h x) y₀)
  have hstep (u₁ u₂ : EuclideanSpace ℝ ι) : M u₁.ofLp - M u₂.ofLp ≤ √V * dist u₁ u₂ := by
    set D : ℝ := √V * dist u₁ u₂
    have hpt (x : X) (y : Y) :
        ((∑ b : ι, B x y b * u₁.ofLp b) + d x y) ≤
          ((∑ b : ι, B x y b * u₂.ofLp b) + d x y) + D := by
      have hdiff : ((∑ b : ι, B x y b * u₁.ofLp b) + d x y) -
          ((∑ b : ι, B x y b * u₂.ofLp b) + d x y) =
          ∑ b : ι, B x y b * (u₁.ofLp b - u₂.ofLp b) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      have hdist_sq : ∑ b : ι, (u₁.ofLp b - u₂.ofLp b) ^ 2 = dist u₁ u₂ ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact Finset.sum_congr rfl fun b _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      have hsq : (∑ b : ι, B x y b * (u₁.ofLp b - u₂.ofLp b)) ^ 2 ≤ D ^ 2 := by
        dsimp only [D]; rw [mul_pow, Real.sq_sqrt hV, ← hdist_sq]
        exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B x y)
          (fun b ↦ u₁.ofLp b - u₂.ofLp b)).trans (mul_le_mul_of_nonneg_right (hbnd x y)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      have hD0 : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg V) dist_nonneg
      have habs : |∑ b : ι, B x y b * (u₁.ofLp b - u₂.ofLp b)| ≤ D := by
        nlinarith [sq_abs (∑ b : ι, B x y b * (u₁.ofLp b - u₂.ofLp b)),
          abs_nonneg (∑ b : ι, B x y b * (u₁.ofLp b - u₂.ofLp b))]
      linarith [le_abs_self (∑ b : ι, B x y b * (u₁.ofLp b - u₂.ofLp b))]
    have hle : M u₁.ofLp - D ≤ M u₂.ofLp := le_ciInf fun x ↦ by
      have h1 : M u₁.ofLp ≤ ⨆ y : Y, ((∑ b : ι, B x y b * u₁.ofLp b) + d x y) :=
        ciInf_le (hinf_bdd u₁.ofLp) x
      have h2 : (⨆ y : Y, ((∑ b : ι, B x y b * u₁.ofLp b) + d x y)) ≤
          (⨆ y : Y, ((∑ b : ι, B x y b * u₂.ofLp b) + d x y)) + D :=
        ciSup_le fun y ↦ by linarith [hpt x y, le_ciSup (hsup_bdd u₂.ofLp x) y]
      linarith
    linarith
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  change dist (s * M u₁.ofLp) (s * M u₂.ofLp) ≤ (s * √V) * dist u₁ u₂
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hs, mul_assoc]
  have h1 := hstep u₁ u₂; have h2 := hstep u₂ u₁; rw [dist_comm] at h2
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, h1⟩) hs

/-- Exponential tail bound on `𝔼[max 0 (lam - f)]` for `K`-Lipschitz Gaussian functions. -/
theorem integral_max_zero_sub_le_of_lipschitzWith {ι : Type*} [Fintype ι] {K : ℝ≥0}
    {f : (ι → ℝ) → ℝ} (hf : LipschitzWith K (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp))
    (hK : 0 < (K : ℝ)) {lam c : ℝ} (hc : 0 < c)
    (hmean : lam + c ≤ ∫ y, f y ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1) :
    ∫ x, max 0 (lam - f x) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) ≤
      ((K : ℝ) ^ 2 / c) * Real.exp (-c ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set m : ℝ := ∫ y, f y ∂μ
  have hsub := (hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith hf).neg
  set t : ℝ := c / (K : ℝ) ^ 2
  have ht : 0 < t := div_pos hc (sq_pos_of_pos hK)
  have hf_cont : Continuous f := by
    have heq : f = (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp) ∘ WithLp.toLp 2 := rfl
    rw [heq]; exact hf.continuous.comp (PiLp.continuous_toLp 2 _)
  have hpt (x : ι → ℝ) :
      max 0 (lam - f x) ≤ (t⁻¹ * Real.exp (-t * c)) * Real.exp (t * (-(f x - m))) := by
    refine max_le (by positivity) ?_
    have hu : t * ((m - f x) - c) ≤ Real.exp (t * ((m - f x) - c)) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hdiv := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr ht.le)
    rw [inv_mul_cancel_left₀ ht.ne'] at hdiv
    have hexp : Real.exp (t * ((m - f x) - c)) =
        Real.exp (-t * c) * Real.exp (t * (-(f x - m))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp] at hdiv; linarith
  have hint_rhs : Integrable
      (fun x ↦ (t⁻¹ * Real.exp (-t * c)) * Real.exp (t * (-(f x - m)))) μ :=
    (hsub.integrable_exp_mul t).const_mul _
  have hint_lhs : Integrable (fun x ↦ max 0 (lam - f x)) μ :=
    hint_rhs.mono'
      ((continuous_const.max (continuous_const.sub hf_cont)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]; exact hpt x)
  have hmgf := hsub.mgf_le t; rw [mgf] at hmgf
  calc ∫ x, max 0 (lam - f x) ∂μ
      ≤ ∫ x, (t⁻¹ * Real.exp (-t * c)) * Real.exp (t * (-(f x - m))) ∂μ :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (t⁻¹ * Real.exp (-t * c)) * ∫ x, Real.exp (t * (-(f x - m))) ∂μ :=
        integral_const_mul _ _
    _ ≤ (t⁻¹ * Real.exp (-t * c)) * Real.exp (↑(K ^ 2) * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hmgf (by positivity)
    _ = ((K : ℝ) ^ 2 / c) * Real.exp (-c ^ 2 / (2 * (K : ℝ) ^ 2)) := by
        rw [inv_div, mul_assoc, ← Real.exp_add, NNReal.coe_pow]
        congr 2; dsimp only [t]; field_simp [(sq_pos_of_pos hK).ne']; ring

/-- Measurability transferred from flat finite-dimensional coordinates via a `MeasurableEquiv`. -/
theorem measurable_of_flat_equiv {ι α : Type*} [Finite ι] [MeasurableSpace α]
    (e : (ι → ℝ) ≃ᵐ α) {f : α → ℝ} (hf : Continuous (f ∘ ⇑e)) : Measurable f := by
  have heq : f = (f ∘ ⇑e) ∘ ⇑e.symm := by ext x; simp
  rw [heq]; exact hf.measurable.comp e.symm.measurable

/-- Continuity of `g ↦ s * inf_x sup_y (⟨C x y, g⟩ + d x y)` on flat coordinates. -/
theorem continuous_scaled_iInf_iSup_flat
    {X Y ι : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y] [Fintype ι]
    (C : X → Y → ι → ℝ) (d : X → Y → ℝ) (hd_cont : Continuous (Function.uncurry d))
    {s V : ℝ} (hs : 0 ≤ s) (hV : 0 ≤ V) (hbnd : ∀ x y, ∑ a : ι, C x y a ^ 2 ≤ V) :
    Continuous (fun g : ι → ℝ ↦
      s * (⨅ x : X, ⨆ y : Y, ((∑ a : ι, C x y a * g a) + d x y))) :=
  (lipschitzWith_iInf_iSup_linear C d hd_cont hs hV hbnd).continuous.comp
    (PiLp.continuous_toLp 2 _)

/-- Scaled continuum Gordon expectation comparison via measure-preserving flat coordinates. -/
theorem integral_scaled_le_of_gordon
    {X Y ι₁ ι₂ GP GD : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty Y] [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace GP] [MeasurableSpace GD] {μP : Measure GP} {μD : Measure GD}
    (eP : (ι₁ → ℝ) ≃ᵐ GP) (eD : (ι₂ → ℝ) ≃ᵐ GD)
    (hmpP : MeasurePreserving (⇑eP) (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) μP)
    (hmpD : MeasurePreserving (⇑eD) (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) μD)
    (A : X → Y → ι₁ → ℝ) (B : X → Y → ι₂ → ℝ) (d : X → Y → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (fP : GP → ℝ) (fD : GD → ℝ)
    (hfP : ∀ g, fP (eP g) = s * (⨅ x : X, ⨆ y : Y, ((∑ a : ι₁, A x y a * g a) + d x y)))
    (hfD : ∀ h, fD (eD h) = s * (⨅ x : X, ⨆ y : Y, ((∑ b : ι₂, B x y b * h b) + d x y)))
    (hA_cont : ∀ a, Continuous (Function.uncurry fun x y ↦ A x y a))
    (hB_cont : ∀ b, Continuous (Function.uncurry fun x y ↦ B x y b))
    (hd_cont : Continuous (Function.uncurry d))
    (hcross : ∀ x x' : X, ∀ y y' : Y,
      ∑ a : ι₁, (A x y a - A x' y' a) ^ 2 ≤ ∑ b : ι₂, (B x y b - B x' y' b) ^ 2)
    (hrow : ∀ x : X, ∀ y y' : Y,
      ∑ b : ι₂, (B x y b - B x y' b) ^ 2 ≤ ∑ a : ι₁, (A x y a - A x y' a) ^ 2) :
    ∫ G, fD G ∂μD ≤ ∫ P, fP P ∂μP := by
  rw [← hmpD.integral_comp' fD, ← hmpP.integral_comp' fP]
  simp_rw [hfD, hfP, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_iInf_iSup_le_pi_gaussianReal A B d hA_cont hB_cont hd_cont hcross hrow) hs

/-- Scaled continuum Gordon lower-tail comparison via measure-preserving flat coordinates. -/
theorem measureReal_scaled_le_sub_le_of_gordon
    {X Y ι₁ ι₂ GP GD : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty Y] [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace GP] [MeasurableSpace GD] {μP : Measure GP} {μD : Measure GD}
    (eP : (ι₁ → ℝ) ≃ᵐ GP) (eD : (ι₂ → ℝ) ≃ᵐ GD)
    (hmpP : MeasurePreserving (⇑eP) (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) μP)
    (hmpD : MeasurePreserving (⇑eD) (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) μD)
    (A : X → Y → ι₁ → ℝ) (B : X → Y → ι₂ → ℝ) (d : X → Y → ℝ) {s : ℝ} (hs : 0 < s)
    (fP : GP → ℝ) (fD : GD → ℝ)
    (hfP : ∀ g, fP (eP g) = s * (⨅ x : X, ⨆ y : Y, ((∑ a : ι₁, A x y a * g a) + d x y)))
    (hfD : ∀ h, fD (eD h) = s * (⨅ x : X, ⨆ y : Y, ((∑ b : ι₂, B x y b * h b) + d x y)))
    (hfP_meas : Measurable fP) (lam : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hA_cont : ∀ a, Continuous (Function.uncurry fun x y ↦ A x y a))
    (hB_cont : ∀ b, Continuous (Function.uncurry fun x y ↦ B x y b))
    (hd_cont : Continuous (Function.uncurry d))
    (hdiag : ∀ x : X, ∀ y : Y, ∑ a : ι₁, A x y a ^ 2 ≤ ∑ b : ι₂, B x y b ^ 2)
    (hcross : ∀ x x' : X, ∀ y y' : Y,
      ∑ a : ι₁, (A x y a - A x' y' a) ^ 2 ≤ ∑ b : ι₂, (B x y b - B x' y' b) ^ 2)
    (hrow : ∀ x : X, ∀ y y' : Y,
      ∑ b : ι₂, (B x y b - B x y' b) ^ 2 ≤ ∑ a : ι₁, (A x y a - A x y' a) ^ 2) :
    μP.real {P | fP P ≤ lam - ε} ≤ ε⁻¹ * ∫ G, max 0 (lam - fD G) ∂μD := by
  have hmeasS : NullMeasurableSet {P | fP P ≤ lam - ε} μP :=
    (measurableSet_le hfP_meas measurable_const).nullMeasurableSet
  have hP_pre : μP.real {P | fP P ≤ lam - ε} =
      (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | (⨅ x : X, ⨆ y : Y, ((∑ a : ι₁, A x y a * g a) + d x y)) ≤
          s⁻¹ * lam - s⁻¹ * ε} := by
    rw [← hmpP.measureReal_preimage hmeasS]
    congr 1; ext g
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hfP]
    rw [show s⁻¹ * lam - s⁻¹ * ε = (lam - ε) / s by ring, le_div_iff₀' hs]
  have hD_rhs : (s⁻¹ * ε)⁻¹ * ∫ h, max 0 (s⁻¹ * lam -
        (⨅ x : X, ⨆ y : Y, ((∑ b : ι₂, B x y b * h b) + d x y)))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) =
      ε⁻¹ * ∫ G, max 0 (lam - fD G) ∂μD := by
    rw [← hmpD.integral_comp' (fun G ↦ max 0 (lam - fD G))]
    rw [show (s⁻¹ * ε)⁻¹ = ε⁻¹ * s by field_simp [hs.ne'], mul_assoc, ← integral_const_mul]
    congr 2; ext h
    rw [hfD, mul_max_of_nonneg _ _ hs.le, mul_zero]; congr 2; field_simp [hs.ne']
  rw [hP_pre, ← hD_rhs]
  exact measureReal_iInf_iSup_le_sub_le_pi_gaussianReal A B d (s⁻¹ * lam)
    (mul_pos (inv_pos.mpr hs) hε) hA_cont hB_cont hd_cont hdiag hcross hrow

/-- Scaled continuum lifted Gordon MGF comparison via measure-preserving flat coordinates. -/
theorem integral_exp_neg_scaled_le_mul_exp_of_gordon
    {X Y ι₁ ι₂ GP GD : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [CompactSpace Y] [Nonempty Y] [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace GP] [MeasurableSpace GD] {μP : Measure GP} {μD : Measure GD}
    (eP : (ι₁ → ℝ) ≃ᵐ GP) (eD : (ι₂ → ℝ) ≃ᵐ GD)
    (hmpP : MeasurePreserving (⇑eP) (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) μP)
    (hmpD : MeasurePreserving (⇑eD) (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) μD)
    (A : X → Y → ι₁ → ℝ) (B : X → Y → ι₂ → ℝ) (d : X → Y → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (v c : ℝ) (hc : 0 ≤ c) (fP : GP → ℝ) (fD : GD → ℝ)
    (hfP : ∀ g, fP (eP g) = s * (⨅ x : X, ⨆ y : Y, ((∑ a : ι₁, A x y a * g a) + d x y)))
    (hfD : ∀ h, fD (eD h) = s * (⨅ x : X, ⨆ y : Y, ((∑ b : ι₂, B x y b * h b) + d x y)))
    (hA_cont : ∀ a, Continuous (Function.uncurry fun x y ↦ A x y a))
    (hB_cont : ∀ b, Continuous (Function.uncurry fun x y ↦ B x y b))
    (hd_cont : Continuous (Function.uncurry d))
    (hcov : ∀ x x' : X, ∀ y y' : Y,
      (∑ b : ι₂, B x y b * B x' y' b) - (∑ a : ι₁, A x y a * A x' y' a) ≤ v)
    (hdiag : ∀ x : X, ∀ y : Y,
      v ≤ (∑ b : ι₂, B x y b ^ 2) - (∑ a : ι₁, A x y a ^ 2))
    (hrow : ∀ x : X, ∀ y y' : Y,
      ∑ b : ι₂, (B x y b - B x y' b) ^ 2 ≤ ∑ a : ι₁, (A x y a - A x y' a) ^ 2) :
    ∫ P, Real.exp (-c * fP P) ∂μP ≤
      Real.exp (-(c * s) ^ 2 * v / 2) * ∫ G, Real.exp (-c * fD G) ∂μD := by
  rw [← hmpP.integral_comp' (fun P ↦ Real.exp (-c * fP P)),
    ← hmpD.integral_comp' (fun G ↦ Real.exp (-c * fD G))]
  have hrewP : (fun g : ι₁ → ℝ ↦ Real.exp (-c * fP (eP g))) =
      fun g ↦ Real.exp (-(c * s) * (⨅ x : X, ⨆ y : Y, ((∑ a : ι₁, A x y a * g a) + d x y))) := by
    ext g; rw [hfP]; ring_nf
  have hrewD : (fun h : ι₂ → ℝ ↦ Real.exp (-c * fD (eD h))) =
      fun h ↦ Real.exp (-(c * s) * (⨅ x : X, ⨆ y : Y, ((∑ b : ι₂, B x y b * h b) + d x y))) := by
    ext h; rw [hfD]; ring_nf
  rw [hrewP, hrewD]
  exact integral_exp_neg_iInf_iSup_le_mul_exp_pi_gaussianReal A B d v (c * s)
    (mul_nonneg hc hs) hA_cont hB_cont hd_cont hcov hdiag hrow

/-- Sub-Gaussian two-sided concentration around the expectation via flat coordinates. -/
theorem measureReal_abs_sub_integral_ge_le_of_flat
    {ι GD : Type*} [Fintype ι] [MeasurableSpace GD] {μD : Measure GD}
    (eD : (ι → ℝ) ≃ᵐ GD)
    (hmpD : MeasurePreserving (⇑eD) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) μD)
    {n : ℕ} (hn : 0 < n) {V : ℝ} (hV : 0 < V) (fD : GD → ℝ) (hfD_meas : Measurable fD)
    (hfD_lip : LipschitzWith (⟨√V / √(n : ℝ), by positivity⟩ : ℝ≥0)
      (fun u : EuclideanSpace ℝ ι ↦ fD (eD u.ofLp)))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μD.real {G | ε ≤ |fD G - ∫ G', fD G' ∂μD|} ≤
      2 * Real.exp (-((n : ℝ) * ε ^ 2 / (2 * V))) := by
  have hmean : ∫ h, fD (eD h) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) = ∫ G', fD G' ∂μD :=
    hmpD.integral_comp' fD
  have hmeasS : NullMeasurableSet {G | ε ≤ |fD G - ∫ G', fD G' ∂μD|} μD :=
    (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hfD_meas.sub measurable_const))).nullMeasurableSet
  have hpre : μD.real {G | ε ≤ |fD G - ∫ G', fD G' ∂μD|} =
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {h | ε ≤ |fD (eD h) - ∫ h', fD (eD h') ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1|} := by
    rw [← hmpD.measureReal_preimage hmeasS]; congr 1; ext h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmean]
  have hconc := measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith
    (f := fun h ↦ fD (eD h)) hfD_lip hε
  change _ ≤ 2 * Real.exp (-ε ^ 2 / (2 * (√V / √(n : ℝ)) ^ 2)) at hconc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hexp_eq : -ε ^ 2 / (2 * (√V / √(n : ℝ)) ^ 2) = -((n : ℝ) * ε ^ 2 / (2 * V)) := by
    rw [div_pow, Real.sq_sqrt hV.le, Real.sq_sqrt hn0.le]; field_simp [hn0.ne', hV.ne']
  rw [hpre]; exact hconc.trans_eq (by rw [hexp_eq])

end

end Papers.arxiv_2412_19677
