module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Hauke, Agamemnon Zafeiropoulos, "On
   inhomogeneous Poissonian pair correlations", arXiv:2404.16542v1,
   https://arxiv.org/abs/2404.16542v1, DOI: https://doi.org/10.1017/s0305004125000301. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Equidistribution.InhomPairCorrelation.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Counterexamples to Section 2 and Section 3 Claims in arXiv:2404.16542

Formalizes five counterexamples on canonical measure-theoretic and sequence carriers refuting
intermediate claims in Sections 2 and 3 of Hauke and Zafeiropoulos (`arXiv:2404.16542`):

1. **Finite-$N$ variance formula (Section 2.1)**: For uniform i.i.d. variables on $[0, 1]$ at
   $\gamma = 0$, $s = 1/4$, $N = 2$, $\mathrm{Var}(R_2(0; 1/4, 2)) = 3/16 \neq 3/32$.
2. **Conditional expectation factorization (Section 2.1)**: For $g = 2\cdot\mathbf{1}_{[0,1/2]}
   \in L^2([0, 1])$, $\gamma = 0$, $s/N = 1/12$, $\mathbb{E}[f(X_1)^2] = 124/1296 \neq 121/1296 =
   (\mathbb{E}[f(X_1)])^2$.
3. **Asymptotic $O(1/N)$ variance bound (Section 2.1)**: For $g(x) = \frac{11}{20} x^{-9/20}
   \mathbf{1}_{(0, 1]}(x) \in L^2([0, 1])$ and $s = 1/4$, $N \cdot V(N) \gg N^{7/20} \to \infty$.
4. **Density nonnegativity for $0 < \gamma < 1/2$ (Section 2.2)**: At $\gamma = 1/3$ and
   $\delta = 3/10 < \min(\gamma, 1 - 2\gamma)$, $(1 - 2\sqrt{\delta})/(\gamma - \delta) < 0$.
5. **Pair correlation count for $0 < \gamma < 1/2$ (Section 3)**: At $\gamma = 1/3$, $y_1 = 0$
   and $z_1 = 2/3$ satisfy $\|y_1 - z_1 - \gamma\| = 0$, giving $R_2(x, 1/3, s, M) > 0$.

## Main declarations

- Section 2.1 uniform variance: `μ₀`, `μ₀_def`, `instIsProbabilityMeasureμ₀`, `ℙ₀`, `ℙ₀_def`,
  `instIsProbabilityMeasureℙ₀`, `X₀`, `X₀_def`, `iIndepFun_X₀`, `prob_X₀_lt`, `uniform_mean_eq`,
  `uniform_pair_prob_eq`, `uniform_variance_eq`, `uniform_claimed_variance_eq`,
  `section2_variance_counterexample`.
- Section 2.1 factorization: `stepDensity`, `stepDensity_def`, `stepDensity_nonneg`,
  `memLp_stepDensity`, `integral_stepDensity`, `μ₁`, `μ₁_def`, `instIsProbabilityMeasureμ₁`,
  `ℙ₁`, `ℙ₁_def`, `instIsProbabilityMeasureℙ₁`, `X₁`, `X₁_def`, `iIndepFun_X₁`,
  `stepDensity_condExp_sq_integral`, `stepDensity_condExp_integral_sq`,
  `section2_factorization_counterexample`.
- Section 2.1 asymptotic $O(1/N)$ variance: `powerDensity`, `powerDensity_def`,
  `powerDensity_nonneg`, `integral_powerDensity`, `memLp_powerDensity`, `μ₂`, `μ₂_def`,
  `instIsProbabilityMeasureμ₂`, `ℙ₂`, `ℙ₂_def`, `instIsProbabilityMeasureℙ₂`, `X₂`, `X₂_def`,
  `iIndepFun_X₂`, `V`, `V_def`, `section2_asymptotic_variance_counterexample`.
- Section 2.2 density nonnegativity: `section2_delta_counterexample`,
  `section2_delta_density_neg_on_Ico`.
- Section 3 pair-correlation count: `section3_positive_pair_count_at_one_third`,
  `section3_positive_pair_count_witness`.

## Source correspondence

- `main.tex`, Sections 2.1--3 (lines 218--319).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2404_16542

/-! ### Shared measure, kernel, and variance helpers -/

private lemma measurable_coord (k : ℕ) : Measurable (fun ω : ℕ → ℝ ↦ ω k) :=
  measurable_pi_apply k

private lemma distInt_le_iff_of_mem_Icc {u r : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hr : r < 1 / 2) :
    Real.distInt u ≤ r ↔
      u ∈ Set.Icc (-1 : ℝ) (-1 + r) ∪ Set.Icc (-r) r ∪ Set.Icc (1 - r) 1 := by
  constructor
  · intro h; obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq u; rw [hm] at h
    have habs := abs_sub_le_iff.mp h
    have hm_int : m = -1 ∨ m = 0 ∨ m = 1 := by
      have h1 : m < 2 := by exact_mod_cast (by linarith [hu.2, habs.2] : (m : ℝ) < 2)
      have h2 : -2 < m := by exact_mod_cast (by linarith [hu.1, habs.1] : (-2 : ℝ) < m)
      omega
    rcases hm_int with rfl | rfl | rfl <;> norm_num at habs
    · exact Or.inl (Or.inl ⟨hu.1, by linarith [habs.1, habs.2]⟩)
    · exact Or.inl (Or.inr ⟨by linarith [habs.1, habs.2], by linarith [habs.1, habs.2]⟩)
    · exact Or.inr ⟨by linarith [habs.1, habs.2], hu.2⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
      [exact (Real.distInt_le_abs_sub_int u (-1)).trans (by
        rw [show u - ((-1 : ℤ) : ℝ) = u + 1 by norm_num]
        exact abs_le.mpr ⟨by linarith, by linarith⟩);
      exact (Real.distInt_le_abs_sub_int u 0).trans (by
        rw [show u - ((0 : ℤ) : ℝ) = u by norm_num]
        exact abs_le.mpr ⟨by linarith, by linarith⟩);
      exact (Real.distInt_le_abs_sub_int u 1).trans (by
        rw [show u - ((1 : ℤ) : ℝ) = u - 1 by norm_num]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)]

private noncomputable def pairKernel (r x y : ℝ) : ℝ :=
  Set.indicator {z : ℝ | Real.distInt z ≤ r} (fun _ ↦ (1 : ℝ)) (x - y)

private lemma pairKernel_symm (r x y : ℝ) : pairKernel r x y = pairKernel r y x := by
  simp only [pairKernel, Set.indicator_apply, Set.mem_ofPred_eq, Real.distInt_sub_comm x y]

private lemma pairKernel_nonneg (r x y : ℝ) : 0 ≤ pairKernel r x y := by
  simp only [pairKernel, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num

private lemma abs_pairKernel_le_one (r x y : ℝ) : |pairKernel r x y| ≤ 1 := by
  simp only [pairKernel, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num

private lemma pairKernel_sq (r x y : ℝ) : pairKernel r x y ^ 2 = pairKernel r x y := by
  simp only [pairKernel, Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num

private lemma measurable_pairKernel (r : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ pairKernel r p.1 p.2) :=
  (measurable_const.indicator
    (measurableSet_Iic.preimage Real.continuous_distInt.measurable)).comp
    (measurable_fst.sub measurable_snd)

private lemma integrable_pairKernel_row {μ : Measure ℝ} [IsFiniteMeasure μ] (r x : ℝ) :
    Integrable (fun y : ℝ ↦ pairKernel r x y) μ :=
  Integrable.of_bound
    ((measurable_pairKernel r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    1 (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_pairKernel_le_one r x y)

private lemma integrable_pairKernel_marginal {μ : Measure ℝ} [IsFiniteMeasure μ] (r : ℝ) :
    Integrable (fun x : ℝ ↦ ∫ y, pairKernel r x y ∂μ) μ :=
  (Integrable.of_bound (measurable_pairKernel r).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ by
    simpa [Real.norm_eq_abs] using abs_pairKernel_le_one r u.1 u.2)).integral_prod_left

private lemma abs_integral_pairKernel_row_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (r x : ℝ) : |∫ y, pairKernel r x y ∂μ| ≤ 1 := by
  have h1 : ‖∫ y, pairKernel r x y ∂μ‖ ≤ (1 : ℝ) * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ by
      simpa [Real.norm_eq_abs] using abs_pairKernel_le_one r x y)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h1

private lemma integrable_sq_pairKernel_marginal {μ : Measure ℝ} [IsProbabilityMeasure μ] (r : ℝ) :
    Integrable (fun x : ℝ ↦ (∫ y, pairKernel r x y ∂μ) ^ 2) μ := by
  refine Integrable.of_bound
    ((integrable_pairKernel_marginal r).aestronglyMeasurable.pow 2) 1 (ae_of_all _ fun x ↦ ?_)
  rcases abs_le.mp (abs_integral_pairKernel_row_le_one (μ := μ) r x) with ⟨h1, h2⟩
  rw [Real.norm_eq_abs, abs_sq]; nlinarith

private lemma abs_sub_double_integral_le_two {μ : Measure ℝ} [IsProbabilityMeasure μ] (r x y : ℝ) :
    |pairKernel r x y - ∫ a, (∫ b, pairKernel r a b ∂μ) ∂μ| ≤ 2 := by
  have hm : ‖∫ a, (∫ b, pairKernel r a b ∂μ) ∂μ‖ ≤ (1 : ℝ) * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun a ↦ by
      simpa [Real.norm_eq_abs] using abs_integral_pairKernel_row_le_one (μ := μ) r a)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hm
  linarith [abs_sub (pairKernel r x y) (∫ a, (∫ b, pairKernel r a b ∂μ) ∂μ),
    abs_pairKernel_le_one r x y]

private lemma pairCorrelationCount_zero_eq_sum (ω : ℕ → ℝ) (s : ℝ) (N : ℕ) :
    Real.inhomPairCorrelationCount ω 0 s N = (1 / (N : ℝ)) *
      ∑ p ∈ (Finset.Icc 1 N).offDiag, pairKernel (s / (N : ℝ)) (ω p.1) (ω p.2) := by
  rw [Real.inhomPairCorrelationCount_def]
  have hfilter : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p : ℕ × ℕ ↦
      p.1 ≠ p.2 ∧ Real.distInt (ω p.1 - ω p.2 - 0) ≤ s / (N : ℝ)) =
      ((Finset.Icc 1 N).offDiag.filter fun p : ℕ × ℕ ↦
        Real.distInt (ω p.1 - ω p.2) ≤ s / (N : ℝ)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, sub_zero]; tauto
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  simp only [pairKernel, Set.indicator_apply, Set.mem_ofPred_eq, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]; ring

private lemma integral_pair_infinitePi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (φ : ℝ → ℝ → ℝ) (hφ : Measurable (Function.uncurry φ)) {C : ℝ} (hC : ∀ x y, |φ x y| ≤ C)
    {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, φ (ω i) (ω j) ∂(Measure.infinitePi (fun _ ↦ μ)) = ∫ x, (∫ y, φ x y ∂μ) ∂μ := by
  have hΦ_int : Integrable (Function.uncurry φ) (μ.prod μ) := Integrable.of_bound
    hφ.aestronglyMeasurable C (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hC p.1 p.2)
  have hmap := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ μ) hij
  change ∫ ω, Function.uncurry φ (ω i, ω j) ∂(Measure.infinitePi (fun _ ↦ μ)) = _
  rw [← integral_map ((measurable_coord i).prodMk (measurable_coord j)).aemeasurable
    (by rw [hmap]; exact hφ.aestronglyMeasurable), hmap]
  exact integral_prod (Function.uncurry φ) hΦ_int

private lemma integral_triple_infinitePi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ψ : ℝ → ℝ → ℝ → ℝ) (hψ : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ ψ q.1.1 q.1.2 q.2))
    {C : ℝ} (hC : ∀ x y z, |ψ x y z| ≤ C)
    {k l m : ℕ} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    ∫ ω, ψ (ω k) (ω l) (ω m) ∂(Measure.infinitePi (fun _ ↦ μ)) =
      ∫ x, (∫ y, (∫ z, ψ x y z ∂μ) ∂μ) ∂μ := by
  let Ψ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ ψ q.1.1 q.1.2 q.2
  have hΨ_int : Integrable Ψ ((μ.prod μ).prod μ) := Integrable.of_bound hψ.aestronglyMeasurable
    C (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hC q.1.1 q.1.2 q.2)
  have hind : IndepFun (fun ω : ℕ → ℝ ↦ (ω k, ω l)) (fun ω : ℕ → ℝ ↦ ω m)
      (Measure.infinitePi (fun _ ↦ μ)) :=
    (iIndepFun_infinitePi (X := fun _ ω ↦ ω) (by fun_prop)).indepFun_prodMk
      (by fun_prop) k l m hkm hlm
  have hmap : (Measure.infinitePi (fun _ ↦ μ)).map (fun ω : ℕ → ℝ ↦ ((ω k, ω l), ω m)) =
      (μ.prod μ).prod μ := by
    rw [hind.map_prod_eq_prod_map_map
      ((measurable_coord k).prodMk (measurable_coord l)).aemeasurable
      (measurable_coord m).aemeasurable, Measure.infinitePi_map_eval_prod hkl,
      Measure.infinitePi_map_eval]
  change ∫ ω, Ψ ((ω k, ω l), ω m) ∂(Measure.infinitePi (fun _ ↦ μ)) = _
  rw [← integral_map (((measurable_coord k).prodMk (measurable_coord l)).prodMk
    (measurable_coord m)).aemeasurable (by rw [hmap]; exact hψ.aestronglyMeasurable), hmap,
    integral_prod Ψ hΨ_int]
  exact integral_prod _ hΨ_int.integral_prod_left

private lemma integral_pairCorrelationCount_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (s : ℝ) (N : ℕ) :
    ∫ ω, Real.inhomPairCorrelationCount ω 0 s N ∂(Measure.infinitePi (fun _ ↦ μ)) =
      (1 / (N : ℝ)) * (((Finset.Icc 1 N).offDiag.card : ℝ) *
        ∫ x, (∫ y, pairKernel (s / (N : ℝ)) x y ∂μ) ∂μ) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ μ); let r : ℝ := s / (N : ℝ)
  have hint : ∀ p ∈ (Finset.Icc 1 N).offDiag,
      Integrable (fun ω : ℕ → ℝ ↦ pairKernel r (ω p.1) (ω p.2)) P := fun p _ ↦
    Integrable.of_bound ((measurable_pairKernel r).comp
      ((measurable_coord p.1).prodMk (measurable_coord p.2))).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_pairKernel_le_one r (ω p.1) (ω p.2))
  simp_rw [pairCorrelationCount_zero_eq_sum]; rw [integral_const_mul, integral_finsetSum _ hint]
  have hsum : ∑ p ∈ (Finset.Icc 1 N).offDiag, ∫ ω, pairKernel r (ω p.1) (ω p.2) ∂P =
      ((Finset.Icc 1 N).offDiag.card : ℝ) * ∫ x, (∫ y, pairKernel r x y ∂μ) ∂μ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun p hp ↦ integral_pair_infinitePi (pairKernel r)
      (measurable_pairKernel r) (abs_pairKernel_le_one r) (Finset.mem_offDiag.mp hp).2.2
  rw [hsum]

private lemma variance_pairCorrelationCount_zero_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (s : ℝ) (N : ℕ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ μ); let r : ℝ := s / (N : ℝ)
    let m₁ : ℝ := ∫ x, (∫ y, pairKernel r x y ∂μ) ∂μ
    let g₀ : ℝ → ℝ → ℝ := fun x y ↦ pairKernel r x y - m₁
    ∫ ω, (Real.inhomPairCorrelationCount ω 0 s N -
      ∫ ω', Real.inhomPairCorrelationCount ω' 0 s N ∂P) ^ 2 ∂P =
      (1 / (N : ℝ) ^ 2) * ∑ p ∈ (Finset.Icc 1 N).offDiag,
        ∑ q ∈ (Finset.Icc 1 N).offDiag, ∫ ω, g₀ (ω p.1) (ω p.2) * g₀ (ω q.1) (ω q.2) ∂P := by
  intro P r m₁ g₀; let D : Finset (ℕ × ℕ) := (Finset.Icc 1 N).offDiag
  have hg₀_meas : Measurable (fun p : ℝ × ℝ ↦ g₀ p.1 p.2) :=
    (measurable_pairKernel r).sub measurable_const
  have hint_prod : ∀ p ∈ D, ∀ q ∈ D,
      Integrable (fun ω : ℕ → ℝ ↦ g₀ (ω p.1) (ω p.2) * g₀ (ω q.1) (ω q.2)) P := fun p _ q _ ↦
    Integrable.of_bound ((hg₀_meas.comp ((measurable_coord p.1).prodMk (measurable_coord p.2))).mul
      (hg₀_meas.comp ((measurable_coord q.1).prodMk (measurable_coord q.2)))).aestronglyMeasurable
      4 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [abs_sub_double_integral_le_two (μ := μ) r (ω p.1) (ω p.2),
          abs_sub_double_integral_le_two (μ := μ) r (ω q.1) (ω q.2),
          abs_nonneg (g₀ (ω p.1) (ω p.2)), abs_nonneg (g₀ (ω q.1) (ω q.2))])
  have hsub : ∀ ω : ℕ → ℝ,
      (Real.inhomPairCorrelationCount ω 0 s N -
        ∫ ω', Real.inhomPairCorrelationCount ω' 0 s N ∂P) ^ 2 =
      (1 / (N : ℝ) ^ 2) * ∑ p ∈ D, ∑ q ∈ D, g₀ (ω p.1) (ω p.2) * g₀ (ω q.1) (ω q.2) := fun ω ↦ by
    rw [integral_pairCorrelationCount_zero (μ := μ) s N, pairCorrelationCount_zero_eq_sum]
    have hdiff : (1 / (N : ℝ)) * ∑ p ∈ D, pairKernel r (ω p.1) (ω p.2) -
        (1 / (N : ℝ)) * ((D.card : ℝ) * m₁) = (1 / (N : ℝ)) * ∑ p ∈ D, g₀ (ω p.1) (ω p.2) := by
      have hcard : (D.card : ℝ) * m₁ = ∑ _p ∈ D, m₁ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hcard, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, mul_pow, one_div_pow, pow_two (∑ p ∈ D, g₀ (ω p.1) (ω p.2)), Finset.sum_mul_sum]
  simp_rw [hsub]; rw [integral_const_mul, integral_finsetSum D fun p hp ↦
    integrable_finsetSum D fun q hq ↦ hint_prod p hp q hq]
  congr 1; exact Finset.sum_congr rfl fun p hp ↦ integral_finsetSum D fun q hq ↦ hint_prod p hp q hq

private lemma covTerm_sharedOne_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (r : ℝ) {k l m : ℕ} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    ∫ ω, (pairKernel r (ω k) (ω l) - ∫ a, (∫ b, pairKernel r a b ∂μ) ∂μ) *
        (pairKernel r (ω k) (ω m) - ∫ a, (∫ b, pairKernel r a b ∂μ) ∂μ)
        ∂(Measure.infinitePi (fun _ ↦ μ)) =
      ∫ x, (∫ y, pairKernel r x y ∂μ - ∫ a, (∫ b, pairKernel r a b ∂μ) ∂μ) ^ 2 ∂μ := by
  let m₁ : ℝ := ∫ a, (∫ b, pairKernel r a b ∂μ) ∂μ
  let g₀ : ℝ → ℝ → ℝ := fun x y ↦ pairKernel r x y - m₁
  change ∫ ω, g₀ (ω k) (ω l) * g₀ (ω k) (ω m) ∂(Measure.infinitePi (fun _ ↦ μ)) =
    ∫ x, (∫ y, pairKernel r x y ∂μ - m₁) ^ 2 ∂μ
  have hg₀_meas : Measurable (fun p : ℝ × ℝ ↦ g₀ p.1 p.2) :=
    (measurable_pairKernel r).sub measurable_const
  have hpsi_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ g₀ q.1.1 q.1.2 * g₀ q.1.1 q.2) :=
    (hg₀_meas.comp (measurable_fst.fst.prodMk measurable_fst.snd)).mul
      (hg₀_meas.comp (measurable_fst.fst.prodMk measurable_snd))
  have hpsi_bdd : ∀ x y z, |g₀ x y * g₀ x z| ≤ 4 := fun x y z ↦ by
    rw [abs_mul]; nlinarith [abs_sub_double_integral_le_two (μ := μ) r x y,
      abs_sub_double_integral_le_two (μ := μ) r x z, abs_nonneg (g₀ x y), abs_nonneg (g₀ x z)]
  rw [integral_triple_infinitePi (fun x y z ↦ g₀ x y * g₀ x z) hpsi_meas hpsi_bdd hkl hkm hlm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hinner : ∫ z, g₀ x z ∂μ = ∫ y, pairKernel r x y ∂μ - m₁ := by
    rw [show (fun z ↦ g₀ x z) = (fun z ↦ pairKernel r x z - m₁) from rfl,
      integral_sub (integrable_pairKernel_row r x) (integrable_const m₁),
      integral_const, probReal_univ, one_smul]
  simp_rw [fun y : ℝ ↦ show ∫ z, g₀ x y * g₀ x z ∂μ = g₀ x y * (∫ y', pairKernel r x y' ∂μ - m₁)
    by rw [integral_const_mul, hinner]]
  rw [integral_mul_const, hinner, sq]

private lemma covTerm_eq_sharedOne_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (r : ℝ) {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d) (hac : a = c) (hbd : b ≠ d) :
    0 ≤ ∫ ω, (pairKernel r (ω a) (ω b) - ∫ x, (∫ y, pairKernel r x y ∂μ) ∂μ) *
        (pairKernel r (ω c) (ω d) - ∫ x, (∫ y, pairKernel r x y ∂μ) ∂μ)
        ∂(Measure.infinitePi (fun _ ↦ μ)) := by
  subst hac; rw [covTerm_sharedOne_eq r hab hcd hbd]; exact integral_nonneg fun x ↦ sq_nonneg _

private lemma covTerm_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (r : ℝ) {p q : ℕ × ℕ} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ μ)
    let m₁ : ℝ := ∫ x, (∫ y, pairKernel r x y ∂μ) ∂μ
    let g₀ : ℝ → ℝ → ℝ := fun x y ↦ pairKernel r x y - m₁
    0 ≤ ∫ ω, g₀ (ω p.1) (ω p.2) * g₀ (ω q.1) (ω q.2) ∂P := by
  intro P m₁ g₀; dsimp only [P, m₁, g₀]
  by_cases h11 : p.1 = q.1
  · by_cases h22 : p.2 = q.2
    · rw [h11, h22]; exact integral_nonneg fun ω ↦ mul_self_nonneg _
    · exact covTerm_eq_sharedOne_nonneg r hp hq h11 h22
  · by_cases h12 : p.1 = q.2
    · simp_rw [fun ω : ℕ → ℝ ↦ pairKernel_symm r (ω q.1) (ω q.2)]
      by_cases h21 : p.2 = q.1
      · rw [h12, h21]; exact integral_nonneg fun ω ↦ mul_self_nonneg _
      · exact covTerm_eq_sharedOne_nonneg r hp hq.symm h12 h21
    · by_cases h21 : p.2 = q.1
      · simp_rw [fun ω : ℕ → ℝ ↦ pairKernel_symm r (ω p.1) (ω p.2)]
        exact covTerm_eq_sharedOne_nonneg r hp.symm hq h21 h12
      · by_cases h22 : p.2 = q.2
        · simp_rw [fun ω : ℕ → ℝ ↦ pairKernel_symm r (ω p.1) (ω p.2),
            fun ω : ℕ → ℝ ↦ pairKernel_symm r (ω q.1) (ω q.2)]
          exact covTerm_eq_sharedOne_nonneg r hp.symm hq.symm h22 h11
        · have hind := ProbabilityTheory.iIndepFun.indepFun_prodMk_prodMk
            (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ω ↦ ω) (by fun_prop))
            (by fun_prop) p.1 p.2 q.1 q.2 h11 h12 h21 h22
          let g₁ : ℝ × ℝ → ℝ := fun u ↦ pairKernel r u.1 u.2 - ∫ x, (∫ y, pairKernel r x y ∂μ) ∂μ
          have hg₁_meas : Measurable g₁ := (measurable_pairKernel r).sub measurable_const
          change 0 ≤ ∫ ω, g₁ (ω p.1, ω p.2) * g₁ (ω q.1, ω q.2) ∂(Measure.infinitePi (fun _ ↦ μ))
          rw [hind.integral_fun_comp_mul_comp
            ((measurable_coord p.1).prodMk (measurable_coord p.2)).aemeasurable
            ((measurable_coord q.1).prodMk (measurable_coord q.2)).aemeasurable
            hg₁_meas.aestronglyMeasurable hg₁_meas.aestronglyMeasurable]
          have hint0 : ∀ {i j : ℕ}, i ≠ j →
              ∫ ω, g₁ (ω i, ω j) ∂(Measure.infinitePi (fun _ ↦ μ)) = 0 := fun {i j} hij ↦ by
            rw [integral_pair_infinitePi (fun x y ↦ g₁ (x, y)) hg₁_meas
              (abs_sub_double_integral_le_two (μ := μ) r) hij]
            simp_rw [fun x : ℝ ↦ show ∫ y, g₁ (x, y) ∂μ =
                ∫ y, pairKernel r x y ∂μ - ∫ a, (∫ b, pairKernel r a b ∂μ) ∂μ by
              simp only [g₁]; rw [integral_sub (integrable_pairKernel_row r x) (integrable_const _),
                integral_const, probReal_univ, one_smul]]
            rw [integral_sub (integrable_pairKernel_marginal r) (integrable_const _),
              integral_const, probReal_univ, one_smul, sub_self]
          rw [hint0 hp, hint0 hq, mul_zero]

private lemma variance_pairCorrelationCount_zero_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (s : ℝ) (N : ℕ) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ μ); let r : ℝ := s / (N : ℝ)
    let m₁ : ℝ := ∫ x, (∫ y, pairKernel r x y ∂μ) ∂μ
    ((N * ((N - 1) * (N - 2)) : ℕ) : ℝ) / (N : ℝ) ^ 2 *
      ∫ x, (∫ y, pairKernel r x y ∂μ - m₁) ^ 2 ∂μ ≤
      ∫ ω, (Real.inhomPairCorrelationCount ω 0 s N -
        ∫ ω', Real.inhomPairCorrelationCount ω' 0 s N ∂P) ^ 2 ∂P := by
  intro P r m₁; rw [variance_pairCorrelationCount_zero_eq (μ := μ) s N]
  let g₀ : ℝ → ℝ → ℝ := fun x y ↦ pairKernel r x y - m₁
  let D : Finset (ℕ × ℕ) := (Finset.Icc 1 N).offDiag
  let F : (ℕ × ℕ) × (ℕ × ℕ) → ℝ :=
    fun pq ↦ ∫ ω, g₀ (ω pq.1.1) (ω pq.1.2) * g₀ (ω pq.2.1) (ω pq.2.2) ∂P
  let T : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (D ×ˢ D).filter fun pq ↦ pq.1.1 = pq.2.1 ∧ pq.1.2 ≠ pq.2.2
  have hconst_T : ∀ pq ∈ T, F pq = ∫ x, (∫ y, pairKernel r x y ∂μ - m₁) ^ 2 ∂μ := fun pq hpq ↦ by
    rw [Finset.mem_filter, Finset.mem_product] at hpq; have h1 : pq.1.1 = pq.2.1 := hpq.2.1
    have hrewrite : F pq = ∫ ω, g₀ (ω pq.1.1) (ω pq.1.2) * g₀ (ω pq.1.1) (ω pq.2.2) ∂P := by
      simp only [F, ← h1]
    dsimp only [P, m₁, g₀] at hrewrite ⊢
    rw [hrewrite, covTerm_sharedOne_eq r (Finset.mem_offDiag.mp hpq.1.1).2.2
      (h1 ▸ (Finset.mem_offDiag.mp hpq.1.2).2.2) hpq.2.2]
  let S_idx : Finset (Σ _ : ℕ, ℕ × ℕ) :=
    (Finset.Icc 1 N).sigma fun k ↦ ((Finset.Icc 1 N).erase k).offDiag
  have hcard_S : S_idx.card = N * ((N - 1) * (N - 2)) := by
    rw [Finset.card_sigma]
    have hterm : ∀ k ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).erase k).offDiag).card =
        (N - 1) * (N - 2) := fun k hk ↦ by
      rw [Finset.offDiag_card, Finset.card_erase_of_mem hk, Nat.card_Icc, Nat.add_sub_cancel,
        ← Nat.mul_sub_one (N - 1) (N - 1), Nat.sub_sub]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  have hcard_le : S_idx.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun x ↦ ((x.1, x.2.1), (x.1, x.2.2))) ?_ ?_
    · rintro ⟨k, ⟨l, m⟩⟩ hx
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag, Finset.mem_erase,
        Finset.mem_erase] at hx
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag,
        Finset.mem_offDiag]
      exact ⟨⟨⟨hx.1, hx.2.1.2, hx.2.1.1.symm⟩, ⟨hx.1, hx.2.2.1.2, hx.2.2.1.1.symm⟩⟩,
        rfl, hx.2.2.2⟩
    · rintro ⟨k₁, ⟨l₁, m₁'⟩⟩ _ ⟨k₂, ⟨l₂, m₂'⟩⟩ _ h; cases h; rfl
  have hcard_real : ((N * ((N - 1) * (N - 2)) : ℕ) : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast hcard_S ▸ hcard_le
  have hsum_le : ((N * ((N - 1) * (N - 2)) : ℕ) : ℝ) *
      ∫ x, (∫ y, pairKernel r x y ∂μ - m₁) ^ 2 ∂μ ≤ ∑ p ∈ D, ∑ q ∈ D, F (p, q) := by
    calc ((N * ((N - 1) * (N - 2)) : ℕ) : ℝ) * ∫ x, (∫ y, pairKernel r x y ∂μ - m₁) ^ 2 ∂μ
        ≤ (T.card : ℝ) * ∫ x, (∫ y, pairKernel r x y ∂μ - m₁) ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right hcard_real (integral_nonneg fun x ↦ sq_nonneg _)
      _ = ∑ pq ∈ T, F pq := by rw [Finset.sum_congr rfl hconst_T, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ pq ∈ D ×ˢ D, F pq :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun pq hpq _ ↦ by
            rw [Finset.mem_product] at hpq
            exact covTerm_nonneg r (Finset.mem_offDiag.mp hpq.1).2.2
              (Finset.mem_offDiag.mp hpq.2).2.2
      _ = ∑ p ∈ D, ∑ q ∈ D, F (p, q) := Finset.sum_product D D F
  rw [div_eq_inv_mul, one_div, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (sq_nonneg _))

/-! ### 1. Exact finite-N variance formula discrepancy (Section 2.1) -/

/-- Canonical uniform probability measure on $[0, 1]$. -/
noncomputable def μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
/-- Definitional equality for `μ₀`. -/
theorem μ₀_def : μ₀ = volume.restrict (Set.Icc (0 : ℝ) 1) := rfl
instance instIsProbabilityMeasureμ₀ : IsProbabilityMeasure μ₀ where
  measure_univ := by simp [μ₀_def]

/-- Product probability measure of independent uniform random variables on $[0, 1]$. -/
noncomputable def ℙ₀ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ μ₀)
/-- Definitional equality for `ℙ₀`. -/
theorem ℙ₀_def : ℙ₀ = Measure.infinitePi (fun _ ↦ μ₀) := rfl
instance instIsProbabilityMeasureℙ₀ : IsProbabilityMeasure ℙ₀ := by rw [ℙ₀_def]; infer_instance

/-- Coordinate process $X_n(\omega) = \omega(n)$ on the uniform product space. -/
def X₀ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
/-- Definitional equality for `X₀`. -/
theorem X₀_def (n : ℕ) (ω : ℕ → ℝ) : X₀ n ω = ω n := rfl

/-- The coordinate variables `X₀ n` are mutually independent under `ℙ₀`. -/
theorem iIndepFun_X₀ : iIndepFun X₀ ℙ₀ := by
  rw [ℙ₀_def]; exact iIndepFun_infinitePi (X := fun _ ω ↦ ω) (fun _ ↦ measurable_id)

/-- Each coordinate `X₀ n` is uniformly distributed on $[0, 1]$ under `ℙ₀`. -/
theorem prob_X₀_lt (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ℙ₀.real {ω | X₀ n ω < t} = t := by
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) n
  rw [show {ω : ℕ → ℝ | X₀ n ω < t} = (Function.eval n) ⁻¹' Set.Iio t from rfl, ℙ₀_def,
    hmp.measureReal_preimage measurableSet_Iio.nullMeasurableSet,
    measureReal_def, μ₀_def, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio t ∩ Set.Icc (0 : ℝ) 1 = Set.Ico (0 : ℝ) t := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans ht.2⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal ht.1]

private lemma integral_μ₀ (φ : ℝ → ℝ) : ∫ x, φ x ∂μ₀ = ∫ x in (0 : ℝ)..1, φ x := by
  rw [μ₀_def, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

private lemma volume_Icc_union_Icc {a b c d : ℝ} (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d) :
    (volume (Set.Icc a b ∪ Set.Icc c d)).toReal = (b - a) + (d - c) := by
  rw [measure_union (Set.disjoint_left.mpr fun y h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)]

private lemma measureReal_distInt_sub_le_μ₀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    μ₀.real {y : ℝ | Real.distInt (x - y) ≤ r} = 2 * r := by
  let S : Set ℝ := {y : ℝ | Real.distInt (x - y) ≤ r}
  have hS_meas : MeasurableSet S := (measurable_const.sub measurable_id)
    (measurableSet_Iic.preimage Real.continuous_distInt.measurable)
  rw [measureReal_def, μ₀_def, Measure.restrict_apply hS_meas]
  have hchar : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      y ∈ S ↔ (x + 1 - r ≤ y) ∨ (x - r ≤ y ∧ y ≤ x + r) ∨ (y ≤ x - 1 + r) := fun y hy ↦ by
    have hxy : x - y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    rw [show y ∈ S ↔ Real.distInt (x - y) ≤ r from Iff.rfl, distInt_le_iff_of_mem_Icc hxy hr1]
    simp only [Set.mem_union, Set.mem_Icc]
    exact ⟨by rintro ((h | h) | h) <;> [exact Or.inl (by linarith [h.2]);
        exact Or.inr (Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩);
        exact Or.inr (Or.inr (by linarith [h.1]))],
      by rintro (h | h | h) <;> [exact Or.inl (Or.inl ⟨hxy.1, by linarith⟩);
        exact Or.inl (Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩);
        exact Or.inr ⟨by linarith, hxy.2⟩]⟩
  rcases lt_or_ge x r with hxr | hrx
  · have hinter : S ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (x + r) ∪ Set.Icc (x + 1 - r) 1 := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Icc]
      refine ⟨fun ⟨hyS, hy0, hy1⟩ ↦ ?_, ?_⟩
      · rcases (hchar y ⟨hy0, hy1⟩).mp hyS with h | h | h <;>
          [exact Or.inr ⟨h, hy1⟩; exact Or.inl ⟨hy0, h.2⟩; linarith]
      · rintro (⟨hy0, hy2⟩ | ⟨hy1, hy3⟩) <;>
          [exact ⟨(hchar y ⟨hy0, by linarith⟩).mpr (Or.inr (Or.inl ⟨by linarith, hy2⟩)),
            hy0, by linarith⟩;
          exact ⟨(hchar y ⟨by linarith [hx.1], hy3⟩).mpr (Or.inl hy1), by linarith [hx.1], hy3⟩]
    rw [hinter, volume_Icc_union_Icc (by linarith [hx.1]) (by linarith) (by linarith)]; ring
  · rcases le_or_gt x (1 - r) with hx1r | h1rx
    · have hsub1 : Set.Icc (x - r) (x + r) ⊆ S ∩ Set.Icc (0 : ℝ) 1 := fun y hy ↦
        ⟨(hchar y ⟨by linarith [hy.1], by linarith [hy.2]⟩).mpr (Or.inr (Or.inl hy)),
          ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      have hsub2 : S ∩ Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (x - r) (x + r) ∪ ({0} ∪ {1}) := by
        rintro y ⟨hyS, hy0, hy1⟩; rcases (hchar y ⟨hy0, hy1⟩).mp hyS with h | h | h <;>
          [exact Or.inr (Or.inr (by simp [show y = 1 by linarith])); exact Or.inl h;
          exact Or.inr (Or.inl (by simp [show y = 0 by linarith]))]
      have hnull : volume ({(0 : ℝ)} ∪ {(1 : ℝ)}) = 0 := by
        rw [Set.union_comm]; exact measure_union_null Real.volume_singleton Real.volume_singleton
      have hvol : volume (S ∩ Set.Icc (0 : ℝ) 1) = volume (Set.Icc (x - r) (x + r)) :=
        le_antisymm (((measure_mono hsub2).trans (measure_union_le _ _)).trans
          (by rw [hnull, add_zero])) (measure_mono hsub1)
      rw [hvol, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    · have hinter : S ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (x - 1 + r) ∪ Set.Icc (x - r) 1 := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Icc]
        refine ⟨fun ⟨hyS, hy0, hy1⟩ ↦ ?_, ?_⟩
        · rcases (hchar y ⟨hy0, hy1⟩).mp hyS with h | h | h <;>
            [linarith; exact Or.inr ⟨h.1, hy1⟩; exact Or.inl ⟨hy0, h⟩]
        · rintro (⟨hy0, hy2⟩ | ⟨hy1, hy3⟩) <;>
            [exact ⟨(hchar y ⟨hy0, by linarith [hx.2]⟩).mpr (Or.inr (Or.inr hy2)),
              hy0, by linarith [hx.2]⟩;
            exact ⟨(hchar y ⟨by linarith, hy3⟩).mpr (Or.inr (Or.inl ⟨hy1, by linarith⟩)),
              by linarith, hy3⟩]
      rw [hinter, volume_Icc_union_Icc (by linarith) (by linarith) (by linarith [hx.2])]; ring

private lemma integral_pairKernel_μ₀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ∫ y, pairKernel r x y ∂μ₀ = 2 * r := by
  have hind : (fun y : ℝ ↦ pairKernel r x y) =
      Set.indicator {y : ℝ | Real.distInt (x - y) ≤ r} 1 := by
    ext y; simp only [pairKernel, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have hpre_meas : MeasurableSet {y : ℝ | Real.distInt (x - y) ≤ r} :=
    (measurableSet_Iic.preimage Real.continuous_distInt.measurable).preimage
      (measurable_const.sub measurable_id)
  rw [hind, integral_indicator_one hpre_meas]; exact measureReal_distInt_sub_le_μ₀ hr0 hr1 hx

private lemma double_integral_pairKernel_μ₀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) :
    ∫ x, (∫ y, pairKernel r x y ∂μ₀) ∂μ₀ = 2 * r := by
  have hae : (fun x : ℝ ↦ ∫ y, pairKernel r x y ∂μ₀) =ᵐ[μ₀] fun _ ↦ 2 * r := by
    rw [μ₀_def]; filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact integral_pairKernel_μ₀ hr0 hr1 hx
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Under `ℙ₀`, the expectation of `R₂(X₀, 0, 1/4, 2)` equals `1 / 4`. -/
theorem uniform_mean_eq :
    ∫ ω, Real.inhomPairCorrelationCount (fun n ↦ X₀ n ω) 0 (1 / 4) 2 ∂ℙ₀ = 1 / 4 := by
  rw [ℙ₀_def]
  change ∫ ω, Real.inhomPairCorrelationCount ω 0 (1 / 4) 2 ∂(Measure.infinitePi (fun _ ↦ μ₀)) =
    1 / 4
  have hcard : (Finset.Icc 1 2).offDiag.card = 2 := by decide
  rw [integral_pairCorrelationCount_zero (μ := μ₀) (1 / 4) 2,
    show (1 / 4 : ℝ) / (2 : ℕ) = 1 / 8 by norm_num,
    double_integral_pairKernel_μ₀ (by norm_num) (by norm_num), hcard]; norm_num

/-- Under `ℙ₀`, `ℙ₀.real {ω | Real.distInt (X₀ 1 ω - X₀ 2 ω) ≤ 1 / 8}` equals `1 / 4`. -/
theorem uniform_pair_prob_eq : ℙ₀.real {ω | Real.distInt (X₀ 1 ω - X₀ 2 ω) ≤ 1 / 8} = 1 / 4 := by
  have hset : MeasurableSet {ω : ℕ → ℝ | Real.distInt (X₀ 1 ω - X₀ 2 ω) ≤ 1 / 8} :=
    measurableSet_Iic.preimage (Real.continuous_distInt.measurable.comp
      ((measurable_coord 1).sub (measurable_coord 2)))
  rw [← integral_indicator_one hset]
  change ∫ ω, Set.indicator {ω : ℕ → ℝ | Real.distInt (X₀ 1 ω - X₀ 2 ω) ≤ 1 / 8}
    (fun _ ↦ (1 : ℝ)) ω ∂ℙ₀ = 1 / 4
  have hind : Set.indicator {ω : ℕ → ℝ | Real.distInt (X₀ 1 ω - X₀ 2 ω) ≤ 1 / 8} (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ pairKernel (1 / 8) (ω 1) (ω 2) := by
    ext (ω : ℕ → ℝ); simp only [pairKernel, X₀_def, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [hind, ℙ₀_def, integral_pair_infinitePi (pairKernel (1 / 8)) (measurable_pairKernel (1 / 8))
    (abs_pairKernel_le_one (1 / 8)) (by decide : (1 : ℕ) ≠ 2),
    double_integral_pairKernel_μ₀ (by norm_num) (by norm_num)]; norm_num

/-- At $\gamma = 0$, $s = 1/4$, $N = 2$, the true variance of `R₂(X₀, 0, 1/4, 2)` under `ℙ₀`
equals `3 / 16`. -/
theorem uniform_variance_eq :
    ∫ ω, (Real.inhomPairCorrelationCount (fun n ↦ X₀ n ω) 0 (1 / 4) 2 -
      ∫ ω', Real.inhomPairCorrelationCount (fun n ↦ X₀ n ω') 0 (1 / 4) 2 ∂ℙ₀) ^ 2 ∂ℙ₀ =
      3 / 16 := by
  rw [ℙ₀_def]
  change ∫ ω, (Real.inhomPairCorrelationCount ω 0 (1 / 4) 2 -
      ∫ ω', Real.inhomPairCorrelationCount ω' 0 (1 / 4) 2 ∂(Measure.infinitePi (fun _ ↦ μ₀))) ^ 2
      ∂(Measure.infinitePi (fun _ ↦ μ₀)) = 3 / 16
  rw [variance_pairCorrelationCount_zero_eq (μ := μ₀) (1 / 4) 2]
  have hm₁ : ∫ x, (∫ y, pairKernel ((1 / 4 : ℝ) / (2 : ℕ)) x y ∂μ₀) ∂μ₀ = 1 / 4 := by
    rw [show (1 / 4 : ℝ) / (2 : ℕ) = 1 / 8 by norm_num,
      double_integral_pairKernel_μ₀ (by norm_num) (by norm_num)]; norm_num
  have hD : (Finset.Icc 1 2).offDiag = {(1, 2), (2, 1)} := by decide
  have hsymm : ∀ ω : ℕ → ℝ, pairKernel (1 / 8) (ω 2) (ω 1) = pairKernel (1 / 8) (ω 1) (ω 2) :=
    fun ω ↦ pairKernel_symm (1 / 8) (ω 2) (ω 1)
  simp_rw [hm₁, show (1 / 4 : ℝ) / (2 : ℕ) = 1 / 8 by norm_num, hD,
    Finset.sum_pair (by decide : (1, 2) ≠ (2, 1)), hsymm]
  have hexp : ∀ ω : ℕ → ℝ, (pairKernel (1 / 8) (ω 1) (ω 2) - 1 / 4) *
      (pairKernel (1 / 8) (ω 1) (ω 2) - 1 / 4) =
      (1 / 2 : ℝ) * pairKernel (1 / 8) (ω 1) (ω 2) + 1 / 16 :=
    fun ω ↦ by linarith [pairKernel_sq (1 / 8) (ω 1) (ω 2)]
  simp_rw [hexp]
  have hint : Integrable (fun ω : ℕ → ℝ ↦ (1 / 2 : ℝ) * pairKernel (1 / 8) (ω 1) (ω 2))
      (Measure.infinitePi (fun _ ↦ μ₀)) :=
    Integrable.const_mul (Integrable.of_bound ((measurable_pairKernel (1 / 8)).comp
      ((measurable_coord 1).prodMk (measurable_coord 2))).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_pairKernel_le_one (1 / 8) (ω 1) (ω 2))) _
  rw [integral_add hint (integrable_const (1 / 16 : ℝ)), integral_const_mul,
    integral_pair_infinitePi (pairKernel (1 / 8)) (measurable_pairKernel (1 / 8))
      (abs_pairKernel_le_one (1 / 8)) (by decide : (1 : ℕ) ≠ 2),
    double_integral_pairKernel_μ₀ (by norm_num) (by norm_num),
    integral_const, probReal_univ, one_smul]
  norm_num

/-- At $\gamma = 0$, $s = 1/4$, $N = 2$, the Section 2.1 variance expression evaluates to
`3 / 32`. -/
theorem uniform_claimed_variance_eq :
    (1 / 2 : ℝ) * (∫ ω, Real.inhomPairCorrelationCount (fun n ↦ X₀ n ω) 0 (1 / 4) 2 ∂ℙ₀) -
      (1 / 4 : ℝ) * (2 : ℝ) *
        (ℙ₀.real {ω | Real.distInt (X₀ 1 ω - X₀ 2 ω) ≤ 1 / 8}) ^ 2 = 3 / 32 := by
  rw [uniform_mean_eq, uniform_pair_prob_eq]; norm_num

/-- Refutation of the Section 2.1 variance formula at $\gamma = 0$, $s = 1/4$, $N = 2$ for uniform
i.i.d. variables on $[0, 1]$ (`3 / 16 ≠ 3 / 32`). -/
theorem section2_variance_counterexample :
    (∫ ω, (Real.inhomPairCorrelationCount (fun n ↦ X₀ n ω) 0 (1 / 4) 2 -
      ∫ ω', Real.inhomPairCorrelationCount (fun n ↦ X₀ n ω') 0 (1 / 4) 2 ∂ℙ₀) ^ 2 ∂ℙ₀) ≠
    (1 / 2 : ℝ) * (∫ ω, Real.inhomPairCorrelationCount (fun n ↦ X₀ n ω) 0 (1 / 4) 2 ∂ℙ₀) -
      (1 / 4 : ℝ) * (2 : ℝ) * (ℙ₀.real {ω | Real.distInt (X₀ 1 ω - X₀ 2 ω) ≤ 1 / 8}) ^ 2 := by
  rw [uniform_variance_eq, uniform_claimed_variance_eq]; norm_num

/-! ### 2. Conditional expectation factorization failure (Section 2.1) -/

/-- Non-constant $L^2([0, 1])$ probability density $g(x) = 2 \cdot \mathbf{1}_{[0, 1/2]}(x)$. -/
noncomputable def stepDensity : ℝ → ℝ :=
  fun x ↦ if x ∈ Set.Icc (0 : ℝ) (1 / 2) then 2 else 0
/-- Definitional equality for `stepDensity`. -/
theorem stepDensity_def (x : ℝ) :
    stepDensity x = if x ∈ Set.Icc (0 : ℝ) (1 / 2) then 2 else 0 := rfl
/-- Nonnegativity of `stepDensity`. -/
theorem stepDensity_nonneg : ∀ x : ℝ, 0 ≤ stepDensity x := fun x ↦ by
  rw [stepDensity_def]; split_ifs <;> norm_num

private lemma measurable_stepDensity : Measurable stepDensity := by
  rw [show stepDensity = Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (2 : ℝ)) from
    funext fun x ↦ by simp [stepDensity_def, Set.indicator_apply]]
  exact measurable_const.indicator measurableSet_Icc

/-- Square-integrability of `stepDensity` on $[0, 1]$ (`MemLp stepDensity 2 μ₀`). -/
theorem memLp_stepDensity : MemLp stepDensity 2 μ₀ := by
  refine MemLp.of_bound measurable_stepDensity.aestronglyMeasurable 2 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, stepDensity_def]; split_ifs <;> norm_num

/-- Total mass $\int_0^1 \mathrm{stepDensity}(x)\,dx = 1$. -/
theorem integral_stepDensity : ∫ x in (0 : ℝ)..1, stepDensity x = 1 := by
  rw [← integral_μ₀, show stepDensity = Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (2 : ℝ))
      from funext fun x ↦ by simp [stepDensity_def, Set.indicator_apply],
    integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    measureReal_def, μ₀_def, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)),
    Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by norm_num)]; norm_num

/-- Probability measure on $\mathbb{R}$ with density `stepDensity` relative to `μ₀`. -/
noncomputable def μ₁ : Measure ℝ := μ₀.withDensity (fun x ↦ ENNReal.ofReal (stepDensity x))
/-- Definitional equality for `μ₁`. -/
theorem μ₁_def : μ₁ = μ₀.withDensity (fun x ↦ ENNReal.ofReal (stepDensity x)) := rfl
instance instIsProbabilityMeasureμ₁ : IsProbabilityMeasure μ₁ where
  measure_univ := by
    rw [μ₁_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (memLp_stepDensity.integrable one_le_two)
        (ae_of_all _ stepDensity_nonneg), integral_μ₀, integral_stepDensity, ENNReal.ofReal_one]

/-- Product probability measure for the i.i.d. coordinate process with density `stepDensity`. -/
noncomputable def ℙ₁ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ μ₁)
/-- Definitional equality for `ℙ₁`. -/
theorem ℙ₁_def : ℙ₁ = Measure.infinitePi (fun _ ↦ μ₁) := rfl
instance instIsProbabilityMeasureℙ₁ : IsProbabilityMeasure ℙ₁ := by rw [ℙ₁_def]; infer_instance

/-- Coordinate process $X_n(\omega) = \omega(n)$ on the `stepDensity` product space. -/
def X₁ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
/-- Definitional equality for `X₁`. -/
theorem X₁_def (n : ℕ) (ω : ℕ → ℝ) : X₁ n ω = ω n := rfl
/-- The coordinate variables `X₁ n` are mutually independent under `ℙ₁`. -/
theorem iIndepFun_X₁ : iIndepFun X₁ ℙ₁ := by
  rw [ℙ₁_def]; exact iIndepFun_infinitePi (X := fun _ ω ↦ ω) (fun _ ↦ measurable_id)

private lemma integral_μ₁ (φ : ℝ → ℝ) : ∫ x, φ x ∂μ₁ = ∫ x in (0 : ℝ)..1, stepDensity x * φ x := by
  rw [μ₁_def, integral_withDensity_eq_integral_toReal_smul
    (Measurable.ennreal_ofReal measurable_stepDensity) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_μ₀]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (stepDensity_nonneg x)]

private lemma integral_stepDensity_mul (φ : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, stepDensity x * φ x = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), 2 * φ x := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hcongr : Set.EqOn (fun x ↦ stepDensity x * φ x)
      (Set.indicator (Set.Ioc (0 : ℝ) (1 / 2)) (fun x ↦ 2 * φ x)) (Set.Ioc (0 : ℝ) 1) := by
    intro x hx; dsimp only; rw [Set.indicator_apply]
    split_ifs with h
    · rw [stepDensity_def]; split_ifs with h' <;> [rfl; exact absurd ⟨h.1.le, h.2⟩ h']
    · rw [stepDensity_def]; split_ifs with h' <;> [exact absurd ⟨hx.1, h'.2⟩ h; ring]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right (by norm_num))]

private noncomputable def stepCondModel (x : ℝ) : ℝ :=
  2 * (min (1 / 2 : ℝ) (x + 1 / 12) - max (0 : ℝ) (x - 1 / 12))

private lemma continuous_stepCondModel : Continuous stepCondModel := by
  unfold stepCondModel; fun_prop

private lemma stepCondExp_eq_model {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (∫ ω, Set.indicator {z : ℝ | Real.distInt z ≤ 1 / 12} (fun _ ↦ (1 : ℝ)) (x - X₁ 2 ω) ∂ℙ₁) =
      stepCondModel x := by
  let g : ℝ → ℝ := fun y ↦
    Set.indicator {z : ℝ | Real.distInt z ≤ 1 / 12} (fun _ ↦ (1 : ℝ)) (x - y)
  have hg_meas : Measurable g :=
    (measurable_const.indicator
      (measurableSet_Iic.preimage Real.continuous_distInt.measurable)).comp
      (measurable_const.sub measurable_id)
  have hmap : ℙ₁.map (fun ω : ℕ → ℝ ↦ ω 2) = μ₁ := by rw [ℙ₁_def, Measure.infinitePi_map_eval]
  have h1 : ∫ ω, g (X₁ 2 ω) ∂ℙ₁ = ∫ y, g y ∂μ₁ := by
    rw [← hmap, integral_map (measurable_coord 2).aemeasurable
      (by rw [hmap]; exact hg_meas.aestronglyMeasurable)]; rfl
  change ∫ ω, g (X₁ 2 ω) ∂ℙ₁ = stepCondModel x
  rw [h1, integral_μ₁, integral_stepDensity_mul,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  let a : ℝ := max (0 : ℝ) (x - 1 / 12); let b : ℝ := min (1 / 2 : ℝ) (x + 1 / 12)
  have hab : a ≤ b := by
    simp only [a, b, max_le_iff, le_min_iff]
    exact ⟨⟨by norm_num, by linarith [hx.1, hx.2]⟩,
      ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩⟩
  have hcongr : Set.EqOn (fun y ↦ 2 * g y)
      (Set.indicator (Set.Icc a b) (fun _ ↦ (2 : ℝ))) (Set.Ioc (0 : ℝ) (1 / 2)) := by
    intro y hy
    have hxy : x - y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hiff : Real.distInt (x - y) ≤ 1 / 12 ↔ y ∈ Set.Icc a b := by
      rw [distInt_le_iff_of_mem_Icc hxy (by norm_num)]
      simp only [Set.mem_union, Set.mem_Icc, a, b, max_le_iff, le_min_iff]
      refine ⟨?_, fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ Or.inl (Or.inr ⟨by linarith, by linarith⟩)⟩
      rintro ((h | h) | h) <;> [linarith [hx.1, hy.2, h.2];
        exact ⟨⟨hy.1.le, by linarith [h.2]⟩, ⟨hy.2, by linarith [h.1]⟩⟩;
        linarith [hx.2, hy.1, h.1]]
    simp only [g, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h1 : Real.distInt (x - y) ≤ 1 / 12
    · have h2 : y ∈ Set.Icc a b := hiff.mp h1; simp only [h1, h2, ↓reduceIte, mul_one]
    · have h2 : y ∉ Set.Icc a b := fun hy' ↦ h1 (hiff.mpr hy')
      simp only [h1, h2, ↓reduceIte, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, measureReal_def]
  have hvol : volume (Set.Ioc (0 : ℝ) (1 / 2) ∩ Set.Icc a b) = ENNReal.ofReal (b - a) :=
    le_antisymm ((measure_mono Set.inter_subset_right).trans_eq Real.volume_Icc)
      (Real.volume_Ioc.symm.trans_le (measure_mono fun y hy ↦
        ⟨⟨lt_of_le_of_lt (le_max_left _ _) hy.1, hy.2.trans (min_le_left _ _)⟩, ⟨hy.1.le, hy.2⟩⟩))
  rw [hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]; simp only [stepCondModel, a, b]; ring

private lemma stepCondExp_ae_eq_model :
    ∀ᵐ x ∂μ₁, (∫ ω, Set.indicator {z : ℝ | Real.distInt z ≤ 1 / 12} (fun _ ↦ (1 : ℝ))
      (x - X₁ 2 ω) ∂ℙ₁) = stepCondModel x := by
  have hmem : ∀ᵐ x ∂μ₁, x ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    rw [ae_iff, μ₁_def, ← Set.compl_def, withDensity_apply _ measurableSet_Icc.compl]
    rw [show (fun x : ℝ ↦ ENNReal.ofReal (stepDensity x)) =
        Set.indicator (Set.Icc (0 : ℝ) (1 / 2)) (fun _ ↦ (2 : ℝ≥0∞)) from
      funext fun x ↦ by rw [stepDensity_def, Set.indicator_apply]; split_ifs <;> simp]; simp
  exact hmem.mono fun _ hx ↦ stepCondExp_eq_model hx

private lemma integral_poly_on_Icc {a b : ℝ} (c₂ c₁ c₀ : ℝ) :
    ∫ x in a..b, (c₂ * x ^ 2 + c₁ * x + c₀) =
      ((c₂ / 3) * b ^ 3 + (c₁ / 2) * b ^ 2 + c₀ * b) -
        ((c₂ / 3) * a ^ 3 + (c₁ / 2) * a ^ 2 + c₀ * a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦
    (((hasDerivAt_pow 3 x).const_mul (c₂ / 3)).congr_deriv (by ring)).add
      (((hasDerivAt_pow 2 x).const_mul (c₁ / 2)).congr_deriv (by ring)) |>.add
      (((hasDerivAt_id x).const_mul c₀).congr_deriv (by ring)))
    ((((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).add
      continuous_const).intervalIntegrable a b)

private lemma integral_piecewise_quad_on_half (φ : ℝ → ℝ) (hφ : Continuous φ)
    (a₂ a₁ a₀ b₂ b₁ b₀ c₂ c₁ c₀ : ℝ)
    (h1 : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 12 : ℝ), φ x = a₂ * x ^ 2 + a₁ * x + a₀)
    (h2 : ∀ x ∈ Set.uIcc (1 / 12 : ℝ) (5 / 12 : ℝ), φ x = b₂ * x ^ 2 + b₁ * x + b₀)
    (h3 : ∀ x ∈ Set.uIcc (5 / 12 : ℝ) (1 / 2 : ℝ), φ x = c₂ * x ^ 2 + c₁ * x + c₀) :
    ∫ x in (0 : ℝ)..(1 / 2 : ℝ), φ x =
      (((a₂ / 3) * (1 / 12) ^ 3 + (a₁ / 2) * (1 / 12) ^ 2 + a₀ * (1 / 12)) - 0) +
      (((b₂ / 3) * (5 / 12) ^ 3 + (b₁ / 2) * (5 / 12) ^ 2 + b₀ * (5 / 12)) -
        ((b₂ / 3) * (1 / 12) ^ 3 + (b₁ / 2) * (1 / 12) ^ 2 + b₀ * (1 / 12))) +
      (((c₂ / 3) * (1 / 2) ^ 3 + (c₁ / 2) * (1 / 2) ^ 2 + c₀ * (1 / 2)) -
        ((c₂ / 3) * (5 / 12) ^ 3 + (c₁ / 2) * (5 / 12) ^ 2 + c₀ * (5 / 12))) := by
  have hint : IntervalIntegrable φ volume (0 : ℝ) (1 / 2 : ℝ) := hφ.intervalIntegrable 0 (1 / 2)
  have h12 : (1 / 12 : ℝ) ∈ Set.uIcc (0 : ℝ) (1 / 2 : ℝ) := by
    rw [Set.uIcc_of_le (by norm_num)]; norm_num
  have h512 : (5 / 12 : ℝ) ∈ Set.uIcc (1 / 12 : ℝ) (1 / 2 : ℝ) := by
    rw [Set.uIcc_of_le (by norm_num)]; norm_num
  have hs1 := (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (Set.uIcc_subset_uIcc_left h12))
    (hint.mono_set (Set.uIcc_subset_uIcc_right h12))).symm
  have hint2 := hint.mono_set (Set.uIcc_subset_uIcc_right h12)
  have hs2 := (intervalIntegral.integral_add_adjacent_intervals
    (hint2.mono_set (Set.uIcc_subset_uIcc_left h512))
    (hint2.mono_set (Set.uIcc_subset_uIcc_right h512))).symm
  rw [hs1, hs2, intervalIntegral.integral_congr h1, intervalIntegral.integral_congr h2,
    intervalIntegral.integral_congr h3, integral_poly_on_Icc, integral_poly_on_Icc,
    integral_poly_on_Icc]; ring

private lemma stepCondModel_piecewise :
    (∀ x ∈ Set.uIcc (0 : ℝ) (1 / 12 : ℝ), stepCondModel x = 2 * x + 1 / 6) ∧
    (∀ x ∈ Set.uIcc (1 / 12 : ℝ) (5 / 12 : ℝ), stepCondModel x = 1 / 3) ∧
    (∀ x ∈ Set.uIcc (5 / 12 : ℝ) (1 / 2 : ℝ), stepCondModel x = 7 / 6 - 2 * x) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    rw [Set.uIcc_of_le (by norm_num)] at hx
  · simp only [stepCondModel, min_eq_right (by linarith [hx.2] : x + 1 / 12 ≤ 1 / 2),
      max_eq_left (by linarith [hx.2] : x - 1 / 12 ≤ 0)]; ring
  · simp only [stepCondModel, min_eq_right (by linarith [hx.2] : x + 1 / 12 ≤ 1 / 2),
      max_eq_right (by linarith [hx.1] : (0 : ℝ) ≤ x - 1 / 12)]; ring
  · simp only [stepCondModel, min_eq_left (by linarith [hx.1] : (1 / 2 : ℝ) ≤ x + 1 / 12),
      max_eq_right (by linarith [hx.1] : (0 : ℝ) ≤ x - 1 / 12)]; ring

private lemma integral_eval_one_ℙ₁ {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ ω, φ (X₁ 1 ω) ∂ℙ₁ = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), 2 * φ x := by
  have hmap : ℙ₁.map (fun ω : ℕ → ℝ ↦ ω 1) = μ₁ := by rw [ℙ₁_def, Measure.infinitePi_map_eval]
  have h1 : ∫ ω, φ (X₁ 1 ω) ∂ℙ₁ = ∫ x, φ x ∂μ₁ := by
    rw [← hmap, integral_map (measurable_coord 1).aemeasurable
      (by rw [hmap]; exact hφ.aestronglyMeasurable)]; rfl
  rw [h1, integral_μ₁, integral_stepDensity_mul]

/-- Under `ℙ₁` (with `stepDensity`), the second moment $\mathbb{E}[f(X_1)^2]$ of the inner
conditional expectation equals `124 / 1296`. -/
theorem stepDensity_condExp_sq_integral :
    let f : ℝ → ℝ := fun x ↦
      ∫ ω, Set.indicator {z : ℝ | Real.distInt z ≤ 1 / 12} (fun _ ↦ (1 : ℝ)) (x - X₁ 2 ω) ∂ℙ₁
    ∫ ω, f (X₁ 1 ω) ^ 2 ∂ℙ₁ = 124 / 1296 := by
  intro f
  have hmp : MeasurePreserving (Function.eval 1) ℙ₁ μ₁ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₁) 1
  have hae : (fun ω ↦ f (X₁ 1 ω) ^ 2) =ᵐ[ℙ₁] fun ω ↦ stepCondModel (X₁ 1 ω) ^ 2 :=
    hmp.quasiMeasurePreserving.ae (stepCondExp_ae_eq_model.mono fun _ h ↦ congrArg (· ^ 2) h)
  have hcont : Continuous (fun x : ℝ ↦ stepCondModel x ^ 2) := continuous_stepCondModel.pow 2
  have hint_eq := integral_piecewise_quad_on_half (fun x : ℝ ↦ 2 * stepCondModel x ^ 2)
    (continuous_const.mul hcont) 8 (4 / 3) (1 / 18) 0 0 (2 / 9) 8 (-28 / 3) (49 / 18)
    (fun x hx ↦ by rw [stepCondModel_piecewise.1 x hx]; ring)
    (fun x hx ↦ by rw [stepCondModel_piecewise.2.1 x hx]; ring)
    (fun x hx ↦ by rw [stepCondModel_piecewise.2.2 x hx]; ring)
  calc ∫ ω, f (X₁ 1 ω) ^ 2 ∂ℙ₁
      = ∫ ω, stepCondModel (X₁ 1 ω) ^ 2 ∂ℙ₁ := integral_congr_ae hae
    _ = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), 2 * stepCondModel x ^ 2 := integral_eval_one_ℙ₁ hcont
    _ = 124 / 1296 := by rw [hint_eq]; norm_num

/-- Under `ℙ₁` (with `stepDensity`), the squared expectation $(\mathbb{E}[f(X_1)])^2$ of the
inner conditional expectation equals `121 / 1296`. -/
theorem stepDensity_condExp_integral_sq :
    let f : ℝ → ℝ := fun x ↦
      ∫ ω, Set.indicator {z : ℝ | Real.distInt z ≤ 1 / 12} (fun _ ↦ (1 : ℝ)) (x - X₁ 2 ω) ∂ℙ₁
    (∫ ω, f (X₁ 1 ω) ∂ℙ₁) ^ 2 = 121 / 1296 := by
  intro f
  have hmp : MeasurePreserving (Function.eval 1) ℙ₁ μ₁ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₁) 1
  have hae : (fun ω ↦ f (X₁ 1 ω)) =ᵐ[ℙ₁] fun ω ↦ stepCondModel (X₁ 1 ω) :=
    hmp.quasiMeasurePreserving.ae stepCondExp_ae_eq_model
  have hint_eq := integral_piecewise_quad_on_half (fun x : ℝ ↦ 2 * stepCondModel x)
    (continuous_const.mul continuous_stepCondModel) 0 4 (1 / 3) 0 0 (2 / 3) 0 (-4) (7 / 3)
    (fun x hx ↦ by rw [stepCondModel_piecewise.1 x hx]; ring)
    (fun x hx ↦ by rw [stepCondModel_piecewise.2.1 x hx]; ring)
    (fun x hx ↦ by rw [stepCondModel_piecewise.2.2 x hx]; ring)
  have hval : ∫ ω, f (X₁ 1 ω) ∂ℙ₁ = 11 / 36 := by
    calc ∫ ω, f (X₁ 1 ω) ∂ℙ₁
        = ∫ ω, stepCondModel (X₁ 1 ω) ∂ℙ₁ := integral_congr_ae hae
      _ = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), 2 * stepCondModel x :=
          integral_eval_one_ℙ₁ continuous_stepCondModel
      _ = 11 / 36 := by rw [hint_eq]; norm_num
  rw [hval]; norm_num

/-- Refutation of the Section 2.1 conditional expectation factorization
(`124 / 1296 ≠ 121 / 1296`). -/
theorem section2_factorization_counterexample :
    let f : ℝ → ℝ := fun x ↦
      ∫ ω, Set.indicator {z : ℝ | Real.distInt z ≤ 1 / 12} (fun _ ↦ (1 : ℝ)) (x - X₁ 2 ω) ∂ℙ₁
    ∫ ω, f (X₁ 1 ω) ^ 2 ∂ℙ₁ ≠ (∫ ω, f (X₁ 1 ω) ∂ℙ₁) ^ 2 := by
  intro f; rw [stepDensity_condExp_sq_integral, stepDensity_condExp_integral_sq]; norm_num

/-! ### 3. Asymptotic O(1/N) variance bound failure for g ∈ L²([0, 1]) (Section 2.1) -/

/-- Unbounded $L^2([0, 1])$ probability density
$g(x) = \frac{11}{20} x^{-9/20} \mathbf{1}_{(0, 1]}(x)$. -/
noncomputable def powerDensity : ℝ → ℝ :=
  fun x ↦ if 0 < x ∧ x ≤ 1 then (11 / 20 : ℝ) * x ^ (-(9 / 20 : ℝ)) else 0
/-- Definitional equality for `powerDensity`. -/
theorem powerDensity_def (x : ℝ) :
    powerDensity x = if 0 < x ∧ x ≤ 1 then (11 / 20 : ℝ) * x ^ (-(9 / 20 : ℝ)) else 0 := rfl
/-- Nonnegativity of `powerDensity`. -/
theorem powerDensity_nonneg : ∀ x : ℝ, 0 ≤ powerDensity x := fun x ↦ by
  rw [powerDensity_def]; split_ifs with h
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg h.1.le _)
  · exact le_rfl

private lemma measurable_powerDensity : Measurable powerDensity := by
  have hind : powerDensity = Set.indicator (Set.Ioc (0 : ℝ) 1)
      (fun x : ℝ ↦ (11 / 20 : ℝ) * Real.exp (Real.log x * (-(9 / 20 : ℝ)))) := by
    ext x; simp only [powerDensity_def, Set.indicator_apply, Set.mem_Ioc]
    split_ifs with h
    · rw [Real.rpow_def_of_pos h.1]
    · rfl
  rw [hind]; exact (measurable_const.mul
    (Real.measurable_exp.comp (Real.measurable_log.mul measurable_const))).indicator
    measurableSet_Ioc

private lemma intervalIntegral_powerDensity {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..a, powerDensity x = a ^ (11 / 20 : ℝ) := by
  have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) a,
      powerDensity x = (11 / 20 : ℝ) * x ^ (-(9 / 20 : ℝ)) := by
    intro x hx; rw [Set.uIcc_of_le ha.1] at hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos <;>
      [simp [powerDensity_def]; simp [powerDensity_def, hx_pos, hx.2.trans ha.2]]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(9 / 20))),
    show -(9 / 20 : ℝ) + 1 = 11 / 20 by norm_num, Real.zero_rpow (by norm_num)]; ring

/-- Total mass $\int_0^1 \mathrm{powerDensity}(x)\,dx = 1$. -/
theorem integral_powerDensity : ∫ x in (0 : ℝ)..1, powerDensity x = 1 := by
  rw [intervalIntegral_powerDensity ⟨zero_le_one, le_rfl⟩, Real.one_rpow]

private lemma powerDensity_sq_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    powerDensity x ^ 2 = (11 / 20 : ℝ) ^ 2 * x ^ (-(9 / 10 : ℝ)) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · simp [powerDensity_def]
  · simp only [powerDensity_def, hx_pos, hx.2, and_self, ↓reduceIte, mul_pow]
    congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1]; norm_num

private lemma integrable_powerDensity_sq : Integrable (fun x : ℝ ↦ powerDensity x ^ 2) μ₀ := by
  have h2 : Integrable (fun x : ℝ ↦ x ^ (-(9 / 10 : ℝ))) μ₀ := by
    rw [μ₀_def, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  refine (h2.const_mul ((11 / 20 : ℝ) ^ 2)).congr ?_
  rw [μ₀_def]; filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (powerDensity_sq_on_Icc hx).symm

/-- Square-integrability of `powerDensity` on $[0, 1]$ (`MemLp powerDensity 2 μ₀`). -/
theorem memLp_powerDensity : MemLp powerDensity 2 μ₀ :=
  (memLp_two_iff_integrable_sq measurable_powerDensity.aestronglyMeasurable).mpr
    integrable_powerDensity_sq

private lemma integral_powerDensity_sq_eq : ∫ x, powerDensity x ^ 2 ∂μ₀ = 121 / 40 := by
  rw [integral_μ₀, intervalIntegral.integral_congr (fun x hx ↦
      powerDensity_sq_on_Icc (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx)),
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(9 / 10))),
    show -(9 / 10 : ℝ) + 1 = 1 / 10 by norm_num, Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

/-- Probability measure on $\mathbb{R}$ with density `powerDensity` relative to `μ₀`. -/
noncomputable def μ₂ : Measure ℝ := μ₀.withDensity (fun x ↦ ENNReal.ofReal (powerDensity x))
/-- Definitional equality for `μ₂`. -/
theorem μ₂_def : μ₂ = μ₀.withDensity (fun x ↦ ENNReal.ofReal (powerDensity x)) := rfl
instance instIsProbabilityMeasureμ₂ : IsProbabilityMeasure μ₂ where
  measure_univ := by
    rw [μ₂_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (memLp_powerDensity.integrable one_le_two)
        (ae_of_all _ powerDensity_nonneg), integral_μ₀, integral_powerDensity, ENNReal.ofReal_one]

/-- Product probability measure for the i.i.d. coordinate process with density `powerDensity`. -/
noncomputable def ℙ₂ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ ↦ μ₂)
/-- Definitional equality for `ℙ₂`. -/
theorem ℙ₂_def : ℙ₂ = Measure.infinitePi (fun _ ↦ μ₂) := rfl
instance instIsProbabilityMeasureℙ₂ : IsProbabilityMeasure ℙ₂ := by rw [ℙ₂_def]; infer_instance

/-- Coordinate process $X_n(\omega) = \omega(n)$ on the `powerDensity` product space. -/
def X₂ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
/-- Definitional equality for `X₂`. -/
theorem X₂_def (n : ℕ) (ω : ℕ → ℝ) : X₂ n ω = ω n := rfl
/-- The coordinate variables `X₂ n` are mutually independent under `ℙ₂`. -/
theorem iIndepFun_X₂ : iIndepFun X₂ ℙ₂ := by
  rw [ℙ₂_def]; exact iIndepFun_infinitePi (X := fun _ ω ↦ ω) (fun _ ↦ measurable_id)

/-- Variance of the homogeneous pair-correlation counting function at scale $s = 1/4$ and
truncation $N$ under the `powerDensity` i.i.d. law `ℙ₂`. -/
noncomputable def V (N : ℕ) : ℝ :=
  ∫ ω, (Real.inhomPairCorrelationCount (fun n ↦ X₂ n ω) 0 (1 / 4) N -
    ∫ ω', Real.inhomPairCorrelationCount (fun n ↦ X₂ n ω') 0 (1 / 4) N ∂ℙ₂) ^ 2 ∂ℙ₂

/-- Definitional equality for `V`. -/
theorem V_def (N : ℕ) :
    V N = ∫ ω, (Real.inhomPairCorrelationCount (fun n ↦ X₂ n ω) 0 (1 / 4) N -
      ∫ ω', Real.inhomPairCorrelationCount (fun n ↦ X₂ n ω') 0 (1 / 4) N ∂ℙ₂) ^ 2 ∂ℙ₂ := rfl

private lemma integral_μ₂ (φ : ℝ → ℝ) : ∫ x, φ x ∂μ₂ = ∫ x, powerDensity x * φ x ∂μ₀ := by
  rw [μ₂_def, integral_withDensity_eq_integral_toReal_smul
    (Measurable.ennreal_ofReal measurable_powerDensity) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (powerDensity_nonneg x)])

private lemma measureReal_Ioc_μ₂ {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    μ₂.real (Set.Ioc (0 : ℝ) r) = r ^ (11 / 20 : ℝ) := by
  rw [← integral_indicator_one measurableSet_Ioc, integral_μ₂, integral_μ₀]
  change ∫ x in (0 : ℝ)..1,
    powerDensity x * Set.indicator (Set.Ioc (0 : ℝ) r) (fun _ ↦ (1 : ℝ)) x = r ^ (11 / 20 : ℝ)
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ powerDensity x * Set.indicator (Set.Ioc (0 : ℝ) r) (fun _ ↦ (1 : ℝ)) x)
      (Set.indicator (Set.Ioc (0 : ℝ) r) powerDensity) (Set.Ioc (0 : ℝ) 1) := fun x _ ↦ by
    dsimp only; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hr.2),
    ← intervalIntegral.integral_of_le hr.1.le]
  exact intervalIntegral_powerDensity ⟨hr.1.le, hr.2⟩

private lemma integral_pairKernel_μ₂_ge {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) r) : r ^ (11 / 20 : ℝ) ≤ ∫ y, pairKernel r x y ∂μ₂ := by
  have hle : ∀ y : ℝ,
      Set.indicator (Set.Ioc (0 : ℝ) r) (fun _ ↦ (1 : ℝ)) y ≤ pairKernel r x y := fun y ↦ by
    rw [Set.indicator_apply]; split_ifs with hy
    · have habs : |x - y| ≤ r :=
        abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
      simp [pairKernel, (Real.distInt_le_abs_sub_int (x - y) 0).trans (by simpa using habs)]
    · exact pairKernel_nonneg r x y
  rw [← measureReal_Ioc_μ₂ hr, ← integral_indicator_one measurableSet_Ioc]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc)
    (integrable_pairKernel_row r x) hle

private lemma integral_sq_pairKernel_μ₂_ge {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    r ^ (33 / 20 : ℝ) ≤ ∫ x, (∫ y, pairKernel r x y ∂μ₂) ^ 2 ∂μ₂ := by
  let f : ℝ → ℝ := fun x ↦ ∫ y, pairKernel r x y ∂μ₂
  have hle : ∀ x : ℝ,
      Set.indicator (Set.Ioc (0 : ℝ) r) (fun _ ↦ (r ^ (11 / 20 : ℝ)) ^ 2) x ≤ f x ^ 2 := fun x ↦ by
    rw [Set.indicator_apply]; split_ifs with hx
    · have h1 : 0 ≤ r ^ (11 / 20 : ℝ) := Real.rpow_nonneg hr.1.le _
      have h2 : r ^ (11 / 20 : ℝ) ≤ f x := integral_pairKernel_μ₂_ge hr hx; nlinarith
    · exact sq_nonneg _
  have hmono := integral_mono ((integrable_const _).indicator measurableSet_Ioc : Integrable _ μ₂)
    (integrable_sq_pairKernel_marginal r) hle
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    measureReal_Ioc_μ₂ hr] at hmono
  have hrpow : r ^ (11 / 20 : ℝ) * (r ^ (11 / 20 : ℝ)) ^ 2 = r ^ (33 / 20 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.1.le, ← Real.rpow_add hr.1]; norm_num
  rwa [hrpow] at hmono

private lemma half_sq_pairKernel_μ₀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) :
    let G : ℝ × ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (powerDensity u.1 ^ 2 * pairKernel r u.1 u.2)
    Integrable G (μ₀.prod μ₀) ∧ ∫ u, G u ∂(μ₀.prod μ₀) = r * (121 / 40) := by
  intro G
  have hG_int : Integrable G (μ₀.prod μ₀) := by
    refine Integrable.mono' ((integrable_powerDensity_sq.comp_fst (ν := μ₀)).const_mul (1 / 2))
      (measurable_const.mul ((measurable_powerDensity.comp measurable_fst |>.pow_const 2).mul
        (measurable_pairKernel r))).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    have hk_nn := pairKernel_nonneg r u.1 u.2
    have hk_le : pairKernel r u.1 u.2 ≤ 1 := (abs_le.mp (abs_pairKernel_le_one r u.1 u.2)).2
    dsimp only [G]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (powerDensity u.1)]
  refine ⟨hG_int, ?_⟩; rw [integral_prod G hG_int]
  simp_rw [fun x : ℝ ↦ show ∫ y, G (x, y) ∂μ₀ =
      (1 / 2 : ℝ) * (powerDensity x ^ 2 * ∫ y, pairKernel r x y ∂μ₀)
    by simp only [G]; rw [integral_const_mul, integral_const_mul]]
  have hae : (fun x : ℝ ↦ (1 / 2 : ℝ) * (powerDensity x ^ 2 * ∫ y, pairKernel r x y ∂μ₀)) =ᵐ[μ₀]
      (fun x : ℝ ↦ r * powerDensity x ^ 2) := by
    rw [μ₀_def]; filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [← μ₀_def, integral_pairKernel_μ₀ hr0 hr1 hx]; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_powerDensity_sq_eq]

private lemma double_integral_pairKernel_μ₂_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1 / 2) :
    ∫ x, (∫ y, pairKernel r x y ∂μ₂) ∂μ₂ ≤ 7 * r := by
  simp_rw [fun x : ℝ ↦ integral_μ₂ (fun y ↦ pairKernel r x y)]; rw [integral_μ₂]
  have hrewrite : ∫ x, powerDensity x * ∫ y, powerDensity y * pairKernel r x y ∂μ₀ ∂μ₀ =
      ∫ x, (∫ y, powerDensity x * (powerDensity y * pairKernel r x y) ∂μ₀) ∂μ₀ :=
    integral_congr_ae (ae_of_all _ fun x ↦ (integral_const_mul _ _).symm)
  rw [hrewrite]
  let H : ℝ × ℝ → ℝ := fun u ↦ powerDensity u.1 * (powerDensity u.2 * pairKernel r u.1 u.2)
  let G₁ : ℝ × ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (powerDensity u.1 ^ 2 * pairKernel r u.1 u.2)
  let G₂ : ℝ × ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (powerDensity u.2 ^ 2 * pairKernel r u.1 u.2)
  obtain ⟨hG₁_int, hG₁_val⟩ := half_sq_pairKernel_μ₀ hr0 hr1
  have hG₁_int' : Integrable G₁ (μ₀.prod μ₀) := hG₁_int
  have hG₁_val' : ∫ u, G₁ u ∂(μ₀.prod μ₀) = r * (121 / 40) := hG₁_val
  have hG₂_eq : G₂ = fun u : ℝ × ℝ ↦ G₁ (Prod.swap u) := funext fun u ↦ by
    simp only [G₁, G₂, Prod.fst_swap, Prod.snd_swap]; rw [pairKernel_symm r u.2 u.1]
  have hG₁_map : Integrable G₁ ((μ₀.prod μ₀).map Prod.swap) := by
    rw [Measure.prod_swap]; exact hG₁_int'
  have hG₂_int : Integrable G₂ (μ₀.prod μ₀) := hG₂_eq ▸ hG₁_map.comp_measurable measurable_swap
  have hG₂_val : ∫ u, G₂ u ∂(μ₀.prod μ₀) = r * (121 / 40) := by
    rw [hG₂_eq, ← integral_map measurable_swap.aemeasurable
      (by rw [Measure.prod_swap]; exact hG₁_int'.aestronglyMeasurable), Measure.prod_swap, hG₁_val']
  have hH_le : ∀ u : ℝ × ℝ, H u ≤ G₁ u + G₂ u := fun u ↦ by
    have h2ab := two_mul_le_add_sq (powerDensity u.1) (powerDensity u.2)
    have hk_nn := pairKernel_nonneg r u.1 u.2; simp only [H, G₁, G₂]; nlinarith
  have hH_int : Integrable H (μ₀.prod μ₀) := Integrable.mono' (hG₁_int'.add hG₂_int)
    ((measurable_powerDensity.comp measurable_fst).mul
      ((measurable_powerDensity.comp measurable_snd).mul
        (measurable_pairKernel r))).aestronglyMeasurable
    (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (powerDensity_nonneg u.1)
        (mul_nonneg (powerDensity_nonneg u.2) (pairKernel_nonneg r u.1 u.2)))]; exact hH_le u)
  rw [← integral_prod H hH_int]
  have hmono := integral_mono hH_int (hG₁_int'.add hG₂_int) hH_le
  rw [integral_add' hG₁_int' hG₂_int, hG₁_val', hG₂_val] at hmono; linarith

/-- Failure of the asymptotic $O(1/N)$ variance bound for
$g = \mathrm{powerDensity} \in L^2([0, 1])$ at $\gamma = 0$ and $s = 1/4$: no $C \in \mathbb{R}$
satisfies $V(N) \le C / N$ for all $N \ge 1$. -/
theorem section2_asymptotic_variance_counterexample :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → V N ≤ C / (N : ℝ) := by
  rintro ⟨C, hC⟩
  let c₀ : ℝ := (1 / 4 : ℝ) * (4 : ℝ) ^ (-(33 / 20 : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  have htend : Filter.Tendsto (fun N : ℕ ↦ c₀ * (N : ℝ) ^ (7 / 20 : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc₀_pos
      ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend (C + 4))
  set N : ℕ := max N₀ 4
  have hN1 : 1 ≤ N := le_trans (by omega : 1 ≤ 4) (le_max_right N₀ 4)
  have hN2 : 2 ≤ N := le_trans (by omega : 2 ≤ 4) (le_max_right N₀ 4)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 4
  let r : ℝ := (1 / 4 : ℝ) / (N : ℝ)
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 / 2 := by dsimp [r]; rw [div_lt_iff₀ hN_pos]; linarith
  let m₁ : ℝ := ∫ x, (∫ y, pairKernel r x y ∂μ₂) ∂μ₂
  have hm₁_nn : 0 ≤ m₁ := integral_nonneg fun x ↦ integral_nonneg fun y ↦ pairKernel_nonneg r x y
  have hm₁_sq : m₁ ^ 2 ≤ 4 / (N : ℝ) ^ 2 := by
    have h7 : 7 * r ≤ 2 / (N : ℝ) := by
      dsimp [r]; rw [mul_div_assoc', div_le_div_iff_of_pos_right hN_pos]; norm_num
    have h1 := (double_integral_pairKernel_μ₂_le hr0.le hr1).trans h7
    calc m₁ ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := sq_le_sq' (by linarith) h1
      _ = 4 / (N : ℝ) ^ 2 := by ring
  have hshared_eq : ∫ x, (∫ y, pairKernel r x y ∂μ₂ - m₁) ^ 2 ∂μ₂ =
      ∫ x, (∫ y, pairKernel r x y ∂μ₂) ^ 2 ∂μ₂ - m₁ ^ 2 := by
    let f : ℝ → ℝ := fun x ↦ ∫ y, pairKernel r x y ∂μ₂
    have hf_int := integrable_pairKernel_marginal (μ := μ₂) r
    have hf_sq := integrable_sq_pairKernel_marginal (μ := μ₂) r
    have hlin : Integrable (fun x ↦ 2 * m₁ * f x - m₁ ^ 2) μ₂ :=
      (hf_int.const_mul (2 * m₁)).sub (integrable_const (m₁ ^ 2))
    have hexp : (fun x ↦ (∫ y, pairKernel r x y ∂μ₂ - m₁) ^ 2) =
        fun x ↦ f x ^ 2 - (2 * m₁ * f x - m₁ ^ 2) := funext fun x ↦ by dsimp [f]; ring
    rw [hexp, integral_sub hf_sq hlin,
      integral_sub (hf_int.const_mul (2 * m₁)) (integrable_const (m₁ ^ 2)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change ∫ x, f x ^ 2 ∂μ₂ - (2 * m₁ * m₁ - m₁ ^ 2) = ∫ x, f x ^ 2 ∂μ₂ - m₁ ^ 2; ring
  have hshared_ge : r ^ (33 / 20 : ℝ) - 4 / (N : ℝ) ^ 2 ≤
      ∫ x, (∫ y, pairKernel r x y ∂μ₂ - m₁) ^ 2 ∂μ₂ := by
    rw [hshared_eq]; exact sub_le_sub (integral_sq_pairKernel_μ₂_ge ⟨hr0, by linarith⟩) hm₁_sq
  have hV_ge : ((N * ((N - 1) * (N - 2)) : ℕ) : ℝ) / (N : ℝ) ^ 2 *
      ∫ x, (∫ y, pairKernel r x y ∂μ₂ - m₁) ^ 2 ∂μ₂ ≤ V N := by
    rw [V_def, ℙ₂_def]; exact variance_pairCorrelationCount_zero_ge (μ := μ₂) (1 / 4) N
  have hpref : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤
      (N : ℝ) * (((N * ((N - 1) * (N - 2)) : ℕ) : ℝ) / (N : ℝ) ^ 2) := by
    have hcast : ((N * ((N - 1) * (N - 2)) : ℕ) : ℝ) =
        (N : ℝ) * (((N : ℝ) - 1) * ((N : ℝ) - 2)) := by zify [hN1, hN2]
    rw [hcast]; have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hsimp : (N : ℝ) * ((N : ℝ) * (((N : ℝ) - 1) * ((N : ℝ) - 2)) / (N : ℝ) ^ 2) =
        ((N : ℝ) - 1) * ((N : ℝ) - 2) := by field_simp
    rw [hsimp]; nlinarith
  have hNV_ge1 : (1 / 4 : ℝ) * (N : ℝ) ^ 2 * (r ^ (33 / 20 : ℝ) - 4 / (N : ℝ) ^ 2) ≤
      (N : ℝ) * V N := by
    have hshared_nn : 0 ≤ ∫ x, (∫ y, pairKernel r x y ∂μ₂ - m₁) ^ 2 ∂μ₂ :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hmid : (1 / 4 : ℝ) * (N : ℝ) ^ 2 * (r ^ (33 / 20 : ℝ) - 4 / (N : ℝ) ^ 2) ≤
        (N : ℝ) * (((N * ((N - 1) * (N - 2)) : ℕ) : ℝ) / (N : ℝ) ^ 2) *
          ∫ x, (∫ y, pairKernel r x y ∂μ₂ - m₁) ^ 2 ∂μ₂ := by
      rcases le_total 0 (r ^ (33 / 20 : ℝ) - 4 / (N : ℝ) ^ 2) with hpos | hneg
      · exact (mul_le_mul_of_nonneg_right hpref hpos).trans
          (mul_le_mul_of_nonneg_left hshared_ge (by positivity))
      · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans
          (mul_nonneg (by positivity) hshared_nn)
    exact hmid.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hV_ge hN_pos.le)
  have hrpow_id : (1 / 4 : ℝ) * (N : ℝ) ^ 2 * r ^ (33 / 20 : ℝ) = c₀ * (N : ℝ) ^ (7 / 20 : ℝ) := by
    rw [show r = (4 : ℝ)⁻¹ * (N : ℝ)⁻¹ by dsimp [r]; ring,
      Real.mul_rpow (by norm_num) (inv_nonneg.mpr hN_pos.le), Real.inv_rpow (by norm_num),
      Real.inv_rpow hN_pos.le, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hN_pos.le,
      (Real.rpow_natCast (N : ℝ) 2).symm]
    calc (1 / 4 : ℝ) * (N : ℝ) ^ (2 : ℝ) *
          ((4 : ℝ) ^ (-(33 / 20 : ℝ)) * (N : ℝ) ^ (-(33 / 20 : ℝ)))
        = c₀ * ((N : ℝ) ^ (2 : ℝ) * (N : ℝ) ^ (-(33 / 20 : ℝ))) := by dsimp [c₀]; ring
      _ = c₀ * (N : ℝ) ^ (7 / 20 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hconst_id : (1 / 4 : ℝ) * (N : ℝ) ^ 2 * (4 / (N : ℝ) ^ 2) = 1 := by field_simp
  have hNV_le : (N : ℝ) * V N ≤ C := by
    have hle := hC N hN1; rwa [le_div_iff₀ hN_pos, mul_comm] at hle
  have hbound : c₀ * (N : ℝ) ^ (7 / 20 : ℝ) - 1 ≤ C := by
    calc c₀ * (N : ℝ) ^ (7 / 20 : ℝ) - 1
        = (1 / 4 : ℝ) * (N : ℝ) ^ 2 * (r ^ (33 / 20 : ℝ) - 4 / (N : ℝ) ^ 2) := by
          rw [mul_sub, hrpow_id, hconst_id]
      _ ≤ (N : ℝ) * V N := hNV_ge1
      _ ≤ C := hNV_le
  linarith [hN₀ N (le_max_left N₀ 4)]

/-! ### 4. Density nonnegativity gap for 0 < γ < 1/2 (Section 2.2) -/

/-- At $\gamma = 1/3$ and $\delta = 3/10$, we have $0 < \gamma < 1/2$, $0 < \delta < \gamma$, and
$\delta < 1 - 2\gamma$, yet $(1 - 2\sqrt{\delta})/(\gamma - \delta) < 0$. -/
theorem section2_delta_counterexample :
    let γ : ℝ := 1 / 3; let δ : ℝ := 3 / 10
    0 < γ ∧ γ < 1 / 2 ∧ 0 < δ ∧ δ < γ ∧ δ < 1 - 2 * γ ∧
      (1 - 2 * Real.sqrt δ) / (γ - δ) < 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hsqrt : (1 / 2 : ℝ) < Real.sqrt (3 / 10) := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact div_neg_of_neg_of_pos (by linarith) (by norm_num)

/-- On the interval $[3/10, 1/3)$ of length $1/30 > 0$, the piecewise function from Section 2.2
for $\gamma = 1/3$ and $\delta = 3/10$ takes strictly negative values. -/
theorem section2_delta_density_neg_on_Ico :
    let γ : ℝ := 1 / 3; let δ : ℝ := 3 / 10
    let g : ℝ → ℝ := fun x ↦
      if x ∈ Set.Ico 0 δ ∪ Set.Ico γ (γ + δ) then 1 / Real.sqrt δ
      else if x ∈ Set.Ico δ γ then (1 - 2 * Real.sqrt δ) / (γ - δ) else 0
    ∀ x ∈ Set.Ico δ γ, g x < 0 := by
  intro γ δ g x hx
  have hnot : x ∉ Set.Ico 0 δ ∪ Set.Ico γ (γ + δ) := by
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;>
      [exact absurd h (not_lt.mpr hx.1); exact absurd hx.2 (not_lt.mpr h)]
  dsimp only [g]; split_ifs; exact section2_delta_counterexample.2.2.2.2.2

/-! ### 5. Non-vanishing finite-N pair correlation count at γ = 1/3 (Section 3) -/

/-- At $\gamma = 1/3$ and any $i \ge 4$ ($\varepsilon = 2^{-i}$), setting $y_1 = 0$ and
$z_1 = \gamma + y_1 + \frac{1}{3 \cdot 2^0} = 2/3$ yields $\|y_1 - z_1 - \gamma\| = \|-1\| = 0$,
so every sequence $(x_n)$ containing both $y_1$ and $z_1$ in its first $M$ terms has
$R_2(x, 1/3, s, M) > 0$ for all $s \ge 0$. -/
theorem section3_positive_pair_count_at_one_third {i : ℕ} (hi : 4 ≤ i) :
    let γ : ℝ := 1 / 3; let ε : ℝ := (2 : ℝ)⁻¹ ^ i; let y₁ : ℝ := 0
    let z₁ : ℝ := γ + y₁ + 1 / (3 * (2 : ℝ) ^ 0)
    0 < ε ∧ ε < min ((1 / 2 : ℝ) * (1 / 2 - γ)) γ ∧
      z₁ = 2 / 3 ∧ Real.distInt (y₁ - z₁ - γ) = 0 ∧
      ∀ (x : ℕ → ℝ) (M : ℕ), (∃ m ∈ Finset.Icc 1 M, x m = y₁) →
        (∃ n ∈ Finset.Icc 1 M, x n = z₁) →
        ∀ s : ℝ, 0 ≤ s → 0 < Real.inhomPairCorrelationCount x γ s M := by
  intro γ ε y₁ z₁
  have hε_pos : 0 < ε := by positivity
  have hε_pow : ε ≤ (2 : ℝ)⁻¹ ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
  have hε_lt : ε < min ((1 / 2 : ℝ) * (1 / 2 - γ)) γ := by
    rw [show min ((1 / 2 : ℝ) * (1 / 2 - γ)) γ = 1 / 12 by dsimp [γ]; norm_num]; linarith
  have hz₁ : z₁ = 2 / 3 := by dsimp [z₁, γ, y₁]; norm_num
  have hdist : Real.distInt (y₁ - z₁ - γ) = 0 := by
    rw [hz₁, show y₁ - (2 / 3 : ℝ) - γ = ((-1 : ℤ) : ℝ) by dsimp [y₁, γ]; norm_num,
      Real.distInt_intCast]
  refine ⟨hε_pos, hε_lt, hz₁, hdist, fun x M ⟨m, hm, hxm⟩ ⟨n, hn, hxn⟩ s hs ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr ((Finset.mem_Icc.mp hm).1.trans (Finset.mem_Icc.mp hm).2)
  have hmn : m ≠ n := fun heq ↦ by
    rw [heq, hxn, hz₁] at hxm; dsimp [y₁] at hxm; norm_num at hxm
  have hmem : (m, n) ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p : ℕ × ℕ ↦
      p.1 ≠ p.2 ∧ Real.distInt (x p.1 - x p.2 - γ) ≤ s / (M : ℝ) := by
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hm, hn⟩, hmn, by rw [hxm, hxn, hdist]; exact div_nonneg hs hM_pos.le⟩
  rw [Real.inhomPairCorrelationCount_def]
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(m, n), hmem⟩)) hM_pos

/-- Concrete witness sequence demonstrating that `section3_positive_pair_count_at_one_third`
is non-vacuous for every truncation $M \ge 2$ and every scale $s \ge 0$. -/
theorem section3_positive_pair_count_witness (M : ℕ) (hM : 2 ≤ M) (s : ℝ) (hs : 0 ≤ s) :
    0 < Real.inhomPairCorrelationCount (fun n ↦ if n = 1 then 0 else 2 / 3) (1 / 3) s M := by
  have hmain := (section3_positive_pair_count_at_one_third (i := 4) le_rfl).2.2.2.2
  refine hmain (fun n ↦ if n = 1 then 0 else 2 / 3) M
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩ ?_ s hs
  refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, hM⟩, ?_⟩
  rw [← (by norm_num : (2 / 3 : ℝ) = 1 / 3 + 0 + 1 / (3 * (2 : ℝ) ^ 0))]; simp

end Papers.arxiv_2404_16542
