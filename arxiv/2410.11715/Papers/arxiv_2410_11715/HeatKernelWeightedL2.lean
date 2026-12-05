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

public import Papers.arxiv_2410_11715.IntegralMaxPrinciple
public import Papers.arxiv_2410_11715.MeanValueInequality

/-!
# Faber-Krahn Weighted $\ell^2$-Heat Kernel Estimates and Davies-Pang Semigroup Splitting

This module formalizes the conclusion of Section 5 and Subsection 6.1 of Christian Rose,
*Gaussian upper heat kernel bounds and Faber-Krahn inequalities on graphs* (`arXiv:2410.11715v1`),
combining the De Giorgi-Grigor'yan mean value inequality with the discrete integral maximum
principle to establish truncated and full weighted $\ell^2$-heat kernel bounds together with
Davies' semigroup Cauchy-Schwarz splitting estimate, under standard Lean axioms.

## Main declarations

- **Truncated and full weighted $\ell^2$-heat kernel estimates**:
  `Papers.arxiv_2410_11715.jumpSize_pos_of_ball_faberKrahn`,
  `Papers.arxiv_2410_11715.tsum_heatKernel_sq_exp_truncDist_le_of_faberKrahn`,
  `Papers.arxiv_2410_11715.exists_tsum_heatKernel_sq_exp_truncDist_le_of_faberKrahn`,
  `Papers.arxiv_2410_11715.integratedHeatConst`,
  `Papers.arxiv_2410_11715.integratedHeatConst_pos`,
  `Papers.arxiv_2410_11715.integratedHeatConst_eq_zero_of_le`,
  `Papers.arxiv_2410_11715.heatKernelWeightedNormSq_le_of_faberKrahn`,
  `Papers.arxiv_2410_11715.exists_heatKernelWeightedNormSq_le_of_faberKrahn`.
- **Semigroup Cauchy-Schwarz splitting and Davies' optimal rate**:
  `Papers.arxiv_2410_11715.etaOpt`,
  `Papers.arxiv_2410_11715.etaOpt_nonneg`,
  `Papers.arxiv_2410_11715.minimalHeatKernel_le_sqrt_weightedNormSq_mul_exp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.11715v1`), end of Section 5
(`main.tex:1880–1973`) and Section 6.1
(`main.tex:1978–2086`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Section 5 (Conclusion): Faber-Krahn Weighted $\ell^2$-Norm Estimates -/

section WeightedL2Estimates

variable {X : Type*}

/-- Positivity of `jumpSize b ρ` from a relative Faber-Krahn inequality on a single closed ball
$B_o(R)$ with $a > 0$ and $R \ge 0$. -/
theorem jumpSize_pos_of_ball_faberKrahn {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {a n R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hFK : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ o R →
      a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U) :
    0 < jumpSize b ρ := by
  have hsub : ({o} : Set X) ⊆ intrinsicBall ρ o R :=
    Set.singleton_subset_iff.mpr (self_mem_intrinsicBall hG.isPseudometric o hR)
  have hfk := hFK {o} (Set.singleton_nonempty o) hsub
  rw [subsetMeasure_singleton, dirichletEigenvalue_singleton hG.hb hG.hm] at hfk
  have hpos : 0 < a * (m o) ^ (-(2 / n)) := mul_pos ha (Real.rpow_pos_of_pos (hG.hm o) _)
  have hdeg_pos : 0 < weightedDegree b o :=
    (div_pos_iff_of_pos_right (hG.hm o)).mp (hpos.trans_le hfk)
  by_contra hS_le
  push Not at hS_le
  have hdeg_zero : weightedDegree b o = 0 := by
    rw [weightedDegree_def]
    refine (tsum_congr fun y ↦ ?_).trans tsum_zero
    rcases eq_or_lt_of_le (hG.hb.nonneg o y) with hb0 | hbpos
    · exact hb0.symm
    · exfalso
      have hne : o ≠ y := fun h ↦ by subst h; linarith [hG.hb.diag o]
      exact not_lt_of_ge hS_le
        (lt_of_lt_of_le (ρ_pos_of_ne hG hne) (le_jumpSize_of_pos_weight hG.hjump hbpos))
  linarith

/-- **Truncated Weighted $\ell^2$-Heat Kernel Bound from Faber-Krahn**: if $a, n > 0$,
$R \ge 288 S$, and $\lambda(U) \ge a \, m(U)^{-2 / n}$ holds for all nonempty $U \subseteq B_o(R)$,
then for all $T > 0$ and $\eta \in \mathbb{R}$,
$\sum_{z \in X} m(z) p_T(o, z)^2 e^{2 \eta (\rho(o, z) - R)_+ - 2 T h(S, \eta)} \le
C_{n, S} \bigl[1 \vee \frac{a^{n / 2}}{m(o)}\bigr]^{\theta(S, n, R)}
\frac{a^{-n / 2}}{(T \wedge R^2)^{n / 2}}$. -/
theorem tsum_heatKernel_sq_exp_truncDist_le_of_faberKrahn {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {a n R T : ℝ}
    (ha : 0 < a) (hn : 0 < n) (hR : 288 * jumpSize b ρ ≤ R) (hT : 0 < T) (η : ℝ)
    (hFK : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ o R →
      a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U) :
    (∑' z, m z * (minimalHeatKernel b m T o z) ^ 2 *
      Real.exp (2 * η * truncDist ρ o R z - 2 * T * eikonalRate (jumpSize b ρ) η)) ≤
      mvConst n (jumpSize b ρ) *
        (max 1 (a ^ (n / 2) / m o)) ^ (theta (jumpSize b ρ) n R) *
        (a ^ (-(n / 2)) / (min T (R ^ 2)) ^ (n / 2)) := by
  let S := jumpSize b ρ
  have hR_nn : 0 ≤ R := (mul_nonneg (by norm_num) (jumpSize_nonneg b ρ)).trans hR
  have hS_pos : 0 < S := jumpSize_pos_of_ball_faberKrahn hG o ha hR_nn hFK
  have hR_pos : 0 < R := by dsimp [S] at hS_pos hR; linarith
  let τ := min T (R ^ 2)
  have hτ_pos : 0 < τ := lt_min hT (sq_pos_of_pos hR_pos)
  have hτ_le_T : τ ≤ T := min_le_left _ _
  have hτ_le_R2 : τ ≤ R ^ 2 := min_le_right _ _
  have hanti := antitoneOn_truncWeightNormSq hG hR_nn o η
    (Set.mem_Ici.mpr hτ_pos.le) (Set.mem_Ici.mpr hT.le) hτ_le_T
  dsimp only at hanti
  let σ := mvConst n S * (max 1 (a ^ (n / 2) / m o)) ^ (theta S n R) *
    (1 / (a ^ (n / 2) * τ ^ (n / 2 + 1)))
  have hmv : ∀ u : ℝ → X → ℝ, (∀ t ∈ Set.Icc 0 τ, ∀ x, 0 ≤ u t x) →
      IsHeatSubsolutionOn b m 0 τ (intrinsicBall ρ o R) u →
      (u τ o) ^ 2 ≤ σ * ∫ t in (0 : ℝ)..τ, ∑ z ∈ ballFinset hG o R, m z * (u t z) ^ 2 := by
    intro u hu_nn hu_sub
    have hmvi := mean_value_inequality_Icc hG o ha hn hR hτ_pos hFK hu_nn hu_sub
    rwa [min_eq_left hτ_le_R2] at hmvi
  have hmul := tsum_heatKernel_sq_exp_truncDist_le_mul_time hG hR_nn hτ_pos.le o η hmv
  have hσ_eq : σ * τ = mvConst n S * (max 1 (a ^ (n / 2) / m o)) ^ (theta S n R) *
      (a ^ (-(n / 2)) / τ ^ (n / 2)) := by
    dsimp only [σ]
    have hτ_pow : τ ^ (n / 2 + 1) = τ ^ (n / 2) * τ := by
      rw [Real.rpow_add hτ_pos, Real.rpow_one]
    rw [hτ_pow, Real.rpow_neg ha.le]
    have ha_ne : a ^ (n / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
    have hτ_ne : τ ^ (n / 2) ≠ 0 := (Real.rpow_pos_of_pos hτ_pos _).ne'
    field_simp [ha_ne, hτ_ne, hτ_pos.ne']
  exact hanti.trans (hmul.trans_eq hσ_eq)

/-- Existential form of the truncated weighted $\ell^2$-heat kernel bound from a ball Faber-Krahn
inequality, exhibiting a constant $C = C(n, S) > 0$. -/
theorem exists_tsum_heatKernel_sq_exp_truncDist_le_of_faberKrahn (n S : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type*} {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ},
        IsIntrinsicPathMetric b m ρ → jumpSize b ρ = S →
        ∀ (o : X) {a R T : ℝ} (η : ℝ),
          0 < a → 0 < n → 288 * S ≤ R → 0 < T →
          (∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ o R →
            a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U) →
          (∑' z, m z * (minimalHeatKernel b m T o z) ^ 2 *
            Real.exp (2 * η * truncDist ρ o R z - 2 * T * eikonalRate S η)) ≤
            C * (max 1 (a ^ (n / 2) / m o)) ^ (theta S n R) *
              (a ^ (-(n / 2)) / (min T (R ^ 2)) ^ (n / 2)) :=
  ⟨mvConst n S, mvConst_pos n S,
    fun {X b m ρ} hG hS o {a R T} η ha hn hR hT hFK ↦ by
      subst hS
      exact tsum_heatKernel_sq_exp_truncDist_le_of_faberKrahn hG o ha hn hR hT η hFK⟩

/-- Explicit positive constant
$C_{n, S} = \max\bigl((288 (0 \vee S))^n,\, \mathrm{mvConst}(n, S)\bigr)$ for the integrated
weighted $\ell^2$-heat kernel bound. -/
@[expose] noncomputable def integratedHeatConst (n S : ℝ) : ℝ :=
  max ((288 * max 0 S) ^ n) (mvConst n S)

lemma integratedHeatConst_def (n S : ℝ) :
    integratedHeatConst n S = max ((288 * max 0 S) ^ n) (mvConst n S) := rfl

/-- Strict positivity of `integratedHeatConst n S` for all $n, S \in \mathbb{R}$. -/
theorem integratedHeatConst_pos (n S : ℝ) : 0 < integratedHeatConst n S :=
  (mvConst_pos n S).trans_le (le_max_right _ _)

/-- For small jump sizes $0 \le S \le 1 / 288$ and $n \ge 0$, `integratedHeatConst n S` coincides
with its $S = 0$ value. -/
theorem integratedHeatConst_eq_zero_of_le {n S : ℝ} (hn : 0 ≤ n) (hS0 : 0 ≤ S)
    (hS1 : S ≤ 1 / 288) : integratedHeatConst n S = integratedHeatConst n 0 := by
  have hS_le1 : S ≤ 1 := hS1.trans (by norm_num)
  have hmv_eq : mvConst n S = mvConst n 0 := by
    rw [mvConst_def, mvConst_def, max_eq_left hS_le1, max_eq_left zero_le_one]
  have hmv_ge1 : 1 ≤ mvConst n 0 := by
    rw [mvConst_def, max_eq_left zero_le_one, Real.one_rpow, one_mul]
    exact Real.one_le_rpow one_le_two (by positivity)
  have h288_le1 : (288 * max 0 S) ^ n ≤ 1 := by
    rw [max_eq_right hS0]
    exact Real.rpow_le_one (by positivity) (by linarith) hn
  have h0_le1 : (288 * max 0 (0 : ℝ)) ^ n ≤ 1 := by
    rw [max_self, mul_zero]
    exact Real.rpow_le_one le_rfl zero_le_one hn
  rw [integratedHeatConst_def, integratedHeatConst_def, hmv_eq,
    max_eq_right (h288_le1.trans hmv_ge1), max_eq_right (h0_le1.trans hmv_ge1)]

/-- **Integrated Weighted $\ell^2$-Heat Kernel Bound**: if $a, n > 0$, $R \ge 288 S$, and
$\lambda(U) \ge a \, m(U)^{-2 / n}$ holds for all nonempty $U \subseteq B_o(R)$, then for all
$T > 0$, $\eta \ge 0$, and $\delta \in (0, 1]$,
$E_\eta(o, T) \le C_{n, S} e^{2 \eta \sqrt{\delta (T \wedge R^2)}}
\frac{\bigl[1 \vee (a^{n / 2} / m(o))\bigr]^{\theta(S, n, \sqrt{\delta (T \wedge R^2)})}}
{(a \delta (T \wedge R^2))^{n / 2}}$. -/
theorem heatKernelWeightedNormSq_le_of_faberKrahn {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {a n R T η δ : ℝ}
    (ha : 0 < a) (hn : 0 < n) (hR : 288 * jumpSize b ρ ≤ R)
    (hT : 0 < T) (hη : 0 ≤ η) (hδ : δ ∈ Set.Ioc 0 1)
    (hFK : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ o R →
      a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U) :
    heatKernelWeightedNormSq b m ρ η o T ≤
      integratedHeatConst n (jumpSize b ρ) *
        Real.exp (2 * η * Real.sqrt (δ * min T (R ^ 2))) *
        ((max 1 (a ^ (n / 2) / m o)) ^
          (theta (jumpSize b ρ) n (Real.sqrt (δ * min T (R ^ 2)))) /
          (a * δ * min T (R ^ 2)) ^ (n / 2)) := by
  let S := jumpSize b ρ
  have hS_nn : 0 ≤ S := jumpSize_nonneg b ρ
  have hR_nn : 0 ≤ R := (mul_nonneg (by norm_num) hS_nn).trans hR
  have hS_pos : 0 < S := jumpSize_pos_of_ball_faberKrahn hG o ha hR_nn hFK
  have hR_pos : 0 < R := by dsimp [S] at hS_pos hR; linarith
  let τ := min T (R ^ 2)
  have hτ_pos : 0 < τ := lt_min hT (sq_pos_of_pos hR_pos)
  have hτ_le_T : τ ≤ T := min_le_left _ _
  have hτ_le_R2 : τ ≤ R ^ 2 := min_le_right _ _
  have hδ_pos : 0 < δ := hδ.1
  have hδ_le1 : δ ≤ 1 := hδ.2
  let R' := Real.sqrt (δ * τ)
  have hR'_pos : 0 < R' := Real.sqrt_pos.mpr (mul_pos hδ_pos hτ_pos)
  have hR'_sq : R' ^ 2 = δ * τ := Real.sq_sqrt (mul_pos hδ_pos hτ_pos).le
  have hR'_le_R : R' ≤ R := by
    have hle : δ * τ ≤ R ^ 2 :=
      (mul_le_of_le_one_left hτ_pos.le hδ_le1).trans hτ_le_R2
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hR_pos.le)
  have hanti := antitoneOn_heatKernelWeightedNormSq hG o η
    (Set.mem_Ici.mpr hτ_pos.le) (Set.mem_Ici.mpr hT.le) hτ_le_T
  dsimp only at hanti
  have hsum_trunc := tsum_heatKernel_sq_exp_truncDist_le_inv_measure hG hR'_pos.le hτ_pos.le o η
  have hE_le_trunc : heatKernelWeightedNormSq b m ρ η o τ ≤
      Real.exp (2 * η * R') *
        ∑' z, m z * (minimalHeatKernel b m τ o z) ^ 2 *
          Real.exp (2 * η * truncDist ρ o R' z - 2 * τ * eikonalRate S η) := by
    rw [heatKernelWeightedNormSq_def, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun z ↦ ?_)
      (summable_heatKernelWeightedNormSq hG η o hτ_pos.le) (hsum_trunc.1.mul_left _)
    have hexp : 2 * η * ρ o z - 2 * τ * eikonalRate S η ≤
        2 * η * R' + (2 * η * truncDist ρ o R' z - 2 * τ * eikonalRate S η) := by
      have hmul := mul_le_mul_of_nonneg_left (sub_le_truncDist ρ o R' z)
        (mul_nonneg zero_le_two hη)
      linarith
    calc m z * (minimalHeatKernel b m τ o z) ^ 2 *
          Real.exp (2 * η * ρ o z - 2 * τ * eikonalRate S η)
        ≤ m z * (minimalHeatKernel b m τ o z) ^ 2 *
            Real.exp (2 * η * R' + (2 * η * truncDist ρ o R' z - 2 * τ * eikonalRate S η)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
            (mul_nonneg (hG.hm.nonneg z) (sq_nonneg _))
      _ = Real.exp (2 * η * R') * (m z * (minimalHeatKernel b m τ o z) ^ 2 *
            Real.exp (2 * η * truncDist ρ o R' z - 2 * τ * eikonalRate S η)) := by
          rw [Real.exp_add]; ring
  have htrunc_bound :
      (∑' z, m z * (minimalHeatKernel b m τ o z) ^ 2 *
        Real.exp (2 * η * truncDist ρ o R' z - 2 * τ * eikonalRate S η)) ≤
        integratedHeatConst n S *
          ((max 1 (a ^ (n / 2) / m o)) ^ (theta S n R') / (a * δ * τ) ^ (n / 2)) := by
    by_cases hR'_ge : 288 * S ≤ R'
    · have hFK' : ∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ o R' →
          a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U :=
        fun U hU hUsub ↦ hFK U hU (hUsub.trans (intrinsicBall_mono hR'_le_R))
      have hlem := tsum_heatKernel_sq_exp_truncDist_le_of_faberKrahn hG o ha hn hR'_ge hτ_pos η hFK'
      have hmin_eq : min τ (R' ^ 2) = δ * τ := by
        rw [hR'_sq]; exact min_eq_right (mul_le_of_le_one_left hτ_pos.le hδ_le1)
      rw [hmin_eq] at hlem
      have halg : a ^ (-(n / 2)) / (δ * τ) ^ (n / 2) = 1 / (a * δ * τ) ^ (n / 2) := by
        rw [Real.rpow_neg ha.le, show a * δ * τ = a * (δ * τ) by ring,
          Real.mul_rpow ha.le (mul_pos hδ_pos hτ_pos).le, div_eq_mul_inv, one_div, mul_inv,
          mul_comm ((a ^ (n / 2))⁻¹)]
      rw [halg] at hlem
      have hmv_le : mvConst n S ≤ integratedHeatConst n S := le_max_right _ _
      calc (∑' z, m z * (minimalHeatKernel b m τ o z) ^ 2 *
              Real.exp (2 * η * truncDist ρ o R' z - 2 * τ * eikonalRate S η))
          ≤ mvConst n S * (max 1 (a ^ (n / 2) / m o)) ^ (theta S n R') *
              (1 / (a * δ * τ) ^ (n / 2)) := hlem
        _ ≤ integratedHeatConst n S * (max 1 (a ^ (n / 2) / m o)) ^ (theta S n R') *
              (1 / (a * δ * τ) ^ (n / 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmv_le
                (Real.rpow_nonneg (zero_le_one.trans (le_max_left 1 _)) _))
              (div_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _))
        _ = integratedHeatConst n S *
              ((max 1 (a ^ (n / 2) / m o)) ^ (theta S n R') / (a * δ * τ) ^ (n / 2)) := by ring
    · push Not at hR'_ge
      have htheta_eq : theta S n R' = (n + 2) / n := by
        rw [theta_def]
        have h1 : 1 ≤ 288 * S / R' := (one_le_div hR'_pos).mpr hR'_ge.le
        rw [min_eq_left (Real.one_le_rpow h1 (by positivity)), mul_one]
      have htheta_ge1 : 1 ≤ theta S n R' := by
        rw [htheta_eq]; exact (one_le_div hn).mpr (by linarith)
      have hmo_pos : 0 < m o := hG.hm o
      have hid : 1 / m o = (δ * τ) ^ (n / 2) * (a ^ (n / 2) / m o) / (a * δ * τ) ^ (n / 2) := by
        rw [show a * δ * τ = a * (δ * τ) by ring,
          Real.mul_rpow ha.le (mul_pos hδ_pos hτ_pos).le]
        have ha_ne : a ^ (n / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
        have hδτ_ne : (δ * τ) ^ (n / 2) ≠ 0 :=
          (Real.rpow_pos_of_pos (mul_pos hδ_pos hτ_pos) _).ne'
        field_simp [ha_ne, hδτ_ne, hmo_pos.ne']
      have hδτ_le : (δ * τ) ^ (n / 2) ≤ integratedHeatConst n S := by
        have hsq_le : δ * τ ≤ (288 * S) ^ 2 := by
          rw [← hR'_sq]; exact pow_le_pow_left₀ hR'_pos.le hR'_ge.le 2
        calc (δ * τ) ^ (n / 2)
            ≤ ((288 * S) ^ 2) ^ (n / 2) :=
              Real.rpow_le_rpow (by positivity) hsq_le (by positivity)
          _ = (288 * S) ^ n := by
              rw [← Real.rpow_natCast (288 * S) 2, ← Real.rpow_mul (by positivity)]
              congr 1; push_cast; ring
          _ = (288 * max 0 S) ^ n := by rw [max_eq_right hS_nn]
          _ ≤ integratedHeatConst n S := le_max_left _ _
      have hgam_le : a ^ (n / 2) / m o ≤ (max 1 (a ^ (n / 2) / m o)) ^ (theta S n R') :=
        (le_max_right 1 _).trans
          (by simpa using Real.rpow_le_rpow_of_exponent_le (le_max_left 1 _) htheta_ge1)
      calc (∑' z, m z * (minimalHeatKernel b m τ o z) ^ 2 *
              Real.exp (2 * η * truncDist ρ o R' z - 2 * τ * eikonalRate S η))
          ≤ 1 / m o := hsum_trunc.2
        _ = (δ * τ) ^ (n / 2) * (a ^ (n / 2) / m o) / (a * δ * τ) ^ (n / 2) := hid
        _ ≤ (integratedHeatConst n S * (max 1 (a ^ (n / 2) / m o)) ^ (theta S n R')) /
              (a * δ * τ) ^ (n / 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hδτ_le hgam_le (by positivity) (integratedHeatConst_pos n S).le)
              (Real.rpow_nonneg (by positivity) _)
        _ = integratedHeatConst n S *
              ((max 1 (a ^ (n / 2) / m o)) ^ (theta S n R') / (a * δ * τ) ^ (n / 2)) :=
            mul_div_assoc _ _ _
  calc heatKernelWeightedNormSq b m ρ η o T
      ≤ heatKernelWeightedNormSq b m ρ η o τ := hanti
    _ ≤ Real.exp (2 * η * R') *
          (integratedHeatConst n S *
            ((max 1 (a ^ (n / 2) / m o)) ^ (theta S n R') / (a * δ * τ) ^ (n / 2))) :=
        hE_le_trunc.trans (mul_le_mul_of_nonneg_left htrunc_bound (Real.exp_nonneg _))
    _ = integratedHeatConst n S * Real.exp (2 * η * R') *
          ((max 1 (a ^ (n / 2) / m o)) ^ (theta S n R') / (a * δ * τ) ^ (n / 2)) := by ring

/-- Existential form of the integrated weighted $\ell^2$-heat kernel bound from a ball Faber-Krahn
inequality, exhibiting a constant $C = C(n, S) > 0$. -/
theorem exists_heatKernelWeightedNormSq_le_of_faberKrahn (n S : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type*} {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ},
        IsIntrinsicPathMetric b m ρ → jumpSize b ρ = S →
        ∀ (o : X) {a R T η δ : ℝ},
          0 < a → 0 < n → 288 * S ≤ R → 0 < T → 0 ≤ η → δ ∈ Set.Ioc 0 1 →
          (∀ U : Set X, U.Nonempty → U ⊆ intrinsicBall ρ o R →
            a * (subsetMeasure m U) ^ (-(2 / n)) ≤ dirichletEigenvalue b m U) →
          heatKernelWeightedNormSq b m ρ η o T ≤
            C * Real.exp (2 * η * Real.sqrt (δ * min T (R ^ 2))) *
              ((max 1 (a ^ (n / 2) / m o)) ^
                (theta S n (Real.sqrt (δ * min T (R ^ 2)))) /
                (a * δ * min T (R ^ 2)) ^ (n / 2)) :=
  ⟨integratedHeatConst n S, integratedHeatConst_pos n S,
    fun {X b m ρ} hG hS o {a R T η δ} ha hn hR hT hη hδ hFK ↦ by
      subst hS
      exact heatKernelWeightedNormSq_le_of_faberKrahn hG o ha hn hR hT hη hδ hFK⟩

end WeightedL2Estimates

/-! ### Section 6.1: Davies-Pang Semigroup Splitting and Optimal Eikonal Parameter -/

section SemigroupSplitting

variable {X : Type*}

/-- Optimal Davies perturbation parameter
$\eta_0(S, d, t) = S^{-1} \mathrm{arsinh}(d S / t)$ (with $\eta_0(0, d, t) = 0$). -/
@[expose] noncomputable def etaOpt (S d t : ℝ) : ℝ :=
  if S = 0 then 0 else (1 / S) * Real.arsinh (d * S / t)

lemma etaOpt_def (S d t : ℝ) :
    etaOpt S d t = if S = 0 then 0 else (1 / S) * Real.arsinh (d * S / t) := rfl

@[simp, grind =] lemma etaOpt_zero_left (d t : ℝ) : etaOpt 0 d t = 0 := by simp [etaOpt]

/-- Nonnegativity of `etaOpt S d t` for $S \ge 0$, $d \ge 0$, and $t > 0$. -/
theorem etaOpt_nonneg {S d t : ℝ} (hS : 0 ≤ S) (hd : 0 ≤ d) (ht : 0 < t) :
    0 ≤ etaOpt S d t := by
  rw [etaOpt_def]; split_ifs with h0
  · exact le_rfl
  · have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm h0)
    exact mul_nonneg (by positivity) (Real.arsinh_nonneg_iff.mpr (by positivity))

private lemma neg_etaOpt_mul_add_eikonalRate {S d t : ℝ} (ht : 0 < t) :
    -etaOpt S d t * d + t * eikonalRate S (etaOpt S d t) = -zeta S d t := by
  by_cases hS : S = 0
  · simp [hS]
  · rw [etaOpt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hS),
      eikonalRate_of_ne_zero hS, zeta_of_ne_zero hS]
    have hmul : (1 / S) * Real.arsinh (d * S / t) * S = Real.arsinh (d * S / t) := by
      field_simp [hS]
    have hcosh : Real.cosh (Real.arsinh (d * S / t)) =
        Real.sqrt (d ^ 2 * S ^ 2 + t ^ 2) / t := by
      rw [Real.cosh_arsinh]
      have harg : 1 + (d * S / t) ^ 2 = (d ^ 2 * S ^ 2 + t ^ 2) / t ^ 2 := by
        field_simp [ht.ne']; ring
      rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
    rw [hmul, hcosh]
    field_simp [hS, ht.ne']; ring

/-- **Davies-Pang Semigroup Splitting Estimate**: for all $x, y \in X$ and $t, t_0 > 0$,
$p_t(x, y) \le \sqrt{E_{\eta_0}(x, (t \wedge t_0)/2) \, E_{\eta_0}(y, (t \wedge t_0)/2)} \,
e^{-\Lambda(t - (t \wedge t_0)) - \zeta(S, \rho(x, y), t)}$, where
$\eta_0 = S^{-1}\mathrm{arsinh}(\rho(x, y) S / t)$. -/
theorem minimalHeatKernel_le_sqrt_weightedNormSq_mul_exp {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (x y : X) {t t₀ : ℝ}
    (ht : 0 < t) (ht₀ : 0 < t₀) :
    let S := jumpSize b ρ
    let η₀ := etaOpt S (ρ x y) t
    minimalHeatKernel b m t x y ≤
      Real.sqrt
        (heatKernelWeightedNormSq b m ρ η₀ x (min t t₀ / 2) *
          heatKernelWeightedNormSq b m ρ η₀ y (min t t₀ / 2)) *
        Real.exp (-spectralBottom b m * (t - min t t₀) - zeta S (ρ x y) t) := by
  intro S η₀
  have hS_nn : 0 ≤ S := jumpSize_nonneg b ρ
  have hd_nn : 0 ≤ ρ x y := hG.isPseudometric.nonneg x y
  have hη₀_nn : 0 ≤ η₀ := etaOpt_nonneg hS_nn hd_nn ht
  have ht2 : 0 ≤ t / 2 := by linarith
  have hsemi : minimalHeatKernel b m t x y =
      ∑' z, m z * minimalHeatKernel b m (t / 2) x z * minimalHeatKernel b m (t / 2) y z := by
    conv_lhs => rw [show t = t / 2 + t / 2 by ring]
    rw [minimalHeatKernel_add hG.hb hG.hm ht2 ht2 x y]
    exact tsum_congr fun z ↦ by rw [minimalHeatKernel_symm hG.hb m (t / 2) z y]
  let fx : X → ℝ := fun z ↦
    Real.sqrt (m z) * minimalHeatKernel b m (t / 2) x z *
      Real.exp (η₀ * ρ x z - (t / 2) * eikonalRate S η₀)
  let fy : X → ℝ := fun z ↦
    Real.sqrt (m z) * minimalHeatKernel b m (t / 2) y z *
      Real.exp (η₀ * ρ y z - (t / 2) * eikonalRate S η₀)
  have hsq_fx : ∀ z, (fx z) ^ 2 = m z * (minimalHeatKernel b m (t / 2) x z) ^ 2 *
      Real.exp (2 * η₀ * ρ x z - 2 * (t / 2) * eikonalRate S η₀) := fun z ↦ by
    dsimp only [fx]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hG.hm.nonneg z), ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hsq_fy : ∀ z, (fy z) ^ 2 = m z * (minimalHeatKernel b m (t / 2) y z) ^ 2 *
      Real.exp (2 * η₀ * ρ y z - 2 * (t / 2) * eikonalRate S η₀) := fun z ↦ by
    dsimp only [fy]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hG.hm.nonneg z), ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hsum_fx2 : Summable (fun z ↦ (fx z) ^ 2) := by
    simp_rw [hsq_fx]; exact summable_heatKernelWeightedNormSq hG η₀ x ht2
  have hsum_fy2 : Summable (fun z ↦ (fy z) ^ 2) := by
    simp_rw [hsq_fy]; exact summable_heatKernelWeightedNormSq hG η₀ y ht2
  have hfxy_nn : ∀ z, 0 ≤ fx z * fy z := fun z ↦
    mul_nonneg
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (minimalHeatKernel_nonneg hG.hb hG.hm ht2 x z)) (Real.exp_nonneg _))
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (minimalHeatKernel_nonneg hG.hb hG.hm ht2 y z)) (Real.exp_nonneg _))
  have hterm_le : ∀ z, m z * minimalHeatKernel b m (t / 2) x z *
      minimalHeatKernel b m (t / 2) y z ≤
      Real.exp (-η₀ * ρ x y + t * eikonalRate S η₀) * (fx z * fy z) := fun z ↦ by
    have htri : ρ x y ≤ ρ x z + ρ y z := by
      linarith [hG.isPseudometric.triangle x z y, hG.isPseudometric.symm z y]
    have hexp_le : -η₀ * (ρ x z + ρ y z) + t * eikonalRate S η₀ ≤
        -η₀ * ρ x y + t * eikonalRate S η₀ := by nlinarith
    have hid : m z * minimalHeatKernel b m (t / 2) x z * minimalHeatKernel b m (t / 2) y z =
        Real.exp (-η₀ * (ρ x z + ρ y z) + t * eikonalRate S η₀) * (fx z * fy z) := by
      dsimp only [fx, fy]
      have hm_eq : Real.sqrt (m z) * Real.sqrt (m z) = m z :=
        Real.mul_self_sqrt (hG.hm.nonneg z)
      have hexp_eq : Real.exp (-η₀ * (ρ x z + ρ y z) + t * eikonalRate S η₀) *
          Real.exp (η₀ * ρ x z - (t / 2) * eikonalRate S η₀) *
          Real.exp (η₀ * ρ y z - (t / 2) * eikonalRate S η₀) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        convert Real.exp_zero; ring
      calc m z * minimalHeatKernel b m (t / 2) x z * minimalHeatKernel b m (t / 2) y z
          = (Real.sqrt (m z) * Real.sqrt (m z)) * minimalHeatKernel b m (t / 2) x z *
              minimalHeatKernel b m (t / 2) y z * 1 := by rw [hm_eq, mul_one]
        _ = (Real.sqrt (m z) * Real.sqrt (m z)) * minimalHeatKernel b m (t / 2) x z *
              minimalHeatKernel b m (t / 2) y z *
              (Real.exp (-η₀ * (ρ x z + ρ y z) + t * eikonalRate S η₀) *
                Real.exp (η₀ * ρ x z - (t / 2) * eikonalRate S η₀) *
                Real.exp (η₀ * ρ y z - (t / 2) * eikonalRate S η₀)) := by rw [hexp_eq]
        _ = _ := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (hfxy_nn z)
  have hcs_fin : ∀ F : Finset X, ∑ z ∈ F, fx z * fy z ≤
      Real.sqrt (heatKernelWeightedNormSq b m ρ η₀ x (t / 2) *
        heatKernelWeightedNormSq b m ρ η₀ y (t / 2)) := fun F ↦ by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq F fx fy
    have hsum_le_x : ∑ z ∈ F, (fx z) ^ 2 ≤ heatKernelWeightedNormSq b m ρ η₀ x (t / 2) := by
      rw [heatKernelWeightedNormSq_def]
      simpa only [hsq_fx] using hsum_fx2.sum_le_tsum F (fun z _ ↦ sq_nonneg (fx z))
    have hsum_le_y : ∑ z ∈ F, (fy z) ^ 2 ≤ heatKernelWeightedNormSq b m ρ η₀ y (t / 2) := by
      rw [heatKernelWeightedNormSq_def]
      simpa only [hsq_fy] using hsum_fy2.sum_le_tsum F (fun z _ ↦ sq_nonneg (fy z))
    have hprod_le : (∑ z ∈ F, fx z * fy z) ^ 2 ≤
        heatKernelWeightedNormSq b m ρ η₀ x (t / 2) *
          heatKernelWeightedNormSq b m ρ η₀ y (t / 2) :=
      hsq.trans (mul_le_mul hsum_le_x hsum_le_y
        (Finset.sum_nonneg fun z _ ↦ sq_nonneg _)
        (heatKernelWeightedNormSq_nonneg b hG.hm.nonneg ρ η₀ x (t / 2)))
    exact (Real.sqrt_sq (Finset.sum_nonneg fun z _ ↦ hfxy_nn z)).symm.trans_le
      (Real.sqrt_le_sqrt hprod_le)
  have hsum_fxy : Summable (fun z ↦ fx z * fy z) :=
    Summable.of_nonneg_of_le hfxy_nn
      (fun z ↦ by
        have h := sq_nonneg (fx z - fy z)
        linarith [show (fx z - fy z) ^ 2 = (fx z) ^ 2 + (fy z) ^ 2 - 2 * (fx z * fy z) by ring])
      ((hsum_fx2.add hsum_fy2).mul_left (1 / 2))
  have htsum_cs : (∑' z, fx z * fy z) ≤
      Real.sqrt (heatKernelWeightedNormSq b m ρ η₀ x (t / 2) *
        heatKernelWeightedNormSq b m ρ η₀ y (t / 2)) :=
    hsum_fxy.tsum_le_of_sum_le hcs_fin
  have hstep1 : minimalHeatKernel b m t x y ≤
      Real.sqrt (heatKernelWeightedNormSq b m ρ η₀ x (t / 2) *
        heatKernelWeightedNormSq b m ρ η₀ y (t / 2)) *
        Real.exp (-zeta S (ρ x y) t) := by
    rw [hsemi, ← neg_etaOpt_mul_add_eikonalRate ht, mul_comm (Real.sqrt _)]
    calc (∑' z, m z * minimalHeatKernel b m (t / 2) x z * minimalHeatKernel b m (t / 2) y z)
        ≤ ∑' z, Real.exp (-η₀ * ρ x y + t * eikonalRate S η₀) * (fx z * fy z) :=
          Summable.tsum_le_tsum hterm_le
            (by simpa only [minimalHeatKernel_symm hG.hb m (t / 2) _ y] using
              summable_minimalHeatKernel_mul hG.hb hG.hm ht2 ht2 x y)
            (hsum_fxy.mul_left _)
      _ = Real.exp (-η₀ * ρ x y + t * eikonalRate S η₀) * ∑' z, fx z * fy z := tsum_mul_left
      _ ≤ Real.exp (-η₀ * ρ x y + t * eikonalRate S η₀) *
            Real.sqrt (heatKernelWeightedNormSq b m ρ η₀ x (t / 2) *
              heatKernelWeightedNormSq b m ρ η₀ y (t / 2)) :=
          mul_le_mul_of_nonneg_left htsum_cs (Real.exp_nonneg _)
  let s₀ := min t t₀ / 2
  have hs₀_pos : 0 < s₀ := div_pos (lt_min ht ht₀) zero_lt_two
  have hs₀_le : s₀ ≤ t / 2 := div_le_div_of_nonneg_right (min_le_left t t₀) zero_le_two
  have hE_decay : ∀ z : X, heatKernelWeightedNormSq b m ρ η₀ z (t / 2) ≤
      Real.exp (-spectralBottom b m * (t - min t t₀)) *
        heatKernelWeightedNormSq b m ρ η₀ z s₀ := fun z ↦ by
    have hm_anti := antitoneOn_exp_spectralBottom_mul_heatKernelWeightedNormSq hG z η₀
      (Set.mem_Ici.mpr hs₀_pos.le) (Set.mem_Ici.mpr ht2) hs₀_le
    dsimp only at hm_anti
    have hmul := mul_le_mul_of_nonneg_left hm_anti
      (Real.exp_nonneg (-2 * spectralBottom b m * (t / 2)))
    have hlhs : Real.exp (-2 * spectralBottom b m * (t / 2)) *
        (Real.exp (2 * spectralBottom b m * (t / 2)) *
          heatKernelWeightedNormSq b m ρ η₀ z (t / 2)) =
        heatKernelWeightedNormSq b m ρ η₀ z (t / 2) := by
      rw [← mul_assoc, ← Real.exp_add,
        show -2 * spectralBottom b m * (t / 2) + 2 * spectralBottom b m * (t / 2) = 0 by ring,
        Real.exp_zero, one_mul]
    have hrhs : Real.exp (-2 * spectralBottom b m * (t / 2)) *
        (Real.exp (2 * spectralBottom b m * s₀) *
          heatKernelWeightedNormSq b m ρ η₀ z s₀) =
        Real.exp (-spectralBottom b m * (t - min t t₀)) *
          heatKernelWeightedNormSq b m ρ η₀ z s₀ := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; dsimp only [s₀]; ring
    rwa [hlhs, hrhs] at hmul
  have hsqrt_le :
      Real.sqrt (heatKernelWeightedNormSq b m ρ η₀ x (t / 2) *
        heatKernelWeightedNormSq b m ρ η₀ y (t / 2)) ≤
        Real.sqrt (heatKernelWeightedNormSq b m ρ η₀ x s₀ *
          heatKernelWeightedNormSq b m ρ η₀ y s₀) *
          Real.exp (-spectralBottom b m * (t - min t t₀)) := by
    have hprod := mul_le_mul (hE_decay x) (hE_decay y)
      (heatKernelWeightedNormSq_nonneg b hG.hm.nonneg ρ η₀ y (t / 2))
      (mul_nonneg (Real.exp_nonneg _) (heatKernelWeightedNormSq_nonneg b hG.hm.nonneg ρ η₀ x s₀))
    have hrearr : (Real.exp (-spectralBottom b m * (t - min t t₀)) *
          heatKernelWeightedNormSq b m ρ η₀ x s₀) *
        (Real.exp (-spectralBottom b m * (t - min t t₀)) *
          heatKernelWeightedNormSq b m ρ η₀ y s₀) =
        (heatKernelWeightedNormSq b m ρ η₀ x s₀ * heatKernelWeightedNormSq b m ρ η₀ y s₀) *
          (Real.exp (-spectralBottom b m * (t - min t t₀))) ^ 2 := by ring
    rw [hrearr] at hprod
    refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg
        (heatKernelWeightedNormSq_nonneg b hG.hm.nonneg ρ η₀ x s₀)
        (heatKernelWeightedNormSq_nonneg b hG.hm.nonneg ρ η₀ y s₀)),
      Real.sqrt_sq (Real.exp_nonneg _)]
  calc minimalHeatKernel b m t x y
      ≤ Real.sqrt (heatKernelWeightedNormSq b m ρ η₀ x (t / 2) *
          heatKernelWeightedNormSq b m ρ η₀ y (t / 2)) *
          Real.exp (-zeta S (ρ x y) t) := hstep1
    _ ≤ (Real.sqrt (heatKernelWeightedNormSq b m ρ η₀ x s₀ *
          heatKernelWeightedNormSq b m ρ η₀ y s₀) *
          Real.exp (-spectralBottom b m * (t - min t t₀))) *
          Real.exp (-zeta S (ρ x y) t) :=
        mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_nonneg _)
    _ = Real.sqrt (heatKernelWeightedNormSq b m ρ η₀ x s₀ *
          heatKernelWeightedNormSq b m ρ η₀ y s₀) *
          Real.exp (-spectralBottom b m * (t - min t t₀) - zeta S (ρ x y) t) := by
        rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]

end SemigroupSplitting

end Papers.arxiv_2410_11715
