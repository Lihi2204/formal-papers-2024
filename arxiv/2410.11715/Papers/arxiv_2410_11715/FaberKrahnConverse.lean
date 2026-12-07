module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11715.ReverseDoubling

/-!
# Converse Faber-Krahn Inequalities: Scale Selection and Fixed-Dimension Theorems

This module formalizes the core parameter-selection lemma and fixed-dimension converse
Faber-Krahn theorems from Section 7 of Christian Rose's characterization of Gaussian upper heat
kernel bounds and relative Faber-Krahn inequalities on weighted graphs (`arXiv:2410.11715v2`),
under standard Lean axioms. Building on `ReverseDoubling`, we define the repaired scale multiplier
`choiceScaleA` and normalizing parameter `normalizingGamma`, and establish the choice-scale,
normalizing-measure, and fixed-dimension converse Faber-Krahn theorems.

## Main declarations

- **Canonical scale & core lemma**: `Papers.arxiv_2410_11715.choiceScaleA`,
  `Papers.arxiv_2410_11715.choiceScaleA_def`, `Papers.arxiv_2410_11715.one_lt_choiceScaleA`,
  `Papers.arxiv_2410_11715.choiceScaleA_estimates`,
  `Papers.arxiv_2410_11715.faberKrahn_zero_radius`,
  `Papers.arxiv_2410_11715.faberKrahn_of_onDiagonal_volumeDoubling_choice`.
- **Normalizing & fixed-dimension theorems**: `Papers.arxiv_2410_11715.normalizingGamma`,
  `Papers.arxiv_2410_11715.normalizingGamma_def`,
  `Papers.arxiv_2410_11715.exists_mem_eq_setSup_of_finite`,
  `Papers.arxiv_2410_11715.faberKrahn_normalizing_of_onDiagonal_volumeDoubling`,
  `Papers.arxiv_2410_11715.faberKrahn_fixedDimension_of_onDiagonal_volumeDoubling`.
- **One-hop double-ball converse**:
  `Papers.arxiv_2410_11715.dirichletEigenvalue_ge_of_onDiagonal_volumeDoubling_doubleBall`,
  `Papers.arxiv_2410_11715.faberKrahn_of_onDiagonal_volumeDoubling_growth`.

## Source correspondence & errata (`arXiv:2410.11715v2`, `main.tex:2405–2650`)

- Lemma 7.4 and Theorems 7.5–7.6.
- **Errata**: (1) `main.tex:2413, 2531, 2569` omit $\gamma, \alpha$ in $A$, repaired here by
  `choiceScaleA` and $A$-independent `normalizingGamma` (counterexamples in
  `FaberKrahnCounterexamples`). (2) `main.tex:2411, 2516` require $2 A r \le \mathrm{diam}(X)$
  (finite-diameter counterexample in `FaberKrahnCounterexamples`).
-/

public section
open scoped ENNReal
namespace Papers.arxiv_2410_11715
open WeightedGraph

/-! ### Repaired Scale Factor `choiceScaleA` and General Parameter-Choice Lemma -/

section ChoiceScaleAndCoreLemma

/-- Repaired scale multiplier $A(n, \gamma, \alpha, \Phi, \Psi) =
\exp\bigl(2^{42 n + 2} e \gamma \alpha^{31} \Phi^{20} \Psi\bigr)$. -/
noncomputable def choiceScaleA (n γ α Φ Ψ : ℝ) : ℝ :=
  Real.exp ((2 : ℝ) ^ (42 * n + 2) * Real.exp 1 * γ * α ^ 31 * Φ ^ 20 * Ψ)

lemma choiceScaleA_def (n γ α Φ Ψ : ℝ) : choiceScaleA n γ α Φ Ψ =
    Real.exp ((2 : ℝ) ^ (42 * n + 2) * Real.exp 1 * γ * α ^ 31 * Φ ^ 20 * Ψ) := by
  unfold choiceScaleA; rfl

/-- Strict lower bound $1 < \mathrm{choiceScaleA}(n, \gamma, \alpha, \Phi, \Psi)$ for $\gamma,
\alpha, \Phi, \Psi > 0$. -/
theorem one_lt_choiceScaleA {n γ α Φ Ψ : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hΦ : 0 < Φ)
    (hΨ : 0 < Ψ) : 1 < choiceScaleA n γ α Φ Ψ := by
  rw [choiceScaleA_def, Real.one_lt_exp_iff]
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
    (Real.exp_pos 1)) hγ) (pow_pos hα 31)) (pow_pos hΦ 20)) hΨ

/-- Quantitative parameter bounds implied by $A \ge \mathrm{choiceScaleA}(n, \gamma, \alpha,
\Phi, \Psi)$ for $n > 0$ and $\gamma, \alpha, \Phi, \Psi \ge 1$. -/
lemma choiceScaleA_estimates {n γ α Φ Ψ A : ℝ} (hn : 0 < n) (hγ : 1 ≤ γ)
    (hα : 1 ≤ α) (hΦ : 1 ≤ Φ) (hΨ : 1 ≤ Ψ) (hA : choiceScaleA n γ α Φ Ψ ≤ A) :
    let ε := 2 / (γ * α ^ 11 * Real.log A)
    let η := (2 : ℝ) ^ (-(21 * n)) * α ^ (-10 : ℝ) * Φ ^ (-10 : ℝ)
    8 < A ∧ 0 < ε ∧ ε * γ ≤ 1 ∧
      Real.exp 1 ≤ (1 / ((2 : ℝ) ^ (18 * n) * α ^ 11 * Φ ^ 10 * Ψ)) * (1 / ε) ∧
      4 / ε ≤ A ^ η := by
  intro ε η
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ; have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hΦ0 : 0 < Φ := zero_lt_one.trans_le hΦ; have hΨ0 : 0 < Ψ := zero_lt_one.trans_le hΨ
  have he_ge_2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp_arg_ge_8 : 8 ≤ (2 : ℝ) ^ (42 * n + 2) * Real.exp 1 * γ * α ^ 31 * Φ ^ 20 * Ψ := by
    have h2_42 : (4 : ℝ) ≤ (2 : ℝ) ^ (42 * n + 2) :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).trans_le
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hn]))
    have hprod1 : 1 ≤ γ * α ^ 31 * Φ ^ 20 * Ψ := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hγ (one_le_pow₀ hα))
        (one_le_pow₀ hΦ)) hΨ
    have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (42 * n + 2) * Real.exp 1 := by nlinarith only [he_ge_2, h2_42]
    linarith [mul_le_mul h8 hprod1 zero_le_one (by positivity)]
  have h8_lt_A : 8 < A := by
    have h' : Real.exp 8 ≤ choiceScaleA n γ α Φ Ψ := by
      rw [choiceScaleA_def]; exact Real.exp_le_exp.mpr hexp_arg_ge_8
    have h : Real.exp 8 ≤ A := h'.trans hA
    linarith [Real.add_one_le_exp (8 : ℝ)]
  have hlogA_ge : (2 : ℝ) ^ (42 * n + 2) * Real.exp 1 * γ * α ^ 31 * Φ ^ 20 * Ψ ≤ Real.log A := by
    have h := Real.log_le_log (zero_lt_one.trans_le (one_lt_choiceScaleA hγ0 hα0 hΦ0 hΨ0).le) hA
    rwa [choiceScaleA_def, Real.log_exp] at h
  have hlogA_pos : 0 < Real.log A := lt_of_lt_of_le (by norm_num) (hexp_arg_ge_8.trans hlogA_ge)
  have hden_pos : 0 < γ * α ^ 11 * Real.log A := mul_pos (mul_pos hγ0 (pow_pos hα0 11)) hlogA_pos
  have hε_pos : 0 < ε := div_pos two_pos hden_pos
  have hεγ_le : ε * γ ≤ 1 := by
    dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_one hden_pos]
    have h2 : 8 ≤ α ^ 11 * Real.log A := by
      nlinarith only [hexp_arg_ge_8.trans hlogA_ge, one_le_pow₀ (n := 11) hα]
    exact (mul_le_mul_of_nonneg_right (by linarith only [h2] : (2 : ℝ) ≤ α ^ 11 * Real.log A)
      hγ0.le).trans_eq (by ring)
  have hcase1 : Real.exp 1 ≤ (1 / ((2 : ℝ) ^ (18 * n) * α ^ 11 * Φ ^ 10 * Ψ)) * (1 / ε) := by
    have hsimp : (1 / ((2 : ℝ) ^ (18 * n) * α ^ 11 * Φ ^ 10 * Ψ)) * (1 / ε) =
        (γ * Real.log A) / (2 * (2 : ℝ) ^ (18 * n) * Φ ^ 10 * Ψ) := by
      dsimp only [ε]; field_simp [(pow_pos hα0 11).ne', (Real.rpow_pos_of_pos two_pos _).ne',
        (pow_pos hΦ0 10).ne', hΨ0.ne', hγ0.ne', hlogA_pos.ne']
    rw [hsimp, le_div_iff₀ (mul_pos (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos two_pos _))
      (pow_pos hΦ0 10)) hΨ0)]
    have h2_cmp : 2 * (2 : ℝ) ^ (18 * n) ≤ (2 : ℝ) ^ (42 * n + 2) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (18 * n) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (18 * n) by norm_num,
        ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hn])
    have hsub : 2 * (2 : ℝ) ^ (18 * n) * Φ ^ 10 ≤ (2 : ℝ) ^ (42 * n + 2) * Φ ^ 20 :=
      mul_le_mul h2_cmp (pow_le_pow_right₀ hΦ (by omega)) (pow_nonneg hΦ0.le 10) (by positivity)
    have hga : 1 ≤ γ * (γ * α ^ 31) :=
      one_le_mul_of_one_le_of_one_le hγ (one_le_mul_of_one_le_of_one_le hγ (one_le_pow₀ hα))
    exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub hΨ0.le)
      (Real.exp_pos 1).le).trans (le_mul_of_one_le_right (by positivity) hga)).trans
      ((by ring : Real.exp 1 * ((2 : ℝ) ^ (42 * n + 2) * Φ ^ 20 * Ψ) * (γ * (γ * α ^ 31)) =
        γ * ((2 : ℝ) ^ (42 * n + 2) * Real.exp 1 * γ * α ^ 31 * Φ ^ 20 * Ψ)).trans_le
        (mul_le_mul_of_nonneg_left hlogA_ge hγ0.le))
  have hcase2 : 4 / ε ≤ A ^ η := by
    let X_inv : ℝ := (2 : ℝ) ^ (21 * n) * α ^ 10 * Φ ^ 10
    have hX_pos : 0 < X_inv := by dsimp only [X_inv]; positivity
    have hη_eq : η = 1 / X_inv := by
      dsimp only [η, X_inv]; rw [one_div, mul_inv_rev, mul_inv_rev, ← Real.rpow_neg two_pos.le,
        ← Real.rpow_natCast α 10, ← Real.rpow_neg hα0.le, ← Real.rpow_natCast Φ 10,
        ← Real.rpow_neg hΦ0.le]; push_cast; ring
    let L : ℝ := Real.log A / X_inv; have hL_pos : 0 < L := div_pos hlogA_pos hX_pos
    have hAη_eq : A ^ η = Real.exp L := by
      rw [Real.rpow_def_of_pos (by linarith only [h8_lt_A] : 0 < A), hη_eq]
      congr 1; dsimp only [L]; ring
    have hexpL_ge : L ^ 2 / 4 ≤ Real.exp L := by
      have hhalf : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
      exact (by ring : L ^ 2 / 4 = (L / 2) * (L / 2)).trans_le
        ((mul_self_le_mul_self (by positivity) hhalf).trans_eq (by rw [← Real.exp_add]; ring_nf))
    have hL_div_4 : 2 * γ * α ^ 11 * X_inv ≤ L / 4 := by
      dsimp only [L]; rw [div_div, le_div_iff₀ (mul_pos hX_pos (by norm_num : (0 : ℝ) < 4))]
      have hpow2 : (2 : ℝ) ^ (42 * n + 2) = 4 * (2 : ℝ) ^ (21 * n) * (2 : ℝ) ^ (21 * n) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos,
          ← Real.rpow_add two_pos]; congr 1; ring
      have heΨ : 2 ≤ Real.exp 1 * Ψ := by nlinarith only [he_ge_2, hΨ]
      exact (by rw [hpow2]; dsimp only [X_inv]; ring : 2 * γ * α ^ 11 * X_inv * (X_inv * 4) =
          2 * ((2 : ℝ) ^ (42 * n + 2) * γ * α ^ 31 * Φ ^ 20)).trans_le
        ((mul_le_mul_of_nonneg_right heΨ (by positivity)).trans
          ((by ring : (Real.exp 1 * Ψ) * ((2 : ℝ) ^ (42 * n + 2) * γ * α ^ 31 * Φ ^ 20) =
            (2 : ℝ) ^ (42 * n + 2) * Real.exp 1 * γ * α ^ 31 * Φ ^ 20 * Ψ).trans_le hlogA_ge))
    have h4ε_eq : 4 / ε = (2 * γ * α ^ 11 * X_inv) * L := by
      dsimp only [ε, L]; field_simp [hX_pos.ne', hden_pos.ne']; ring
    rw [hAη_eq, h4ε_eq]; exact (mul_le_mul_of_nonneg_right hL_div_4 hL_pos.le).trans
      ((by ring : (L / 4) * L = L ^ 2 / 4).trans_le hexpL_ge)
  exact ⟨h8_lt_A, hε_pos, hεγ_le, hcase1, hcase2⟩

variable {X : Type*}

/-- Zero-radius relative Faber-Krahn inequality $FK(0, 0, a, n')$ on the singleton $\{o\}$. -/
lemma faberKrahn_zero_radius {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) (a n' : X → ℝ → ℝ) :
    FaberKrahn b m ρ 0 0 a n' {o} := fun _ _ r₀ hr₀ U _ _ ↦ by
  rw [le_antisymm hr₀.2 hr₀.1]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, zero_mul]; exact dirichletEigenvalue_nonneg hG.hb hG.hm U

private lemma nontrivial_of_pos_le_intrinsicDiam {ρ : X → X → ℝ} (hself : ∀ v : X, ρ v v = 0)
    {D : ℝ} (hD : 0 < D) (hdiam : ENNReal.ofReal D ≤ intrinsicDiam ρ) : Nontrivial X := by
  have h0_lt : ENNReal.ofReal 0 < ENNReal.ofReal D := (ENNReal.ofReal_lt_ofReal_iff hD).mpr hD
  obtain ⟨u, v, huv⟩ := exists_gt_of_lt_intrinsicDiam (lt_of_lt_of_le h0_lt hdiam)
  exact ⟨⟨u, v, fun h ↦ by rw [h, hself v] at huv; exact lt_irrefl 0 huv⟩⟩

private lemma dirichletEigenvalue_ge_of_small_measure {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r_hat R n n' γ α Φ Ψ A : ℝ}
    (hr_hat_pos : 0 < r_hat) (hr_hatR : 8 * r_hat ≤ R) (hS : 32 * jumpSize b ρ ≤ 8 * r_hat)
    (hn : 0 < n) (hnn' : n ≤ n') (hγ : 1 ≤ γ) (hα : 1 ≤ α) (hΦ : 1 ≤ Φ) (hΨ : 1 ≤ Ψ)
    (hA : choiceScaleA n γ α Φ Ψ ≤ A)
    (hmeas : subsetMeasure m (intrinsicBall ρ o R) *
      setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o R) ≤ γ * (R / r_hat) ^ n')
    (hOD : OnDiagonalBound b m ρ r_hat R (fun _ _ ↦ α * Ψ) (intrinsicBall ρ o R))
    (hVD : VolumeDoubling m ρ r_hat R (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n) (intrinsicBall ρ o R))
    {U : Set X} (hU : U.Nonempty) (hUsub : U ⊆ intrinsicBall ρ o R)
    (hU_small : subsetMeasure m U ≤
      (2 / (γ * α ^ 11 * Real.log A)) * subsetMeasure m (intrinsicBall ρ o R)) :
    let ε := 2 / (γ * α ^ 11 * Real.log A)
    (ε ^ (2 / n) / R ^ 2) *
      (subsetMeasure m (intrinsicBall ρ o R) / subsetMeasure m U) ^ (2 / n') ≤
      dirichletEigenvalue b m U := by
  intro ε; obtain ⟨_, hε_pos, hεγ_le, hcase1, _⟩ := choiceScaleA_estimates hn hγ hα hΦ hΨ hA
  have hR_pos : 0 < R := by linarith only [hr_hat_pos, hr_hatR]
  have hn'_pos : 0 < n' := hn.trans_le hnn'; have hUfin : U.Finite := (hG.hballs o R).subset hUsub
  have hmU_pos := subsetMeasure_pos_of_nonempty_finite hG.hm hU hUfin
  have hmBR_pos := subsetMeasure_intrinsicBall_pos hG o hR_pos.le
  let q : ℝ := (1 / ε) * (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o R))
  have hq_pos : 0 < q := mul_pos (one_div_pos.mpr hε_pos) (div_pos hmU_pos hmBR_pos)
  have hq_le_1 : q ≤ 1 := by
    dsimp only [q]; rwa [one_div_mul_eq_div, div_le_one hε_pos, div_le_iff₀ hmBR_pos]
  let t : ℝ := q ^ (2 / n') * R ^ 2
  have ht_pos : 0 < t := mul_pos (Real.rpow_pos_of_pos hq_pos _) (sq_pos_of_pos hR_pos)
  have ht_le_R2 : t ≤ R ^ 2 := (mul_le_mul_of_nonneg_right
    (Real.rpow_le_one hq_pos.le hq_le_1 (div_nonneg zero_le_two hn'_pos.le))
    (sq_nonneg R)).trans_eq (one_mul _)
  have ⟨u₀, hu₀⟩ := hU
  have hmu₀_le : m u₀ ≤ subsetMeasure m U := (subsetMeasure_singleton m u₀).symm.trans_le
    (subsetMeasure_mono_of_finite hG.hm.nonneg hUfin (Set.singleton_subset_iff.mpr hu₀))
  have hinv_le : 1 / m u₀ ≤ setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o R) := by
    have habs := abs_le_setSup_of_finite (hG.hballs o R) (f := fun x ↦ 1 / m x) (hUsub hu₀)
    rwa [abs_of_pos (one_div_pos.mpr (hG.hm u₀))] at habs
  have h1_le_prod : 1 ≤ subsetMeasure m U * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o R) :=
    (mul_one_div_cancel (hG.hm.ne_zero u₀)).symm.trans_le
      (mul_le_mul hmu₀_le hinv_le (one_div_nonneg.mpr (hG.hm.nonneg u₀)) hmU_pos.le)
  have hrpow_q : (r_hat / R) ^ n' ≤ q := by
    have hmul_inv : (r_hat / R) ^ n' * (R / r_hat) ^ n' = 1 := by
      rw [← Real.mul_rpow (div_nonneg hr_hat_pos.le hR_pos.le)
        (div_nonneg hR_pos.le hr_hat_pos.le),
        show (r_hat / R) * (R / r_hat) = 1 by field_simp [hr_hat_pos.ne', hR_pos.ne'],
        Real.one_rpow]
    have hmBR_le : subsetMeasure m (intrinsicBall ρ o R) ≤
        subsetMeasure m U * (γ * (R / r_hat) ^ n') :=
      (le_mul_of_one_le_right hmBR_pos.le h1_le_prod).trans
        ((by ring : subsetMeasure m (intrinsicBall ρ o R) *
            (subsetMeasure m U * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o R)) =
          subsetMeasure m U * (subsetMeasure m (intrinsicBall ρ o R) *
            setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o R))).trans_le
          (mul_le_mul_of_nonneg_left hmeas hmU_pos.le))
    have hstep1 : (r_hat / R) ^ n' ≤ γ * (subsetMeasure m U /
        subsetMeasure m (intrinsicBall ρ o R)) := by
      rw [mul_div_assoc', le_div_iff₀ hmBR_pos]
      refine (mul_le_mul_of_nonneg_left hmBR_le (by positivity)).trans_eq ?_
      rw [show (r_hat / R) ^ n' * (subsetMeasure m U * (γ * (R / r_hat) ^ n')) =
        γ * subsetMeasure m U * ((r_hat / R) ^ n' * (R / r_hat) ^ n') by ring, hmul_inv, mul_one]
    have hγ_le_invε : γ ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr ((mul_comm γ ε).trans_le hεγ_le)
    exact hstep1.trans (mul_le_mul_of_nonneg_right hγ_le_invε (div_nonneg hmU_pos.le hmBR_pos.le))
  have ht_ge_rhat2 : r_hat ^ 2 ≤ t := by
    have hrpow2 := Real.rpow_le_rpow (by positivity) hrpow_q (div_nonneg zero_le_two hn'_pos.le)
    rwa [← Real.rpow_mul (div_nonneg hr_hat_pos.le hR_pos.le), mul_div_cancel₀ _ hn'_pos.ne',
      Real.rpow_two, div_pow, div_le_iff₀ (sq_pos_of_pos hR_pos)] at hrpow2
  have heig := dirichletEigenvalue_ge_of_onDiagonal_volumeDoubling hG o hr_hat_pos.le
    (by linarith only [hr_hat_pos, hr_hatR])
    (by linarith only [hS, hr_hatR, jumpSize_nonneg b ρ]) hn hα hΦ hΨ hOD hVD hU hUsub
    ⟨ht_ge_rhat2, ht_le_R2⟩
  have hsqrt_div : Real.sqrt t / R = q ^ (1 / n') := by
    dsimp only [t]; rw [Real.sqrt_mul (Real.rpow_nonneg hq_pos.le _), Real.sqrt_sq hR_pos.le,
      mul_div_cancel_right₀ _ hR_pos.ne', Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le]
    congr 1; ring
  have hrpow_n_ge_q : q ≤ (Real.sqrt t / R) ^ n := by
    have hge := Real.rpow_le_rpow_of_exponent_ge (div_pos (Real.sqrt_pos.mpr ht_pos) hR_pos)
      (hsqrt_div ▸ Real.rpow_le_one hq_pos.le hq_le_1 (div_nonneg zero_le_one hn'_pos.le)) hnn'
    have hqn' : (Real.sqrt t / R) ^ n' = q := by
      rw [hsqrt_div, ← Real.rpow_mul hq_pos.le, one_div_mul_cancel hn'_pos.ne', Real.rpow_one]
    rwa [hqn'] at hge
  let K : ℝ := (2 : ℝ) ^ (18 * n) * α ^ 11 * Φ ^ 10 * Ψ
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hinner_ge_e : Real.exp 1 ≤ (1 / K) *
      (subsetMeasure m (intrinsicBall ρ o R) / subsetMeasure m U) * (Real.sqrt t / R) ^ n := by
    have hprod_eq : (1 / K) * (subsetMeasure m (intrinsicBall ρ o R) / subsetMeasure m U) * q =
        (1 / K) * (1 / ε) := by
      dsimp only [q]; field_simp [hK_pos.ne', hmU_pos.ne', hmBR_pos.ne', hε_pos.ne']
    exact (hcase1.trans_eq hprod_eq.symm).trans
      (mul_le_mul_of_nonneg_left hrpow_n_ge_q (by positivity))
  have hlog_ge_1 : 1 ≤ Real.log ((1 / K) *
      (subsetMeasure m (intrinsicBall ρ o R) / subsetMeasure m U) * (Real.sqrt t / R) ^ n) := by
    have hl := Real.log_le_log (Real.exp_pos 1) hinner_ge_e; rwa [Real.log_exp] at hl
  have h1t_le_eig : 1 / t ≤ dirichletEigenvalue b m U :=
    (le_mul_of_one_le_right (one_div_nonneg.mpr ht_pos.le) hlog_ge_1).trans heig
  have hε_pow_le : ε ^ (2 / n) ≤ ε ^ (2 / n') :=
    Real.rpow_le_rpow_of_exponent_ge hε_pos ((le_mul_of_one_le_right hε_pos.le hγ).trans hεγ_le)
      (div_le_div_of_nonneg_left zero_le_two hn hnn')
  have h1t_eq : 1 / t = (ε ^ (2 / n') / R ^ 2) *
      (subsetMeasure m (intrinsicBall ρ o R) / subsetMeasure m U) ^ (2 / n') := by
    have h1q : 1 / q = ε * (subsetMeasure m (intrinsicBall ρ o R) / subsetMeasure m U) := by
      dsimp only [q]; field_simp [hε_pos.ne', hmU_pos.ne', hmBR_pos.ne']
    have hsplit : 1 / t = (1 / q ^ (2 / n')) * (1 / R ^ 2) := by
      dsimp only [t]; field_simp [hR_pos.ne', (Real.rpow_pos_of_pos hq_pos _).ne']
    rw [hsplit, show 1 / q ^ (2 / n') = (1 / q) ^ (2 / n') by
      rw [Real.div_rpow zero_le_one hq_pos.le, Real.one_rpow],
      h1q, Real.mul_rpow hε_pos.le (div_nonneg hmBR_pos.le hmU_pos.le)]; ring
  rw [h1t_eq] at h1t_le_eig
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hε_pow_le (sq_nonneg R))
    (Real.rpow_nonneg (div_nonneg hmBR_pos.le hmU_pos.le) _)).trans h1t_le_eig

/-- Derivation of the relative Faber-Krahn inequality $FK(r, r, a, n')$ at $o \in X$ from
$O(\hat r, 2 A r, \alpha \Psi)$, $V(\hat r, 2 A r, \alpha \Phi, n)$ in $B_o(A r)$, and
worst-measure bounds when $A \ge \mathrm{choiceScaleA}$ and $2 A r \le \mathrm{diam}(X)$. -/
theorem faberKrahn_of_onDiagonal_volumeDoubling_choice {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r_hat r A γ α Φ Ψ n n' : ℝ}
    (hS : 32 * jumpSize b ρ ≤ 8 * r_hat) (hr_hat : 8 * r_hat ≤ r)
    (hdiam : ENNReal.ofReal (2 * A * r) ≤ intrinsicDiam ρ)
    (hn : 0 < n) (hnn' : n ≤ n') (hγ : 1 ≤ γ) (hα : 1 ≤ α) (hΦ : 1 ≤ Φ) (hΨ : 1 ≤ Ψ)
    (hA : choiceScaleA n γ α Φ Ψ ≤ A)
    (hmeas_r : subsetMeasure m (intrinsicBall ρ o r) *
      setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) ≤ γ * (r / r_hat) ^ n')
    (hmeas_Ar : subsetMeasure m (intrinsicBall ρ o (A * r)) *
      setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o (A * r)) ≤ γ * (A * r / r_hat) ^ n')
    (hOD : OnDiagonalBound b m ρ r_hat (2 * A * r) (fun _ _ ↦ α * Ψ) (intrinsicBall ρ o (A * r)))
    (hVD : VolumeDoubling m ρ r_hat (2 * A * r) (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n)
      (intrinsicBall ρ o (A * r))) :
    let a := (1 / (γ * α ^ 11 * Real.log A)) ^ (2 / n) * (1 / A ^ 2)
    FaberKrahn b m ρ r r (fun _ _ ↦ a) (fun _ _ ↦ n') {o} := by
  rcases eq_or_lt_of_le (by linarith [jumpSize_nonneg b ρ] : 0 ≤ r) with rfl | hr_pos
  · intro a; exact faberKrahn_zero_radius hG o _ _
  · intro a x hx r₀ hr₀ U hU hUsub
    rw [Set.mem_singleton_iff.mp hx, le_antisymm hr₀.2 hr₀.1] at hUsub ⊢
    obtain ⟨h8_lt_A, hε_pos, _, _, hcase2_A⟩ := choiceScaleA_estimates hn hγ hα hΦ hΨ hA
    have hA_pos : 0 < A := by linarith only [h8_lt_A]
    have hAr_pos : 0 < A * r := mul_pos hA_pos hr_pos
    have hr_le_Ar : r ≤ A * r := by nlinarith only [h8_lt_A, hr_pos]
    have hAr_le_2Ar : A * r ≤ 2 * A * r := by linarith only [hAr_pos]
    have hr_le_2Ar : r ≤ 2 * A * r := hr_le_Ar.trans hAr_le_2Ar
    have h8Ar : 8 * r_hat ≤ A * r := hr_hat.trans hr_le_Ar
    have hnt := nontrivial_of_pos_le_intrinsicDiam hG.isPseudometric.self
      (by linarith only [hAr_pos] : 0 < 2 * A * r) hdiam
    have hr_hat_pos : 0 < r_hat := by linarith [jumpSize_pos_of_nontrivial hG]
    let ε : ℝ := 2 / (γ * α ^ 11 * Real.log A)
    have hden : 0 < γ * α ^ 11 * Real.log A :=
      div_pos_iff.mp hε_pos |>.resolve_right (fun h ↦ by linarith only [h.1]) |>.2
    have hpow_le : (1 / (γ * α ^ 11 * Real.log A)) ^ (2 / n) ≤ ε ^ (2 / n) :=
      Real.rpow_le_rpow (one_div_nonneg.mpr hden.le)
        (div_le_div_of_nonneg_right one_le_two hden.le) (div_nonneg zero_le_two hn.le)
    have hmU_pos := subsetMeasure_pos_of_nonempty_finite hG.hm hU ((hG.hballs o r).subset hUsub)
    have hmBr_pos := subsetMeasure_intrinsicBall_pos hG o hr_pos.le
    have hsub_r_Ar : intrinsicBall ρ o r ⊆ intrinsicBall ρ o (A * r) :=
      intrinsicBall_mono hr_le_Ar
    by_cases hsmall : subsetMeasure m U ≤ ε * subsetMeasure m (intrinsicBall ρ o r)
    · have hOD_r : OnDiagonalBound b m ρ r_hat r (fun _ _ ↦ α * Ψ) (intrinsicBall ρ o r) :=
        fun z hz t ht htIcc ↦ hOD z (hsub_r_Ar hz) t ht
          ⟨htIcc.1, htIcc.2.trans (pow_le_pow_left₀ hr_pos.le hr_le_2Ar 2)⟩
      have hVD_r : VolumeDoubling m ρ r_hat r (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n)
          (intrinsicBall ρ o r) :=
        fun z hz s R hs hR hRr ↦ hVD z (hsub_r_Ar hz) s R hs hR (hRr.trans hr_le_2Ar)
      have heig := dirichletEigenvalue_ge_of_small_measure hG o hr_hat_pos hr_hat hS hn hnn'
        hγ hα hΦ hΨ hA hmeas_r hOD_r hVD_r hU hUsub hsmall
      have ha_le_ε : a ≤ ε ^ (2 / n) := by
        dsimp only [a]; exact (mul_le_mul hpow_le
          ((div_le_one (sq_pos_of_pos hA_pos)).mpr (by nlinarith only [h8_lt_A]))
          (one_div_nonneg.mpr (sq_nonneg A))
          (Real.rpow_pos_of_pos hε_pos _).le).trans_eq (mul_one _)
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha_le_ε (sq_nonneg r))
        (Real.rpow_pos_of_pos (div_pos hmBr_pos hmU_pos) _).le).trans heig
    · push Not at hsmall
      let η : ℝ := (2 : ℝ) ^ (-(21 * n)) * α ^ (-10 : ℝ) * Φ ^ (-10 : ℝ)
      have hVD_Ar : VolumeDoubling m ρ r_hat (A * r) (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n)
          (intrinsicBall ρ o (A * r)) :=
        fun z hz s R hs hR hRAr ↦ hVD z hz s R hs hR (hRAr.trans hAr_le_2Ar)
      have hOD_Ar : OnDiagonalBound b m ρ r_hat (A * r) (fun _ _ ↦ α * Ψ)
          (intrinsicBall ρ o (A * r)) :=
        fun z hz t ht htIcc ↦ hOD z hz t ht
          ⟨htIcc.1, htIcc.2.trans (pow_le_pow_left₀ hAr_pos.le hAr_le_2Ar 2)⟩
      have hrev := reverse_volumeDoubling hG o hS h8Ar
        (by rwa [show 2 * (A * r) = 2 * A * r by ring]) hn hα hΦ hVD_Ar
        (r₁ := r) (r₂ := (A / 2) * r) (by linarith only [hr_hat, hr_hat_pos])
        (by nlinarith only [h8_lt_A, hr_pos]) (by linarith only [hAr_pos])
      have hη_le_1 : η ≤ 1 := by
        dsimp only [η]; exact (mul_le_mul (mul_le_mul
          (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith only [hn]))
          (Real.rpow_le_one_of_one_le_of_nonpos hα (by norm_num))
          (Real.rpow_pos_of_pos (zero_lt_one.trans_le hα) _).le zero_le_one)
          (Real.rpow_le_one_of_one_le_of_nonpos hΦ (by norm_num))
          (Real.rpow_pos_of_pos (zero_lt_one.trans_le hΦ) _).le (by norm_num)).trans_eq
          (by norm_num)
      have hhalf_η_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ η := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hη_le_1
      have h1_ε_le : 1 / ε ≤ (1 / 2) * ((A / 2) * r / r) ^ η := by
        rw [mul_div_cancel_right₀ _ hr_pos.ne', show A / 2 = A * (1 / 2) by ring,
          Real.mul_rpow hA_pos.le (by norm_num)]
        have hc2 : 4 * (1 / ε) ≤ A ^ η := by rw [← div_eq_mul_one_div]; exact hcase2_A
        exact (by linarith only [hc2] : 1 / ε ≤ (1 / 2) * A ^ η * (1 / 2)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hhalf_η_ge (by positivity))
      have hmBr_le_ε_Ar : subsetMeasure m (intrinsicBall ρ o r) ≤
          ε * subsetMeasure m (intrinsicBall ρ o (A * r)) := by
        have hstep := (mul_le_mul_of_nonneg_right h1_ε_le hmBr_pos.le).trans
          (hrev.trans (subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs o (A * r))
            (intrinsicBall_mono (by linarith only [hAr_pos]))))
        rwa [one_div_mul_eq_div, div_le_iff₀ hε_pos, mul_comm _ ε] at hstep
      have heig := dirichletEigenvalue_ge_of_small_measure hG o hr_hat_pos h8Ar hS hn hnn'
        hγ hα hΦ hΨ hA hmeas_Ar hOD_Ar hVD_Ar hU (hUsub.trans hsub_r_Ar)
        ((subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs o r) hUsub).trans hmBr_le_ε_Ar)
      have hmBr_le_Ar := subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs o (A * r)) hsub_r_Ar
      have hrat_mono : (subsetMeasure m (intrinsicBall ρ o r) / subsetMeasure m U) ^ (2 / n') ≤
          (subsetMeasure m (intrinsicBall ρ o (A * r)) / subsetMeasure m U) ^ (2 / n') :=
        Real.rpow_le_rpow (div_nonneg hmBr_pos.le hmU_pos.le)
          (div_le_div_of_nonneg_right hmBr_le_Ar hmU_pos.le)
          (div_nonneg zero_le_two (hn.trans_le hnn').le)
      have hcoeff_le : a / r ^ 2 ≤ ε ^ (2 / n) / (A * r) ^ 2 :=
        (by dsimp only [a]; ring :
          a / r ^ 2 = (1 / (γ * α ^ 11 * Real.log A)) ^ (2 / n) / (A * r) ^ 2).trans_le
          (div_le_div_of_nonneg_right hpow_le (sq_nonneg (A * r)))
      exact (mul_le_mul hcoeff_le hrat_mono (Real.rpow_pos_of_pos (div_pos hmBr_pos hmU_pos) _).le
        (div_nonneg (Real.rpow_pos_of_pos hε_pos _).le (sq_nonneg (A * r)))).trans heig

end ChoiceScaleAndCoreLemma

/-! ### Normalizing Measure and Fixed-Dimension Converse Faber-Krahn Theorems -/

section NormalizingAndFixedDimension

/-- Explicit $\gamma$-parameter $\gamma_{\mathrm{norm}}(n, \alpha, R_1) =
2^{19 n} \alpha^{10} \max(1, R_1^n)$ for the normalizing measure $m = \deg_b$ (independent of $A$,
$R_2$, and $o$). -/
noncomputable def normalizingGamma (n α R₁ : ℝ) : ℝ :=
  (2 : ℝ) ^ (19 * n) * α ^ 10 * max 1 (R₁ ^ n)

lemma normalizingGamma_def (n α R₁ : ℝ) :
    normalizingGamma n α R₁ = (2 : ℝ) ^ (19 * n) * α ^ 10 * max 1 (R₁ ^ n) := by
  unfold normalizingGamma; rfl

/-- On any finite nonempty subset $B \subseteq X$, there exists $x^* \in B$ achieving
$\mathrm{setSup}\, f\, B = |f(x^*)|$. -/
lemma exists_mem_eq_setSup_of_finite {α : Type*} (f : α → ℝ) {B : Set α}
    (hfin : B.Finite) (hne : B.Nonempty) : ∃ x ∈ B, setSup f B = |f x| := by
  let s : Finset α := hfin.toFinset; have hs_coe : (s : Set α) = B := hfin.coe_toFinset
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s (fun z ↦ |f z|)
    (Finset.coe_nonempty.mp (hs_coe.symm ▸ hne))
  have hxB : x ∈ B := hs_coe ▸ Finset.mem_coe.mpr hx
  refine ⟨x, hxB, le_antisymm ?_ (abs_le_setSup_of_finite hfin hxB)⟩
  rw [setSup_def]
  exact csSup_le (hne.image _) fun _ ⟨z, hz, h⟩ ↦ h ▸ hmax z (hfin.mem_toFinset.mpr hz)

variable {X : Type*}

/-- Under `combinatorialDist`, every ball of radius $1 / 2$ reduces to its center $\{x\}$. -/
private lemma intrinsicBall_combinatorialDist_half {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (x : X) :
    intrinsicBall (combinatorialDist b hb) x (1 / 2) = {x} := by
  let G := supportGraph b hb; ext y; rw [mem_intrinsicBall, Set.mem_singleton_iff]
  refine ⟨fun hle ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hne
    have hge1 : 1 ≤ combinatorialDist b hb x y := by
      obtain ⟨p⟩ := hconn x y; rw [combinatorialDist_def, SimpleGraph.weightedDist_def]
      refine le_csInf ⟨p.weight (fun _ _ ↦ 1), p, rfl⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ ?_
      cases q with
      | nil => exact False.elim (hne rfl)
      | cons _ r =>
        rw [SimpleGraph.Walk.weight_cons]
        linarith [SimpleGraph.Walk.weight_nonneg (w := fun _ _ ↦ (1 : ℝ))
          (fun _ _ _ ↦ zero_le_one) r]
    linarith
  · subst hy; rw [combinatorialDist_def, G.weightedDist_self (fun _ _ _ ↦ zero_le_one)]; norm_num

/-- Localized relative Faber-Krahn inequality for the normalizing measure $m = \deg_b$ and fixed
dimension $n > 0$ from $O(R_1, 2 A R_2, \alpha)$ and $V(2 A R_2, \alpha, n)$ in $B_o(A R_2)$
with $A = \mathrm{choiceScaleA}(n, \gamma_{\mathrm{norm}}, \alpha, 1, 1)$. -/
theorem faberKrahn_normalizing_of_onDiagonal_volumeDoubling {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (o : X) {R₁ R₂ α n : ℝ}
    (hR₁ : 32 ≤ 8 * R₁) (hR₁₂ : 8 * R₁ ≤ R₂) (hn : 0 < n) (hα : 1 ≤ α)
    (hdiam : ENNReal.ofReal (2 * choiceScaleA n (normalizingGamma n α R₁) α 1 1 * R₂) ≤
      intrinsicDiam (combinatorialDist b hb))
    (hOD : OnDiagonalBound b (weightedDegree b) (combinatorialDist b hb) R₁
      (2 * choiceScaleA n (normalizingGamma n α R₁) α 1 1 * R₂) (fun _ _ ↦ α)
      (intrinsicBall (combinatorialDist b hb) o
        (choiceScaleA n (normalizingGamma n α R₁) α 1 1 * R₂)))
    (hVD : VolumeDoublingUpTo (weightedDegree b) (combinatorialDist b hb)
      (2 * choiceScaleA n (normalizingGamma n α R₁) α 1 1 * R₂) (fun _ _ _ ↦ α) (fun _ _ ↦ n)
      (intrinsicBall (combinatorialDist b hb) o
        (choiceScaleA n (normalizingGamma n α R₁) α 1 1 * R₂))) :
    let γ := normalizingGamma n α R₁; let A := choiceScaleA n γ α 1 1
    let a := (1 / (γ * α ^ 11 * Real.log A)) ^ (2 / n) * (1 / A ^ 2)
    FaberKrahn b (weightedDegree b) (combinatorialDist b hb) R₂ R₂
      (fun _ _ ↦ a) (fun _ _ ↦ n) {o} := by
  intro γ A a; let m := weightedDegree b; let ρ := combinatorialDist b hb
  have hγ_ge : 1 ≤ γ := by
    dsimp only [γ]; rw [normalizingGamma_def]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by linarith only [hn]))
        (one_le_pow₀ hα)) (le_max_left 1 _)
  have hA_gt : 1 < A := one_lt_choiceScaleA (zero_lt_one.trans_le hγ_ge)
    (zero_lt_one.trans_le hα) zero_lt_one zero_lt_one
  have hR₁_pos : 0 < R₁ := by linarith only [hR₁]
  have hR₂_pos : 0 < R₂ := by linarith only [hR₁, hR₁₂]
  have hnt := nontrivial_of_pos_le_intrinsicDiam
    (fun v ↦ by rw [combinatorialDist_def,
      (supportGraph b hb).weightedDist_self (fun _ _ _ ↦ zero_le_one)])
    (mul_pos (mul_pos two_pos (zero_lt_one.trans hA_gt)) hR₂_pos) hdiam
  have hG := isIntrinsicPathMetric_normalizing hb hfin hconn
  have hS_eq := jumpSize_combinatorialDist_eq_one hb hconn
  have hmeas_bound : ∀ R : ℝ, R₂ ≤ R → R ≤ A * R₂ →
      subsetMeasure m (intrinsicBall ρ o R) *
        setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o R) ≤ γ * (R / R₁) ^ n := by
    intro R hR_ge hR_le; have hR_pos : 0 < R := hR₂_pos.trans_le hR_ge
    obtain ⟨x_star, hx_star, hsup_eq⟩ := exists_mem_eq_setSup_of_finite (fun x ↦ 1 / m x)
      (hG.hballs o R) ⟨o, self_mem_intrinsicBall hG.isPseudometric o hR_pos.le⟩
    rw [hsup_eq, abs_of_pos (one_div_pos.mpr (hG.hm x_star))]
    have hsub_Ar : intrinsicBall ρ o R ⊆ intrinsicBall ρ o (A * R₂) := intrinsicBall_mono hR_le
    have hR_le_2AR₂ : R ≤ 2 * A * R₂ := by nlinarith only [hR_le, hA_gt, hR₂_pos]
    have hVD_quarter : VolumeDoubling m ρ (R / 4) R (fun _ _ _ ↦ α * 1) (fun _ _ ↦ n)
        (intrinsicBall ρ o R) := fun z hz s S hs hS1 hSR ↦ by
      simpa only [mul_one] using hVD z (hsub_Ar hz) s S
        (by linarith only [hR_pos, hs]) hS1 (hSR.trans hR_le_2AR₂)
    have hcmp := subsetMeasure_ball_le_of_volumeDoubling hG o
      (by rw [hS_eq]; linarith only [hR₁, hR₁₂, hR_ge]) hn hα le_rfl hVD_quarter
      (self_mem_intrinsicBall hG.isPseudometric o hR_pos.le) hx_star
    have hdbl_half := hVD x_star (hsub_Ar hx_star) (1 / 2) R (by norm_num)
      (by linarith only [hR₁, hR₁₂, hR_ge]) hR_le_2AR₂
    dsimp only at hdbl_half
    rw [intrinsicBall_combinatorialDist_half hb hconn x_star, subsetMeasure_singleton,
      show R / (1 / 2) = 2 * R by ring, Real.mul_rpow two_pos.le hR_pos.le] at hdbl_half
    have hdiv_x : subsetMeasure m (intrinsicBall ρ o R) * (1 / m x_star) ≤
        (2 : ℝ) ^ (19 * n) * α ^ 10 * R ^ n := by
      have hpow19 : (2 : ℝ) ^ (18 * n) * (2 : ℝ) ^ n = (2 : ℝ) ^ (19 * n) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      rw [one_pow, mul_one] at hcmp
      have h1 := mul_le_mul_of_nonneg_right hcmp (one_div_nonneg.mpr (hG.hm.nonneg x_star))
      have h2 := mul_le_mul_of_nonneg_left hdbl_half
        (mul_nonneg (Real.rpow_pos_of_pos two_pos (18 * n)).le
          (pow_nonneg (zero_le_one.trans hα) 9))
      have h3 : (2 : ℝ) ^ (18 * n) * α ^ 9 *
          (subsetMeasure (weightedDegree b) (intrinsicBall (combinatorialDist b hb) x_star R) /
            weightedDegree b x_star) ≤ (2 : ℝ) ^ (19 * n) * α ^ 10 * R ^ n :=
        h2.trans_eq (by rw [← hpow19]; ring)
      rw [div_eq_mul_one_div, ← mul_assoc] at h3
      exact h1.trans h3
    have hR_split : R ^ n ≤ max 1 (R₁ ^ n) * (R / R₁) ^ n := by
      rw [show R ^ n = R₁ ^ n * (R / R₁) ^ n by
        rw [← Real.mul_rpow hR₁_pos.le (div_nonneg hR_pos.le hR₁_pos.le),
          mul_div_cancel₀ _ hR₁_pos.ne']]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)
    exact (hdiv_x.trans (mul_le_mul_of_nonneg_left hR_split (by positivity))).trans_eq
      (by dsimp only [γ]; rw [normalizingGamma_def]; ring)
  exact faberKrahn_of_onDiagonal_volumeDoubling_choice hG o
    (by rw [hS_eq]; linarith only [hR₁]) hR₁₂ hdiam hn le_rfl hγ_ge hα le_rfl le_rfl le_rfl
    (hmeas_bound R₂ le_rfl (by nlinarith only [hA_gt, hR₂_pos]))
    (hmeas_bound (A * R₂) (by nlinarith only [hA_gt, hR₂_pos]) le_rfl)
    (by simpa only [mul_one] using hOD)
    (fun z hz s R hs hRs hRmax ↦ by
      simpa only [mul_one] using hVD z hz s R (hR₁_pos.trans_le hs) hRs hRmax)

/-- Fixed-dimension choice theorem: under $32 S \le 8 \hat r \le r$, $2 A r \le \mathrm{diam}(X)$,
$O(\hat r, 2 A r, \alpha \Psi)$, and $V(\hat r, 2 A r, \alpha \Phi, n)$ in $B_o(A r)$ with
$A \ge \mathrm{choiceScaleA}$, $FK(r, r, a, n')$ holds in $\{o\}$. -/
theorem faberKrahn_fixedDimension_of_onDiagonal_volumeDoubling {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {r_hat r A γ α Φ Ψ n n' : ℝ}
    (hS : 32 * jumpSize b ρ ≤ 8 * r_hat) (hr_hat : 8 * r_hat ≤ r)
    (hdiam : ENNReal.ofReal (2 * A * r) ≤ intrinsicDiam ρ)
    (hn : 0 < n) (hγ : 1 ≤ γ) (hα : 1 ≤ α) (hΦ : 1 ≤ Φ) (hΨ : 1 ≤ Ψ)
    (hA : choiceScaleA n γ α Φ Ψ ≤ A)
    (hn' : max n (Real.log (max 1 (γ⁻¹ * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o (A * r)) *
        subsetMeasure m (intrinsicBall ρ o (A * r)))) / Real.log (r / r_hat)) ≤ n')
    (hOD : OnDiagonalBound b m ρ r_hat (2 * A * r) (fun _ _ ↦ α * Ψ) (intrinsicBall ρ o (A * r)))
    (hVD : VolumeDoubling m ρ r_hat (2 * A * r) (fun _ _ _ ↦ α * Φ) (fun _ _ ↦ n)
      (intrinsicBall ρ o (A * r))) :
    let a := (1 / (γ * α ^ 11 * Real.log A)) ^ (2 / n) * (1 / A ^ 2)
    FaberKrahn b m ρ r r (fun _ _ ↦ a) (fun _ _ ↦ n') {o} := by
  have hnn' : n ≤ n' := (le_max_left _ _).trans hn'
  rcases eq_or_lt_of_le (by linarith [jumpSize_nonneg b ρ] : 0 ≤ r) with rfl | hr_pos
  · intro a; exact faberKrahn_zero_radius hG o _ _
  · obtain ⟨h8_lt_A, _, _, _, _⟩ := choiceScaleA_estimates hn hγ hα hΦ hΨ hA
    have hA_ge_1 : 1 ≤ A := by linarith only [h8_lt_A]
    have hnt := nontrivial_of_pos_le_intrinsicDiam hG.isPseudometric.self
      (by nlinarith only [h8_lt_A, hr_pos]) hdiam
    have hr_hat_pos : 0 < r_hat := by linarith [jumpSize_pos_of_nontrivial hG]
    have hrat_ge_8 : 8 ≤ r / r_hat := (le_div_iff₀ hr_hat_pos).mpr (by linarith only [hr_hat])
    let M_Ar := max 1 (γ⁻¹ * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o (A * r)) *
      subsetMeasure m (intrinsicBall ρ o (A * r)))
    have hlog_le : Real.log M_Ar ≤ n' * Real.log (r / r_hat) := (div_le_iff₀
      (Real.log_pos (by linarith only [hrat_ge_8]))).mp ((le_max_right _ _).trans hn')
    have hM_le_rpow : M_Ar ≤ (r / r_hat) ^ n' := by
      rw [Real.rpow_def_of_pos (by linarith only [hrat_ge_8] : 0 < r / r_hat)]
      exact (Real.exp_log (zero_lt_one.trans_le (le_max_left 1 _))).symm.trans_le
        (Real.exp_le_exp.mpr (by linarith only [hlog_le]))
    have hAr_bound : subsetMeasure m (intrinsicBall ρ o (A * r)) *
        setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o (A * r)) ≤ γ * (r / r_hat) ^ n' := by
      have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
      exact (by field_simp [hγ0.ne'] : subsetMeasure m (intrinsicBall ρ o (A * r)) *
          setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o (A * r)) =
        γ * (γ⁻¹ * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o (A * r)) *
          subsetMeasure m (intrinsicBall ρ o (A * r)))).trans_le
        (mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans hM_le_rpow) hγ0.le)
    have hsub_r_Ar : intrinsicBall ρ o r ⊆ intrinsicBall ρ o (A * r) :=
      intrinsicBall_mono (le_mul_of_one_le_left hr_pos.le hA_ge_1)
    have hsup_mono : setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) ≤
        setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o (A * r)) := by
      obtain ⟨x_star, hx_star, hsup_eq⟩ := exists_mem_eq_setSup_of_finite (fun x ↦ 1 / m x)
        (hG.hballs o r) ⟨o, self_mem_intrinsicBall hG.isPseudometric o hr_pos.le⟩
      rw [hsup_eq]
      exact abs_le_setSup_of_finite (hG.hballs o (A * r)) (f := fun x ↦ 1 / m x)
        (hsub_r_Ar hx_star)
    have hmeas_r : subsetMeasure m (intrinsicBall ρ o r) *
        setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) ≤ γ * (r / r_hat) ^ n' :=
      (mul_le_mul (subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs o (A * r)) hsub_r_Ar)
        hsup_mono (setSup_nonneg _ _) (subsetMeasure_nonneg hG.hm.nonneg _)).trans hAr_bound
    have hmeas_Ar : subsetMeasure m (intrinsicBall ρ o (A * r)) *
        setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o (A * r)) ≤ γ * (A * r / r_hat) ^ n' :=
      hAr_bound.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith only [hrat_ge_8])
          (div_le_div_of_nonneg_right (le_mul_of_one_le_left hr_pos.le hA_ge_1) hr_hat_pos.le)
          (hn.trans_le hnn').le) (zero_le_one.trans hγ))
    exact faberKrahn_of_onDiagonal_volumeDoubling_choice hG o hS hr_hat hdiam hn hnn'
      hγ hα hΦ hΨ hA hmeas_r hmeas_Ar hOD hVD

end NormalizingAndFixedDimension

/-! ### One-Hop Double-Ball Eigenvalue Lower Bound and Growth-Based Converse Lemma -/

section OneHopDoubleBallConverse

variable {X : Type*}

/-- One-hop a priori Dirichlet eigenvalue lower bound for $U \subseteq B_o(r) \subseteq
B_o(R_{\mathrm{big}})$ ($r \le R_{\mathrm{big}}$) requiring $O(\hat r, R_{\mathrm{big}}, \alpha_O
\Psi)$ and $V(\hat r, 2 R_{\mathrm{big}}, \alpha_V \Phi, n)$ only on the inner ball $B_o(r)$,
via the direct inclusion $B_o(R_{\mathrm{big}}) \subseteq B_x(2 R_{\mathrm{big}})$ for
$x \in U$. -/
theorem dirichletEigenvalue_ge_of_onDiagonal_volumeDoubling_doubleBall {b : X → X → ℝ}
    {m : X → ℝ} {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X)
    {r_hat r R_big n α_O α_V Φ Ψ : ℝ} (hr_hat0 : 0 ≤ r_hat) (hr_Rbig : r ≤ R_big)
    (hr_hat_Rbig : r_hat ≤ R_big) (hαO : 1 ≤ α_O) (hαV : 1 ≤ α_V)
    (hΦ : 1 ≤ Φ) (hΨ : 1 ≤ Ψ)
    (hOD : OnDiagonalBound b m ρ r_hat R_big (fun _ _ ↦ α_O * Ψ) (intrinsicBall ρ o r))
    (hVD : VolumeDoubling m ρ r_hat (2 * R_big) (fun _ _ _ ↦ α_V * Φ) (fun _ _ ↦ n)
      (intrinsicBall ρ o r))
    {U : Set X} (hU : U.Nonempty) (hUsub : U ⊆ intrinsicBall ρ o r)
    {t : ℝ} (htIcc : t ∈ Set.Icc (r_hat ^ 2) (R_big ^ 2)) :
    (1 / t) * Real.log
      ((1 / ((2 : ℝ) ^ n * α_O * α_V * Φ * Ψ)) *
        (subsetMeasure m (intrinsicBall ρ o R_big) / subsetMeasure m U) *
        (Real.sqrt t / R_big) ^ n) ≤
      dirichletEigenvalue b m U := by
  have ht_nonneg : 0 ≤ t := (sq_nonneg r_hat).trans htIcc.1
  rcases eq_or_lt_of_le ht_nonneg with rfl | ht_pos
  · simp only [div_zero, zero_mul]
    exact dirichletEigenvalue_nonneg hG.hb hG.hm U
  · have hR_pos : 0 < R_big := by
      have hR0 : 0 ≤ R_big := hr_hat0.trans hr_hat_Rbig
      nlinarith [htIcc.2]
    have hr_nonneg : 0 ≤ r := by
      have ⟨u₀, hu₀⟩ := hU
      exact (hG.isPseudometric.nonneg o u₀).trans (mem_intrinsicBall.mp (hUsub hu₀))
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hst_ge : r_hat ≤ Real.sqrt t :=
      (Real.sqrt_sq hr_hat0).symm.trans_le (Real.sqrt_le_sqrt htIcc.1)
    have hst_le : Real.sqrt t ≤ R_big :=
      (Real.sqrt_le_sqrt htIcc.2).trans_eq (Real.sqrt_sq hR_pos.le)
    have hUfin : U.Finite := (hG.hballs o r).subset hUsub
    let U₀ : Finset X := hUfin.toFinset
    have hU₀_coe : (U₀ : Set X) = U := hUfin.coe_toFinset
    have hU₀_ne : U₀.Nonempty := Finset.coe_nonempty.mp (hU₀_coe.symm ▸ hU)
    have hmU_pos : 0 < subsetMeasure m U := subsetMeasure_pos_of_nonempty_finite hG.hm hU hUfin
    have hmBR_pos : 0 < subsetMeasure m (intrinsicBall ρ o R_big) :=
      subsetMeasure_intrinsicBall_pos hG o hR_pos.le
    have hptwise : ∀ x ∈ U₀,
        m x * dirichletHeatKernel b m U₀ t x x ≤
          m x * (((2 : ℝ) ^ n * α_O * α_V * Φ * Ψ /
            subsetMeasure m (intrinsicBall ρ o R_big)) * (R_big / Real.sqrt t) ^ n) := by
      intro x hx₀
      have hxU : x ∈ U := hU₀_coe ▸ Finset.mem_coe.mpr hx₀
      have hxB : x ∈ intrinsicBall ρ o r := hUsub hxU
      have hmBt_pos : 0 < subsetMeasure m (intrinsicBall ρ x (Real.sqrt t)) :=
        subsetMeasure_intrinsicBall_pos hG x hst_pos.le
      have hB_sub : intrinsicBall ρ o R_big ⊆ intrinsicBall ρ x (2 * R_big) := by
        intro y hy
        rw [mem_intrinsicBall] at hxB hy ⊢
        calc ρ x y ≤ ρ x o + ρ o y := hG.isPseudometric.triangle x o y
          _ = ρ o x + ρ o y := by rw [hG.isPseudometric.symm x o]
          _ ≤ r + R_big := add_le_add hxB hy
          _ ≤ 2 * R_big := by linarith
      have hmono : subsetMeasure m (intrinsicBall ρ o R_big) ≤
          subsetMeasure m (intrinsicBall ρ x (2 * R_big)) :=
        subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs x (2 * R_big)) hB_sub
      have hdbl := (div_le_iff₀ hmBt_pos).mp
        (hVD x hxB (Real.sqrt t) (2 * R_big) hst_ge (by linarith) le_rfl)
      have h2R_eq : (2 * R_big / Real.sqrt t) ^ n = (2 : ℝ) ^ n * (R_big / Real.sqrt t) ^ n := by
        rw [mul_div_assoc, Real.mul_rpow zero_le_two (div_nonneg hR_pos.le hst_pos.le)]
      have hvol : subsetMeasure m (intrinsicBall ρ o R_big) ≤
          (2 : ℝ) ^ n * α_V * Φ * (R_big / Real.sqrt t) ^ n *
            subsetMeasure m (intrinsicBall ρ x (Real.sqrt t)) := by
        calc subsetMeasure m (intrinsicBall ρ o R_big)
            ≤ subsetMeasure m (intrinsicBall ρ x (2 * R_big)) := hmono
          _ ≤ α_V * Φ * (2 * R_big / Real.sqrt t) ^ n *
                subsetMeasure m (intrinsicBall ρ x (Real.sqrt t)) := hdbl
          _ = (2 : ℝ) ^ n * α_V * Φ * (R_big / Real.sqrt t) ^ n *
                subsetMeasure m (intrinsicBall ρ x (Real.sqrt t)) := by rw [h2R_eq]; ring
      have hinv : 1 / subsetMeasure m (intrinsicBall ρ x (Real.sqrt t)) ≤
          ((2 : ℝ) ^ n * α_V * Φ / subsetMeasure m (intrinsicBall ρ o R_big)) *
            (R_big / Real.sqrt t) ^ n := by
        rw [div_le_iff₀ hmBt_pos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmBR_pos]
        linarith
      have hp_le : dirichletHeatKernel b m U₀ t x x ≤
          (α_O * Ψ) * (1 / subsetMeasure m (intrinsicBall ρ x (Real.sqrt t))) := by
        rw [mul_one_div]
        exact (dirichletHeatKernel_le_minimalHeatKernel hG.hb hG.hm U₀ ht_pos.le x x).trans
          (hOD x hxB t ht_pos htIcc)
      refine mul_le_mul_of_nonneg_left ?_ (hG.hm.nonneg x)
      calc dirichletHeatKernel b m U₀ t x x
          ≤ (α_O * Ψ) * (1 / subsetMeasure m (intrinsicBall ρ x (Real.sqrt t))) := hp_le
        _ ≤ (α_O * Ψ) * (((2 : ℝ) ^ n * α_V * Φ /
              subsetMeasure m (intrinsicBall ρ o R_big)) * (R_big / Real.sqrt t) ^ n) :=
            mul_le_mul_of_nonneg_left hinv (mul_nonneg (zero_le_one.trans hαO)
              (zero_le_one.trans hΨ))
        _ = ((2 : ℝ) ^ n * α_O * α_V * Φ * Ψ /
              subsetMeasure m (intrinsicBall ρ o R_big)) * (R_big / Real.sqrt t) ^ n := by ring
    have htrace := exp_neg_dirichletEigenvalue_le_trace hG.hb hG.hm hU₀_ne t
    rw [hU₀_coe] at htrace
    have hsum_m : ∑ x ∈ U₀, m x = subsetMeasure m U := by
      rw [← hU₀_coe, subsetMeasure_coe_finset]
    let K : ℝ := (2 : ℝ) ^ n * α_O * α_V * Φ * Ψ
    have hK_pos : 0 < K := by
      dsimp only [K]
      exact mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
        (zero_lt_one.trans_le hαO)) (zero_lt_one.trans_le hαV)) (zero_lt_one.trans_le hΦ))
        (zero_lt_one.trans_le hΨ)
    have hexp_le : Real.exp (-(dirichletEigenvalue b m U * t)) ≤
        K * (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o R_big)) *
          (R_big / Real.sqrt t) ^ n := by
      calc Real.exp (-(dirichletEigenvalue b m U * t))
          ≤ ∑ x ∈ U₀, m x * dirichletHeatKernel b m U₀ t x x := htrace
        _ ≤ ∑ x ∈ U₀, m x * ((K / subsetMeasure m (intrinsicBall ρ o R_big)) *
              (R_big / Real.sqrt t) ^ n) := Finset.sum_le_sum hptwise
        _ = (∑ x ∈ U₀, m x) * ((K / subsetMeasure m (intrinsicBall ρ o R_big)) *
              (R_big / Real.sqrt t) ^ n) := (Finset.sum_mul _ _ _).symm
        _ = K * (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o R_big)) *
              (R_big / Real.sqrt t) ^ n := by rw [hsum_m]; ring
    let Q : ℝ := (1 / K) * (subsetMeasure m (intrinsicBall ρ o R_big) / subsetMeasure m U) *
      (Real.sqrt t / R_big) ^ n
    have hQ_pos : 0 < Q := mul_pos (mul_pos (one_div_pos.mpr hK_pos) (div_pos hmBR_pos hmU_pos))
      (Real.rpow_pos_of_pos (div_pos hst_pos hR_pos) n)
    have hrpow_mul : (Real.sqrt t / R_big) ^ n * (R_big / Real.sqrt t) ^ n = 1 := by
      have hmul1 : (Real.sqrt t / R_big) * (R_big / Real.sqrt t) = 1 := by
        field_simp [hst_pos.ne', hR_pos.ne']
      rw [← Real.mul_rpow (div_nonneg hst_pos.le hR_pos.le) (div_nonneg hR_pos.le hst_pos.le),
        hmul1, Real.one_rpow]
    have hQ_mul : Q * (K * (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o R_big)) *
        (R_big / Real.sqrt t) ^ n) = 1 := by
      dsimp only [Q]
      have hsub1 : (subsetMeasure m (intrinsicBall ρ o R_big) / subsetMeasure m U) *
          (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o R_big)) = 1 := by
        field_simp [hmU_pos.ne', hmBR_pos.ne']
      calc (1 / K) * (subsetMeasure m (intrinsicBall ρ o R_big) / subsetMeasure m U) *
            (Real.sqrt t / R_big) ^ n *
            (K * (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o R_big)) *
              (R_big / Real.sqrt t) ^ n)
          = ((1 / K) * K) *
              ((subsetMeasure m (intrinsicBall ρ o R_big) / subsetMeasure m U) *
                (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o R_big))) *
              ((Real.sqrt t / R_big) ^ n * (R_big / Real.sqrt t) ^ n) := by ring
        _ = 1 := by rw [one_div_mul_cancel hK_pos.ne', hsub1, hrpow_mul, mul_one, mul_one]
    have hQ_le_exp : Q ≤ Real.exp (dirichletEigenvalue b m U * t) := by
      have hmul : Q * Real.exp (-(dirichletEigenvalue b m U * t)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hexp_le hQ_pos.le).trans_eq hQ_mul
      calc Q
          = Q * (Real.exp (-(dirichletEigenvalue b m U * t)) *
              Real.exp (dirichletEigenvalue b m U * t)) := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ = (Q * Real.exp (-(dirichletEigenvalue b m U * t))) *
              Real.exp (dirichletEigenvalue b m U * t) := by ring
        _ ≤ 1 * Real.exp (dirichletEigenvalue b m U * t) :=
              mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = Real.exp (dirichletEigenvalue b m U * t) := one_mul _
    have hlog := Real.log_le_log hQ_pos hQ_le_exp
    rw [Real.log_exp] at hlog
    rw [one_div_mul_eq_div, div_le_iff₀ ht_pos]
    dsimp only [Q, K] at hlog
    linarith

/-- Small-measure Faber-Krahn bound via one-hop double-ball estimates with $\varepsilon = 2 /
(\gamma \ln A)$, requiring $\|1/m\|_{B_o(r)}$, $O$, and $V$ only on the inner ball $B_o(r)$. -/
private lemma dirichletEigenvalue_ge_of_small_measure_doubleBall {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X)
    {r_hat r R_big n n' γ α_O α_V Φ Ψ A : ℝ}
    (hr_hat_pos : 0 < r_hat) (hr_Rbig : r ≤ R_big) (hr_hat_Rbig : r_hat ≤ R_big)
    (hn : 0 < n) (hnn' : n ≤ n') (hγ : 1 ≤ γ) (hαO : 1 ≤ α_O) (hαV : 1 ≤ α_V)
    (hΦ : 1 ≤ Φ) (hΨ : 1 ≤ Ψ)
    (hA : Real.exp ((2 : ℝ) ^ (n + 2) * Real.exp 1 * α_O * α_V * Φ * Ψ) ≤ A)
    (hmeas : subsetMeasure m (intrinsicBall ρ o R_big) *
      setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) ≤ γ * (R_big / r_hat) ^ n')
    (hOD : OnDiagonalBound b m ρ r_hat R_big (fun _ _ ↦ α_O * Ψ) (intrinsicBall ρ o r))
    (hVD : VolumeDoubling m ρ r_hat (2 * R_big) (fun _ _ _ ↦ α_V * Φ) (fun _ _ ↦ n)
      (intrinsicBall ρ o r))
    {U : Set X} (hU : U.Nonempty) (hUsub : U ⊆ intrinsicBall ρ o r)
    (hU_small : subsetMeasure m U ≤
      (2 / (γ * Real.log A)) * subsetMeasure m (intrinsicBall ρ o R_big)) :
    let ε := 2 / (γ * Real.log A)
    (ε ^ (2 / n) / R_big ^ 2) *
      (subsetMeasure m (intrinsicBall ρ o R_big) / subsetMeasure m U) ^ (2 / n') ≤
      dirichletEigenvalue b m U := by
  intro ε
  have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
  have hαO0 : 0 < α_O := zero_lt_one.trans_le hαO
  have hαV0 : 0 < α_V := zero_lt_one.trans_le hαV
  have hΦ0 : 0 < Φ := zero_lt_one.trans_le hΦ
  have hΨ0 : 0 < Ψ := zero_lt_one.trans_le hΨ
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) :=
    (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)).trans_le
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
  have hprod : 1 ≤ α_O * α_V * Φ * Ψ :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hαO hαV) hΦ) hΨ
  have hexp_arg_ge_8 : 8 ≤ (2 : ℝ) ^ (n + 2) * Real.exp 1 * α_O * α_V * Φ * Ψ := by
    have h8 : 8 ≤ (2 : ℝ) ^ (n + 2) * Real.exp 1 := by nlinarith only [he2, h2_ge]
    linarith [mul_le_mul h8 hprod zero_le_one (by positivity)]
  have hA_gt_1 : 1 < A := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hA
  have hlogA_ge : (2 : ℝ) ^ (n + 2) * Real.exp 1 * α_O * α_V * Φ * Ψ ≤ Real.log A := by
    have hl := Real.log_le_log (Real.exp_pos _) hA
    rwa [Real.log_exp] at hl
  have hlogA_pos : 0 < Real.log A := lt_of_lt_of_le (by norm_num) (hexp_arg_ge_8.trans hlogA_ge)
  have hden_pos : 0 < γ * Real.log A := mul_pos hγ0 hlogA_pos
  have hε_pos : 0 < ε := div_pos two_pos hden_pos
  have hεγ_le : ε * γ ≤ 1 := by
    dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_one hden_pos]
    have h2 : 2 ≤ Real.log A := by linarith [hexp_arg_ge_8.trans hlogA_ge]
    nlinarith only [hγ0, h2]
  have hR_pos : 0 < R_big := hr_hat_pos.trans_le hr_hat_Rbig
  have hn'_pos : 0 < n' := hn.trans_le hnn'
  have hUfin : U.Finite := (hG.hballs o r).subset hUsub
  have hmU_pos : 0 < subsetMeasure m U := subsetMeasure_pos_of_nonempty_finite hG.hm hU hUfin
  have hmBR_pos : 0 < subsetMeasure m (intrinsicBall ρ o R_big) :=
    subsetMeasure_intrinsicBall_pos hG o hR_pos.le
  let q : ℝ := (1 / ε) * (subsetMeasure m U / subsetMeasure m (intrinsicBall ρ o R_big))
  have hq_pos : 0 < q := mul_pos (one_div_pos.mpr hε_pos) (div_pos hmU_pos hmBR_pos)
  have hq_le_1 : q ≤ 1 := by
    dsimp only [q]; rwa [one_div_mul_eq_div, div_le_one hε_pos, div_le_iff₀ hmBR_pos]
  let t : ℝ := q ^ (2 / n') * R_big ^ 2
  have ht_pos : 0 < t := mul_pos (Real.rpow_pos_of_pos hq_pos _) (sq_pos_of_pos hR_pos)
  have ht_le_R2 : t ≤ R_big ^ 2 := (mul_le_mul_of_nonneg_right
    (Real.rpow_le_one hq_pos.le hq_le_1 (div_nonneg zero_le_two hn'_pos.le))
    (sq_nonneg R_big)).trans_eq (one_mul _)
  have ⟨u₀, hu₀⟩ := hU
  have hmu₀_le : m u₀ ≤ subsetMeasure m U := (subsetMeasure_singleton m u₀).symm.trans_le
    (subsetMeasure_mono_of_finite hG.hm.nonneg hUfin (Set.singleton_subset_iff.mpr hu₀))
  have hinv_le : 1 / m u₀ ≤ setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) := by
    have habs := abs_le_setSup_of_finite (hG.hballs o r) (f := fun x ↦ 1 / m x) (hUsub hu₀)
    rwa [abs_of_pos (one_div_pos.mpr (hG.hm u₀))] at habs
  have h1_le_prod : 1 ≤ subsetMeasure m U * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) :=
    (mul_one_div_cancel (hG.hm.ne_zero u₀)).symm.trans_le
      (mul_le_mul hmu₀_le hinv_le (one_div_nonneg.mpr (hG.hm.nonneg u₀)) hmU_pos.le)
  have hrpow_q : (r_hat / R_big) ^ n' ≤ q := by
    have hmul_inv : (r_hat / R_big) ^ n' * (R_big / r_hat) ^ n' = 1 := by
      rw [← Real.mul_rpow (div_nonneg hr_hat_pos.le hR_pos.le)
        (div_nonneg hR_pos.le hr_hat_pos.le),
        show (r_hat / R_big) * (R_big / r_hat) = 1 by field_simp [hr_hat_pos.ne', hR_pos.ne'],
        Real.one_rpow]
    have hmBR_le : subsetMeasure m (intrinsicBall ρ o R_big) ≤
        subsetMeasure m U * (γ * (R_big / r_hat) ^ n') :=
      (le_mul_of_one_le_right hmBR_pos.le h1_le_prod).trans
        ((by ring : subsetMeasure m (intrinsicBall ρ o R_big) *
            (subsetMeasure m U * setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r)) =
          subsetMeasure m U * (subsetMeasure m (intrinsicBall ρ o R_big) *
            setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r))).trans_le
          (mul_le_mul_of_nonneg_left hmeas hmU_pos.le))
    have hstep1 : (r_hat / R_big) ^ n' ≤ γ * (subsetMeasure m U /
        subsetMeasure m (intrinsicBall ρ o R_big)) := by
      rw [mul_div_assoc', le_div_iff₀ hmBR_pos]
      refine (mul_le_mul_of_nonneg_left hmBR_le (by positivity)).trans_eq ?_
      rw [show (r_hat / R_big) ^ n' * (subsetMeasure m U * (γ * (R_big / r_hat) ^ n')) =
        γ * subsetMeasure m U * ((r_hat / R_big) ^ n' * (R_big / r_hat) ^ n') by ring,
        hmul_inv, mul_one]
    have hγ_le_invε : γ ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr ((mul_comm γ ε).trans_le hεγ_le)
    exact hstep1.trans (mul_le_mul_of_nonneg_right hγ_le_invε (div_nonneg hmU_pos.le hmBR_pos.le))
  have ht_ge_rhat2 : r_hat ^ 2 ≤ t := by
    have hrpow2 := Real.rpow_le_rpow (by positivity) hrpow_q (div_nonneg zero_le_two hn'_pos.le)
    rwa [← Real.rpow_mul (div_nonneg hr_hat_pos.le hR_pos.le), mul_div_cancel₀ _ hn'_pos.ne',
      Real.rpow_two, div_pow, div_le_iff₀ (sq_pos_of_pos hR_pos)] at hrpow2
  have heig := dirichletEigenvalue_ge_of_onDiagonal_volumeDoubling_doubleBall hG o
    hr_hat_pos.le hr_Rbig hr_hat_Rbig hαO hαV hΦ hΨ hOD hVD hU hUsub ⟨ht_ge_rhat2, ht_le_R2⟩
  have hsqrt_div : Real.sqrt t / R_big = q ^ (1 / n') := by
    dsimp only [t]; rw [Real.sqrt_mul (Real.rpow_nonneg hq_pos.le _), Real.sqrt_sq hR_pos.le,
      mul_div_cancel_right₀ _ hR_pos.ne', Real.sqrt_eq_rpow, ← Real.rpow_mul hq_pos.le]
    congr 1; ring
  have hrpow_n_ge_q : q ≤ (Real.sqrt t / R_big) ^ n := by
    have hge := Real.rpow_le_rpow_of_exponent_ge (div_pos (Real.sqrt_pos.mpr ht_pos) hR_pos)
      (hsqrt_div ▸ Real.rpow_le_one hq_pos.le hq_le_1 (div_nonneg zero_le_one hn'_pos.le)) hnn'
    have hqn' : (Real.sqrt t / R_big) ^ n' = q := by
      rw [hsqrt_div, ← Real.rpow_mul hq_pos.le, one_div_mul_cancel hn'_pos.ne', Real.rpow_one]
    rwa [hqn'] at hge
  let K : ℝ := (2 : ℝ) ^ n * α_O * α_V * Φ * Ψ
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hcase1 : Real.exp 1 ≤ (1 / K) * (1 / ε) := by
    have hsimp : (1 / K) * (1 / ε) = (γ * Real.log A) / (2 * K) := by
      dsimp only [ε]; field_simp [hK_pos.ne', hγ0.ne', hlogA_pos.ne']
    rw [hsimp, le_div_iff₀ (mul_pos two_pos hK_pos)]
    have h2K : Real.exp 1 * (2 * K) =
        2 * (2 : ℝ) ^ n * Real.exp 1 * α_O * α_V * Φ * Ψ := by
      dsimp only [K]; ring
    have h2n : 2 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 2) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ n by norm_num,
        ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hbound : Real.exp 1 * (2 * K) ≤
        (2 : ℝ) ^ (n + 2) * Real.exp 1 * α_O * α_V * Φ * Ψ := by
      rw [h2K]
      have hsub := mul_le_mul_of_nonneg_right h2n (Real.exp_pos 1).le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub hαO0.le) hαV0.le) hΦ0.le)
        hΨ0.le
    exact (hbound.trans hlogA_ge).trans (le_mul_of_one_le_left hlogA_pos.le hγ)
  have hinner_ge_e : Real.exp 1 ≤ (1 / K) *
      (subsetMeasure m (intrinsicBall ρ o R_big) / subsetMeasure m U) *
      (Real.sqrt t / R_big) ^ n := by
    have hprod_eq : (1 / K) * (subsetMeasure m (intrinsicBall ρ o R_big) / subsetMeasure m U) * q =
        (1 / K) * (1 / ε) := by
      dsimp only [q]; field_simp [hK_pos.ne', hmU_pos.ne', hmBR_pos.ne', hε_pos.ne']
    exact (hcase1.trans_eq hprod_eq.symm).trans
      (mul_le_mul_of_nonneg_left hrpow_n_ge_q (by positivity))
  have hlog_ge_1 : 1 ≤ Real.log ((1 / K) *
      (subsetMeasure m (intrinsicBall ρ o R_big) / subsetMeasure m U) *
      (Real.sqrt t / R_big) ^ n) := by
    have hl := Real.log_le_log (Real.exp_pos 1) hinner_ge_e; rwa [Real.log_exp] at hl
  have h1t_le_eig : 1 / t ≤ dirichletEigenvalue b m U :=
    (le_mul_of_one_le_right (one_div_nonneg.mpr ht_pos.le) hlog_ge_1).trans heig
  have hε_pow_le : ε ^ (2 / n) ≤ ε ^ (2 / n') :=
    Real.rpow_le_rpow_of_exponent_ge hε_pos ((le_mul_of_one_le_right hε_pos.le hγ).trans hεγ_le)
      (div_le_div_of_nonneg_left zero_le_two hn hnn')
  have h1t_eq : 1 / t = (ε ^ (2 / n') / R_big ^ 2) *
      (subsetMeasure m (intrinsicBall ρ o R_big) / subsetMeasure m U) ^ (2 / n') := by
    have h1q : 1 / q = ε * (subsetMeasure m (intrinsicBall ρ o R_big) / subsetMeasure m U) := by
      dsimp only [q]; field_simp [hε_pos.ne', hmU_pos.ne', hmBR_pos.ne']
    have hsplit : 1 / t = (1 / q ^ (2 / n')) * (1 / R_big ^ 2) := by
      dsimp only [t]; field_simp [hR_pos.ne', (Real.rpow_pos_of_pos hq_pos _).ne']
    rw [hsplit, show 1 / q ^ (2 / n') = (1 / q) ^ (2 / n') by
      rw [Real.div_rpow zero_le_one hq_pos.le, Real.one_rpow],
      h1q, Real.mul_rpow hε_pos.le (div_nonneg hmBR_pos.le hmU_pos.le)]; ring
  rw [h1t_eq] at h1t_le_eig
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hε_pow_le (sq_nonneg R_big))
    (Real.rpow_nonneg (div_nonneg hmBR_pos.le hmU_pos.le) _)).trans h1t_le_eig

/-- One-hop double-ball converse Faber-Krahn lemma $FK(r, r, a, n')$ at $o \in X$:
requires $O(\hat r, A r, \alpha_O \Psi)$ and $V(\hat r, 2 A r, \alpha_V \Phi, n)$ ONLY on the
inner ball $B_o(r)$, $\|1/m\|_{B_o(r)}$ ONLY on $B_o(r)$, $A \ge \exp(2^{n+2} e \alpha_O \alpha_V
\Phi \Psi)$, and volume growth $m(B_o(r)) \le \frac{2}{\gamma \ln A} m(B_o(A r))$. -/
theorem faberKrahn_of_onDiagonal_volumeDoubling_growth {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X)
    {r_hat r A γ α_O α_V Φ Ψ n n' : ℝ}
    (hr_hat_pos : 0 < r_hat) (hr_hat_le : r_hat ≤ r) (hA_ge_1 : 1 ≤ A)
    (hn : 0 < n) (hnn' : n ≤ n') (hγ : 1 ≤ γ) (hαO : 1 ≤ α_O) (hαV : 1 ≤ α_V)
    (hΦ : 1 ≤ Φ) (hΨ : 1 ≤ Ψ)
    (hA_exp : Real.exp ((2 : ℝ) ^ (n + 2) * Real.exp 1 * α_O * α_V * Φ * Ψ) ≤ A)
    (hmeas : subsetMeasure m (intrinsicBall ρ o (A * r)) *
      setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) ≤ γ * (r / r_hat) ^ n')
    (hgrowth : subsetMeasure m (intrinsicBall ρ o r) ≤
      (2 / (γ * Real.log A)) * subsetMeasure m (intrinsicBall ρ o (A * r)))
    (hOD : OnDiagonalBound b m ρ r_hat (A * r) (fun _ _ ↦ α_O * Ψ) (intrinsicBall ρ o r))
    (hVD : VolumeDoubling m ρ r_hat (2 * A * r) (fun _ _ _ ↦ α_V * Φ) (fun _ _ ↦ n)
      (intrinsicBall ρ o r)) :
    let a := (1 / (γ * Real.log A)) ^ (2 / n) * (1 / A ^ 2)
    FaberKrahn b m ρ r r (fun _ _ ↦ a) (fun _ _ ↦ n') {o} := by
  intro a x hx r₀ hr₀ U hU hUsub
  rw [Set.mem_singleton_iff.mp hx, le_antisymm hr₀.2 hr₀.1] at hUsub ⊢
  have hr_pos : 0 < r := hr_hat_pos.trans_le hr_hat_le
  have hAr_pos : 0 < A * r := mul_pos (zero_lt_one.trans_le hA_ge_1) hr_pos
  have hr_le_Ar : r ≤ A * r := le_mul_of_one_le_left hr_pos.le hA_ge_1
  have h2r_le_2Ar : 2 * r ≤ 2 * (A * r) := by linarith only [hr_le_Ar]
  have hA_gt_1 : 1 < A := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity)) hA_exp
  have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt_1
  have hden_pos : 0 < γ * Real.log A := mul_pos (zero_lt_one.trans_le hγ) hlogA_pos
  let ε : ℝ := 2 / (γ * Real.log A)
  have hε_pos : 0 < ε := div_pos two_pos hden_pos
  have hpow_le : (1 / (γ * Real.log A)) ^ (2 / n) ≤ ε ^ (2 / n) :=
    Real.rpow_le_rpow (one_div_nonneg.mpr hden_pos.le)
      (div_le_div_of_nonneg_right one_le_two hden_pos.le) (div_nonneg zero_le_two hn.le)
  have hmU_pos := subsetMeasure_pos_of_nonempty_finite hG.hm hU ((hG.hballs o r).subset hUsub)
  have hmBr_pos := subsetMeasure_intrinsicBall_pos hG o hr_pos.le
  have hsub_r_Ar : intrinsicBall ρ o r ⊆ intrinsicBall ρ o (A * r) := intrinsicBall_mono hr_le_Ar
  have hmeas_r : subsetMeasure m (intrinsicBall ρ o r) *
      setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) ≤ γ * (r / r_hat) ^ n' :=
    (mul_le_mul_of_nonneg_right
      (subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs o (A * r)) hsub_r_Ar)
      (setSup_nonneg _ _)).trans hmeas
  have hmeas_Ar : subsetMeasure m (intrinsicBall ρ o (A * r)) *
      setSup (fun x ↦ 1 / m x) (intrinsicBall ρ o r) ≤ γ * (A * r / r_hat) ^ n' :=
    hmeas.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hr_pos.le hr_hat_pos.le)
        (div_le_div_of_nonneg_right hr_le_Ar hr_hat_pos.le) (hn.trans_le hnn').le)
      (zero_le_one.trans hγ))
  by_cases hsmall : subsetMeasure m U ≤ ε * subsetMeasure m (intrinsicBall ρ o r)
  · have hOD_r : OnDiagonalBound b m ρ r_hat r (fun _ _ ↦ α_O * Ψ) (intrinsicBall ρ o r) :=
      fun z hz t ht htIcc ↦ hOD z hz t ht
        ⟨htIcc.1, htIcc.2.trans (pow_le_pow_left₀ hr_pos.le hr_le_Ar 2)⟩
    have hVD_r : VolumeDoubling m ρ r_hat (2 * r) (fun _ _ _ ↦ α_V * Φ) (fun _ _ ↦ n)
        (intrinsicBall ρ o r) :=
      fun z hz s R hs hR hRr ↦ hVD z hz s R hs hR (by linarith only [hRr, h2r_le_2Ar])
    have heig := dirichletEigenvalue_ge_of_small_measure_doubleBall hG o hr_hat_pos le_rfl
      hr_hat_le hn hnn' hγ hαO hαV hΦ hΨ hA_exp hmeas_r hOD_r hVD_r hU hUsub hsmall
    have ha_le_ε : a ≤ ε ^ (2 / n) := by
      dsimp only [a]; exact (mul_le_mul hpow_le
        ((div_le_one (sq_pos_of_pos (zero_lt_one.trans hA_gt_1))).mpr
          (by nlinarith only [hA_ge_1]))
        (one_div_nonneg.mpr (sq_nonneg A))
        (Real.rpow_pos_of_pos hε_pos _).le).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha_le_ε (sq_nonneg r))
      (Real.rpow_pos_of_pos (div_pos hmBr_pos hmU_pos) _).le).trans heig
  · have hU_small_Ar : subsetMeasure m U ≤
        ε * subsetMeasure m (intrinsicBall ρ o (A * r)) :=
      (subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs o r) hUsub).trans hgrowth
    have hVD' : VolumeDoubling m ρ r_hat (2 * (A * r)) (fun _ _ _ ↦ α_V * Φ) (fun _ _ ↦ n)
        (intrinsicBall ρ o r) := by
      simpa only [mul_assoc] using hVD
    have heig := dirichletEigenvalue_ge_of_small_measure_doubleBall hG o hr_hat_pos hr_le_Ar
      (hr_hat_le.trans hr_le_Ar) hn hnn' hγ hαO hαV hΦ hΨ hA_exp hmeas_Ar hOD hVD' hU hUsub
      hU_small_Ar
    have hmBr_le_Ar := subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs o (A * r)) hsub_r_Ar
    have hrat_mono : (subsetMeasure m (intrinsicBall ρ o r) / subsetMeasure m U) ^ (2 / n') ≤
        (subsetMeasure m (intrinsicBall ρ o (A * r)) / subsetMeasure m U) ^ (2 / n') :=
      Real.rpow_le_rpow (div_nonneg hmBr_pos.le hmU_pos.le)
        (div_le_div_of_nonneg_right hmBr_le_Ar hmU_pos.le)
        (div_nonneg zero_le_two (hn.trans_le hnn').le)
    have hcoeff_le : a / r ^ 2 ≤ ε ^ (2 / n) / (A * r) ^ 2 :=
      (by dsimp only [a]; ring :
        a / r ^ 2 = (1 / (γ * Real.log A)) ^ (2 / n) / (A * r) ^ 2).trans_le
        (div_le_div_of_nonneg_right hpow_le (sq_nonneg (A * r)))
    exact (mul_le_mul hcoeff_le hrat_mono (Real.rpow_pos_of_pos (div_pos hmBr_pos hmU_pos) _).le
      (div_nonneg (Real.rpow_pos_of_pos hε_pos _).le (sq_nonneg (A * r)))).trans heig

end OneHopDoubleBallConverse

end Papers.arxiv_2410_11715
