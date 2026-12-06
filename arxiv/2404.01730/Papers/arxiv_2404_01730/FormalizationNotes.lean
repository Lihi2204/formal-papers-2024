module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Qiping Yang, Salman Salamatian, Ziteng
   Sun, Ananda Theertha Suresh, Ahmad Beirami, "Asymptotics of Language Model Alignment",
   arXiv:2404.01730 (v1), https://arxiv.org/abs/2404.01730. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01730.BestOfNTypeConvergence

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Formalization Notes: Counterexamples and Sharp Regime Repairs (`arXiv:2404.01730v1`)

Formal counterexamples on Example 1 (`ternaryRefPMF`, `ternaryAlignPMF` on $\mathrm{Fin}\,3$
with margin $\zeta = 1/10$), standing-hypothesis non-vacuity witness, and sharp regime repairs for
statement-level nuances in `main.tex` (`arXiv:2404.01730v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Upper KL-budget range for $\alpha(\delta)$ (`main.tex:373, 546, 988, 998, 1024`)**:
   Lemma 1, Lemma 4, Lemma 7, Lemma 8, and Theorem 2 write $\delta \in [0, \log(1/\zeta)]$ (or
   $\Delta \ge 0$ in `main.tex:373`) and define $\alpha(\delta) \ge 0$ via
   $D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = \delta$. Because
   $\sup_{\alpha \ge 0} D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = -\log p(k_{\max}) <
   \log(1/\zeta)$ for $K \ge 2$,
   no $\alpha \ge 0$ solves $D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = \delta$ once
   $\delta \ge -\log p(k_{\max})$. On Example 1 ($p = (1/5, 3/10, 1/2)$, $q = (2/3, 1/9, 2/9)$,
   $\zeta = 1/10$), $\delta = 2 \in [0, \log(1/\zeta)]$ has no solution $\alpha \ge 0$.
   The sharp repair restricts $\alpha(\delta)$ to $\delta \in [0, -\log p(k_{\max}))$, while for
   $\delta \ge -\log p(k_{\max})$ the unique optimal aligned distribution is the point mass
   $\delta_{k_{\max}}^{\otimes m}$. Under this exact optimal model $\phi_\delta$, Lemma 7 and
   Lemma 8 hold for **all** $\delta \ge 0$ (including $[0, \log(1/\zeta)]$), whereas Theorem 2
   holds on $[0, -\log p(k_{\max}))$ and diverges to $+\infty$ for $\delta \ge -\log p(k_{\max})$
   (`klDiv_bestOfNPMF_saturated_eq_top`, `counterexample_theorem2_saturated_klDiv`) because
   $\pi_{N(m)}^m$ retains full support while $\delta_{k_{\max}}^{\otimes m}$ has singleton support.

2. **Coordinate collision of $\phi_\delta = T(q, p, \alpha(\delta))$ in $\mathcal{S}^K_\zeta$
   (`main.tex:531`)**:
   Lemma 4 states that $\phi_\delta^m$ satisfies Assumption 1 (`InSimplexInterior ζ`), which
   requires pairwise distinct symbol probabilities ($\phi_\delta(k) \ne \phi_\delta(k')$ for
   $k \ne k'$) in addition to $\phi_\delta(k) > \zeta$.
   On Example 1 at $\alpha^* = \log(3/2) / \log 6 > 0$, we have
   $0 < \delta^* = D_{\mathrm{KL}}(T(q, p, \alpha^*) \Vert p) < \log 5 < \log 10$, yet
   $\phi_{\delta^*}(0) = \phi_{\delta^*}(1)$, so $\phi_{\delta^*} \notin \mathcal{S}^3_{1/10}$.
   The sharp repair replaces $\phi_\delta \in \mathcal{S}^K_\zeta$ with strict positivity
   $\phi_\delta(k) > 0$ for all $k \in \mathrm{Fin}\,K$ (full support on the open simplex).

## Main declarations

- `Papers.arxiv_2404_01730.standingHypotheses_nonvacuous`
- `Papers.arxiv_2404_01730.realKL_mismatchedTilt_ternary_lt`
- `Papers.arxiv_2404_01730.counterexample_klBudget_upperBound`
- `Papers.arxiv_2404_01730.sharpRepair_klBudget_regime`
- `Papers.arxiv_2404_01730.sharpRepair_klBudget_regime_general`
- `Papers.arxiv_2404_01730.klDiv_bestOfNPMF_saturated_eq_top`,
  `Papers.arxiv_2404_01730.counterexample_theorem2_saturated_klDiv`
- `Papers.arxiv_2404_01730.collisionTiltParam`,
  `Papers.arxiv_2404_01730.collisionTiltedPMF`,
  `Papers.arxiv_2404_01730.collisionKLBudget`
- `Papers.arxiv_2404_01730.counterexample_tilted_simplexInterior`
- `Papers.arxiv_2404_01730.sharpRepair_tilted_openSimplex`

## Source correspondence

- `main.tex` (`arXiv:2404.01730v1`):
  - Assumption 1 (`main.tex:467-472`): `InSimplexInterior`, `standingHypotheses_nonvacuous`.
  - Lemma 4 (`main.tex:529-556`):
    `counterexample_klBudget_upperBound`, `sharpRepair_klBudget_regime`,
    `sharpRepair_klBudget_regime_general`, `counterexample_tilted_simplexInterior`,
    `sharpRepair_tilted_openSimplex`.
  - Example 1 (ternary memoryless source, `main.tex:569-571`): `ternaryRefPMF`,
    `ternaryAlignPMF`.
  - Lemma 7 (`main.tex:986-992`), Lemma 8 (`main.tex:996-1003`),
    Theorem 2 (`main.tex:1021-1028`):
    `counterexample_klBudget_upperBound`, `sharpRepair_klBudget_regime`,
    `sharpRepair_klBudget_regime_general`, `klDiv_bestOfNPMF_saturated_eq_top`,
    `counterexample_theorem2_saturated_klDiv`.
-/

public section

open Filter Topology MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2404_01730

/-! ### 1. Basic properties of the ternary memoryless source (Example 1) & non-vacuity -/

section TernaryProperties

/-- Symbol `0 : Fin 3` (probability $2/3$) is the unique maximizer of `ternaryAlignPMF`. -/
lemma ternaryAlignPMF_argmax (k : Fin 3) (hk : k ≠ 0) :
    (ternaryAlignPMF k).toReal < (ternaryAlignPMF 0).toReal := by
  fin_cases k
  · exact (hk rfl).elim
  · simp only [ternaryAlignPMF_apply_toReal, Matrix.cons_val_zero]
    norm_num
  · simp only [ternaryAlignPMF_apply_toReal, Matrix.cons_val_zero]
    norm_num

/-- Symbol `1 : Fin 3` (probability $1/9$) is the unique minimizer of `ternaryAlignPMF`. -/
lemma ternaryAlignPMF_argmin (k : Fin 3) (hk : k ≠ 1) :
    (ternaryAlignPMF 1).toReal < (ternaryAlignPMF k).toReal := by
  fin_cases k
  · simp only [ternaryAlignPMF_apply_toReal, Matrix.cons_val_one, Matrix.cons_val_zero]
    norm_num
  · exact (hk rfl).elim
  · simp only [ternaryAlignPMF_apply_toReal, Matrix.cons_val_one]
    norm_num

/-- On Example 1, $-\log p(0) = \log 5$. -/
lemma neg_log_ternaryRefPMF_zero :
    -Real.log (ternaryRefPMF 0).toReal = Real.log 5 := by
  simp only [ternaryRefPMF_apply_toReal, Matrix.cons_val_zero]
  have h5 : (1 / 5 : ℝ) = (5 : ℝ)⁻¹ := by norm_num
  rw [h5, Real.log_inv, neg_neg]

/-- The KL divergence from the point mass $\delta_0$ to `ternaryRefPMF` equals $\log 5$. -/
lemma realKL_pure_zero_ternaryRefPMF :
    realKL (PMF.pure 0) ternaryRefPMF = Real.log 5 := by
  rw [realKL_def, Finset.sum_eq_single 0]
  · simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, one_div, Real.log_inv]
    exact neg_log_ternaryRefPMF_zero
  · intro z _ hz
    simp [PMF.pure_apply, hz]
  · intro h
    exact (h (Finset.mem_univ (0 : Fin 3))).elim

/-- Numerical bracket $\log 5 < 2 < \log(1 / (1/10))$ on Example 1 ($\zeta = 1/10$). -/
lemma log_five_lt_two_and_two_lt_log_ten :
    Real.log 5 < 2 ∧ 2 < Real.log (1 / (1 / 10 : ℝ)) := by
  have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    simp [Nat.cast_ofNat]
  have h5_lt : (5 : ℝ) < Real.exp 2 := by
    have hlo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    rw [hexp2]
    nlinarith
  have hlt_10 : Real.exp 2 < 10 := by
    have hhi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    rw [hexp2]
    nlinarith
  refine ⟨?_, ?_⟩
  · have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 5) h5_lt
    rwa [Real.log_exp] at hlog
  · have h10 : (1 / (1 / 10 : ℝ)) = 10 := by norm_num
    rw [h10]
    have hlog := Real.log_lt_log (Real.exp_pos 2) hlt_10
    rwa [Real.log_exp] at hlog

/-- Non-vacuity witness for all standing and local paper hypotheses (`assump:memoryless`,
`assump:linear-reward`, unique reward maximizer `kmax`, unique reward minimizer `kmin`, and
strictly interior KL budget `0 < δ < -log p(kmax)`), realized by Example 1 (`K = 3`, `ζ = 1/10`,
`δ = 1`). -/
theorem standingHypotheses_nonvacuous :
    ∃ (K : ℕ) (_ : NeZero K) (ζ : ℝ) (p q : PMF (Fin K)) (kmax kmin : Fin K) (δ : ℝ),
      2 ≤ K ∧
      InSimplexInterior ζ p ∧
      InSimplexInterior ζ q ∧
      (∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal) ∧
      (∀ k : Fin K, k ≠ kmin → (q kmin).toReal < (q k).toReal) ∧
      0 < δ ∧ δ < -Real.log (p kmax).toReal := by
  refine ⟨3, inferInstance, 1 / 10, ternaryRefPMF, ternaryAlignPMF, 0, 1, 1, by decide,
    ternaryRefPMF_inSimplexInterior, ternaryAlignPMF_inSimplexInterior,
    ternaryAlignPMF_argmax, ternaryAlignPMF_argmin, zero_lt_one, ?_⟩
  rw [neg_log_ternaryRefPMF_zero]
  have hexp1 : Real.exp 1 < (5 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp1
  rwa [Real.log_exp] at hlog

end TernaryProperties

/-! ### 2. Counterexample 1: Upper KL-budget bound for $\alpha(\delta)$ -/

section KLBudgetUpperBound

/-- For every $\alpha \ge 0$, the tilted distribution on Example 1 satisfies
$D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) < -\log p(0) = \log 5$. -/
theorem realKL_mismatchedTilt_ternary_lt {α : ℝ} (hα : 0 ≤ α) :
    realKL (mismatchedTilt ternaryRefPMF_inSimplexInterior.apply_ne_zero
      ternaryAlignPMF_inSimplexInterior.apply_ne_zero α) ternaryRefPMF <
      -Real.log (ternaryRefPMF 0).toReal :=
  realKL_mismatchedTilt_lt_neg_log_max (by simp)
    ternaryRefPMF_inSimplexInterior.apply_ne_zero
    ternaryAlignPMF_inSimplexInterior.apply_ne_zero 0 ternaryAlignPMF_argmax hα

/-- **Counterexample 1 (`main.tex:546, 988, 998, 1024`)**:
On Example 1 ($p = (1/5, 3/10, 1/2)$, $q = (2/3, 1/9, 2/9)$, $\zeta = 1/10$), both $p$ and $q$ lie
in $\mathcal{S}^3_{1/10}$ and $\delta = 2$ belongs to $[0, \log(1/\zeta)] = [0, \log 10]$, yet
there is **no** $\alpha \ge 0$ satisfying $D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = 2$. -/
theorem counterexample_klBudget_upperBound :
    InSimplexInterior (1 / 10) ternaryRefPMF ∧
    InSimplexInterior (1 / 10) ternaryAlignPMF ∧
    (2 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log (1 / (1 / 10 : ℝ))) ∧
    ¬ ∃ α : ℝ, 0 ≤ α ∧
      realKL (mismatchedTilt ternaryRefPMF_inSimplexInterior.apply_ne_zero
        ternaryAlignPMF_inSimplexInterior.apply_ne_zero α) ternaryRefPMF = 2 := by
  refine ⟨ternaryRefPMF_inSimplexInterior, ternaryAlignPMF_inSimplexInterior, ?_, ?_⟩
  · exact ⟨by norm_num, log_five_lt_two_and_two_lt_log_ten.2.le⟩
  · rintro ⟨α, hα0, hkl⟩
    have hlt := realKL_mismatchedTilt_ternary_lt hα0
    rw [neg_log_ternaryRefPMF_zero] at hlt
    linarith [log_five_lt_two_and_two_lt_log_ten.1]

/-- **Sharp repair for Counterexample 1 (general `K ≥ 2`)**:
Under Assumptions 1 and 2 (`InSimplexInterior ζ p`, `InSimplexInterior ζ q` with `2 ≤ K`),
$\alpha(\delta) \ge 0$ exists uniquely on $\delta \in [0, -\log p(k_{\max}))$, whereas for every
$\delta \ge -\log p(k_{\max})$ no $\alpha \ge 0$ attains
$D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = \delta$ and for all $m \ge 1$ the unique optimal
KL-aligned product model at budget $m \delta$ is the Dirac product
$(\delta_{k_{\max}})^{\otimes m}$. -/
theorem sharpRepair_klBudget_regime_general {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal) :
    (∀ δ ∈ Set.Ico (0 : ℝ) (-Real.log (p kmax).toReal),
      ∃! α : ℝ, 0 ≤ α ∧
        realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) p = δ ∧
        ∀ m : ℕ,
          IsOptimalKLAligned (pmfPi m p) (pmfPi m q)
            (pmfPi m (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α)) ((m : ℝ) * δ) ∧
          ∀ ψ : PMF (Fin m → Fin K),
            IsOptimalKLAligned (pmfPi m p) (pmfPi m q) ψ ((m : ℝ) * δ) →
              ψ = pmfPi m (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α)) ∧
    (∀ δ : ℝ, -Real.log (p kmax).toReal ≤ δ →
      (¬ ∃ α : ℝ, 0 ≤ α ∧
        realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) p = δ) ∧
      ∀ m : ℕ, 1 ≤ m →
        IsOptimalKLAligned (pmfPi m p) (pmfPi m q)
          (pmfPi m (PMF.pure kmax)) ((m : ℝ) * δ) ∧
        ∀ ψ : PMF (Fin m → Fin K),
          IsOptimalKLAligned (pmfPi m p) (pmfPi m q) ψ ((m : ℝ) * δ) →
            ψ = pmfPi m (PMF.pure kmax)) := by
  have hp0 := hp.apply_ne_zero
  have hq0 := hq.apply_ne_zero
  refine ⟨fun δ hδ ↦ ?_,
    fun δ hδ ↦ ⟨?_, fun m _ ↦ pure_kmax_isOptimalKLAligned_iid_of_ge hp hq kmax hkmax hδ m⟩⟩
  · obtain ⟨α, ⟨hα0, hα_eq⟩, hα_uniq⟩ :=
      existsUnique_tiltParameter hp0 hq0 kmax hkmax hδ.1 hδ.2
    refine ⟨α, ⟨hα0, hα_eq, fun m ↦ ?_⟩, fun β ⟨hβ0, hβ_eq, _⟩ ↦ hα_uniq β ⟨hβ0, hβ_eq⟩⟩
    obtain ⟨γ, ⟨hγ0, hγ_eq, _, hopt_m, huniq_m⟩, _⟩ :=
      solution_to_KL_RL_iid hp hq kmax hkmax hδ.1 hδ.2 m
    have hga : γ = α := hα_uniq γ ⟨hγ0, hγ_eq⟩
    subst hga
    exact ⟨hopt_m, huniq_m⟩
  · rintro ⟨α, hα0, rfl⟩
    have hlt :=
      realKL_mismatchedTilt_lt_neg_log_max (by simpa using hK) hp0 hq0 kmax hkmax hα0
    linarith

/-- **Sharp repair for Counterexample 1 (Example 1 specialization)**:
On Example 1 ($p = (1/5, 3/10, 1/2)$, $q = (2/3, 1/9, 2/9)$), $\alpha(\delta) \ge 0$ exists
uniquely on the half-open interval $\delta \in [0, -\log p(0)) = [0, \log 5)$, whereas for every
$\delta \ge -\log p(0)$ no $\alpha \ge 0$ attains
$D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = \delta$ and for all $m \ge 1$ the unique optimal
KL-aligned product model at budget $m \delta$ is the Dirac product $(\delta_0)^{\otimes m}$. -/
theorem sharpRepair_klBudget_regime :
    (∀ δ ∈ Set.Ico (0 : ℝ) (-Real.log (ternaryRefPMF 0).toReal),
      ∃! α : ℝ, 0 ≤ α ∧
        realKL (mismatchedTilt ternaryRefPMF_inSimplexInterior.apply_ne_zero
          ternaryAlignPMF_inSimplexInterior.apply_ne_zero α) ternaryRefPMF = δ) ∧
    (∀ δ : ℝ, -Real.log (ternaryRefPMF 0).toReal ≤ δ →
      (¬ ∃ α : ℝ, 0 ≤ α ∧
        realKL (mismatchedTilt ternaryRefPMF_inSimplexInterior.apply_ne_zero
          ternaryAlignPMF_inSimplexInterior.apply_ne_zero α) ternaryRefPMF = δ) ∧
      ∀ m : ℕ, 1 ≤ m →
        IsOptimalKLAligned (pmfPi m ternaryRefPMF) (pmfPi m ternaryAlignPMF)
          (pmfPi m (PMF.pure 0)) ((m : ℝ) * δ) ∧
        ∀ ψ : PMF (Fin m → Fin 3),
          IsOptimalKLAligned (pmfPi m ternaryRefPMF) (pmfPi m ternaryAlignPMF)
            ψ ((m : ℝ) * δ) →
            ψ = pmfPi m (PMF.pure 0)) := by
  have hgen := sharpRepair_klBudget_regime_general (by decide : 2 ≤ 3)
    ternaryRefPMF_inSimplexInterior ternaryAlignPMF_inSimplexInterior 0 ternaryAlignPMF_argmax
  refine ⟨fun δ hδ ↦ ?_, hgen.2⟩
  obtain ⟨α, ⟨hα0, hα_eq, _⟩, hα_uniq⟩ := hgen.1 δ hδ
  refine ⟨α, ⟨hα0, hα_eq⟩, fun β ⟨hβ0, hβ_eq⟩ ↦ hα_uniq β ⟨hβ0, hβ_eq, fun m ↦ ?_⟩⟩
  obtain ⟨γ, ⟨hγ0, hγ_eq, _, hopt, huniq⟩, _⟩ :=
    solution_to_KL_RL_iid ternaryRefPMF_inSimplexInterior ternaryAlignPMF_inSimplexInterior
      0 ternaryAlignPMF_argmax hδ.1 hδ.2 m
  obtain ⟨α₀, ⟨hα₀, hα₀_eq⟩, hα₀_uniq⟩ := existsUnique_tiltParameter
    ternaryRefPMF_inSimplexInterior.apply_ne_zero ternaryAlignPMF_inSimplexInterior.apply_ne_zero
    0 ternaryAlignPMF_argmax hδ.1 hδ.2
  have hbg : β = γ := (hα₀_uniq β ⟨hβ0, hβ_eq⟩).trans (hα₀_uniq γ ⟨hγ0, hγ_eq⟩).symm
  rw [hbg]
  exact ⟨hopt, huniq⟩

/-- Saturated-regime divergence of Theorem 2 (`thm:kl_divergence`, `main.tex:1021-1028`):
whenever `2 ≤ K` and `1 ≤ m`, the best-of-$N(m)$ distribution $\pi_{N(m)}^m$ has full support
while the optimal KL-aligned model for $\delta \ge -\log p(k_{\max})$ is the point mass
$\delta_{k_{\max}}^{\otimes m}$, so
$D_{\mathrm{KL}}(\pi_{N(m)}^m \Vert \delta_{k_{\max}}^{\otimes m}) = \top$. -/
theorem klDiv_bestOfNPMF_saturated_eq_top {K : ℕ} (hK : 2 ≤ K) {ζ : ℝ}
    {p : PMF (Fin K)} (hp : InSimplexInterior ζ p) (q : PMF (Fin K)) (kmax : Fin K)
    (δ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    klDiv (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m)).toMeasure
      (pmfPi m (PMF.pure kmax)).toMeasure = ⊤ := by
  classical
  refine InformationTheory.klDiv_of_not_ac fun hac ↦ ?_
  have hex_k : ∃ k₀ : Fin K, k₀ ≠ kmax := by
    by_contra hall
    push Not at hall
    have hcard : Fintype.card (Fin K) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr
      ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨k₀, hk₀⟩ := hex_k
  let y₀ : Fin m → Fin K := fun _ ↦ k₀
  have hν0 : (pmfPi m (PMF.pure kmax)).toMeasure {y₀} = 0 := by
    rw [PMF.toMeasure_apply_singleton _ y₀ (measurableSet_singleton y₀), pmfPi_apply]
    have i₀ : Fin m := ⟨0, by omega⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [PMF.pure_apply, y₀, hk₀])
  have hμ0 : (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p)
      (seqReward q m)).toMeasure {y₀} = 0 :=
    hac hν0
  rw [PMF.toMeasure_apply_singleton _ y₀ (measurableSet_singleton y₀)] at hμ0
  exact bestOfNPMF_apply_ne_zero (one_le_bestOfNSampleCount δ m)
    (pmfPi_apply_ne_zero m hp.apply_ne_zero) (seqReward q m) y₀ hμ0

/-- **Counterexample for Theorem 2 on $\delta \in [-\log p(k_{\max}), \log(1/\zeta)]
(`main.tex:1024`)**: on Example 1 ($p = (1/5, 3/10, 1/2)$, $q = (2/3, 1/9, 2/9)$, $\zeta = 1/10$),
$\delta = 2$ lies inside $[0, \log(1/\zeta)] = [0, \log 10]$, and for every $m \ge 1$ the unique
optimal KL-aligned model at budget $m \delta$ is $\delta_0^{\otimes m}$, yet
$D_{\mathrm{KL}}(\pi_{N(m)}^m \Vert \delta_0^{\otimes m}) = \top \ne 0$. -/
theorem counterexample_theorem2_saturated_klDiv :
    InSimplexInterior (1 / 10) ternaryRefPMF ∧
    InSimplexInterior (1 / 10) ternaryAlignPMF ∧
    (2 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log (1 / (1 / 10 : ℝ))) ∧
    ∀ m : ℕ, 1 ≤ m →
      IsOptimalKLAligned (pmfPi m ternaryRefPMF) (pmfPi m ternaryAlignPMF)
        (pmfPi m (PMF.pure 0)) ((m : ℝ) * 2) ∧
      (∀ ψ : PMF (Fin m → Fin 3),
        IsOptimalKLAligned (pmfPi m ternaryRefPMF) (pmfPi m ternaryAlignPMF)
          ψ ((m : ℝ) * 2) → ψ = pmfPi m (PMF.pure 0)) ∧
      klDiv (bestOfNPMF (one_le_bestOfNSampleCount 2 m) (pmfPi m ternaryRefPMF)
        (seqReward ternaryAlignPMF m)).toMeasure (pmfPi m (PMF.pure 0)).toMeasure = ⊤ := by
  have h2_ge : -Real.log (ternaryRefPMF 0).toReal ≤ (2 : ℝ) := by
    rw [neg_log_ternaryRefPMF_zero]
    exact log_five_lt_two_and_two_lt_log_ten.1.le
  have hrep := sharpRepair_klBudget_regime.2 2 h2_ge
  refine ⟨ternaryRefPMF_inSimplexInterior, ternaryAlignPMF_inSimplexInterior,
    ⟨by norm_num, log_five_lt_two_and_two_lt_log_ten.2.le⟩, fun m hm ↦ ?_⟩
  exact ⟨(hrep.2 m hm).1, (hrep.2 m hm).2,
    klDiv_bestOfNPMF_saturated_eq_top (by decide : 2 ≤ 3) ternaryRefPMF_inSimplexInterior
      ternaryAlignPMF 0 2 hm⟩

end KLBudgetUpperBound

/-! ### 3. Counterexample 2: Coordinate collision of $\phi_\delta$ in $\mathcal{S}^K_\zeta$ -/

section CoordinateCollision

/-- Collision tilt parameter $\alpha^* = \log(3/2) / \log 6 > 0$ on Example 1. -/
noncomputable def collisionTiltParam : ℝ :=
  Real.log (3 / 2) / Real.log 6

/-- Definitional unfolding of `collisionTiltParam`. -/
lemma collisionTiltParam_def :
    collisionTiltParam = Real.log (3 / 2) / Real.log 6 := by
  unfold collisionTiltParam; rfl

/-- Positivity of `collisionTiltParam`. -/
lemma collisionTiltParam_pos : 0 < collisionTiltParam := by
  rw [collisionTiltParam_def]
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- Key exponential identity $6^{\alpha^*} = 3/2$. -/
lemma six_rpow_collisionTiltParam : (6 : ℝ) ^ collisionTiltParam = 3 / 2 := by
  rw [collisionTiltParam_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hlog6 : Real.log 6 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [mul_div_cancel₀ _ hlog6, Real.exp_log (by norm_num)]

/-- Mismatched tilted distribution $\phi^* = T(q, p, \alpha^*)$ at $\alpha^* = \log(3/2)/\log 6$. -/
noncomputable def collisionTiltedPMF : PMF (Fin 3) :=
  mismatchedTilt ternaryRefPMF_inSimplexInterior.apply_ne_zero
    ternaryAlignPMF_inSimplexInterior.apply_ne_zero collisionTiltParam

/-- Definitional unfolding of `collisionTiltedPMF`. -/
lemma collisionTiltedPMF_def :
    collisionTiltedPMF =
      mismatchedTilt ternaryRefPMF_inSimplexInterior.apply_ne_zero
        ternaryAlignPMF_inSimplexInterior.apply_ne_zero collisionTiltParam := by
  unfold collisionTiltedPMF; rfl

/-- Pointwise real probability mass of `collisionTiltedPMF`. -/
@[simp]
lemma collisionTiltedPMF_apply (k : Fin 3) :
    (collisionTiltedPMF k).toReal =
      (ternaryRefPMF k).toReal * (ternaryAlignPMF k).toReal ^ collisionTiltParam /
        mismatchedTiltZ ternaryAlignPMF ternaryRefPMF collisionTiltParam := by
  rw [collisionTiltedPMF_def, mismatchedTilt_apply]

/-- KL budget $\delta^* = D_{\mathrm{KL}}(\phi^* \Vert p)$ corresponding to $\alpha^*$. -/
noncomputable def collisionKLBudget : ℝ :=
  realKL collisionTiltedPMF ternaryRefPMF

/-- Definitional unfolding of `collisionKLBudget`. -/
lemma collisionKLBudget_def :
    collisionKLBudget = realKL collisionTiltedPMF ternaryRefPMF := by
  unfold collisionKLBudget; rfl

/-- Coordinates `0` and `1` of `collisionTiltedPMF` collide in $\mathbb{R}$:
$\phi^*(0) = \phi^*(1)$. -/
lemma collisionTiltedPMF_apply_zero_eq_one :
    (collisionTiltedPMF 0).toReal = (collisionTiltedPMF 1).toReal := by
  rw [collisionTiltedPMF_apply, collisionTiltedPMF_apply]
  simp only [ternaryRefPMF_apply_toReal, ternaryAlignPMF_apply_toReal,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h23 : (2 / 3 : ℝ) = 6 * (1 / 9 : ℝ) := by norm_num
  rw [h23, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) ≤ 1 / 9),
    six_rpow_collisionTiltParam]
  ring

/-- Coordinates `0` and `1` of `collisionTiltedPMF` coincide in $\mathbb{R}_{\ge 0}^\infty$. -/
lemma collisionTiltedPMF_zero_eq_one :
    collisionTiltedPMF 0 = collisionTiltedPMF 1 :=
  (ENNReal.toReal_eq_toReal_iff'
    (collisionTiltedPMF.apply_ne_top 0) (collisionTiltedPMF.apply_ne_top 1)).mp
    collisionTiltedPMF_apply_zero_eq_one

/-- `collisionTiltedPMF` violates `InSimplexInterior ζ` for every $\zeta \in \mathbb{R}$. -/
theorem collisionTiltedPMF_not_inSimplexInterior (ζ : ℝ) :
    ¬ InSimplexInterior ζ collisionTiltedPMF := by
  intro h
  exact h.pairwise_ne 0 1 (by decide) collisionTiltedPMF_zero_eq_one

/-- **Counterexample 2 (`main.tex:531`)**:
On Example 1 ($p = (1/5, 3/10, 1/2)$, $q = (2/3, 1/9, 2/9)$, $\zeta = 1/10$), at
$\alpha^* = \log(3/2) / \log 6 > 0$, the KL budget $\delta^* = D_{\mathrm{KL}}(\phi^* \Vert p)$
lies strictly inside $(0, -\log p(0)) \subset (0, \log(1/\zeta))$, yet $\phi^*(0) = \phi^*(1)$ and
therefore $\phi^* \notin \mathcal{S}^3_{1/10}$. -/
theorem counterexample_tilted_simplexInterior :
    InSimplexInterior (1 / 10) ternaryRefPMF ∧
    InSimplexInterior (1 / 10) ternaryAlignPMF ∧
    0 < collisionTiltParam ∧
    collisionKLBudget ∈ Set.Ioo (0 : ℝ) (-Real.log (ternaryRefPMF 0).toReal) ∧
    -Real.log (ternaryRefPMF 0).toReal < Real.log (1 / (1 / 10 : ℝ)) ∧
    (collisionTiltedPMF 0).toReal = (collisionTiltedPMF 1).toReal ∧
    ¬ InSimplexInterior (1 / 10) collisionTiltedPMF := by
  have hp0 := ternaryRefPMF_inSimplexInterior.apply_ne_zero
  have hkl_pos : 0 < collisionKLBudget := by
    have hsub : collisionTiltedPMF.support ⊆ ternaryRefPMF.support := fun k _ ↦
      (ternaryRefPMF.mem_support_iff k).2 (hp0 k)
    have hnn := realKL_nonneg hsub
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have heq_p : collisionTiltedPMF = ternaryRefPMF := (realKL_eq_zero_iff hsub).mp h0.symm
    have hp01 : ternaryRefPMF 0 = ternaryRefPMF 1 := by
      rw [← heq_p]
      exact collisionTiltedPMF_zero_eq_one
    exact ternaryRefPMF_inSimplexInterior.pairwise_ne 0 1 (by decide) hp01
  have hkl_lt : collisionKLBudget < -Real.log (ternaryRefPMF 0).toReal := by
    rw [collisionKLBudget_def, collisionTiltedPMF_def]
    exact realKL_mismatchedTilt_ternary_lt collisionTiltParam_pos.le
  have hlog_lt : -Real.log (ternaryRefPMF 0).toReal < Real.log (1 / (1 / 10 : ℝ)) := by
    rw [neg_log_ternaryRefPMF_zero]
    linarith [log_five_lt_two_and_two_lt_log_ten.1, log_five_lt_two_and_two_lt_log_ten.2]
  exact ⟨ternaryRefPMF_inSimplexInterior, ternaryAlignPMF_inSimplexInterior,
    collisionTiltParam_pos, ⟨hkl_pos, hkl_lt⟩, hlog_lt,
    collisionTiltedPMF_apply_zero_eq_one, collisionTiltedPMF_not_inSimplexInterior (1 / 10)⟩

/-- **Sharp repair for Counterexample 2**:
Under Assumptions 1 and 2 (`InSimplexInterior ζ p`, `InSimplexInterior ζ q`), for every
$0 \le \delta < -\log p(k_{\max})$ and $m \in \mathbb{N}$, the single-letter optimal tilt
$\phi_\delta = T(q, p, \alpha(\delta))$ lies in the open probability simplex
($\phi_\delta(k) > 0$ for all $k \in \mathrm{Fin}\,K$) and $\phi_\delta^{\otimes m}$ is the
unique optimal KL-aligned model with full sequence support ($\phi_\delta^{\otimes m}(y^m) > 0$). -/
theorem sharpRepair_tilted_openSimplex {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδmax : δ < -Real.log (p kmax).toReal) (m : ℕ) :
    ∃! α : ℝ, 0 ≤ α ∧ realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) p = δ ∧
      let ϕδ := mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α
      (∀ k : Fin K, 0 < (ϕδ k).toReal) ∧
      (∀ y : Fin m → Fin K, 0 < (pmfPi m ϕδ y).toReal) ∧
      IsOptimalKLAligned (pmfPi m p) (pmfPi m q) (pmfPi m ϕδ) ((m : ℝ) * δ) ∧
      ∀ ψ : PMF (Fin m → Fin K),
        IsOptimalKLAligned (pmfPi m p) (pmfPi m q) ψ ((m : ℝ) * δ) → ψ = pmfPi m ϕδ := by
  obtain ⟨α, ⟨hα0, hα_eq, hϕ_pos, hopt, huniq⟩, hα_uniq⟩ :=
    solution_to_KL_RL_iid hp hq kmax hkmax hδ0 hδmax m
  refine ⟨α, ⟨hα0, hα_eq, hϕ_pos, fun y ↦ ?_, hopt, huniq⟩,
    fun β ⟨hβ0, hβ_eq, hβ_pos, _, hβ_opt, hβ_uniq⟩ ↦
      hα_uniq β ⟨hβ0, hβ_eq, hβ_pos, hβ_opt, hβ_uniq⟩⟩
  rw [pmfPi_apply_toReal]
  exact Finset.prod_pos fun i _ ↦ hϕ_pos (y i)

end CoordinateCollision

end Papers.arxiv_2404_01730
