module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongshun Yao, Yingjian Liu, Tengxiang Lin,
   Xin Wang, "Sample-Efficient Estimation of Nonlinear Quantum State Functions",
   arXiv:2412.01696, https://arxiv.org/abs/2412.01696. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Papers.arxiv_2412_01696.QSF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Information-Theoretic Sample-Complexity Lower Bounds for QSF Estimators

Self-contained finite-probability lower-bound machinery under standard Lean axioms:

* `tvDist`: total variation distance $\mathrm{TV}(p, q) = \frac{1}{2}\sum_a |p(a) - q(a)|$.
* `leCam_two_point_tv_ge`: Le Cam's two-point testing lower bound for arbitrary classical
  estimators observing outcomes from a `PMF`.
* `tvDist_pi_sq_le_chiSq`: exact $\chi^2$-divergence tensorization for `M` i.i.d. draws from a
  `PMF`, proved via finite Cauchy–Schwarz.
* `bernoulli_leCam_sample_lower_bound`: unconditional $\Omega(1/\Delta^2)$ lower bound on the
  number of i.i.d. Bernoulli samples required by ANY estimator $\hat{\theta} : (\mathrm{Fin}\ M
  \to \mathrm{Bool}) \to \mathbb{R}$ distinguishing two distributions whose biases differ by at
  most $\Delta$ near $1/2$.
* `theorem1_gamma_dependence_necessary`: demonstrates that the $\gamma^2$ factor omitted as a
  constant in Theorem 1 (`main.tex:564`) is information-theoretically necessary for QSF even for
  fixed degree $n = 2$ and qubit states $d = 2$.
-/

public section

namespace Papers.arxiv_2412_01696

open Finset
open scoped ComplexOrder

section TVAndLeCam

/-- Total variation distance $\mathrm{TV}(p, q) = \frac{1}{2}\sum_a |p(a) - q(a)|$ on a finite
type. -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |(p a).toReal - (q a).toReal|

theorem tvDist_nonneg {α : Type*} [Fintype α] (p q : PMF α) : 0 ≤ tvDist p q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem tvDist_self {α : Type*} [Fintype α] (p : PMF α) : tvDist p p = 0 := by
  simp [tvDist]

theorem sum_pmf_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have htsum := p.tsum_coe
  rw [tsum_fintype] at htsum
  have hne : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ ↦ p.apply_ne_top a
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

/-- Event probabilities under `p` and `q` differ by at most `tvDist p q`. -/
theorem abs_toOuterMeasure_sub_le_tvDist {α : Type*} [Fintype α] (p q : PMF α) (E : Set α) :
    |(p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal| ≤ tvDist p q := by
  classical
  have hpE : (p.toOuterMeasure E).toReal = ∑ a : α, if a ∈ E then (p a).toReal else 0 :=
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal p E
  have hqE : (q.toOuterMeasure E).toReal = ∑ a : α, if a ∈ E then (q a).toReal else 0 :=
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal q E
  have hpEc : (p.toOuterMeasure Eᶜ).toReal = ∑ a : α, if a ∈ Eᶜ then (p a).toReal else 0 := by
    simpa using Cslib.Probability.PMF.toOuterMeasure_apply_toReal p Eᶜ
  have hqEc : (q.toOuterMeasure Eᶜ).toReal = ∑ a : α, if a ∈ Eᶜ then (q a).toReal else 0 := by
    simpa using Cslib.Probability.PMF.toOuterMeasure_apply_toReal q Eᶜ
  have hsum_compl :
      ((p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal) +
        ((p.toOuterMeasure Eᶜ).toReal - (q.toOuterMeasure Eᶜ).toReal) = 0 := by
    have hp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p E
    have hq := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl q E
    linarith
  have habs_eq :
      |(p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal| =
        |(p.toOuterMeasure Eᶜ).toReal - (q.toOuterMeasure Eᶜ).toReal| := by
    have hneg : (p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal =
        -((p.toOuterMeasure Eᶜ).toReal - (q.toOuterMeasure Eᶜ).toReal) := by linarith
    rw [hneg, abs_neg]
  have h1 : |(p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal| ≤
      ∑ a : α, if a ∈ E then |(p a).toReal - (q a).toReal| else 0 := by
    rw [hpE, hqE, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
    split_ifs <;> simp
  have h2 : |(p.toOuterMeasure Eᶜ).toReal - (q.toOuterMeasure Eᶜ).toReal| ≤
      ∑ a : α, if a ∈ Eᶜ then |(p a).toReal - (q a).toReal| else 0 := by
    rw [hpEc, hqEc, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ ?_)
    split_ifs <;> simp
  have hcomb :
      (∑ a : α, if a ∈ E then |(p a).toReal - (q a).toReal| else 0) +
        (∑ a : α, if a ∈ Eᶜ then |(p a).toReal - (q a).toReal| else 0) =
      ∑ a : α, |(p a).toReal - (q a).toReal| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a ∈ E
    · simp [ha]
    · simp [ha]
  unfold tvDist
  linarith

/-- **Le Cam's two-point lower bound**: if an estimator `est` approximates two separated values
`v₁, v₂` (`2 * ε < |v₁ - v₂|`) within `< ε` with failure probability `≤ 1 / 3` under both `p`
and `q`, then `1 / 3 ≤ tvDist p q`. -/
theorem leCam_two_point_tv_ge {α : Type*} [Fintype α] (p q : PMF α) (est : α → ℝ)
    {v₁ v₂ ε : ℝ} (hsep : 2 * ε < |v₁ - v₂|)
    (hp : (p.toOuterMeasure {ω | ε ≤ |est ω - v₁|}).toReal ≤ 1 / 3)
    (hq : (q.toOuterMeasure {ω | ε ≤ |est ω - v₂|}).toReal ≤ 1 / 3) :
    (1 / 3 : ℝ) ≤ tvDist p q := by
  let E : Set α := {ω | |est ω - v₁| < ε}
  have hEc : Eᶜ = {ω | ε ≤ |est ω - v₁|} := by
    ext ω
    simp [E]
  have hpE : 2 / 3 ≤ (p.toOuterMeasure E).toReal := by
    have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p E
    rw [hEc] at hsum
    linarith
  have hsub : E ⊆ {ω | ε ≤ |est ω - v₂|} := by
    intro ω hω
    change |est ω - v₁| < ε at hω
    change ε ≤ |est ω - v₂|
    have htri : |v₁ - v₂| ≤ |est ω - v₁| + |est ω - v₂| := by
      have : v₁ - v₂ = (est ω - v₂) - (est ω - v₁) := by ring
      rw [this]
      have h := abs_sub (est ω - v₂) (est ω - v₁)
      linarith
    linarith
  have hqE : (q.toOuterMeasure E).toReal ≤ 1 / 3 := by
    have hmono : q.toOuterMeasure E ≤ q.toOuterMeasure {ω | ε ≤ |est ω - v₂|} :=
      q.toOuterMeasure.mono hsub
    have htoReal : (q.toOuterMeasure E).toReal ≤
        (q.toOuterMeasure {ω | ε ≤ |est ω - v₂|}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmono
    linarith
  have htv := abs_toOuterMeasure_sub_le_tvDist p q E
  have hle : (p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal ≤ tvDist p q :=
    (le_abs_self _).trans htv
  linarith

/-- **$\chi^2$-divergence tensorization**: for product distributions `p^{\otimes M}` and
`q^{\otimes M}` on `Fin M → α` where `p` has full support,
$4 \cdot \mathrm{TV}(p^{\otimes M}, q^{\otimes M})^2 \le
(\sum_a q(a)^2 / p(a))^M - 1$. -/
theorem tvDist_pi_sq_le_chiSq {α : Type*} [Fintype α] (M : ℕ) (p q : PMF α)
    (hp_pos : ∀ a : α, 0 < (p a).toReal) :
    4 * (tvDist (Cslib.Probability.PMF.pi fun _ : Fin M ↦ p)
      (Cslib.Probability.PMF.pi fun _ : Fin M ↦ q)) ^ 2 ≤
      (∑ a : α, (q a).toReal ^ 2 / (p a).toReal) ^ M - 1 := by
  set P := Cslib.Probability.PMF.pi fun _ : Fin M ↦ p
  set Q := Cslib.Probability.PMF.pi fun _ : Fin M ↦ q
  have hP_toReal : ∀ ω : Fin M → α, (P ω).toReal = ∏ t : Fin M, (p (ω t)).toReal := by
    intro ω
    rw [show P ω = ∏ t : Fin M, p (ω t) from Cslib.Probability.PMF.pi_apply _ ω,
      ENNReal.toReal_prod]
  have hQ_toReal : ∀ ω : Fin M → α, (Q ω).toReal = ∏ t : Fin M, (q (ω t)).toReal := by
    intro ω
    rw [show Q ω = ∏ t : Fin M, q (ω t) from Cslib.Probability.PMF.pi_apply _ ω,
      ENNReal.toReal_prod]
  have hP_pos : ∀ ω : Fin M → α, 0 < (P ω).toReal := fun ω ↦ by
    rw [hP_toReal]
    exact Finset.prod_pos fun t _ ↦ hp_pos (ω t)
  have h2tv : 2 * tvDist P Q = ∑ ω : Fin M → α,
      Real.sqrt (P ω).toReal * (|(P ω).toReal - (Q ω).toReal| / Real.sqrt (P ω).toReal) := by
    unfold tvDist
    rw [show 2 * ((1 / 2 : ℝ) * ∑ ω, |(P ω).toReal - (Q ω).toReal|) =
      ∑ ω, |(P ω).toReal - (Q ω).toReal| by ring]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hsq : Real.sqrt (P ω).toReal ≠ 0 := (Real.sqrt_pos.mpr (hP_pos ω)).ne'
    field_simp [hsq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M → α))
    (fun ω ↦ Real.sqrt (P ω).toReal)
    (fun ω ↦ |(P ω).toReal - (Q ω).toReal| / Real.sqrt (P ω).toReal)
  have hsumP : ∑ ω : Fin M → α, (Real.sqrt (P ω).toReal) ^ 2 = 1 := by
    have hterm : ∀ ω, (Real.sqrt (P ω).toReal) ^ 2 = (P ω).toReal :=
      fun ω ↦ Real.sq_sqrt (hP_pos ω).le
    simp_rw [hterm]
    exact sum_pmf_toReal P
  have hsum_chi :
      ∑ ω : Fin M → α, (|(P ω).toReal - (Q ω).toReal| / Real.sqrt (P ω).toReal) ^ 2 =
        (∑ a : α, (q a).toReal ^ 2 / (p a).toReal) ^ M - 1 := by
    have hterm : ∀ ω : Fin M → α,
        (|(P ω).toReal - (Q ω).toReal| / Real.sqrt (P ω).toReal) ^ 2 =
          (Q ω).toReal ^ 2 / (P ω).toReal - 2 * (Q ω).toReal + (P ω).toReal := by
      intro ω
      have hpos := hP_pos ω
      rw [div_pow, sq_abs, Real.sq_sqrt hpos.le]
      field_simp [hpos.ne']
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_pmf_toReal P, sum_pmf_toReal Q]
    have hprod :
        ∑ ω : Fin M → α, (Q ω).toReal ^ 2 / (P ω).toReal =
          (∑ a : α, (q a).toReal ^ 2 / (p a).toReal) ^ M := by
      have hpoint : ∀ ω : Fin M → α,
          (Q ω).toReal ^ 2 / (P ω).toReal =
            ∏ t : Fin M, (q (ω t)).toReal ^ 2 / (p (ω t)).toReal := by
        intro ω
        rw [hQ_toReal, hP_toReal, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      simp_rw [hpoint]
      rw [(Fintype.prod_sum fun (_ : Fin M) (a : α) ↦ (q a).toReal ^ 2 / (p a).toReal).symm,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod]
    ring
  rw [show 4 * tvDist P Q ^ 2 = (2 * tvDist P Q) ^ 2 by ring, h2tv]
  calc
    (∑ ω, Real.sqrt (P ω).toReal *
        (|(P ω).toReal - (Q ω).toReal| / Real.sqrt (P ω).toReal)) ^ 2
      ≤ (∑ ω, Real.sqrt (P ω).toReal ^ 2) *
          (∑ ω, (|(P ω).toReal - (Q ω).toReal| / Real.sqrt (P ω).toReal) ^ 2) := hcs
    _ = (∑ a : α, (q a).toReal ^ 2 / (p a).toReal) ^ M - 1 := by
        rw [hsumP, one_mul, hsum_chi]

/-- Exact $\chi^2$-divergence bound for two Bernoulli `PMF Bool` distributions when `p false`
lies in `[1/4, 3/4]`. -/
theorem bernoulli_chiSq_le (p q : PMF Bool)
    (hp_lo : (1 / 4 : ℝ) ≤ (p false).toReal) (hp_hi : (p false).toReal ≤ 3 / 4) :
    ∑ b : Bool, (q b).toReal ^ 2 / (p b).toReal ≤
      1 + (16 / 3 : ℝ) * ((q false).toReal - (p false).toReal) ^ 2 := by
  have hp_sum : (p false).toReal + (p true).toReal = 1 := by
    have := sum_pmf_toReal p
    rw [Fintype.sum_bool] at this
    linarith
  have hq_sum : (q false).toReal + (q true).toReal = 1 := by
    have := sum_pmf_toReal q
    rw [Fintype.sum_bool] at this
    linarith
  have hpt : (p true).toReal = 1 - (p false).toReal := by linarith
  have hqt : (q true).toReal = 1 - (q false).toReal := by linarith
  have hp0 : (0 : ℝ) < (p false).toReal := by linarith
  have hp1 : (0 : ℝ) < 1 - (p false).toReal := by linarith
  have hprod_ge : (3 / 16 : ℝ) ≤ (p false).toReal * (1 - (p false).toReal) := by
    nlinarith
  rw [Fintype.sum_bool, hpt, hqt]
  have hid :
      (1 - (q false).toReal) ^ 2 / (1 - (p false).toReal) +
        (q false).toReal ^ 2 / (p false).toReal =
      1 + ((q false).toReal - (p false).toReal) ^ 2 /
        ((p false).toReal * (1 - (p false).toReal)) := by
    field_simp [hp0.ne', hp1.ne']
    ring
  rw [hid]
  have hdiv :
      ((q false).toReal - (p false).toReal) ^ 2 / ((p false).toReal * (1 - (p false).toReal)) ≤
        (16 / 3 : ℝ) * ((q false).toReal - (p false).toReal) ^ 2 := by
    rw [div_le_iff₀ (mul_pos hp0 hp1)]
    have hsq : 0 ≤ ((q false).toReal - (p false).toReal) ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-- **Unconditional Bernoulli sample-complexity lower bound**: any estimator `est : (Fin M → Bool)
→ ℝ` distinguishing `p^{\otimes M}` and `q^{\otimes M}` (with `p false ∈ [1/4, 3/4]`,
`|(q false).toReal - (p false).toReal| ≤ Δ`, separated target values `2 * ε < |v₁ - v₂|`, and
failure probability `≤ 1 / 3` on both) must satisfy `M ≥ 3 / (52 * Δ ^ 2)`. -/
theorem bernoulli_leCam_sample_lower_bound {M : ℕ} (p q : PMF Bool) (est : (Fin M → Bool) → ℝ)
    {v₁ v₂ ε Δ : ℝ} (hΔ : 0 < Δ) (hsep : 2 * ε < |v₁ - v₂|)
    (hp_lo : (1 / 4 : ℝ) ≤ (p false).toReal) (hp_hi : (p false).toReal ≤ 3 / 4)
    (hbias : |(q false).toReal - (p false).toReal| ≤ Δ)
    (hp_err : ((Cslib.Probability.PMF.pi fun _ : Fin M ↦ p).toOuterMeasure
      {ω | ε ≤ |est ω - v₁|}).toReal ≤ 1 / 3)
    (hq_err : ((Cslib.Probability.PMF.pi fun _ : Fin M ↦ q).toOuterMeasure
      {ω | ε ≤ |est ω - v₂|}).toReal ≤ 1 / 3) :
    (3 : ℝ) / (52 * Δ ^ 2) ≤ M := by
  have hp_pos : ∀ b : Bool, 0 < (p b).toReal := by
    have hp_sum : (p false).toReal + (p true).toReal = 1 := by
      have := sum_pmf_toReal p
      rw [Fintype.sum_bool] at this
      linarith
    intro b
    cases b <;> linarith
  have htv := leCam_two_point_tv_ge
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦ p)
    (Cslib.Probability.PMF.pi fun _ : Fin M ↦ q) est hsep hp_err hq_err
  have hchi := tvDist_pi_sq_le_chiSq M p q hp_pos
  have hber := bernoulli_chiSq_le p q hp_lo hp_hi
  have hsq_le : ((q false).toReal - (p false).toReal) ^ 2 ≤ Δ ^ 2 := by
    have hab := abs_le.mp hbias
    nlinarith
  have hbase_le : ∑ b : Bool, (q b).toReal ^ 2 / (p b).toReal ≤ 1 + (16 / 3 : ℝ) * Δ ^ 2 := by
    linarith
  have hbase_nonneg : 0 ≤ ∑ b : Bool, (q b).toReal ^ 2 / (p b).toReal :=
    Finset.sum_nonneg fun b _ ↦ div_nonneg (sq_nonneg _) (hp_pos b).le
  have hpow_le : (∑ b : Bool, (q b).toReal ^ 2 / (p b).toReal) ^ M ≤
      Real.exp ((M : ℝ) * ((16 / 3 : ℝ) * Δ ^ 2)) := by
    calc
      (∑ b : Bool, (q b).toReal ^ 2 / (p b).toReal) ^ M
        ≤ (1 + (16 / 3 : ℝ) * Δ ^ 2) ^ M := pow_le_pow_left₀ hbase_nonneg hbase_le M
      _ ≤ (Real.exp ((16 / 3 : ℝ) * Δ ^ 2)) ^ M :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp ((16 / 3 : ℝ) * Δ ^ 2)]) M
      _ = Real.exp ((M : ℝ) * ((16 / 3 : ℝ) * Δ ^ 2)) := by rw [← Real.exp_nat_mul]
  have h49 : (13 / 9 : ℝ) ≤ Real.exp ((M : ℝ) * ((16 / 3 : ℝ) * Δ ^ 2)) := by
    have h4tv : (4 / 9 : ℝ) ≤ 4 * tvDist (Cslib.Probability.PMF.pi fun _ : Fin M ↦ p)
        (Cslib.Probability.PMF.pi fun _ : Fin M ↦ q) ^ 2 := by
      nlinarith
    linarith
  have hlog : Real.log (13 / 9 : ℝ) ≤ (M : ℝ) * ((16 / 3 : ℝ) * Δ ^ 2) := by
    have := Real.log_le_log (by norm_num) h49
    rwa [Real.log_exp] at this
  have hlog_lb : (4 / 13 : ℝ) ≤ Real.log (13 / 9 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 13 / 9)
    norm_num at h
    exact h
  have hcomb : (4 / 13 : ℝ) ≤ (M : ℝ) * ((16 / 3 : ℝ) * Δ ^ 2) := le_trans hlog_lb hlog
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Probability of the `+1` (`false`) Pauli-$X$ outcome equals `(1 + ⟨X⟩) / 2`. -/
theorem pauliXPOVM_false_toReal {σ : Matrix Bool Bool ℂ}
    (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    (pauliXPOVM.measureDensity σ hσ false).toReal =
      (1 + (Cslib.Quantum.pauliX * σ).trace.re) / 2 := by
  have hsum : (pauliXPOVM.measureDensity σ hσ false).toReal +
      (pauliXPOVM.measureDensity σ hσ true).toReal = 1 := by
    have := sum_pmf_toReal (pauliXPOVM.measureDensity σ hσ)
    rw [Fintype.sum_bool] at this
    linarith
  have hmean := sum_pauliXPOVM_mul_outcomeSign hσ
  rw [Fintype.sum_bool, outcomeSign_false, outcomeSign_true] at hmean
  linarith

/-- Helper bridge directly from QSF Pauli-$X$ expectation values to the Bernoulli Le Cam sample
lower bound. -/
theorem pauliX_leCam_sample_lower_bound {M : ℕ}
    {σ₁ σ₂ : Matrix Bool Bool ℂ}
    (hσ₁ : Cslib.Quantum.IsDensityMatrix σ₁) (hσ₂ : Cslib.Quantum.IsDensityMatrix σ₂)
    (est : (Fin M → Bool) → ℝ)
    {v₁ v₂ ε Δ : ℝ} (hΔ : 0 < Δ) (hsep : 2 * ε < |v₁ - v₂|)
    (hmid : |(Cslib.Quantum.pauliX * σ₁).trace.re| ≤ 1 / 2)
    (hdiff : |(Cslib.Quantum.pauliX * σ₂).trace.re -
      (Cslib.Quantum.pauliX * σ₁).trace.re| ≤ 2 * Δ)
    (h1 : ((Cslib.Probability.PMF.pi fun _ : Fin M ↦
      pauliXPOVM.measureDensity σ₁ hσ₁).toOuterMeasure
      {ω | ε ≤ |est ω - v₁|}).toReal ≤ 1 / 3)
    (h2 : ((Cslib.Probability.PMF.pi fun _ : Fin M ↦
      pauliXPOVM.measureDensity σ₂ hσ₂).toOuterMeasure
      {ω | ε ≤ |est ω - v₂|}).toReal ≤ 1 / 3) :
    (3 : ℝ) / (52 * Δ ^ 2) ≤ M := by
  have hlo : (1 / 4 : ℝ) ≤ (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal := by
    rw [pauliXPOVM_false_toReal hσ₁]
    linarith [(abs_le.mp hmid).1]
  have hhi : (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal ≤ 3 / 4 := by
    rw [pauliXPOVM_false_toReal hσ₁]
    linarith [(abs_le.mp hmid).2]
  have hbias : |(pauliXPOVM.measureDensity σ₂ hσ₂ false).toReal -
      (pauliXPOVM.measureDensity σ₁ hσ₁ false).toReal| ≤ Δ := by
    rw [pauliXPOVM_false_toReal hσ₁, pauliXPOVM_false_toReal hσ₂]
    have heq : (1 + (Cslib.Quantum.pauliX * σ₂).trace.re) / 2 -
        (1 + (Cslib.Quantum.pauliX * σ₁).trace.re) / 2 =
        ((Cslib.Quantum.pauliX * σ₂).trace.re - (Cslib.Quantum.pauliX * σ₁).trace.re) / 2 := by
      ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact bernoulli_leCam_sample_lower_bound _ _ est hΔ hsep hlo hhi hbias h1 h2

/-- **Necessity of the $\gamma^2$ factor in Theorem 1 (`main.tex:564`)**: even at fixed degree
`n = 2` and qubit dimension `d = 2`, scaling `α = ![0, c]` ($c \ge 4$, so $\gamma = c$) forces
any QSF Pauli-$X$ estimator achieving error `< ε` ($\varepsilon \le 1 / 4$) with failure
probability `≤ 1 / 3` to use at least $\frac{3}{52} \cdot \frac{\gamma^2}{\varepsilon^2}$
measurement rounds (hence no $\mathcal{O}(n/\varepsilon^2)$ bound uniform in $\alpha$ holds). -/
theorem theorem1_gamma_dependence_necessary {c ε : ℝ} (hc : 4 ≤ c)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    let α : Fin 2 → ℝ := ![0, c]
    ∀ (M : ℕ) (est : (Fin M → Bool) → ℝ),
      (∀ (ρ : Matrix Bool Bool ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ),
        ((Cslib.Probability.PMF.pi fun _ : Fin M ↦
          qsfOutcomePMF (by omega : 0 < 2) α (fun j ↦ qsfAngle (α j)) hρ).toOuterMeasure
          {ω | ε ≤ |est ω - polyStateFn α ρ|}).toReal ≤ 1 / 3) →
      (3 : ℝ) / (52 * (4 * ε / coeffL1Norm α) ^ 2) ≤ M := by
  intro α M est hall
  have hγ : coeffL1Norm α = c := by
    simp only [coeffL1Norm_eq_sum, Fin.sum_univ_two, α, Matrix.cons_val_zero, Matrix.cons_val_one,
      abs_zero, zero_add]
    exact abs_of_pos (by linarith)
  have hγpos : 0 < coeffL1Norm α := by linarith
  -- Choose two diagonal qubit states whose purities differ by `3 * ε / c`
  let η : ℝ := Real.sqrt (3 * ε / (2 * c))
  have hη_sq : η ^ 2 = 3 * ε / (2 * c) := Real.sq_sqrt (by positivity)
  have hη_lt : η < 1 / 2 := by
    have hlt : 3 * ε / (2 * c) < (1 / 2 : ℝ) ^ 2 := by
      have : 3 * ε ≤ 3 / 4 := by linarith
      have : (2 : ℝ) * c ≥ 8 := by linarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have h1 := Real.sqrt_lt_sqrt (by positivity) hlt
    simpa [η, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using h1
  have hη_nonneg : 0 ≤ η := Real.sqrt_nonneg _
  let ρ₁ : Matrix Bool Bool ℂ := Matrix.diagonal fun _ ↦ (1 / 2 : ℂ)
  let ρ₂ : Matrix Bool Bool ℂ :=
    Matrix.diagonal fun b ↦ if b then ((1 / 2 - η : ℝ) : ℂ) else ((1 / 2 + η : ℝ) : ℂ)
  have hρ₁ : Cslib.Quantum.IsDensityMatrix ρ₁ :=
    { posSemidef := Matrix.posSemidef_diagonal_iff.mpr fun _ ↦
        Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
      trace_eq_one := by simp [ρ₁, Matrix.trace_diagonal] }
  have hρ₂ : Cslib.Quantum.IsDensityMatrix ρ₂ :=
    { posSemidef := Matrix.posSemidef_diagonal_iff.mpr fun b ↦ by
        cases b
        · exact Complex.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩
        · exact Complex.nonneg_iff.mpr ⟨by simp; linarith, by simp⟩
      trace_eq_one := by
        simp only [ρ₂, Matrix.trace_diagonal, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        push_cast
        ring }
  have hf₁ : polyStateFn α ρ₁ = c / 2 := by
    have hsq : ρ₁ ^ 2 = Matrix.diagonal fun _ ↦ (1 / 4 : ℂ) := by
      rw [sq, Matrix.diagonal_mul_diagonal]
      congr 1; ext b; norm_num
    simp only [polyStateFn_eq_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_one,
      α, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, hsq,
      Matrix.trace_diagonal, Fintype.sum_bool]
    norm_num
    ring
  have hf₂ : polyStateFn α ρ₂ = c / 2 + 3 * ε := by
    have hsq : ρ₂ ^ 2 = Matrix.diagonal fun b ↦
        if b then (((1 / 2 - η) ^ 2 : ℝ) : ℂ) else (((1 / 2 + η) ^ 2 : ℝ) : ℂ) := by
      rw [sq, Matrix.diagonal_mul_diagonal]
      congr 1; ext b; cases b <;> simp [sq]
    simp only [polyStateFn_eq_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_one,
      α, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, hsq,
      Matrix.trace_diagonal, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← Complex.ofReal_add, Complex.ofReal_re]
    have hcalc : c * ((1 / 2 - η) ^ 2 + (1 / 2 + η) ^ 2) = c * (1 / 2 + 2 * η ^ 2) := by ring
    rw [hcalc, hη_sq]
    field_simp [(by linarith : c ≠ 0)]
  have hmid : |(Cslib.Quantum.pauliX *
      qsfReducedAncilla (by omega : 0 < 2) α (fun j ↦ qsfAngle (α j)) ρ₁).trace.re| ≤ 1 / 2 := by
    rw [qsf_pauliX_expectation (by omega) hγpos hρ₁, hf₁, hγ]
    have : c / 2 / c = 1 / 2 := by field_simp [(by linarith : c ≠ 0)]
    rw [this]
    norm_num
  have hdiff : |(Cslib.Quantum.pauliX *
        qsfReducedAncilla (by omega : 0 < 2) α (fun j ↦ qsfAngle (α j)) ρ₂).trace.re -
      (Cslib.Quantum.pauliX *
        qsfReducedAncilla (by omega : 0 < 2) α (fun j ↦ qsfAngle (α j)) ρ₁).trace.re| ≤
      2 * (4 * ε / coeffL1Norm α) := by
    rw [qsf_pauliX_expectation (by omega) hγpos hρ₁,
      qsf_pauliX_expectation (by omega) hγpos hρ₂, hf₁, hf₂, hγ]
    have heq : (c / 2 + 3 * ε) / c - c / 2 / c = 3 * ε / c := by ring
    rw [heq, abs_of_pos (by positivity)]
    have : 2 * (4 * ε / c) = 8 * ε / c := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hsep : 2 * ε < |polyStateFn α ρ₁ - polyStateFn α ρ₂| := by
    rw [hf₁, hf₂]
    have : c / 2 - (c / 2 + 3 * ε) = -(3 * ε) := by ring
    rw [this, abs_neg, abs_of_pos (by positivity)]
    linarith
  have h1 := hall ρ₁ hρ₁
  have h2 := hall ρ₂ hρ₂
  simp_rw [qsfOutcomePMF_eq_measureDensity] at h1 h2
  exact pauliX_leCam_sample_lower_bound
    (isDensityMatrix_qsfReducedAncilla (by omega) α _ hρ₁)
    (isDensityMatrix_qsfReducedAncilla (by omega) α _ hρ₂)
    est (by positivity) hsep hmid hdiff h1 h2

end TVAndLeCam

end Papers.arxiv_2412_01696
