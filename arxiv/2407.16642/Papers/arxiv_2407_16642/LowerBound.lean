module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryeh Kontorovich, Ariel Avital, "Sharp
   bounds on aggregate expert error", arXiv:2407.16642 (v1), https://arxiv.org/abs/2407.16642v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16642.OptimalError
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lower Bounds on Bayes-Optimal Aggregate Expert Error

Formalizes the information-theoretic and harmonic-mean lower bounds on the Bayes-optimal
aggregate expert error probability from Kontorovich and Avital (`arXiv:2407.16642v1`, Section 3
and Sections 4.3–4.5), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_16642.min_eq_sqrt_mul_exp_half_abs_log`: identity `eq:uvmin`,
  $\min(u, v) = \sqrt{u v} \exp(-\frac{1}{2} |\log(u / v)|)$ for $u, v > 0$.
- `Papers.arxiv_2407_16642.min_compProb_add_ge`: inequality `eq:stumin`,
  $\min(s, \bar{t}) + \min(t, \bar{s}) \ge 2 \min(u, \bar{u})$ for $s, t \in [0, 1]$ and
  $u = (s + t) / 2$.
- `Papers.arxiv_2407_16642.prodPMF2`, `Papers.arxiv_2407_16642.l1MinOverlap_prod_ge`, and
  `Papers.arxiv_2407_16642.prod_finTvDist_le`: product $\ell_1$ overlap supermultiplicativity
  (`lem:min-tens`) and product total variation subadditivity.
- `Papers.arxiv_2407_16642.l1MinOverlap_prodBernoulliPMF_ge`: $n$-fold product Bernoulli overlap
  lower bound.
- `Papers.arxiv_2407_16642.errorProb_bayesOptimalRule_ge`: Theorem `thm:lb`, the general
  asymmetric lower bound in terms of balanced accuracies $\pi_i = (\psi_i + \eta_i) / 2$.
- `Papers.arxiv_2407_16642.errorProb_bayesOptimalRule_symm_ge`: Theorem `thm:lb-symm`, the
  sharpened symmetric lower bound ($\psi = \eta = p$) via uniform expectation, Jensen's inequality,
  Cauchy–Schwarz, and orthogonality of centered coordinate log-ratios.
- `Papers.arxiv_2407_16642.l2_norm_logOdds_le_l1_norm`,
  `Papers.arxiv_2407_16642.errorProb_bayesOptimalRule_half_eq`, and
  `Papers.arxiv_2407_16642.symm_lowerBound_half_eq`: $\ell_2 \le \ell_1$ comparison and exactness
  at $p_i = 1/2$.

## Source correspondence

- `alt2025.tex`, Section 3 (`thm:lb`, `thm:lb-symm`, lines 641–712) and Sections 4.3–4.5
  (`eq:uvmin`, `eq:stumin`, `lem:min-tens`, lines 1178–1454).
-/

public section

namespace Papers.arxiv_2407_16642

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-- Identity `eq:uvmin`: for positive reals $u, v > 0$,
$\min(u, v) = \sqrt{u v} \exp\left(-\frac{1}{2} \left|\log \frac{u}{v}\right|\right)$. -/
theorem min_eq_sqrt_mul_exp_half_abs_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    min u v = Real.sqrt (u * v) * Real.exp (-(1 / 2 : ℝ) * |Real.log (u / v)|) := by
  have huv_pos : 0 < u / v := div_pos hu hv
  have huv_prod_nonneg : 0 ≤ u * v := mul_nonneg hu.le hv.le
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv]
    have hlog_nonpos : Real.log (u / v) ≤ 0 :=
      Real.log_nonpos huv_pos.le ((div_le_one hv).mpr huv)
    have harg : -(1 / 2 : ℝ) * |Real.log (u / v)| = (1 / 2 : ℝ) * Real.log (u / v) := by
      rw [abs_of_nonpos hlog_nonpos]
      ring
    rw [harg, ← Real.log_rpow huv_pos, Real.exp_log (Real.rpow_pos_of_pos huv_pos _),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul huv_prod_nonneg]
    have hsq : u * v * (u / v) = u ^ 2 := by
      field_simp [hv.ne']
    rw [hsq, Real.sqrt_sq hu.le]
  · rw [min_eq_right hvu]
    have hlog_nonneg : 0 ≤ Real.log (u / v) :=
      Real.log_nonneg ((one_le_div hv).mpr hvu)
    have harg : -(1 / 2 : ℝ) * |Real.log (u / v)| = (-(1 / 2 : ℝ)) * Real.log (u / v) := by
      rw [abs_of_nonneg hlog_nonneg]
    rw [harg, ← Real.log_rpow huv_pos,
      Real.exp_log (Real.rpow_pos_of_pos huv_pos _), Real.rpow_neg huv_pos.le,
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, ← Real.sqrt_div huv_prod_nonneg]
    have hsq : (u * v) / (u / v) = v ^ 2 := by
      field_simp [hu.ne', hv.ne']
    rw [hsq, Real.sqrt_sq hv.le]

/-- Inequality `eq:stumin`: for $s, t \in \mathbb{R}$ and $u = (s + t) / 2$,
$2 \min(u, \bar{u}) \le \min(s, \bar{t}) + \min(t, \bar{s})$. -/
theorem min_compProb_add_ge (s t : ℝ) :
    2 * min ((s + t) / 2) (compProb ((s + t) / 2)) ≤ min s (compProb t) + min t (compProb s) := by
  simp only [compProb_apply]
  rcases le_total (s + t) 1 with h | h
  · have h1 : s ≤ 1 - t := by linarith
    have h2 : t ≤ 1 - s := by linarith
    have h3 : (s + t) / 2 ≤ 1 - (s + t) / 2 := by linarith
    rw [min_eq_left h1, min_eq_left h2, min_eq_left h3]
    linarith
  · have h1 : 1 - t ≤ s := by linarith
    have h2 : 1 - s ≤ t := by linarith
    have h3 : 1 - (s + t) / 2 ≤ (s + t) / 2 := by linarith
    rw [min_eq_right h1, min_eq_right h2, min_eq_right h3]
    linarith

/-- Product probability mass function $P \otimes Q$ on a product type $\Omega_1 \times
\Omega_2$. -/
noncomputable def prodPMF2 {Ω₁ Ω₂ : Type*}
    (P : PMF Ω₁) (Q : PMF Ω₂) : PMF (Ω₁ × Ω₂) :=
  P.bind fun x ↦ Q.map fun y ↦ (x, y)

lemma prodPMF2_def {Ω₁ Ω₂ : Type*}
    (P : PMF Ω₁) (Q : PMF Ω₂) :
    prodPMF2 P Q = P.bind fun x ↦ Q.map fun y ↦ (x, y) := by
  unfold prodPMF2
  rfl

@[simp]
lemma prodPMF2_apply {Ω₁ Ω₂ : Type*}
    (P : PMF Ω₁) (Q : PMF Ω₂) (p : Ω₁ × Ω₂) :
    prodPMF2 P Q p = P p.1 * Q p.2 := by
  rw [prodPMF2, PMF.bind_apply, tsum_eq_single p.1]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single p.2]
    · simp
    · intro b hb
      have hne : p ≠ (p.1, b) := fun h ↦ hb (congrArg Prod.snd h).symm
      simp [hne]
  · intro a ha
    have hne : ∀ b : Ω₂, p ≠ (a, b) := fun b h ↦ ha (congrArg Prod.fst h).symm
    simp [PMF.map_apply, hne]

lemma prodPMF2_toProbDist_apply {Ω₁ Ω₂ : Type*}
    (P : PMF Ω₁) (Q : PMF Ω₂) (p : Ω₁ × Ω₂) :
    (prodPMF2 P Q).toProbDist p = P.toProbDist p.1 * Q.toProbDist p.2 := by
  simp [PMF.toProbDist_apply, prodPMF2_apply, ENNReal.toReal_mul]

/-- Lemma `lem:min-tens`: supermultiplicativity of $\ell_1$ overlap under finite product
measures, $\|P \wedge P'\|_1 \cdot \|Q \wedge Q'\|_1 \le \|(P \otimes Q) \wedge
(P' \otimes Q')\|_1$. -/
theorem l1MinOverlap_prod_ge {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P P' : PMF Ω₁) (Q Q' : PMF Ω₂) :
    l1MinOverlap P.toProbDist P'.toProbDist * l1MinOverlap Q.toProbDist Q'.toProbDist ≤
      l1MinOverlap (prodPMF2 P Q).toProbDist (prodPMF2 P' Q').toProbDist := by
  rw [l1MinOverlap_apply, l1MinOverlap_apply, l1MinOverlap_apply, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [prodPMF2_toProbDist_apply, prodPMF2_toProbDist_apply]
  exact min_mul_le_mul_min
    (P.isProbDist_toProbDist.nonneg p.1) (P'.isProbDist_toProbDist.nonneg p.1)
    (Q.isProbDist_toProbDist.nonneg p.2) (Q'.isProbDist_toProbDist.nonneg p.2)

/-- Product total variation subadditivity:
$\|P \otimes Q - P' \otimes Q'\|_{\mathrm{TV}} \le \|P - P'\|_{\mathrm{TV}} +
\|Q - Q'\|_{\mathrm{TV}} - \|P - P'\|_{\mathrm{TV}} \|Q - Q'\|_{\mathrm{TV}}$. -/
theorem prod_finTvDist_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P P' : PMF Ω₁) (Q Q' : PMF Ω₂) :
    ProbabilityTheory.finTvDist (prodPMF2 P Q).toProbDist (prodPMF2 P' Q').toProbDist ≤
      ProbabilityTheory.finTvDist P.toProbDist P'.toProbDist +
        ProbabilityTheory.finTvDist Q.toProbDist Q'.toProbDist -
        ProbabilityTheory.finTvDist P.toProbDist P'.toProbDist *
          ProbabilityTheory.finTvDist Q.toProbDist Q'.toProbDist := by
  have hov := l1MinOverlap_prod_ge P P' Q Q'
  rw [l1MinOverlap_eq_one_sub_finTvDist, l1MinOverlap_eq_one_sub_finTvDist,
    l1MinOverlap_eq_one_sub_finTvDist] at hov
  linarith

/-- $n$-fold product Bernoulli $\ell_1$ overlap lower bound:
$\prod_{i=1}^n (\min(p_i, q_i) + \min(\bar{p}_i, \bar{q}_i)) \le
\|\mathrm{Ber}(p) \wedge \mathrm{Ber}(q)\|_1$. -/
theorem l1MinOverlap_prodBernoulliPMF_ge {n : ℕ}
    (p q : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    ∏ i : Fin n, (min (p i) (q i) + min (compProb (p i)) (compProb (q i))) ≤
      l1MinOverlap (prodBernoulliPMF p hp0 hp1).toProbDist
        (prodBernoulliPMF q hq0 hq1).toProbDist := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, l1MinOverlap_apply]
    simp only [Finset.univ_unique, Finset.sum_singleton, prodBernoulliPMF_zero, min_self, le_refl]
  | succ n ih =>
    let P₀ := bernoulliPMF (p 0) (hp0 0) (hp1 0)
    let Q₀ := bernoulliPMF (q 0) (hq0 0) (hq1 0)
    let Ptail := prodBernoulliPMF (Fin.tail p) (fun i ↦ hp0 i.succ) (fun i ↦ hp1 i.succ)
    let Qtail := prodBernoulliPMF (Fin.tail q) (fun i ↦ hq0 i.succ) (fun i ↦ hq1 i.succ)
    have hsplit :
        l1MinOverlap (prodBernoulliPMF p hp0 hp1).toProbDist
          (prodBernoulliPMF q hq0 hq1).toProbDist =
        l1MinOverlap (prodPMF2 P₀ Ptail).toProbDist (prodPMF2 Q₀ Qtail).toProbDist := by
      rw [l1MinOverlap_apply, l1MinOverlap_apply]
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool))
        (fun x ↦ min ((prodBernoulliPMF p hp0 hp1).toProbDist x)
          ((prodBernoulliPMF q hq0 hq1).toProbDist x))]
      refine Finset.sum_congr rfl fun bx _ ↦ ?_
      rcases bx with ⟨b, x'⟩
      simp only [Fin.consEquiv_apply, prodBernoulliPMF_succ, Fin.cons_zero,
        Fin.tail_cons, prodPMF2_toProbDist_apply]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, P₀, Q₀, Ptail, Qtail,
          bernoulliPMF_toProbDist_false]
      · simp only [↓reduceIte, P₀, Q₀, Ptail, Qtail, bernoulliPMF_toProbDist_true]
    have hhead :
        l1MinOverlap P₀.toProbDist Q₀.toProbDist =
          min (p 0) (q 0) + min (compProb (p 0)) (compProb (q 0)) := by
      rw [l1MinOverlap_apply, Fintype.sum_bool]
      simp only [P₀, Q₀, bernoulliPMF_toProbDist_true, bernoulliPMF_toProbDist_false]
    have hhead_nonneg : 0 ≤ min (p 0) (q 0) + min (compProb (p 0)) (compProb (q 0)) :=
      add_nonneg (le_min (hp0 0) (hq0 0))
        (le_min (compProb_nonneg_iff.mpr (hp1 0)) (compProb_nonneg_iff.mpr (hq1 0)))
    rw [Fin.prod_univ_succ, hsplit]
    calc
      (min (p 0) (q 0) + min (compProb (p 0)) (compProb (q 0))) *
          ∏ i : Fin n,
            (min (Fin.tail p i) (Fin.tail q i) +
              min (compProb (Fin.tail p i)) (compProb (Fin.tail q i)))
        ≤ l1MinOverlap P₀.toProbDist Q₀.toProbDist *
            l1MinOverlap Ptail.toProbDist Qtail.toProbDist := by
          rw [hhead]
          exact mul_le_mul_of_nonneg_left
            (ih (Fin.tail p) (Fin.tail q) (fun i ↦ hp0 i.succ) (fun i ↦ hp1 i.succ)
              (fun i ↦ hq0 i.succ) (fun i ↦ hq1 i.succ))
            hhead_nonneg
      _ ≤ l1MinOverlap (prodPMF2 P₀ Ptail).toProbDist (prodPMF2 Q₀ Qtail).toProbDist :=
          l1MinOverlap_prod_ge P₀ Q₀ Ptail Qtail

private lemma prod_sqrt {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, Real.sqrt (f i) = Real.sqrt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← Real.sqrt_mul (hf a (Finset.mem_insert_self a s))]

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Theorem `thm:lb`: for conditionally independent experts with sensitivities
$\psi \in (0, 1)^n$, specificities $\eta \in (0, 1)^n$, prior $\theta \in (0, 1)$, and balanced
accuracies $\pi_i = (\psi_i + \eta_i) / 2$, the Bayes-optimal decision rule $f^{\mathrm{OPT}}$
satisfies
$\mathbb{P}(f^{\mathrm{OPT}}(X) \neq Y) \ge \min\{\theta, \bar{\theta}\} \cdot 2^n
\sqrt{\prod_{i=1}^n \pi_i \bar{\pi}_i} \exp\left(-\frac{1}{2} \sum_{i=1}^n
\left|\log \frac{\pi_i}{\bar{\pi}_i}\right|\right)$. -/
theorem errorProb_bayesOptimalRule_ge {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {ψ η : Fin n → ℝ} (hψ0 : ∀ i, 0 < ψ i) (hψ1 : ∀ i, ψ i < 1)
    (hη0 : ∀ i, 0 < η i) (hη1 : ∀ i, η i < 1) :
    min θ (compProb θ) * (2 : ℝ) ^ n *
        Real.sqrt (∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) *
        Real.exp (-(1 / 2 : ℝ) *
          ∑ i : Fin n, |Real.log (balancedAccuracy ψ η i / compProb (balancedAccuracy ψ η i))|) ≤
      errorProb θ hθ0.le hθ1.le ψ η
        (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)
        (fun i ↦ (hη0 i).le) (fun i ↦ (hη1 i).le)
        (bayesOptimalRule θ ψ η) := by
  rw [errorProb_bayesOptimalRule hθ0 hθ1 hψ0 hψ1 hη0 hη1]
  let P := prodBernoulliPMF ψ (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)
  let Q := prodBernoulliPMF (fun i ↦ compProb (η i))
    (fun i ↦ (compProb_pos_iff.mpr (hη1 i)).le)
    (fun i ↦ (compProb_lt_one_iff.mpr (hη0 i)).le)
  have hθ_min_nonneg : 0 ≤ min θ (compProb θ) :=
    le_min hθ0.le (compProb_nonneg_iff.mpr hθ1.le)
  have h1 : min θ (compProb θ) * l1MinOverlap P.toProbDist Q.toProbDist ≤
      l1MinOverlap (fun x ↦ θ * P.toProbDist x) (fun x ↦ compProb θ * Q.toProbDist x) :=
    mul_l1MinOverlap_le hθ0.le (compProb_nonneg_iff.mpr hθ1.le)
      (fun x ↦ P.isProbDist_toProbDist.nonneg x)
      (fun x ↦ Q.isProbDist_toProbDist.nonneg x)
  have h2 :
      ∏ i : Fin n, (min (ψ i) (compProb (η i)) + min (compProb (ψ i)) (η i)) ≤
        l1MinOverlap P.toProbDist Q.toProbDist := by
    have htmp := l1MinOverlap_prodBernoulliPMF_ge ψ (fun i ↦ compProb (η i))
      (fun i ↦ (hψ0 i).le) (fun i ↦ (hψ1 i).le)
      (fun i ↦ (compProb_pos_iff.mpr (hη1 i)).le)
      (fun i ↦ (compProb_lt_one_iff.mpr (hη0 i)).le)
    simpa only [compProb_compProb] using htmp
  have h3 :
      ∏ i : Fin n, (2 * min (balancedAccuracy ψ η i) (compProb (balancedAccuracy ψ η i))) ≤
        ∏ i : Fin n, (min (ψ i) (compProb (η i)) + min (compProb (ψ i)) (η i)) := by
    refine prod_le_prod_real Finset.univ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · have hπ := balancedAccuracy_mem_Icc
        (fun j ↦ (hψ0 j).le) (fun j ↦ (hψ1 j).le)
        (fun j ↦ (hη0 j).le) (fun j ↦ (hη1 j).le) i
      exact mul_nonneg (by norm_num) (le_min hπ.1 (compProb_nonneg_iff.mpr hπ.2))
    · rw [balancedAccuracy_apply, min_comm (compProb (ψ i)) (η i)]
      exact min_compProb_add_ge (ψ i) (η i)
  have h4 :
      ∏ i : Fin n, (2 * min (balancedAccuracy ψ η i) (compProb (balancedAccuracy ψ η i))) =
        (2 : ℝ) ^ n *
          Real.sqrt (∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) *
          Real.exp (-(1 / 2 : ℝ) *
            ∑ i : Fin n,
              |Real.log (balancedAccuracy ψ η i / compProb (balancedAccuracy ψ η i))|) := by
    have hterm : ∀ i : Fin n,
        2 * min (balancedAccuracy ψ η i) (compProb (balancedAccuracy ψ η i)) =
          2 * (Real.sqrt (balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) *
            Real.exp (-(1 / 2 : ℝ) *
              |Real.log (balancedAccuracy ψ η i / compProb (balancedAccuracy ψ η i))|)) := by
      intro i
      have hπ := balancedAccuracy_mem_Ioo hψ0 hψ1 hη0 hη1 i
      rw [min_eq_sqrt_mul_exp_half_abs_log hπ.1 (compProb_pos_iff.mpr hπ.2)]
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum, ← mul_assoc]
    congr 2
    rw [← Finset.prod_mul_distrib]
    exact prod_sqrt Finset.univ fun i _ ↦ by
      have hπ := balancedAccuracy_mem_Ioo hψ0 hψ1 hη0 hη1 i
      exact mul_nonneg hπ.1.le (compProb_pos_iff.mpr hπ.2).le
  calc
    min θ (compProb θ) * (2 : ℝ) ^ n *
        Real.sqrt (∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) *
        Real.exp (-(1 / 2 : ℝ) *
          ∑ i : Fin n, |Real.log (balancedAccuracy ψ η i / compProb (balancedAccuracy ψ η i))|)
      = min θ (compProb θ) *
          ((2 : ℝ) ^ n *
            Real.sqrt (∏ i : Fin n, balancedAccuracy ψ η i * compProb (balancedAccuracy ψ η i)) *
            Real.exp (-(1 / 2 : ℝ) *
              ∑ i : Fin n,
                |Real.log (balancedAccuracy ψ η i / compProb (balancedAccuracy ψ η i))|)) := by
        ring
    _ = min θ (compProb θ) *
          ∏ i : Fin n, (2 * min (balancedAccuracy ψ η i) (compProb (balancedAccuracy ψ η i))) := by
        rw [← h4]
    _ ≤ min θ (compProb θ) * l1MinOverlap P.toProbDist Q.toProbDist :=
        mul_le_mul_of_nonneg_left (h3.trans h2) hθ_min_nonneg
    _ ≤ l1MinOverlap (fun x ↦ θ * P.toProbDist x) (fun x ↦ compProb θ * Q.toProbDist x) := h1

private def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  cases b <;> norm_num [boolSign]

private lemma sum_boolSign_mul_boolSign {n : ℕ} (i j : Fin n) :
    (∑ x : Fin n → Bool, boolSign (x i) * boolSign (x j)) =
      if i = j then (2 : ℝ) ^ n else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, ← sq, boolSign_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow,
      Nat.cast_ofNat]
  · simp only [hij, ↓reduceIte]
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x i (!x i)
    have hflip_inv : Function.Involutive flip := by
      intro x
      ext k
      by_cases hk : k = i
      · subst hk
        simp [flip]
      · simp [flip, hk]
    have hsum_neg :
        (∑ x : Fin n → Bool, boolSign (x i) * boolSign (x j)) =
          -(∑ x : Fin n → Bool, boolSign (x i) * boolSign (x j)) := by
      conv_lhs =>
        rw [← Equiv.sum_comp hflip_inv.toPerm (fun x ↦ boolSign (x i) * boolSign (x j))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hi : boolSign (flip x i) = -boolSign (x i) := by
        cases hxi : x i <;> simp [flip, boolSign, hxi]
      have hj : boolSign (flip x j) = boolSign (x j) := by
        simp [flip, Ne.symm hij]
      rw [Function.Involutive.coe_toPerm, hi, hj]
      ring
    linarith

private lemma log_prodBernoulli_div_compProb {n : ℕ} {p : Fin n → ℝ}
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (x : Fin n → Bool) :
    Real.log
        ((prodBernoulliPMF p (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)).toProbDist x /
          (prodBernoulliPMF (fun i ↦ compProb (p i))
            (fun i ↦ (compProb_pos_iff.mpr (hp1 i)).le)
            (fun i ↦ (compProb_lt_one_iff.mpr (hp0 i)).le)).toProbDist x) =
      ∑ i : Fin n, boolSign (x i) * Real.log (p i / compProb (p i)) := by
  rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
    ← Finset.prod_div_distrib]
  have hquot :
      (∏ i : Fin n,
          (if x i then p i else compProb (p i)) /
            (if x i then compProb (p i) else compProb (compProb (p i)))) =
        ∏ i : Fin n, (p i / compProb (p i)) ^ boolSign (x i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte, compProb_compProb, boolSign, Real.rpow_neg_one,
        inv_div]
    · simp only [↓reduceIte, boolSign, Real.rpow_one]
  rw [hquot, Real.log_prod]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_rpow (div_pos (hp0 i) (compProb_pos_iff.mpr (hp1 i)))]
  · intro i _
    exact (Real.rpow_pos_of_pos (div_pos (hp0 i) (compProb_pos_iff.mpr (hp1 i))) _).ne'

/-- Theorem `thm:lb-symm`: for symmetric conditionally independent experts ($\psi = \eta = p$),
the Bayes-optimal decision rule $f^{\mathrm{OPT}}$ satisfies
$\mathbb{P}(f^{\mathrm{OPT}}(X) \neq Y) \ge \min\{\theta, \bar{\theta}\} \cdot 2^n
\sqrt{\prod_{i=1}^n p_i \bar{p}_i} \exp\left(-\frac{1}{2}
\sqrt{\sum_{i=1}^n \left(\log \frac{p_i}{\bar{p}_i}\right)^2}\right)$. -/
theorem errorProb_bayesOptimalRule_symm_ge {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {p : Fin n → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    min θ (compProb θ) * (2 : ℝ) ^ n *
        Real.sqrt (∏ i : Fin n, p i * compProb (p i)) *
        Real.exp (-(1 / 2 : ℝ) *
          Real.sqrt (∑ i : Fin n, (Real.log (p i / compProb (p i))) ^ 2)) ≤
      errorProb θ hθ0.le hθ1.le p p
        (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)
        (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)
        (bayesOptimalRule θ p p) := by
  rw [errorProb_bayesOptimalRule hθ0 hθ1 hp0 hp1 hp0 hp1]
  let P := prodBernoulliPMF p (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)
  let Q := prodBernoulliPMF (fun i ↦ compProb (p i))
    (fun i ↦ (compProb_pos_iff.mpr (hp1 i)).le)
    (fun i ↦ (compProb_lt_one_iff.mpr (hp0 i)).le)
  have hθ_min_nonneg : 0 ≤ min θ (compProb θ) :=
    le_min hθ0.le (compProb_nonneg_iff.mpr hθ1.le)
  have hmul_min : min θ (compProb θ) * l1MinOverlap P.toProbDist Q.toProbDist ≤
      l1MinOverlap (fun x ↦ θ * P.toProbDist x) (fun x ↦ compProb θ * Q.toProbDist x) :=
    mul_l1MinOverlap_le hθ0.le (compProb_nonneg_iff.mpr hθ1.le)
      (fun x ↦ P.isProbDist_toProbDist.nonneg x)
      (fun x ↦ Q.isProbDist_toProbDist.nonneg x)
  -- Express P(x) * Q(x) = ∏ i, p i * compProb (p i), independent of x.
  have hPQ_prod : ∀ x : Fin n → Bool,
      P.toProbDist x * Q.toProbDist x = ∏ i : Fin n, p i * compProb (p i) := by
    intro x
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte, compProb_compProb, mul_comm]
    · simp only [↓reduceIte]
  let W : (Fin n → Bool) → ℝ := fun x ↦ Real.log (P.toProbDist x / Q.toProbDist x)
  have hW_eq : ∀ x : Fin n → Bool,
      W x = ∑ i : Fin n, boolSign (x i) * Real.log (p i / compProb (p i)) :=
    log_prodBernoulli_div_compProb hp0 hp1
  -- Rewrite ‖P ∧ Q‖₁ using eq:uvmin and uniform expectation over {0, 1}^n.
  have hcard : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    simp
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hoverlap_eq :
      l1MinOverlap P.toProbDist Q.toProbDist =
        (2 : ℝ) ^ n * Real.sqrt (∏ i : Fin n, p i * compProb (p i)) *
          ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, Real.exp (-(1 / 2 : ℝ) * |W x|)) := by
    rw [l1MinOverlap_apply]
    have hpt : ∀ x : Fin n → Bool,
        min (P.toProbDist x) (Q.toProbDist x) =
          Real.sqrt (∏ i : Fin n, p i * compProb (p i)) *
            Real.exp (-(1 / 2 : ℝ) * |W x|) := by
      intro x
      rw [min_eq_sqrt_mul_exp_half_abs_log
        (prodBernoulliPMF_toProbDist_pos hp0 hp1 x)
        (prodBernoulliPMF_toProbDist_pos
          (fun i ↦ compProb_pos_iff.mpr (hp1 i))
          (fun i ↦ compProb_lt_one_iff.mpr (hp0 i)) x),
        hPQ_prod x]
    simp_rw [hpt, ← Finset.mul_sum]
    field_simp [h2n_pos.ne']
  -- Jensen's inequality for exp under the uniform distribution on {0, 1}^n.
  have hjensen :
      Real.exp (-(1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, |W x|)) ≤
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, Real.exp (-(1 / 2 : ℝ) * |W x|) := by
    have hsum_w : ∑ _x ∈ (Finset.univ : Finset (Fin n → Bool)), (1 / (2 : ℝ) ^ n) = 1 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [h2n_pos.ne']
    have hconv := convexOn_exp.map_sum_le
      (t := (Finset.univ : Finset (Fin n → Bool)))
      (w := fun _ ↦ (1 / (2 : ℝ) ^ n))
      (p := fun x ↦ -(1 / 2 : ℝ) * |W x|)
      (fun _ _ ↦ by positivity)
      hsum_w
      (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    convert hconv using 2
    ring
  -- Cauchy–Schwarz: E|W| ≤ √(E[W²]).
  have hcs :
      (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, |W x| ≤
        Real.sqrt ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, (W x) ^ 2) := by
    have hsq_le :
        ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, |W x|) ^ 2 ≤
          (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, (W x) ^ 2 := by
      have hfin := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin n → Bool)) (fun _ ↦ (1 : ℝ)) (fun x ↦ |W x|)
      simp only [one_mul, one_pow, Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat, sq_abs] at hfin
      calc
        ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, |W x|) ^ 2
          = (1 / (2 : ℝ) ^ n) ^ 2 * (∑ x : Fin n → Bool, |W x|) ^ 2 := by ring
        _ ≤ (1 / (2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ n * ∑ x : Fin n → Bool, (W x) ^ 2) :=
            mul_le_mul_of_nonneg_left hfin (by positivity)
        _ = (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, (W x) ^ 2 := by
            field_simp [h2n_pos.ne']
    exact (Real.le_sqrt_of_sq_le hsq_le)
  -- Orthogonality of centered coordinate log-ratios: E[W²] = ∑ i, w_i².
  let w : Fin n → ℝ := fun i ↦ Real.log (p i / compProb (p i))
  have horth :
      (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, (W x) ^ 2 = ∑ i : Fin n, (w i) ^ 2 := by
    have hsum_sq :
        ∑ x : Fin n → Bool, (W x) ^ 2 = (2 : ℝ) ^ n * ∑ i : Fin n, (w i) ^ 2 := by
      calc
        ∑ x : Fin n → Bool, (W x) ^ 2
          = ∑ x : Fin n → Bool, (∑ i : Fin n, boolSign (x i) * w i) ^ 2 := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [hW_eq x]
        _ = ∑ x : Fin n → Bool,
              ∑ i : Fin n, ∑ j : Fin n, (boolSign (x i) * w i) * (boolSign (x j) * w j) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [sq, Finset.sum_mul_sum]
        _ = ∑ i : Fin n, ∑ j : Fin n,
              (w i * w j) * ∑ x : Fin n → Bool, boolSign (x i) * boolSign (x j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              ring
        _ = ∑ i : Fin n, ∑ j : Fin n,
              (w i * w j) * (if i = j then (2 : ℝ) ^ n else 0) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [sum_boolSign_mul_boolSign]
        _ = ∑ i : Fin n, (w i * w i) * (2 : ℝ) ^ n := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji
                simp [Ne.symm hji]
              · intro hi
                exact False.elim (hi (Finset.mem_univ i))
        _ = (2 : ℝ) ^ n * ∑ i : Fin n, (w i) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_sq]
    field_simp [h2n_pos.ne']
  have hexp_le :
      Real.exp (-(1 / 2 : ℝ) * Real.sqrt (∑ i : Fin n, (w i) ^ 2)) ≤
        (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, Real.exp (-(1 / 2 : ℝ) * |W x|) := by
    rw [← horth]
    have hmon :
        Real.exp (-(1 / 2 : ℝ) *
            Real.sqrt ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, (W x) ^ 2)) ≤
          Real.exp (-(1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, |W x|)) := by
      apply Real.exp_le_exp.mpr
      linarith
    exact hmon.trans hjensen
  have hsqrt_nonneg : 0 ≤ Real.sqrt (∏ i : Fin n, p i * compProb (p i)) := Real.sqrt_nonneg _
  have hpref_nonneg :
      0 ≤ min θ (compProb θ) * ((2 : ℝ) ^ n * Real.sqrt (∏ i : Fin n, p i * compProb (p i))) :=
    mul_nonneg hθ_min_nonneg (mul_nonneg h2n_pos.le hsqrt_nonneg)
  calc
    min θ (compProb θ) * (2 : ℝ) ^ n *
        Real.sqrt (∏ i : Fin n, p i * compProb (p i)) *
        Real.exp (-(1 / 2 : ℝ) * Real.sqrt (∑ i : Fin n, (w i) ^ 2))
      = (min θ (compProb θ) * ((2 : ℝ) ^ n * Real.sqrt (∏ i : Fin n, p i * compProb (p i)))) *
          Real.exp (-(1 / 2 : ℝ) * Real.sqrt (∑ i : Fin n, (w i) ^ 2)) := by
        ring
    _ ≤ (min θ (compProb θ) * ((2 : ℝ) ^ n * Real.sqrt (∏ i : Fin n, p i * compProb (p i)))) *
          ((1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, Real.exp (-(1 / 2 : ℝ) * |W x|)) :=
        mul_le_mul_of_nonneg_left hexp_le hpref_nonneg
    _ = min θ (compProb θ) * l1MinOverlap P.toProbDist Q.toProbDist := by
        rw [hoverlap_eq]
        ring
    _ ≤ l1MinOverlap (fun x ↦ θ * P.toProbDist x) (fun x ↦ compProb θ * Q.toProbDist x) :=
        hmul_min

/-- Comparison remark (`thm:lb-symm` vs `thm:lb`): the Euclidean norm $\|w\|_2$ of the log-odds
vector is bounded above by the $\ell_1$ norm $\|w\|_1$, so Theorem `thm:lb-symm` strictly sharpens
Theorem `thm:lb` whenever at least two experts are non-trivial. -/
theorem l2_norm_logOdds_le_l1_norm {n : ℕ} (w : Fin n → ℝ) :
    Real.sqrt (∑ i : Fin n, (w i) ^ 2) ≤ ∑ i : Fin n, |w i| := by
  have hnonneg : 0 ≤ ∑ i : Fin n, |w i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i)
  refine (Real.sqrt_le_iff.mpr ⟨hnonneg, ?_⟩)
  have hsq : ∑ i : Fin n, (w i) ^ 2 = ∑ i : Fin n, |w i| ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (sq_abs (w i)).symm
  rw [hsq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (w i)

/-- Exactness remark (Section 3): when all experts are completely uninformative ($p_i = 1/2$ for
all $i$), the Bayes-optimal error probability equals $\min\{\theta, \bar{\theta}\}$. -/
theorem errorProb_bayesOptimalRule_half_eq {n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {p : Fin n → ℝ} (hp : ∀ i, p i = 1 / 2) :
    errorProb θ hθ0.le hθ1.le p p
        (fun i ↦ by rw [hp i]; norm_num) (fun i ↦ by rw [hp i]; norm_num)
        (fun i ↦ by rw [hp i]; norm_num) (fun i ↦ by rw [hp i]; norm_num)
        (bayesOptimalRule θ p p) =
      min θ (compProb θ) := by
  have hp0 : ∀ i, 0 < p i := fun i ↦ by rw [hp i]; norm_num
  have hp1 : ∀ i, p i < 1 := fun i ↦ by rw [hp i]; norm_num
  rw [errorProb_bayesOptimalRule hθ0 hθ1 hp0 hp1 hp0 hp1, l1MinOverlap_apply]
  have hpt : ∀ x : Fin n → Bool,
      min (θ * (prodBernoulliPMF p (fun i ↦ (hp0 i).le) (fun i ↦ (hp1 i).le)).toProbDist x)
        (compProb θ *
          (prodBernoulliPMF (fun i ↦ compProb (p i))
            (fun i ↦ (compProb_pos_iff.mpr (hp1 i)).le)
            (fun i ↦ (compProb_lt_one_iff.mpr (hp0 i)).le)).toProbDist x) =
      min θ (compProb θ) * ((1 / 2 : ℝ)) ^ n := by
    intro x
    rw [prodBernoulliPMF_toProbDist_apply, prodBernoulliPMF_toProbDist_apply]
    have hprod : (∏ i : Fin n, if x i then p i else compProb (p i)) = ((1 / 2 : ℝ)) ^ n := by
      have hterm : ∀ i : Fin n, (if x i then p i else compProb (p i)) = 1 / 2 := by
        intro i
        cases x i <;> simp [hp i]; norm_num
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcprod :
        (∏ i : Fin n, if x i then compProb (p i) else compProb (compProb (p i))) =
          ((1 / 2 : ℝ)) ^ n := by
      have hterm : ∀ i : Fin n,
          (if x i then compProb (p i) else compProb (compProb (p i))) = 1 / 2 := by
        intro i
        cases x i <;> simp [hp i]; norm_num
      simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod, hcprod, ← min_mul_of_nonneg _ _ (by positivity)]
  simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : ((1 / 2 : ℝ)) ^ n * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (2 : ℝ) ^ n * (min θ (compProb θ) * ((1 / 2 : ℝ)) ^ n)
      = min θ (compProb θ) * (((1 / 2 : ℝ)) ^ n * (2 : ℝ) ^ n) := by ring
    _ = min θ (compProb θ) := by rw [hpow, mul_one]

/-- Exactness remark (Section 3): when $p_i = 1/2$ for all $i$, the lower bound in Theorem
`thm:lb-symm` evaluates to $\min\{\theta, \bar{\theta}\}$, matching the exact optimal error
probability. -/
theorem symm_lowerBound_half_eq {n : ℕ} (θ : ℝ) {p : Fin n → ℝ} (hp : ∀ i, p i = 1 / 2) :
    min θ (compProb θ) * (2 : ℝ) ^ n *
        Real.sqrt (∏ i : Fin n, p i * compProb (p i)) *
        Real.exp (-(1 / 2 : ℝ) *
          Real.sqrt (∑ i : Fin n, (Real.log (p i / compProb (p i))) ^ 2)) =
      min θ (compProb θ) := by
  have hprod : (∏ i : Fin n, p i * compProb (p i)) = (((1 / 2 : ℝ)) ^ n) ^ 2 := by
    have hterm : ∀ i : Fin n, p i * compProb (p i) = (1 / 2 : ℝ) ^ 2 := by
      intro i
      rw [hp i, compProb_half]
      ring
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm n 2]
  have hlog : (∑ i : Fin n, (Real.log (p i / compProb (p i))) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hp i, compProb_half, div_self (by norm_num), Real.log_one, sq, mul_zero]
  have hpow : ((1 / 2 : ℝ)) ^ n * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [hprod, Real.sqrt_sq (by positivity), hlog, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one]
  calc
    min θ (compProb θ) * (2 : ℝ) ^ n * ((1 / 2 : ℝ)) ^ n
      = min θ (compProb θ) * (((1 / 2 : ℝ)) ^ n * (2 : ℝ) ^ n) := by ring
    _ = min θ (compProb θ) := by rw [hpow, mul_one]

end Papers.arxiv_2407_16642
