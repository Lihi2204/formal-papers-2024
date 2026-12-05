module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00214.CommonAuxGraph
public import Papers.arxiv_2410_00214.FactorialAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common-Subgraph Correlation Bounds and Normalized Second-Moment Terms

Correlation estimates for pairs of partial injections and upper bounds on the normalized
second-moment summands `\mathsf{T}_{d,r}` in Section 4 of Diamantidis–Konstantopoulos–Yuan
(`arXiv:2410.00214v2`), proved under standard Lean axioms:

1. Elementwise coincidence upper bounds `taujk_le_of_le` and `taujk_le_of_ge` in terms of
   `omegaParam` and `tau`.
2. Normalized joint partial-isomorphism correlation bounds `prob_both_isPartialIso_div_le_thrice`
   (retaining the exact edge-agreement deficit `\binom{r}{2} - |\mathcal{Z}(f, g)|`) and
   `prob_both_isPartialIso_div_le_shupeq` (in terms of `l = |Z(f, g)|`).
3. Normalized second-moment summands `termT` (`\mathsf{T}_{d,r}`), swap symmetry `termT_symm`,
   full second-moment ratio identity `second_moment_ratio_eq_sum_termT`, and the five-way domain
   partition `sum_termT_five_way_split`.
4. Auxiliary factor `psiParam` (`\psi(m) \to 1` via `tendsto_psiParam_one`) and the two-regime
   upper bounds `termT_le_termupeq1` (`0 \le r \le d \le m`) and `termT_le_termupeq2`
   (`c m \le r \le d \le m`).

## Main declarations

- `omegaParam_symm`, `betaParam_symm`, `taujk_le_of_le`, `taujk_le_of_ge`.
- `inv_tau_pow_mul_taujk_div_pow_eq`, `prob_both_isPartialIso_div_le_thrice`,
  `prob_both_isPartialIso_div_le_shupeq`.
- `termT`, `termT_def`, `termT_nonneg`, `termT_symm`, `second_moment_ratio_eq_sum_termT`,
  `sum_termT_five_way_split`.
- `psiParam`, `psiParam_def`, `one_le_psiParam`, `tendsto_psiParam_one`,
  `termT_le_termupeq1`, `termT_le_termupeq2`.

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{shuplem}`, `\label{shupeq}` (L2341–2498):
  `taujk_le_of_le`, `taujk_le_of_ge`, `inv_tau_pow_mul_taujk_div_pow_eq`,
  `prob_both_isPartialIso_div_le_thrice`, `prob_both_isPartialIso_div_le_shupeq`.
- `isomphasetr_arxivV2.tex` `\label{recallratio}`, `\label{saksa}` (L2508–2530):
  `termT`, `termT_symm`, `second_moment_ratio_eq_sum_termT`, `sum_termT_five_way_split`.
- `isomphasetr_arxivV2.tex` `\label{termuplem}`, `\label{termupeq2}`
  (L2533–2633): `psiParam`, `tendsto_psiParam_one`, `termT_le_termupeq1`, `termT_le_termupeq2`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00214

open Filter MeasureTheory
open scoped Finset Nat Topology

/-! ### 1. Elementwise `taujk` upper bounds -/

section TaujkBounds

/-- Unfolding identity for `omegaParam`. -/
theorem omegaParam_def (p q : ℝ) :
    omegaParam p q = max (p * q) ((1 - p) * (1 - q)) / tau p q := rfl

/-- Unfolding identity for `betaParam`. -/
theorem betaParam_def (p q : ℝ) :
    betaParam p q =
      Real.sqrt (max (omegaParam p q) (taujk p q 1 2 * taujk p q 2 1 / tau p q ^ 3)) := rfl

/-- Unfolding identity for `gammaParam`. -/
theorem gammaParam_def (p q : ℝ) :
    gammaParam p q = lam p q * Real.log (tau p q / taujk p q 1 2) := rfl

/-- Symmetry `\omega(p, q) = \omega(q, p)`. -/
theorem omegaParam_symm (p q : ℝ) : omegaParam p q = omegaParam q p := by
  rw [omegaParam_def, omegaParam_def, tau_symm p q]
  congr 1
  rw [mul_comm p q, mul_comm (1 - p) (1 - q)]

/-- Symmetry `\beta(p, q) = \beta(q, p)`. -/
theorem betaParam_symm (p q : ℝ) : betaParam p q = betaParam q p := by
  rw [betaParam_def, betaParam_def, omegaParam_symm p q, taujk_symm p q 1 2, taujk_symm p q 2 1,
    tau_symm p q, mul_comm (taujk q p 2 1) (taujk q p 1 2)]

/-- For `p, q ∈ (0, 1)` and `1 ≤ j ≤ k`, `\tau_{j,k} ≤ (\omega \tau)^{j-1} \tau_{1, k-j+1}`. -/
theorem taujk_le_of_le {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    taujk p q j k ≤ (omegaParam p q * tau p q) ^ (j - 1) * taujk p q 1 (k - j + 1) := by
  have htau : (tau p q) ≠ 0 := (tau_pos hp hq).ne'
  have hom_tau : omegaParam p q * tau p q = max (p * q) ((1 - p) * (1 - q)) := by
    rw [omegaParam_def, div_mul_cancel₀ _ htau]
  rw [hom_tau, taujk_def, taujk_def]
  have hj_eq : j = (j - 1) + 1 := (Nat.sub_add_cancel hj).symm
  have hk_eq : k = (j - 1) + (k - j + 1) := by omega
  have hp1 : p ^ j * q ^ k = (p * q) ^ (j - 1) * (p ^ 1 * q ^ (k - j + 1)) := by
    conv_lhs => rw [hj_eq, hk_eq, pow_add, pow_add]
    conv_rhs => rw [mul_pow]
    ring
  have hp2 : (1 - p) ^ j * (1 - q) ^ k =
      ((1 - p) * (1 - q)) ^ (j - 1) * ((1 - p) ^ 1 * (1 - q) ^ (k - j + 1)) := by
    conv_lhs => rw [hj_eq, hk_eq, pow_add, pow_add]
    conv_rhs => rw [mul_pow]
    ring
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.2.le
  have hle1 : (p * q) ^ (j - 1) ≤ (max (p * q) ((1 - p) * (1 - q))) ^ (j - 1) :=
    pow_le_pow_left₀ (mul_nonneg hp.1.le hq.1.le) (le_max_left _ _) _
  have hle2 : ((1 - p) * (1 - q)) ^ (j - 1) ≤ (max (p * q) ((1 - p) * (1 - q))) ^ (j - 1) :=
    pow_le_pow_left₀ (mul_nonneg h1p h1q) (le_max_right _ _) _
  rw [hp1, hp2]
  refine (add_le_add
    (mul_le_mul_of_nonneg_right hle1 (mul_nonneg (pow_nonneg hp.1.le _) (pow_nonneg hq.1.le _)))
    (mul_le_mul_of_nonneg_right hle2 (mul_nonneg (pow_nonneg h1p _) (pow_nonneg h1q _)))).trans_eq
    ?_
  ring

/-- For `p, q ∈ (0, 1)` and `1 ≤ k ≤ j`, `\tau_{j,k} ≤ (\omega \tau)^{k-1} \tau_{j-k+1, 1}`. -/
theorem taujk_le_of_ge {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {j k : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) :
    taujk p q j k ≤ (omegaParam p q * tau p q) ^ (k - 1) * taujk p q (j - k + 1) 1 := by
  rw [taujk_symm p q j k, omegaParam_symm p q, tau_symm p q, taujk_symm p q (j - k + 1) 1]
  exact taujk_le_of_le hq hp hk hkj

end TaujkBounds

/-! ### 2. Normalized correlation bounds for partial injection pairs -/

section CorrelationBounds

private lemma cast_choose_two_corr (k : ℕ) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rcases k with _ | m
  · simp
  · have hdesc : (m + 1).descFactorial 2 = 2 ! * (m + 1).choose 2 :=
      Nat.descFactorial_eq_factorial_mul_choose (m + 1) 2
    have htwo : (m + 1).descFactorial 2 = (m + 1) * m := by
      simp [Nat.descFactorial_succ, mul_comm]
    have hnat : 2 * (m + 1).choose 2 = (m + 1) * m := by
      simpa [Nat.factorial] using hdesc.symm.trans htwo
    have hreal : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast hnat
    have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hsub]
    linarith

/-- Exponential identity rewriting `(1 / \tau)^{\binom{d}{2}} (\tau_{1,2} / \tau)^{\binom{d}{2} -
\binom{r}{2}}` as `(1 / \tau)^{(1 - \gamma) \binom{d}{2} + \gamma \binom{r}{2}}` for `r ≤ d`. -/
theorem inv_tau_pow_mul_taujk_div_pow_eq {p q : ℝ} (hpq : (p, q) ∈ admissibleRegion)
    {d r : ℕ} (hrd : r ≤ d) :
    (1 / tau p q) ^ d.choose 2 * (taujk p q 1 2 / tau p q) ^ (d.choose 2 - r.choose 2) =
      (1 / tau p q) ^
        ((1 - gammaParam p q) * (d.choose 2 : ℝ) + gammaParam p q * (r.choose 2 : ℝ)) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have htau_pos : 0 < tau p q := tau_pos hp hq
  have htau_lt : tau p q < 1 := tau_lt_one hp hq
  have h12_pos : 0 < taujk p q 1 2 := taujk_pos hp hq 1 2
  have hinv_pos : 0 < 1 / tau p q := one_div_pos.mpr htau_pos
  have hdiv_pos : 0 < taujk p q 1 2 / tau p q := div_pos h12_pos htau_pos
  have hlog_pos : 0 < Real.log (1 / tau p q) := Real.log_pos (one_lt_one_div htau_pos htau_lt)
  have hgam_mul : gammaParam p q * Real.log (1 / tau p q) =
      Real.log (tau p q / taujk p q 1 2) := by
    rw [gammaParam_def, lam_def]
    field_simp [hlog_pos.ne']
  have hlog_div : Real.log (taujk p q 1 2 / tau p q) =
      -gammaParam p q * Real.log (1 / tau p q) := by
    have hinv_eq : taujk p q 1 2 / tau p q = (tau p q / taujk p q 1 2)⁻¹ :=
      (inv_div _ _).symm
    rw [hinv_eq, Real.log_inv, ← hgam_mul]
    ring
  have hchoose_le : r.choose 2 ≤ d.choose 2 := Nat.choose_le_choose 2 hrd
  rw [← Real.rpow_natCast (1 / tau p q) (d.choose 2),
    ← Real.rpow_natCast (taujk p q 1 2 / tau p q) (d.choose 2 - r.choose 2),
    Nat.cast_sub hchoose_le, Real.rpow_def_of_pos hinv_pos, Real.rpow_def_of_pos hdiv_pos,
    Real.rpow_def_of_pos hinv_pos, ← Real.exp_add, hlog_div]
  congr 1
  ring

private lemma commonCompClass_rightExtra_top_eq_empty {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    commonCompClass f g (2 * m.choose 2) (2 * m.choose 2 + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  have hle := (leftCount_and_rightCount_le_two_mul_choose f g C).2
  have hk := (mem_commonCompClass_iff.mp hC).2
  omega

private lemma commonCompClass_leftExtra_top_eq_empty {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) :
    commonCompClass f g (2 * m.choose 2 + 1) (2 * m.choose 2) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro C hC
  have hle := (leftCount_and_rightCount_le_two_mul_choose f g C).1
  have hj := (mem_commonCompClass_iff.mp hC).1
  omega

private lemma prob_both_isPartialIso_eq_prod_tridiag {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {m : ℕ} (f g : PartialInj U V m) (p q : unitInterval) :
    (pairGraphMeasure U V p q).real
        {z : SimpleGraph U × SimpleGraph V | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2} =
      ∏ j ∈ Finset.Icc 1 (2 * m.choose 2),
        (taujk (p : ℝ) (q : ℝ) j j ^ (commonCompClass f g j j).card *
          taujk (p : ℝ) (q : ℝ) j (j + 1) ^ (commonCompClass f g j (j + 1)).card *
          taujk (p : ℝ) (q : ℝ) (j + 1) j ^ (commonCompClass f g (j + 1) j).card) := by
  rw [prob_both_isPartialIso_eq_prod_classes]
  set M := 2 * m.choose 2
  let F : ℕ → ℕ → ℝ := fun j k ↦ taujk (p : ℝ) (q : ℝ) j k ^ (commonCompClass f g j k).card
  have hsplit : ∀ j k : ℕ,
      F j k =
        (if k = j then F j j else 1) *
          (if k = j + 1 then F j (j + 1) else 1) *
          (if j = k + 1 then F (k + 1) k else 1) := by
    intro j k
    by_cases h1 : k = j
    · subst h1
      simp only [↓reduceIte]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      ring
    · by_cases h2 : k = j + 1
      · subst h2
        simp only [↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
        ring
      · by_cases h3 : j = k + 1
        · subst h3
          simp only [↓reduceIte]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
            ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            ite_eq_right_iff.mpr fun h ↦ absurd h h3]
          dsimp only [F]
          rw [commonCompClass_eq_empty_unless f g (by omega)]
          norm_num
  change (∏ jk ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, F jk.1 jk.2) =
    ∏ j ∈ Finset.Icc 1 M, (F j j * F j (j + 1) * F (j + 1) j)
  rw [Finset.prod_product]
  have hrew : (∏ j ∈ Finset.Icc 1 M, ∏ k ∈ Finset.Icc 1 M, F j k) =
      ∏ j ∈ Finset.Icc 1 M, ∏ k ∈ Finset.Icc 1 M,
        ((if k = j then F j j else 1) *
          (if k = j + 1 then F j (j + 1) else 1) *
          (if j = k + 1 then F (k + 1) k else 1)) :=
    Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ hsplit j k
  rw [hrew]
  simp only [Finset.prod_mul_distrib]
  have hdiag : (∏ j ∈ Finset.Icc 1 M, ∏ k ∈ Finset.Icc 1 M, if k = j then F j j else 1) =
      ∏ j ∈ Finset.Icc 1 M, F j j := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [Finset.prod_ite_eq', hj]
  have hsup : (∏ j ∈ Finset.Icc 1 M, ∏ k ∈ Finset.Icc 1 M,
      if k = j + 1 then F j (j + 1) else 1) = ∏ j ∈ Finset.Icc 1 M, F j (j + 1) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.prod_ite_eq']
    split_ifs with hj1
    · rfl
    · have hjM : j = M := by
        rw [Finset.mem_Icc] at hj hj1
        omega
      subst hjM
      dsimp only [F]
      rw [commonCompClass_rightExtra_top_eq_empty f g]
      norm_num
  have hsub : (∏ j ∈ Finset.Icc 1 M, ∏ k ∈ Finset.Icc 1 M,
      if j = k + 1 then F (k + 1) k else 1) = ∏ k ∈ Finset.Icc 1 M, F (k + 1) k := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.prod_ite_eq']
    split_ifs with hk1
    · rfl
    · have hkM : k = M := by
        rw [Finset.mem_Icc] at hk hk1
        omega
      subst hkM
      dsimp only [F]
      rw [commonCompClass_leftExtra_top_eq_empty f g]
      norm_num
  rw [hdiag, hsup, hsub, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

private lemma prod_le_prod_of_nonneg {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ x ∈ s, f x :=
      Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hs_le : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x :=
      ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul ha_le hs_le hs_nn (ha_nn.trans ha_le)

private lemma prob_both_isPartialIso_le_once {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {p q : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ}
    (f g : PartialInj U V m) :
    (pairGraphMeasure U V p q).real
        {z : SimpleGraph U × SimpleGraph V | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2} ≤
      omegaParam (p : ℝ) (q : ℝ) ^
          (∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
            ((j - 1) * (commonCompClass f g j j).card +
              (j - 1) * (commonCompClass f g j (j + 1)).card +
              (j - 1) * (commonCompClass f g (j + 1) j).card)) *
        tau (p : ℝ) (q : ℝ) ^
          (∑ j ∈ Finset.Icc 1 (2 * m.choose 2),
            (j * (commonCompClass f g j j).card +
              (j - 1) * (commonCompClass f g j (j + 1)).card +
              (j - 1) * (commonCompClass f g (j + 1) j).card)) *
        taujk (p : ℝ) (q : ℝ) 1 2 ^
          (∑ j ∈ Finset.Icc 1 (2 * m.choose 2), (commonCompClass f g j (j + 1)).card) *
        taujk (p : ℝ) (q : ℝ) 2 1 ^
          (∑ j ∈ Finset.Icc 1 (2 * m.choose 2), (commonCompClass f g (j + 1) j).card) := by
  rw [prob_both_isPartialIso_eq_prod_tridiag]
  set M := 2 * m.choose 2
  set P : ℝ := (p : ℝ)
  set Q : ℝ := (q : ℝ)
  have hom_nn : 0 ≤ omegaParam P Q := (omegaParam_pos_lt_one hp hq).1.le
  have htau_nn : 0 ≤ tau P Q := (tau_pos hp hq).le
  have h12_nn : 0 ≤ taujk P Q 1 2 := (taujk_pos hp hq 1 2).le
  have h21_nn : 0 ≤ taujk P Q 2 1 := (taujk_pos hp hq 2 1).le
  have hterm : ∀ j ∈ Finset.Icc 1 M,
      taujk P Q j j ^ (commonCompClass f g j j).card *
          taujk P Q j (j + 1) ^ (commonCompClass f g j (j + 1)).card *
          taujk P Q (j + 1) j ^ (commonCompClass f g (j + 1) j).card ≤
        omegaParam P Q ^
            ((j - 1) * (commonCompClass f g j j).card +
              (j - 1) * (commonCompClass f g j (j + 1)).card +
              (j - 1) * (commonCompClass f g (j + 1) j).card) *
          tau P Q ^
            (j * (commonCompClass f g j j).card +
              (j - 1) * (commonCompClass f g j (j + 1)).card +
              (j - 1) * (commonCompClass f g (j + 1) j).card) *
          taujk P Q 1 2 ^ (commonCompClass f g j (j + 1)).card *
          taujk P Q 2 1 ^ (commonCompClass f g (j + 1) j).card := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hb0 : taujk P Q j j ≤ omegaParam P Q ^ (j - 1) * tau P Q ^ j := by
      have h := taujk_le_of_le hp hq hj1 le_rfl
      rw [Nat.sub_self, zero_add, show taujk P Q 1 1 = tau P Q from rfl, mul_pow] at h
      have hpow : tau P Q ^ (j - 1) * tau P Q = tau P Q ^ j := by
        conv_rhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
      calc
        taujk P Q j j ≤ omegaParam P Q ^ (j - 1) * tau P Q ^ (j - 1) * tau P Q := h
        _ = omegaParam P Q ^ (j - 1) * (tau P Q ^ (j - 1) * tau P Q) := mul_assoc _ _ _
        _ = omegaParam P Q ^ (j - 1) * tau P Q ^ j := by rw [hpow]
    have hb1 : taujk P Q j (j + 1) ≤
        omegaParam P Q ^ (j - 1) * tau P Q ^ (j - 1) * taujk P Q 1 2 := by
      have h := taujk_le_of_le hp hq hj1 (Nat.le_succ j)
      simpa [Nat.add_sub_cancel_left, mul_pow, mul_assoc] using h
    have hb2 : taujk P Q (j + 1) j ≤
        omegaParam P Q ^ (j - 1) * tau P Q ^ (j - 1) * taujk P Q 2 1 := by
      have h := taujk_le_of_ge hp hq hj1 (Nat.le_succ j)
      simpa [Nat.add_sub_cancel_left, mul_pow, mul_assoc] using h
    have hnn0 : 0 ≤ taujk P Q j j := (taujk_pos hp hq j j).le
    have hnn1 : 0 ≤ taujk P Q j (j + 1) := (taujk_pos hp hq j (j + 1)).le
    have hnn2 : 0 ≤ taujk P Q (j + 1) j := (taujk_pos hp hq (j + 1) j).le
    calc
      taujk P Q j j ^ (commonCompClass f g j j).card *
          taujk P Q j (j + 1) ^ (commonCompClass f g j (j + 1)).card *
          taujk P Q (j + 1) j ^ (commonCompClass f g (j + 1) j).card
        ≤ (omegaParam P Q ^ (j - 1) * tau P Q ^ j) ^ (commonCompClass f g j j).card *
            (omegaParam P Q ^ (j - 1) * tau P Q ^ (j - 1) * taujk P Q 1 2) ^
              (commonCompClass f g j (j + 1)).card *
            (omegaParam P Q ^ (j - 1) * tau P Q ^ (j - 1) * taujk P Q 2 1) ^
              (commonCompClass f g (j + 1) j).card := by
          gcongr
      _ = omegaParam P Q ^
            ((j - 1) * (commonCompClass f g j j).card +
              (j - 1) * (commonCompClass f g j (j + 1)).card +
              (j - 1) * (commonCompClass f g (j + 1) j).card) *
          tau P Q ^
            (j * (commonCompClass f g j j).card +
              (j - 1) * (commonCompClass f g j (j + 1)).card +
              (j - 1) * (commonCompClass f g (j + 1) j).card) *
          taujk P Q 1 2 ^ (commonCompClass f g j (j + 1)).card *
          taujk P Q 2 1 ^ (commonCompClass f g (j + 1) j).card := by
          simp only [mul_pow, ← pow_mul, pow_add]
          ring
  calc
    (∏ j ∈ Finset.Icc 1 M,
        (taujk P Q j j ^ (commonCompClass f g j j).card *
          taujk P Q j (j + 1) ^ (commonCompClass f g j (j + 1)).card *
          taujk P Q (j + 1) j ^ (commonCompClass f g (j + 1) j).card))
      ≤ ∏ j ∈ Finset.Icc 1 M,
          (omegaParam P Q ^
              ((j - 1) * (commonCompClass f g j j).card +
                (j - 1) * (commonCompClass f g j (j + 1)).card +
                (j - 1) * (commonCompClass f g (j + 1) j).card) *
            tau P Q ^
              (j * (commonCompClass f g j j).card +
                (j - 1) * (commonCompClass f g j (j + 1)).card +
                (j - 1) * (commonCompClass f g (j + 1) j).card) *
            taujk P Q 1 2 ^ (commonCompClass f g j (j + 1)).card *
            taujk P Q 2 1 ^ (commonCompClass f g (j + 1) j).card) := by
        refine prod_le_prod_of_nonneg _ (fun j _ ↦ ?_) hterm
        positivity [taujk_pos hp hq j j, taujk_pos hp hq j (j + 1), taujk_pos hp hq (j + 1) j]
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Normalized correlation bound retaining the edge-agreement deficit `\binom{r}{2} -
|\mathcal{Z}(f, g)|` for `(f, g) ∈ \mathscr{H}_{d,r}` with `r ≤ d` and `(p, q) ∈ \mathbb{Y}`. -/
theorem prob_both_isPartialIso_div_le_thrice {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {m d r : ℕ} (hrd : r ≤ d)
    {f g : PartialInj U V m} (hfg : (f, g) ∈ partialIsoPairSet U V m d r) :
    ((pairGraphMeasure U V p q).real
        {z | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2}) /
      (((pairGraphMeasure U V p q).real {z | isPartialIso f z.1 z.2}) *
        ((pairGraphMeasure U V p q).real {z | isPartialIso g z.1 z.2})) ≤
      (1 / tau (p : ℝ) (q : ℝ)) ^
          ((1 - gammaParam (p : ℝ) (q : ℝ)) * (d.choose 2 : ℝ) +
            gammaParam (p : ℝ) (q : ℝ) * (r.choose 2 : ℝ)) *
        (betaParam (p : ℝ) (q : ℝ)) ^ (r.choose 2 - (agreeEdgeSet f g).card) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  rcases mem_partialIsoPairSet.mp hfg with ⟨hd_eq, hr_eq⟩
  set P : ℝ := (p : ℝ)
  set Q : ℝ := (q : ℝ)
  set M := 2 * m.choose 2
  set A := ∑ j ∈ Finset.Icc 1 M,
    ((j - 1) * (commonCompClass f g j j).card +
      (j - 1) * (commonCompClass f g j (j + 1)).card +
      (j - 1) * (commonCompClass f g (j + 1) j).card)
  set B := ∑ j ∈ Finset.Icc 1 M,
    (j * (commonCompClass f g j j).card +
      (j - 1) * (commonCompClass f g j (j + 1)).card +
      (j - 1) * (commonCompClass f g (j + 1) j).card)
  set D12 := ∑ j ∈ Finset.Icc 1 M, (commonCompClass f g j (j + 1)).card
  set D21 := ∑ j ∈ Finset.Icc 1 M, (commonCompClass f g (j + 1) j).card
  have htau_pos : 0 < tau P Q := tau_pos hp hq
  have hom_pos : 0 < omegaParam P Q := (omegaParam_pos_lt_one hp hq).1
  have hbet := betaParam_pos_lt_one hpq
  have h12_pos : 0 < taujk P Q 1 2 := taujk_pos hp hq 1 2
  have h21_pos : 0 < taujk P Q 2 1 := taujk_pos hp hq 2 1
  have hB_id : B + D12 + 2 * D21 = M - d.choose 2 := by
    have hL := (card_commonLeftVerts_eq f g).2
    rw [hd_eq] at hL
    rw [← hL]
    have h2 : 2 * D21 = ∑ j ∈ Finset.Icc 1 M, 2 * (commonCompClass f g (j + 1) j).card :=
      Finset.mul_sum _ _ _
    rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rcases j with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]
      ring
  have hD_diff : D12 = (d.choose 2 - r.choose 2) + D21 := by
    have hz := sum_commonZigzag_diff_eq_int f g
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hd_eq, hr_eq] at hz
    have hrc : r.choose 2 ≤ d.choose 2 := Nat.choose_le_choose 2 hrd
    change (D12 : ℤ) - (D21 : ℤ) = (d.choose 2 : ℤ) - (r.choose 2 : ℤ) at hz
    omega
  have hAD_ge : r.choose 2 - (agreeEdgeSet f g).card ≤ 2 * (A + D21) := by
    have hpor4 := sub_le_two_mul_sum_commonLeftSubOne f g
    rw [hr_eq] at hpor4
    refine hpor4.trans_eq ?_
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rcases j with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]
      ring
  have hbeta_sq : betaParam P Q ^ 2 =
      max (omegaParam P Q) (taujk P Q 1 2 * taujk P Q 2 1 / tau P Q ^ 3) := by
    rw [betaParam_def, Real.sq_sqrt (le_trans hom_pos.le (le_max_left _ _))]
  have hom_le_beta : omegaParam P Q ≤ betaParam P Q ^ 2 := by
    rw [hbeta_sq]; exact le_max_left _ _
  have hprod_le_beta : taujk P Q 1 2 * taujk P Q 2 1 / tau P Q ^ 3 ≤ betaParam P Q ^ 2 := by
    rw [hbeta_sq]; exact le_max_right _ _
  have hrew : omegaParam P Q ^ A * tau P Q ^ B * taujk P Q 1 2 ^ D12 * taujk P Q 2 1 ^ D21 =
      (omegaParam P Q ^ A * (taujk P Q 1 2 * taujk P Q 2 1 / tau P Q ^ 3) ^ D21) *
        tau P Q ^ (M - d.choose 2) * (taujk P Q 1 2 / tau P Q) ^ (d.choose 2 - r.choose 2) := by
    have hB_pow : tau P Q ^ (M - d.choose 2) = tau P Q ^ B * tau P Q ^ D12 *
        (tau P Q ^ 2) ^ D21 := by
      rw [← hB_id, pow_add, pow_add, pow_mul]
    rw [hB_pow, hD_diff, pow_add (taujk P Q 1 2)]
    simp only [div_pow, ← pow_mul]
    field_simp [htau_pos.ne']
    ring
  have hbeta_step :
      omegaParam P Q ^ A * (taujk P Q 1 2 * taujk P Q 2 1 / tau P Q ^ 3) ^ D21 ≤
        betaParam P Q ^ (r.choose 2 - (agreeEdgeSet f g).card) := by
    calc
      omegaParam P Q ^ A * (taujk P Q 1 2 * taujk P Q 2 1 / tau P Q ^ 3) ^ D21
        ≤ (betaParam P Q ^ 2) ^ A * (betaParam P Q ^ 2) ^ D21 := by
          gcongr
      _ = betaParam P Q ^ (2 * (A + D21)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, mul_add]
      _ ≤ betaParam P Q ^ (r.choose 2 - (agreeEdgeSet f g).card) :=
          pow_le_pow_of_le_one hbet.1.le hbet.2.le hAD_ge
  have hnum_le :
      (pairGraphMeasure U V p q).real
          {z | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2} ≤
        betaParam P Q ^ (r.choose 2 - (agreeEdgeSet f g).card) *
          tau P Q ^ (M - d.choose 2) *
          (taujk P Q 1 2 / tau P Q) ^ (d.choose 2 - r.choose 2) := by
    calc
      (pairGraphMeasure U V p q).real
          {z | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2}
        ≤ omegaParam P Q ^ A * tau P Q ^ B * taujk P Q 1 2 ^ D12 * taujk P Q 2 1 ^ D21 :=
          prob_both_isPartialIso_le_once hp hq f g
      _ = (omegaParam P Q ^ A * (taujk P Q 1 2 * taujk P Q 2 1 / tau P Q ^ 3) ^ D21) *
            tau P Q ^ (M - d.choose 2) *
            (taujk P Q 1 2 / tau P Q) ^ (d.choose 2 - r.choose 2) := hrew
      _ ≤ _ := by gcongr
  have hd_le_m : d ≤ m := by
    rw [← hd_eq]
    exact (Finset.card_le_card Finset.inter_subset_left).trans_eq f.card_dom
  have hdc_le_M : d.choose 2 ≤ M :=
    (Nat.choose_le_choose 2 hd_le_m).trans (Nat.le_mul_of_pos_left _ two_pos)
  rw [prob_isPartialIso_eq f p q, prob_isPartialIso_eq g p q]
  have hden_eq : tau P Q ^ m.choose 2 * tau P Q ^ m.choose 2 = tau P Q ^ M := by
    rw [← pow_add, ← two_mul]
  rw [hden_eq, div_le_iff₀ (pow_pos htau_pos M), ← inv_tau_pow_mul_taujk_div_pow_eq hpq hrd]
  have htau_cancel : (1 / tau P Q) ^ d.choose 2 * tau P Q ^ M = tau P Q ^ (M - d.choose 2) := by
    have hsplit_M : M = (M - d.choose 2) + d.choose 2 := (Nat.sub_add_cancel hdc_le_M).symm
    conv_lhs => rw [hsplit_M, pow_add]
    simp only [div_pow, one_pow]
    field_simp [htau_pos.ne']
  calc
    (pairGraphMeasure U V p q).real
        {z | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2}
      ≤ betaParam P Q ^ (r.choose 2 - (agreeEdgeSet f g).card) *
          tau P Q ^ (M - d.choose 2) *
          (taujk P Q 1 2 / tau P Q) ^ (d.choose 2 - r.choose 2) := hnum_le
    _ = (1 / tau P Q) ^ d.choose 2 *
          (taujk P Q 1 2 / tau P Q) ^ (d.choose 2 - r.choose 2) *
          betaParam P Q ^ (r.choose 2 - (agreeEdgeSet f g).card) * tau P Q ^ M := by
        rw [← htau_cancel]
        ring

/-- Normalized correlation upper bound in terms of `l = |Z(f, g)|` for
`(f, g) ∈ \mathscr{H}_{d,r,l}` with `0 ≤ l ≤ r ≤ d` and `(p, q) ∈ \mathbb{Y}`. -/
theorem prob_both_isPartialIso_div_le_shupeq {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {m d r l : ℕ} (hrd : r ≤ d) (hlr : l ≤ r)
    {f g : PartialInj U V m} (hfg : (f, g) ∈ partialIsoPairAgreeSet U V m d r l) :
    ((pairGraphMeasure U V p q).real
        {z | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2}) /
      (((pairGraphMeasure U V p q).real {z | isPartialIso f z.1 z.2}) *
        ((pairGraphMeasure U V p q).real {z | isPartialIso g z.1 z.2})) ≤
      (1 / tau (p : ℝ) (q : ℝ)) ^
          ((1 - gammaParam (p : ℝ) (q : ℝ)) * (d.choose 2 : ℝ) +
            gammaParam (p : ℝ) (q : ℝ) * (r.choose 2 : ℝ)) *
        (betaParam (p : ℝ) (q : ℝ)) ^ (((r : ℝ) - (l : ℝ)) * ((r : ℝ) - 2) / 2) := by
  rcases mem_partialIsoPairAgreeSet.mp hfg with ⟨hfg_dr, hl_eq⟩
  rw [← agreeDomSet_def] at hl_eq
  rcases mem_partialIsoPairSet.mp hfg_dr with ⟨_, hr_eq⟩
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hbet := betaParam_pos_lt_one hpq
  have htau_pos : 0 < tau (p : ℝ) (q : ℝ) := tau_pos hp hq
  have hZ_le : (agreeEdgeSet f g).card ≤ r.choose 2 := by
    simpa [hr_eq] using card_agreeEdgeSet_le_ran_choose f g
  have hZ_real := (card_agreeEdgeSet_bounds_real f g).2
  rw [hl_eq, hr_eq] at hZ_real
  have hexp_ge : ((r : ℝ) - (l : ℝ)) * ((r : ℝ) - 2) / 2 ≤
      (((r.choose 2 - (agreeEdgeSet f g).card : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hZ_le]
    have hrc := cast_choose_two_corr r
    have hlc := cast_choose_two_corr l
    have hrl_nn : 0 ≤ (r : ℝ) - (l : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hlr)
    have hl_nn : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    nlinarith
  have hbeta_le :
      (betaParam (p : ℝ) (q : ℝ)) ^ (r.choose 2 - (agreeEdgeSet f g).card) ≤
        (betaParam (p : ℝ) (q : ℝ)) ^ (((r : ℝ) - (l : ℝ)) * ((r : ℝ) - 2) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hbet.1 hbet.2.le hexp_ge
  refine (prob_both_isPartialIso_div_le_thrice hpq hrd hfg_dr).trans ?_
  exact mul_le_mul_of_nonneg_left hbeta_le
    (Real.rpow_nonneg (one_div_nonneg.mpr htau_pos.le) _)

end CorrelationBounds

/-! ### 3. Normalized second-moment summands `\mathsf{T}_{d,r}`, symmetry, and five-way split -/

section SecondMomentTerms

/-- Normalized second-moment contribution `\mathsf{T}_{d,r}` from pairs `(f, g) ∈
\mathscr{H}_{d,r}`. -/
noncomputable def termT (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (p q : unitInterval) (m d r : ℕ) : ℝ :=
  1 / (Fintype.card (PartialInj U V m) : ℝ) ^ 2 *
    ∑ fg ∈ partialIsoPairSet U V m d r,
      ((pairGraphMeasure U V p q).real
          {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}) /
        (((pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2}) *
          ((pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2}))

/-- Unfolding identity for `termT`. -/
theorem termT_def (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (p q : unitInterval) (m d r : ℕ) :
    termT U V p q m d r =
      1 / (Fintype.card (PartialInj U V m) : ℝ) ^ 2 *
        ∑ fg ∈ partialIsoPairSet U V m d r,
          ((pairGraphMeasure U V p q).real
              {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}) /
            (((pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2}) *
              ((pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2})) := by
  rw [termT]

/-- Nonnegativity `0 ≤ termT U V p q m d r`. -/
theorem termT_nonneg (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (p q : unitInterval) (m d r : ℕ) :
    0 ≤ termT U V p q m d r := by
  rw [termT_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun fg _ ↦ ?_)
  exact div_nonneg MeasureTheory.measureReal_nonneg
    (mul_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg)

/-- Swap symmetry `termT U V p q m d r = termT V U q p m r d` interchanging `(U, p, d)` and
`(V, q, r)`. -/
theorem termT_symm (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (p q : unitInterval) (m d r : ℕ) :
    termT U V p q m d r = termT V U q p m r d := by
  rw [termT_def, termT_def]
  have hcard : Fintype.card (PartialInj U V m) = Fintype.card (PartialInj V U m) :=
    Fintype.card_congr (PartialInj.symmEquiv (U := U) (V := V) (m := m))
  rw [hcard]
  congr 1
  refine Finset.sum_bij (fun fg _ ↦ (fg.1.symm, fg.2.symm))
    (fun fg hfg ↦ mem_partialIsoPairSet_symm_iff.mp hfg)
    (fun fg₁ _ fg₂ _ heq ↦ Prod.ext
      (by simpa [PartialInj.symm_symm] using congrArg (fun x ↦ x.1.symm) heq)
      (by simpa [PartialInj.symm_symm] using congrArg (fun x ↦ x.2.symm) heq))
    (fun fg' hfg' ↦ ⟨(fg'.1.symm, fg'.2.symm),
      mem_partialIsoPairSet_symm_iff.mp (by simpa [PartialInj.symm_symm] using hfg'),
      by simp [PartialInj.symm_symm]⟩)
    fun fg _ ↦ ?_
  have hboth :
      (pairGraphMeasure U V p q).real
          {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2} =
        (pairGraphMeasure V U q p).real
          {w | isPartialIso fg.1.symm w.1 w.2 ∧ isPartialIso fg.2.symm w.1 w.2} := by
    rw [pairGraphMeasure_real_swap p q]
    congr 1
    ext w
    simp [isPartialIso_symm_iff]
  have h1 :
      (pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2} =
        (pairGraphMeasure V U q p).real {w | isPartialIso fg.1.symm w.1 w.2} := by
    rw [pairGraphMeasure_real_swap p q]
    congr 1
    ext w
    simp [isPartialIso_symm_iff]
  have h2 :
      (pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2} =
        (pairGraphMeasure V U q p).real {w | isPartialIso fg.2.symm w.1 w.2} := by
    rw [pairGraphMeasure_real_swap p q]
    congr 1
    ext w
    simp [isPartialIso_symm_iff]
  rw [hboth, h1, h2]

/-- Exact decomposition of the second-moment ratio `\mathbb{E}[N^2] / (\mathbb{E}[N])^2` into the
sum of `termT U V p q m d r` over `0 ≤ d, r ≤ m`. -/
theorem second_moment_ratio_eq_sum_termT (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {p q : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hmU : m ≤ Fintype.card U) (hmV : m ≤ Fintype.card V) :
    (∫ z, (partialIsoCount U V m z : ℝ) ^ 2 ∂(pairGraphMeasure U V p q)) /
        (∫ z, (partialIsoCount U V m z : ℝ) ∂(pairGraphMeasure U V p q)) ^ 2 =
      ∑ d ∈ Finset.Icc 0 m, ∑ r ∈ Finset.Icc 0 m, termT U V p q m d r := by
  have hcard_pos : 0 < Fintype.card (PartialInj U V m) := by
    rw [card_partialInj]
    exact Nat.mul_pos (Nat.choose_pos hmU) (Nat.descFactorial_pos.mpr hmV)
  have hJ_ne : (Fintype.card (PartialInj U V m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have htau_ne : tau (p : ℝ) (q : ℝ) ^ m.choose 2 ≠ 0 :=
    pow_ne_zero _ (tau_pos hp hq).ne'
  rw [integral_partialIsoCount_sq_eq, integral_partialIsoCount_eq]
  have hprod_sum :
      (∑ f : PartialInj U V m, ∑ g : PartialInj U V m,
          (pairGraphMeasure U V p q).real
            {z | isPartialIso f z.1 z.2 ∧ isPartialIso g z.1 z.2}) =
        ∑ d ∈ Finset.Icc 0 m, ∑ r ∈ Finset.Icc 0 m,
          ∑ fg ∈ partialIsoPairSet U V m d r,
            (pairGraphMeasure U V p q).real
              {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2} := by
    rw [← Fintype.sum_prod_type (fun fg : PartialInj U V m × PartialInj U V m ↦
        (pairGraphMeasure U V p q).real
          {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}),
      ← biUnion_partialIsoPairSet U V m,
      Finset.sum_biUnion ((pairwiseDisjoint_partialIsoPairSet U V m).subset (Set.subset_univ _)),
      Finset.sum_product]
  rw [hprod_sum, mul_pow, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [termT_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun fg _ ↦ ?_
  rw [prob_isPartialIso_eq fg.1 p q, prob_isPartialIso_eq fg.2 p q]
  field_simp [hJ_ne, htau_ne]

/-- Five-way partition of `\sum_{0 ≤ d, r ≤ m} \mathsf{T}_{d,r}` for `0 < c < 1` and `1 ≤ m`. -/
theorem sum_termT_five_way_split (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (p q : unitInterval) {m : ℕ} (hm : 1 ≤ m)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∑ d ∈ Finset.Icc 0 m, ∑ r ∈ Finset.Icc 0 m, termT U V p q m d r =
      termT U V p q m 0 0 + termT U V p q m m m +
        (∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
            (fun dr ↦ dr.2 ≤ dr.1 ∧ (dr.2 : ℝ) ≤ c * (m : ℝ) ∧ dr ≠ (0, 0)),
          termT U V p q m dr.1 dr.2) +
        (∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
            (fun dr ↦ c * (m : ℝ) < (dr.2 : ℝ) ∧ dr.2 ≤ dr.1 ∧ dr ≠ (m, m)),
          termT U V p q m dr.1 dr.2) +
        (∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter (fun dr ↦ dr.1 < dr.2),
          termT U V p q m dr.1 dr.2) := by
  let B := Finset.Icc 0 m ×ˢ Finset.Icc 0 m
  let f : ℕ × ℕ → ℝ := fun dr ↦ termT U V p q m dr.1 dr.2
  change (∑ d ∈ Finset.Icc 0 m, ∑ r ∈ Finset.Icc 0 m, f (d, r)) =
    f (0, 0) + f (m, m) +
      (∑ dr ∈ B.filter (fun dr ↦ dr.2 ≤ dr.1 ∧ (dr.2 : ℝ) ≤ c * (m : ℝ) ∧ dr ≠ (0, 0)), f dr) +
      (∑ dr ∈ B.filter (fun dr ↦ c * (m : ℝ) < (dr.2 : ℝ) ∧ dr.2 ≤ dr.1 ∧ dr ≠ (m, m)), f dr) +
      (∑ dr ∈ B.filter (fun dr ↦ dr.1 < dr.2), f dr)
  rw [← Finset.sum_product]
  have h1 : ∑ dr ∈ B, f dr =
      (∑ dr ∈ B.filter (fun dr ↦ dr.2 ≤ dr.1), f dr) +
        (∑ dr ∈ B.filter (fun dr ↦ dr.1 < dr.2), f dr) := by
    rw [← Finset.sum_filter_add_sum_filter_not B (fun dr ↦ dr.2 ≤ dr.1)]
    congr 2
    ext dr
    simp [not_le]
  let B_le := B.filter (fun dr ↦ dr.2 ≤ dr.1)
  have h2 : ∑ dr ∈ B_le, f dr =
      (∑ dr ∈ B_le.filter (fun dr ↦ (dr.2 : ℝ) ≤ c * (m : ℝ)), f dr) +
        (∑ dr ∈ B_le.filter (fun dr ↦ c * (m : ℝ) < (dr.2 : ℝ)), f dr) := by
    rw [← Finset.sum_filter_add_sum_filter_not B_le (fun dr ↦ (dr.2 : ℝ) ≤ c * (m : ℝ))]
    congr 2
    ext dr
    simp [not_le]
  let S₁ := B_le.filter (fun dr ↦ (dr.2 : ℝ) ≤ c * (m : ℝ))
  let S₂ := B_le.filter (fun dr ↦ c * (m : ℝ) < (dr.2 : ℝ))
  have h00_mem : (0, 0) ∈ S₁ := by
    simp only [S₁, B_le, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, le_refl,
      zero_le, Nat.cast_zero, true_and]
    positivity
  have hmm_mem : (m, m) ∈ S₂ := by
    simp only [S₂, B_le, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, zero_le,
      le_refl, true_and, and_true]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    nlinarith
  have hS₁ : ∑ dr ∈ S₁, f dr =
      f (0, 0) + ∑ dr ∈ B.filter
        (fun dr ↦ dr.2 ≤ dr.1 ∧ (dr.2 : ℝ) ≤ c * (m : ℝ) ∧ dr ≠ (0, 0)), f dr := by
    rw [← Finset.add_sum_erase S₁ f h00_mem]
    congr 2
    ext dr
    simp only [S₁, B_le, Finset.mem_erase, Finset.mem_filter]
    tauto
  have hS₂ : ∑ dr ∈ S₂, f dr =
      f (m, m) + ∑ dr ∈ B.filter
        (fun dr ↦ c * (m : ℝ) < (dr.2 : ℝ) ∧ dr.2 ≤ dr.1 ∧ dr ≠ (m, m)), f dr := by
    rw [← Finset.add_sum_erase S₂ f hmm_mem]
    congr 2
    ext dr
    simp only [S₂, B_le, Finset.mem_erase, Finset.mem_filter]
    tauto
  rw [h1, h2, hS₁, hS₂]
  ring

end SecondMomentTerms

/-! ### 4. Auxiliary sequence `\psi(m)` and upper bounds on `\mathsf{T}_{d,r}` -/

section TermUpperBounds

/-- Auxiliary sequence `\psi(m) = (1 + m \beta^{(c m - 2) / 2})^m`. -/
noncomputable def psiParam (p q c : ℝ) (m : ℕ) : ℝ :=
  (1 + (m : ℝ) * (betaParam p q) ^ ((c * (m : ℝ) - 2) / 2)) ^ m

/-- Unfolding identity for `psiParam`. -/
theorem psiParam_def (p q c : ℝ) (m : ℕ) :
    psiParam p q c m = (1 + (m : ℝ) * (betaParam p q) ^ ((c * (m : ℝ) - 2) / 2)) ^ m := by
  rw [psiParam]

/-- For `(p, q) ∈ \mathbb{Y}`, `1 ≤ \psi(m)`. -/
theorem one_le_psiParam {p q : ℝ} (hpq : (p, q) ∈ admissibleRegion) (c : ℝ) (m : ℕ) :
    1 ≤ psiParam p q c m := by
  rw [psiParam_def]
  have hbet : 0 < betaParam p q := (betaParam_pos_lt_one hpq).1
  have hterm : 0 ≤ (m : ℝ) * (betaParam p q) ^ ((c * (m : ℝ) - 2) / 2) :=
    mul_nonneg (Nat.cast_nonneg m) (Real.rpow_nonneg hbet.le _)
  exact one_le_pow₀ (by linarith)

/-- For `(p, q) ∈ \mathbb{Y}` and `0 < c`, `\psi(m) \to 1` as `m \to \infty`. -/
theorem tendsto_psiParam_one {p q c : ℝ} (hpq : (p, q) ∈ admissibleRegion) (hc : 0 < c) :
    Tendsto (psiParam p q c) atTop (𝓝 1) := by
  have hbet := betaParam_pos_lt_one hpq
  set b : ℝ := (betaParam p q) ^ (c / 2)
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hbet.1 _
  have hb_lt : b < 1 := Real.rpow_lt_one hbet.1.le hbet.2 (half_pos hc)
  have hzero : Tendsto
      (fun m : ℕ ↦ (betaParam p q) ^ (-1 : ℝ) * ((m : ℝ) ^ 2 * b ^ m)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hb_pos.le hb_lt).const_mul
      ((betaParam p q) ^ (-1 : ℝ))
  have hexp_lim : Tendsto
      (fun m : ℕ ↦ Real.exp ((betaParam p q) ^ (-1 : ℝ) * ((m : ℝ) ^ 2 * b ^ m)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim
    (fun m ↦ one_le_psiParam hpq c m) fun m ↦ ?_
  rw [psiParam_def]
  set x : ℝ := (m : ℝ) * (betaParam p q) ^ ((c * (m : ℝ) - 2) / 2)
  have hx_nn : 0 ≤ x := mul_nonneg (Nat.cast_nonneg m) (Real.rpow_nonneg hbet.1.le _)
  have hexp_le : (1 + x) ^ m ≤ Real.exp ((m : ℝ) * x) := by
    calc
      (1 + x) ^ m ≤ (Real.exp x) ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) m
      _ = Real.exp ((m : ℝ) * x) := by rw [← Real.exp_nsmul, nsmul_eq_mul]
  have hmx_eq : (m : ℝ) * x = (betaParam p q) ^ (-1 : ℝ) * ((m : ℝ) ^ 2 * b ^ m) := by
    have hexp_split : (c * (m : ℝ) - 2) / 2 = -1 + (c / 2) * (m : ℝ) := by ring
    have hrpow : (betaParam p q) ^ ((c * (m : ℝ) - 2) / 2) =
        (betaParam p q) ^ (-1 : ℝ) * b ^ m := by
      rw [hexp_split, Real.rpow_add hbet.1, Real.rpow_mul hbet.1.le, Real.rpow_natCast]
    dsimp only [x]
    rw [hrpow]
    ring
  exact hmx_eq ▸ hexp_le

private lemma descFactorial_add_eq_mul (m l k : ℕ) :
    m.descFactorial (l + k) = m.descFactorial l * (m - l).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub]
    ring

private lemma descFactorial_le_mul_pow {m r l : ℕ} (hlr : l ≤ r) :
    m.descFactorial r ≤ m.descFactorial l * m ^ (r - l) := by
  have hr_eq : r = l + (r - l) := (Nat.add_sub_cancel' hlr).symm
  conv_lhs => rw [hr_eq]
  rw [descFactorial_add_eq_mul]
  refine Nat.mul_le_mul_left _ ?_
  have hle : ∀ a k : ℕ, a.descFactorial k ≤ a ^ k := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le a k) ih
  exact (hle (m - l) (r - l)).trans (Nat.pow_le_pow_left (Nat.sub_le m l) (r - l))

/-- First upper bound on `\mathsf{T}_{d,r}` valid uniformly for all `0 ≤ r ≤ d ≤ m` when
`2 * m < n` and `(p, q) ∈ \mathbb{Y}`. -/
theorem termT_le_termupeq1 {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {n m d r : ℕ}
    (hU : Fintype.card U = n) (hV : Fintype.card V = n) (hmn : 2 * m < n)
    {p q : unitInterval} (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion)
    (hrd : r ≤ d) (hdm : d ≤ m) :
    termT U V p q m d r ≤
      chiUpper n m * (m.choose d : ℝ) * (m.choose r : ℝ) *
        ((m.descFactorial d : ℝ) * (m.descFactorial r : ℝ) / (n : ℝ) ^ (d + r)) *
        (1 / tau (p : ℝ) (q : ℝ)) ^
          ((1 - gammaParam (p : ℝ) (q : ℝ)) * (d.choose 2 : ℝ) +
            gammaParam (p : ℝ) (q : ℝ) * (r.choose 2 : ℝ)) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hrm : r ≤ m := hrd.trans hdm
  have hbet := betaParam_pos_lt_one hpq
  have htau_pos : 0 < tau (p : ℝ) (q : ℝ) := tau_pos hp hq
  set E : ℝ := (1 / tau (p : ℝ) (q : ℝ)) ^
    ((1 - gammaParam (p : ℝ) (q : ℝ)) * (d.choose 2 : ℝ) +
      gammaParam (p : ℝ) (q : ℝ) * (r.choose 2 : ℝ))
  have hE_nn : 0 ≤ E := Real.rpow_nonneg (one_div_nonneg.mpr htau_pos.le) _
  have hsum_le :
      (∑ fg ∈ partialIsoPairSet U V m d r,
          ((pairGraphMeasure U V p q).real
              {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}) /
            (((pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2}) *
              ((pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2}))) ≤
        ((partialIsoPairSet U V m d r).card : ℝ) * E := by
    calc
      _ ≤ ∑ _fg ∈ partialIsoPairSet U V m d r, E := by
          refine Finset.sum_le_sum fun fg hfg ↦ ?_
          refine (prob_both_isPartialIso_div_le_thrice hpq hrd hfg).trans ?_
          have hb1 : (betaParam (p : ℝ) (q : ℝ)) ^
              (r.choose 2 - (agreeEdgeSet fg.1 fg.2).card) ≤ 1 :=
            pow_le_one₀ hbet.1.le hbet.2.le
          exact (mul_le_mul_of_nonneg_left hb1 hE_nn).trans_eq (mul_one E)
      _ = ((partialIsoPairSet U V m d r).card : ℝ) * E := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [termT_def]
  calc
    1 / (Fintype.card (PartialInj U V m) : ℝ) ^ 2 *
        ∑ fg ∈ partialIsoPairSet U V m d r,
          ((pairGraphMeasure U V p q).real
              {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}) /
            (((pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2}) *
              ((pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2}))
      ≤ 1 / (Fintype.card (PartialInj U V m) : ℝ) ^ 2 *
          (((partialIsoPairSet U V m d r).card : ℝ) * E) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (((partialIsoPairSet U V m d r).card : ℝ) /
          (Fintype.card (PartialInj U V m) : ℝ) ^ 2) * E := by ring
    _ = chiDR n m d r * (m.choose d : ℝ) * (m.choose r : ℝ) *
          ((m.descFactorial d : ℝ) * (m.descFactorial r : ℝ) / (n : ℝ) ^ (d + r)) * E := by
        rw [card_partialIsoPairSet_div_sq U V hU hV hdm hrm hmn.le]
    _ ≤ chiUpper n m * (m.choose d : ℝ) * (m.choose r : ℝ) *
          ((m.descFactorial d : ℝ) * (m.descFactorial r : ℝ) / (n : ℝ) ^ (d + r)) * E := by
        have hchi := (chiDR_mem_Icc_chiLower_chiUpper hmn hdm hrm).2
        gcongr

/-- Sharper upper bound on `\mathsf{T}_{d,r}` when `c * m ≤ r` and `r ≤ d ≤ m` with `2 * m < n`
and `(p, q) ∈ \mathbb{Y}`. -/
theorem termT_le_termupeq2 {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {n m d r : ℕ}
    (hU : Fintype.card U = n) (hV : Fintype.card V = n) (hmn : 2 * m < n)
    {p q : unitInterval} (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion)
    (hrd : r ≤ d) (hdm : d ≤ m) {c : ℝ} (hcm : c * (m : ℝ) ≤ (r : ℝ)) :
    termT U V p q m d r ≤
      chiUpper n m * psiParam (p : ℝ) (q : ℝ) c m * (m.choose d : ℝ) * (m.choose r : ℝ) *
        ((m.descFactorial d : ℝ) / (n : ℝ) ^ (d + r)) *
        (1 / tau (p : ℝ) (q : ℝ)) ^
          ((1 - gammaParam (p : ℝ) (q : ℝ)) * (d.choose 2 : ℝ) +
            gammaParam (p : ℝ) (q : ℝ) * (r.choose 2 : ℝ)) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hrm : r ≤ m := hrd.trans hdm
  have hbet := betaParam_pos_lt_one hpq
  have htau_pos : 0 < tau (p : ℝ) (q : ℝ) := tau_pos hp hq
  set P : ℝ := (p : ℝ)
  set Q : ℝ := (q : ℝ)
  set E : ℝ := (1 / tau P Q) ^
    ((1 - gammaParam P Q) * (d.choose 2 : ℝ) + gammaParam P Q * (r.choose 2 : ℝ))
  set βc : ℝ := (betaParam P Q) ^ ((c * (m : ℝ) - 2) / 2)
  have hE_nn : 0 ≤ E := Real.rpow_nonneg (one_div_nonneg.mpr htau_pos.le) _
  have hβc_nn : 0 ≤ βc := Real.rpow_nonneg hbet.1.le _
  have hmr_pos : (0 : ℝ) < (m.descFactorial r : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hrm)
  have hpart : partialIsoPairSet U V m d r =
      (Finset.Icc 0 r).biUnion (partialIsoPairAgreeSet U V m d r) := by
    rw [← biUnion_partialIsoPairAgreeSet U V m d r, Nat.min_eq_right hrd]
  have hsum_part :
      (∑ fg ∈ partialIsoPairSet U V m d r,
          ((pairGraphMeasure U V p q).real
              {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}) /
            (((pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2}) *
              ((pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2}))) =
        ∑ l ∈ Finset.Icc 0 r, ∑ fg ∈ partialIsoPairAgreeSet U V m d r l,
          ((pairGraphMeasure U V p q).real
              {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}) /
            (((pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2}) *
              ((pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2})) := by
    conv_lhs => rw [hpart]
    exact Finset.sum_biUnion
      ((pairwiseDisjoint_partialIsoPairAgreeSet U V m d r).subset (Set.subset_univ _))
  have hl_bound : ∀ l ∈ Finset.Icc 0 r,
      (∑ fg ∈ partialIsoPairAgreeSet U V m d r l,
          ((pairGraphMeasure U V p q).real
              {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}) /
            (((pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2}) *
              ((pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2}))) ≤
        (((partialIsoPairSet U V m d r).card : ℝ) / (m.descFactorial r : ℝ)) * E *
          ((r.choose l : ℝ) * ((m : ℝ) * βc) ^ (r - l)) := by
    intro l hl
    have hlr : l ≤ r := (Finset.mem_Icc.mp hl).2
    have hlm : l ≤ m := hlr.trans hrm
    have hl_min : l ≤ min d r := by rwa [Nat.min_eq_right hrd]
    have hcard_l : ((partialIsoPairAgreeSet U V m d r l).card : ℝ) ≤
        ((partialIsoPairSet U V m d r).card : ℝ) * (r.choose l : ℝ) /
          (m.descFactorial l : ℝ) := by
      have h12 := card_partialIsoPairAgreeSet_le U V hl_min hlm
      simpa [Nat.min_eq_right hrd] using h12.1.trans h12.2
    have hml_pos : (0 : ℝ) < (m.descFactorial l : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hlm)
    have hdesc_inv : 1 / (m.descFactorial l : ℝ) ≤
        (m : ℝ) ^ (r - l) / (m.descFactorial r : ℝ) := by
      rw [div_le_div_iff₀ hml_pos hmr_pos, one_mul, mul_comm ((m : ℝ) ^ (r - l))]
      exact_mod_cast descFactorial_le_mul_pow hlr
    have hcard_l' : ((partialIsoPairAgreeSet U V m d r l).card : ℝ) ≤
        (((partialIsoPairSet U V m d r).card : ℝ) / (m.descFactorial r : ℝ)) *
          ((r.choose l : ℝ) * (m : ℝ) ^ (r - l)) := by
      calc
        ((partialIsoPairAgreeSet U V m d r l).card : ℝ)
          ≤ ((partialIsoPairSet U V m d r).card : ℝ) * (r.choose l : ℝ) *
              (1 / (m.descFactorial l : ℝ)) := by
            rw [div_eq_mul_one_div] at hcard_l
            exact hcard_l
        _ ≤ ((partialIsoPairSet U V m d r).card : ℝ) * (r.choose l : ℝ) *
              ((m : ℝ) ^ (r - l) / (m.descFactorial r : ℝ)) := by
            gcongr
        _ = _ := by ring
    have hbeta_l : (betaParam P Q) ^ (((r : ℝ) - (l : ℝ)) * ((r : ℝ) - 2) / 2) ≤
        βc ^ (r - l) := by
      have hrl_nn : 0 ≤ (r : ℝ) - (l : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hlr)
      have hexp_ge : ((c * (m : ℝ) - 2) / 2) * ((r - l : ℕ) : ℝ) ≤
          ((r : ℝ) - (l : ℝ)) * ((r : ℝ) - 2) / 2 := by
        rw [Nat.cast_sub hlr]
        nlinarith
      calc
        (betaParam P Q) ^ (((r : ℝ) - (l : ℝ)) * ((r : ℝ) - 2) / 2)
          ≤ (betaParam P Q) ^ (((c * (m : ℝ) - 2) / 2) * ((r - l : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hbet.1 hbet.2.le hexp_ge
        _ = βc ^ (r - l) := by
            rw [Real.rpow_mul hbet.1.le, Real.rpow_natCast]
    calc
      (∑ fg ∈ partialIsoPairAgreeSet U V m d r l,
          ((pairGraphMeasure U V p q).real
              {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}) /
            (((pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2}) *
              ((pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2})))
        ≤ ∑ _fg ∈ partialIsoPairAgreeSet U V m d r l,
            E * (betaParam P Q) ^ (((r : ℝ) - (l : ℝ)) * ((r : ℝ) - 2) / 2) :=
          Finset.sum_le_sum fun fg hfg ↦
            prob_both_isPartialIso_div_le_shupeq hpq hrd hlr hfg
      _ = ((partialIsoPairAgreeSet U V m d r l).card : ℝ) *
            E * (betaParam P Q) ^ (((r : ℝ) - (l : ℝ)) * ((r : ℝ) - 2) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((((partialIsoPairSet U V m d r).card : ℝ) / (m.descFactorial r : ℝ)) *
            ((r.choose l : ℝ) * (m : ℝ) ^ (r - l))) * E * βc ^ (r - l) := by
          have hpos_rpow : 0 ≤ (betaParam P Q) ^ (((r : ℝ) - (l : ℝ)) * ((r : ℝ) - 2) / 2) :=
            Real.rpow_nonneg hbet.1.le _
          gcongr
      _ = (((partialIsoPairSet U V m d r).card : ℝ) / (m.descFactorial r : ℝ)) * E *
            ((r.choose l : ℝ) * ((m : ℝ) * βc) ^ (r - l)) := by
          rw [mul_pow]; ring
  have hbinom_le :
      (∑ l ∈ Finset.Icc 0 r, (r.choose l : ℝ) * ((m : ℝ) * βc) ^ (r - l)) ≤
        psiParam P Q c m := by
    have hIcc : Finset.Icc 0 r = Finset.range (r + 1) := by
      ext x; simp
    rw [hIcc]
    have hsum_eq :
        (∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * ((m : ℝ) * βc) ^ (r - l)) =
          (1 + (m : ℝ) * βc) ^ r := by
      rw [add_pow 1 ((m : ℝ) * βc) r]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hsum_eq, psiParam_def]
    exact pow_le_pow_right₀ (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hβc_nn]) hrm
  have htot_sum :
      (∑ fg ∈ partialIsoPairSet U V m d r,
          ((pairGraphMeasure U V p q).real
              {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}) /
            (((pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2}) *
              ((pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2}))) ≤
        (((partialIsoPairSet U V m d r).card : ℝ) / (m.descFactorial r : ℝ)) * E *
          psiParam P Q c m := by
    rw [hsum_part]
    calc
      _ ≤ ∑ l ∈ Finset.Icc 0 r,
            (((partialIsoPairSet U V m d r).card : ℝ) / (m.descFactorial r : ℝ)) * E *
              ((r.choose l : ℝ) * ((m : ℝ) * βc) ^ (r - l)) :=
          Finset.sum_le_sum hl_bound
      _ = (((partialIsoPairSet U V m d r).card : ℝ) / (m.descFactorial r : ℝ)) * E *
            ∑ l ∈ Finset.Icc 0 r, (r.choose l : ℝ) * ((m : ℝ) * βc) ^ (r - l) := by
          rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbinom_le (by positivity)
  rw [termT_def]
  calc
    1 / (Fintype.card (PartialInj U V m) : ℝ) ^ 2 *
        ∑ fg ∈ partialIsoPairSet U V m d r,
          ((pairGraphMeasure U V p q).real
              {z | isPartialIso fg.1 z.1 z.2 ∧ isPartialIso fg.2 z.1 z.2}) /
            (((pairGraphMeasure U V p q).real {z | isPartialIso fg.1 z.1 z.2}) *
              ((pairGraphMeasure U V p q).real {z | isPartialIso fg.2 z.1 z.2}))
      ≤ 1 / (Fintype.card (PartialInj U V m) : ℝ) ^ 2 *
          ((((partialIsoPairSet U V m d r).card : ℝ) / (m.descFactorial r : ℝ)) * E *
            psiParam P Q c m) :=
        mul_le_mul_of_nonneg_left htot_sum (by positivity)
    _ = (((partialIsoPairSet U V m d r).card : ℝ) /
          (Fintype.card (PartialInj U V m) : ℝ) ^ 2) *
          (1 / (m.descFactorial r : ℝ)) * psiParam P Q c m * E := by ring
    _ = chiDR n m d r * psiParam P Q c m * (m.choose d : ℝ) * (m.choose r : ℝ) *
          ((m.descFactorial d : ℝ) / (n : ℝ) ^ (d + r)) * E := by
        rw [card_partialIsoPairSet_div_sq U V hU hV hdm hrm hmn.le]
        have hmr_ne : (m.descFactorial r : ℝ) ≠ 0 := hmr_pos.ne'
        field_simp [hmr_ne]
    _ ≤ chiUpper n m * psiParam P Q c m * (m.choose d : ℝ) * (m.choose r : ℝ) *
          ((m.descFactorial d : ℝ) / (n : ℝ) ^ (d + r)) * E := by
        have hchi := (chiDR_mem_Icc_chiLower_chiUpper hmn hdm hrm).2
        have hpsi_nn : 0 ≤ psiParam P Q c m := zero_le_one.trans (one_le_psiParam hpq c m)
        gcongr

end TermUpperBounds

end Papers.arxiv_2410_00214
