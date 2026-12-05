module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Dao, Aayush Jain, "Lossy Cryptography
   from Code-Based Assumptions", arXiv:2402.03633v1, https://arxiv.org/abs/2402.03633v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Chernoff
public import PaperLib.InformationTheory.Coding.ExpanderCircuitDecoder
public import Papers.arxiv_2402_03633.CircuitBridge

import CslibFrontier.Computability.Circuit.FullArithmetic
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Preliminaries — Bernoulli Bias, Tail Bounds, Gadget Matrix & Coding

Formalizes Lemmas 3.2–3.11 and Equations (1)–(3) (`3-preliminaries.tex`) of Quang Dao and Aayush
Jain, *Lossy Cryptography from Code-Based Assumptions* (`arXiv:2402.03633`).
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2402_03633

/-- Exhaustive case split on `ZMod 2`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-! ### Lemma 3.2 (`lem:bias-bernoulli`) & Lemma 3.3 (`lem:piling-up`) -/

/-- Exact zero-hit probability of a linear form $\langle u, e \rangle$ under
$e \sim \mathrm{Ber}(F, \varepsilon)^m$ over any finite field $F$ of cardinality $q = |F|$:
$\Pr[\langle u, e \rangle = 0] = q^{-1} + (1 - q^{-1}) \left(1 - \frac{q}{q - 1}
\varepsilon\right)^{\mathrm{wt}(u)}$. -/
theorem vecBernoulli_dotProduct_zero_prob
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (u : Fin m → F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (((vecBernoulliPMF F (Fin m) ε hε0 hε1).map
      fun e ↦ decide (dotProduct u e = 0)) true).toReal =
      (Fintype.card F : ℝ)⁻¹ +
        (1 - (Fintype.card F : ℝ)⁻¹) * bernoulliBiasFactor (Fintype.card F) ε (hammingNorm u) := by
  set q := Fintype.card F
  have hq2 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  induction m with
  | zero =>
    have hu0 : hammingNorm u = 0 := by simp [hammingNorm]
    rw [hu0, bernoulliBiasFactor_eq, pow_zero, mul_one, add_sub_cancel]
    have hconst :
        (fun e : Fin 0 → F ↦ decide (dotProduct u e = 0)) = fun _ ↦ true := by
      funext e
      simp [dotProduct]
    rw [hconst, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const, PMF.pure_apply,
      ite_eq_left rfl, ENNReal.toReal_one]
  | succ m ih =>
    let uTail : Fin m → F := fun i ↦ u i.succ
    -- Factor `vecBernoulliPMF F (Fin (m + 1))` into `e 0` and `e ∘ Fin.succ`
    have hdecomp :
        ((vecBernoulliPMF F (Fin (m + 1)) ε hε0 hε1).map
          fun e ↦ decide (dotProduct u e = 0)) =
        (fieldBernoulliPMF F ε hε0 hε1).bind fun e₀ ↦
          (vecBernoulliPMF F (Fin m) ε hε0 hε1).map fun e' ↦
            decide (u 0 * e₀ + dotProduct uTail e' = 0) := by
      ext b
      rw [PMF.map_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
      simp only [PMF.map_apply, tsum_fintype, vecBernoulliPMF_apply]
      -- Use `Fin.consEquiv` `(F × (Fin m → F)) ≃ (Fin (m + 1) → F)`
      let consEq : (F × (Fin m → F)) ≃ (Fin (m + 1) → F) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun e ↦ (e 0, fun i ↦ e i.succ)
          left_inv := fun ⟨e₀, e'⟩ ↦ by simp
          right_inv := fun e ↦ Fin.cons_self_tail e }
      rw [← Equiv.sum_comp consEq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      have hprod :
          (∏ i : Fin (m + 1), fieldBernoulliPMF F ε hε0 hε1 (consEq (e₀, e') i)) =
          fieldBernoulliPMF F ε hε0 hε1 e₀ *
            ∏ i : Fin m, fieldBernoulliPMF F ε hε0 hε1 (e' i) :=
        Fin.prod_univ_succ _
      have hdot : dotProduct u (consEq (e₀, e')) = u 0 * e₀ + dotProduct uTail e' := by
        change dotProduct u (Fin.cons e₀ e') = _
        simp [dotProduct, Fin.sum_univ_succ, uTail]
      rw [hdot, hprod]
      split_ifs <;> simp
    rw [hdecomp, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    simp only [ENNReal.toReal_mul, fieldBernoulliPMF_toReal]
    have hnorm_split :
        hammingNorm u = (if u 0 ≠ 0 then 1 else 0) + hammingNorm uTail := by
      simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_succ, uTail]
    by_cases hu0 : u 0 = 0
    · simp only [hu0, zero_mul, zero_add]
      have hsum_w : ∑ x : F, fieldBernoulliWeight F ε x = 1 := by
        have h1 := congrArg ENNReal.toReal (sum_fieldBernoulliWeight_ennreal F hε0 hε1)
        rwa [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ENNReal.toReal_one,
          Finset.sum_congr rfl (fun x _ ↦
            ENNReal.toReal_ofReal (fieldBernoulliWeight_nonneg hε0 hε1 x))] at h1
      simp_rw [← Finset.sum_mul, hsum_w, one_mul]
      rw [ih uTail, hnorm_split, ite_eq_right (by simp [hu0]), zero_add]
    · -- `u 0 ≠ 0`: split sum over `x : F` into `x = 0` and `x ≠ 0`!
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), fieldBernoulliWeight_zero,
        mul_zero]
      simp_rw [zero_add]
      have herase :
          (∑ x ∈ Finset.univ.erase (0 : F),
            fieldBernoulliWeight F ε x *
              (((vecBernoulliPMF F (Fin m) ε hε0 hε1).map
                fun e' ↦ decide (u 0 * x + dotProduct uTail e' = 0)) true).toReal) =
          (ε / ((q : ℝ) - 1)) *
            (1 - (((vecBernoulliPMF F (Fin m) ε hε0 hε1).map
              fun e' ↦ decide (dotProduct uTail e' = 0)) true).toReal) := by
        have hconst_w : ∀ x ∈ Finset.univ.erase (0 : F),
            fieldBernoulliWeight F ε x = ε / ((q : ℝ) - 1) :=
          fun x hx ↦ fieldBernoulliWeight_of_ne_zero F ε (Finset.ne_of_mem_erase hx)
        calc
          _ = ∑ x ∈ Finset.univ.erase (0 : F),
                (ε / ((q : ℝ) - 1)) *
                  (((vecBernoulliPMF F (Fin m) ε hε0 hε1).map
                    fun e' ↦ decide (u 0 * x + dotProduct uTail e' = 0)) true).toReal :=
              Finset.sum_congr rfl fun x hx ↦ by rw [hconst_w x hx]
          _ = (ε / ((q : ℝ) - 1)) *
                ∑ x ∈ Finset.univ.erase (0 : F),
                  (((vecBernoulliPMF F (Fin m) ε hε0 hε1).map
                    fun e' ↦ decide (u 0 * x + dotProduct uTail e' = 0)) true).toReal := by
              rw [← Finset.mul_sum]
          _ = (ε / ((q : ℝ) - 1)) *
                (1 - (((vecBernoulliPMF F (Fin m) ε hε0 hε1).map
                  fun e' ↦ decide (dotProduct uTail e' = 0)) true).toReal) := by
              congr 1
              -- Partition `Fin m → F` by whether `dotProduct uTail e' = 0` or `≠ 0`
              let P := vecBernoulliPMF F (Fin m) ε hε0 hε1
              have hpart :
                  (((P.map fun e' ↦ decide (dotProduct uTail e' = 0)) true).toReal) +
                    ∑ x ∈ Finset.univ.erase (0 : F),
                      (((P.map fun e' ↦ decide (u 0 * x + dotProduct uTail e' = 0)) true).toReal) =
                  1 := by
                have hmap_toReal : ∀ pred : (Fin m → F) → Bool,
                    ((P.map pred) true).toReal =
                      ∑ e' : Fin m → F, if pred e' = true then (P e').toReal else 0 := by
                  intro pred
                  rw [PMF.map_apply, tsum_fintype,
                    ENNReal.toReal_sum (fun e' _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
                  refine Finset.sum_congr rfl fun e' _ ↦ ?_
                  cases pred e' <;> simp
                simp_rw [hmap_toReal]
                rw [Finset.sum_comm, ← Finset.sum_add_distrib]
                have hp_each : ∀ e' : Fin m → F,
                    (if decide (dotProduct uTail e' = 0) = true then (P e').toReal else 0) +
                      (∑ x ∈ Finset.univ.erase (0 : F),
                        if decide (u 0 * x + dotProduct uTail e' = 0) = true then
                          (P e').toReal else 0) =
                    (P e').toReal := by
                  intro e'
                  by_cases hd0 : dotProduct uTail e' = 0
                  · simp only [hd0, decide_true, ↓reduceIte, add_zero]
                    have hz :
                        (∑ x ∈ Finset.univ.erase (0 : F),
                          if decide (u 0 * x = 0) = true then (P e').toReal else 0) = 0 := by
                      refine Finset.sum_eq_zero fun x hx ↦ ?_
                      have hne : u 0 * x ≠ 0 := mul_ne_zero hu0 (Finset.ne_of_mem_erase hx)
                      simp [hne]
                    rw [hz, add_zero]
                  · simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
                    let xStar : F := -(dotProduct uTail e') / u 0
                    have hxStar_ne : xStar ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd0) hu0
                    rw [Finset.sum_eq_single xStar]
                    · have heq0 : u 0 * xStar + dotProduct uTail e' = 0 := by
                        dsimp [xStar]
                        rw [mul_div_cancel₀ _ hu0, neg_add_cancel]
                      simp [heq0]
                    · intro x _ hne
                      have hneq0 : u 0 * x + dotProduct uTail e' ≠ 0 := by
                        intro h0
                        apply hne
                        dsimp [xStar]
                        apply eq_div_of_mul_eq hu0
                        exact (mul_comm x (u 0)).trans (eq_neg_of_add_eq_zero_left h0)
                      simp [hneq0]
                    · intro hnot
                      exact absurd (Finset.mem_erase.mpr ⟨hxStar_ne, Finset.mem_univ _⟩) hnot
                simp_rw [hp_each]
                have htot := congrArg ENNReal.toReal P.tsum_coe
                rwa [tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _),
                  ENNReal.toReal_one] at htot
              linarith
      rw [herase, ih uTail, hnorm_split, ite_eq_left hu0, add_comm 1 (hammingNorm uTail),
        bernoulliBiasFactor_eq, bernoulliBiasFactor_eq, pow_succ]
      field_simp [hq_pos.ne', hq1_ne]
      ring

/-- **Lemma 3.2 (`lem:bias-bernoulli`, `3-preliminaries.tex:20-22`)**: for any finite field $F$ of
size $q = |F|$, noise rate $\varepsilon \in [0, 1]$, and vector $u \in F^m$ of Hamming weight
$d = \mathrm{wt}(u)$, the zero-hit bias of $\mathrm{Ber}(F, \varepsilon)^m$ with respect to $u$ is
$(1 - q^{-1}) \cdot \left|1 - \frac{q}{q - 1}\varepsilon\right|^d$ (so the normalized Fourier bias
$\frac{q}{q - 1} \, \mathrm{bias}_u(\mathrm{Ber}(F, \varepsilon)^m)$ equals
$\left|\left(1 - \frac{q}{q - 1}\varepsilon\right)^d\right|$, which equals
$\left(1 - \frac{q}{q - 1}\varepsilon\right)^d$ whenever $\varepsilon \le 1 - q^{-1}$). -/
theorem vectorBias_vecBernoulliPMF
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (u : Fin m → F) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    vectorBias u (vecBernoulliPMF F (Fin m) ε hε0 hε1) =
      (1 - (Fintype.card F : ℝ)⁻¹) *
        |bernoulliBiasFactor (Fintype.card F) ε (hammingNorm u)| := by
  rw [vectorBias_eq, vecBernoulli_dotProduct_zero_prob u hε0 hε1, add_sub_cancel_left]
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hpos : 0 ≤ 1 - (Fintype.card F : ℝ)⁻¹ := by
    have : (Fintype.card F : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
    linarith
  rw [abs_mul, abs_of_nonneg hpos]

/-- Normalized form of **Lemma 3.2 (`lem:bias-bernoulli`)**: for $\varepsilon \le 1 - q^{-1}$,
$\frac{q}{q - 1} \, \mathrm{bias}_u(\mathrm{Ber}(F, \varepsilon)^m) =
\left(1 - \frac{q}{q - 1}\varepsilon\right)^{\mathrm{wt}(u)}$. -/
theorem normalized_vectorBias_vecBernoulliPMF
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (u : Fin m → F) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_sub : ε ≤ 1 - (Fintype.card F : ℝ)⁻¹) :
    let q := Fintype.card F
    ((q : ℝ) / ((q : ℝ) - 1)) *
      vectorBias u (vecBernoulliPMF F (Fin m) ε hε0 (by
        have : 0 ≤ (Fintype.card F : ℝ)⁻¹ := by positivity
        linarith)) =
      bernoulliBiasFactor q ε (hammingNorm u) := by
  dsimp only
  set q := Fintype.card F
  have hq : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  rw [vectorBias_vecBernoulliPMF]
  have hfac_nonneg : 0 ≤ bernoulliBiasFactor q ε (hammingNorm u) := by
    rw [bernoulliBiasFactor_eq]
    apply pow_nonneg
    have hmul : (q : ℝ) / ((q : ℝ) - 1) * ε ≤ 1 := by
      have h1 : (q : ℝ) * ε ≤ (q : ℝ) - 1 := by
        have := mul_le_mul_of_nonneg_left hε_sub hq_pos.le
        rwa [mul_sub, mul_one, mul_inv_cancel₀ hq_pos.ne'] at this
      rw [div_mul_eq_mul_div, div_le_one hq1_pos]
      exact h1
    linarith
  rw [abs_of_nonneg hfac_nonneg]
  dsimp only [q] at hq_pos hq1_pos ⊢
  field_simp [hq_pos.ne', hq1_pos.ne']

/-- **Lemma 3.3 — Exact Piling-Up Identity (`lem:piling-up`, `3-preliminaries.tex:26-29`)**: for
any $\varepsilon \in [0, 1]$ and $\ell \in \mathbb{N}$,
$\Pr_{e \sim \mathrm{Ber}(\varepsilon)^\ell}[\sum_{i = 1}^\ell e_i = 1] =
\frac{1 - (1 - 2 \varepsilon)^\ell}{2}$ (and more generally for any $v \in \mathbb{F}_2^m$ of
Hamming weight $\mathrm{wt}(v) = w$, $\Pr[\langle v, e \rangle = 1] = \frac{1 - (1 - 2
\varepsilon)^w}{2}$). -/
theorem pilingUp_dotProduct_eq_one {m : ℕ} (v : Fin m → ZMod 2)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (((vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1).map
      fun e ↦ decide (dotProduct v e = 1)) true).toReal =
      (1 - (1 - 2 * ε) ^ hammingNorm v) / 2 := by
  let P := vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1
  have h0 := vecBernoulli_dotProduct_zero_prob v hε0 hε1
  have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by norm_num
  have hbf : bernoulliBiasFactor (Fintype.card (ZMod 2)) ε (hammingNorm v) =
      (1 - 2 * ε) ^ hammingNorm v := by
    rw [bernoulliBiasFactor_eq, hcard]
    ring_nf
  rw [hcard, hbf] at h0
  -- Over `ZMod 2`, `dotProduct v e = 1 ↔ ¬ (dotProduct v e = 0)`!
  have hnot :
      (P.map fun e ↦ decide (dotProduct v e = 1)) =
        (P.map fun e ↦ decide (dotProduct v e = 0)).map Bool.not := by
    rw [PMF.map_comp]
    congr 1; funext e
    rcases zmod2_eq_zero_or_one (dotProduct v e) with hz | ho
    · simp [hz]
    · simp [ho]
  rw [hnot]
  let G : Cslib.Crypto.Game := P.map fun e ↦ decide (dotProduct v e = 0)
  have hsum := Cslib.Crypto.Game.succProbability_add_failProbability G
  have hsumR := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hsum
  simp only [NNReal.coe_add, NNReal.coe_one, Cslib.Crypto.Game.coe_succProbability,
    Cslib.Crypto.Game.coe_failProbability] at hsumR
  have hnot_true : ((G.map Bool.not) true).toReal = (G false).toReal := by
    rw [← Cslib.Crypto.Game.coe_succProbability, Cslib.Crypto.Game.succProbability_not,
      Cslib.Crypto.Game.coe_failProbability]
  change ((G.map Bool.not) true).toReal = _
  rw [hnot_true]
  change (G true).toReal = _ at h0
  linarith

/-- Specialization of `pilingUp_dotProduct_eq_one` to the all-ones vector in $\mathbb{F}_2^\ell$:
$\Pr[\sum_{i = 1}^\ell e_i = 1] = \frac{1 - (1 - 2 \varepsilon)^\ell}{2}$. -/
theorem pilingUp_eq (ℓ : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (((vecBernoulliPMF (ZMod 2) (Fin ℓ) ε hε0 hε1).map
      fun e ↦ decide (∑ i : Fin ℓ, e i = 1)) true).toReal =
      (1 - (1 - 2 * ε) ^ ℓ) / 2 := by
  have h1 := pilingUp_dotProduct_eq_one (fun _ : Fin ℓ ↦ (1 : ZMod 2)) hε0 hε1
  have hnorm : hammingNorm (fun _ : Fin ℓ ↦ (1 : ZMod 2)) = ℓ := by
    simp [hammingNorm]
  have hdot : ∀ e : Fin ℓ → ZMod 2,
      dotProduct (fun _ : Fin ℓ ↦ (1 : ZMod 2)) e = ∑ i : Fin ℓ, e i := by
    intro e; simp [dotProduct]
  simpa only [hnorm, hdot] using h1

/-- **Source-Note Counterexample (`3-preliminaries.tex:28`, Lemma 3.3 at $\ell = 1$)**: at
$\ell = 1$ and $\varepsilon = 1 / 8 \in (0, 1)$, $\frac{1 - (1 - 2 \varepsilon)^1}{2} =
\varepsilon = \varepsilon \cdot 1$, so the printed strict inequality $< \varepsilon \ell$ is an
equality at $\ell = 1$ (holding non-strictly for all $\ell \in \mathbb{N}$ and strictly for all
$\ell \ge 2$). -/
theorem pilingUp_counterexample_ell_one :
    ∃ (ℓ : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      1 ≤ ℓ ∧ 0 < ε ∧ ε < 1 ∧
      ¬ ((((vecBernoulliPMF (ZMod 2) (Fin ℓ) ε hε0 hε1).map
          fun e ↦ decide (∑ i : Fin ℓ, e i = 1)) true).toReal < ε * (ℓ : ℝ)) := by
  refine ⟨1, 1 / 8, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
  rw [pilingUp_eq 1 (by norm_num) (by norm_num)]
  norm_num

/-- **Source-Note Counterexample (`3-preliminaries.tex:28`, Lemma 3.3 at $\varepsilon =
1 / 2$)**: at $\ell = 1$ and $\varepsilon = 1 / 2 \in (0, 1)$, $\Pr[e_1 = 1] = 1 / 2 >
1 / 2 - 2^{-4 (1 / 2) \cdot 1 - 1} = 3 / 8$, showing the bound
$< 1 / 2 - 2^{-4 \varepsilon \ell - 1}$ requires $\varepsilon \in (0, 1 / 4)$ (which holds in all
downstream applications where $\varepsilon = o(1)$). -/
theorem pilingUp_counterexample_eps_half :
    ∃ (ℓ : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      1 ≤ ℓ ∧ 0 < ε ∧ ε < 1 ∧
      ¬ ((((vecBernoulliPMF (ZMod 2) (Fin ℓ) ε hε0 hε1).map
          fun e ↦ decide (∑ i : Fin ℓ, e i = 1)) true).toReal <
          1 / 2 - (2 : ℝ) ^ (-4 * ε * (ℓ : ℝ) - 1)) := by
  refine ⟨1, 1 / 2, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
  rw [pilingUp_eq 1 (by norm_num) (by norm_num)]
  norm_num

/-- Non-strict piling-up upper bound: $\frac{1 - (1 - 2 \varepsilon)^\ell}{2} \le \varepsilon \ell$
for all $\varepsilon \in [0, 1]$ and all $\ell \in \mathbb{N}$ (and strictly `< ε * ℓ` for all
`ε ∈ (0, 1)` and `2 ≤ ℓ`). -/
theorem pilingUp_le_mul (ℓ : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 - (1 - 2 * ε) ^ ℓ) / 2 ≤ ε * (ℓ : ℝ) := by
  suffices hpow : 1 - 2 * ε * (ℓ : ℝ) ≤ (1 - 2 * ε) ^ ℓ by linarith
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    push_cast
    by_cases h12 : 0 ≤ 1 - 2 * ε
    · rw [pow_succ]
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · simp
      · by_cases hbase : 0 ≤ 1 - 2 * ε * (ℓ : ℝ)
        · have hmul := mul_le_mul_of_nonneg_right ih h12
          nlinarith [sq_nonneg ε, (Nat.cast_pos.mpr hℓ : (0 : ℝ) < ℓ)]
        · have hpos_r : 0 ≤ (1 - 2 * ε) ^ ℓ * (1 - 2 * ε) :=
            mul_nonneg (pow_nonneg h12 ℓ) h12
          linarith
    · -- `1 - 2 * ε < 0`, i.e. `1 / 2 < ε ≤ 1`
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
      · simp
      · have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
        have habs : |1 - 2 * ε| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hpow_abs : |(1 - 2 * ε) ^ (ℓ + 1)| ≤ 1 := by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) habs
        have hpow_ge : -1 ≤ (1 - 2 * ε) ^ (ℓ + 1) := (abs_le.mp hpow_abs).1
        nlinarith

/-- Strict piling-up upper bound `< ε * ℓ` for all `ε ∈ (0, 1)` and `2 ≤ ℓ`. -/
theorem pilingUp_lt_mul {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (1 - (1 - 2 * ε) ^ ℓ) / 2 < ε * (ℓ : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  clear hℓ
  suffices hpow : 1 - 2 * ε * ((m + 2 : ℕ) : ℝ) < (1 - 2 * ε) ^ (m + 2) by linarith
  by_cases h12 : 0 < 1 - 2 * ε
  · induction m with
    | zero =>
      push_cast
      nlinarith [sq_pos_of_pos hε0]
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ]
      have hmul := mul_lt_mul_of_pos_right ih h12
      push_cast at hmul ⊢
      nlinarith [sq_pos_of_pos hε0]
  · have habs : |1 - 2 * ε| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hpow_abs : |(1 - 2 * ε) ^ (m + 2)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) habs (by omega)
    have hpow_gt : -1 < (1 - 2 * ε) ^ (m + 2) := (abs_lt.mp hpow_abs).1
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    nlinarith

/-- **Repaired Piling-Up Bound (`lem:piling-up`, `3-preliminaries.tex:26-29`)**: for all
$\varepsilon \in (0, 1 / 4)$ and $\ell \ge 1$,
$\frac{1 - (1 - 2 \varepsilon)^\ell}{2} < \frac{1}{2} - 2^{-4 \varepsilon \ell - 1}$ (and for
$\ell \ge 2$, $< \min\left(\varepsilon \ell, \frac{1}{2} - 2^{-4 \varepsilon \ell - 1}\right)$). -/
theorem pilingUp_lt_half_sub_rpow {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (1 - (1 - 2 * ε) ^ ℓ) / 2 < 1 / 2 - (2 : ℝ) ^ (-4 * ε * (ℓ : ℝ) - 1) := by
  -- Equivalent to `(2 : ℝ) ^ (-4 * ε * ℓ) < (1 - 2 * ε) ^ ℓ`!
  have h2_sub :
      (2 : ℝ) ^ (-4 * ε * (ℓ : ℝ) - 1) = ((2 : ℝ) ^ (-4 * ε * (ℓ : ℝ))) / 2 := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one]
    ring
  rw [h2_sub]
  suffices hpow : (2 : ℝ) ^ (-4 * ε * (ℓ : ℝ)) < (1 - 2 * ε) ^ ℓ by linarith
  -- Show `(2 : ℝ) ^ (-4 * ε) < 1 - 2 * ε` by strict convexity of `exp` between `0` and `-log 2`!
  have hstep : (2 : ℝ) ^ (-4 * ε) < 1 - 2 * ε := by
    let a : ℝ := 1 - 4 * ε
    let b : ℝ := 4 * ε
    have ha : 0 < a := by dsimp [a]; linarith
    have hb : 0 < b := by dsimp [b]; linarith
    have hab : a + b = 1 := by dsimp [a, b]; ring
    have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
      (neg_ne_zero.mpr (Real.log_pos (by norm_num)).ne').symm ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
    have hlhs : Real.exp (b * -Real.log 2) = (2 : ℝ) ^ (-4 * ε) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      dsimp [b]
      ring
    have hrhs : a + b * (2 : ℝ)⁻¹ = 1 - 2 * ε := by dsimp [a, b]; ring
    rwa [hlhs, hrhs] at hconv
  have hrpow_eq : (2 : ℝ) ^ (-4 * ε * (ℓ : ℝ)) = ((2 : ℝ) ^ (-4 * ε)) ^ ℓ := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-4 * ε)) ℓ,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hrpow_eq]
  exact pow_lt_pow_left₀ hstep (by positivity) (by omega)

/-! ### Lemma 3.4 (`lem:chernoff-bound`) — Counterexample and Multiplicative Chernoff Bounds -/

/-- **Source-Note Counterexample (`3-preliminaries.tex:34-37`, Lemma 3.4)**: at $n = 1$,
$\varepsilon = 1 / 10$, and $\kappa = 5 > 1$, an i.i.d. Bernoulli random variable $X_1 \sim
\mathrm{Ber}(1 / 10)$ has $\Pr[X_1 > (1 + \kappa) \varepsilon n] = \Pr[X_1 > 3 / 5] = 1 / 10 >
e^{-5} = e^{-2 \kappa^2 \varepsilon n}$, because the literal exponent $-2 \kappa^2 \varepsilon n$
omits the denominator $2 + \kappa$ of the multiplicative Chernoff bound. -/
theorem chernoff_literal_counterexample :
    ∃ (n : ℕ) (ε κ : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      1 ≤ n ∧ 0 < ε ∧ ε < 1 ∧ 1 < κ ∧
      ¬ (((vecBernoulliPMF (ZMod 2) (Fin n) ε hε0 hε1).toOuterMeasure
          {e | (1 + κ) * ε * (n : ℝ) < (hammingNorm e : ℝ)}).toReal ≤
          Real.exp (-2 * κ ^ 2 * ε * (n : ℝ))) := by
  refine ⟨1, 1 / 10, 5, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num,
    ?_⟩
  rw [not_le]
  -- At `n = 1`, `hammingNorm e > 3 / 5 ↔ e = fun _ ↦ 1`, which has probability `1 / 10`!
  have hprob :
      ((vecBernoulliPMF (ZMod 2) (Fin 1) (1 / 10) (by norm_num) (by norm_num)).toOuterMeasure
        {e | (1 + (5 : ℝ)) * (1 / 10) * (1 : ℕ) < (hammingNorm e : ℝ)}).toReal = 1 / 10 := by
    rw [PMF.toOuterMeasure_apply_fintype]
    have hset :
        ({e : Fin 1 → ZMod 2 | (1 + (5 : ℝ)) * (1 / 10) * (1 : ℕ) < (hammingNorm e : ℝ)}) =
          {fun _ ↦ 1} := by
      ext e
      simp only [Set.mem_ofPred, Set.mem_singleton_iff]
      constructor
      · intro hgt
        have hnorm1 : 1 ≤ hammingNorm e := by
          by_contra h0
          have hz : hammingNorm e = 0 := by omega
          rw [hz] at hgt
          norm_num at hgt
        ext i
        fin_cases i
        have he0 : e 0 ≠ 0 := by
          intro hz
          have : hammingNorm e = 0 := by
            simp only [hammingNorm, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
              Finset.mem_univ, forall_true_left, not_not]
            intro j; fin_cases j; exact hz
          omega
        rcases zmod2_eq_zero_or_one (e 0) with h | h
        · exact absurd h he0
        · exact h
      · rintro rfl
        have : hammingNorm (fun _ : Fin 1 ↦ (1 : ZMod 2)) = 1 := by decide
        rw [this]
        norm_num
    rw [hset, Finset.sum_eq_single (fun _ : Fin 1 ↦ (1 : ZMod 2))]
    · have h1 : (1 : ZMod 2) ≠ 0 := by decide
      simp [vecBernoulliPMF_apply, fieldBernoulliPMF_apply, h1]
      norm_num
    · intro e _ hne
      simp [hne]
    · simp
  rw [hprob]
  -- Need `Real.exp (-5) < 1 / 10`, i.e., `10 < Real.exp 5` (`2 ^ 5 = 32 > 10` and `e > 2`!)
  have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp5_gt32 : (32 : ℝ) < Real.exp 5 := by
    have hpow : (2 : ℝ) ^ (5 : ℕ) < (Real.exp 1) ^ (5 : ℕ) :=
      pow_lt_pow_left₀ hexp1_gt2 (by norm_num) (by decide)
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one, show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num]
      at hpow
  have hexp_neg5 : Real.exp (-2 * (5 : ℝ) ^ 2 * (1 / 10) * (1 : ℕ)) = (Real.exp 5)⁻¹ := by
    rw [show -2 * (5 : ℝ) ^ 2 * (1 / 10) * (1 : ℕ) = -(5 : ℝ) by norm_num, Real.exp_neg]
  rw [hexp_neg5]
  exact (inv_lt_comm₀ (Real.exp_pos 5) (by norm_num)).mpr (by linarith)

/-- Bridge identifying `vecBernoulliPMF F (Fin n) ε` with `Cslib.Probability.PMF.pi`. -/
theorem vecBernoulliPMF_eq_pi {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    vecBernoulliPMF F (Fin n) ε hε0 hε1 =
      Cslib.Probability.PMF.pi (fun _ : Fin n ↦ fieldBernoulliPMF F ε hε0 hε1) := by
  ext e
  simp [Cslib.Probability.PMF.pi_apply]

/-- **Sharp Entropic Multiplicative Chernoff Bound (`lem:chernoff-bound` repair 1)**: for
independent binary random variables $X_i \sim \mathrm{Ber}(\varepsilon_i)$ with mean
$\sum_{i = 1}^n \varepsilon_i \le \mu$ and any $\kappa \ge 0$,
$\Pr[\sum_{i = 1}^n X_i \ge (1 + \kappa) \mu] \le \exp(\mu (\kappa - (1 + \kappa) \ln(1 +
\kappa)))$. -/
theorem chernoff_entropic_le {n : ℕ} (p : Fin n → PMF (ZMod 2))
    {μ κ : ℝ} (hμ : ∑ i : Fin n, (p i 1).toReal ≤ μ) (hκ : 0 ≤ κ) :
    (((Cslib.Probability.PMF.pi p).toOuterMeasure
      {e | (1 + κ) * μ ≤ (hammingNorm e : ℝ)}).toReal) ≤
      Real.exp (μ * (κ - (1 + κ) * Real.log (1 + κ))) := by
  let score : Fin n → ZMod 2 → ℝ := fun _ a ↦ if a ≠ 0 then 1 else 0
  have hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro i a _
    dsimp [score]
    split_ifs <;> constructor <;> norm_num
  have hmean : (∑ i : Fin n, ∑ a : ZMod 2, (p i a).toReal * score i a) ≤ μ := by
    have heq : ∀ i : Fin n,
        (∑ a : ZMod 2, (p i a).toReal * score i a) = (p i 1).toReal := by
      intro i
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp [score]
    simpa [heq] using hμ
  have hnorm_eq : ∀ e : Fin n → ZMod 2,
      (hammingNorm e : ℝ) = ∑ i : Fin n, score i (e i) := by
    intro e
    simp [hammingNorm, Finset.card_filter, score]
  simpa only [hnorm_eq] using
    Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log p score hscore hmean hκ

/-- **Multiplicative Chernoff Bound (`lem:chernoff-bound` repair 2)**: for independent binary
random variables $X_i \sim \mathrm{Ber}(\varepsilon_i)$ with mean
$\sum_{i = 1}^n \varepsilon_i \le \varepsilon n$ and any $\kappa \ge 0$,
$\Pr[\sum_{i = 1}^n X_i \ge (1 + \kappa) \varepsilon n] \le
\exp\left(-\frac{\kappa^2}{2 + \kappa} \varepsilon n\right)$. -/
theorem chernoff_multiplicative_le {n : ℕ} (p : Fin n → PMF (ZMod 2))
    {ε κ : ℝ} (hμ : ∑ i : Fin n, (p i 1).toReal ≤ ε * (n : ℝ)) (hκ : 0 ≤ κ) :
    (((Cslib.Probability.PMF.pi p).toOuterMeasure
      {e | (1 + κ) * (ε * (n : ℝ)) ≤ (hammingNorm e : ℝ)}).toReal) ≤
      Real.exp (-(κ ^ 2 * (ε * (n : ℝ)) / (2 + κ))) := by
  let score : Fin n → ZMod 2 → ℝ := fun _ a ↦ if a ≠ 0 then 1 else 0
  have hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro i a _
    dsimp [score]
    split_ifs <;> constructor <;> norm_num
  have hmean : (∑ i : Fin n, ∑ a : ZMod 2, (p i a).toReal * score i a) ≤ ε * (n : ℝ) := by
    have heq : ∀ i : Fin n,
        (∑ a : ZMod 2, (p i a).toReal * score i a) = (p i 1).toReal := by
      intro i
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
      simp [score]
    simpa [heq] using hμ
  have hnorm_eq : ∀ e : Fin n → ZMod 2,
      (hammingNorm e : ℝ) = ∑ i : Fin n, score i (e i) := by
    intro e
    simp [hammingNorm, Finset.card_filter, score]
  simpa only [hnorm_eq] using
    Cslib.Probability.PMF.pi_sum_ge_one_add_mul p score hscore hmean hκ

/-! ### Equation (1) (`eqn:binomial-approx`) & Lemma 3.5 (`lem:hamming-ball-sizes`) -/

/-- **Equation (1) (`eqn:binomial-approx`, `3-preliminaries.tex:40-42`)**: for all $1 \le k \le n$,
$(n / k)^k \le \binom{n}{k} \le (e n / k)^k$. -/
theorem binomial_approx_bounds {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) ∧
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  constructor
  · -- Lower bound `(n / k) ^ k ≤ n.choose k` by induction on `k` (quantifying over `n ≥ k`)
    induction k generalizing n with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · have hpred : k ≤ n - 1 := by omega
        have hih := ih hkpos hpred
        -- `n.choose (k + 1) * (k + 1) = n * (n - 1).choose k`
        have hchoose_id : (n - 1).choose k * n = n.choose (k + 1) * (k + 1) := by
          rcases n with _ | n'
          · omega
          · have h1 := Nat.choose_succ_succ n' k
            have h2 := Nat.choose_succ_right_eq n' k
            have hk_le_n' : k ≤ n' := by omega
            calc
              n'.choose k * (n' + 1)
                  = n'.choose k * (k + 1 + (n' - k)) := by congr 1; omega
              _ = n'.choose k * (k + 1) + n'.choose k * (n' - k) := by ring
              _ = n'.choose k * (k + 1) + n'.choose (k + 1) * (k + 1) := by rw [← h2]
              _ = (n'.choose k + n'.choose (k + 1)) * (k + 1) := by ring
              _ = (n' + 1).choose (k + 1) * (k + 1) := by rw [← h1]
        have hchooseR :
            (n.choose (k + 1) : ℝ) = ((n : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((n - 1).choose k : ℝ) := by
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          apply mul_right_cancel₀ hk1_pos.ne'
          rw [mul_assoc, mul_comm (((n - 1).choose k : ℝ)), ← mul_assoc,
            div_mul_cancel₀ _ hk1_pos.ne']
          exact_mod_cast hchoose_id.symm.trans (Nat.mul_comm _ _)
        have hratio_le :
            (n : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (k : ℝ) := by
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ hk1_pos hk_pos, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_add,
            Nat.cast_one]
          have hknR : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          push_cast at hknR
          nlinarith
        rw [hchooseR, pow_succ']
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (pow_le_pow_left₀ (by positivity) hratio_le k).trans hih
  · -- Upper bound `n.choose k ≤ (e * n / k) ^ k`:
    -- `(k / n) ^ k * n.choose k ≤ (1 + k / n) ^ n ≤ exp k`!
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hk1.trans hkn)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hterm :
        (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k ≤ (1 + (k : ℝ) / (n : ℝ)) ^ n := by
      rw [add_comm, add_pow]
      have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hsingle := Finset.single_le_sum
        (f := fun m ↦ ((k : ℝ) / (n : ℝ)) ^ m * 1 ^ (n - m) * (n.choose m : ℝ))
        (fun m _ ↦ by positivity) hmem
      simpa [mul_comm] using hsingle
    have hexp : (1 + (k : ℝ) / (n : ℝ)) ^ n ≤ Real.exp (k : ℝ) := by
      calc
        (1 + (k : ℝ) / (n : ℝ)) ^ n
            ≤ (Real.exp ((k : ℝ) / (n : ℝ))) ^ n :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp ((k : ℝ) / (n : ℝ))]) n
        _ = Real.exp ((n : ℝ) * ((k : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
        _ = Real.exp (k : ℝ) := by rw [mul_div_cancel₀ _ hn_pos.ne']
    have hcomb := hterm.trans hexp
    have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexpk, div_pow] at hcomb
    have hkn_pow_pos : 0 < ((k : ℝ) ^ k) / ((n : ℝ) ^ k) := by positivity
    rw [show (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k =
      (Real.exp 1) ^ k / (((k : ℝ) ^ k) / ((n : ℝ) ^ k)) by
      rw [div_pow, mul_pow]
      field_simp [hn_pos.ne', hk_pos.ne']]
    rwa [le_div_iff₀ hkn_pow_pos]

/-- Cardinality of `hammingSphereZero n w` is `n.choose w`. -/
theorem card_hammingSphereZero_eq_choose (n w : ℕ) :
    (hammingSphereZero n w).card = n.choose w := by
  refine Finset.card_bij (fun x _ ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0)
    (fun x hx ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by simpa only [hammingNorm] using mem_hammingSphereZero.mp hx⟩)
    (fun x₁ _ x₂ _ heq ↦ ?_)
    (fun S hS ↦ ?_) |>.trans (by simp [Finset.card_powersetCard])
  · ext i
    have hmem := Finset.ext_iff.mp heq i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases zmod2_eq_zero_or_one (x₁ i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (x₂ i) with h2 | h2 <;>
      simp_all
  · refine ⟨fun i ↦ if i ∈ S then 1 else 0, ?_, ?_⟩
    · rw [mem_hammingSphereZero]
      have hf : (Finset.univ.filter fun i : Fin n ↦ (if i ∈ S then (1 : ZMod 2) else 0) ≠ 0) =
        S := by
        ext i; simp
      change (Finset.univ.filter _).card = w
      rw [hf]
      exact (Finset.mem_powersetCard.mp hS).2
    · ext i; simp

/-- Cardinality of `hammingBallLe n w` is `∑ t ∈ range (w + 1), n.choose t`. -/
theorem card_hammingBallLe_eq_sum (n w : ℕ) :
    (hammingBallLe n w).card = ∑ t ∈ Finset.range (w + 1), n.choose t := by
  have hpart :
      hammingBallLe n w = (Finset.range (w + 1)).biUnion (fun t ↦ hammingSphereZero n t) := by
    ext x
    simp only [mem_hammingBallLe, Finset.mem_biUnion, Finset.mem_range, mem_hammingSphereZero]
    exact ⟨fun h ↦ ⟨hammingNorm x, Nat.lt_succ_of_le h, rfl⟩, fun ⟨t, ht, heq⟩ ↦ by omega⟩
  rw [hpart, Finset.card_biUnion (fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
    hne ((mem_hammingSphereZero.mp h1).symm.trans (mem_hammingSphereZero.mp h2)))]
  exact Finset.sum_congr rfl fun t _ ↦ card_hammingSphereZero_eq_choose n t

/-- Cardinality of `regularHammingBall w b` is `b ^ w` (`3-preliminaries.tex:56`). -/
theorem card_regularHammingBall_eq_pow (w b : ℕ) :
    (regularHammingBall w b).card = b ^ w := by
  let unitVecs : Type := {u : Fin b → ZMod 2 // hammingNorm u = 1}
  have hunit_card : Fintype.card unitVecs = b := by
    have heq : Fintype.card unitVecs = (hammingSphereZero b 1).card := by
      let eSphere : unitVecs ≃ {u // u ∈ hammingSphereZero b 1} :=
        { toFun := fun ⟨u, hu⟩ ↦ ⟨u, mem_hammingSphereZero.mpr hu⟩
          invFun := fun ⟨u, hu⟩ ↦ ⟨u, mem_hammingSphereZero.mp hu⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact (Fintype.card_congr eSphere).trans (Fintype.card_coe (hammingSphereZero b 1))
    rw [heq, card_hammingSphereZero_eq_choose, Nat.choose_one_right]
  let blockEquiv : {x // x ∈ regularHammingBall w b} ≃ (Fin w → unitVecs) :=
    { toFun := fun ⟨x, hx⟩ i ↦
        ⟨fun j ↦ x (finProdFinEquiv (i, j)), (mem_regularHammingBall.mp hx) i⟩
      invFun := fun f ↦
        ⟨fun idx ↦ (f (finProdFinEquiv.symm idx).1).1 (finProdFinEquiv.symm idx).2, by
          rw [mem_regularHammingBall]
          intro i
          simpa using (f i).2⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        apply Subtype.ext
        dsimp only
        ext idx
        exact congrArg x (finProdFinEquiv.apply_symm_apply idx)
      right_inv := fun f ↦ by
        ext i j
        change (f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1).1
          (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = (f i).1 j
        simp }
  have hcard := Fintype.card_congr blockEquiv
  rw [← Fintype.card_coe]
  simpa [Fintype.card_fun, Fintype.card_fin, hunit_card] using hcard

/-- **Source-Note Counterexample (`3-preliminaries.tex:55-58`, Lemma 3.5 at $w = 1$)**: at
$w = 1, b = 4$ ($n = 4$, so $w = 1 < 4 / 3 = n / 3$), $|\mathcal{B}_{\mathrm{reg}}(4, 1)| = 4 =
\binom{4}{1} = |\mathcal{B}(4, 1)|$, so the printed strict inequality
$|\mathcal{B}_{\mathrm{reg}}(n, w)| < |\mathcal{B}(n, w)|$ is an equality at $w = 1$ (holding
strictly for all $2 \le w < n / 3$). -/
theorem hamming_ball_sizes_counterexample_w_one :
    1 < (4 : ℝ) / 3 ∧
    (regularHammingBall 1 4).card = (hammingSphereZero (1 * 4) 1).card := by
  refine ⟨by norm_num, ?_⟩
  rw [card_regularHammingBall_eq_pow, card_hammingSphereZero_eq_choose]
  decide

/-- Strict regular-vs-sphere inequality for all $w \ge 2$ and $b \ge 2$:
$|\mathcal{B}_{\mathrm{reg}}(w b, w)| = b^w < \binom{w b}{w} = |\mathcal{B}(w b, w)|$. -/
theorem card_regularHammingBall_lt_hammingSphereZero {w b : ℕ} (hw : 2 ≤ w) (hb : 2 ≤ b) :
    (regularHammingBall w b).card < (hammingSphereZero (w * b) w).card := by
  have hsub : regularHammingBall w b ⊆ hammingSphereZero (w * b) w := by
    intro x hx
    rw [mem_regularHammingBall] at hx
    rw [mem_hammingSphereZero]
    -- Sum Hamming weights across the `w` blocks via `finProdFinEquiv`
    have hsum :
        hammingNorm x =
          ∑ i : Fin w, hammingNorm (fun j : Fin b ↦ x (finProdFinEquiv (i, j))) := by
      simp only [hammingNorm, Finset.card_filter]
      rw [← Equiv.sum_comp finProdFinEquiv (fun idx ↦ if x idx ≠ 0 then 1 else 0),
        Fintype.sum_prod_type]
    rw [hsum, Finset.sum_congr rfl fun i _ ↦ hx i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  refine Finset.card_lt_card ⟨hsub, fun hrev ↦ ?_⟩
  -- Construct `y ∈ hammingSphereZero (w * b) w` putting TWO ones in block `0` and ZERO ones in
  -- block `1`!
  let y : Fin (w * b) → ZMod 2 := fun idx ↦
    let p := finProdFinEquiv.symm idx
    if (p.1.1 = 0 ∧ (p.2.1 = 0 ∨ p.2.1 = 1)) ∨ (2 ≤ p.1.1 ∧ p.2.1 = 0) then 1 else 0
  have hite_ne : ∀ P [Decidable P], ((if P then (1 : ZMod 2) else 0) ≠ 0) ↔ P :=
    fun P _ ↦ by split_ifs with h <;> simp [h]
  have hy_sphere : y ∈ hammingSphereZero (w * b) w := by
    rw [mem_hammingSphereZero]
    have hsum :
        hammingNorm y =
          ∑ i : Fin w, hammingNorm (fun j : Fin b ↦ y (finProdFinEquiv (i, j))) := by
      simp only [hammingNorm, Finset.card_filter]
      rw [← Equiv.sum_comp finProdFinEquiv (fun idx ↦ if y idx ≠ 0 then 1 else 0),
        Fintype.sum_prod_type]
    rw [hsum]
    have hblock0 : hammingNorm (fun j : Fin b ↦ y (finProdFinEquiv (⟨0, by omega⟩, j))) = 2 := by
      have hfilt :
          (Finset.univ.filter fun j : Fin b ↦
            y (finProdFinEquiv (⟨0, by omega⟩, j)) ≠ 0) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, y, Equiv.symm_apply_apply, hite_ne, Fin.ext_iff]
        omega
      change (Finset.univ.filter _).card = 2
      rw [hfilt, Finset.card_pair (by simp)]
    have hblock1 : hammingNorm (fun j : Fin b ↦ y (finProdFinEquiv (⟨1, by omega⟩, j))) = 0 := by
      simp only [hammingNorm, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_univ, forall_true_left, y, Equiv.symm_apply_apply, hite_ne]
      intro j
      omega
    have hblock_ge2 : ∀ i : Fin w, 2 ≤ i.1 →
        hammingNorm (fun j : Fin b ↦ y (finProdFinEquiv (i, j))) = 1 := by
      intro i hi
      have hfilt :
          (Finset.univ.filter fun j : Fin b ↦ y (finProdFinEquiv (i, j)) ≠ 0) =
            {⟨0, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, y,
          Equiv.symm_apply_apply, hite_ne, Fin.ext_iff]
        omega
      change (Finset.univ.filter _).card = 1
      rw [hfilt, Finset.card_singleton]
    let i₀ : Fin w := ⟨0, by omega⟩
    let i₁ : Fin w := ⟨1, by omega⟩
    have hi₁ : i₁ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨by simp [i₀, i₁], Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hi₁]
    rw [hblock0, hblock1]
    have hrest :
        (∑ i ∈ (Finset.univ.erase i₀).erase i₁,
          hammingNorm (fun j : Fin b ↦ y (finProdFinEquiv (i, j)))) =
        ∑ _i ∈ (Finset.univ.erase i₀).erase i₁, 1 := by
      refine Finset.sum_congr rfl fun i hi ↦ hblock_ge2 i ?_
      have hne1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hne0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hv1 : i.1 ≠ 1 := fun h ↦ hne1 (Fin.ext h)
      have hv0 : i.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      omega
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem hi₁,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    omega
  have hy_not_reg : y ∉ regularHammingBall w b := by
    rw [mem_regularHammingBall]
    intro hall
    have h1 := hall ⟨1, by omega⟩
    have h0 : hammingNorm (fun j : Fin b ↦ y (finProdFinEquiv (⟨1, by omega⟩, j))) = 0 := by
      simp only [hammingNorm, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Finset.mem_univ, forall_true_left, y, Equiv.symm_apply_apply, hite_ne]
      intro j
      omega
    omega
  exact hy_not_reg (hrev hy_sphere)

/-- **Lemma 3.5 (`lem:hamming-ball-sizes`, `3-preliminaries.tex:54`)**: for all $1 \le w$ and
$3 w < n$ ($w < n / 3$), $\binom{n}{w} < |\mathcal{B}_{\le}(n, w)| < 2 \binom{n}{w}$. -/
theorem hammingBallLe_card_in_Ioo {n w : ℕ} (hw1 : 1 ≤ w) (hw3 : 3 * w < n) :
    n.choose w < (hammingBallLe n w).card ∧
    (hammingBallLe n w).card < 2 * n.choose w := by
  rw [card_hammingBallLe_eq_sum]
  constructor
  · rw [Finset.sum_range_succ]
    have h0 : 1 ≤ ∑ t ∈ Finset.range w, n.choose t := by
      obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
      rw [Finset.sum_range_succ', Nat.choose_zero_right]
      omega
    omega
  · -- By induction on `w` (`3 * w < n`): `∑_{t ≤ w} n.choose t < 2 * n.choose w`!
    clear hw1
    induction w with
    | zero => simp
    | succ w ih =>
      rw [Finset.sum_range_succ]
      have hw3' : 3 * w < n := by omega
      have hsum_lt := ih hw3'
      -- Key step (`3-preliminaries.tex:62`): `2 * n.choose w ≤ n.choose (w + 1)` when `3 * (w + 1)
      -- < n`!
      have hstep : 2 * n.choose w ≤ n.choose (w + 1) := by
        have hid : n.choose (w + 1) * (w + 1) = n.choose w * (n - w) :=
          Nat.choose_succ_right_eq n w
        have hgt : 2 * (w + 1) ≤ n - w := by omega
        have hmul : 2 * n.choose w * (w + 1) ≤ n.choose (w + 1) * (w + 1) := by
          calc
            2 * n.choose w * (w + 1)
                = n.choose w * (2 * (w + 1)) := by ring
            _ ≤ n.choose w * (n - w) := Nat.mul_le_mul_left _ hgt
            _ = n.choose (w + 1) * (w + 1) := hid.symm
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      omega

/-- **Lemma 3.5 (`lem:hamming-ball-sizes`, `3-preliminaries.tex:58`)**: for all $1 \le w$ and
$3 w < n$, $|\mathcal{B}_{\le}(n, w)| < 2^{w \log_2(e n / w) + 1}$. -/
theorem card_hammingBallLe_lt_two_rpow {n w : ℕ} (hw1 : 1 ≤ w) (hw3 : 3 * w < n) :
    ((hammingBallLe n w).card : ℝ) <
      (2 : ℝ) ^ ((w : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (w : ℝ)) + 1) := by
  obtain ⟨-, hlt2⟩ := hammingBallLe_card_in_Ioo hw1 hw3
  obtain ⟨-, hchoose_le⟩ := binomial_approx_bounds hw1 (by omega : w ≤ n)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_pos : 0 < Real.exp 1 * (n : ℝ) / (w : ℝ) := by positivity
  have hrhs :
      (2 : ℝ) ^ ((w : ℝ) * Real.logb 2 (Real.exp 1 * (n : ℝ) / (w : ℝ)) + 1) =
        2 * (Real.exp 1 * (n : ℝ) / (w : ℝ)) ^ w := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm,
      mul_comm (w : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hbase_pos, Real.rpow_natCast]
  rw [hrhs]
  have hlt2R : ((hammingBallLe n w).card : ℝ) < 2 * (n.choose w : ℝ) := by exact_mod_cast hlt2
  linarith

/-! ### Definition 3.6 & Equations (2)–(3): Binary Decomposition, Sparsification & Gadget Matrix -/

private lemma nat_eq_sum_testBit_lt {s k : ℕ} (hk : k < 2 ^ s) :
    k = ∑ i ∈ Finset.range s, if k.testBit i then 2 ^ i else 0 := by
  induction s generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    subst this
    simp
  | succ s ih =>
    rw [Finset.sum_range_succ']
    have hdiv : k / 2 < 2 ^ s := by
      rw [pow_succ'] at hk
      omega
    have hrec := ih hdiv
    have hbit0 : (if k.testBit 0 then 2 ^ 0 else 0) = k % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
    have hshift :
        (∑ i ∈ Finset.range s, if k.testBit (i + 1) then 2 ^ (i + 1) else 0) =
          2 * ∑ i ∈ Finset.range s, if (k / 2).testBit i then 2 ^ i else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [hbit0, hshift, ← hrec]
    omega

private lemma testBit_sum_two_pow {s : ℕ} (f : Fin s → Bool) (r : Fin s) :
    (∑ i : Fin s, if f i then 2 ^ i.1 else 0).testBit r.1 = f r := by
  -- Induction on `s`
  induction s with
  | zero => exact r.elim0
  | succ s ih =>
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · -- `r = 0`: the tail sum is divisible by `2`!
      simp only [Fin.val_zero, Nat.testBit_zero]
      have hdiv2 :
          ((if f 0 then 2 ^ 0 else 0) +
            ∑ i : Fin s, if f i.succ then 2 ^ (i.succ).1 else 0) % 2 =
          if f 0 then 1 else 0 := by
        have heven :
            (∑ i : Fin s, if f i.succ then 2 ^ (i.succ).1 else 0) =
              2 * ∑ i : Fin s, if f i.succ then 2 ^ i.1 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Fin.val_succ, pow_succ']
          split_ifs <;> ring
        rw [heven]
        cases f 0 <;> simp [Nat.add_mul_mod_self_left]
      rw [hdiv2]
      cases f 0 <;> rfl
    · -- `r = r'.succ`: divide by `2`!
      rw [Fin.val_succ, Nat.testBit_succ]
      have hdiv :
          ((if f 0 then 2 ^ (0 : Fin (s + 1)).1 else 0) +
            ∑ i : Fin s, if f i.succ then 2 ^ (i.succ).1 else 0) / 2 =
          ∑ i : Fin s, if f i.succ then 2 ^ i.1 else 0 := by
        have heven :
            (∑ i : Fin s, if f i.succ then 2 ^ (i.succ).1 else 0) =
              2 * ∑ i : Fin s, if f i.succ then 2 ^ i.1 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Fin.val_succ, pow_succ']
          split_ifs <;> ring
        rw [heven]
        cases f 0
        · simp
        · simp; omega
      rw [hdiv]
      exact ih (fun i ↦ f i.succ) r'

/-- `binDecompInv s` is a left inverse to `binDecomp s`. -/
@[simp] theorem binDecompInv_binDecomp (s : ℕ) (k : Fin (2 ^ s)) :
    binDecompInv s (binDecomp s k) = k := by
  ext
  simp only [binDecompInv_val, binDecomp_apply]
  have h1 :
      (∑ i : Fin s, if (if k.1.testBit i.1 then (1 : ZMod 2) else 0) = 1 then 2 ^ i.1 else 0) =
      ∑ i ∈ Finset.range s, if k.1.testBit i then 2 ^ i else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if k.1.testBit i then 2 ^ i else 0) s]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases k.1.testBit i.1 <;> simp
  rw [h1, ← nat_eq_sum_testBit_lt k.2]

/-- `binDecomp s` is a right inverse to `binDecompInv s`. -/
@[simp] theorem binDecomp_binDecompInv (s : ℕ) (v : Fin s → ZMod 2) :
    binDecomp s (binDecompInv s v) = v := by
  ext r
  simp only [binDecomp_apply, binDecompInv_val]
  have htest := testBit_sum_two_pow (fun i ↦ decide (v i = 1)) r
  simp only [decide_eq_true_eq] at htest
  rw [htest]
  rcases zmod2_eq_zero_or_one (v r) with h | h <;> simp [h]

/-- Single-block gadget inversion: `gadgetBlock s *ᵥ indicatorVec s v = v`. -/
@[simp] theorem gadgetBlock_mulVec_indicatorVec (s : ℕ) (v : Fin s → ZMod 2) :
    gadgetBlock s *ᵥ indicatorVec s v = v := by
  ext r
  simp only [Matrix.mulVec, dotProduct, gadgetBlock_apply, indicatorVec_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact congrFun (binDecomp_binDecompInv s v) r

/-- **Equation (2) (`eqn:gadget-inversion`, `3-preliminaries.tex:76-78`)**: exact gadget inversion
$\mathbf{G}_{w \cdot 2^s, w} \cdot \mathrm{spfy}_{w \cdot 2^s, w}(x) = x$. -/
@[simp] theorem gadgetMatrix_mulVec_sparsify (w s : ℕ) (x : Fin (w * s) → ZMod 2) :
    gadgetMatrix w s *ᵥ sparsify w s x = x := by
  ext row
  rcases hrow : finProdFinEquiv.symm row with ⟨i, r⟩
  have hrow' : row = finProdFinEquiv (i, r) := ((Equiv.eq_symm_apply _).mp hrow.symm).symm
  subst hrow'
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [gadgetMatrix_apply_prod, sparsify_apply_prod, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    exact congrFun (gadgetBlock_mulVec_indicatorVec s (fun r' ↦ x (finProdFinEquiv (i, r')))) r
  · intro i' _ hne
    simp [hne.symm]
  · simp

/-- Padded gadget inversion (`eqn:gadget-inversion` for arbitrary sample counts $m \ge w \cdot
2^s$): `gadgetMatrixInto m w s hw *ᵥ sparsifyInto m w s hw x = x`. -/
@[simp] theorem gadgetMatrixInto_mulVec_sparsifyInto {m w s : ℕ} (hw : w * 2 ^ s ≤ m)
    (x : Fin (w * s) → ZMod 2) :
    gadgetMatrixInto m w s hw *ᵥ sparsifyInto m w s hw x = x := by
  ext row
  simp only [Matrix.mulVec, dotProduct, gadgetMatrixInto_apply, sparsifyInto_apply]
  -- Split `Fin m` into `col.1 < w * 2 ^ s` and `col.1 ≥ w * 2 ^ s`
  have hsum :
      (∑ col : Fin m,
        (if h : col.1 < w * 2 ^ s then gadgetMatrix w s row ⟨col.1, h⟩ else 0) *
          (if h : col.1 < w * 2 ^ s then sparsify w s x ⟨col.1, h⟩ else 0)) =
      ∑ j : Fin (w * 2 ^ s), gadgetMatrix w s row j * sparsify w s x j := by
    let emb : Fin (w * 2 ^ s) ↪ Fin m := Fin.castLEEmb hw
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [emb, Fin.castLEEmb_apply, Fin.val_castLE, dite_eq_left j.2, Fin.eta]
    · intro col _ hnot
      have hge : ¬ col.1 < w * 2 ^ s := fun hlt ↦
        hnot (Finset.mem_map.mpr ⟨⟨col.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hge]
  rw [hsum]
  exact congrFun (gadgetMatrix_mulVec_sparsify w s x) row

/-- Associativity of vector-matrix multiplication with `dotProduct`:
`(u ᵥ* M) ⬝ᵥ z = u ⬝ᵥ (M *ᵥ z)`. -/
theorem vecMul_dotProduct_eq {R : Type*} [Semiring R] {r c : ℕ}
    (u : Fin r → R) (M : Matrix (Fin r) (Fin c) R) (z : Fin c → R) :
    dotProduct (u ᵥ* M) z = dotProduct u (M *ᵥ z) := by
  simp only [dotProduct, Matrix.vecMul, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- **Equation (3) (`eqn:gadget-inner-product`, `3-preliminaries.tex:80-82`)**:
$\langle x, y \rangle = \langle x, \mathbf{G} \cdot \mathrm{spfy}(y) \rangle =
\langle \mathbf{G}^\top \cdot x, \mathrm{spfy}(y) \rangle$ (both exact and padded). -/
theorem dotProduct_eq_transpose_gadgetMatrix_sparsify (w s : ℕ)
    (x y : Fin (w * s) → ZMod 2) :
    dotProduct x y = dotProduct x (gadgetMatrix w s *ᵥ sparsify w s y) ∧
    dotProduct x y = dotProduct ((gadgetMatrix w s)ᵀ *ᵥ x) (sparsify w s y) := by
  refine ⟨by rw [gadgetMatrix_mulVec_sparsify], ?_⟩
  rw [Matrix.mulVec_transpose, vecMul_dotProduct_eq,
    gadgetMatrix_mulVec_sparsify]

theorem dotProduct_eq_transpose_gadgetMatrixInto_sparsifyInto {m w s : ℕ} (hw : w * 2 ^ s ≤ m)
    (x y : Fin (w * s) → ZMod 2) :
    dotProduct x y =
      dotProduct ((gadgetMatrixInto m w s hw)ᵀ *ᵥ x) (sparsifyInto m w s hw y) := by
  rw [Matrix.mulVec_transpose, vecMul_dotProduct_eq,
    gadgetMatrixInto_mulVec_sparsifyInto]

/-- `sparsify w s x` always lies in `regularHammingBall w (2 ^ s)` and has exact Hamming weight
`w`. -/
theorem sparsify_mem_regularHammingBall (w s : ℕ) (x : Fin (w * s) → ZMod 2) :
    sparsify w s x ∈ regularHammingBall w (2 ^ s) := by
  rw [mem_regularHammingBall]
  intro i
  simp only [sparsify_apply_prod, indicatorVec_apply]
  have hfilt :
      (Finset.univ.filter fun j : Fin (2 ^ s) ↦
        (if j = binDecompInv s (fun r ↦ x (finProdFinEquiv (i, r))) then (1 : ZMod 2) else 0) ≠
          0) =
      {binDecompInv s (fun r ↦ x (finProdFinEquiv (i, r)))} := by
    ext j
    simp
  change (Finset.univ.filter _).card = 1
  rw [hfilt, Finset.card_singleton]

/-- Both `sparsify w s x` and `sparsifyInto m w s hw x` have exact Hamming weight `w`. -/
@[simp] theorem hammingNorm_sparsify (w s : ℕ) (x : Fin (w * s) → ZMod 2) :
    hammingNorm (sparsify w s x) = w := by
  have hmem := sparsify_mem_regularHammingBall w s x
  rw [mem_regularHammingBall] at hmem
  simp only [hammingNorm, Finset.card_filter]
  rw [← Equiv.sum_comp finProdFinEquiv
    (fun idx ↦ if sparsify w s x idx ≠ 0 then 1 else 0), Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun i _ ↦ by simpa only [hammingNorm, Finset.card_filter] using hmem i]
  simp

@[simp] theorem hammingNorm_sparsifyInto {m w s : ℕ} (hw : w * 2 ^ s ≤ m)
    (x : Fin (w * s) → ZMod 2) :
    hammingNorm (sparsifyInto m w s hw x) = w := by
  let emb : Fin (w * 2 ^ s) ↪ Fin m := Fin.castLEEmb hw
  have hmap :
      (Finset.univ.filter fun idx : Fin m ↦ sparsifyInto m w s hw x idx ≠ 0) =
        (Finset.univ.filter fun j : Fin (w * 2 ^ s) ↦ sparsify w s x j ≠ 0).map emb := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, sparsifyInto_apply,
      emb,
      Fin.castLEEmb_apply]
    constructor
    · intro hne
      by_cases hlt : idx.1 < w * 2 ^ s
      · refine ⟨⟨idx.1, hlt⟩, ?_, Fin.ext rfl⟩
        simpa [hlt] using hne
      · simp [hlt] at hne
    · rintro ⟨j, hj, rfl⟩
      simpa [j.2] using hj
  change (Finset.univ.filter _).card = w
  rw [hmap, Finset.card_map]
  exact hammingNorm_sparsify w s x

/-- Injectivity of `sparsifyInto` (followed immediately from left-inversion by
`gadgetMatrixInto`). -/
theorem sparsifyInto_injective {m w s : ℕ} (hw : w * 2 ^ s ≤ m) :
    Function.Injective (sparsifyInto m w s hw) := by
  intro x₁ x₂ hx
  rw [← gadgetMatrixInto_mulVec_sparsifyInto hw x₁, hx,
    gadgetMatrixInto_mulVec_sparsifyInto hw x₂]

/-- Polynomial De Morgan Boolean circuit complexity of `sparsifyInto m w s hw`: each of the `m`
output coordinates tests at most `s` bits of the input `x`, costing at most
`25 * (m * (2 * s + 2))` gates! -/
theorem complexity_sparsifyInto_le {m w s : ℕ} (hw : w * 2 ^ s ≤ m) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (fun (xBits : Fin (w * s) → Bool) ↦
        vecBitsEquiv m (sparsifyInto m w s hw ((vecBitsEquiv (w * s)).symm xBits))) ≤
      m * (2 * s + 2) := by
  -- Use `Cslib.Circuits.Synthesis.all_literal` directly in `Boolean.interpretation`!
  let coordFn (idx : Fin m) : (Fin (w * s) → Bool) → Bool := fun xBits ↦
    vecBitsEquiv m (sparsifyInto m w s hw ((vecBitsEquiv (w * s)).symm xBits)) idx
  refine (Cslib.Circuits.complexity_pi_le coordFn).trans ?_
  have hcoord : ∀ idx : Fin m,
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (coordFn idx)) ≤ 2 * s + 2 := by
    intro idx
    by_cases hlt : idx.1 < w * 2 ^ s
    · set p := finProdFinEquiv.symm ⟨idx.1, hlt⟩
      let lits : List (((Fin (w * s) → Bool) → Bool) × Bool) :=
        (List.finRange s).map fun r ↦
          ((fun xBits : Fin (w * s) → Bool ↦ xBits (finProdFinEquiv (p.1, r))),
            p.2.1.testBit r.1)
      have hlits_in : ∀ l ∈ lits, l.1 ∈ Cslib.Circuits.inputs (w * s) := by
        intro l hl
        obtain ⟨r, -, rfl⟩ := List.mem_map.mp hl
        exact ⟨finProdFinEquiv (p.1, r), rfl⟩
      have hlen : lits.length = s := by simp [lits]
      have hall :
          Cslib.Circuits.Synthesis Cslib.Circuits.Boolean.interpretation
            (Cslib.Circuits.inputs (w * s))
            {fun xBits : Fin (w * s) → Bool ↦ lits.all fun l ↦ decide (l.1 xBits = l.2)} _ :=
        Cslib.Circuits.Synthesis.all_literal hlits_in
      have heq :
          (fun xBits : Fin (w * s) → Bool ↦ lits.all fun l ↦ decide (l.1 xBits = l.2)) =
            coordFn idx := by
        funext xBits
        simp only [lits, List.all_map, Function.comp_def, coordFn, vecBitsEquiv_apply,
          sparsifyInto_apply, hlt, ↓reduceDIte]
        rw [← finProdFinEquiv.apply_symm_apply ⟨idx.1, hlt⟩, sparsify_apply_prod,
          indicatorVec_apply]
        simp only [vecBitsEquiv_symm_apply]
        change ((List.finRange s).all fun x ↦
            decide (xBits (finProdFinEquiv (p.1, x)) = p.2.1.testBit x.1)) =
          Cslib.BitString.bitEquiv
            (if p.2 = binDecompInv s
              (fun r ↦ Cslib.BitString.bitEquiv.symm (xBits (finProdFinEquiv (p.1, r))))
             then 1 else 0)
        by_cases hj : p.2 = binDecompInv s
            (fun r ↦ Cslib.BitString.bitEquiv.symm (xBits (finProdFinEquiv (p.1, r))))
        · rw [ite_eq_left hj]
          have h1 : Cslib.BitString.bitEquiv (1 : ZMod 2) = true := by decide
          rw [h1, List.all_eq_true]
          intro r _
          rw [decide_eq_true_eq]
          have hbd := congrFun (binDecomp_binDecompInv s
            (fun r' ↦ Cslib.BitString.bitEquiv.symm (xBits (finProdFinEquiv (p.1, r'))))) r
          rw [← hj] at hbd
          simp only [binDecomp_apply] at hbd
          cases hxb : xBits (finProdFinEquiv (p.1, r)) <;>
            cases htb : p.2.1.testBit r.1 <;>
            simp [hxb, htb] at hbd ⊢
        · rw [ite_eq_right hj]
          have h0 : Cslib.BitString.bitEquiv (0 : ZMod 2) = false := by decide
          rw [h0, Bool.eq_false_iff]
          intro hall_eq
          rw [List.all_eq_true] at hall_eq
          apply hj
          rw [← binDecompInv_binDecomp s p.2]
          congr 1
          ext r
          simp only [binDecomp_apply]
          have hr := decide_eq_true_eq.mp (hall_eq r (List.mem_finRange r))
          rw [← hr]
          cases xBits (finProdFinEquiv (p.1, r)) <;> rfl
      rw [heq, hlen] at hall
      obtain ⟨c, hc, hsize⟩ := hall.exists_circuit
      exact (Cslib.Circuits.complexity_le_of_computes c hc).trans (hsize.trans (by omega))
    · have hfalse : ∀ xBits, coordFn idx xBits = false := by
        intro xBits
        simp only [coordFn, vecBitsEquiv_apply, sparsifyInto_apply, hlt, ↓reduceDIte]
        decide
      have hsyn :
          Cslib.Circuits.Synthesis Cslib.Circuits.Boolean.interpretation
            (Cslib.Circuits.inputs (w * s)) {coordFn idx} _ :=
        Cslib.Circuits.Synthesis.of_forall_eq_const
          (s := Cslib.Circuits.inputs (w * s)) false hfalse
      obtain ⟨c, hc, hsize⟩ := hsyn.exists_circuit
      have hsz1 : c.size ≤ 1 := hsize.trans (by decide)
      exact (Cslib.Circuits.complexity_le_of_computes c hc).trans (hsz1.trans (by omega))
  calc
    (∑ idx : Fin m, Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (coordFn idx)))
        ≤ ∑ _idx : Fin m, (2 * s + 2) := Finset.sum_le_sum fun idx _ ↦ hcoord idx
    _ = m * (2 * s + 2) := by simp

/-! ### Lemmas 3.9–3.11: Entropy Approximation,
  Random Gilbert–Varshamov & Asymptotically Good Codes -/

/-- **Lemma 3.9 (`lem:entropy-approx`, `3-preliminaries.tex:98-100`)**: for every
$\delta \in (0, 1)$, $\delta \log_2(1 / \delta) < H(\delta) < \delta \log_2(4 / \delta)$. -/
theorem binEntropyBase2_mem_Ioo {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ * Real.logb 2 (1 / δ) < binEntropyBase2 δ ∧
    binEntropyBase2 δ < δ * Real.logb 2 (4 / δ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1mδ_pos : 0 < 1 - δ := by linarith
  rw [binEntropyBase2_eq, Real.qaryEntropyBase_def, Real.qaryEntropy_two, Nat.cast_ofNat,
    Real.logb, Real.logb]
  constructor
  · rw [mul_div_assoc', div_lt_div_iff_of_pos_right hlog2_pos]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
      one_div, Real.log_inv]
    dsimp only
    have hlog_neg : Real.log (1 - δ) < 0 := Real.log_neg h1mδ_pos (by linarith)
    have hpos_term : 0 < -(1 - δ) * Real.log (1 - δ) :=
      mul_pos_of_neg_of_neg (by linarith) hlog_neg
    linarith
  · rw [mul_div_assoc', div_lt_div_iff_of_pos_right hlog2_pos]
    have hub := Cslib.binEntropy_le_mul_log_exp_one_div hδ0 hδ1
    have hexp_lt4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hlog_lt : Real.log (Real.exp 1 / δ) < Real.log (4 / δ) :=
      Real.log_lt_log (by positivity) (div_lt_div_of_pos_right hexp_lt4 hδ0)
    exact hub.trans_lt (mul_lt_mul_of_pos_left hlog_lt hδ0)

/-- **Lemma 3.10 — Generator Form (`lem:G-V`, `3-preliminaries.tex:102-104`)**: over any finite
field $F$ of size $q = |F|$, for $\delta \in (0, 1 - q^{-1})$, $\varepsilon \in (0, 1 -
H_q(\delta))$, and $k = \lfloor (1 - H_q(\delta) - \varepsilon) n \rfloor$, a uniformly random
matrix $G \in F^{k \times n}$ has all nonzero codewords $u G$ ($u \neq 0$) of Hamming weight at
least $\delta n$ except with probability at most $q^{-\varepsilon n}$. -/
theorem gilbertVarshamov_random_generator
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 - (Fintype.card F : ℝ)⁻¹)
    (_hε0 : 0 < ε) (hε1 : ε < 1 - qaryEntropyBaseQ (Fintype.card F) δ) :
    let q := Fintype.card F
    let k := ⌊(1 - qaryEntropyBaseQ q δ - ε) * (n : ℝ)⌋₊
    ((PMF.uniformOfFintype (Matrix (Fin k) (Fin n) F)).toOuterMeasure
      {G | ∃ u : Fin k → F, u ≠ 0 ∧ (hammingNorm (u ᵥ* G) : ℝ) < δ * (n : ℝ)}).toReal ≤
      (q : ℝ) ^ (-ε * (n : ℝ)) := by
  dsimp only
  have hk_le :
      (⌊(1 - qaryEntropyBaseQ (Fintype.card F) δ - ε) * (n : ℝ)⌋₊ : ℝ) ≤
        (1 - qaryEntropyBaseQ (Fintype.card F) δ - ε) * (n : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
  exact InformationTheory.prob_random_generator_minWeight_lt_le hδ0.le hδ1.le hk_le

/-- **Lemma 3.10 — Parity-Check Form (`lem:G-V`, `3-preliminaries.tex:105-106`)**: over any finite
field $F$ of size $q = |F|$, for $\delta \in (0, 1 - q^{-1})$, $\varepsilon \in (0, 1 -
H_q(\delta))$, and $\ell = \lceil (H_q(\delta) + \varepsilon) n \rceil$, a uniformly random matrix
$H \in F^{\ell \times n}$ fails to have dual distance at least $\lceil \delta n \rceil$ with
probability at most $q^{-\varepsilon n}$. -/
theorem gilbertVarshamov_random_parityCheck
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 - (Fintype.card F : ℝ)⁻¹)
    (_hε0 : 0 < ε) (_hε1 : ε < 1 - qaryEntropyBaseQ (Fintype.card F) δ) :
    let q := Fintype.card F
    let ℓ := ⌈(qaryEntropyBaseQ q δ + ε) * (n : ℝ)⌉₊
    ((PMF.uniformOfFintype (Matrix (Fin ℓ) (Fin n) F)).toOuterMeasure
      {H | ¬ InformationTheory.HasDualDistanceAtLeast H ⌈δ * (n : ℝ)⌉₊}).toReal ≤
      (q : ℝ) ^ (-ε * (n : ℝ)) := by
  dsimp only
  exact InformationTheory.prob_random_parityCheck_not_hasDualDistanceAtLeast_le
    hδ0 hδ1.le (Nat.le_ceil _)

/-- **Lemma 3.11 (`lem:asymp-good-codes`, `3-preliminaries.tex:108-110`)**: there exist constants
$0 < \delta < 1 / 2$, $0 < \rho \le 1$, and a polynomial $p \in \mathbb{N}[X]$ such that for every
message dimension $k \ge 1$, there exists a binary linear generator matrix $G \in \mathbb{F}_2^{k
\times L}$ of rate $k / L \ge \rho$ (hence $L \le \lceil k / \rho \rceil$, polynomial in $k$) with
a size-$p(L)$ De Morgan Boolean circuit $\delta$-bounded-distance decoder. -/
theorem exists_asymptoticallyGood_binary_linear_codes :
    ∃ (δ ρ : ℝ) (p : Polynomial ℕ),
      0 < δ ∧ δ < 1 / 2 ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ k : ℕ, 1 ≤ k →
        ∃ (L : ℕ) (G : Matrix (Fin k) (Fin L) (ZMod 2))
          (dec : (Fin L → ZMod 2) → (Fin k → ZMod 2)),
          k ≤ L ∧ ρ * (L : ℝ) ≤ (k : ℝ) ∧
          InformationTheory.HasPolyCircuitDecoder G dec δ (p.eval L) :=
  InformationTheory.exists_asymptotically_good_binary_code_circuit

end Papers.arxiv_2402_03633

end
