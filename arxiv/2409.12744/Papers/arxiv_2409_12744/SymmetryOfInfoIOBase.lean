module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.KolmogorovBridges
public import Papers.arxiv_2409_12744.OptimalCoding
public import Papers.arxiv_2409_12744.RKSimulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Section 4 (Part 1a): Predicates, Coding → SoI, and Gadgets for `t:OWF-io`

* `IOAvgCoding`, `IOAvgEfficientCoding`, `IOAvgSoI`: exact infinitely-often average-case
  conditional coding, efficient conditional coding, and symmetry of information for `rK^t`.
* `lemma_optimalCodingIO_KVersion` (`optimal coding-io K-version`, `sec_SoI.tex:28`).
* `lemma_avgCodingToSoI_io` (`l:avg-coding-soi-io`, `sec_SoI.tex:22`).
* Shared polynomial/bitstring/probability gadgets (`exists_poly_ge_log_shift`, `prob_union_bad_le`,
  `findLe`, `unpadTrue`, `le_eval_sampleBoundedIndex`) reused by `SymmetryOfInfoIO` and
  `SymmetryOfInfo`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString Filter
  Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Predicate definitions for `t:OWF-io` (`main.tex:177`) -/

/-- Item 3 of `t:OWF-io` (`i:OWF-io-Coding`, `main.tex:188`): infinitely-often average-case
conditional coding for `rK^t`. -/
@[expose] def IOAvgCoding : Prop :=
  ∀ {D : ℕ → PMF (List Bool × List Bool)}, PolySamplablePair D →
    ∀ q : Polynomial ℕ, (∀ n, 0 < q.eval n) →
      ∃ p : Polynomial ℕ, (∀ n, 2 ≤ p.eval n) ∧
        ∃ᶠ n in atTop,
          1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
            (((D n).map fun xy =>
              decide (condRK (p.eval n) xy.1 xy.2 ≠ ⊤ ∧
                ((condRK (p.eval n) xy.1 xy.2).toNat : ℝ) ≤
                  -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
                    Real.logb 2 ((p.eval n : ℕ) : ℝ))) true).toReal

/-- Item 4 of `t:OWF-io` (`i:OWF-io-efficient`, `main.tex:196`): infinitely-often average-case
efficient conditional coding for `rK^t` with a uniform strict PPT program encoder `ProgEnc`. -/
@[expose] def IOAvgEfficientCoding : Prop :=
  ∀ {D : ℕ → PMF (List Bool × List Bool)}, PolySamplablePair D →
    ∀ q : Polynomial ℕ, (∀ n, 0 < q.eval n) →
      ∃ (p : Polynomial ℕ) (ProgEnc : (List Bool × List Bool) × ℕ → ProbComp (List Bool)),
        (∀ n, 2 ≤ p.eval n) ∧
        IsPPTOn (encPair (encPair encBits encBits) encUnary) encBits ProgEnc ∧
        ∃ᶠ n in atTop,
          1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
            (((D n).map fun xy =>
              decide (condRK (p.eval n) xy.1 xy.2 ≠ ⊤ ∧
                ((condRK (p.eval n) xy.1 xy.2).toNat : ℝ) ≤
                  -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
                    Real.logb 2 ((p.eval n : ℕ) : ℝ))) true).toReal ∧
          1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
            (((D n).bind fun xy =>
              (ProbComp.eval (ProgEnc (xy, n))).map fun π =>
                decide ((π.length : ℝ) ≤
                  -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
                    Real.logb 2 ((p.eval n : ℕ) : ℝ) ∧
                  2 / 3 ≤ randProb π xy.2 (p.eval n) xy.1)) true).toReal

/-- Item 2 of `t:OWF-io` (`i:OWF-io-SoI`, `main.tex:183`): infinitely-often average-case symmetry
of information for `rK^t`. -/
@[expose] def IOAvgSoI : Prop :=
  ∀ {D : ℕ → PMF (List Bool × List Bool)}, PolySamplablePair D →
    ∀ q : Polynomial ℕ, (∀ n, 0 < q.eval n) →
      ∃ p : Polynomial ℕ, (∀ n, 2 ≤ p.eval n) ∧
        ∃ᶠ n in atTop, ∀ t : ℕ, p.eval n ≤ t →
          1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
            (((D n).map fun xy =>
              decide (condRK t xy.1 xy.2 ≠ ⊤ ∧
                rk t (encPair encBits encBits xy) ≠ ⊤ ∧
                rk t xy.2 ≠ ⊤ ∧
                ((condRK t xy.1 xy.2).toNat : ℝ) ≤
                  ((rk t (encPair encBits encBits xy)).toNat : ℝ) -
                    ((rk t xy.2).toNat : ℝ) + Real.logb 2 (t : ℝ))) true).toReal

/-! ### Reusable probability & polynomial-bounding helpers -/

theorem exists_poly_ge_log_shift (c_n c_q : ℕ) (q : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, (∀ n, 2 ≤ p.eval n) ∧
      ∀ n, (c_n : ℝ) * (Nat.clog 2 (n + 2) : ℝ) + Real.logb 2 ((q.eval n : ℕ) : ℝ) +
          (c_q : ℝ) ≤ Real.logb 2 ((p.eval n : ℕ) : ℝ) := by
  let p : Polynomial ℕ :=
    (Polynomial.C 2 ^ (c_n + c_q + 2)) * (Polynomial.X + Polynomial.C 2) ^ c_n *
      (q + Polynomial.C 1)
  refine ⟨p, fun n => ?_, fun n => ?_⟩
  · have h2 : 1 ≤ (n + 2) ^ c_n := Nat.one_le_pow _ _ (by omega)
    have h3 : 2 ≤ 2 ^ (c_n + c_q + 2) :=
      (by norm_num : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
    simp only [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    calc 2 ≤ 2 ^ (c_n + c_q + 2) := h3
      _ ≤ 2 ^ (c_n + c_q + 2) * (n + 2) ^ c_n := Nat.le_mul_of_pos_right _ h2
      _ ≤ 2 ^ (c_n + c_q + 2) * (n + 2) ^ c_n * (q.eval n + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · have hnat : 2 ^ (c_n + c_q) * (n + 2) ^ c_n * max (q.eval n) 1 ≤ p.eval n := by
      have hpow1 : 2 ^ (c_n + c_q) ≤ 2 ^ (c_n + c_q + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hmax : max (q.eval n) 1 ≤ q.eval n + 1 := by omega
      simp only [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      exact Nat.mul_le_mul (Nat.mul_le_mul hpow1 le_rfl) hmax
    have hlog_n : (Nat.clog 2 (n + 2) : ℝ) ≤ Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1 := by
      rcases Nat.eq_zero_or_pos (Nat.clog 2 (n + 2)) with hc | hc
      · rw [hc]; simp only [Nat.cast_zero]
        have h1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
        linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1]
      · have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 :=
          Nat.lt_of_not_le fun h => by
            have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h
            omega
        have hlt_r : ((2 : ℝ) ^ (Nat.clog 2 (n + 2) - 1)) < ((n + 2 : ℕ) : ℝ) := by
          exact_mod_cast hlt
        have hl := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hlt_r
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
          Nat.cast_sub hc, Nat.cast_one] at hl
        linarith
    have hpow_r : (2 : ℝ) ^ ((c_n : ℝ) * (Nat.clog 2 (n + 2) : ℝ) +
          Real.logb 2 ((q.eval n : ℕ) : ℝ) + (c_q : ℝ)) ≤ ((p.eval n : ℕ) : ℝ) := by
      by_cases hq0 : q.eval n = 0
      · have hthis : Real.logb 2 ((q.eval n : ℕ) : ℝ) = 0 := by simp [hq0]
        rw [hthis, add_zero]
        calc (2 : ℝ) ^ ((c_n : ℝ) * (Nat.clog 2 (n + 2) : ℝ) + (c_q : ℝ))
            ≤ (2 : ℝ) ^ ((c_n : ℝ) * (Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1) + (c_q : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              nlinarith [show (0 : ℝ) ≤ c_n from Nat.cast_nonneg _]
          _ = (2 : ℝ) ^ (c_n + c_q : ℕ) * ((2 : ℝ) ^ Real.logb 2 ((n + 2 : ℕ) : ℝ)) ^ c_n := by
              rw [show (c_n : ℝ) * (Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1) + (c_q : ℝ) =
                ((c_n + c_q : ℕ) : ℝ) + Real.logb 2 ((n + 2 : ℕ) : ℝ) * (c_n : ℝ) by
                  push_cast; ring]
              rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_mul (by norm_num),
                Real.rpow_natCast]
          _ = (2 : ℝ) ^ (c_n + c_q : ℕ) * ((n + 2 : ℕ) : ℝ) ^ c_n := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
          _ ≤ (2 : ℝ) ^ (c_n + c_q : ℕ) * ((n + 2 : ℕ) : ℝ) ^ c_n *
                ((max (q.eval n) 1 : ℕ) : ℝ) := by
              have h1 : (1 : ℝ) ≤ (max (q.eval n) 1 : ℕ) := by exact_mod_cast le_max_right _ _
              nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (c_n + c_q : ℕ) * ((n + 2 : ℕ) : ℝ) ^ c_n by
                positivity]
          _ ≤ ((p.eval n : ℕ) : ℝ) := by exact_mod_cast hnat
      · have hq_pos : (0 : ℝ) < (q.eval n : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
        calc (2 : ℝ) ^ ((c_n : ℝ) * (Nat.clog 2 (n + 2) : ℝ) +
              Real.logb 2 ((q.eval n : ℕ) : ℝ) + (c_q : ℝ))
            ≤ (2 : ℝ) ^ ((c_n : ℝ) * (Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1) +
                Real.logb 2 ((q.eval n : ℕ) : ℝ) + (c_q : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              nlinarith [show (0 : ℝ) ≤ c_n from Nat.cast_nonneg _]
          _ = ((2 : ℝ) ^ (c_n + c_q : ℕ) * ((2 : ℝ) ^ Real.logb 2 ((n + 2 : ℕ) : ℝ)) ^ c_n) *
                (2 : ℝ) ^ Real.logb 2 ((q.eval n : ℕ) : ℝ) := by
              rw [show (c_n : ℝ) * (Real.logb 2 ((n + 2 : ℕ) : ℝ) + 1) +
                  Real.logb 2 ((q.eval n : ℕ) : ℝ) + (c_q : ℝ) =
                  (((c_n + c_q : ℕ) : ℝ) + Real.logb 2 ((n + 2 : ℕ) : ℝ) * (c_n : ℝ)) +
                    Real.logb 2 ((q.eval n : ℕ) : ℝ) by push_cast; ring]
              rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_natCast,
                Real.rpow_mul (by norm_num), Real.rpow_natCast]
          _ = (2 : ℝ) ^ (c_n + c_q : ℕ) * ((n + 2 : ℕ) : ℝ) ^ c_n * ((q.eval n : ℕ) : ℝ) := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
                Real.rpow_logb (by norm_num) (by norm_num) hq_pos]
          _ ≤ (2 : ℝ) ^ (c_n + c_q : ℕ) * ((n + 2 : ℕ) : ℝ) ^ c_n *
                ((max (q.eval n) 1 : ℕ) : ℝ) := by
              gcongr; exact_mod_cast le_max_left (q.eval n) 1
          _ ≤ ((p.eval n : ℕ) : ℝ) := by exact_mod_cast hnat
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hpow_r
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog

theorem prob_union_bad_le {α : Type*} (D : PMF α) (P₁ P₂ : α → Prop)
    [DecidablePred P₁] [DecidablePred P₂] {e₁ e₂ : ℝ}
    (h1 : 1 - e₁ ≤ ((D.map fun x => decide (P₁ x)) true).toReal)
    (h2 : 1 - e₂ ≤ ((D.map fun x => decide (P₂ x)) true).toReal) :
    1 - (e₁ + e₂) ≤ ((D.map fun x => decide (P₁ x ∧ P₂ x)) true).toReal := by
  have henn : (D.map fun x => decide (¬ (P₁ x ∧ P₂ x))) true ≤
      (D.map fun x => decide (¬ P₁ x)) true + (D.map fun x => decide (¬ P₂ x)) true := by
    simp_rw [PMF.map_apply]
    rw [← tsum_add]
    refine tsum_le_tsum fun x => ?_
    by_cases hp1 : P₁ x <;> by_cases hp2 : P₂ x <;> simp [hp1, hp2]
  have hcomp : ∀ (Q : α → Prop) [DecidablePred Q],
      ((D.map fun x => decide (¬ Q x)) true).toReal =
        1 - ((D.map fun x => decide (Q x)) true).toReal := by
    intro Q _
    have hc := Probability.PMF.map_not_true D fun x => decide (Q x)
    have hc' : (D.map fun x => decide (¬ Q x)) = (D.map fun x => !decide (Q x)) :=
      congrArg D.map (funext fun _ => decide_not)
    rw [hc', hc, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) henn
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    hcomp (fun x => P₁ x ∧ P₂ x), hcomp P₁, hcomp P₂] at hto
  linarith

/-! ### Lemma `optimal coding-io K-version` (`sec_SoI.tex:28`) -/

/-- **Lemma (`optimal coding-io K-version`, `sec_SoI.tex:28`)**:
assuming `IOAvgCoding`, for every `PolySamplablePair D` and positive polynomial `q`, there exists
a polynomial `p` (`≥ 2`) such that for infinitely many `n`,
`Pr_{(x, y) ~ D_n}[rK^{p(n)}(x | y) ≤ K(x | y) + log₂ p(n)] ≥ 1 - 1 / q(n)`. -/
theorem lemma_optimalCodingIO_KVersion (hCoding : IOAvgCoding)
    {D : ℕ → PMF (List Bool × List Bool)} (hD : PolySamplablePair D)
    {q : Polynomial ℕ} (hq : ∀ n, 0 < q.eval n) :
    ∃ p : Polynomial ℕ, (∀ n, 2 ≤ p.eval n) ∧
      ∃ᶠ n in atTop,
        1 - 1 / ((q.eval n : ℕ) : ℝ) ≤
          (((D n).map fun xy =>
            decide (condRK (p.eval n) xy.1 xy.2 ≠ ⊤ ∧
              ((condRK (p.eval n) xy.1 xy.2).toNat : ℝ) ≤
                ((condKPlain xy.1 xy.2).toNat : ℝ) +
                  Real.logb 2 ((p.eval n : ℕ) : ℝ))) true).toReal := by
  classical
  let q2 : Polynomial ℕ := Polynomial.C 2 * q
  have hq2 : ∀ n, 0 < q2.eval n := fun n => by
    simp only [q2, Polynomial.eval_mul, Polynomial.eval_C]; have := hq n; omega
  obtain ⟨p', hp'_ge, hfreq⟩ := hCoding hD q2 hq2
  obtain ⟨b, hb⟩ := incompressible_condKPlain_joint
  obtain ⟨pLog, hpLog_ge, hpLog_spec⟩ :=
    exists_poly_ge_log_shift b 2 (Polynomial.C 2 * q)
  let p : Polynomial ℕ := p' * pLog
  refine ⟨p, fun n => by
    have h1 := hp'_ge n; have h2 := hpLog_ge n
    simp only [p, Polynomial.eval_mul]; nlinarith, ?_⟩
  refine hfreq.mono fun n hn => ?_
  let α : ℝ := (b : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) +
    Real.logb 2 (2 * ((q.eval n : ℕ) : ℝ))
  have h2α : (2 : ℝ) ^ α = ((n + 2 : ℕ) : ℝ) ^ b * (2 * ((q.eval n : ℕ) : ℝ)) := by
    have hq_pos : (0 : ℝ) < (q.eval n : ℕ) := by exact_mod_cast hq n
    rw [show α = Real.logb 2 ((n + 2 : ℕ) : ℝ) * (b : ℝ) +
        Real.logb 2 (2 * ((q.eval n : ℕ) : ℝ)) by dsimp [α]; ring,
      Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hinc := hb n (D n) (hD.support_len n) α
  have hinc_good : 1 - 1 / (2 * ((q.eval n : ℕ) : ℝ)) ≤
      (((D n).map fun xy =>
        decide (-Real.logb 2 (pairCondProb (D n) xy.1 xy.2) ≤
          ((condKPlain xy.1 xy.2).toNat : ℝ) + α)) true).toReal := by
    have hcomp := Probability.PMF.map_not_true (D n) fun xy =>
      decide (((condKPlain xy.1 xy.2).toNat : ℝ) <
        -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) - α)
    have hle : (((D n).map fun xy =>
        decide (((condKPlain xy.1 xy.2).toNat : ℝ) <
          -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) - α)) true).toReal ≤
        1 / (2 * ((q.eval n : ℕ) : ℝ)) := by
      refine hinc.trans (le_of_eq ?_)
      rw [h2α]
      have hn2 : ((n + 2 : ℕ) : ℝ) ^ b ≠ 0 := by positivity
      have hqn : ((q.eval n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hq n).ne'
      field_simp [hn2, hqn]
    have hmap_eq :
        ((D n).map fun xy =>
          decide (-Real.logb 2 (pairCondProb (D n) xy.1 xy.2) ≤
            ((condKPlain xy.1 xy.2).toNat : ℝ) + α)) =
        ((D n).map fun xy =>
          !decide (((condKPlain xy.1 xy.2).toNat : ℝ) <
            -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) - α)) := by
      congr 1
      exact funext fun xy => by
        by_cases h : ((condKPlain xy.1 xy.2).toNat : ℝ) <
            -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) - α
        · simp [h, show ¬ (-Real.logb 2 (pairCondProb (D n) xy.1 xy.2) ≤
            ((condKPlain xy.1 xy.2).toNat : ℝ) + α) by linarith]
        · simp [h, show -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) ≤
            ((condKPlain xy.1 xy.2).toNat : ℝ) + α by linarith]
    rw [hmap_eq, hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    linarith
  have hq2_eq : 1 / ((q2.eval n : ℕ) : ℝ) = 1 / (2 * ((q.eval n : ℕ) : ℝ)) := by
    simp [q2, Polynomial.eval_mul, Nat.cast_mul]
  rw [hq2_eq] at hn
  have hunion := prob_union_bad_le (D n)
    (fun xy => condRK (p'.eval n) xy.1 xy.2 ≠ ⊤ ∧
      ((condRK (p'.eval n) xy.1 xy.2).toNat : ℝ) ≤
        -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) + Real.logb 2 ((p'.eval n : ℕ) : ℝ))
    (fun xy => -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) ≤
      ((condKPlain xy.1 xy.2).toNat : ℝ) + α)
    hn hinc_good
  have hsum_q : 1 / (2 * ((q.eval n : ℕ) : ℝ)) + 1 / (2 * ((q.eval n : ℕ) : ℝ)) =
      1 / ((q.eval n : ℕ) : ℝ) := by
    have hqn : ((q.eval n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hq n).ne'
    field_simp [hqn]; ring
  rw [hsum_q] at hunion
  refine hunion.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (PMF.map_true_mono _ fun xy _ hboth => ?_))
  simp only [decide_eq_true_eq] at hboth ⊢
  rcases hboth with ⟨⟨hne', h1⟩, h2⟩
  have hp_le : p'.eval n ≤ p.eval n := by
    have h2' := hpLog_ge n
    simp only [p, Polynomial.eval_mul]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hrk_anti : condRK (p.eval n) xy.1 xy.2 ≤ condRK (p'.eval n) xy.1 xy.2 :=
    condRKAt_anti_time (2 / 3) xy.1 xy.2 hp_le
  have hne : condRK (p.eval n) xy.1 xy.2 ≠ ⊤ := ne_top_of_le_ne_top hne' hrk_anti
  have htoNat : (condRK (p.eval n) xy.1 xy.2).toNat ≤ (condRK (p'.eval n) xy.1 xy.2).toNat := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne, ENat.natCast_toNat hne']
    exact hrk_anti
  have hα_le : α ≤ Real.logb 2 ((pLog.eval n : ℕ) : ℝ) := by
    have hlog_bd : Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := by
      have h1 : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (n + 2) : ℕ) := by
        exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) (n + 2)
      have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
    have hmul : (b : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤
        (b : ℝ) * (Nat.clog 2 (n + 2) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_bd (Nat.cast_nonneg _)
    have hq_eq : Real.logb 2 (2 * ((q.eval n : ℕ) : ℝ)) =
        Real.logb 2 (((Polynomial.C 2 * q).eval n : ℕ) : ℝ) := by
      simp [Polynomial.eval_mul, Nat.cast_mul]
    have hspec := hpLog_spec n
    dsimp only [α]
    linarith
  have hp_log_eq : Real.logb 2 ((p.eval n : ℕ) : ℝ) =
      Real.logb 2 ((p'.eval n : ℕ) : ℝ) + Real.logb 2 ((pLog.eval n : ℕ) : ℝ) := by
    have hp'_pos : ((p'.eval n : ℕ) : ℝ) ≠ 0 := by have := hp'_ge n; positivity
    have hpLog_pos : ((pLog.eval n : ℕ) : ℝ) ≠ 0 := by have := hpLog_ge n; positivity
    simp only [p, Polynomial.eval_mul, Nat.cast_mul]
    exact Real.logb_mul hp'_pos hpLog_pos
  have htoNat_r : ((condRK (p.eval n) xy.1 xy.2).toNat : ℝ) ≤
      ((condRK (p'.eval n) xy.1 xy.2).toNat : ℝ) := by exact_mod_cast htoNat
  refine ⟨hne, ?_⟩
  linarith

/-! ### Lemma `l:avg-coding-soi-io` (`sec_SoI.tex:22`): Coding → SoI -/

/-- **Lemma (`l:avg-coding-soi-io`, `sec_SoI.tex:22`)**:
infinitely-often average-case conditional coding implies infinitely-often average-case symmetry of
information for `rK^t`. -/
theorem lemma_avgCodingToSoI_io (hCoding : IOAvgCoding) : IOAvgSoI := by
  classical
  intro D hD q hq
  let D' : ℕ → PMF (List Bool × List Bool) := sndZeroPairDist D
  have hD' : PolySamplablePair D' := hD.sndZero
  let E : ℕ → PMF (List Bool × List Bool) := mixPairDist D D'
  have hE : PolySamplablePair E := hD.mix hD'
  let q4 : Polynomial ℕ := Polynomial.C 4 * q
  have hq4 : ∀ n, 0 < q4.eval n := fun n => by
    simp only [q4, Polynomial.eval_mul, Polynomial.eval_C]; have := hq n; omega
  obtain ⟨p', hp'_ge, hfreq⟩ := lemma_optimalCodingIO_KVersion hCoding hE hq4
  obtain ⟨p0, c0, _, _, hzero_bd⟩ := exists_rk_le_condRK_zeroes
  obtain ⟨c_ck, hc_ck⟩ := exists_condKPlain_le_kPlain_add
  obtain ⟨c_soi, hc_soi⟩ := exists_condKPlain_add_kPlain_le_kPlain_pair
  obtain ⟨c_rk, hc_rk⟩ := exists_kPlain_le_rk_add
  obtain ⟨pL, cL, _, hpL_mono, hlen_rk⟩ := exists_condRKAt_le_length_add
  obtain ⟨c0_p0, d0_p0, hp0_bd⟩ := (ComputableInPolyTime.unary_eval p0).polyBounded.exists_le
  let p_rk_y : Polynomial ℕ :=
    Polynomial.C c0_p0 * (p' + Polynomial.C 2 * Polynomial.X + Polynomial.C 2) ^ d0_p0
  let C_shift : ℕ := c0 + c_soi + 3
  let c_const : ℕ := 4 * C_shift + c_ck + c_rk + 4
  obtain ⟨pShift, hpShift_ge, hpShift_spec⟩ :=
    exists_poly_ge_log_shift C_shift c_const (p' ^ (C_shift + 2))
  let pLenY : Polynomial ℕ := pL.comp (Polynomial.X + Polynomial.C 1)
  let pLenPair : Polynomial ℕ := pL.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 2)
  let p : Polynomial ℕ := p' + p_rk_y + pShift + pLenY + pLenPair
  refine ⟨p, fun n => by
    have := hp'_ge n
    simp only [p, Polynomial.eval_add]; omega, ?_⟩
  refine hfreq.mono fun n hn t ht => ?_
  have hq4_eq : 1 / ((q4.eval n : ℕ) : ℝ) = 1 / (4 * ((q.eval n : ℕ) : ℝ)) := by
    simp [q4, Polynomial.eval_mul, Nat.cast_mul]
  rw [hq4_eq] at hn
  let P_cond : List Bool × List Bool → Bool := fun xy =>
    decide (condRK (p'.eval n) xy.1 xy.2 ≠ ⊤ ∧
      ((condRK (p'.eval n) xy.1 xy.2).toNat : ℝ) ≤
        ((condKPlain xy.1 xy.2).toNat : ℝ) + Real.logb 2 ((p'.eval n : ℕ) : ℝ))
  have hE_false : (((E n).map fun xy => decide (P_cond xy = false)) true).toReal ≤
      1 / (4 * ((q.eval n : ℕ) : ℝ)) := by
    have hc := Probability.PMF.map_not_true (E n) P_cond
    have hc' : ((E n).map fun xy => decide (P_cond xy = false)) =
        ((E n).map fun xy => !P_cond xy) := by
      congr 1
    rw [hc', hc, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    linarith
  have heq_mix : (((E n).map fun xy => decide (P_cond xy = false)) true).toReal =
      ((((D n).map fun xy => decide (P_cond xy = false)) true).toReal +
       (((D' n).map fun xy => decide (P_cond xy = false)) true).toReal) / 2 := by
    have hD_false_rel := mixPairDist_map_decide_true D D' n (fun xy => !P_cond xy)
    have h1 : ∀ M : PMF (List Bool × List Bool),
        M.map (fun xy => decide (P_cond xy = false)) = M.map (fun xy => !P_cond xy) := by
      intro M; congr 1
    rw [h1 (E n), h1 (D n), h1 (D' n)]
    exact hD_false_rel
  have h2div : 2 * (1 / (4 * ((q.eval n : ℕ) : ℝ))) = 1 / (2 * ((q.eval n : ℕ) : ℝ)) := by ring
  have hD_fail_le :
      (((D n).map fun xy => decide (P_cond xy = false)) true).toReal ≤
        1 / (2 * ((q.eval n : ℕ) : ℝ)) := by
    have hnn : 0 ≤ (((D' n).map fun xy => decide (P_cond xy = false)) true).toReal :=
      ENNReal.toReal_nonneg
    linarith
  have hD'_fail_le :
      (((D' n).map fun xy => decide (P_cond xy = false)) true).toReal ≤
        1 / (2 * ((q.eval n : ℕ) : ℝ)) := by
    have hnn : 0 ≤ (((D n).map fun xy => decide (P_cond xy = false)) true).toReal :=
      ENNReal.toReal_nonneg
    linarith
  have h1_good : 1 - 1 / (2 * ((q.eval n : ℕ) : ℝ)) ≤
      (((D n).map fun xy => P_cond xy) true).toReal := by
    have hc := Probability.PMF.map_not_true (D n) P_cond
    have hc' : ((D n).map fun xy => decide (P_cond xy = false)) =
        ((D n).map fun xy => !P_cond xy) := by
      congr 1
    rw [hc', hc, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one] at hD_fail_le
    linarith
  have h2_good : 1 - 1 / (2 * ((q.eval n : ℕ) : ℝ)) ≤
      (((D n).map fun xy => P_cond (xy.2, List.replicate n false)) true).toReal := by
    have hc := Probability.PMF.map_not_true (D n) fun xy => P_cond (xy.2, List.replicate n false)
    have hmap_eq : ((D' n).map fun xy => decide (P_cond xy = false)) =
        ((D n).map fun xy => !P_cond (xy.2, List.replicate n false)) := by
      dsimp only [D']
      rw [sndZeroPairDist_eq, PMF.map_comp]
      congr 1
    rw [hmap_eq, hc, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one] at hD'_fail_le
    linarith
  have hunion := prob_union_bad_le (D n)
    (fun xy => xy ∈ (D n).support ∧ P_cond xy = true)
    (fun xy => P_cond (xy.2, List.replicate n false) = true)
    (by
      refine h1_good.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_le_tsum fun xy => ?_
      by_cases hs : xy ∈ (D n).support
      · by_cases hp : P_cond xy = true <;> simp [hs, hp]
      · have h0 : D n xy = 0 := (PMF.apply_eq_zero_iff _ _).mpr hs
        simp [hs, h0])
    (by simpa only [Bool.decide_eq_true] using h2_good)
  have hsum_q : 1 / (2 * ((q.eval n : ℕ) : ℝ)) + 1 / (2 * ((q.eval n : ℕ) : ℝ)) =
      1 / ((q.eval n : ℕ) : ℝ) := by
    have hqn : ((q.eval n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (hq n).ne'
    field_simp [hqn]; ring
  rw [hsum_q] at hunion
  refine hunion.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (PMF.map_true_mono _ fun xy _ hboth => ?_))
  simp only [decide_eq_true_eq] at hboth ⊢
  rcases hboth with ⟨⟨hsupp, hp1⟩, hp2⟩
  simp only [P_cond, decide_eq_true_eq] at hp1 hp2
  rcases hD.support_len n xy hsupp with ⟨hxlen, hylen⟩
  have hp'_le_t : p'.eval n ≤ t := by
    have : p'.eval n ≤ p.eval n := by simp only [p, Polynomial.eval_add]; omega
    exact this.trans ht
  have hp_rky_le_t : p0.eval (p'.eval n + n + n) ≤ t := by
    have h1 : p0.eval (p'.eval n + n + n) ≤
        c0_p0 * ((encUnary (p'.eval n + n + n)).length + 1) ^ d0_p0 :=
      hp0_bd (p'.eval n + n + n)
    have h2 : c0_p0 * ((encUnary (p'.eval n + n + n)).length + 1) ^ d0_p0 ≤ p_rk_y.eval n := by
      simp only [encUnary_apply, List.length_replicate, p_rk_y, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      exact Nat.mul_le_mul_left c0_p0 (Nat.pow_le_pow_left (by omega) d0_p0)
    have h3 : p_rk_y.eval n ≤ p.eval n := by simp only [p, Polynomial.eval_add]; omega
    exact h1.trans (h2.trans (h3.trans ht))
  have hcond_anti : condRK t xy.1 xy.2 ≤ condRK (p'.eval n) xy.1 xy.2 :=
    condRKAt_anti_time (2 / 3) xy.1 xy.2 hp'_le_t
  have hcond_ne : condRK t xy.1 xy.2 ≠ ⊤ := ne_top_of_le_ne_top hp1.1 hcond_anti
  have hcond_toNat : ((condRK t xy.1 xy.2).toNat : ℝ) ≤
      ((condRK (p'.eval n) xy.1 xy.2).toNat : ℝ) := by
    have : (condRK t xy.1 xy.2).toNat ≤ (condRK (p'.eval n) xy.1 xy.2).toNat := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hcond_ne, ENat.natCast_toNat hp1.1]
      exact hcond_anti
    exact_mod_cast this
  have hlenPair : pL.eval ((encPair encBits encBits xy).length + ([] : List Bool).length) ≤ t := by
    have hplen : (encPair encBits encBits xy).length + ([] : List Bool).length ≤ 3 * n + 2 := by
      simp [encPair_apply, length_frame, hxlen, hylen]; omega
    have h1 := hpL_mono hplen
    have h2 : pL.eval (3 * n + 2) ≤ pLenPair.eval n := by
      simp [pLenPair, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X]
    have h3 : pLenPair.eval n ≤ p.eval n := by simp only [p, Polynomial.eval_add]; omega
    exact h1.trans (h2.trans (h3.trans ht))
  have hrkPair_le : rk t (encPair encBits encBits xy) ≤
      ((encPair encBits encBits xy).length + cL : ℕ) :=
    (condRKAt_mono_lam (by norm_num) t _ []).trans (hlen_rk _ [] t hlenPair)
  have hrkPair_ne : rk t (encPair encBits encBits xy) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hrkPair_le
  have hkPair_rk : (kPlain (encPair encBits encBits xy)).toNat ≤
      (rk t (encPair encBits encBits xy)).toNat + c_rk := by
    have h1 := hc_rk (encPair encBits encBits xy) t
    have hne_k := kPlain_ne_top (encPair encBits encBits xy)
    rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat hne_k,
      ENat.natCast_toNat hrkPair_ne]
    exact h1
  have hzero := hzero_bd n (p'.eval n) xy.2 t (by simpa [hylen] using hp_rky_le_t)
  have hrkY_le : rk t xy.2 ≤
      condRK (p'.eval n) xy.2 (List.replicate n false) +
        (c0 * (Nat.clog 2 (p'.eval n + n + 2) + 1) : ℕ) := hzero
  have hrkY_rhs_ne :
      condRK (p'.eval n) xy.2 (List.replicate n false) +
        (c0 * (Nat.clog 2 (p'.eval n + n + 2) + 1) : ℕ) ≠ ⊤ := by
    rw [← ENat.natCast_toNat hp2.1, ← Nat.cast_add]
    exact ENat.natCast_ne_top _
  have hrkY_ne : rk t xy.2 ≠ ⊤ := ne_top_of_le_ne_top hrkY_rhs_ne hrkY_le
  have hrkY_nat : (rk t xy.2).toNat ≤
      (condRK (p'.eval n) xy.2 (List.replicate n false)).toNat +
        c0 * (Nat.clog 2 (p'.eval n + n + 2) + 1) := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat hrkY_ne,
      ENat.natCast_toNat hp2.1]
    exact hrkY_le
  have hck := hc_ck xy.2 (List.replicate n false)
  have hsoi := hc_soi xy.1 xy.2
  have hclog_p'_le : (Nat.clog 2 (p'.eval n + 2) : ℝ) ≤
      Real.logb 2 ((p'.eval n : ℕ) : ℝ) + 2 := by
    rcases Nat.eq_zero_or_pos (Nat.clog 2 (p'.eval n + 2)) with hc | hc
    · rw [hc]; simp only [Nat.cast_zero]
      have h1 : (1 : ℝ) ≤ (p'.eval n : ℕ) := by
        exact_mod_cast (by have := hp'_ge n; omega : 1 ≤ p'.eval n)
      linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1]
    · have hlt : 2 ^ (Nat.clog 2 (p'.eval n + 2) - 1) < p'.eval n + 2 :=
        Nat.lt_of_not_le fun h => by
          have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h
          omega
      have hle2 : 2 ^ (Nat.clog 2 (p'.eval n + 2) - 1) ≤ 2 * p'.eval n := by
        have := hp'_ge n; omega
      have hle2_r : ((2 : ℝ) ^ (Nat.clog 2 (p'.eval n + 2) - 1)) ≤
          2 * ((p'.eval n : ℕ) : ℝ) := by exact_mod_cast hle2
      have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle2_r
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Nat.cast_sub hc, Nat.cast_one,
        Real.logb_mul (by norm_num) (by have := hp'_ge n; positivity),
        Real.logb_self_eq_one (by norm_num)] at hl
      linarith
  have hclog1 : Nat.clog 2 (p'.eval n + n + 2) ≤
      Nat.clog 2 (p'.eval n + 2) + Nat.clog 2 (n + 2) + 1 := by
    have h1 : p'.eval n + n + 2 ≤ 2 * (p'.eval n + 2) * (n + 2) := by
      have h2 : p'.eval n + 2 ≤ (p'.eval n + 2) * (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : n + 2 ≤ (p'.eval n + 2) * (n + 2) := Nat.le_mul_of_pos_left _ (by omega)
      rw [mul_assoc]
      omega
    refine (Nat.clog_mono_right 2 h1).trans ?_
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    rw [add_assoc, pow_add, pow_add, pow_one]
    have hmul := Nat.mul_le_mul (Nat.le_pow_clog (by omega : 1 < 2) (p'.eval n + 2))
      (Nat.le_pow_clog (by omega : 1 < 2) (n + 2))
    nlinarith
  have hclog2 : Nat.clog 2 (xy.1.length + xy.2.length + 2) ≤ Nat.clog 2 (n + 2) + 1 := by
    have h1 : xy.1.length + xy.2.length + 2 ≤ 2 * (n + 2) := by omega
    refine (Nat.clog_mono_right 2 h1).trans ?_
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    rw [add_comm _ 1, pow_add, pow_one]
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by omega : 1 < 2) (n + 2))
  have hshift_bd :
      2 * Real.logb 2 ((p'.eval n : ℕ) : ℝ) +
        (c0 : ℝ) * ((Nat.clog 2 (p'.eval n + n + 2) + 1 : ℕ) : ℝ) +
        (c_soi : ℝ) * ((Nat.clog 2 (xy.1.length + xy.2.length + 2) + 1 : ℕ) : ℝ) +
        ((c_ck : ℝ) + (c_rk : ℝ)) ≤ Real.logb 2 (t : ℝ) := by
    have hlog_shift : Real.logb 2 ((pShift.eval n : ℕ) : ℝ) ≤ Real.logb 2 (t : ℝ) := by
      refine Real.logb_le_logb_of_le (by norm_num) (by have := hpShift_ge n; positivity) (by
        exact_mod_cast (show pShift.eval n ≤ t by
          have : pShift.eval n ≤ p.eval n := by simp only [p, Polynomial.eval_add]; omega
          exact this.trans ht))
    have hlog_pow : Real.logb 2 (((p' ^ (C_shift + 2)).eval n : ℕ) : ℝ) =
        ((C_shift + 2 : ℕ) : ℝ) * Real.logb 2 ((p'.eval n : ℕ) : ℝ) := by
      simp only [Polynomial.eval_pow, Nat.cast_pow, Real.logb_pow]
    have hspec := hpShift_spec n
    rw [hlog_pow] at hspec
    have hc0_le : (c0 : ℝ) * ((Nat.clog 2 (p'.eval n + n + 2) + 1 : ℕ) : ℝ) ≤
        (c0 : ℝ) * (Real.logb 2 ((p'.eval n : ℕ) : ℝ) + (Nat.clog 2 (n + 2) : ℝ) + 4) := by
      have hnat : Nat.clog 2 (p'.eval n + n + 2) + 1 ≤
          Nat.clog 2 (p'.eval n + 2) + Nat.clog 2 (n + 2) + 2 := by omega
      have hreal : ((Nat.clog 2 (p'.eval n + n + 2) + 1 : ℕ) : ℝ) ≤
          Real.logb 2 ((p'.eval n : ℕ) : ℝ) + (Nat.clog 2 (n + 2) : ℝ) + 4 := by
        have : ((Nat.clog 2 (p'.eval n + n + 2) + 1 : ℕ) : ℝ) ≤
            ((Nat.clog 2 (p'.eval n + 2) + Nat.clog 2 (n + 2) + 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at this ⊢; linarith
      exact mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg _)
    have hcsoi_le :
        (c_soi : ℝ) * ((Nat.clog 2 (xy.1.length + xy.2.length + 2) + 1 : ℕ) : ℝ) ≤
          (c_soi : ℝ) * ((Nat.clog 2 (n + 2) : ℝ) + 2) := by
      have hreal : ((Nat.clog 2 (xy.1.length + xy.2.length + 2) + 1 : ℕ) : ℝ) ≤
          (Nat.clog 2 (n + 2) : ℝ) + 2 := by
        exact_mod_cast (by omega : Nat.clog 2 (xy.1.length + xy.2.length + 2) + 1 ≤
          Nat.clog 2 (n + 2) + 2)
      exact mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg _)
    have hp'1 : 1 ≤ p'.eval n := by have := hp'_ge n; omega
    have hlog_p'_nn : 0 ≤ Real.logb 2 ((p'.eval n : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hp'1)
    have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := Nat.cast_nonneg _
    have hC_ge : (c0 : ℝ) ≤ (C_shift : ℝ) := by exact_mod_cast (by dsimp [C_shift]; omega)
    have hC_add : (c0 : ℝ) + (c_soi : ℝ) ≤ (C_shift : ℝ) := by
      exact_mod_cast (by dsimp [C_shift]; omega)
    have hC_mul_p' := mul_le_mul_of_nonneg_right hC_ge hlog_p'_nn
    have hC_mul_n := mul_le_mul_of_nonneg_right hC_add hclog_nn
    have hc_const_bd : (c0 : ℝ) * 4 + (c_soi : ℝ) * 2 + (c_ck : ℝ) + (c_rk : ℝ) ≤
        (c_const : ℝ) := by
      exact_mod_cast (by dsimp [C_shift, c_const]; omega)
    push_cast at hc0_le hcsoi_le hspec ⊢
    rw [add_mul] at hC_mul_n hspec
    linarith
  have h1_r : ((condRK (p'.eval n) xy.1 xy.2).toNat : ℝ) ≤
      ((condKPlain xy.1 xy.2).toNat : ℝ) + Real.logb 2 ((p'.eval n : ℕ) : ℝ) := hp1.2
  have h2_r : ((condRK (p'.eval n) xy.2 (List.replicate n false)).toNat : ℝ) ≤
      ((condKPlain xy.2 (List.replicate n false)).toNat : ℝ) +
        Real.logb 2 ((p'.eval n : ℕ) : ℝ) := hp2.2
  have hck_r : ((condKPlain xy.2 (List.replicate n false)).toNat : ℝ) ≤
      ((kPlain xy.2).toNat : ℝ) + (c_ck : ℝ) := by exact_mod_cast hck
  have hsoi_r : ((condKPlain xy.1 xy.2).toNat : ℝ) + ((kPlain xy.2).toNat : ℝ) ≤
      ((kPlain (encPair encBits encBits xy)).toNat : ℝ) +
        (c_soi : ℝ) * ((Nat.clog 2 (xy.1.length + xy.2.length + 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hsoi
  have hkPair_r : ((kPlain (encPair encBits encBits xy)).toNat : ℝ) ≤
      ((rk t (encPair encBits encBits xy)).toNat : ℝ) + (c_rk : ℝ) := by exact_mod_cast hkPair_rk
  have hrkY_r : ((rk t xy.2).toNat : ℝ) ≤
      ((condRK (p'.eval n) xy.2 (List.replicate n false)).toNat : ℝ) +
        (c0 : ℝ) * ((Nat.clog 2 (p'.eval n + n + 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hrkY_nat
  refine ⟨hcond_ne, hrkPair_ne, hrkY_ne, ?_⟩
  linarith

/-! ### Helper gadgets for `l:avg-soi-owf-io`: `findLe`, `unpadTrue`,
  `le_eval_sampleBoundedIndex` -/

/-- Single search step for finding the largest `i ≤ M` with `P.eval i ≤ M`. -/
noncomputable def findLeStep (P : Polynomial ℕ) (M : ℕ) (state : ℕ × ℕ) : ℕ × ℕ :=
  (state.1 + 1, if P.eval state.1 ≤ M then state.1 else state.2)

/-- Largest `i ≤ M` with `P.eval i ≤ M` (or `0` if none exists). -/
noncomputable def findLe (P : Polynomial ℕ) (M : ℕ) : ℕ :=
  ((findLeStep P M)^[M + 1] (0, 0)).2

theorem computableInPolyTime_findLe (P : Polynomial ℕ) :
    ComputableInPolyTime (findLe P) encUnary encUnary := by
  have hpar : ComputableInPolyTime (id : ℕ → ℕ) encUnary encUnary := ComputableInPolyTime.id'
  have hcount : ComputableInPolyTime (fun M : ℕ => M + 1) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.id' : ComputableInPolyTime id encUnary encUnary).prod
        (ComputableInPolyTime.const 1))
  have hinit : ComputableInPolyTime (fun _ : ℕ => (0, 0)) encUnary (encPair encUnary encUnary) :=
    ComputableInPolyTime.const (0, 0)
  have hstep : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => findLeStep P p.1 p.2)
      (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary) := by
    let EIn := encPair encUnary (encPair encUnary encUnary)
    have hM : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.1) EIn encUnary :=
      ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)
    have hi : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1) EIn encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp
        (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary))
    have hbest : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.2) EIn encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary))
    have hPeval : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => P.eval p.2.1) EIn encUnary :=
      (ComputableInPolyTime.unary_eval P).comp hi
    have hcond : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) => decide (P.eval p.2.1 ≤ p.1)) EIn encBool := by
      have hmin := ComputableInPolyTime.unary_min' hPeval hM
      have hbeq := ComputableInPolyTime.unary_beq hmin hPeval
      exact hbeq.of_enc_eq fun p => congrArg encBool <| Bool.eq_iff_iff.mpr <| by
        by_cases h : P.eval p.2.1 ≤ p.1 <;> simp [h, beq_iff_eq]
    have hi1 : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => p.2.1 + 1) EIn encUnary :=
      ComputableInPolyTime.unary_add.comp (hi.prod (ComputableInPolyTime.const 1))
    have hsnd : ComputableInPolyTime
        (fun p : ℕ × (ℕ × ℕ) => if P.eval p.2.1 ≤ p.1 then p.2.1 else p.2.2) EIn encUnary :=
      (ComputableInPolyTime.ite' hcond hi hbest).of_enc_eq fun p => by
        by_cases h : P.eval p.2.1 ≤ p.1 <;> simp [h]
    exact (hi1.prod hsnd).of_enc_eq fun _ => rfl
  let inv : ℕ → ℕ → ℕ × ℕ → Prop := fun M j st => st.1 = j ∧ st.2 ≤ M
  have hit := ComputableInPolyTime.iterateWith_spec hpar hcount hinit hstep inv
    (fun M => ⟨rfl, Nat.zero_le M⟩)
    (fun M j st hj hinv => ⟨by simp [findLeStep, hinv.1], by
      dsimp only [findLeStep]
      split_ifs
      · exact Nat.le_of_lt_succ (hinv.1 ▸ hj)
      · exact hinv.2⟩)
    (size := fun M => 3 * M + 6)
    (by
      have h1 : ComputableInPolyTime (fun M : ℕ => 3 * M + 6) encUnary encUnary :=
        ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const 3).prod ComputableInPolyTime.id')).prod
            (ComputableInPolyTime.const 6))
      simpa [encUnary_apply] using h1.polyBounded)
    (fun M j st hj hinv => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega)
  exact ((ComputableInPolyTime.snd encUnary encUnary).comp hit.1).of_enc_eq fun _ => rfl

theorem findLe_spec {P : Polynomial ℕ} (hStrict : StrictMono P.eval) {M : ℕ}
    (hM0 : P.eval 0 ≤ M) :
    P.eval (findLe P M) ≤ M ∧ M < P.eval (findLe P M + 1) := by
  have htrace : ∀ i ≤ M + 1,
      ((findLeStep P M)^[i] (0, 0)).1 = i ∧
      P.eval ((findLeStep P M)^[i] (0, 0)).2 ≤ M ∧
      ∀ j < i, P.eval j ≤ M → j ≤ ((findLeStep P M)^[i] (0, 0)).2 := by
    intro i hi
    induction i with
    | zero => exact ⟨rfl, hM0, fun j hj => by omega⟩
    | succ i ih =>
      obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_succ_le hi)
      rw [Function.iterate_succ_apply']
      dsimp only [findLeStep]
      rw [h1]
      refine ⟨rfl, ?_, fun j hj hPj => ?_⟩
      · split_ifs with hPi
        · exact hPi
        · exact h2
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · split_ifs with hPi
          · exact le_of_lt hlt
          · exact h3 j hlt hPj
        · simp [hPj]
  obtain ⟨_, hle, hmax⟩ := htrace (M + 1) le_rfl
  refine ⟨hle, ?_⟩
  by_contra hnot
  push Not at hnot
  by_cases hlt : findLe P M < M
  · have hstep : findLe P M + 1 ≤ findLe P M := hmax (findLe P M + 1) (by omega) hnot
    omega
  · have hle_self : ∀ k, k ≤ P.eval k := fun k => by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ihk => exact Nat.lt_of_le_of_lt ihk (hStrict (Nat.lt_succ_self k))
    have h1 : M + 1 ≤ P.eval (M + 1) := hle_self (M + 1)
    have h2 : P.eval (M + 1) ≤ P.eval (findLe P M + 1) := hStrict.monotone (by omega)
    omega

theorem findLe_le_self (P : Polynomial ℕ) (M : ℕ) : findLe P M ≤ M := by
  have htrace : ∀ i ≤ M + 1,
      ((findLeStep P M)^[i] (0, 0)).1 = i ∧ ((findLeStep P M)^[i] (0, 0)).2 ≤ M := by
    intro i hi
    induction i with
    | zero => exact ⟨rfl, Nat.zero_le M⟩
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hi)
      rw [Function.iterate_succ_apply']
      dsimp only [findLeStep]
      rw [h1]
      refine ⟨rfl, ?_⟩
      split_ifs
      · omega
      · exact h2
  exact (htrace (M + 1) le_rfl).2

/-- Strip the trailing `true :: false*` sentinel added when padding variable-length strings. -/
@[expose] def unpadTrue (w : List Bool) : List Bool :=
  (w.foldr (fun (b : Bool) (p : Bool × List Bool) =>
    if p.1 then (true, b :: p.2)
    else if b then (true, [])
    else (false, [])) (false, [])).2

theorem unpadTrue_padBits_append_true (u : List Bool) (M : ℕ) (_hM : u.length + 1 ≤ M) :
    unpadTrue (padBits M (u ++ [true])) = u := by
  have hpad : padBits M (u ++ [true]) =
      (u ++ [true]) ++ List.replicate (M - (u.length + 1)) false := by
    simp [padBits_eq]
  have hrep : ∀ k, (List.replicate k false).foldr
      (fun (b : Bool) (p : Bool × List Bool) =>
        if p.1 then (true, b :: p.2) else if b then (true, []) else (false, []))
      (false, []) = (false, []) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate, ih]
  have hu : ∀ v : List Bool, v.foldr
      (fun (b : Bool) (p : Bool × List Bool) =>
        if p.1 then (true, b :: p.2) else if b then (true, []) else (false, []))
      (true, []) = (true, v) := by
    intro v
    induction v with
    | nil => rfl
    | cons a v ih => simp [ih]
  unfold unpadTrue
  rw [hpad, List.foldr_append, List.foldr_append, hrep]
  simp [hu]

private lemma computable_list_foldl' {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldl (fun s b => h a (s, b)) (g a) := by
  have hstep : Computable₂ fun (a : α) (p : ℕ × σ) =>
      Option.casesOn (motive := fun _ => σ) ((f a)[p.1]?) p.2 (fun b => h a (p.2, b)) := by
    have ha : Computable (fun q : α × (ℕ × σ) => q.1) := Computable.fst
    have hi : Computable (fun q : α × (ℕ × σ) => q.2.1) := Computable.fst.comp Computable.snd
    have hs : Computable (fun q : α × (ℕ × σ) => q.2.2) := Computable.snd.comp Computable.snd
    have hget : Computable (fun q : α × (ℕ × σ) => (f q.1)[q.2.1]?) :=
      Primrec.list_getElem?.to_comp.comp (hf.comp ha) hi
    have hsome : Computable₂ (fun (q : α × (ℕ × σ)) (b : β) => h q.1 (q.2.2, b)) :=
      hh.comp (ha.comp Computable.fst) (Computable.pair (hs.comp Computable.fst) Computable.snd)
    exact Computable.option_casesOn hget hs hsome
  have hrec := Computable.nat_rec (Primrec.list_length.to_comp.comp hf) hg hstep
  refine hrec.of_eq fun a => ?_
  have htake : ∀ k ≤ (f a).length,
      Nat.rec (motive := fun _ => σ) (g a)
        (fun i s => Option.casesOn ((f a)[i]?) s (fun b => h a (s, b))) k =
      ((f a).take k).foldl (fun s b => h a (s, b)) (g a) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k < (f a).length := by omega
      simp only [ih (Nat.le_of_lt hlt), List.getElem?_eq_getElem hlt,
        List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simpa [List.take_length] using htake (f a).length le_rfl

private lemma computable_list_foldr' {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → β × σ → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a => (f a).foldr (fun b s => h a (b, s)) (g a) := by
  have hrev : Computable (fun a => (f a).reverse) := Primrec.list_reverse.to_comp.comp hf
  have hh' : Computable₂ (fun (a : α) (p : σ × β) => h a (p.2, p.1)) :=
    hh.comp Computable.fst
      (Computable.pair (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd))
  refine (computable_list_foldl' hrev hg hh').of_eq fun a => ?_
  induction f a with
  | nil => simp
  | cons b bs ih => simp [List.reverse_cons, List.foldl_append, ih]

theorem computable_unpadTrue : Computable unpadTrue := by
  have hstep : Computable₂ (fun (_ : List Bool) (q : Bool × (Bool × List Bool)) =>
      if q.2.1 then (true, q.1 :: q.2.2) else if q.1 then (true, []) else (false, [])) := by
    have hq1 : Computable (fun p : List Bool × (Bool × (Bool × List Bool)) => p.2.1) :=
      Computable.fst.comp Computable.snd
    have hq21 : Computable (fun p : List Bool × (Bool × (Bool × List Bool)) => p.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hq22 : Computable (fun p : List Bool × (Bool × (Bool × List Bool)) => p.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hcons : Computable (fun p : Bool × List Bool => p.1 :: p.2) := Primrec.list_cons.to_comp
    have hbr1 : Computable (fun p : List Bool × (Bool × (Bool × List Bool)) =>
        (true, p.2.1 :: p.2.2.2)) :=
      Computable.pair (Computable.const true) (hcons.comp (Computable.pair hq1 hq22))
    have hbr2 : Computable (fun p : List Bool × (Bool × (Bool × List Bool)) =>
        if p.2.1 then (true, ([] : List Bool)) else (false, [])) := by
      refine (Computable.cond hq1 (Computable.const (true, ([] : List Bool)))
        (Computable.const (false, ([] : List Bool)))).of_eq fun p => ?_
      rcases p with ⟨_, b1, _, _⟩
      cases b1 <;> rfl
    have hfull : Computable (fun p : List Bool × (Bool × (Bool × List Bool)) =>
        if p.2.2.1 then (true, p.2.1 :: p.2.2.2)
        else if p.2.1 then (true, ([] : List Bool)) else (false, [])) := by
      refine (Computable.cond hq21 hbr1 hbr2).of_eq fun p => ?_
      rcases p with ⟨_, b1, b2, bs⟩
      cases b2 <;> rfl
    exact hfull.to₂
  exact (Computable.snd.comp
    (computable_list_foldr' Computable.id (Computable.const (false, [])) hstep)).of_eq
    fun w => by simp [unpadTrue]

theorem le_eval_sampleBoundedIndex {B m : ℕ} (hm : m < B) :
    (1 : ℝ) / (2 * ((B + 1 : ℕ) : ℝ)) ≤
      (ProbComp.eval (ProbComp.sampleBoundedIndex B) m).toReal := by
  classical
  rw [ProbComp.eval_sampleBoundedIndex, PMF.map_apply, tsum_fintype]
  have hlt_pow : m < 2 ^ (Nat.log 2 B + 1) :=
    hm.trans (Nat.lt_pow_succ_log_self (by omega : 1 < 2) B)
  let f : Fin (2 ^ (Nat.log 2 B + 1)) → ℝ≥0∞ := fun i =>
    if m = min B i.val then PMF.uniformOfFintype (Fin (2 ^ (Nat.log 2 B + 1))) i else 0
  have hsingle : (1 : ℝ≥0∞) / 2 ^ (Nat.log 2 B + 1) ≤ ∑ i, f i := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ ⟨m, hlt_pow⟩))
    simp [f, hm.le, PMF.uniformOfFintype_apply]
  have hpow_le : 2 ^ (Nat.log 2 B + 1) ≤ 2 * (B + 1) := by
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · simp
    · rw [pow_succ']
      exact Nat.mul_le_mul_left 2 ((Nat.pow_log_le_self 2 hB.ne').trans (Nat.le_succ B))
  have hne_top : (∑ i, f i) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => by
      dsimp only [f]
      split_ifs <;> simp
  have hto := ENNReal.toReal_mono hne_top hsingle
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hto
  refine le_trans ?_ (le_trans hto (le_of_eq ?_))
  · gcongr
    exact_mod_cast hpow_le
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    split_ifs <;> simp [*]

end Papers.arxiv_2409_12744
