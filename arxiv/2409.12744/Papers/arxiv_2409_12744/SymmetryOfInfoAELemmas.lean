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

public import Papers.arxiv_2409_12744.SymmetryOfInfoIO
import CslibFrontier.Computability.Kolmogorov.Uncomputability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Section 4.3 (Part 1): Predicates, Universal `pK^t` Sampler, and Lemmas for `t:OWF-ae`

* `AEAvgCoding`, `AEWorstCodingCD`, `AEAvgSoI`, `AEWorstSoICD`: almost-everywhere average-case
  and computational-depth worst-case coding / symmetry-of-information predicates (`main.tex:229`).
* `lemma_optimalCodingAE_KVersion`: `K`-version of optimal coding under `AEAvgCoding`.
* `lemma_avgCodingToSoI_ae`: `AEAvgCoding → AEAvgSoI`.
* `lemma_avgSoIToNoOWF_ae`: `AEAvgSoI → ¬ ∃ f, IOOneWay f`.
* `lemma_worstSoICDToNoOWF_ae`: `AEWorstSoICD → ¬ ∃ f, IOOneWay f`.
* `lemma_codingWorstToAvg`: `AEWorstCodingCD → AEAvgCoding` (`l:coding-worst-to-avg`).
* `pkSamplerQ`, `pkDistQ`, `polySamplablePair_pkDistQ`, `pkDistQ_ge_two_pow_neg_pkAt`:
  universal `pK^t`-sampling pair distribution `Q_{⟨n, t⟩}` (`sec_SoI.tex:234`).
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Predicates for `t:OWF-ae` (`main.tex:229–258`) -/

/-- Item 2 of `t:OWF-ae` (`i:OWF-ae-Coding`, `main.tex:234`): almost-everywhere average-case
conditional coding for `rK^t`. -/
@[expose] def AEAvgCoding : Prop :=
  ∀ {D : ℕ → PMF (List Bool × List Bool)}, PolySamplablePair D →
    ∃ p : Polynomial ℕ, (∀ m, 2 ≤ p.eval m) ∧
      ∀ n k : ℕ,
        1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
          (((D n).map fun xy =>
            decide (condRK (p.eval (n + k)) xy.1 xy.2 ≠ ⊤ ∧
              ((condRK (p.eval (n + k)) xy.1 xy.2).toNat : ℝ) ≤
                -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
                  Real.logb 2 ((p.eval (n + k) : ℕ) : ℝ))) true).toReal

/-- Item 3 of `t:OWF-ae` (`i:OWF-ae-Coding-cd`, `main.tex:240`): almost-everywhere worst-case
conditional coding for `rK^t` with computational depth. Here the constant `c` is allowed to
depend on `D` (matching the proof `sec_SoI.tex:255` where `K(D)` enters via Levin coding). -/
@[expose] def AEWorstCodingCD : Prop :=
  ∀ {D : ℕ → PMF (List Bool × List Bool)}, ComputablePairDist D →
    ∃ c : ℕ, 0 < c ∧
      ∀ (n t α : ℕ) (x y : List Bool),
        n ≤ t → (x, y) ∈ (D n).support →
        compDepth t (encPair encBits encBits (x, y)) ≤ α →
        let T : ℕ := (2 ^ α * (t + 2)) ^ c
        condRK T x y ≠ ⊤ ∧
        ((condRK T x y).toNat : ℝ) ≤
          -Real.logb 2 (pairCondProb (D n) x y) +
            (c : ℝ) * (Real.logb 2 ((t + 2 : ℕ) : ℝ) + (α : ℝ) + 1)

/-- Item 4 of `t:OWF-ae` (`i:OWF-ae-SoI`, `main.tex:247`): almost-everywhere average-case symmetry
of information for `rK^t`. -/
@[expose] def AEAvgSoI : Prop :=
  ∀ {D : ℕ → PMF (List Bool × List Bool)}, PolySamplablePair D →
    ∃ p : Polynomial ℕ, (∀ m, 2 ≤ p.eval m) ∧
      ∀ n k t : ℕ, p.eval (n + k) ≤ t →
        1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
          (((D n).map fun xy =>
            decide (condRK t xy.1 xy.2 ≠ ⊤ ∧
              rk t (encPair encBits encBits xy) ≠ ⊤ ∧
              rk t xy.2 ≠ ⊤ ∧
              ((condRK t xy.1 xy.2).toNat : ℝ) ≤
                ((rk t (encPair encBits encBits xy)).toNat : ℝ) -
                  ((rk t xy.2).toNat : ℝ) + Real.logb 2 (t : ℝ))) true).toReal

/-- Item 5 of `t:OWF-ae` (`i:OWF-ae-SoI-cd`, `main.tex:252`): almost-everywhere worst-case
symmetry of information for `rK^t` with computational depth, using the common amplified time bound
`(2 ^ α * (t + 2)) ^ c` on `rK(x | y)` and `rK(y)` (consistent with applying `AEAvgSoI` at that
time bound in `l:soi-avg-to-worst`). -/
@[expose] def AEWorstSoICD : Prop :=
  ∃ c : ℕ, 0 < c ∧
    ∀ (n t α : ℕ) (x y : List Bool),
      n ≤ t → x.length = n → y.length = n →
      compDepth t (encPair encBits encBits (x, y)) ≤ α →
      rk t (encPair encBits encBits (x, y)) ≠ ⊤ →
      let T : ℕ := (2 ^ α * (t + 2)) ^ c
      condRK T x y ≠ ⊤ ∧ rk T y ≠ ⊤ ∧
      ((condRK T x y).toNat : ℝ) ≤
        ((rk t (encPair encBits encBits (x, y))).toNat : ℝ) - ((rk T y).toNat : ℝ) +
          (c : ℝ) * (Real.logb 2 ((t + 2 : ℕ) : ℝ) + (α : ℝ) + 1)

/-! ### `K`-version of AE optimal coding and `AEAvgCoding → AEAvgSoI` -/

theorem lemma_optimalCodingAE_KVersion (hCoding : AEAvgCoding)
    {D : ℕ → PMF (List Bool × List Bool)} (hD : PolySamplablePair D) :
    ∃ p : Polynomial ℕ, (∀ m, 2 ≤ p.eval m) ∧
      ∀ n k : ℕ,
        1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
          (((D n).map fun xy =>
            decide (condRK (p.eval (n + k)) xy.1 xy.2 ≠ ⊤ ∧
              ((condRK (p.eval (n + k)) xy.1 xy.2).toNat : ℝ) ≤
                ((condKPlain xy.1 xy.2).toNat : ℝ) +
                  Real.logb 2 ((p.eval (n + k) : ℕ) : ℝ))) true).toReal := by
  classical
  obtain ⟨p', hp'_ge, hall⟩ := hCoding hD
  obtain ⟨b, hb⟩ := incompressible_condKPlain_joint
  let qLin : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  obtain ⟨pLog, hpLog_ge, hpLog_spec⟩ := exists_poly_ge_log_shift b 4 qLin
  let p : Polynomial ℕ :=
    p'.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) * pLog
  refine ⟨p, fun m => by
    have h1 := hp'_ge (2 * m + 1)
    have h2 := hpLog_ge m
    simp only [p, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith, fun n k => ?_⟩
  have hnk_le : n + (2 * k + 1) ≤ 2 * (n + k) + 1 := by omega
  have hall_k := hall n (2 * k + 1)
  have h2k_eq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  let α : ℝ := (b : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) +
    Real.logb 2 (2 * ((k + 1 : ℕ) : ℝ))
  have h2α : (2 : ℝ) ^ α = ((n + 2 : ℕ) : ℝ) ^ b * (2 * ((k + 1 : ℕ) : ℝ)) := by
    rw [show α = Real.logb 2 ((n + 2 : ℕ) : ℝ) * (b : ℝ) +
        Real.logb 2 (2 * ((k + 1 : ℕ) : ℝ)) by dsimp [α]; ring,
      Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast,
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have hinc := hb n (D n) (hD.support_len n) α
  have hinc_good : 1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤
      (((D n).map fun xy =>
        decide (-Real.logb 2 (pairCondProb (D n) xy.1 xy.2) ≤
          ((condKPlain xy.1 xy.2).toNat : ℝ) + α)) true).toReal := by
    have hcomp := Probability.PMF.map_not_true (D n) fun xy =>
      decide (((condKPlain xy.1 xy.2).toNat : ℝ) <
        -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) - α)
    have hle : (((D n).map fun xy =>
        decide (((condKPlain xy.1 xy.2).toNat : ℝ) <
          -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) - α)) true).toReal ≤
        1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
      refine hinc.trans (le_of_eq ?_)
      rw [h2α]
      have hn2 : ((n + 2 : ℕ) : ℝ) ^ b ≠ 0 := by positivity
      have hkn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn2, hkn]
    have hmap_eq :
        ((D n).map fun xy =>
          decide (-Real.logb 2 (pairCondProb (D n) xy.1 xy.2) ≤
            ((condKPlain xy.1 xy.2).toNat : ℝ) + α)) =
        ((D n).map fun xy =>
          !decide (((condKPlain xy.1 xy.2).toNat : ℝ) <
            -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) - α)) := by
      congr 1; funext xy
      by_cases h : ((condKPlain xy.1 xy.2).toNat : ℝ) <
          -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) - α
      · simp [h, show ¬ (-Real.logb 2 (pairCondProb (D n) xy.1 xy.2) ≤
          ((condKPlain xy.1 xy.2).toNat : ℝ) + α) by linarith]
      · simp [h, show -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) ≤
          ((condKPlain xy.1 xy.2).toNat : ℝ) + α by linarith]
    rw [hmap_eq, hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    linarith
  have hall_good : 1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤
      (((D n).map fun xy =>
        decide (condRK (p'.eval (n + (2 * k + 1))) xy.1 xy.2 ≠ ⊤ ∧
          ((condRK (p'.eval (n + (2 * k + 1))) xy.1 xy.2).toNat : ℝ) ≤
            -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
              Real.logb 2 ((p'.eval (n + (2 * k + 1)) : ℕ) : ℝ))) true).toReal := by
    rwa [show ((2 * k + 1 + 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) by exact_mod_cast h2k_eq]
      at hall_k
  have hunion := prob_union_bad_le (D n)
    (fun xy => condRK (p'.eval (n + (2 * k + 1))) xy.1 xy.2 ≠ ⊤ ∧
      ((condRK (p'.eval (n + (2 * k + 1))) xy.1 xy.2).toNat : ℝ) ≤
        -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
          Real.logb 2 ((p'.eval (n + (2 * k + 1)) : ℕ) : ℝ))
    (fun xy => -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) ≤
      ((condKPlain xy.1 xy.2).toNat : ℝ) + α)
    hall_good hinc_good
  have hsum_k : 1 / (2 * ((k + 1 : ℕ) : ℝ)) + 1 / (2 * ((k + 1 : ℕ) : ℝ)) =
      1 / ((k + 1 : ℕ) : ℝ) := by
    have hkn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hkn]; ring
  rw [hsum_k] at hunion
  refine hunion.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (PMF.map_true_mono _ fun xy _ hboth => ?_))
  simp only [decide_eq_true_eq] at hboth ⊢
  rcases hboth with ⟨⟨hne', h1⟩, h2⟩
  have hp'_le_comp : p'.eval (n + (2 * k + 1)) ≤ p'.eval (2 * (n + k) + 1) :=
    p'.monotone_eval hnk_le
  have hp_le : p'.eval (n + (2 * k + 1)) ≤ p.eval (n + k) := by
    have h2' := hpLog_ge (n + k)
    have hmul : p'.eval (2 * (n + k) + 1) ≤
        p'.eval (2 * (n + k) + 1) * pLog.eval (n + k) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact hp'_le_comp.trans (by
      simpa [p, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X] using hmul)
  have hrk_anti : condRK (p.eval (n + k)) xy.1 xy.2 ≤
      condRK (p'.eval (n + (2 * k + 1))) xy.1 xy.2 :=
    condRKAt_anti_time (2 / 3) xy.1 xy.2 hp_le
  have hne : condRK (p.eval (n + k)) xy.1 xy.2 ≠ ⊤ := ne_top_of_le_ne_top hne' hrk_anti
  have htoNat : (condRK (p.eval (n + k)) xy.1 xy.2).toNat ≤
      (condRK (p'.eval (n + (2 * k + 1))) xy.1 xy.2).toNat := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne, ENat.natCast_toNat hne']
    exact hrk_anti
  have hα_le : α ≤ Real.logb 2 ((pLog.eval (n + k) : ℕ) : ℝ) := by
    have hlog_bd : Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤ (Nat.clog 2 (n + k + 2) : ℝ) := by
      have h1' : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (n + k + 2) : ℕ) := by
        exact_mod_cast (by omega : n + 2 ≤ n + k + 2).trans
          (Nat.le_pow_clog (by omega : 1 < 2) (n + k + 2))
      have h2' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1'
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2'
    have hmul : (b : ℝ) * Real.logb 2 ((n + 2 : ℕ) : ℝ) ≤
        (b : ℝ) * (Nat.clog 2 (n + k + 2) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_bd (Nat.cast_nonneg _)
    have hq_le : 2 * ((k + 1 : ℕ) : ℝ) ≤ ((qLin.eval (n + k) : ℕ) : ℝ) := by
      simp only [qLin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      exact_mod_cast (by omega : 2 * (k + 1) ≤ 2 * (n + k) + 2)
    have hlog_q : Real.logb 2 (2 * ((k + 1 : ℕ) : ℝ)) ≤
        Real.logb 2 ((qLin.eval (n + k) : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hq_le
    have hspec := hpLog_spec (n + k)
    dsimp only [α]
    linarith
  have hp_log_le : Real.logb 2 ((p'.eval (n + (2 * k + 1)) : ℕ) : ℝ) +
      Real.logb 2 ((pLog.eval (n + k) : ℕ) : ℝ) ≤ Real.logb 2 ((p.eval (n + k) : ℕ) : ℝ) := by
    have hpos1 : ((p'.eval (n + (2 * k + 1)) : ℕ) : ℝ) ≠ 0 := by
      have := hp'_ge (n + (2 * k + 1)); positivity
    have hpos2 : ((pLog.eval (n + k) : ℕ) : ℝ) ≠ 0 := by
      have := hpLog_ge (n + k); positivity
    have hle1 : ((p'.eval (n + (2 * k + 1)) : ℕ) : ℝ) ≤
        ((p'.eval (2 * (n + k) + 1) : ℕ) : ℝ) := by exact_mod_cast hp'_le_comp
    have hlog1 : Real.logb 2 ((p'.eval (n + (2 * k + 1)) : ℕ) : ℝ) ≤
        Real.logb 2 ((p'.eval (2 * (n + k) + 1) : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hle1
    have hpos3 : ((p'.eval (2 * (n + k) + 1) : ℕ) : ℝ) ≠ 0 := by
      have := hp'_ge (2 * (n + k) + 1); positivity
    have heq_mul : Real.logb 2 ((p'.eval (2 * (n + k) + 1) : ℕ) : ℝ) +
        Real.logb 2 ((pLog.eval (n + k) : ℕ) : ℝ) =
        Real.logb 2 ((p.eval (n + k) : ℕ) : ℝ) := by
      rw [← Real.logb_mul hpos3 hpos2]
      simp [p, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Nat.cast_mul]
    linarith
  have htoNat_r : ((condRK (p.eval (n + k)) xy.1 xy.2).toNat : ℝ) ≤
      ((condRK (p'.eval (n + (2 * k + 1))) xy.1 xy.2).toNat : ℝ) := by exact_mod_cast htoNat
  refine ⟨hne, ?_⟩
  linarith

theorem lemma_avgCodingToSoI_ae (hCoding : AEAvgCoding) : AEAvgSoI := by
  classical
  intro D hD
  let D' : ℕ → PMF (List Bool × List Bool) := sndZeroPairDist D
  have hD' : PolySamplablePair D' := hD.sndZero
  let E : ℕ → PMF (List Bool × List Bool) := mixPairDist D D'
  have hE : PolySamplablePair E := hD.mix hD'
  obtain ⟨p'₀, hp'₀_ge, hall⟩ := lemma_optimalCodingAE_KVersion hCoding hE
  let p' : Polynomial ℕ := p'₀.comp (Polynomial.C 4 * Polynomial.X + Polynomial.C 3)
  have hp'_ge : ∀ m, 2 ≤ p'.eval m := fun m => by
    simpa [p', Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] using hp'₀_ge (4 * m + 3)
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
  refine ⟨p, fun m => by
    have := hp'_ge m
    simp only [p, Polynomial.eval_add]; omega, fun n k t ht => ?_⟩
  have hnk_le : n + (4 * k + 3) ≤ 4 * (n + k) + 3 := by omega
  have hp'_le_comp : p'₀.eval (n + (4 * k + 3)) ≤ p'.eval (n + k) := by
    simpa [p', Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] using p'₀.monotone_eval hnk_le
  have hall_k := hall n (4 * k + 3)
  have h4k_eq : ((4 * k + 3 + 1 : ℕ) : ℝ) = 4 * ((k + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [h4k_eq] at hall_k
  let P_cond : List Bool × List Bool → Bool := fun xy =>
    decide (condRK (p'₀.eval (n + (4 * k + 3))) xy.1 xy.2 ≠ ⊤ ∧
      ((condRK (p'₀.eval (n + (4 * k + 3))) xy.1 xy.2).toNat : ℝ) ≤
        ((condKPlain xy.1 xy.2).toNat : ℝ) +
          Real.logb 2 ((p'₀.eval (n + (4 * k + 3)) : ℕ) : ℝ))
  have hE_false : (((E n).map fun xy => decide (P_cond xy = false)) true).toReal ≤
      1 / (4 * ((k + 1 : ℕ) : ℝ)) := by
    have hc := Probability.PMF.map_not_true (E n) P_cond
    have hc' : ((E n).map fun xy => decide (P_cond xy = false)) =
        ((E n).map fun xy => !P_cond xy) := by congr 1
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
  have h24 : 2 * (1 / (4 * ((k + 1 : ℕ) : ℝ))) = 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by ring
  have hD_fail_le :
      (((D n).map fun xy => decide (P_cond xy = false)) true).toReal ≤
        1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
    have hnn : 0 ≤ (((D' n).map fun xy => decide (P_cond xy = false)) true).toReal :=
      ENNReal.toReal_nonneg
    linarith
  have hD'_fail_le :
      (((D' n).map fun xy => decide (P_cond xy = false)) true).toReal ≤
        1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
    have hnn : 0 ≤ (((D n).map fun xy => decide (P_cond xy = false)) true).toReal :=
      ENNReal.toReal_nonneg
    linarith
  have h1_good : 1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤
      (((D n).map fun xy => P_cond xy) true).toReal := by
    have hc := Probability.PMF.map_not_true (D n) P_cond
    have hc' : ((D n).map fun xy => decide (P_cond xy = false)) =
        ((D n).map fun xy => !P_cond xy) := by congr 1
    rw [hc', hc, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one] at hD_fail_le
    linarith
  have h2_good : 1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)) ≤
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
  have hsum_k : 1 / (2 * ((k + 1 : ℕ) : ℝ)) + 1 / (2 * ((k + 1 : ℕ) : ℝ)) =
      1 / ((k + 1 : ℕ) : ℝ) := by
    have hkn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hkn]; ring
  rw [hsum_k] at hunion
  refine hunion.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
    (PMF.map_true_mono _ fun xy _ hboth => ?_))
  simp only [decide_eq_true_eq] at hboth ⊢
  rcases hboth with ⟨⟨hsupp, hp1⟩, hp2⟩
  simp only [P_cond, decide_eq_true_eq] at hp1 hp2
  rcases hD.support_len n xy hsupp with ⟨hxlen, hylen⟩
  let m0 := p'₀.eval (n + (4 * k + 3))
  have hm0_ge2 : 2 ≤ m0 := hp'₀_ge (n + (4 * k + 3))
  have hm0_le_p' : m0 ≤ p'.eval (n + k) := hp'_le_comp
  have hp'_le_t : p'.eval (n + k) ≤ t := by
    have : p'.eval (n + k) ≤ p.eval (n + k) := by simp only [p, Polynomial.eval_add]; omega
    exact this.trans ht
  have hm0_le_t : m0 ≤ t := hm0_le_p'.trans hp'_le_t
  have hp_rky_le_t : p0.eval (m0 + n + n) ≤ t := by
    have h1 : p0.eval (m0 + n + n) ≤ c0_p0 * ((encUnary (m0 + n + n)).length + 1) ^ d0_p0 :=
      hp0_bd (m0 + n + n)
    have h2 : c0_p0 * ((encUnary (m0 + n + n)).length + 1) ^ d0_p0 ≤ p_rk_y.eval (n + k) := by
      simp only [encUnary_apply, List.length_replicate, p_rk_y, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      exact Nat.mul_le_mul_left c0_p0 (Nat.pow_le_pow_left (by omega) d0_p0)
    have h3 : p_rk_y.eval (n + k) ≤ p.eval (n + k) := by
      simp only [p, Polynomial.eval_add]; omega
    exact h1.trans (h2.trans (h3.trans ht))
  have hcond_anti : condRK t xy.1 xy.2 ≤ condRK m0 xy.1 xy.2 :=
    condRKAt_anti_time (2 / 3) xy.1 xy.2 hm0_le_t
  have hcond_ne : condRK t xy.1 xy.2 ≠ ⊤ := ne_top_of_le_ne_top hp1.1 hcond_anti
  have hcond_toNat : ((condRK t xy.1 xy.2).toNat : ℝ) ≤ ((condRK m0 xy.1 xy.2).toNat : ℝ) := by
    have : (condRK t xy.1 xy.2).toNat ≤ (condRK m0 xy.1 xy.2).toNat := by
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hcond_ne, ENat.natCast_toNat hp1.1]
      exact hcond_anti
    exact_mod_cast this
  have hlenPair : pL.eval ((encPair encBits encBits xy).length + ([] : List Bool).length) ≤ t := by
    have hplen : (encPair encBits encBits xy).length + ([] : List Bool).length ≤
      3 * (n + k) + 2 := by
      simp [encPair_apply, length_frame, hxlen, hylen]; omega
    have h1 := hpL_mono hplen
    have h2 : pL.eval (3 * (n + k) + 2) ≤ pLenPair.eval (n + k) := by
      simp [pLenPair, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X]
    have h3 : pLenPair.eval (n + k) ≤ p.eval (n + k) := by
      simp only [p, Polynomial.eval_add]; omega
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
  have hzero := hzero_bd n m0 xy.2 t (by simpa [hylen] using hp_rky_le_t)
  have hrkY_rhs_ne :
      condRK m0 xy.2 (List.replicate n false) +
        (c0 * (Nat.clog 2 (m0 + n + 2) + 1) : ℕ) ≠ ⊤ := by
    rw [← ENat.natCast_toNat hp2.1, ← Nat.cast_add]
    exact ENat.natCast_ne_top _
  have hrkY_ne : rk t xy.2 ≠ ⊤ := ne_top_of_le_ne_top hrkY_rhs_ne hzero
  have hrkY_nat : (rk t xy.2).toNat ≤
      (condRK m0 xy.2 (List.replicate n false)).toNat + c0 * (Nat.clog 2 (m0 + n + 2) + 1) := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_add, ENat.natCast_toNat hrkY_ne,
      ENat.natCast_toNat hp2.1]
    exact hzero
  have hck := hc_ck xy.2 (List.replicate n false)
  have hsoi := hc_soi xy.1 xy.2
  have hclog_p'_le : (Nat.clog 2 (p'.eval (n + k) + 2) : ℝ) ≤
      Real.logb 2 ((p'.eval (n + k) : ℕ) : ℝ) + 2 := by
    rcases Nat.eq_zero_or_pos (Nat.clog 2 (p'.eval (n + k) + 2)) with hc | hc
    · rw [hc]; simp only [Nat.cast_zero]
      have h1 : (1 : ℝ) ≤ (p'.eval (n + k) : ℕ) := by
        exact_mod_cast (by have := hp'_ge (n + k); omega : 1 ≤ p'.eval (n + k))
      linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1]
    · have hlt : 2 ^ (Nat.clog 2 (p'.eval (n + k) + 2) - 1) < p'.eval (n + k) + 2 :=
        Nat.lt_of_not_le fun h => by
          have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h
          omega
      have hle2 : 2 ^ (Nat.clog 2 (p'.eval (n + k) + 2) - 1) ≤ 2 * p'.eval (n + k) := by
        have := hp'_ge (n + k); omega
      have hle2_r : ((2 : ℝ) ^ (Nat.clog 2 (p'.eval (n + k) + 2) - 1)) ≤
          2 * ((p'.eval (n + k) : ℕ) : ℝ) := by exact_mod_cast hle2
      have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle2_r
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Nat.cast_sub hc, Nat.cast_one,
        Real.logb_mul (by norm_num) (by have := hp'_ge (n + k); positivity),
        Real.logb_self_eq_one (by norm_num)] at hl
      linarith
  have hclog1 : Nat.clog 2 (m0 + n + 2) ≤
      Nat.clog 2 (p'.eval (n + k) + 2) + Nat.clog 2 (n + k + 2) + 1 := by
    have h1 : m0 + n + 2 ≤ 2 * (p'.eval (n + k) + 2) * (n + k + 2) := by
      have h2 : p'.eval (n + k) + 2 ≤ (p'.eval (n + k) + 2) * (n + k + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have h3 : n + k + 2 ≤ (p'.eval (n + k) + 2) * (n + k + 2) :=
        Nat.le_mul_of_pos_left _ (by omega)
      rw [mul_assoc]
      omega
    refine (Nat.clog_mono_right 2 h1).trans ?_
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    calc
      2 * (p'.eval (n + k) + 2) * (n + k + 2)
        ≤ 2 * (2 ^ Nat.clog 2 (p'.eval (n + k) + 2) * 2 ^ Nat.clog 2 (n + k + 2)) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left 2
            (Nat.mul_le_mul (Nat.le_pow_clog (by omega : 1 < 2) (p'.eval (n + k) + 2))
              (Nat.le_pow_clog (by omega : 1 < 2) (n + k + 2)))
      _ = 2 ^ (Nat.clog 2 (p'.eval (n + k) + 2) + Nat.clog 2 (n + k + 2) + 1) := by
          rw [pow_add, pow_add, pow_one]; ring
  have hclog2 : Nat.clog 2 (xy.1.length + xy.2.length + 2) ≤ Nat.clog 2 (n + k + 2) + 1 := by
    have h1 : xy.1.length + xy.2.length + 2 ≤ 2 * (n + k + 2) := by omega
    refine (Nat.clog_mono_right 2 h1).trans ?_
    refine (Nat.clog_le_iff_le_pow (by omega)).mpr ?_
    rw [add_comm _ 1, pow_add, pow_one]
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by omega : 1 < 2) (n + k + 2))
  have hlog_m0_le : Real.logb 2 (m0 : ℝ) ≤ Real.logb 2 ((p'.eval (n + k) : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < m0))
      (by exact_mod_cast hm0_le_p')
  have hshift_bd :
      2 * Real.logb 2 (m0 : ℝ) +
        (c0 : ℝ) * ((Nat.clog 2 (m0 + n + 2) + 1 : ℕ) : ℝ) +
        (c_soi : ℝ) * ((Nat.clog 2 (xy.1.length + xy.2.length + 2) + 1 : ℕ) : ℝ) +
        ((c_ck : ℝ) + (c_rk : ℝ)) ≤ Real.logb 2 (t : ℝ) := by
    have hlog_shift : Real.logb 2 ((pShift.eval (n + k) : ℕ) : ℝ) ≤ Real.logb 2 (t : ℝ) := by
      refine Real.logb_le_logb_of_le (by norm_num) (by have := hpShift_ge (n + k); positivity) (by
        exact_mod_cast (show pShift.eval (n + k) ≤ t by
          have : pShift.eval (n + k) ≤ p.eval (n + k) := by
            simp only [p, Polynomial.eval_add]; omega
          exact this.trans ht))
    have hlog_pow : Real.logb 2 (((p' ^ (C_shift + 2)).eval (n + k) : ℕ) : ℝ) =
        ((C_shift + 2 : ℕ) : ℝ) * Real.logb 2 ((p'.eval (n + k) : ℕ) : ℝ) := by
      simp only [Polynomial.eval_pow, Nat.cast_pow, Real.logb_pow]
    have hspec := hpShift_spec (n + k)
    rw [hlog_pow] at hspec
    have hc0_le : (c0 : ℝ) * ((Nat.clog 2 (m0 + n + 2) + 1 : ℕ) : ℝ) ≤
        (c0 : ℝ) * (Real.logb 2 ((p'.eval (n + k) : ℕ) : ℝ) +
          (Nat.clog 2 (n + k + 2) : ℝ) + 4) := by
      have hnat : Nat.clog 2 (m0 + n + 2) + 1 ≤
          Nat.clog 2 (p'.eval (n + k) + 2) + Nat.clog 2 (n + k + 2) + 2 := by omega
      have hreal : ((Nat.clog 2 (m0 + n + 2) + 1 : ℕ) : ℝ) ≤
          Real.logb 2 ((p'.eval (n + k) : ℕ) : ℝ) + (Nat.clog 2 (n + k + 2) : ℝ) + 4 := by
        have : ((Nat.clog 2 (m0 + n + 2) + 1 : ℕ) : ℝ) ≤
            ((Nat.clog 2 (p'.eval (n + k) + 2) + Nat.clog 2 (n + k + 2) + 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at this ⊢; linarith
      exact mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg _)
    have hcsoi_le :
        (c_soi : ℝ) * ((Nat.clog 2 (xy.1.length + xy.2.length + 2) + 1 : ℕ) : ℝ) ≤
          (c_soi : ℝ) * ((Nat.clog 2 (n + k + 2) : ℝ) + 2) := by
      have hreal : ((Nat.clog 2 (xy.1.length + xy.2.length + 2) + 1 : ℕ) : ℝ) ≤
          (Nat.clog 2 (n + k + 2) : ℝ) + 2 := by
        exact_mod_cast (by omega : Nat.clog 2 (xy.1.length + xy.2.length + 2) + 1 ≤
          Nat.clog 2 (n + k + 2) + 2)
      exact mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg _)
    have hp'1 : 1 ≤ p'.eval (n + k) := by have := hp'_ge (n + k); omega
    have hlog_p'_nn : 0 ≤ Real.logb 2 ((p'.eval (n + k) : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hp'1)
    have hclog_nn : (0 : ℝ) ≤ (Nat.clog 2 (n + k + 2) : ℝ) := Nat.cast_nonneg _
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
  have h1_r : ((condRK m0 xy.1 xy.2).toNat : ℝ) ≤
      ((condKPlain xy.1 xy.2).toNat : ℝ) + Real.logb 2 (m0 : ℝ) := hp1.2
  have h2_r : ((condRK m0 xy.2 (List.replicate n false)).toNat : ℝ) ≤
      ((condKPlain xy.2 (List.replicate n false)).toNat : ℝ) + Real.logb 2 (m0 : ℝ) := hp2.2
  have hck_r : ((condKPlain xy.2 (List.replicate n false)).toNat : ℝ) ≤
      ((kPlain xy.2).toNat : ℝ) + (c_ck : ℝ) := by exact_mod_cast hck
  have hsoi_r : ((condKPlain xy.1 xy.2).toNat : ℝ) + ((kPlain xy.2).toNat : ℝ) ≤
      ((kPlain (encPair encBits encBits xy)).toNat : ℝ) +
        (c_soi : ℝ) * ((Nat.clog 2 (xy.1.length + xy.2.length + 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hsoi
  have hkPair_r : ((kPlain (encPair encBits encBits xy)).toNat : ℝ) ≤
      ((rk t (encPair encBits encBits xy)).toNat : ℝ) + (c_rk : ℝ) := by exact_mod_cast hkPair_rk
  have hrkY_r : ((rk t xy.2).toNat : ℝ) ≤
      ((condRK m0 xy.2 (List.replicate n false)).toNat : ℝ) +
        (c0 : ℝ) * ((Nat.clog 2 (m0 + n + 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hrkY_nat
  refine ⟨hcond_ne, hrkPair_ne, hrkY_ne, ?_⟩
  linarith

/-! ### Lemma `l:coding-worst-to-avg` (`sec_SoI.tex:297`): `AEWorstCodingCD → AEAvgCoding` -/

theorem lemma_codingWorstToAvg (hW : AEWorstCodingCD) : AEAvgCoding := by
  classical
  intro D hD
  obtain ⟨c, hc_pos, hW_spec⟩ := hW hD.toComputablePairDist
  let E_D : ℕ → PMF (List Bool) := fun n => (D n).map (encPair encBits encBits)
  have hE_D : PolySamplable E_D (fun n => 3 * n + 1) := by
    refine ⟨?_, fun n w hw => ?_, ?_⟩
    · exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) ComputableInPolyTime.id')
        (ComputableInPolyTime.const 1)
    · dsimp only [E_D] at hw
      rw [PMF.mem_support_map_iff] at hw
      rcases hw with ⟨xy, hxy, rfl⟩
      have hl := hD.support_len n xy hxy
      simp [encPair_apply, length_frame, hl.1, hl.2]; omega
    · obtain ⟨sample, hs_ppt, hs_eval⟩ := hD.exists_sampler
      let sampleE : ℕ → ProbComp (List Bool) := fun n => do
        let xy ← sample n
        pure (encPair encBits encBits xy)
      refine ⟨sampleE, ?_, fun n => by
        simp [sampleE, E_D, hs_eval n]; rfl⟩
      refine IsPPTOn.bind_with hs_ppt ?_
      refine ComputableInPolyTime.isPPTOn ?_
      have hxy := ComputableInPolyTime.snd encUnary (encPair encBits encBits)
      exact ComputableInPolyTime.of_enc_eq
        (ComputableInPolyTime.bitsAppend
          (ComputableInPolyTime.frame.comp ((ComputableInPolyTime.fst encBits encBits).comp hxy))
          ((ComputableInPolyTime.snd encBits encBits).comp hxy))
        (fun _ => by simp [encPair_apply])
  obtain ⟨ρ_cd, c_cd, hShallow⟩ := random_string_computationally_shallow hE_D
  let qBase : Polynomial ℕ := ρ_cd + Polynomial.X + Polynomial.C 2
  let p_T : Polynomial ℕ :=
    ((Polynomial.C 4 * (Polynomial.X + Polynomial.C 2)) ^ c_cd *
      (Polynomial.C 2 * (Polynomial.X + Polynomial.C 2)) * qBase) ^ c
  obtain ⟨pLog, hpLog_ge, hpLog_spec⟩ :=
    exists_poly_ge_log_shift (c * (c_cd + 1)) (c * c_cd + c) (qBase ^ c)
  let p : Polynomial ℕ := p_T + pLog + Polynomial.C 2
  refine ⟨p, fun m => by simp only [p, Polynomial.eval_add, Polynomial.eval_C]; omega,
    fun n k => ?_⟩
  let t : ℕ := ρ_cd.eval n + n
  let α : ℕ := c_cd * (Nat.clog 2 (n + 2) + 1) + Nat.clog 2 (k + 1)
  have ht_ge_n : n ≤ t := by dsimp [t]; omega
  have ht_ge_ρ : ρ_cd.eval n ≤ t := by dsimp [t]; omega
  have hsh := hShallow n t ht_ge_ρ α
  have hexp : -(α : ℝ) + ((c_cd * (Nat.clog 2 (n + 2) + 1) : ℕ) : ℝ) =
      -((Nat.clog 2 (k + 1) : ℕ) : ℝ) := by
    dsimp [α]; push_cast; ring
  rw [hexp] at hsh
  have hpow_le : (2 : ℝ) ^ (-(Nat.clog 2 (k + 1) : ℕ) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 (k + 1) : ℕ) := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) (k + 1)
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hk_le
  have hsh_le : (((D n).map fun xy =>
      decide ((α : ℕ∞) < compDepth t (encPair encBits encBits xy))) true).toReal ≤
      1 / ((k + 1 : ℕ) : ℝ) := by
    have hE_eq : E_D n = (D n).map (encPair encBits encBits) := rfl
    rw [hE_eq, PMF.map_comp] at hsh
    exact hsh.trans hpow_le
  have hcomp := Probability.PMF.map_not_true (D n) fun xy =>
    decide ((α : ℕ∞) < compDepth t (encPair encBits encBits xy))
  have hmap_eq :
      ((D n).map fun xy => decide (compDepth t (encPair encBits encBits xy) ≤ (α : ℕ∞))) =
      ((D n).map fun xy => !decide ((α : ℕ∞) < compDepth t (encPair encBits encBits xy))) := by
    congr 1; funext xy
    by_cases h : (α : ℕ∞) < compDepth t (encPair encBits encBits xy)
    · rw [decide_eq_true h, Bool.not_true, decide_eq_false (not_le.mpr h)]
    · rw [decide_eq_false h, Bool.not_false, decide_eq_true (not_lt.mp h)]
  have hcd_good : 1 - 1 / ((k + 1 : ℕ) : ℝ) ≤
      (((D n).map fun xy =>
        decide (compDepth t (encPair encBits encBits xy) ≤ (α : ℕ∞))) true).toReal := by
    rw [hmap_eq, hcomp, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
      ENNReal.toReal_one]
    linarith
  refine hcd_good.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun xy => ?_
  by_cases hsupp : xy ∈ (D n).support
  · by_cases hcd : compDepth t (encPair encBits encBits xy) ≤ (α : ℕ∞)
    · have hWxy := hW_spec n t α xy.1 xy.2 ht_ge_n hsupp hcd
      have hT_le : (2 ^ α * (t + 2)) ^ c ≤ p.eval (n + k) := by
        have hclog_bd : ∀ m, 1 ≤ m → 2 ^ Nat.clog 2 m ≤ 2 * m := fun m hm => by
          rcases Nat.eq_zero_or_pos (Nat.clog 2 m) with hc0 | hcp
          · rw [hc0, pow_zero]; omega
          · have hlt : 2 ^ (Nat.clog 2 m - 1) < m := Nat.lt_of_not_le fun h => by
              have := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr h; omega
            have h2 : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hcp]
            omega
        have h1 : 2 ^ (Nat.clog 2 (n + 2) + 1) ≤ 4 * (n + k + 2) := by
          rw [pow_add, pow_one]
          have := hclog_bd (n + 2) (by omega)
          omega
        have h2 : 2 ^ Nat.clog 2 (k + 1) ≤ 2 * (n + k + 2) :=
          (hclog_bd (k + 1) (by omega)).trans (by omega)
        have h2α : 2 ^ α ≤ (4 * (n + k + 2)) ^ c_cd * (2 * (n + k + 2)) := by
          dsimp [α]
          rw [pow_add, mul_comm c_cd _, pow_mul]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 c_cd) h2
        have ht_le : t + 2 ≤ qBase.eval (n + k) := by
          have hρ := ρ_cd.monotone_eval (by omega : n ≤ n + k)
          dsimp only at hρ
          dsimp only [t, qBase]
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          omega
        have hmul := Nat.mul_le_mul h2α ht_le
        have hpow := Nat.pow_le_pow_left hmul c
        have hp_ge : p_T.eval (n + k) ≤ p.eval (n + k) := by
          simp only [p, Polynomial.eval_add]; omega
        refine hpow.trans (le_trans (le_of_eq ?_) hp_ge)
        simp [p_T, qBase, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X]
      have hcond_anti : condRK (p.eval (n + k)) xy.1 xy.2 ≤
        condRK ((2 ^ α * (t + 2)) ^ c) xy.1 xy.2 :=
        condRKAt_anti_time (2 / 3) xy.1 xy.2 hT_le
      have hne : condRK (p.eval (n + k)) xy.1 xy.2 ≠ ⊤ := ne_top_of_le_ne_top hWxy.1 hcond_anti
      have htoNat : ((condRK (p.eval (n + k)) xy.1 xy.2).toNat : ℝ) ≤
          ((condRK ((2 ^ α * (t + 2)) ^ c) xy.1 xy.2).toNat : ℝ) := by
        have : (condRK (p.eval (n + k)) xy.1 xy.2).toNat ≤
            (condRK ((2 ^ α * (t + 2)) ^ c) xy.1 xy.2).toNat := by
          rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne, ENat.natCast_toNat hWxy.1]
          exact hcond_anti
        exact_mod_cast this
      have hshift_le : (c : ℝ) * (Real.logb 2 ((t + 2 : ℕ) : ℝ) + (α : ℝ) + 1) ≤
          Real.logb 2 ((p.eval (n + k) : ℕ) : ℝ) := by
        have ht_le : ((t + 2 : ℕ) : ℝ) ≤ ((qBase.eval (n + k) : ℕ) : ℝ) := by
          have hρ := ρ_cd.monotone_eval (by omega : n ≤ n + k)
          dsimp only at hρ
          exact_mod_cast (by
            simp only [t, qBase, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega :
            t + 2 ≤ qBase.eval (n + k))
        have hlog_t : Real.logb 2 ((t + 2 : ℕ) : ℝ) ≤
            Real.logb 2 ((qBase.eval (n + k) : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) ht_le
        have hclog_1 : (Nat.clog 2 (n + 2) : ℝ) ≤ (Nat.clog 2 (n + k + 2) : ℝ) :=
          Nat.cast_le.mpr (Nat.clog_mono_right 2 (by omega))
        have hclog_2 : (Nat.clog 2 (k + 1) : ℝ) ≤ (Nat.clog 2 (n + k + 2) : ℝ) :=
          Nat.cast_le.mpr (Nat.clog_mono_right 2 (by omega))
        have hα_le : (α : ℝ) ≤ (c_cd : ℝ) * (Nat.clog 2 (n + k + 2) : ℝ) + (c_cd : ℝ) +
            (Nat.clog 2 (n + k + 2) : ℝ) := by
          dsimp [α]; push_cast
          have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hclog_1 1) (Nat.cast_nonneg c_cd)
          linarith
        have hspec := hpLog_spec (n + k)
        have hlog_pow : Real.logb 2 (((qBase ^ c).eval (n + k) : ℕ) : ℝ) =
            (c : ℝ) * Real.logb 2 ((qBase.eval (n + k) : ℕ) : ℝ) := by
          simp only [Polynomial.eval_pow, Nat.cast_pow, Real.logb_pow]
        rw [hlog_pow] at hspec
        have hlog_pLog : Real.logb 2 ((pLog.eval (n + k) : ℕ) : ℝ) ≤
            Real.logb 2 ((p.eval (n + k) : ℕ) : ℝ) := by
          refine Real.logb_le_logb_of_le (by norm_num) (by have := hpLog_ge (n + k); positivity) ?_
          exact_mod_cast (by simp [p, Polynomial.eval_add]; omega :
            pLog.eval (n + k) ≤ p.eval (n + k))
        have hmul_c : (c : ℝ) * (Real.logb 2 ((t + 2 : ℕ) : ℝ) + (α : ℝ) + 1) ≤
            (c : ℝ) * (Real.logb 2 ((qBase.eval (n + k) : ℕ) : ℝ) +
              ((c_cd + 1 : ℕ) : ℝ) * (Nat.clog 2 (n + k + 2) : ℝ) + ((c_cd + 1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg c)
          push_cast at hlog_t ⊢; rw [add_mul, one_mul]; linarith
        have heq_coef : (c : ℝ) * (Real.logb 2 ((qBase.eval (n + k) : ℕ) : ℝ) +
              ((c_cd + 1 : ℕ) : ℝ) * (Nat.clog 2 (n + k + 2) : ℝ) + ((c_cd + 1 : ℕ) : ℝ)) =
            ((c * (c_cd + 1) : ℕ) : ℝ) * (Nat.clog 2 (n + k + 2) : ℝ) +
              (c : ℝ) * Real.logb 2 ((qBase.eval (n + k) : ℕ) : ℝ) + ((c * c_cd + c : ℕ) : ℝ) := by
          push_cast; ring
        linarith
      have hres : condRK (p.eval (n + k)) xy.1 xy.2 ≠ ⊤ ∧
          ((condRK (p.eval (n + k)) xy.1 xy.2).toNat : ℝ) ≤
            -Real.logb 2 (pairCondProb (D n) xy.1 xy.2) +
              Real.logb 2 ((p.eval (n + k) : ℕ) : ℝ) := by
        refine ⟨hne, ?_⟩
        linarith [hWxy.2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true hres).symm)]
      split_ifs
      · exact le_rfl
      · exact zero_le
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hcd (of_decide_eq_true h.symm)))]
      exact zero_le
  · have h0 : D n xy = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
    simp [h0]

end Papers.arxiv_2409_12744


