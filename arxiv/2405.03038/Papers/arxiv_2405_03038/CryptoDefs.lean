module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Everett, "On the use of dynamical
   systems in cryptography", arXiv:2405.03038, https://arxiv.org/abs/2405.03038. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Primitives.PRG.NextBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.OneWayToPRG
import CslibFrontier.Crypto.Computational.Prediction
import CslibFrontier.Crypto.Computational.Stretch
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Section 2: Cryptographic Definitions and Foundational Reductions

Formalizes the cryptographic definitions and foundational statements of Section 2
(`main.tex:164-258`) of *On the use of dynamical systems in cryptography* (`arXiv:2405.03038`),
reusing the canonical uniform Turing-machine and game-based cryptography carriers from `Cslib` and
`CslibFrontier`:

- Definition 2.1 (`main.tex:189-193`): deterministic polynomial-time (`IsPolyTime`) and
  probabilistic polynomial-time (`IsPPTAlgorithm`) algorithms.
- Definition 2.2 (`main.tex:197-199`): negligible functions (`IsNegligible`), together with their
  equivalence to inverse-polynomial decay (`isNegligible_iff_inv_poly`).
- Definition 2.3 (`main.tex:208-219`): pseudorandom generators
  (`IsPRG`), Yao's next-bit prediction characterization — both concrete bounds
  (`yao_distinguisher_le_sum_nextBit`, `yao_nextBit_to_distinguisher`) and the uniform asymptotic
  PPT equivalence (`IsNextBitUnpredictable`, `isNextBitUnpredictable_of_isPRG`,
  `isPRG_of_isNextBitUnpredictable`, `isPRG_iff_isNextBitUnpredictable`, `main.tex:220`) — and
  computational security of PRG-based XOR stream encryption (`main.tex:222`).
- Definition 2.4 (`main.tex:230-240`): one-way functions (`IsOWF`), one-way
  permutations (`IsOWP`), and the existence of PRGs from any OWF/OWP (`main.tex:244`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_03038

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Definition 2.1: Polynomial-time and PPT algorithms (`main.tex:189-193`) -/

/-- A deterministic polynomial-time algorithm on binary strings `{0, 1}*`
(Definition 2.1, `main.tex:189-193`). -/
public abbrev IsPolyTime (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime f encBits encBits

/-- A probabilistic polynomial-time (PPT) algorithm indexed by the unary security parameter `n`
and a binary input string (Definition 2.1, `main.tex:192-193`). -/
public abbrev IsPPTAlgorithm {β : Type} (encOut : β ↪ List Bool)
    (A : ℕ → List Bool → ProbComp β) : Prop :=
  IsPPT encOut A

/-! ### Definition 2.2: Negligible functions (`main.tex:197-199`) -/

/-- A function `ε : ℕ → ℝ≥0` is negligible if it decays faster than every inverse polynomial
in the security parameter `n` (Definition 2.2, `main.tex:197-199`). -/
public abbrev IsNegligible (ε : ℕ → ℝ≥0) : Prop :=
  Cslib.Crypto.Negligible ε

/-- Equivalence between `IsNegligible` (superpolynomial decay) and the standard inverse-polynomial
characterization: for every positive polynomially bounded function `p`, eventually
`ε n < 1 / p n` (Definition 2.2, `main.tex:197-199`). -/
theorem isNegligible_iff_inv_poly (ε : ℕ → ℝ≥0) :
    IsNegligible ε ↔
      ∀ p : ℕ → ℕ, Cslib.PolynomiallyBounded p → (∀ n, 0 < p n) →
        ∃ N : ℕ, ∀ n > N, (ε n : ℝ) < 1 / (p n : ℝ) := by
  constructor
  · intro hε p hp hpos
    have hp2 : Cslib.PolynomiallyBounded (fun n => 2 * p n) := by fun_prop
    have hpos2 : ∀ n, 0 < 2 * p n := fun n => Nat.mul_pos (by decide) (hpos n)
    obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (hε.eventually_le_inv_polynomial hp2 hpos2)
    refine ⟨N, fun n hn => ?_⟩
    have hle := hN n (Nat.le_of_lt hn)
    have hpn : (0 : ℝ) < (p n : ℝ) := Nat.cast_pos.mpr (hpos n)
    have hlt : (1 : ℝ) / ((2 * p n : ℕ) : ℝ) < 1 / (p n : ℝ) := by
      push_cast
      rw [div_lt_div_iff₀ (by positivity) hpn]
      linarith
    exact lt_of_le_of_lt hle hlt
  · intro h
    rw [IsNegligible, negligible_iff]
    intro k δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt (δ⁻¹ : ℝ)
    let c : ℕ := max 1 m
    have hcpos : 0 < c := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 m)
    let p : ℕ → ℕ := fun n => c * (n + 1) ^ k
    have hp : Cslib.PolynomiallyBounded p := by
      change Cslib.PolynomiallyBounded (fun n => c * (n + 1) ^ k)
      fun_prop
    have hpos : ∀ n, 0 < p n := fun n =>
      Nat.mul_pos hcpos (pow_pos (Nat.succ_pos n) k)
    obtain ⟨N, hN⟩ := h p hp hpos
    refine ⟨N + 1, fun n hn => ?_⟩
    have hlt := hN n (Nat.lt_of_succ_le hn)
    have hpn : (0 : ℝ) < (p n : ℝ) := Nat.cast_pos.mpr (hpos n)
    have hmul : (p n : ℝ) * (ε n : ℝ) < 1 := by
      rwa [lt_div_iff₀ hpn, mul_comm] at hlt
    have hnk : ((n : ℝ) ^ k) ≤ ((n + 1 : ℕ) : ℝ) ^ k := by
      gcongr
      exact_mod_cast Nat.le_succ n
    have hδpos : (0 : ℝ) < (δ : ℝ) := hδ
    have hc_gt : (δ : ℝ)⁻¹ < (c : ℝ) :=
      lt_of_lt_of_le hm (by exact_mod_cast le_max_right 1 m)
    have hstep : (c : ℝ) * ((n : ℝ) ^ k * (ε n : ℝ)) < 1 := by
      have h1 : (c : ℝ) * ((n : ℝ) ^ k * (ε n : ℝ)) ≤ (p n : ℝ) * (ε n : ℝ) := by
        have hpeq : (p n : ℝ) = (c : ℝ) * ((n + 1 : ℕ) : ℝ) ^ k := by
          simp only [p, Nat.cast_mul, Nat.cast_pow]
        rw [hpeq, mul_assoc]
        gcongr
      exact lt_of_le_of_lt h1 hmul
    have hres : (n : ℝ) ^ k * (ε n : ℝ) < (δ : ℝ) := by
      have hc_real : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hcpos
      have h1 : (1 : ℝ) < (c : ℝ) * (δ : ℝ) := by
        have := (inv_lt_iff_one_lt_mul₀ hδpos).mp hc_gt
        linarith
      nlinarith
    exact_mod_cast hres

/-! ### Definition 2.3: Pseudorandom generators (`main.tex:208-222`) -/

/-- A pseudorandom generator with expansion factor `l` (Definition 2.3,
`main.tex:208-219`). -/
public abbrev IsPRG (G : List Bool → List Bool) (l : ℕ → ℕ) : Prop :=
  Cslib.Crypto.PseudorandomGenerator G l

/-- A PRG's output distribution on uniform `n`-bit seeds is computationally indistinguishable from
the uniform distribution on `{0, 1}^{l(n)}` (`main.tex:212-216`). -/
theorem isPRG_indistinguishable {G : List Bool → List Bool} {l : ℕ → ℕ}
    (hG : IsPRG G l) :
    ComputationallyIndistinguishable (generatorEnsemble G)
      (fun n => Cslib.BitString.uniformList (l n)) :=
  hG.indistinguishable

/-- The expansion factor `l` of a PRG is polynomially bounded (`main.tex:209`). -/
theorem isPRG_expansion_polyBounded {G : List Bool → List Bool} {l : ℕ → ℕ}
    (hG : IsPRG G l) :
    ∃ c d : ℕ, ∀ n, l n ≤ c * (n + 1) ^ d :=
  hG.length_le

/-- Yao's next-bit characterization (distinguisher-to-predictor direction, `main.tex:220`):
any distinguisher's advantage is at most the sum of the next-bit prediction advantages across
positions. -/
theorem yao_distinguisher_le_sum_nextBit {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m : ℕ}
    (G : PRG.Generator Seed (Fin m → Bool)) (D : PRG.Adversary (Fin m → Bool)) :
    G.advantage D ≤ ∑ i : Fin m, G.predictionAdvantage i (PRG.nextBitPredictor D i) :=
  G.advantage_le_sum_predictionAdvantage D

/-- Yao's next-bit characterization (predictor-to-distinguisher direction, `main.tex:220`):
any predictor for bit `i` induces a distinguisher with the same advantage. -/
theorem yao_nextBit_to_distinguisher {Seed : Type*} [Fintype Seed] [Nonempty Seed] {m : ℕ}
    (G : PRG.Generator Seed (Fin m → Bool)) (i : Fin m)
    (P : PRG.Adversary (Fin i → Bool)) :
    G.advantage (PRG.predictionTest i P) = G.predictionAdvantage i P :=
  G.advantage_predictionTest i P

/-- The next-bit prediction experiment (`main.tex:220`): draw a uniform `n`-bit seed `s`,
compute `y = G s`, run the predictor `P` on the `i`-bit prefix `y.take i`, and output `true` iff
`P` predicts bit `i` (`y.getD i false`). -/
noncomputable def nextBitGame (G : List Bool → List Bool)
    (P : ℕ → List Bool → ProbComp Bool) (n i : ℕ) : ProbComp Bool := do
  let s ← Cslib.BitString.sampleList n
  let y := G s
  let b ← P n (y.take i)
  return b == y.getD i false

/-- Uniform asymptotic next-bit unpredictability (`main.tex:220`): every uniform PPT predictor
`P` has a negligible function `ε` uniformly bounding its prediction advantage
`|Pr[P(n, (G s).take i) = (G s)[i]] - 1 / 2|` across all output positions `i < l n`. -/
def IsNextBitUnpredictable (G : List Bool → List Bool) (l : ℕ → ℕ) : Prop :=
  ∀ P : ℕ → List Bool → ProbComp Bool, IsPPT encBool P →
    ∃ ε : ℕ → ℝ≥0, IsNegligible ε ∧
      ∀ n, ∀ i < l n,
        Game.advantage (ProbComp.eval (nextBitGame G P n i))
          (ProbComp.eval (ProbComp.uniform Bool)) ≤ ε n

private noncomputable def nextBitCalibratedDistinguisher (G : List Bool → List Bool)
    (l : ℕ → ℕ) (P : ℕ → List Bool → ProbComp Bool) : Distinguisher := fun n w => do
  let j ← Cslib.ProbComp.sampleDyadicIndex (l n)
  if j < l n then
    calibratedTest
      (nextBitGame G P n j)
      (ProbComp.uniform Bool)
      ((fun b => b == w.getD j false) <$> P n (w.take j))
  else
    pure false

private theorem isPPT_nextBitCalibratedDistinguisher {G : List Bool → List Bool} {l : ℕ → ℕ}
    {P : ℕ → List Bool → ProbComp Bool}
    (hg : ComputableInPolyTime G encBits encBits)
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hP : IsPPT encBool P) :
    IsPPT encBool (nextBitCalibratedDistinguisher G l P) := by
  have hreal : IsPPTOn (encPair (encPair encUnary encBits) encUnary) encBool
      (fun p => nextBitGame G P p.1.1 p.2) := by
    ppt [nextBitGame]
  have hideal : IsPPTOn (encPair (encPair encUnary encBits) encUnary) encBool
      (fun _ => ProbComp.uniform Bool) :=
    isPPTOn_uniform_bool _
  have hchal : IsPPTOn (encPair (encPair encUnary encBits) encUnary) encBool
      (fun p => (fun b => b == p.1.2.getD p.2 false) <$> P p.1.1 (p.1.2.take p.2)) := by
    ppt
  have hcal : IsPPTOn (encPair (encPair encUnary encBits) encUnary) encBool
      (fun p => calibratedTest (nextBitGame G P p.1.1 p.2) (ProbComp.uniform Bool)
        ((fun b => b == p.1.2.getD p.2 false) <$> P p.1.1 (p.1.2.take p.2))) :=
    isPPTOn_calibratedTest hreal hideal hchal
  ppt [nextBitCalibratedDistinguisher]

private noncomputable def distinguisherToNextBitPredictor (l : ℕ → ℕ)
    (D : Distinguisher) : ℕ → List Bool → ProbComp Bool := fun n pref =>
  if pref.length < l n then
    bitPredictor fun r => do
      let tail ← Cslib.BitString.sampleList (l n - pref.length - 1)
      D n (pref ++ (if r then [true] else [false]) ++ tail)
  else
    pure false

private theorem isPPT_distinguisherToNextBitPredictor {l : ℕ → ℕ} {D : Distinguisher}
    (hl : ComputableInPolyTime l encUnary encUnary)
    (hD : IsPPT encBool D) :
    IsPPT encBool (distinguisherToNextBitPredictor l D) := by
  have htest : IsPPTOn (encPair (encPair encUnary encBits) encBool) encBool
      (fun p => do
        let tail ← Cslib.BitString.sampleList (l p.1.1 - p.1.2.length - 1)
        D p.1.1 (p.1.2 ++ (if p.2 then [true] else [false]) ++ tail)) := by
    ppt
  have hbit : IsPPTOn (encPair encUnary encBits) encBool
      (fun q => bitPredictor fun r => do
        let tail ← Cslib.BitString.sampleList (l q.1 - q.2.length - 1)
        D q.1 (q.2 ++ (if r then [true] else [false]) ++ tail)) :=
    isPPTOn_bitPredictor htest
  ppt [distinguisherToNextBitPredictor]

private theorem eval_uniformList_nextBit_true {m j : ℕ} (hj : j < m)
    (μ : List Bool → PMF Bool) :
    ((Cslib.BitString.uniformList m).bind fun w =>
      (μ (w.take j)).map fun b => b == w.getD j false) true = (2 : ENNReal)⁻¹ := by
  have hm : m = j + ((m - j - 1) + 1) := by omega
  rw [hm, Cslib.BitString.uniformList_add]
  simp only [PMF.bind_bind, PMF.map_bind, Cslib.BitString.uniformList_succ, PMF.bind_map]
  rw [PMF.bind_apply]
  have hinner : ∀ front ∈ (Cslib.BitString.uniformList j).support,
      ((PMF.uniformOfFintype Bool).bind fun r =>
        (Cslib.BitString.uniformList (m - j - 1)).bind fun back =>
          (μ ((front ++ r :: back).take j)).map fun b =>
            b == (front ++ r :: back).getD j false) true = (2 : ENNReal)⁻¹ := by
    intro front hfront
    have hflen : front.length = j := Cslib.BitString.length_of_mem_support_uniformList hfront
    have htake : ∀ r back, (front ++ r :: back).take j = front := by
      intro r back
      simp [hflen]
    have hget : ∀ r back, (front ++ r :: back).getD j false = r := by
      intro r back
      simp [List.getD_eq_getElem?_getD, hflen]
    simp_rw [htake, hget, PMF.bind_const]
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
      Fintype.card_bool, Nat.cast_ofNat]
    rw [tsum_bool, tsum_bool, tsum_bool]
    simp only [Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.not_false,
      Bool.true_eq_false, ↓reduceIte, zero_add, add_zero]
    rw [← mul_add, add_comm ((μ front) false),
      Cslib.Probability.PMF.apply_true_add_apply_false (μ front), mul_one]
  calc
    ∑' front, Cslib.BitString.uniformList j front *
        ((PMF.uniformOfFintype Bool).bind fun r =>
          (Cslib.BitString.uniformList (m - j - 1)).bind fun back =>
            (μ ((front ++ r :: back).take j)).map fun b =>
              b == (front ++ r :: back).getD j false) true
      = ∑' front, Cslib.BitString.uniformList j front * (2 : ENNReal)⁻¹ := by
          refine tsum_congr fun front => ?_
          by_cases hf : front ∈ (Cslib.BitString.uniformList j).support
          · rw [hinner front hf]
          · have h0 : Cslib.BitString.uniformList j front = 0 := by
              simpa [PMF.mem_support_iff] using hf
            simp [h0]
    _ = (∑' front, Cslib.BitString.uniformList j front) * (2 : ENNReal)⁻¹ := ENNReal.tsum_mul_right
    _ = (2 : ENNReal)⁻¹ := by simp

private theorem toReal_calibratedTest_bind {α : Type} (μ : PMF α)
    (real ideal : ProbComp Bool) (C : α → PMF Bool) :
    ((μ.bind fun x =>
        (ProbComp.eval (bitPredictor fun trial => if trial then real else ideal)).bind fun d =>
          (C x).map fun r => r == d) true).toReal =
      1 / 2 + (Pr[real] - Pr[ideal]) * (((μ.bind C) true).toReal - 1 / 2) := by
  let dir := ProbComp.eval (bitPredictor fun trial => if trial then real else ideal)
  have hcomm : (μ.bind fun x => dir.bind fun d => (C x).map fun r => r == d) =
      dir.bind fun d => (μ.bind C).map fun r => r == d := by
    rw [PMF.bind_comm]
    congr 1
    funext d
    simp [PMF.map_bind]
  rw [hcomm, PMF.bind_apply]
  have hsum : (∑' d : Bool, dir d * ((μ.bind C).map fun r => r == d) true).toReal =
      (dir true).toReal * ((μ.bind C) true).toReal +
        (dir false).toReal * ((μ.bind C) false).toReal := by
    rw [tsum_bool, ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)) (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _))]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    have hmapT : ((μ.bind C).map fun r => r == true) true = (μ.bind C) true := by
      simp [PMF.map_apply]
    have hmapF : ((μ.bind C).map fun r => r == false) true = (μ.bind C) false := by
      simp [PMF.map_apply]
    rw [hmapT, hmapF, add_comm]
  have hdirF : (dir false).toReal = 1 - (dir true).toReal :=
    Cslib.Probability.PMF.toReal_false_eq_one_sub dir
  have hCF : ((μ.bind C) false).toReal = 1 - ((μ.bind C) true).toReal :=
    Cslib.Probability.PMF.toReal_false_eq_one_sub (μ.bind C)
  have hbias := bitPredictor_bias (fun trial => if trial then real else ideal) true
  have hdirT : (dir true).toReal = 1 / 2 + (Pr[real] - Pr[ideal]) / 2 := by
    have heq : (fun guess => guess == true) = id := by
      funext g
      cases g <;> rfl
    have hdir_eq : (dir true).toReal =
        Pr[(fun guess => guess == true) <$>
          bitPredictor fun trial => if trial then real else ideal] := by
      simp only [dir, heq, id_map]
    rw [hdir_eq]
    simp only [Bool.false_eq_true, ↓reduceIte] at hbias
    linarith
  rw [hsum, hdirF, hCF, hdirT]
  ring

private theorem prob_uniform_bool : Pr[ProbComp.uniform Bool] = 1 / 2 := by
  rw [ProbComp.eval_uniform]
  simp

/-- **Yao's next-bit theorem (PRG implies next-bit unpredictability, `main.tex:220`)**:
every pseudorandom generator `IsPRG G l` is uniformly next-bit unpredictable against all
uniform PPT predictors. -/
theorem isNextBitUnpredictable_of_isPRG {G : List Bool → List Bool} {l : ℕ → ℕ}
    (hG : IsPRG G l) : IsNextBitUnpredictable G l := by
  intro P hP
  let D := nextBitCalibratedDistinguisher G l P
  have hD : IsPPT encBool D :=
    isPPT_nextBitCalibratedDistinguisher hG.polyTime hG.polyTime_length hP
  have hnegD : IsNegligible (fun n => Game.advantage
      (distinguishingGame (generatorEnsemble G n) (D n))
      (distinguishingGame (Cslib.BitString.uniformList (l n)) (D n))) :=
    hG.indistinguishable D hD
  have hpoly_dyadic : Cslib.PolynomiallyBounded (fun n => Cslib.Probability.dyadicSize (l n)) := by
    obtain ⟨c, d, hcd⟩ := hG.length_le
    refine Cslib.PolynomiallyBounded.of_forall_le (2 * (c + 1)) d fun n => ?_
    calc
      Cslib.Probability.dyadicSize (l n) ≤ 2 * (l n + 1) := Cslib.Probability.dyadicSize_le (l n)
      _ ≤ 2 * (c * (n + 1) ^ d + 1) := by gcongr; exact hcd n
      _ ≤ 2 * (c * (n + 1) ^ d + (n + 1) ^ d) := by
          gcongr
          exact Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
      _ = 2 * (c + 1) * (n + 1) ^ d := by ring
  let advD : ℕ → ℝ≥0 := fun n => Game.advantage
    (distinguishingGame (generatorEnsemble G n) (D n))
    (distinguishingGame (Cslib.BitString.uniformList (l n)) (D n))
  let ε : ℕ → ℝ≥0 := fun n =>
    NNReal.sqrt ((Cslib.Probability.dyadicSize (l n) : ℝ≥0) * advD n)
  have hε : IsNegligible ε := by
    refine Negligible.sqrt ?_
    exact hnegD.polynomiallyBounded_mul hpoly_dyadic
  refine ⟨ε, hε, fun n i hi => ?_⟩
  have hreal_eq : ProbComp.eval (prgRealGame G D n) =
      (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (l n)))).bind fun j =>
        if j.val < l n then
          (Cslib.BitString.uniformList n).bind fun s =>
            ProbComp.eval (calibratedTest (nextBitGame G P n j.val) (ProbComp.uniform Bool)
              ((fun b => b == (G s).getD j.val false) <$> P n ((G s).take j.val)))
        else PMF.pure false := by
    simpa [prgRealGame, D, nextBitCalibratedDistinguisher, Cslib.BitString.eval_sampleList] using
      Cslib.ProbComp.eval_bind_sampleDyadicIndex_guard (Cslib.BitString.sampleList n) (l n)
        (fun j s => calibratedTest (nextBitGame G P n j) (ProbComp.uniform Bool)
          ((fun b => b == (G s).getD j false) <$> P n ((G s).take j))) false
  have hideal_eq : ProbComp.eval (prgIdealGame l D n) =
      (PMF.uniformOfFintype (Fin (Cslib.Probability.dyadicSize (l n)))).bind fun j =>
        if j.val < l n then
          (Cslib.BitString.uniformList (l n)).bind fun w : List Bool =>
            ProbComp.eval (calibratedTest (nextBitGame G P n j.val) (ProbComp.uniform Bool)
              ((fun b => b == w.getD j.val false) <$> P n (w.take j.val)))
        else PMF.pure false := by
    simpa [prgIdealGame, D, nextBitCalibratedDistinguisher, Cslib.BitString.eval_sampleList] using
      Cslib.ProbComp.eval_bind_sampleDyadicIndex_guard (Cslib.BitString.sampleList (l n)) (l n)
        (fun j (w : List Bool) => calibratedTest (nextBitGame G P n j) (ProbComp.uniform Bool)
          ((fun b => b == w.getD j false) <$> P n (w.take j))) false
  have hterm_real : ∀ j < l n,
      (((Cslib.BitString.uniformList n).bind fun s =>
          ProbComp.eval (calibratedTest (nextBitGame G P n j) (ProbComp.uniform Bool)
            ((fun b => b == (G s).getD j false) <$> P n ((G s).take j)))) true).toReal =
        1 / 2 + (Pr[nextBitGame G P n j] - 1 / 2) ^ 2 := by
    intro j _
    have heq : (fun s => ProbComp.eval (calibratedTest (nextBitGame G P n j)
        (ProbComp.uniform Bool)
        ((fun b => b == (G s).getD j false) <$> P n ((G s).take j)))) =
        (fun s => (ProbComp.eval (bitPredictor fun trial =>
          if trial then nextBitGame G P n j else ProbComp.uniform Bool)).bind fun d =>
            ((ProbComp.eval (P n ((G s).take j))).map
              (fun b => b == (G s).getD j false)).map fun r => r == d) := by
      funext s
      simp [calibratedTest, pmf_norm]
    rw [heq, toReal_calibratedTest_bind, prob_uniform_bool]
    have hnb : ((Cslib.BitString.uniformList n).bind fun s =>
        (ProbComp.eval (P n ((G s).take j))).map fun b => b == (G s).getD j false) =
        ProbComp.eval (nextBitGame G P n j) := by
      simp [nextBitGame, Cslib.BitString.eval_sampleList, pmf_norm]
    rw [hnb]
    change 1 / 2 + (Pr[nextBitGame G P n j] - 1 / 2) * (Pr[nextBitGame G P n j] - 1 / 2) =
      1 / 2 + (Pr[nextBitGame G P n j] - 1 / 2) ^ 2
    ring
  have hterm_ideal : ∀ j < l n,
      (((Cslib.BitString.uniformList (l n)).bind fun w =>
          ProbComp.eval (calibratedTest (nextBitGame G P n j) (ProbComp.uniform Bool)
            ((fun b => b == w.getD j false) <$> P n (w.take j)))) true).toReal =
        1 / 2 := by
    intro j hj
    have heq : (fun w : List Bool => ProbComp.eval (calibratedTest (nextBitGame G P n j)
        (ProbComp.uniform Bool)
        ((fun b => b == w.getD j false) <$> P n (w.take j)))) =
        (fun w : List Bool => (ProbComp.eval (bitPredictor fun trial =>
          if trial then nextBitGame G P n j else ProbComp.uniform Bool)).bind fun d =>
            ((ProbComp.eval (P n (w.take j))).map
              (fun b => b == w.getD j false)).map fun r => r == d) := by
      funext w
      simp [calibratedTest, pmf_norm]
    rw [heq, toReal_calibratedTest_bind, prob_uniform_bool]
    have hhalf : (((Cslib.BitString.uniformList (l n)).bind fun w =>
        (ProbComp.eval (P n (w.take j))).map fun b => b == w.getD j false) true).toReal =
        1 / 2 := by
      rw [eval_uniformList_nextBit_true hj (fun p => ProbComp.eval (P n p))]
      norm_num
    rw [hhalf]
    ring
  have hdiff : Pr[prgRealGame G D n] - Pr[prgIdealGame l D n] =
      (∑ j : Fin (Cslib.Probability.dyadicSize (l n)),
        if j.val < l n then (Pr[nextBitGame G P n j.val] - 1 / 2) ^ 2 else 0) /
          (Cslib.Probability.dyadicSize (l n) : ℝ) := by
    rw [hreal_eq, hideal_eq]
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
    have hfin_real : ∀ j : Fin (Cslib.Probability.dyadicSize (l n)),
        ((Cslib.Probability.dyadicSize (l n) : ENNReal)⁻¹ *
          (if j.val < l n then
            (Cslib.BitString.uniformList n).bind fun s =>
              ProbComp.eval (calibratedTest (nextBitGame G P n j.val) (ProbComp.uniform Bool)
                ((fun b => b == (G s).getD j.val false) <$> P n ((G s).take j.val)))
          else PMF.pure false) true) ≠ ⊤ := by
      intro j
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr
        (Cslib.Probability.dyadicSize_pos (l n)).ne')) (PMF.apply_ne_top _ _)
    have hfin_ideal : ∀ j : Fin (Cslib.Probability.dyadicSize (l n)),
        ((Cslib.Probability.dyadicSize (l n) : ENNReal)⁻¹ *
          (if j.val < l n then
            (Cslib.BitString.uniformList (l n)).bind fun w =>
              ProbComp.eval (calibratedTest (nextBitGame G P n j.val) (ProbComp.uniform Bool)
                ((fun b => b == w.getD j.val false) <$> P n (w.take j.val)))
          else PMF.pure false) true) ≠ ⊤ := by
      intro j
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr
        (Cslib.Probability.dyadicSize_pos (l n)).ne')) (PMF.apply_ne_top _ _)
    rw [tsum_fintype, tsum_fintype, ENNReal.toReal_sum (fun j _ => hfin_real j),
      ENNReal.toReal_sum (fun j _ => hfin_ideal j), ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    by_cases hj : j.val < l n
    · simp only [hj, ↓reduceIte]
      rw [hterm_real j.val hj, hterm_ideal j.val hj]
      ring
    · simp only [hj, ↓reduceIte, PMF.pure_apply]
      ring
  have hi_dyadic : i < Cslib.Probability.dyadicSize (l n) :=
    lt_trans hi (Cslib.Probability.lt_dyadicSize (l n))
  let iFin : Fin (Cslib.Probability.dyadicSize (l n)) := ⟨i, hi_dyadic⟩
  have hsq_le : (Pr[nextBitGame G P n i] - 1 / 2) ^ 2 ≤
      ∑ j : Fin (Cslib.Probability.dyadicSize (l n)),
        if j.val < l n then (Pr[nextBitGame G P n j.val] - 1 / 2) ^ 2 else 0 := by
    have hnonneg : ∀ j : Fin (Cslib.Probability.dyadicSize (l n)),
        0 ≤ if j.val < l n then (Pr[nextBitGame G P n j.val] - 1 / 2) ^ 2 else 0 := by
      intro j
      split_ifs <;> positivity
    calc
      (Pr[nextBitGame G P n i] - 1 / 2) ^ 2
        = if iFin.val < l n then (Pr[nextBitGame G P n iFin.val] - 1 / 2) ^ 2 else 0 := by
            simp [iFin, hi]
      _ ≤ ∑ j : Fin (Cslib.Probability.dyadicSize (l n)),
            if j.val < l n then (Pr[nextBitGame G P n j.val] - 1 / 2) ^ 2 else 0 :=
          Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ iFin)
  have hdypos : (0 : ℝ) < (Cslib.Probability.dyadicSize (l n) : ℝ) :=
    Nat.cast_pos.mpr (Cslib.Probability.dyadicSize_pos (l n))
  have hadv_eq : (advD n : ℝ) = |Pr[prgRealGame G D n] - Pr[prgIdealGame l D n]| := by
    simp only [advD, eval_prgRealGame, eval_prgIdealGame, Game.coe_advantage]
    rfl
  have hle_mul : (Pr[nextBitGame G P n i] - 1 / 2) ^ 2 ≤
      (Cslib.Probability.dyadicSize (l n) : ℝ) * (advD n : ℝ) := by
    have h1 : (Pr[nextBitGame G P n i] - 1 / 2) ^ 2 / (Cslib.Probability.dyadicSize (l n) : ℝ) ≤
        Pr[prgRealGame G D n] - Pr[prgIdealGame l D n] := by
      rw [hdiff]
      exact div_le_div_of_nonneg_right hsq_le hdypos.le
    have h2 : Pr[prgRealGame G D n] - Pr[prgIdealGame l D n] ≤ (advD n : ℝ) := by
      rw [hadv_eq]
      exact le_abs_self _
    have h3 : (Pr[nextBitGame G P n i] - 1 / 2) ^ 2 /
        (Cslib.Probability.dyadicSize (l n) : ℝ) ≤ (advD n : ℝ) := h1.trans h2
    calc
      (Pr[nextBitGame G P n i] - 1 / 2) ^ 2
        = (Pr[nextBitGame G P n i] - 1 / 2) ^ 2 / (Cslib.Probability.dyadicSize (l n) : ℝ) *
            (Cslib.Probability.dyadicSize (l n) : ℝ) := by field_simp
      _ ≤ (advD n : ℝ) * (Cslib.Probability.dyadicSize (l n) : ℝ) :=
          mul_le_mul_of_nonneg_right h3 hdypos.le
      _ = (Cslib.Probability.dyadicSize (l n) : ℝ) * (advD n : ℝ) := mul_comm _ _
  have hnb_adv : (Game.advantage (ProbComp.eval (nextBitGame G P n i))
      (ProbComp.eval (ProbComp.uniform Bool)) : ℝ) = |Pr[nextBitGame G P n i] - 1 / 2| := by
    rw [Game.coe_advantage]
    change |Pr[nextBitGame G P n i] - Pr[ProbComp.uniform Bool]| = _
    rw [prob_uniform_bool]
  rw [← NNReal.coe_le_coe, hnb_adv]
  calc
    |Pr[nextBitGame G P n i] - 1 / 2|
      = Real.sqrt ((Pr[nextBitGame G P n i] - 1 / 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((Cslib.Probability.dyadicSize (l n) : ℝ) * (advD n : ℝ)) :=
        Real.sqrt_le_sqrt hle_mul
    _ = (ε n : ℝ) := by
        simp only [ε, Real.coe_sqrt, NNReal.coe_mul, NNReal.coe_natCast]

private noncomputable def prgHybrid (G : List Bool → List Bool) (l : ℕ → ℕ)
    (n k : ℕ) : PMF (List Bool) :=
  (Cslib.BitString.uniformList n).bind fun s =>
    (Cslib.BitString.uniformList (l n - k)).map fun tail =>
      (G s).take k ++ tail

private theorem prgHybrid_zero (G : List Bool → List Bool) (l : ℕ → ℕ) (n : ℕ) :
    prgHybrid G l n 0 = Cslib.BitString.uniformList (l n) := by
  simp only [prgHybrid, Nat.sub_zero, List.take_zero, List.nil_append]
  have hid : (fun tail : List Bool => tail) = id := rfl
  simp only [hid, PMF.map_id, PMF.bind_const]

private theorem prgHybrid_last {G : List Bool → List Bool} {l : ℕ → ℕ}
    (hlen : ∀ s, (G s).length = l s.length) (n : ℕ) :
    prgHybrid G l n (l n) = generatorEnsemble G n := by
  rw [prgHybrid, Nat.sub_self, Cslib.BitString.uniformList_zero]
  simp only [pmf_norm, List.append_nil, generatorEnsemble, Cslib.BitString.uniformList]
  rw [PMF.map]
  congr 1
  funext x
  have hxlen : (G (List.ofFn x)).length = l n := by
    rw [hlen, List.length_ofFn]
  simp [List.take_of_length_le hxlen.le]

private theorem toReal_uniformList_bind {α : Type} (n : ℕ) (f : List Bool → PMF α) (a : α) :
    (((Cslib.BitString.uniformList n).bind f) a).toReal =
      ∑ x : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * (f (List.ofFn x) a).toReal := by
  rw [Cslib.BitString.uniformList, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  simp only [Function.comp_apply]
  have hfin : ∀ x : Fin n → Bool,
      (PMF.uniformOfFintype (Fin n → Bool) x * f (List.ofFn x) a) ≠ ⊤ := fun x =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [ENNReal.toReal_sum (fun x _ => hfin x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  simp

private theorem nextBitGame_distinguisherToNextBitPredictor
    {G : List Bool → List Bool} {l : ℕ → ℕ}
    (hlen : ∀ s, (G s).length = l s.length) (D : Distinguisher) (n i : ℕ)
    (hi : i < l n) :
    Pr[nextBitGame G (distinguisherToNextBitPredictor l D) n i] - 1 / 2 =
      (((prgHybrid G l n (i + 1)).bind fun w => ProbComp.eval (D n w)) true).toReal -
        (((prgHybrid G l n i).bind fun w => ProbComp.eval (D n w)) true).toReal := by
  have hnb : ProbComp.eval (nextBitGame G (distinguisherToNextBitPredictor l D) n i) =
      (Cslib.BitString.uniformList n).bind fun s =>
        (ProbComp.eval (distinguisherToNextBitPredictor l D n ((G s).take i))).map
          fun b => b == (G s).getD i false := by
    simp [nextBitGame, Cslib.BitString.eval_sampleList, pmf_norm]
  change (ProbComp.eval (nextBitGame G (distinguisherToNextBitPredictor l D) n i) true).toReal -
      1 / 2 = _
  rw [hnb, toReal_uniformList_bind]
  have h1 :
      (((prgHybrid G l n (i + 1)).bind fun w => ProbComp.eval (D n w)) true).toReal =
        ∑ x : Fin n → Bool, (2 ^ n : ℝ)⁻¹ *
          (((Cslib.BitString.uniformList (l n - i - 1)).bind fun tail =>
            ProbComp.eval (D n ((G (List.ofFn x)).take i ++
              (if (G (List.ofFn x)).getD i false then [true] else [false]) ++
              tail))) true).toReal := by
    simp only [prgHybrid, PMF.bind_bind]
    rw [toReal_uniformList_bind]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2
    refine congr_arg (fun p : PMF Bool => p true) ?_
    rw [PMF.bind_map]
    have hxlen : (G (List.ofFn x)).length = l n := by
      rw [hlen, List.length_ofFn]
    have hix : i < (G (List.ofFn x)).length := hxlen ▸ hi
    have htake : (G (List.ofFn x)).take (i + 1) =
        (G (List.ofFn x)).take i ++
          (if (G (List.ofFn x)).getD i false then [true] else [false]) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hix, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hix]
      simp only [Option.toList_some, Option.getD_some]
      cases (G (List.ofFn x))[i] <;> rfl
    have hsub : l n - (i + 1) = l n - i - 1 := by omega
    rw [hsub]
    congr 1
    funext tail
    simp [htake, List.append_assoc]
  have h0 :
      (((prgHybrid G l n i).bind fun w => ProbComp.eval (D n w)) true).toReal =
        ∑ x : Fin n → Bool, (2 ^ n : ℝ)⁻¹ *
          (((PMF.uniformOfFintype Bool).bind fun r =>
            (Cslib.BitString.uniformList (l n - i - 1)).bind fun tail =>
              ProbComp.eval (D n ((G (List.ofFn x)).take i ++
                (if r then [true] else [false]) ++ tail))) true).toReal := by
    simp only [prgHybrid, PMF.bind_bind]
    rw [toReal_uniformList_bind]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2
    refine congr_arg (fun p : PMF Bool => p true) ?_
    have hsub : l n - i = (l n - i - 1) + 1 := by omega
    rw [hsub, Cslib.BitString.uniformList_succ, PMF.bind_map, PMF.bind_bind]
    congr 1
    funext r
    rw [PMF.bind_map]
    congr 1
    funext tail
    cases r <;> simp [List.append_assoc]
  rw [h1, h0, ← Finset.sum_sub_distrib]
  have hhalf : (1 / 2 : ℝ) = ∑ _x : Fin n → Bool, (2 ^ n : ℝ)⁻¹ * (1 / 2 : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have hpow : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  conv_lhs => rhs; rw [hhalf]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hxlen : (G (List.ofFn x)).length = l n := by
    rw [hlen, List.length_ofFn]
  have hpref : ((G (List.ofFn x)).take i).length < l n := by
    rw [List.length_take, hxlen, min_eq_left hi.le]
    exact hi
  let test : Bool → ProbComp Bool := fun r => do
    let tail ← Cslib.BitString.sampleList (l n - i - 1)
    D n ((G (List.ofFn x)).take i ++ (if r then [true] else [false]) ++ tail)
  have hpred :
      ((ProbComp.eval (distinguisherToNextBitPredictor l D n
          ((G (List.ofFn x)).take i))).map
        (fun b => b == (G (List.ofFn x)).getD i false) true).toReal =
        1 / 2 + Pr[test ((G (List.ofFn x)).getD i false)] -
          (Pr[test false] + Pr[test true]) / 2 := by
    have hif : distinguisherToNextBitPredictor l D n ((G (List.ofFn x)).take i) =
        bitPredictor test := by
      simp [distinguisherToNextBitPredictor, test, hi, hxlen, min_eq_left hi.le]
    have hbias := bitPredictor_bias test ((G (List.ofFn x)).getD i false)
    have hlhs :
        ((ProbComp.eval (distinguisherToNextBitPredictor l D n
            ((G (List.ofFn x)).take i))).map
          (fun b => b == (G (List.ofFn x)).getD i false) true).toReal =
          Pr[(fun guess => guess == (G (List.ofFn x)).getD i false) <$> bitPredictor test] := by
      rw [hif]
      simp [pmf_norm]
    rw [hlhs]
    linarith
  have havg :
      (((PMF.uniformOfFintype Bool).bind fun r =>
          (Cslib.BitString.uniformList (l n - i - 1)).bind fun tail =>
            ProbComp.eval (D n ((G (List.ofFn x)).take i ++
              (if r then [true] else [false]) ++ tail))) true).toReal =
        (Pr[test false] + Pr[test true]) / 2 := by
    have hev : ∀ r, ProbComp.eval (test r) =
        (Cslib.BitString.uniformList (l n - i - 1)).bind fun tail =>
          ProbComp.eval (D n ((G (List.ofFn x)).take i ++
            (if r then [true] else [false]) ++ tail)) :=
      fun r => by simp [test, Cslib.BitString.eval_sampleList, pmf_norm]
    simp_rw [← hev]
    rw [PMF.bind_apply, tsum_bool, ENNReal.toReal_add
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    change (2 : ℝ)⁻¹ * Pr[test false] + (2 : ℝ)⁻¹ * Pr[test true] = _
    ring
  have hreal_term :
      (((Cslib.BitString.uniformList (l n - i - 1)).bind fun tail =>
          ProbComp.eval (D n ((G (List.ofFn x)).take i ++
            (if (G (List.ofFn x)).getD i false then [true] else [false]) ++ tail))) true).toReal =
        Pr[test ((G (List.ofFn x)).getD i false)] := by
    have hev : ProbComp.eval (test ((G (List.ofFn x)).getD i false)) =
        (Cslib.BitString.uniformList (l n - i - 1)).bind fun tail =>
          ProbComp.eval (D n ((G (List.ofFn x)).take i ++
            (if (G (List.ofFn x)).getD i false then [true] else [false]) ++ tail)) := by
      simp [test, Cslib.BitString.eval_sampleList, pmf_norm]
    rw [← hev]
  rw [hpred, havg, hreal_term]
  ring

/-- **Yao's next-bit theorem (next-bit unpredictability implies PRG, `main.tex:220`)**:
any deterministic polynomial-time stretching generator that is uniformly next-bit unpredictable
is a pseudorandom generator `IsPRG G l`. -/
theorem isPRG_of_isNextBitUnpredictable {G : List Bool → List Bool} {l : ℕ → ℕ}
    (hpoly : ComputableInPolyTime G encBits encBits)
    (hlen : ∀ s, (G s).length = l s.length)
    (hstretch : ∀ n, n < l n)
    (hunpred : IsNextBitUnpredictable G l) :
    IsPRG G l := by
  refine PseudorandomGenerator.of_indistinguishable hpoly hlen hstretch ?_
  intro D hD
  have hl : ComputableInPolyTime l encUnary encUnary := PRG.polyTime_length hpoly hlen
  let P := distinguisherToNextBitPredictor l D
  have hP : IsPPT encBool P := isPPT_distinguisherToNextBitPredictor hl hD
  obtain ⟨ε, hε, hbound⟩ := hunpred P hP
  have hpoly_l : Cslib.PolynomiallyBounded l := by
    obtain ⟨c, d, hcd⟩ := hpoly.polyBounded_length.exists_le
    exact Cslib.PolynomiallyBounded.of_forall_le c d fun n => by
      simpa [hlen] using hcd (List.replicate n false)
  have hneg_mul : IsNegligible (fun n => (l n : ℝ≥0) * ε n) :=
    hε.polynomiallyBounded_mul hpoly_l
  refine negligible_of_le hneg_mul fun n => ?_
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  have hsum_eq :
      (Game.succProbability (distinguishingGame (generatorEnsemble G n) (D n)) : ℝ) -
        Game.succProbability (distinguishingGame (Cslib.BitString.uniformList (l n)) (D n)) =
        ∑ i ∈ Finset.range (l n), (Pr[nextBitGame G P n i] - 1 / 2) := by
    have htele :
        ∑ i ∈ Finset.range (l n),
          ((((prgHybrid G l n (i + 1)).bind fun w => ProbComp.eval (D n w)) true).toReal -
            (((prgHybrid G l n i).bind fun w => ProbComp.eval (D n w)) true).toReal) =
          (((prgHybrid G l n (l n)).bind fun w => ProbComp.eval (D n w)) true).toReal -
            (((prgHybrid G l n 0).bind fun w => ProbComp.eval (D n w)) true).toReal :=
      Finset.sum_range_sub (fun k =>
        (((prgHybrid G l n k).bind fun w => ProbComp.eval (D n w)) true).toReal) (l n)
    have hcongr :
        ∑ i ∈ Finset.range (l n), (Pr[nextBitGame G P n i] - 1 / 2) =
          ∑ i ∈ Finset.range (l n),
            ((((prgHybrid G l n (i + 1)).bind fun w => ProbComp.eval (D n w)) true).toReal -
              (((prgHybrid G l n i).bind fun w => ProbComp.eval (D n w)) true).toReal) :=
      Finset.sum_congr rfl fun i hi =>
        nextBitGame_distinguisherToNextBitPredictor hlen D n i (Finset.mem_range.mp hi)
    rw [hcongr, htele, prgHybrid_last hlen n, prgHybrid_zero G l n]
    rfl
  rw [hsum_eq]
  calc
    |∑ i ∈ Finset.range (l n), (Pr[nextBitGame G P n i] - 1 / 2)|
      ≤ ∑ i ∈ Finset.range (l n), |Pr[nextBitGame G P n i] - 1 / 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (l n), (ε n : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hbi := hbound n i (Finset.mem_range.mp hi)
        rw [← NNReal.coe_le_coe, Game.coe_advantage] at hbi
        have hunif : (Game.succProbability (ProbComp.eval (ProbComp.uniform Bool)) : ℝ) = 1 / 2 :=
          prob_uniform_bool
        simpa [hunif] using hbi
    _ = ((l n : ℝ≥0) * ε n : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Yao's next-bit characterization of pseudorandom generators (`main.tex:220`)**:
a deterministic polynomial-time stretching generator `(G, l)` is a pseudorandom generator
`IsPRG G l` if and only if it is uniformly next-bit unpredictable `IsNextBitUnpredictable G l`. -/
theorem isPRG_iff_isNextBitUnpredictable {G : List Bool → List Bool} {l : ℕ → ℕ}
    (hpoly : ComputableInPolyTime G encBits encBits)
    (hlen : ∀ s, (G s).length = l s.length)
    (hstretch : ∀ n, n < l n) :
    IsPRG G l ↔ IsNextBitUnpredictable G l :=
  ⟨isNextBitUnpredictable_of_isPRG,
    isPRG_of_isNextBitUnpredictable hpoly hlen hstretch⟩



/-- PRG-based XOR stream encryption (`main.tex:222`): XOR the PRG output `G s` bitwise with the
plaintext `msg`. -/
@[expose]
def prgXorEncrypt (G : List Bool → List Bool) (s msg : List Bool) : List Bool :=
  List.zipWith Bool.xor (G s) msg

/-- XOR stream encryption with `G s` is its own decryption when `msg.length ≤ (G s).length`. -/
theorem prgXorEncrypt_involutive (G : List Bool → List Bool) (s msg : List Bool)
    (hlen : msg.length ≤ (G s).length) :
    prgXorEncrypt G s (prgXorEncrypt G s msg) = msg := by
  apply List.ext_getElem
  · simp [prgXorEncrypt, hlen]
  · intro i hi₁ hi₂
    have hiG : i < (G s).length := lt_of_lt_of_le hi₂ hlen
    simp [prgXorEncrypt, List.getElem_zipWith]

/-- One-time ciphertext indistinguishability of PRG-based XOR encryption (`main.tex:222`):
under a PRG `G` with expansion `l`, encryptions of any two polynomial-time message families `m₀`,
`m₁` of length `l n` are computationally indistinguishable. -/
theorem prgXorEncrypt_indistinguishable {G : List Bool → List Bool} {l : ℕ → ℕ}
    (hG : IsPRG G l) {m₀ m₁ : ℕ → List Bool}
    (hm₀_poly : ComputableInPolyTime m₀ encUnary encBits)
    (hm₁_poly : ComputableInPolyTime m₁ encUnary encBits)
    (hm₀_len : ∀ n, (m₀ n).length = l n)
    (hm₁_len : ∀ n, (m₁ n).length = l n) :
    ComputationallyIndistinguishable
      (fun n => (Cslib.BitString.uniformList n).map fun s => prgXorEncrypt G s (m₀ n))
      (fun n => (Cslib.BitString.uniformList n).map fun s => prgXorEncrypt G s (m₁ n)) := by
  have hind := hG.indistinguishable
  have hxor (m : ℕ → List Bool) (hm : ComputableInPolyTime m encUnary encBits) :
      ComputableInPolyTime (fun p : ℕ × List Bool => List.zipWith Bool.xor p.2 (m p.1))
        (encPair encUnary encBits) encBits := by
    have hp := ComputableInPolyTime.id' (encIn := encPair encUnary encBits)
    exact ComputableInPolyTime.bitsZipWithInput Bool.xor hp.snd' (hm.comp hp.fst')
  have h0 := hind.map (f := fun n pad => List.zipWith Bool.xor pad (m₀ n)) (hxor m₀ hm₀_poly)
  have h1 := hind.map (f := fun n pad => List.zipWith Bool.xor pad (m₁ n)) (hxor m₁ hm₁_poly)
  have heq0 :
      (fun n => (generatorEnsemble G n).map (fun pad => List.zipWith Bool.xor pad (m₀ n))) =
        (fun n => (Cslib.BitString.uniformList n).map fun s => prgXorEncrypt G s (m₀ n)) := by
    funext n
    simp [generatorEnsemble, prgXorEncrypt, PMF.map_comp, Function.comp_def]
  have heq1 :
      (fun n => (generatorEnsemble G n).map (fun pad => List.zipWith Bool.xor pad (m₁ n))) =
        (fun n => (Cslib.BitString.uniformList n).map fun s => prgXorEncrypt G s (m₁ n)) := by
    funext n
    simp [generatorEnsemble, prgXorEncrypt, PMF.map_comp, Function.comp_def]
  have hunif0 :
      (fun n => (Cslib.BitString.uniformList (l n)).map
        (fun pad => List.zipWith Bool.xor pad (m₀ n))) =
        (fun n => Cslib.BitString.uniformList (l n)) := by
    funext n
    rw [← hm₀_len n, Cslib.BitString.uniformList_map_zipWith_xor]
  have hunif1 :
      (fun n => (Cslib.BitString.uniformList (l n)).map
        (fun pad => List.zipWith Bool.xor pad (m₁ n))) =
        (fun n => Cslib.BitString.uniformList (l n)) := by
    funext n
    rw [← hm₁_len n, Cslib.BitString.uniformList_map_zipWith_xor]
  rw [heq0, hunif0] at h0
  rw [heq1, hunif1] at h1
  exact h0.trans h1.symm

/-! ### Definition 2.4: One-way functions and permutations (`main.tex:230-244`) -/

/-- A one-way function `f : {0, 1}* → {0, 1}*` (Definition 2.4,
`main.tex:230-240`). -/
public abbrev IsOWF (f : List Bool → List Bool) : Prop :=
  Cslib.Crypto.OneWay f

/-- A one-way permutation (bijective length-preserving OWF, `main.tex:244`). -/
public abbrev IsOWP (f : List Bool → List Bool) : Prop :=
  Cslib.Crypto.OneWayPermutation f

/-- Every one-way function implies the existence of a pseudorandom generator with arbitrary
polynomial-time stretch `n + k(n)` (HILL theorem; strengthens `main.tex:244`). -/
theorem exists_prg_of_owf {f : List Bool → List Bool} (hf : IsOWF f)
    {count : ℕ → ℕ} (hcount : ComputableInPolyTime count encUnary encUnary)
    (hpos : ∀ n, 0 < count n) :
    ∃ G : List Bool → List Bool, IsPRG G (fun n => n + count n) := by
  obtain ⟨G₁, hG₁⟩ := hf.exists_pseudorandomGenerator
  exact ⟨_, PRGStretch.pseudorandomGenerator hG₁ hcount hpos⟩

/-- If there exists a one-way permutation, then there exists a pseudorandom generator
(`main.tex:244`). -/
theorem exists_prg_of_owp {f : List Bool → List Bool} (hf : IsOWP f) :
    ∃ G : List Bool → List Bool, IsPRG G (fun n => n + 1) :=
  hf.oneWay.exists_pseudorandomGenerator

end Papers.arxiv_2405_03038
