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

public import Papers.arxiv_2409_12744.Definitions
public import CslibFrontier.Crypto.Computational.OneWay.Amplification
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.Finset.Sampling
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Probability.BitString.List.All
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.PPT

/-!
# Infinitely-Often Weak-to-Strong Amplification and Uniform Inverter Extraction

This module proves:

* `Papers.arxiv_2409_12744.WeakIOOneWay.exists_ioOneWay`: every infinitely-often weak one-way
  function yields an infinitely-often strong one-way function (`IOOneWay`), preserving the
  underlying infinite hardness schedule via output normalization, `parallelCore`, and strictly
  monotone `OneWayReindex.reindex`.
* `Papers.arxiv_2409_12744.exists_ppt_inverter_frequently_of_not_oneWay`: if no strong one-way
  function exists (`¬ ∃ F, OneWay F`), every polynomial-time function can be inverted by a uniform
  strict PPT inverter with probability at least `1 - 1 / q(n)` for infinitely many `n`.
* `Papers.arxiv_2409_12744.exists_ppt_inverter_eventually_of_not_ioOneWay`: if no
  infinitely-often one-way function exists (`¬ ∃ F, IOOneWay F`), every polynomial-time function
  can be inverted by a single uniform strict PPT inverter with probability at least `1 - 1 / q(n)`
  for all sufficiently large `n` (via countable exhaustion of universal-TM canonical PPT inverters
  and finite inverter combination).
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Crypto Cslib.Probability Cslib.BitString Filter
open Cslib.Kolmogorov.DescriptionMethod Turing Turing.MultiTapeTM
open Cslib.Kolmogorov.DescriptionMethod Turing.MultiTapeTM.Universal
open scoped BigOperators ENNReal NNReal

/-! ### Part 1: Infinitely-often weak-to-strong amplification (`WeakIOOneWay → IOOneWay`) -/

/-- Infinitely-often `α`-weak one-wayness restricted to an infinite set `I ⊆ ℕ`. -/
structure WeakIOOneWayAt (f : List Bool → List Bool) (I : Set ℕ) (α : ℕ → ℝ) : Prop where
  /-- Hardness set `I` is infinite. -/
  infinite : I.Infinite
  /-- Deterministic polynomial-time computability. -/
  polyTime : ComputableInPolyTime f encBits encBits
  /-- Every uniform PPT inverter succeeds with probability `< 1 - α n` eventually on `I`. -/
  weak : ∀ adversary : Inverter, IsPPT encBits adversary →
    ∀ᶠ n in atTop, n ∈ I →
      (Game.succProbability (ProbComp.eval (inversionGame f adversary n)) : ℝ) < 1 - α n

theorem WeakIOOneWayAt.of_le {f : List Bool → List Bool} {I : Set ℕ} {α₁ α₂ : ℕ → ℝ}
    (hI : I.Infinite) (hf : ComputableInPolyTime f encBits encBits)
    (hα : ∀ᶠ n in atTop, α₁ n < α₂ n)
    (h : ∀ adversary : Inverter, IsPPT encBits adversary →
      ∀ᶠ n in atTop, n ∈ I →
        (Game.succProbability (ProbComp.eval (inversionGame f adversary n)) : ℝ) ≤
          1 - α₂ n) :
    WeakIOOneWayAt f I α₁ := by
  refine ⟨hI, hf, fun adversary hPPT => ?_⟩
  filter_upwards [h adversary hPPT, hα] with n hn hlt hnI
  linarith [hn hnI]

theorem WeakIOOneWayAt.normalize {f : List Bool → List Bool} {I : Set ℕ} {α : ℕ → ℝ}
    (hf : WeakIOOneWayAt f I α) (bound : ℕ → ℕ)
    (hbound : ComputableInPolyTime bound encUnary encUnary) :
    WeakIOOneWayAt (OneWayNormalization.normalize f bound) I α := by
  refine ⟨hf.infinite, OneWayNormalization.computableInPolyTime_normalize hf.polyTime hbound,
    fun adversary hPPT => ?_⟩
  have hreduce : IsPPT encBits (fun n image =>
      adversary n (BitString.padWord (bound n) image)) := by ppt
  filter_upwards [hf.weak _ hreduce] with n hn hnI
  exact (mod_cast OneWayNormalization.inversion_le f bound adversary n : _ ≤ _).trans_lt
    (hn hnI)

/-- Every `WeakIOOneWay` yields a fixed-output-length normalized `g` on the same infinite set `I`
with a strictly monotone polynomial `q` (`q(n) ≥ n + 1`). -/
theorem WeakIOOneWay.exists_fixedOutputLength {f : List Bool → List Bool} (hf : WeakIOOneWay f) :
    ∃ (g : List Bool → List Bool) (outLen : ℕ → ℕ) (I : Set ℕ) (q : Polynomial ℕ),
      I.Infinite ∧ (∀ n, n + 1 ≤ q.eval n) ∧ StrictMono q.eval ∧
      ComputableInPolyTime outLen encUnary encUnary ∧
      (∀ input, (g input).length = outLen input.length) ∧
      WeakIOOneWayAt g I (fun n => 1 / ((q.eval n : ℕ) : ℝ)) := by
  obtain ⟨c, d, hsize⟩ := hf.polyTime.polyBounded_length.exists_le
  obtain ⟨I, q₀, hI, hq₀_pos, hweak⟩ := hf.infinite_weak
  let bound (n : ℕ) := c * (n + 1) ^ d
  let g := OneWayNormalization.normalize f bound
  let q : Polynomial ℕ := q₀ + Polynomial.X + 1
  have hq_eval (n : ℕ) : q.eval n = q₀.eval n + n + 1 := by simp [q]
  have hf_at : WeakIOOneWayAt f I (fun n => 1 / ((q.eval n : ℕ) : ℝ)) := by
    refine WeakIOOneWayAt.of_le hI hf.polyTime (Eventually.of_forall fun n => ?_) hweak
    have hpos : (0 : ℝ) < (q₀.eval n : ℕ) := Nat.cast_pos.mpr (hq₀_pos n)
    refine one_div_lt_one_div_of_lt hpos ?_
    exact_mod_cast (by rw [hq_eval]; omega : q₀.eval n < q.eval n)
  refine ⟨g, fun n => 2 * bound n + 1, I, q, hI, fun n => by rw [hq_eval]; omega,
    fun a b hab => ?_, by fun_prop, fun input => BitString.length_padWord (hsize input),
    hf_at.normalize bound (by fun_prop)⟩
  dsimp only
  rw [hq_eval a, hq_eval b]
  have hmon : q₀.eval a ≤ q₀.eval b := q₀.monotone_eval hab.le
  omega

section AmplificationHelpers

private theorem inv_two_mul_le_one {m : ℕ} (hm : 0 < m) : 1 / (2 * (m : ℝ)) ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_one_of_le₀ (by linarith) (by positivity)

private theorem pow_one_sub_inv_two_mul_le {q : ℕ} (hq : 0 < q) (r : ℕ) :
    (1 - 1 / (2 * (q : ℝ))) ^ (2 * q * r) ≤ (1 / 2 : ℝ) ^ r := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hα1 : 1 / (2 * (q : ℝ)) ≤ 1 := inv_two_mul_le_one hq
  have hbase : (1 - 1 / (2 * (q : ℝ))) ^ (2 * q) ≤ 1 / 2 :=
    one_sub_pow_le_half (by positivity) hα1 (by push_cast; field_simp; rfl)
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hα1) _) hbase r

private theorem pow_one_sub_le_inv_two_mul {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    (1 - 1 / (2 * (m : ℝ))) ^ (4 * q * m) ≤ 1 / (2 * (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := Real.one_sub_pow_le_one_div_one_add_mul (by positivity) (inv_two_mul_le_one hm)
    (4 * q * m)
  have hmul : ((4 * q * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 2 * (q : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hmul] at h
  exact h.trans (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one))

private theorem io_amplification_real_bound {n q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    {famProb invProb gProb : ENNReal} (hinv_top : invProb ≠ ⊤) (hg_top : gProb ≠ ⊤)
    (hpar : famProb ≤ gProb ^ (2 * q * (n + 1)) +
      (2 * q * (n + 1) : ℕ) * ENNReal.ofReal (1 / (2 * ((2 * q * (n + 1) * p : ℕ) : ℝ))))
    (hgood : gProb ≤ invProb +
      (1 - ENNReal.ofReal (1 / (2 * ((2 * q * (n + 1) * p : ℕ) : ℝ)))) ^
        (4 * q * (2 * q * (n + 1) * p)))
    (hweak : invProb.toReal < 1 - 1 / (q : ℝ))
    (hgeom : ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ 1 / (p : ℝ)) :
    famProb.toReal ≤ 1 / (p : ℝ) := by
  let k : ℕ := 2 * q * (n + 1)
  let m_np : ℕ := k * p
  have hk_pos : 0 < k := Nat.mul_pos (Nat.mul_pos (by decide) hq) (Nat.succ_pos n)
  have hm_pos : 0 < m_np := Nat.mul_pos hk_pos hp
  let θ : ℝ := 1 / (2 * (m_np : ℝ))
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le_one : θ ≤ 1 := inv_two_mul_le_one hm_pos
  let c : ENNReal := ENNReal.ofReal θ
  have h1mc_top : (1 - c) ^ (4 * q * m_np) ≠ ⊤ :=
    ENNReal.pow_ne_top (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hgood_real : gProb.toReal ≤ invProb.toReal + (1 - θ) ^ (4 * q * m_np) := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hinv_top, h1mc_top⟩) hgood
    rwa [ENNReal.toReal_add hinv_top h1mc_top, ENNReal.toReal_pow, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hθ_nonneg, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ_le_one)] at hle
  have ht_pow : (1 - θ) ^ (4 * q * m_np) ≤ 1 / (2 * (q : ℝ)) :=
    pow_one_sub_le_inv_two_mul hq hm_pos
  have hgood_lt : gProb.toReal ≤ 1 - 1 / (2 * (q : ℝ)) :=
    hgood_real.trans ((add_le_add hweak.le ht_pow).trans_eq (by ring))
  have hgood_pow_le : gProb.toReal ^ k ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hgood_lt k).trans
      (pow_one_sub_inv_two_mul_le hq (n + 1))
  have hk_top : (k : ENNReal) * c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ENNReal.ofReal_ne_top
  have hg_pow_top : gProb ^ k ≠ ⊤ := ENNReal.pow_ne_top hg_top
  have hpar_real : famProb.toReal ≤ gProb.toReal ^ k + (k : ℝ) * θ := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg_pow_top, hk_top⟩) hpar
    rwa [ENNReal.toReal_add hg_pow_top hk_top, ENNReal.toReal_pow,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hθ_nonneg] at hle
  have hk_θ : (k : ℝ) * θ = 1 / (2 * (p : ℝ)) := by
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    dsimp [θ, m_np]; push_cast; field_simp
  have hgeom_w : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / (2 * (p : ℝ)) := by
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hgeom) (by norm_num)).trans_eq (by ring)
  exact hpar_real.trans ((add_le_add (hgood_pow_le.trans hgeom_w) hk_θ.le).trans_eq (by ring))

private def pickPreimageIO (f : List Bool → List Bool) (y : List Bool)
    (cands : List (List Bool)) : List Bool :=
  (cands.filter (fun z => f z == y)).headD []

private theorem eval_pickPreimageIO {f : List Bool → List Bool} {y : List Bool}
    {cands : List (List Bool)} {x' : List Bool} (hx' : x' ∈ cands) (heq : f x' = y) :
    f (pickPreimageIO f y cands) = y := by
  have hmem : x' ∈ cands.filter (fun z => f z == y) :=
    List.mem_filter.mpr ⟨hx', beq_iff_eq.mpr heq⟩
  unfold pickPreimageIO
  cases h : cands.filter (fun z => f z == y) with
  | nil => simp [h] at hmem
  | cons a l =>
    have ha : a ∈ cands.filter (fun z => f z == y) := h ▸ List.mem_cons_self ..
    simpa [List.headD] using beq_iff_eq.mp (List.mem_filter.mp ha).2

private def slotCandIO (k w : ℕ → ℕ) (f : List Bool → List Bool)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (n : ℕ) (y seed : List Bool) (j : ℕ) : List Bool :=
  BitString.listRow (w n) j
    (evalA (n, OneWayAmplification.plantedImage k w f n j y (seed.take (k n * w n)))
      (seed.drop (k n * w n)))

private def megaTrialIO (k w : ℕ → ℕ) (f : List Bool → List Bool)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (n : ℕ) (y seed : List Bool) : List Bool :=
  pickPreimageIO f y ((List.range (k n)).map (slotCandIO k w f evalA n y seed))

private theorem eval_megaTrialIO_of_slotCand {k w : ℕ → ℕ} {f : List Bool → List Bool}
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    {n : ℕ} {y seed : List Bool} {j : ℕ} (hj : j < k n)
    (h : f (slotCandIO k w f evalA n y seed j) = y) :
    f (megaTrialIO k w f evalA n y seed) = y :=
  eval_pickPreimageIO (List.mem_map_of_mem (List.mem_range.mpr hj)) h

private def runTrialsIO (k w t seedLen : ℕ → ℕ) (f : List Bool → List Bool)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (n : ℕ) (y allSeeds : List Bool) : List Bool :=
  pickPreimageIO f y
    ((List.range (t n)).map (fun r =>
      megaTrialIO k w f evalA n y (BitString.listRow (seedLen n) r allSeeds)))

private theorem runTrialsIO_fail_imp_all_fail {k w t seedLen : ℕ → ℕ} {f : List Bool → List Bool}
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    {n : ℕ} {y allSeeds : List Bool}
    (hfail : (f (runTrialsIO k w t seedLen f evalA n y allSeeds) == y) = false) :
    ((List.range (t n)).all (fun r =>
      !(f (megaTrialIO k w f evalA n y (BitString.listRow (seedLen n) r allSeeds)) == y))) =
      true := by
  rw [List.all_eq_true]
  intro r hr
  rw [Bool.not_eq_true']
  by_cases h : f (megaTrialIO k w f evalA n y (BitString.listRow (seedLen n) r allSeeds)) == y
  · have hrun : f (runTrialsIO k w t seedLen f evalA n y allSeeds) = y :=
      eval_pickPreimageIO (List.mem_map_of_mem hr) (beq_iff_eq.mp h)
    exact False.elim (Bool.false_ne_true (hfail.symm.trans (beq_iff_eq.mpr hrun)))
  · exact Bool.eq_false_iff.mpr h

private theorem computable_pickPreimageIO {α : Type} {input : α ↪ List Bool}
    {f : List Bool → List Bool} {y : α → List Bool} {cands : α → List (List Bool)}
    (hf : ComputableInPolyTime f encBits encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hcands : ComputableInPolyTime cands input (encList encBits)) :
    ComputableInPolyTime (fun a => pickPreimageIO f (y a) (cands a)) input encBits := by
  fun_prop [pickPreimageIO]

private theorem computable_plantedImageIO {α : Type} {input : α ↪ List Bool}
    {k w : ℕ → ℕ} {f : List Bool → List Bool}
    {n j : α → ℕ} {y Z : α → List Bool}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hf : ComputableInPolyTime f encBits encBits)
    (hn : ComputableInPolyTime n input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hy : ComputableInPolyTime y input encBits)
    (hZ : ComputableInPolyTime Z input encBits) :
    ComputableInPolyTime
      (fun a => OneWayAmplification.plantedImage k w f (n a) (j a) (y a) (Z a))
      input encBits := by
  unfold OneWayAmplification.plantedImage
  apply ComputableInPolyTime.flatMapToBitsWithInput
    (ComputableInPolyTime.range.comp (hk.comp hn))
  have hfst := ComputableInPolyTime.fst input encUnary
  have hsnd := ComputableInPolyTime.snd input encUnary
  have hrow := ComputableInPolyTime.bitsRowWithInput
    ((hw.comp hn).comp hfst) hsnd (hZ.comp hfst)
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_beq' hsnd (hj.comp hfst))
    (hy.comp hfst) (hf.comp hrow)

private theorem computable_slotCandIO {α : Type} {input : α ↪ List Bool}
    {k w : ℕ → ℕ} {f : List Bool → List Bool}
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    {n j : α → ℕ} {y seed : α → List Bool}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hf : ComputableInPolyTime f encBits encBits)
    (hevalA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits)
    (hn : ComputableInPolyTime n input encUnary)
    (hj : ComputableInPolyTime j input encUnary)
    (hy : ComputableInPolyTime y input encBits)
    (hseed : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime
      (fun a => slotCandIO k w f evalA (n a) (y a) (seed a) (j a)) input encBits := by
  unfold slotCandIO
  have hkw : ComputableInPolyTime (fun a => k (n a) * w (n a)) input encUnary :=
    ComputableInPolyTime.unary_mul.comp ((hk.comp hn).prod (hw.comp hn))
  have hZ : ComputableInPolyTime (fun a => (seed a).take (k (n a) * w (n a)))
      input encBits :=
    ComputableInPolyTime.bitsTakeWithInput hseed hkw
  have hcoins : ComputableInPolyTime (fun a => (seed a).drop (k (n a) * w (n a)))
      input encBits :=
    ComputableInPolyTime.bitsDropWithInput hseed hkw
  have hplant := computable_plantedImageIO hk hw hf hn hj hy hZ
  have hout := hevalA.comp ((hn.prod hplant).prod hcoins)
  exact ComputableInPolyTime.bitsRowWithInput (hw.comp hn) hj hout

private theorem computable_megaTrialIO {α : Type} {input : α ↪ List Bool}
    {k w : ℕ → ℕ} {f : List Bool → List Bool}
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    {n : α → ℕ} {y seed : α → List Bool}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hf : ComputableInPolyTime f encBits encBits)
    (hevalA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits)
    (hn : ComputableInPolyTime n input encUnary)
    (hy : ComputableInPolyTime y input encBits)
    (hseed : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime
      (fun a => megaTrialIO k w f evalA (n a) (y a) (seed a)) input encBits := by
  unfold megaTrialIO
  apply computable_pickPreimageIO hf hy
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp (hk.comp hn))
  have hfst := ComputableInPolyTime.fst input encUnary
  have hsnd := ComputableInPolyTime.snd input encUnary
  exact computable_slotCandIO hk hw hf hevalA
    (hn.comp hfst) hsnd (hy.comp hfst) (hseed.comp hfst)

private theorem computable_runTrialsIO {α : Type} {input : α ↪ List Bool}
    {k w t seedLen : ℕ → ℕ} {f : List Bool → List Bool}
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    {n : α → ℕ} {y allSeeds : α → List Bool}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hseedLen : ComputableInPolyTime seedLen encUnary encUnary)
    (hf : ComputableInPolyTime f encBits encBits)
    (hevalA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits)
    (hn : ComputableInPolyTime n input encUnary)
    (hy : ComputableInPolyTime y input encBits)
    (hallSeeds : ComputableInPolyTime allSeeds input encBits) :
    ComputableInPolyTime
      (fun a => runTrialsIO k w t seedLen f evalA (n a) (y a) (allSeeds a)) input encBits := by
  unfold runTrialsIO
  apply computable_pickPreimageIO hf hy
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp (ht.comp hn))
  have hfst := ComputableInPolyTime.fst input encUnary
  have hsnd := ComputableInPolyTime.snd input encUnary
  have hrow := ComputableInPolyTime.bitsRowWithInput
    ((hseedLen.comp hn).comp hfst) hsnd (hallSeeds.comp hfst)
  exact computable_megaTrialIO hk hw hf hevalA (hn.comp hfst) (hy.comp hfst) hrow

private theorem slot_event_eq_plantedIO {k w : ℕ → ℕ} {f : List Bool → List Bool}
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (n B : ℕ) (good : List Bool → Bool) {j : ℕ} (hj : j < k n) :
    (((BitString.uniformList (k n * w n)).bind (fun X =>
      (BitString.uniformList B).map (fun coins =>
        !good (BitString.listRow (w n) j X) &&
          (f (BitString.listRow (w n) j
              (evalA (n, OneWayAmplification.parallelCore k w f n X) coins)) ==
            f (BitString.listRow (w n) j X))))) true) =
    (((BitString.uniformList (w n)).bind (fun x =>
      (BitString.uniformList (k n * w n + B)).map (fun seed =>
        !good x && (f (slotCandIO k w f evalA n (f x) seed j) == f x)))) true) := by
  congr 1
  conv_lhs =>
    rw [← BitString.uniformList_replaceRow (w n) (k n) ⟨j, hj⟩, PMF.bind_bind]
  apply PMF.bind_congr_on_support
  intro x hx
  have hx_len : x.length = w n := BitString.length_of_mem_support_uniformList hx
  rw [PMF.bind_map]
  simp only [Function.comp_def, PMF.map]
  rw [← BitString.uniformList_bind_split (k n * w n) B]
  simp only [BitString.listRow_replaceRow hx_len _ hj, ↓reduceIte,
    OneWayAmplification.parallelCore_replaceRow f n j hx_len, slotCandIO]

private noncomputable def goodInputIO (k w : ℕ → ℕ) (f : List Bool → List Bool)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (n seedLen : ℕ) (c : ENNReal) (x : List Bool) : Bool :=
  @decide (∃ j < k n, c ≤
    ((BitString.uniformList seedLen).map (fun seed =>
      f (slotCandIO k w f evalA n (f x) seed j) == f x)) true)
    (Classical.propDecidable _)

private theorem parallelCore_inversion_leIO {k w outLen : ℕ → ℕ} {f : List Bool → List Bool}
    (hlen : ∀ x, (f x).length = outLen x.length)
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (n B : ℕ) (c : ENNReal) :
    let good := goodInputIO k w f evalA n (k n * w n + B) c
    (((BitString.uniformList (k n * w n)).bind (fun X =>
      (BitString.uniformList B).map (fun coins =>
        OneWayAmplification.parallelCore k w f n
          (evalA (n, OneWayAmplification.parallelCore k w f n X) coins) ==
            OneWayAmplification.parallelCore k w f n X))) true) ≤
      (((BitString.uniformList (w n)).map good) true) ^ (k n) + (k n : ENNReal) * c := by
  classical
  intro good
  let joint : PMF (List Bool × List Bool) :=
    (BitString.uniformList (k n * w n)).bind (fun X =>
      (BitString.uniformList B).map (fun coins => (X, coins)))
  let E (p : List Bool × List Bool) : Bool :=
    OneWayAmplification.parallelCore k w f n
      (evalA (n, OneWayAmplification.parallelCore k w f n p.1) p.2) ==
      OneWayAmplification.parallelCore k w f n p.1
  let E₀ (p : List Bool × List Bool) : Bool :=
    (List.range (k n)).all (fun j => good (BitString.listRow (w n) j p.1))
  let F (j : ℕ) (p : List Bool × List Bool) : Bool :=
    !good (BitString.listRow (w n) j p.1) &&
      (f (BitString.listRow (w n) j
          (evalA (n, OneWayAmplification.parallelCore k w f n p.1) p.2)) ==
        f (BitString.listRow (w n) j p.1))
  have hjoint_map (G : List Bool × List Bool → Bool) :
      (joint.map G) true =
        ((BitString.uniformList (k n * w n)).bind (fun X =>
          (BitString.uniformList B).map (fun coins => G (X, coins)))) true := by
    simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hsplit : ∀ p ∈ joint.support, E p = true →
      E₀ p = true ∨ ((List.range (k n)).any (fun j => F j p)) = true := by
    rintro ⟨X, coins⟩ _ hE
    by_cases h0 : E₀ (X, coins) = true
    · exact Or.inl h0
    · right
      obtain ⟨j, hj_mem, hj_bad⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr h0)
      rw [List.any_eq_true]
      refine ⟨j, hj_mem, ?_⟩
      have hrow_eq := OneWayAmplification.parallelCore_eq_imp_row_eq hlen (beq_iff_eq.mp hE)
        (List.mem_range.mp hj_mem)
      simp [F, Bool.eq_false_iff.mpr hj_bad, hrow_eq]
  have hle1 : (joint.map E) true ≤
      (joint.map E₀) true + ∑ j ∈ Finset.range (k n), (joint.map (F j)) true :=
    (PMF.map_true_le_add joint hsplit).trans
      (add_le_add_right (PMF.map_any_range_true_le_sum joint (k n) F) _)
  have hE0_eq : (joint.map E₀) true =
      (((BitString.uniformList (w n)).map good) true) ^ (k n) := by
    rw [hjoint_map E₀]
    have hbind : ((BitString.uniformList (k n * w n)).bind (fun X =>
        (BitString.uniformList B).map (fun coins => E₀ (X, coins)))) =
      (BitString.uniformList (k n * w n)).map (fun X =>
        (List.range (k n)).all (fun j => good (BitString.listRow (w n) j X))) := by
      simp only [E₀, PMF.map, Function.comp_def, PMF.bind_const]
    rw [hbind, BitString.uniformList_all_listRow_true]
  have hF_le : ∀ j ∈ Finset.range (k n), (joint.map (F j)) true ≤ c := by
    intro j hj
    have hj_lt : j < k n := Finset.mem_range.mp hj
    rw [hjoint_map (F j), slot_event_eq_plantedIO n B good hj_lt]
    refine PMF.bind_apply_le_on_support _ fun x _ => ?_
    by_cases hgx : good x = true
    · simp [hgx]
    · have hgf : good x = false := Bool.eq_false_iff.mpr hgx
      simpa [hgf] using le_of_not_ge fun hlt =>
        decide_eq_false_iff_not.mp hgf ⟨j, hj_lt, hlt⟩
  have hsum_le : ∑ j ∈ Finset.range (k n), (joint.map (F j)) true ≤ (k n : ENNReal) * c := by
    simpa using Finset.sum_le_sum hF_le
  rw [← hjoint_map E]
  exact hle1.trans (by rw [hE0_eq]; exact add_le_add_right hsum_le _)

private theorem good_prob_le_runTrialsIO {k w t seedLen : ℕ → ℕ} {f : List Bool → List Bool}
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (n : ℕ) (c : ENNReal) :
    let good := goodInputIO k w f evalA n (seedLen n) c
    (((BitString.uniformList (w n)).map good) true) ≤
      (((BitString.uniformList (w n)).bind (fun x =>
        (BitString.uniformList (t n * seedLen n)).map (fun allSeeds =>
          f (runTrialsIO k w t seedLen f evalA n (f x) allSeeds) == f x))) true) +
        (1 - c) ^ (t n) := by
  intro good
  let joint : PMF (List Bool × List Bool) :=
    (BitString.uniformList (w n)).bind (fun x =>
      (BitString.uniformList (t n * seedLen n)).map (fun allSeeds => (x, allSeeds)))
  let G (p : List Bool × List Bool) : Bool := good p.1
  let S (p : List Bool × List Bool) : Bool :=
    f (runTrialsIO k w t seedLen f evalA n (f p.1) p.2) == f p.1
  let R (p : List Bool × List Bool) : Bool :=
    good p.1 && !(f (runTrialsIO k w t seedLen f evalA n (f p.1) p.2) == f p.1)
  have hjoint_map (H : List Bool × List Bool → Bool) :
      (joint.map H) true =
        ((BitString.uniformList (w n)).bind (fun x =>
          (BitString.uniformList (t n * seedLen n)).map
            (fun allSeeds => H (x, allSeeds)))) true := by
    simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hsplit : ∀ p ∈ joint.support, G p = true → S p = true ∨ R p = true := by
    rintro ⟨x, allSeeds⟩ _ hG
    by_cases hS : S (x, allSeeds) = true
    · exact Or.inl hS
    · exact Or.inr (by simp [G, R, S, hG, Bool.eq_false_iff.mpr hS])
  have hG_eq : (joint.map G) true = ((BitString.uniformList (w n)).map good) true := by
    rw [hjoint_map G]
    simp only [G, PMF.map, Function.comp_def, PMF.bind_const]
  have hR_le : (joint.map R) true ≤ (1 - c) ^ (t n) := by
    rw [hjoint_map R]
    refine PMF.bind_apply_le_on_support _ fun x _ => ?_
    by_cases hgx : good x = true
    · obtain ⟨j, hj_lt, hj_c⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hgx
      let succSeed (seed : List Bool) : Bool :=
        f (megaTrialIO k w f evalA n (f x) seed) == f x
      let failSeed (seed : List Bool) : Bool := !succSeed seed
      have hle_all :
          ((BitString.uniformList (t n * seedLen n)).map (fun allSeeds => R (x, allSeeds))) true ≤
            ((BitString.uniformList (t n * seedLen n)).map (fun allSeeds =>
              (List.range (t n)).all (fun r =>
                failSeed (BitString.listRow (seedLen n) r allSeeds)))) true := by
        refine PMF.map_true_mono _ fun allSeeds _ hR_true => ?_
        dsimp [R] at hR_true
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hR_true
        exact runTrialsIO_fail_imp_all_fail hR_true.2
      rw [BitString.uniformList_all_listRow_true] at hle_all
      refine hle_all.trans (pow_le_pow_left' ?_ (t n))
      have hsucc_ge : c ≤ ((BitString.uniformList (seedLen n)).map succSeed) true :=
        hj_c.trans (PMF.map_true_mono _ fun seed _ hs =>
          beq_iff_eq.mpr (eval_megaTrialIO_of_slotCand hj_lt (beq_iff_eq.mp hs)))
      rw [show failSeed = fun seed => !succSeed seed from rfl, PMF.map_not_true]
      exact tsub_le_tsub_left hsucc_ge 1
    · simp [R, Bool.eq_false_iff.mpr hgx]
  have h1 := PMF.map_true_le_add joint hsplit
  rw [hG_eq, hjoint_map S] at h1
  exact h1.trans (add_le_add_right hR_le _)

end AmplificationHelpers

/-- **Infinitely-often Yao Hardness Amplification**:
Every infinitely-often weak one-way function (`WeakIOOneWay`) yields an infinitely-often strong
one-way function (`IOOneWay`). -/
theorem WeakIOOneWay.exists_ioOneWay {f : List Bool → List Bool} (hf : WeakIOOneWay f) :
    ∃ F : List Bool → List Bool, IOOneWay F := by
  classical
  obtain ⟨g, outLen, I, q, hI_inf, _hq_ge, hq_strict, houtLen, hlen, hg_at⟩ :=
    hf.exists_fixedOutputLength
  have hq_pos : ∀ N, 0 < q.eval N := fun N => by have := _hq_ge N; omega
  let w : ℕ → ℕ := fun n => n + 1
  let k : ℕ → ℕ := fun n => 2 * q.eval (w n) * w n
  let m : ℕ → ℕ := fun n => k n * w n
  have hm_ge : ∀ n, n + 1 ≤ m n := fun n =>
    Nat.le_mul_of_pos_left (w n)
      (Nat.mul_pos (Nat.mul_pos (by decide) (hq_pos (w n))) (Nat.succ_pos n))
  have hm_strict : StrictMono m := fun a b hab => by
    have hwa : w a < w b := by dsimp [w]; omega
    have hqa : q.eval (w a) < q.eval (w b) := hq_strict hwa
    have hka : k a < k b := by
      dsimp [k]
      nlinarith
    exact lt_of_le_of_lt (Nat.mul_le_mul_right (w a) hka.le)
      (Nat.mul_lt_mul_of_pos_left hwa
        (Nat.mul_pos (Nat.mul_pos (by decide) (hq_pos (w b))) (Nat.succ_pos b)))
  have hw_comp : ComputableInPolyTime w encUnary encUnary :=
    ComputableInPolyTime.unary_add' .id' (.const 1)
  have hk_comp : ComputableInPolyTime k encUnary encUnary := .unary_mul'
    (.unary_mul' (.const 2) ((ComputableInPolyTime.unary_eval q).comp hw_comp)) hw_comp
  have hm_comp : ComputableInPolyTime m encUnary encUnary := hk_comp.unary_mul' hw_comp
  have hcore_comp : ComputableInPolyTime
      (fun p : ℕ × List Bool => OneWayAmplification.parallelCore k w g p.1 p.2)
      (encPair encUnary encBits) encBits := by
    unfold OneWayAmplification.parallelCore
    have hfst := ComputableInPolyTime.fst encUnary encBits
    have hsnd := ComputableInPolyTime.snd encUnary encBits
    apply ComputableInPolyTime.flatMapToBitsWithInput
      (ComputableInPolyTime.range.comp (hk_comp.comp hfst))
    have hfst2 := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
    have hsnd2 := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
    have hrow := ComputableInPolyTime.bitsRowWithInput
      ((hw_comp.comp hfst).comp hfst2) hsnd2 (hsnd.comp hfst2)
    exact hg_at.polyTime.comp hrow
  let core := OneWayAmplification.parallelCore k w g
  let F := OneWayReindex.reindex m core
  let I_out : Set ℕ := (fun n => m (n - 1)) '' (I \ {0})
  have hI_out_inf : I_out.Infinite := by
    have hI0 : (I \ {0}).Infinite := hI_inf.sdiff (Set.finite_singleton 0)
    refine hI0.image fun a ha b hb hab => ?_
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h0 => ha.2 (Set.mem_singleton_iff.mpr h0))
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => hb.2 (Set.mem_singleton_iff.mpr h0))
    have heq : a - 1 = b - 1 := hm_strict.injective hab
    omega
  refine ⟨F, OneWayReindex.computableInPolyTime_reindex hm_comp hcore_comp,
    I_out, hI_out_inf, fun A hA d => ?_⟩
  obtain ⟨familyAdv, hfamilyPPT, hred⟩ :=
    OneWayReindex.exists_familyInverter_inversion_le hm_comp hm_ge hcore_comp A hA
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := hfamilyPPT.on.exists_total_seeded_evaluator
  let p : ℕ → ℕ := fun n => (m n + 1) ^ (d + 1)
  have hp_pos : ∀ n, 0 < p n := fun n => by dsimp [p]; positivity
  let B : ℕ → ℕ := fun n => cA * (2 * n + k n * outLen (w n) + 2) ^ dA
  let seedLen : ℕ → ℕ := fun n => k n * w n + B n
  let t : ℕ → ℕ := fun n => 4 * q.eval (w n) * (k n * p n)
  let B_inv (N : ℕ) (y : List Bool) : ProbComp (List Bool) :=
    runTrialsIO k w t seedLen g evalA (N - 1) y <$>
      BitString.sampleList (t (N - 1) * seedLen (N - 1))
  have hB_ppt : IsPPT encBits B_inv := by
    open ComputableInPolyTime in
    have hq_c : ComputableInPolyTime (fun N => q.eval N) encUnary encUnary := unary_eval q
    have hp_c : ComputableInPolyTime p encUnary encUnary :=
      (unary_pow (d + 1)).comp (unary_add' hm_comp (const 1))
    have ht : ComputableInPolyTime t encUnary encUnary :=
      unary_mul' (unary_mul' (const 4) (hq_c.comp hw_comp)) (unary_mul' hk_comp hp_c)
    have hseedLen : ComputableInPolyTime seedLen encUnary encUnary :=
      unary_add' (unary_mul' hk_comp hw_comp) (unary_mul' (const cA) ((unary_pow dA).comp
        (unary_add' (unary_add' (unary_mul' (const 2) id') (unary_mul' hk_comp
          (houtLen.comp hw_comp))) (const 2))))
    have hn : ComputableInPolyTime (fun pair : ℕ × List Bool => pair.1 - 1)
        (encPair encUnary encBits) encUnary :=
      unary_sub.comp ((fst encUnary encBits).prod (const 1))
    have hfst2 := fst (encPair encUnary encBits) encBits
    exact IsPPTOn.isPPT (IsPPTOn.map_with ((unary_mul' ht hseedLen).comp hn).sampleList
      (computable_runTrialsIO hk_comp hw_comp ht hseedLen hg_at.polyTime hevalA (hn.comp hfst2)
        ((snd encUnary encBits).comp hfst2) (snd _ encBits)))
  have hweak_w : ∀ᶠ u in atTop, w u ∈ I →
      (Game.succProbability (ProbComp.eval (inversionGame g B_inv (w u))) : ℝ) <
        1 - 1 / ((q.eval (w u) : ℕ) : ℝ) :=
    (Filter.tendsto_add_atTop_nat 1).eventually (hg_at.weak B_inv hB_ppt)
  have hgeom : ∀ᶠ u in atTop, ((1 / 2 : ℝ≥0) ^ u : ℝ) ≤ 1 / (p u : ℝ) := by
    have hm_poly : PolynomiallyBounded p :=
      ((hm_comp.polynomiallyBounded.add (.const 1)).pow (d + 1))
    exact (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).eventually_le_inv_polynomial
      hm_poly hp_pos
  obtain ⟨U₀, hU₀⟩ := (eventually_atTop.mp (hweak_w.and hgeom))
  refine eventually_atTop.mpr ⟨max (m 0) (m U₀), fun M hM hMI => ?_⟩
  rcases hMI with ⟨N, hN_mem, rfl⟩
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero fun h0 => hN_mem.2 (Set.mem_singleton_iff.mpr h0)
  have hM0 : m 0 ≤ m (N - 1) := le_trans (le_max_left _ _) hM
  have hMU₀ : m U₀ ≤ m (N - 1) := le_trans (le_max_right _ _) hM
  have huU₀ : U₀ ≤ N - 1 := by
    by_contra hlt
    exact (hm_strict (Nat.lt_of_not_ge hlt)).not_ge hMU₀
  set u := N - 1
  have hparam : GeneratorReindex.parameter m (m u) = u :=
    GeneratorReindex.parameter_apply_of_strictMono hm_strict u
  have hw_u : w u = N := by dsimp [w, u]; omega
  have ⟨hn_weak, hn_geom⟩ := hU₀ u huU₀
  have hN_in_I : w u ∈ I := hw_u ▸ hN_mem.1
  have hn_weak' := hn_weak hN_in_I
  let c : ENNReal := ENNReal.ofReal (1 / (2 * ((k u * p u : ℕ) : ℝ)))
  have hfam_eq :
      (ProbComp.eval (OneWayReindex.familyInversionGame m core familyAdv u)) true =
        (((BitString.uniformList (k u * w u)).bind (fun X =>
          (BitString.uniformList (B u)).map (fun coins =>
            OneWayAmplification.parallelCore k w g u
              (evalA (u, OneWayAmplification.parallelCore k w g u X) coins) ==
              OneWayAmplification.parallelCore k w g u X))) true) := by
    unfold OneWayReindex.familyInversionGame
    simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
    congr 1
    apply PMF.bind_congr_on_support
    intro X _
    have hbudget :
        cA * ((encPair encUnary encBits (u, core u X)).length + 1) ^ dA ≤ B u := by
      rw [length_encPair]
      simp only [encUnary_apply, List.length_replicate, encBits_apply, core,
        OneWayAmplification.length_parallelCore hlen, B]
      have heq : 2 * u + 1 + k u * outLen (w u) + 1 = 2 * u + k u * outLen (w u) + 2 := by omega
      rw [heq]
    rw [hlawA (u, core u X) (B u) hbudget, PMF.bind_map]
    simp only [PMF.map, Function.comp_def, core, m, OneWayAmplification.parallelCore_take]
  have hinv_eq :
      (ProbComp.eval (inversionGame g B_inv (w u))) true =
        (((BitString.uniformList (w u)).bind (fun x =>
          (BitString.uniformList (t u * seedLen u)).map (fun allSeeds =>
            g (runTrialsIO k w t seedLen g evalA u (g x) allSeeds) == g x))) true) := by
    simp [inversionGame, inversionExperiment, B_inv, w, PMF.map]
  have hpar_le := parallelCore_inversion_leIO (k := k) (w := w) (evalA := evalA) hlen u (B u) c
  have hgood_le := good_prob_le_runTrialsIO (k := k) (w := w) (t := t) (seedLen := seedLen)
    (f := g) (evalA := evalA) u c
  rw [← hfam_eq] at hpar_le
  rw [← hinv_eq] at hgood_le
  have hfam_bd :
      (Game.succProbability (ProbComp.eval (OneWayReindex.familyInversionGame m core familyAdv u)) :
        ℝ) ≤ 1 / (p u : ℝ) :=
    io_amplification_real_bound (hq_pos (w u)) (hp_pos u)
      ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne
      ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne
      hpar_le hgood_le hn_weak' hn_geom
  have hred_M :
      (Game.succProbability (ProbComp.eval (inversionGame F A (m u))) : ℝ) ≤
        (Game.succProbability (ProbComp.eval
          (OneWayReindex.familyInversionGame m core familyAdv u)) : ℝ) := by
    have hr := hred (M := m u) hM0
    rw [hparam] at hr
    exact_mod_cast hr
  have hp_ge_d : ((m u + 1 : ℕ) : ℝ) ^ d ≤ (p u : ℝ) := by
    have hnat : (m u + 1) ^ d ≤ (m u + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
    exact_mod_cast hnat
  have hinv_le : 1 / (p u : ℝ) ≤ 1 / ((m u + 1 : ℕ) : ℝ) ^ d :=
    one_div_le_one_div_of_le (by positivity) hp_ge_d
  exact hred_M.trans (hfam_bd.trans hinv_le)

/-! ### Part 2: Canonical PPT inverter enumeration and diagonalization under `¬ ∃ F, IOOneWay F` -/

/-- Canonical seeded universal-TM inverter indexed by header `hdr` and polynomial degree/coeff
parameters `(cr, dr, ct, dt)`. -/
@[expose] noncomputable def canonInv (hdr : List Bool) (cr dr ct dt : ℕ) : Inverter := fun n y => do
  let r ← BitString.sampleList (cr * (2 * n + y.length + 2) ^ dr)
  let arg := encPair (encPair encUnary encBits) encBits ((n, y), r)
  return (universalTMRunFor (hdr ++ arg) (ct * (2 * n + y.length + 2) ^ dt)).getD []

private theorem isPPT_canonInv (hdr : List Bool) (cr dr ct dt : ℕ) :
    IsPPT encBits (canonInv hdr cr dr ct dt) := by
  apply IsPPTOn.isPPT
  let EIn := encPair encUnary encBits
  have hcoinLen : ComputableInPolyTime (fun p : ℕ × List Bool =>
      cr * (2 * p.1 + p.2.length + 2) ^ dr) EIn encUnary := by
    have hn : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) EIn encUnary :=
      ComputableInPolyTime.fst encUnary encBits
    have hy : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) EIn encBits :=
      ComputableInPolyTime.snd encUnary encBits
    have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length) EIn encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp hy
    fun_prop
  have hclock : ComputableInPolyTime (fun z : (ℕ × List Bool) × List Bool =>
      ct * (2 * z.1.1 + z.1.2.length + 2) ^ dt) (encPair EIn encBits) encUnary := by
    have h1 := ComputableInPolyTime.fst EIn encBits
    have hn : ComputableInPolyTime (fun z : (ℕ × List Bool) × List Bool => z.1.1)
        (encPair EIn encBits) encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp h1
    have hy : ComputableInPolyTime (fun z : (ℕ × List Bool) × List Bool => z.1.2)
        (encPair EIn encBits) encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp h1
    have hlen : ComputableInPolyTime (fun z : (ℕ × List Bool) × List Bool => z.1.2.length)
        (encPair EIn encBits) encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp hy
    fun_prop
  have harg : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => hdr ++ encPair EIn encBits z)
      (encPair EIn encBits) encBits :=
    ComputableInPolyTime.bitsAppend (.const hdr)
      (ComputableInPolyTime.of_enc_eq ComputableInPolyTime.id' fun _ => rfl)
  have hrun : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool =>
        (universalTMRunFor (hdr ++ encPair EIn encBits z)
          (ct * (2 * z.1.1 + z.1.2.length + 2) ^ dt)).getD [])
      (encPair EIn encBits) encBits := by
    have hu := computableInPolyTime_universalTMRunFor.comp (harg.prod hclock)
    exact ComputableInPolyTime.optionGetDWithInput hu (.const [])
  simpa only [canonInv, bind_pure_comp, Function.comp_def] using
    IsPPTOn.of_seeded hcoinLen hrun

private theorem exists_canonInv_eq_eval {adv : Inverter} (hadv : IsPPT encBits adv) :
    ∃ (hdr : List Bool) (cr dr ct dt : ℕ),
      ∀ n y, ProbComp.eval (adv n y) = ProbComp.eval (canonInv hdr cr dr ct dt n y) := by
  obtain ⟨c, d, evalA, hevalA, _, hlaw⟩ := hadv.on.exists_total_seeded_evaluator
  let EIn := encPair (encPair encUnary encBits) encBits
  obtain ⟨tF, sF, htF, _, k, State, hfin, tm, htm⟩ := hevalA
  obtain ⟨qF, hqF⟩ := Cslib.PolynomiallyBounded.exists_polynomial_le htF
  obtain ⟨cq, dq, hqF_bd⟩ := (ComputableInPolyTime.unary_eval qF).polyBounded.exists_le
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let hdr : List Bool := frame (eDesc (desc eS eBit tm))
  let ct := cq * (2 + c + 1) ^ dq + 1
  let dt := (d + 1) * dq
  refine ⟨hdr, c, d, ct, dt, fun n y => ?_⟩
  let B := c * (2 * n + y.length + 2) ^ d
  have henc_ny : (encPair encUnary encBits (n, y)).length + 1 = 2 * n + y.length + 2 := by
    simp [encPair_apply, encUnary_apply, encBits_apply]
    omega
  have hbudget : c * ((encPair encUnary encBits (n, y)).length + 1) ^ d ≤ B := by
    rw [henc_ny]
  rw [hlaw (n, y) B hbudget]
  simp only [canonInv, ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  change (BitString.uniformList B).bind (fun r => PMF.pure (evalA (n, y) r)) =
    (BitString.uniformList (c * (2 * n + y.length + 2) ^ d)).bind _
  refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  have hr_len : r.length = B := BitString.length_of_mem_support_uniformList hr
  have hbase_ge2 : 2 ≤ 2 * n + y.length + 2 := by omega
  have harg_len :
      (EIn ((n, y), r)).length + 1 ≤ (2 + c + 1) * (2 * n + y.length + 2) ^ (d + 1) := by
    have h1 : (EIn ((n, y), r)).length =
        2 * (encPair encUnary encBits (n, y)).length + 1 + r.length := by
      simp [EIn, encPair_apply, encBits_apply]
    have h2 : 1 ≤ (2 * n + y.length + 2) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    have h3 : (2 * n + y.length + 2) ^ 1 ≤ (2 * n + y.length + 2) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (2 * n + y.length + 2) ^ d ≤ (2 * n + y.length + 2) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
    have h5 : B ≤ c * (2 * n + y.length + 2) ^ (d + 1) := Nat.mul_le_mul_left c h4
    have h6 : 2 * (encPair encUnary encBits (n, y)).length + 1 ≤
        2 * (2 * n + y.length + 2) := by omega
    rw [h1, hr_len]
    nlinarith [show 2 * n + y.length + 2 ≤ (2 * n + y.length + 2) ^ (d + 1) from by simpa using h3]
  have hq_le : qF.eval (EIn ((n, y), r)).length ≤ ct * (2 * n + y.length + 2) ^ dt := by
    have hqb : qF.eval (EIn ((n, y), r)).length ≤
        cq * ((EIn ((n, y), r)).length + 1) ^ dq := by
      simpa [encUnary_apply] using hqF_bd (EIn ((n, y), r)).length
    have hpow : ((EIn ((n, y), r)).length + 1) ^ dq ≤
        ((2 + c + 1) * (2 * n + y.length + 2) ^ (d + 1)) ^ dq :=
      Nat.pow_le_pow_left harg_len dq
    have hmul : ((2 + c + 1) * (2 * n + y.length + 2) ^ (d + 1)) ^ dq =
        (2 + c + 1) ^ dq * (2 * n + y.length + 2) ^ dt := by
      rw [Nat.mul_pow, ← pow_mul]
    have h1 : 1 ≤ (2 * n + y.length + 2) ^ dt := Nat.one_le_pow _ _ (by omega)
    dsimp [ct]
    nlinarith
  have hstep : tF (EIn ((n, y), r)).length ≤ ct * (2 * n + y.length + 2) ^ dt :=
    (hqF _).2.trans hq_le
  have hcomp := htm ((n, y), r)
  have hmem : evalA (n, y) r ∈
      ((ofMultiTapeTM tm).run (EIn ((n, y), r))).runFor (ct * (2 * n + y.length + 2) ^ dt) :=
    mem_ofMultiTapeTM_runFor_iff.mpr ⟨hcomp.2.1.mono hstep, hcomp.1⟩
  have hrun : universalTMRunFor (hdr ++ EIn ((n, y), r)) (ct * (2 * n + y.length + 2) ^ dt) =
      some (evalA (n, y) r) := by
    change universalTMRunFor (frame (eDesc (desc eS eBit tm)) ++ EIn ((n, y), r))
        (ct * (2 * n + y.length + 2) ^ dt) = some (evalA (n, y) r)
    rw [universalTMRunFor_frame_eDesc_append]
    exact Option.mem_def.mp hmem
  dsimp only [EIn] at hrun
  rw [hrun]
  rfl

/-- Countable enumeration covering all `IsPPT encBits` inverters up to `ProbComp.eval`. -/
@[expose] noncomputable def enumCanonInv (e : ℕ) : Inverter :=
  match Encodable.decode (α := List Bool × ℕ × ℕ × ℕ × ℕ) e with
  | none => fun _ _ => pure []
  | some (hdr, cr, dr, ct, dt) => canonInv hdr cr dr ct dt

private theorem isPPT_enumCanonInv (e : ℕ) : IsPPT encBits (enumCanonInv e) := by
  unfold enumCanonInv
  cases Encodable.decode (α := List Bool × ℕ × ℕ × ℕ × ℕ) e with
  | none => exact (ComputableInPolyTime.const []).isPPT
  | some p => exact isPPT_canonInv p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

private theorem exists_enumCanonInv_eq_eval {adv : Inverter} (hadv : IsPPT encBits adv) :
    ∃ e : ℕ, ∀ n y, ProbComp.eval (adv n y) = ProbComp.eval (enumCanonInv e n y) := by
  obtain ⟨hdr, cr, dr, ct, dt, heq⟩ := exists_canonInv_eq_eval hadv
  refine ⟨Encodable.encode (hdr, cr, dr, ct, dt), fun n y => ?_⟩
  simp [enumCanonInv, Encodable.encodek, heq n y]

/-- Combine a finite list of inverters against `f`: sequentially run each inverter and return
the first candidate `z` satisfying `f z = y`. -/
@[expose] noncomputable def combineInverters (f : List Bool → List Bool) :
    List Inverter → Inverter
  | [], _, _ => pure []
  | a :: rest, n, y => do
    let z ← a n y
    if f z == y then pure z else combineInverters f rest n y

private theorem isPPT_combineInverters {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ∀ advs : List Inverter, (∀ a ∈ advs, IsPPT encBits a) →
      IsPPT encBits (combineInverters f advs)
  | [], _ => (ComputableInPolyTime.const []).isPPT
  | a :: rest, hadvs => by
    have ha : IsPPT encBits a := hadvs a List.mem_cons_self
    have hrest : IsPPT encBits (combineInverters f rest) :=
      isPPT_combineInverters hf rest fun b hb => hadvs b (List.mem_cons_of_mem a hb)
    have hstep : IsPPTOn (encPair encUnary encBits) encBits
        (fun p : ℕ × List Bool => do
          let z ← a p.1 p.2
          if f z == p.2 then pure z else combineInverters f rest p.1 p.2) := by
      refine ha.on.bind_with ?_
      have hf_eq : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × List Bool => f q.2 == q.1.2)
          (encPair (encPair encUnary encBits) encBits) encBool := by fun_prop
      exact IsPPTOn.ite hf_eq (ComputableInPolyTime.snd (encPair encUnary encBits) encBits).isPPTOn
        (hrest.on.preprocess (ComputableInPolyTime.fst _ encBits))
    exact hstep.isPPT

private theorem eval_combineInverters_hit_ge {f : List Bool → List Bool}
    (n : ℕ) (y : List Bool) :
    ∀ advs : List Inverter, ∀ a ∈ advs,
      ((ProbComp.eval (a n y)).map fun z => f z == y) true ≤
        ((ProbComp.eval (combineInverters f advs n y)).map fun z => f z == y) true
  | [], _, h => by simp at h
  | a₀ :: rest, a, ha => by
    have hcons :
        ((ProbComp.eval (combineInverters f (a₀ :: rest) n y)).map fun z => f z == y) true =
          ((ProbComp.eval (a₀ n y)).map fun z => f z == y) true +
            ((ProbComp.eval (a₀ n y)).map fun z => !(f z == y)) true *
              ((ProbComp.eval (combineInverters f rest n y)).map fun z => f z == y) true := by
      simp only [combineInverters, ProbComp.eval_bind, PMF.map_bind, PMF.bind_apply]
      have hterm (z : List Bool) :
          (ProbComp.eval (a₀ n y) z) *
            ((ProbComp.eval (if (f z == y) = true then pure z else
              combineInverters f rest n y)).map (fun w => f w == y) true) =
          (if true = (f z == y) then ProbComp.eval (a₀ n y) z else 0) +
            (if true = !(f z == y) then ProbComp.eval (a₀ n y) z else 0) *
              ((ProbComp.eval (combineInverters f rest n y)).map (fun w => f w == y) true) := by
        rcases Bool.eq_false_or_eq_true (f z == y) with hz | hz
        · simp [hz]
        · simp [hz]
      simp_rw [hterm]
      rw [tsum_add, ENNReal.tsum_mul_right]
      have hl : (∑' z, if true = (f z == y) then ProbComp.eval (a₀ n y) z else 0) =
          (PMF.map (fun z => f z == y) (ProbComp.eval (a₀ n y))) true := by
        rw [PMF.map_apply]
        exact tsum_congr fun z => by split_ifs <;> rfl
      have hr : (∑' z, if true = !(f z == y) then ProbComp.eval (a₀ n y) z else 0) =
          (PMF.map (fun z => !(f z == y)) (ProbComp.eval (a₀ n y))) true := by
        rw [PMF.map_apply]
        exact tsum_congr fun z => by split_ifs <;> rfl
      rw [hl, hr]
    rw [hcons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact le_self_add
    · have ih := eval_combineInverters_hit_ge (f := f) n y rest a hmem
      let p : ℝ≥0∞ := ((ProbComp.eval (a₀ n y)).map fun z => f z == y) true
      let q : ℝ≥0∞ := ((ProbComp.eval (combineInverters f rest n y)).map fun z => f z == y) true
      have hp_add : ((ProbComp.eval (a₀ n y)).map fun z => !(f z == y)) true = 1 - p := by
        have hnot := Probability.PMF.map_not_true (ProbComp.eval (a₀ n y)) (fun z => f z == y)
        exact hnot
      have hp_le : p ≤ 1 := PMF.coe_le_one _ _
      have hq_le : q ≤ 1 := PMF.coe_le_one _ _
      change _ ≤ p + _ * q
      rw [hp_add]
      have h1_top : p ≠ ⊤ := (hp_le.trans_lt ENNReal.one_lt_top).ne
      have h2_top : q ≠ ⊤ := (hq_le.trans_lt ENNReal.one_lt_top).ne
      have h3 : q ≤ p + (1 - p) * q := by
        have hpR : p.toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hp_le
        have hqR : q.toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hq_le
        have hR : q.toReal ≤ p.toReal + (1 - p.toReal) * q.toReal := by
          nlinarith [ENNReal.toReal_nonneg (a := p), ENNReal.toReal_nonneg (a := q)]
        rw [← ENNReal.ofReal_toReal h2_top, ← ENNReal.ofReal_toReal h1_top,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hpR),
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg (sub_nonneg.mpr hpR)
            ENNReal.toReal_nonneg)]
        exact ENNReal.ofReal_le_ofReal hR
      exact ih.trans h3

private theorem succProbability_combineInverters_ge {f : List Bool → List Bool}
    (advs : List Inverter) {a : Inverter} (ha : a ∈ advs) (n : ℕ) :
    Game.succProbability (ProbComp.eval (inversionGame f a n)) ≤
      Game.succProbability (ProbComp.eval (inversionGame f (combineInverters f advs) n)) := by
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [inversionGame, inversionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ true fun x _ => ?_
  simpa only [PMF.map, Function.comp_def] using
    eval_combineInverters_hit_ge (f := f) n (f x) advs a ha

/-- Under `¬ ∃ F, OneWay F`, any polynomial-time `f` has a uniform strict PPT inverter succeeding
with probability strictly exceeding `1 - 1 / q(n)` infinitely often. -/
theorem exists_ppt_inverter_frequently_of_not_oneWay
    (hnoOWF : ¬ ∃ F : List Bool → List Bool, OneWay F)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {q : Polynomial ℕ} (hq : ∀ n, 0 < q.eval n) :
    ∃ adv : Inverter, IsPPT encBits adv ∧
      ∃ᶠ n in atTop,
        1 - 1 / ((q.eval n : ℕ) : ℝ) <
          (Game.succProbability (ProbComp.eval (inversionGame f adv n)) : ℝ) := by
  by_contra hnone
  push Not at hnone
  have hweak : WeakOneWay f := WeakOneWay.of_le hf hq fun adv hPPT => hnone adv hPPT
  exact hnoOWF hweak.exists_oneWay

/-- Under `¬ ∃ F, IOOneWay F`, any polynomial-time `f` has a single uniform strict PPT inverter
succeeding with probability strictly exceeding `1 - 1 / q(n)` for all sufficiently large `n`. -/
theorem exists_ppt_inverter_eventually_of_not_ioOneWay
    (hnoIO : ¬ ∃ F : List Bool → List Bool, IOOneWay F)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {q : Polynomial ℕ} (hq : ∀ n, 0 < q.eval n) :
    ∃ adv : Inverter, IsPPT encBits adv ∧
      ∀ᶠ n in atTop,
        1 - 1 / ((q.eval n : ℕ) : ℝ) <
          (Game.succProbability (ProbComp.eval (inversionGame f adv n)) : ℝ) := by
  by_contra hnone
  push Not at hnone
  let advN (N : ℕ) : Inverter := combineInverters f ((List.range (N + 1)).map enumCanonInv)
  have hadvN_ppt (N : ℕ) : IsPPT encBits (advN N) :=
    isPPT_combineInverters hf _ (fun a ha => by
      rcases List.mem_map.mp ha with ⟨e, _, rfl⟩
      exact isPPT_enumCanonInv e)
  have hbad_inf (N : ℕ) :
      {n : ℕ | (Game.succProbability (ProbComp.eval (inversionGame f (advN N) n)) : ℝ) ≤
        1 - 1 / ((q.eval n : ℕ) : ℝ)}.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro b
    obtain ⟨n, hnb, hn⟩ := Filter.frequently_atTop.mp (hnone (advN N) (hadvN_ppt N)) (b + 1)
    exact ⟨n, hn, by omega⟩
  have exists_seq : ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ k, (Game.succProbability (ProbComp.eval (inversionGame f (advN k) (s k))) : ℝ) ≤
        1 - 1 / ((q.eval (s k) : ℕ) : ℝ) := by
    choose next hnext using fun k b =>
      (hbad_inf k).exists_gt b
    let s : ℕ → ℕ := Nat.rec (next 0 0) (fun k sk => next (k + 1) sk)
    refine ⟨s, strictMono_nat_of_lt_succ fun k => (hnext (k + 1) (s k)).2, fun k => ?_⟩
    cases k with
    | zero => exact (hnext 0 0).1
    | succ k => exact (hnext (k + 1) (s k)).1
  obtain ⟨s, hs_strict, hs_bad⟩ := exists_seq
  let I : Set ℕ := Set.range s
  have hI_inf : I.Infinite := Set.infinite_range_of_injective hs_strict.injective
  let q₂ : Polynomial ℕ := 2 * q
  have hq₂ : ∀ n, 0 < q₂.eval n := fun n => by simp [q₂, hq n]
  have hweakIO : WeakIOOneWay f := by
    refine ⟨hf, I, q₂, hI_inf, hq₂, fun adv hadv => ?_⟩
    obtain ⟨e, he⟩ := exists_enumCanonInv_eq_eval hadv
    have hev_k : ∀ᶠ n in atTop, s e ≤ n := eventually_ge_atTop (s e)
    filter_upwards [hev_k] with n hn_ge hnI
    rcases hnI with ⟨k, rfl⟩
    have hke : e ≤ k := by
      by_contra hlt
      exact (hs_strict (Nat.lt_of_not_ge hlt)).not_ge hn_ge
    have he_mem : e ∈ List.range (k + 1) := List.mem_range.mpr (by omega)
    have ha_mem : enumCanonInv e ∈ (List.range (k + 1)).map enumCanonInv :=
      List.mem_map_of_mem he_mem
    have hsucc_le :
        (Game.succProbability (ProbComp.eval (inversionGame f adv (s k))) : ℝ) ≤
          (Game.succProbability (ProbComp.eval (inversionGame f (advN k) (s k))) : ℝ) := by
      have hgame_eq : ProbComp.eval (inversionGame f adv (s k)) =
          ProbComp.eval (inversionGame f (enumCanonInv e) (s k)) := by
        simp only [inversionGame, inversionExperiment, ProbComp.eval_bind, he]
      rw [hgame_eq]
      exact_mod_cast succProbability_combineInverters_ge _ ha_mem (s k)
    have hq_le : 1 - 1 / ((q.eval (s k) : ℕ) : ℝ) ≤ 1 - 1 / ((q₂.eval (s k) : ℕ) : ℝ) := by
      have hqpos : (0 : ℝ) < (q.eval (s k) : ℕ) := Nat.cast_pos.mpr (hq (s k))
      have hdiv : 1 / ((q₂.eval (s k) : ℕ) : ℝ) ≤ 1 / ((q.eval (s k) : ℕ) : ℝ) := by
        apply one_div_le_one_div_of_le hqpos
        exact_mod_cast (by simp [q₂]; omega : q.eval (s k) ≤ q₂.eval (s k))
      linarith
    exact hsucc_le.trans ((hs_bad k).trans hq_le)
  exact hnoIO hweakIO.exists_ioOneWay

end Papers.arxiv_2409_12744

