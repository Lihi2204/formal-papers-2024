module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Zimand, "On one-way functions and
   the average time complexity of almost-optimal compression", arXiv:2412.03392,
   https://arxiv.org/abs/2412.03392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Kolmogorov.PrefixFree
public import CslibFrontier.Crypto.Computational.OneWay
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for One-Way Functions and Average-Case Almost-Optimal Compression

Formalizes the core definitions from Section 2 of Marius Zimand, *On one-way functions and the
average time complexity of almost-optimal compression* (`arXiv:2412.03392`, `main.tex:82-166`),
built on canonical `CslibFrontier` carriers (`DescriptionMethod.universalPrefixBits`,
`Cslib.Crypto.OneWay`, `Cslib.Probability.IsPPTOn`, `Cslib.BitString.uniformList`).

## Main definitions

* `Papers.arxiv_2412_03392.K`: prefix-free Kolmogorov complexity under `universalPrefixBits`.
* `Papers.arxiv_2412_03392.IsEnsemble`, `IsSamplable`, `IsPSamplable`: length-indexed ensembles
  of distributions on `{0, 1}^n`, computable samplability, and polynomial-time samplability.
* `Papers.arxiv_2412_03392.ExistsOWF`: existence of a uniform one-way function (Assertion (1),
  `main.tex:136-142`).
* `Papers.arxiv_2412_03392.CompressionFailsAt`, `compressionFailureProb`,
  `CompressionHardOnAverage`: average-case hardness of almost-optimal compression with slack
  `c * log₂² n` (Assertion (2), `main.tex:153-159`).
* `Papers.arxiv_2412_03392.CompressionHardOnAveragePower`: power-slack `n^γ` variant from the
  Remark (`main.tex:165`).
* `Papers.arxiv_2412_03392.CompressionHardOnAverageExistC` and
  `CompressionHardOnAverageLiteralEvent`: literal-wording variants recorded for the formalization
  notes (`main.tex:154-158`).

## Main results

* `Papers.arxiv_2412_03392.IsPSamplable.isSamplable`: every P-samplable ensemble is samplable.
* `Papers.arxiv_2412_03392.isPSamplable_uniform`: the uniform ensemble `(U_n)` is P-samplable.
-/

public section

namespace Papers.arxiv_2412_03392

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Crypto Cslib.Probability
open Turing.MultiTapeTM Filter

/-- Prefix-free Kolmogorov complexity `K(x)` of a binary string `x` relative to the fixed
additively optimal universal prefix-free machine `universalPrefixBits` (`main.tex:83-85`). -/
@[expose] noncomputable def K (x : List Bool) : ℕ :=
  universalPrefixBits.complexity x

/-- Every string produced by `universalPrefixBits` from program `z` satisfies `K x ≤ z.length`. -/
theorem K_le_length_of_produces {z x : List Bool} (h : universalPrefixBits.Produces z x) :
    K x ≤ z.length := by
  have hle : universalPrefixBits.ecomplexity x ≤ z.length :=
    universalPrefixBits.ecomplexity_le_length h
  rw [← natCast_complexity_universalPrefixBits x] at hle
  exact_mod_cast hle

/-- Every binary string `x` has a shortest program `p` for `universalPrefixBits` of length `K x`. -/
theorem exists_program_length_eq_K (x : List Bool) :
    ∃ p : List Bool, universalPrefixBits.Produces p x ∧ p.length = K x := by
  obtain ⟨p, hp, hlen⟩ :=
    universalPrefixBits.exists_length_eq_ecomplexity (ecomplexity_universalPrefixBits_ne_top x)
  rw [← natCast_complexity_universalPrefixBits x] at hlen
  exact ⟨p, hp, by exact_mod_cast hlen⟩

/-- An ensemble `D = (D_n)_{n ∈ ℕ}` of probability distributions where each `D_n` is supported on
`{0, 1}^n` (`main.tex:90`). -/
@[expose] def IsEnsemble (D : ℕ → PMF (List Bool)) : Prop :=
  ∀ n x, x ∈ (D n).support → x.length = n

/-- An ensemble `D` is *samplable* if there is a computable probabilistic algorithm generating
`D_n` on input `1^n` from a computable number of independent fair coin flips (`main.tex:90-94`). -/
@[expose] def IsSamplable (D : ℕ → PMF (List Bool)) : Prop :=
  IsEnsemble D ∧
    ∃ (coinLen : ℕ → ℕ) (eval : ℕ → List Bool → List Bool),
      Computable coinLen ∧
      Computable (fun p : ℕ × List Bool => eval p.1 p.2) ∧
      ∀ n, D n = (BitString.uniformList (coinLen n)).map (eval n)

/-- An ensemble `D` is *P-samplable* if there is a uniform strict PPT algorithm `Samp` whose
output distribution on unary input `1^n` equals `D_n` (`main.tex:98`). -/
@[expose] def IsPSamplable (D : ℕ → PMF (List Bool)) : Prop :=
  IsEnsemble D ∧
    ∃ samp : ℕ → ProbComp (List Bool),
      IsPPTOn encUnary encBits samp ∧ ∀ n, ProbComp.eval (samp n) = D n

/-- Every P-samplable ensemble is samplable. -/
theorem IsPSamplable.isSamplable {D : ℕ → PMF (List Bool)} (hD : IsPSamplable D) :
    IsSamplable D := by
  obtain ⟨hens, samp, hppt, heval⟩ := hD
  obtain ⟨c, d, evaluate, heff, hlaw⟩ := hppt.exists_seeded_evaluator
  refine ⟨hens, fun n => c * (n + 1) ^ d, evaluate, ?_, ?_, ?_⟩
  · have hpow : ∀ k : ℕ, Primrec fun n : ℕ => (n + 1) ^ k := by
      intro k
      induction k with
      | zero => simpa using Primrec.const 1
      | succ k ih =>
        simpa [pow_succ] using
          Primrec.nat_mul.comp ih (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
    exact (Primrec.nat_mul.comp (Primrec.const c) (hpow d)).to_comp
  · exact heff.isComputable.computable (computable_encPair computable_encUnary Computable.id)
      Computable.id (fun _ => rfl)
  · intro n
    rw [← heval n, hlaw n, encUnary_apply, List.length_replicate]

/-- The uniform ensemble `n ↦ U_n` on `{0, 1}^n` (`main.tex:103`) is an ensemble. -/
theorem isEnsemble_uniform : IsEnsemble BitString.uniformList := by
  intro n x hx
  exact BitString.length_of_mem_support_uniformList hx

/-- The uniform ensemble `n ↦ U_n` on `{0, 1}^n` is P-samplable. -/
theorem isPSamplable_uniform : IsPSamplable BitString.uniformList :=
  ⟨isEnsemble_uniform, BitString.sampleList, isPPTOn_sampleList, BitString.eval_sampleList⟩

/-- The uniform ensemble `n ↦ U_n` on `{0, 1}^n` is samplable. -/
theorem isSamplable_uniform : IsSamplable BitString.uniformList :=
  isPSamplable_uniform.isSamplable

/-- Assertion (1) (`main.tex:136-142`): existence of a uniform one-way function `f` whose
inversion probability by any uniform strict PPT inverter is negligible. -/
@[expose] def ExistsOWF : Prop :=
  ∃ f : List Bool → List Bool, OneWay f

/-- The failure event for almost-optimal compression with additive slack `slack n`
(`main.tex:156-158`): `z` fails to be a program for `x` of length strictly below
`K(x) + slack n`. -/
@[expose] def CompressionFailsAt (slack : ℕ → ℝ) (n : ℕ) (x z : List Bool) : Prop :=
  ¬ (universalPrefixBits.Produces z x ∧ (z.length : ℝ) < (K x : ℝ) + slack n)

/-- Joint distribution of `(x, z)` obtained by sampling `x ← D_n` and running `z ← comp x`. -/
@[expose] noncomputable def compressJoint (D : ℕ → PMF (List Bool))
    (comp : List Bool → ProbComp (List Bool)) (n : ℕ) : PMF (List Bool × List Bool) :=
  (D n).bind fun x => (ProbComp.eval (comp x)).map fun z => (x, z)

/-- Probability over `x ← D_n` and the randomness of `comp` that `comp x` fails to output a program
for `x` of length `< K(x) + slack n`. -/
@[expose] noncomputable def compressionFailureProb (D : ℕ → PMF (List Bool))
    (comp : List Bool → ProbComp (List Bool)) (slack : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((compressJoint D comp n).toOuterMeasure {p | CompressionFailsAt slack n p.1 p.2}).toReal

/-- Probability over `x ← D_n` and the randomness of `comp` that `comp x` succeeds in outputting a
program for `x` of length `< K(x) + slack n`. -/
@[expose] noncomputable def compressionSuccessProb (D : ℕ → PMF (List Bool))
    (comp : List Bool → ProbComp (List Bool)) (slack : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((compressJoint D comp n).toOuterMeasure {p | ¬ CompressionFailsAt slack n p.1 p.2}).toReal

/-- Failure and success probabilities of compression sum to `1`. -/
theorem compressionFailureProb_add_successProb (D : ℕ → PMF (List Bool))
    (comp : List Bool → ProbComp (List Bool)) (slack : ℕ → ℝ) (n : ℕ) :
    compressionFailureProb D comp slack n + compressionSuccessProb D comp slack n = 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (compressJoint D comp n)
    {p | CompressionFailsAt slack n p.1 p.2}

/-- Characterization of `(compressJoint D comp n).toOuterMeasure` as a `tsum` over `D n`. -/
theorem compressJoint_toOuterMeasure (D : ℕ → PMF (List Bool))
    (comp : List Bool → ProbComp (List Bool)) (n : ℕ) (S : Set (List Bool × List Bool)) :
    (compressJoint D comp n).toOuterMeasure S =
      ∑' x : List Bool, D n x * ((ProbComp.eval (comp x)).map fun z => (x, z)).toOuterMeasure S :=
  PMF.toOuterMeasure_bind_apply _ _ _

/-- Support characterization for `compressJoint`. -/
theorem mem_support_compressJoint_iff {D : ℕ → PMF (List Bool)}
    {comp : List Bool → ProbComp (List Bool)} {n : ℕ} {p : List Bool × List Bool} :
    p ∈ (compressJoint D comp n).support ↔
      ∃ x ∈ (D n).support, ∃ z ∈ (ProbComp.eval (comp x)).support, (x, z) = p := by
  simp only [compressJoint, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]

/-- Outer-measure formula for `compressionFailureProb`. -/
theorem compressionFailureProb_eq_toOuterMeasure (D : ℕ → PMF (List Bool))
    (comp : List Bool → ProbComp (List Bool)) (slack : ℕ → ℝ) (n : ℕ) :
    compressionFailureProb D comp slack n =
      ((compressJoint D comp n).toOuterMeasure {p | CompressionFailsAt slack n p.1 p.2}).toReal :=
  rfl

/-- Outer-measure formula for `compressionSuccessProb`. -/
theorem compressionSuccessProb_eq_toOuterMeasure (D : ℕ → PMF (List Bool))
    (comp : List Bool → ProbComp (List Bool)) (slack : ℕ → ℝ) (n : ℕ) :
    compressionSuccessProb D comp slack n =
      ((compressJoint D comp n).toOuterMeasure {p | ¬ CompressionFailsAt slack n p.1 p.2}).toReal :=
  rfl

/-- Failure probability is monotone decreasing in the additive slack. -/
theorem compressionFailureProb_antitone_slack {D : ℕ → PMF (List Bool)}
    {comp : List Bool → ProbComp (List Bool)} {s₁ s₂ : ℕ → ℝ} {n : ℕ} (h : s₁ n ≤ s₂ n) :
    compressionFailureProb D comp s₂ n ≤ compressionFailureProb D comp s₁ n := by
  refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono (compressJoint D comp n) ?_
  intro p hp hgood
  exact hp ⟨hgood.1, lt_of_lt_of_le hgood.2 (add_le_add_right h (K p.1 : ℝ))⟩

/-- Assertion (2) (`main.tex:153-159`, with universal `c` matching the paper's proof at
`main.tex:201-209, 233`): there exists a P-samplable ensemble `D` relative to which almost-optimal
compression within additive slack `c · log₂² n` fails with probability `> 1 / 100` for every
constant `c`, every PPT compressor `comp`, and almost every length `n`. -/
@[expose] def CompressionHardOnAverage : Prop :=
  ∃ D : ℕ → PMF (List Bool), IsPSamplable D ∧
    ∀ c : ℝ, ∀ comp : List Bool → ProbComp (List Bool),
      IsPPTOn encBits encBits comp →
      ∀ᶠ n in atTop,
        (1 : ℝ) / 100 < compressionFailureProb D comp (fun m => c * (Real.logb 2 m) ^ 2) n

/-- Remark (`main.tex:165`): power-slack `n^γ` variant of Assertion (2) for `γ ∈ (0, 1)`. -/
@[expose] def CompressionHardOnAveragePower (γ : ℝ) : Prop :=
  ∃ D : ℕ → PMF (List Bool), IsPSamplable D ∧
    ∀ comp : List Bool → ProbComp (List Bool),
      IsPPTOn encBits encBits comp →
      ∀ᶠ n in atTop,
        (1 : ℝ) / 100 < compressionFailureProb D comp (fun m => (m : ℝ) ^ γ) n

/-- Literal existential-`c` variant of `main.tex:154` (recorded for formalization notes):
existentially quantifying `c : ℝ` allows `c = 0`, which holds unconditionally. -/
@[expose] def CompressionHardOnAverageExistC : Prop :=
  ∃ D : ℕ → PMF (List Bool), IsPSamplable D ∧
    ∃ c : ℝ, ∀ comp : List Bool → ProbComp (List Bool),
      IsPPTOn encBits encBits comp →
      ∀ᶠ n in atTop,
        (1 : ℝ) / 100 < compressionFailureProb D comp (fun m => c * (Real.logb 2 m) ^ 2) n

/-- Literal positive-program-event variant of `main.tex:156` (recorded for formalization notes):
requiring `z` to be a valid program of `x` of length `≥ K(x) + c log₂² n` (excluding non-programs)
is refuted unconditionally by a constant non-halting compressor. -/
@[expose] def CompressionHardOnAverageLiteralEvent : Prop :=
  ∃ D : ℕ → PMF (List Bool), IsPSamplable D ∧
    ∃ c : ℝ, ∀ comp : List Bool → ProbComp (List Bool),
      IsPPTOn encBits encBits comp →
      ∀ᶠ n in atTop,
        (1 : ℝ) / 100 <
          ((compressJoint D comp n).toOuterMeasure
            {p | universalPrefixBits.Produces p.2 p.1 ∧
              (K p.1 : ℝ) + c * (Real.logb 2 n) ^ 2 ≤ p.2.length}).toReal

/-- Formalization-note witness for `main.tex:154`: with existential `c : ℝ`, taking `D = U` and
`c = 0` satisfies the failure-event version of Assertion (2) unconditionally, because no program
for `x` can have length strictly less than `K(x)`. -/
theorem compressionHardOnAverageExistC_unconditional : CompressionHardOnAverageExistC := by
  refine ⟨BitString.uniformList, isPSamplable_uniform, 0, fun comp _ => ?_⟩
  refine Eventually.of_forall fun n => ?_
  have hall : {p : List Bool × List Bool |
      CompressionFailsAt (fun m => (0 : ℝ) * (Real.logb 2 m) ^ 2) n p.1 p.2} = Set.univ := by
    ext ⟨x, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, CompressionFailsAt, zero_mul, add_zero]
    rintro ⟨hprod, hlt⟩
    have hle : (K x : ℝ) ≤ z.length := by exact_mod_cast K_le_length_of_produces hprod
    linarith
  have hprob : compressionFailureProb BitString.uniformList comp
      (fun m => (0 : ℝ) * (Real.logb 2 m) ^ 2) n = 1 := by
    unfold compressionFailureProb
    rw [hall, Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    simp [PMF.tsum_coe]
  rw [hprob]
  norm_num

/-- Formalization-note witness for `main.tex:156`: if the event in Assertion (2) literally required
`comp x` to output a valid program of `x` of length `≥ K(x) + c log₂² n` (rather than the failure
event described in `main.tex:158`), then a constant PPT algorithm returning a non-halting string
has probability `0`, refuting the literal statement unconditionally. -/
theorem not_compressionHardOnAverageLiteralEvent : ¬ CompressionHardOnAverageLiteralEvent := by
  rintro ⟨D, _, c, hhard⟩
  obtain ⟨q₀, hq₀⟩ := universalPrefix_exists_incomparable_prefix
  have hnotprod : ∀ x : List Bool, ¬ universalPrefixBits.Produces q₀ x := by
    intro x hx
    have hmem : q₀ ∈ universalPrefix.haltingSet := by
      rw [← haltingSet_universalPrefixBits]
      exact ⟨x, hx⟩
    exact (hq₀ q₀ hmem).1 List.prefix_rfl
  let comp : List Bool → ProbComp (List Bool) := fun _ => pure q₀
  have hcomp_ppt : IsPPTOn encBits encBits comp :=
    (ComputableInPolyTime.const q₀).isPPTOn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hhard comp hcomp_ppt)
  have hlt := hN N le_rfl
  have hzero : ((compressJoint D comp N).toOuterMeasure
      {p | universalPrefixBits.Produces p.2 p.1 ∧
        (K p.1 : ℝ) + c * (Real.logb 2 N) ^ 2 ≤ p.2.length}) = 0 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, tsum_eq_zero_iff]
    intro ⟨x, z⟩
    by_cases hz : z = q₀
    · have hnotmem : (x, z) ∉ {p : List Bool × List Bool |
          universalPrefixBits.Produces p.2 p.1 ∧
            (K p.1 : ℝ) + c * (Real.logb 2 N) ^ 2 ≤ p.2.length} := by
        rw [hz]
        exact fun h => hnotprod x h.1
      simp [Set.indicator_of_notMem hnotmem]
    · have hpzero : compressJoint D comp N (x, z) = 0 := by
        simp only [compressJoint, comp, ProbComp.eval_pure, PMF.bind_apply]
        rw [tsum_eq_zero_iff]
        intro y
        have hne : (x, z) ≠ (y, q₀) := fun h => hz (Prod.mk.inj h).2
        simp [hne]
      simp [hpzero]
  rw [hzero] at hlt
  norm_num at hlt

end Papers.arxiv_2412_03392
