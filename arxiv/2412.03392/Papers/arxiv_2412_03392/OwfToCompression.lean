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

public import Papers.arxiv_2412_03392.Defs
import Papers.arxiv_2412_03392.CodingLemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.OneWayToPRG
import CslibFrontier.Crypto.Computational.Stretch
import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way Functions Imply Average-Case Hardness of Almost-Optimal Compression

Formalizes the `(1) ⇒ (2)` direction of Theorem 1 (`t:main`, `main.tex:213-274`) and the power-slack
Remark (`main.tex:165`) of Marius Zimand, *On one-way functions and the average time complexity of
almost-optimal compression* (`arXiv:2412.03392`).

Given a uniform one-way function, HILL99 (`Cslib.Crypto.OneWay.exists_pseudorandomGenerator`) and
length amplification (`PseudorandomGenerator.amplify`) yield a PRG `g` with cubic output length
`m ↦ (m + 1)^3 + 1`. For each length `n`, define the P-samplable mixture distribution
`D_n = (1 / 2) G_n(U_{m₀(n)}) + (1 / 2) U_n`, where `m₀(n) ≈ n^{1/3}` and `G_n(s) = (g s).take n`.
Any PPT compressor succeeding with probability `≥ 99 / 100` within sublinear slack `slack n ≤ n / 4`
for infinitely many `n` yields a PPT distinguisher that tests whether the compressor's output length
is at most `n / 2`, achieving a `95 / 100` gap at `n`. An empirical search over the polynomial-size
interval `n' ∈ [m^3 + 1, (m + 1)^3]` lifts this distinguisher to break `g` with constant advantage
`≥ 1 / 8` for infinitely many seed lengths `m`.

## Main results

* `Papers.arxiv_2412_03392.existsOWF_imp_compressionHard_sublinear`: a single P-samplable
  ensemble `D` defeats PPT compression for every sublinear slack `slack n ≤ n / 4`.
* `Papers.arxiv_2412_03392.existsOWF_imp_compressionHardOnAverage`: `(1) ⇒ (2)` of Theorem 1.
* `Papers.arxiv_2412_03392.existsOWF_imp_compressionHardOnAveragePower`: power-slack `n^γ`
  hardness for every `γ ∈ (0, 1)` (`main.tex:165`).
-/

public section

namespace Papers.arxiv_2412_03392

open Cslib Cslib.Crypto Cslib.Probability Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod
open Turing.MultiTapeTM Filter
open scoped ENNReal NNReal

/-- Cubic PRG output-length schedule `m ↦ (m + 1)^3 + 1`. -/
private def prgTarget (m : ℕ) : ℕ :=
  (m + 1) ^ 3 + 1

private theorem lt_prgTarget (m : ℕ) : m < prgTarget m := by
  dsimp only [prgTarget]
  have h : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
  omega

private theorem succ_le_prgTarget (m : ℕ) : m + 1 ≤ prgTarget m :=
  lt_prgTarget m

private theorem isPolyTime_prgTarget : ComputableInPolyTime prgTarget encUnary encUnary := by
  unfold prgTarget
  fun_prop

/-- Seed length `m₀(n)` associated with output length `n`:
`GeneratorReindex.parameter prgTarget n + 1`. For all `n ≥ 2`,
`m₀(n)^3 + 1 ≤ n < (m₀(n) + 1)^3 + 1`. -/
private def seedLen (n : ℕ) : ℕ :=
  GeneratorReindex.parameter prgTarget n + 1

private theorem isPolyTime_seedLen : ComputableInPolyTime seedLen encUnary encUnary := by
  unfold seedLen
  have hp := GeneratorReindex.isPolyTime_parameter isPolyTime_prgTarget ComputableInPolyTime.id'
  fun_prop

private theorem lt_prgTarget_seedLen (n : ℕ) : n < prgTarget (seedLen n) :=
  GeneratorReindex.lt_length_succ_parameter succ_le_prgTarget n

private theorem seedLen_cube_lt {n : ℕ} (hn : 2 ≤ n) : (seedLen n) ^ 3 + 1 ≤ n := by
  have hfit := GeneratorReindex.parameter_fits (length := prgTarget) (size := n) (by
    dsimp only [prgTarget]; omega)
  simpa only [seedLen, prgTarget] using hfit

private theorem seedLen_tendsto : Tendsto seedLen atTop atTop :=
  (tendsto_add_atTop_nat 1).comp (GeneratorReindex.parameter_tendsto prgTarget)

/-- Interval of output lengths `n'` mapped to seed length `m`: `[m^3 + 1, (m + 1)^3]`. -/
private def intervalStart (m : ℕ) : ℕ :=
  m ^ 3 + 1

private def intervalLen (m : ℕ) : ℕ :=
  (m + 1) ^ 3 - m ^ 3

private theorem intervalLen_le (m : ℕ) : intervalLen m ≤ 4 * (m + 1) ^ 2 := by
  unfold intervalLen
  have h : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
  have hsq : 4 * (m + 1) ^ 2 = 4 * m ^ 2 + 8 * m + 4 := by ring
  omega

private theorem mem_interval_of_seedLen {n : ℕ} (hn : 2 ≤ n) :
    ∃ i < intervalLen (seedLen n), intervalStart (seedLen n) + i = n := by
  have hlo := seedLen_cube_lt hn
  have hhi := lt_prgTarget_seedLen n
  dsimp only [prgTarget] at hhi
  refine ⟨n - intervalStart (seedLen n), ?_, ?_⟩
  · unfold intervalStart intervalLen
    omega
  · unfold intervalStart
    omega

private theorem interval_le_prgTarget (m i : ℕ) (hi : i < intervalLen m) :
    intervalStart m + i ≤ prgTarget m := by
  unfold intervalStart intervalLen prgTarget at *
  have h : m ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ m) 3
  omega

/-- Truncated PRG output distribution on `{0, 1}^n` using `seedLen n` random bits. -/
private noncomputable def prgEnsemble (g : List Bool → List Bool) (n : ℕ) : PMF (List Bool) :=
  (BitString.uniformList (seedLen n)).map fun seed => (g seed).take n

/-- P-samplable mixture sampler: with probability `1 / 2` outputs `(g s).take n` for uniform
`s ∈ {0, 1}^{seedLen n}`, and with probability `1 / 2` outputs uniform `u ∈ {0, 1}^n`
(`main.tex:223-224`). -/
private noncomputable def mixSampler (g : List Bool → List Bool) (n : ℕ) : ProbComp (List Bool) :=
  do
    let coin ← ProbComp.uniform Bool
    if coin then
      (fun seed => (g seed).take n) <$> BitString.sampleList (seedLen n)
    else
      BitString.sampleList n

/-- The P-samplable mixture ensemble `D_n = (1 / 2) G_n + (1 / 2) U_n`. -/
private noncomputable def mixEnsemble (g : List Bool → List Bool) (n : ℕ) : PMF (List Bool) :=
  ProbComp.eval (mixSampler g n)

private theorem isEnsemble_prgEnsemble {g : List Bool → List Bool}
    (hlen : ∀ word, (g word).length = prgTarget word.length) :
    IsEnsemble (prgEnsemble g) := by
  intro n x hx
  simp only [prgEnsemble, PMF.mem_support_map_iff] at hx
  obtain ⟨seed, hseed, rfl⟩ := hx
  have hs : seed.length = seedLen n := BitString.length_of_mem_support_uniformList hseed
  rw [List.length_take, hlen seed, hs]
  exact Nat.min_eq_left (lt_prgTarget_seedLen n).le

private theorem isSamplable_prgEnsemble {g : List Bool → List Bool}
    (hg : PseudorandomGenerator g prgTarget) : IsSamplable (prgEnsemble g) := by
  refine ⟨isEnsemble_prgEnsemble hg.length_eq, seedLen, fun n s => (g s).take n, ?_, ?_,
    fun _ => rfl⟩
  · exact isPolyTime_seedLen.isComputable.computable computable_encUnary
      Primrec.list_length.to_comp (fun k => by simp [encUnary_apply])
  · have htake : ComputableInPolyTime (fun p : ℕ × List Bool => (g p.2).take p.1)
        (encPair encUnary encBits) encBits := by
      have hgpoly := hg.polyTime
      fun_prop
    exact htake.isComputable.computable (computable_encPair computable_encUnary Computable.id)
      Computable.id (fun _ => rfl)

private theorem isPSamplable_mixEnsemble {g : List Bool → List Bool}
    (hg : PseudorandomGenerator g prgTarget) : IsPSamplable (mixEnsemble g) := by
  refine ⟨?_, mixSampler g, ?_, fun _ => rfl⟩
  · intro n x hx
    simp only [mixEnsemble, mixSampler, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨b, _, hb⟩ := hx
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, BitString.eval_sampleList] at hb
      exact BitString.length_of_mem_support_uniformList hb
    · simp only [↓reduceIte, ProbComp.eval_map, BitString.eval_sampleList,
        PMF.mem_support_map_iff] at hb
      obtain ⟨seed, hseed, rfl⟩ := hb
      have hs := BitString.length_of_mem_support_uniformList hseed
      rw [List.length_take, hg.length_eq seed, hs]
      exact Nat.min_eq_left (lt_prgTarget_seedLen n).le
  · have hgpoly := hg.polyTime
    have hseed := isPolyTime_seedLen
    have hbranch : IsPPTOn (encPair encUnary encBool) encBits (fun p : ℕ × Bool =>
        if p.2 then
          (fun seed => (g seed).take p.1) <$> BitString.sampleList (seedLen p.1)
        else BitString.sampleList p.1) := by
      refine IsPPTOn.cond (ComputableInPolyTime.snd encUnary encBool) ?_ ?_
      · have hsamp : IsPPTOn (encPair encUnary encBool) encBits
            (fun p : ℕ × Bool => BitString.sampleList (seedLen p.1)) :=
          (hseed.comp (ComputableInPolyTime.fst encUnary encBool)).sampleList
        refine hsamp.map_with (f := fun p seed => (g seed).take p.1) ?_
        fun_prop
      · exact (ComputableInPolyTime.fst encUnary encBool).sampleList
    exact (isPPTOn_uniform_bool encUnary).bind_with hbranch

private theorem mixEnsemble_eq_half (g : List Bool → List Bool) (n : ℕ) (x : List Bool) :
    mixEnsemble g n x =
      (2 : ℝ≥0∞)⁻¹ * prgEnsemble g n x + (2 : ℝ≥0∞)⁻¹ * BitString.uniformList n x := by
  simp only [mixEnsemble, mixSampler, prgEnsemble, ProbComp.eval_bind, ProbComp.eval_uniform,
    PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool,
    Nat.cast_ofNat, ite_true, Bool.false_eq_true, ite_false, ProbComp.eval_map,
    BitString.eval_sampleList]

private theorem compressJoint_mix_toOuterMeasure_toReal (g : List Bool → List Bool)
    (comp : List Bool → ProbComp (List Bool)) (n : ℕ) (S : Set (List Bool × List Bool)) :
    ((compressJoint (mixEnsemble g) comp n).toOuterMeasure S).toReal =
      (1 / 2 : ℝ) * ((compressJoint (prgEnsemble g) comp n).toOuterMeasure S).toReal +
        (1 / 2 : ℝ) * ((compressJoint BitString.uniformList comp n).toOuterMeasure S).toReal := by
  have heq : (compressJoint (mixEnsemble g) comp n).toOuterMeasure S =
      (2 : ℝ≥0∞)⁻¹ * (compressJoint (prgEnsemble g) comp n).toOuterMeasure S +
        (2 : ℝ≥0∞)⁻¹ * (compressJoint BitString.uniformList comp n).toOuterMeasure S := by
    simp only [compressJoint_toOuterMeasure, mixEnsemble_eq_half]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun x => ?_
    ring
  rw [heq, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.toOuterMeasure_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (PMF.toOuterMeasure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp [one_div]

private theorem failureProb_prg_le_two_mul (g : List Bool → List Bool)
    (comp : List Bool → ProbComp (List Bool)) (slack : ℕ → ℝ) (n : ℕ) :
    compressionFailureProb (prgEnsemble g) comp slack n ≤
      2 * compressionFailureProb (mixEnsemble g) comp slack n := by
  rw [compressionFailureProb_eq_toOuterMeasure, compressionFailureProb_eq_toOuterMeasure,
    compressJoint_mix_toOuterMeasure_toReal]
  have hnonneg : (0 : ℝ) ≤
      ((compressJoint BitString.uniformList comp n).toOuterMeasure
        {p | CompressionFailsAt slack n p.1 p.2}).toReal := ENNReal.toReal_nonneg
  linarith

private theorem failureProb_uniform_le_two_mul (g : List Bool → List Bool)
    (comp : List Bool → ProbComp (List Bool)) (slack : ℕ → ℝ) (n : ℕ) :
    compressionFailureProb BitString.uniformList comp slack n ≤
      2 * compressionFailureProb (mixEnsemble g) comp slack n := by
  rw [compressionFailureProb_eq_toOuterMeasure, compressionFailureProb_eq_toOuterMeasure,
    compressJoint_mix_toOuterMeasure_toReal]
  have hnonneg : (0 : ℝ) ≤
      ((compressJoint (prgEnsemble g) comp n).toOuterMeasure
        {p | CompressionFailsAt slack n p.1 p.2}).toReal := ENNReal.toReal_nonneg
  linarith

/-- Every string in the support of `prgEnsemble g n` has Kolmogorov complexity at most
`seedLen n + 3 * log₂ n + C` (`main.tex:246-248`). -/
private theorem K_prg_upper {g : List Bool → List Bool} (hg : PseudorandomGenerator g prgTarget) :
    ∃ C : ℕ, ∀ n : ℕ, ∀ x ∈ (prgEnsemble g n).support,
      (K x : ℝ) ≤ (seedLen n : ℝ) + 3 * Real.logb 2 n + C := by
  obtain ⟨C, hC⟩ := coding_upper_bound (isSamplable_prgEnsemble hg)
  refine ⟨C, fun n x hx => ?_⟩
  have hlen : x.length = n := isEnsemble_prgEnsemble hg.length_eq n x hx
  have hup := hC x (hlen.symm ▸ hx)
  rw [hlen] at hup
  have hmass_ge : (1 : ℝ) / (2 : ℝ) ^ seedLen n ≤ (prgEnsemble g n x).toReal := by
    simp only [prgEnsemble, PMF.mem_support_map_iff] at hx
    obtain ⟨seed, hseed, rfl⟩ := hx
    have hcard : 1 ≤ (Finset.univ.filter fun r : Fin (seedLen n) → Bool =>
        (g (List.ofFn r)).take n = (g seed).take n).card := by
      refine Finset.card_pos.mpr ⟨BitString.ofList (seedLen n) seed, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hseed)]
    have heq := BitString.uniformList_map_apply (fun s => (g s).take n) (seedLen n)
      ((g seed).take n)
    change (((BitString.uniformList (seedLen n)).map fun s => (g s).take n)
      ((g seed).take n)).toReal ≥ _
    rw [heq, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
    have h1 : (1 : ℝ) ≤ ((Finset.univ.filter fun r : Fin (seedLen n) → Bool =>
        (g (List.ofFn r)).take n = (g seed).take n).card : ℝ) := by exact_mod_cast hcard
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hpos : 0 < (prgEnsemble g n x).toReal := lt_of_lt_of_le (by positivity) hmass_ge
  have hinv_le : 1 / (prgEnsemble g n x).toReal ≤ (2 : ℝ) ^ seedLen n := by
    rw [div_le_iff₀ hpos]
    have hmul := mul_le_mul_of_nonneg_right hmass_ge (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ seedLen n)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    linarith
  have hlog_le : Real.logb 2 (1 / (prgEnsemble g n x).toReal) ≤ seedLen n := by
    calc Real.logb 2 (1 / (prgEnsemble g n x).toReal)
        ≤ Real.logb 2 ((2 : ℝ) ^ seedLen n) :=
          Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr hpos) hinv_le
      _ = seedLen n := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  linarith

/-- Length-threshold distinguisher at length `n`: accepts iff `2 * |comp x| ≤ n`. -/
private noncomputable def testLen (comp : List Bool → ProbComp (List Bool)) (n : ℕ)
    (x : List Bool) : ProbComp Bool :=
  (fun z => decide (2 * z.length ≤ n)) <$> comp x

private theorem distinguishingGame_testLen_true_toReal (D : ℕ → PMF (List Bool))
    (comp : List Bool → ProbComp (List Bool)) (n : ℕ) :
    (distinguishingGame (D n) (testLen comp n) true).toReal =
      ((compressJoint D comp n).toOuterMeasure {p | 2 * p.2.length ≤ n}).toReal := by
  have heq : distinguishingGame (D n) (testLen comp n) true =
      (compressJoint D comp n).toOuterMeasure {p | 2 * p.2.length ≤ n} := by
    rw [distinguishingGame_eq_bind, compressJoint_toOuterMeasure]
    change (∑' x, D n x * (ProbComp.eval (testLen comp n x)) true) =
      ∑' x, D n x * ((ProbComp.eval (comp x)).map fun z => (x, z)).toOuterMeasure
        {p | 2 * p.2.length ≤ n}
    refine tsum_congr fun x => congrArg (D n x * ·) ?_
    rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    simp only [testLen, ProbComp.eval_map, PMF.map_apply]
    refine tsum_congr fun z => ?_
    by_cases h : 2 * z.length ≤ n <;> simp [h]
  rw [heq]

/-- On `prgEnsemble g n`, if compression fails with probability `≤ 1 / 100` on `mixEnsemble g n`
and `seedLen n + 3 log₂ n + C + slack n ≤ n / 2`, then `testLen comp n` accepts with probability
at least `98 / 100`. -/
private theorem testLen_prg_ge {g : List Bool → List Bool} {C n : ℕ}
    (hK : ∀ x ∈ (prgEnsemble g n).support, (K x : ℝ) ≤ (seedLen n : ℝ) + 3 * Real.logb 2 n + C)
    {comp : List Bool → ProbComp (List Bool)} {slack : ℕ → ℝ}
    (hfail : compressionFailureProb (mixEnsemble g) comp slack n ≤ 1 / 100)
    (hsmall : (seedLen n : ℝ) + 3 * Real.logb 2 n + C + slack n ≤ (n : ℝ) / 2) :
    (98 / 100 : ℝ) ≤ (distinguishingGame (prgEnsemble g n) (testLen comp n) true).toReal := by
  rw [distinguishingGame_testLen_true_toReal]
  have hfp : compressionFailureProb (prgEnsemble g) comp slack n ≤ 2 / 100 := by
    linarith [failureProb_prg_le_two_mul g comp slack n]
  have hsp : 98 / 100 ≤ compressionSuccessProb (prgEnsemble g) comp slack n := by
    linarith [compressionFailureProb_add_successProb (prgEnsemble g) comp slack n]
  refine hsp.trans ?_
  rw [compressionSuccessProb_eq_toOuterMeasure]
  have hsupp_eq : (compressJoint (prgEnsemble g) comp n).toOuterMeasure
      ({p | ¬ CompressionFailsAt slack n p.1 p.2} ∩
        (compressJoint (prgEnsemble g) comp n).support) =
      (compressJoint (prgEnsemble g) comp n).toOuterMeasure
        {p | ¬ CompressionFailsAt slack n p.1 p.2} := by
    simp only [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    refine tsum_congr fun p => ?_
    by_cases hs : p ∈ (compressJoint (prgEnsemble g) comp n).support
    · by_cases hp : ¬ CompressionFailsAt slack n p.1 p.2
      · simp [hp, hs]
      · simp [hp]
    · have hzero := ((compressJoint (prgEnsemble g) comp n).apply_eq_zero_iff p).mpr hs
      simp [hzero]
  rw [← hsupp_eq]
  refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ ?_
  rintro ⟨x, z⟩ ⟨hgood, hsupp⟩
  have hxs : x ∈ (prgEnsemble g n).support := by
    obtain ⟨y, hy, _, _, hxy⟩ := mem_support_compressJoint_iff.mp hsupp
    exact (Prod.mk.inj hxy).1 ▸ hy
  have hlt : (z.length : ℝ) < (K x : ℝ) + slack n := (not_not.mp hgood).2
  have hKx := hK x hxs
  have h2z : (2 * z.length : ℝ) ≤ n := by linarith
  exact_mod_cast h2z

/-- On `BitString.uniformList n` (`n ≥ 28`), if compression fails with probability `≤ 1 / 100` on
`mixEnsemble g n`, then `testLen comp n` accepts with probability at most `3 / 100`. -/
private theorem testLen_uniform_le {g : List Bool → List Bool} {n : ℕ} (hn : 28 ≤ n)
    {comp : List Bool → ProbComp (List Bool)} {slack : ℕ → ℝ}
    (hfail : compressionFailureProb (mixEnsemble g) comp slack n ≤ 1 / 100) :
    (distinguishingGame (BitString.uniformList n) (testLen comp n) true).toReal ≤ 3 / 100 := by
  rw [distinguishingGame_testLen_true_toReal]
  have hfp : compressionFailureProb BitString.uniformList comp slack n ≤ 2 / 100 := by
    linarith [failureProb_uniform_le_two_mul g comp slack n]
  let LowK : Set (List Bool) := {x | (K x : ℝ) < (3 : ℝ) * n / 4}
  have hlowK_prob : ((BitString.uniformList n).toOuterMeasure LowK).toReal ≤ 1 / 100 := by
    have hlb := coding_lower_bound (BitString.uniformList n) (Δ := (n : ℝ) / 4) (by positivity)
    have hcomp := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (BitString.uniformList n)
      {x | Real.logb 2 (1 / (BitString.uniformList n x).toReal) - (n : ℝ) / 4 ≤ (K x : ℝ)}
    have hpow_le : (2 : ℝ) ^ (-((n : ℝ) / 4)) ≤ 1 / 100 := by
      have h7 : (7 : ℝ) ≤ (n : ℝ) / 4 := by
        have : (28 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      calc (2 : ℝ) ^ (-((n : ℝ) / 4))
          ≤ (2 : ℝ) ^ (-(7 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 1 / 128 := by norm_num
        _ ≤ 1 / 100 := by norm_num
    have hsub : LowK ∩ (BitString.uniformList n).support ⊆
        {x | Real.logb 2 (1 / (BitString.uniformList n x).toReal) - (n : ℝ) / 4 ≤ (K x : ℝ)}ᶜ := by
      rintro x ⟨hKx, hsupp⟩ hge
      have hlen : x.length = n := BitString.length_of_mem_support_uniformList hsupp
      have hunif_val : (BitString.uniformList n x).toReal = 1 / (2 : ℝ) ^ n := by
        have h1 := BitString.uniformList_map_apply id n x
        simp only [PMF.map_id, id_eq] at h1
        rw [h1, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow,
          ENNReal.toReal_ofNat]
        have hcard : (Finset.univ.filter fun r : Fin n → Bool => List.ofFn r = x).card = 1 := by
          rw [Finset.card_eq_one]
          refine ⟨BitString.ofList n x, ?_⟩
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hr
            rw [← hr, BitString.ofList_ofFn]
          · rintro rfl
            exact BitString.ofFn_ofList hlen
        rw [hcard, Nat.cast_one]
      have hlog : Real.logb 2 (1 / (BitString.uniformList n x).toReal) = n := by
        rw [hunif_val, one_div_one_div, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      have hge' : Real.logb 2 (1 / (BitString.uniformList n x).toReal) - (n : ℝ) / 4 ≤ (K x : ℝ) :=
        hge
      have hKx' : (K x : ℝ) < (3 : ℝ) * n / 4 := hKx
      rw [hlog] at hge'
      linarith
    have hsupp_eq : (BitString.uniformList n).toOuterMeasure
        (LowK ∩ (BitString.uniformList n).support) =
        (BitString.uniformList n).toOuterMeasure LowK := by
      simp only [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_congr fun x => ?_
      by_cases hs : x ∈ (BitString.uniformList n).support
      · by_cases hx : x ∈ LowK
        · simp [hx, hs]
        · simp [hx]
      · have hzero := ((BitString.uniformList n).apply_eq_zero_iff x).mpr hs
        simp [hzero]
    rw [← hsupp_eq]
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono (BitString.uniformList n) hsub
    linarith
  have hsub_union : {p : List Bool × List Bool | 2 * p.2.length ≤ n} ⊆
      {p | p.1 ∈ LowK} ∪ {p | CompressionFailsAt slack n p.1 p.2} := by
    rintro ⟨x, z⟩ hle
    by_cases hf : CompressionFailsAt slack n x z
    · exact Or.inr hf
    · left
      have hprod : universalPrefixBits.Produces z x := (not_not.mp hf).1
      have hK_le : (K x : ℝ) ≤ z.length := by exact_mod_cast K_le_length_of_produces hprod
      have h2z : (2 * z.length : ℝ) ≤ n := by exact_mod_cast hle
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      change (K x : ℝ) < 3 * n / 4
      linarith
  have hmarg : ((compressJoint BitString.uniformList comp n).toOuterMeasure
      {p | p.1 ∈ LowK}).toReal = ((BitString.uniformList n).toOuterMeasure LowK).toReal := by
    have heq : (compressJoint BitString.uniformList comp n).toOuterMeasure {p | p.1 ∈ LowK} =
        (BitString.uniformList n).toOuterMeasure LowK := by
      rw [compressJoint_toOuterMeasure,
        Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_congr fun x => ?_
      rw [PMF.toOuterMeasure_map_apply]
      by_cases hx : x ∈ LowK
      · have hpre : (fun z => (x, z)) ⁻¹' {p : List Bool × List Bool | p.1 ∈ LowK} = Set.univ := by
          ext z; simp [hx]
        rw [hpre, Set.indicator_of_mem hx, Pi.one_apply, mul_one,
          Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        simp [PMF.tsum_coe]
      · have hpre : (fun z => (x, z)) ⁻¹' {p : List Bool × List Bool | p.1 ∈ LowK} = ∅ := by
          ext z; simp [hx]
        rw [hpre, Set.indicator_of_notMem hx, mul_zero]
        simp
    rw [heq]
  have hunion : ((compressJoint BitString.uniformList comp n).toOuterMeasure
      ({p | p.1 ∈ LowK} ∪ {p | CompressionFailsAt slack n p.1 p.2})).toReal ≤
      ((compressJoint BitString.uniformList comp n).toOuterMeasure {p | p.1 ∈ LowK}).toReal +
        compressionFailureProb BitString.uniformList comp slack n := by
    rw [compressionFailureProb_eq_toOuterMeasure]
    have hle := MeasureTheory.measure_union_le
      (μ := (compressJoint BitString.uniformList comp n).toOuterMeasure)
      {p | p.1 ∈ LowK} {p | CompressionFailsAt slack n p.1 p.2}
    rw [← ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _,
      PMF.toOuterMeasure_ne_top _ _⟩) hle
  have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono
    (compressJoint BitString.uniformList comp n) hsub_union
  linarith

/-! ### Empirical selection lifting to a PRG distinguisher on seed length `m` -/

private def trialCount (m : ℕ) : ℕ :=
  64 * (m + 1)

private noncomputable def realTrial (g : List Bool → List Bool)
    (comp : List Bool → ProbComp (List Bool)) (m n' : ℕ) : ProbComp Bool := do
  let seed ← BitString.sampleList m
  testLen comp n' ((g seed).take n')

private noncomputable def idealTrial (comp : List Bool → ProbComp (List Bool))
    (n' : ℕ) : ProbComp Bool := do
  let word ← BitString.sampleList n'
  testLen comp n' word

private noncomputable def testOffset (g : List Bool → List Bool)
    (comp : List Bool → ProbComp (List Bool)) (m i : ℕ) : ProbComp Bool := do
  let n' := intervalStart m + i
  let cReal ← OracleComp.countTrue (trialCount m) (realTrial g comp m n')
  (fun cIdeal => decide (2 * cIdeal + trialCount m ≤ 2 * cReal)) <$>
    OracleComp.countTrue (trialCount m) (idealTrial comp n')

private def bestOffset (flags : List Bool) : ℕ :=
  Nat.findGreatest (fun k => 1 ≤ k ∧ flags.getD (k - 1) false = true) flags.length

private noncomputable def selectOffset (g : List Bool → List Bool)
    (comp : List Bool → ProbComp (List Bool)) (m : ℕ) : ProbComp ℕ :=
  bestOffset <$> (List.range (intervalLen m)).mapM (testOffset g comp m)

private noncomputable def prgDistinguisher (g : List Bool → List Bool)
    (comp : List Bool → ProbComp (List Bool)) : Distinguisher :=
  fun m w => do
    let k ← selectOffset g comp m
    if k = 0 then
      pure false
    else
      let n' := intervalStart m + (k - 1)
      testLen comp n' (w.take n')

private theorem isPPTOn_testLen {comp : List Bool → ProbComp (List Bool)}
    (hcomp : IsPPTOn encBits encBits comp) :
    IsPPTOn (encPair encUnary encBits) encBool
      (fun p : ℕ × List Bool => testLen comp p.1 p.2) := by
  unfold testLen
  have hc : IsPPTOn (encPair encUnary encBits) encBits (fun p : ℕ × List Bool => comp p.2) :=
    hcomp.preprocess (ComputableInPolyTime.snd encUnary encBits)
  refine hc.map_with (f := fun p z => decide (2 * z.length ≤ p.1)) ?_
  have hdec : (fun pair : (ℕ × List Bool) × List Bool => decide (2 * pair.2.length ≤ pair.1.1)) =
      (fun pair => (2 * pair.2.length - pair.1.1 == 0)) := by
    funext pair
    cases h : decide (2 * pair.2.length ≤ pair.1.1)
    · simp only [decide_eq_false_iff_not] at h
      simp [Nat.sub_eq_zero_iff_le, h]
    · simp only [decide_eq_true_eq] at h
      simp [h]
  rw [hdec]
  exact ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.unary_sub' (by fun_prop) (by fun_prop))
    (ComputableInPolyTime.const 0)

private theorem isPPTOn_realTrial {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits)
    {comp : List Bool → ProbComp (List Bool)} (hcomp : IsPPTOn encBits encBits comp) :
    IsPPTOn (encPair encUnary encUnary) encBool
      (fun p : ℕ × ℕ => realTrial g comp p.1 (intervalStart p.1 + p.2)) := by
  have htestLen := isPPTOn_testLen hcomp
  unfold realTrial
  have hsamp : IsPPTOn (encPair encUnary encUnary) encBits
      (fun p : ℕ × ℕ => BitString.sampleList p.1) :=
    (ComputableInPolyTime.fst encUnary encUnary).sampleList
  refine hsamp.bind_with ?_
  refine htestLen.preprocess (prepare := fun pair : (ℕ × ℕ) × List Bool =>
    (intervalStart pair.1.1 + pair.1.2, (g pair.2).take (intervalStart pair.1.1 + pair.1.2))) ?_
  unfold intervalStart
  fun_prop

private theorem isPPTOn_idealTrial {comp : List Bool → ProbComp (List Bool)}
    (hcomp : IsPPTOn encBits encBits comp) :
    IsPPTOn (encPair encUnary encUnary) encBool
      (fun p : ℕ × ℕ => idealTrial comp (intervalStart p.1 + p.2)) := by
  have htestLen := isPPTOn_testLen hcomp
  unfold idealTrial
  have hlen : ComputableInPolyTime (fun p : ℕ × ℕ => intervalStart p.1 + p.2)
      (encPair encUnary encUnary) encUnary := by
    unfold intervalStart
    fun_prop
  refine hlen.sampleList.bind_with ?_
  refine htestLen.preprocess (prepare := fun pair : (ℕ × ℕ) × List Bool =>
    (intervalStart pair.1.1 + pair.1.2, pair.2)) ?_
  unfold intervalStart
  fun_prop

private theorem isPPTOn_testOffset {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits)
    {comp : List Bool → ProbComp (List Bool)} (hcomp : IsPPTOn encBits encBits comp) :
    IsPPTOn (encPair encUnary encUnary) encBool
      (fun p : ℕ × ℕ => testOffset g comp p.1 p.2) := by
  have hrealTrial := isPPTOn_realTrial hg hcomp
  have hidealTrial := isPPTOn_idealTrial hcomp
  have hT : ComputableInPolyTime (fun p : ℕ × ℕ => trialCount p.1)
      (encPair encUnary encUnary) encUnary := by
    unfold trialCount
    fun_prop
  have hcR := hrealTrial.countTrue hT
  have hcI := hidealTrial.countTrue hT
  have hcI' : IsPPTOn (encPair (encPair encUnary encUnary) encUnary) encUnary
      (fun q => OracleComp.countTrue (trialCount q.1.1)
        (idealTrial comp (intervalStart q.1.1 + q.1.2))) :=
    hcI.preprocess (ComputableInPolyTime.fst _ _)
  have hcheck : ComputableInPolyTime
      (fun pair : ((ℕ × ℕ) × ℕ) × ℕ => decide (2 * pair.2 + trialCount pair.1.1.1 ≤ 2 * pair.1.2))
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encBool := by
    have hdec : (fun pair : ((ℕ × ℕ) × ℕ) × ℕ =>
          decide (2 * pair.2 + trialCount pair.1.1.1 ≤ 2 * pair.1.2)) =
        (fun pair => (2 * pair.2 + trialCount pair.1.1.1 - 2 * pair.1.2 == 0)) := by
      funext pair
      cases h : decide (2 * pair.2 + trialCount pair.1.1.1 ≤ 2 * pair.1.2)
      · simp only [decide_eq_false_iff_not] at h
        simp [Nat.sub_eq_zero_iff_le, h]
      · simp only [decide_eq_true_eq] at h
        simp [h]
    rw [hdec]
    let F := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
    have h1 : ComputableInPolyTime (fun pair : ((ℕ × ℕ) × ℕ) × ℕ => pair.1.1.1) F encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have h2 : ComputableInPolyTime (fun pair : ((ℕ × ℕ) × ℕ) × ℕ => pair.1.2) F encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have h3 : ComputableInPolyTime (fun pair : ((ℕ × ℕ) × ℕ) × ℕ => pair.2) F encUnary :=
      ComputableInPolyTime.snd _ _
    have hT' : ComputableInPolyTime (fun pair : ((ℕ × ℕ) × ℕ) × ℕ => trialCount pair.1.1.1)
        F encUnary := by
      unfold trialCount
      exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 64)
        (ComputableInPolyTime.unary_add' h1 (ComputableInPolyTime.const 1))
    have hlhs : ComputableInPolyTime
        (fun pair : ((ℕ × ℕ) × ℕ) × ℕ => 2 * pair.2 + trialCount pair.1.1.1) F encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) h3) hT'
    have hrhs : ComputableInPolyTime (fun pair : ((ℕ × ℕ) × ℕ) × ℕ => 2 * pair.1.2) F encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) h2
    exact ComputableInPolyTime.unary_beq (ComputableInPolyTime.unary_sub' hlhs hrhs)
      (ComputableInPolyTime.const 0)
  have hinner := hcI'.map_with
    (f := fun q cI => decide (2 * cI + trialCount q.1.1 ≤ 2 * q.2)) hcheck
  have hbind : IsPPTOn (encPair encUnary encUnary) encBool
      (fun p : ℕ × ℕ => do
        let cR ← OracleComp.countTrue (trialCount p.1)
          (realTrial g comp p.1 (intervalStart p.1 + p.2))
        (fun cI => decide (2 * cI + trialCount p.1 ≤ 2 * cR)) <$>
          OracleComp.countTrue (trialCount p.1) (idealTrial comp (intervalStart p.1 + p.2))) :=
    hcR.bind_with hinner
  refine hbind.congr fun p => ?_
  simp only [testOffset, ProbComp.eval_bind, ProbComp.eval_map]

private theorem isPPT_prgDistinguisher {g : List Bool → List Bool}
    (hg : ComputableInPolyTime g encBits encBits)
    {comp : List Bool → ProbComp (List Bool)} (hcomp : IsPPTOn encBits encBits comp) :
    IsPPT encBool (prgDistinguisher g comp) := by
  apply IsPPTOn.isPPT
  have htestLen := isPPTOn_testLen hcomp
  have htestOff := isPPTOn_testOffset hg hcomp
  have hrange : ComputableInPolyTime (fun m : ℕ => List.range (intervalLen m))
      encUnary (encList encUnary) := by
    unfold intervalLen
    exact ComputableInPolyTime.unary_range' (by fun_prop)
  have hflags : IsPPTOn encUnary (encList encBool)
      (fun m => (List.range (intervalLen m)).mapM (testOffset g comp m)) :=
    htestOff.mapMWith hrange
  have hflagsBits : IsPPTOn encUnary encBits
      (fun m => (List.range (intervalLen m)).mapM (testOffset g comp m)) := by
    simpa only [id_map'] using hflags.map ComputableInPolyTime.listToBits
  have hbest : ComputableInPolyTime bestOffset encBits encUnary := by
    unfold bestOffset
    refine ComputableInPolyTime.findGreatest (by fun_prop) ?_
    have hget : ComputableInPolyTime (fun p : List Bool × ℕ => p.1.getD (p.2 - 1) false)
        (encPair encBits encUnary) encBool :=
      ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst encBits encUnary)
        (by fun_prop) false
    fun_prop
  have hsel : IsPPTOn encUnary encUnary (selectOffset g comp) :=
    hflagsBits.map hbest
  have hsel2 : IsPPTOn (encPair encUnary encBits) encUnary (fun p : ℕ × List Bool =>
      selectOffset g comp p.1) :=
    hsel.preprocess (ComputableInPolyTime.fst encUnary encBits)
  refine hsel2.bind_with ?_
  refine IsPPTOn.ite (condition := fun q : (ℕ × List Bool) × ℕ => q.2 = 0) (by fun_prop)
    (ComputableInPolyTime.const false).isPPTOn ?_
  refine htestLen.preprocess (prepare := fun pair : (ℕ × List Bool) × ℕ =>
    (intervalStart pair.1.1 + (pair.2 - 1),
      pair.1.2.take (intervalStart pair.1.1 + (pair.2 - 1)))) ?_
  unfold intervalStart
  fun_prop

/-- Hoeffding tail for `OracleComp.countTrue`: empirical success count deviates from `T * p`
by at least `T * γ` with probability at most `2 * exp (-2 * T * γ^2)`. -/
private theorem countTrue_abs_sub_ge_le (T : ℕ) (prog : ProbComp Bool) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((ProbComp.eval (OracleComp.countTrue T prog)).toOuterMeasure
      {c : ℕ | (T : ℝ) * γ ≤ |(c : ℝ) - (T : ℝ) * (ProbComp.eval prog true).toReal|}).toReal ≤
      2 * Real.exp (-2 * (T : ℝ) * γ ^ 2) := by
  rw [ProbComp.eval_countTrue, PMF.toOuterMeasure_map_apply]
  let score : Fin T → Bool → ℝ := fun _ b => if b then 1 else 0
  have hscore : ∀ (i : Fin T) (b : Bool), b ∈ (ProbComp.eval prog).support →
      score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ b _
    cases b <;> simp [score]
  have hmean : (∑ _i : Fin T, ∑ b : Bool, (ProbComp.eval prog b).toReal * score _i b) =
      (T : ℝ) * (ProbComp.eval prog true).toReal := by
    simp only [score, Fintype.sum_bool, ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero,
      add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpre : (fun bits : Fin T → Bool => ∑ i : Fin T, (bits i).toNat) ⁻¹'
      {c : ℕ | (T : ℝ) * γ ≤ |(c : ℝ) - (T : ℝ) * (ProbComp.eval prog true).toReal|} =
      {bits : Fin T → Bool | (Fintype.card (Fin T) : ℝ) * γ ≤
        |(∑ i : Fin T, score i (bits i)) -
          ∑ i : Fin T, ∑ b : Bool, (ProbComp.eval prog b).toReal * score i b|} := by
    ext bits
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fintype.card_fin, hmean, Nat.cast_sum]
    have hsum_eq : (∑ i : Fin T, ((bits i).toNat : ℝ)) = ∑ i : Fin T, score i (bits i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      cases bits i <;> simp [score]
    rw [hsum_eq]
  rw [hpre]
  simpa only [Fintype.card_fin] using
    Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin T => ProbComp.eval prog)
      score hscore hγ

private theorem realTrial_true_eq (g : List Bool → List Bool)
    (comp : List Bool → ProbComp (List Bool)) (m n' : ℕ) :
    ProbComp.eval (realTrial g comp m n') true =
      distinguishingGame ((BitString.uniformList m).map fun s => (g s).take n')
        (testLen comp n') true := by
  simp only [realTrial, distinguishingGame_eq_bind, ProbComp.eval_bind, BitString.eval_sampleList]
  change ((BitString.uniformList m).bind _) true =
    (((BitString.uniformList m).map fun s => (g s).take n').bind _) true
  rw [PMF.bind_map]
  rfl

private theorem idealTrial_true_eq (comp : List Bool → ProbComp (List Bool)) (n' : ℕ) :
    ProbComp.eval (idealTrial comp n') true =
      distinguishingGame (BitString.uniformList n') (testLen comp n') true := by
  simp only [idealTrial, distinguishingGame_eq_bind, ProbComp.eval_bind, BitString.eval_sampleList]
  rfl

/-- Concentration for `testOffset`: if the true gap is `≥ 95 / 100`, `testOffset` returns `false`
with probability `≤ 4 * exp (-2 * (m + 1))`. -/
private theorem testOffset_false_le (g : List Bool → List Bool)
    (comp : List Bool → ProbComp (List Bool)) (m i : ℕ)
    (hgap : (95 / 100 : ℝ) ≤
      (ProbComp.eval (realTrial g comp m (intervalStart m + i)) true).toReal -
        (ProbComp.eval (idealTrial comp (intervalStart m + i)) true).toReal) :
    (ProbComp.eval (testOffset g comp m i) false).toReal ≤
      4 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) := by
  let T := trialCount m
  let pR := (ProbComp.eval (realTrial g comp m (intervalStart m + i)) true).toReal
  let pI := (ProbComp.eval (idealTrial comp (intervalStart m + i)) true).toReal
  let μR := ProbComp.eval (OracleComp.countTrue T (realTrial g comp m (intervalStart m + i)))
  let μI := ProbComp.eval (OracleComp.countTrue T (idealTrial comp (intervalStart m + i)))
  let badR : Set ℕ := {c | (T : ℝ) * (1 / 8) ≤ |(c : ℝ) - (T : ℝ) * pR|}
  let badI : Set ℕ := {c | (T : ℝ) * (1 / 8) ≤ |(c : ℝ) - (T : ℝ) * pI|}
  have hbadR : (μR.toOuterMeasure badR).toReal ≤ 2 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) := by
    have h := countTrue_abs_sub_ge_le T (realTrial g comp m (intervalStart m + i))
      (γ := 1 / 8) (by norm_num)
    have hexp : -2 * (T : ℝ) * (1 / 8 : ℝ) ^ 2 = -2 * ((m + 1 : ℕ) : ℝ) := by
      dsimp only [T, trialCount]
      push_cast
      ring
    rwa [hexp] at h
  have hbadI : (μI.toOuterMeasure badI).toReal ≤ 2 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) := by
    have h := countTrue_abs_sub_ge_le T (idealTrial comp (intervalStart m + i))
      (γ := 1 / 8) (by norm_num)
    have hexp : -2 * (T : ℝ) * (1 / 8 : ℝ) ^ 2 = -2 * ((m + 1 : ℕ) : ℝ) := by
      dsimp only [T, trialCount]
      push_cast
      ring
    rwa [hexp] at h
  have hle : ProbComp.eval (testOffset g comp m i) false ≤
      μR.toOuterMeasure badR + μI.toOuterMeasure badI := by
    simp only [testOffset, ProbComp.eval_bind, ProbComp.eval_map, PMF.map, Function.comp_def,
      PMF.bind_apply]
    calc ∑' cR : ℕ, μR cR * ∑' cI : ℕ, μI cI *
          PMF.pure (decide (2 * cI + T ≤ 2 * cR)) false
        ≤ ∑' cR : ℕ, μR cR * (badR.indicator 1 cR + μI.toOuterMeasure badI) := by
          refine tsum_le_tsum fun cR => mul_le_mul_right ?_ _
          by_cases hcR : cR ∈ badR
          · rw [Set.indicator_of_mem hcR, Pi.one_apply]
            have h1 : (∑' cI : ℕ, μI cI * PMF.pure (decide (2 * cI + T ≤ 2 * cR)) false) ≤ 1 := by
              calc _ ≤ ∑' cI : ℕ, μI cI * 1 := tsum_le_tsum fun cI =>
                    mul_le_mul_right (PMF.coe_le_one _ _) _
                _ = 1 := by simp [PMF.tsum_coe]
            exact h1.trans le_self_add
          · rw [Set.indicator_of_notMem hcR, zero_add,
              Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
            refine tsum_le_tsum fun cI => mul_le_mul_right ?_ _
            by_cases hcI : cI ∈ badI
            · rw [Set.indicator_of_mem hcI, Pi.one_apply]
              exact PMF.coe_le_one _ _
            · have hdec : decide (2 * cI + T ≤ 2 * cR) = true := by
                rw [decide_eq_true_eq]
                have hR' : |(cR : ℝ) - (T : ℝ) * pR| < (T : ℝ) * (1 / 8) := not_le.mp hcR
                have hI' : |(cI : ℝ) - (T : ℝ) * pI| < (T : ℝ) * (1 / 8) := not_le.mp hcI
                have hRlo : (T : ℝ) * pR - (T : ℝ) * (1 / 8) < cR := by
                  linarith [(abs_sub_lt_iff.mp hR').2]
                have hIhi : (cI : ℝ) < (T : ℝ) * pI + (T : ℝ) * (1 / 8) := by
                  linarith [(abs_sub_lt_iff.mp hI').1]
                have hTpos : (0 : ℝ) < T := by dsimp only [T, trialCount]; positivity
                have hineq : (2 * cI + T : ℝ) ≤ 2 * cR := by nlinarith
                exact_mod_cast hineq
              rw [hdec, PMF.pure_apply]
              simp
      _ = μR.toOuterMeasure badR + μI.toOuterMeasure badI := by
          simp_rw [mul_add]
          rw [tsum_add, ← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
            ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hreal : (ProbComp.eval (testOffset g comp m i) false).toReal ≤
      (μR.toOuterMeasure badR).toReal + (μI.toOuterMeasure badI).toReal := by
    rw [← ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _,
      PMF.toOuterMeasure_ne_top _ _⟩) hle
  linarith

/-- Concentration for `testOffset`: if the true gap is `< 1 / 4`, `testOffset` returns `true`
with probability `≤ 4 * exp (-2 * (m + 1))`. -/
private theorem testOffset_true_le (g : List Bool → List Bool)
    (comp : List Bool → ProbComp (List Bool)) (m i : ℕ)
    (hgap : (ProbComp.eval (realTrial g comp m (intervalStart m + i)) true).toReal -
      (ProbComp.eval (idealTrial comp (intervalStart m + i)) true).toReal < 1 / 4) :
    (ProbComp.eval (testOffset g comp m i) true).toReal ≤
      4 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) := by
  let T := trialCount m
  let pR := (ProbComp.eval (realTrial g comp m (intervalStart m + i)) true).toReal
  let pI := (ProbComp.eval (idealTrial comp (intervalStart m + i)) true).toReal
  let μR := ProbComp.eval (OracleComp.countTrue T (realTrial g comp m (intervalStart m + i)))
  let μI := ProbComp.eval (OracleComp.countTrue T (idealTrial comp (intervalStart m + i)))
  let badR : Set ℕ := {c | (T : ℝ) * (1 / 8) ≤ |(c : ℝ) - (T : ℝ) * pR|}
  let badI : Set ℕ := {c | (T : ℝ) * (1 / 8) ≤ |(c : ℝ) - (T : ℝ) * pI|}
  have hbadR : (μR.toOuterMeasure badR).toReal ≤ 2 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) := by
    have h := countTrue_abs_sub_ge_le T (realTrial g comp m (intervalStart m + i))
      (γ := 1 / 8) (by norm_num)
    have hexp : -2 * (T : ℝ) * (1 / 8 : ℝ) ^ 2 = -2 * ((m + 1 : ℕ) : ℝ) := by
      dsimp only [T, trialCount]; push_cast; ring
    rwa [hexp] at h
  have hbadI : (μI.toOuterMeasure badI).toReal ≤ 2 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) := by
    have h := countTrue_abs_sub_ge_le T (idealTrial comp (intervalStart m + i))
      (γ := 1 / 8) (by norm_num)
    have hexp : -2 * (T : ℝ) * (1 / 8 : ℝ) ^ 2 = -2 * ((m + 1 : ℕ) : ℝ) := by
      dsimp only [T, trialCount]; push_cast; ring
    rwa [hexp] at h
  have hle : ProbComp.eval (testOffset g comp m i) true ≤
      μR.toOuterMeasure badR + μI.toOuterMeasure badI := by
    simp only [testOffset, ProbComp.eval_bind, ProbComp.eval_map, PMF.map, Function.comp_def,
      PMF.bind_apply]
    calc ∑' cR : ℕ, μR cR * ∑' cI : ℕ, μI cI *
          PMF.pure (decide (2 * cI + T ≤ 2 * cR)) true
        ≤ ∑' cR : ℕ, μR cR * (badR.indicator 1 cR + μI.toOuterMeasure badI) := by
          refine tsum_le_tsum fun cR => mul_le_mul_right ?_ _
          by_cases hcR : cR ∈ badR
          · rw [Set.indicator_of_mem hcR, Pi.one_apply]
            have h1 : (∑' cI : ℕ, μI cI * PMF.pure (decide (2 * cI + T ≤ 2 * cR)) true) ≤ 1 := by
              calc _ ≤ ∑' cI : ℕ, μI cI * 1 := tsum_le_tsum fun cI =>
                    mul_le_mul_right (PMF.coe_le_one _ _) _
                _ = 1 := by simp [PMF.tsum_coe]
            exact h1.trans le_self_add
          · rw [Set.indicator_of_notMem hcR, zero_add,
              Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
            refine tsum_le_tsum fun cI => mul_le_mul_right ?_ _
            by_cases hcI : cI ∈ badI
            · rw [Set.indicator_of_mem hcI, Pi.one_apply]
              exact PMF.coe_le_one _ _
            · have hdec : decide (2 * cI + T ≤ 2 * cR) = false := by
                rw [decide_eq_false_iff_not]
                have hR' : |(cR : ℝ) - (T : ℝ) * pR| < (T : ℝ) * (1 / 8) := not_le.mp hcR
                have hI' : |(cI : ℝ) - (T : ℝ) * pI| < (T : ℝ) * (1 / 8) := not_le.mp hcI
                have hRhi : (cR : ℝ) < (T : ℝ) * pR + (T : ℝ) * (1 / 8) := by
                  linarith [(abs_sub_lt_iff.mp hR').1]
                have hIlo : (T : ℝ) * pI - (T : ℝ) * (1 / 8) < cI := by
                  linarith [(abs_sub_lt_iff.mp hI').2]
                have hTpos : (0 : ℝ) < T := by dsimp only [T, trialCount]; positivity
                have hineq : (2 * cR : ℝ) < 2 * cI + T := by nlinarith
                intro hle'
                have hleR : (2 * cI + T : ℝ) ≤ 2 * cR := by exact_mod_cast hle'
                linarith
              rw [hdec, PMF.pure_apply]
              simp
      _ = μR.toOuterMeasure badR + μI.toOuterMeasure badI := by
          simp_rw [mul_add]
          rw [tsum_add, ← Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
            ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hreal : (ProbComp.eval (testOffset g comp m i) true).toReal ≤
      (μR.toOuterMeasure badR).toReal + (μI.toOuterMeasure badI).toReal := by
    rw [← ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _,
      PMF.toOuterMeasure_ne_top _ _⟩) hle
  linarith

/-- Elementary exponential decay: `16 * (m + 1)^2 * exp (-2 * (m + 1)) ≤ 1 / 10` for `m ≥ 60`. -/
private theorem union_bound_exp_le {m : ℕ} (hm : 60 ≤ m) :
    16 * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) ≤ 1 / 10 := by
  have hm1 : (61 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 61 ≤ m + 1 by omega)
  have hexp_ge : (((m + 1 : ℕ) : ℝ) / 2) ^ 4 ≤ Real.exp (2 * ((m + 1 : ℕ) : ℝ)) := by
    have h1 : ((m + 1 : ℕ) : ℝ) / 2 ≤ Real.exp (((m + 1 : ℕ) : ℝ) / 2) := by
      linarith [Real.add_one_le_exp (((m + 1 : ℕ) : ℝ) / 2)]
    calc (((m + 1 : ℕ) : ℝ) / 2) ^ 4
        ≤ (Real.exp (((m + 1 : ℕ) : ℝ) / 2)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = Real.exp (4 * (((m + 1 : ℕ) : ℝ) / 2)) := by rw [← Real.exp_nat_mul]; norm_num
      _ = Real.exp (2 * ((m + 1 : ℕ) : ℝ)) := by ring_nf
  have hneg : Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) = (Real.exp (2 * ((m + 1 : ℕ) : ℝ)))⁻¹ := by
    rw [show -2 * ((m + 1 : ℕ) : ℝ) = -(2 * ((m + 1 : ℕ) : ℝ)) by ring, Real.exp_neg]
  rw [hneg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have hsq : (61 : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  have hquart : 160 * ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) / 2) ^ 4 := by
    have hpow4 : (((m + 1 : ℕ) : ℝ) / 2) ^ 4 =
        (((m + 1 : ℕ) : ℝ) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) / 16 := by ring
    rw [hpow4]
    nlinarith
  linarith

/-- Whenever some offset `i₀ < intervalLen m` has gap `≥ 95 / 100` and `m ≥ 60`,
`prgDistinguisher g comp` achieves advantage `≥ 1 / 8` at seed length `m`. -/
private theorem prgDistinguisher_advantage_ge {g : List Bool → List Bool}
    (comp : List Bool → ProbComp (List Bool)) {m i₀ : ℕ} (hm : 60 ≤ m)
    (hi₀ : i₀ < intervalLen m)
    (hgap₀ : (95 / 100 : ℝ) ≤
      (ProbComp.eval (realTrial g comp m (intervalStart m + i₀)) true).toReal -
        (ProbComp.eval (idealTrial comp (intervalStart m + i₀)) true).toReal) :
    (1 / 8 : ℝ) ≤
      (Game.advantage
        (distinguishingGame (generatorEnsemble g m) (prgDistinguisher g comp m))
        (distinguishingGame (BitString.uniformList (prgTarget m))
          (prgDistinguisher g comp m)) : ℝ) := by
  let gap (i : ℕ) : ℝ :=
    (ProbComp.eval (realTrial g comp m (intervalStart m + i)) true).toReal -
      (ProbComp.eval (idealTrial comp (intervalStart m + i)) true).toReal
  let sel := ProbComp.eval (selectOffset g comp m)
  let realProb (k : ℕ) : ℝ :=
    if k = 0 then 0 else
      (ProbComp.eval (realTrial g comp m (intervalStart m + (k - 1))) true).toReal
  let idealProb (k : ℕ) : ℝ :=
    if k = 0 then 0 else
      (ProbComp.eval (idealTrial comp (intervalStart m + (k - 1))) true).toReal
  -- Express real and ideal acceptance probabilities by conditioning on `k ← selectOffset g comp m`.
  have hsel_supp : ∀ k ∈ sel.support, k ≤ intervalLen m := by
    intro k hk
    simp only [sel, selectOffset, ProbComp.eval_map, PMF.mem_support_map_iff] at hk
    obtain ⟨flags, hflags, rfl⟩ := hk
    have hfl := ((ProbComp.mem_support_mapM_iff _ _ _).mp hflags).length_eq
    rw [List.length_range] at hfl
    exact (Nat.findGreatest_le _).trans_eq hfl.symm
  have hreal_eq : (distinguishingGame (generatorEnsemble g m) (prgDistinguisher g comp m)
      true).toReal = ∑ k ∈ Finset.range (intervalLen m + 1), (sel k).toReal * realProb k := by
    have hbind : distinguishingGame (generatorEnsemble g m) (prgDistinguisher g comp m) true =
        ∑' k : ℕ, sel k *
          (if k = 0 then (0 : ℝ≥0∞)
           else ProbComp.eval (realTrial g comp m (intervalStart m + (k - 1))) true) := by
      simp only [distinguishingGame_eq_bind, prgDistinguisher, ProbComp.eval_bind,
        generatorEnsemble]
      change (((BitString.uniformList m).map g).bind fun word =>
        sel.bind fun k =>
          (if k = 0 then pure false
            else testLen comp (intervalStart m + (k - 1))
              (word.take (intervalStart m + (k - 1)))).eval) true = _
      rw [PMF.bind_comm]
      simp only [PMF.bind_apply]
      refine tsum_congr fun k => congrArg (sel k * ·) ?_
      by_cases hk : k = 0
      · simp [hk, ProbComp.eval_pure, PMF.pure_apply]
      · simp only [hk, ↓reduceIte, realTrial_true_eq, distinguishingGame_eq_bind]
        change ((((BitString.uniformList m).map g).bind fun word =>
          (testLen comp (intervalStart m + (k - 1))
            (word.take (intervalStart m + (k - 1)))).eval) true) =
          ((((BitString.uniformList m).map fun s => (g s).take (intervalStart m + (k - 1))).bind
            fun word => (testLen comp (intervalStart m + (k - 1)) word).eval) true)
        rw [PMF.bind_map, PMF.bind_map]
        rfl
    have hfin : (∑' k : ℕ, sel k *
          (if k = 0 then (0 : ℝ≥0∞)
           else ProbComp.eval (realTrial g comp m (intervalStart m + (k - 1))) true)) =
        ∑ k ∈ Finset.range (intervalLen m + 1), sel k *
          (if k = 0 then (0 : ℝ≥0∞)
           else ProbComp.eval (realTrial g comp m (intervalStart m + (k - 1))) true) := by
      refine tsum_eq_sum fun k hk => ?_
      have hnot : k ∉ sel.support := fun hs =>
        hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (hsel_supp k hs)))
      simp [(sel.apply_eq_zero_iff k).mpr hnot]
    rw [hbind, hfin, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ENNReal.toReal_mul]
      by_cases hk : k = 0 <;> simp [hk, realProb]
    · intro k _
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  have hideal_eq : (distinguishingGame (BitString.uniformList (prgTarget m))
      (prgDistinguisher g comp m) true).toReal =
      ∑ k ∈ Finset.range (intervalLen m + 1), (sel k).toReal * idealProb k := by
    have hbind : distinguishingGame (BitString.uniformList (prgTarget m))
        (prgDistinguisher g comp m) true =
        ∑' k : ℕ, sel k *
          (if k = 0 then (0 : ℝ≥0∞)
           else if k ≤ intervalLen m then
             ProbComp.eval (idealTrial comp (intervalStart m + (k - 1))) true
           else (BitString.uniformList (prgTarget m)).bind
             (fun w => ProbComp.eval (testLen comp (intervalStart m + (k - 1))
               (w.take (intervalStart m + (k - 1))))) true) := by
      simp only [distinguishingGame_eq_bind, prgDistinguisher, ProbComp.eval_bind]
      change ((BitString.uniformList (prgTarget m)).bind fun word =>
        sel.bind fun k =>
          (if k = 0 then pure false
            else testLen comp (intervalStart m + (k - 1))
              (word.take (intervalStart m + (k - 1)))).eval) true = _
      rw [PMF.bind_comm]
      simp only [PMF.bind_apply]
      refine tsum_congr fun k => congrArg (sel k * ·) ?_
      by_cases hk : k = 0
      · simp [hk, ProbComp.eval_pure, PMF.pure_apply]
      · simp only [hk, ↓reduceIte]
        by_cases hkle : k ≤ intervalLen m
        · simp only [hkle, ↓reduceIte, idealTrial_true_eq, distinguishingGame_eq_bind]
          have hle_t : intervalStart m + (k - 1) ≤ prgTarget m :=
            interval_le_prgTarget m (k - 1) (by omega)
          have htake := BitString.uniformList_take hle_t
          change ((BitString.uniformList (prgTarget m)).bind fun w =>
            (testLen comp (intervalStart m + (k - 1))
              (w.take (intervalStart m + (k - 1)))).eval) true =
            ((BitString.uniformList (intervalStart m + (k - 1))).bind fun w =>
              (testLen comp (intervalStart m + (k - 1)) w).eval) true
          rw [← htake, PMF.bind_map]
          rfl
        · simp [hkle]
    have hfin : (∑' k : ℕ, sel k *
          (if k = 0 then (0 : ℝ≥0∞)
           else if k ≤ intervalLen m then
             ProbComp.eval (idealTrial comp (intervalStart m + (k - 1))) true
           else (BitString.uniformList (prgTarget m)).bind
             (fun w => ProbComp.eval (testLen comp (intervalStart m + (k - 1))
               (w.take (intervalStart m + (k - 1))))) true)) =
        ∑ k ∈ Finset.range (intervalLen m + 1), sel k *
          (if k = 0 then (0 : ℝ≥0∞)
           else ProbComp.eval (idealTrial comp (intervalStart m + (k - 1))) true) := by
      rw [tsum_eq_sum (s := Finset.range (intervalLen m + 1))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkle : k ≤ intervalLen m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk0 : k = 0 <;> simp [hk0, hkle]
      · intro k hk
        have hnot : k ∉ sel.support := fun hs =>
          hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (hsel_supp k hs)))
        simp [(sel.apply_eq_zero_iff k).mpr hnot]
    rw [hbind, hfin, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ENNReal.toReal_mul]
      by_cases hk : k = 0 <;> simp [hk, idealProb]
    · intro k _
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  -- Bound the probability that `selectOffset` fails to return a `k ≥ 1` with `gap (k - 1) ≥ 1 / 4`.
  let BadK : Set ℕ := {k | k = 0 ∨ gap (k - 1) < 1 / 4}
  have hbadK_prob : (sel.toOuterMeasure BadK).toReal ≤ 1 / 10 := by
    let P := Cslib.Probability.PMF.piFin fun j : Fin (intervalLen m) =>
      ProbComp.eval (testOffset g comp m j.val)
    have hsel_eq : sel = P.map (fun v => bestOffset (List.ofFn v)) := by
      simp only [sel, selectOffset, ProbComp.eval_map, ProbComp.eval_mapM_range, PMF.map_comp]
      rfl
    rw [hsel_eq, PMF.toOuterMeasure_map_apply]
    let Ev0 : Set (Fin (intervalLen m) → Bool) := {v | v ⟨i₀, hi₀⟩ = false}
    let EvBad (j : Fin (intervalLen m)) : Set (Fin (intervalLen m) → Bool) :=
      {v | gap j.val < 1 / 4 ∧ v j = true}
    have hsub : (fun v => bestOffset (List.ofFn v)) ⁻¹' BadK ⊆
        Ev0 ∪ ⋃ j : Fin (intervalLen m), EvBad j := by
      intro v hv
      by_cases h0 : v ⟨i₀, hi₀⟩ = false
      · exact Or.inl h0
      · right
        have htrue0 : v ⟨i₀, hi₀⟩ = true := Bool.eq_true_of_not_eq_false h0
        have hk_ge : i₀ + 1 ≤ bestOffset (List.ofFn v) := by
          unfold bestOffset
          rw [List.length_ofFn]
          refine Nat.le_findGreatest (by omega) ⟨by omega, ?_⟩
          simp [htrue0, hi₀]
        have hk_pos : bestOffset (List.ofFn v) ≠ 0 := by omega
        have hk_le : bestOffset (List.ofFn v) ≤ intervalLen m := by
          unfold bestOffset
          rw [List.length_ofFn]
          exact Nat.findGreatest_le _
        have hk_spec := Nat.findGreatest_spec (P := fun k =>
            1 ≤ k ∧ (List.ofFn v).getD (k - 1) false = true) (m := i₀ + 1)
            (n := (List.ofFn v).length) (by rw [List.length_ofFn]; omega)
            ⟨by omega, by simp [htrue0, hi₀]⟩
        have hgap_lt : gap (bestOffset (List.ofFn v) - 1) < 1 / 4 := by
          rcases hv with hzero | hlt
          · exact absurd hzero hk_pos
          · exact hlt
        let j : Fin (intervalLen m) := ⟨bestOffset (List.ofFn v) - 1, by omega⟩
        refine Set.mem_iUnion.mpr ⟨j, hgap_lt, ?_⟩
        have hspec2 : (List.ofFn v).getD j.val false = true := hk_spec.2
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left j.isLt,
          Option.getD_some] at hspec2
        exact hspec2
    have hEv0 : (P.toOuterMeasure Ev0).toReal ≤ 4 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) := by
      have hmarg : P.toOuterMeasure Ev0 = ProbComp.eval (testOffset g comp m i₀) false := by
        have hmap := Cslib.Probability.PMF.piFin_map_eval
          (fun j : Fin (intervalLen m) => ProbComp.eval (testOffset g comp m j.val)) ⟨i₀, hi₀⟩
        have h1 : (P.map fun v => v ⟨i₀, hi₀⟩).toOuterMeasure {false} =
            ProbComp.eval (testOffset g comp m i₀) false := by
          rw [hmap, PMF.toOuterMeasure_apply_singleton]
        rw [← h1, PMF.toOuterMeasure_map_apply]
        rfl
      rw [hmarg]
      exact testOffset_false_le g comp m i₀ hgap₀
    have hEvBad : ∀ j : Fin (intervalLen m),
        (P.toOuterMeasure (EvBad j)).toReal ≤ 4 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) := by
      intro j
      by_cases hgj : gap j.val < 1 / 4
      · have hmarg : P.toOuterMeasure (EvBad j) =
            ProbComp.eval (testOffset g comp m j.val) true := by
          have hmap := Cslib.Probability.PMF.piFin_map_eval
            (fun r : Fin (intervalLen m) => ProbComp.eval (testOffset g comp m r.val)) j
          have h1 : (P.map fun v => v j).toOuterMeasure {true} =
              ProbComp.eval (testOffset g comp m j.val) true := by
            rw [hmap, PMF.toOuterMeasure_apply_singleton]
          rw [← h1, PMF.toOuterMeasure_map_apply]
          congr 1
          ext v
          simp only [Set.mem_preimage, Set.mem_singleton_iff, EvBad, Set.mem_ofPred_eq, hgj,
            true_and]
        rw [hmarg]
        exact testOffset_true_le g comp m j.val hgj
      · have hempty : EvBad j = ∅ := by
          ext v
          simp only [EvBad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hlt
          exact absurd hlt hgj
        rw [hempty]
        simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
        positivity
    have hunion_enn : P.toOuterMeasure (Ev0 ∪ ⋃ j : Fin (intervalLen m), EvBad j) ≤
        P.toOuterMeasure Ev0 + ∑ j : Fin (intervalLen m), P.toOuterMeasure (EvBad j) := by
      refine (MeasureTheory.measure_union_le Ev0 _).trans (add_le_add le_rfl ?_)
      have hfin_u : (⋃ j : Fin (intervalLen m), EvBad j) =
          ⋃ j ∈ (Finset.univ : Finset (Fin (intervalLen m))), EvBad j := by simp
      rw [hfin_u]
      exact MeasureTheory.measure_biUnion_finset_le _ _
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono P hsub
    have hunion_real : (P.toOuterMeasure (Ev0 ∪ ⋃ j : Fin (intervalLen m), EvBad j)).toReal ≤
        (P.toOuterMeasure Ev0).toReal +
          ∑ j : Fin (intervalLen m), (P.toOuterMeasure (EvBad j)).toReal := by
      have hfin_sum : (∑ j : Fin (intervalLen m), P.toOuterMeasure (EvBad j)) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun j _ => PMF.toOuterMeasure_ne_top _ _
      rw [← ENNReal.toReal_sum (fun j _ => PMF.toOuterMeasure_ne_top _ _),
        ← ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) hfin_sum]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, hfin_sum⟩)
        hunion_enn
    have hsum_le : (P.toOuterMeasure Ev0).toReal +
        ∑ j : Fin (intervalLen m), (P.toOuterMeasure (EvBad j)).toReal ≤
        ((intervalLen m + 1 : ℕ) : ℝ) * (4 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ))) := by
      calc _ ≤ 4 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) +
            ∑ _j : Fin (intervalLen m), (4 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ))) :=
            add_le_add hEv0 (Finset.sum_le_sum fun j _ => hEvBad j)
        _ = ((intervalLen m + 1 : ℕ) : ℝ) * (4 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
    have hlen_le : ((intervalLen m + 1 : ℕ) : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : intervalLen m + 1 ≤ 4 * (m + 1) ^ 2 := by
        unfold intervalLen
        have h : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
        have hsq : 4 * (m + 1) ^ 2 = 4 * m ^ 2 + 8 * m + 4 := by ring
        omega
      exact_mod_cast h1
    calc (P.toOuterMeasure ((fun v => bestOffset (List.ofFn v)) ⁻¹' BadK)).toReal
        ≤ ((intervalLen m + 1 : ℕ) : ℝ) * (4 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ))) :=
          hmono.trans (hunion_real.trans hsum_le)
      _ ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 * (4 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ))) := by gcongr
      _ = 16 * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * ((m + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 1 / 10 := union_bound_exp_le hm
  -- Sum the gap over `k ∈ range (intervalLen m + 1)`.
  have hsum_sel : ∑ k ∈ Finset.range (intervalLen m + 1), (sel k).toReal = 1 := by
    have htsum : (∑' k : ℕ, sel k) = 1 := sel.tsum_coe
    have hfin : (∑' k : ℕ, sel k) = ∑ k ∈ Finset.range (intervalLen m + 1), sel k := by
      refine tsum_eq_sum fun k hk => ?_
      have hnot : k ∉ sel.support := fun hs =>
        hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (hsel_supp k hs)))
      exact (sel.apply_eq_zero_iff k).mpr hnot
    rw [hfin] at htsum
    have h := congrArg ENNReal.toReal htsum
    rwa [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ENNReal.toReal_one] at h
  have hbad_sum : ∑ k ∈ Finset.range (intervalLen m + 1),
      (if k ∈ BadK then (sel k).toReal else 0) = (sel.toOuterMeasure BadK).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
    have hfin : (∑' k : ℕ, sel k * BadK.indicator 1 k) =
        ∑ k ∈ Finset.range (intervalLen m + 1), sel k * BadK.indicator 1 k := by
      refine tsum_eq_sum fun k hk => ?_
      have hnot : k ∉ sel.support := fun hs =>
        hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (hsel_supp k hs)))
      simp [(sel.apply_eq_zero_iff k).mpr hnot]
    rw [hfin, ENNReal.toReal_sum (fun k _ => by
      by_cases hk : k ∈ BadK
      · simp [Set.indicator_of_mem hk, PMF.apply_ne_top]
      · simp [Set.indicator_of_notMem hk])]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ BadK
    · simp [hk]
    · simp [hk]
  have hdiff_ge : (1 / 8 : ℝ) ≤
      (distinguishingGame (generatorEnsemble g m) (prgDistinguisher g comp m) true).toReal -
        (distinguishingGame (BitString.uniformList (prgTarget m))
          (prgDistinguisher g comp m) true).toReal := by
    rw [hreal_eq, hideal_eq, ← Finset.sum_sub_distrib]
    have hterm : ∀ k ∈ Finset.range (intervalLen m + 1),
        (sel k).toReal * (1 / 4 : ℝ) - (if k ∈ BadK then (sel k).toReal * (5 / 4 : ℝ) else 0) ≤
          (sel k).toReal * realProb k - (sel k).toReal * idealProb k := by
      intro k _
      have hsel0 : (0 : ℝ) ≤ (sel k).toReal := ENNReal.toReal_nonneg
      by_cases hk : k ∈ BadK
      · rw [ite_eq_left hk]
        have hdiff_lb : -(1 : ℝ) ≤ realProb k - idealProb k := by
          have hr0 : 0 ≤ realProb k := by
            by_cases h0 : k = 0 <;> simp [realProb, h0, ENNReal.toReal_nonneg]
          have hi1 : idealProb k ≤ 1 := by
            by_cases h0 : k = 0
            · simp [idealProb, h0]
            · simp only [idealProb, h0, ↓reduceIte]
              exact Cslib.Probability.PMF.toReal_apply_le_one _ _
          linarith
        nlinarith
      · rw [ite_eq_right hk, sub_zero]
        have hk0 : k ≠ 0 := fun h => hk (Or.inl h)
        have hgap_ge : (1 / 4 : ℝ) ≤ gap (k - 1) := not_lt.mp fun h => hk (Or.inr h)
        have hdiff_eq : realProb k - idealProb k = gap (k - 1) := by
          simp [realProb, idealProb, gap, hk0]
        nlinarith
    have hsum_ineq := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_sel, one_mul] at hsum_ineq
    have hbad_mul : (∑ k ∈ Finset.range (intervalLen m + 1),
        if k ∈ BadK then (sel k).toReal * (5 / 4 : ℝ) else 0) =
        (sel.toOuterMeasure BadK).toReal * (5 / 4 : ℝ) := by
      rw [← hbad_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hbad_mul] at hsum_ineq
    linarith
  have hadv : (Game.advantage
      (distinguishingGame (generatorEnsemble g m) (prgDistinguisher g comp m))
      (distinguishingGame (BitString.uniformList (prgTarget m))
        (prgDistinguisher g comp m)) : ℝ) =
      |(distinguishingGame (generatorEnsemble g m) (prgDistinguisher g comp m) true).toReal -
        (distinguishingGame (BitString.uniformList (prgTarget m))
          (prgDistinguisher g comp m) true).toReal| := by
    rw [Game.advantage, coe_nndist, NNReal.dist_eq, Game.coe_succProbability,
      Game.coe_succProbability]
  rw [hadv]
  exact hdiff_ge.trans (le_abs_self _)

/-- Elementary growth bound: `3 * log₂ n + C ≤ n / 8` for all sufficiently large `n`. -/
private theorem eventually_log_plus_const_le_div_eight (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, 3 * Real.logb 2 (n : ℝ) + (C : ℝ) ≤ (n : ℝ) / 8 := by
  have hlog_le : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := by
    intro x hx
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
    have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := by
      rw [Real.log_sqrt hx.le]
    linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  let N : ℕ := (100 * (C + 10)) ^ 2 + 10
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogb : Real.logb 2 (n : ℝ) ≤ 4 * Real.sqrt n := by
    rw [Real.logb]
    have hlogn : Real.log (n : ℝ) ≤ 2 * Real.sqrt n := hlog_le n hn_pos
    calc Real.log n / Real.log 2
        ≤ (2 * Real.sqrt n) / (1 / 2) := by
          refine div_le_div₀ (by positivity) hlogn (by norm_num) hlog2_ge
      _ = 4 * Real.sqrt n := by ring
  have hsqrt_ge : (100 * (C + 10) : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) hn_pos.le]
    have : (100 * (C + 10)) ^ 2 ≤ n := by omega
    exact_mod_cast this
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
  nlinarith

/-- Elementary growth bound: `seedLen n ≤ n / 8` for all sufficiently large `n`. -/
private theorem eventually_seedLen_le_div_eight :
    ∀ᶠ n : ℕ in atTop, (seedLen n : ℝ) ≤ (n : ℝ) / 8 := by
  refine eventually_atTop.mpr ⟨64, fun n hn => ?_⟩
  have hcube := seedLen_cube_lt (show 2 ≤ n by omega)
  have hle : 8 * seedLen n ≤ n := by
    by_cases hs : seedLen n ≤ 3
    · omega
    · have h3 : 4 ≤ seedLen n := by omega
      have hsq : 8 ≤ (seedLen n) ^ 2 := by nlinarith
      have hmul : 8 * seedLen n ≤ (seedLen n) ^ 3 := by nlinarith
      omega
  have hleR : (8 * seedLen n : ℝ) ≤ n := by exact_mod_cast hle
  linarith

/-- Master theorem for `(1) ⇒ (2)`: if a uniform one-way function exists, then there exists a
single P-samplable ensemble `D` relative to which almost-optimal PPT compression fails with
probability `> 1 / 100` for every sublinear slack function `slack` with `∀ᶠ n, slack n ≤ n / 4`. -/
theorem existsOWF_imp_compressionHard_sublinear (hOWF : ExistsOWF) :
    ∃ D : ℕ → PMF (List Bool), IsPSamplable D ∧
      ∀ (slack : ℕ → ℝ), (∀ᶠ n in atTop, slack n ≤ (n : ℝ) / 4) →
        ∀ comp : List Bool → ProbComp (List Bool), IsPPTOn encBits encBits comp →
          ∀ᶠ n in atTop, (1 : ℝ) / 100 < compressionFailureProb D comp slack n := by
  obtain ⟨f, hf⟩ := hOWF
  obtain ⟨g₁, hg₁⟩ := hf.exists_pseudorandomGenerator
  let g : List Bool → List Bool := PRGStretch.stretch g₁ (fun m => prgTarget m - m)
  have hg : PseudorandomGenerator g prgTarget :=
    hg₁.amplify prgTarget isPolyTime_prgTarget lt_prgTarget
  refine ⟨mixEnsemble g, isPSamplable_mixEnsemble hg, fun slack hslack comp hcomp => ?_⟩
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, compressionFailureProb (mixEnsemble g) comp slack n ≤ 1 / 100 := by
    intro hev
    exact hnot (hev.mono fun _ h => not_le.mp h)
  obtain ⟨C, hK⟩ := K_prg_upper hg
  have hdist_ppt : IsPPT encBool (prgDistinguisher g comp) :=
    isPPT_prgDistinguisher hg.polyTime hcomp
  have hneg := hg.indistinguishable (prgDistinguisher g comp) hdist_ppt
  have hneg_ev : ∀ᶠ m in atTop,
      (Game.advantage
        (distinguishingGame (generatorEnsemble g m) (prgDistinguisher g comp m))
        (distinguishingGame (BitString.uniformList (prgTarget m))
          (prgDistinguisher g comp m)) : ℝ) ≤ 1 / 10 := by
    have h := hneg.eventually_le_inv_polynomial (p := fun _ => 10)
      (PolynomiallyBounded.const 10) (fun _ => by norm_num)
    simpa using h
  have hev_n : ∀ᶠ n in atTop,
      28 ≤ n ∧
      60 ≤ seedLen n ∧
      slack n ≤ (n : ℝ) / 4 ∧
      (seedLen n : ℝ) ≤ (n : ℝ) / 8 ∧
      3 * Real.logb 2 (n : ℝ) + (C : ℝ) ≤ (n : ℝ) / 8 ∧
      (Game.advantage
        (distinguishingGame (generatorEnsemble g (seedLen n))
          (prgDistinguisher g comp (seedLen n)))
        (distinguishingGame (BitString.uniformList (prgTarget (seedLen n)))
          (prgDistinguisher g comp (seedLen n))) : ℝ) ≤ 1 / 10 := by
    refine (eventually_ge_atTop 28).and ?_
    refine (seedLen_tendsto.eventually (eventually_ge_atTop 60)).and ?_
    refine hslack.and ?_
    refine eventually_seedLen_le_div_eight.and ?_
    refine (eventually_log_plus_const_le_div_eight C).and ?_
    exact seedLen_tendsto.eventually hneg_ev
  obtain ⟨n, hfail_n, hn28, hm60, hsl_n, hseed_n, hlog_n, hadv_le⟩ :=
    (hfreq.and_eventually hev_n).exists
  have hsmall : (seedLen n : ℝ) + 3 * Real.logb 2 n + C + slack n ≤ (n : ℝ) / 2 := by linarith
  have hreal_ge := testLen_prg_ge (hK n) hfail_n hsmall
  have hideal_le := testLen_uniform_le hn28 hfail_n
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := mem_interval_of_seedLen (show 2 ≤ n by omega)
  have hgap₀ : (95 / 100 : ℝ) ≤
      (ProbComp.eval (realTrial g comp (seedLen n) (intervalStart (seedLen n) + i₀)) true).toReal -
        (ProbComp.eval (idealTrial comp (intervalStart (seedLen n) + i₀)) true).toReal := by
    rw [hi₀_eq, realTrial_true_eq, idealTrial_true_eq]
    change (95 / 100 : ℝ) ≤
      (distinguishingGame (prgEnsemble g n) (testLen comp n) true).toReal -
        (distinguishingGame (BitString.uniformList n) (testLen comp n) true).toReal
    linarith
  have hadv_ge := prgDistinguisher_advantage_ge (g := g) comp hm60 hi₀ hgap₀
  linarith

/-- Elementary bound: for every `c : ℝ`, `c * (log₂ n)^2 ≤ n / 4` for all sufficiently large `n`. -/
private theorem eventually_mul_logb_sq_le_div_four (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (Real.logb 2 (n : ℝ)) ^ 2 ≤ (n : ℝ) / 4 := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  let A : ℕ := Nat.ceil |c| + 1
  let N : ℕ := (1024 * A) ^ 2 + 16
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_quarter : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hq : 0 < (n : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
    have h1 := Real.log_le_sub_one_of_pos hq
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hlogb_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n by omega))
  have hlogb_le : Real.logb 2 (n : ℝ) ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.logb]
    calc Real.log n / Real.log 2
        ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) / (1 / 2) :=
          div_le_div₀ (by positivity) hlog_quarter (by norm_num) hlog2_ge
      _ = 8 * (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
  have hsq_le : (Real.logb 2 (n : ℝ)) ^ 2 ≤ 64 * Real.sqrt n := by
    have h1 := pow_le_pow_left₀ hlogb_nonneg hlogb_le 2
    have hrpow_sq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]
      norm_num
    calc (Real.logb 2 (n : ℝ)) ^ 2
        ≤ (8 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := h1
      _ = 64 * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
      _ = 64 * Real.sqrt n := by rw [hrpow_sq]
  have hcA : c ≤ (A : ℝ) := by
    have h1 : c ≤ |c| := le_abs_self c
    have h2 : |c| ≤ Nat.ceil |c| := Nat.le_ceil |c|
    dsimp only [A]
    push_cast
    linarith
  have hsqrt_ge : (1024 * (A : ℝ)) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) hn_pos.le]
    have : (1024 * A) ^ 2 ≤ n := by omega
    exact_mod_cast this
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
  calc c * (Real.logb 2 (n : ℝ)) ^ 2
      ≤ (A : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcA (sq_nonneg _)
    _ ≤ (A : ℝ) * (64 * Real.sqrt n) :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ ≤ (n : ℝ) / 4 := by nlinarith

/-- Elementary bound: for every `γ ∈ (0, 1)`, `n^γ ≤ n / 4` for all sufficiently large `n`. -/
private theorem eventually_rpow_le_div_four {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ γ ≤ (n : ℝ) / 4 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  let N : ℕ := Nat.ceil ((4 : ℝ) ^ (1 / (1 - γ))) + 1
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hge : (4 : ℝ) ^ (1 / (1 - γ)) ≤ n := by
    have h1 : (4 : ℝ) ^ (1 / (1 - γ)) ≤ Nat.ceil ((4 : ℝ) ^ (1 / (1 - γ))) := Nat.le_ceil _
    have h2 : (Nat.ceil ((4 : ℝ) ^ (1 / (1 - γ))) : ℝ) ≤ n := by
      exact_mod_cast (show Nat.ceil ((4 : ℝ) ^ (1 / (1 - γ))) ≤ n by omega)
    linarith
  have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ (1 - γ) := by
    have hpow := Real.rpow_le_rpow (by positivity) hge h1γ.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1γ.ne', Real.rpow_one] at hpow
    exact hpow
  have hmul : (n : ℝ) ^ γ * (n : ℝ) ^ (1 - γ) = n := by
    rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
  have hrpos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
  have h4mul : 4 * (n : ℝ) ^ γ ≤ (n : ℝ) ^ γ * (n : ℝ) ^ (1 - γ) := by
    rw [mul_comm ((n : ℝ) ^ γ)]
    exact mul_le_mul_of_nonneg_right h4_le hrpos.le
  rw [hmul] at h4mul
  linarith

/-- **Theorem 1 (`t:main`), Direction (1) ⇒ (2)** (`main.tex:213-274`): if a uniform one-way
function exists, then almost-optimal compression with slack `c · log₂² n` is hard on average. -/
theorem existsOWF_imp_compressionHardOnAverage (hOWF : ExistsOWF) : CompressionHardOnAverage := by
  obtain ⟨D, hD, hhard⟩ := existsOWF_imp_compressionHard_sublinear hOWF
  exact ⟨D, hD, fun c comp hcomp => hhard _ (eventually_mul_logb_sq_le_div_four c) comp hcomp⟩

/-- **Remark (`main.tex:165`), Direction (1) ⇒ (2)** for power slack `n^γ`: for every
`γ ∈ (0, 1)`, existence of a uniform one-way function implies average-case hardness of
almost-optimal compression with additive slack `n^γ`. -/
theorem existsOWF_imp_compressionHardOnAveragePower {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hOWF : ExistsOWF) : CompressionHardOnAveragePower γ := by
  obtain ⟨D, hD, hhard⟩ := existsOWF_imp_compressionHard_sublinear hOWF
  exact ⟨D, hD, fun comp hcomp => hhard _ (eventually_rpow_le_div_four hγ) comp hcomp⟩

end Papers.arxiv_2412_03392
