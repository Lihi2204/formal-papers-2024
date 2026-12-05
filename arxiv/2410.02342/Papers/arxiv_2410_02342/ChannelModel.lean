module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Kazemi, Tolga M. Duman, "Capacity
   Bounds for the Poisson-Repeat Channel", arXiv:2410.02342 (v1),
   https://arxiv.org/abs/2410.02342. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Distributions.Poisson.Sum
public import TauCeti.Probability.Distributions.Poisson.Tail

import Mathlib.Data.Fin.VecNotation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Poisson-Repeat Channel Model, Output-Length Distribution, and Auxiliary Channel Capacity

Formalizes Section II and the channel setup of Section III of Mohammad Kazemi and Tolga M. Duman,
*Capacity Bounds for the Poisson-Repeat Channel* (`arXiv:2410.02342v1`):

- **Poisson probability mass function and cumulative distribution function**: `poissonPMF` on `ℕ`
  associated to `ProbabilityTheory.poissonMeasure`, and the Poisson cumulative distribution
  function $F(R; \lambda) = \frac{\Gamma(R + 1, \lambda)}{R!}$ (`poissonCDF`) expressed directly
  via the canonical upper incomplete gamma function `Real.upperIncompleteGamma`, with its bridges
  to `TauCeti.regularizedGamma`, `poissonMeasure`, and the partial sum
  $\sum_{k=0}^R e^{-\lambda} \frac{\lambda^k}{k!}$.
- **Bit-repetition word synthesis and concrete repetition examples**: `prcRepeatWord`, producing
  the variable-length binary output word $x_1^{r_1} x_2^{r_2} \cdots x_L^{r_L} \in \{0, 1\}^*$ from
  an input block $x \in \{0, 1\}^L$ and a repetition pattern $r \in \mathbb{N}^L$, its input-free
  length identity $|x_1^{r_1} \cdots x_L^{r_L}| = \sum_{b=1}^L r_b$, the four Section II repetition
  examples on input `01` with patterns $(0, 1)$, $(2, 0)$, $(1, 1)$, $(2, 1)$, and the Section IV
  collision example on inputs `01` and `11` with patterns $(0, 2)$ and $(1, 1)$.
- **The $L$-bit Poisson-repeat auxiliary block channel $Ch_\lambda(L)$**: `prcBlockChannel` as a
  canonical `InformationTheory.DiscreteChannel (Fin L → Bool) (List Bool)`, proof that the output
  length of `prcBlockChannel r L x` follows $\mathrm{Po}(L \lambda)$ independently of the input
  block $x$, and proof that the probability of the length-bounded output event
  $\mathcal{B}_1 = \{y \in \{0, 1\}^* : |y| \le R_m\}$ equals $F(R_m; L \lambda)$ for every input
  word $x$ and every input distribution $P(X^L)$.
- **Countable-output discrete channel mutual information and capacities**: per-output mutual
  information contribution `outputInfoTerm`, unconditional summability and countable-output mutual
  information `countableChannelMutualInfo` ($I(X^L; Y^{L'})$), its equivalence with
  `InformationTheory.channelMutualInfo` on finite output alphabets and with the entropy difference
  $H(Y^{L'}) - H(Y^{L'} \mid X^L)$ in Eq. `\eqref{eq5}`, the auxiliary block channel capacity $C_V$
  (`prcAuxCapacity`), the $N$-letter PRC capacity rate (`prcBlockCapacityRate`), and the PRC
  capacity $C_\lambda$ (`prcCapacity`).

## Main declarations

- `Papers.arxiv_2410_02342.poissonPMF`, `Papers.arxiv_2410_02342.poissonCDF`,
  `Papers.arxiv_2410_02342.poissonCDF_eq_one_sub`,
  `Papers.arxiv_2410_02342.poissonCDF_eq_measureReal_Iic`,
  `Papers.arxiv_2410_02342.poissonCDF_eq_sum`, `Papers.arxiv_2410_02342.poissonCDF_pos`,
  `Papers.arxiv_2410_02342.poissonCDF_le_one`.
- `Papers.arxiv_2410_02342.prcRepeatWord`, `Papers.arxiv_2410_02342.length_prcRepeatWord`,
  `Papers.arxiv_2410_02342.prcRepeatWord_example_01_01`,
  `Papers.arxiv_2410_02342.prcRepeatWord_example_01_20`,
  `Papers.arxiv_2410_02342.prcRepeatWord_example_01_11`,
  `Papers.arxiv_2410_02342.prcRepeatWord_example_01_21`,
  `Papers.arxiv_2410_02342.prcRepeatWord_collision_example`.
- `Papers.arxiv_2410_02342.prcPatternPMF`, `Papers.arxiv_2410_02342.prcBlockChannel`,
  `Papers.arxiv_2410_02342.map_length_prcBlockChannel`,
  `Papers.arxiv_2410_02342.map_length_channelOutputPMF_prcBlockChannel`,
  `Papers.arxiv_2410_02342.prcBlockChannel_prob_length_le`,
  `Papers.arxiv_2410_02342.prcOutput_prob_length_le`.
- `Papers.arxiv_2410_02342.outputInfoTerm`, `Papers.arxiv_2410_02342.outputInfoTerm_nonneg`,
  `Papers.arxiv_2410_02342.summable_outputInfoTerm`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_eq_channelMutualInfo`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_eq_entropy_sub`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_nonneg`,
  `Papers.arxiv_2410_02342.countableChannelMutualInfo_le_logb_card`,
  `Papers.arxiv_2410_02342.prcBlockMutualInfo_le`,
  `Papers.arxiv_2410_02342.prcAuxCapacity`, `Papers.arxiv_2410_02342.prcBlockCapacityRate`,
  `Papers.arxiv_2410_02342.prcCapacity`.

## Source correspondence

In `Mohammad_ISIT_2023_v13.tex` (`arXiv:2410.02342v1`):
- Section II (lines 162–166): `prcRepeatWord`, `length_prcRepeatWord`,
  `prcRepeatWord_example_01_01`, `prcRepeatWord_example_01_20`,
  `prcRepeatWord_example_01_11`, `prcRepeatWord_example_01_21`, `prcPatternPMF`,
  `prcBlockChannel`.
- Section III.A, Eq. `\eqref{eq5}` (lines 176–196) & capacity setup (lines 230–247):
  `outputInfoTerm`, `countableChannelMutualInfo`,
  `countableChannelMutualInfo_eq_entropy_sub`, `prcBlockMutualInfo_le`, `prcAuxCapacity`.
- Section III.C (lines 308–322): `poissonCDF`, `poissonCDF_eq_measureReal_Iic`,
  `map_length_prcBlockChannel`, `prcBlockChannel_prob_length_le`, `prcOutput_prob_length_le`,
  `prcCapacity`.
- Section IV (lines 328–329): `prcRepeatWord_collision_example`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Nat Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2410_02342

/-- Binary words of length at most `N`. -/
abbrev BoundedBitWord (N : ℕ) : Type :=
  {y : List Bool // y.length ≤ N}

/-- Equivalence between length-indexed bit vectors of length at most `N` and `BoundedBitWord N`. -/
def BoundedBitWord.sigmaVectorEquiv (N : ℕ) :
    (Σ k : Fin (N + 1), List.Vector Bool k.val) ≃ BoundedBitWord N where
  toFun p := ⟨p.2.toList, by rw [p.2.toList_length]; exact Nat.lt_succ_iff.mp p.1.isLt⟩
  invFun y := ⟨⟨y.1.length, Nat.lt_succ_of_le y.2⟩, ⟨y.1, rfl⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, hl⟩⟩ ↦ by
    dsimp only at hl ⊢
    subst hl
    rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

instance instFintypeBoundedBitWord (N : ℕ) : Fintype (BoundedBitWord N) :=
  Fintype.ofEquiv _ (BoundedBitWord.sigmaVectorEquiv N)

/-! ### Poisson PMF, upper incomplete gamma function, and Poisson CDF -/

/-- The Poisson probability mass function on `ℕ` with rate parameter `r : ℝ≥0`, defined as the
canonical `PMF ℕ` associated to `ProbabilityTheory.poissonMeasure r`. -/
def poissonPMF (r : ℝ≥0) : PMF ℕ :=
  (poissonMeasure r).toPMF

/-- Definitional unfolding of `poissonPMF`. -/
lemma poissonPMF_def (r : ℝ≥0) : poissonPMF r = (poissonMeasure r).toPMF := rfl

/-- The measure associated to `poissonPMF r` is `poissonMeasure r`. -/
@[simp, grind =]
theorem toMeasure_poissonPMF (r : ℝ≥0) : (poissonPMF r).toMeasure = poissonMeasure r :=
  (poissonMeasure r).toPMF_toMeasure

/-- Pointwise evaluation of `poissonPMF r` at `n : ℕ`. -/
@[simp, grind =]
theorem poissonPMF_apply (r : ℝ≥0) (n : ℕ) :
    poissonPMF r n = ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) := by
  rw [poissonPMF_def, Measure.toPMF_apply, poissonMeasure_singleton]

/-- Real-valued pointwise evaluation of `poissonPMF r` at `n : ℕ`. -/
@[grind =]
theorem toReal_poissonPMF_apply (r : ℝ≥0) (n : ℕ) :
    (poissonPMF r n).toReal = Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) := by
  rw [poissonPMF_apply, ENNReal.toReal_ofReal (by positivity)]

/-- The cumulative distribution function $F(R; \lambda) = \frac{\Gamma(R + 1, \lambda)}{R!}$ of the
Poisson distribution with parameter `r : ℝ≥0` as written in Section III.C (`\eqref{eq9}`), using
the canonical upper incomplete gamma function `Real.upperIncompleteGamma`. -/
def poissonCDF (R : ℕ) (r : ℝ≥0) : ℝ :=
  Real.upperIncompleteGamma ((R : ℝ) + 1) (r : ℝ) / (R ! : ℝ)

/-- Definitional unfolding of `poissonCDF`. -/
lemma poissonCDF_def (R : ℕ) (r : ℝ≥0) :
    poissonCDF R r = Real.upperIncompleteGamma ((R : ℝ) + 1) (r : ℝ) / (R ! : ℝ) := rfl

/-- `poissonCDF R r` coincides with `1 - TauCeti.regularizedGamma (R + 1) r`. -/
theorem poissonCDF_eq_one_sub (R : ℕ) (r : ℝ≥0) :
    poissonCDF R r = 1 - TauCeti.regularizedGamma ((R : ℝ) + 1) (r : ℝ) := by
  have hpos : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  have hfac : (R ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R)
  have hGamma : Real.Gamma ((R : ℝ) + 1) = (R ! : ℝ) := Real.Gamma_nat_eq_factorial R
  rw [poissonCDF_def, Real.upperIncompleteGamma_eq_gamma_sub hpos, TauCeti.regularizedGamma_eq_div,
    hGamma, sub_div, div_self hfac]

/-- `poissonCDF R r` equals the cumulative probability `(poissonMeasure r).real (Set.Iic R)`. -/
@[simp, grind =]
theorem poissonCDF_eq_measureReal_Iic (R : ℕ) (r : ℝ≥0) :
    poissonCDF R r = (poissonMeasure r).real (Set.Iic R) := by
  rw [poissonCDF_eq_one_sub, TauCeti.Probability.poissonMeasure_real_Iic]

/-- `poissonCDF R r` equals the finite partial sum $\sum_{k=0}^R e^{-r} r^k / k!$. -/
theorem poissonCDF_eq_sum (R : ℕ) (r : ℝ≥0) :
    poissonCDF R r =
      ∑ k ∈ Finset.range (R + 1), Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ) := by
  rw [poissonCDF_eq_one_sub, ← TauCeti.Probability.sum_range_poissonMeasure_real_singleton]
  exact Finset.sum_congr rfl fun k _ ↦ poissonMeasure_real_singleton r k

/-- `poissonCDF R r` is strictly positive for all `R : ℕ` and `r : ℝ≥0` (bounded below by
$e^{-r} > 0$). -/
theorem poissonCDF_pos (R : ℕ) (r : ℝ≥0) : 0 < poissonCDF R r := by
  rw [poissonCDF_eq_sum]
  have h0 : 0 ∈ Finset.range (R + 1) := Finset.mem_range.mpr (Nat.succ_pos R)
  have hterm0 : 0 < Real.exp (-(r : ℝ)) * (r : ℝ) ^ (0 : ℕ) / ((0 : ℕ)! : ℝ) := by
    simp [Real.exp_pos]
  exact lt_of_lt_of_le hterm0
    (Finset.single_le_sum
      (f := fun k : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k ! : ℝ))
      (fun k _ ↦ by positivity) h0)

/-- `poissonCDF R r` is at most `1`. -/
theorem poissonCDF_le_one (R : ℕ) (r : ℝ≥0) : poissonCDF R r ≤ 1 := by
  rw [poissonCDF_eq_one_sub]
  linarith [TauCeti.regularizedGamma_nonneg ((R : ℝ) + 1) (r : ℝ)]

/-! ### Bit-repetition word synthesis and concrete Section II & IV examples -/

/-- Variable-length output bit sequence $x_1^{r_1} x_2^{r_2} \cdots x_L^{r_L} \in \{0, 1\}^*$
produced by repeating the $i$-th input bit `x i` consecutively `r i` times for each `i : Fin L`. -/
def prcRepeatWord (L : ℕ) (x : Fin L → Bool) (r : Fin L → ℕ) : List Bool :=
  (List.finRange L).flatMap fun i ↦ List.replicate (r i) (x i)

/-- Definitional unfolding of `prcRepeatWord`. -/
lemma prcRepeatWord_def (L : ℕ) (x : Fin L → Bool) (r : Fin L → ℕ) :
    prcRepeatWord L x r = (List.finRange L).flatMap fun i ↦ List.replicate (r i) (x i) := rfl

/-- On block length `0`, `prcRepeatWord` returns the empty list `[]`. -/
@[simp, grind =]
theorem prcRepeatWord_zero (x : Fin 0 → Bool) (r : Fin 0 → ℕ) :
    prcRepeatWord 0 x r = [] := rfl

/-- The output length of `prcRepeatWord L x r` equals the sum of bit repetitions $\sum_{i=1}^L r_i$,
independently of the input bit vector `x`. -/
@[simp, grind =]
theorem length_prcRepeatWord (L : ℕ) (x : Fin L → Bool) (r : Fin L → ℕ) :
    (prcRepeatWord L x r).length = ∑ i : Fin L, r i := by
  rw [prcRepeatWord_def, List.length_flatMap,
    show (fun i : Fin L ↦ (List.replicate (r i) (x i)).length) = r by
      funext i; exact List.length_replicate,
    ← Fin.sum_univ_def]

/-- Section II example (line 163): on input `01` (`![false, true]`), repetition pattern $(0, 1)$
produces output `'1'` (`[true]`). -/
@[simp]
theorem prcRepeatWord_example_01_01 :
    prcRepeatWord 2 ![false, true] ![0, 1] = [true] := by decide

/-- Section II example (line 163): on input `01` (`![false, true]`), repetition pattern $(2, 0)$
produces output `'00'` (`[false, false]`). -/
@[simp]
theorem prcRepeatWord_example_01_20 :
    prcRepeatWord 2 ![false, true] ![2, 0] = [false, false] := by decide

/-- Section II example (line 163): on input `01` (`![false, true]`), repetition pattern $(1, 1)$
produces output `'01'` (`[false, true]`). -/
@[simp]
theorem prcRepeatWord_example_01_11 :
    prcRepeatWord 2 ![false, true] ![1, 1] = [false, true] := by decide

/-- Section II example (line 163): on input `01` (`![false, true]`), repetition pattern $(2, 1)$
produces output `'001'` (`[false, false, true]`). -/
@[simp]
theorem prcRepeatWord_example_01_21 :
    prcRepeatWord 2 ![false, true] ![2, 1] = [false, false, true] := by decide

/-- Section IV example (lines 328–329): for $L = 2$ and per-bit repetition limit $\bar R_m = 1$,
input `01` with pattern $(0, 2)$ (violating $\bar R_m \le 1$) and input `11` with pattern $(1, 1)$
(satisfying $\bar R_m \le 1$) produce the exact same output `'11'` (`[true, true]`). -/
theorem prcRepeatWord_collision_example :
    prcRepeatWord 2 ![false, true] ![0, 2] = [true, true] ∧
      prcRepeatWord 2 ![true, true] ![1, 1] = [true, true] := by decide

/-! ### The $L$-bit Poisson-repeat block channel $Ch_\lambda(L)$ and its output-length law -/

/-- The joint distribution $\mathrm{Po}(\lambda)^{\otimes L}$ of $L$ independent Poisson repetition
counts `r : Fin L → ℕ` with parameter `lam : ℝ≥0`. -/
def prcPatternPMF (lam : ℝ≥0) (L : ℕ) : PMF (Fin L → ℕ) :=
  PMF.pi fun _ : Fin L ↦ poissonPMF lam

/-- Definitional unfolding of `prcPatternPMF`. -/
lemma prcPatternPMF_def (lam : ℝ≥0) (L : ℕ) :
    prcPatternPMF lam L = PMF.pi fun _ : Fin L ↦ poissonPMF lam := rfl

/-- Pointwise evaluation of `prcPatternPMF lam L` at a repetition vector `r : Fin L → ℕ`. -/
@[simp, grind =]
theorem prcPatternPMF_apply (lam : ℝ≥0) (L : ℕ) (r : Fin L → ℕ) :
    prcPatternPMF lam L r = ∏ i : Fin L, poissonPMF lam (r i) :=
  PMF.pi_apply _ r

/-- Real-valued pointwise evaluation of `prcPatternPMF lam L` at `r : Fin L → ℕ`. -/
theorem toReal_prcPatternPMF_apply (lam : ℝ≥0) (L : ℕ) (r : Fin L → ℕ) :
    (prcPatternPMF lam L r).toReal =
      ∏ i : Fin L, (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ (r i) / ((r i)! : ℝ)) := by
  rw [prcPatternPMF_apply, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ toReal_poissonPMF_apply lam (r i)

private lemma toMeasure_prcPatternPMF (lam : ℝ≥0) (L : ℕ) :
    (prcPatternPMF lam L).toMeasure = Measure.pi fun _ : Fin L ↦ poissonMeasure lam := by
  refine Measure.ext_of_singleton fun r ↦ ?_
  have h1 : ({r} : Set (Fin L → ℕ)) = Set.univ.pi fun i ↦ {r i} := by
    ext x; simp [funext_iff]
  rw [(prcPatternPMF lam L).toMeasure_apply_singleton r (measurableSet_singleton r),
    prcPatternPMF_apply, h1, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ poissonPMF_apply lam (r i) ▸
    (poissonMeasure_singleton lam (r i)).symm

/-- The total repetition count $\sum_{i=1}^L r_i$ under `prcPatternPMF lam L` has the Poisson
distribution `poissonPMF (L * lam)`. -/
@[simp, grind =]
theorem map_sum_prcPatternPMF (lam : ℝ≥0) (L : ℕ) :
    (prcPatternPMF lam L).map (fun r : Fin L → ℕ ↦ ∑ i : Fin L, r i) =
      poissonPMF ((L : ℝ≥0) * lam) := by
  apply PMF.toMeasure_inj.mp
  rw [← PMF.toMeasure_map (fun r : Fin L → ℕ ↦ ∑ i : Fin L, r i) (prcPatternPMF lam L)
      (by fun_prop),
    toMeasure_prcPatternPMF, TauCeti.Probability.map_sum_pi_poissonMeasure,
    toMeasure_poissonPMF]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The $L$-bit auxiliary Poisson-repeat channel $Ch_\lambda(L)$ as a canonical
`InformationTheory.DiscreteChannel (Fin L → Bool) (List Bool)`, mapping each input block
`x : Fin L → Bool` to the distribution of `prcRepeatWord L x r` under `r ~ prcPatternPMF lam L`. -/
def prcBlockChannel (lam : ℝ≥0) (L : ℕ) : DiscreteChannel (Fin L → Bool) (List Bool) :=
  fun x ↦ (prcPatternPMF lam L).map (prcRepeatWord L x)

/-- Definitional unfolding of `prcBlockChannel`. -/
lemma prcBlockChannel_def (lam : ℝ≥0) (L : ℕ) :
    prcBlockChannel lam L = fun x ↦ (prcPatternPMF lam L).map (prcRepeatWord L x) := rfl

/-- Evaluating `prcBlockChannel lam L` at input block `x` yields
`(prcPatternPMF lam L).map (prcRepeatWord L x)`. -/
@[grind =]
theorem prcBlockChannel_apply (lam : ℝ≥0) (L : ℕ) (x : Fin L → Bool) :
    prcBlockChannel lam L x = (prcPatternPMF lam L).map (prcRepeatWord L x) := rfl

/-- For every input block `x : Fin L → Bool`, the output length of `prcBlockChannel lam L x` follows
the Poisson distribution `poissonPMF (L * lam)` with parameter $L \lambda$. -/
@[simp, grind =]
theorem map_length_prcBlockChannel (lam : ℝ≥0) (L : ℕ) (x : Fin L → Bool) :
    (prcBlockChannel lam L x).map List.length = poissonPMF ((L : ℝ≥0) * lam) := by
  rw [prcBlockChannel_apply, PMF.map_comp,
    show List.length ∘ prcRepeatWord L x = fun r : Fin L → ℕ ↦ ∑ i : Fin L, r i by
      funext r; exact length_prcRepeatWord L x r,
    map_sum_prcPatternPMF]

/-- For any input distribution `p : PMF (Fin L → Bool)`, the marginal output length of
`channelOutputPMF p (prcBlockChannel lam L)` follows `poissonPMF (L * lam)`. -/
@[simp, grind =]
theorem map_length_channelOutputPMF_prcBlockChannel (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) :
    (channelOutputPMF p (prcBlockChannel lam L)).map List.length =
      poissonPMF ((L : ℝ≥0) * lam) := by
  rw [channelOutputPMF_def, PMF.map_bind]
  simp_rw [map_length_prcBlockChannel, PMF.bind_const]

/-- For any `q : PMF (List Bool)` and length threshold `R_m : ℕ`, the total probability mass of
outputs of length at most `R_m` (`y : BoundedBitWord R_m`) equals the cumulative length probability
`∑ k ∈ Finset.range (R_m + 1), (q.map List.length k).toReal`. -/
theorem sum_boundedBitWord_toReal_eq_sum_range_map_length (q : PMF (List Bool)) (R_m : ℕ) :
    (∑ y : BoundedBitWord R_m, (q y.1).toReal) =
      ∑ k ∈ Finset.range (R_m + 1), (q.map List.length k).toReal := by
  have h1 : (∑ y : BoundedBitWord R_m, q y.1) =
      ∑ k ∈ Finset.range (R_m + 1), q.map List.length k := by
    classical
    rw [← (BoundedBitWord.sigmaVectorEquiv R_m).sum_comp, Fintype.sum_sigma]
    have hstep : (∑ x : Fin (R_m + 1),
        ∑ y : List.Vector Bool x.val, q ((BoundedBitWord.sigmaVectorEquiv R_m) ⟨x, y⟩).1) =
        ∑ x : Fin (R_m + 1), ∑ v : List.Vector Bool x.val, q v.toList := rfl
    rw [hstep, Fin.sum_univ_eq_sum_range (fun k ↦ ∑ v : List.Vector Bool k, q v.toList)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let s : Set (List Bool) := {a : List Bool | a.length = k}
    let e : List.Vector Bool k ≃ s :=
      ⟨fun v ↦ ⟨v.toList, v.toList_length⟩, fun a ↦ ⟨a.1, a.2⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [← tsum_fintype (L := SummationFilter.unconditional _), ← e.symm.tsum_eq]
    change (∑' a : s, q a.1) = q.map List.length k
    rw [tsum_subtype (s := s) q, PMF.map_apply]
    exact tsum_congr fun a ↦ by
      by_cases h : a.length = k <;>
        [simp [s, Set.indicator, h]; simp [s, Set.indicator, h, Ne.symm h]]
  rw [← ENNReal.toReal_sum fun y _ ↦ q.apply_ne_top y.1, h1,
    ENNReal.toReal_sum fun k _ ↦ (q.map List.length).apply_ne_top k]

/-- For every input block `x : Fin L → Bool` and maximum output length `R_m : ℕ`, the conditional
probability $P(|Y^{L'}| \le R_m \mid X^L = x)$ under `prcBlockChannel lam L` equals
`poissonCDF R_m (L * lam)`. -/
theorem prcBlockChannel_prob_length_le (lam : ℝ≥0) (L R_m : ℕ) (x : Fin L → Bool) :
    (∑ y : BoundedBitWord R_m, (prcBlockChannel lam L x y.1).toReal) =
      poissonCDF R_m ((L : ℝ≥0) * lam) := by
  rw [sum_boundedBitWord_toReal_eq_sum_range_map_length, map_length_prcBlockChannel,
    poissonCDF_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ toReal_poissonPMF_apply _ k

/-- For any input distribution `p : PMF (Fin L → Bool)` and maximum output length `R_m : ℕ`, the
marginal probability $P(|Y^{L'}| \le R_m)$ under `channelOutputPMF p (prcBlockChannel lam L)`
equals `poissonCDF R_m (L * lam)`. -/
theorem prcOutput_prob_length_le (lam : ℝ≥0) (L R_m : ℕ) (p : PMF (Fin L → Bool)) :
    (∑ y : BoundedBitWord R_m,
        (channelOutputPMF p (prcBlockChannel lam L) y.1).toReal) =
      poissonCDF R_m ((L : ℝ≥0) * lam) := by
  rw [sum_boundedBitWord_toReal_eq_sum_range_map_length,
    map_length_channelOutputPMF_prcBlockChannel, poissonCDF_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ toReal_poissonPMF_apply _ k

/-! ### Countable-output discrete channel mutual information and PRC capacity definitions -/

section CountableChannelMutualInfo

variable {X Y : Type*} [Fintype X]

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Per-output contribution to base-$2$ mutual information (in bits) of a discrete channel
`W : DiscreteChannel X Y` under input distribution `p : PMF X` at output symbol `y : Y`:
$$I_y(p, W) = \frac{-q(y) \ln q(y) - \sum_{x \in X} p(x) (-W(y \mid x) \ln W(y \mid x))}{\ln 2},$$
where $q(y) = (p W)(y) = \sum_{x \in X} p(x) W(y \mid x)$. -/
def outputInfoTerm (p : PMF X) (W : DiscreteChannel X Y) (y : Y) : ℝ :=
  (Real.negMulLog (channelOutputPMF p W y).toReal -
    ∑ x : X, (p x).toReal * Real.negMulLog (W x y).toReal) / Real.log 2

/-- Definitional unfolding of `outputInfoTerm`. -/
lemma outputInfoTerm_def (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    outputInfoTerm p W y =
      (Real.negMulLog (channelOutputPMF p W y).toReal -
        ∑ x : X, (p x).toReal * Real.negMulLog (W x y).toReal) / Real.log 2 := rfl

/-- Log-ratio sum representation of `outputInfoTerm p W y`:
$I_y(p, W) = \sum_{x \in X} p(x) W(y \mid x) \log_2 \frac{W(y \mid x)}{(p W)(y)}$. -/
theorem outputInfoTerm_eq_sum_logb (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    outputInfoTerm p W y =
      ∑ x : X, (p x).toReal * (W x y).toReal *
        Real.logb 2 ((W x y).toReal / (channelOutputPMF p W y).toReal) := by
  have hterm : ∀ x : X,
      (p x).toReal * (W x y).toReal *
          Real.logb 2 ((W x y).toReal / (channelOutputPMF p W y).toReal) =
        ((p x).toReal * (W x y).toReal * (-Real.log (channelOutputPMF p W y).toReal) -
          (p x).toReal * Real.negMulLog (W x y).toReal) / Real.log 2 := fun x ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hp0 | hp_pos
    · simp [← hp0]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x y)) with hw0 | hw_pos
    · simp [← hw0]
    have hq_pos : 0 < (channelOutputPMF p W y).toReal := by
      rw [toReal_channelOutputPMF_apply]
      exact lt_of_lt_of_le (mul_pos hp_pos hw_pos)
        (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
    rw [Real.logb, Real.log_div hw_pos.ne' hq_pos.ne', Real.negMulLog_def]; ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← toReal_channelOutputPMF_apply, Real.negMulLog_def]
  rw [outputInfoTerm_def, Real.negMulLog_def]; ring_nf

/-- Every per-output mutual information contribution `outputInfoTerm p W y` is nonnegative. -/
theorem outputInfoTerm_nonneg (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    0 ≤ outputInfoTerm p W y := by
  rw [outputInfoTerm_eq_sum_logb]
  set qy := (channelOutputPMF p W y).toReal
  have hterm : ∀ x : X,
      (p x).toReal * ((W x y).toReal - qy) / Real.log 2 ≤
        (p x).toReal * (W x y).toReal * Real.logb 2 ((W x y).toReal / qy) := fun x ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hp0 | hp_pos
    · simp [← hp0]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x y)) with hw0 | hw_pos
    · rw [← hw0]; simp only [mul_zero, zero_mul, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hp_pos.le (neg_nonpos.mpr ENNReal.toReal_nonneg))
        log_two_pos.le
    have hqy_pos : 0 < qy := by
      dsimp [qy]; rw [toReal_channelOutputPMF_apply]
      exact lt_of_lt_of_le (mul_pos hp_pos hw_pos)
        (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x))
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqy_pos hw_pos)
    rw [Real.log_div hqy_pos.ne' hw_pos.ne'] at hlog
    have hmul : (W x y).toReal - qy ≤ (W x y).toReal * Real.log ((W x y).toReal / qy) := by
      rw [Real.log_div hw_pos.ne' hqy_pos.ne']
      have h1 := mul_le_mul_of_nonneg_left hlog hw_pos.le
      have h2 : (W x y).toReal * (qy / (W x y).toReal - 1) = qy - (W x y).toReal := by
        field_simp [hw_pos.ne']
      linarith
    rw [Real.logb, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by nlinarith [mul_le_mul_of_nonneg_left hmul hp_pos.le]) log_two_pos.le
  refine le_trans ?_ (Finset.sum_le_sum fun x _ ↦ hterm x)
  rw [← Finset.sum_div]
  have hzero : (∑ x : X, (p x).toReal * ((W x y).toReal - qy)) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_toReal_eq_one, one_mul]
    dsimp [qy]; rw [toReal_channelOutputPMF_apply, sub_self]
  rw [hzero, zero_div]

/-- Pointwise upper bound on `outputInfoTerm p W y` in terms of the input distribution `p`:
$I_y(p, W) \le \sum_{x \in X} W(y \mid x) \frac{-p(x) \ln p(x)}{\ln 2}$. -/
theorem outputInfoTerm_le_sum_input (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    outputInfoTerm p W y ≤
      ∑ x : X, (W x y).toReal * (Real.negMulLog (p x).toReal / Real.log 2) := by
  rw [outputInfoTerm_eq_sum_logb]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p x)) with hp0 | hp_pos
  · simp [← hp0]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W x y)) with hw0 | hw_pos
  · simp [← hw0]
  have hle_qy : (p x).toReal * (W x y).toReal ≤ (channelOutputPMF p W y).toReal := by
    rw [toReal_channelOutputPMF_apply]
    exact Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' y).toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ x)
  have hqy_pos : 0 < (channelOutputPMF p W y).toReal :=
    lt_of_lt_of_le (mul_pos hp_pos hw_pos) hle_qy
  have hdiv : (W x y).toReal / (channelOutputPMF p W y).toReal ≤ ((p x).toReal)⁻¹ := by
    rw [div_le_iff₀ hqy_pos, ← div_eq_inv_mul, le_div_iff₀' hp_pos]
    exact hle_qy
  have hlog : Real.log ((W x y).toReal / (channelOutputPMF p W y).toReal) ≤
      -Real.log (p x).toReal := by
    rw [← Real.log_inv]
    exact Real.log_le_log (div_pos hw_pos hqy_pos) hdiv
  rw [Real.logb, Real.negMulLog_def, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by nlinarith [mul_le_mul_of_nonneg_left hlog (mul_pos hp_pos hw_pos).le]) log_two_pos.le

private lemma summable_toReal_pmf {α : Type*} (q : PMF α) :
    Summable fun a : α ↦ (q a).toReal :=
  ENNReal.summable_toReal (f := fun a : α ↦ q a) (by simp [q.tsum_coe])

private lemma hasSum_toReal_pmf {α : Type*} (q : PMF α) :
    HasSum (fun a : α ↦ (q a).toReal) 1 := by
  have h := (summable_toReal_pmf q).hasSum
  have htsum : (∑' a : α, (q a).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a ↦ q.apply_ne_top a), q.tsum_coe, ENNReal.toReal_one]
  rwa [htsum] at h

/-- `outputInfoTerm p W` is unconditionally summable over any output alphabet `Y` when the input
alphabet `X` is finite. -/
theorem summable_outputInfoTerm (p : PMF X) (W : DiscreteChannel X Y) :
    Summable (outputInfoTerm p W) := by
  have hdom : Summable fun y : Y ↦
      ∑ x : X, (W x y).toReal * (Real.negMulLog (p x).toReal / Real.log 2) :=
    summable_sum fun x _ ↦ (summable_toReal_pmf (W x)).mul_right _
  exact Summable.of_nonneg_of_le (outputInfoTerm_nonneg p W)
    (outputInfoTerm_le_sum_input p W) hdom

/-- Base-$2$ mutual information $I(X^L; Y^{L'})$ (in bits) of a discrete channel
`W : DiscreteChannel X Y` with finite input alphabet `X` and arbitrary (possibly countably infinite)
output alphabet `Y` under input distribution `p : PMF X`. -/
def countableChannelMutualInfo (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑' y : Y, outputInfoTerm p W y

/-- Definitional unfolding of `countableChannelMutualInfo`. -/
lemma countableChannelMutualInfo_def (p : PMF X) (W : DiscreteChannel X Y) :
    countableChannelMutualInfo p W = ∑' y : Y, outputInfoTerm p W y := rfl

/-- On a finite output alphabet `[Fintype Y]`, `countableChannelMutualInfo p W` coincides with
`InformationTheory.channelMutualInfo p W`. -/
@[simp, grind =]
theorem countableChannelMutualInfo_eq_channelMutualInfo [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    countableChannelMutualInfo p W = channelMutualInfo p W := by
  rw [countableChannelMutualInfo_def, tsum_fintype, channelMutualInfo_eq_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ outputInfoTerm_eq_sum_logb p W y

/-- **Section III.A Eq. `\eqref{eq5}`**: when the output Shannon entropy series
$\sum_i -p_i \log_2 p_i$ is summable, `countableChannelMutualInfo p W` decomposes into the
difference $H(Y^{L'}) - \sum_{j=1}^{2^L} P(X^L = x_j) H(Y^{L'} \mid X^L = x_j)$. -/
theorem countableChannelMutualInfo_eq_entropy_sub (p : PMF X) (W : DiscreteChannel X Y)
    (hout : Summable fun y : Y ↦ Real.negMulLog (channelOutputPMF p W y).toReal)
    (hcond : ∀ x : X, Summable fun y : Y ↦ Real.negMulLog (W x y).toReal) :
    countableChannelMutualInfo p W =
      (∑' y : Y, Real.negMulLog (channelOutputPMF p W y).toReal / Real.log 2) -
        ∑ x : X, (p x).toReal * (∑' y : Y, Real.negMulLog (W x y).toReal / Real.log 2) := by
  rw [countableChannelMutualInfo_def]
  have h1 : Summable fun y : Y ↦ Real.negMulLog (channelOutputPMF p W y).toReal / Real.log 2 :=
    hout.div_const _
  have h2 : Summable fun y : Y ↦
      (∑ x : X, (p x).toReal * Real.negMulLog (W x y).toReal) / Real.log 2 :=
    (summable_sum fun x _ ↦ (hcond x).mul_left _).div_const _
  have hpoint : outputInfoTerm p W = fun y : Y ↦
      Real.negMulLog (channelOutputPMF p W y).toReal / Real.log 2 -
        (∑ x : X, (p x).toReal * Real.negMulLog (W x y).toReal) / Real.log 2 := by
    funext y; rw [outputInfoTerm_def, sub_div]
  rw [hpoint, h1.tsum_sub h2]; congr 1
  simp_rw [Finset.sum_div]
  rw [Summable.tsum_finsetSum fun x _ ↦ ((hcond x).mul_left _).div_const _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [mul_div_assoc]
  exact tsum_mul_left

/-- Base-$2$ countable-output channel mutual information is always nonnegative:
`0 ≤ countableChannelMutualInfo p W`. -/
theorem countableChannelMutualInfo_nonneg (p : PMF X) (W : DiscreteChannel X Y) :
    0 ≤ countableChannelMutualInfo p W :=
  tsum_nonneg (outputInfoTerm_nonneg p W)

/-- Base-$2$ countable-output channel mutual information never exceeds the base-$2$ input entropy
`pmfEntropyBase 2 p`. -/
theorem countableChannelMutualInfo_le_pmfEntropyBase_two (p : PMF X) (W : DiscreteChannel X Y) :
    countableChannelMutualInfo p W ≤ pmfEntropyBase 2 p := by
  have hdom : Summable fun y : Y ↦
      ∑ x : X, (W x y).toReal * (Real.negMulLog (p x).toReal / Real.log 2) :=
    summable_sum fun x _ ↦ (summable_toReal_pmf (W x)).mul_right _
  calc countableChannelMutualInfo p W
      ≤ ∑' y : Y, ∑ x : X, (W x y).toReal * (Real.negMulLog (p x).toReal / Real.log 2) :=
        (summable_outputInfoTerm p W).tsum_le_tsum (outputInfoTerm_le_sum_input p W) hdom
    _ = ∑ x : X, (∑' y : Y, (W x y).toReal) * (Real.negMulLog (p x).toReal / Real.log 2) := by
        rw [Summable.tsum_finsetSum fun x _ ↦ (summable_toReal_pmf (W x)).mul_right _]
        exact Finset.sum_congr rfl fun x _ ↦ tsum_mul_right
    _ = pmfEntropyBase 2 p := by
        simp_rw [(hasSum_toReal_pmf _).tsum_eq, one_mul, ← Finset.sum_div]
        rw [pmfEntropyBase_def, Nat.cast_ofNat]

/-- Input-alphabet cardinality bound on countable-output mutual information:
`countableChannelMutualInfo p W ≤ Real.logb 2 (Fintype.card X)`. -/
theorem countableChannelMutualInfo_le_logb_card (p : PMF X) (W : DiscreteChannel X Y) :
    countableChannelMutualInfo p W ≤ Real.logb 2 (Fintype.card X) := by
  refine (countableChannelMutualInfo_le_pmfEntropyBase_two p W).trans ?_
  rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p) log_two_pos.le

end CountableChannelMutualInfo

/-- For any $L$-bit input distribution `p : PMF (Fin L → Bool)` and any discrete channel
`W : DiscreteChannel (Fin L → Bool) Y`, the mutual information $R(W, p) = I(X^L; Y^{L'})$ is at
most $L$ bits (used in Section III.A line 230 and Section IV line 361). -/
theorem prcBlockMutualInfo_le {Y : Type*} (L : ℕ) (p : PMF (Fin L → Bool))
    (W : DiscreteChannel (Fin L → Bool) Y) :
    countableChannelMutualInfo p W ≤ (L : ℝ) := by
  refine (countableChannelMutualInfo_le_logb_card p W).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

/-- When `Y` is a finite output alphabet (`[Fintype Y]`), `channelMutualInfo p W ≤ L` for any
$L$-bit input distribution `p : PMF (Fin L → Bool)`. -/
theorem channelMutualInfo_fin_bool_le {Y : Type*} [Fintype Y] (L : ℕ) (p : PMF (Fin L → Bool))
    (W : DiscreteChannel (Fin L → Bool) Y) :
    channelMutualInfo p W ≤ (L : ℝ) := by
  rw [← countableChannelMutualInfo_eq_channelMutualInfo]
  exact prcBlockMutualInfo_le L p W

/-- Unnormalized $L$-bit block capacity $L \cdot C_V = \sup_{P(X^L)} I(X^L; Y^{L'})$ of the
auxiliary channel $Ch_\lambda(L)$. -/
def prcAuxBlockCapacity (lam : ℝ≥0) (L : ℕ) : ℝ :=
  sSup (Set.range fun p : PMF (Fin L → Bool) ↦
    countableChannelMutualInfo p (prcBlockChannel lam L))

/-- Definitional unfolding of `prcAuxBlockCapacity`. -/
lemma prcAuxBlockCapacity_def (lam : ℝ≥0) (L : ℕ) :
    prcAuxBlockCapacity lam L =
      sSup (Set.range fun p : PMF (Fin L → Bool) ↦
        countableChannelMutualInfo p (prcBlockChannel lam L)) := rfl

/-- `Set.range (fun p ↦ countableChannelMutualInfo p W)` on `Fin L → Bool` is bounded above by `L`.
-/
theorem bddAbove_range_countableChannelMutualInfo {Y : Type*} (L : ℕ)
    (W : DiscreteChannel (Fin L → Bool) Y) :
    BddAbove (Set.range fun p : PMF (Fin L → Bool) ↦ countableChannelMutualInfo p W) :=
  ⟨(L : ℝ), by rintro _ ⟨p, rfl⟩; exact prcBlockMutualInfo_le L p W⟩

/-- Every input distribution `p` achieves at most `prcAuxBlockCapacity lam L`. -/
theorem countableChannelMutualInfo_le_prcAuxBlockCapacity (lam : ℝ≥0) (L : ℕ)
    (p : PMF (Fin L → Bool)) :
    countableChannelMutualInfo p (prcBlockChannel lam L) ≤ prcAuxBlockCapacity lam L :=
  le_csSup (bddAbove_range_countableChannelMutualInfo L (prcBlockChannel lam L)) ⟨p, rfl⟩

/-- Per-bit capacity $C_V = \frac{1}{L} \sup_{P(X^L)} I(X^L; Y^{L'})$ of the $L$-bit auxiliary
channel $Ch_\lambda(L)$ with block-length side information at the receiver (Section III.A). -/
def prcAuxCapacity (lam : ℝ≥0) (L : ℕ) : ℝ :=
  prcAuxBlockCapacity lam L / (L : ℝ)

/-- Definitional unfolding of `prcAuxCapacity`. -/
lemma prcAuxCapacity_def (lam : ℝ≥0) (L : ℕ) :
    prcAuxCapacity lam L = prcAuxBlockCapacity lam L / (L : ℝ) := rfl

/-- For every input distribution `p : PMF (Fin L → Bool)` and `0 < L`,
`countableChannelMutualInfo p (prcBlockChannel lam L) / L ≤ prcAuxCapacity lam L`. -/
theorem div_le_prcAuxCapacity (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) (p : PMF (Fin L → Bool)) :
    countableChannelMutualInfo p (prcBlockChannel lam L) / (L : ℝ) ≤ prcAuxCapacity lam L :=
  div_le_div_of_nonneg_right (countableChannelMutualInfo_le_prcAuxBlockCapacity lam L p)
    (Nat.cast_pos.mpr hL).le

/-- $N$-letter normalized mutual-information capacity rate
$C_{\lambda, N} = \frac{1}{N} \sup_{P(X^N)} I(X^N; Y^{N'})$ of the $N$-bit Poisson-repeat channel.
-/
def prcBlockCapacityRate (lam : ℝ≥0) (N : ℕ) : ℝ :=
  prcAuxCapacity lam N

/-- Definitional unfolding of `prcBlockCapacityRate`. -/
lemma prcBlockCapacityRate_def (lam : ℝ≥0) (N : ℕ) :
    prcBlockCapacityRate lam N = prcAuxCapacity lam N := rfl

/-- The capacity $C_\lambda = \inf_{L \ge 1} C_V(L)$ of the Poisson-repeat channel with parameter
$\lambda$, equal by Fekete's subadditivity lemma for the block lengths $N = Q L$ to the asymptotic
information capacity rate $\lim_{N \to \infty} \frac{1}{N} \sup_{P(X^N)} I(X^N; Y^{N'})$. -/
def prcCapacity (lam : ℝ≥0) : ℝ :=
  ⨅ L : ℕ+, prcAuxCapacity lam L.val

/-- Definitional unfolding of `prcCapacity`. -/
lemma prcCapacity_def (lam : ℝ≥0) :
    prcCapacity lam = ⨅ L : ℕ+, prcAuxCapacity lam L.val := rfl

/-- `prcAuxBlockCapacity lam L` is nonnegative for every `L : ℕ`. -/
theorem prcAuxBlockCapacity_nonneg (lam : ℝ≥0) (L : ℕ) : 0 ≤ prcAuxBlockCapacity lam L :=
  (countableChannelMutualInfo_nonneg (PMF.uniformFintype (Fin L → Bool))
    (prcBlockChannel lam L)).trans
    (countableChannelMutualInfo_le_prcAuxBlockCapacity lam L
      (PMF.uniformFintype (Fin L → Bool)))

/-- `prcAuxCapacity lam L` is nonnegative for every `L : ℕ`. -/
theorem prcAuxCapacity_nonneg (lam : ℝ≥0) (L : ℕ) : 0 ≤ prcAuxCapacity lam L :=
  div_nonneg (prcAuxBlockCapacity_nonneg lam L) (Nat.cast_nonneg L)

/-- `prcCapacity lam` is nonnegative. -/
theorem prcCapacity_nonneg (lam : ℝ≥0) : 0 ≤ prcCapacity lam :=
  Real.iInf_nonneg fun L : ℕ+ ↦ prcAuxCapacity_nonneg lam L.val

/-- **Genie-aided upper bound inequality (`C_\lambda \le C_V`)**: for every positive block length
`0 < L`, the PRC capacity `prcCapacity lam` is bounded above by the auxiliary channel capacity
`prcAuxCapacity lam L` (Section III.C, line 310). -/
theorem prcCapacity_le_prcAuxCapacity (lam : ℝ≥0) {L : ℕ} (hL : 0 < L) :
    prcCapacity lam ≤ prcAuxCapacity lam L := by
  let Lpos : ℕ+ := ⟨L, hL⟩
  have hbdd : BddBelow (Set.range fun K : ℕ+ ↦ prcAuxCapacity lam K.val) :=
    ⟨0, by rintro _ ⟨K, rfl⟩; exact prcAuxCapacity_nonneg lam K.val⟩
  exact ciInf_le hbdd Lpos

end Papers.arxiv_2410_02342
