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

public import CslibFrontier.Computability.Kolmogorov.Conditional
public import CslibFrontier.Computability.Kolmogorov.ConditionalPartrec
public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.OneWay.Weak
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.StatisticalDistance.ClosedForm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal

/-!
# Core Definitions for arXiv:2409.12744

Core mathematical objects for Hirahara, Lu, and Nanashima, *Optimal Coding for Randomized
Kolmogorov Complexity and Its Applications* (`arXiv:2409.12744`), built on the canonical
`Cslib` / `CslibFrontier` multi-tape Turing machine, Kolmogorov complexity, PPT, and one-way
function carriers.

## Main definitions

* `Papers.arxiv_2409_12744.randProb`, `condRKAt`, `condRK`, `rkAt`, `rk`: randomized
  time-bounded Kolmogorov complexity $\mathsf{rK}^t_\lambda(x \mid y)$ and $\mathsf{rK}^t(x)$.
* `Papers.arxiv_2409_12744.condPKAt`, `pkAt`, `compDepth`: probabilistic time-bounded
  Kolmogorov complexity $\mathsf{pK}^t$ and computational depth $\mathsf{cd}^t(x) = \mathsf{pK}^t(x)
  - \mathsf{K}(x)$.
* `Papers.arxiv_2409_12744.PolySamplable`, `PolySamplablePair`: polynomial-time samplable
  distribution families over binary strings and pairs of binary strings.
* `Papers.arxiv_2409_12744.IOOneWay`, `WeakIOOneWay`: infinitely-often strong and weak one-way
  functions alongside `Cslib.Crypto.OneWay`.
* `Papers.arxiv_2409_12744.prefixProb`, `prefixCondProb`, `nextBitDist`, `NextBitsPredictable`,
  `IsLightNextBit`, `lightCount`, `lightCountRange`: next-bit conditional distributions,
  next-bits predictors, and light next-bit counts.
* `Papers.arxiv_2409_12744.IsRKWitness`, `MinRKTYes`, `MinRKTNo`, `DecidesMinRKT`:
  promise problem $\lambda\text{-}\mathsf{MINrKT}$ and its search variant.
* `Papers.arxiv_2409_12744.RandomizedCompresses`, `UniformCondPseudoentropy`,
  `UniformNextBitPseudoentropy`, `condProbOfPredictor`, `predictorDist`: randomized compression
  and uniform next-bit pseudoentropy.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.Crypto Cslib.BitString Filter Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Exact rational representation for PPT real-valued predictors -/

/-- A nonnegative rational number represented as `num / (den + 1)` via a pair of binary-encoded
natural numbers, avoiding division-by-zero junk values. -/
@[expose] noncomputable def ratOfPair (p : ℕ × ℕ) : ℝ :=
  (p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ)

/-- A strictly positive rational number represented as `(num + 1) / (den + 1)`. -/
@[expose] noncomputable def posRatOfPair (p : ℕ × ℕ) : ℝ :=
  ((p.1 + 1 : ℕ) : ℝ) / ((p.2 + 1 : ℕ) : ℝ)

theorem ratOfPair_nonneg (p : ℕ × ℕ) : 0 ≤ ratOfPair p := by
  unfold ratOfPair
  positivity

theorem posRatOfPair_pos (p : ℕ × ℕ) : 0 < posRatOfPair p := by
  unfold posRatOfPair
  positivity

/-! ### Randomized and probabilistic time-bounded Kolmogorov complexity -/

/-- Clocked evaluation of a binary program `p` given auxiliary input `y` and coin tape `r` for `t`
steps: parses `p` into machine description `unframe p` and argument `dropFrame p`, and runs the
described multi-tape machine on `encPair (encPair encBits encBits) encBits ((dropFrame p, y), r)`
for `t` steps. -/
@[expose] def condRandRunFor (p y r : List Bool) (t : ℕ) : Option (List Bool) :=
  universalTMRunFor
    (frame (unframe p) ++ encPair (encPair encBits encBits) encBits ((dropFrame p, y), r)) t

/-- The description method associated with `condRandRunFor` for fixed condition `y` and coin tape
`r`. -/
@[expose] def condRandTM (y r : List Bool) : DescriptionMethod (List Bool) where
  run p := universalTM.run
    (frame (unframe p) ++ encPair (encPair encBits encBits) encBits ((dropFrame p, y), r))

@[simp] theorem condRandTM_runFor (y r p : List Bool) (t : ℕ) :
    ((condRandTM y r).run p).runFor t = condRandRunFor p y r t :=
  rfl

theorem condRandRunFor_mono (p y r : List Bool) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {x : List Bool}
    (h : x ∈ condRandRunFor p y r t₁) : x ∈ condRandRunFor p y r t₂ :=
  universalTMRunFor_mono _ ht h

/-- Acceptance probability that randomized program `p` outputs `x` given auxiliary input `y` within
`t` steps over a uniformly random `t`-bit coin string `r`. -/
@[expose] noncomputable def randProb (p y : List Bool) (t : ℕ) (x : List Bool) : ℝ :=
  (((BitString.uniformList t).map fun r =>
    decide (condRandRunFor p y r t = some x)) true).toReal

theorem randProb_nonneg (p y : List Bool) (t : ℕ) (x : List Bool) :
    0 ≤ randProb p y t x :=
  ENNReal.toReal_nonneg

theorem randProb_le_one (p y : List Bool) (t : ℕ) (x : List Bool) :
    randProb p y t x ≤ 1 :=
  PMF.toReal_apply_le_one _ _

/-- Conditional randomized time-bounded Kolmogorov complexity $\mathsf{rK}^t_\lambda(x \mid y)$
in `ℕ∞`: the minimum length of a randomized program `p` that outputs `x` given `y` within `t`
steps with probability at least `λ`. -/
@[expose] noncomputable def condRKAt (lam : ℝ) (t : ℕ) (x y : List Bool) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : lam ≤ randProb p y t x), (p.length : ℕ∞)

/-- Default ($\lambda = 2/3$) conditional randomized time-bounded Kolmogorov complexity
$\mathsf{rK}^t(x \mid y)$. -/
@[expose] noncomputable def condRK (t : ℕ) (x y : List Bool) : ℕ∞ :=
  condRKAt (2 / 3) t x y

/-- Unconditional randomized time-bounded Kolmogorov complexity $\mathsf{rK}^t_\lambda(x)$. -/
@[expose] noncomputable def rkAt (lam : ℝ) (t : ℕ) (x : List Bool) : ℕ∞ :=
  condRKAt lam t x []

/-- Default ($\lambda = 2/3$) unconditional randomized time-bounded Kolmogorov complexity
$\mathsf{rK}^t(x)$. -/
@[expose] noncomputable def rk (t : ℕ) (x : List Bool) : ℕ∞ :=
  rkAt (2 / 3) t x

theorem condRKAt_le_length {lam : ℝ} {t : ℕ} {p x y : List Bool}
    (h : lam ≤ randProb p y t x) : condRKAt lam t x y ≤ p.length :=
  iInf₂_le p h

theorem condRKAt_le_natCast_iff {lam : ℝ} {t k : ℕ} {x y : List Bool} :
    condRKAt lam t x y ≤ k ↔ ∃ p : List Bool, p.length ≤ k ∧ lam ≤ randProb p y t x := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hge : (k + 1 : ℕ∞) ≤ condRKAt lam t x y := by
      refine le_iInf₂ fun p hp => ?_
      have hgt : k < p.length := Nat.lt_of_not_ge fun hle => not_le.mpr (hnot p hle) hp
      exact_mod_cast hgt
    have hle : (k + 1 : ℕ∞) ≤ k := hge.trans h
    exact_mod_cast (by omega : ¬ (k + 1 ≤ k)) (by exact_mod_cast hle)
  · rintro ⟨p, hlen, hp⟩
    exact (condRKAt_le_length hp).trans (Nat.cast_le.mpr hlen)

theorem condRKAt_mono_lam {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) (t : ℕ) (x y : List Bool) :
    condRKAt lam₁ t x y ≤ condRKAt lam₂ t x y :=
  le_iInf₂ fun _p hp => condRKAt_le_length (h.trans hp)

/-- Conditional probabilistic time-bounded Kolmogorov complexity $\mathsf{pK}^t_\lambda(x \mid y)$
in `ℕ∞`: the minimum `k` such that $\Pr_{r \sim \{0,1\}^t}[K^t(x \mid y, r) \le k] \ge \lambda$. -/
@[expose] noncomputable def condPKAt (lam : ℝ) (t : ℕ) (x y : List Bool) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : lam ≤ (((BitString.uniformList t).map fun r =>
    decide ((condRandTM y r).etimeBoundedComplexity t x ≤ k)) true).toReal), (k : ℕ∞)

/-- Plain Kolmogorov complexity $\mathsf{K}(x)$ in `ℕ∞` under the additively optimal universal
partial-recursive description method `DescriptionMethod.universal`. -/
@[expose] noncomputable def kPlain (x : List Bool) : ℕ∞ :=
  DescriptionMethod.universal.ecomplexity (Encodable.encode x)

/-- Conditional plain Kolmogorov complexity $\mathsf{K}(x \mid y)$ in `ℕ∞` under
`DescriptionMethod.condUniversal`. -/
@[expose] noncomputable def condKPlain (x y : List Bool) : ℕ∞ :=
  (DescriptionMethod.condUniversal (Encodable.encode y)).ecomplexity (Encodable.encode x)

/-- Default ($\lambda = 2/3$) unconditional probabilistic time-bounded Kolmogorov complexity
$\mathsf{pK}^t(x)$. -/
@[expose] noncomputable def pkAt (t : ℕ) (x : List Bool) : ℕ∞ :=
  condPKAt (2 / 3) t x []

/-- Time-bounded computational depth $\mathsf{cd}^t(x) := \mathsf{pK}^t(x) - \mathsf{K}(x)$
(`main.tex:227`). -/
@[expose] noncomputable def compDepth (t : ℕ) (x : List Bool) : ℕ∞ :=
  pkAt t x - kPlain x

theorem condPKAt_le_iff {lam : ℝ} {t k : ℕ} {x y : List Bool} :
    condPKAt lam t x y ≤ k ↔
      lam ≤ (((BitString.uniformList t).map fun r =>
        decide ((condRandTM y r).etimeBoundedComplexity t x ≤ k)) true).toReal := by
  constructor
  · intro h
    by_contra hnot
    have hge : (k + 1 : ℕ∞) ≤ condPKAt lam t x y := by
      refine le_iInf₂ fun m hm => ?_
      have hlt : k < m := by
        by_contra hle
        push Not at hle
        apply hnot
        refine hm.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
        exact PMF.map_true_mono _ fun r _ hr => by
          simp only [decide_eq_true_eq] at hr ⊢
          exact hr.trans (Nat.cast_le.mpr hle)
      exact_mod_cast hlt
    have hle : (k + 1 : ℕ∞) ≤ k := hge.trans h
    exact (by omega : ¬ (k + 1 ≤ k)) (by exact_mod_cast hle)
  · intro h
    exact iInf₂_le k h

/-! ### Polynomial-time samplable and computable distribution families -/

/-- A polynomial-time samplable distribution family `D : ℕ → PMF (List Bool)` where each `D n` is
supported on `{0, 1}^{ℓ n}` for a polynomial-time computable length function `ℓ`. -/
structure PolySamplable (D : ℕ → PMF (List Bool)) (ℓ : ℕ → ℕ) : Prop where
  /-- The output length function `ℓ` is computable in unary polynomial time. -/
  polyTime_len : ComputableInPolyTime ℓ encUnary encUnary
  /-- Every string in the support of `D n` has length `ℓ n`. -/
  support_len : ∀ n x, x ∈ (D n).support → x.length = ℓ n
  /-- A uniform strict PPT sampler realizes `D n` exactly. -/
  exists_sampler : ∃ sample : ℕ → ProbComp (List Bool),
    IsPPTOn encUnary encBits sample ∧ ∀ n, ProbComp.eval (sample n) = D n

/-- A polynomial-time samplable pair distribution family `D : ℕ → PMF (List Bool × List Bool)`
supported over `{0, 1}^n × {0, 1}^n`. -/
structure PolySamplablePair (D : ℕ → PMF (List Bool × List Bool)) : Prop where
  /-- Every pair `(x, y)` in the support of `D n` satisfies `|x| = n` and `|y| = n`. -/
  support_len : ∀ n xy, xy ∈ (D n).support → xy.1.length = n ∧ xy.2.length = n
  /-- A uniform strict PPT sampler realizes `D n` exactly. -/
  exists_sampler : ∃ sample : ℕ → ProbComp (List Bool × List Bool),
    IsPPTOn encUnary (encPair encBits encBits) sample ∧ ∀ n, ProbComp.eval (sample n) = D n

/-- A computable pair distribution family `D : ℕ → PMF (List Bool × List Bool)` supported over
`{0, 1}^n × {0, 1}^n`, whose exact probability mass function is computable (given rational
approximation accuracy `1 / (m + 1)`). -/
structure ComputablePairDist (D : ℕ → PMF (List Bool × List Bool)) : Prop where
  /-- Every pair `(x, y)` in the support of `D n` satisfies `|x| = n` and `|y| = n`. -/
  support_len : ∀ n xy, xy ∈ (D n).support → xy.1.length = n ∧ xy.2.length = n
  /-- Rational approximations to `D n (x, y)` are computable. -/
  exists_approx : ∃ f : ℕ → List Bool → List Bool → ℕ → ℕ × ℕ,
    Computable (fun a : ((ℕ × List Bool) × List Bool) × ℕ =>
      f a.1.1.1 a.1.1.2 a.1.2 a.2) ∧
    ∀ n x y m, |ratOfPair (f n x y m) - (D n (x, y)).toReal| ≤ 1 / ((m + 1 : ℕ) : ℝ)

/-! ### Conditional probability for pair distributions and bit-string prefixes -/

/-- Conditional probability `D(x | y)` of the first component `x` given the second component `y`
for a distribution `D` over pairs. Returns `0` when the marginal probability of `y` is `0`. -/
@[expose] noncomputable def pairCondProb (D : PMF (List Bool × List Bool))
    (x y : List Bool) : ℝ :=
  (D (x, y)).toReal / ((D.map Prod.snd) y).toReal

/-- Prefix probability `D^*(u) = Pr_{z ~ D}[z_{[|u|]} = u]`. -/
@[expose] noncomputable def prefixProb (D : PMF (List Bool)) (u : List Bool) : ℝ :=
  ((D.map fun z => decide (z.take u.length = u)) true).toReal

/-- Conditional substring probability
`D^*(x | y) = Pr_{z ~ D}[z_{[|y|+1 : |y|+|x|]} = x | z_{[|y|]} = y]`. -/
@[expose] noncomputable def prefixCondProb (D : PMF (List Bool)) (x y : List Bool) : ℝ :=
  prefixProb D (y ++ x) / prefixProb D y

/-- Next-bit conditional distribution `Next(D; y)` over `Bool`: puts mass `D^*(b | y)` on `b`
when `prefixProb D y > 0`, and uniform `1/2` otherwise. -/
@[expose] noncomputable def nextBitDist (D : PMF (List Bool)) (y : List Bool) : PMF Bool :=
  if h : 0 < prefixProb D y then
    let p : ℝ≥0∞ := ENNReal.ofReal (prefixCondProb D [true] y)
    have hp : p ≤ 1 := by
      dsimp only [p]
      rw [ENNReal.ofReal_le_one]
      unfold prefixCondProb
      rw [div_le_one h]
      exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.map_true_mono D fun z _ hz => by
        simp only [decide_eq_true_eq] at hz ⊢
        have hlen : y.length ≤ (y ++ [true]).length := by simp
        calc z.take y.length = (z.take (y ++ [true]).length).take y.length := by
              rw [List.take_take, Nat.min_eq_left hlen]
          _ = (y ++ [true]).take y.length := by rw [hz]
          _ = y := by simp)
    ⟨fun b => if b then p else 1 - p, by
      have hsum : ∑ b : Bool, (if b then p else 1 - p) = 1 := by
        rw [Fintype.sum_bool]
        simpa using add_tsub_cancel_of_le hp
      convert hasSum_fintype (fun b : Bool => if b then p else 1 - p) using 1
      exact hsum.symm⟩
  else
    PMF.uniformOfFintype Bool

theorem prefixProb_nonneg (D : PMF (List Bool)) (u : List Bool) : 0 ≤ prefixProb D u :=
  ENNReal.toReal_nonneg

theorem prefixProb_le_one (D : PMF (List Bool)) (u : List Bool) : prefixProb D u ≤ 1 :=
  PMF.toReal_apply_le_one _ _

theorem prefixProb_nil (D : PMF (List Bool)) : prefixProb D [] = 1 := by
  simp [prefixProb]

theorem prefixProb_append_le (D : PMF (List Bool)) (y x : List Bool) :
    prefixProb D (y ++ x) ≤ prefixProb D y := by
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.map_true_mono D fun z _ hz => by
    simp only [decide_eq_true_eq] at hz ⊢
    have hlen : y.length ≤ (y ++ x).length := by simp
    calc z.take y.length = (z.take (y ++ x).length).take y.length := by
          rw [List.take_take, Nat.min_eq_left hlen]
      _ = (y ++ x).take y.length := by rw [hz]
      _ = y := by simp)

theorem prefixProb_add_bits (D : PMF (List Bool)) (y : List Bool)
    (hlen : ∀ z ∈ D.support, y.length < z.length) :
    prefixProb D (y ++ [false]) + prefixProb D (y ++ [true]) = prefixProb D y := by
  classical
  have hdisj : ∀ z ∈ D.support,
      z.take (y.length + 1) = y ++ [false] → z.take (y.length + 1) ≠ y ++ [true] := by
    intro z _ h0 h1
    have := h0.symm.trans h1
    simp at this
  have hor : ∀ z ∈ D.support,
      z.take y.length = y ↔
        (z.take (y.length + 1) = y ++ [false] ∨ z.take (y.length + 1) = y ++ [true]) := by
    intro z hz
    have hlt := hlen z hz
    constructor
    · intro hy
      have htake : z.take (y.length + 1) = y ++ [z[y.length]'hlt] := by
        rw [List.take_succ_eq_append_getElem hlt, hy]
      cases hb : z[y.length]'hlt <;> simp [htake, hb]
    · rintro (h0 | h1)
      · calc z.take y.length = (z.take (y.length + 1)).take y.length := by
              rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
          _ = (y ++ [false]).take y.length := by rw [h0]
          _ = y := by simp
      · calc z.take y.length = (z.take (y.length + 1)).take y.length := by
              rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
          _ = (y ++ [true]).take y.length := by rw [h1]
          _ = y := by simp
  have heq : (D.map fun z => decide (z.take y.length = y)) true =
      (D.map fun z => decide (z.take (y ++ [false]).length = y ++ [false])) true +
      (D.map fun z => decide (z.take (y ++ [true]).length = y ++ [true])) true := by
    simp only [PMF.map_apply, List.length_append, List.length_singleton]
    rw [← tsum_add]
    refine tsum_congr fun z => ?_
    by_cases hz : z ∈ D.support
    · by_cases h0 : z.take (y.length + 1) = y ++ [false]
      · have hy : z.take y.length = y := (hor z hz).mpr (Or.inl h0)
        simp [hy, h0]
      · by_cases h1 : z.take (y.length + 1) = y ++ [true]
        · have hy : z.take y.length = y := (hor z hz).mpr (Or.inr h1)
          simp [hy, h1]
        · have hy : z.take y.length ≠ y := fun h => by
            rcases (hor z hz).mp h with h0' | h1'
            · exact h0 h0'
            · exact h1 h1'
          simp [hy, h0, h1]
    · simp only [PMF.mem_support_iff, not_not] at hz
      simp [hz]
  unfold prefixProb
  rw [heq, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]

theorem prefixCondProb_add_bits (D : PMF (List Bool)) (y : List Bool)
    (hy : 0 < prefixProb D y) (hlen : ∀ z ∈ D.support, y.length < z.length) :
    prefixCondProb D [false] y + prefixCondProb D [true] y = 1 := by
  unfold prefixCondProb
  rw [← add_div, prefixProb_add_bits D y hlen, div_self hy.ne']

/-! ### Infinitely-often one-way functions -/

/-- Infinitely-often strong one-way function: polynomial-time computable, and there exists an
infinite set `I ⊆ ℕ` of input lengths on which every uniform strict PPT inverter succeeds with
negligible probability. -/
structure IOOneWay (f : List Bool → List Bool) : Prop where
  /-- `f` is deterministic polynomial-time computable. -/
  polyTime : ComputableInPolyTime f encBits encBits
  /-- There is an infinite set of input lengths on which every PPT inverter has negligible
  inversion probability. -/
  infinite_secure : ∃ I : Set ℕ, I.Infinite ∧
    ∀ adversary : Inverter, IsPPT encBits adversary →
      ∀ d : ℕ, ∀ᶠ n in atTop, n ∈ I →
        (Game.succProbability (ProbComp.eval (inversionGame f adversary n)) : ℝ) ≤
          1 / ((n + 1 : ℕ) : ℝ) ^ d

/-- Infinitely-often weak one-way function: polynomial-time computable, and there exist a positive
polynomial `q` and an infinite set `I ⊆ ℕ` on which every uniform strict PPT inverter fails with
probability at least `1 / q(n)`. -/
structure WeakIOOneWay (f : List Bool → List Bool) : Prop where
  /-- `f` is deterministic polynomial-time computable. -/
  polyTime : ComputableInPolyTime f encBits encBits
  /-- Infinite set of hard lengths with inverse-polynomial failure probability. -/
  infinite_weak : ∃ (I : Set ℕ) (q : Polynomial ℕ), I.Infinite ∧ (∀ n, 0 < q.eval n) ∧
    ∀ adversary : Inverter, IsPPT encBits adversary →
      ∀ᶠ n in atTop, n ∈ I →
        (Game.succProbability (ProbComp.eval (inversionGame f adversary n)) : ℝ) ≤
          1 - 1 / ((q.eval n : ℕ) : ℝ)

theorem OneWay.toIOOneWay {f : List Bool → List Bool} (hf : OneWay f) : IOOneWay f := by
  refine ⟨hf.polyTime, Set.univ, Set.infinite_univ, fun adv hPPT d => ?_⟩
  have hneg := hf.inversion_negligible adv hPPT (d + 1)
  have hev : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ (d + 1) *
        (Game.succProbability (ProbComp.eval (inversionGame f adv n)) : ℝ)) < 1 := by
    have hlt := hneg.eventually (Iio_mem_nhds (show (0 : ℝ≥0) < 1 by norm_num))
    filter_upwards [hlt] with n hn
    exact_mod_cast hn
  filter_upwards [hev, eventually_ge_atTop (max 1 (2 ^ d))] with n hn hge _
  have hn1 : (1 : ℕ) ≤ n := le_trans (le_max_left _ _) hge
  have hn2 : 2 ^ d ≤ n := le_trans (le_max_right _ _) hge
  have hpow : ((n + 1 : ℕ) : ℝ) ^ d ≤ (n : ℝ) ^ (d + 1) := by
    have hle : (n + 1) ^ d ≤ n ^ (d + 1) := by
      calc (n + 1) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left (by omega) d
        _ = 2 ^ d * n ^ d := Nat.mul_pow 2 n d
        _ ≤ n * n ^ d := Nat.mul_le_mul_right _ hn2
        _ = n ^ (d + 1) := by rw [pow_succ']
    exact_mod_cast hle
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ d := by positivity
  rw [le_div_iff₀ hpos]
  calc (Game.succProbability (ProbComp.eval (inversionGame f adv n)) : ℝ) *
          ((n + 1 : ℕ) : ℝ) ^ d
      ≤ (Game.succProbability (ProbComp.eval (inversionGame f adv n)) : ℝ) *
          (n : ℝ) ^ (d + 1) :=
        mul_le_mul_of_nonneg_left hpow (NNReal.coe_nonneg _)
    _ = (n : ℝ) ^ (d + 1) *
          (Game.succProbability (ProbComp.eval (inversionGame f adv n)) : ℝ) := mul_comm _ _
    _ ≤ 1 := hn.le

/-! ### Next-bits predictability and light next-bits (Section 3, `sec_codingthm.tex`) -/

/-- **Definition 3.1 (`def: nextbit approx`, `sec_codingthm.tex:6`)**:
`D = {D_n}` is next-bits-predictable on `S ⊆ supp(D)` with error parameter `q : ℕ → ℕ`
(positive polynomial) if there exists a uniform strict PPT algorithm `P` outputting a rational
`ratOfPair (P (prefix, b, 1^n))` that approximates `D_n^*(b | x_{[i]})` within `1 / q(n)` with
probability at least `1 - 1 / q(n)` for every `n`, every `x ∈ S n ∩ supp(D n)`, every `i < |x|`,
and every `b : Bool`. -/
@[expose] def NextBitsPredictable (D : ℕ → PMF (List Bool)) (S : ℕ → Set (List Bool))
    (q : ℕ → ℕ) : Prop :=
  ∃ P : (List Bool × Bool) × ℕ → ProbComp (ℕ × ℕ),
    IsPPTOn (encPair (encPair encBits encBool) encUnary) (encPair encNat encNat) P ∧
    ∀ (n : ℕ) (x : List Bool), x ∈ S n → x ∈ (D n).support →
      ∀ (i : ℕ), i < x.length → ∀ (b : Bool),
        1 - 1 / (q n : ℝ) ≤
          (((ProbComp.eval (P ((x.take i, b), n))).map fun v =>
            decide (|ratOfPair v - prefixCondProb (D n) [b] (x.take i)| ≤
              1 / (q n : ℝ))) true).toReal

/-- `D` is next-bits-predictable on its full support with arbitrary polynomial error parameter
(`main.tex:338`, `sec_codingthm.tex:334`). -/
@[expose] def FullNextBitsPredictable (D : ℕ → PMF (List Bool)) : Prop :=
  ∀ q : Polynomial ℕ, (∀ n, 0 < q.eval n) →
    NextBitsPredictable D (fun n => (D n).support) (fun n => q.eval n)

/-- **Definition 3.2 (`def: light next-bit`, `sec_codingthm.tex:12`)**:
`b` is a `δ`-light next-bit of prefix `u` with respect to `D` if `D^*(b | u) ≤ δ`. -/
@[expose] def IsLightNextBit (D : PMF (List Bool)) (δ : ℝ) (u : List Bool) (b : Bool) : Prop :=
  prefixCondProb D [b] u ≤ δ

/-- `x` has a `δ`-light next-bit with respect to `D` if some index `i < x.length` has
`IsLightNextBit D δ (x.take i) x[i]`. -/
@[expose] def HasLightNextBit (D : PMF (List Bool)) (δ : ℝ) (x : List Bool) : Prop :=
  ∃ (i : ℕ) (hi : i < x.length), IsLightNextBit D δ (x.take i) (x[i]'hi)

/-- **Definition 3.3 (`num^{j, j'}_{D, δ}(x)`, `sec_codingthm.tex:17`)**:
Number of indices `i ∈ [j, j')` (0-indexed, corresponding to 1-indexed `[j+1, j']`) where `x[i]`
is a `δ`-light next-bit of `x.take i`. -/
@[expose] noncomputable def lightCountRange (D : PMF (List Bool)) (δ : ℝ) (x : List Bool)
    (j j' : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico j (min j' x.length)).filter fun i =>
    ∃ hi : i < x.length, IsLightNextBit D δ (x.take i) (x[i]'hi)).card

/-- Total number `num_{D, δ}(x)` of `δ`-light next-bits in `x`. -/
@[expose] noncomputable def lightCount (D : PMF (List Bool)) (δ : ℝ) (x : List Bool) : ℕ :=
  lightCountRange D δ x 0 x.length

/-! ### `MINrKT` and `Search-MINrKT` (Section 1.2.2 / Section 5, `main.tex:279`) -/

/-- An `ε`-`rK^t_λ`-witness of `x` (`main.tex:286`): a randomized program `p` of length at most
`rK^t_λ(x)` that outputs `x` within `t` steps with probability at least `λ - ε`. -/
@[expose] def IsRKWitness (lam eps : ℝ) (t : ℕ) (x p : List Bool) : Prop :=
  (p.length : ℕ∞) ≤ rkAt lam t x ∧ lam - eps ≤ randProb p [] t x

/-- YES instances of `λ-MINrKT` (`main.tex:281`). -/
@[expose] def MinRKTYes (lam : ℝ) (x : List Bool) (s t _ell : ℕ) : Prop :=
  rkAt lam t x ≤ s

/-- NO instances of `λ-MINrKT` (`main.tex:282`). -/
@[expose] def MinRKTNo (lam : ℝ) (x : List Bool) (s t ell : ℕ) : Prop :=
  (s : ℕ∞) < rkAt (lam - 1 / ((ell + 1 : ℕ) : ℝ)) t x

/-- Whether Boolean answer `ans` correctly decides `λ-MINrKT` on `(x, 1^s, 1^t, 1^ell)`. -/
@[expose] def DecidesMinRKT (lam : ℝ) (x : List Bool) (s t ell : ℕ) (ans : Bool) : Prop :=
  (MinRKTYes lam x s t ell → ans = true) ∧ (MinRKTNo lam x s t ell → ans = false)

/-! ### Randomized compression and uniform next-bit pseudoentropy (Section 3.2.3) -/

/-- A pair `(Enc, Dec)` of uniform strict PPT algorithms compresses `D = {D_n}` to expected length
`k(n)` with worst-case decoding error `δ(n)` on infinitely many `n` (`sec_codingthm.tex:417`). -/
@[expose] def RandomizedCompresses (D : ℕ → PMF (List Bool)) (k : ℕ → ℝ) (δ : ℕ → ℝ) : Prop :=
  ∃ (Enc : List Bool × ℕ → ProbComp (List Bool))
    (Dec : List Bool × ℕ → ProbComp (List Bool)),
    IsPPTOn (encPair encBits encUnary) encBits Enc ∧
    IsPPTOn (encPair encBits encUnary) encBits Dec ∧
    ∃ᶠ n in atTop,
      (∀ x ∈ (D n).support,
        1 - δ n ≤ (((ProbComp.eval (Enc (x, n))).bind fun e =>
          (ProbComp.eval (Dec (e, n))).map fun x' => decide (x' = x)) true).toReal) ∧
      (∑' x, (D n x).toReal *
        (∑' e, (ProbComp.eval (Enc (x, n)) e).toReal * (e.length : ℝ))) ≤ k n

/-- Uniform conditional pseudoentropy (`sec_codingthm.tex:397`): for every positive polynomial `p`,
there exists a conditional distribution family `C` jointly distributed with `X` such that
`H(C_n | X_n) ≥ k(n) - 1 / p(n)` and `(X, B)` is computationally indistinguishable from `(X, C)`
by all uniform strict PPT distinguishers. -/
@[expose] def UniformCondPseudoentropy (XB : ℕ → PMF (List Bool × Bool)) (k : ℕ → ℝ) : Prop :=
  ∀ p : Polynomial ℕ, (∀ n, 0 < p.eval n) →
    ∃ C : ℕ → List Bool → PMF Bool,
      (∀ n,
        let Xn := (XB n).map Prod.fst
        k n - 1 / ((p.eval n : ℕ) : ℝ) ≤
          ∑' x, (Xn x).toReal *
            ((Real.negMulLog (C n x false).toReal + Real.negMulLog (C n x true).toReal) /
              Real.log 2)) ∧
      ∀ (T : (List Bool × Bool) × ℕ → ProbComp Bool),
        IsPPTOn (encPair (encPair encBits encBool) encUnary) encBool T →
        ∀ q : Polynomial ℕ, (∀ n, 0 < q.eval n) →
          ∀ᶠ n in atTop,
            let Xn := (XB n).map Prod.fst
            let XC := Xn.bind fun x => (C n x).map fun b => (x, b)
            |(((XB n).bind fun xb => ProbComp.eval (T (xb, n))) true).toReal -
             ((XC.bind fun xc => ProbComp.eval (T (xc, n))) true).toReal| ≤
              1 / ((q.eval n : ℕ) : ℝ)

/-- The random prefix-and-next-bit joint distribution `(D_n)_{[I-1]}, (D_n)_I` for uniform
`I ∈ {0, ..., ℓ(n) - 1}` (`sec_codingthm.tex:406`). -/
@[expose] noncomputable def prefixNextBitDist (D : PMF (List Bool)) (m : ℕ) (hm : 0 < m) :
    PMF (List Bool × Bool) :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  (PMF.uniformOfFintype (Fin m)).bind fun i =>
    D.map fun x => (x.take i.1, x.getD i.1 false)

/-- Uniform next-bit pseudoentropy `k(n)` for `D = {D_n}` over `{0, 1}^{ℓ(n)}`
(`sec_codingthm.tex:405`). -/
@[expose] def UniformNextBitPseudoentropy (D : ℕ → PMF (List Bool)) (ℓ : ℕ → ℕ)
    (hℓ : ∀ n, 0 < ℓ n) (k : ℕ → ℝ) : Prop :=
  UniformCondPseudoentropy (fun n => prefixNextBitDist (D n) (ℓ n) (hℓ n))
    (fun n => k n / (ℓ n : ℝ))

/-- Conditional probability `C_P(b | x) = E_r[P(x, b; r) / (P(x, 0; r) + P(x, 1; r))]` induced by
a positive rational-valued randomized predictor `P` (`sec_codingthm.tex` chunk 2, line 8).
Here `P` outputs a pair `(v0, v1)` of positive rationals from a shared coin tape `r`. -/
@[expose] noncomputable def condProbOfPredictor
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ)
    (b : Bool) (x : List Bool) : ℝ :=
  ∑' v : (ℕ × ℕ) × (ℕ × ℕ),
    (ProbComp.eval (P (x, n)) v).toReal *
      ((if b then posRatOfPair v.2 else posRatOfPair v.1) /
       (posRatOfPair v.1 + posRatOfPair v.2))

theorem condProbOfPredictor_nonneg
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ)
    (b : Bool) (x : List Bool) :
    0 ≤ condProbOfPredictor P n b x := by
  unfold condProbOfPredictor
  refine tsum_nonneg fun v => mul_nonneg ENNReal.toReal_nonneg ?_
  have h1 := posRatOfPair_pos v.1
  have h2 := posRatOfPair_pos v.2
  split_ifs <;> positivity

theorem condProbOfPredictor_add
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ) (x : List Bool) :
    condProbOfPredictor P n false x + condProbOfPredictor P n true x = 1 := by
  unfold condProbOfPredictor
  have hsum : ∀ b : Bool, Summable fun v : (ℕ × ℕ) × (ℕ × ℕ) =>
      (ProbComp.eval (P (x, n)) v).toReal *
        ((if b then posRatOfPair v.2 else posRatOfPair v.1) /
         (posRatOfPair v.1 + posRatOfPair v.2)) := by
    intro b
    refine Summable.of_nonneg_of_le (fun v => mul_nonneg ENNReal.toReal_nonneg (by
      have h1 := posRatOfPair_pos v.1; have h2 := posRatOfPair_pos v.2
      split_ifs <;> positivity)) (fun v => ?_)
      (Cslib.Probability.PMF.summable_toReal (ProbComp.eval (P (x, n))))
    have h1 := posRatOfPair_pos v.1; have h2 := posRatOfPair_pos v.2
    have hle : (if b then posRatOfPair v.2 else posRatOfPair v.1) /
        (posRatOfPair v.1 + posRatOfPair v.2) ≤ 1 := by
      split_ifs <;> rw [div_le_one (by linarith)] <;> linarith
    calc _ ≤ (ProbComp.eval (P (x, n)) v).toReal * 1 :=
          mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg
      _ = (ProbComp.eval (P (x, n)) v).toReal := mul_one _
  rw [← (hsum false).tsum_add (hsum true)]
  have hterm : ∀ v : (ℕ × ℕ) × (ℕ × ℕ),
      (ProbComp.eval (P (x, n)) v).toReal *
        (posRatOfPair v.1 / (posRatOfPair v.1 + posRatOfPair v.2)) +
      (ProbComp.eval (P (x, n)) v).toReal *
        (posRatOfPair v.2 / (posRatOfPair v.1 + posRatOfPair v.2)) =
      (ProbComp.eval (P (x, n)) v).toReal := by
    intro v
    have h1 := posRatOfPair_pos v.1; have h2 := posRatOfPair_pos v.2
    have hpos : posRatOfPair v.1 + posRatOfPair v.2 ≠ 0 := by linarith
    rw [← mul_add, ← add_div, div_self hpos, mul_one]
  simp [hterm]

/-- The induced distribution `D^P_m(x) = ∏_{i=0}^{m-1} C_P(x_i | x_{[i]})` over `{0, 1}^m`
(`sec_codingthm.tex` chunk 2, line 12). -/
noncomputable def predictorDistWeight
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n m : ℕ) (x : List Bool) : ℝ :=
  if x.length = m then
    ∏ i : Fin m, condProbOfPredictor P n (x.getD i.1 false) (x.take i.1)
  else 0

/-! ### Public API equation lemmas -/

theorem ratOfPair_eq (p : ℕ × ℕ) : ratOfPair p = (p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ) := rfl

theorem condRandRunFor_eq (p y r : List Bool) (t : ℕ) :
    condRandRunFor p y r t = universalTMRunFor
      (frame (unframe p) ++
        encPair (encPair encBits encBits) encBits ((dropFrame p, y), r)) t := rfl

theorem randProb_eq (p y : List Bool) (t : ℕ) (x : List Bool) :
    randProb p y t x = (((BitString.uniformList t).map fun r =>
      decide (condRandRunFor p y r t = some x)) true).toReal := rfl

theorem condRKAt_eq (lam : ℝ) (t : ℕ) (x y : List Bool) :
    condRKAt lam t x y = ⨅ (p : List Bool) (_ : lam ≤ randProb p y t x), (p.length : ℕ∞) := rfl

theorem condRK_eq (t : ℕ) (x y : List Bool) : condRK t x y = condRKAt (2 / 3) t x y := rfl

theorem rkAt_eq (lam : ℝ) (t : ℕ) (x : List Bool) : rkAt lam t x = condRKAt lam t x [] := rfl

theorem rk_eq (t : ℕ) (x : List Bool) : rk t x = rkAt (2 / 3) t x := rfl

theorem kPlain_eq (x : List Bool) :
    kPlain x = DescriptionMethod.universal.ecomplexity (Encodable.encode x) := rfl

theorem condKPlain_eq (x y : List Bool) :
    condKPlain x y =
      (DescriptionMethod.condUniversal (Encodable.encode y)).ecomplexity (Encodable.encode x) := rfl

theorem pkAt_eq (t : ℕ) (x : List Bool) : pkAt t x = condPKAt (2 / 3) t x [] := rfl

theorem compDepth_eq (t : ℕ) (x : List Bool) : compDepth t x = pkAt t x - kPlain x := rfl

theorem pairCondProb_eq (D : PMF (List Bool × List Bool)) (x y : List Bool) :
    pairCondProb D x y = (D (x, y)).toReal / ((D.map Prod.snd) y).toReal := rfl

theorem prefixProb_eq (D : PMF (List Bool)) (u : List Bool) :
    prefixProb D u = ((D.map fun z => decide (z.take u.length = u)) true).toReal := rfl

theorem prefixCondProb_eq (D : PMF (List Bool)) (x y : List Bool) :
    prefixCondProb D x y = prefixProb D (y ++ x) / prefixProb D y := rfl

theorem nextBitDist_apply_true_of_pos {D : PMF (List Bool)} {y : List Bool}
    (h : 0 < prefixProb D y) :
    nextBitDist D y true = ENNReal.ofReal (prefixCondProb D [true] y) := by
  simp only [nextBitDist, h, ↓reduceDIte]
  rfl

theorem nextBitDist_apply_false_of_pos {D : PMF (List Bool)} {y : List Bool}
    (h : 0 < prefixProb D y) :
    nextBitDist D y false = 1 - ENNReal.ofReal (prefixCondProb D [true] y) := by
  simp only [nextBitDist, h, ↓reduceDIte]
  rfl

theorem nextBitDist_toReal_true_of_pos {D : PMF (List Bool)} {y : List Bool}
    (h : 0 < prefixProb D y) :
    ((nextBitDist D y) true).toReal = prefixCondProb D [true] y := by
  rw [nextBitDist_apply_true_of_pos h]
  exact ENNReal.toReal_ofReal (div_nonneg (prefixProb_nonneg _ _) h.le)

theorem IsLightNextBit_iff (D : PMF (List Bool)) (δ : ℝ) (u : List Bool) (b : Bool) :
    IsLightNextBit D δ u b ↔ prefixCondProb D [b] u ≤ δ := Iff.rfl

theorem lightCountRange_eq (D : PMF (List Bool)) (δ : ℝ) (x : List Bool) (j j' : ℕ) :
    lightCountRange D δ x j j' =
      @Finset.card ℕ (@Finset.filter ℕ
        (fun i => ∃ hi : i < x.length, IsLightNextBit D δ (x.take i) (x[i]'hi))
        (Classical.decPred _) (Finset.Ico j (min j' x.length))) := by
  unfold lightCountRange
  congr!

theorem MinRKTNo_iff (lam : ℝ) (x : List Bool) (s t ell : ℕ) :
    MinRKTNo lam x s t ell ↔ (s : ℕ∞) < rkAt (lam - 1 / ((ell + 1 : ℕ) : ℝ)) t x := Iff.rfl

theorem prefixNextBitDist_eq (D : PMF (List Bool)) (m : ℕ) (hm : 0 < m) :
    prefixNextBitDist D m hm =
      @PMF.bind (Fin m) (List Bool × Bool)
        (@PMF.uniformOfFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
        fun i => D.map fun x => (x.take i.1, x.getD i.1 false) := rfl

theorem condProbOfPredictor_eq
    (P : List Bool × ℕ → ProbComp ((ℕ × ℕ) × (ℕ × ℕ))) (n : ℕ) (b : Bool) (x : List Bool) :
    condProbOfPredictor P n b x = ∑' v : (ℕ × ℕ) × (ℕ × ℕ),
      (ProbComp.eval (P (x, n)) v).toReal *
        ((if b then posRatOfPair v.2 else posRatOfPair v.1) /
         (posRatOfPair v.1 + posRatOfPair v.2)) := rfl

end Papers.arxiv_2409_12744
