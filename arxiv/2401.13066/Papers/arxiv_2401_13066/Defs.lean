module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenhart K. Schubert, "Predictability and
   Randomness", arXiv:2401.13066 (v1), https://arxiv.org/abs/2401.13066v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal
public import PaperLib.Computability.KolmogorovComplexity.PrefixCode
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.LiminfLimsup

/-!
# Core Definitions for Predictability and Randomness

Definitions for Lenhart K. Schubert, *Predictability and Randomness* (`arXiv:2401.13066v1`),
Sections 2–5, formulated over canonical carriers:
- binary words `List Bool` (`X*`, with `false` for `0` and `true` for `1`),
- infinite binary sequences `ℕ → Bool` (`X^∞`, with prefixes `Computability.prefixWord z n`),
- computable functions `Computable`, `REPred`, `Partrec`, `IsLeftComputableReal`, and
  `cauchyRepReal.IsComputablePoint`.

## Main definitions

- Section 2 (Predictors): `flipLast`, `prefixFlip`, `IsDyadicRat`, `IsPredictor`, `surplusProb`,
  `IsAdditivePredictor`, `IsSeqDistribution`, `uniformDistribution`, `Underlies`,
  `IsIncrementable`, `IsRecursiveRealFn`, `IsRecursiveSeqDist`, `condLowerBound`,
  `condUpperBound`, `condProb1`, `condProb2`.
- Section 3 (Quasipredictability and Martin-Löf randomness): `wordRedundancyEReal`,
  `seqRedundancy`, `IsOptimalFor`, `IsQuasipredictable`, `IsMLSeqTestFor`, `criticalLevel`,
  `IsMLRandomRel`, `IsUniversalPredictor`, `IsOptimalUniversalPredictor`.
- Section 4 (Predictability and Schnorr randomness): `IsGrowthFunction`, `IsSchnorrRandomRel`,
  `IsSchnorrRandom`, `IsWeaklyOptimalFor`, `IsPredictable`, `IsBinaryMartingale`,
  `IsRationalComputableDist`, `condProbIntervalCount`, `confirmedCondProbRatio`.
- Section 5 (Solomonoff predictors): `IsProcess`, `IsProcessEncoding`, `solomonoffPredictor`,
  `IsSolomonoffPredictor`, `IsUniversalProcess`, `IsBinaryComputableDist`, `IsEndlessProcess`,
  `IsReducedEncoding`.
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology
open scoped ENNReal

/-! ### Section 2: Finite Binary Words, Predictors, and Distributions -/

/-- Complement the last bit of a finite binary word (`x⁻` for `x ∈ XX*`, `[]` if `x = []`). -/
def flipLast : List Bool → List Bool
  | [] => []
  | [b] => [!b]
  | b :: c :: xs => b :: flipLast (c :: xs)

lemma flipLast_def : flipLast = fun x : List Bool ↦
    match x with
    | [] => []
    | [b] => [!b]
    | b :: c :: xs => b :: flipLast (c :: xs) := by
  funext x
  cases x with
  | nil => rfl
  | cons a t => cases t <;> rfl

@[simp] lemma flipLast_nil : flipLast [] = [] := by rfl

@[simp] lemma flipLast_singleton (b : Bool) : flipLast [b] = [!b] := by rfl

@[simp] lemma flipLast_append_singleton (x : List Bool) (b : Bool) :
    flipLast (x ++ [b]) = x ++ [!b] := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons c ys =>
      change a :: flipLast ((c :: ys) ++ [b]) = a :: ((c :: ys) ++ [!b])
      rw [ih]

@[simp] lemma length_flipLast (x : List Bool) : (flipLast x).length = x.length := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons c ys =>
      change (a :: flipLast (c :: ys)).length = (a :: c :: ys).length
      simp [ih]

/-- `v(i)⁻` for `1 ≤ i ≤ v.length`: prefix of length `i` of `v` with its `i`-th bit
complemented. -/
def prefixFlip (v : List Bool) (i : ℕ) : List Bool :=
  flipLast (v.take i)

lemma prefixFlip_def (v : List Bool) (i : ℕ) : prefixFlip v i = flipLast (v.take i) := by rfl

@[simp] lemma prefixFlip_apply (v : List Bool) (i : ℕ) :
    prefixFlip v i = flipLast (v.take i) := by rfl

/-- Predicate asserting that a rational number `q : ℚ` has a finite radix-2 representation
(`q ∈ B`, i.e. `∃ (a : ℤ) (k : ℕ), q = a / 2 ^ k`). -/
def IsDyadicRat (q : ℚ) : Prop :=
  ∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (2 : ℚ) ^ k

lemma isDyadicRat_def (q : ℚ) :
    IsDyadicRat q = ∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (2 : ℚ) ^ k := by rfl

@[simp] lemma isDyadicRat_iff {q : ℚ} :
    IsDyadicRat q ↔ ∃ (a : ℤ) (k : ℕ), q = (a : ℚ) / (2 : ℚ) ^ k := by rfl

/-- A predictor is a total function `p : List Bool → ℝ` taking values in `[0, 1]` and satisfying
`p(x0) + p(x1) ≤ p(x)` for all `x ∈ List Bool`. -/
def IsPredictor (p : List Bool → ℝ) : Prop :=
  (∀ x : List Bool, 0 ≤ p x ∧ p x ≤ 1) ∧
    ∀ x : List Bool, p (x ++ [false]) + p (x ++ [true]) ≤ p x

lemma isPredictor_def (p : List Bool → ℝ) :
    IsPredictor p = ((∀ x : List Bool, 0 ≤ p x ∧ p x ≤ 1) ∧
      ∀ x : List Bool, p (x ++ [false]) + p (x ++ [true]) ≤ p x) := by rfl

@[simp] lemma isPredictor_iff {p : List Bool → ℝ} :
    IsPredictor p ↔ (∀ x : List Bool, 0 ≤ p x ∧ p x ≤ 1) ∧
      ∀ x : List Bool, p (x ++ [false]) + p (x ++ [true]) ≤ p x := by rfl

/-- Surplus probability `p⁺(x) = p(x) - p(x0) - p(x1)` of a predictor `p` at `x`. -/
def surplusProb (p : List Bool → ℝ) (x : List Bool) : ℝ :=
  p x - p (x ++ [false]) - p (x ++ [true])

lemma surplusProb_def (p : List Bool → ℝ) (x : List Bool) :
    surplusProb p x = p x - p (x ++ [false]) - p (x ++ [true]) := by rfl

@[simp] lemma surplusProb_apply (p : List Bool → ℝ) (x : List Bool) :
    surplusProb p x = p x - p (x ++ [false]) - p (x ++ [true]) := by rfl

/-- An additive predictor is a predictor satisfying `p(x) = p(x0) + p(x1)` for all `x`. -/
def IsAdditivePredictor (p : List Bool → ℝ) : Prop :=
  IsPredictor p ∧ ∀ x : List Bool, p (x ++ [false]) + p (x ++ [true]) = p x

lemma isAdditivePredictor_def (p : List Bool → ℝ) :
    IsAdditivePredictor p =
      (IsPredictor p ∧ ∀ x : List Bool, p (x ++ [false]) + p (x ++ [true]) = p x) := by rfl

@[simp] lemma isAdditivePredictor_iff {p : List Bool → ℝ} :
    IsAdditivePredictor p ↔
      IsPredictor p ∧ ∀ x : List Bool, p (x ++ [false]) + p (x ++ [true]) = p x := by rfl

/-- A sequential probability distribution (or distribution) is a predictor satisfying `p([]) = 1`
and `p(x) = p(x0) + p(x1)` for all `x`. -/
def IsSeqDistribution (p : List Bool → ℝ) : Prop :=
  IsAdditivePredictor p ∧ p [] = 1

lemma isSeqDistribution_def (p : List Bool → ℝ) :
    IsSeqDistribution p = (IsAdditivePredictor p ∧ p [] = 1) := by rfl

@[simp] lemma isSeqDistribution_iff {p : List Bool → ℝ} :
    IsSeqDistribution p ↔ IsAdditivePredictor p ∧ p [] = 1 := by rfl

/-- The uniform sequential probability distribution `p(x) = 2 ^ (-|x|)`. -/
noncomputable def uniformDistribution (x : List Bool) : ℝ :=
  (2 : ℝ)⁻¹ ^ x.length

lemma uniformDistribution_def :
    uniformDistribution = fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length := by rfl

@[simp] lemma uniformDistribution_apply (x : List Bool) :
    uniformDistribution x = (2 : ℝ)⁻¹ ^ x.length := by rfl

/-- `g : List Bool × ℕ → ℚ` underlies `f : List Bool → ℝ` iff `g` is computable, takes values in
`[0, 1]`, is nondecreasing in its second argument, and `g(x, n) → f(x)` as `n → ∞` for all `x`. -/
def Underlies (g : List Bool × ℕ → ℚ) (f : List Bool → ℝ) : Prop :=
  Computable g ∧
    (∀ (x : List Bool) (n : ℕ), 0 ≤ g (x, n) ∧ g (x, n) ≤ 1) ∧
    (∀ x : List Bool, Monotone fun n : ℕ ↦ g (x, n)) ∧
    ∀ x : List Bool, Tendsto (fun n : ℕ ↦ (g (x, n) : ℝ)) atTop (𝓝 (f x))

lemma underlies_def (g : List Bool × ℕ → ℚ) (f : List Bool → ℝ) :
    Underlies g f = (Computable g ∧
      (∀ (x : List Bool) (n : ℕ), 0 ≤ g (x, n) ∧ g (x, n) ≤ 1) ∧
      (∀ x : List Bool, Monotone fun n : ℕ ↦ g (x, n)) ∧
      ∀ x : List Bool, Tendsto (fun n : ℕ ↦ (g (x, n) : ℝ)) atTop (𝓝 (f x))) := by rfl

@[simp] lemma underlies_iff {g : List Bool × ℕ → ℚ} {f : List Bool → ℝ} :
    Underlies g f ↔ Computable g ∧
      (∀ (x : List Bool) (n : ℕ), 0 ≤ g (x, n) ∧ g (x, n) ≤ 1) ∧
      (∀ x : List Bool, Monotone fun n : ℕ ↦ g (x, n)) ∧
      ∀ x : List Bool, Tendsto (fun n : ℕ ↦ (g (x, n) : ℝ)) atTop (𝓝 (f x)) := by rfl

/-- `f : List Bool → ℝ` is incrementable iff some computable nondecreasing rational function
`g : List Bool × ℕ → ℚ` underlies `f`. -/
def IsIncrementable (f : List Bool → ℝ) : Prop :=
  ∃ g : List Bool × ℕ → ℚ, Underlies g f

lemma isIncrementable_def (f : List Bool → ℝ) :
    IsIncrementable f = ∃ g : List Bool × ℕ → ℚ, Underlies g f := by rfl

@[simp] lemma isIncrementable_iff {f : List Bool → ℝ} :
    IsIncrementable f ↔ ∃ g : List Bool × ℕ → ℚ, Underlies g f := by rfl

/-- `p` is an incrementable predictor. -/
def IsIncrementablePredictor (p : List Bool → ℝ) : Prop :=
  IsPredictor p ∧ IsIncrementable p

lemma isIncrementablePredictor_def (p : List Bool → ℝ) :
    IsIncrementablePredictor p = (IsPredictor p ∧ IsIncrementable p) := by rfl

@[simp] lemma isIncrementablePredictor_iff {p : List Bool → ℝ} :
    IsIncrementablePredictor p ↔ IsPredictor p ∧ IsIncrementable p := by rfl

/-- A total real-valued function `f : List Bool → ℝ` is recursive iff it admits a uniformly
computable rapid Cauchy rational approximation `μ : List Bool → ℕ → ℚ`. -/
def IsRecursiveRealFn (f : List Bool → ℝ) : Prop :=
  ∃ μ : List Bool → ℕ → ℚ, Computable₂ μ ∧
    ∀ (x : List Bool) (ℓ : ℕ), |f x - (μ x ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))

lemma isRecursiveRealFn_def (f : List Bool → ℝ) :
    IsRecursiveRealFn f = ∃ μ : List Bool → ℕ → ℚ, Computable₂ μ ∧
      ∀ (x : List Bool) (ℓ : ℕ), |f x - (μ x ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by rfl

@[simp] lemma isRecursiveRealFn_iff {f : List Bool → ℝ} :
    IsRecursiveRealFn f ↔ ∃ μ : List Bool → ℕ → ℚ, Computable₂ μ ∧
      ∀ (x : List Bool) (ℓ : ℕ), |f x - (μ x ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by rfl

/-- A recursive predictor is a predictor that is a recursive real-valued function. -/
def IsRecursivePredictor (p : List Bool → ℝ) : Prop :=
  IsPredictor p ∧ IsRecursiveRealFn p

lemma isRecursivePredictor_def (p : List Bool → ℝ) :
    IsRecursivePredictor p = (IsPredictor p ∧ IsRecursiveRealFn p) := by rfl

@[simp] lemma isRecursivePredictor_iff {p : List Bool → ℝ} :
    IsRecursivePredictor p ↔ IsPredictor p ∧ IsRecursiveRealFn p := by rfl

/-- A recursive sequential probability distribution. -/
def IsRecursiveSeqDist (p : List Bool → ℝ) : Prop :=
  IsSeqDistribution p ∧ IsRecursiveRealFn p

lemma isRecursiveSeqDist_def (p : List Bool → ℝ) :
    IsRecursiveSeqDist p = (IsSeqDistribution p ∧ IsRecursiveRealFn p) := by rfl

@[simp] lemma isRecursiveSeqDist_iff {p : List Bool → ℝ} :
    IsRecursiveSeqDist p ↔ IsSeqDistribution p ∧ IsRecursiveRealFn p := by rfl

/-- Lower bound on conditional probability `p'(vw) / p'(v)` from Theorem 2 (with `0 / 0 = 0`). -/
noncomputable def condLowerBound (p : List Bool → ℝ) (v w : List Bool) : ℝ :=
  p (v ++ w) / (1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i))

lemma condLowerBound_def (p : List Bool → ℝ) (v w : List Bool) :
    condLowerBound p v w =
      p (v ++ w) / (1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i)) := by rfl

/-- Upper bound on conditional probability `p'(vw) / p'(v)` from Theorem 2 (with `0 / 0 = 0`). -/
noncomputable def condUpperBound (p : List Bool → ℝ) (v w : List Bool) : ℝ :=
  (1 - ∑ i ∈ Finset.Icc 1 (v ++ w).length, p (prefixFlip (v ++ w) i)) /
    (1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i))

lemma condUpperBound_def (p : List Bool → ℝ) (v w : List Bool) :
    condUpperBound p v w =
      (1 - ∑ i ∈ Finset.Icc 1 (v ++ w).length, p (prefixFlip (v ++ w) i)) /
        (1 - ∑ i ∈ Finset.Icc 1 v.length, p (prefixFlip v i)) := by rfl

/-- Second-interpretation conditional probability `p'(x, y) = p(xy) / p(x)` (Theorem 4). -/
noncomputable def condProb1 (p : List Bool → ℝ) (x y : List Bool) : ℝ :=
  p (x ++ y) / p x

lemma condProb1_def (p : List Bool → ℝ) (x y : List Bool) :
    condProb1 p x y = p (x ++ y) / p x := by rfl

@[simp] lemma condProb1_apply (p : List Bool → ℝ) (x y : List Bool) :
    condProb1 p x y = p (x ++ y) / p x := by rfl

/-- Non-premature-halting conditional probability `p''(x, y)` (Theorem 4). -/
noncomputable def condProb2 (p : List Bool → ℝ) (x : List Bool) : List Bool → ℝ
  | [] => p x / p x
  | w :: ys =>
    (p (x ++ [w]) / (p (x ++ [w]) + p (x ++ [!w]))) * condProb2 p (x ++ [w]) ys

@[simp] lemma condProb2_nil (p : List Bool → ℝ) (x : List Bool) :
    condProb2 p x [] = p x / p x := by rfl

@[simp] lemma condProb2_cons (p : List Bool → ℝ) (x : List Bool) (w : Bool) (ys : List Bool) :
    condProb2 p x (w :: ys) =
      (p (x ++ [w]) / (p (x ++ [w]) + p (x ++ [!w]))) * condProb2 p (x ++ [w]) ys := by rfl

lemma condProb2_singleton (p : List Bool → ℝ) (x : List Bool) (w : Bool) :
    condProb2 p x [w] = p (x ++ [w]) / (p (x ++ [w]) + p (x ++ [!w])) := by
  by_cases h : p (x ++ [w]) = 0
  · simp [condProb2, h]
  · simp [condProb2, div_self h]

/-! ### Section 3: Redundancy, Optimality, and Martin-Löf Randomness -/

/-- Extended-real initial-segment redundancy `rp(x) = |x| + log₂ p(x)`, with `log₂ 0 = -∞` (`⊥`).
-/
noncomputable def wordRedundancyEReal (p : List Bool → ℝ) (x : List Bool) : EReal :=
  if p x ≤ 0 then ⊥ else (((x.length : ℝ) + Real.logb 2 (p x)) : EReal)

lemma wordRedundancyEReal_def (p : List Bool → ℝ) (x : List Bool) :
    wordRedundancyEReal p x =
      if p x ≤ 0 then ⊥ else (((x.length : ℝ) + Real.logb 2 (p x)) : EReal) := by rfl

/-- Infinite-sequence redundancy `rp(z) = limsup_{n → ∞} rp(z(n))` in `EReal`. -/
noncomputable def seqRedundancy (p : List Bool → ℝ) (z : ℕ → Bool) : EReal :=
  limsup (fun n : ℕ ↦ wordRedundancyEReal p (Computability.prefixWord z n)) atTop

lemma seqRedundancy_def (p : List Bool → ℝ) (z : ℕ → Bool) :
    seqRedundancy p z =
      limsup (fun n : ℕ ↦ wordRedundancyEReal p (Computability.prefixWord z n)) atTop := by rfl

/-- An incrementable predictor `p` is optimal for `z : ℕ → Bool` iff for every incrementable
predictor `p'`, there is a constant `c : ℝ` such that `rp'(z(n)) ≤ rp(z(n)) + c` for all `n`
(equivalently `p'(z(n)) ≤ 2 ^ c * p(z(n))`). -/
def IsOptimalFor (p : List Bool → ℝ) (z : ℕ → Bool) : Prop :=
  IsIncrementablePredictor p ∧
    ∀ p' : List Bool → ℝ, IsIncrementablePredictor p' →
      ∃ c : ℝ, ∀ n : ℕ,
        wordRedundancyEReal p' (Computability.prefixWord z n) ≤
          wordRedundancyEReal p (Computability.prefixWord z n) + (c : EReal)

lemma isOptimalFor_def (p : List Bool → ℝ) (z : ℕ → Bool) :
    IsOptimalFor p z = (IsIncrementablePredictor p ∧
      ∀ p' : List Bool → ℝ, IsIncrementablePredictor p' →
        ∃ c : ℝ, ∀ n : ℕ,
          wordRedundancyEReal p' (Computability.prefixWord z n) ≤
            wordRedundancyEReal p (Computability.prefixWord z n) + (c : EReal)) := by rfl

@[simp] lemma isOptimalFor_iff {p : List Bool → ℝ} {z : ℕ → Bool} :
    IsOptimalFor p z ↔ IsIncrementablePredictor p ∧
      ∀ p' : List Bool → ℝ, IsIncrementablePredictor p' →
        ∃ c : ℝ, ∀ n : ℕ,
          wordRedundancyEReal p' (Computability.prefixWord z n) ≤
            wordRedundancyEReal p (Computability.prefixWord z n) + (c : EReal) := by rfl

/-- `z : ℕ → Bool` is quasipredictable iff `seqRedundancy p z = ⊤` for some incrementable
predictor `p`. -/
def IsQuasipredictable (z : ℕ → Bool) : Prop :=
  ∃ p : List Bool → ℝ, IsIncrementablePredictor p ∧ seqRedundancy p z = ⊤

lemma isQuasipredictable_def (z : ℕ → Bool) :
    IsQuasipredictable z =
      ∃ p : List Bool → ℝ, IsIncrementablePredictor p ∧ seqRedundancy p z = ⊤ := by rfl

@[simp] lemma isQuasipredictable_iff {z : ℕ → Bool} :
    IsQuasipredictable z ↔
      ∃ p : List Bool → ℝ, IsIncrementablePredictor p ∧ seqRedundancy p z = ⊤ := by rfl

/-- A Martin-Löf sequential test `V ⊆ List Bool × ℕ` relative to a recursive distribution `p`. -/
def IsMLSeqTestFor (p : List Bool → ℝ) (V : Set (List Bool × ℕ)) : Prop :=
  REPred (fun xm : List Bool × ℕ ↦ xm ∈ V) ∧
    (∀ (x : List Bool) (m : ℕ), (x, m + 1) ∈ V → (x, m) ∈ V) ∧
    (∀ (m n : ℕ), ∑' y : {x : List Bool // x.length = n ∧ (x, m) ∈ V}, p y.1 ≤ (2 : ℝ)⁻¹ ^ m) ∧
    (∀ (x y : List Bool) (m : ℕ), (x, m) ∈ V → (x ++ y, m) ∈ V)

lemma isMLSeqTestFor_def (p : List Bool → ℝ) (V : Set (List Bool × ℕ)) :
    IsMLSeqTestFor p V = (REPred (fun xm : List Bool × ℕ ↦ xm ∈ V) ∧
      (∀ (x : List Bool) (m : ℕ), (x, m + 1) ∈ V → (x, m) ∈ V) ∧
      (∀ (m n : ℕ), ∑' y : {x : List Bool // x.length = n ∧ (x, m) ∈ V}, p y.1 ≤ (2 : ℝ)⁻¹ ^ m) ∧
      (∀ (x y : List Bool) (m : ℕ), (x, m) ∈ V → (x ++ y, m) ∈ V)) := by rfl

@[simp] lemma isMLSeqTestFor_iff {p : List Bool → ℝ} {V : Set (List Bool × ℕ)} :
    IsMLSeqTestFor p V ↔ REPred (fun xm : List Bool × ℕ ↦ xm ∈ V) ∧
      (∀ (x : List Bool) (m : ℕ), (x, m + 1) ∈ V → (x, m) ∈ V) ∧
      (∀ (m n : ℕ), ∑' y : {x : List Bool // x.length = n ∧ (x, m) ∈ V}, p y.1 ≤ (2 : ℝ)⁻¹ ^ m) ∧
      (∀ (x y : List Bool) (m : ℕ), (x, m) ∈ V → (x ++ y, m) ∈ V) := by rfl

/-- A Martin-Löf sequential test `V ⊆ List Bool × ℕ` (with respect to the uniform distribution). -/
def IsMLSeqTest (V : Set (List Bool × ℕ)) : Prop :=
  IsMLSeqTestFor uniformDistribution V

lemma isMLSeqTest_def (V : Set (List Bool × ℕ)) :
    IsMLSeqTest V = IsMLSeqTestFor uniformDistribution V := by rfl

@[simp] lemma isMLSeqTest_iff {V : Set (List Bool × ℕ)} :
    IsMLSeqTest V ↔ IsMLSeqTestFor uniformDistribution V := by rfl

/-- Critical level `m_V(x) = sup {m | (x, m) ∈ V}` (`0` if empty). -/
noncomputable def criticalLevel (V : Set (List Bool × ℕ)) (x : List Bool) : ℕ :=
  sSup {m : ℕ | (x, m) ∈ V}

lemma criticalLevel_def (V : Set (List Bool × ℕ)) (x : List Bool) :
    criticalLevel V x = sSup {m : ℕ | (x, m) ∈ V} := by rfl

/-- `z : ℕ → Bool` is Martin-Löf random relative to `p` iff no Martin-Löf sequential test `V`
for `p` has `criticalLevel V (prefixWord z n) → ∞`. -/
def IsMLRandomRel (p : List Bool → ℝ) (z : ℕ → Bool) : Prop :=
  ∀ V : Set (List Bool × ℕ), IsMLSeqTestFor p V →
    ¬ Tendsto (fun n : ℕ ↦ criticalLevel V (Computability.prefixWord z n)) atTop atTop

lemma isMLRandomRel_def (p : List Bool → ℝ) (z : ℕ → Bool) :
    IsMLRandomRel p z = (∀ V : Set (List Bool × ℕ), IsMLSeqTestFor p V →
      ¬ Tendsto (fun n : ℕ ↦ criticalLevel V (Computability.prefixWord z n)) atTop atTop) := by rfl

@[simp] lemma isMLRandomRel_iff {p : List Bool → ℝ} {z : ℕ → Bool} :
    IsMLRandomRel p z ↔ ∀ V : Set (List Bool × ℕ), IsMLSeqTestFor p V →
      ¬ Tendsto (fun n : ℕ ↦ criticalLevel V (Computability.prefixWord z n)) atTop atTop := by rfl

/-- `z : ℕ → Bool` is Martin-Löf random (with respect to the uniform distribution). -/
def IsMLRandom (z : ℕ → Bool) : Prop :=
  IsMLRandomRel uniformDistribution z

lemma isMLRandom_def (z : ℕ → Bool) :
    IsMLRandom z = IsMLRandomRel uniformDistribution z := by rfl

@[simp] lemma isMLRandom_iff {z : ℕ → Bool} :
    IsMLRandom z ↔ IsMLRandomRel uniformDistribution z := by rfl

/-- A predictor `p` is universal (weak sense, Corollary 2 of Theorem 5) iff `p` is incrementable
and `rp'(z) = ∞ → rp(z) = ∞` for every `z` and every incrementable predictor `p'`. -/
def IsUniversalPredictor (p : List Bool → ℝ) : Prop :=
  IsIncrementablePredictor p ∧
    ∀ (z : ℕ → Bool) (p' : List Bool → ℝ), IsIncrementablePredictor p' →
      seqRedundancy p' z = ⊤ → seqRedundancy p z = ⊤

lemma isUniversalPredictor_def (p : List Bool → ℝ) :
    IsUniversalPredictor p = (IsIncrementablePredictor p ∧
      ∀ (z : ℕ → Bool) (p' : List Bool → ℝ), IsIncrementablePredictor p' →
        seqRedundancy p' z = ⊤ → seqRedundancy p z = ⊤) := by rfl

@[simp] lemma isUniversalPredictor_iff {p : List Bool → ℝ} :
    IsUniversalPredictor p ↔ IsIncrementablePredictor p ∧
      ∀ (z : ℕ → Bool) (p' : List Bool → ℝ), IsIncrementablePredictor p' →
        seqRedundancy p' z = ⊤ → seqRedundancy p z = ⊤ := by rfl

/-- An optimal universal predictor (Theorem 8): an incrementable predictor `p` dominating every
incrementable predictor `p'` up to an additive constant in redundancy across all `x ∈ List Bool`.
-/
def IsOptimalUniversalPredictor (p : List Bool → ℝ) : Prop :=
  IsIncrementablePredictor p ∧
    ∀ p' : List Bool → ℝ, IsIncrementablePredictor p' →
      ∃ c : ℝ, ∀ x : List Bool,
        wordRedundancyEReal p' x ≤ wordRedundancyEReal p x + (c : EReal)

lemma isOptimalUniversalPredictor_def (p : List Bool → ℝ) :
    IsOptimalUniversalPredictor p = (IsIncrementablePredictor p ∧
      ∀ p' : List Bool → ℝ, IsIncrementablePredictor p' →
        ∃ c : ℝ, ∀ x : List Bool,
          wordRedundancyEReal p' x ≤ wordRedundancyEReal p x + (c : EReal)) := by rfl

@[simp] lemma isOptimalUniversalPredictor_iff {p : List Bool → ℝ} :
    IsOptimalUniversalPredictor p ↔ IsIncrementablePredictor p ∧
      ∀ p' : List Bool → ℝ, IsIncrementablePredictor p' →
        ∃ c : ℝ, ∀ x : List Bool,
          wordRedundancyEReal p' x ≤ wordRedundancyEReal p x + (c : EReal) := by rfl

/-! ### Section 4: Schnorr Randomness and Weak Optimality -/

/-- A growth function is a computable, nondecreasing, unbounded function `g : ℕ → ℕ`. -/
def IsGrowthFunction (g : ℕ → ℕ) : Prop :=
  Computable g ∧ Monotone g ∧ ∀ B : ℕ, ∃ n : ℕ, B ≤ g n

lemma isGrowthFunction_def (g : ℕ → ℕ) :
    IsGrowthFunction g = (Computable g ∧ Monotone g ∧ ∀ B : ℕ, ∃ n : ℕ, B ≤ g n) := by rfl

@[simp] lemma isGrowthFunction_iff {g : ℕ → ℕ} :
    IsGrowthFunction g ↔ Computable g ∧ Monotone g ∧ ∀ B : ℕ, ∃ n : ℕ, B ≤ g n := by rfl

/-- `z : ℕ → Bool` is Schnorr (S-) random relative to `p` iff there do not exist a Martin-Löf
sequential test `V` for `p`, a computable lower bound `f` of `criticalLevel V`, and a growth
function `g` with `limsup_{n → ∞} f(z(n)) / g(n) > 0`. -/
def IsSchnorrRandomRel (p : List Bool → ℝ) (z : ℕ → Bool) : Prop :=
  ¬ ∃ (V : Set (List Bool × ℕ)) (f : List Bool → ℕ) (g : ℕ → ℕ),
    IsMLSeqTestFor p V ∧ Computable f ∧ (∀ x : List Bool, f x ≤ criticalLevel V x) ∧
    IsGrowthFunction g ∧
    (0 : EReal) < limsup (fun n : ℕ ↦
      (((f (Computability.prefixWord z n) : ℝ) / (g n : ℝ)) : EReal)) atTop

lemma isSchnorrRandomRel_def (p : List Bool → ℝ) (z : ℕ → Bool) :
    IsSchnorrRandomRel p z = (¬ ∃ (V : Set (List Bool × ℕ)) (f : List Bool → ℕ) (g : ℕ → ℕ),
      IsMLSeqTestFor p V ∧ Computable f ∧ (∀ x : List Bool, f x ≤ criticalLevel V x) ∧
      IsGrowthFunction g ∧
      (0 : EReal) < limsup (fun n : ℕ ↦
        (((f (Computability.prefixWord z n) : ℝ) / (g n : ℝ)) : EReal)) atTop) := by rfl

@[simp] lemma isSchnorrRandomRel_iff {p : List Bool → ℝ} {z : ℕ → Bool} :
    IsSchnorrRandomRel p z ↔ ¬ ∃ (V : Set (List Bool × ℕ)) (f : List Bool → ℕ) (g : ℕ → ℕ),
      IsMLSeqTestFor p V ∧ Computable f ∧ (∀ x : List Bool, f x ≤ criticalLevel V x) ∧
      IsGrowthFunction g ∧
      (0 : EReal) < limsup (fun n : ℕ ↦
        (((f (Computability.prefixWord z n) : ℝ) / (g n : ℝ)) : EReal)) atTop := by rfl

/-- `z : ℕ → Bool` is Schnorr random iff `z` is Schnorr random relative to the uniform
distribution. -/
def IsSchnorrRandom (z : ℕ → Bool) : Prop :=
  IsSchnorrRandomRel uniformDistribution z

lemma isSchnorrRandom_def (z : ℕ → Bool) :
    IsSchnorrRandom z = IsSchnorrRandomRel uniformDistribution z := by rfl

@[simp] lemma isSchnorrRandom_iff {z : ℕ → Bool} :
    IsSchnorrRandom z ↔ IsSchnorrRandomRel uniformDistribution z := by rfl

/-- A recursive distribution `p` is weakly optimal for `z : ℕ → Bool` iff for every recursive
distribution `p'` and every growth function `g`,
`limsup_{n → ∞} (rp'(z(n)) - rp(z(n))) / g(n) ≤ 0`. -/
def IsWeaklyOptimalFor (p : List Bool → ℝ) (z : ℕ → Bool) : Prop :=
  IsRecursiveSeqDist p ∧
    ∀ (p' : List Bool → ℝ) (g : ℕ → ℕ), IsRecursiveSeqDist p' → IsGrowthFunction g →
      limsup (fun n : ℕ ↦
        (wordRedundancyEReal p' (Computability.prefixWord z n) -
          wordRedundancyEReal p (Computability.prefixWord z n)) /
          ((g n : ℝ) : EReal)) atTop ≤ 0

lemma isWeaklyOptimalFor_def (p : List Bool → ℝ) (z : ℕ → Bool) :
    IsWeaklyOptimalFor p z = (IsRecursiveSeqDist p ∧
      ∀ (p' : List Bool → ℝ) (g : ℕ → ℕ), IsRecursiveSeqDist p' → IsGrowthFunction g →
        limsup (fun n : ℕ ↦
          (wordRedundancyEReal p' (Computability.prefixWord z n) -
            wordRedundancyEReal p (Computability.prefixWord z n)) /
            ((g n : ℝ) : EReal)) atTop ≤ 0) :=
  by rfl

@[simp] lemma isWeaklyOptimalFor_iff {p : List Bool → ℝ} {z : ℕ → Bool} :
    IsWeaklyOptimalFor p z ↔ IsRecursiveSeqDist p ∧
      ∀ (p' : List Bool → ℝ) (g : ℕ → ℕ), IsRecursiveSeqDist p' → IsGrowthFunction g →
        limsup (fun n : ℕ ↦
          (wordRedundancyEReal p' (Computability.prefixWord z n) -
            wordRedundancyEReal p (Computability.prefixWord z n)) /
            ((g n : ℝ) : EReal)) atTop ≤ 0 :=
  by rfl

/-- `z : ℕ → Bool` is predictable iff there exist a recursive predictor `p` and a growth function
`g` such that `limsup_{n → ∞} rp(z(n)) / g(n) > 0`. -/
def IsPredictable (z : ℕ → Bool) : Prop :=
  ∃ (p : List Bool → ℝ) (g : ℕ → ℕ), IsRecursivePredictor p ∧ IsGrowthFunction g ∧
    (0 : EReal) < limsup (fun n : ℕ ↦
      wordRedundancyEReal p (Computability.prefixWord z n) / ((g n : ℝ) : EReal)) atTop

lemma isPredictable_def (z : ℕ → Bool) :
    IsPredictable z = (∃ (p : List Bool → ℝ) (g : ℕ → ℕ), IsRecursivePredictor p ∧
      IsGrowthFunction g ∧
      (0 : EReal) < limsup (fun n : ℕ ↦
        wordRedundancyEReal p (Computability.prefixWord z n) / ((g n : ℝ) : EReal)) atTop) := by rfl

@[simp] lemma isPredictable_iff {z : ℕ → Bool} :
    IsPredictable z ↔ ∃ (p : List Bool → ℝ) (g : ℕ → ℕ), IsRecursivePredictor p ∧
      IsGrowthFunction g ∧
      (0 : EReal) < limsup (fun n : ℕ ↦
        wordRedundancyEReal p (Computability.prefixWord z n) / ((g n : ℝ) : EReal)) atTop := by rfl

/-- A positive martingale `f : List Bool → ℝ` satisfying `f(x) > 0` and
`f(x) = (f(x0) + f(x1)) / 2` for all `x`. -/
def IsBinaryMartingale (f : List Bool → ℝ) : Prop :=
  (∀ x : List Bool, 0 < f x) ∧
    ∀ x : List Bool, f x = (f (x ++ [false]) + f (x ++ [true])) / 2

lemma isBinaryMartingale_def (f : List Bool → ℝ) :
    IsBinaryMartingale f = ((∀ x : List Bool, 0 < f x) ∧
      ∀ x : List Bool, f x = (f (x ++ [false]) + f (x ++ [true])) / 2) := by rfl

@[simp] lemma isBinaryMartingale_iff {f : List Bool → ℝ} :
    IsBinaryMartingale f ↔ (∀ x : List Bool, 0 < f x) ∧
      ∀ x : List Bool, f x = (f (x ++ [false]) + f (x ++ [true])) / 2 := by rfl

/-- A rational-computable distribution is a distribution `p` whose values are uniformly computable
rational numbers `q : List Bool → ℚ`. -/
def IsRationalComputableDist (p : List Bool → ℝ) : Prop :=
  IsSeqDistribution p ∧ ∃ q : List Bool → ℚ, Computable q ∧ ∀ x : List Bool, p x = (q x : ℝ)

lemma isRationalComputableDist_def (p : List Bool → ℝ) :
    IsRationalComputableDist p =
      (IsSeqDistribution p ∧
        ∃ q : List Bool → ℚ, Computable q ∧ ∀ x : List Bool, p x = (q x : ℝ)) :=
  by rfl

@[simp] lemma isRationalComputableDist_iff {p : List Bool → ℝ} :
    IsRationalComputableDist p ↔
      IsSeqDistribution p ∧ ∃ q : List Bool → ℚ, Computable q ∧ ∀ x : List Bool, p x = (q x : ℝ) :=
  by rfl

/-- Number of one-step predictions among the first `n` steps of `z` whose conditional probability
lies in `[r, s]` (Theorem 11 denominator). -/
noncomputable def condProbIntervalCount (p : List Bool → ℝ) (z : ℕ → Bool) (r s : ℝ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ w : Bool,
    if r ≤ condProb1 p (Computability.prefixWord z i) [w] ∧
        condProb1 p (Computability.prefixWord z i) [w] ≤ s then 1 else 0

lemma condProbIntervalCount_def (p : List Bool → ℝ) (z : ℕ → Bool) (r s : ℝ) (n : ℕ) :
    condProbIntervalCount p z r s n = ∑ i ∈ Finset.range n, ∑ w : Bool,
      if r ≤ condProb1 p (Computability.prefixWord z i) [w] ∧
          condProb1 p (Computability.prefixWord z i) [w] ≤ s then 1 else 0 := by rfl

/-- Number of confirmed predictions among the first `n` steps of `z` whose conditional probability
lies in `[r, s]` (Theorem 11 numerator). -/
noncomputable def confirmedCondProbCount (p : List Bool → ℝ) (z : ℕ → Bool) (r s : ℝ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n,
    if r ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
        condProb1 p (Computability.prefixWord z i) [z i] ≤ s then 1 else 0

lemma confirmedCondProbCount_def (p : List Bool → ℝ) (z : ℕ → Bool) (r s : ℝ) (n : ℕ) :
    confirmedCondProbCount p z r s n = ∑ i ∈ Finset.range n,
      if r ≤ condProb1 p (Computability.prefixWord z i) [z i] ∧
          condProb1 p (Computability.prefixWord z i) [z i] ≤ s then 1 else 0 := by rfl

/-- Proportion of confirmed predictions with conditional probabilities in `[r, s]` (Theorem 11). -/
noncomputable def confirmedCondProbRatio (p : List Bool → ℝ) (z : ℕ → Bool) (r s : ℝ) (n : ℕ) : ℝ :=
  (confirmedCondProbCount p z r s n : ℝ) / (condProbIntervalCount p z r s n : ℝ)

lemma confirmedCondProbRatio_def (p : List Bool → ℝ) (z : ℕ → Bool) (r s : ℝ) (n : ℕ) :
    confirmedCondProbRatio p z r s n =
      (confirmedCondProbCount p z r s n : ℝ) / (condProbIntervalCount p z r s n : ℝ) := by rfl

/-! ### Section 5: Solomonoff Predictors and Endless Processes -/

/-- A process (monotone partial recursive function) is a partial recursive function
`f : List Bool →. List Bool` such that `f(x) ⊑ f(xy)` whenever both are defined. -/
def IsProcess (f : List Bool →. List Bool) : Prop :=
  Partrec f ∧
    ∀ (x y u v : List Bool), u ∈ f x → v ∈ f (x ++ y) → u <+: v

lemma isProcess_def (f : List Bool →. List Bool) :
    IsProcess f = (Partrec f ∧
      ∀ (x y u v : List Bool), u ∈ f x → v ∈ f (x ++ y) → u <+: v) := by rfl

@[simp] lemma isProcess_iff {f : List Bool →. List Bool} :
    IsProcess f ↔ Partrec f ∧
      ∀ (x y u v : List Bool), u ∈ f x → v ∈ f (x ++ y) → u <+: v := by rfl

/-- `x` is an encoding of `y` relative to `f` (`f(x) ↦> y`) iff `f(x)` is defined and extends `y`,
while no proper prefix `x'` of `x` is mapped by `f` to an extension of `y`. -/
def IsProcessEncoding (f : List Bool →. List Bool) (x y : List Bool) : Prop :=
  (∃ u : List Bool, u ∈ f x ∧ y <+: u) ∧
    ∀ x' : List Bool, x' <+: x → x' ≠ x → ¬ ∃ u : List Bool, u ∈ f x' ∧ y <+: u

lemma isProcessEncoding_def (f : List Bool →. List Bool) (x y : List Bool) :
    IsProcessEncoding f x y = ((∃ u : List Bool, u ∈ f x ∧ y <+: u) ∧
      ∀ x' : List Bool, x' <+: x → x' ≠ x → ¬ ∃ u : List Bool, u ∈ f x' ∧ y <+: u) := by rfl

@[simp] lemma isProcessEncoding_iff {f : List Bool →. List Bool} {x y : List Bool} :
    IsProcessEncoding f x y ↔ (∃ u : List Bool, u ∈ f x ∧ y <+: u) ∧
      ∀ x' : List Bool, x' <+: x → x' ≠ x → ¬ ∃ u : List Bool, u ∈ f x' ∧ y <+: u := by rfl

/-- The Solomonoff predictor `p_f(y) = ∑_{f(x) ↦> y} 2 ^ (-|x|)` determined by `f`. -/
noncomputable def solomonoffPredictor (f : List Bool →. List Bool) (y : List Bool) : ℝ :=
  ∑' x : {x : List Bool // IsProcessEncoding f x y}, (2 : ℝ)⁻¹ ^ x.1.length

lemma solomonoffPredictor_def (f : List Bool →. List Bool) (y : List Bool) :
    solomonoffPredictor f y =
      ∑' x : {x : List Bool // IsProcessEncoding f x y}, (2 : ℝ)⁻¹ ^ x.1.length := by rfl

/-- `p : List Bool → ℝ` is a Solomonoff predictor iff `p = p_f` for some process `f`. -/
def IsSolomonoffPredictor (p : List Bool → ℝ) : Prop :=
  ∃ f : List Bool →. List Bool, IsProcess f ∧ p = solomonoffPredictor f

lemma isSolomonoffPredictor_def (p : List Bool → ℝ) :
    IsSolomonoffPredictor p =
      (∃ f : List Bool →. List Bool, IsProcess f ∧ p = solomonoffPredictor f) :=
  by rfl

@[simp] lemma isSolomonoffPredictor_iff {p : List Bool → ℝ} :
    IsSolomonoffPredictor p ↔
      ∃ f : List Bool →. List Bool, IsProcess f ∧ p = solomonoffPredictor f :=
  by rfl

/-- A process `f` is universal iff for every process `f'`, there exists `x : List Bool` such that
`f(x ++ y) = f'(y)` for all `y : List Bool`. -/
def IsUniversalProcess (f : List Bool →. List Bool) : Prop :=
  IsProcess f ∧
    ∀ f' : List Bool →. List Bool, IsProcess f' →
      ∃ x : List Bool, ∀ y : List Bool, f (x ++ y) = f' y

lemma isUniversalProcess_def (f : List Bool →. List Bool) :
    IsUniversalProcess f = (IsProcess f ∧
      ∀ f' : List Bool →. List Bool, IsProcess f' →
        ∃ x : List Bool, ∀ y : List Bool, f (x ++ y) = f' y) := by rfl

@[simp] lemma isUniversalProcess_iff {f : List Bool →. List Bool} :
    IsUniversalProcess f ↔ IsProcess f ∧
      ∀ f' : List Bool →. List Bool, IsProcess f' →
        ∃ x : List Bool, ∀ y : List Bool, f (x ++ y) = f' y := by rfl

/-- A binary-computable distribution (Willis 1970) is a distribution computable into dyadic
rationals `B`. -/
def IsBinaryComputableDist (p : List Bool → ℝ) : Prop :=
  IsSeqDistribution p ∧
    ∃ q : List Bool → ℚ, Computable q ∧ (∀ x : List Bool, IsDyadicRat (q x)) ∧
      ∀ x : List Bool, p x = (q x : ℝ)

lemma isBinaryComputableDist_def (p : List Bool → ℝ) :
    IsBinaryComputableDist p = (IsSeqDistribution p ∧
      ∃ q : List Bool → ℚ, Computable q ∧ (∀ x : List Bool, IsDyadicRat (q x)) ∧
        ∀ x : List Bool, p x = (q x : ℝ)) := by rfl

@[simp] lemma isBinaryComputableDist_iff {p : List Bool → ℝ} :
    IsBinaryComputableDist p ↔ IsSeqDistribution p ∧
      ∃ q : List Bool → ℚ, Computable q ∧ (∀ x : List Bool, IsDyadicRat (q x)) ∧
        ∀ x : List Bool, p x = (q x : ℝ) := by rfl

/-- A process `f` is endless iff for every `z : ℕ → Bool`, the set of outputs of `f` on prefixes
of `z` is infinite. -/
def IsEndlessProcess (f : List Bool →. List Bool) : Prop :=
  IsProcess f ∧
    ∀ z : ℕ → Bool, {u : List Bool | ∃ n : ℕ, u ∈ f (Computability.prefixWord z n)}.Infinite

lemma isEndlessProcess_def (f : List Bool →. List Bool) :
    IsEndlessProcess f = (IsProcess f ∧
      ∀ z : ℕ → Bool, {u : List Bool | ∃ n : ℕ, u ∈ f (Computability.prefixWord z n)}.Infinite) :=
  by rfl

@[simp] lemma isEndlessProcess_iff {f : List Bool →. List Bool} :
    IsEndlessProcess f ↔ IsProcess f ∧
      ∀ z : ℕ → Bool, {u : List Bool | ∃ n : ℕ, u ∈ f (Computability.prefixWord z n)}.Infinite :=
  by rfl

/-- `x` is a reduced encoding of `y` relative to `f` (`f(x) ↦>> y`) iff there exists a finite
prefix-free set `S` with `∑_{s ∈ S} 2 ^ (-|s|) = 1` such that `f(x ++ s)` is defined and extends `y`
for all `s ∈ S`, and no proper prefix of `x` has this property. -/
def IsReducedEncoding (f : List Bool →. List Bool) (x y : List Bool) : Prop :=
  (∃ S : Finset (List Bool),
      InformationTheory.IsPrefixFree (S : Set (List Bool)) ∧
      (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) = 1 ∧
      ∀ s ∈ S, ∃ u : List Bool, u ∈ f (x ++ s) ∧ y <+: u) ∧
    ∀ x' : List Bool, x' <+: x → x' ≠ x →
      ¬ ∃ S : Finset (List Bool),
        InformationTheory.IsPrefixFree (S : Set (List Bool)) ∧
        (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) = 1 ∧
        ∀ s ∈ S, ∃ u : List Bool, u ∈ f (x' ++ s) ∧ y <+: u

lemma isReducedEncoding_def (f : List Bool →. List Bool) (x y : List Bool) :
    IsReducedEncoding f x y = ((∃ S : Finset (List Bool),
        InformationTheory.IsPrefixFree (S : Set (List Bool)) ∧
        (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) = 1 ∧
        ∀ s ∈ S, ∃ u : List Bool, u ∈ f (x ++ s) ∧ y <+: u) ∧
      ∀ x' : List Bool, x' <+: x → x' ≠ x →
        ¬ ∃ S : Finset (List Bool),
          InformationTheory.IsPrefixFree (S : Set (List Bool)) ∧
          (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) = 1 ∧
          ∀ s ∈ S, ∃ u : List Bool, u ∈ f (x' ++ s) ∧ y <+: u) := by rfl

@[simp] lemma isReducedEncoding_iff {f : List Bool →. List Bool} {x y : List Bool} :
    IsReducedEncoding f x y ↔ (∃ S : Finset (List Bool),
        InformationTheory.IsPrefixFree (S : Set (List Bool)) ∧
        (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) = 1 ∧
        ∀ s ∈ S, ∃ u : List Bool, u ∈ f (x ++ s) ∧ y <+: u) ∧
      ∀ x' : List Bool, x' <+: x → x' ≠ x →
        ¬ ∃ S : Finset (List Bool),
          InformationTheory.IsPrefixFree (S : Set (List Bool)) ∧
          (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) = 1 ∧
          ∀ s ∈ S, ∃ u : List Bool, u ∈ f (x' ++ s) ∧ y <+: u := by rfl

end Papers.arxiv_2401_13066
