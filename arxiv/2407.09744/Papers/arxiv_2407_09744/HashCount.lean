module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Kuldeep S Meel, "On Lower
   Bounding Minimal Model Count", arXiv:2407.09744, https://arxiv.org/abs/2407.09744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09744.MinimalModel
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Finset.Density
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hashing-Based Minimal Model Lower Bounding (`HashCount`)

This module formalizes uniform random XOR constraints over a variable set `X` (such as an
independent support), the Markov/first-moment upper bound on surviving minimal models
(**Lemma 5**, `lemma:prob_of_each_s`), Algorithm 2 (`HashCount`), and its probabilistic
lower-bound guarantee (**Lemma 6**, `lemma:guarantee_minimum`) from Kabir and Meel,
*On Lower Bounding Minimal Model Count* (`arXiv:2407.09744`), Section 3.2 (`main.tex:434-502`)
and Appendix B (`main.tex:795-831`).

The affine hash pairwise-independence proof directly reuses
`Cslib.Probability.isPairwiseIndependentHash_affineHash` and
`Cslib.Probability.IsPairwiseIndependentHash.dens_filter_mem_image_le` from `CslibFrontier`
over `ZMod 2`.

## Main definitions

* `Papers.arxiv_2407_09744.XORConstraint`, `Papers.arxiv_2407_09744.XORConstraint.satisfies`:
  random linear XOR constraints `a₁ x₁ ⊕ ⋯ ⊕ aₖ xₖ ⊕ b = 1` over `ZMod 2` (`main.tex:221-223`).
* `Papers.arxiv_2407_09744.minModelsXOR`: `MinModels(F^s)`, the minimal models of `F`
  satisfying the first `s` XOR constraints (`main.tex:448`).
* `Papers.arxiv_2407_09744.IsIndependentSupport`: a subset `X ⊆ Var(F)` uniquely determining
  minimal models of `F` (`main.tex:443`).
* `Papers.arxiv_2407_09744.hashCountAlpha`, `Papers.arxiv_2407_09744.hashCountSearch`,
  `Papers.arxiv_2407_09744.hashCountPivot`, `Papers.arxiv_2407_09744.hashCountVal`,
  `Papers.arxiv_2407_09744.hashCountDist`: Algorithm 2 (`HashCount(F, X, δ)`,
  `main.tex:455-495`), including optional iteration-budget timeout modeling.

## Main results

* `Papers.arxiv_2407_09744.prob_single_model_satisfies_xor`: every fixed assignment satisfies
  `s` uniform random XOR constraints with probability `1 / 2^s` (`main.tex:798-799`).
* `Papers.arxiv_2407_09744.prob_minModelsXOR_nonempty_le`,
  `Papers.arxiv_2407_09744.prob_minModelsXOR_nonempty_le_sStar`: **Lemma 5**
  (`lemma:prob_of_each_s`, `main.tex:801-815`),
  `Pr[|MinModels(F^s)| ≥ 1] ≤ |MinModels(F)| / 2^s = 2^{s★} / 2^s`.
* `Papers.arxiv_2407_09744.hashCountSearch_spec`: correctness and exact pivot discovery of
  Algorithm 2's doubling-and-binary-search loop (with or without timeout).
* `Papers.arxiv_2407_09744.hashCount_lower_bound_prob`: **Lemma 6**
  (`lemma:guarantee_minimum`, `main.tex:816-831`),
  `Pr[HashCount(F, X, δ) ≤ |MinModels(F)|] ≥ 1 - δ`.
-/

public section

namespace Papers.arxiv_2407_09744

open Cslib.Logic.PL
open Cslib.Probability.PMF (uniformOfFintype)
open scoped Matrix

variable {V : Type*} [DecidableEq V]

/-! ### Independent Support and Uniform Random XOR Constraints -/

/-- A variable subset `X ⊆ Var(F)` is an independent support for minimal models of `F` when two
minimal models agreeing on `X` must be identical (`main.tex:443`). -/
def IsIndependentSupport (F : CNF V) (X : Finset V) : Prop :=
  X ⊆ F.vars.toFinset ∧ Function.Injective (fun σ : {σ // σ ∈ minModels F} ↦
    projectAssignment F X σ.1)

/-- Characterization of `IsIndependentSupport`. -/
theorem isIndependentSupport_iff {F : CNF V} {X : Finset V} :
    IsIndependentSupport F X ↔
      X ⊆ F.vars.toFinset ∧ Function.Injective (fun σ : {σ // σ ∈ minModels F} ↦
        projectAssignment F X σ.1) := by
  rfl

/-- The full variable set `Var(F)` is always an independent support. -/
theorem isIndependentSupport_vars (F : CNF V) : IsIndependentSupport F F.vars.toFinset := by
  refine ⟨Finset.Subset.rfl, fun σ₁ σ₂ h ↦ Subtype.ext ?_⟩
  simpa only [projectAssignment_self] using h

/-- Convert a Boolean truth value to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- An XOR constraint over a finite variable set `X`: a coefficient vector `a : X → ZMod 2`
together with a constant parity bit `b : ZMod 2` (`main.tex:222`). -/
abbrev XORConstraint (X : Finset V) := (X → ZMod 2) × ZMod 2

/-- Evaluate the affine parity expression `∑_{x ∈ X} a_x · σ(x) + b` in `ZMod 2`. -/
def XORConstraint.eval {X : Finset V} (q : XORConstraint X) (σ : V → Bool) : ZMod 2 :=
  (∑ x : X, q.1 x * boolToZMod2 (σ x.1)) + q.2

/-- An assignment `σ` satisfies `q = (a, b)` iff `∑_{x ∈ X} a_x · σ(x) + b = 1` in `ZMod 2`
(`main.tex:223`: `⊕ 1` holds for an even number of true variables and `⊕ 0` for an odd number). -/
def XORConstraint.satisfies {X : Finset V} (q : XORConstraint X) (σ : V → Bool) : Bool :=
  decide (q.eval σ = 1)

/-- `MinModels(F^s)` (`main.tex:448`): the minimal models of `F` satisfying the first `s`
XOR constraints among `qs : Fin K → XORConstraint X`. -/
def minModelsXOR (F : CNF V) (X : Finset V) {K : ℕ}
    (qs : Fin K → XORConstraint X) (s : ℕ) : Finset (F.vars.toFinset → Bool) :=
  (minModels F).filter fun σ ↦
    ∀ j : Fin K, j.1 < s → (qs j).satisfies (F.extendAssignment σ) = true

/-- Membership in `minModelsXOR`. -/
theorem mem_minModelsXOR_iff {F : CNF V} {X : Finset V} {K : ℕ}
    {qs : Fin K → XORConstraint X} {s : ℕ} {σ : F.vars.toFinset → Bool} :
    σ ∈ minModelsXOR F X qs s ↔
      σ ∈ minModels F ∧
        ∀ j : Fin K, j.1 < s → (qs j).satisfies (F.extendAssignment σ) = true := by
  simp [minModelsXOR]

/-- With `0` XOR constraints, `MinModels(F^0) = MinModels(F)`. -/
@[simp] theorem minModelsXOR_zero (F : CNF V) (X : Finset V) {K : ℕ}
    (qs : Fin K → XORConstraint X) :
    minModelsXOR F X qs 0 = minModels F := by
  ext σ
  simp [mem_minModelsXOR_iff]

/-- Adding more XOR constraints shrinks `MinModels(F^s)` monotonically. -/
theorem minModelsXOR_anti (F : CNF V) (X : Finset V) {K : ℕ}
    (qs : Fin K → XORConstraint X) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    minModelsXOR F X qs s₂ ⊆ minModelsXOR F X qs s₁ := by
  intro σ hσ
  rw [mem_minModelsXOR_iff] at hσ ⊢
  exact ⟨hσ.1, fun j hj ↦ hσ.2 j (lt_of_lt_of_le hj h)⟩

/-! ### Bridge to `Cslib.Probability.affineHash` and Lemma 5 (`lemma:prob_of_each_s`) -/

/-- Canonical equivalence identifying `s` XOR constraints over `X` with a seed `(A, b)` for
`Cslib.Probability.affineHash` over `ZMod 2`. -/
private def xorMatrixEquiv (X : Finset V) (s : ℕ) :
    (Fin s → XORConstraint X) ≃ Matrix (Fin s) X (ZMod 2) × (Fin s → ZMod 2) where
  toFun qs := (Matrix.of fun i x ↦ (qs i).1 x, fun i ↦ (qs i).2)
  invFun p i := (fun x ↦ p.1 i x, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq V] in
private theorem affineHash_xorMatrixEquiv_eq_ones_iff {X : Finset V} {s : ℕ}
    (qs : Fin s → XORConstraint X) (σ : V → Bool) :
    Cslib.Probability.affineHash (xorMatrixEquiv X s qs) (fun x : X ↦ boolToZMod2 (σ x.1)) =
        (fun _ ↦ (1 : ZMod 2)) ↔
      ∀ j : Fin s, (qs j).satisfies σ = true := by
  constructor
  · intro h j
    exact decide_eq_true (congrFun h j)
  · intro h
    funext j
    exact of_decide_eq_true (h j)

private theorem isPairwiseIndependentHash_xor (X : Finset V) (s : ℕ) :
    Cslib.Probability.IsPairwiseIndependentHash (fun qs : Fin s → XORConstraint X ↦
      Cslib.Probability.affineHash (xorMatrixEquiv X s qs)) :=
  (Cslib.Probability.isPairwiseIndependentHash_affineHash (F := ZMod 2) (m := Fin s)
    (n := X)).comp_seedEquiv (xorMatrixEquiv X s)

/-- Every fixed assignment `σ` satisfies `s` independent uniform random XOR constraints over `X`
with exact probability `1 / 2^s` (`main.tex:798-799`). -/
theorem prob_single_model_satisfies_xor (X : Finset V) (s : ℕ) (σ : V → Bool) :
    ((uniformOfFintype (Fin s → XORConstraint X)).toOuterMeasure
      {qs | ∀ j : Fin s, (qs j).satisfies σ = true}).toReal = 1 / (2 : ℝ) ^ s := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hh := isPairwiseIndependentHash_xor X s
  have hdens := hh.dens_filter_apply_eq (fun x : X ↦ boolToZMod2 (σ x.1)) (fun _ ↦ (1 : ZMod 2))
  have hfilt : (Finset.univ.filter fun qs : Fin s → XORConstraint X ↦
        ∀ j : Fin s, (qs j).satisfies σ = true) =
      (Finset.univ.filter fun qs : Fin s → XORConstraint X ↦
        Cslib.Probability.affineHash (xorMatrixEquiv X s qs)
          (fun x : X ↦ boolToZMod2 (σ x.1)) = fun _ ↦ (1 : ZMod 2)) := by
    ext qs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      affineHash_xorMatrixEquiv_eq_ones_iff]
  have hcard : Fintype.card (Fin s → ZMod 2) = 2 ^ s := by
    simp [ZMod.card]
  have hcast : ((Finset.univ.filter fun qs : Fin s → XORConstraint X ↦
      Cslib.Probability.affineHash (xorMatrixEquiv X s qs)
        (fun x : X ↦ boolToZMod2 (σ x.1)) = fun _ ↦ (1 : ZMod 2)).card : ℝ) /
      (Fintype.card (Fin s → XORConstraint X) : ℝ) =
      ((Finset.dens {qs : Fin s → XORConstraint X |
        Cslib.Probability.affineHash (xorMatrixEquiv X s qs)
          (fun x : X ↦ boolToZMod2 (σ x.1)) = fun _ ↦ (1 : ZMod 2)} : ℚ≥0) : ℝ) := by
    rw [Finset.dens_eq_card_div_card]
    push_cast
    simp [Finset.card_univ]
  have hmem : (Finset.univ.filter fun qs : Fin s → XORConstraint X ↦
      qs ∈ {qs | ∀ j : Fin s, (qs j).satisfies σ = true}) =
      (Finset.univ.filter fun qs : Fin s → XORConstraint X ↦
        ∀ j : Fin s, (qs j).satisfies σ = true) := rfl
  rw [hmem, hfilt, hcast, hdens, hcard]
  push_cast
  rw [one_div]

/-- **Lemma 5 (exact `s`-constraint form)** (`lemma:prob_of_each_s`, `main.tex:801-815`):
for any `s : ℕ`, the probability that at least one minimal model of `F` satisfies `s` independent
uniform random XOR constraints over `X` is at most `|MinModels(F)| / 2^s`. -/
theorem prob_minModelsXOR_nonempty_le_exact (F : CNF V) (X : Finset V) (s : ℕ) :
    ((uniformOfFintype (Fin s → XORConstraint X)).toOuterMeasure
      {qs | 1 ≤ (minModelsXOR F X qs s).card}).toReal ≤
      ((minModels F).card : ℝ) / (2 : ℝ) ^ s := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let proj : (F.vars.toFinset → Bool) → (X → ZMod 2) :=
    fun σ x ↦ boolToZMod2 (F.extendAssignment σ x.1)
  let S : Finset (X → ZMod 2) := (minModels F).image proj
  have hh := isPairwiseIndependentHash_xor X s
  have hbound := hh.dens_filter_mem_image_le S (fun _ ↦ (1 : ZMod 2))
  have hfilt : (Finset.univ.filter fun qs : Fin s → XORConstraint X ↦
        qs ∈ {qs | 1 ≤ (minModelsXOR F X qs s).card}) =
      (Finset.univ.filter fun qs : Fin s → XORConstraint X ↦
        (fun _ ↦ (1 : ZMod 2)) ∈
          S.image (fun x ↦ Cslib.Probability.affineHash (xorMatrixEquiv X s qs) x)) := by
    ext qs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.Nonempty, mem_minModelsXOR_iff,
      Finset.mem_image, S]
    constructor
    · rintro ⟨σ, hσ, hsat⟩
      refine ⟨proj σ, ⟨σ, hσ, rfl⟩, ?_⟩
      exact (affineHash_xorMatrixEquiv_eq_ones_iff qs (F.extendAssignment σ)).mpr
        fun j ↦ hsat j j.2
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, heq⟩
      have hsat := (affineHash_xorMatrixEquiv_eq_ones_iff qs (F.extendAssignment σ)).mp heq
      exact ⟨σ, hσ, fun j _ ↦ hsat j⟩
  have hcardY : Fintype.card (Fin s → ZMod 2) = 2 ^ s := by
    simp [ZMod.card]
  rw [hfilt]
  have hle := NNRat.cast_le (K := ℝ).mpr hbound
  rw [hcardY] at hle
  push_cast at hle
  refine hle.trans ?_
  have hScard : (S.card : ℝ) ≤ ((minModels F).card : ℝ) :=
    Nat.cast_le.mpr Finset.card_image_le
  exact div_le_div_of_nonneg_right hScard (by positivity)

/-- Marginal equivalence: pulling back an event depending only on the first `s ≤ K` XOR
constraints preserves uniform probability. -/
private theorem toOuterMeasure_prefix_eq {X : Finset V} {s K : ℕ} (hs : s ≤ K)
    (E : Set (Fin s → XORConstraint X)) :
    (uniformOfFintype (Fin K → XORConstraint X)).toOuterMeasure
        {qs | (fun j : Fin s ↦ qs (Fin.castLE hs j)) ∈ E} =
      (uniformOfFintype (Fin s → XORConstraint X)).toOuterMeasure E := by
  have hmap : (uniformOfFintype (Fin K → XORConstraint X)).map
      (fun qs (j : Fin s) ↦ qs (Fin.castLE hs j)) =
      uniformOfFintype (Fin s → XORConstraint X) :=
    Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding (Fin.castLEEmb hs)
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  rfl

/-- **Lemma 5 (prefix form on the shared probability space)** (`lemma:prob_of_each_s`,
`main.tex:801-815`): on the shared sample space of `K` uniform random XOR constraints, for any
`s ≤ K`, `Pr[|MinModels(F^s)| ≥ 1] ≤ |MinModels(F)| / 2^s`. -/
theorem prob_minModelsXOR_nonempty_le (F : CNF V) (X : Finset V) {s K : ℕ} (hs : s ≤ K) :
    ((uniformOfFintype (Fin K → XORConstraint X)).toOuterMeasure
      {qs | 1 ≤ (minModelsXOR F X qs s).card}).toReal ≤
      ((minModels F).card : ℝ) / (2 : ℝ) ^ s := by
  have hev : ({qs : Fin K → XORConstraint X | 1 ≤ (minModelsXOR F X qs s).card} : Set _) =
      {qs | (fun j : Fin s ↦ qs (Fin.castLE hs j)) ∈
        {qs' : Fin s → XORConstraint X | 1 ≤ (minModelsXOR F X qs' s).card}} := by
    ext qs
    simp only [Set.mem_ofPred_eq]
    have hset : minModelsXOR F X qs s =
        minModelsXOR F X (fun j : Fin s ↦ qs (Fin.castLE hs j)) s := by
      ext σ
      simp only [mem_minModelsXOR_iff]
      refine and_congr_right fun _ ↦ ⟨fun h j _ ↦ h (Fin.castLE hs j) j.2, fun h j hj ↦ ?_⟩
      simpa using h ⟨j.1, hj⟩ hj
    rw [hset]
  rw [hev, toOuterMeasure_prefix_eq hs]
  exact prob_minModelsXOR_nonempty_le_exact F X s

/-- The logarithmic minimal-model count `s★ = log₂ |MinModels(F)|` (`main.tex:796`). -/
noncomputable def sStar (F : CNF V) : ℝ :=
  Real.logb 2 ((minModels F).card : ℝ)

/-- **Lemma 5 (verbatim `2^{s★} / 2^s` form)** (`lemma:prob_of_each_s`, `main.tex:801-815`):
when `F` is satisfiable (`|MinModels(F)| ≥ 1`), `Pr[|MinModels(F^s)| ≥ 1] ≤ 2^{s★} / 2^s`. -/
theorem prob_minModelsXOR_nonempty_le_sStar (F : CNF V) (X : Finset V) (hSat : F.Satisfiable)
    {s K : ℕ} (hs : s ≤ K) :
    ((uniformOfFintype (Fin K → XORConstraint X)).toOuterMeasure
      {qs | 1 ≤ (minModelsXOR F X qs s).card}).toReal ≤
      (2 : ℝ) ^ sStar F / (2 : ℝ) ^ s := by
  have hpos : (0 : ℝ) < ((minModels F).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (minModels_nonempty_iff_satisfiable.mpr hSat))
  have hpow : (2 : ℝ) ^ sStar F = ((minModels F).card : ℝ) :=
    Real.rpow_logb (by norm_num) (by norm_num) hpos
  rw [hpow]
  exact prob_minModelsXOR_nonempty_le F X hs

/-! ### Algorithm 2: `HashCount` (`main.tex:455-495`) -/

/-- Precision slack `α = -log₂(δ) + 1` of Algorithm 2 (`main.tex:458`). -/
noncomputable def hashCountAlpha (δ : ℝ) : ℝ :=
  -Real.logb 2 δ + 1

/-- Core doubling-and-binary-search `while` loop of Algorithm 2 (`HashCount`,
`main.tex:464-492`), with optional iteration budget modeling `Timeout`. -/
def hashCountLoop (n : ℕ) (P : ℕ → Bool)
    (hasMM : ℕ → Option Bool) (lo hi m mHat : ℕ) (budget : Option ℕ)
    (hlo : lo < m) (hm : m < n) (hhi : hi ≤ n) : ℕ :=
  if budget = some 0 then
    mHat
  else
    let nextBudget := budget.map (· - 1)
    if P m = true then
      let mHat' := max mHat m
      if hasMM (m + 1) = some false then
        m
      else
        let hasMM' : ℕ → Option Bool :=
          fun i ↦ if 1 ≤ i ∧ i ≤ m then some true else hasMM i
        let lo' := m
        if h2m : 2 * m < n then
          hashCountLoop n P hasMM' lo' hi (2 * m) mHat' nextBudget (by omega) h2m hhi
        else if hhi2 : m + 2 ≤ hi then
          hashCountLoop n P hasMM' lo' hi ((hi + m) / 2) mHat' nextBudget
            (by omega) (by omega) hhi
        else
          m
    else
      if hasMM (m - 1) = some true then
        m - 1
      else
        let hasMM' : ℕ → Option Bool :=
          fun i ↦ if m ≤ i ∧ i ≤ n - 1 then some false else hasMM i
        let hi' := m
        if hlo2 : lo + 2 ≤ m then
          hashCountLoop n P hasMM' lo hi' ((lo + m) / 2) mHat nextBudget
            (by omega) (by omega) (by omega)
        else
          m - 1
termination_by (n - lo, m)

/-- Algorithm 2's pivot search (`main.tex:460-492`) over `n = |X|` and query oracle `P m`
(returning `true` iff `MinModels(F^m)` is nonempty). -/
def hashCountSearch (n : ℕ) (P : ℕ → Bool) (budget : Option ℕ := none) : ℕ :=
  if h2 : 2 ≤ n then
    let hasMM₀ : ℕ → Option Bool := fun i ↦
      if i = 0 then some true else if i = n then some false else none
    hashCountLoop n P hasMM₀ 0 n 1 0 budget (by omega) (by omega) le_rfl
  else
    0

/-- Loop invariant for `hashCountLoop` on an antitone Boolean predicate `P` with `P 0 = true` and
`P n = false`. -/
private structure LoopInv (n : ℕ) (P : ℕ → Bool) (hasMM : ℕ → Option Bool)
    (lo hi mHat : ℕ) : Prop where
  pLo : P lo = true
  pHi : P hi = false
  pMHat : P mHat = true
  mHatLt : mHat < n
  loTrue : ∀ i, i ≤ lo → hasMM i = some true
  hiFalse : ∀ i, hi ≤ i → i ≤ n → hasMM i = some false
  soundTrue : ∀ i, i ≤ n → hasMM i = some true → P i = true
  soundFalse : ∀ i, i ≤ n → hasMM i = some false → P i = false

private theorem hashCountLoop_spec (n : ℕ) (P : ℕ → Bool)
    (hanti : ∀ a b, a ≤ b → P b = true → P a = true)
    (hasMM : ℕ → Option Bool) (lo hi m mHat : ℕ) (budget : Option ℕ)
    (hlo : lo < m) (hm : m < n) (hhi : hi ≤ n)
    (hInv : LoopInv n P hasMM lo hi mHat) :
    let r := hashCountLoop n P hasMM lo hi m mHat budget hlo hm hhi
    r < n ∧ P r = true ∧ (budget = none → P (r + 1) = false) := by
  let R : ℕ × ℕ → ℕ × ℕ → Prop := Prod.Lex (· < ·) (· < ·)
  have hwf : WellFounded R := WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  suffices ∀ p : ℕ × ℕ, ∀ (hasMM : ℕ → Option Bool) (lo hi m mHat : ℕ) (budget : Option ℕ)
      (hlo : lo < m) (hm : m < n) (hhi : hi ≤ n),
      p = (n - lo, m) → LoopInv n P hasMM lo hi mHat →
      let r := hashCountLoop n P hasMM lo hi m mHat budget hlo hm hhi
      r < n ∧ P r = true ∧ (budget = none → P (r + 1) = false) from
    this (n - lo, m) hasMM lo hi m mHat budget hlo hm hhi rfl hInv
  intro p
  induction p using hwf.induction with
  | h p ih =>
    intro hasMM lo hi m mHat budget hlo hm hhi hp hInv
    rw [hashCountLoop.eq_def]
    by_cases hzero : budget = some 0
    · simp only [hzero, ↓reduceIte]
      exact ⟨hInv.mHatLt, hInv.pMHat, fun hnone ↦ nomatch hnone⟩
    · simp only [hzero, ↓reduceIte]
      by_cases hPm : P m = true
      · simp only [hPm, ↓reduceIte]
        by_cases hstop : hasMM (m + 1) = some false
        · simp only [hstop, ↓reduceIte]
          exact ⟨hm, hPm, fun _ ↦ hInv.soundFalse (m + 1) (by omega) hstop⟩
        · simp only [hstop, ↓reduceIte]
          have hltHi : m < hi := by
            by_contra hge
            have := hanti hi m (by omega) hPm
            exact Bool.false_ne_true (hInv.pHi.symm.trans this)
          have hhi2 : m + 2 ≤ hi := by
            by_contra hlt2
            have hge1 : hi ≤ m + 1 := by omega
            exact hstop (hInv.hiFalse (m + 1) hge1 (by omega))
          have hInv' : LoopInv n P
              (fun i ↦ if 1 ≤ i ∧ i ≤ m then some true else hasMM i) m hi (max mHat m) :=
            { pLo := hPm
              pHi := hInv.pHi
              pMHat := by
                rcases le_total mHat m with hle | hle
                · rw [max_eq_right hle]; exact hPm
                · rw [max_eq_left hle]; exact hInv.pMHat
              mHatLt := max_lt hInv.mHatLt hm
              loTrue := fun i hiLe ↦ by
                by_cases hi0 : i = 0
                · rw [hi0]; simp [hInv.loTrue 0 (Nat.zero_le _)]
                · have h1 : 1 ≤ i ∧ i ≤ m := ⟨by omega, hiLe⟩
                  simp [h1]
              hiFalse := fun i hhiI hiN ↦ by
                have hnot : ¬ (1 ≤ i ∧ i ≤ m) := by omega
                simp [hnot, hInv.hiFalse i hhiI hiN]
              soundTrue := fun i hiN hval ↦ by
                by_cases h1 : 1 ≤ i ∧ i ≤ m
                · exact hanti i m h1.2 hPm
                · simp only [h1, ↓reduceIte] at hval
                  exact hInv.soundTrue i hiN hval
              soundFalse := fun i hiN hval ↦ by
                by_cases h1 : 1 ≤ i ∧ i ≤ m
                · simp [h1] at hval
                · simp only [h1, ↓reduceIte] at hval
                  exact hInv.soundFalse i hiN hval }
          by_cases h2m : 2 * m < n
          · simp only [h2m, ↓reduceDIte]
            have hrel : R (n - m, 2 * m) p := by
              rw [hp]; exact Prod.Lex.left _ _ (by omega)
            have hrec := ih _ hrel _ _ _ _ _ (budget.map (· - 1)) (by omega) h2m hhi rfl hInv'
            exact ⟨hrec.1, hrec.2.1, fun hnone ↦ hrec.2.2 (by simp [hnone])⟩
          · simp only [h2m, hhi2, ↓reduceDIte]
            have hrel : R (n - m, (hi + m) / 2) p := by
              rw [hp]; exact Prod.Lex.left _ _ (by omega)
            have hrec := ih _ hrel _ _ _ _ _ (budget.map (· - 1)) (by omega) (by omega) hhi
              rfl hInv'
            exact ⟨hrec.1, hrec.2.1, fun hnone ↦ hrec.2.2 (by simp [hnone])⟩
      · simp only [hPm, Bool.false_eq_true, ↓reduceIte]
        by_cases hstop2 : hasMM (m - 1) = some true
        · simp only [hstop2, ↓reduceIte]
          refine ⟨by omega, hInv.soundTrue (m - 1) (by omega) hstop2, fun _ ↦ ?_⟩
          have hEq : m - 1 + 1 = m := by omega
          rw [hEq]
          exact Bool.eq_false_iff.mpr hPm
        · simp only [hstop2, ↓reduceIte]
          have hlo2 : lo + 2 ≤ m := by
            by_contra hlt2
            have hle1 : m - 1 ≤ lo := by omega
            exact hstop2 (hInv.loTrue (m - 1) hle1)
          simp only [hlo2, ↓reduceDIte]
          have hPmF : P m = false := Bool.eq_false_iff.mpr hPm
          have hInv' : LoopInv n P
              (fun i ↦ if m ≤ i ∧ i ≤ n - 1 then some false else hasMM i) lo m mHat :=
            { pLo := hInv.pLo
              pHi := hPmF
              pMHat := hInv.pMHat
              mHatLt := hInv.mHatLt
              loTrue := fun i hiLe ↦ by
                have hnot : ¬ (m ≤ i ∧ i ≤ n - 1) := by omega
                simp [hnot, hInv.loTrue i hiLe]
              hiFalse := fun i hmi hiN ↦ by
                by_cases hin : i = n
                · rw [hin]
                  have hnot : ¬ (m ≤ n ∧ n ≤ n - 1) := by omega
                  simp [hnot, hInv.hiFalse n hhi le_rfl]
                · have h1 : m ≤ i ∧ i ≤ n - 1 := ⟨hmi, by omega⟩
                  simp [h1]
              soundTrue := fun i hiN hval ↦ by
                by_cases h1 : m ≤ i ∧ i ≤ n - 1
                · simp [h1] at hval
                · simp only [h1, ↓reduceIte] at hval
                  exact hInv.soundTrue i hiN hval
              soundFalse := fun i hiN hval ↦ by
                by_cases h1 : m ≤ i ∧ i ≤ n - 1
                · exact Bool.eq_false_iff.mpr fun hPi ↦
                    Bool.false_ne_true (hPmF.symm.trans (hanti m i h1.1 hPi))
                · simp only [h1, ↓reduceIte] at hval
                  exact hInv.soundFalse i hiN hval }
          have hrel : R (n - lo, (lo + m) / 2) p := by
            rw [hp]; exact Prod.Lex.right _ (by omega)
          have hrec := ih _ hrel _ _ _ _ _ (budget.map (· - 1)) (by omega) (by omega) (by omega)
            rfl hInv'
          exact ⟨hrec.1, hrec.2.1, fun hnone ↦ hrec.2.2 (by simp [hnone])⟩

/-- Correctness of `hashCountSearch`: for any antitone Boolean predicate `P` with `P 0 = true`
and `P n = false` (`1 ≤ n`), `hashCountSearch n P budget` always returns `r < n` with
`P r = true`, and when `budget = none` (no timeout) it returns the exact transition pivot
(`P r = true` and `P (r + 1) = false`). -/
theorem hashCountSearch_spec {n : ℕ} (hn : 1 ≤ n) {P : ℕ → Bool}
    (hanti : ∀ a b, a ≤ b → P b = true → P a = true)
    (h0 : P 0 = true) (hnF : P n = false) (budget : Option ℕ) :
    let r := hashCountSearch n P budget
    r < n ∧ P r = true ∧ (budget = none → P (r + 1) = false) := by
  unfold hashCountSearch
  split_ifs with h2
  · have hInv0 : LoopInv n P
        (fun i ↦ if i = 0 then some true else if i = n then some false else none) 0 n 0 :=
      { pLo := h0
        pHi := hnF
        pMHat := h0
        mHatLt := by omega
        loTrue := fun i hi ↦ by
          have hi0 : i = 0 := by omega
          rw [hi0]
          simp
        hiFalse := fun i hni hin ↦ by
          have hinEq : i = n := by omega
          have hne0 : n ≠ 0 := by omega
          rw [hinEq]
          simp [hne0]
        soundTrue := fun i _ hval ↦ by
          by_cases h1 : i = 0
          · rw [h1]; exact h0
          · simp only [h1, ↓reduceIte] at hval
            by_cases h2' : i = n
            · simp [h2'] at hval
            · simp [h2'] at hval
        soundFalse := fun i _ hval ↦ by
          by_cases h1 : i = 0
          · simp [h1] at hval
          · simp only [h1, ↓reduceIte] at hval
            by_cases h2' : i = n
            · rw [h2']; exact hnF
            · simp [h2'] at hval }
    exact hashCountLoop_spec n P hanti _ 0 n 1 0 budget (by omega) (by omega) le_rfl hInv0
  · have hn1 : n = 1 := by omega
    subst hn1
    exact ⟨Nat.zero_lt_one, h0, fun _ ↦ hnF⟩

/-- The pivot `m★` computed by Algorithm 2 (`HashCount`) on a sampled sequence of `|X| - 1`
XOR constraints over `X`, with optional timeout step budget. -/
def hashCountPivot (F : CNF V) (X : Finset V) (budget : Option ℕ)
    (qs : Fin (X.card - 1) → XORConstraint X) : ℕ :=
  hashCountSearch X.card
    (fun m ↦ decide (m < X.card ∧ (minModelsXOR F X qs m).Nonempty)) budget

/-- For any satisfiable `F`, `hashCountPivot` always returns `m★ ≤ |X| - 1` such that
`MinModels(F^{m★})` is nonempty (even under an arbitrary timeout budget). -/
theorem hashCountPivot_spec {F : CNF V} (hSat : F.Satisfiable) (X : Finset V)
    (budget : Option ℕ) (qs : Fin (X.card - 1) → XORConstraint X) :
    hashCountPivot F X budget qs ≤ X.card - 1 ∧
      (minModelsXOR F X qs (hashCountPivot F X budget qs)).Nonempty := by
  have hnon0 : (minModels F).Nonempty := minModels_nonempty_iff_satisfiable.mpr hSat
  by_cases hX : X.card = 0
  · simp [hashCountPivot, hashCountSearch, hX, hnon0]
  · have hX1 : 1 ≤ X.card := Nat.one_le_iff_ne_zero.mpr hX
    have hXpos : 0 < X.card := Nat.pos_of_ne_zero hX
    let P : ℕ → Bool := fun m ↦ decide (m < X.card ∧ (minModelsXOR F X qs m).Nonempty)
    have hanti : ∀ a b, a ≤ b → P b = true → P a = true := by
      intro a b hab hb
      simp only [P, decide_eq_true_eq] at hb ⊢
      exact ⟨lt_of_le_of_lt hab hb.1, hb.2.mono (minModelsXOR_anti F X qs hab)⟩
    have h0 : P 0 = true := by
      simp [P, hXpos, hnon0]
    have hnF : P X.card = false := by
      simp [P]
    have hspec := hashCountSearch_spec hX1 hanti h0 hnF budget
    have hpiv : hashCountPivot F X budget qs = hashCountSearch X.card P budget := rfl
    refine ⟨by omega, ?_⟩
    have hP := hspec.2.1
    simp only [P, decide_eq_true_eq] at hP
    exact hP.2

/-- The lower-bound estimate `2^{m★ - α}` returned by Algorithm 2 (`main.tex:493`). -/
noncomputable def hashCountVal (F : CNF V) (X : Finset V) (δ : ℝ) (budget : Option ℕ)
    (qs : Fin (X.card - 1) → XORConstraint X) : ℝ :=
  (2 : ℝ) ^ ((hashCountPivot F X budget qs : ℝ) - hashCountAlpha δ)

/-- The output probability distribution of Algorithm 2 (`HashCount(F, X, δ)`). -/
noncomputable def hashCountDist (F : CNF V) (X : Finset V) (δ : ℝ)
    (budget : Option ℕ := none) : PMF ℝ :=
  (uniformOfFintype (Fin (X.card - 1) → XORConstraint X)).map (hashCountVal F X δ budget)

/-! ### Lemma 6 (`lemma:guarantee_minimum`, `main.tex:816-831`) -/

/-- Finite geometric-sum bound: `∑_{j < m} (1/2)^j ≤ 2`. -/
private theorem sum_half_pow_le_two (m : ℕ) :
    ∑ j ∈ Finset.range m, ((2 : ℝ)⁻¹) ^ j ≤ 2 := by
  have hne : (2 : ℝ)⁻¹ ≠ 1 := by norm_num
  rw [geom_sum_eq hne]
  have hnonneg : (0 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ m := by positivity
  have hrew : (((2 : ℝ)⁻¹) ^ m - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - ((2 : ℝ)⁻¹) ^ m) := by ring
  linarith

/-- **Lemma 6** (`lemma:guarantee_minimum`, `main.tex:816-831`): for any satisfiable CNF formula
`F` (standing assumption of Appendix B `s★ = log₂ |MinModels(F)|`, `main.tex:796`, and guarded
by Line 1 of `MinLB`), any variable set `X`, any confidence parameter `δ > 0`, and any optional
timeout budget `budget`, the estimate returned by `HashCount(F, X, δ)` is a lower bound on
`|MinModels(F)|` with probability at least `1 - δ`. -/
theorem hashCount_lower_bound_prob (F : CNF V) (X : Finset V) {δ : ℝ}
    (hSat : F.Satisfiable) (hδ : 0 < δ) (budget : Option ℕ := none) :
    1 - δ ≤ ((hashCountDist F X δ budget).toOuterMeasure
      {c : ℝ | c ≤ ((minModels F).card : ℝ)}).toReal := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · exact le_trans (by linarith) ENNReal.toReal_nonneg
  push Not at hδ1
  set K := X.card - 1
  let μ := uniformOfFintype (Fin K → XORConstraint X)
  let M : ℝ := ((minModels F).card : ℝ)
  have hM1 : (1 : ℝ) ≤ M :=
    Nat.one_le_cast.mpr (Finset.card_pos.mpr (minModels_nonempty_iff_satisfiable.mpr hSat))
  let Good : Set (Fin K → XORConstraint X) := {qs | hashCountVal F X δ budget qs ≤ M}
  let Bad : Set (Fin K → XORConstraint X) := Goodᶜ
  have hmap : (hashCountDist F X δ budget).toOuterMeasure {c : ℝ | c ≤ M} =
      μ.toOuterMeasure Good := by
    rw [hashCountDist, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmap]
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Good
  suffices hbad : (μ.toOuterMeasure Bad).toReal ≤ δ by linarith
  -- Collect all indices `s ∈ {1, …, K}` where `2^{s - α} > M`.
  let S : Finset ℕ := (Finset.Icc 1 K).filter fun s ↦
    M < (2 : ℝ) ^ ((s : ℝ) - hashCountAlpha δ)
  -- Step 1: Every `qs ∈ Bad` witnesses `1 ≤ |MinModels(F^s)|` for some `s ∈ S`.
  have hBadSub : (Finset.univ.filter fun qs : Fin K → XORConstraint X ↦ qs ∈ Bad) ⊆
      S.biUnion fun s ↦ Finset.univ.filter fun qs : Fin K → XORConstraint X ↦
        1 ≤ (minModelsXOR F X qs s).card := by
    intro qs hqs
    rw [Finset.mem_filter] at hqs
    have hgt : M < hashCountVal F X δ budget qs := not_le.mp hqs.2
    let s := hashCountPivot F X budget qs
    obtain ⟨hsK, hsNon⟩ := hashCountPivot_spec hSat X budget qs
    have hsPos : 1 ≤ s := by
      by_contra hs0
      have hsZero : s = 0 := by omega
      have hval0 : hashCountVal F X δ budget qs = δ / 2 := by
        simp only [hashCountVal, hashCountAlpha, show hashCountPivot F X budget qs = 0 from hsZero,
          Nat.cast_zero, zero_sub, neg_add_rev, neg_neg]
        rw [show (-1 : ℝ) + Real.logb 2 δ = Real.logb 2 δ - 1 by ring,
          Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          Real.rpow_logb (by norm_num) (by norm_num) hδ, Real.rpow_one]
      rw [hval0] at hgt
      linarith
    have hsMem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsPos, hsK⟩, hgt⟩
    exact Finset.mem_biUnion.mpr ⟨s, hsMem, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.card_pos.mpr hsNon⟩⟩
  -- Step 2: Finite union bound on uniform probabilities.
  have hunion : (μ.toOuterMeasure Bad).toReal ≤
      ∑ s ∈ S, (μ.toOuterMeasure {qs | 1 ≤ (minModelsXOR F X qs s).card}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcardLe : ((Finset.univ.filter fun qs : Fin K → XORConstraint X ↦ qs ∈ Bad).card : ℝ) ≤
        ∑ s ∈ S, ((Finset.univ.filter fun qs : Fin K → XORConstraint X ↦
          1 ≤ (minModelsXOR F X qs s).card).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hBadSub).trans Finset.card_biUnion_le
    calc ((Finset.univ.filter fun qs : Fin K → XORConstraint X ↦ qs ∈ Bad).card : ℝ) /
          (Fintype.card (Fin K → XORConstraint X) : ℝ)
        ≤ (∑ s ∈ S, ((Finset.univ.filter fun qs : Fin K → XORConstraint X ↦
            1 ≤ (minModelsXOR F X qs s).card).card : ℝ)) /
          (Fintype.card (Fin K → XORConstraint X) : ℝ) :=
          div_le_div_of_nonneg_right hcardLe (by positivity)
      _ = ∑ s ∈ S, ((Finset.univ.filter fun qs : Fin K → XORConstraint X ↦
            1 ≤ (minModelsXOR F X qs s).card).card : ℝ) /
          (Fintype.card (Fin K → XORConstraint X) : ℝ) := Finset.sum_div _ _ _
      _ = ∑ s ∈ S, (μ.toOuterMeasure {qs | 1 ≤ (minModelsXOR F X qs s).card}).toReal := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
          rfl
  -- Step 3: Apply Lemma 5 termwise.
  have hmarkov : ∑ s ∈ S, (μ.toOuterMeasure {qs | 1 ≤ (minModelsXOR F X qs s).card}).toReal ≤
      ∑ s ∈ S, M / (2 : ℝ) ^ s := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hsK : s ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
    exact prob_minModelsXOR_nonempty_le F X hsK
  -- Step 4: Bound the sum by a finite geometric series ≤ 2 * 2^{-α} = δ.
  have hgeom : ∑ s ∈ S, M / (2 : ℝ) ^ s ≤ δ := by
    by_cases hSnon : S.Nonempty
    · let s₀ := S.min' hSnon
      have hs₀Mem : s₀ ∈ S := Finset.min'_mem S hSnon
      have hs₀Gt : M < (2 : ℝ) ^ ((s₀ : ℝ) - hashCountAlpha δ) := (Finset.mem_filter.mp hs₀Mem).2
      have hSubIcc : S ⊆ Finset.Icc s₀ K := fun s hs ↦
        Finset.mem_Icc.mpr
          ⟨Finset.min'_le S s hs, (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2⟩
      have hsumIcc : ∑ s ∈ S, M / (2 : ℝ) ^ s ≤ ∑ s ∈ Finset.Icc s₀ K, M / (2 : ℝ) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hSubIcc fun _ _ _ ↦ by positivity
      have hreindex : ∑ s ∈ Finset.Icc s₀ K, M / (2 : ℝ) ^ s =
          (M / (2 : ℝ) ^ s₀) * ∑ j ∈ Finset.range (K + 1 - s₀), ((2 : ℝ)⁻¹) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun s _ ↦ s - s₀) ?_ ?_ ?_ ?_
        · intro s hs
          rw [Finset.mem_Icc] at hs
          rw [Finset.mem_range]
          omega
        · intro s₁ hs₁ s₂ hs₂ heq
          rw [Finset.mem_Icc] at hs₁ hs₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨s₀ + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s hs
          rw [Finset.mem_Icc] at hs
          have hadd : s₀ + (s - s₀) = s := by omega
          conv_lhs => rw [← hadd, pow_add]
          rw [inv_pow, ← div_eq_mul_inv, div_div]
      have hbase : M / (2 : ℝ) ^ s₀ ≤ 1 / (2 : ℝ) ^ (hashCountAlpha δ) := by
        have hrpow : (2 : ℝ) ^ ((s₀ : ℝ) - hashCountAlpha δ) =
            (2 : ℝ) ^ s₀ / (2 : ℝ) ^ (hashCountAlpha δ) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
        rw [hrpow] at hs₀Gt
        have hpos1 : (0 : ℝ) < (2 : ℝ) ^ s₀ := by positivity
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (hashCountAlpha δ) := by positivity
        rw [div_le_div_iff₀ hpos1 hpos2]
        rw [lt_div_iff₀ hpos2] at hs₀Gt
        linarith
      have htwoAlpha : (1 / (2 : ℝ) ^ (hashCountAlpha δ)) * 2 = δ := by
        have hpow : (2 : ℝ) ^ (hashCountAlpha δ) = 2 / δ := by
          unfold hashCountAlpha
          rw [show -Real.logb 2 δ + 1 = 1 - Real.logb 2 δ by ring,
            Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
            Real.rpow_logb (by norm_num) (by norm_num) hδ]
        rw [hpow]
        field_simp
      calc ∑ s ∈ S, M / (2 : ℝ) ^ s
          ≤ ∑ s ∈ Finset.Icc s₀ K, M / (2 : ℝ) ^ s := hsumIcc
        _ = (M / (2 : ℝ) ^ s₀) * ∑ j ∈ Finset.range (K + 1 - s₀), ((2 : ℝ)⁻¹) ^ j := hreindex
        _ ≤ (1 / (2 : ℝ) ^ (hashCountAlpha δ)) * 2 :=
            mul_le_mul hbase (sum_half_pow_le_two _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ = δ := htwoAlpha
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSnon, Finset.sum_empty]
      exact le_of_lt hδ
  exact hunion.trans (hmarkov.trans hgeom)

end Papers.arxiv_2407_09744
