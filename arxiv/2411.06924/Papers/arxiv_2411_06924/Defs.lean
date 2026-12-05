module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import CslibFrontier.GameTheory.FairDivision.Indivisible.NashWelfare
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and LexMin Heavy Decomposition (`arXiv:2411.06924`)

Core mathematical objects for Kurt Mehlhorn, *"Maximizing Nash Social Welfare in 2-Value
Instances: A Simpler Proof for the Half-Integer Case"* (`arXiv:2411.06924`, Sections 1–3).

Built directly on `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` and
`AdditiveValuation`, this module defines:

* `HalfIntInstance`: a 2-value indivisible-goods instance with valuations in `{1, s}` where
  `s = q + 1/2 > 1` (`q ≥ 1`).
* `HeavyAlloc`: heavy-respecting allocations of heavy goods, their directed transfer graph
  `TransferEdge`, alternating-path augmentation, lexicographically minimal (`IsLexMin`) heavy
  allocations, and the downward decomposition `setR` / `setR'` (`R_ℓ`, `R'_ℓ`).
* `lexMin_sets_properties`: Lemma at `main.tex:733` (every agent in `R_ℓ ∪ R'_ℓ` owns `ℓ` or
  `ℓ - 1` heavy goods, can reach `ℓ` via a transfer inside `R_ℓ ∪ R'_ℓ`, and all heavy goods
  assigned to `⋃_{ℓ ≥ k} (R_ℓ ∪ R'_ℓ)` must stay in that set).
* `isLexMin_iff_hasNoAugmentingPath` and `exists_isLexMin`: characterization and existence of
  LexMin heavy allocations.
* Greedy light good allocation (`greedyLightAlloc`, `IsGreedyLightExt`), the small/large bundle
  partition (`thresholdK0`, `smallAgents`, `largeAgents`), and the Phase 2 small-bundle
  optimization criteria (`IsPhase2Output`, conditions `(1)`–`(4)` of `main.tex:757–762`).
-/

public section

namespace Papers.arxiv_2411_06924

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### 1. Half-integer 2-value instances and Nash Social Welfare -/

/-- A 2-value fair-division instance with `n` agents, `m` indivisible goods, and half-integer
heavy value `s = q + 1/2 > 1` (`1 ≤ q`). Each agent `i` values good `g` at `s` when
`isHeavy i g = true` and at `1` otherwise. -/
@[ext]
structure HalfIntInstance (n m : ℕ) where
  /-- Integer floor `q = ⌊s⌋ ≥ 1` of the half-integer heavy value `s = q + 1/2`. -/
  q : ℕ
  /-- Half-integer parameter satisfies `s > 1`, i.e., `1 ≤ q`. -/
  hq : 1 ≤ q
  /-- Heavy-edge indicator: `true` iff agent `i` values good `g` at `s`. -/
  isHeavy : Fin n → Fin m → Bool
  deriving DecidableEq

namespace HalfIntInstance

variable {n m : ℕ} (I : HalfIntInstance n m)

/-- The rational heavy value `s = q + 1/2 > 1`. -/
@[expose] def heavyVal : ℚ := (I.q : ℚ) + 1 / 2

/-- The odd integer `2s = 2q + 1 ≥ 3`. -/
@[expose] def heavyDoubled : ℕ := 2 * I.q + 1

theorem heavyDoubled_eq_two_mul_add_one : I.heavyDoubled = 2 * I.q + 1 := rfl

theorem heavyDoubled_mod_two : I.heavyDoubled % 2 = 1 := by
  dsimp only [heavyDoubled]; omega

theorem three_le_heavyDoubled : 3 ≤ I.heavyDoubled := by
  have := I.hq; dsimp only [heavyDoubled]; omega

theorem heavyDoubled_pos : 0 < I.heavyDoubled := by
  have := I.three_le_heavyDoubled; omega

theorem one_lt_heavyVal : (1 : ℚ) < I.heavyVal := by
  have hq : (1 : ℚ) ≤ I.q := by exact_mod_cast I.hq
  dsimp only [heavyVal]; linarith

theorem heavyVal_pos : (0 : ℚ) < I.heavyVal :=
  lt_trans zero_lt_one I.one_lt_heavyVal

theorem two_mul_heavyVal : 2 * I.heavyVal = (I.heavyDoubled : ℚ) := by
  dsimp only [heavyVal, heavyDoubled]; push_cast; ring

/-- The nonnegative additive valuation profile `v_i(g) ∈ {1, s}` over `ℚ`. -/
@[expose] def toAdditiveValuation : AdditiveValuation n m ℚ where
  weight i g := if I.isHeavy i g then I.heavyVal else 1
  weight_nonneg i g := by
    split_ifs
    · exact I.heavyVal_pos.le
    · exact zero_le_one

/-- Good `g` is heavy if some agent values it at `s`. -/
@[expose] def IsHeavyGood (g : Fin m) : Prop :=
  ∃ i : Fin n, I.isHeavy i g = true

instance instDecidableIsHeavyGood (g : Fin m) : Decidable (I.IsHeavyGood g) :=
  inferInstanceAs (Decidable (∃ i : Fin n, I.isHeavy i g = true))

theorem isHeavyGood_iff {g : Fin m} : I.IsHeavyGood g ↔ ∃ i : Fin n, I.isHeavy i g = true :=
  Iff.rfl

/-- Good `g` is light if every agent values it at `1`. -/
@[expose] def IsLightGood (g : Fin m) : Prop :=
  ∀ i : Fin n, I.isHeavy i g = false

instance instDecidableIsLightGood (g : Fin m) : Decidable (I.IsLightGood g) :=
  inferInstanceAs (Decidable (∀ i : Fin n, I.isHeavy i g = false))

theorem isLightGood_iff_not_isHeavyGood {g : Fin m} :
    I.IsLightGood g ↔ ¬ I.IsHeavyGood g := by
  simp only [IsLightGood, IsHeavyGood, not_exists, Bool.not_eq_true]

/-- Finset of all heavy goods in `I`. -/
@[expose] def heavyGoods : Finset (Fin m) :=
  Finset.univ.filter fun g => I.IsHeavyGood g

/-- Finset of all light goods in `I`. -/
@[expose] def lightGoods : Finset (Fin m) :=
  Finset.univ.filter fun g => I.IsLightGood g

@[simp] theorem mem_heavyGoods {g : Fin m} : g ∈ I.heavyGoods ↔ I.IsHeavyGood g := by
  simp [heavyGoods]

@[simp] theorem mem_lightGoods {g : Fin m} : g ∈ I.lightGoods ↔ I.IsLightGood g := by
  simp [lightGoods]

theorem disjoint_heavyGoods_lightGoods : Disjoint I.heavyGoods I.lightGoods := by
  refine Finset.disjoint_left.2 fun g hg hl => ?_
  exact (I.isLightGood_iff_not_isHeavyGood.1 (I.mem_lightGoods.1 hl)) (I.mem_heavyGoods.1 hg)

theorem heavyGoods_union_lightGoods : I.heavyGoods ∪ I.lightGoods = Finset.univ := by
  ext g
  simp only [Finset.mem_union, mem_heavyGoods, mem_lightGoods, isLightGood_iff_not_isHeavyGood,
    Finset.mem_univ, iff_true]
  exact em (I.IsHeavyGood g)

/-- A complete allocation is heavy-respecting if every heavy good is allocated to an agent that
considers it heavy (`main.tex:700`). -/
@[expose] def IsHeavyRespecting (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧ ∀ i g, g ∈ A.bundle i → I.IsHeavyGood g → I.isHeavy i g = true

instance instDecidableIsHeavyRespecting (A : BundleAllocation n m) :
    Decidable (I.IsHeavyRespecting A) :=
  inferInstanceAs (Decidable (A.IsComplete ∧ _))

/-- Number of heavy goods owned by agent `i` in `A` (`hdeg_A(i)`). -/
@[expose] def hdeg (A : BundleAllocation n m) (i : Fin n) : ℕ :=
  (A.bundle i ∩ I.heavyGoods).card

theorem hdeg_eq_card (A : BundleAllocation n m) (i : Fin n) :
    I.hdeg A i = (A.bundle i ∩ I.heavyGoods).card := rfl

/-- Number of light goods owned by agent `i` in `A`. -/
@[expose] def ldeg (A : BundleAllocation n m) (i : Fin n) : ℕ :=
  (A.bundle i ∩ I.lightGoods).card

theorem ldeg_eq_card (A : BundleAllocation n m) (i : Fin n) :
    I.ldeg A i = (A.bundle i ∩ I.lightGoods).card := rfl

/-- Doubled bundle value `2 v_i(A_i) = (2q + 1) hdeg_A(i) + 2 ldeg_A(i)` as a natural number. -/
@[expose] def doubledVal (A : BundleAllocation n m) (i : Fin n) : ℕ :=
  I.heavyDoubled * I.hdeg A i + 2 * I.ldeg A i

theorem doubledVal_eq_mul_add (A : BundleAllocation n m) (i : Fin n) :
    I.doubledVal A i = I.heavyDoubled * I.hdeg A i + 2 * I.ldeg A i := rfl

theorem doubledVal_mod_two (A : BundleAllocation n m) (i : Fin n) :
    I.doubledVal A i % 2 = I.hdeg A i % 2 := by
  have h1 : I.doubledVal A i = I.heavyDoubled * I.hdeg A i + 2 * I.ldeg A i := rfl
  have h2 : (I.heavyDoubled * I.hdeg A i) % 2 = I.hdeg A i % 2 := by
    rw [Nat.mul_mod, I.heavyDoubled_mod_two, one_mul, Nat.mod_mod]
  omega

theorem two_mul_bundleVal_eq_doubledVal {A : BundleAllocation n m}
    (hA : I.IsHeavyRespecting A) (i : Fin n) :
    2 * I.toAdditiveValuation.bundleVal i (A.bundle i) = (I.doubledVal A i : ℚ) := by
  have hpart : A.bundle i = (A.bundle i ∩ I.heavyGoods) ∪ (A.bundle i ∩ I.lightGoods) := by
    rw [← Finset.inter_union_distrib_left, I.heavyGoods_union_lightGoods, Finset.inter_univ]
  have hdisj : Disjoint (A.bundle i ∩ I.heavyGoods) (A.bundle i ∩ I.lightGoods) :=
    I.disjoint_heavyGoods_lightGoods.mono Finset.inter_subset_right Finset.inter_subset_right
  rw [AdditiveValuation.bundleVal, hpart, Finset.sum_union hdisj, mul_add]
  have hH : ∑ g ∈ A.bundle i ∩ I.heavyGoods, I.toAdditiveValuation.weight i g =
      (I.hdeg A i : ℚ) * I.heavyVal := by
    rw [hdeg, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨hgb, hgh⟩ := Finset.mem_inter.1 hg
    simp only [toAdditiveValuation, hA.2 i g hgb (I.mem_heavyGoods.1 hgh), ↓reduceIte]
  have hL : ∑ g ∈ A.bundle i ∩ I.lightGoods, I.toAdditiveValuation.weight i g =
      (I.ldeg A i : ℚ) := by
    rw [ldeg, ← mul_one (Finset.card _ : ℚ), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨_, hgl⟩ := Finset.mem_inter.1 hg
    simp only [toAdditiveValuation, (I.mem_lightGoods.1 hgl) i, Bool.false_eq_true, ↓reduceIte]
  rw [hH, hL, doubledVal]
  have h2s := I.two_mul_heavyVal
  push_cast
  linear_combination (I.hdeg A i : ℚ) * h2s

theorem bundleVal_eq_doubledVal_div_two {A : BundleAllocation n m}
    (hA : I.IsHeavyRespecting A) (i : Fin n) :
    I.toAdditiveValuation.bundleVal i (A.bundle i) = (I.doubledVal A i : ℚ) / 2 := by
  have h := I.two_mul_bundleVal_eq_doubledVal hA i
  linarith

theorem doubledVal_ne_one (A : BundleAllocation n m) (i : Fin n) :
    I.doubledVal A i ≠ 1 := by
  have h3 := I.three_le_heavyDoubled
  dsimp only [doubledVal]
  rcases Nat.eq_zero_or_pos (I.hdeg A i) with h0 | hpos
  · rw [h0, mul_zero, zero_add]; omega
  · have : 3 ≤ I.heavyDoubled * I.hdeg A i := by nlinarith
    omega

/-- Product of all agents' bundle values `∏ i, v_i(A_i)`. -/
@[expose] def nswProduct (A : BundleAllocation n m) : ℚ :=
  ∏ i : Fin n, I.toAdditiveValuation.bundleVal i (A.bundle i)

/-- Product of doubled bundle values `∏ i, 2 v_i(A_i)` in `ℕ`. -/
@[expose] def doubledProd (A : BundleAllocation n m) : ℕ :=
  ∏ i : Fin n, I.doubledVal A i

theorem doubledProd_eq_prod (A : BundleAllocation n m) :
    I.doubledProd A = ∏ i : Fin n, I.doubledVal A i := rfl

/-- Nash Social Welfare `NSW(A) = (∏ i, v_i(A_i))^(1/n)` (`main.tex:684, 691`). -/
@[expose] noncomputable def nsw (A : BundleAllocation n m) : ℝ :=
  (I.nswProduct A : ℝ) ^ ((1 : ℝ) / n)

theorem nswProduct_nonneg (A : BundleAllocation n m) : 0 ≤ I.nswProduct A :=
  Finset.prod_nonneg fun i _ => I.toAdditiveValuation.bundleVal_nonneg i (A.bundle i)

theorem two_pow_mul_nswProduct {A : BundleAllocation n m} (hA : I.IsHeavyRespecting A) :
    (2 : ℚ) ^ n * I.nswProduct A = (I.doubledProd A : ℚ) := by
  rw [nswProduct, doubledProd, Nat.cast_prod]
  have h2 : (2 : ℚ) ^ n = ∏ _i : Fin n, (2 : ℚ) := by simp
  rw [h2, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => I.two_mul_bundleVal_eq_doubledVal hA i

theorem nswProduct_eq_nashProduct_of_pos {A : BundleAllocation n m}
    (hpos : ∀ i : Fin n, 0 < I.toAdditiveValuation.bundleVal i (A.bundle i)) :
    I.nswProduct A = I.toAdditiveValuation.nashProduct A :=
  (I.toAdditiveValuation.nashProduct_eq_prod_univ hpos).symm

theorem nsw_le_nsw_iff_doubledProd_le (hn : 0 < n) {A B : BundleAllocation n m}
    (hA : I.IsHeavyRespecting A) (hB : I.IsHeavyRespecting B) :
    I.nsw A ≤ I.nsw B ↔ I.doubledProd A ≤ I.doubledProd B := by
  have hexp : (0 : ℝ) < (1 : ℝ) / n := by positivity
  have hprod_le : (I.nswProduct A : ℝ) ≤ (I.nswProduct B : ℝ) ↔
      I.doubledProd A ≤ I.doubledProd B := by
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
    rw [Rat.cast_le, ← mul_le_mul_iff_right₀ h2pos, I.two_pow_mul_nswProduct hA,
      I.two_pow_mul_nswProduct hB, Nat.cast_le]
  rw [nsw, nsw, Real.rpow_le_rpow_iff (by exact_mod_cast I.nswProduct_nonneg A)
    (by exact_mod_cast I.nswProduct_nonneg B) hexp]
  exact hprod_le

theorem nsw_lt_nsw_iff_doubledProd_lt (hn : 0 < n) {A B : BundleAllocation n m}
    (hA : I.IsHeavyRespecting A) (hB : I.IsHeavyRespecting B) :
    I.nsw A < I.nsw B ↔ I.doubledProd A < I.doubledProd B := by
  rw [← not_le, ← not_le, I.nsw_le_nsw_iff_doubledProd_le hn hB hA]

/-- An allocation `A` is NSW-optimal among heavy-respecting complete allocations if it is
heavy-respecting and maximizes `I.nsw` (`main.tex:692, 700`). -/
@[expose] def IsNSWOptimal (A : BundleAllocation n m) : Prop :=
  I.IsHeavyRespecting A ∧ ∀ B : BundleAllocation n m, I.IsHeavyRespecting B → I.nsw B ≤ I.nsw A

/-- Heavy symmetric-difference half-size `|A^H ⊕ O^H| / 2`, counting heavy goods assigned to
different agents in `A` and `O`. -/
@[expose] def heavyDist (A O : BundleAllocation n m) : ℕ :=
  (I.heavyGoods.filter fun g => ∃ i : Fin n, g ∈ A.bundle i ∧ g ∉ O.bundle i).card

/-- `O` is an optimal allocation closest to `A` (`main.tex:773`), i.e., `O` is NSW-optimal and
minimizes `|A^H ⊕ O^H|` among all NSW-optimal allocations. -/
@[expose] def IsClosestOptimal (A O : BundleAllocation n m) : Prop :=
  I.IsNSWOptimal O ∧ ∀ O' : BundleAllocation n m, I.IsNSWOptimal O' →
    I.heavyDist A O ≤ I.heavyDist A O'

theorem sum_hdeg_eq_card_heavyGoods {A : BundleAllocation n m} (hA : A.IsComplete) :
    ∑ i : Fin n, I.hdeg A i = I.heavyGoods.card := by
  simp only [hdeg]
  rw [← Finset.card_biUnion]
  · congr 1
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and, mem_heavyGoods]
    exact ⟨fun ⟨_, _, hg⟩ => hg, fun hg => let ⟨i, hi⟩ := hA g; ⟨i, hi, hg⟩⟩
  · intro i _ j _ hij
    exact (A.pairwiseDisjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left

theorem sum_ldeg_eq_card_lightGoods {A : BundleAllocation n m} (hA : A.IsComplete) :
    ∑ i : Fin n, I.ldeg A i = I.lightGoods.card := by
  simp only [ldeg]
  rw [← Finset.card_biUnion]
  · congr 1
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and, mem_lightGoods]
    exact ⟨fun ⟨_, _, hg⟩ => hg, fun hg => let ⟨i, hi⟩ := hA g; ⟨i, hi, hg⟩⟩
  · intro i _ j _ hij
    exact (A.pairwiseDisjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left

theorem sum_doubledVal {A : BundleAllocation n m} (hA : A.IsComplete) :
    ∑ i : Fin n, I.doubledVal A i =
      I.heavyDoubled * I.heavyGoods.card + 2 * I.lightGoods.card := by
  simp only [doubledVal, Finset.sum_add_distrib, ← Finset.mul_sum,
    I.sum_hdeg_eq_card_heavyGoods hA, I.sum_ldeg_eq_card_lightGoods hA]

theorem exists_isHeavyRespecting (hn : 0 < n) :
    ∃ A : BundleAllocation n m, I.IsHeavyRespecting A := by
  classical
  let f : Fin m → Fin n := fun g =>
    if h : I.IsHeavyGood g then Classical.choose h else ⟨0, hn⟩
  refine ⟨BundleAllocation.ofAssignment f, BundleAllocation.isComplete_ofAssignment f, ?_⟩
  intro i g hgi hhg
  have hfg : f g = i := BundleAllocation.mem_ofAssignment.1 hgi
  rw [← hfg]
  simp only [f, dite_eq_left hhg]
  exact Classical.choose_spec hhg

theorem exists_isNSWOptimal (hn : 0 < n) :
    ∃ O : BundleAllocation n m, I.IsNSWOptimal O := by
  let S := (BundleAllocation.completeAllocations n m).filter fun B => I.IsHeavyRespecting B
  obtain ⟨A₀, hA₀⟩ := I.exists_isHeavyRespecting hn
  have hSne : S.Nonempty := ⟨A₀, Finset.mem_filter.2
    ⟨BundleAllocation.mem_completeAllocations_iff.2 hA₀.1, hA₀⟩⟩
  obtain ⟨O, hOS, hOmax⟩ := Finset.exists_max_image S I.doubledProd hSne
  have hOhr : I.IsHeavyRespecting O := (Finset.mem_filter.1 hOS).2
  refine ⟨O, hOhr, fun B hB => ?_⟩
  rw [I.nsw_le_nsw_iff_doubledProd_le hn hB hOhr]
  exact hOmax B (Finset.mem_filter.2 ⟨BundleAllocation.mem_completeAllocations_iff.2 hB.1, hB⟩)

theorem exists_isClosestOptimal (hn : 0 < n) (A : BundleAllocation n m) :
    ∃ O : BundleAllocation n m, I.IsClosestOptimal A O := by
  classical
  let S := (BundleAllocation.completeAllocations n m).filter fun B => I.IsNSWOptimal B
  obtain ⟨O₀, hO₀⟩ := I.exists_isNSWOptimal hn
  have hSne : S.Nonempty := ⟨O₀, Finset.mem_filter.2
    ⟨BundleAllocation.mem_completeAllocations_iff.2 hO₀.1.1, hO₀⟩⟩
  obtain ⟨O, hOS, hOmin⟩ := Finset.exists_min_image S (I.heavyDist A) hSne
  have hOopt : I.IsNSWOptimal O := (Finset.mem_filter.1 hOS).2
  refine ⟨O, hOopt, fun O' hO' => ?_⟩
  exact hOmin O' (Finset.mem_filter.2
    ⟨BundleAllocation.mem_completeAllocations_iff.2 hO'.1.1, hO'⟩)

end HalfIntInstance

/-! ### 2. Heavy allocations, alternating paths, and LexMin decomposition -/

/-- A heavy-respecting allocation of all heavy goods of `I`. -/
@[ext]
structure HeavyAlloc {n m : ℕ} (I : HalfIntInstance n m) where
  /-- Agent owning each heavy good. -/
  owner : { g : Fin m // I.IsHeavyGood g } → Fin n
  /-- Every heavy good is assigned to an agent considering it heavy. -/
  heavy_mem : ∀ g, I.isHeavy (owner g) g.1 = true
  deriving DecidableEq

namespace HeavyAlloc

variable {n m : ℕ} {I : HalfIntInstance n m}

/-- Number of heavy goods owned by agent `i` under `H`. -/
@[expose] def hdeg (H : HeavyAlloc I) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun g => H.owner g = i).card

theorem hdeg_eq_card (H : HeavyAlloc I) (i : Fin n) :
    H.hdeg i = (Finset.univ.filter fun g => H.owner g = i).card := rfl

/-- Number of heavy goods assigned to different agents in `H₁` and `H₂`. -/
@[expose] def dist (H₁ H₂ : HeavyAlloc I) : ℕ :=
  (Finset.univ.filter fun g => H₁.owner g ≠ H₂.owner g).card

theorem dist_eq_card (H₁ H₂ : HeavyAlloc I) :
    H₁.dist H₂ = (Finset.univ.filter fun g => H₁.owner g ≠ H₂.owner g).card := rfl

theorem dist_self (H : HeavyAlloc I) : H.dist H = 0 := by
  simp [dist]

theorem sum_hdeg (H : HeavyAlloc I) :
    ∑ i : Fin n, H.hdeg i = I.heavyGoods.card := by
  simp only [hdeg]
  have h1 : ∑ i : Fin n, (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
      H.owner g = i).card = Fintype.card { g : Fin m // I.IsHeavyGood g } := by
    rw [← Finset.card_biUnion]
    · rw [← Finset.card_univ]
      congr 1
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨H.owner g, rfl⟩
    · intro i _ j _ hij
      refine Finset.disjoint_left.2 fun g hi hj => hij ?_
      exact ((Finset.mem_filter.1 hi).2).symm.trans (Finset.mem_filter.1 hj).2
  rw [h1, HalfIntInstance.heavyGoods, Fintype.card_subtype]

/-- Update the owner of a single heavy good `g` to `v`. -/
@[expose] def reassign (H : HeavyAlloc I) (g : { g : Fin m // I.IsHeavyGood g }) (v : Fin n)
    (hv : I.isHeavy v g.1 = true) : HeavyAlloc I where
  owner x := if x = g then v else H.owner x
  heavy_mem x := by split_ifs with h <;> first | exact h ▸ hv | exact H.heavy_mem x

theorem reassign_owner (H : HeavyAlloc I) (g : { g : Fin m // I.IsHeavyGood g }) (v : Fin n)
    (hv : I.isHeavy v g.1 = true) (x : { g : Fin m // I.IsHeavyGood g }) :
    (H.reassign g v hv).owner x = if x = g then v else H.owner x := rfl

theorem hdeg_reassign_of_ne (H : HeavyAlloc I) (g : { g : Fin m // I.IsHeavyGood g })
    (v : Fin n) (hv : I.isHeavy v g.1 = true) (hvu : v ≠ H.owner g) :
    (H.reassign g v hv).hdeg (H.owner g) = H.hdeg (H.owner g) - 1 ∧
      (H.reassign g v hv).hdeg v = H.hdeg v + 1 ∧
      ∀ k : Fin n, k ≠ H.owner g → k ≠ v → (H.reassign g v hv).hdeg k = H.hdeg k := by
  set u := H.owner g
  have hgu : g ∈ Finset.univ.filter (fun x => H.owner x = u) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ g, rfl⟩
  have hgv : g ∉ Finset.univ.filter (fun x => H.owner x = v) := by
    simp [u, hvu.symm]
  have hset_u : Finset.univ.filter (fun x => (H.reassign g v hv).owner x = u) =
      (Finset.univ.filter (fun x => H.owner x = u)).erase g := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [reassign]
    split_ifs with hx
    · subst hx; exact ⟨fun h => absurd h hvu, fun h => absurd rfl h.1⟩
    · exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  have hset_v : Finset.univ.filter (fun x => (H.reassign g v hv).owner x = v) =
      insert g (Finset.univ.filter (fun x => H.owner x = v)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [reassign]
    split_ifs with hx
    · exact ⟨fun _ => Or.inl hx, fun _ => rfl⟩
    · exact ⟨fun h => Or.inr h, fun h => h.resolve_left hx⟩
  refine ⟨?_, ?_, fun k hku hkv => ?_⟩
  · rw [hdeg, hdeg, hset_u, Finset.card_erase_of_mem hgu]
  · rw [hdeg, hdeg, hset_v, Finset.card_insert_of_notMem hgv]
  · dsimp only [hdeg]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [reassign]
    split_ifs with hx
    · exact ⟨fun h => absurd h.symm hkv, fun h => absurd (hx ▸ h).symm hku⟩
    · rfl

/-- Directed transfer edge `u → v` in `H`: agent `u` owns a heavy good `g` that agent `v`
considers heavy. Directed paths in this graph correspond bijectively to alternating paths
starting with an `H`-edge (`main.tex:720`). -/
@[expose] def TransferEdge (H : HeavyAlloc I) (u v : Fin n) : Prop :=
  ∃ g : { g : Fin m // I.IsHeavyGood g }, H.owner g = u ∧ I.isHeavy v g.1 = true

/-- Alternating-path reachability from `u` to `v` starting with an `H`-edge. -/
@[expose] def Reachable (H : HeavyAlloc I) (u v : Fin n) : Prop :=
  Relation.ReflTransGen H.TransferEdge u v

private def IsTransferChain (H : HeavyAlloc I) : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => H.TransferEdge u v ∧ IsTransferChain H (v :: rest)

private theorem exists_nodup_chain_of_reachable (H : HeavyAlloc I) {u v : Fin n}
    (hreach : H.Reachable u v) :
    ∃ p : List (Fin n), p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧
      IsTransferChain H p := by
  have hex : ∃ p : List (Fin n), p.head? = some u ∧ p.getLast? = some v ∧ IsTransferChain H p := by
    induction hreach with
    | refl => exact ⟨[u], rfl, rfl, trivial⟩
    | @tail w v _ hedge ih =>
      obtain ⟨p, hhead, hlast, hchain⟩ := ih
      have hp_ne : p ≠ [] := by intro h; simp [h] at hhead
      refine ⟨p ++ [v], ?_, ?_, ?_⟩
      · rw [List.head?_append_of_ne_nil _ hp_ne]; exact hhead
      · simp
      · clear hhead
        induction p with
        | nil => exact absurd rfl hp_ne
        | cons a l ihl =>
          cases l with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hlast
            subst hlast
            exact ⟨hedge, trivial⟩
          | cons b rest =>
            simp only [List.cons_append]
            refine ⟨hchain.1, ihl ?_ hchain.2 (List.cons_ne_nil b rest)⟩
            simpa using hlast
  -- Pick a shortest chain; any repeated vertex can be shortcut.
  classical
  let P (k : ℕ) : Prop := ∃ p : List (Fin n), p.length = k ∧
    p.head? = some u ∧ p.getLast? = some v ∧ IsTransferChain H p
  have hP : ∃ k, P k := let ⟨p, h1, h2, h3⟩ := hex; ⟨p.length, p, rfl, h1, h2, h3⟩
  let k := Nat.find hP
  obtain ⟨p, hplen, hhead, hlast, hchain⟩ := Nat.find_spec hP
  have hmin : ∀ q : List (Fin n), q.head? = some u → q.getLast? = some v →
      IsTransferChain H q → p.length ≤ q.length := by
    intro q h1 h2 h3
    rw [hplen]
    exact Nat.find_min' hP ⟨q, rfl, h1, h2, h3⟩
  refine ⟨p, ?_, hhead, hlast, hchain⟩
  -- Prove `p.Nodup` by contradiction via shortcutting between repeated vertices.
  have hchain_append : ∀ {l₁ l₂ : List (Fin n)} {x : Fin n},
      IsTransferChain H (l₁ ++ x :: l₂) →
      IsTransferChain H (l₁ ++ [x]) ∧ IsTransferChain H (x :: l₂) := by
    intro l₁ l₂ x h
    induction l₁ with
    | nil => exact ⟨trivial, h⟩
    | cons a t ih =>
      cases t with
      | nil => exact ⟨⟨h.1, trivial⟩, h.2⟩
      | cons b s =>
        have hrec := ih h.2
        exact ⟨⟨h.1, hrec.1⟩, hrec.2⟩
  have hchain_join : ∀ {l₁ l₂ : List (Fin n)} {x : Fin n},
      IsTransferChain H (l₁ ++ [x]) → IsTransferChain H (x :: l₂) →
      IsTransferChain H (l₁ ++ x :: l₂) := by
    intro l₁ l₂ x h₁ h₂
    induction l₁ with
    | nil => exact h₂
    | cons a t ih =>
      cases t with
      | nil => exact ⟨h₁.1, h₂⟩
      | cons b s => exact ⟨h₁.1, ih h₁.2⟩
  by_contra hnot
  rw [List.nodup_iff_injective_getElem, Function.Injective] at hnot
  push Not at hnot
  obtain ⟨i, j, hij, hne⟩ := hnot
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  -- Split `p` at `i` and `j`, then shortcut to `p.take i ++ x :: p.drop (j + 1)`.
  set x := p[i]
  have hp1 : p = p.take i ++ x :: p.drop (i + 1) := by
    have hsplit := List.take_append_drop i p
    rw [List.drop_eq_getElem_cons i.2] at hsplit; exact hsplit.symm
  have hp2 : p = p.take j ++ x :: p.drop (j + 1) := by
    have hsplit := List.take_append_drop j p
    have hdrop : p.drop j = x :: p.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons j.2]; exact congrArg (· :: _) hij.symm
    rw [hdrop] at hsplit; exact hsplit.symm
  let q := p.take i ++ x :: p.drop (j + 1)
  have hq_chain : IsTransferChain H q :=
    hchain_join (hchain_append (hp1 ▸ hchain)).1 (hchain_append (hp2 ▸ hchain)).2
  have hq_head : q.head? = some u := by
    cases hi0 : i.val with
    | zero =>
      have h0 : p[0]'(by omega) = x := by simp [x, hi0]
      have hp0 : p.head? = some (p[0]'(by omega)) := List.head?_eq_getElem? ▸ by
        simp [List.getElem?_eq_getElem (by omega : 0 < p.length)]
      simpa [q, hi0, ← h0, ← hp0] using hhead
    | succ k =>
      have hne_take : p.take i ≠ [] := by
        have hp_ne : p ≠ [] := List.ne_nil_of_length_pos (lt_of_le_of_lt (Nat.zero_le _) i.2)
        simp [List.take_eq_nil_iff, hi0, hp_ne]
      rw [List.head?_append_of_ne_nil _ hne_take]
      have h1 : (p.take i ++ x :: p.drop (i + 1)).head? = (p.take i).head? :=
        List.head?_append_of_ne_nil _ hne_take
      rw [← h1, ← hp1]; exact hhead
  have hq_last : q.getLast? = some v := by
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    have h2 : (p.take j ++ x :: p.drop (j + 1)).getLast? = (x :: p.drop (j + 1)).getLast? :=
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)
    rw [← h2, ← hp2]; exact hlast
  have hq_len : q.length < p.length := by
    simp only [q, List.length_append, List.length_cons, List.length_take, List.length_drop]
    have := i.2; have := j.2; have : i.val < j.val := hlt; omega
  exact not_lt_of_ge (hmin q hq_head hq_last hq_chain) hq_len

private theorem exists_augment_of_nodup_chain :
    ∀ (p : List (Fin n)) (H : HeavyAlloc I) (u v : Fin n),
      p.Nodup → p.head? = some u → p.getLast? = some v →
      IsTransferChain H p → u ≠ v →
      ∃ H' : HeavyAlloc I,
        H'.hdeg u + 1 = H.hdeg u ∧
        H'.hdeg v = H.hdeg v + 1 ∧
        (∀ k : Fin n, k ≠ u → k ≠ v → H'.hdeg k = H.hdeg k) ∧
        ∀ g : { g : Fin m // I.IsHeavyGood g }, H.owner g ∉ p → H'.owner g = H.owner g
  | [], _, _, _, _, hhead, _, _, _ => by simp at hhead
  | [a], _, u, v, _, hhead, hlast, _, huv => by
    simp only [List.head?_singleton, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    exact absurd (hhead.symm.trans hlast) huv
  | a :: b :: rest, H, u, v, hnodup, hhead, hlast, hchain, huv => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    obtain ⟨ha_not, hnodup_tail⟩ := List.nodup_cons.1 hnodup
    obtain ⟨⟨g, hga, hgb⟩, hchain_tail⟩ := hchain
    have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
    have hpos_a : 0 < H.hdeg a :=
      Finset.card_pos.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ g, hga⟩⟩
    cases rest with
    | nil =>
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      have hspec := H.hdeg_reassign_of_ne g b hgb (hga ▸ hab.symm)
      rw [hga] at hspec
      refine ⟨H.reassign g b hgb, by omega, hspec.2.1, hspec.2.2, fun x hx => ?_⟩
      have hxg : x ≠ g := fun h => hx (h ▸ hga ▸ List.mem_cons_self)
      simp [reassign, hxg]
    | cons c tail =>
      have hlast_tail : (b :: c :: tail).getLast? = some v := by simpa using hlast
      have hbv : b ≠ v := by
        intro hbv
        have hmem_v : v ∈ c :: tail :=
          List.mem_of_getLast? (by simpa using hlast_tail)
        exact (List.nodup_cons.1 hnodup_tail).1 (hbv ▸ hmem_v)
      obtain ⟨H₁, h1b, h1v, h1other, h1keep⟩ :=
        exists_augment_of_nodup_chain (b :: c :: tail) H b v hnodup_tail rfl hlast_tail
          hchain_tail hbv
      have hg_owner : H₁.owner g = a := by
        rw [h1keep g (hga ▸ ha_not), hga]
      have h1a : H₁.hdeg a = H.hdeg a := h1other a hab huv
      have hspec := H₁.hdeg_reassign_of_ne g b hgb (hg_owner ▸ hab.symm)
      rw [hg_owner] at hspec
      refine ⟨H₁.reassign g b hgb, ?_, ?_, ?_, ?_⟩
      · omega
      · rw [hspec.2.2 v huv.symm hbv.symm, h1v]
      · intro k hka hkv
        by_cases hkb : k = b
        · subst hkb; omega
        · rw [hspec.2.2 k hka hkb, h1other k hkb hkv]
      · intro x hx
        have hxg : x ≠ g := fun h => hx (h ▸ hga ▸ List.mem_cons_self)
        have hx_tail : H.owner x ∉ b :: c :: tail := fun hm => hx (List.mem_cons_of_mem a hm)
        simp only [reassign, hxg, ↓reduceIte, h1keep x hx_tail]

/-- Transferring a heavy good along a directed `TransferEdge` path from `u` to `v` (`u ≠ v`)
decreases `hdeg u` by `1`, increases `hdeg v` by `1`, and leaves all other heavy degrees
unchanged (`main.tex:720`). -/
theorem exists_augment_of_reachable (H : HeavyAlloc I) {u v : Fin n}
    (hreach : H.Reachable u v) (huv : u ≠ v) :
    ∃ H' : HeavyAlloc I,
      H'.hdeg u + 1 = H.hdeg u ∧
      H'.hdeg v = H.hdeg v + 1 ∧
      ∀ k : Fin n, k ≠ u → k ≠ v → H'.hdeg k = H.hdeg k := by
  obtain ⟨p, hnodup, hhead, hlast, hchain⟩ := exists_nodup_chain_of_reachable H hreach
  obtain ⟨H', h1, h2, h3, _⟩ :=
    exists_augment_of_nodup_chain p H u v hnodup hhead hlast hchain huv
  exact ⟨H', h1, h2, h3⟩

/-- Decreasing sorted list of heavy degrees `(b_n, b_{n-1}, ..., b_1)` (`main.tex:711`). -/
@[expose] def sortedDegs (H : HeavyAlloc I) : List ℕ :=
  ((List.finRange n).map H.hdeg).mergeSort (· ≥ ·)

/-- `H` is lexicographically minimal if no heavy allocation has a lexicographically smaller
decreasing degree sequence (`main.tex:711`). -/
@[expose] def IsLexMin (H : HeavyAlloc I) : Prop :=
  ∀ H' : HeavyAlloc I, ¬ List.Lex (· < ·) H'.sortedDegs H.sortedDegs

/-- No alternating path starting with an `H`-edge leads from `i` to `j` with
`hdeg j + 2 ≤ hdeg i` (`main.tex:722`). -/
@[expose] def HasNoAugmentingPath (H : HeavyAlloc I) : Prop :=
  ∀ i j : Fin n, H.hdeg j + 2 ≤ H.hdeg i → ¬ H.Reachable i j

/-- Maximum heavy degree `k̄ = b_n` among all agents (`main.tex:726`). -/
@[expose] def kbar (H : HeavyAlloc I) : ℕ :=
  Finset.univ.sup H.hdeg

theorem hdeg_le_kbar (H : HeavyAlloc I) (a : Fin n) : H.hdeg a ≤ H.kbar :=
  Finset.le_sup (f := H.hdeg) (Finset.mem_univ a)

private noncomputable def setsDown (H : HeavyAlloc I) : ℕ → Finset (Fin n)
  | 0 => ∅
  | d + 1 => by
    classical
    let ℓ := H.kbar - d
    let Rℓ := Finset.univ.filter fun a => H.hdeg a = ℓ ∧ a ∉ setsDown H d
    exact Finset.univ.filter fun a => H.hdeg a + 1 = ℓ ∧ ∃ r ∈ Rℓ, H.Reachable r a

/-- The set `R'_ℓ` of agents owning `ℓ - 1` heavy goods reachable by an alternating path
starting with an `H`-edge from `R_ℓ` (`main.tex:729`). -/
noncomputable def setR' (H : HeavyAlloc I) (ℓ : ℕ) : Finset (Fin n) :=
  if ℓ ≤ H.kbar then setsDown H (H.kbar + 1 - ℓ) else ∅

/-- The set `R_ℓ` of agents owning `ℓ` heavy goods and not in `R'_{ℓ+1}` (`main.tex:728`). -/
noncomputable def setR (H : HeavyAlloc I) (ℓ : ℕ) : Finset (Fin n) :=
  if ℓ ≤ H.kbar then Finset.univ.filter fun a => H.hdeg a = ℓ ∧ a ∉ H.setR' (ℓ + 1) else ∅

theorem mem_setR_iff (H : HeavyAlloc I) {ℓ : ℕ} {a : Fin n} :
    a ∈ H.setR ℓ ↔ H.hdeg a = ℓ ∧ a ∉ H.setR' (ℓ + 1) := by
  dsimp only [setR]
  split_ifs with hle
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro heq
    exact absurd (heq ▸ H.hdeg_le_kbar a) hle

theorem mem_setR'_iff (H : HeavyAlloc I) {ℓ : ℕ} {a : Fin n} :
    a ∈ H.setR' ℓ ↔ H.hdeg a + 1 = ℓ ∧ ∃ r ∈ H.setR ℓ, H.Reachable r a := by
  dsimp only [setR']
  split_ifs with hle
  · have hsub : H.kbar + 1 - ℓ = (H.kbar - ℓ) + 1 := by omega
    rw [hsub]
    dsimp only [setsDown]
    have hkd : H.kbar - (H.kbar - ℓ) = ℓ := by omega
    rw [hkd]
    have hprev : setsDown H (H.kbar - ℓ) = H.setR' (ℓ + 1) := by
      dsimp only [setR']
      split_ifs with h1
      · congr 1; omega
      · have h0 : H.kbar - ℓ = 0 := by omega
        rw [h0]; rfl
    rw [hprev]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_setR_iff]
  · simp only [Finset.notMem_empty, false_iff, not_and, not_exists]
    intro _ r hr
    exact absurd ((H.mem_setR_iff.1 hr).1 ▸ H.hdeg_le_kbar r) hle

theorem setR'_zero (H : HeavyAlloc I) : H.setR' 0 = ∅ := by
  ext a
  simp only [mem_setR'_iff, Finset.notMem_empty, iff_false]
  omega

/-- The upper union `⋃_{ℓ ≥ k} (R_ℓ ∪ R'_ℓ)` (`main.tex:733`). -/
@[expose] noncomputable def unionGe (H : HeavyAlloc I) (k : ℕ) : Finset (Fin n) :=
  (Finset.Icc k H.kbar).biUnion fun ℓ => H.setR ℓ ∪ H.setR' ℓ

theorem mem_unionGe_iff (H : HeavyAlloc I) {k : ℕ} {a : Fin n} :
    a ∈ H.unionGe k ↔ ∃ ℓ, k ≤ ℓ ∧ a ∈ H.setR ℓ ∪ H.setR' ℓ := by
  simp only [unionGe, Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨fun ⟨ℓ, ⟨hk, _⟩, ha⟩ => ⟨ℓ, hk, ha⟩, fun ⟨ℓ, hk, ha⟩ => ⟨ℓ, ⟨hk, ?_⟩, ha⟩⟩
  rcases Finset.mem_union.1 ha with hr | hr'
  · exact (H.mem_setR_iff.1 hr).1 ▸ H.hdeg_le_kbar a
  · obtain ⟨_, r, hr, _⟩ := H.mem_setR'_iff.1 hr'
    exact (H.mem_setR_iff.1 hr).1 ▸ H.hdeg_le_kbar r

theorem mem_setR_or_setR'_succ (H : HeavyAlloc I) (a : Fin n) :
    a ∈ H.setR (H.hdeg a) ∨ a ∈ H.setR' (H.hdeg a + 1) := by
  by_cases h : a ∈ H.setR' (H.hdeg a + 1)
  · exact Or.inr h
  · exact Or.inl (H.mem_setR_iff.2 ⟨rfl, h⟩)

theorem mem_unionGe_of_le_hdeg (H : HeavyAlloc I) {k : ℕ} {a : Fin n} (h : k ≤ H.hdeg a) :
    a ∈ H.unionGe k := by
  rcases H.mem_setR_or_setR'_succ a with hR | hR'
  · exact H.mem_unionGe_iff.2 ⟨H.hdeg a, h, Finset.mem_union_left _ hR⟩
  · exact H.mem_unionGe_iff.2 ⟨H.hdeg a + 1, by omega, Finset.mem_union_right _ hR'⟩

theorem hdeg_ge_pred_of_mem_unionGe (H : HeavyAlloc I) {k : ℕ} {a : Fin n}
    (ha : a ∈ H.unionGe k) : k ≤ H.hdeg a + 1 := by
  obtain ⟨ℓ, hk, hmem⟩ := H.mem_unionGe_iff.1 ha
  rcases Finset.mem_union.1 hmem with hR | hR'
  · have := (H.mem_setR_iff.1 hR).1; omega
  · have := (H.mem_setR'_iff.1 hR').1; omega

theorem hdeg_lt_of_notMem_unionGe (H : HeavyAlloc I) {k : ℕ} {a : Fin n}
    (ha : a ∉ H.unionGe k) : H.hdeg a < k := by
  by_contra h
  exact ha (H.mem_unionGe_of_le_hdeg (not_lt.1 h))

theorem transfer_closed_unionGe (H : HeavyAlloc I) (hH : H.HasNoAugmentingPath) (k : ℕ)
    {a b : Fin n} (ha : a ∈ H.unionGe k) (hab : H.TransferEdge a b) :
    b ∈ H.unionGe k := by
  obtain ⟨ℓ, hk, hmem⟩ := H.mem_unionGe_iff.1 ha
  obtain ⟨r, hr, hreach⟩ : ∃ r ∈ H.setR ℓ, H.Reachable r b := by
    rcases Finset.mem_union.1 hmem with hR | hR'
    · exact ⟨a, hR, Relation.ReflTransGen.single hab⟩
    · obtain ⟨_, r, hr, hra⟩ := H.mem_setR'_iff.1 hR'
      exact ⟨r, hr, hra.tail hab⟩
  have hdeg_r : H.hdeg r = ℓ := (H.mem_setR_iff.1 hr).1
  by_cases hlt : H.hdeg b + 2 ≤ ℓ
  · exact absurd hreach (hH r b (by omega))
  · by_cases heq : H.hdeg b + 1 = ℓ
    · exact H.mem_unionGe_iff.2 ⟨ℓ, hk, Finset.mem_union_right _
        (H.mem_setR'_iff.2 ⟨heq, r, hr, hreach⟩)⟩
    · exact H.mem_unionGe_of_le_hdeg (by omega)

/-- **Lemma (`main.tex:733`)**: Properties of the downward decomposition `R_ℓ, R'_ℓ` of a LexMin
(no-augmenting-path) heavy allocation `H`:
1. Every agent in `R_ℓ ∪ R'_ℓ` owns either `ℓ` or `ℓ - 1` heavy goods.
2. Each agent in `R_ℓ ∪ R'_ℓ` either already owns `ℓ` heavy goods, or can obtain `ℓ` heavy goods
   via an alternating-path transfer from another agent in `R_ℓ ∪ R'_ℓ`.
3. For any `k`, every heavy good assigned by `H` to `⋃_{ℓ ≥ k} (R_ℓ ∪ R'_ℓ)` is heavy ONLY for
   agents in `⋃_{ℓ ≥ k} (R_ℓ ∪ R'_ℓ)`, and hence must be assigned to them in every heavy-respecting
   allocation `H'`. -/
theorem lexMin_sets_properties (H : HeavyAlloc I) (hH : H.HasNoAugmentingPath) :
    (∀ ℓ (a : Fin n), a ∈ H.setR ℓ ∪ H.setR' ℓ → H.hdeg a = ℓ ∨ H.hdeg a + 1 = ℓ) ∧
    (∀ ℓ (a : Fin n), a ∈ H.setR ℓ ∪ H.setR' ℓ →
      H.hdeg a = ℓ ∨ ∃ r ∈ H.setR ℓ, ∃ H' : HeavyAlloc I,
        H'.hdeg a = ℓ ∧ H'.hdeg r + 1 = ℓ ∧
        ∀ c : Fin n, c ≠ r → c ≠ a → H'.hdeg c = H.hdeg c) ∧
    (∀ k (g : { g : Fin m // I.IsHeavyGood g }),
      H.owner g ∈ H.unionGe k →
      (∀ b : Fin n, I.isHeavy b g.1 = true → b ∈ H.unionGe k) ∧
      (∀ H' : HeavyAlloc I, H'.owner g ∈ H.unionGe k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ℓ a ha
    rcases Finset.mem_union.1 ha with hR | hR'
    · exact Or.inl (H.mem_setR_iff.1 hR).1
    · exact Or.inr (H.mem_setR'_iff.1 hR').1
  · intro ℓ a ha
    rcases Finset.mem_union.1 ha with hR | hR'
    · exact Or.inl (H.mem_setR_iff.1 hR).1
    · obtain ⟨hdeg_a, r, hr, hreach⟩ := H.mem_setR'_iff.1 hR'
      have hdeg_r : H.hdeg r = ℓ := (H.mem_setR_iff.1 hr).1
      have hra : r ≠ a := by intro heq; subst heq; omega
      obtain ⟨H', h1, h2, h3⟩ := H.exists_augment_of_reachable hreach hra
      exact Or.inr ⟨r, hr, H', by omega, by omega, h3⟩
  · intro k g hg
    have h1 : ∀ b : Fin n, I.isHeavy b g.1 = true → b ∈ H.unionGe k := fun b hb =>
      H.transfer_closed_unionGe hH k hg ⟨g, rfl, hb⟩
    exact ⟨h1, fun H' => h1 (H'.owner g) (H'.heavy_mem g)⟩

/-! ### 3. Equivalence of `IsLexMin` and `HasNoAugmentingPath` -/

private theorem sortedDegs_perm (H : HeavyAlloc I) :
    H.sortedDegs.Perm ((List.finRange n).map H.hdeg) :=
  List.mergeSort_perm _ _

private theorem sortedDegs_pairwise (H : HeavyAlloc I) :
    H.sortedDegs.Pairwise (· ≥ ·) := by
  have hp := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≥ b))
    (trans := fun _ _ _ h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h2)
      (of_decide_eq_true h1)))
    (total := fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total b a)
    ((List.finRange n).map H.hdeg)
  exact hp.imp fun h => of_decide_eq_true h

private theorem count_sortedDegs (H : HeavyAlloc I) (k : ℕ) :
    H.sortedDegs.count k = (Finset.univ.filter fun i : Fin n => H.hdeg i = k).card := by
  rw [(H.sortedDegs_perm).count_eq, List.count_eq_countP, List.countP_map]
  have h1 : ((List.finRange n).countP ((fun x => x == k) ∘ H.hdeg)) =
      ((List.finRange n).filter fun i => decide (H.hdeg i = k)).length := by
    rw [List.countP_eq_length_filter]
    congr 1
  rw [h1]
  have hnodup : ((List.finRange n).filter fun i => decide (H.hdeg i = k)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext i
  simp

private theorem lex_of_sorted_ge_iff :
    ∀ {l₁ l₂ : List ℕ}, l₁.length = l₂.length →
      l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) →
      (List.Lex (· < ·) l₁ l₂ ↔
        ∃ d : ℕ, (∀ k, d < k → l₁.count k = l₂.count k) ∧ l₁.count d < l₂.count d)
  | [], [], _, _, _ => by
    simp only [List.count_nil, lt_self_iff_false, and_false, exists_false, iff_false]
    intro h; cases h
  | a :: t₁, b :: t₂, hlen, hp₁, hp₂ => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨ha_ge, hpt₁⟩ := List.pairwise_cons.1 hp₁
    obtain ⟨hb_ge, hpt₂⟩ := List.pairwise_cons.1 hp₂
    constructor
    · intro hlex
      cases hlex with
      | rel hab =>
        refine ⟨b, fun k hk => ?_, ?_⟩
        · have hk1 : k ∉ a :: t₁ := by
            simp only [List.mem_cons, not_or]
            refine ⟨by omega, fun hm => ?_⟩
            have := ha_ge k hm; omega
          have hk2 : k ∉ b :: t₂ := by
            simp only [List.mem_cons, not_or]
            refine ⟨by omega, fun hm => ?_⟩
            have := hb_ge k hm; omega
          rw [List.count_eq_zero.2 hk1, List.count_eq_zero.2 hk2]
        · have hb1 : b ∉ a :: t₁ := by
            simp only [List.mem_cons, not_or]
            refine ⟨by omega, fun hm => ?_⟩
            have := ha_ge b hm; omega
          rw [List.count_eq_zero.2 hb1, List.count_cons_self]
          omega
      | cons htail =>
        obtain ⟨d, hgt, hlt⟩ := (lex_of_sorted_ge_iff hlen hpt₁ hpt₂).1 htail
        refine ⟨d, fun k hk => ?_, ?_⟩
        · simp only [List.count_cons, hgt k hk]
        · simp only [List.count_cons]
          omega
    · rintro ⟨d, hgt, hlt⟩
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact List.Lex.rel hab
      · refine List.Lex.cons ((lex_of_sorted_ge_iff hlen hpt₁ hpt₂).2 ⟨d, fun k hk => ?_, ?_⟩)
        · have := hgt k hk
          simp only [List.count_cons] at this
          omega
        · simp only [List.count_cons] at hlt
          omega
      · exfalso
        rcases lt_trichotomy d a with hda | hdb | hlt_d
        · have ha_eq := hgt a hda
          have ha_not2 : a ∉ b :: t₂ := by
            simp only [List.mem_cons, not_or]
            refine ⟨by omega, fun hm => ?_⟩
            have := hb_ge a hm; omega
          rw [List.count_cons_self, List.count_eq_zero.2 ha_not2] at ha_eq
          omega
        · subst hdb
          have ha_not2 : d ∉ b :: t₂ := by
            simp only [List.mem_cons, not_or]
            refine ⟨by omega, fun hm => ?_⟩
            have := hb_ge d hm; omega
          rw [List.count_cons_self, List.count_eq_zero.2 ha_not2] at hlt
          omega
        · have hd_not2 : d ∉ b :: t₂ := by
            simp only [List.mem_cons, not_or]
            refine ⟨by omega, fun hm => ?_⟩
            have := hb_ge d hm; omega
          rw [List.count_eq_zero.2 hd_not2] at hlt
          omega

/-- **Characterization of LexMin heavy allocations**: a heavy allocation `H` is lexicographically
minimal iff it admits no alternating path from an agent `i` to an agent `j` with
`hdeg j + 2 ≤ hdeg i` (`main.tex:722`). -/
theorem isLexMin_iff_hasNoAugmentingPath (H : HeavyAlloc I) :
    H.IsLexMin ↔ H.HasNoAugmentingPath := by
  constructor
  · intro hlex i j hij hreach
    have hne : i ≠ j := by intro h; subst h; omega
    obtain ⟨H', h1, h2, h3⟩ := H.exists_augment_of_reachable hreach hne
    apply hlex H'
    have hlen : H'.sortedDegs.length = H.sortedDegs.length := by
      simp [H'.sortedDegs_perm.length_eq, H.sortedDegs_perm.length_eq]
    rw [lex_of_sorted_ge_iff hlen H'.sortedDegs_pairwise H.sortedDegs_pairwise]
    refine ⟨H.hdeg i, fun k hk => ?_, ?_⟩
    · rw [H'.count_sortedDegs, H.count_sortedDegs]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hai : a = i
      · subst hai; omega
      · by_cases haj : a = j
        · subst haj; omega
        · rw [h3 a hai haj]
    · rw [H'.count_sortedDegs, H.count_sortedDegs]
      refine Finset.card_lt_card ⟨?_, ?_⟩
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        by_cases hai : a = i
        · subst hai; omega
        · by_cases haj : a = j
          · subst haj; omega
          · rwa [h3 a hai haj] at ha
      · rw [Finset.not_subset]
        refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
  · intro hno H' hlt
    have hlen : H'.sortedDegs.length = H.sortedDegs.length := by
      simp [H'.sortedDegs_perm.length_eq, H.sortedDegs_perm.length_eq]
    rw [lex_of_sorted_ge_iff hlen H'.sortedDegs_pairwise H.sortedDegs_pairwise] at hlt
    obtain ⟨d, hgt, hlt_d⟩ := hlt
    simp only [count_sortedDegs] at hgt hlt_d
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0
      have hsum (K : HeavyAlloc I) (hKM : K.kbar ≤ max H.kbar H'.kbar) :
          (Finset.univ.filter fun i : Fin n => K.hdeg i = 0).card +
          ∑ k ∈ Finset.Icc 1 (max H.kbar H'.kbar),
            (Finset.univ.filter fun i : Fin n => K.hdeg i = k).card = n := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i => K.hdeg i = 0)
        simp only [Finset.card_univ, Fintype.card_fin] at htot
        have hbi : ∑ k ∈ Finset.Icc 1 (max H.kbar H'.kbar),
              (Finset.univ.filter fun i : Fin n => K.hdeg i = k).card =
            (Finset.univ.filter fun i : Fin n => ¬ K.hdeg i = 0).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Finset.mem_Icc]
            exact ⟨fun ⟨k, ⟨hk, _⟩, heq⟩ => by omega,
              fun hne => ⟨K.hdeg i, ⟨by omega, le_trans (K.hdeg_le_kbar i) hKM⟩, rfl⟩⟩
          · intro a _ b _ hab
            exact Finset.disjoint_left.2 fun i ha hb =>
              hab (((Finset.mem_filter.1 ha).2).symm.trans (Finset.mem_filter.1 hb).2)
        rw [hbi]; exact htot
      have hsumH := hsum H (le_max_left _ _)
      have hsumH' := hsum H' (le_max_right _ _)
      have hpos_eq : ∑ k ∈ Finset.Icc 1 (max H.kbar H'.kbar),
            (Finset.univ.filter fun i : Fin n => H'.hdeg i = k).card =
          ∑ k ∈ Finset.Icc 1 (max H.kbar H'.kbar),
            (Finset.univ.filter fun i : Fin n => H.hdeg i = k).card :=
        Finset.sum_congr rfl fun k hk => hgt k (Finset.mem_Icc.1 hk).1
      omega
    set S := H.unionGe d
    have hsum_le : ∑ a ∈ S, H.hdeg a ≤ ∑ a ∈ S, H'.hdeg a := by
      have hcard (K : HeavyAlloc I) :
          ∑ a ∈ S, K.hdeg a = (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
            K.owner g ∈ S).card := by
        simp only [hdeg]; rw [← Finset.card_biUnion]
        · congr 1; ext g
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨a, ha, hga⟩ => hga ▸ ha, fun hg => ⟨K.owner g, hg, rfl⟩⟩
        · intro a _ b _ hab
          exact Finset.disjoint_left.2 fun g ha hb =>
            hab (((Finset.mem_filter.1 ha).2).symm.trans (Finset.mem_filter.1 hb).2)
      rw [hcard H, hcard H']
      refine Finset.card_le_card fun g hg => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      exact ((H.lexMin_sets_properties hno).2.2 d g hg).2 H'
    have hexcess_H : ∑ a ∈ S, (H.hdeg a - (d - 1)) = ∑ a : Fin n, (H.hdeg a - (d - 1)) :=
      Finset.sum_subset (Finset.subset_univ S) fun a _ ha => by
        have := H.hdeg_lt_of_notMem_unionGe ha; omega
    have hexcess_H'_le : ∑ a ∈ S, ((H'.hdeg a : ℤ) - (d - 1)) ≤
        ∑ a : Fin n, ((H'.hdeg a - (d - 1) : ℕ) : ℤ) :=
      calc ∑ a ∈ S, ((H'.hdeg a : ℤ) - (d - 1))
          ≤ ∑ a ∈ S, ((H'.hdeg a - (d - 1) : ℕ) : ℤ) := Finset.sum_le_sum fun _ _ => by omega
        _ ≤ ∑ a : Fin n, ((H'.hdeg a - (d - 1) : ℕ) : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => by omega)
    have hexcess_H_eq : ∑ a ∈ S, ((H.hdeg a : ℤ) - (d - 1)) =
        ∑ a : Fin n, ((H.hdeg a - (d - 1) : ℕ) : ℤ) := by
      rw [← Nat.cast_sum, ← hexcess_H, Nat.cast_sum]
      exact Finset.sum_congr rfl fun a ha => by have := H.hdeg_ge_pred_of_mem_unionGe ha; omega
    let M := max H.kbar H'.kbar
    have hgroup (K : HeavyAlloc I) (hKM : K.kbar ≤ M) :
        ∑ a : Fin n, (K.hdeg a - (d - 1)) =
        ∑ k ∈ Finset.Icc d M, (k - (d - 1)) *
          (Finset.univ.filter fun a : Fin n => K.hdeg a = k).card := by
      have h1 : ∑ a : Fin n, (K.hdeg a - (d - 1)) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin n => d ≤ K.hdeg a), (K.hdeg a - (d - 1)) :=
        (Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha; omega).symm
      rw [h1]
      have hpart : Finset.univ.filter (fun a : Fin n => d ≤ K.hdeg a) =
          (Finset.Icc d M).biUnion (fun k => Finset.univ.filter fun a : Fin n => K.hdeg a = k) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
        exact ⟨fun hd => ⟨K.hdeg a, ⟨hd, le_trans (K.hdeg_le_kbar a) hKM⟩, rfl⟩,
          fun ⟨k, ⟨hd, _⟩, heq⟩ => heq ▸ hd⟩
      rw [hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.1 ha).2]),
          Finset.sum_const, smul_eq_mul, mul_comm]
      · intro a _ b _ hab
        exact Finset.disjoint_left.2 fun x hx hy =>
          hab (((Finset.mem_filter.1 hx).2).symm.trans (Finset.mem_filter.1 hy).2)
    have hstrict : ∑ a : Fin n, (H'.hdeg a - (d - 1)) < ∑ a : Fin n, (H.hdeg a - (d - 1)) := by
      rw [hgroup H' (le_max_right _ _), hgroup H (le_max_left _ _)]
      have hd_mem : d ∈ Finset.Icc d M := by
        refine Finset.mem_Icc.2 ⟨le_rfl, ?_⟩
        have hpos_d : 0 < (Finset.univ.filter fun a : Fin n => H.hdeg a = d).card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos_d
        exact le_trans ((Finset.mem_filter.1 ha).2 ▸ H.hdeg_le_kbar a) (le_max_left _ _)
      refine Finset.sum_lt_sum ?_ ⟨d, hd_mem, ?_⟩
      · intro k hk
        have hkd : d ≤ k := (Finset.mem_Icc.1 hk).1
        rcases eq_or_lt_of_le hkd with rfl | hlt_k
        · exact Nat.mul_le_mul_left _ hlt_d.le
        · rw [hgt k hlt_k]
      · have hpos1 : 0 < d - (d - 1) := by omega
        exact Nat.mul_lt_mul_of_pos_left hlt_d hpos1
    have hsum_le_int : ∑ a ∈ S, ((H.hdeg a : ℤ) - (d - 1)) ≤
        ∑ a ∈ S, ((H'.hdeg a : ℤ) - (d - 1)) := by
      simp only [Finset.sum_sub_distrib]
      have : (∑ a ∈ S, (H.hdeg a : ℤ)) ≤ ∑ a ∈ S, (H'.hdeg a : ℤ) := by exact_mod_cast hsum_le
      linarith
    have hstrict_int : (∑ a : Fin n, ((H'.hdeg a - (d - 1) : ℕ) : ℤ)) <
        ∑ a : Fin n, ((H.hdeg a - (d - 1) : ℕ) : ℤ) := by
      exact_mod_cast hstrict
    linarith

/-- Extract the heavy allocation from any heavy-respecting complete allocation. -/
noncomputable def ofBundle (A : BundleAllocation n m)
    (hA : I.IsHeavyRespecting A) : HeavyAlloc I where
  owner g := Classical.choose (hA.1 g.1)
  heavy_mem g := hA.2 _ g.1 (Classical.choose_spec (hA.1 g.1)) g.2

theorem ofBundle_owner_mem {A : BundleAllocation n m} (hA : I.IsHeavyRespecting A)
    (g : { g : Fin m // I.IsHeavyGood g }) :
    g.1 ∈ A.bundle ((ofBundle A hA).owner g) :=
  Classical.choose_spec (hA.1 g.1)

theorem ofBundle_owner_eq_iff {A : BundleAllocation n m} (hA : I.IsHeavyRespecting A)
    (g : { g : Fin m // I.IsHeavyGood g }) (i : Fin n) :
    (ofBundle A hA).owner g = i ↔ g.1 ∈ A.bundle i :=
  ⟨fun h => h ▸ ofBundle_owner_mem hA g,
    fun h => A.eq_of_mem_bundle (ofBundle_owner_mem hA g) h⟩

theorem ofBundle_hdeg {A : BundleAllocation n m} (hA : I.IsHeavyRespecting A) (i : Fin n) :
    (ofBundle A hA).hdeg i = I.hdeg A i := by
  rw [hdeg, HalfIntInstance.hdeg]
  refine Finset.card_bij (fun g _ => g.1) ?_ ?_ ?_
  · intro g hg
    refine Finset.mem_inter.2 ⟨?_, I.mem_heavyGoods.2 g.2⟩
    exact (ofBundle_owner_eq_iff hA g i).1 (Finset.mem_filter.1 hg).2
  · intro g₁ _ g₂ _ h
    exact Subtype.ext h
  · intro g hg
    obtain ⟨hgi, hgh⟩ := Finset.mem_inter.1 hg
    refine ⟨⟨g, I.mem_heavyGoods.1 hgh⟩, ?_, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (ofBundle_owner_eq_iff hA _ i).2 hgi⟩

theorem ofBundle_dist {A O : BundleAllocation n m}
    (hA : I.IsHeavyRespecting A) (hO : I.IsHeavyRespecting O) :
    (ofBundle A hA).dist (ofBundle O hO) = I.heavyDist A O := by
  rw [dist, HalfIntInstance.heavyDist]
  refine Finset.card_bij (fun g _ => g.1) ?_ ?_ ?_
  · intro g hg
    have hne : (ofBundle A hA).owner g ≠ (ofBundle O hO).owner g := (Finset.mem_filter.1 hg).2
    refine Finset.mem_filter.2 ⟨I.mem_heavyGoods.2 g.2, (ofBundle A hA).owner g,
      ofBundle_owner_mem hA g, fun hmem => hne ?_⟩
    exact ((ofBundle_owner_eq_iff hO g _).2 hmem).symm
  · intro g₁ _ g₂ _ h
    exact Subtype.ext h
  · intro g hg
    obtain ⟨hgh, i, hiA, hiO⟩ := Finset.mem_filter.1 hg
    refine ⟨⟨g, I.mem_heavyGoods.1 hgh⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun heq => ?_⟩, rfl⟩
    have h1 : (ofBundle A hA).owner ⟨g, I.mem_heavyGoods.1 hgh⟩ = i :=
      (ofBundle_owner_eq_iff hA _ i).2 hiA
    exact hiO ((ofBundle_owner_eq_iff hO _ i).1 (heq.symm.trans h1))

/-- Every half-integer instance with `0 < n` admits a LexMin heavy allocation (`main.tex:722`). -/
theorem exists_isLexMin (I : HalfIntInstance n m) (hn : 0 < n) :
    ∃ H : HeavyAlloc I, H.IsLexMin := by
  classical
  have hne_inst : Nonempty (HeavyAlloc I) := by
    obtain ⟨A, hA⟩ := I.exists_isHeavyRespecting hn
    exact ⟨ofBundle A hA⟩
  -- Minimize the quadratic potential `∑ i, (H.hdeg i)^2` over the finite type `HeavyAlloc I`.
  let pot (H : HeavyAlloc I) : ℕ := ∑ i : Fin n, H.hdeg i ^ 2
  let instFin : Fintype (HeavyAlloc I) :=
    Fintype.ofEquiv { f : { g : Fin m // I.IsHeavyGood g } → Fin n //
        ∀ g, I.isHeavy (f g) g.1 = true }
      { toFun := fun f => ⟨f.1, f.2⟩
        invFun := fun H => ⟨H.owner, H.heavy_mem⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨H, _, hHmin⟩ :=
    @Finset.exists_min_image _ _ _ (@Finset.univ _ instFin) pot
      (@Finset.univ_nonempty _ instFin hne_inst)
  refine ⟨H, (H.isLexMin_iff_hasNoAugmentingPath).2 fun i j hij hreach => ?_⟩
  have hne : i ≠ j := by intro h; subst h; omega
  obtain ⟨H', h1, h2, h3⟩ := H.exists_augment_of_reachable hreach hne
  have hle := hHmin H' (@Finset.mem_univ _ instFin H')
  have hpair (K : HeavyAlloc I) :
      pot K = K.hdeg i ^ 2 + K.hdeg j ^ 2 +
        ∑ k ∈ (Finset.univ.erase i).erase j, K.hdeg k ^ 2 := by
    dsimp only [pot]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem, add_assoc]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, H'.hdeg k ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, H.hdeg k ^ 2 :=
    Finset.sum_congr rfl fun k hk =>
      by rw [h3 k (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1 (Finset.mem_erase.1 hk).1]
  rw [hpair H, hpair H', hrest] at hle
  have hsq : H'.hdeg i ^ 2 + H'.hdeg j ^ 2 < H.hdeg i ^ 2 + H.hdeg j ^ 2 := by nlinarith
  omega

/-- Convert a `HeavyAlloc` into a partial `BundleAllocation` containing only heavy goods. -/
@[expose] def toPartialBundle (H : HeavyAlloc I) : BundleAllocation n m where
  bundle i := Finset.univ.filter fun g => ∃ hg : I.IsHeavyGood g, H.owner ⟨g, hg⟩ = i
  pairwiseDisjoint i j hij := Finset.disjoint_left.2 fun g hi hj => by
    obtain ⟨_, heqi⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨_, heqj⟩ := (Finset.mem_filter.1 hj).2
    exact hij (heqi.symm.trans heqj)

theorem mem_toPartialBundle {H : HeavyAlloc I} {i : Fin n} {g : Fin m} :
    g ∈ H.toPartialBundle.bundle i ↔ ∃ hg : I.IsHeavyGood g, H.owner ⟨g, hg⟩ = i := by
  simp [toPartialBundle]

theorem allocatedGoods_toPartialBundle (H : HeavyAlloc I) :
    H.toPartialBundle.allocatedGoods = I.heavyGoods := by
  ext g
  simp only [BundleAllocation.mem_allocatedGoods, mem_toPartialBundle,
    HalfIntInstance.mem_heavyGoods]
  exact ⟨fun ⟨_, hg, _⟩ => hg, fun hg => ⟨H.owner ⟨g, hg⟩, hg, rfl⟩⟩

theorem hdeg_toPartialBundle (H : HeavyAlloc I) (i : Fin n) :
    I.hdeg H.toPartialBundle i = H.hdeg i := by
  rw [HalfIntInstance.hdeg, hdeg]
  refine Finset.card_bij (fun g hg => ⟨g, I.mem_heavyGoods.1 (Finset.mem_inter.1 hg).2⟩)
    (fun g hg => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (mem_toPartialBundle.1 (Finset.mem_inter.1 hg).1).2⟩)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun g hg => ⟨g.1, Finset.mem_inter.2 ⟨mem_toPartialBundle.2 ⟨g.2, (Finset.mem_filter.1 hg).2⟩,
      I.mem_heavyGoods.2 g.2⟩, rfl⟩)

theorem ldeg_toPartialBundle (H : HeavyAlloc I) (i : Fin n) :
    I.ldeg H.toPartialBundle i = 0 := by
  rw [HalfIntInstance.ldeg, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro g hg
  obtain ⟨hgb, hgl⟩ := Finset.mem_inter.1 hg
  exact (I.isLightGood_iff_not_isHeavyGood.1 (I.mem_lightGoods.1 hgl))
    (mem_toPartialBundle.1 hgb).1

end HeavyAlloc

/-! ### 4. Greedy light allocation, small/large partition, and Phase 2 optimization -/

namespace HalfIntInstance

variable {n m : ℕ} (I : HalfIntInstance n m)

/-- Minimum doubled bundle value `2x` across all agents (`0 < n`). -/
@[expose] def minDoubledVal (A : BundleAllocation n m) (hn : 0 < n) : ℕ :=
  (Finset.univ.image (I.doubledVal A)).min'
    (Finset.image_nonempty.2 (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩))

theorem minDoubledVal_le (A : BundleAllocation n m) (hn : 0 < n) (i : Fin n) :
    I.minDoubledVal A hn ≤ I.doubledVal A i :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem exists_eq_minDoubledVal (A : BundleAllocation n m) (hn : 0 < n) :
    ∃ i : Fin n, I.doubledVal A i = I.minDoubledVal A hn := by
  have hmem := Finset.min'_mem (Finset.univ.image (I.doubledVal A))
    (Finset.image_nonempty.2 (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩))
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hmem
  exact ⟨i, hi⟩

/-- `B` is a greedy light extension of `H` (`main.tex:713, 746`): it is heavy-respecting, has the
same heavy allocation as `H`, and every bundle containing a light good has value at most
`x + 1` (doubled value `≤ 2x + 2`). -/
@[expose] def IsGreedyLightExt (H : HeavyAlloc I) (B : BundleAllocation n m) (hn : 0 < n) : Prop :=
  I.IsHeavyRespecting B ∧
    (∀ g : { g : Fin m // I.IsHeavyGood g }, g.1 ∈ B.bundle (H.owner g)) ∧
    ∀ i : Fin n, 0 < I.ldeg B i → I.doubledVal B i ≤ I.minDoubledVal B hn + 2

/-- Pick the minimum-index agent attaining the current minimum doubled value. -/
@[expose] def minValAgent (A : BundleAllocation n m) (hn : 0 < n) : Fin n :=
  (Finset.univ.filter fun i => I.doubledVal A i = I.minDoubledVal A hn).min' <| by
    obtain ⟨i, hi⟩ := I.exists_eq_minDoubledVal A hn
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

theorem doubledVal_minValAgent (A : BundleAllocation n m) (hn : 0 < n) :
    I.doubledVal A (I.minValAgent A hn) = I.minDoubledVal A hn := by
  dsimp only [minValAgent]
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun i => I.doubledVal A i = I.minDoubledVal A hn)
    (by
      obtain ⟨i, hi⟩ := I.exists_eq_minDoubledVal A hn
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)
  exact (Finset.mem_filter.1 hmem).2

private def greedyAddLights (I : HalfIntInstance n m) (hn : 0 < n) :
    ∀ (A : BundleAllocation n m) (ls : List (Fin m)),
      ls.Nodup → (∀ g ∈ ls, g ∉ A.allocatedGoods) → BundleAllocation n m
  | A, [], _, _ => A
  | A, g :: rest, hnd, hdisj =>
    let i := I.minValAgent A hn
    let hg : g ∉ A.allocatedGoods := hdisj g List.mem_cons_self
    let A' := A.giveGood i g hg
    greedyAddLights I hn A' rest (List.nodup_cons.1 hnd).2 fun x hx => by
      rw [BundleAllocation.allocatedGoods_giveGood]
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => (List.nodup_cons.1 hnd).1 (h ▸ hx), hdisj x (List.mem_cons_of_mem g hx)⟩

private theorem greedyAddLights_spec (I : HalfIntInstance n m) (hn : 0 < n) :
    ∀ (A : BundleAllocation n m) (ls : List (Fin m))
      (hnd : ls.Nodup) (hdisj : ∀ g ∈ ls, g ∉ A.allocatedGoods)
      (_hlight : ∀ g ∈ ls, I.IsLightGood g),
      let B := greedyAddLights I hn A ls hnd hdisj
      (∀ i, A.bundle i ⊆ B.bundle i) ∧
      (∀ i, I.hdeg B i = I.hdeg A i) ∧
      (∀ i, I.doubledVal A i ≤ I.doubledVal B i) ∧
      B.allocatedGoods = A.allocatedGoods ∪ ls.toFinset ∧
      ∀ i, I.ldeg A i < I.ldeg B i → I.doubledVal B i ≤ I.minDoubledVal B hn + 2
  | A, [], hnd, hdisj, _ => by
    refine ⟨fun _ => Finset.Subset.rfl, fun _ => rfl, fun _ => le_rfl, by simp [greedyAddLights],
      fun _ h => by simp [greedyAddLights] at h⟩
  | A, g :: rest, hnd, hdisj, hlight => by
    dsimp only [greedyAddLights]
    set i₀ := I.minValAgent A hn
    have hg_not : g ∉ A.allocatedGoods := hdisj g List.mem_cons_self
    have hg_light : I.IsLightGood g := hlight g List.mem_cons_self
    have hg_not_heavy : ¬ I.IsHeavyGood g := I.isLightGood_iff_not_isHeavyGood.1 hg_light
    set A' := A.giveGood i₀ g hg_not
    have hg_not_bundle (j : Fin n) : g ∉ A.bundle j := fun hm =>
      hg_not (BundleAllocation.mem_allocatedGoods.2 ⟨j, hm⟩)
    have hsub1 (j : Fin n) : A.bundle j ⊆ A'.bundle j := by
      by_cases hj : j = i₀
      · subst hj; rw [BundleAllocation.giveGood_bundle_self]; exact Finset.subset_insert _ _
      · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hj]
    have hhdeg1 (j : Fin n) : I.hdeg A' j = I.hdeg A j := by
      dsimp only [hdeg]
      by_cases hj : j = i₀
      · subst hj
        rw [BundleAllocation.giveGood_bundle_self]
        congr 1; ext x
        simp only [Finset.mem_inter, Finset.mem_insert, mem_heavyGoods]
        exact ⟨fun ⟨hx, hh⟩ => ⟨hx.resolve_left (fun h => hg_not_heavy (h ▸ hh)), hh⟩,
          fun ⟨hx, hh⟩ => ⟨Or.inr hx, hh⟩⟩
      · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hj]
    have hldeg1_self : I.ldeg A' i₀ = I.ldeg A i₀ + 1 := by
      dsimp only [ldeg]
      rw [BundleAllocation.giveGood_bundle_self]
      have hins : insert g (A.bundle i₀) ∩ I.lightGoods =
          insert g (A.bundle i₀ ∩ I.lightGoods) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, mem_lightGoods]
        exact ⟨fun ⟨hx, hl⟩ => hx.elim Or.inl (fun h => Or.inr ⟨h, hl⟩),
          fun hx => hx.elim (fun h => ⟨Or.inl h, h ▸ hg_light⟩)
            (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
      rw [hins, Finset.card_insert_of_notMem (fun hm => hg_not_bundle i₀ (Finset.mem_inter.1 hm).1)]
    have hldeg1_ne {j : Fin n} (hj : j ≠ i₀) : I.ldeg A' j = I.ldeg A j := by
      dsimp only [ldeg]; rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hj]
    have hdv1_self : I.doubledVal A' i₀ = I.doubledVal A i₀ + 2 := by
      dsimp only [doubledVal]; rw [hhdeg1, hldeg1_self]; omega
    have hdv1_ne {j : Fin n} (hj : j ≠ i₀) : I.doubledVal A' j = I.doubledVal A j := by
      dsimp only [doubledVal]; rw [hhdeg1, hldeg1_ne hj]
    have hdv1_le (j : Fin n) : I.doubledVal A j ≤ I.doubledVal A' j := by
      by_cases hj : j = i₀
      · subst hj; omega
      · rw [hdv1_ne hj]
    have ih := greedyAddLights_spec I hn A' rest (List.nodup_cons.1 hnd).2
      (fun x hx => by
        rw [BundleAllocation.allocatedGoods_giveGood]
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => (List.nodup_cons.1 hnd).1 (h ▸ hx), hdisj x (List.mem_cons_of_mem g hx)⟩)
      (fun x hx => hlight x (List.mem_cons_of_mem g hx))
    obtain ⟨hsub2, hhdeg2, hdv2, halloc2, hldeg2⟩ := ih
    set B := greedyAddLights I hn A' rest _ _
    have hmin_le : I.minDoubledVal A hn ≤ I.minDoubledVal B hn := by
      obtain ⟨j, hj⟩ := I.exists_eq_minDoubledVal B hn
      calc I.minDoubledVal A hn
          ≤ I.doubledVal A j := I.minDoubledVal_le A hn j
        _ ≤ I.doubledVal A' j := hdv1_le j
        _ ≤ I.doubledVal B j := hdv2 j
        _ = I.minDoubledVal B hn := hj
    refine ⟨fun j => (hsub1 j).trans (hsub2 j), fun j => (hhdeg2 j).trans (hhdeg1 j),
      fun j => (hdv1_le j).trans (hdv2 j), ?_, ?_⟩
    · rw [halloc2, BundleAllocation.allocatedGoods_giveGood]
      ext x; simp [Finset.mem_union, Finset.mem_insert, or_comm]
    · intro j hlt
      by_cases hlt2 : I.ldeg A' j < I.ldeg B j
      · exact hldeg2 j hlt2
      · have hsub_ldeg : I.ldeg A' j ≤ I.ldeg B j :=
          Finset.card_le_card (Finset.inter_subset_inter_right (hsub2 j))
        have heq_ldeg : I.ldeg B j = I.ldeg A' j := by omega
        have hji : j = i₀ := by by_contra hne; rw [hldeg1_ne hne] at heq_ldeg; omega
        subst hji
        have hdvB : I.doubledVal B i₀ = I.doubledVal A' i₀ := by
          dsimp only [doubledVal]; rw [hhdeg2, heq_ldeg]
        rw [hdvB, hdv1_self, I.doubledVal_minValAgent A hn]; omega

/-- Constructive greedy allocation of all light goods onto a heavy allocation `H`
(`main.tex:713, 746`). -/
def greedyLightAlloc (H : HeavyAlloc I) (hn : 0 < n) : BundleAllocation n m :=
  let ls := (List.finRange m).filter fun g => decide (I.IsLightGood g)
  greedyAddLights I hn H.toPartialBundle ls ((List.nodup_finRange m).filter _) fun g hg => by
    rw [H.allocatedGoods_toPartialBundle, I.mem_heavyGoods]
    have hgl : I.IsLightGood g := of_decide_eq_true (List.mem_filter.1 hg).2
    exact fun hh => (I.isLightGood_iff_not_isHeavyGood.1 hgl) hh

theorem isGreedyLightExt_greedyLightAlloc (H : HeavyAlloc I) (hn : 0 < n) :
    I.IsGreedyLightExt H (I.greedyLightAlloc H hn) hn := by
  let ls := (List.finRange m).filter fun g => decide (I.IsLightGood g)
  have hspec := greedyAddLights_spec I hn H.toPartialBundle ls
    ((List.nodup_finRange m).filter _)
    (fun g hg => by
      rw [H.allocatedGoods_toPartialBundle, I.mem_heavyGoods]
      exact fun hh => (I.isLightGood_iff_not_isHeavyGood.1
        (of_decide_eq_true (List.mem_filter.1 hg).2)) hh)
    (fun g hg => of_decide_eq_true (List.mem_filter.1 hg).2)
  obtain ⟨hsub, _, _, halloc, hldeg⟩ := hspec
  have hcomp : (I.greedyLightAlloc H hn).IsComplete := by
    rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
    dsimp only [greedyLightAlloc]
    rw [halloc, H.allocatedGoods_toPartialBundle]
    have hls : ls.toFinset = I.lightGoods := by
      ext g
      simp [ls, mem_lightGoods]
    rw [hls, I.heavyGoods_union_lightGoods]
  have hheavy_mem : ∀ g : { g : Fin m // I.IsHeavyGood g },
      g.1 ∈ (I.greedyLightAlloc H hn).bundle (H.owner g) :=
    fun g => hsub (H.owner g) (HeavyAlloc.mem_toPartialBundle.2 ⟨g.2, rfl⟩)
  refine ⟨⟨hcomp, fun i g hgb hhg => ?_⟩, hheavy_mem, fun i hi => ?_⟩
  · have howner := hheavy_mem ⟨g, hhg⟩
    have heq : i = H.owner ⟨g, hhg⟩ := (I.greedyLightAlloc H hn).eq_of_mem_bundle hgb howner
    exact heq ▸ H.heavy_mem ⟨g, hhg⟩
  · exact hldeg i (by rw [H.ldeg_toPartialBundle]; exact hi)

/-- Minimal integer `k₀` such that `k₀ s > x + 1`, i.e., `k₀ * (2q + 1) > twoX + 2`
(`main.tex:750`). -/
@[expose] def thresholdK0 (twoX : ℕ) : ℕ :=
  (twoX + 2) / I.heavyDoubled + 1

theorem thresholdK0_pos (twoX : ℕ) : 1 ≤ I.thresholdK0 twoX :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem thresholdK0_mul_gt (twoX : ℕ) :
    twoX + 2 < I.thresholdK0 twoX * I.heavyDoubled := by
  dsimp only [thresholdK0]
  have hd := I.heavyDoubled_pos
  have hdiv : I.heavyDoubled * ((twoX + 2) / I.heavyDoubled) + (twoX + 2) % I.heavyDoubled =
      twoX + 2 := Nat.div_add_mod (twoX + 2) I.heavyDoubled
  have hmod : (twoX + 2) % I.heavyDoubled < I.heavyDoubled := Nat.mod_lt (twoX + 2) hd
  rw [Nat.add_mul, one_mul, Nat.mul_comm ((twoX + 2) / I.heavyDoubled) I.heavyDoubled]
  omega

theorem thresholdK0_pred_mul_le (twoX : ℕ) :
    (I.thresholdK0 twoX - 1) * I.heavyDoubled ≤ twoX + 2 := by
  dsimp only [thresholdK0]
  simp only [Nat.add_sub_cancel]
  exact Nat.div_mul_le_self (twoX + 2) I.heavyDoubled

/-- Agents owning small bundles (`value ≤ x + 1`) in `B` (`N_s`, `main.tex:752`). -/
@[expose] def smallAgents (B : BundleAllocation n m) (hn : 0 < n) : Finset (Fin n) :=
  Finset.univ.filter fun i => I.doubledVal B i ≤ I.minDoubledVal B hn + 2

/-- Agents owning large bundles (`value ≥ k₀ s`, i.e., `value > x + 1`) in `B`
(`main.tex:752`). -/
@[expose] def largeAgents (B : BundleAllocation n m) (hn : 0 < n) : Finset (Fin n) :=
  Finset.univ.filter fun i => I.minDoubledVal B hn + 2 < I.doubledVal B i

@[simp] theorem mem_smallAgents {B : BundleAllocation n m} {hn : 0 < n} {i : Fin n} :
    i ∈ I.smallAgents B hn ↔ I.doubledVal B i ≤ I.minDoubledVal B hn + 2 := by
  simp [smallAgents]

@[simp] theorem mem_largeAgents {B : BundleAllocation n m} {hn : 0 < n} {i : Fin n} :
    i ∈ I.largeAgents B hn ↔ I.minDoubledVal B hn + 2 < I.doubledVal B i := by
  simp [largeAgents]

theorem disjoint_smallAgents_largeAgents (B : BundleAllocation n m) (hn : 0 < n) :
    Disjoint (I.smallAgents B hn) (I.largeAgents B hn) :=
  Finset.disjoint_left.2 fun _ h1 h2 => by
    simp only [mem_smallAgents, mem_largeAgents] at h1 h2; omega

theorem smallAgents_union_largeAgents (B : BundleAllocation n m) (hn : 0 < n) :
    I.smallAgents B hn ∪ I.largeAgents B hn = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_smallAgents, mem_largeAgents, Finset.mem_univ, iff_true]
  omega

/-- Candidate allocation for Phase 2 small-bundle optimization (`main.tex:757–759`):
heavy-respecting, agrees with `B` on all large bundles, and gives every small agent a value in
`{x, x + 1/2, x + 1}` (doubled value in `{2x, 2x + 1, 2x + 2}`). -/
@[expose] def IsSmallBundleCandidate (B : BundleAllocation n m) (hn : 0 < n)
    (A : BundleAllocation n m) : Prop :=
  I.IsHeavyRespecting A ∧
    (∀ i ∈ I.largeAgents B hn, A.bundle i = B.bundle i) ∧
    (∀ i ∈ I.smallAgents B hn,
      I.minDoubledVal B hn ≤ I.doubledVal A i ∧
        I.doubledVal A i ≤ I.minDoubledVal B hn + 2)

/-- Number of small bundles of value `x + 1/2` (`|A_{1/2}|`, `main.tex:760`). -/
@[expose] def halfCount (B : BundleAllocation n m) (hn : 0 < n)
    (A : BundleAllocation n m) : ℕ :=
  ((I.smallAgents B hn).filter fun i => I.doubledVal A i = I.minDoubledVal B hn + 1).card

theorem halfCount_eq_card (B : BundleAllocation n m) (hn : 0 < n) (A : BundleAllocation n m) :
    I.halfCount B hn A =
      ((I.smallAgents B hn).filter fun i => I.doubledVal A i = I.minDoubledVal B hn + 1).card :=
  rfl

/-- Number of not-heavy-only small bundles of value `x + 1` (`main.tex:761`). -/
@[expose] def lightTopCount (B : BundleAllocation n m) (hn : 0 < n)
    (A : BundleAllocation n m) : ℕ :=
  ((I.smallAgents B hn).filter fun i =>
    I.doubledVal A i = I.minDoubledVal B hn + 2 ∧ 0 < I.ldeg A i).card

theorem lightTopCount_eq_card (B : BundleAllocation n m) (hn : 0 < n) (A : BundleAllocation n m) :
    I.lightTopCount B hn A =
      ((I.smallAgents B hn).filter fun i =>
        I.doubledVal A i = I.minDoubledVal B hn + 2 ∧ 0 < I.ldeg A i).card := rfl

/-- `A` is an output of Phase 2 small-bundle optimization from `(H, B)` (`main.tex:757–763`):
it satisfies conditions `(1)`–`(4)` (heavy-respecting, agrees with `B` on large bundles, all small
bundle values in `{x, x + 1/2, x + 1}`, maximum `|A_{1/2}|`, and subject to that maximum number
of not-heavy-only bundles of value `x + 1`). -/
@[expose] def IsPhase2Output (H : HeavyAlloc I) (B : BundleAllocation n m) (hn : 0 < n)
    (A : BundleAllocation n m) : Prop :=
  H.IsLexMin ∧ I.IsGreedyLightExt H B hn ∧ I.IsSmallBundleCandidate B hn A ∧
    (∀ A', I.IsSmallBundleCandidate B hn A' → I.halfCount B hn A' ≤ I.halfCount B hn A) ∧
    (∀ A', I.IsSmallBundleCandidate B hn A' →
      I.halfCount B hn A' = I.halfCount B hn A →
      I.lightTopCount B hn A' ≤ I.lightTopCount B hn A)

theorem isSmallBundleCandidate_self {H : HeavyAlloc I} {B : BundleAllocation n m} {hn : 0 < n}
    (hB : I.IsGreedyLightExt H B hn) :
    I.IsSmallBundleCandidate B hn B :=
  ⟨hB.1, fun _ _ => rfl, fun i hi => ⟨I.minDoubledVal_le B hn i, I.mem_smallAgents.1 hi⟩⟩

theorem exists_isPhase2Output {H : HeavyAlloc I} {B : BundleAllocation n m} (hn : 0 < n)
    (hH : H.IsLexMin) (hB : I.IsGreedyLightExt H B hn) :
    ∃ A : BundleAllocation n m, I.IsPhase2Output H B hn A := by
  classical
  let cand := (BundleAllocation.completeAllocations n m).filter
    fun A => I.IsSmallBundleCandidate B hn A
  have hB_cand : B ∈ cand := Finset.mem_filter.2
    ⟨BundleAllocation.mem_completeAllocations_iff.2 hB.1.1, I.isSmallBundleCandidate_self hB⟩
  obtain ⟨A₁, hA₁_mem, hA₁_max⟩ := Finset.exists_max_image cand (I.halfCount B hn) ⟨B, hB_cand⟩
  let best := cand.filter fun A => I.halfCount B hn A = I.halfCount B hn A₁
  have hA₁_best : A₁ ∈ best := Finset.mem_filter.2 ⟨hA₁_mem, rfl⟩
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_max_image best (I.lightTopCount B hn) ⟨A₁, hA₁_best⟩
  obtain ⟨hA_cand, hA_half⟩ := Finset.mem_filter.1 hA_mem
  refine ⟨A, hH, hB, (Finset.mem_filter.1 hA_cand).2,
    fun A' hA' => hA_half ▸ hA₁_max A' (Finset.mem_filter.2
      ⟨BundleAllocation.mem_completeAllocations_iff.2 hA'.1.1, hA'⟩),
    fun A' hA' hEq => hA_max A' (Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨BundleAllocation.mem_completeAllocations_iff.2 hA'.1.1, hA'⟩, hEq.trans hA_half⟩)⟩

end HalfIntInstance

end Papers.arxiv_2411_06924
