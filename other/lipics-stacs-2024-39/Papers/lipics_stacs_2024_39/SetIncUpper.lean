module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Randomized
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.LowerBounds

import CslibFrontier.Computability.Communication.Amplification
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Computability.RandomizedCost
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_stacs_2024_39.ClassicalSampling
import Papers.lipics_stacs_2024_39.DiffCoordSample

/-!
# Classical Upper Bound for Set-Inclusion (Lemma 20)

This module proves **Lemma 20** (`lemma20_setInc_classical` and its bounded-error `1/3`
corollary `lemma20_setInc_one_third`): for every feasible parameter tuple `(n, a, b, c, g)` of
`SetInc_{a,b,c,g}^n`, there is a public-coin randomized communication protocol solving
`SetInc_{a,b,c,g}^n` with error at most `1 / (6 * log₂ (max 2 n))` and communication cost
`O((n₁ n₂ / g²) · log n · log log n)`.

* **Generic partial-function amplification & uniform sampling** (`publicCoin_amplify_partialRel`,
  `gapSampleProto_solves`): lifts `PublicCoin.amplify` to partial Boolean functions and converts
  `fact22_gap_sampling_one_sixth` into `PublicCoin.Solves (1 / 6)`.
* **Core Case A** (`lemma20_caseA_one_sixth`): `n₁ = c`, `n₂ = a - c`, via uniform sampling of `i`
  with `x_i = 1` using `permFirstDiffCoord` against the all-zero vector.
* **Core Case B** (`lemma20_caseB_one_sixth`): `n₁ = c`, `n₂ = n - a - b + c`, via zero-padding
  by `⌈2 n₂⌉` coordinates and near-uniform sampling from `{i : (bitNot x')_i ≠ y'_i}` via Fact 23
  (`diffCoordSampleProto`).
* **Symmetry reduction** (`lemma20_setInc_classical`): reduces all 12 `(n₁, n₂)` configurations
  to Core Cases A and B via player swapping and bit complementation.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Finset Real

/-! ### Generic Public-Coin Helpers for Partial Functions -/

private theorem partialRel_none_iff {X Y : Type*} {F : X → Y → Option Bool} {x : X} {y : Y}
    (h : F x y = none) (b : Bool) : PartialRel F x y b ↔ True :=
  iff_true_intro fun v hv ↦ by rw [h] at hv; cases hv

private theorem partialRel_some_iff {X Y : Type*} {F : X → Y → Option Bool} {x : X} {y : Y}
    {v : Bool} (h : F x y = some v) (b : Bool) : PartialRel F x y b ↔ b = v :=
  ⟨fun hs ↦ hs v h, fun hb w hw ↦ by rw [h, Option.some.injEq] at hw; rw [hb, hw]⟩

private theorem uniformOfFintype_errorProb_le {X Y S : Type*} [Fintype S] [Nonempty S]
    (proto : S → Protocol X Y Bool) (F : X → Y → Option Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (hacc : ∀ x y expected, F x y = some expected →
      (#(univ.filter fun s : S ↦ (proto s).run x y ≠ expected) : ℝ) / Fintype.card S ≤ ε) :
    PublicCoin.Solves ((PMF.uniformOfFintype S).map proto) ε (PartialRel F) Set.univ Set.univ := by
  classical
  intro x _ y _
  cases hxy : F x y with
  | none =>
    have hzero : PublicCoin.errorProb ((PMF.uniformOfFintype S).map proto)
        (PartialRel F) x y = 0 := by
      rw [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hsat : PartialRel F x y ((proto s).run x y) := (partialRel_none_iff hxy _).mpr trivial
      simp [Set.mem_ofPred_eq, hsat]
    linarith
  | some expected =>
    have heq : PublicCoin.errorProb ((PMF.uniformOfFintype S).map proto) (PartialRel F) x y =
        (#(univ.filter fun s : S ↦ (proto s).run x y ≠ expected) : ℝ) / Fintype.card S := by
      rw [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hmem (s : S) : s ∈ proto ⁻¹' {p | ¬ PartialRel F x y (p.run x y)} ↔
          (proto s).run x y ≠ expected := by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, partialRel_some_iff hxy]
      have hterm : ∀ s : S,
          (if s ∈ proto ⁻¹' {p | ¬ PartialRel F x y (p.run x y)} then
            ((PMF.uniformOfFintype S) s).toReal else 0) =
          if (proto s).run x y ≠ expected then (Fintype.card S : ℝ)⁻¹ else 0 := fun s ↦ by
        simp only [hmem s, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
        div_eq_mul_inv]
    rw [heq]
    exact hacc x y expected hxy

private theorem gapSampleProto_solves {X Y S : Type*} [Fintype S] [Nonempty S]
    (baseProto : S → Protocol X Y Bool) {D : ℕ} (hd : ∀ s, (baseProto s).depth ≤ D)
    (F : X → Y → Option Bool) {β ε : ℝ} (hε_pos : 0 < ε) (hεβ : ε ≤ β) (hβ1 : β + ε ≤ 1)
    (hgap : ∀ x y,
      let p := (#(univ.filter fun s : S ↦ (baseProto s).run x y = true) : ℝ) / Fintype.card S
      (F x y = some true → p ≤ β - ε) ∧ (F x y = some false → β + ε ≤ p)) :
    let T := Nat.ceil (12 * β / ε ^ 2)
    let μ : PublicCoin X Y Bool := (PMF.uniformOfFintype (Fin T → S)).map fun v ↦
      Protocol.runAll (fun t ↦ baseProto (v t)) (fun outs ↦ gapSampleDecision id β outs)
    μ.Solves (1 / 6) (PartialRel F) Set.univ Set.univ ∧ μ.depth ≤ (T * D : ℕ∞) := by
  classical
  intro T μ
  constructor
  · refine uniformOfFintype_errorProb_le _ F (by norm_num) fun x y expected hxy ↦ ?_
    have hrun : ∀ v : Fin T → S,
        (Protocol.runAll (fun t ↦ baseProto (v t))
            (fun outs ↦ gapSampleDecision id β outs)).run x y =
          gapSampleDecision (fun s ↦ (baseProto s).run x y) β v := fun v ↦ by
      rw [Protocol.run_runAll]
      rfl
    have hfilt : (univ.filter fun v : Fin T → S ↦
          (Protocol.runAll (fun t ↦ baseProto (v t))
            (fun outs ↦ gapSampleDecision id β outs)).run x y ≠ expected) =
        (univ.filter fun v : Fin T → S ↦
          gapSampleDecision (fun s ↦ (baseProto s).run x y) β v ≠ expected) := by
      refine Finset.filter_congr fun v _ ↦ ?_
      rw [hrun v]
    rw [hfilt, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    exact fact22_gap_sampling_one_sixth (fun s ↦ (baseProto s).run x y) hε_pos hεβ hβ1
      expected (fun h ↦ (hgap x y).1 (by rwa [h] at hxy))
      (fun h ↦ (hgap x y).2 (by rwa [h] at hxy))
  · refine PublicCoin.depth_le_iff.mpr fun p hp ↦ ?_
    obtain ⟨v, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact_mod_cast Protocol.depth_runAll_le fun t ↦ hd (v t)

private theorem publicCoin_amplify_partialRel {X Y : Type*}
    {μ : PublicCoin X Y Bool} (F : X → Y → Option Bool) {D : ℕ}
    (hsol : μ.Solves (1 / 6) (PartialRel F) Set.univ Set.univ) (hdepth : μ.depth ≤ D)
    (r : ℕ) :
    (μ.amplify r).Solves ((5 / 9 : ℝ) ^ r) (PartialRel F) Set.univ Set.univ ∧
      (μ.amplify r).depth ≤ (2 * r * D : ℕ∞) := by
  let f : X → Y → Bool := fun x y ↦ (F x y).getD true
  let A_tot : Set (X × Y) := {q | (F q.1 q.2).isSome}
  have hsol_tot : (Protocol.randomizedCost X Y Bool).Solves μ (1 / 6)
      (fun q b ↦ f q.1 q.2 = b) A_tot := by
    intro ⟨x, y⟩ hxy
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hxy
    have heq_set : {p : Protocol X Y Bool | ¬ f x y = p.run x y} =
        {p : Protocol X Y Bool | ¬ PartialRel F x y (p.run x y)} := by
      ext p
      simp only [Set.mem_ofPred_eq, f, hv, Option.getD_some, partialRel_some_iff hv, eq_comm]
    change PMF.errorProb (fun p q ↦ f q.1 q.2 = p.run q.1 q.2) μ (x, y) ≤ 1 / 6
    rw [PMF.errorProb]
    simp only [heq_set]
    exact hsol x (Set.mem_univ _) y (Set.mem_univ _)
  have hamp := RandomizedCost.Solves.amplify (C := Protocol.randomizedCost X Y Bool)
    (fun ps g q ↦ Protocol.run_runAll ps g q.1 q.2) hsol_tot (by norm_num) r
  have hpow : (4 * (1 / 6 : ℝ) * (1 - 1 / 6)) ^ r = (5 / 9 : ℝ) ^ r := by norm_num
  rw [hpow] at hamp
  constructor
  · intro x _ y _
    cases hxy : F x y with
    | none =>
      have hzero : (μ.amplify r).errorProb (PartialRel F) x y = 0 := by
        rw [PublicCoin.errorProb, PMF.errorProb]
        have hempty : {p : Protocol X Y Bool | ¬ PartialRel F x y (p.run x y)} = ∅ := by
          ext p; simp [partialRel_none_iff hxy]
        rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      rw [hzero]
      positivity
    | some v =>
      have hmem : (x, y) ∈ A_tot := by simp [A_tot, hxy]
      have heq_set : {p : Protocol X Y Bool | ¬ PartialRel F x y (p.run x y)} =
          {p : Protocol X Y Bool | ¬ f x y = p.run x y} := by
        ext p
        simp only [Set.mem_ofPred_eq, f, hxy, Option.getD_some, partialRel_some_iff hxy, eq_comm]
      have hamp_xy := hamp (x, y) hmem
      change (μ.amplify r).errorProb (PartialRel F) x y ≤ (5 / 9 : ℝ) ^ r
      rw [PublicCoin.errorProb, PMF.errorProb, heq_set]
      exact hamp_xy
  · exact PublicCoin.depth_amplify_le hdepth r

/-! ### Symmetry Reductions for `SetInc` -/

private theorem weight_bitNot_local {n : ℕ} (x : BitString n) :
    weight (bitNot x) = n - weight x := by
  classical
  have h : (univ.filter fun i : Fin n ↦ bitNot x i = true) =
      (univ.filter fun i : Fin n ↦ x i = true)ᶜ := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_compl, bitNot_apply, Bool.not_eq_true']
    cases x i <;> simp
  change (univ.filter fun i : Fin n ↦ bitNot x i = true).card =
    n - (univ.filter fun i : Fin n ↦ x i = true).card
  rw [h, card_compl, Fintype.card_fin]

private theorem weight_bitAnd_bitNot_right_local {n : ℕ} (x y : BitString n) :
    weight (bitAnd x (bitNot y)) = weight x - weight (bitAnd x y) := by
  classical
  have hdisj : Disjoint (univ.filter fun i : Fin n ↦ bitAnd x y i = true)
      (univ.filter fun i : Fin n ↦ bitAnd x (bitNot y) i = true) := by
    rw [disjoint_filter]
    intro i _ h1 h2
    simp only [bitAnd_apply, bitNot_apply, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
    exact Bool.false_ne_true (h2.2.symm.trans h1.2)
  have hunion : (univ.filter fun i : Fin n ↦ bitAnd x y i = true) ∪
      (univ.filter fun i : Fin n ↦ bitAnd x (bitNot y) i = true) =
      univ.filter fun i : Fin n ↦ x i = true := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, bitAnd_apply, bitNot_apply,
      Bool.and_eq_true, Bool.not_eq_true']
    cases x i <;> cases y i <;> simp
  have hu := card_union_of_disjoint hdisj
  rw [hunion] at hu
  change weight x = weight (bitAnd x y) + weight (bitAnd x (bitNot y)) at hu
  omega

private theorem bitAnd_comm_local {n : ℕ} (x y : BitString n) : bitAnd x y = bitAnd y x := by
  ext i; exact Bool.and_comm _ _

private theorem publicCoin_swapPlayers_setInc {n a b : ℕ} {c g : ℝ} {ε : ℝ}
    {μ : PublicCoin (BitString n) (BitString n) Bool}
    (hsol : μ.Solves ε (PartialRel (setInc n b a c g)) Set.univ Set.univ) :
    PublicCoin.Solves (μ.map Protocol.swapPlayers) ε
        (PartialRel (setInc n a b c g)) Set.univ Set.univ ∧
      PublicCoin.depth (μ.map Protocol.swapPlayers) ≤ μ.depth := by
  constructor
  · intro x _ y _
    have hset_eq : setInc n a b c g x y = setInc n b a c g y x := by
      simp only [setInc_apply, bitAnd_comm_local x y, and_comm]
    have hrel : PartialRel (setInc n a b c g) x y = PartialRel (setInc n b a c g) y x := by
      ext out; simp only [PartialRel_def, hset_eq]
    have heq_err : PublicCoin.errorProb (μ.map Protocol.swapPlayers)
          (PartialRel (setInc n a b c g)) x y =
        μ.errorProb (PartialRel (setInc n b a c g)) y x := by
      rw [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply]
      have hpre : Protocol.swapPlayers ⁻¹' {p | ¬ PartialRel (setInc n a b c g) x y (p.run x y)} =
          {p | ¬ PartialRel (setInc n b a c g) y x (p.run y x)} := by
        ext p; simp [Set.mem_ofPred_eq, hrel]
      rw [hpre]; rfl
    rw [heq_err]
    exact hsol y (Set.mem_univ _) x (Set.mem_univ _)
  · exact PublicCoin.depth_le_iff.mpr fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      rw [Protocol.depth_swapPlayers]
      exact PublicCoin.depth_le_depth hp

private theorem setInc_flipBob {n a b : ℕ} (hb : b ≤ n) (c : ℝ) {g : ℝ} (hg : 0 < g)
    (x y : BitString n) :
    setInc n a b c g x y = (setInc n a (n - b) ((a : ℝ) - c) g x (bitNot y)).map Bool.not := by
  have hwy : weight (bitNot y) = n - weight y := weight_bitNot_local y
  have hwand : weight (bitAnd x (bitNot y)) = weight x - weight (bitAnd x y) :=
    weight_bitAnd_bitNot_right_local x y
  have hw_le : weight (bitAnd x y) ≤ weight x := by
    classical
    refine card_le_card fun i hi ↦ ?_
    simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
    exact hi.1
  simp only [setInc_apply, hwy, hwand]
  by_cases hx : weight x = a
  · have hy_iff : n - weight y = n - b ↔ weight y = b := by
      have hy_le : weight y ≤ n := by
        classical
        calc weight y = (univ.filter fun i : Fin n ↦ y i = true).card := rfl
          _ ≤ (univ : Finset (Fin n)).card := card_le_univ _
          _ = n := card_fin n
      omega
    by_cases hy : weight y = b
    · have hy' : n - weight y = n - b := hy_iff.mpr hy
      have hw_a : weight (bitAnd x y) ≤ a := hx ▸ hw_le
      have hcast : ((a - weight (bitAnd x y) : ℕ) : ℝ) = (a : ℝ) - (weight (bitAnd x y) : ℝ) :=
        Nat.cast_sub hw_a
      simp only [hx, hy, and_self, ↓reduceIte, hcast]
      by_cases h1 : (weight (bitAnd x y) : ℝ) ≤ c - g
      · have h3 : ¬ ((a : ℝ) - weight (bitAnd x y) ≤ (a : ℝ) - c - g) := by linarith
        have h4 : (a : ℝ) - c + g ≤ (a : ℝ) - weight (bitAnd x y) := by linarith
        simp [h1, h3, h4]
      · by_cases h2 : c + g ≤ (weight (bitAnd x y) : ℝ)
        · have h3 : (a : ℝ) - weight (bitAnd x y) ≤ (a : ℝ) - c - g := by linarith
          simp [h1, h2, h3]
        · have h3 : ¬ ((a : ℝ) - weight (bitAnd x y) ≤ (a : ℝ) - c - g) := by linarith
          have h4 : ¬ ((a : ℝ) - c + g ≤ (a : ℝ) - weight (bitAnd x y)) := by linarith
          simp [h1, h2, h3, h4]
    · have hy' : ¬ (n - weight y = n - b) := fun h ↦ hy (hy_iff.mp h)
      simp [hx, hy, hy']
  · simp [hx]

private theorem publicCoin_flipBob_setInc {n a b : ℕ} (hb : b ≤ n) {c g : ℝ} (hg : 0 < g)
    {ε : ℝ} {μ : PublicCoin (BitString n) (BitString n) Bool}
    (hsol : μ.Solves ε (PartialRel (setInc n a (n - b) ((a : ℝ) - c) g)) Set.univ Set.univ) :
    PublicCoin.Solves (μ.map (fun p ↦ (p.comap id bitNot).map Bool.not)) ε
        (PartialRel (setInc n a b c g)) Set.univ Set.univ ∧
      PublicCoin.depth (μ.map (fun p ↦ (p.comap id bitNot).map Bool.not)) ≤ μ.depth := by
  let φ : Protocol (BitString n) (BitString n) Bool →
      Protocol (BitString n) (BitString n) Bool :=
    fun p ↦ (p.comap id bitNot).map Bool.not
  constructor
  · intro x _ y _
    have heq_set : φ ⁻¹' {p | ¬ PartialRel (setInc n a b c g) x y (p.run x y)} =
        {p | ¬ PartialRel (setInc n a (n - b) ((a : ℝ) - c) g) x (bitNot y)
          (p.run x (bitNot y))} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, Protocol.run_map, Protocol.run_comap,
        id_eq]
      cases hv' : setInc n a (n - b) ((a : ℝ) - c) g x (bitNot y) with
      | none =>
        have hv : setInc n a b c g x y = none := by rw [setInc_flipBob hb c hg x y, hv']; rfl
        simp [partialRel_none_iff hv, partialRel_none_iff hv']
      | some w =>
        have hv : setInc n a b c g x y = some (!w) := by
          rw [setInc_flipBob hb c hg x y, hv']; rfl
        rw [partialRel_some_iff hv, partialRel_some_iff hv']
        cases p.run x (bitNot y) <;> cases w <;> simp
    have heq_err : PublicCoin.errorProb (μ.map φ) (PartialRel (setInc n a b c g)) x y =
        μ.errorProb (PartialRel (setInc n a (n - b) ((a : ℝ) - c) g)) x (bitNot y) := by
      rw [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply, heq_set]
      rfl
    rw [heq_err]
    exact hsol x (Set.mem_univ _) (bitNot y) (Set.mem_univ _)
  · exact PublicCoin.depth_le_iff.mpr fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      simp only [Protocol.depth_map, Protocol.depth_comap]
      exact PublicCoin.depth_le_depth hp

private theorem setInc_flipAlice {n a b : ℕ} (ha : a ≤ n) (c : ℝ) {g : ℝ} (hg : 0 < g)
    (x y : BitString n) :
    setInc n a b c g x y = (setInc n (n - a) b ((b : ℝ) - c) g (bitNot x) y).map Bool.not := by
  have h1 : setInc n a b c g x y = setInc n b a c g y x := by
    simp only [setInc_apply, bitAnd_comm_local x y, and_comm]
  have h2 : setInc n (n - a) b ((b : ℝ) - c) g (bitNot x) y =
      setInc n b (n - a) ((b : ℝ) - c) g y (bitNot x) := by
    simp only [setInc_apply, bitAnd_comm_local (bitNot x) y, and_comm]
  rw [h1, h2]
  exact setInc_flipBob ha c hg y x

private theorem publicCoin_flipAlice_setInc {n a b : ℕ} (ha : a ≤ n) {c g : ℝ} (hg : 0 < g)
    {ε : ℝ} {μ : PublicCoin (BitString n) (BitString n) Bool}
    (hsol : μ.Solves ε (PartialRel (setInc n (n - a) b ((b : ℝ) - c) g)) Set.univ Set.univ) :
    PublicCoin.Solves (μ.map (fun p ↦ (p.comap bitNot id).map Bool.not)) ε
        (PartialRel (setInc n a b c g)) Set.univ Set.univ ∧
      PublicCoin.depth (μ.map (fun p ↦ (p.comap bitNot id).map Bool.not)) ≤ μ.depth := by
  let φ : Protocol (BitString n) (BitString n) Bool →
      Protocol (BitString n) (BitString n) Bool :=
    fun p ↦ (p.comap bitNot id).map Bool.not
  constructor
  · intro x _ y _
    have heq_set : φ ⁻¹' {p | ¬ PartialRel (setInc n a b c g) x y (p.run x y)} =
        {p | ¬ PartialRel (setInc n (n - a) b ((b : ℝ) - c) g) (bitNot x) y
          (p.run (bitNot x) y)} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, Protocol.run_map, Protocol.run_comap,
        id_eq]
      cases hv' : setInc n (n - a) b ((b : ℝ) - c) g (bitNot x) y with
      | none =>
        have hv : setInc n a b c g x y = none := by rw [setInc_flipAlice ha c hg x y, hv']; rfl
        simp [partialRel_none_iff hv, partialRel_none_iff hv']
      | some w =>
        have hv : setInc n a b c g x y = some (!w) := by
          rw [setInc_flipAlice ha c hg x y, hv']; rfl
        rw [partialRel_some_iff hv, partialRel_some_iff hv']
        cases p.run (bitNot x) y <;> cases w <;> simp
    have heq_err : PublicCoin.errorProb (μ.map φ) (PartialRel (setInc n a b c g)) x y =
        μ.errorProb (PartialRel (setInc n (n - a) b ((b : ℝ) - c) g)) (bitNot x) y := by
      rw [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply, heq_set]
      rfl
    rw [heq_err]
    exact hsol (bitNot x) (Set.mem_univ _) y (Set.mem_univ _)
  · exact PublicCoin.depth_le_iff.mpr fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      simp only [Protocol.depth_map, Protocol.depth_comap]
      exact PublicCoin.depth_le_depth hp

private theorem publicCoin_flipBoth_setInc {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) {c g : ℝ}
    (hg : 0 < g) {ε : ℝ} {μ : PublicCoin (BitString n) (BitString n) Bool}
    (hsol : μ.Solves ε (PartialRel (setInc n (n - a) (n - b) ((n : ℝ) - a - b + c) g))
      Set.univ Set.univ) :
    PublicCoin.Solves (μ.map (Protocol.comap bitNot bitNot)) ε
        (PartialRel (setInc n a b c g)) Set.univ Set.univ ∧
      PublicCoin.depth (μ.map (Protocol.comap bitNot bitNot)) ≤ μ.depth := by
  have hcast_eq : (((n - a : ℕ) : ℝ) - ((b : ℝ) - c)) = (n : ℝ) - a - b + c := by
    rw [Nat.cast_sub ha]; ring
  have h1 := publicCoin_flipBob_setInc hb hg (a := n - a) (c := (b : ℝ) - c) (by rwa [hcast_eq])
  have h2 := publicCoin_flipAlice_setInc ha hg (b := b) (c := c) h1.1
  constructor
  · intro x _ y _
    have hsame : PublicCoin.errorProb (μ.map (Protocol.comap bitNot bitNot))
          (PartialRel (setInc n a b c g)) x y =
        PublicCoin.errorProb ((μ.map fun p ↦ (p.comap id bitNot).map Bool.not).map
          fun p ↦ (p.comap bitNot id).map Bool.not)
            (PartialRel (setInc n a b c g)) x y := by
      rw [PublicCoin.errorProb, PublicCoin.errorProb, PMF.errorProb, PMF.errorProb,
        PMF.map_comp, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
      refine congrArg (fun S ↦ (μ.toOuterMeasure S).toReal) (Set.ext fun p ↦ ?_)
      simp [Set.mem_ofPred_eq, Protocol.run_map, Protocol.run_comap]
    rw [hsame]
    exact h2.1 x (Set.mem_univ _) y (Set.mem_univ _)
  · exact PublicCoin.depth_le_iff.mpr fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      rw [Protocol.depth_comap]
      exact PublicCoin.depth_le_depth hp

/-! ### Symmetry Invariants of `ESetIncFeasible`, `n1Val`, and `n2Val` -/

private theorem esetIncFeasible_swap_local {n a b : ℕ} {c g : ℝ}
    (h : ESetIncFeasible n a b c g) : ESetIncFeasible n b a c g := by
  obtain ⟨l, u, hlu, hl, hu, ha, hb, hua, hub, hab⟩ := h
  exact ⟨l, u, hlu, hl, hu, hb, ha, hub, hua, by omega⟩

private theorem esetIncFeasible_flip_right_local {n a b : ℕ} {c g : ℝ}
    (h : ESetIncFeasible n a b c g) : ESetIncFeasible n a (n - b) ((a : ℝ) - c) g := by
  obtain ⟨l, u, hlu, hl, hu, ha, hb, hua, hub, hab⟩ := h
  refine ⟨a - u, a - l, by omega, ?_, ?_, ha, Nat.sub_le n b, by omega, by omega, by omega⟩
  · rw [Nat.cast_sub hua]; linarith
  · rw [Nat.cast_sub (by omega : l ≤ a)]; linarith

private theorem esetIncFeasible_flip_left_local {n a b : ℕ} {c g : ℝ}
    (h : ESetIncFeasible n a b c g) : ESetIncFeasible n (n - a) b ((b : ℝ) - c) g := by
  obtain ⟨l, u, hlu, hl, hu, ha, hb, hua, hub, hab⟩ := h
  refine ⟨b - u, b - l, by omega, ?_, ?_, Nat.sub_le n a, hb, by omega, by omega, by omega⟩
  · rw [Nat.cast_sub hub]; linarith
  · rw [Nat.cast_sub (by omega : l ≤ b)]; linarith

private theorem esetIncFeasible_flip_both_local {n a b : ℕ} {c g : ℝ}
    (h : ESetIncFeasible n a b c g) :
    ESetIncFeasible n (n - a) (n - b) ((n : ℝ) - a - b + c) g := by
  have hb : b ≤ n := h.choose_spec.choose_spec.2.2.2.2.1
  have h1 := esetIncFeasible_flip_left_local (esetIncFeasible_flip_right_local h)
  have hb' : (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) = (n : ℝ) - a - b + c := by
    rw [Nat.cast_sub hb]; ring
  rwa [hb'] at h1

private theorem secondMin_reduce_b {a b c d : ℝ} (h : min (min a b) (min c d) = b) :
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = min (min c d) a := by
  have hba : b ≤ a := h ▸ min_le_of_left_le (min_le_left _ _)
  have hbc : b ≤ min c d := h ▸ min_le_right _ _
  rw [min_eq_right hba, max_eq_left hba, max_eq_right hbc]
  have hcm : min c d ≤ max c d := (min_le_left c d).trans (le_max_left c d)
  rw [min_comm a (max c d), ← min_assoc, min_eq_left hcm]

private theorem secondMin_reduce_a {a b c d : ℝ} (h : min (min a b) (min c d) = a) :
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = min (min c d) b := by
  rw [min_comm a b] at h
  rw [min_comm a b, max_comm a b]
  exact secondMin_reduce_b h

private theorem secondMin_reduce_c {a b c d : ℝ} (h : min (min a b) (min c d) = c) :
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = min (min a b) d := by
  have hc1 : min (min c d) (min a b) = c := by rw [min_comm]; exact h
  rw [max_comm (min a b) (min c d), min_comm (max a b) (max c d)]
  exact secondMin_reduce_a hc1

private theorem secondMin_reduce_d {a b c d : ℝ} (h : min (min a b) (min c d) = d) :
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = min (min a b) c := by
  have hd1 : min (min c d) (min a b) = d := by rw [min_comm]; exact h
  rw [max_comm (min a b) (min c d), min_comm (max a b) (max c d)]
  exact secondMin_reduce_b hd1

private theorem n1Val_n2Val_swap_local {n a b : ℕ} (c : ℝ) :
    n1Val n b a c = n1Val n a b c ∧ n2Val n b a c = n2Val n a b c := by
  have e1 : (n : ℝ) - b - a + c = (n : ℝ) - a - b + c := by ring
  constructor
  · change min (min ((b : ℝ) - c) c) (min ((a : ℝ) - c) ((n : ℝ) - b - a + c)) =
      min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
    rw [e1]; simp only [min_comm, min_left_comm, min_assoc]
  · change min (max (min ((b : ℝ) - c) c) (min ((a : ℝ) - c) ((n : ℝ) - b - a + c)))
        (min (max ((b : ℝ) - c) c) (max ((a : ℝ) - c) ((n : ℝ) - b - a + c))) =
      min (max (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
        (min (max ((a : ℝ) - c) c) (max ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
    rw [e1]
    set x₁ := (a : ℝ) - c
    set x₂ := c
    set x₃ := (b : ℝ) - c
    set x₄ := (n : ℝ) - a - b + c
    have hperm : min (min x₃ x₂) (min x₁ x₄) = min (min x₁ x₂) (min x₃ x₄) := by ac_rfl
    rcases min_choice (min x₁ x₂) (min x₃ x₄) with hm | hm
    · rcases min_choice x₁ x₂ with h1 | h1
      · have hR : min (min x₁ x₂) (min x₃ x₄) = x₁ := hm.trans h1
        have hL : min (min x₃ x₂) (min x₁ x₄) = x₁ := hperm.trans hR
        rw [secondMin_reduce_a hR, secondMin_reduce_c hL]
        ac_rfl
      · have hR : min (min x₁ x₂) (min x₃ x₄) = x₂ := hm.trans h1
        have hL : min (min x₃ x₂) (min x₁ x₄) = x₂ := hperm.trans hR
        rw [secondMin_reduce_b hR, secondMin_reduce_b hL]
        ac_rfl
    · rcases min_choice x₃ x₄ with h2 | h2
      · have hR : min (min x₁ x₂) (min x₃ x₄) = x₃ := hm.trans h2
        have hL : min (min x₃ x₂) (min x₁ x₄) = x₃ := hperm.trans hR
        rw [secondMin_reduce_c hR, secondMin_reduce_a hL]
        ac_rfl
      · have hR : min (min x₁ x₂) (min x₃ x₄) = x₄ := hm.trans h2
        have hL : min (min x₃ x₂) (min x₁ x₄) = x₄ := hperm.trans hR
        rw [secondMin_reduce_d hR, secondMin_reduce_d hL]
        ac_rfl

private theorem n1Val_n2Val_flip_right_local {n a b : ℕ} (hb : b ≤ n) (c : ℝ) :
    n1Val n a (n - b) ((a : ℝ) - c) = n1Val n a b c ∧
      n2Val n a (n - b) ((a : ℝ) - c) = n2Val n a b c := by
  have hb_cast : ((n - b : ℕ) : ℝ) = (n : ℝ) - b := Nat.cast_sub hb
  have e1 : (a : ℝ) - ((a : ℝ) - c) = c := by ring
  have e2 : (n : ℝ) - (b : ℝ) - ((a : ℝ) - c) = (n : ℝ) - a - b + c := by ring
  have e3 : (n : ℝ) - a - ((n : ℝ) - (b : ℝ)) + ((a : ℝ) - c) = (b : ℝ) - c := by ring
  constructor
  · change min (min ((a : ℝ) - ((a : ℝ) - c)) ((a : ℝ) - c))
        (min (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) ((n : ℝ) - a - ((n - b : ℕ) : ℝ) +
          ((a : ℝ) - c))) =
      min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
    rw [hb_cast, e1, e2, e3, min_comm c ((a : ℝ) - c),
      min_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c)]
  · change min (max (min ((a : ℝ) - ((a : ℝ) - c)) ((a : ℝ) - c))
          (min (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) ((n : ℝ) - a - ((n - b : ℕ) : ℝ) +
            ((a : ℝ) - c))))
        (min (max ((a : ℝ) - ((a : ℝ) - c)) ((a : ℝ) - c))
          (max (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) ((n : ℝ) - a - ((n - b : ℕ) : ℝ) +
            ((a : ℝ) - c)))) =
      min (max (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
        (min (max ((a : ℝ) - c) c) (max ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
    rw [hb_cast, e1, e2, e3, min_comm c ((a : ℝ) - c), max_comm c ((a : ℝ) - c),
      min_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c),
      max_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c)]

private theorem n1Val_n2Val_flip_left_local {n a b : ℕ} (ha : a ≤ n) (c : ℝ) :
    n1Val n (n - a) b ((b : ℝ) - c) = n1Val n a b c ∧
      n2Val n (n - a) b ((b : ℝ) - c) = n2Val n a b c := by
  have h1 := n1Val_n2Val_swap_local (n := n) (a := n - a) (b := b) ((b : ℝ) - c)
  have h2 := n1Val_n2Val_flip_right_local (n := n) (a := b) (b := a) ha c
  have h3 := n1Val_n2Val_swap_local (n := n) (a := b) (b := a) c
  exact ⟨h1.1.symm.trans (h2.1.trans h3.1.symm), h1.2.symm.trans (h2.2.trans h3.2.symm)⟩

private theorem n1Val_n2Val_flip_both_local {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (c : ℝ) :
    n1Val n (n - a) (n - b) ((n : ℝ) - a - b + c) = n1Val n a b c ∧
      n2Val n (n - a) (n - b) ((n : ℝ) - a - b + c) = n2Val n a b c := by
  have heq : (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) = (n : ℝ) - a - b + c := by
    rw [Nat.cast_sub hb]; ring
  have h1 := n1Val_n2Val_flip_left_local (n := n) (a := a) (b := n - b) ha ((a : ℝ) - c)
  have h2 := n1Val_n2Val_flip_right_local (n := n) (a := a) (b := b) hb c
  rw [heq] at h1
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem secondMin_of_min_eq {a b c d : ℝ} (h : min (min a b) (min c d) = b) :
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = a ∨
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = c ∨
    min (max (min a b) (min c d)) (min (max a b) (max c d)) = d := by
  have hba : b ≤ a := h ▸ min_le_of_left_le (min_le_left _ _)
  have hbc : b ≤ min c d := h ▸ min_le_right _ _
  rw [min_eq_right hba, max_eq_left hba, max_eq_right hbc]
  have hcm : min c d ≤ max c d := (min_le_left c d).trans (le_max_left c d)
  rw [min_comm a (max c d), ← min_assoc, min_eq_left hcm]
  rcases min_choice (min c d) a with h1 | h1
  · rw [h1]
    rcases min_choice c d with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
  · exact Or.inl h1

private theorem n2Val_ne_n1Val_options {n a b : ℕ} (c : ℝ) :
    n1Val n a b c = c →
      n2Val n a b c = (a : ℝ) - c ∨ n2Val n a b c = (b : ℝ) - c ∨
        n2Val n a b c = (n : ℝ) - a - b + c := by
  intro h
  exact secondMin_of_min_eq h

/-! ### Core Case A (`n₁ = c`, `n₂ = a - c`) -/

private noncomputable def caseASampleProto (n _a : ℕ) (σ : Equiv.Perm (Fin n)) :
    Protocol (BitString n) (BitString n) Bool :=
  let dIdx := Nat.clog 2 n
  Protocol.aliceSend dIdx (fun x ↦
    let z₀ : BitString n := fun _ ↦ false
    if hx : x ≠ z₀ then natToBits dIdx (permFirstDiffCoord x z₀ hx σ).val
    else fun _ ↦ false) fun bits ↦
      let k := bitsToNat bits
      if hk : k < n then Protocol.bob (fun y ↦ y ⟨k, hk⟩) (Protocol.output false)
        (Protocol.output true)
      else Protocol.output false

private theorem depth_caseASampleProto_le (n a : ℕ) (σ : Equiv.Perm (Fin n)) :
    (caseASampleProto n a σ).depth ≤ Nat.clog 2 n + 1 := by
  rw [caseASampleProto]
  refine (Protocol.depth_aliceSend_le (d := 1) fun bits ↦ ?_).trans (by omega)
  dsimp only
  split_ifs <;> simp [Protocol.depth_bob]

private theorem run_caseASampleProto {n a : ℕ} (ha_pos : 0 < a) (σ : Equiv.Perm (Fin n))
    {x y : BitString n} (hx : weight x = a) :
    have hne : x ≠ (fun _ ↦ false) := by
      intro heq
      have hz : weight (fun _ : Fin n ↦ false) = 0 := by simp [weight]
      rw [heq, hz] at hx; omega
    (caseASampleProto n a σ).run x y = y (permFirstDiffCoord x (fun _ ↦ false) hne σ) := by
  intro hne
  have hi_lt : (permFirstDiffCoord x (fun _ ↦ false) hne σ).val < 2 ^ Nat.clog 2 n :=
    lt_of_lt_of_le (permFirstDiffCoord x (fun _ ↦ false) hne σ).isLt
      (Nat.le_pow_clog (by omega : 1 < 2) n)
  have hbits : bitsToNat
      (natToBits (Nat.clog 2 n) (permFirstDiffCoord x (fun _ ↦ false) hne σ).val) =
      (permFirstDiffCoord x (fun _ ↦ false) hne σ).val :=
    bitsToNat_natToBits _ _ hi_lt
  dsimp only [caseASampleProto]
  rw [Protocol.run_aliceSend]
  have hbits_eq :
      (if hx : x ≠ (fun _ : Fin n ↦ false) then
        natToBits (Nat.clog 2 n) (permFirstDiffCoord x (fun _ ↦ false) hx σ).val
      else fun _ ↦ false) =
        natToBits (Nat.clog 2 n) (permFirstDiffCoord x (fun _ ↦ false) hne σ).val := by
    simp [hne]
  have hk_lt : bitsToNat (natToBits (Nat.clog 2 n)
      (permFirstDiffCoord x (fun _ ↦ false) hne σ).val) < n := by
    rw [hbits]
    exact (permFirstDiffCoord x (fun _ ↦ false) hne σ).isLt
  rw [hbits_eq]
  simp only [hk_lt, ↓reduceDIte]
  have hidx : (⟨bitsToNat (natToBits (Nat.clog 2 n)
      (permFirstDiffCoord x (fun _ ↦ false) hne σ).val), hk_lt⟩ : Fin n) =
      permFirstDiffCoord x (fun _ ↦ false) hne σ := Fin.ext hbits
  cases hy : y (permFirstDiffCoord x (fun _ ↦ false) hne σ) <;>
    simp [Protocol.run_bob, hidx, hy]

private theorem clog_le_two_mul_clog_max_two (n : ℕ) :
    Nat.clog 2 n + 1 ≤ 2 * Nat.clog 2 (max 2 n) := by
  have hle : Nat.clog 2 n ≤ Nat.clog 2 (max 2 n) := Nat.clog_mono_right 2 (le_max_right _ _)
  have h1 : 1 ≤ Nat.clog 2 (max 2 n) := Nat.clog_pos (by omega : 1 < 2) (by omega)
  omega

private theorem lemma20_caseA_one_sixth {n a b : ℕ} {c g : ℝ}
    (hfeas : ESetIncFeasible n a b c g) (hn1 : n1Val n a b c = c)
    (hn2 : n2Val n a b c = (a : ℝ) - c) :
    ∃ μ : PublicCoin (BitString n) (BitString n) Bool,
      μ.Solves (1 / 6) (PartialRel (setInc n a b c g)) Set.univ Set.univ ∧
        μ.depth ≤ ((7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) *
          Nat.clog 2 (max 2 n)) : ℕ∞) := by
  classical
  obtain ⟨l, u, hlu, hl, hu, han, hbn, hua, hub, hab⟩ := hfeas
  have hg_pos : 0 < g := by
    have : (l : ℝ) < u := by exact_mod_cast hlu
    linarith
  have hc_ge : g ≤ c := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith
  have ha_ge_u : (u : ℝ) ≤ a := by exact_mod_cast hua
  have ha_pos : 0 < a := by omega
  have ha_real_pos : (0 : ℝ) < a := by exact_mod_cast ha_pos
  let β : ℝ := c / (a : ℝ)
  let ε : ℝ := g / (a : ℝ)
  have hε_pos : 0 < ε := div_pos hg_pos ha_real_pos
  have hεβ : ε ≤ β := div_le_div_of_nonneg_right hc_ge ha_real_pos.le
  have hβ1 : β + ε ≤ 1 := by
    have : β + ε = (u : ℝ) / a := by dsimp [β, ε]; rw [← add_div, hu]
    rw [this, div_le_one ha_real_pos]
    exact ha_ge_u
  have hgap : ∀ x y : BitString n,
      let p : ℝ := (#(univ.filter fun σ : Equiv.Perm (Fin n) ↦
        (caseASampleProto n a σ).run x y = true) : ℝ) / Fintype.card (Equiv.Perm (Fin n))
      (setInc n a b c g x y = some true → p ≤ β - ε) ∧
        (setInc n a b c g x y = some false → β + ε ≤ p) := by
    intro x y p
    have hprob_eq : ∀ (hx : weight x = a), p = (weight (bitAnd x y) : ℝ) / (a : ℝ) := by
      intro hx
      have hne : x ≠ (fun _ ↦ false) := by
        intro heq
        have hz : weight (fun _ : Fin n ↦ false) = 0 := by simp [weight]
        rw [heq, hz] at hx; omega
      let S_diff := univ.filter fun i : Fin n ↦ x i ≠ (fun _ : Fin n ↦ false) i
      have hS_eq : S_diff = univ.filter fun i : Fin n ↦ x i = true := by
        ext i; simp [S_diff]
      have hS_card : #S_diff = a := by rw [hS_eq]; exact hx
      let G := univ.filter fun i : Fin n ↦ x i = true ∧ y i = true
      have hG_card : #G = weight (bitAnd x y) := by
        rw [show weight (bitAnd x y) = #(univ.filter fun i : Fin n ↦ bitAnd x y i = true) from rfl]
        refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
        simp [G, bitAnd_apply]
      have hfilt_perm : (univ.filter fun σ : Equiv.Perm (Fin n) ↦
            (caseASampleProto n a σ).run x y = true) =
          G.biUnion fun i ↦ univ.filter fun σ : Equiv.Perm (Fin n) ↦
            permFirstDiffCoord x (fun _ ↦ false) hne σ = i := by
        ext σ
        simp only [mem_filter, mem_univ, true_and, mem_biUnion, G,
          run_caseASampleProto ha_pos σ hx]
        constructor
        · intro hy
          have hmem := permFirstDiffCoord_mem x (fun _ ↦ false) hne σ
          simp only [ne_eq, Bool.not_eq_false] at hmem
          exact ⟨permFirstDiffCoord x (fun _ ↦ false) hne σ, ⟨hmem, hy⟩, rfl⟩
        · rintro ⟨i, ⟨_, hy⟩, rfl⟩; exact hy
      have hcard_perm : #(univ.filter fun σ : Equiv.Perm (Fin n) ↦
            (caseASampleProto n a σ).run x y = true) =
          ∑ i ∈ G, #(univ.filter fun σ : Equiv.Perm (Fin n) ↦
            permFirstDiffCoord x (fun _ ↦ false) hne σ = i) := by
        rw [hfilt_perm]
        refine Finset.card_biUnion fun i₁ _ i₂ _ hne12 ↦ ?_
        rw [Function.onFun, Finset.disjoint_left]
        intro σ h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact hne12 (h1.symm.trans h2)
      have hperm_unif := card_filter_perm_firstDiffCoord_eq x (fun _ ↦ false) hne
      have hterm : ∀ i ∈ G,
          (#(univ.filter fun σ : Equiv.Perm (Fin n) ↦
            permFirstDiffCoord x (fun _ ↦ false) hne σ = i) : ℝ) /
              Fintype.card (Equiv.Perm (Fin n)) = 1 / (a : ℝ) := by
        intro i hi
        have hi_diff : i ∈ S_diff := by
          rw [hS_eq]; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
        have heq := hperm_unif i hi_diff
        rw [hS_card] at heq
        exact heq
      dsimp only [p]
      rw [hcard_perm, Nat.cast_sum, Finset.sum_div, Finset.sum_congr rfl hterm,
        Finset.sum_const, nsmul_eq_mul, hG_card, mul_one_div]
    constructor
    · intro htrue
      rw [setInc_apply] at htrue
      split_ifs at htrue with hxy hlo hhi
      · rw [hprob_eq hxy.1, show β - ε = (c - g) / (a : ℝ) by dsimp [β, ε]; ring]
        exact div_le_div_of_nonneg_right hlo ha_real_pos.le
      · cases htrue
    · intro hfalse
      rw [setInc_apply] at hfalse
      split_ifs at hfalse with hxy hlo hhi
      · cases hfalse
      · rw [hprob_eq hxy.1, show β + ε = (c + g) / (a : ℝ) by dsimp [β, ε]; ring]
        exact div_le_div_of_nonneg_right hhi ha_real_pos.le
  have hsol_base := gapSampleProto_solves (caseASampleProto n a)
    (fun σ ↦ depth_caseASampleProto_le n a σ) (setInc n a b c g) hε_pos hεβ hβ1 hgap
  have hT_le : Nat.ceil (12 * β / ε ^ 2) ≤
      25 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) := by
    have hn12 : n1Val n a b c ≤ n2Val n a b c := n1Val_le_n2Val n a b c
    have ha_sum : (a : ℝ) = n1Val n a b c + n2Val n a b c := by rw [hn1, hn2]; ring
    have ha_le : (a : ℝ) ≤ 2 * n2Val n a b c := by linarith
    have hc_pos : 0 ≤ n1Val n a b c := le_trans hg_pos.le (by rw [hn1]; exact hc_ge)
    have hval : 12 * β / ε ^ 2 ≤ 24 * (n1Val n a b c * n2Val n a b c / g ^ 2) := by
      have heq_frac : 12 * β / ε ^ 2 = 12 * (a : ℝ) * c / g ^ 2 := by
        dsimp [β, ε]; field_simp [ha_real_pos.ne', hg_pos.ne']
      conv_lhs => rw [heq_frac, ← hn1]
      calc 12 * (a : ℝ) * n1Val n a b c / g ^ 2
          ≤ 12 * (2 * n2Val n a b c) * n1Val n a b c / g ^ 2 := by gcongr
        _ = 24 * (n1Val n a b c * n2Val n a b c / g ^ 2) := by ring
    have hge1 : (1 : ℝ) ≤ n1Val n a b c * n2Val n a b c / g ^ 2 := by
      have hc1 : g ≤ n1Val n a b c := by rw [hn1]; exact hc_ge
      have hc2 : g ≤ n2Val n a b c := hc1.trans hn12
      rw [le_div_iff₀ (sq_pos_of_pos hg_pos)]
      nlinarith
    have hceil_ge : (1 : ℝ) ≤ Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) :=
      hge1.trans (Nat.le_ceil _)
    have hbound : 12 * β / ε ^ 2 ≤
        ((25 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) : ℕ) : ℝ) := by
      push_cast
      nlinarith [Nat.le_ceil (n1Val n a b c * n2Val n a b c / g ^ 2)]
    exact Nat.ceil_le.mpr hbound
  refine ⟨_, hsol_base.1, hsol_base.2.trans ?_⟩
  have hmul_le : Nat.ceil (12 * β / ε ^ 2) * (Nat.clog 2 n + 1) ≤
      7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) * Nat.clog 2 (max 2 n) := by
    calc Nat.ceil (12 * β / ε ^ 2) * (Nat.clog 2 n + 1)
        ≤ (25 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2)) *
            (2 * Nat.clog 2 (max 2 n)) := by
          exact Nat.mul_le_mul hT_le (clog_le_two_mul_clog_max_two n)
      _ = 50 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) * Nat.clog 2 (max 2 n) := by ring
      _ ≤ 7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) *
            Nat.clog 2 (max 2 n) := by gcongr; omega
  exact_mod_cast hmul_le

/-! ### Core Case B (`n₁ = c`, `n₂ = n - a - b + c`) -/

private def padZero (n P : ℕ) (x : BitString n) : BitString (n + P) :=
  fun i ↦ if h : i.val < n then x ⟨i.val, h⟩ else false

private theorem weight_padZero (n P : ℕ) (x : BitString n) :
    weight (padZero n P x) = weight x := by
  classical
  change #(univ.filter fun i : Fin (n + P) ↦ padZero n P x i = true) =
    #(univ.filter fun i : Fin n ↦ x i = true)
  refine card_bij (fun i hi ↦ ⟨i.val, by
    have h := (mem_filter.mp hi).2
    by_contra hnot
    simp [padZero, hnot] at h⟩) ?_ ?_ ?_
  · intro i hi
    have h := (mem_filter.mp hi).2
    have hlt : i.val < n := by by_contra hnot; simp [padZero, hnot] at h
    simp only [mem_filter, mem_univ, true_and]
    simpa [padZero, hlt] using h
  · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    refine ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    simp [padZero, j.isLt, hj]

private theorem bitAnd_padZero (n P : ℕ) (x y : BitString n) :
    bitAnd (padZero n P x) (padZero n P y) = padZero n P (bitAnd x y) := by
  ext i
  by_cases hi : i.val < n <;> simp [padZero, bitAnd_apply, hi]

private noncomputable def caseBSampleProto (n P : ℕ) (r : DiffSampleCoin (n + P)) :
    Protocol (BitString n) (BitString n) Bool :=
  ((diffCoordSampleProto (n + P) r).bind fun res ↦
    match res with
    | some i => Protocol.bob (fun y' ↦ y' i) (Protocol.output false) (Protocol.output true)
    | none => Protocol.output false).comap
    (fun x ↦ bitNot (padZero n P x)) (padZero n P)

private theorem depth_caseBSampleProto_le (n P : ℕ) (r : DiffSampleCoin (n + P)) :
    (caseBSampleProto n P r).depth ≤ (5 * diffSampleDepth (n + P) + 20) * 32 + 1 := by
  rw [caseBSampleProto, Protocol.depth_comap]
  refine Protocol.depth_bind_le (d := 1) (fun res ↦ ?_) |>.trans ?_
  · cases res <;> simp [Protocol.depth_bob]
  · exact Nat.add_le_add_right (depth_diffCoordSampleProto_le (n + P) r) 1

private theorem run_caseBSampleProto (n P : ℕ) (r : DiffSampleCoin (n + P)) (x y : BitString n) :
    (caseBSampleProto n P r).run x y =
      match (diffCoordSampleProto (n + P) r).run (bitNot (padZero n P x)) (padZero n P y) with
      | some i => padZero n P y i
      | none => false := by
  rw [caseBSampleProto, Protocol.run_comap, Protocol.run_bind]
  cases h : (diffCoordSampleProto (n + P) r).run (bitNot (padZero n P x)) (padZero n P y) with
  | none => rfl
  | some i =>
    cases hy : padZero n P y i <;> simp [Protocol.run_bob, hy]

private theorem div_add_two_mul_mono {D z₁ z₂ : ℝ} (hD : 0 < D) (hz1 : 0 ≤ z₁) (hle : z₁ ≤ z₂) :
    z₁ / (D + 2 * z₁) ≤ z₂ / (D + 2 * z₂) := by
  have hd1 : 0 < D + 2 * z₁ := by linarith
  have hd2 : 0 < D + 2 * z₂ := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

private theorem lemma20_caseB_one_sixth {n a b : ℕ} {c g : ℝ}
    (hfeas : ESetIncFeasible n a b c g) (hn1 : n1Val n a b c = c)
    (hn2 : n2Val n a b c = (n : ℝ) - a - b + c) :
    ∃ μ : PublicCoin (BitString n) (BitString n) Bool,
      μ.Solves (1 / 6) (PartialRel (setInc n a b c g)) Set.univ Set.univ ∧
        μ.depth ≤ ((7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) *
          Nat.clog 2 (max 2 n)) : ℕ∞) := by
  classical
  obtain ⟨l, u, hlu, hl, hu, han, hbn, hua, hub, hab⟩ := hfeas
  have hg_ge_half : (1 / 2 : ℝ) ≤ g := by
    have h1 : (1 : ℕ) ≤ u - l := Nat.sub_pos_of_lt hlu
    have h1r : (1 : ℝ) ≤ ((u - l : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub hlu.le] at h1r
    linarith
  have hg_pos : 0 < g := by linarith
  have hc_ge : g ≤ c := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith
  have hn12 : n1Val n a b c ≤ n2Val n a b c := n1Val_le_n2Val n a b c
  have hn2_ge_c : c ≤ n2Val n a b c := by linarith
  have hn2_ge_g : g ≤ n2Val n a b c := hc_ge.trans hn2_ge_c
  have hn2_ge_half : (1 / 2 : ℝ) ≤ n2Val n a b c := hg_ge_half.trans hn2_ge_g
  have hc_le_a : c ≤ (a : ℝ) := by
    have : (u : ℝ) ≤ a := by exact_mod_cast hua
    linarith
  have hc_le_b : c ≤ (b : ℝ) := by
    have : (u : ℝ) ≤ b := by exact_mod_cast hub
    linarith
  have ha_pos : 0 < a := by omega
  have hn_pos : 0 < n := by omega
  have hn2_le_n : n2Val n a b c ≤ (n : ℝ) := by
    rw [hn2]
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    linarith
  let P : ℕ := Nat.ceil (2 * n2Val n a b c)
  let n' : ℕ := n + P
  have hP_ge : 2 * n2Val n a b c ≤ (P : ℝ) := Nat.le_ceil _
  have hP_pos : 1 ≤ P := by
    exact_mod_cast (show (1 : ℝ) ≤ P from (by linarith : (1 : ℝ) ≤ 2 * n2Val n a b c).trans hP_ge)
  have hP_lt : (P : ℝ) < 2 * n2Val n a b c + 1 := Nat.ceil_lt_add_one (by linarith)
  have hP_le_4n2 : (P : ℝ) ≤ 4 * n2Val n a b c := by linarith
  have hn'_le_4n : n' ≤ 4 * n := by
    have hP_le_3n : (P : ℝ) ≤ 3 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      linarith
    have hP_nat : P ≤ 3 * n := by exact_mod_cast hP_le_3n
    change n + P ≤ 4 * n
    omega
  let D : ℝ := (n' : ℝ) - a - b
  let m' : ℝ := D + 2 * c
  have hD_eq : D = n2Val n a b c - c + P := by
    dsimp [D, n']; rw [Nat.cast_add, hn2]; ring
  have hm'_eq : m' = P + n1Val n a b c + n2Val n a b c := by
    dsimp [m']; rw [hD_eq, hn1]; ring
  have hD_ge_P : (P : ℝ) ≤ D := by linarith
  have hD_ge_2n2 : 2 * n2Val n a b c ≤ D := hP_ge.trans hD_ge_P
  have hD_pos : 0 < D := by linarith
  have hm'_le_6n2 : m' ≤ 6 * n2Val n a b c := by
    rw [hm'_eq, hn1]; linarith
  have hm'_ge_D : D ≤ m' := by linarith
  have hm'_half : m' / 2 ≤ m' - 2 * g := by
    have : 2 * (m' - 2 * g) - m' = (n2Val n a b c - c) + ((P : ℝ) - 2 * n2Val n a b c) +
        2 * (n2Val n a b c - g) + 2 * (c - g) := by
      rw [hm'_eq, hn1]; ring
    linarith
  have hm'_sub_pos : 0 < m' - 2 * g := by linarith
  have hm'_add_pos : 0 < m' + 2 * g := by linarith
  let p₀ : ℝ := (c - g) / (m' - 2 * g)
  let p₁ : ℝ := (c + g) / (m' + 2 * g)
  let β : ℝ := (p₀ + p₁) / 2
  let ε : ℝ := (p₁ - p₀) / 2
  let ε_half : ℝ := ε / 2
  have hp₀_nonneg : 0 ≤ p₀ := div_nonneg (by linarith) hm'_sub_pos.le
  have hp₁_lt_one : p₁ < 1 := by
    rw [div_lt_one hm'_add_pos]
    linarith
  have hε_eq : ε = g * D / (m' ^ 2 - 4 * g ^ 2) := by
    dsimp [ε, p₀, p₁]
    rw [div_sub_div _ _ hm'_add_pos.ne' hm'_sub_pos.ne']
    have hnum_eq : (c + g) * (m' - 2 * g) - (m' + 2 * g) * (c - g) = 2 * g * D := by
      have hm'_sub : m' - 2 * c = D := by dsimp [m']; ring
      linarith [show (c + g) * (m' - 2 * g) - (m' + 2 * g) * (c - g) = 2 * g * (m' - 2 * c) by ring]
    have hden_eq : (m' + 2 * g) * (m' - 2 * g) = m' ^ 2 - 4 * g ^ 2 := by ring
    rw [hnum_eq, hden_eq, div_div, mul_comm (m' ^ 2 - 4 * g ^ 2) 2, ← div_div]
    have : 2 * g * D / 2 = g * D := by ring
    rw [this]
  have hm'_sq_diff_pos : 0 < m' ^ 2 - 4 * g ^ 2 := by
    have hdiff_eq : (m' + 2 * g) * (m' - 2 * g) = m' ^ 2 - 4 * g ^ 2 := by ring
    rw [← hdiff_eq]
    positivity
  have hε_pos : 0 < ε := by
    rw [hε_eq]
    exact div_pos (mul_pos hg_pos hD_pos) hm'_sq_diff_pos
  have hε_half_pos : 0 < ε_half := div_pos hε_pos two_pos
  have hε_half_le_β : ε_half ≤ β := by
    have hle : ε ≤ β := by
      dsimp [ε, β]
      linarith only [hp₀_nonneg]
    exact (half_le_self hε_pos.le).trans hle
  have hβ_add_ε_half : β + ε_half ≤ 1 := by
    have hsum : β + ε = p₁ := by dsimp [β, ε]; ring
    dsimp [ε_half]
    linarith only [hsum, hp₁_lt_one, hε_pos]
  have hε_ge_inv_n : 1 / (36 * (n : ℝ)) ≤ ε := by
    have h1 : g * D / m' ^ 2 ≤ ε := by
      rw [hε_eq]
      refine div_le_div_of_nonneg_left (mul_pos hg_pos hD_pos).le hm'_sq_diff_pos ?_
      have hg2 : 0 ≤ 4 * g ^ 2 := by positivity
      linarith only [hg2]
    have hnum : n2Val n a b c ≤ g * D := by
      have : (1 / 2 : ℝ) * (2 * n2Val n a b c) ≤ g * D :=
        mul_le_mul hg_ge_half hD_ge_2n2 (by positivity) hg_pos.le
      linarith only [this]
    have hm'_nn : 0 ≤ m' := by linarith only [hD_pos, hm'_ge_D]
    have hden : m' ^ 2 ≤ 36 * (n2Val n a b c) ^ 2 := by
      have hsq : m' ^ 2 ≤ (6 * n2Val n a b c) ^ 2 :=
        pow_le_pow_left₀ hm'_nn hm'_le_6n2 2
      linarith only [hsq]
    have hm'_pos : 0 < m' := by linarith only [hD_pos, hm'_ge_D]
    have hn2_pos : 0 < n2Val n a b c := by linarith only [hg_pos, hn2_ge_g]
    have h2 : 1 / (36 * n2Val n a b c) ≤ g * D / m' ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1 * m' ^ 2 = m' ^ 2 := one_mul _
        _ ≤ 36 * (n2Val n a b c) ^ 2 := hden
        _ = (36 * n2Val n a b c) * n2Val n a b c := by ring
        _ ≤ (36 * n2Val n a b c) * (g * D) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
        _ = (g * D) * (36 * n2Val n a b c) := mul_comm _ _
    have h3 : 1 / (36 * (n : ℝ)) ≤ 1 / (36 * n2Val n a b c) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hn2_le_n])
    exact h3.trans (h2.trans h1)
  have hfact23_err_le : (1 / 2 : ℝ) ^ (11 * diffSampleDepth n' + 60) ≤ ε_half := by
    have hn_le_n' : n ≤ n' := Nat.le_add_right n P
    have hn'_le_pow : n' ≤ 2 ^ diffSampleDepth n' :=
      (Nat.le_pow_clog (by omega : 1 < 2) n').trans
        (Nat.pow_le_pow_right (by omega) (le_max_right 1 _))
    have hn_le_pow : (n : ℝ) ≤ (2 ^ diffSampleDepth n' : ℝ) := by
      exact_mod_cast hn_le_n'.trans hn'_le_pow
    have hpow_le : (1 / 2 : ℝ) ^ (11 * diffSampleDepth n' + 60) ≤
        (1 / 2 : ℝ) ^ (diffSampleDepth n' + 10) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow_eq : (1 / 2 : ℝ) ^ (diffSampleDepth n' + 10) =
        1 / (1024 * (2 ^ diffSampleDepth n' : ℝ)) := by
      rw [pow_add, one_div_pow]
      norm_num [mul_comm]
    have hinv_le : 1 / (1024 * (2 ^ diffSampleDepth n' : ℝ)) ≤ 1 / (72 * (n : ℝ)) := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have hn_pos_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
      nlinarith
    have h72 : 1 / (72 * (n : ℝ)) ≤ ε_half := by
      dsimp [ε_half]
      have : 1 / (72 * (n : ℝ)) = (1 / (36 * (n : ℝ))) / 2 := by ring
      linarith
    exact (hpow_le.trans_eq hpow_eq).trans (hinv_le.trans h72)
  have hgap : ∀ x y : BitString n,
      let p : ℝ := (#(univ.filter fun r : DiffSampleCoin n' ↦
        (caseBSampleProto n P r).run x y = true) : ℝ) / Fintype.card (DiffSampleCoin n')
      (setInc n a b c g x y = some true → p ≤ β - ε_half) ∧
        (setInc n a b c g x y = some false → β + ε_half ≤ p) := by
    intro x y p
    let x' : BitString n' := bitNot (padZero n P x)
    let y' : BitString n' := padZero n P y
    let S_diff := univ.filter fun i : Fin n' ↦ x' i ≠ y' i
    let pIdeal : ℝ := (#(S_diff.filter fun i ↦ y' i = true) : ℝ) / (#S_diff : ℝ)
    have hclose : ∀ (hx : weight x = a) (hy : weight y = b),
        |p - pIdeal| ≤ (1 / 2 : ℝ) ^ (11 * diffSampleDepth n' + 60) ∧
          pIdeal = (weight (bitAnd x y) : ℝ) / (D + 2 * (weight (bitAnd x y) : ℝ)) := by
      intro hx hy
      have hwx' : weight x' = n' - a := by
        dsimp [x']; rw [weight_bitNot_local, weight_padZero, hx]
      have hwy' : weight y' = b := by dsimp [y']; rw [weight_padZero, hy]
      have hne' : x' ≠ y' := by
        intro heq
        have hw_eq := congrArg weight heq
        rw [hwx', hwy'] at hw_eq
        have hD_ge1 : (1 : ℝ) ≤ D := (by linarith : (1 : ℝ) ≤ 2 * n2Val n a b c).trans hD_ge_2n2
        have : n' - a = b := hw_eq
        have hsub : (n' : ℝ) - a = b := by
          have ha_n' : a ≤ n' := han.trans (Nat.le_add_right n P)
          rw [← Nat.cast_sub ha_n']; exact_mod_cast this
        linarith
      have hfilt_eq : (univ.filter fun r : DiffSampleCoin n' ↦
            (caseBSampleProto n P r).run x y = true) =
          (univ.filter fun r : DiffSampleCoin n' ↦
            (match (diffCoordSampleProto n' r).run x' y' with
              | some i => y' i | none => false) = true) := by
        ext r; simp only [mem_filter, mem_univ, true_and, run_caseBSampleProto]
        dsimp only [n', x', y']
        cases (diffCoordSampleProto (n + P) r).run (bitNot (padZero n P x)) (padZero n P y) <;>
          rfl
      have hfact := fact23_diff_coord_sample hne' y'
      change |(#(univ.filter fun r : DiffSampleCoin n' ↦
            (match (diffCoordSampleProto n' r).run x' y' with
              | some i => y' i | none => false) = true) : ℝ) /
          Fintype.card (DiffSampleCoin n') - pIdeal| ≤
        (1 / 2 : ℝ) ^ (11 * diffSampleDepth n' + 60) at hfact
      rw [← hfilt_eq] at hfact
      have hw_and : weight (bitAnd (padZero n P x) y') = weight (bitAnd x y) := by
        dsimp [y']; rw [bitAnd_padZero, weight_padZero]
      have hG_eq : #(S_diff.filter fun i ↦ y' i = true) = weight (bitAnd x y) := by
        rw [← hw_and]
        change #(S_diff.filter fun i ↦ y' i = true) =
          #(univ.filter fun i : Fin n' ↦ bitAnd (padZero n P x) y' i = true)
        congr 1; ext i
        simp only [S_diff, mem_filter, mem_univ, true_and, x', bitNot_apply, bitAnd_apply,
          Bool.and_eq_true]
        cases hpx : padZero n P x i <;> cases hy' : y' i <;> simp [hpx, hy']
      have hS_disj : Disjoint (univ.filter fun i : Fin n' ↦ bitAnd (padZero n P x) y' i = true)
          (univ.filter fun i : Fin n' ↦ bitAnd x' (bitNot y') i = true) := by
        rw [disjoint_filter]
        intro i _ h1 h2
        simp only [x', bitAnd_apply, bitNot_apply, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
        exact Bool.false_ne_true (h2.2.symm.trans h1.2)
      have hS_union : S_diff =
          (univ.filter fun i : Fin n' ↦ bitAnd (padZero n P x) y' i = true) ∪
          (univ.filter fun i : Fin n' ↦ bitAnd x' (bitNot y') i = true) := by
        ext i
        simp only [S_diff, mem_filter, mem_univ, true_and, mem_union, x', bitAnd_apply,
          bitNot_apply, Bool.and_eq_true, Bool.not_eq_true']
        cases hpx : padZero n P x i <;> cases hy' : y' i <;> simp [hpx, hy']
      have hcomp_and : weight (bitAnd x' (bitNot y')) =
          (n' - a) - (b - weight (bitAnd x y)) := by
        rw [weight_bitAnd_bitNot_right_local, hwx']
        have hsum_xy : weight (bitAnd x' y') + weight (bitAnd (padZero n P x) y') = b := by
          have hdisj' : Disjoint (univ.filter fun i : Fin n' ↦ bitAnd x' y' i = true)
              (univ.filter fun i : Fin n' ↦ bitAnd (padZero n P x) y' i = true) := by
            rw [disjoint_filter]; intro i _ h1 h2
            simp only [x', bitAnd_apply, bitNot_apply, Bool.and_eq_true, Bool.not_eq_true']
              at h1 h2
            exact Bool.false_ne_true (h1.1.symm.trans h2.1)
          have hunion' : (univ.filter fun i : Fin n' ↦ bitAnd x' y' i = true) ∪
              (univ.filter fun i : Fin n' ↦ bitAnd (padZero n P x) y' i = true) =
              univ.filter fun i : Fin n' ↦ y' i = true := by
            ext i; simp only [mem_union, mem_filter, mem_univ, true_and, x', bitAnd_apply,
              bitNot_apply, Bool.and_eq_true, Bool.not_eq_true']
            cases padZero n P x i <;> cases y' i <;> simp
          have hu' := card_union_of_disjoint hdisj'
          rw [hunion'] at hu'
          change weight y' = weight (bitAnd x' y') + weight (bitAnd (padZero n P x) y') at hu'
          omega
        rw [hw_and] at hsum_xy
        omega
      have hS_card : (#S_diff : ℝ) = D + 2 * (weight (bitAnd x y) : ℝ) := by
        have hnat : #S_diff = weight (bitAnd x y) + ((n' - a) - (b - weight (bitAnd x y))) := by
          rw [hS_union, card_union_of_disjoint hS_disj]
          change weight (bitAnd (padZero n P x) y') + weight (bitAnd x' (bitNot y')) = _
          rw [hw_and, hcomp_and]
        have hle_b : weight (bitAnd x y) ≤ b := by
          rw [← hy]
          refine card_le_card fun i hi ↦ ?_
          simp only [mem_filter, mem_univ, true_and, bitAnd_apply, Bool.and_eq_true] at hi ⊢
          exact hi.2
        have hsub_le : b - weight (bitAnd x y) ≤ n' - a := by
          have : (n' : ℝ) - a - b = D := rfl
          have : a + b ≤ n' + weight (bitAnd x y) := by
            have hd_ge : (0 : ℝ) ≤ D := hD_pos.le
            have : (a : ℝ) + b ≤ n' := by linarith only [this, hd_ge]
            have : a + b ≤ n' := by exact_mod_cast this
            omega
          omega
        have ha_le_n' : a ≤ n' := han.trans (Nat.le_add_right n P)
        have hnat_r : (#S_diff : ℝ) =
            (weight (bitAnd x y) : ℝ) +
              (((n' : ℝ) - a) - ((b : ℝ) - (weight (bitAnd x y) : ℝ))) := by
          rw [hnat, Nat.cast_add, Nat.cast_sub hsub_le, Nat.cast_sub ha_le_n', Nat.cast_sub hle_b]
        dsimp [D]; linarith only [hnat_r]
      refine ⟨hfact, ?_⟩
      dsimp only [pIdeal]
      rw [hG_eq, hS_card]
    constructor
    · intro htrue
      rw [setInc_apply] at htrue
      split_ifs at htrue with hxy hlo hhi
      · obtain ⟨hc, hid⟩ := hclose hxy.1 hxy.2
        have hp_err : |p - pIdeal| ≤ ε_half := hc.trans hfact23_err_le
        have hid_le : pIdeal ≤ p₀ := by
          rw [hid]
          have h1 := div_add_two_mul_mono hD_pos (Nat.cast_nonneg _) hlo
          have hm'_sub : D + 2 * (c - g) = m' - 2 * g := by dsimp [m']; ring
          rwa [hm'_sub] at h1
        have hp₀_eq : p₀ = β - ε := by dsimp [β, ε]; ring
        have hp_le : p ≤ pIdeal + ε_half := by linarith only [(abs_sub_le_iff.mp hp_err).1]
        dsimp [ε_half] at hp_le ⊢
        linarith only [hp_le, hid_le, hp₀_eq]
      · cases htrue
    · intro hfalse
      rw [setInc_apply] at hfalse
      split_ifs at hfalse with hxy hlo hhi
      · cases hfalse
      · obtain ⟨hc, hid⟩ := hclose hxy.1 hxy.2
        have hp_err : |p - pIdeal| ≤ ε_half := hc.trans hfact23_err_le
        have hid_ge : p₁ ≤ pIdeal := by
          rw [hid]
          have hc_g_nonneg : 0 ≤ c + g := by linarith only [hc_ge, hg_pos]
          have h1 := div_add_two_mul_mono hD_pos hc_g_nonneg hhi
          have hm'_add : D + 2 * (c + g) = m' + 2 * g := by dsimp [m']; ring
          rwa [hm'_add] at h1
        have hp₁_eq : p₁ = β + ε := by dsimp [β, ε]; ring
        have hp_ge : pIdeal - ε_half ≤ p := by linarith only [(abs_sub_le_iff.mp hp_err).2]
        dsimp [ε_half] at hp_ge ⊢
        linarith only [hp_ge, hid_ge, hp₁_eq]
  have hsol_base := gapSampleProto_solves (caseBSampleProto n P)
    (fun r ↦ depth_caseBSampleProto_le n P r) (setInc n a b c g)
    hε_half_pos hε_half_le_β hβ_add_ε_half hgap
  have hT_le : Nat.ceil (12 * β / ε_half ^ 2) ≤
      5185 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) := by
    have hm'_pos : 0 < m' := by linarith only [hD_pos, hm'_ge_D]
    have hβ_le : β ≤ 2 * n1Val n a b c / m' := by
      have hdiff_p : p₁ - p₀ = 2 * ε := by dsimp [ε]; ring
      have hp0_le_p1 : p₀ ≤ p₁ := by linarith only [hdiff_p, hε_pos]
      have hβ_le_p1 : β ≤ p₁ := by dsimp [β]; linarith only [hp0_le_p1]
      have hp1_le : p₁ ≤ (c + g) / m' :=
        div_le_div_of_nonneg_left (by linarith only [hc_ge, hg_pos]) hm'_pos
          (by linarith only [hg_pos])
      have hcg_le : (c + g) / m' ≤ 2 * n1Val n a b c / m' := by
        apply div_le_div_of_nonneg_right _ hm'_pos.le
        rw [hn1]; linarith only [hc_ge]
      exact hβ_le_p1.trans (hp1_le.trans hcg_le)
    have hε_half_ge : g * D / (2 * m' ^ 2) ≤ ε_half := by
      have h1 : g * D / m' ^ 2 ≤ ε := by
        rw [hε_eq]
        refine div_le_div_of_nonneg_left (mul_pos hg_pos hD_pos).le hm'_sq_diff_pos ?_
        have hg2 : 0 ≤ 4 * g ^ 2 := by positivity
        linarith only [hg2]
      have h2 := div_le_div_of_nonneg_right h1 zero_le_two
      simpa [ε_half, div_div, mul_comm] using h2
    have hratio_le : m' / D ≤ 3 := by
      rw [div_le_iff₀ hD_pos]
      have : m' ≤ 3 * D := by linarith only [hm'_le_6n2, hD_ge_2n2]
      linarith only [this]
    have hm'_div_pos : 0 < g * D / (2 * m' ^ 2) := by positivity
    have hβ_nn : 0 ≤ β := by
      have hdiff_p : p₁ - p₀ = 2 * ε := by dsimp [ε]; ring
      have hp0_le_p1 : p₀ ≤ p₁ := by linarith only [hdiff_p, hε_pos]
      dsimp [β]; linarith only [hp₀_nonneg, hp0_le_p1]
    have hn1_pos : 0 < n1Val n a b c := by rw [hn1]; linarith only [hc_ge, hg_pos]
    have hn2_pos : 0 < n2Val n a b c := by linarith only [hg_pos, hn2_ge_g]
    have hval : 12 * β / ε_half ^ 2 ≤ 5184 * (n1Val n a b c * n2Val n a b c / g ^ 2) := by
      calc 12 * β / ε_half ^ 2
          ≤ 12 * (2 * n1Val n a b c / m') / (g * D / (2 * m' ^ 2)) ^ 2 := by
            apply div_le_div₀ (by positivity) (by linarith only [hβ_le]) (by positivity)
            exact pow_le_pow_left₀ hm'_div_pos.le hε_half_ge 2
        _ = 96 * (n1Val n a b c / g ^ 2) * (m' / D) ^ 2 * m' := by
            have hm'_ne : m' ≠ 0 := hm'_pos.ne'
            field_simp [hm'_ne, hD_pos.ne', hg_pos.ne']
            ring
        _ ≤ 96 * (n1Val n a b c / g ^ 2) * 3 ^ 2 * (6 * n2Val n a b c) := by
            have hn1_nn : 0 ≤ n1Val n a b c / g ^ 2 := by positivity
            have hmD_nn : 0 ≤ m' / D := div_nonneg hm'_pos.le hD_pos.le
            have hsq : (m' / D) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ hmD_nn hratio_le 2
            have ha1 : 96 * (n1Val n a b c / g ^ 2) * (m' / D) ^ 2 ≤
                96 * (n1Val n a b c / g ^ 2) * 3 ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
            have ha2 : 96 * (n1Val n a b c / g ^ 2) * (m' / D) ^ 2 * m' ≤
                96 * (n1Val n a b c / g ^ 2) * 3 ^ 2 * m' :=
              mul_le_mul_of_nonneg_right ha1 hm'_pos.le
            exact ha2.trans (mul_le_mul_of_nonneg_left hm'_le_6n2 (by positivity))
        _ = 5184 * (n1Val n a b c * n2Val n a b c / g ^ 2) := by ring
    have hge1 : (1 : ℝ) ≤ n1Val n a b c * n2Val n a b c / g ^ 2 := by
      have hc1 : g ≤ n1Val n a b c := by rw [hn1]; exact hc_ge
      rw [le_div_iff₀ (sq_pos_of_pos hg_pos)]
      nlinarith only [hc1, hn2_ge_g, hg_pos]
    have hceil_ge : (1 : ℝ) ≤ Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) :=
      hge1.trans (Nat.le_ceil _)
    have hbound : 12 * β / ε_half ^ 2 ≤
        ((5185 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) : ℕ) : ℝ) := by
      push_cast
      nlinarith only [hval, hceil_ge, Nat.le_ceil (n1Val n a b c * n2Val n a b c / g ^ 2)]
    exact Nat.ceil_le.mpr hbound
  have hdepth_step : (5 * diffSampleDepth n' + 20) * 32 + 1 ≤ 1200 * Nat.clog 2 (max 2 n) := by
    have hclog_max2 : 1 ≤ Nat.clog 2 (max 2 n) := Nat.clog_pos (by omega : 1 < 2) (by omega)
    have hclog_n' : Nat.clog 2 n' ≤ Nat.clog 2 (max 2 n) + 2 := by
      have h1 : n' ≤ 4 * max 2 n := hn'_le_4n.trans (Nat.mul_le_mul_left 4 (le_max_right 2 n))
      have h2 : Nat.clog 2 n' ≤ Nat.clog 2 (4 * max 2 n) := Nat.clog_mono_right 2 h1
      have h3 : 4 * max 2 n ≤ 2 ^ (Nat.clog 2 (max 2 n) + 2) := by
        rw [pow_add, show 2 ^ 2 = 4 by norm_num, mul_comm]
        exact Nat.mul_le_mul_right 4 (Nat.le_pow_clog (by omega : 1 < 2) (max 2 n))
      exact h2.trans (Nat.clog_le_of_le_pow h3)
    have hds : diffSampleDepth n' ≤ 3 * Nat.clog 2 (max 2 n) := by
      have hds_eq : diffSampleDepth n' = max 1 (Nat.clog 2 n') := rfl
      rw [hds_eq]
      omega
    omega
  refine ⟨_, hsol_base.1, hsol_base.2.trans ?_⟩
  have hmul_le : Nat.ceil (12 * β / ε_half ^ 2) * ((5 * diffSampleDepth n' + 20) * 32 + 1) ≤
      7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) * Nat.clog 2 (max 2 n) := by
    calc Nat.ceil (12 * β / ε_half ^ 2) * ((5 * diffSampleDepth n' + 20) * 32 + 1)
        ≤ (5185 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2)) *
            (1200 * Nat.clog 2 (max 2 n)) := Nat.mul_le_mul hT_le hdepth_step
      _ = 6222000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) *
            Nat.clog 2 (max 2 n) := by ring
      _ ≤ 7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) *
            Nat.clog 2 (max 2 n) := by gcongr; omega
  exact_mod_cast hmul_le

/-! ### Lemma 20 (Symmetry Dispatch & Error Reduction) -/

private theorem lemma20_when_c_eq_n1 {n a b : ℕ} {c g : ℝ}
    (hfeas : ESetIncFeasible n a b c g) (hn1 : n1Val n a b c = c) :
    ∃ μ : PublicCoin (BitString n) (BitString n) Bool,
      μ.Solves (1 / 6) (PartialRel (setInc n a b c g)) Set.univ Set.univ ∧
        μ.depth ≤ ((7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) *
          Nat.clog 2 (max 2 n)) : ℕ∞) := by
  rcases n2Val_ne_n1Val_options (n := n) (a := a) (b := b) c hn1 with hn2 | hn2 | hn2
  · exact lemma20_caseA_one_sixth hfeas hn1 hn2
  · have hfeas' := esetIncFeasible_swap_local hfeas
    obtain ⟨hn1', hn2'⟩ := n1Val_n2Val_swap_local (n := n) (a := a) (b := b) c
    obtain ⟨μ, hsol, hdepth⟩ := lemma20_caseA_one_sixth hfeas' (hn1'.trans hn1) (hn2'.trans hn2)
    obtain ⟨hsol', hdepth'⟩ := publicCoin_swapPlayers_setInc hsol
    refine ⟨_, hsol', hdepth'.trans (hdepth.trans_eq ?_)⟩
    rw [hn1', hn2']
  · exact lemma20_caseB_one_sixth hfeas hn1 hn2

private theorem lemma20_one_sixth {n a b : ℕ} {c g : ℝ} (hfeas : ESetIncFeasible n a b c g) :
    ∃ μ : PublicCoin (BitString n) (BitString n) Bool,
      μ.Solves (1 / 6) (PartialRel (setInc n a b c g)) Set.univ Set.univ ∧
        μ.depth ≤ ((7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) *
          Nat.clog 2 (max 2 n)) : ℕ∞) := by
  have ⟨l, u, hlu, hl, hu, ha, hb, _⟩ := hfeas
  have hg_pos : 0 < g := by
    have : (l : ℝ) < u := by exact_mod_cast hlu
    linarith
  have hmem : n1Val n a b c = c ∨ n1Val n a b c = (a : ℝ) - c ∨
      n1Val n a b c = (b : ℝ) - c ∨ n1Val n a b c = (n : ℝ) - a - b + c := by
    change min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)) = _ ∨ _
    rcases min_choice (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
        with hm | hm
    · rcases min_choice ((a : ℝ) - c) c with h1 | h1
      · right; left; exact hm.trans h1
      · left; exact hm.trans h1
    · rcases min_choice ((b : ℝ) - c) ((n : ℝ) - a - b + c) with h2 | h2
      · right; right; left; exact hm.trans h2
      · right; right; right; exact hm.trans h2
  rcases hmem with hc | hc | hc | hc
  · exact lemma20_when_c_eq_n1 hfeas hc
  · obtain ⟨hn1', hn2'⟩ := n1Val_n2Val_flip_right_local hb c
    obtain ⟨μ, hsol, hdepth⟩ := lemma20_when_c_eq_n1 (esetIncFeasible_flip_right_local hfeas)
      (hn1'.trans hc)
    obtain ⟨hsol', hdepth'⟩ := publicCoin_flipBob_setInc hb hg_pos hsol
    refine ⟨_, hsol', hdepth'.trans (hdepth.trans_eq ?_)⟩
    rw [hn1', hn2']
  · obtain ⟨hn1', hn2'⟩ := n1Val_n2Val_flip_left_local ha c
    obtain ⟨μ, hsol, hdepth⟩ := lemma20_when_c_eq_n1 (esetIncFeasible_flip_left_local hfeas)
      (hn1'.trans hc)
    obtain ⟨hsol', hdepth'⟩ := publicCoin_flipAlice_setInc ha hg_pos hsol
    refine ⟨_, hsol', hdepth'.trans (hdepth.trans_eq ?_)⟩
    rw [hn1', hn2']
  · obtain ⟨hn1', hn2'⟩ := n1Val_n2Val_flip_both_local ha hb c
    obtain ⟨μ, hsol, hdepth⟩ := lemma20_when_c_eq_n1 (esetIncFeasible_flip_both_local hfeas)
      (hn1'.trans hc)
    obtain ⟨hsol', hdepth'⟩ := publicCoin_flipBoth_setInc ha hb hg_pos hsol
    refine ⟨_, hsol', hdepth'.trans (hdepth.trans_eq ?_)⟩
    rw [hn1', hn2']

/-- **Lemma 20 (Classical Upper Bound, amplified for Theorem 14)**: for every feasible
`SetInc_{a,b,c,g}^n` instance, there exists a public-coin randomized protocol solving
`SetInc_{a,b,c,g}^n` with error at most `1 / (6 * log₂ (max 2 n))` and communication complexity at
most `C * ⌈n₁ n₂ / g²⌉ * ⌈log₂ (max 2 n)⌉ * ⌈log₂ (max 4 ⌈log₂ (max 2 n)⌉)⌉`. -/
theorem lemma20_setInc_classical {n a b : ℕ} {c g : ℝ} (hfeas : ESetIncFeasible n a b c g) :
    PublicCoin.ecomplexity (1 / (6 * Real.logb 2 (max 2 n)))
        (PartialRel (setInc n a b c g)) Set.univ Set.univ ≤
      ((84000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) *
        Nat.clog 2 (max 2 n) * Nat.clog 2 (max 4 (Nat.clog 2 (max 2 n)))) : ℕ∞) := by
  obtain ⟨μ, hsol, hdepth⟩ := lemma20_one_sixth hfeas
  let L := Nat.clog 2 (max 2 n)
  let K := 6 * L
  let r := 2 * Nat.clog 2 K
  have hL_ge1 : 1 ≤ L := Nat.clog_pos (by omega : 1 < 2) (by omega : 1 < max 2 n)
  have hK_ge1 : 1 ≤ K := by omega
  have hamp := publicCoin_amplify_partialRel (setInc n a b c g) hsol hdepth r
  have herr_le : (5 / 9 : ℝ) ^ r ≤ 1 / (6 * Real.logb 2 (max 2 n)) := by
    have hpow1 : (5 / 9 : ℝ) ^ r = (25 / 81 : ℝ) ^ (Nat.clog 2 K) := by
      dsimp [r]; rw [pow_mul]; norm_num
    have hpow2 : (25 / 81 : ℝ) ^ (Nat.clog 2 K) ≤ (1 / 2 : ℝ) ^ (Nat.clog 2 K) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hpow3 : (1 / 2 : ℝ) ^ (Nat.clog 2 K) = 1 / ((2 ^ Nat.clog 2 K : ℕ) : ℝ) := by
      rw [one_div_pow]; push_cast; rfl
    have hK_le : (K : ℝ) ≤ (2 ^ Nat.clog 2 K : ℕ) := by
      exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) K
    have hpow4 : 1 / ((2 ^ Nat.clog 2 K : ℕ) : ℝ) ≤ 1 / (K : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast hK_ge1) hK_le
    have hmax_gt1 : (1 : ℝ) < max 2 (n : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hlog_pos : 0 < Real.logb 2 (max 2 (n : ℝ)) := Real.logb_pos (by norm_num) hmax_gt1
    have hlog_le_L : Real.logb 2 (max 2 (n : ℝ)) ≤ (L : ℝ) := by
      have hpow_max : max (2 : ℝ) (n : ℝ) ≤ (2 : ℝ) ^ L := by
        have hnat : ((max 2 n : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
          exact_mod_cast Nat.le_pow_clog (by omega : 1 < 2) (max 2 n)
        simpa only [Nat.cast_max, Nat.cast_ofNat] using hnat
      have hlog_pow := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (by linarith only [hmax_gt1]) hpow_max
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_pow
    have hpow5 : 1 / (K : ℝ) ≤ 1 / (6 * Real.logb 2 (max 2 (n : ℝ))) := by
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      dsimp [K]; push_cast; linarith only [hlog_le_L]
    exact hpow1.le.trans (hpow2.trans (hpow3.le.trans (hpow4.trans hpow5)))
  have hsol_final : (μ.amplify r).Solves (1 / (6 * Real.logb 2 (max 2 n)))
      (PartialRel (setInc n a b c g)) Set.univ Set.univ :=
    hamp.1.mono herr_le subset_rfl subset_rfl
  have hr_le : 2 * r ≤ 12 * Nat.clog 2 (max 4 L) := by
    have hclog_4L : 2 ≤ Nat.clog 2 (max 4 L) := by
      have h4 : Nat.clog 2 4 ≤ Nat.clog 2 (max 4 L) := Nat.clog_mono_right 2 (le_max_left 4 L)
      have h4eq : Nat.clog 2 4 = 2 := by decide
      omega
    have hK_le_pow : K ≤ 2 ^ (Nat.clog 2 (max 4 L) + 3) := by
      have h1 : 8 * max 4 L ≤ 8 * 2 ^ Nat.clog 2 (max 4 L) :=
        Nat.mul_le_mul_left 8 (Nat.le_pow_clog (by omega : 1 < 2) (max 4 L))
      have hK_8 : K ≤ 8 * max 4 L := by
        have : L ≤ max 4 L := le_max_right 4 L
        omega
      calc K ≤ 8 * max 4 L := hK_8
        _ ≤ 8 * 2 ^ Nat.clog 2 (max 4 L) := h1
        _ = 2 ^ (Nat.clog 2 (max 4 L) + 3) := by rw [pow_add]; ring
    have hclog_K : Nat.clog 2 K ≤ Nat.clog 2 (max 4 L) + 3 := Nat.clog_le_of_le_pow hK_le_pow
    have : 2 * r = 4 * Nat.clog 2 K := by dsimp [r]; ring
    omega
  refine (PublicCoin.ecomplexity_le_depth hsol_final).trans (hamp.2.trans ?_)
  have hmul : 2 * r * (7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) * L) ≤
      84000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) * L * Nat.clog 2 (max 4 L) := by
    calc 2 * r * (7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) * L)
        ≤ (12 * Nat.clog 2 (max 4 L)) *
            (7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) * L) :=
          Nat.mul_le_mul_right _ hr_le
      _ = 84000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) * L *
            Nat.clog 2 (max 4 L) := by ring
  exact_mod_cast hmul

/-- **Lemma 20 (Bounded-error `1/3` version)**: `R(SetInc_{a,b,c,g}^n) ≤ O((n₁ n₂ / g²) log n)`. -/
theorem lemma20_setInc_one_third {n a b : ℕ} {c g : ℝ} (hfeas : ESetIncFeasible n a b c g) :
    randComplexity (setInc n a b c g) ≤
      ((7000000 * Nat.ceil (n1Val n a b c * n2Val n a b c / g ^ 2) *
        Nat.clog 2 (max 2 n)) : ℕ∞) := by
  obtain ⟨μ, hsol, hdepth⟩ := lemma20_one_sixth hfeas
  exact (PublicCoin.ecomplexity_le_depth (hsol.mono (by norm_num) subset_rfl subset_rfl)).trans
    hdepth

end Papers.lipics_stacs_2024_39
