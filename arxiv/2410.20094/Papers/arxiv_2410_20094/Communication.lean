module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Amplification
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_20094.QuantumComm

import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Randomized Communication Complexity and Quantum Simulation

Formalization of the classical communication preliminaries (Section 2.8) of Alexander A. Sherstov
and Andrey A. Storozhenko, *The Communication Complexity of Approximating Matrix Rank*
(`arXiv:2410.20094`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.partialRel`, `rcc`, `expectedSign`: public-coin randomized
  communication complexity `R_ε(F)` for partial Boolean functions `F : X → Y → Option Bool` via
  `Cslib.Communication.PublicCoin`.

## Main results

* `rcc_le_of_reduction`, `rcc_neg`, `rcc_swap`, `rcc_anti`: closure properties of `R_ε`.
* `rcc_le_of_distinguisher` (`prop:shift-probab`): converting a randomized distinguisher into a
  protocol for `F`.
* `rcc_equality_le`: `R_ε(EQ) ≤ 2 ⌈log₂(1/ε)⌉` for any finite domain.
* `qcc_le_two_mul_rcc`: simulating any depth-`c` public-coin classical protocol by a `2c`-qubit
  entangled quantum protocol (`Q*_ε(F) ≤ 2 R_ε(F)`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix Cslib.Communication Cslib.Probability

/-! ### Classical public-coin randomized communication complexity for partial functions -/

section ClassicalComm

variable {X Y X' Y' : Type*}

/-- Relation corresponding to a partial Boolean function `F : X → Y → Option Bool`:
any output is acceptable when `F x y = none`, and output must equal `b₀` when `F x y = some b₀`. -/
def partialRel (F : X → Y → Option Bool) (x : X) (y : Y) (b : Bool) : Prop :=
  ∀ b₀, F x y = some b₀ → b = b₀

/-- `ε`-error public-coin randomized communication complexity `R_ε(F)` of a partial Boolean
function `F : X → Y → Option Bool`, backed by `Cslib.Communication.PublicCoin.ecomplexity`. -/
noncomputable def rcc (ε : ℝ) (F : X → Y → Option Bool) : ℕ∞ :=
  PublicCoin.ecomplexity ε (partialRel F) Set.univ Set.univ

/-- Monotonicity of `rcc` in the error parameter. -/
theorem rcc_anti {F : X → Y → Option Bool} {ε ε' : ℝ} (hε : ε ≤ ε') :
    rcc ε' F ≤ rcc ε F :=
  PublicCoin.ecomplexity_anti hε

/-- Upper bound on `rcc` from a witnessing public-coin protocol. -/
theorem rcc_le_depth {F : X → Y → Option Bool} {ε : ℝ} {μ : PublicCoin X Y Bool}
    (hμ : μ.Solves ε (partialRel F) Set.univ Set.univ) :
    rcc ε F ≤ μ.depth :=
  PublicCoin.ecomplexity_le_depth hμ

/-- Characterization of `rcc ε F ≤ k`. -/
theorem rcc_le_iff {F : X → Y → Option Bool} {ε : ℝ} {k : ℕ} :
    rcc ε F ≤ k ↔
      ∃ μ : PublicCoin X Y Bool, μ.Solves ε (partialRel F) Set.univ Set.univ ∧ μ.depth ≤ k :=
  PublicCoin.ecomplexity_le_iff

/-- Characterization of `k ≤ rcc ε F`. -/
theorem le_rcc_iff {F : X → Y → Option Bool} {ε : ℝ} {k : ℕ∞} :
    k ≤ rcc ε F ↔
      ∀ μ : PublicCoin X Y Bool, μ.Solves ε (partialRel F) Set.univ Set.univ → k ≤ μ.depth :=
  PublicCoin.le_ecomplexity_iff

/-- Simplified criterion for a public-coin protocol to solve a partial Boolean function `F`. -/
theorem publicCoin_solves_partialRel_iff {μ : PublicCoin X Y Bool} {ε : ℝ} (hε : 0 ≤ ε)
    {F : X → Y → Option Bool} :
    μ.Solves ε (partialRel F) Set.univ Set.univ ↔
      ∀ x y b, F x y = some b →
        (μ.toOuterMeasure {p | p.run x y ≠ b}).toReal ≤ ε := by
  constructor
  · intro h x y b hF
    have hx := h x trivial y trivial
    have hset : {p : Protocol X Y Bool | ¬partialRel F x y (p.run x y)} =
        {p : Protocol X Y Bool | p.run x y ≠ b} := by
      ext p; simp [partialRel, hF]
    simpa [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, hset] using hx
  · intro h x _ y _
    cases hF : F x y with
    | none =>
      have hset : {p : Protocol X Y Bool | ¬partialRel F x y (p.run x y)} = ∅ := by
        ext p; simp [partialRel, hF]
      simpa [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, hset] using hε
    | some b =>
      have hset : {p : Protocol X Y Bool | ¬partialRel F x y (p.run x y)} =
          {p : Protocol X Y Bool | p.run x y ≠ b} := by
        ext p; simp [partialRel, hF]
      simpa [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, hset] using h x y b hF

/-- Monotonicity of `rcc` under communication-free reductions. -/
theorem rcc_le_of_reduction {F : X → Y → Option Bool} {F' : X' → Y' → Option Bool}
    {ε : ℝ} (hε : 0 ≤ ε) (hred : CommReduces F F') :
    rcc ε F ≤ rcc ε F' := by
  rcases hred with ⟨α, β, hαβ⟩
  refine le_rcc_iff.mpr fun μ hμ ↦ ?_
  let μ' : PublicCoin X Y Bool := μ.map (Protocol.comap α β)
  have hsol : μ'.Solves ε (partialRel F) Set.univ Set.univ := by
    rw [publicCoin_solves_partialRel_iff hε]
    intro x y b hF
    have hF' := hαβ x y b hF
    have hμ' := (publicCoin_solves_partialRel_iff hε).mp hμ (α x) (β y) b hF'
    have hpre : (Protocol.comap α β) ⁻¹' {p : Protocol X Y Bool | p.run x y ≠ b} =
        {p : Protocol X' Y' Bool | p.run (α x) (β y) ≠ b} := by
      ext p; simp [Protocol.run_comap]
    simpa [μ', PMF.toOuterMeasure_map_apply, hpre] using hμ'
  have hdepth : μ'.depth ≤ μ.depth := by
    refine PublicCoin.depth_le_iff.mpr fun p hp ↦ ?_
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    simpa [Protocol.depth_comap] using PublicCoin.depth_le_depth hq
  exact (rcc_le_depth hsol).trans hdepth

/-- Negating a partial Boolean function preserves `rcc`. -/
theorem rcc_neg {F : X → Y → Option Bool} {ε : ℝ} (hε : 0 ≤ ε) :
    rcc ε (fun x y ↦ (F x y).map (! ·)) = rcc ε F := by
  have hle (G : X → Y → Option Bool) :
      rcc ε (fun x y ↦ (G x y).map (! ·)) ≤ rcc ε G := by
    refine le_rcc_iff.mpr fun μ hμ ↦ ?_
    let μ' : PublicCoin X Y Bool := μ.map (Protocol.map (! ·))
    have hsol : μ'.Solves ε (partialRel (fun x y ↦ (G x y).map (! ·))) Set.univ Set.univ := by
      rw [publicCoin_solves_partialRel_iff hε]
      intro x y b hG
      cases h : G x y with
      | none => simp [h] at hG
      | some b₀ =>
        simp only [h, Option.map_some, Option.some.injEq] at hG
        subst hG
        have hμ' := (publicCoin_solves_partialRel_iff hε).mp hμ x y b₀ h
        have hpre : (Protocol.map (! ·)) ⁻¹' {p : Protocol X Y Bool | p.run x y ≠ !b₀} =
            {p : Protocol X Y Bool | p.run x y ≠ b₀} := by
          ext p
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_map]
          cases p.run x y <;> cases b₀ <;> simp
        dsimp only [μ']
        rw [PMF.toOuterMeasure_map_apply, hpre]
        exact hμ'
    have hdepth : μ'.depth ≤ μ.depth := by
      refine PublicCoin.depth_le_iff.mpr fun p hp ↦ ?_
      obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      simpa [Protocol.depth_map] using PublicCoin.depth_le_depth hq
    exact (rcc_le_depth hsol).trans hdepth
  apply le_antisymm (hle F)
  have hinv : (fun x y ↦ ((F x y).map (! ·)).map (! ·)) = F := by
    ext x y; cases F x y <;> simp
  simpa only [hinv] using hle (fun x y ↦ (F x y).map (! ·))

private theorem rcc_swap_le {A B : Type*} {G : A → B → Option Bool} {ε : ℝ} (hε : 0 ≤ ε) :
    rcc ε (fun y x ↦ G x y) ≤ rcc ε G := by
  refine le_rcc_iff.mpr fun μ hμ ↦ ?_
  let μ' : PublicCoin B A Bool := μ.map Protocol.swapPlayers
  have hsol : μ'.Solves ε (partialRel (fun y x ↦ G x y)) Set.univ Set.univ := by
    rw [publicCoin_solves_partialRel_iff hε]
    intro y x b hG
    have hμ' := (publicCoin_solves_partialRel_iff hε).mp hμ x y b hG
    have hpre : Protocol.swapPlayers ⁻¹' {p : Protocol B A Bool | p.run y x ≠ b} =
        {p : Protocol A B Bool | p.run x y ≠ b} := by
      ext p; simp [Protocol.run_swapPlayers]
    dsimp only [μ']
    rw [PMF.toOuterMeasure_map_apply, hpre]
    exact hμ'
  have hdepth : μ'.depth ≤ μ.depth := by
    refine PublicCoin.depth_le_iff.mpr fun p hp ↦ ?_
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    simpa [Protocol.depth_swapPlayers] using PublicCoin.depth_le_depth hq
  exact (rcc_le_depth hsol).trans hdepth

/-- Swapping Alice and Bob preserves `rcc`. -/
theorem rcc_swap {F : X → Y → Option Bool} {ε : ℝ} (hε : 0 ≤ ε) :
    rcc ε (fun y x ↦ F x y) = rcc ε F :=
  le_antisymm (rcc_swap_le hε) (rcc_swap_le (G := fun y x ↦ F x y) hε)

/-- Expected `±1` output of a public-coin Boolean protocol `μ` on `(x, y)` (representing `true ↦ 1`,
`false ↦ -1`). -/
@[expose] noncomputable def expectedSign (μ : PublicCoin X Y Bool) (x : X) (y : Y) : ℝ :=
  2 * (μ.toOuterMeasure {p | p.run x y = true}).toReal - 1

/-- Probability formula for `expectedSign`. -/
theorem expectedSign_eq_two_mul_sub_one (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    expectedSign μ x y = 2 * (μ.toOuterMeasure {p | p.run x y = true}).toReal - 1 := rfl

/-- Error probability for outputting `true` in terms of `expectedSign`. -/
theorem prob_ne_true_eq_expectedSign (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    (μ.toOuterMeasure {p | p.run x y ≠ true}).toReal = (1 - expectedSign μ x y) / 2 := by
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ {p | p.run x y = true}
  have hset : ({p : Protocol X Y Bool | p.run x y = true})ᶜ =
      {p : Protocol X Y Bool | p.run x y ≠ true} := rfl
  rw [hset] at hcompl
  rw [expectedSign]
  linarith

/-- Error probability for outputting `false` in terms of `expectedSign`. -/
theorem prob_ne_false_eq_expectedSign (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    (μ.toOuterMeasure {p | p.run x y ≠ false}).toReal = (1 + expectedSign μ x y) / 2 := by
  have hset : {p : Protocol X Y Bool | p.run x y ≠ false} =
      {p : Protocol X Y Bool | p.run x y = true} := by
    ext p; cases p.run x y <;> simp
  rw [hset, expectedSign]
  linarith

/-- **Distinguisher-to-protocol conversion** (`prop:shift-probab`, `ff-rank.tex:2391`):
if a cost-`c` public-coin protocol `μ` has `E[μ(x, y)] ≤ α` on `F⁻¹(-1)` and
`E[μ(x, y)] ≥ β` on `F⁻¹(+1)` for `-1 ≤ α ≤ β ≤ 1`, then
`R_{1/2 - (β - α)/8}(F) ≤ c`. -/
theorem rcc_le_of_distinguisher {F : X → Y → Option Bool} {c : ℕ}
    {μ : PublicCoin X Y Bool} (hdepth : μ.depth ≤ c)
    {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (hminus : ∀ x y, F x y = some false → expectedSign μ x y ≤ α)
    (hplus : ∀ x y, F x y = some true → β ≤ expectedSign μ x y) :
    rcc (1 / 2 - (β - α) / 8) F ≤ c := by
  classical
  let p : ℝ := |α + β| / (2 + |α + β|)
  have hp_nonneg : 0 ≤ p := by positivity
  have hden_pos : 0 < 2 + |α + β| := by linarith [abs_nonneg (α + β)]
  have hp_le_one : p ≤ 1 := by
    rw [div_le_one hden_pos]; linarith
  let pNN : NNReal := ⟨p, hp_nonneg⟩
  have hpNN_le : pNN ≤ 1 := hp_le_one
  let b0 : Bool := decide (α + β < 0)
  let coin : PMF Bool :=
    PMF.ofFintype (fun flag ↦ if flag then (pNN : ENNReal) else ((1 - pNN : NNReal) : ENNReal))
      (by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        norm_cast
        exact add_tsub_cancel_of_le hpNN_le)
  let μ' : PublicCoin X Y Bool :=
    coin.bind fun flag ↦
      if flag then PMF.pure (Protocol.output b0) else μ
  have hdepth' : μ'.depth ≤ c := by
    refine PublicCoin.depth_le_iff.mpr fun q hq ↦ ?_
    obtain ⟨flag, _, hqf⟩ := (PMF.mem_support_bind_iff _ _ _).mp hq
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte] at hqf
      exact (PublicCoin.depth_le_depth hqf).trans hdepth
    · simp only [↓reduceIte, PMF.mem_support_pure_iff] at hqf
      subst hqf
      simp
  have hprob_bind (s : Set (Protocol X Y Bool)) :
      (μ'.toOuterMeasure s).toReal =
        p * (if Protocol.output b0 ∈ s then (1 : ℝ) else 0) +
        (1 - p) * (μ.toOuterMeasure s).toReal := by
    have h1 : μ'.toOuterMeasure s =
        (pNN : ENNReal) * ((PMF.pure (Protocol.output b0)).toOuterMeasure s) +
        ((1 - pNN : NNReal) : ENNReal) * (μ.toOuterMeasure s) := by
      rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool]
      simp [coin, PMF.ofFintype_apply]
    have hne1 : (pNN : ENNReal) * ((PMF.pure (Protocol.output b0)).toOuterMeasure s) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    have hne2 : ((1 - pNN : NNReal) : ENNReal) * (μ.toOuterMeasure s) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    rw [h1, ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub hpNN_le, NNReal.coe_one]
    congr 1
    congr 1
    rw [PMF.toOuterMeasure_pure_apply]
    by_cases hmem : Protocol.output b0 ∈ s <;> simp [hmem]
  have hexp' (x : X) (y : Y) :
      expectedSign μ' x y = p * signVal b0 + (1 - p) * expectedSign μ x y := by
    rw [expectedSign, expectedSign, hprob_bind]
    have hmem : Protocol.output b0 ∈ {q : Protocol X Y Bool | q.run x y = true} ↔ b0 = true := by
      simp
    simp only [hmem]
    cases b0 <;> simp [signVal_true, signVal_false] <;> ring
  have hpsign : p * signVal b0 = -(α + β) / (2 + |α + β|) := by
    by_cases hlt : α + β < 0
    · have hb : b0 = true := by simp [b0, hlt]
      rw [hb, signVal_true, mul_one]
      simp only [p, abs_of_neg hlt]
    · push Not at hlt
      have hb : b0 = false := by simp [b0, not_lt.mpr hlt]
      rw [hb, signVal_false]
      dsimp only [p]
      rw [abs_of_nonneg hlt]
      ring
  have h1mp : 1 - p = 2 / (2 + |α + β|) := by
    dsimp only [p]; field_simp [hden_pos.ne']; ring
  have hden_le4 : 2 + |α + β| ≤ 4 := by
    have : |α + β| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hε_nn : 0 ≤ 1 / 2 - (β - α) / 8 := by linarith
  have hsol : μ'.Solves (1 / 2 - (β - α) / 8) (partialRel F) Set.univ Set.univ := by
    rw [publicCoin_solves_partialRel_iff hε_nn]
    intro x y b hF
    cases b
    · rw [prob_ne_false_eq_expectedSign, hexp', hpsign, h1mp]
      have hle1 : -(α + β) / (2 + |α + β|) + 2 / (2 + |α + β|) * expectedSign μ x y ≤
          (α - β) / (2 + |α + β|) := by
        have hm := hminus x y hF
        have hpos : 0 ≤ 2 / (2 + |α + β|) := by positivity
        have h1 : 2 / (2 + |α + β|) * expectedSign μ x y ≤ 2 / (2 + |α + β|) * α :=
          mul_le_mul_of_nonneg_left hm hpos
        have h2 : -(α + β) / (2 + |α + β|) + 2 / (2 + |α + β|) * α =
            (α - β) / (2 + |α + β|) := by field_simp [hden_pos.ne']; ring
        linarith
      have hle2 : (α - β) / (2 + |α + β|) ≤ -(β - α) / 4 := by
        rw [show α - β = -(β - α) by ring, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by linarith) hden_pos hden_le4
      linarith
    · rw [prob_ne_true_eq_expectedSign, hexp', hpsign, h1mp]
      have hge1 : (β - α) / (2 + |α + β|) ≤
          -(α + β) / (2 + |α + β|) + 2 / (2 + |α + β|) * expectedSign μ x y := by
        have hp' := hplus x y hF
        have hpos : 0 ≤ 2 / (2 + |α + β|) := by positivity
        have h1 : 2 / (2 + |α + β|) * β ≤ 2 / (2 + |α + β|) * expectedSign μ x y :=
          mul_le_mul_of_nonneg_left hp' hpos
        have h2 : -(α + β) / (2 + |α + β|) + 2 / (2 + |α + β|) * β =
            (β - α) / (2 + |α + β|) := by field_simp [hden_pos.ne']; ring
        linarith
      have hge2 : (β - α) / 4 ≤ (β - α) / (2 + |α + β|) :=
        div_le_div_of_nonneg_left (by linarith) hden_pos hden_le4
      linarith
  exact (rcc_le_depth hsol).trans hdepth'

/-- **Randomized communication complexity of equality**: for any finite type `X` and `ε ∈ (0, 1]`,
`R_ε(EQ_X) ≤ 2 ⌈log₂(1/ε)⌉₊`. -/
theorem rcc_equality_le [Finite X] [DecidableEq X] {ε : ℝ} (hε : 0 < ε) :
    rcc ε (fun x y : X ↦ some (decide (x = y))) ≤ 2 * Nat.ceil (Real.logb 2 (1 / ε)) := by
  let := Fintype.ofFinite X
  let k := Nat.ceil (Real.logb 2 (1 / ε))
  let oneRound : (X → Bool) → Protocol X X Bool := fun h ↦
    Protocol.alice (fun x ↦ h x)
      (Protocol.bob (fun y ↦ !h y) (Protocol.output false) (Protocol.output true))
      (Protocol.bob (fun y ↦ h y) (Protocol.output false) (Protocol.output true))
  have hone_run (h : X → Bool) (x y : X) : (oneRound h).run x y = decide (h x = h y) := by
    simp only [oneRound, Protocol.run_alice, Protocol.run_bob, Protocol.run_output]
    cases h x <;> cases h y <;> rfl
  have hone_depth (h : X → Bool) : (oneRound h).depth = 2 := rfl
  let stepPMF : PublicCoin X X Bool := (PMF.uniformOfFintype (X → Bool)).map oneRound
  let μ : PublicCoin X X Bool :=
    (PMF.iid stepPMF k).map fun ps ↦
      Protocol.runAll ps (fun v ↦ decide (∀ i : Fin k, v i = true))
  have hdepth : μ.depth ≤ 2 * k := by
    refine PublicCoin.depth_le_iff.mpr fun p hp ↦ ?_
    obtain ⟨ps, hps, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    have hps_le (i : Fin k) : (ps i).depth ≤ 2 := by
      have hi := (PMF.mem_support_iid_iff _ _).mp hps i
      obtain ⟨h, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
      rw [← heq]
      exact (hone_depth h).le
    have hle := Protocol.depth_runAll_le hps_le (g := fun v ↦ decide (∀ i : Fin k, v i = true))
    exact_mod_cast (hle.trans (by ring_nf; rfl))
  have hsol : μ.Solves ε (partialRel (fun x y : X ↦ some (decide (x = y)))) Set.univ Set.univ := by
    rw [publicCoin_solves_partialRel_iff hε.le]
    intro x y b hF
    simp only [Option.some.injEq] at hF
    subst hF
    by_cases hxy : x = y
    · subst hxy
      have hzero : μ.toOuterMeasure {p | p.run x x ≠ decide (x = x)} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff]
        rw [Set.disjoint_left]
        intro p hp hmem
        obtain ⟨ps, hps, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
        have hall : ∀ i : Fin k, (ps i).run x x = true := fun i ↦ by
          have hi := (PMF.mem_support_iid_iff _ _).mp hps i
          obtain ⟨h, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hi
          rw [← heq]
          simp [hone_run]
        simp only [Set.mem_ofPred_eq, Protocol.run_runAll, decide_true, ne_eq] at hmem
        exact hmem (by simp [hall])
      rw [hzero, ENNReal.toReal_zero]
      exact hε.le
    · have hdec : decide (x = y) = false := decide_eq_false hxy
      rw [hdec]
      have hstep_true : (stepPMF.toOuterMeasure {p | p.run x y = true}).toReal = 1 / 2 := by
        rw [PMF.toOuterMeasure_map_apply]
        have hpre : oneRound ⁻¹' {p | p.run x y = true} = {h : X → Bool | h x = h y} := by
          ext h; simp [hone_run]
        rw [hpre, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        have hunif (h : X → Bool) :
            ((PMF.uniformOfFintype (X → Bool)) h).toReal = (Fintype.card (X → Bool) : ℝ)⁻¹ := by
          simp [PMF.uniformOfFintype_apply]
        simp_rw [hunif]
        have hcard : #{h : X → Bool | h x = h y} * 2 = Fintype.card (X → Bool) := by
          have hbij : #{h : X → Bool | h x = h y} = #{h : X → Bool | h x ≠ h y} := by
            refine Finset.card_bij (fun h _ ↦ Function.update h x (!h x))
              (fun h hh ↦ ?_) (fun h₁ _ h₂ _ heq ↦ ?_) (fun h hh ↦ ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
              simp [Function.update_self, Function.update_of_ne (Ne.symm hxy), hh]
            · ext z
              by_cases hzx : z = x
              · subst hzx
                have := congrFun heq z
                simp only [Function.update_self, Bool.not_inj_iff] at this
                exact this
              · have := congrFun heq z
                simpa [Function.update_of_ne hzx] using this
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
              refine ⟨Function.update h x (!h x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simp only [Function.update_self, Function.update_of_ne (Ne.symm hxy)]
                cases hx : h x <;> cases hy : h y <;> simp_all
              · ext z
                by_cases hzx : z = x
                · subst hzx; simp
                · simp [Function.update_of_ne hzx]
          have htot :=
            Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (X → Bool)))
              (fun h : X → Bool ↦ h x = h y)
          rw [Finset.card_univ] at htot
          simp only [ne_eq] at hbij
          omega
        have hsum :
            (∑ h : X → Bool, if h x = h y then (Fintype.card (X → Bool) : ℝ)⁻¹ else 0) =
            (#{h : X → Bool | h x = h y} : ℝ) * (Fintype.card (X → Bool) : ℝ)⁻¹ := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hpos : (0 : ℝ) < Fintype.card (X → Bool) := by
          exact_mod_cast Fintype.card_pos (α := X → Bool)
        have hcardR : (#{h : X → Bool | h x = h y} : ℝ) * 2 = Fintype.card (X → Bool) := by
          exact_mod_cast hcard
        simp only [Set.mem_ofPred_eq]
        rw [hsum]
        field_simp [hpos.ne']
        linarith
      have hiid : (μ.toOuterMeasure {p | p.run x y ≠ false}).toReal = (1 / 2 : ℝ) ^ k := by
        rw [PMF.toOuterMeasure_map_apply]
        have hpre : (fun ps : Fin k → Protocol X X Bool ↦
              Protocol.runAll ps (fun v ↦ decide (∀ i : Fin k, v i = true))) ⁻¹'
              {p | p.run x y ≠ false} =
            {ps : Fin k → Protocol X X Bool | ∀ i : Fin k, (ps i).run x y = true} := by
          ext ps
          simp [Protocol.run_runAll]
        rw [hpre]
        have hprod :
            ((PMF.iid stepPMF k).toOuterMeasure
              {ps : Fin k → Protocol X X Bool | ∀ i : Fin k, (ps i).run x y = true}) =
            ∏ _i : Fin k, stepPMF.toOuterMeasure {p | p.run x y = true} := by
          classical
          have hstep_fin : Set.Finite stepPMF.support := by
            rw [PMF.support_map]
            exact (Set.toFinite _).image oneRound
          rw [PMF.toOuterMeasure_apply]
          have hsupp_eq :
              (∑' ps : Fin k → Protocol X X Bool,
                ({ps | ∀ i : Fin k, (ps i).run x y = true} : Set _).indicator
                  (PMF.iid stepPMF k) ps) =
              ∑' ps : Fin k → Protocol X X Bool,
                ∏ i : Fin k, ({p : Protocol X X Bool | p.run x y = true} : Set _).indicator
                  stepPMF (ps i) := by
            refine tsum_congr fun ps ↦ ?_
            by_cases h : ∀ i : Fin k, (ps i).run x y = true
            · have hm : ps ∈ ({ps : Fin k → Protocol X X Bool |
                  ∀ i : Fin k, (ps i).run x y = true} : Set _) := h
              rw [Set.indicator_of_mem hm, PMF.iid_apply]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              have hmi : ps i ∈ ({p : Protocol X X Bool | p.run x y = true} : Set _) := h i
              rw [Set.indicator_of_mem hmi]
            · have hnm : ps ∉ ({ps : Fin k → Protocol X X Bool |
                  ∀ i : Fin k, (ps i).run x y = true} : Set _) := h
              rw [Set.indicator_of_notMem hnm]
              push Not at h
              obtain ⟨i, hi⟩ := h
              have hnmi : ps i ∉ ({p : Protocol X X Bool | p.run x y = true} : Set _) := hi
              exact (Finset.prod_eq_zero (Finset.mem_univ i)
                (Set.indicator_of_notMem hnmi _)).symm
          rw [hsupp_eq]
          let S : Finset (Protocol X X Bool) := hstep_fin.toFinset
          have hzero_out (p : Protocol X X Bool) (hp : p ∉ S) :
              ({p : Protocol X X Bool | p.run x y = true} : Set _).indicator stepPMF p = 0 := by
            by_cases hm : p.run x y = true
            · have hm' : p ∈ ({p : Protocol X X Bool | p.run x y = true} : Set _) := hm
              rw [Set.indicator_of_mem hm']
              have : p ∉ stepPMF.support := by simpa [S] using hp
              exact (PMF.apply_eq_zero_iff stepPMF p).mpr this
            · exact Set.indicator_of_notMem hm _
          have hfin_tsum :
              (∑' ps : Fin k → Protocol X X Bool,
                ∏ i : Fin k, ({p : Protocol X X Bool | p.run x y = true} : Set _).indicator
                  stepPMF (ps i)) =
              ∑ ps ∈ Fintype.piFinset (fun _ : Fin k ↦ S),
                ∏ i : Fin k, ({p : Protocol X X Bool | p.run x y = true} : Set _).indicator
                  stepPMF (ps i) := by
            refine tsum_eq_sum fun ps hps ↦ ?_
            rw [Fintype.mem_piFinset] at hps
            push Not at hps
            obtain ⟨i, hi⟩ := hps
            exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero_out _ hi)
          rw [hfin_tsum, ← Finset.prod_univ_sum]
          refine Finset.prod_congr rfl fun _ _ ↦ ?_
          rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := S) (fun p hp ↦ hzero_out p hp)]
        rw [hprod, ENNReal.toReal_prod]
        simp [hstep_true]
      rw [hiid]
      have hlog : Real.logb 2 (1 / ε) ≤ k := Nat.le_ceil _
      have hpow : 1 / ε ≤ (2 : ℝ) ^ k := by
        calc 1 / ε = (2 : ℝ) ^ Real.logb 2 (1 / ε) :=
              (Real.rpow_logb zero_lt_two (by norm_num) (by positivity)).symm
          _ ≤ (2 : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
          _ = (2 : ℝ) ^ k := Real.rpow_natCast 2 k
      rw [_root_.one_div_pow, one_div, inv_le_comm₀ (by positivity) hε]
      simpa [one_div] using hpow
  exact (rcc_le_depth hsol).trans hdepth

end ClassicalComm

/-! ### Simulating classical public-coin protocols by entangled quantum protocols -/

section ClassicalToQuantum

variable {X Y : Type*}

/-- Every permutation `σ : Equiv.Perm ι` defines a unitary permutation matrix over `ℂ`. -/
private theorem permMatrix_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (Matrix.of fun i j : ι ↦ if σ j = i then (1 : ℂ) else 0)ᴴ *
      (Matrix.of fun i j : ι ↦ if σ j = i then (1 : ℂ) else 0) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : σ j ≠ σ i := σ.injective.ne (Ne.symm hij)
      simp [hij, hne]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Finite-depth deterministic protocols on finite input types form a finite type. -/
private theorem finite_protocol_depth_le [Finite X] [Finite Y] (c : ℕ) :
    Finite {p : Protocol X Y Bool // p.depth ≤ c} := by
  induction c with
  | zero =>
    refine Finite.of_injective
      (fun p : {p : Protocol X Y Bool // p.depth ≤ 0} ↦
        match p.1 with | Protocol.output b => b | _ => false) ?_
    rintro ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ heq
    cases p₁ <;> cases p₂ <;> simp only [Protocol.depth] at h₁ h₂
    · exact Subtype.ext (congrArg Protocol.output heq)
    all_goals omega
  | succ c ih =>
    let ι := Bool ⊕ ((X → Bool) × {p : Protocol X Y Bool // p.depth ≤ c} ×
        {p : Protocol X Y Bool // p.depth ≤ c}) ⊕
      ((Y → Bool) × {p : Protocol X Y Bool // p.depth ≤ c} ×
        {p : Protocol X Y Bool // p.depth ≤ c})
    have : Finite ι := inferInstance
    refine Finite.of_injective
      (f := fun p : {p : Protocol X Y Bool // p.depth ≤ c + 1} ↦
        (match h : p.1 with
        | Protocol.output b => Sum.inl b
        | Protocol.alice s p₀ p₁ =>
          Sum.inr (Sum.inl (s,
            (⟨p₀, by have := p.2; rw [h] at this; simp at this; omega⟩ :
              {p : Protocol X Y Bool // p.depth ≤ c}),
            (⟨p₁, by have := p.2; rw [h] at this; simp at this; omega⟩ :
              {p : Protocol X Y Bool // p.depth ≤ c})))
        | Protocol.bob s p₀ p₁ =>
          Sum.inr (Sum.inr (s,
            (⟨p₀, by have := p.2; rw [h] at this; simp at this; omega⟩ :
              {p : Protocol X Y Bool // p.depth ≤ c}),
            (⟨p₁, by have := p.2; rw [h] at this; simp at this; omega⟩ :
              {p : Protocol X Y Bool // p.depth ≤ c}))) : ι)) ?_
    rintro ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ heq
    dsimp only [ι] at heq
    cases p₁ <;> cases p₂ <;> cases heq <;> rfl

/-- Walk a deterministic protocol `p` along the alternating `2c`-bit transcript `hist` for `steps`
steps (each even step `2k` consumes an Alice bit if at an Alice node; each odd step `2k+1` consumes
a Bob bit if at a Bob node). -/
private def walkTree {c : ℕ} (hist : Fin (2 * c) → Bool) :
    (steps : ℕ) → steps ≤ 2 * c → Protocol X Y Bool → Protocol X Y Bool
  | 0, _, p => p
  | s + 1, hs, p =>
    let q := walkTree hist s (Nat.le_of_succ_le hs) p
    let b := hist ⟨s, hs⟩
    if s % 2 = 0 then
      match q with
      | Protocol.alice _ p₀ p₁ => cond b p₁ p₀
      | _ => q
    else
      match q with
      | Protocol.bob _ p₀ p₁ => cond b p₁ p₀
      | _ => q

/-- If two transcripts agree on all indices `< s`, `walkTree` yields the same subtree. -/
private theorem walkTree_congr {c : ℕ} {h₁ h₂ : Fin (2 * c) → Bool} {s : ℕ} (hs : s ≤ 2 * c)
    (heq : ∀ i : Fin (2 * c), i.1 < s → h₁ i = h₂ i) (p : Protocol X Y Bool) :
    walkTree h₁ s hs p = walkTree h₂ s hs p := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [walkTree]
    rw [ih (Nat.le_of_succ_le hs) (fun i hi ↦ heq i (Nat.lt_succ_of_lt hi)),
      heq ⟨s, hs⟩ (Nat.lt_succ_self s)]

/-- After `2 * d` alternating steps on the honest transcript of `p` (`p.depth ≤ d`), `walkTree`
reaches `Protocol.output (p.run x y)`. -/
private theorem walkTree_honest {c : ℕ} (x : X) (y : Y) (p : Protocol X Y Bool)
    (hist : Fin (2 * c) → Bool)
    (hA : ∀ t : Fin (2 * c), t.1 % 2 = 0 →
      hist t = match walkTree hist t.1 t.2.le p with
        | Protocol.alice send _ _ => send x
        | _ => false)
    (hB : ∀ t : Fin (2 * c), t.1 % 2 = 1 →
      hist t = match walkTree hist t.1 t.2.le p with
        | Protocol.bob send _ _ => send y
        | _ => false)
    (k : ℕ) (hk : k ≤ c) (hd : p.depth ≤ k) :
    walkTree hist (2 * k) (by omega) p = Protocol.output (p.run x y) := by
  have hstep (s : ℕ) (hs : s ≤ 2 * c) :
      (walkTree hist s hs p).run x y = p.run x y ∧
      (∀ t : ℕ, (ht : t ≤ k) → 2 * t ≤ s →
        (walkTree hist (2 * t) (by omega) p).depth ≤ p.depth - t) := by
    refine ⟨?_, ?_⟩
    · induction s with
      | zero => rfl
      | succ s ih =>
        simp only [walkTree]
        have hih := ih (Nat.le_of_succ_le hs)
        split_ifs with hev
        · have hb := hA ⟨s, hs⟩ hev
          rw [hb]
          cases hq : walkTree hist s (Nat.le_of_succ_le hs) p with
          | output z => simpa [hq] using hih
          | alice send p₀ p₁ =>
            rw [hq] at hih
            cases hx : send x <;> simpa [Protocol.run_alice, hx] using hih
          | bob send p₀ p₁ => simpa [hq] using hih
        · have hodd : s % 2 = 1 := by omega
          have hb := hB ⟨s, hs⟩ hodd
          rw [hb]
          cases hq : walkTree hist s (Nat.le_of_succ_le hs) p with
          | output z => simpa [hq] using hih
          | alice send p₀ p₁ => simpa [hq] using hih
          | bob send p₀ p₁ =>
            rw [hq] at hih
            cases hy : send y <;> simpa [Protocol.run_bob, hy] using hih
    · intro t ht hts
      induction t with
      | zero => simp [walkTree]
      | succ t ih =>
        have hprev := ih (Nat.le_of_succ_le ht) (by omega)
        have hstep_dec :
            (walkTree hist (2 * (t + 1)) (by omega) p).depth ≤
              (walkTree hist (2 * t) (by omega) p).depth - 1 := by
          simp only [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, walkTree,
            show (2 * t + 1) % 2 = 1 by omega, show (2 * t) % 2 = 0 by omega,
            ↓reduceIte, one_ne_zero]
          cases hq0 : walkTree hist (2 * t) (by omega) p with
          | output z => simp
          | alice send p₀ p₁ =>
            cases hist ⟨2 * t, by omega⟩ with
            | false =>
              cases p₀ <;> cases hist ⟨2 * t + 1, by omega⟩ <;> simp [Protocol.depth] <;> omega
            | true =>
              cases p₁ <;> cases hist ⟨2 * t + 1, by omega⟩ <;> simp [Protocol.depth] <;> omega
          | bob send p₀ p₁ =>
            cases hist ⟨2 * t + 1, by omega⟩ <;> simp [Protocol.depth]
        omega
  have hrun := (hstep (2 * k) (by omega)).1
  have hdep := (hstep (2 * k) (by omega)).2 k le_rfl le_rfl
  have hdep0 : (walkTree hist (2 * k) (by omega) p).depth = 0 := by omega
  cases hq : walkTree hist (2 * k) (by omega) p with
  | output z =>
    rw [hq, Protocol.run_output] at hrun
    rw [hrun]
  | alice _ _ _ => simp [hq] at hdep0
  | bob _ _ _ => simp [hq] at hdep0

/-- Extract the Boolean output at a leaf of a protocol tree (defaulting to `false`). -/
private def leafOut : Protocol X Y Bool → Bool
  | Protocol.output b => b
  | _ => false

/-- Prefix of a `2c`-bit transcript on indices `< k`, padded with `false` for indices `≥ k`. -/
private def prefixHist {c : ℕ} (h : Fin (2 * c) → Bool) (k : ℕ) : Fin (2 * c) → Bool :=
  fun i ↦ if i.1 < k then h i else false

/-- Recursively construct the honest `2c`-bit alternating transcript of `p` on `(x, y)`. -/
private def honestHistFun {c : ℕ} (x : X) (y : Y) (p : Protocol X Y Bool) :
    (k : ℕ) → Fin (2 * c) → Bool
  | 0 => fun _ ↦ false
  | k + 1 =>
    let prev := honestHistFun x y p k
    if hk : k < 2 * c then
      let b :=
        if k % 2 = 0 then
          match walkTree prev k hk.le p with
          | Protocol.alice send _ _ => send x
          | _ => false
        else
          match walkTree prev k hk.le p with
          | Protocol.bob send _ _ => send y
          | _ => false
      Function.update prev ⟨k, hk⟩ b
    else prev

private theorem honestHistFun_of_ge {c : ℕ} (x : X) (y : Y) (p : Protocol X Y Bool)
    (k : ℕ) (i : Fin (2 * c)) (hi : k ≤ i.1) :
    honestHistFun x y p k i = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [honestHistFun]
    by_cases hk : k < 2 * c
    · simp only [hk, ↓reduceDIte]
      have hne : i ≠ ⟨k, hk⟩ := by
        intro h
        have hval : i.1 = k := by simpa using congrArg Fin.val h
        omega
      rw [Function.update_of_ne hne]
      exact ih (by omega)
    · simp only [hk, ↓reduceDIte]
      exact ih (by omega)

private theorem honestHistFun_stable {c : ℕ} (x : X) (y : Y) (p : Protocol X Y Bool)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin (2 * c)) (hi : i.1 < k₁) :
    honestHistFun x y p k₂ i = honestHistFun x y p k₁ i := by
  induction hk with
  | refl => rfl
  | @step m hm ih =>
    simp only [honestHistFun]
    by_cases hm' : m < 2 * c
    · simp only [hm', ↓reduceDIte]
      have hne : i ≠ ⟨m, hm'⟩ := by
        intro h
        have hval : i.1 = m := congrArg Fin.val h
        exact absurd (hval ▸ hi) (Nat.not_lt.mpr hm)
      rw [Function.update_of_ne hne]
      exact ih
    · simp only [hm', ↓reduceDIte]
      exact ih

private theorem prefixHist_honest {c : ℕ} (x : X) (y : Y) (p : Protocol X Y Bool)
    {k : ℕ} (hk : k ≤ 2 * c) :
    prefixHist (honestHistFun (c := c) x y p (2 * c)) k = honestHistFun (c := c) x y p k := by
  ext i
  simp only [prefixHist]
  split_ifs with hi
  · exact honestHistFun_stable x y p hk i hi
  · exact (honestHistFun_of_ge x y p k i (by omega)).symm

private theorem honestHistFun_step {c : ℕ} (x : X) (y : Y) (p : Protocol X Y Bool)
    (t : Fin (2 * c)) :
    honestHistFun x y p (2 * c) t =
      if t.1 % 2 = 0 then
        match walkTree (honestHistFun x y p (2 * c)) t.1 t.2.le p with
        | Protocol.alice send _ _ => send x
        | _ => false
      else
        match walkTree (honestHistFun x y p (2 * c)) t.1 t.2.le p with
        | Protocol.bob send _ _ => send y
        | _ => false := by
  have hst := honestHistFun_stable x y p (Nat.succ_le_of_lt t.2) t (Nat.lt_succ_self t.1)
  rw [hst]
  simp only [honestHistFun, t.2, ↓reduceDIte, Function.update_self]
  have hwalk : walkTree (honestHistFun x y p t.1) t.1 t.2.le p =
      walkTree (honestHistFun x y p (2 * c)) t.1 t.2.le p :=
    walkTree_congr t.2.le (fun i hi ↦ (honestHistFun_stable x y p t.2.le i hi).symm) p
  rw [hwalk]

/-- Involution flipping the channel qubit by a function of the private register. -/
private def involFlip {ι : Type*} (f : ι → Bool) : Equiv.Perm (ι × Bool) where
  toFun p := (p.1, xor p.2 (f p.1))
  invFun p := (p.1, xor p.2 (f p.1))
  left_inv := fun ⟨s, m⟩ ↦ by dsimp only; cases m <;> cases f s <;> rfl
  right_inv := fun ⟨s, m⟩ ↦ by dsimp only; cases m <;> cases f s <;> rfl

/-- Involution XORing the channel qubit into position `k` of a transcript register. -/
private def involXorAt {ι : Type*} {n : ℕ} (k : Fin n) :
    Equiv.Perm ((ι × (Fin n → Bool)) × Bool) where
  toFun p := ((p.1.1, Function.update p.1.2 k (xor (p.1.2 k) p.2)), p.2)
  invFun p := ((p.1.1, Function.update p.1.2 k (xor (p.1.2 k) p.2)), p.2)
  left_inv := fun ⟨⟨r, h⟩, m⟩ ↦ by
    dsimp only
    refine Prod.ext (Prod.ext rfl ?_) rfl
    ext i
    by_cases hik : i = k
    · subst hik; simp only [Function.update_self]; cases h i <;> cases m <;> rfl
    · simp [Function.update_of_ne hik]
  right_inv := fun ⟨⟨r, h⟩, m⟩ ↦ by
    dsimp only
    refine Prod.ext (Prod.ext rfl ?_) rfl
    ext i
    by_cases hik : i = k
    · subst hik; simp only [Function.update_self]; cases h i <;> cases m <;> rfl
    · simp [Function.update_of_ne hik]

/-- Permutation matrix over `ℂ` attached to `σ : Equiv.Perm ι`. -/
private def permMat {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ if σ j = i then 1 else 0

/-- **Quantum simulation of classical public-coin protocols** (`Q*_ε(F) ≤ 2 R_ε(F)`):
any `c`-bit public-coin randomized protocol on finite input sets `X, Y` can be simulated by a
`2c`-qubit entangled quantum protocol with identical acceptance probabilities. -/
theorem qcc_le_two_mul_rcc [Finite X] [Finite Y] {F : X → Y → Option Bool} {ε : ℝ}
    (hε : 0 ≤ ε) :
    qcc ε F ≤ 2 * rcc ε F := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  by_cases htop : rcc ε F = ⊤
  · rw [htop]; simp
  obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hc]
  obtain ⟨μ, hsol, hdepth⟩ := rcc_le_iff.mp (le_of_eq hc.symm)
  let PType := {p : Protocol X Y Bool // p.depth ≤ c}
  have : Finite PType := finite_protocol_depth_le c
  let := Fintype.ofFinite PType
  let State := PType × (Fin (2 * c) → Bool)
  let d : ℕ := Fintype.card State
  let e : State ≃ Fin d := Fintype.equivFin State
  let w : PType → ℝ := fun r ↦ (μ r.1).toReal
  have hw_nn (r : PType) : 0 ≤ w r := ENNReal.toReal_nonneg
  have hw_sum : ∑ r : PType, w r = 1 := by
    have hsupp_sub : μ.support ⊆ Set.range (Subtype.val : PType → Protocol X Y Bool) := by
      intro p hp
      have hp_le : p.depth ≤ c := by
        exact_mod_cast (PublicCoin.depth_le_depth hp).trans hdepth
      exact ⟨⟨p, hp_le⟩, rfl⟩
    have htsum : ∑' p : Protocol X Y Bool, μ p = 1 := μ.tsum_coe
    have hfin : ∑' p : Protocol X Y Bool, μ p = ∑ r : PType, μ r.1 := by
      rw [tsum_eq_sum (s := Finset.univ.image (Subtype.val : PType → Protocol X Y Bool))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      · intro p hp
        by_contra hne
        have hmem : p ∈ μ.support := (PMF.mem_support_iff μ p).mpr hne
        obtain ⟨r, rfl⟩ := hsupp_sub hmem
        exact hp (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
    have h1 : (∑ r : PType, μ r.1).toReal = 1 := by rw [← hfin, htsum, ENNReal.toReal_one]
    rw [ENNReal.toReal_sum (fun r _ ↦ PMF.apply_ne_top μ r.1)] at h1
    exact h1
  let h0 : Fin (2 * c) → Bool := fun _ ↦ false
  let initVec : EuclideanSpace ℂ (Fin d × Fin d) :=
    WithLp.toLp 2 fun q ↦
      if q.1 = q.2 ∧ (e.symm q.1).2 = h0 then ((√(w (e.symm q.1).1) : ℝ) : ℂ) else 0
  have hinit_norm : ‖initVec‖ = 1 := by
    have hsq : ‖initVec‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hrewrite :
          ∑ q : Fin d × Fin d, ‖initVec.ofLp q‖ ^ 2 = ∑ r : PType, w r := by
        rw [Fintype.sum_prod_type]
        calc ∑ a : Fin d, ∑ b : Fin d, ‖initVec.ofLp (a, b)‖ ^ 2
            = ∑ a : Fin d, if (e.symm a).2 = h0 then w (e.symm a).1 else 0 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_eq_single a]
              · simp only [initVec, true_and]
                split_ifs with h
                · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                    Real.sq_sqrt (hw_nn _)]
                · simp
              · intro b _ hne
                have hneg : ¬(a = b ∧ (e.symm a).2 = h0) := fun h ↦ hne h.1.symm
                simp [initVec, hneg]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = ∑ s : State, if s.2 = h0 then w s.1 else 0 :=
              Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)
          _ = ∑ r : PType, w r := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.sum_eq_single h0]
              · simp
              · intro h _ hh; simp [hh]
              · intro h; exact absurd (Finset.mem_univ _) h
      rw [hrewrite, hw_sum]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [hsq, one_pow])
  -- Step permutations for Alice (even t) and Bob (odd t).
  let prevBit (t : ℕ) (ht : t ≤ 2 * c) (h : Fin (2 * c) → Bool) : Bool :=
    if h0t : 0 < t then h ⟨t - 1, by omega⟩ else false
  let stepPermA (x : X) (t : Fin (2 * c)) : Equiv.Perm (State × Bool) :=
    let σ₁ : Equiv.Perm (State × Bool) :=
      if h0t : 0 < t.1 then involXorAt ⟨t.1 - 1, by omega⟩ else Equiv.refl _
    let σ₂ : Equiv.Perm (State × Bool) :=
      involFlip fun s ↦ xor (prevBit t.1 t.2.le s.2)
        (match walkTree s.2 t.1 t.2.le s.1.1 with
         | Protocol.alice send _ _ => send x
         | _ => false)
    let σ₃ : Equiv.Perm (State × Bool) := involXorAt t
    σ₁.trans (σ₂.trans σ₃)
  let stepPermB (y : Y) (t : Fin (2 * c)) : Equiv.Perm (State × Bool) :=
    let σ₁ : Equiv.Perm (State × Bool) :=
      if h0t : 0 < t.1 then involXorAt ⟨t.1 - 1, by omega⟩ else Equiv.refl _
    let σ₂ : Equiv.Perm (State × Bool) :=
      involFlip fun s ↦ xor (prevBit t.1 t.2.le s.2)
        (match walkTree s.2 t.1 t.2.le s.1.1 with
         | Protocol.bob send _ _ => send y
         | _ => false)
    let σ₃ : Equiv.Perm (State × Bool) := involXorAt t
    σ₁.trans (σ₂.trans σ₃)
  let finalPermB : Equiv.Perm (State × Bool) :=
    involFlip fun s ↦ xor (prevBit (2 * c) le_rfl s.2) (leafOut (walkTree s.2 (2 * c) le_rfl s.1.1))
  let eA : (State × Bool) ≃ (Fin d × Bool) := e.prodCongr (Equiv.refl Bool)
  let eB : (State × Bool) ≃ (Bool × Fin d) := eA.trans (Equiv.prodComm (Fin d) Bool)
  let conjA (σ : Equiv.Perm (State × Bool)) : Equiv.Perm (Fin d × Bool) :=
    eA.symm.trans (σ.trans eA)
  let conjB (σ : Equiv.Perm (State × Bool)) : Equiv.Perm (Bool × Fin d) :=
    eB.symm.trans (σ.trans eB)
  let P : QuantumProtocol X Y :=
    { dA := d
      dB := d
      cost := 2 * c
      who := fun t ↦ decide (t.1 % 2 = 0)
      outputByBob := true
      init := initVec
      init_norm := hinit_norm
      aliceStep := fun t _ x ↦ permMat (conjA (stepPermA x t))
      aliceStep_unitary := fun t _ x ↦ permMatrix_unitary _
      bobStep := fun t _ y ↦ permMat (conjB (stepPermB y t))
      bobStep_unitary := fun t _ y ↦ permMatrix_unitary _
      finalAlice := fun _ ↦ 1
      finalAlice_unitary := fun _ ↦ by simp
      finalBob := fun _ ↦ permMat (conjB finalPermB)
      finalBob_unitary := fun _ ↦ permMatrix_unitary _ }
  -- Helper: applying `liftAlice (permMat (conjA σ))` or `liftBob (permMat (conjB σ))` permutes
  -- coordinates directly.
  have hliftA (σ : Equiv.Perm (State × Bool)) (v : EuclideanSpace ℂ (Fin d × Bool × Fin d))
      (a : Fin d) (m : Bool) (b : Fin d) :
      (QuantumProtocol.liftAlice (dB := d) (permMat (conjA σ)) v).ofLp (a, m, b) =
        v.ofLp (((conjA σ).symm (a, m)).1, ((conjA σ).symm (a, m)).2, b) := by
    simp only [QuantumProtocol.liftAlice_ofLp, permMat, Matrix.of_apply]
    have hsum :
        ∑ a' : Fin d, ∑ m' : Bool,
            (if conjA σ (a', m') = (a, m) then (1 : ℂ) else 0) * v.ofLp (a', m', b) =
        ∑ p : Fin d × Bool,
            (if conjA σ p = (a, m) then (1 : ℂ) else 0) * v.ofLp (p.1, p.2, b) := by
      rw [Fintype.sum_prod_type]
    rw [hsum, Finset.sum_eq_single ((conjA σ).symm (a, m))]
    · simp
    · intro p _ hp
      have hne : conjA σ p ≠ (a, m) := fun h ↦ hp (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hliftB (σ : Equiv.Perm (State × Bool)) (v : EuclideanSpace ℂ (Fin d × Bool × Fin d))
      (a : Fin d) (m : Bool) (b : Fin d) :
      (QuantumProtocol.liftBob (dA := d) (permMat (conjB σ)) v).ofLp (a, m, b) =
        v.ofLp (a, ((conjB σ).symm (m, b)).1, ((conjB σ).symm (m, b)).2) := by
    simp only [QuantumProtocol.liftBob_ofLp, permMat, Matrix.of_apply]
    have hsum :
        ∑ m' : Bool, ∑ b' : Fin d,
            (if conjB σ (m', b') = (m, b) then (1 : ℂ) else 0) * v.ofLp (a, m', b') =
        ∑ p : Bool × Fin d,
            (if conjB σ p = (m, b) then (1 : ℂ) else 0) * v.ofLp (a, p.1, p.2) := by
      rw [Fintype.sum_prod_type]
    rw [hsum, Finset.sum_eq_single ((conjB σ).symm (m, b))]
    · simp
    · intro p _ hp
      have hne : conjB σ p ≠ (m, b) := fun h ↦ hp (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Track the exact state of `P` at step `t ≤ 2 * c` on input `(x, y)`.
  have hstate_inv (x : X) (y : Y) :
      ∀ (t : ℕ) (ht : t ≤ 2 * c) (a : Fin d) (m : Bool) (b : Fin d),
        let r := (e.symm a).1
        let H := honestHistFun x y r.1 (2 * c)
        let kA := if t % 2 = 0 then (if t = 0 then 0 else t - 1) else t
        let kB := if t % 2 = 0 then t else t - 1
        let mExp := if h0t : 0 < t then H ⟨t - 1, by omega⟩ else false
        (P.stateAt x y t ht).ofLp (a, m, b) =
          if e.symm a = (r, prefixHist H kA) ∧ e.symm b = (r, prefixHist H kB) ∧ m = mExp then
            ((√(w r) : ℝ) : ℂ)
          else 0 := by
    intro t ht
    induction t with
    | zero =>
      intro a m b
      simp only [QuantumProtocol.stateAt_zero, P, initVec, Nat.zero_mod, ↓reduceIte,
        lt_self_iff_false, ↓reduceDIte]
      have hpref0 (r : PType) : prefixHist (honestHistFun x y r.1 (2 * c)) 0 = h0 := by
        ext i; simp [prefixHist, h0]
      simp only [hpref0]
      cases m
      · have hiff : (a = b ∧ (e.symm a).2 = h0) ↔
            (e.symm a = ((e.symm a).1, h0) ∧ e.symm b = ((e.symm a).1, h0)) := by
          constructor
          · rintro ⟨rfl, h2⟩
            exact ⟨Prod.ext rfl h2, Prod.ext rfl h2⟩
          · rintro ⟨h1, h2⟩
            have hab : a = b := e.symm.injective (h1.trans h2.symm)
            exact ⟨hab, congrArg Prod.snd h1⟩
        simp only [↓reduceIte, and_true]
        exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
      · simp
    | succ t ih =>
      intro a m b
      have hstep_t : (P.stateAt x y (t + 1) ht) =
          if t % 2 = 0 then
            QuantumProtocol.liftAlice (permMat (conjA (stepPermA x ⟨t, ht⟩)))
              (P.stateAt x y t (Nat.le_of_succ_le ht))
          else
            QuantumProtocol.liftBob (permMat (conjB (stepPermB y ⟨t, ht⟩)))
              (P.stateAt x y t (Nat.le_of_succ_le ht)) := by
        rw [QuantumProtocol.stateAt_succ]
        split
        · next hw =>
          have hev : t % 2 = 0 := by simpa [P] using hw
          have hal : P.aliceStep ⟨t, ht⟩ hw x = permMat (conjA (stepPermA x ⟨t, ht⟩)) := rfl
          simp only [hev, ↓reduceIte, hal]
        · next hw =>
          have hodd : t % 2 ≠ 0 := by simpa [P] using hw
          have hbo : P.bobStep ⟨t, ht⟩ hw y = permMat (conjB (stepPermB y ⟨t, ht⟩)) := rfl
          simp only [hodd, ↓reduceIte, hbo]
      rw [hstep_t]
      by_cases hev : t % 2 = 0
      · -- Alice's turn (`t` even): `t + 1` is odd.
        simp only [hev, ↓reduceIte]
        rw [hliftA]
        set pPrev := (stepPermA x ⟨t, ht⟩).symm (e.symm a, m) with hpPrev_def
        have hconj_symm : (conjA (stepPermA x ⟨t, ht⟩)).symm (a, m) = (e pPrev.1, pPrev.2) := by
          apply Prod.ext <;> simp [conjA, eA, pPrev]
        rw [hconj_symm, ih (Nat.le_of_succ_le ht)]
        have hkeep_r : pPrev.1.1 = (e.symm a).1 := by
          have hfwd : stepPermA x ⟨t, ht⟩ pPrev = (e.symm a, m) := Equiv.apply_symm_apply _ _
          have hr_eq : (stepPermA x ⟨t, ht⟩ pPrev).1.1 = pPrev.1.1 := by
            simp only [stepPermA, Equiv.trans_apply, involXorAt, involFlip, Equiv.coe_fn_mk]
            split_ifs <;> rfl
          rw [hfwd] at hr_eq
          exact hr_eq.symm
        set r := (e.symm a).1
        set H := honestHistFun x y r.1 (2 * c)
        have hstep_fwd :
            stepPermA x ⟨t, ht⟩ ((r, prefixHist H (if t = 0 then 0 else t - 1)),
              if h0t : 0 < t then H ⟨t - 1, by omega⟩ else false) =
            ((r, prefixHist H (t + 1)), H ⟨t, ht⟩) := by
          simp only [stepPermA, Equiv.trans_apply]
          have h1 :
              (if h0t : 0 < t then involXorAt (ι := PType) ⟨t - 1, by omega⟩ else Equiv.refl _)
                ((r, prefixHist H (if t = 0 then 0 else t - 1)),
                  if h0t : 0 < t then H ⟨t - 1, by omega⟩ else false) =
              ((r, prefixHist H t), if h0t : 0 < t then H ⟨t - 1, by omega⟩ else false) := by
            by_cases h0t : 0 < t
            · have ht0 : t ≠ 0 := by omega
              simp only [h0t, ↓reduceDIte, ht0, ↓reduceIte, involXorAt, Equiv.coe_fn_mk]
              refine Prod.ext (Prod.ext rfl ?_) rfl
              ext i
              dsimp only
              by_cases hi : i = ⟨t - 1, by omega⟩
              · subst hi
                simp only [Function.update_self, prefixHist, lt_self_iff_false, ↓reduceIte,
                  show t - 1 < t by omega]
                cases H ⟨t - 1, by omega⟩ <;> rfl
              · rw [Function.update_of_ne hi]
                have hne : i.1 ≠ t - 1 := fun h ↦ hi (Fin.ext h)
                simp only [prefixHist]
                by_cases hlt : i.1 < t - 1
                · simp [hlt, show i.1 < t by omega]
                · simp [hlt, show ¬(i.1 < t) by omega]
            · have ht0 : t = 0 := by omega
              subst ht0
              simp
          rw [h1]
          have hprev : prevBit t (Nat.le_of_succ_le ht) (prefixHist H t) =
              if h0t : 0 < t then H ⟨t - 1, by omega⟩ else false := by
            simp only [prevBit]
            split_ifs with h0t
            · simp [prefixHist, show t - 1 < t by omega]
            · rfl
          have hwalk_eq : walkTree (prefixHist H t) t (Nat.le_of_succ_le ht) r.1 =
              walkTree H t (Nat.le_of_succ_le ht) r.1 :=
            walkTree_congr (Nat.le_of_succ_le ht) (fun i hi ↦ by simp [prefixHist, hi]) r.1
          have hH_t : H ⟨t, ht⟩ = match walkTree H t (Nat.le_of_succ_le ht) r.1 with
              | Protocol.alice send _ _ => send x
              | _ => false := by
            simpa [H, hev] using honestHistFun_step x y r.1 ⟨t, ht⟩
          simp only [involFlip, Equiv.coe_fn_mk, hprev, hwalk_eq, ← hH_t]
          have hxor : xor (if h0t : 0 < t then H ⟨t - 1, by omega⟩ else false)
              (xor (if h0t : 0 < t then H ⟨t - 1, by omega⟩ else false) (H ⟨t, ht⟩)) =
              H ⟨t, ht⟩ := by
            cases (if h0t : 0 < t then H ⟨t - 1, by omega⟩ else false) <;>
              cases H ⟨t, ht⟩ <;> rfl
          rw [hxor]
          simp only [involXorAt, Equiv.coe_fn_mk]
          refine Prod.ext (Prod.ext rfl ?_) rfl
          ext i
          dsimp only
          by_cases hi : i = ⟨t, ht⟩
          · subst hi
            simp only [Function.update_self, prefixHist, lt_self_iff_false, ↓reduceIte,
              Nat.lt_succ_self]
            cases H ⟨t, ht⟩ <;> rfl
          · rw [Function.update_of_ne hi]
            have hne : i.1 ≠ t := fun h ↦ hi (Fin.ext h)
            simp only [prefixHist]
            by_cases hlt : i.1 < t
            · simp [hlt, show i.1 < t + 1 by omega]
            · simp [hlt, show ¬(i.1 < t + 1) by omega]
        simp only [Equiv.symm_apply_apply, hkeep_r, hev, ↓reduceIte,
          show (t + 1) % 2 ≠ 0 by omega, show 0 < t + 1 by omega, ↓reduceDIte,
          Nat.add_sub_cancel]
        have hcond_iff :
            (pPrev.1 = (r, prefixHist H (if t = 0 then 0 else t - 1)) ∧
              e.symm b = (r, prefixHist H t) ∧
              pPrev.2 = if h0t : 0 < t then H ⟨t - 1, by omega⟩ else false) ↔
            (e.symm a = (r, prefixHist H (t + 1)) ∧
              e.symm b = (r, prefixHist H t) ∧ m = H ⟨t, ht⟩) := by
          have hp_eq : (pPrev = ((r, prefixHist H (if t = 0 then 0 else t - 1)),
              if h0t : 0 < t then H ⟨t - 1, by omega⟩ else false)) ↔
              ((e.symm a, m) = ((r, prefixHist H (t + 1)), H ⟨t, ht⟩)) := by
            rw [hpPrev_def, Equiv.symm_apply_eq, hstep_fwd]
          constructor
          · rintro ⟨h1, h2, h3⟩
            have hpair := hp_eq.mp (Prod.ext h1 h3)
            exact ⟨congrArg Prod.fst hpair, h2, congrArg Prod.snd hpair⟩
          · rintro ⟨h1, h2, h3⟩
            have hpair := hp_eq.mpr (Prod.ext h1 h3)
            exact ⟨congrArg Prod.fst hpair, h2, congrArg Prod.snd hpair⟩
        exact ite_congr (propext hcond_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
      · -- Bob's turn (`t` odd): `t + 1` is even, `0 < t`.
        simp only [hev, ↓reduceIte]
        have hodd : t % 2 = 1 := by omega
        have htpos : 0 < t := by omega
        rw [hliftB]
        set pPrev := (stepPermB y ⟨t, ht⟩).symm (e.symm b, m) with hpPrev_def
        have hconj_symm : (conjB (stepPermB y ⟨t, ht⟩)).symm (m, b) = (pPrev.2, e pPrev.1) := by
          apply Prod.ext <;> simp [conjB, eB, eA, pPrev]
        rw [hconj_symm, ih (Nat.le_of_succ_le ht)]
        set r := (e.symm a).1
        set H := honestHistFun x y r.1 (2 * c)
        have hstep_fwd :
            stepPermB y ⟨t, ht⟩ ((r, prefixHist H (t - 1)), H ⟨t - 1, by omega⟩) =
            ((r, prefixHist H (t + 1)), H ⟨t, ht⟩) := by
          simp only [stepPermB, Equiv.trans_apply, htpos, ↓reduceDIte]
          have h1 :
              involXorAt (ι := PType) ⟨t - 1, by omega⟩
                ((r, prefixHist H (t - 1)), H ⟨t - 1, by omega⟩) =
              ((r, prefixHist H t), H ⟨t - 1, by omega⟩) := by
            simp only [involXorAt, Equiv.coe_fn_mk]
            refine Prod.ext (Prod.ext rfl ?_) rfl
            ext i
            dsimp only
            by_cases hi : i = ⟨t - 1, by omega⟩
            · subst hi
              simp only [Function.update_self, prefixHist, lt_self_iff_false, ↓reduceIte,
                show t - 1 < t by omega]
              cases H ⟨t - 1, by omega⟩ <;> rfl
            · rw [Function.update_of_ne hi]
              have hne : i.1 ≠ t - 1 := fun h ↦ hi (Fin.ext h)
              simp only [prefixHist]
              by_cases hlt : i.1 < t - 1
              · simp [hlt, show i.1 < t by omega]
              · simp [hlt, show ¬(i.1 < t) by omega]
          rw [h1]
          have hprev : prevBit t (Nat.le_of_succ_le ht) (prefixHist H t) = H ⟨t - 1, by omega⟩ := by
            simp [prevBit, htpos, prefixHist, show t - 1 < t by omega]
          have hwalk_eq : walkTree (prefixHist H t) t (Nat.le_of_succ_le ht) r.1 =
              walkTree H t (Nat.le_of_succ_le ht) r.1 :=
            walkTree_congr (Nat.le_of_succ_le ht) (fun i hi ↦ by simp [prefixHist, hi]) r.1
          have hH_t : H ⟨t, ht⟩ = match walkTree H t (Nat.le_of_succ_le ht) r.1 with
              | Protocol.bob send _ _ => send y
              | _ => false := by
            simpa [H, hev] using honestHistFun_step x y r.1 ⟨t, ht⟩
          simp only [involFlip, Equiv.coe_fn_mk, hprev, hwalk_eq, ← hH_t]
          have hxor : xor (H ⟨t - 1, by omega⟩) (xor (H ⟨t - 1, by omega⟩) (H ⟨t, ht⟩)) =
              H ⟨t, ht⟩ := by
            cases H ⟨t - 1, by omega⟩ <;> cases H ⟨t, ht⟩ <;> rfl
          rw [hxor]
          simp only [involXorAt, Equiv.coe_fn_mk]
          refine Prod.ext (Prod.ext rfl ?_) rfl
          ext i
          dsimp only
          by_cases hi : i = ⟨t, ht⟩
          · subst hi
            simp only [Function.update_self, prefixHist, lt_self_iff_false, ↓reduceIte,
              Nat.lt_succ_self]
            cases H ⟨t, ht⟩ <;> rfl
          · rw [Function.update_of_ne hi]
            have hne : i.1 ≠ t := fun h ↦ hi (Fin.ext h)
            simp only [prefixHist]
            by_cases hlt : i.1 < t
            · simp [hlt, show i.1 < t + 1 by omega]
            · simp [hlt, show ¬(i.1 < t + 1) by omega]
        simp only [Equiv.symm_apply_apply, hev, ↓reduceIte, htpos, ↓reduceDIte,
          show (t + 1) % 2 = 0 by omega, show t + 1 ≠ 0 by omega, Nat.add_sub_cancel,
          show 0 < t + 1 by omega]
        have hcond_iff :
            (e.symm a = (r, prefixHist H t) ∧
              pPrev.1 = (r, prefixHist H (t - 1)) ∧
              pPrev.2 = H ⟨t - 1, by omega⟩) ↔
            (e.symm a = (r, prefixHist H t) ∧
              e.symm b = (r, prefixHist H (t + 1)) ∧ m = H ⟨t, ht⟩) := by
          have hp_eq : (pPrev = ((r, prefixHist H (t - 1)), H ⟨t - 1, by omega⟩)) ↔
              ((e.symm b, m) = ((r, prefixHist H (t + 1)), H ⟨t, ht⟩)) := by
            rw [hpPrev_def, Equiv.symm_apply_eq, hstep_fwd]
          constructor
          · rintro ⟨h1, h2, h3⟩
            have hpair := hp_eq.mp (Prod.ext h2 h3)
            exact ⟨h1, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
          · rintro ⟨h1, h2, h3⟩
            have hpair := hp_eq.mpr (Prod.ext h2 h3)
            exact ⟨h1, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
        exact ite_congr (propext hcond_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
  -- Compute the final state and acceptance probability of `P`.
  have hacc (x : X) (y : Y) :
      P.acceptProb x y = (μ.toOuterMeasure {p | p.run x y = true}).toReal := by
    have hfin (a : Fin d) (m : Bool) (b : Fin d) :
        let r := (e.symm a).1
        let H := honestHistFun x y r.1 (2 * c)
        let kA := if 2 * c = 0 then 0 else 2 * c - 1
        (P.finalState x y).ofLp (a, m, b) =
          if e.symm a = (r, prefixHist H kA) ∧ e.symm b = (r, H) ∧ m = r.1.run x y then
            ((√(w r) : ℝ) : ℂ)
          else 0 := by
      have hout : P.outputByBob = true := rfl
      have hfb : P.finalBob y = permMat (conjB finalPermB) := rfl
      simp only [QuantumProtocol.finalState_eq, hout, ↓reduceIte, hfb]
      rw [hliftB]
      set pPrev := finalPermB.symm (e.symm b, m) with hpPrev_def
      have hconj_symm : (conjB finalPermB).symm (m, b) = (pPrev.2, e pPrev.1) := by
        apply Prod.ext <;> simp [conjB, eB, eA, pPrev]
      rw [hconj_symm, hstate_inv x y (2 * c) le_rfl]
      set r := (e.symm a).1
      set H := honestHistFun x y r.1 (2 * c)
      have hpref_full : prefixHist H (2 * c) = H := by
        ext i; simp [prefixHist, i.2]
      have hleaf : leafOut (walkTree H (2 * c) le_rfl r.1) = r.1.run x y := by
        have hwh := walkTree_honest x y r.1 H
          (fun t ht ↦ by simpa [H, ht] using honestHistFun_step x y r.1 t)
          (fun t ht ↦ by simpa [H, show t.1 % 2 ≠ 0 by omega] using honestHistFun_step x y r.1 t)
          c le_rfl r.2
        rw [hwh]; rfl
      have hfwd :
          finalPermB ((r, H), if h0t : 0 < 2 * c then H ⟨2 * c - 1, by omega⟩ else false) =
          ((r, H), r.1.run x y) := by
        simp only [finalPermB, involFlip, Equiv.coe_fn_mk, hleaf, prevBit]
        refine Prod.ext rfl ?_
        cases (if h0t : 0 < 2 * c then H ⟨2 * c - 1, by omega⟩ else false) <;>
          cases r.1.run x y <;> rfl
      simp only [Equiv.symm_apply_apply, show (2 * c) % 2 = 0 by omega, ↓reduceIte, hpref_full]
      have hcond_iff :
          (e.symm a = (r, prefixHist H (if 2 * c = 0 then 0 else 2 * c - 1)) ∧
            pPrev.1 = (r, H) ∧
            pPrev.2 = if h0t : 0 < 2 * c then H ⟨2 * c - 1, by omega⟩ else false) ↔
          (e.symm a = (r, prefixHist H (if 2 * c = 0 then 0 else 2 * c - 1)) ∧
            e.symm b = (r, H) ∧ m = r.1.run x y) := by
        have hp_eq :
            (pPrev = ((r, H), if h0t : 0 < 2 * c then H ⟨2 * c - 1, by omega⟩ else false)) ↔
            ((e.symm b, m) = ((r, H), r.1.run x y)) := by
          rw [hpPrev_def, Equiv.symm_apply_eq, hfwd]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hpair := hp_eq.mp (Prod.ext h2 h3)
          exact ⟨h1, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
        · rintro ⟨h1, h2, h3⟩
          have hpair := hp_eq.mpr (Prod.ext h2 h3)
          exact ⟨h1, congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
      exact ite_congr (propext hcond_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [QuantumProtocol.acceptProb_eq_sum]
    simp_rw [hfin]
    have hsum_P :
        ∑ a : Fin d, ∑ b : Fin d,
            ‖(if e.symm a = ((e.symm a).1, prefixHist (honestHistFun x y (e.symm a).1.1 (2 * c))
                    (if 2 * c = 0 then 0 else 2 * c - 1)) ∧
                e.symm b = ((e.symm a).1, honestHistFun x y (e.symm a).1.1 (2 * c)) ∧
                true = (e.symm a).1.1.run x y then
              ((√(w (e.symm a).1) : ℝ) : ℂ) else 0)‖ ^ 2 =
        ∑ r : PType, if r.1.run x y = true then w r else 0 := by
      have hinner (a : Fin d) :
          ∑ b : Fin d,
              ‖(if e.symm a = ((e.symm a).1, prefixHist (honestHistFun x y (e.symm a).1.1 (2 * c))
                      (if 2 * c = 0 then 0 else 2 * c - 1)) ∧
                  e.symm b = ((e.symm a).1, honestHistFun x y (e.symm a).1.1 (2 * c)) ∧
                  true = (e.symm a).1.1.run x y then
                ((√(w (e.symm a).1) : ℝ) : ℂ) else 0)‖ ^ 2 =
          if (e.symm a).2 = prefixHist (honestHistFun x y (e.symm a).1.1 (2 * c))
                (if 2 * c = 0 then 0 else 2 * c - 1) ∧ (e.symm a).1.1.run x y = true then
            w (e.symm a).1
          else 0 := by
        rw [Finset.sum_eq_single (e ((e.symm a).1, honestHistFun x y (e.symm a).1.1 (2 * c)))]
        · simp only [Equiv.symm_apply_apply, true_and]
          have hiff :
              (e.symm a = ((e.symm a).1,
                  prefixHist (honestHistFun x y (e.symm a).1.1 (2 * c))
                    (if 2 * c = 0 then 0 else 2 * c - 1)) ∧
                true = (e.symm a).1.1.run x y) ↔
              ((e.symm a).2 = prefixHist (honestHistFun x y (e.symm a).1.1 (2 * c))
                  (if 2 * c = 0 then 0 else 2 * c - 1) ∧
                (e.symm a).1.1.run x y = true) := by
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨congrArg Prod.snd h1, h2.symm⟩
            · rintro ⟨h1, h2⟩; exact ⟨Prod.ext rfl h1, h2.symm⟩
          rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
          by_cases hcond :
              (e.symm a).2 = prefixHist (honestHistFun x y (e.symm a).1.1 (2 * c))
                (if 2 * c = 0 then 0 else 2 * c - 1) ∧ (e.symm a).1.1.run x y = true
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
              Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw_nn _)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
            simp
        · intro b _ hb
          have hne : e.symm b ≠ ((e.symm a).1, honestHistFun x y (e.symm a).1.1 (2 * c)) :=
            fun h ↦ hb (by rw [← h, Equiv.apply_symm_apply])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      calc ∑ a : Fin d,
              (if (e.symm a).2 = prefixHist (honestHistFun x y (e.symm a).1.1 (2 * c))
                    (if 2 * c = 0 then 0 else 2 * c - 1) ∧ (e.symm a).1.1.run x y = true then
                w (e.symm a).1 else 0)
          = ∑ s : State,
              (if s.2 = prefixHist (honestHistFun x y s.1.1 (2 * c))
                    (if 2 * c = 0 then 0 else 2 * c - 1) ∧ s.1.1.run x y = true then
                w s.1 else 0) := Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)
        _ = ∑ r : PType, if r.1.run x y = true then w r else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_eq_single (prefixHist (honestHistFun x y r.1 (2 * c))
              (if 2 * c = 0 then 0 else 2 * c - 1))]
            · simp
            · intro h _ hh
              simp only [hh, false_and, ↓reduceIte]
            · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_P]
    -- Compare with `(μ.toOuterMeasure {p | p.run x y = true}).toReal`.
    have hsupp_sub : μ.support ⊆ Set.range (Subtype.val : PType → Protocol X Y Bool) := by
      intro p hp
      exact ⟨⟨p, by exact_mod_cast (PublicCoin.depth_le_depth hp).trans hdepth⟩, rfl⟩
    rw [PMF.toOuterMeasure_apply]
    have htsum_eq :
        (∑' p : Protocol X Y Bool,
          ({p : Protocol X Y Bool | p.run x y = true} : Set _).indicator μ p) =
        ∑ r : PType, if r.1.run x y = true then μ r.1 else 0 := by
      rw [tsum_eq_sum (s := Finset.univ.image (Subtype.val : PType → Protocol X Y Bool))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r.1.run x y = true <;> simp [hr]
      · intro p hp
        by_cases hm : p.run x y = true
        · rw [Set.indicator_of_mem hm]
          by_contra hne
          obtain ⟨r, rfl⟩ := hsupp_sub ((PMF.mem_support_iff μ p).mpr hne)
          exact hp (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
        · exact Set.indicator_of_notMem hm _
    rw [htsum_eq, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> simp [w]
    · intro r _; split_ifs <;> simp [PMF.apply_ne_top]
  have hP_solves : P.Solves ε F := by
    intro x y b hF
    have hμb := (publicCoin_solves_partialRel_iff hε).mp hsol x y b hF
    rw [hacc x y]
    cases b
    · have hset : {p : Protocol X Y Bool | p.run x y ≠ false} =
          {p : Protocol X Y Bool | p.run x y = true} := by
        ext p; cases p.run x y <;> simp
      simpa [hset] using hμb
    · have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
        {p : Protocol X Y Bool | p.run x y = true}
      have hset : ({p : Protocol X Y Bool | p.run x y = true})ᶜ =
          {p : Protocol X Y Bool | p.run x y ≠ true} := rfl
      rw [hset] at hcompl
      simp only [↓reduceIte]
      linarith
  have hq := qcc_le_cost hP_solves
  simpa [P] using hq

end ClassicalToQuantum

end Papers.arxiv_2410_20094
