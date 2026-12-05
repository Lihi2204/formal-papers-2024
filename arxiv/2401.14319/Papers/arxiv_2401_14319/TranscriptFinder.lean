module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Katz, Ben Sela, "A Quantum
   "Lifting Theorem" for Constructions of Pseudorandom Generators from Random Oracles",
   arXiv:2401.14319, https://arxiv.org/abs/2401.14319. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14319.QuantumPrelims
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Heavy-Query Bound, Transcript Finder, and Transition Lemma (`arXiv:2401.14319`, Section 3)

This module proves Lemmas 4, 5, and 6 of Section 3 of Jonathan Katz and Ben Sela
(`arXiv:2401.14319`, `main.tex:476–593`) unconditionally under standard Lean axioms:

## Main definitions

* `Papers.arxiv_2401_14319.findTranscriptTree`: repaired adaptive classical query tree for
  Algorithm 2 (`alg:findTranscript`, `main.tex:476–492`), querying only unqueried points
  `x ∉ dom h` with `queryHitProb > δ` up to `findTranscriptLimit Q_G δ = ⌊Q_G / δ²⌋ + 1`.
* `Papers.arxiv_2401_14319.reprogrammedCondOracle`: reprogrammed conditional oracle
  distribution `O'_{g₀,h₀}` (`main.tex:545–548`).

## Main results

* `Papers.arxiv_2401_14319.heavyQuery_option_lemma`, `heavyQuery_lemma` (`lemma:heavyQuery`,
  `main.tex:516–520`): `E[|S|] ≤ E[|L|] / δ`.
* `Papers.arxiv_2401_14319.findTranscript_spec` (`lemma:findTranscriptProof`,
  `main.tex:525–537`): with probability at least `1 - δ` over `H ← O_g`, `findTranscript`
  returns `h` with `|D_h| ≤ Q_G / δ²` and `max_{x ∉ D_h} Pr[(x, ★) ∈ τ] ≤ δ`.
* `Papers.arxiv_2401_14319.reprogram_transcript_dist_eq` (`lemma:transition1`,
  `main.tex:542–593`): `O'_{g₀,h₀} = O_{g₀,h₀}`.
* `Papers.arxiv_2401_14319.findTranscript_literal_limit_counterexample`: compiling counterexample
  to the literal `limit` formula in `main.tex:478`.
-/

public section

namespace Papers.arxiv_2401_14319

open Cslib Cslib.Quantum Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Lemma 4: Heavy query lemma (`lemma:heavyQuery`, `main.tex:516–520`) -/

section HeavyQuery

/-- Conditional hit probability `Pr[x i ∈ L | view i = view i ω]` on a finite probability space. -/
noncomputable def condHitProbOption {Ω U : Type*} [Fintype Ω] [DecidableEq U]
    {q : ℕ} {View : Fin q → Type*} [∀ i, DecidableEq (View i)]
    (μ : PMF Ω) (L : Ω → Finset U) (view : (i : Fin q) → Ω → View i)
    (x : Fin q → Ω → Option U) (i : Fin q) (ω : Ω) : ℝ :=
  (∑ ω' with view i ω' = view i ω ∧ (∃ u, x i ω' = some u ∧ u ∈ L ω'), (μ ω').toReal) /
    (∑ ω' with view i ω' = view i ω, (μ ω').toReal)

/-- **Generalized heavy-query lemma** (`lemma:heavyQuery`, `main.tex:516–520`, allowing padded
`none` entries as in `main.tex:536`): if the `some` entries of `x i ω` are pairwise distinct,
then the expected number of `δ`-heavy indices is at most `E[|L|] / δ`. -/
theorem heavyQuery_option_lemma {Ω U : Type*} [Fintype Ω] [DecidableEq U]
    {q : ℕ} {View : Fin q → Type*} [∀ i, DecidableEq (View i)]
    (μ : PMF Ω) (L : Ω → Finset U) (view : (i : Fin q) → Ω → View i)
    (x : Fin q → Ω → Option U)
    (hdist : ∀ ω (i j : Fin q) (u : U), x i ω = some u → x j ω = some u → i = j)
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ ω : Ω, (μ ω).toReal *
        ((Finset.univ.filter fun i : Fin q ↦ δ ≤ condHitProbOption μ L view x i ω).card : ℝ) ≤
      (∑ ω : Ω, (μ ω).toReal * ((L ω).card : ℝ)) / δ := by
  classical
  let hit (i : Fin q) (ω : Ω) : Prop := ∃ u, x i ω = some u ∧ u ∈ L ω
  let heavy (i : Fin q) (ω : Ω) : Prop := δ ≤ condHitProbOption μ L view x i ω
  have hstep (i : Fin q) :
      δ * (∑ ω : Ω, if heavy i ω then (μ ω).toReal else 0) ≤
        ∑ ω : Ω, if hit i ω then (μ ω).toReal else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image (view i)) (g := view i)
      (fun ω _ ↦ Finset.mem_image_of_mem (view i) (Finset.mem_univ ω)),
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image (view i)) (g := view i)
      (fun ω _ ↦ Finset.mem_image_of_mem (view i) (Finset.mem_univ ω)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    let S := Finset.univ.filter fun ω : Ω ↦ view i ω = v
    let P := ∑ ω ∈ S, (μ ω).toReal
    let Q := ∑ ω ∈ S, if hit i ω then (μ ω).toReal else 0
    have hconst (ω : Ω) (hω : ω ∈ S) : condHitProbOption μ L view x i ω = Q / P := by
      have hv : view i ω = v := (Finset.mem_filter.mp hω).2
      simp only [condHitProbOption, hv, Q, P, S, hit]
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω' _ ↦ ?_
      by_cases h1 : view i ω' = v <;> by_cases h2 : ∃ u, x i ω' = some u ∧ u ∈ L ω' <;>
        simp [h1, h2]
    have hP_nonneg : 0 ≤ P := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    have hQ_nonneg : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hLHS : ∑ ω ∈ S, (if heavy i ω then (μ ω).toReal else 0) =
        if δ ≤ Q / P then P else 0 := by
      by_cases hcond : δ ≤ Q / P
      · simp only [hcond, ↓reduceIte, P]
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        simp only [heavy, hconst ω hω, hcond, ↓reduceIte]
      · simp only [hcond, ↓reduceIte]
        exact Finset.sum_eq_zero fun ω hω ↦ by
          simp only [heavy, hconst ω hω, hcond, ↓reduceIte]
    change δ * (∑ ω ∈ S, if heavy i ω then (μ ω).toReal else 0) ≤ Q
    rw [hLHS]
    by_cases hcond : δ ≤ Q / P
    · simp only [hcond, ↓reduceIte]
      by_cases hP0 : P = 0
      · rw [hP0, mul_zero]
        exact hQ_nonneg
      · have hPpos : 0 < P := lt_of_le_of_ne hP_nonneg (Ne.symm hP0)
        exact (le_div_iff₀ hPpos).mp hcond
    · simp only [hcond, ↓reduceIte, mul_zero]
      exact hQ_nonneg
  have hsum_i :
      δ * (∑ ω : Ω, (μ ω).toReal *
          ((Finset.univ.filter fun i : Fin q ↦ heavy i ω).card : ℝ)) ≤
        ∑ ω : Ω, (μ ω).toReal *
          ((Finset.univ.filter fun i : Fin q ↦ hit i ω).card : ℝ) := by
    have hL :
        ∑ ω : Ω, (μ ω).toReal *
            ((Finset.univ.filter fun i : Fin q ↦ heavy i ω).card : ℝ) =
          ∑ i : Fin q, ∑ ω : Ω, if heavy i ω then (μ ω).toReal else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    have hR :
        ∑ ω : Ω, (μ ω).toReal *
            ((Finset.univ.filter fun i : Fin q ↦ hit i ω).card : ℝ) =
          ∑ i : Fin q, ∑ ω : Ω, if hit i ω then (μ ω).toReal else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hL, hR, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hstep i
  have hcard_le (ω : Ω) :
      ((Finset.univ.filter fun i : Fin q ↦ hit i ω).card : ℝ) ≤ ((L ω).card : ℝ) := by
    have hnat : (Finset.univ.filter fun i : Fin q ↦ hit i ω).card ≤ (L ω).card := by
      calc
        (Finset.univ.filter fun i : Fin q ↦ hit i ω).card
            ≤ ((L ω).image Option.some).card := by
              refine Finset.card_le_card_of_injOn (fun i ↦ x i ω) ?_ ?_
              · intro i hi
                obtain ⟨u, hu, huL⟩ := (Finset.mem_filter.mp hi).2
                change x i ω ∈ ((L ω).image Option.some : Set (Option U))
                rw [hu]
                exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Option.some huL)
              · intro i hi j hj heq
                obtain ⟨u, hu, _⟩ := (Finset.mem_filter.mp hi).2
                exact hdist ω i j u hu (heq.symm.trans hu)
        _ = (L ω).card := Finset.card_image_of_injective (L ω) (Option.some_injective U)
    exact_mod_cast hnat
  have htotal :
      δ * (∑ ω : Ω, (μ ω).toReal *
          ((Finset.univ.filter fun i : Fin q ↦ heavy i ω).card : ℝ)) ≤
        ∑ ω : Ω, (μ ω).toReal * ((L ω).card : ℝ) := by
    refine hsum_i.trans (Finset.sum_le_sum fun ω _ ↦ ?_)
    exact mul_le_mul_of_nonneg_left (hcard_le ω) ENNReal.toReal_nonneg
  exact (le_div_iff₀ hδ).mpr (by linarith)

/-- Prefix view `(z₁, x₁, ..., zᵢ)` up to step `i` for Lemma 4 (`main.tex:519`). -/
def prefixView {Ω U Z : Type*} {q : ℕ} (z : Fin q → Ω → Z) (x : Fin q → Ω → U)
    (i : Fin q) (ω : Ω) : (Fin (i.1 + 1) → Z) × (Fin i.1 → U) :=
  (fun j ↦ z ⟨j.1, Nat.lt_of_lt_of_le j.2 i.2⟩ ω,
   fun j ↦ x ⟨j.1, Nat.lt_trans j.2 i.2⟩ ω)

/-- **Lemma 4** (`lemma:heavyQuery`, `main.tex:516–520`, Austrin et al. Lemma 3.6):
For any finite sequence of correlated random variables `L, z₁, x₁, ..., z_q, x_q` where `L`
ranges over subsets of `U` and the `x_i` are pairwise distinct, letting
`S = {x_i | Pr[x_i ∈ L | z₁, x₁, ..., z_i] ≥ δ}`, we have `E[|S|] ≤ E[|L|] / δ`. -/
theorem heavyQuery_lemma {Ω U Z : Type*} [Fintype Ω] [DecidableEq U] [DecidableEq Z]
    {q : ℕ} (μ : PMF Ω) (L : Ω → Finset U) (z : Fin q → Ω → Z) (x : Fin q → Ω → U)
    (hdist : ∀ ω (i j : Fin q), i ≠ j → x i ω ≠ x j ω)
    {δ : ℝ} (hδ : 0 < δ) :
    ∑ ω : Ω, (μ ω).toReal *
        (((Finset.univ.filter fun i : Fin q ↦
            δ ≤ condHitProbOption μ L (prefixView z x) (fun j ω' ↦ some (x j ω')) i ω).image
          (fun i ↦ x i ω)).card : ℝ) ≤
      (∑ ω : Ω, (μ ω).toReal * ((L ω).card : ℝ)) / δ := by
  have hbase := heavyQuery_option_lemma μ L (prefixView z x) (fun j ω' ↦ some (x j ω'))
    (fun ω i j u hi hj ↦ by
      by_contra hne
      exact hdist ω i j hne (Option.some.inj (hi.trans hj.symm))) hδ
  refine le_trans ?_ hbase
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  exact_mod_cast Finset.card_image_le

end HeavyQuery

/-! ### Algorithm 2 (`findTranscript`) and Lemma 5 (`lemma:findTranscriptProof`) -/

section FindTranscript

variable {n m k l : ℕ}

/-- Probability `Pr_{τ ← T_{g,h}}[(x, ★) ∈ τ]` that `x` appears in the transcript domain
(`main.tex:483, 529`). -/
noncomputable def queryHitProb (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (h : PartialFunc n m) (hne : CondDefined G g h) (x : BitString n) : ℝ :=
  ∑ τ : PartialFunc n m, if x ∈ dom τ then (condTranscript G g h hne τ).toReal else 0

/-- Sum characterization of `queryHitProb`. -/
theorem queryHitProb_eq_sum (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (h : PartialFunc n m) (hne : CondDefined G g h) (x : BitString n) :
    queryHitProb G g h hne x =
      ∑ τ : PartialFunc n m, if x ∈ dom τ then (condTranscript G g h hne τ).toReal else 0 := by
  rfl

/-- Direct counting expression for `queryHitProb` over `goodPairs G g h`. -/
theorem queryHitProb_eq_div (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (h : PartialFunc n m) (hne : CondDefined G g h) (x : BitString n) :
    queryHitProb G g h hne x =
      (((goodPairs G g h).filter fun p ↦ x ∈ dom (G.transcript p.1 p.2)).card : ℝ) /
        ((goodPairs G g h).card : ℝ) := by
  classical
  have h1 : queryHitProb G g h hne x =
      ∑ p : Oracle n m × BitString k,
        if x ∈ dom (G.transcript p.1 p.2) then (condJoint G g h hne p).toReal else 0 := by
    rw [queryHitProb]
    have hmap : ∀ τ : PartialFunc n m,
        (condTranscript G g h hne τ).toReal =
          ∑ p : Oracle n m × BitString k,
            if τ = G.transcript p.1 p.2 then (condJoint G g h hne p).toReal else 0 := by
      intro τ
      rw [condTranscript_eq_map, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun p _ ↦ by
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hτ : τ = G.transcript p.1 p.2 <;> simp [hτ]
    simp_rw [hmap]
    calc
      ∑ τ : PartialFunc n m,
          (if x ∈ dom τ then ∑ p : Oracle n m × BitString k,
            if τ = G.transcript p.1 p.2 then (condJoint G g h hne p).toReal else 0 else 0)
          = ∑ τ : PartialFunc n m, ∑ p : Oracle n m × BitString k,
              if τ = G.transcript p.1 p.2 ∧ x ∈ dom τ then
                (condJoint G g h hne p).toReal else 0 := by
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            by_cases hx : x ∈ dom τ
            · simp only [hx, ↓reduceIte, and_true]
            · simp only [hx, ↓reduceIte, and_false, Finset.sum_const_zero]
      _ = ∑ p : Oracle n m × BitString k, ∑ τ : PartialFunc n m,
            if τ = G.transcript p.1 p.2 ∧ x ∈ dom τ then
              (condJoint G g h hne p).toReal else 0 := Finset.sum_comm
      _ = ∑ p : Oracle n m × BitString k,
            if x ∈ dom (G.transcript p.1 p.2) then (condJoint G g h hne p).toReal else 0 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_eq_single (G.transcript p.1 p.2)]
            · simp
            · intro τ _ hneτ
              simp [hneτ]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [h1]
  have h2 :
      ∑ p : Oracle n m × BitString k,
          (if x ∈ dom (G.transcript p.1 p.2) then (condJoint G g h hne p).toReal else 0) =
        ∑ p ∈ (goodPairs G g h).filter (fun p ↦ x ∈ dom (G.transcript p.1 p.2)),
          ((goodPairs G g h).card : ℝ)⁻¹ := by
    rw [show (goodPairs G g h).filter (fun p ↦ x ∈ dom (G.transcript p.1 p.2)) =
          Finset.univ.filter (fun p ↦ p ∈ goodPairs G g h ∧ x ∈ dom (G.transcript p.1 p.2)) by
        ext p; simp,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [condJoint_apply]
    by_cases h1 : p ∈ goodPairs G g h <;> by_cases h2 : x ∈ dom (G.transcript p.1 p.2) <;>
      simp [h1, h2]
  rw [h2, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Next heavy query chosen by `findTranscript`: picks an unqueried point `x ∉ dom h` maximizing
`queryHitProb G g h hne x` whenever the maximum exceeds `δ` (`main.tex:480–486`). -/
noncomputable def nextHeavyQuery (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (h : PartialFunc n m) : Option (BitString n) := by
  classical
  exact if hne : CondDefined G g h then
    if hcompl : (dom h)ᶜ.Nonempty then
      if δ < queryHitProb G g h hne
          (Classical.choose (Finset.exists_max_image (dom h)ᶜ (queryHitProb G g h hne) hcompl))
      then
        some (Classical.choose (Finset.exists_max_image (dom h)ᶜ (queryHitProb G g h hne) hcompl))
      else none
    else none
  else none

/-- If `nextHeavyQuery G g δ h = some x`, then `CondDefined G g h`, `x ∉ dom h`, and
`δ < queryHitProb G g h hne x`. -/
theorem nextHeavyQuery_some_spec {G : ClassicalDetAlg n m (BitString k) (BitString l)}
    {g : BitString l} {δ : ℝ} {h : PartialFunc n m} {x : BitString n}
    (hsome : nextHeavyQuery G g δ h = some x) :
    ∃ hne : CondDefined G g h, x ∉ dom h ∧ δ < queryHitProb G g h hne x := by
  classical
  unfold nextHeavyQuery at hsome
  split_ifs at hsome with hne hcompl hgt
  have hspec := Classical.choose_spec
    (Finset.exists_max_image (dom h)ᶜ (queryHitProb G g h hne) hcompl)
  have hx : Classical.choose
      (Finset.exists_max_image (dom h)ᶜ (queryHitProb G g h hne) hcompl) = x :=
    Option.some.inj hsome
  refine ⟨hne, ?_, hx ▸ hgt⟩
  exact Finset.mem_compl.mp (hx ▸ hspec.1)

/-- If `CondDefined G g h` and `nextHeavyQuery G g δ h = none`, then every unqueried point
`x ∉ dom h` satisfies `queryHitProb G g h hne x ≤ δ`. -/
theorem queryHitProb_le_of_nextHeavyQuery_none
    {G : ClassicalDetAlg n m (BitString k) (BitString l)}
    {g : BitString l} {δ : ℝ} {h : PartialFunc n m} (hne : CondDefined G g h)
    (hnone : nextHeavyQuery G g δ h = none) {x : BitString n} (hx : x ∉ dom h) :
    queryHitProb G g h hne x ≤ δ := by
  classical
  unfold nextHeavyQuery at hnone
  have hcompl : (dom h)ᶜ.Nonempty := ⟨x, Finset.mem_compl.mpr hx⟩
  simp only [hne, ↓reduceDIte, hcompl] at hnone
  split_ifs at hnone with hgt
  have hspec := Classical.choose_spec
    (Finset.exists_max_image (dom h)ᶜ (queryHitProb G g h hne) hcompl)
  exact (hspec.2 x (Finset.mem_compl.mpr hx)).trans (not_lt.mp hgt)

/-- Query limit `⌊Q_G / δ²⌋ + 1` for repaired `findTranscript` (fixing the `δ → 1` underflow
of `⌈-ln(δ) · 4 Q_G² / δ²⌉ + 1` in `main.tex:478`). -/
noncomputable def findTranscriptLimit (Q_G : ℕ) (δ : ℝ) : ℕ :=
  Nat.floor ((Q_G : ℝ) / δ ^ 2) + 1

/-- Formula for `findTranscriptLimit`. -/
theorem findTranscriptLimit_eq (Q_G : ℕ) (δ : ℝ) :
    findTranscriptLimit Q_G δ = Nat.floor ((Q_G : ℝ) / δ ^ 2) + 1 := by
  rfl

/-- Recursive builder for the repaired `findTranscript` classical query tree
(`main.tex:476–492`). -/
noncomputable def findTranscriptAux (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) :
    ℕ → PartialFunc n m → ClassicalQueryTree (BitString n) (BitString m) (PartialFunc n m)
  | 0, h => .leaf h
  | fuel + 1, h =>
    match nextHeavyQuery G g δ h with
    | none => .leaf h
    | some x => .query x fun y ↦ findTranscriptAux G g δ fuel (updatePartial h x y)

/-- Repaired Algorithm 2 (`alg:findTranscript`, `main.tex:476–492`) as an adaptive classical
query tree returning the exact partial function `h` of queried oracle entries. -/
noncomputable def findTranscriptTree (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) :
    ClassicalQueryTree (BitString n) (BitString m) (PartialFunc n m) :=
  findTranscriptAux G g δ (findTranscriptLimit G.queries δ) emptyPartial

/-- Worst-case depth of `findTranscriptAux` is bounded by `fuel`. -/
theorem depth_findTranscriptAux_le (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (fuel : ℕ) (h : PartialFunc n m) :
    (findTranscriptAux G g δ fuel h).depth ≤ fuel := by
  induction fuel generalizing h with
  | zero => simp [findTranscriptAux]
  | succ fuel ih =>
    simp only [findTranscriptAux]
    cases nextHeavyQuery G g δ h with
    | none => simp
    | some x =>
      simp only [ClassicalQueryTree.depth_query]
      have hsup :
          Finset.univ.sup (fun y ↦ (findTranscriptAux G g δ fuel (updatePartial h x y)).depth) ≤
            fuel := Finset.sup_le fun y _ ↦ ih (updatePartial h x y)
      omega

/-- Worst-case query depth of `findTranscriptTree` is at most `findTranscriptLimit G.queries δ`. -/
theorem depth_findTranscriptTree_le (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) :
    (findTranscriptTree G g δ).depth ≤ findTranscriptLimit G.queries δ :=
  depth_findTranscriptAux_le G g δ _ emptyPartial

/-- Output of `findTranscriptAux` equals the union of the starting partial function `h` and its
own query transcript. -/
theorem eval_findTranscriptAux_eq_union (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (fuel : ℕ) (h : PartialFunc n m) (H : Oracle n m) :
    (findTranscriptAux G g δ fuel h).eval H =
      unionPartial h ((findTranscriptAux G g δ fuel h).transcript H) := by
  induction fuel generalizing h with
  | zero =>
    simp [findTranscriptAux]
  | succ fuel ih =>
    simp only [findTranscriptAux]
    cases hq : nextHeavyQuery G g δ h with
    | none => simp
    | some x =>
      simp only [ClassicalQueryTree.eval_query, ClassicalQueryTree.transcript_query]
      rw [ih (updatePartial h x (H x))]
      funext z
      rw [unionPartial_apply, unionPartial_apply]
      by_cases hz : z = x
      · subst z
        obtain ⟨_, hxnot, _⟩ := nextHeavyQuery_some_spec hq
        have hnone : h x = none := by
          by_contra hne
          exact hxnot (mem_dom_iff.mpr (Option.isSome_iff_ne_none.mpr hne))
        simp [updatePartial_self, hnone]
      · simp [updatePartial_of_ne _ hz]

/-- `findTranscriptTree` returns its own exact query transcript (`main.tex:658–661`). -/
theorem eval_findTranscriptTree_eq_transcript
    (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (H : Oracle n m) :
    (findTranscriptTree G g δ).eval H = (findTranscriptTree G g δ).transcript H := by
  rw [findTranscriptTree, eval_findTranscriptAux_eq_union, unionPartial_emptyPartial_left]

/-- Key invariance (`main.tex:660`): two oracles yield the same `findTranscriptTree` output iff
the second oracle is consistent with the first oracle's output. -/
theorem eval_findTranscriptTree_eq_iff_consistent
    (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (H H' : Oracle n m) :
    (findTranscriptTree G g δ).eval H' = (findTranscriptTree G g δ).eval H ↔
      Consistent H' ((findTranscriptTree G g δ).eval H) := by
  rw [eval_findTranscriptTree_eq_transcript, eval_findTranscriptTree_eq_transcript]
  exact ClassicalQueryTree.transcript_eq_iff_consistent (findTranscriptTree G g δ)

/-- A partial function `h` is `(G, g, δ)`-good when `(g, h)` is realizable and every unqueried
oracle input appears in `τ ← T_{g,h}` with probability at most `δ` (`main.tex:529`). -/
def IsGoodPartial (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (h : PartialFunc n m) : Prop :=
  ∃ hne : CondDefined G g h, ∀ x : BitString n, x ∉ dom h → queryHitProb G g h hne x ≤ δ

/-- Characterization of `IsGoodPartial`. -/
theorem isGoodPartial_iff {G : ClassicalDetAlg n m (BitString k) (BitString l)}
    {g : BitString l} {δ : ℝ} {h : PartialFunc n m} :
    IsGoodPartial G g δ h ↔
      ∃ hne : CondDefined G g h, ∀ x : BitString n, x ∉ dom h → queryHitProb G g h hne x ≤ δ := by
  rfl

/-- Partial function state after `t` steps of `findTranscript` on oracle `H`. -/
private noncomputable def ftState (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (H : Oracle n m) : ℕ → PartialFunc n m
  | 0 => emptyPartial
  | t + 1 =>
    match nextHeavyQuery G g δ (ftState G g δ H t) with
    | none => ftState G g δ H t
    | some x => updatePartial (ftState G g δ H t) x (H x)

/-- Query chosen at step `t` of `findTranscript` on oracle `H` (`none` if already stopped). -/
private noncomputable def ftQuery (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (H : Oracle n m) (t : ℕ) : Option (BitString n) :=
  nextHeavyQuery G g δ (ftState G g δ H t)

private theorem ftState_consistent (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (H : Oracle n m) (t : ℕ) :
    Consistent H (ftState G g δ H t) := by
  induction t with
  | zero => exact consistent_emptyPartial H
  | succ t ih =>
    simp only [ftState]
    cases nextHeavyQuery G g δ (ftState G g δ H t) with
    | none => exact ih
    | some x => exact consistent_updatePartial_of_consistent ih x

private theorem ftState_eq_of_consistent (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) {H H' : Oracle n m} (t : ℕ)
    (hcons : Consistent H' (ftState G g δ H t)) :
    ftState G g δ H' t = ftState G g δ H t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    cases hq : nextHeavyQuery G g δ (ftState G g δ H t) with
    | none =>
      simp only [ftState, hq] at hcons ⊢
      have hprev := ih hcons
      rw [hprev, hq]
    | some x =>
      simp only [ftState, hq] at hcons ⊢
      have hHx : H' x = H x := hcons.apply (updatePartial_self _ x (H x))
      have hcons_prev : Consistent H' (ftState G g δ H t) := by
        rw [consistent_iff]
        intro z w hzw
        by_cases hz : z = x
        · subst hz
          exact hHx.trans ((ftState_consistent G g δ H t).apply hzw)
        · exact hcons.apply (by rw [updatePartial_of_ne _ hz]; exact hzw)
      have hprev := ih hcons_prev
      rw [hprev, hq]
      dsimp only
      rw [hHx]

private theorem ftState_eq_iff_consistent (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (H H' : Oracle n m) (t : ℕ) :
    ftState G g δ H' t = ftState G g δ H t ↔ Consistent H' (ftState G g δ H t) := by
  constructor
  · intro heq
    rw [← heq]
    exact ftState_consistent G g δ H' t
  · exact ftState_eq_of_consistent G g δ t

private theorem ftState_dom_mono (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (H : Oracle n m) {i j : ℕ} (hij : i ≤ j) :
    dom (ftState G g δ H i) ⊆ dom (ftState G g δ H j) := by
  induction hij with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    refine ih.trans ?_
    simp only [ftState]
    cases nextHeavyQuery G g δ (ftState G g δ H m) with
    | none => exact Subset.rfl
    | some x =>
      rw [dom_updatePartial]
      exact Finset.subset_insert _ _

private theorem ftQuery_distinct (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (H : Oracle n m) {i j : ℕ} {u : BitString n}
    (hi : ftQuery G g δ H i = some u) (hj : ftQuery G g δ H j = some u) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem_succ : u ∈ dom (ftState G g δ H (i + 1)) := by
      simp only [ftState, ftQuery] at hi ⊢
      rw [hi, dom_updatePartial]
      exact Finset.mem_insert_self u _
    exact (nextHeavyQuery_some_spec hj).2.1 (ftState_dom_mono G g δ H hlt hmem_succ)
  · have hmem_succ : u ∈ dom (ftState G g δ H (j + 1)) := by
      simp only [ftState, ftQuery] at hj ⊢
      rw [hj, dom_updatePartial]
      exact Finset.mem_insert_self u _
    exact (nextHeavyQuery_some_spec hi).2.1 (ftState_dom_mono G g δ H hgt hmem_succ)

private theorem ftState_eq_eval_findTranscriptAux
    (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (H : Oracle n m) (fuel t : ℕ) :
    (findTranscriptAux G g δ fuel (ftState G g δ H t)).eval H =
      ftState G g δ H (t + fuel) := by
  induction fuel generalizing t with
  | zero => simp [findTranscriptAux]
  | succ fuel ih =>
    simp only [findTranscriptAux]
    cases hq : nextHeavyQuery G g δ (ftState G g δ H t) with
    | none =>
      simp only [ClassicalQueryTree.eval_leaf]
      have hstay (r : ℕ) : ftState G g δ H (t + r) = ftState G g δ H t := by
        induction r with
        | zero => rfl
        | succ r ihr =>
          rw [← Nat.add_assoc]
          simp only [ftState, ihr, hq]
      exact (hstay (fuel + 1)).symm
    | some x =>
      simp only [ClassicalQueryTree.eval_query]
      have hnext : updatePartial (ftState G g δ H t) x (H x) = ftState G g δ H (t + 1) := by
        simp [ftState, hq]
      rw [hnext, ih (t + 1), Nat.add_assoc, Nat.add_comm 1 fuel]

private theorem ftState_card_le (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (H : Oracle n m) (t : ℕ) :
    (dom (ftState G g δ H t)).card ≤ t := by
  induction t with
  | zero => simp [ftState]
  | succ t ih =>
    cases hq : nextHeavyQuery G g δ (ftState G g δ H t) with
    | none =>
      simp only [ftState, hq]
      omega
    | some x =>
      simp only [ftState, hq, dom_updatePartial]
      have := Finset.card_insert_le x (dom (ftState G g δ H t))
      omega

private theorem ftQuery_some_of_not_good_or_card_ge
    (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (δ : ℝ) (H : Oracle n m) (s : BitString k) (hG : G.eval H s = g)
    (q : ℕ)
    (hbad : ¬ ((dom (ftState G g δ H q)).card < q ∧ IsGoodPartial G g δ (ftState G g δ H q)))
    (i : Fin q) : (ftQuery G g δ H i.1).isSome := by
  by_contra hnot
  have hnone : ftQuery G g δ H i.1 = none := Option.not_isSome_iff_eq_none.mp hnot
  let idx : ℕ := i.1
  have hidx_lt : idx < q := i.2
  have hnone' : nextHeavyQuery G g δ (ftState G g δ H idx) = none := hnone
  have hstay (r : ℕ) : ftState G g δ H (idx + r) = ftState G g δ H idx := by
    induction r with
    | zero => rfl
    | succ r ihr =>
      rw [← Nat.add_assoc]
      simp only [ftState, ihr, hnone']
  have hq_eq : ftState G g δ H q = ftState G g δ H idx := by
    have hk : idx + (q - idx) = q := Nat.add_sub_of_le (Nat.le_of_lt hidx_lt)
    rw [← hk, hstay]
  have hcard_lt : (dom (ftState G g δ H q)).card < q := by
    rw [hq_eq]
    exact lt_of_le_of_lt (ftState_card_le G g δ H idx) hidx_lt
  have hne : CondDefined G g (ftState G g δ H q) :=
    ⟨(H, s), mem_goodPairs.mpr ⟨ftState_consistent G g δ H q, hG⟩⟩
  have hgood : IsGoodPartial G g δ (ftState G g δ H q) :=
    ⟨hne, fun x hx ↦ queryHitProb_le_of_nextHeavyQuery_none hne (hq_eq ▸ hnone') hx⟩
  exact hbad ⟨hcard_lt, hgood⟩

/-- **Lemma 5** (`lemma:findTranscriptProof`, `main.tex:525–537`, with repaired `findTranscript`):
For any `δ > 0` and `g` in the range of `G`, with probability at least `1 - δ` over
`H ← O_g`, `findTranscriptTree G g δ` outputs a partial function `h` with
`|dom h| ≤ Q_G / δ²` and `max_{x ∉ dom h} Pr_{τ ← T_{g,h}}[(x, ★) ∈ τ] ≤ δ`. -/
theorem findTranscript_spec (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (hne : InRange G g) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤
      ((oracleGivenOutput G g hne).toOuterMeasure
        {H : Oracle n m |
          ((dom ((findTranscriptTree G g δ).eval H)).card : ℝ) ≤ (G.queries : ℝ) / δ ^ 2 ∧
            IsGoodPartial G g δ ((findTranscriptTree G g δ).eval H)}).toReal := by
  classical
  let q := findTranscriptLimit G.queries δ
  let Ω := {p : Oracle n m × BitString k // p ∈ goodPairs G g emptyPartial}
  have : Nonempty Ω := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let μ : PMF Ω := PMF.uniformOfFintype Ω
  let L (ω : Ω) : Finset (BitString n) := dom (G.transcript ω.1.1 ω.1.2)
  let view (i : Fin q) (ω : Ω) : PartialFunc n m := ftState G g δ ω.1.1 i.1
  let x (i : Fin q) (ω : Ω) : Option (BitString n) := ftQuery G g δ ω.1.1 i.1
  have hdist : ∀ ω (i j : Fin q) (u : BitString n), x i ω = some u → x j ω = some u → i = j :=
    fun ω i j u hi hj ↦ Fin.ext (ftQuery_distinct G g δ ω.1.1 hi hj)
  have hheavy := heavyQuery_option_lemma μ L view x hdist hδ
  have hEL_le : ∑ ω : Ω, (μ ω).toReal * ((L ω).card : ℝ) ≤ (G.queries : ℝ) := by
    calc
      ∑ ω : Ω, (μ ω).toReal * ((L ω).card : ℝ)
          ≤ ∑ ω : Ω, (μ ω).toReal * (G.queries : ℝ) := by
            refine Finset.sum_le_sum fun ω _ ↦
              mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.card_dom_transcript_le ω.1.1 ω.1.2))
                ENNReal.toReal_nonneg
      _ = (∑ ω : Ω, (μ ω).toReal) * (G.queries : ℝ) := (Finset.sum_mul ..).symm
      _ = (G.queries : ℝ) := by rw [Cslib.Probability.PMF.sum_toReal, one_mul]
  have hcond_eq (i : Fin q) (ω : Ω) {u : BitString n} (hu : x i ω = some u) :
      δ ≤ condHitProbOption μ L view x i ω := by
    obtain ⟨hne_h, _, hgt⟩ := nextHeavyQuery_some_spec hu
    let h := ftState G g δ ω.1.1 i.1
    have hview_iff (ω' : Ω) : view i ω' = h ↔ ω'.1 ∈ goodPairs G g h := by
      simp only [view, h, ftState_eq_iff_consistent, mem_goodPairs]
      have hG' : G.eval ω'.1.1 ω'.1.2 = g := (mem_goodPairs.mp ω'.2).2
      simp [hG']
    have hx_const (ω' : Ω) (hv : view i ω' = h) : x i ω' = some u := by
      simp only [x, ftQuery]
      change nextHeavyQuery G g δ (view i ω') = some u
      rw [hv]
      exact hu
    have hcard_denom :
        (Finset.univ.filter fun ω' : Ω ↦ view i ω' = view i ω).card = (goodPairs G g h).card := by
      refine Finset.card_bij (fun ω' _ ↦ ω'.1) ?_ ?_ ?_
      · intro ω' hω'
        exact (hview_iff ω').mp (Finset.mem_filter.mp hω').2
      · intro ω₁ _ ω₂ _ heq
        exact Subtype.ext heq
      · intro p hp
        have hp0 : p ∈ goodPairs G g emptyPartial :=
          mem_goodPairs.mpr ⟨consistent_emptyPartial p.1, (mem_goodPairs.mp hp).2⟩
        exact ⟨⟨p, hp0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hview_iff ⟨p, hp0⟩).mpr hp⟩, rfl⟩
    have hcard_num :
        (Finset.univ.filter fun ω' : Ω ↦
            view i ω' = view i ω ∧ (∃ v, x i ω' = some v ∧ v ∈ L ω')).card =
          ((goodPairs G g h).filter fun p ↦ u ∈ dom (G.transcript p.1 p.2)).card := by
      refine Finset.card_bij (fun ω' _ ↦ ω'.1) ?_ ?_ ?_
      · intro ω' hω'
        obtain ⟨hv, v, hvx, hvL⟩ := (Finset.mem_filter.mp hω').2
        have hvu : v = u := Option.some.inj (hvx.symm.trans (hx_const ω' hv))
        exact Finset.mem_filter.mpr ⟨(hview_iff ω').mp hv, hvu ▸ hvL⟩
      · intro ω₁ _ ω₂ _ heq
        exact Subtype.ext heq
      · intro p hp
        obtain ⟨hpg, huL⟩ := Finset.mem_filter.mp hp
        have hp0 : p ∈ goodPairs G g emptyPartial :=
          mem_goodPairs.mpr ⟨consistent_emptyPartial p.1, (mem_goodPairs.mp hpg).2⟩
        have hv : view i ⟨p, hp0⟩ = h := (hview_iff ⟨p, hp0⟩).mpr hpg
        exact ⟨⟨p, hp0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, u, hx_const _ hv, huL⟩, rfl⟩
    have hprob_eq : condHitProbOption μ L view x i ω = queryHitProb G g h hne_h u := by
      rw [condHitProbOption, queryHitProb_eq_div]
      have hconst_μ (ω' : Ω) : (μ ω').toReal = ((Fintype.card Ω : ℝ))⁻¹ := by
        simp [μ, PMF.uniformOfFintype_apply]
      simp_rw [hconst_μ]
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_num, hcard_denom]
      have hcardΩ_ne : ((Fintype.card Ω : ℝ))⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      rw [mul_div_mul_right _ _ hcardΩ_ne]
    rw [hprob_eq]
    exact le_of_lt hgt
  let bad (H : Oracle n m) : Prop :=
    ¬ (((dom ((findTranscriptTree G g δ).eval H)).card : ℝ) ≤ (G.queries : ℝ) / δ ^ 2 ∧
        IsGoodPartial G g δ ((findTranscriptTree G g δ).eval H))
  have heval_eq (H : Oracle n m) :
      (findTranscriptTree G g δ).eval H = ftState G g δ H q := by
    simpa only [findTranscriptTree, ftState, Nat.zero_add] using
      ftState_eq_eval_findTranscriptAux G g δ H q 0
  have hbad_all_heavy (ω : Ω) (hbad : bad ω.1.1) :
      (Finset.univ.filter fun i : Fin q ↦ δ ≤ condHitProbOption μ L view x i ω).card = q := by
    have hbad' : ¬ ((dom (ftState G g δ ω.1.1 q)).card < q ∧
        IsGoodPartial G g δ (ftState G g δ ω.1.1 q)) := by
      intro ⟨hlt, hgood⟩
      apply hbad
      rw [heval_eq]
      refine ⟨?_, hgood⟩
      have hle : (dom (ftState G g δ ω.1.1 q)).card ≤ Nat.floor ((G.queries : ℝ) / δ ^ 2) := by
        have hlt' : (dom (ftState G g δ ω.1.1 q)).card < Nat.floor ((G.queries : ℝ) / δ ^ 2) + 1 :=
          hlt
        omega
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
    have hall : ∀ i : Fin q, δ ≤ condHitProbOption μ L view x i ω := by
      intro i
      have hisSome := ftQuery_some_of_not_good_or_card_ge G g δ ω.1.1 ω.1.2
        (mem_goodPairs.mp ω.2).2 q hbad' i
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hisSome
      exact hcond_eq i ω hu
    rw [Finset.filter_true_of_mem fun i _ ↦ hall i, Finset.card_univ, Fintype.card_fin]
  have hmarkov :
      (q : ℝ) * (∑ ω : Ω, if bad ω.1.1 then (μ ω).toReal else 0) ≤ (G.queries : ℝ) / δ := by
    calc
      (q : ℝ) * (∑ ω : Ω, if bad ω.1.1 then (μ ω).toReal else 0)
          = ∑ ω : Ω, if bad ω.1.1 then (μ ω).toReal * (q : ℝ) else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            split_ifs <;> ring
      _ ≤ ∑ ω : Ω, (μ ω).toReal *
            ((Finset.univ.filter fun i : Fin q ↦
              δ ≤ condHitProbOption μ L view x i ω).card : ℝ) := by
            refine Finset.sum_le_sum fun ω _ ↦ ?_
            by_cases hb : bad ω.1.1
            · simp only [hb, ↓reduceIte, hbad_all_heavy ω hb, le_rfl]
            · simp only [hb, ↓reduceIte]
              positivity
      _ ≤ (∑ ω : Ω, (μ ω).toReal * ((L ω).card : ℝ)) / δ := hheavy
      _ ≤ (G.queries : ℝ) / δ := div_le_div_of_nonneg_right hEL_le (le_of_lt hδ)
  have hbad_prob_eq :
      (∑ ω : Ω, if bad ω.1.1 then (μ ω).toReal else 0) =
        ∑ H : Oracle n m, if bad H then (oracleGivenOutput G g hne H).toReal else 0 := by
    have hcardΩ : Fintype.card Ω = (goodPairs G g emptyPartial).card := Fintype.card_coe _
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Oracle n m)))
      (g := fun ω : Ω ↦ ω.1.1) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    by_cases hb : bad H
    · simp only [hb, ↓reduceIte]
      have hterm : ∑ ω : Ω with ω.1.1 = H, (if bad ω.1.1 then (μ ω).toReal else 0) =
          ∑ ω : Ω with ω.1.1 = H, ((goodPairs G g emptyPartial).card : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        have hH : ω.1.1 = H := (Finset.mem_filter.mp hω).2
        simp [hH, hb, μ, PMF.uniformOfFintype_apply, hcardΩ]
      rw [hterm, Finset.sum_const, nsmul_eq_mul, oracleGivenOutput_eq, condOracle_apply,
        ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
      congr 1
      norm_cast
      refine Finset.card_bij (fun ω _ ↦ ω.1) ?_ ?_ ?_
      · intro ω hω
        exact Finset.mem_filter.mpr ⟨ω.2, (Finset.mem_filter.mp hω).2⟩
      · intro ω₁ _ ω₂ _ heq
        exact Subtype.ext heq
      · intro p hp
        obtain ⟨hp0, hpH⟩ := Finset.mem_filter.mp hp
        exact ⟨⟨p, hp0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpH⟩, rfl⟩
    · simp only [hb, ↓reduceIte]
      exact Finset.sum_eq_zero fun ω hω ↦ by
        have hH : ω.1.1 = H := (Finset.mem_filter.mp hω).2
        simp [hH, hb]
  have hbad_le_δ :
      (∑ H : Oracle n m, if bad H then (oracleGivenOutput G g hne H).toReal else 0) ≤ δ := by
    rw [← hbad_prob_eq]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      simp only [q, findTranscriptLimit]
      positivity
    have hq_gt : (G.queries : ℝ) / δ ^ 2 < (q : ℝ) := by
      simp only [q, findTranscriptLimit, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hdiv : (G.queries : ℝ) / δ ≤ (q : ℝ) * δ := by
      have h1 := mul_le_mul_of_nonneg_right (le_of_lt hq_gt) (le_of_lt hδ)
      have h2 : (G.queries : ℝ) / δ ^ 2 * δ = (G.queries : ℝ) / δ := by field_simp
      linarith
    exact le_of_mul_le_mul_left (hmarkov.trans hdiv) hq_pos
  have hcomp_sum :
      (∑ H : Oracle n m, if bad H then (oracleGivenOutput G g hne H).toReal else 0) +
        (∑ H : Oracle n m, if ¬ bad H then (oracleGivenOutput G g hne H).toReal else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ H : Oracle n m,
          ((if bad H then (oracleGivenOutput G g hne H).toReal else 0) +
            if ¬ bad H then (oracleGivenOutput G g hne H).toReal else 0)
          = ∑ H : Oracle n m, (oracleGivenOutput G g hne H).toReal := by
            refine Finset.sum_congr rfl fun H _ ↦ ?_
            by_cases hb : bad H <;> simp [hb]
      _ = 1 := Cslib.Probability.PMF.sum_toReal _
  have hmeas_eq :
      ((oracleGivenOutput G g hne).toOuterMeasure
        {H : Oracle n m |
          ((dom ((findTranscriptTree G g δ).eval H)).card : ℝ) ≤ (G.queries : ℝ) / δ ^ 2 ∧
            IsGoodPartial G g δ ((findTranscriptTree G g δ).eval H)}).toReal =
        ∑ H : Oracle n m, if ¬ bad H then (oracleGivenOutput G g hne H).toReal else 0 := by
    have hset :
        ({H : Oracle n m |
          ((dom ((findTranscriptTree G g δ).eval H)).card : ℝ) ≤ (G.queries : ℝ) / δ ^ 2 ∧
            IsGoodPartial G g δ ((findTranscriptTree G g δ).eval H)} : Set (Oracle n m)) =
          ↑(Finset.univ.filter fun H : Oracle n m ↦ ¬ bad H) := by
      ext H
      simp [bad]
    rw [hset, PMF.toOuterMeasure_apply_finset,
      ENNReal.toReal_sum (fun H _ ↦ PMF.apply_ne_top _ H), Finset.sum_filter]
  rw [hmeas_eq]
  linarith

/-- Sum form of `findTranscript_spec` for bounding the probability of `IsGoodPartial`. -/
theorem findTranscript_good_sum_ge (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g : BitString l) (hne : InRange G g) {δ : ℝ} (hδ : 0 < δ)
    [DecidablePred fun H : Oracle n m ↦ IsGoodPartial G g δ ((findTranscriptTree G g δ).eval H)] :
    1 - δ ≤
      ∑ H : Oracle n m,
        if IsGoodPartial G g δ ((findTranscriptTree G g δ).eval H) then
          (oracleGivenOutput G g hne H).toReal
        else 0 := by
  classical
  have hspec := findTranscript_spec G g hne hδ
  have hset₁ :
      ({H : Oracle n m |
        ((dom ((findTranscriptTree G g δ).eval H)).card : ℝ) ≤ (G.queries : ℝ) / δ ^ 2 ∧
          IsGoodPartial G g δ ((findTranscriptTree G g δ).eval H)} : Set (Oracle n m)) =
        ↑(Finset.univ.filter fun H : Oracle n m ↦
          ((dom ((findTranscriptTree G g δ).eval H)).card : ℝ) ≤ (G.queries : ℝ) / δ ^ 2 ∧
            IsGoodPartial G g δ ((findTranscriptTree G g δ).eval H)) := by
    ext H; simp
  rw [hset₁, PMF.toOuterMeasure_apply_finset,
    ENNReal.toReal_sum (fun H _ ↦ PMF.apply_ne_top _ H), Finset.sum_filter] at hspec
  refine hspec.trans (Finset.sum_le_sum fun H _ ↦ ?_)
  by_cases h1 : ((dom ((findTranscriptTree G g δ).eval H)).card : ℝ) ≤ (G.queries : ℝ) / δ ^ 2
  · by_cases h2 : IsGoodPartial G g δ ((findTranscriptTree G g δ).eval H)
    · simp [h1, h2]
    · simp [h1, h2]
  · by_cases h2 : IsGoodPartial G g δ ((findTranscriptTree G g δ).eval H)
    · simp [h1, h2, ENNReal.toReal_nonneg]
    · simp [h1, h2]

/-- **Counterexample to the literal `limit` formula in Algorithm 2 (`main.tex:478`)**:
For `Q_G = 10` and `δ = 999/1000 ∈ (0, 1)`, the literal ceiling
`⌈(-ln δ) · 4 Q_G² / δ²⌉ + 1` is at most `2 < Q_G`, causing literal `findTranscript` on a
10-query fixed-query algorithm to return `⊥` with probability `1 > δ`. -/
theorem findTranscript_literal_limit_counterexample :
    ∃ (Q_G : ℕ) (δ : ℝ), 0 < δ ∧ δ < 1 ∧
      Nat.ceil ((-Real.log δ) * 4 * (Q_G : ℝ) ^ 2 / δ ^ 2) + 1 < Q_G := by
  refine ⟨10, 999 / 1000, by norm_num, by norm_num, ?_⟩
  have hlog : -Real.log (999 / 1000 : ℝ) ≤ 1 / 999 := by
    have h1 : Real.log (1000 / 999 : ℝ) ≤ (1000 / 999 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : -Real.log (999 / 1000 : ℝ) = Real.log (1000 / 999 : ℝ) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  have hval : (-Real.log (999 / 1000 : ℝ)) * 4 * ((10 : ℕ) : ℝ) ^ 2 /
      (999 / 1000 : ℝ) ^ 2 ≤ 1 := by
    have h1 : (-Real.log (999 / 1000 : ℝ)) * 4 * ((10 : ℕ) : ℝ) ^ 2 ≤
        (1 / 999 : ℝ) * 4 * 10 ^ 2 := by
      norm_num
      nlinarith
    have h2 : (1 / 999 : ℝ) * 4 * 10 ^ 2 / (999 / 1000 : ℝ) ^ 2 ≤ 1 := by norm_num
    have h3 : (-Real.log (999 / 1000 : ℝ)) * 4 * ((10 : ℕ) : ℝ) ^ 2 /
        (999 / 1000 : ℝ) ^ 2 ≤ (1 / 999 : ℝ) * 4 * 10 ^ 2 / (999 / 1000 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right h1 (by positivity)
    exact h3.trans h2
  have hceil : Nat.ceil ((-Real.log (999 / 1000 : ℝ)) * 4 * ((10 : ℕ) : ℝ) ^ 2 /
      (999 / 1000 : ℝ) ^ 2) ≤ 1 :=
    Nat.ceil_le.mpr (by simpa using hval)
  omega

end FindTranscript

/-! ### Lemma 6: Transition lemma (`lemma:transition1`, `main.tex:542–593`) -/

section TransitionLemma

variable {n m k l : ℕ}

/-- Reprogrammed conditional oracle distribution `O'_{g₀, h₀}` (`main.tex:545–548`):
sample `τ ← T_{g₀, h₀}`, `H ← Func_{n,m}(h₀)`, and return `H^{(τ \ h₀)}`. -/
noncomputable def reprogrammedCondOracle (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g₀ : BitString l) (h₀ : PartialFunc n m) (hne : CondDefined G g₀ h₀) :
    PMF (Oracle n m) :=
  (condTranscript G g₀ h₀ hne).bind fun τ ↦
    (uniformConsistent h₀).map fun H ↦ reprogram H (sdiffPartial τ h₀)

/-- Explicit bind formula for `reprogrammedCondOracle`. -/
theorem reprogrammedCondOracle_eq (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g₀ : BitString l) (h₀ : PartialFunc n m) (hne : CondDefined G g₀ h₀) :
    reprogrammedCondOracle G g₀ h₀ hne =
      (condTranscript G g₀ h₀ hne).bind fun τ ↦
        (uniformConsistent h₀).map fun H ↦ reprogram H (sdiffPartial τ h₀) := by
  rfl

/-- **Lemma 6** (`lemma:transition1`, `main.tex:542–593`): `O'_{g₀, h₀}` and `O_{g₀, h₀}` are
identically distributed. -/
theorem reprogram_transcript_dist_eq (G : ClassicalDetAlg n m (BitString k) (BitString l))
    (g₀ : BitString l) (h₀ : PartialFunc n m) (hne : CondDefined G g₀ h₀) :
    reprogrammedCondOracle G g₀ h₀ hne = condOracle G g₀ h₀ hne := by
  classical
  have hrewrite :
      reprogrammedCondOracle G g₀ h₀ hne =
        (condTranscript G g₀ h₀ hne).bind fun τ ↦ uniformConsistent (unionPartial h₀ τ) := by
    rw [reprogrammedCondOracle]
    refine PMF.bind_congr_on_support _ _ _ fun τ hτ ↦ ?_
    exact uniformConsistent_map_reprogram_sdiff (compatible_of_mem_support_condTranscript hτ)
  rw [hrewrite]
  ext H₀
  rw [PMF.bind_apply, tsum_fintype, condOracle_apply, div_eq_mul_inv]
  let goodSeeds (τ : PartialFunc n m) (H : Oracle n m) : Finset (BitString k) :=
    Finset.univ.filter fun s ↦ G.eval H s = g₀ ∧ G.transcript H s = τ
  have hgoodSeeds_eq (τ : PartialFunc n m) {H₁ H₂ : Oracle n m}
      (h1 : Consistent H₁ τ) (h2 : Consistent H₂ τ) :
      goodSeeds τ H₁ = goodSeeds τ H₂ := by
    ext s
    simp only [goodSeeds, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨heval, htrans⟩
    · have hcons : Consistent H₂ (G.transcript H₁ s) := htrans ▸ h2
      obtain ⟨he, ht⟩ := G.eval_and_transcript_eq_of_consistent hcons
      exact ⟨he.trans heval, ht.trans htrans⟩
    · have hcons : Consistent H₁ (G.transcript H₂ s) := htrans ▸ h1
      obtain ⟨he, ht⟩ := G.eval_and_transcript_eq_of_consistent hcons
      exact ⟨he.trans heval, ht.trans htrans⟩
  have htrans_apply (τ : PartialFunc n m) :
      condTranscript G g₀ h₀ hne τ =
        (((goodPairs G g₀ h₀).filter fun p ↦ G.transcript p.1 p.2 = τ).card : ℝ≥0∞) *
          ((goodPairs G g₀ h₀).card : ℝ≥0∞)⁻¹ := by
    rw [condTranscript_eq_map, PMF.map_apply, tsum_fintype]
    rw [← show ∑ p ∈ (goodPairs G g₀ h₀).filter (fun p ↦ G.transcript p.1 p.2 = τ),
        ((goodPairs G g₀ h₀).card : ℝ≥0∞)⁻¹ =
        (((goodPairs G g₀ h₀).filter fun p ↦ G.transcript p.1 p.2 = τ).card : ℝ≥0∞) *
          ((goodPairs G g₀ h₀).card : ℝ≥0∞)⁻¹ by simp [nsmul_eq_mul]]
    rw [show (goodPairs G g₀ h₀).filter (fun p ↦ G.transcript p.1 p.2 = τ) =
          Finset.univ.filter (fun p ↦ p ∈ goodPairs G g₀ h₀ ∧ G.transcript p.1 p.2 = τ) by
        ext p; simp,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [condJoint_apply]
    by_cases h1 : p ∈ goodPairs G g₀ h₀ <;> by_cases h2 : G.transcript p.1 p.2 = τ
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hterm (τ : PartialFunc n m) :
      condTranscript G g₀ h₀ hne τ * uniformConsistent (unionPartial h₀ τ) H₀ =
        (((goodPairs G g₀ h₀).filter fun p ↦ p.1 = H₀ ∧ G.transcript p.1 p.2 = τ).card : ℝ≥0∞) *
          ((goodPairs G g₀ h₀).card : ℝ≥0∞)⁻¹ := by
    by_cases hτ_supp : τ ∈ (condTranscript G g₀ h₀ hne).support
    · have hcomp : Compatible h₀ τ := compatible_of_mem_support_condTranscript hτ_supp
      rw [uniformConsistent_apply]
      by_cases hH₀ : Consistent H₀ (unionPartial h₀ τ)
      · simp only [hH₀, ↓reduceIte]
        have hH₀_h₀ : Consistent H₀ h₀ := ((consistent_unionPartial_iff hcomp).mp hH₀).1
        have hH₀_τ : Consistent H₀ τ := ((consistent_unionPartial_iff hcomp).mp hH₀).2
        have hcard_prod :
            ((goodPairs G g₀ h₀).filter fun p ↦ G.transcript p.1 p.2 = τ).card =
              (consistentFinset (unionPartial h₀ τ)).card * (goodSeeds τ H₀).card := by
          have hbij :
              (goodPairs G g₀ h₀).filter (fun p ↦ G.transcript p.1 p.2 = τ) =
                (consistentFinset (unionPartial h₀ τ)) ×ˢ (goodSeeds τ H₀) := by
            ext ⟨H, s⟩
            simp only [Finset.mem_filter, mem_goodPairs, Finset.mem_product,
              mem_consistentFinset, consistent_unionPartial_iff hcomp, goodSeeds, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨⟨hHh₀, hG⟩, htr⟩
              have hHτ : Consistent H τ := htr ▸ G.consistent_transcript H s
              have hs : s ∈ goodSeeds τ H := by simp [goodSeeds, hG, htr]
              rw [hgoodSeeds_eq τ hHτ hH₀_τ] at hs
              simp only [goodSeeds, Finset.mem_filter, Finset.mem_univ, true_and] at hs
              exact ⟨⟨hHh₀, hHτ⟩, hs⟩
            · rintro ⟨⟨hHh₀, hHτ⟩, hG0, htr0⟩
              have hs : s ∈ goodSeeds τ H₀ := by simp [goodSeeds, hG0, htr0]
              rw [← hgoodSeeds_eq τ hHτ hH₀_τ] at hs
              simp only [goodSeeds, Finset.mem_filter, Finset.mem_univ, true_and] at hs
              exact ⟨⟨hHh₀, hs.1⟩, hs.2⟩
          rw [hbij, Finset.card_product]
        have hcard_H₀ :
            ((goodPairs G g₀ h₀).filter fun p ↦ p.1 = H₀ ∧ G.transcript p.1 p.2 = τ).card =
              (goodSeeds τ H₀).card := by
          refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
          · intro ⟨H, s⟩ hp
            simp only [Finset.mem_filter, mem_goodPairs] at hp
            obtain ⟨⟨_, hG⟩, rfl, htr⟩ := hp
            simp [goodSeeds, hG, htr]
          · intro ⟨H₁, s₁⟩ h1 ⟨H₂, s₂⟩ h2 heq
            have hH1 : H₁ = H₀ := (Finset.mem_filter.mp h1).2.1
            have hH2 : H₂ = H₀ := (Finset.mem_filter.mp h2).2.1
            exact Prod.ext (hH1.trans hH2.symm) heq
          · intro s hs
            simp only [goodSeeds, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            exact ⟨(H₀, s), by simp [mem_goodPairs, hH₀_h₀, hs.1, hs.2], rfl⟩
        have hcf_ne : ((consistentFinset (unionPartial h₀ τ)).card : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (consistentFinset_nonempty _).card_pos.ne'
        have hcf_top : ((consistentFinset (unionPartial h₀ τ)).card : ℝ≥0∞) ≠ ⊤ :=
          ENNReal.natCast_ne_top _
        rw [htrans_apply, hcard_prod, hcard_H₀, Nat.cast_mul, mul_assoc,
          mul_comm ((goodPairs G g₀ h₀).card : ℝ≥0∞)⁻¹, ← mul_assoc,
          mul_comm ((consistentFinset (unionPartial h₀ τ)).card : ℝ≥0∞),
          mul_assoc ((goodSeeds τ H₀).card : ℝ≥0∞),
          ENNReal.mul_inv_cancel hcf_ne hcf_top, mul_one]
      · simp only [hH₀, ↓reduceIte, mul_zero]
        symm
        have hempty :
            (goodPairs G g₀ h₀).filter (fun p ↦ p.1 = H₀ ∧ G.transcript p.1 p.2 = τ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro ⟨H, s⟩ hp ⟨hEq, htr⟩
          have hH₀_h₀ : Consistent H₀ h₀ := hEq ▸ (mem_goodPairs.mp hp).1
          have hH₀_τ : Consistent H₀ τ := htr ▸ hEq ▸ G.consistent_transcript H s
          exact hH₀ ((consistent_unionPartial_iff hcomp).mpr ⟨hH₀_h₀, hH₀_τ⟩)
        simp [hempty]
    · have hzero : condTranscript G g₀ h₀ hne τ = 0 := by
        by_contra hne0
        exact hτ_supp ((PMF.mem_support_iff _ _).mpr hne0)
      rw [hzero, zero_mul]
      symm
      have hempty :
          (goodPairs G g₀ h₀).filter (fun p ↦ p.1 = H₀ ∧ G.transcript p.1 p.2 = τ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨H, s⟩ hp ⟨_, htr⟩
        apply hτ_supp
        rw [condTranscript_eq_map, PMF.mem_support_map_iff]
        exact ⟨(H, s), mem_support_condJoint_iff.mpr hp, htr⟩
      simp [hempty]
  simp_rw [hterm, ← Finset.sum_mul]
  congr 1
  norm_cast
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp
  · intro τ₁ _ τ₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)

end TransitionLemma

end Papers.arxiv_2401_14319
