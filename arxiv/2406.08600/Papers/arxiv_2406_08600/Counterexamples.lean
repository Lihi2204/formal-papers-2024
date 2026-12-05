module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "A
   Refinement of the McCreight-Meyer Union Theorem", arXiv:2406.08600,
   https://arxiv.org/abs/2406.08600, DOI: https://doi.org/10.1007/s00153-026-01036-0. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08600.Operators

import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.PartrecCode
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.Computability.Primrec.List

/-!
# Formalization-Note Counterexamples for Section 3 and Section 5

Self-contained compiling counterexamples (strictly under standard Lean axioms, instantiated on
genuine `WordBlumMeasure`s over any finite non-unary alphabet `α` with the canonical pairing
`stdWordPairing α`) documenting each of the four hypothesis/definition clarifications recorded in
`Papers/arxiv_2406_08600/README.md` (`## Formalization Notes`):

1. **Unrestricted witness lengths vs. bounded witnesses `w_r ∈ Σ^{f_r(|x|)}`**
   (`not_subsetlem_unrestricted_witness`): in Definitions 3.4(i) and 3.9(i), quantifying
   `Φ(e, ⟨x, w₁, …, w_k⟩) ≤ t(|⟨x⟩|)` over arbitrary-length words `w_r ∈ Σ*` (rather than
   `w_r ∈ Σ^{f_r(|x|)}` as substituted on line 552 of Lemma 5.1) forces `Σ_k L_Φ^f(t) = ∅`
   (`k ≥ 1`) and `W_ω L_Φ^f(t) = ∅` for the genuine Blum measure `Φ(e, z) = Φ₀(e, z) + |z|`,
   falsifying the first containments of Lemma 5.1(i)--(ii).
2. **Everywhere vs. almost-everywhere on-locus cost bounds**
   (`not_subsetlem_everywhere_bound`, `not_mainlemtwo_everywhere_bound`): requiring
   `Φ(e, ⟨x, y⟩) ≤ t(|⟨x⟩|)` for *every* `x ∈ Σ*` (rather than for cofinite `x ∈ Σ*`, matching
   `C_Φ(t)` and the `a.e.` ordering in Definition 2.1(e) and Proposition 5.3(ii)) falsifies both
   Lemma 5.1 (for `F = polylogCollection` and `Φ(e, z) = Φ₀(e, z) + 2`, since `|⟨ε⟩| = 2` and
   `polylogCollection g 2 = 1 < 2` for all `g`) and Lemma 5.5 (for `F = polyCollection` and any
   Proposition 5.3 union bound `t` vanishing at `n = 2`).
3. **Off-locus verifier cost and totality**
   (`not_subsetlem_and_mainlems_without_offLocus`): omitting the off-locus cost bound
   `Φ(e, z) ≤ t(|z|)` outside valid tuples `⟨x, y⟩` falsifies the second containments of
   Lemma 5.1(i)--(ii) and the equalities of Lemmas 5.4(ii)--(iii) and 5.5(ii)--(iii) for
   `F = polyCollection`, even when `φ_e` is total `{0, 1}`-valued and `Φ(e, ⟨x, w⟩) = 0 ≤ t(|⟨x⟩|)`
   holds everywhere for all unrestricted `w ∈ Σ*`.
4. **Dependence of `g, h ∈ f` on the witness-length profile in Lemma 5.1**
   (`not_subsetlem_uniform_bound`): in Lemma 5.1, no single fixed `g, h ∈ polyCollection` can
   contain all of `Σ_1^poly · L_Φ(f)` or `W_{ID}^poly · L_Φ(f)` simultaneously across all witness
   degrees `f₁ ∈ polyCollection`, because long dummy witnesses pad arbitrary polynomial-cost
   computations into a fixed base slice `L_Φ(f)`.
-/

public section

namespace Papers.arxiv_2406_08600

open Filter PaperLib.Computability

section StandingNonVacuity

variable (α : Type*) [Fintype α] [Primcodable α] [Nontrivial α]

/-- Standing-hypothesis non-vacuity witness: over every finite non-unary alphabet `α`, the standard
word pairing `stdWordPairing α`, acceptable Gödel numbering `stdWordNumbering α`, Blum measure
`stdWordFuelMeasure α`, acceptable collections `polyCollection` and `polylogCollection`, and
witness criteria `existsCriterion` and `idCriterion α` are jointly inhabited, and the base Blum
language class `L_Φ(f)` is nonempty (`∅ ∈ blumLangClass (stdWordFuelMeasure α) t` for a polynomial
slice when shifted, and nonempty in every counterexample below). -/
theorem standing_hypotheses_nonvacuous :
    IsAcceptableCollection polyCollection ∧
    IsAcceptableCollection polylogCollection ∧
    stdSym0 α ≠ stdSym1 α ∧
    Nonempty (WordPairing α) ∧
    Nonempty (WordBlumMeasure (stdWordNumbering α)) :=
  ⟨isAcceptableCollection_polyCollection, isAcceptableCollection_polylogCollection,
    stdSym0_ne_stdSym1 α, ⟨stdWordPairing α⟩, ⟨stdWordFuelMeasure α⟩⟩

end StandingNonVacuity

/-! ### Helper: shifting a Blum measure by a computable penalty preserves the Blum axioms -/

private def addCostMeasure {α : Type*} [Primcodable α] {φ : AcceptableNumbering α}
    (Φ₀ : WordBlumMeasure φ) (pen : List α → ℕ) (hpen : Computable pen) :
    WordBlumMeasure φ :=
  WordBlumMeasure.ofComputablePred
    (fun e z ↦ (Φ₀.cost e z).map (· + pen z))
    (fun e z ↦ by simp [Φ₀.dom_cost_iff])
    (by
      have hge : ComputablePred fun p : ℕ × List α × ℕ ↦ pen p.2.1 ≤ p.2.2 :=
        ComputablePred.nat_le
          (hpen.comp (Computable.fst.comp Computable.snd))
          (Computable.snd.comp Computable.snd)
      have hmem : ComputablePred fun p : ℕ × List α × ℕ ↦
          p.2.2 - pen p.2.1 ∈ Φ₀.cost p.1 p.2.1 :=
        Φ₀.computablePred_mem_cost_comp
          Computable.fst
          (Computable.fst.comp Computable.snd)
          (Primrec.nat_sub.to_comp.comp
            (Computable.snd.comp Computable.snd)
            (hpen.comp (Computable.fst.comp Computable.snd)))
      refine (hge.and hmem).of_eq fun ⟨e, z, m⟩ ↦ ?_
      dsimp only
      rw [Part.mem_map_iff]
      constructor
      · rintro ⟨hle, hc⟩
        exact ⟨m - pen z, hc, Nat.sub_add_cancel hle⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨Nat.le_add_left _ _, by simpa using hc⟩)

@[simp]
private lemma cost_addCostMeasure {α : Type*} [Primcodable α] {φ : AcceptableNumbering α}
    (Φ₀ : WordBlumMeasure φ) (pen : List α → ℕ) (hpen : Computable pen) (e : ℕ) (z : List α) :
    (addCostMeasure Φ₀ pen hpen).cost e z = (Φ₀.cost e z).map (· + pen z) :=
  congrFun (congrFun (WordBlumMeasure.cost_ofComputablePred ..) e) z

/-- Build a genuine Blum measure agreeing with `stdWordFuelMeasure α` except on a single total
program `e₀`, where on inputs satisfying a computable predicate `fast` it assigns cost `val z`. -/
private noncomputable def overrideOnTotalMeasure {α : Type*} [Primcodable α] {g₀ : List α → List α}
    {e₀ : ℕ} (he₀ : ∀ z, g₀ z ∈ (stdWordNumbering α).eval e₀ z)
    (fast : List α → Bool) (hfast : Computable fast)
    (val : List α → ℕ) (hval : Computable val) :
    WordBlumMeasure (stdWordNumbering α) :=
  WordBlumMeasure.ofComputablePred
    (fun e z ↦ if e = e₀ ∧
      fast z = true then Part.some (val z) else (stdWordFuelMeasure α).cost e z)
    (fun e z ↦ by
      split_ifs with h
      · rw [h.1]
        exact ⟨fun _ ↦ Part.dom_iff_mem.mpr ⟨g₀ z, he₀ z⟩, fun _ ↦ trivial⟩
      · exact (stdWordFuelMeasure α).dom_cost_iff e z)
    (by
      have hcond : Computable fun p : ℕ × List α × ℕ ↦
          (p.1 == e₀) && fast p.2.1 :=
        Primrec.and.to_comp.comp
          (Primrec.beq.to_comp.comp Computable.fst (Computable.const e₀))
          (hfast.comp (Computable.fst.comp Computable.snd))
      obtain ⟨b₀, hb₀, hb₀eq⟩ :=
        ComputablePred.computable_iff.mp (stdWordFuelMeasure α).computablePred_mem_cost
      have hbranch : Computable fun p : ℕ × List α × ℕ ↦
          cond ((p.1 == e₀) && fast p.2.1) (p.2.2 == val p.2.1) (b₀ p) :=
        Computable.cond hcond
          (Primrec.beq.to_comp.comp
            (Computable.snd.comp Computable.snd)
            (hval.comp (Computable.fst.comp Computable.snd)))
          hb₀
      refine ComputablePred.computable_iff.mpr ⟨_, hbranch, funext fun ⟨e, z, m⟩ ↦ propext ?_⟩
      by_cases h : e = e₀ ∧ fast z = true
      · rcases h with ⟨rfl, hfz⟩
        simp only [and_self, hfz, ↓reduceIte, Part.mem_some_iff, beq_self_eq_true, Bool.true_and,
          Bool.cond_true, beq_iff_eq]
      · have hcf : ((e == e₀) && fast z) = false := by
          rw [Bool.eq_false_iff]
          simpa using h
        simp only [h, ↓reduceIte, hcf, Bool.cond_false]
        exact Iff.of_eq (congrFun hb₀eq (e, z, m)))

@[simp]
private lemma cost_overrideOnTotalMeasure {α : Type*} [Primcodable α] {g₀ : List α → List α}
    {e₀ : ℕ} (he₀ : ∀ z, g₀ z ∈ (stdWordNumbering α).eval e₀ z)
    (fast : List α → Bool) (hfast : Computable fast)
    (val : List α → ℕ) (hval : Computable val) (e : ℕ) (z : List α) :
    (overrideOnTotalMeasure he₀ fast hfast val hval).cost e z =
      if e = e₀ ∧ fast z = true then Part.some (val z) else (stdWordFuelMeasure α).cost e z :=
  congrFun (congrFun (WordBlumMeasure.cost_ofComputablePred ..) e) z

private lemma empty_mem_blumLangClass_zero_override {α : Type*} [Fintype α] [Primcodable α]
    [Nontrivial α] {e₀ : ℕ}
    (he₀ : ∀ z : List α, [stdSym0 α] ∈ (stdWordNumbering α).eval e₀ z)
    (pen : List α → ℕ) (hpen : Computable pen) {t : ℕ → ℕ}
    (ht : ∀ᶠ z : List α in cofinite, pen z ≤ t z.length) :
    (∅ : Set (List α)) ∈
      blumLangClass (overrideOnTotalMeasure he₀ (fun _ ↦ true) (Computable.const true) pen hpen)
        t := by
  let Φ := overrideOnTotalMeasure he₀ (fun _ ↦ true) (Computable.const true) pen hpen
  refine (mem_blumLangClass_iff Φ).mpr ⟨e₀, fun x ↦ (charFun_empty x).symm ▸ he₀ x, ?_⟩
  exact ht.mono fun z hz ↦ ⟨pen z, by simp [Φ], hz⟩

/-! ### Note 1: Counterexample to unrestricted witness words `∀ w_r ∈ Σ*` in Lemma 5.1 -/

/-- Literal unrestricted-witness variant of Definition 3.4(i) (`Φ(e, ⟨x, w⟩) ≤ t(|⟨x⟩|)` for all
`w : Fin k → List α` of arbitrary lengths, even softened to cofinite `x`). -/
def sigmaBlumClassUnrestrictedWitness {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) (t : ℕ → ℕ) : Set (Set (List α)) :=
  {L | ∃ (j : Fin k → ℕ) (e : ℕ),
    IsPartialBoolProgram φ e ∧
    (∀ᶠ x : List α in cofinite, ∀ w : Fin k → List α,
      ∃ m ∈ Φ.cost e (P.encodeTuple x w), m ≤ t (P.encodeSingle x).length) ∧
    ∀ x : List α,
      x ∈ L ↔ altQuant true (fun r ↦ F (j r) x.length)
        fun y ↦ [stdSym1 α] ∈ φ.eval e (P.encodeTuple x y)}

/-- Literal unrestricted-witness variant of Definition 3.9(i) (`Φ(e, ⟨x, w⟩) ≤ t(|⟨x⟩|)` for all
`w ∈ Σ*` of arbitrary length, even softened to cofinite `x`). -/
def witnessBlumClassUnrestrictedWitness {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (ω : WitnessCriterion) (t : ℕ → ℕ) : Set (Set (List α)) :=
  {L | ∃ (j e : ℕ),
    IsPartialBoolProgram φ e ∧
    (∀ᶠ x : List α in cofinite, ∀ w : List α,
      ∃ m ∈ Φ.cost e (P.pair x w), m ≤ t (P.encodeSingle x).length) ∧
    ∀ x : List α,
      (x ∈ L → (progWitnessCount P φ e (F j x.length) x, ω.boundYes (F j x.length)) ∈ ω.relYes) ∧
      (x ∉ L → (progWitnessCount P φ e (F j x.length) x, ω.boundNo (F j x.length)) ∈ ω.relNo)}

/-- **Formalization Note 1 counterexample**: over any finite non-unary alphabet `α`, there exists a
genuine Blum measure `Φ` (satisfying `Φ(e, z) ≥ |z|` whenever convergent) such that for the
acceptable collection `polyCollection`, `∅ ∈ Σ_1^poly · L_Φ(n)` and
`∅ ∈ W_{existsCriterion}^poly · L_Φ(n)`, yet for *every* bound `t : ℕ → ℕ`, both
`sigmaBlumClassUnrestrictedWitness` (for any `k ≥ 1`) and `witnessBlumClassUnrestrictedWitness`
(for any `ω`) are completely empty, refuting the unrestricted-witness reading of Lemma 5.1. -/
theorem not_subsetlem_unrestricted_witness (α : Type*) [Fintype α] [Primcodable α] [Nontrivial α] :
    ∃ Φ : WordBlumMeasure (stdWordNumbering α),
      (∅ : Set (List α)) ∈
        sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ (polyCollection 1)) ∧
      (∅ : Set (List α)) ∈
        witnessOp (stdWordPairing α) polyCollection existsCriterion
          (blumLangClass Φ (polyCollection 1)) ∧
      (∀ (k : ℕ) (t : ℕ → ℕ),
        sigmaBlumClassUnrestrictedWitness (stdWordPairing α) Φ polyCollection (k + 1) t = ∅) ∧
      (∀ (ω : WitnessCriterion) (t : ℕ → ℕ),
        witnessBlumClassUnrestrictedWitness (stdWordPairing α) Φ polyCollection ω t = ∅) := by
  obtain ⟨e₀, he₀⟩ := (stdWordNumbering α).exists_index (Computable.const [stdSym0 α]).partrec
  have he₀_mem : ∀ z : List α, [stdSym0 α] ∈ (stdWordNumbering α).eval e₀ z := fun z ↦ by
    rw [he₀]; exact Part.mem_some _
  let Φ₀ := overrideOnTotalMeasure he₀_mem (fun _ ↦ true) (Computable.const true)
    (fun _ ↦ 0) (Computable.const 0)
  let Φ := addCostMeasure Φ₀ List.length Primrec.list_length.to_comp
  have hge_len : ∀ {e m : ℕ} {z : List α}, m ∈ Φ.cost e z → z.length ≤ m := by
    intro e m z hm
    simp only [Φ, cost_addCostMeasure, Part.mem_map_iff] at hm
    obtain ⟨c, -, rfl⟩ := hm
    exact Nat.le_add_left _ _
  have hempty_base : (∅ : Set (List α)) ∈ blumLangClass Φ (polyCollection 1) :=
    (mem_blumLangClass_iff Φ).mpr ⟨e₀, fun x ↦ (charFun_empty x).symm ▸ he₀_mem x,
      Eventually.of_forall fun z ↦ ⟨z.length, by simp [Φ, Φ₀], by simp⟩⟩
  have hempty_sig : (∅ : Set (List α)) ∈
      sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ (polyCollection 1)) := by
    refine mem_sigmaOp_iff.mpr ⟨fun _ ↦ 0, ∅, hempty_base, fun x ↦ ?_⟩
    simp [altQuant_true_succ, stdSym0_ne_stdSym1 α]
  have hempty_wit : (∅ : Set (List α)) ∈
      witnessOp (stdWordPairing α) polyCollection existsCriterion
        (blumLangClass Φ (polyCollection 1)) := by
    rwa [witnessOp_existsCriterion_eq_sigmaOp_one]
  have hinf : (Set.univ : Set (List α)).Infinite :=
    Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ List.replicate n (stdSym0 α))
      (fun a b h ↦ by simpa using congrArg List.length h) fun _ ↦ trivial
  refine ⟨Φ, hempty_sig, hempty_wit, fun k t ↦ ?_, fun ω t ↦ ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro L ⟨_, e, -, hon, -⟩
    have hbad : {x : List α | ¬ ∀ w : Fin (k + 1) → List α,
        ∃ m ∈ Φ.cost e ((stdWordPairing α).encodeTuple x w),
          m ≤ t ((stdWordPairing α).encodeSingle x).length}.Finite := hon
    obtain ⟨x, -, hxnot⟩ := (hinf.sdiff hbad).nonempty
    let B := t ((stdWordPairing α).encodeSingle x).length + 1
    let w : Fin (k + 1) → List α := fun _ ↦ List.replicate B (stdSym0 α)
    obtain ⟨m, hm, hle⟩ := (not_not.mp hxnot) w
    have hlen : B ≤ ((stdWordPairing α).encodeTuple x w).length := by
      have h1 := (stdWordPairing α).length_add_sum_le_encodeTuple x w
      have hsum : ∑ r : Fin (k + 1), (w r).length = (k + 1) * B := by simp [w]
      have hB : B ≤ (k + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos k)
      omega
    have := hlen.trans (hge_len hm)
    omega
  · refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro L ⟨_, e, -, hon, -⟩
    have hbad : {x : List α | ¬ ∀ w : List α,
        ∃ m ∈ Φ.cost e ((stdWordPairing α).pair x w),
          m ≤ t ((stdWordPairing α).encodeSingle x).length}.Finite := hon
    obtain ⟨x, -, hxnot⟩ := (hinf.sdiff hbad).nonempty
    let B := t ((stdWordPairing α).encodeSingle x).length + 1
    let w : List α := List.replicate B (stdSym0 α)
    obtain ⟨m, hm, hle⟩ := (not_not.mp hxnot) w
    have hlen : B ≤ ((stdWordPairing α).pair x w).length := by
      have h1 := (stdWordPairing α).length_add_le x w
      have hw : w.length = B := List.length_replicate
      omega
    have := hlen.trans (hge_len hm)
    omega

/-! ### Note 2: Counterexamples to everywhere (non-a.e.) cost bounds in Lemmas 5.1 and 5.5 -/

/-- Bounded-witness everywhere (non-a.e.) variant of Definition 3.4(i). -/
def sigmaBlumClassEverywhere {α : Type*} [Fintype α] [Primcodable α] [Nontrivial α]
    (P : WordPairing α) {φ : AcceptableNumbering α} (Φ : WordBlumMeasure φ)
    (F : ℕ → ℕ → ℕ) (k : ℕ) (t : ℕ → ℕ) : Set (Set (List α)) :=
  {L | ∃ (j : Fin k → ℕ) (e : ℕ),
    IsPartialBoolProgram φ e ∧
    (∀ (x : List α) (y : Fin k → List α),
      (∀ r : Fin k, (y r).length = F (j r) x.length) →
        ∃ m ∈ Φ.cost e (P.encodeTuple x y), m ≤ t (P.encodeSingle x).length) ∧
    ∀ x : List α,
      x ∈ L ↔ altQuant true (fun r ↦ F (j r) x.length)
        fun y ↦ [stdSym1 α] ∈ φ.eval e (P.encodeTuple x y)}

/-- **Formalization Note 2 counterexample (Lemma 5.1)**: for the acceptable collection
`polylogCollection` and a genuine Blum measure `Φ` with minimum halting cost `2`, we have
`∅ ∈ Σ_k^{polylog} · L_Φ(⌊log₂ n⌋)` for every `k : ℕ`, yet `sigmaBlumClassEverywhere` is empty for
*every* `g : ℕ` because `|⟨ε⟩| = 2` and `polylogCollection g 2 = 1 < 2`. -/
theorem not_subsetlem_everywhere_bound (α : Type*) [Fintype α] [Primcodable α] [Nontrivial α]
    (k : ℕ) :
    ∃ Φ : WordBlumMeasure (stdWordNumbering α),
      IsAcceptableCollection polylogCollection ∧
      (∅ : Set (List α)) ∈
        sigmaOp (stdWordPairing α) polylogCollection k
          (blumLangClass Φ (polylogCollection 1)) ∧
      ∀ g : ℕ,
        sigmaBlumClassEverywhere (stdWordPairing α) Φ polylogCollection k
          (polylogCollection g) = ∅ := by
  obtain ⟨e₀, he₀⟩ := (stdWordNumbering α).exists_index (Computable.const [stdSym0 α]).partrec
  have he₀_mem : ∀ z : List α, [stdSym0 α] ∈ (stdWordNumbering α).eval e₀ z := fun z ↦ by
    rw [he₀]; exact Part.mem_some _
  let Φ₀ := overrideOnTotalMeasure he₀_mem (fun _ ↦ true) (Computable.const true)
    (fun _ ↦ 0) (Computable.const 0)
  let Φ := addCostMeasure Φ₀ (fun _ ↦ 2) (Computable.const 2)
  have hge2 : ∀ {e m : ℕ} {z : List α}, m ∈ Φ.cost e z → 2 ≤ m := by
    intro e m z hm
    simp only [Φ, cost_addCostMeasure, Part.mem_map_iff] at hm
    obtain ⟨c, -, rfl⟩ := hm
    omega
  have hempty_base : (∅ : Set (List α)) ∈ blumLangClass Φ (polylogCollection 1) := by
    have hev : ∀ᶠ n in atTop, 2 ≤ polylogCollection 1 n := by
      refine eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩
      rw [polylogCollection_apply, pow_one]
      have hlog4 : Nat.log 2 4 = 2 := by
        simpa using Nat.log_pow (b := 2) Nat.one_lt_two 2
      exact hlog4 ▸ Nat.log_mono_right hn
    exact (mem_blumLangClass_iff Φ).mpr ⟨e₀, fun x ↦ (charFun_empty x).symm ▸ he₀_mem x,
      (eventually_cofinite_of_eventually_atTop_length (α := α) hev).mono fun z hz ↦
        ⟨2, by simp [Φ, Φ₀], hz⟩⟩
  have hfalse_alt : ∀ {m : ℕ} (len : Fin m → ℕ),
      ¬ altQuant (α := α) true len (fun _ ↦ False) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ m =>
        intro len hq
        rw [altQuant_true_succ] at hq
        obtain ⟨_, -, hrest⟩ := hq
        cases m with
        | zero => exact (altQuant_zero _ _ _).mp hrest
        | succ m' =>
          rw [altQuant_false_succ] at hrest
          exact ih m' (by omega) (fun i ↦ len i.succ.succ)
            (hrest (List.replicate (len 1) (stdSym0 α)) List.length_replicate)
  have hempty_sig : (∅ : Set (List α)) ∈
      sigmaOp (stdWordPairing α) polylogCollection k (blumLangClass Φ (polylogCollection 1)) := by
    refine mem_sigmaOp_iff.mpr ⟨fun _ ↦ 0, ∅, hempty_base, fun x ↦ ?_⟩
    simp only [Set.mem_empty_iff_false, charFun_eq_true_iff, false_iff]
    exact hfalse_alt _
  refine ⟨Φ, isAcceptableCollection_polylogCollection, hempty_sig, fun g ↦ ?_⟩
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro L ⟨j, e, -, hall, -⟩
  let y : Fin k → List α := fun r ↦ List.replicate (polylogCollection (j r) 0) (stdSym0 α)
  obtain ⟨m, hm, hle⟩ := hall [] y (fun _ ↦ List.length_replicate)
  simp only [length_stdWordPairing_encodeSingle_nil, polylogCollection_two] at hle
  have := hge2 hm
  omega

/-- **Formalization Note 2 counterexample (Lemma 5.5)**: for `polyCollection` and the standard Blum
measure `stdWordFuelMeasure α` (augmented with minimum cost `1`), there exists a total computable
non-decreasing union bound `t` satisfying all conclusions (i)--(iii) of Proposition 5.3 such that
`Σ_1^poly · L_Φ(t) ≠ sigmaBlumClassEverywhere Φ polyCollection 1 t`. -/
theorem not_mainlemtwo_everywhere_bound (α : Type*) [Fintype α] [Primcodable α] [Nontrivial α] :
    ∃ (Φ : WordBlumMeasure (stdWordNumbering α)) (t : ℕ → ℕ),
      Computable t ∧
      Monotone t ∧
      (∀ j : ℕ, polyCollection j ≤ᶠ[atTop] t) ∧
      (blumLangClass Φ t = ⋃ j : ℕ, blumLangClass Φ (polyCollection j)) ∧
      sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ t) ≠
        sigmaBlumClassEverywhere (stdWordPairing α) Φ polyCollection 1 t := by
  obtain ⟨e₀, he₀⟩ := (stdWordNumbering α).exists_index (Computable.const [stdSym0 α]).partrec
  have he₀_mem : ∀ z : List α, [stdSym0 α] ∈ (stdWordNumbering α).eval e₀ z := fun z ↦ by
    rw [he₀]; exact Part.mem_some _
  let Φ := overrideOnTotalMeasure he₀_mem (fun _ ↦ true) (Computable.const true)
    (fun _ ↦ 1) (Computable.const 1)
  obtain ⟨t₀, ht₀_comp, ht₀_mono, ht₀_dom, ht₀_eq⟩ :=
    finite_blum_lang_union_theorem (fun _ : Fin 1 ↦ Φ) isAcceptableCollection_polyCollection
  let t : ℕ → ℕ := fun n ↦ if n ≤ 2 then 0 else t₀ n
  have ht_comp : Computable t :=
    (Computable.cond (Primrec.nat_le.decide.to_comp.comp Computable.id (Computable.const 2))
      (Computable.const 0) ht₀_comp).of_eq fun n ↦ by
      dsimp only [t]; split_ifs with h <;> simp [h]
  have ht_mono : Monotone t := fun a b hab ↦ by
    dsimp only [t]
    split_ifs with ha hb
    · exact le_rfl
    · exact Nat.zero_le _
    · omega
    · exact ht₀_mono hab
  have ht_ev : t =ᶠ[atTop] t₀ :=
    eventually_atTop.mpr ⟨3, fun n hn ↦ by
      dsimp only [t]
      split_ifs
      · omega
      · rfl⟩
  have ht_dom : ∀ j : ℕ, polyCollection j ≤ᶠ[atTop] t := fun j ↦
    (ht₀_dom j).trans ht_ev.symm.le
  have ht_eq : blumLangClass Φ t = ⋃ j : ℕ, blumLangClass Φ (polyCollection j) :=
    (Φ.langClass_congr ht_ev).trans (ht₀_eq 0)
  have hge1 : ∀ {e m : ℕ} {z : List α}, m ∈ Φ.cost e z → 1 ≤ m := by
    intro e m z hm
    simp only [Φ, cost_overrideOnTotalMeasure] at hm
    split_ifs at hm
    · rw [Part.mem_some_iff.mp hm]
    · have hlt := encode_lt_of_mem_stdWordFuelMeasure hm
      omega
  refine ⟨Φ, t, ht_comp, ht_mono, ht_dom, ht_eq, fun hEq ↦ ?_⟩
  have hempty_base : (∅ : Set (List α)) ∈ blumLangClass Φ (polyCollection 0) :=
    empty_mem_blumLangClass_zero_override he₀_mem (fun _ ↦ 1) (Computable.const 1)
      (Eventually.of_forall fun _ ↦ by simp)
  have hempty_t : (∅ : Set (List α)) ∈ blumLangClass Φ t := by
    rw [ht_eq]; exact Set.mem_iUnion.mpr ⟨0, hempty_base⟩
  have hempty_lhs : (∅ : Set (List α)) ∈
      sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ t) := by
    refine mem_sigmaOp_iff.mpr ⟨fun _ ↦ 0, ∅, hempty_t, fun x ↦ ?_⟩
    simp [altQuant_true_succ, stdSym0_ne_stdSym1 α]
  rw [hEq] at hempty_lhs
  obtain ⟨j, e, -, hall, -⟩ := hempty_lhs
  let y : Fin 1 → List α := fun r ↦ List.replicate (polyCollection (j r) 0) (stdSym0 α)
  obtain ⟨m, hm, hle⟩ := hall [] y (fun _ ↦ List.length_replicate)
  have ht2 : t ((stdWordPairing α).encodeSingle []).length = 0 := by
    simp [t]
  rw [ht2] at hle
  have := hge1 hm
  omega

/-! ### Note 3: Counterexample to omitting off-locus bounds in Lemmas 5.1, 5.4, and 5.5 -/

section OffLocusCounterexample

variable (α : Type*) [Fintype α] [Primcodable α] [Nontrivial α]

private lemma primrec₂_natPow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂).to₂.of_eq fun a b ↦ ?_
  induction b with
  | zero => rfl
  | succ b ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', ih, pow_succ]

private noncomputable def enumWordsLen : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => (Finset.univ : Finset α).toList.flatMap fun a ↦ (enumWordsLen n).map (a :: ·)

omit [Primcodable α] [Nontrivial α] in
private lemma mem_enumWordsLen_iff {n : ℕ} {w : List α} :
    w ∈ enumWordsLen α n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [enumWordsLen, List.length_eq_zero_iff]
  | succ n ih =>
    rcases w with _ | ⟨a, ws⟩
    · simp [enumWordsLen]
    · simp [enumWordsLen, Finset.mem_univ, ih]

omit [Nontrivial α] in
private lemma primrec_enumWordsLen : Primrec (enumWordsLen α) := by
  let step : List (List α) → List (List α) := fun ws ↦
    (Finset.univ : Finset α).toList.foldr (fun a acc ↦ ws.map (a :: ·) ++ acc) []
  have hmap : Primrec₂ fun (ws : List (List α)) (a : α) ↦ ws.map (a :: ·) :=
    Primrec.list_map Primrec.fst
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hstep : Primrec step :=
    Primrec.list_foldr (Primrec.const (Finset.univ : Finset α).toList) (Primrec.const [])
      (Primrec.list_append.comp
        (hmap.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.nat_iterate Primrec.id (Primrec.const [[]])
    (hstep.comp Primrec.snd).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    have hflat : ∀ (l : List α) (ws : List (List α)),
        l.foldr (fun a acc ↦ ws.map (a :: ·) ++ acc) [] = l.flatMap fun a ↦ ws.map (a :: ·) := by
      intro l ws
      induction l with
      | nil => rfl
      | cons a as iha => simp [List.flatMap_cons, iha]
    exact hflat (Finset.univ : Finset α).toList (enumWordsLen α n)

/-- Bounded `evaln` acceptance check: returns `true` iff `Code.evaln B (ofNat Code e) (encode z)`
halts and decodes to `[stdSym1 α]`. -/
private noncomputable def fuelAcceptsWithin (e : ℕ) (z : List α) (B : ℕ) : Bool :=
  match (Nat.Partrec.Code.evaln B (Denumerable.ofNat Nat.Partrec.Code e)
      (Encodable.encode z)).bind (Encodable.decode (α := List α)) with
  | some w => Encodable.encode w == Encodable.encode [stdSym1 α]
  | none => false

private lemma primrec_fuelAcceptsWithin :
    Primrec fun p : ℕ × List α × ℕ ↦ fuelAcceptsWithin α p.1 p.2.1 p.2.2 := by
  have hev : Primrec fun p : ℕ × List α × ℕ ↦
      (Nat.Partrec.Code.evaln p.2.2 (Denumerable.ofNat Nat.Partrec.Code p.1)
        (Encodable.encode p.2.1)).bind (Encodable.decode (α := List α)) :=
    Primrec.option_bind
      (Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp Primrec.snd)
          ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst))
        (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.decode.comp Primrec.snd).to₂
  refine (Primrec.option_casesOn hev (Primrec.const false)
    (Primrec.beq.comp (Primrec.encode.comp Primrec.snd)
      (Primrec.const (Encodable.encode [stdSym1 α]))).to₂).of_eq fun ⟨e, z, B⟩ ↦ ?_
  dsimp only [fuelAcceptsWithin]
  cases (Nat.Partrec.Code.evaln B (Denumerable.ofNat Nat.Partrec.Code e)
      (Encodable.encode z)).bind (Encodable.decode (α := List α)) <;> rfl

private lemma fuelAcceptsWithin_eq_true_iff_of_cost_le {e B : ℕ} {z : List α}
    (hcost : ∃ m ∈ (stdWordFuelMeasure α).cost e z, m ≤ B) :
    fuelAcceptsWithin α e z B = true ↔ [stdSym1 α] ∈ (stdWordNumbering α).eval e z := by
  obtain ⟨w, hbind, hw_mem⟩ := exists_evaln_bind_of_cost_le_stdWordFuelMeasure hcost
  dsimp only [fuelAcceptsWithin]
  rw [hbind, beq_iff_eq, Encodable.encode_inj]
  exact ⟨fun h ↦ h ▸ hw_mem, fun h ↦ Part.mem_unique hw_mem h⟩

/-- Primitive recursive diagonal decider: even lengths diagonalize against every `Σ_1^poly`
expression over `stdWordFuelMeasure α`, and odd lengths diagonalize against every polynomial-fuel
program agreeing on the off-locus prefix `[stdSym1 α, stdSym0 α]`. -/
private noncomputable def diagOffLocusBool (x : List α) : Bool :=
  let n := x.length
  let tag := (n.div2).unpair.1
  if n.bodd then
    let d := tag.unpair.1
    let e := tag.unpair.2
    let z := stdSym1 α :: stdSym0 α :: x
    !fuelAcceptsWithin α e z (z.length ^ d)
  else
    let c := tag.unpair.1.unpair.1
    let d := tag.unpair.1.unpair.2
    let e := tag.unpair.2
    (enumWordsLen α (n ^ c)).foldr
      (fun y acc ↦
        let z := (stdWordPairing α).pair x y
        (!fuelAcceptsWithin α e z (z.length ^ d)) && acc)
      true

private lemma computable_diagOffLocusBool : Computable (diagOffLocusBool α) := by
  have hn : Primrec (List.length : List α → ℕ) := Primrec.list_length
  have hoddRun : Primrec fun p : ℕ × ℕ × List α ↦
      !fuelAcceptsWithin α p.2.1 (stdSym1 α :: stdSym0 α :: p.2.2)
        ((stdSym1 α :: stdSym0 α :: p.2.2).length ^ p.1) := by
    have hz : Primrec fun p : ℕ × ℕ × List α ↦ stdSym1 α :: stdSym0 α :: p.2.2 :=
      Primrec.list_cons.comp (Primrec.const (stdSym1 α))
        (Primrec.list_cons.comp (Primrec.const (stdSym0 α)) (Primrec.snd.comp Primrec.snd))
    exact Primrec.not.comp ((primrec_fuelAcceptsWithin α).comp (Primrec.pair
      (Primrec.fst.comp Primrec.snd)
      (Primrec.pair hz (primrec₂_natPow.comp (Primrec.list_length.comp hz) Primrec.fst))))
  have hevenRun : Primrec fun p : ℕ × ℕ × ℕ × List α ↦
      (enumWordsLen α (p.2.2.2.length ^ p.1)).foldr
        (fun y acc ↦
          let z := (stdWordPairing α).pair p.2.2.2 y
          (!fuelAcceptsWithin α p.2.2.1 z (z.length ^ p.2.1)) && acc)
        true := by
    have hws : Primrec fun p : ℕ × ℕ × ℕ × List α ↦ enumWordsLen α (p.2.2.2.length ^ p.1) :=
      (primrec_enumWordsLen α).comp (primrec₂_natPow.comp
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        Primrec.fst)
    have hz : Primrec fun q : (ℕ × ℕ × ℕ × List α) × List α × Bool ↦
        (stdWordPairing α).pair q.1.2.2.2 q.2.1 :=
      primrec₂_stdWordPairing_pair.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.fst.comp Primrec.snd)
    have hacc : Primrec fun q : (ℕ × ℕ × ℕ × List α) × List α × Bool ↦
        !fuelAcceptsWithin α q.1.2.2.1 ((stdWordPairing α).pair q.1.2.2.2 q.2.1)
          (((stdWordPairing α).pair q.1.2.2.2 q.2.1).length ^ q.1.2.1) :=
      Primrec.not.comp ((primrec_fuelAcceptsWithin α).comp (Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.pair hz (primrec₂_natPow.comp (Primrec.list_length.comp hz)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))))
    exact Primrec.list_foldr hws (Primrec.const true)
      (Primrec.and.comp hacc (Primrec.snd.comp Primrec.snd)).to₂
  have htag : Computable fun x : List α ↦ x.length.div2.unpair.1 :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div2.comp hn))).to_comp
  have hup1 : Computable fun x : List α ↦ (x.length.div2.unpair.1).unpair :=
    Primrec.unpair.to_comp.comp htag
  have hup2 : Computable fun x : List α ↦ (x.length.div2.unpair.1).unpair.1.unpair :=
    Primrec.unpair.to_comp.comp (Computable.fst.comp hup1)
  have hodd : Computable fun x : List α ↦
      !fuelAcceptsWithin α (x.length.div2.unpair.1).unpair.2
        (stdSym1 α :: stdSym0 α :: x)
        ((stdSym1 α :: stdSym0 α :: x).length ^ (x.length.div2.unpair.1).unpair.1) :=
    (hoddRun.to_comp.comp (Computable.pair (Computable.fst.comp hup1)
      (Computable.pair (Computable.snd.comp hup1) Computable.id))).of_eq fun _ ↦ rfl
  have heven : Computable fun x : List α ↦
      (enumWordsLen α (x.length ^ (x.length.div2.unpair.1).unpair.1.unpair.1)).foldr
        (fun y acc ↦
          let z := (stdWordPairing α).pair x y
          (!fuelAcceptsWithin α (x.length.div2.unpair.1).unpair.2 z
            (z.length ^ (x.length.div2.unpair.1).unpair.1.unpair.2)) && acc)
        true :=
    (hevenRun.to_comp.comp (Computable.pair (Computable.fst.comp hup2)
      (Computable.pair (Computable.snd.comp hup2)
        (Computable.pair (Computable.snd.comp hup1) Computable.id)))).of_eq fun _ ↦ rfl
  exact (Computable.cond (Primrec.nat_bodd.comp hn).to_comp hodd heven).of_eq fun x ↦ by
    dsimp only [diagOffLocusBool]
    cases x.length.bodd <;> rfl

/-- **Formalization Note 3 counterexample (off-locus verifier cost)**: over any finite non-unary
alphabet `α`, there exist a genuine Blum measure `Φ` on `stdWordNumbering α` and a decidable
language `K ⊆ Σ*` such that:
1. `K` belongs to `sigmaBlumClassOnLocus` (`k = 1`) and `witnessBlumClassOnLocus`
   (`ω = existsCriterion`) for *every* bound `t : ℕ → ℕ` — witnessed by a *total* `{0, 1}`-valued
   program `e*` whose cost `Φ(e*, ⟨x, w⟩) = 0 ≤ t(|⟨x⟩|)` holds *everywhere* for *all* `w ∈ Σ*`;
2. `K ∉ Σ_1^poly · L_Φ(n^d)` and `K ∉ W_{existsCriterion}^poly · L_Φ(n^d)` for *every* `d : ℕ`,
   refuting the second containments of Lemma 5.1(i)--(ii) without off-locus bounds;
3. For *every* bound `t` satisfying Proposition 5.3 (`L_Φ(t) = ⋃_d L_Φ(n^d)`),
   `Σ_1^poly · L_Φ(t) ≠ ⋃_d sigmaBlumClassOnLocus Φ poly 1 (n^d)`,
   `W_{∃}^poly · L_Φ(t) ≠ ⋃_d witnessBlumClassOnLocus Φ poly ∃ (n^d)` (refuting Lemma 5.4), and
   `Σ_1^poly · L_Φ(t) ≠ sigmaBlumClassOnLocus Φ poly 1 t`,
   `W_{∃}^poly · L_Φ(t) ≠ witnessBlumClassOnLocus Φ poly ∃ t` (refuting Lemma 5.5). -/
theorem not_subsetlem_and_mainlems_without_offLocus :
    ∃ (Φ : WordBlumMeasure (stdWordNumbering α)) (K : Set (List α)),
      ComputablePred (· ∈ K) ∧
      (∀ t : ℕ → ℕ,
        K ∈ sigmaBlumClassOnLocus (stdWordPairing α) Φ polyCollection 1 t ∧
        K ∈ witnessBlumClassOnLocus (stdWordPairing α) Φ polyCollection existsCriterion t) ∧
      (∀ d : ℕ,
        K ∉ sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ (polyCollection d)) ∧
        K ∉ witnessOp (stdWordPairing α) polyCollection existsCriterion
          (blumLangClass Φ (polyCollection d))) ∧
      (∀ t : ℕ → ℕ,
        (blumLangClass Φ t = ⋃ d : ℕ, blumLangClass Φ (polyCollection d)) →
        sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ t) ≠
          (⋃ d : ℕ, sigmaBlumClassOnLocus (stdWordPairing α) Φ polyCollection 1
            (polyCollection d)) ∧
        witnessOp (stdWordPairing α) polyCollection existsCriterion (blumLangClass Φ t) ≠
          (⋃ d : ℕ, witnessBlumClassOnLocus (stdWordPairing α) Φ polyCollection existsCriterion
            (polyCollection d)) ∧
        sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ t) ≠
          sigmaBlumClassOnLocus (stdWordPairing α) Φ polyCollection 1 t ∧
        witnessOp (stdWordPairing α) polyCollection existsCriterion (blumLangClass Φ t) ≠
          witnessBlumClassOnLocus (stdWordPairing α) Φ polyCollection existsCriterion t) := by
  let Φ₀ := stdWordFuelMeasure α
  let K : Set (List α) := {x | diagOffLocusBool α x = true}
  have hK_pred : ComputablePred (· ∈ K) := (computable_diagOffLocusBool α).computablePred
  have hK_char_comp : Computable (charFun K) :=
    (computable_wordCharFun_iff (stdSym0_ne_stdSym1 α)).mpr hK_pred
  have hK_not_sig₀ : ∀ d : ℕ,
      K ∉ sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ₀ (polyCollection d)) := by
    intro d hmemK
    obtain ⟨j, L', hL', hiff⟩ := mem_sigmaOp_iff.mp hmemK
    obtain ⟨e, he, hcost⟩ := Φ₀.mem_langClass_iff.mp hL'
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_atTop_forall_length_of_cofinite hcost)
    let c := j 0
    let tag := Nat.pair (Nat.pair c d) e
    let r := Nat.pair tag N
    let n := 2 * r
    let x := List.replicate n (stdSym0 α)
    have hxn : x.length = n := List.length_replicate
    have hnN : N ≤ n := by
      have : N ≤ r := Nat.right_le_pair tag N
      omega
    have hfold_true : ∀ l : List (List α),
        (l.foldr (fun y acc ↦
          let z := (stdWordPairing α).pair x y
          (!fuelAcceptsWithin α e z (z.length ^ d)) && acc) true = true) ↔
          ∀ y ∈ l, fuelAcceptsWithin α e ((stdWordPairing α).pair x y)
            (((stdWordPairing α).pair x y).length ^ d) = false := by
      intro l
      induction l with
      | nil => simp
      | cons y ys ih =>
        simp only [List.foldr_cons, Bool.and_eq_true, Bool.not_eq_true', List.mem_cons,
          forall_eq_or_imp]
        exact and_congr_right fun _ ↦ ih
    have hbodd : n.bodd = false := by simp [n]
    have hdiv : n.div2 = r := by rw [Nat.div2_val]; omega
    have hdiag : x ∈ K ↔ ∀ y : List α, y.length = n ^ c →
        [stdSym1 α] ∉ (stdWordNumbering α).eval e ((stdWordPairing α).pair x y) := by
      change diagOffLocusBool α x = true ↔ _
      dsimp only [diagOffLocusBool]
      rw [hxn, hbodd, hdiv]
      simp only [Bool.false_eq_true, ↓reduceIte, r, tag, Nat.unpair_pair, hfold_true]
      constructor
      · intro hall y hy hmem
        have hzlen : N ≤ ((stdWordPairing α).pair x y).length := by
          have := (stdWordPairing α).length_add_le x y; omega
        have hc_le : ∃ m ∈ Φ₀.cost e ((stdWordPairing α).pair x y),
            m ≤ ((stdWordPairing α).pair x y).length ^ d := by
          simpa [polyCollection_apply] using hN _ hzlen _ rfl
        have hf := hall y ((mem_enumWordsLen_iff α).mpr hy)
        have ht := (fuelAcceptsWithin_eq_true_iff_of_cost_le α hc_le).mpr hmem
        exact Bool.false_ne_true (hf.symm.trans ht)
      · intro hall y hy
        have hzlen : N ≤ ((stdWordPairing α).pair x y).length := by
          have := (stdWordPairing α).length_add_le x y; omega
        have hc_le : ∃ m ∈ Φ₀.cost e ((stdWordPairing α).pair x y),
            m ≤ ((stdWordPairing α).pair x y).length ^ d := by
          simpa [polyCollection_apply] using hN _ hzlen _ rfl
        rw [Bool.eq_false_iff, ne_eq, fuelAcceptsWithin_eq_true_iff_of_cost_le α hc_le]
        exact hall y ((mem_enumWordsLen_iff α).mp hy)
    have hsig : x ∈ K ↔ ∃ y : List α, y.length = n ^ c ∧
        [stdSym1 α] ∈ (stdWordNumbering α).eval e ((stdWordPairing α).pair x y) := by
      refine (hiff x).trans ?_
      rw [altQuant_true_succ]
      simp only [altQuant_zero, WordPairing.encodeTuple_one, Fin.cons_zero, hxn,
        polyCollection_apply, c]
      exact exists_congr fun y ↦ and_congr_right fun _ ↦
        ⟨fun h1 ↦ h1 ▸ he _, fun h1 ↦ Part.mem_unique (he _) h1⟩
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, hmem⟩ := hsig.mp hx
      exact hdiag.mp hx y hy hmem
    · refine hx (hdiag.mpr fun y hy hmem ↦ hx (hsig.mpr ⟨y, hy, hmem⟩))
  let gStar : List α → List α := fun z ↦
    match decodeStdPair? z with
    | some p => charFun K p.1
    | none => cond ((z.take 2).length == 2) (charFun K (z.drop 2)) [stdSym0 α]
  have hgStar_comp : Computable gStar := by
    have hnone : Computable fun z : List α ↦
        cond ((z.take 2).length == 2) (charFun K (z.drop 2)) [stdSym0 α] :=
      Computable.cond
        (Primrec.beq.comp
          (Primrec.list_length.comp (Primrec.list_take.comp (Primrec.const 2) Primrec.id))
          (Primrec.const 2)).to_comp
        (hK_char_comp.comp (Primrec.list_drop.comp (Primrec.const 2) Primrec.id).to_comp)
        (Computable.const [stdSym0 α])
    exact (Computable.option_casesOn computable_decodeStdPair? hnone
      (hK_char_comp.comp (Computable.fst.comp Computable.snd)).to₂).of_eq fun z ↦ by
      dsimp only [gStar]
      cases decodeStdPair? z <;> rfl
  obtain ⟨eStar, heStar⟩ := (stdWordNumbering α).exists_index hgStar_comp.partrec
  have heStar_mem : ∀ z : List α, gStar z ∈ (stdWordNumbering α).eval eStar z := fun z ↦ by
    rw [heStar]; exact Part.mem_some _
  have heStar_tot : IsTotalBoolProgram (stdWordNumbering α) eStar :=
    isTotalBoolProgram_iff.mpr fun z ↦ by
      have hbool : gStar z = [stdSym0 α] ∨ gStar z = [stdSym1 α] := by
        dsimp only [gStar]
        cases decodeStdPair? z with
        | some p => exact wordCharFun_eq_or _ _ K p.1
        | none =>
          cases ((z.take 2).length == 2)
          · exact Or.inl rfl
          · exact wordCharFun_eq_or _ _ K (z.drop 2)
      rcases hbool with h0 | h1
      · exact Or.inl (h0 ▸ heStar_mem z)
      · exact Or.inr (h1 ▸ heStar_mem z)
  have heStar_pair : ∀ x w : List α,
      charFun K x ∈ (stdWordNumbering α).eval eStar ((stdWordPairing α).pair x w) := fun x w ↦ by
    simpa [gStar] using heStar_mem ((stdWordPairing α).pair x w)
  have heStar_off : ∀ x : List α,
      charFun K x ∈ (stdWordNumbering α).eval eStar (stdSym1 α :: stdSym0 α :: x) := fun x ↦ by
    simpa [gStar] using heStar_mem (stdSym1 α :: stdSym0 α :: x)
  let fast : List α → Bool := fun z ↦ (decodeStdPair? z).isSome
  have hfast : Computable fast := Primrec.option_isSome.to_comp.comp computable_decodeStdPair?
  let Φ := overrideOnTotalMeasure heStar_mem fast hfast (fun _ ↦ 0) (Computable.const 0)
  have hclass_eq : ∀ d : ℕ,
      blumLangClass Φ (polyCollection d) = blumLangClass Φ₀ (polyCollection d) := by
    intro d
    ext L
    rw [mem_blumLangClass_iff Φ, mem_blumLangClass_iff Φ₀]
    constructor
    · rintro ⟨e, he, hcost⟩
      by_cases hee : e = eStar
      · exfalso
        rw [hee] at hcost
        have hinj : Function.Injective (fun x : List α ↦ stdSym1 α :: stdSym0 α :: x) :=
          fun _ _ h ↦ (List.cons.inj (List.cons.inj h).2).2
        have hcost' : ∀ᶠ x : List α in cofinite,
            ∃ m ∈ Φ₀.cost eStar (stdSym1 α :: stdSym0 α :: x),
              m ≤ (stdSym1 α :: stdSym0 α :: x).length ^ d := by
          refine (hinj.tendsto_cofinite.eventually hcost).mono fun x ⟨m, hm, hle⟩ ↦
            ⟨m, ?_, by simpa [polyCollection_apply] using hle⟩
          have hfn : fast (stdSym1 α :: stdSym0 α :: x) = false := by simp [fast]
          simpa [Φ, hfn] using hm
        have hfin : {x : List α | ¬ ∃ m ∈ Φ₀.cost eStar (stdSym1 α :: stdSym0 α :: x),
            m ≤ (stdSym1 α :: stdSym0 α :: x).length ^ d}.Finite := hcost'
        let M := hfin.toFinset.sup List.length + 1
        let r := Nat.pair (Nat.pair d eStar) M
        let n := 2 * r + 1
        let x₀ := List.replicate n (stdSym0 α)
        have hx₀M : M ≤ x₀.length := by
          have : M ≤ r := Nat.right_le_pair _ M
          simp only [x₀, List.length_replicate]; omega
        let z₀ := stdSym1 α :: stdSym0 α :: x₀
        have hx₀ok : ∃ m ∈ Φ₀.cost eStar z₀, m ≤ z₀.length ^ d := by
          by_contra hnot
          have := Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hnot)
          omega
        have hbodd : n.bodd = true := by simp [n, Nat.bodd_mul]
        have hdiv : n.div2 = r := by rw [Nat.div2_val]; omega
        have hdiag : x₀ ∈ K ↔ [stdSym1 α] ∉ (stdWordNumbering α).eval eStar z₀ := by
          change diagOffLocusBool α x₀ = true ↔ _
          dsimp only [diagOffLocusBool]
          rw [show x₀.length = n from List.length_replicate, hbodd, hdiv]
          simp only [↓reduceIte, r, Nat.unpair_pair, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
          exact (fuelAcceptsWithin_eq_true_iff_of_cost_le α hx₀ok).not
        have he_iff : [stdSym1 α] ∈ (stdWordNumbering α).eval eStar z₀ ↔ x₀ ∈ K :=
          ⟨fun h1 ↦ (wordCharFun_eq_true_iff (stdSym0_ne_stdSym1 α)).mp
            (Part.mem_unique (heStar_off x₀) h1),
            fun hx ↦ charFun_of_mem hx ▸ heStar_off x₀⟩
        rw [he_iff] at hdiag
        by_cases hx : x₀ ∈ K
        · exact hdiag.mp hx hx
        · exact hx (hdiag.mpr hx)
      · refine ⟨e, he, hcost.mono fun z ⟨m, hm, hle⟩ ↦ ⟨m, ?_, hle⟩⟩
        simpa [Φ, hee] using hm
    · rintro ⟨e, he, hcost⟩
      refine ⟨e, he, hcost.mono fun z ⟨m, hm, hle⟩ ↦ ?_⟩
      by_cases h : e = eStar ∧ fast z = true
      · exact ⟨0, by simp [Φ, h.1, h.2], Nat.zero_le _⟩
      · exact ⟨m, by simpa [Φ, h] using hm, hle⟩
  have hK_on : ∀ t : ℕ → ℕ,
      K ∈ sigmaBlumClassOnLocus (stdWordPairing α) Φ polyCollection 1 t ∧
      K ∈ witnessBlumClassOnLocus (stdWordPairing α) Φ polyCollection existsCriterion t := by
    intro t
    have hcost0 : ∀ x w : List α,
        0 ∈ Φ.cost eStar ((stdWordPairing α).pair x w) := fun x w ↦ by
      have hfz : fast ((stdWordPairing α).pair x w) = true := by simp [fast]
      simp [Φ, hfz]
    have hpair_iff : ∀ x w : List α,
        [stdSym1 α] ∈ (stdWordNumbering α).eval eStar ((stdWordPairing α).pair x w) ↔ x ∈ K :=
      fun x w ↦
        ⟨fun h1 ↦ (wordCharFun_eq_true_iff (stdSym0_ne_stdSym1 α)).mp
          (Part.mem_unique (heStar_pair x w) h1),
          fun hx ↦ charFun_of_mem hx ▸ heStar_pair x w⟩
    constructor
    · refine mem_altBlumClassOnLocus_iff.mpr
        ⟨fun _ ↦ 0, eStar, isPartialBoolProgram_of_total heStar_tot,
          Eventually.of_forall fun x y _ ↦ ⟨0, by simpa using hcost0 x (y 0), Nat.zero_le _⟩,
          fun x ↦ ?_⟩
      rw [altQuant_true_succ]
      simp only [altQuant_zero, WordPairing.encodeTuple_one, Fin.cons_zero, polyCollection_zero,
        hpair_iff]
      exact ⟨fun hx ↦ ⟨[stdSym0 α], rfl, hx⟩, fun ⟨_, _, hx⟩ ↦ hx⟩
    · refine mem_witnessBlumClassOnLocus_iff.mpr
        ⟨0, eStar, isPartialBoolProgram_of_total heStar_tot,
          Eventually.of_forall fun x w _ ↦ ⟨0, hcost0 x w, Nat.zero_le _⟩, fun x ↦ ?_⟩
      constructor
      · intro hx
        change 0 < progWitnessCount (stdWordPairing α) (stdWordNumbering α) eStar
          (polyCollection 0 x.length) x
        rw [polyCollection_zero]
        refine Nat.pos_of_ne_zero fun hz ↦ ?_
        exact (progWitnessCount_eq_zero_iff.mp hz [stdSym0 α] rfl)
          ((hpair_iff x [stdSym0 α]).mpr hx)
      · intro hnot
        exact progWitnessCount_eq_zero_iff.mpr fun y _ hy ↦ hnot ((hpair_iff x y).mp hy)
  have hK_not : ∀ d : ℕ,
      K ∉ sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ (polyCollection d)) ∧
      K ∉ witnessOp (stdWordPairing α) polyCollection existsCriterion
        (blumLangClass Φ (polyCollection d)) := fun d ↦ by
    rw [witnessOp_existsCriterion_eq_sigmaOp_one, hclass_eq d]
    exact ⟨hK_not_sig₀ d, hK_not_sig₀ d⟩
  refine ⟨Φ, K, hK_pred, hK_on, hK_not, fun t ht_eq ↦ ?_⟩
  obtain ⟨hsig_u, hwit_u⟩ :=
    operator_iUnion_lemma (stdWordPairing α) Φ polyCollection 1 existsCriterion
  have hnot_lhs_sig : K ∉ sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ t) := by
    rw [ht_eq, hsig_u, Set.mem_iUnion]
    rintro ⟨d, hd⟩
    exact (hK_not d).1 hd
  have hnot_lhs_wit : K ∉
      witnessOp (stdWordPairing α) polyCollection existsCriterion (blumLangClass Φ t) := by
    rwa [witnessOp_existsCriterion_eq_sigmaOp_one]
  refine ⟨fun h ↦ hnot_lhs_sig (h ▸ Set.mem_iUnion.mpr ⟨0, (hK_on _).1⟩),
    fun h ↦ hnot_lhs_wit (h ▸ Set.mem_iUnion.mpr ⟨0, (hK_on _).2⟩),
    fun h ↦ hnot_lhs_sig (h ▸ (hK_on t).1),
    fun h ↦ hnot_lhs_wit (h ▸ (hK_on t).2)⟩

end OffLocusCounterexample

/-! ### Note 4: Counterexample to a single witness-degree-independent `g, h` in Lemma 5.1 -/

section UniformBoundCounterexample

variable (α : Type*) [Fintype α] [Primcodable α] [Nontrivial α]

private noncomputable def decideUniformGap (d : ℕ) (x : List α) : Bool :=
  let n := x.length
  if n.bodd then
    decide (n.div2 = d)
  else
    let tag := n.div2.unpair.1
    let c := tag.unpair.1
    let e := tag.unpair.2
    let B := ((stdWordPairing α).encodeSingle x).length ^ d
    (enumWordsLen α (n ^ c)).foldr
      (fun w acc ↦ (!fuelAcceptsWithin α e ((stdWordPairing α).pair x w) B) && acc)
      true

private lemma primrec₂_decideUniformGap : Primrec₂ (decideUniformGap α) := by
  have hn : Primrec fun p : ℕ × List α ↦ p.2.length :=
    Primrec.list_length.comp Primrec.snd
  have hodd : Primrec fun p : ℕ × List α ↦ decide (p.2.length.div2 = p.1) :=
    (Primrec.eq.comp (Primrec.nat_div2.comp hn) Primrec.fst).decide
  have htag : Primrec fun p : ℕ × List α ↦ p.2.length.div2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.nat_div2.comp hn))
  have hc := Primrec.fst.comp (Primrec.unpair.comp htag)
  have he := Primrec.snd.comp (Primrec.unpair.comp htag)
  have hws : Primrec fun p : ℕ × List α ↦
      enumWordsLen α (p.2.length ^ p.2.length.div2.unpair.1.unpair.1) :=
    (primrec_enumWordsLen α).comp (primrec₂_natPow.comp hn hc)
  have hsingle : Primrec fun p : ℕ × List α ↦ (stdWordPairing α).encodeSingle p.2 :=
    primrec_stdWordPairing_encodeSingle.comp Primrec.snd
  have hB : Primrec fun p : ℕ × List α ↦ ((stdWordPairing α).encodeSingle p.2).length ^ p.1 :=
    primrec₂_natPow.comp (Primrec.list_length.comp hsingle) Primrec.fst
  have hz : Primrec fun q : (ℕ × List α) × List α × Bool ↦
      (stdWordPairing α).pair q.1.2 q.2.1 :=
    primrec₂_stdWordPairing_pair.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec fun q : (ℕ × List α) × List α × Bool ↦
      !fuelAcceptsWithin α q.1.2.length.div2.unpair.1.unpair.2
        ((stdWordPairing α).pair q.1.2 q.2.1)
        (((stdWordPairing α).encodeSingle q.1.2).length ^ q.1.1) :=
    Primrec.not.comp ((primrec_fuelAcceptsWithin α).comp
      (Primrec.pair (he.comp Primrec.fst) (Primrec.pair hz (hB.comp Primrec.fst))))
  have heven : Primrec fun p : ℕ × List α ↦
      (enumWordsLen α (p.2.length ^ p.2.length.div2.unpair.1.unpair.1)).foldr
        (fun w acc ↦
          (!fuelAcceptsWithin α p.2.length.div2.unpair.1.unpair.2
            ((stdWordPairing α).pair p.2 w)
            (((stdWordPairing α).encodeSingle p.2).length ^ p.1)) && acc)
        true :=
    Primrec.list_foldr hws (Primrec.const true)
      (Primrec.and.comp hstep (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.cond (Primrec.nat_bodd.comp hn) hodd heven).to₂.of_eq fun d x ↦ ?_
  dsimp only [decideUniformGap]
  cases x.length.bodd <;> rfl

private lemma computable₂_natLog : Computable₂ Nat.log := by
  let logFn : ℕ → ℕ → ℕ := fun b m ↦
    cond (decide (b ≤ 1) || decide (m = 0)) 0
      ((List.range (m + 1)).foldr (fun k acc ↦ cond (decide (b ^ k ≤ m)) (max k acc) acc) 0)
  have hcond : Primrec fun p : ℕ × ℕ ↦ decide (p.1 ≤ 1) || decide (p.2 = 0) :=
    Primrec.or.comp (Primrec.nat_le.comp Primrec.fst (Primrec.const 1)).decide
      (Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) ↦
      cond (decide (p.1 ^ q.1 ≤ p.2)) (max q.1 q.2) q.2 :=
    (Primrec.cond
      (Primrec.nat_le.comp
        (primrec₂_natPow.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)).decide
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  have hmax : Primrec fun p : ℕ × ℕ ↦
      (List.range (p.2 + 1)).foldr (fun k acc ↦ cond (decide (p.1 ^ k ≤ p.2)) (max k acc) acc) 0 :=
    Primrec.list_foldr (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (Primrec.const 0) hstep
  have hprim : Primrec₂ logFn := (Primrec.cond hcond (Primrec.const 0) hmax).to₂
  refine Computable.of_eq hprim.to_comp fun ⟨b, m⟩ ↦ ?_
  dsimp only [logFn]
  by_cases h : b ≤ 1 ∨ m = 0
  · rcases h with hb | rfl
    · simp [hb, Nat.log_of_left_le_one hb m]
    · simp [Nat.log_zero_right]
  · push Not at h
    obtain ⟨hb, hm⟩ := h
    have hf1 : decide (b ≤ 1) = false := decide_eq_false (by omega)
    have hf2 : decide (m = 0) = false := decide_eq_false hm
    rw [hf1, hf2]
    simp only [Bool.or_self, Bool.cond_false]
    have hfold_le : ∀ l : List ℕ,
        l.foldr (fun k acc ↦ cond (decide (b ^ k ≤ m)) (max k acc) acc) 0 ≤ Nat.log b m := by
      intro l
      induction l with
      | nil => exact Nat.zero_le _
      | cons a as ih =>
        dsimp only [List.foldr_cons]
        cases hpow : decide (b ^ a ≤ m)
        · exact ih
        · exact max_le ((Nat.le_log_iff_pow_le hb hm).mpr (of_decide_eq_true hpow)) ih
    have hle_fold : ∀ {l : List ℕ} {k : ℕ}, k ∈ l → b ^ k ≤ m →
        k ≤ l.foldr (fun j acc ↦ cond (decide (b ^ j ≤ m)) (max j acc) acc) 0 := by
      intro l k hk hbk
      induction l with
      | nil => cases hk
      | cons a as ih =>
        dsimp only [List.foldr_cons]
        rcases List.mem_cons.mp hk with rfl | hmem
        · rw [decide_eq_true hbk]; exact le_max_left k _
        · have := ih hmem
          cases decide (b ^ a ≤ m)
          · exact this
          · exact this.trans (le_max_right a _)
    exact le_antisymm (hfold_le _)
      (hle_fold (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_le_self b m)))
        (Nat.pow_log_le_self b hm))

/-- **Formalization Note 4 counterexample (witness-profile dependence of `g, h` in Lemma 5.1)**:
for any finite non-unary alphabet `α`, consider the acceptable collection `polyCollection`: there
exists a genuine Blum measure `Φ` on `stdWordNumbering α` such that for *no* single index `g : ℕ`
does `Σ_1^poly · L_Φ(n) ⊆ Σ_1 L_Φ^poly(n^g)` hold, and for *no* single index `h : ℕ` does
`W_{ID}^poly · L_Φ(n) ⊆ W_{ID} L_Φ^poly(n^h)` hold. Thus the bounding functions `f_g, f_h` in
Lemma 5.1 necessarily depend on the witness-length indices chosen by each language `L` (matching
the paper's proof on lines 541--558 and sufficing unchanged for Lemma 5.4). -/
theorem not_subsetlem_uniform_bound :
    ∃ Φ : WordBlumMeasure (stdWordNumbering α),
      (∀ g : ℕ,
        ¬ (sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ (polyCollection 1)) ⊆
            sigmaBlumClass (stdWordPairing α) Φ polyCollection 1 (polyCollection g))) ∧
      (∀ h : ℕ,
        ¬ (witnessOp (stdWordPairing α) polyCollection (idCriterion α)
              (blumLangClass Φ (polyCollection 1)) ⊆
            witnessBlumClass (stdWordPairing α) Φ polyCollection (idCriterion α)
              (polyCollection h))) := by
  let Φ₀ := stdWordFuelMeasure α
  let padFn : List α → List α := fun z ↦
    match decodeStdPair? z with
    | some p =>
      let d := Nat.log p.1.length p.2.length
      cond (decideUniformGap α d p.1) [stdSym1 α] [stdSym0 α]
    | none => [stdSym0 α]
  have hpad_comp : Computable padFn := by
    have hsome : Computable₂ fun (_ : List α) (p : List α × List α) ↦
        cond (decideUniformGap α (Nat.log p.1.length p.2.length) p.1) [stdSym1 α] [stdSym0 α] :=
      (Computable.cond
        ((primrec₂_decideUniformGap α).to_comp.comp
          (computable₂_natLog.comp
            (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.snd))
            (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd)))
          (Computable.fst.comp Computable.snd))
        (Computable.const [stdSym1 α]) (Computable.const [stdSym0 α])).to₂
    exact (Computable.option_casesOn computable_decodeStdPair?
      (Computable.const [stdSym0 α]) hsome).of_eq fun z ↦ by
      dsimp only [padFn]; cases decodeStdPair? z <;> rfl
  obtain ⟨ePad, hePad⟩ := (stdWordNumbering α).exists_index hpad_comp.partrec
  have hePad_mem : ∀ z : List α, padFn z ∈ (stdWordNumbering α).eval ePad z := fun z ↦ by
    rw [hePad]; exact Part.mem_some _
  let Φ := overrideOnTotalMeasure hePad_mem (fun _ ↦ true) (Computable.const true)
    List.length Primrec.list_length.to_comp
  let Lpad : Set (List α) := {z | padFn z = [stdSym1 α]}
  have hLpad_char : ∀ z : List α, charFun Lpad z = padFn z := fun z ↦ by
    have hbool : padFn z = [stdSym0 α] ∨ padFn z = [stdSym1 α] := by
      dsimp only [padFn]
      cases decodeStdPair? z with
      | none => exact Or.inl rfl
      | some p =>
        dsimp only
        cases decideUniformGap α (Nat.log p.1.length p.2.length) p.1
        · exact Or.inl rfl
        · exact Or.inr rfl
    by_cases hz : z ∈ Lpad
    · rw [charFun_of_mem hz]; exact hz.symm
    · rw [charFun_of_notMem hz]; exact (hbool.resolve_right hz).symm
  have hLpad_mem : Lpad ∈ blumLangClass Φ (polyCollection 1) :=
    Φ.mem_langClass_iff.mpr
      ⟨ePad, fun z ↦ by change charFun Lpad z ∈ _; rw [hLpad_char z]; exact hePad_mem z,
        Eventually.of_forall fun z ↦ ⟨z.length, by simp [Φ], by simp⟩⟩
  let Kd : ℕ → Set (List α) := fun d ↦
    {x | padFn ((stdWordPairing α).pair x (List.replicate (x.length ^ d) (stdSym0 α))) =
      [stdSym1 α]}
  have hpad_pair_congr : ∀ (x y₁ y₂ : List α), y₁.length = y₂.length →
      padFn ((stdWordPairing α).pair x y₁) = padFn ((stdWordPairing α).pair x y₂) := by
    intro x y₁ y₂ hlen
    simp [padFn, hlen]
  have hKd_iff_of_two_le : ∀ {d : ℕ} {x : List α}, 2 ≤ x.length →
      (x ∈ Kd d ↔ decideUniformGap α d x = true) := by
    intro d x hx2
    change padFn ((stdWordPairing α).pair x (List.replicate (x.length ^ d) (stdSym0 α))) =
      [stdSym1 α] ↔ _
    simp only [padFn, decodeStdPair?_pair, List.length_replicate,
      Nat.log_pow (by omega : 1 < x.length)]
    cases decideUniformGap α d x <;> simp [stdSym0_ne_stdSym1 α]
  have hKd_mem_both : ∀ d : ℕ,
      Kd d ∈ sigmaOp (stdWordPairing α) polyCollection 1 (blumLangClass Φ (polyCollection 1)) ∧
      Kd d ∈ witnessOp (stdWordPairing α) polyCollection (idCriterion α)
        (blumLangClass Φ (polyCollection 1)) := fun d ↦ by
    constructor
    · refine mem_sigmaOp_iff.mpr ⟨fun _ ↦ d, Lpad, hLpad_mem, fun x ↦ ?_⟩
      rw [altQuant_true_succ]
      simp only [altQuant_zero, WordPairing.encodeTuple_one, Fin.cons_zero, polyCollection_apply,
        hLpad_char]
      refine ⟨fun hx ↦ ⟨List.replicate (x.length ^ d) (stdSym0 α), List.length_replicate, hx⟩,
        fun ⟨y, hy, hpy⟩ ↦ ?_⟩
      have hlen : y.length = (List.replicate (x.length ^ d) (stdSym0 α)).length := by simp [hy]
      change padFn _ = [stdSym1 α]
      rwa [← hpad_pair_congr x y _ hlen]
    · refine mem_witnessOp_iff.mpr ⟨d, Lpad, hLpad_mem, fun x ↦ ?_⟩
      classical
      constructor
      · intro hx
        change (witnessSet (stdWordPairing α) (polyCollection d) Lpad x).card =
          alphabetSizePow α (polyCollection d x.length)
        have hcard0 : (wordsFinset α (polyCollection d x.length)).card =
            alphabetSizePow α (polyCollection d x.length) := by
          have hs := card_witnessSet_add_compl (stdWordPairing α) (polyCollection d)
            (Set.univ : Set (List α)) x
          have hu : witnessSet (stdWordPairing α) (polyCollection d) Set.univ x =
              wordsFinset α (polyCollection d x.length) := by
            ext y; simp [mem_witnessSet_iff, mem_wordsFinset_iff]
          have he : witnessSet (stdWordPairing α) (polyCollection d) (Set.univ : Set (List α))ᶜ x =
              ∅ := by
            ext y; simp [mem_witnessSet_iff]
          rwa [hu, he, Finset.card_empty, add_zero] at hs
        rw [← hcard0]
        refine le_antisymm (Finset.card_le_card fun y hy ↦
          mem_wordsFinset_iff.mpr (mem_witnessSet_iff.mp hy).1)
          (Finset.card_le_card fun y hy ↦ mem_witnessSet_iff.mpr
            ⟨mem_wordsFinset_iff.mp hy, ?_⟩)
        change padFn ((stdWordPairing α).pair x y) = [stdSym1 α]
        have hlen : y.length = (List.replicate (x.length ^ d) (stdSym0 α)).length := by
          simpa [polyCollection_apply] using mem_wordsFinset_iff.mp hy
        exact (hpad_pair_congr x y _ hlen).trans hx
      · intro hnot
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)
        obtain ⟨hylen, hpy⟩ := mem_witnessSet_iff.mp hy
        have hlen : y.length = (List.replicate (x.length ^ d) (stdSym0 α)).length := by
          simpa [polyCollection_apply] using hylen
        have hpy' : padFn ((stdWordPairing α).pair x y) = [stdSym1 α] := hpy
        exact hnot (by change padFn _ = [stdSym1 α]; rwa [← hpad_pair_congr x y _ hlen])
  have hfold_all : ∀ (l : List (List α)) (e : ℕ) (x : List α) (B : ℕ),
      l.foldr (fun w acc ↦ (!fuelAcceptsWithin α e ((stdWordPairing α).pair x w) B) && acc) true =
        true ↔
      ∀ w ∈ l, fuelAcceptsWithin α e ((stdWordPairing α).pair x w) B = false := by
    intro l e x B
    induction l with
    | nil => simp
    | cons w ws ih =>
      simp only [List.foldr_cons, Bool.and_eq_true, Bool.not_eq_true', List.mem_cons,
        forall_eq_or_imp]
      exact and_congr_right fun _ ↦ ih
  have hKd_escape : ∀ (g c e : ℕ),
      (∀ᶠ x : List α in cofinite, ∀ w : List α, w.length = x.length ^ c →
        ∃ m ∈ Φ.cost e ((stdWordPairing α).pair x w),
          m ≤ ((stdWordPairing α).encodeSingle x).length ^ g) →
      ¬ (∀ x : List α, x ∈ Kd (g + 1) ↔
        ∃ w : List α, w.length = x.length ^ c ∧
          [stdSym1 α] ∈ (stdWordNumbering α).eval e ((stdWordPairing α).pair x w)) := by
    intro g c e hon hagree
    have hne := stdSym0_ne_stdSym1 α
    have hfin : {x : List α | ¬ ∀ w : List α, w.length = x.length ^ c →
        ∃ m ∈ Φ.cost e ((stdWordPairing α).pair x w),
          m ≤ ((stdWordPairing α).encodeSingle x).length ^ g}.Finite := hon
    let N := max 2 (hfin.toFinset.sup List.length + 1)
    have hon_of_ge : ∀ {x : List α}, N ≤ x.length → ∀ w : List α, w.length = x.length ^ c →
        ∃ m ∈ Φ.cost e ((stdWordPairing α).pair x w),
          m ≤ ((stdWordPairing α).encodeSingle x).length ^ g := by
      intro x hxN
      by_contra hnot
      have h1 := Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hnot)
      have h2 : hfin.toFinset.sup List.length + 1 ≤ x.length := (le_max_right 2 _).trans hxN
      omega
    by_cases hee : e = ePad
    · rcases le_or_gt c g with hcg | hgc
      · let x := List.replicate (2 * (g + 1) + 1) (stdSym0 α)
        have hlen : x.length = 2 * (g + 1) + 1 := List.length_replicate
        have hbodd : (2 * (g + 1) + 1).bodd = true := by simp [Nat.bodd_mul]
        have hdiv : (2 * (g + 1) + 1).div2 = g + 1 := by
          rw [Nat.div2_val]; omega
        have hx_in : x ∈ Kd (g + 1) := by
          rw [hKd_iff_of_two_le (by omega)]
          dsimp only [decideUniformGap]
          rw [hlen, hbodd, hdiv]
          simp
        obtain ⟨w, hw, hw1⟩ := (hagree x).mp hx_in
        rw [hee] at hw1
        have heq := Part.mem_unique (hePad_mem ((stdWordPairing α).pair x w)) hw1
        have hlog : Nat.log x.length w.length = c := by
          rw [hw, hlen, Nat.log_pow (by omega)]
        have hgap : decideUniformGap α c x = false := by
          dsimp only [decideUniformGap]
          rw [hlen, hbodd, hdiv]
          simp only [↓reduceIte, decide_eq_false_iff_not]
          omega
        simp [padFn, hlog, hgap, hne] at heq
      · let r := max N (9 ^ g + 3)
        let x := List.replicate r (stdSym0 α)
        have hlen : x.length = r := List.length_replicate
        have hr2 : 2 ≤ r := (le_max_left 2 _).trans (le_max_left N _)
        let w := List.replicate (r ^ c) (stdSym0 α)
        obtain ⟨m, hm, hle⟩ :=
          hon_of_ge (x := x) (by rw [hlen]; exact le_max_left N _) w (by simp [hlen, w])
        simp only [Φ, cost_overrideOnTotalMeasure, hee, and_self, ↓reduceIte,
          Part.mem_some_iff] at hm
        have hmlen : r ^ (g + 1) ≤ m := by
          have hpow : r ^ (g + 1) ≤ r ^ c := Nat.pow_le_pow_right (by omega) hgc
          have hpair := (stdWordPairing α).length_add_le x w
          have hwlen : w.length = r ^ c := List.length_replicate
          omega
        have hsingle : ((stdWordPairing α).encodeSingle x).length ≤ 9 * r := by
          have h1 := (stdWordPairing α).length_encodeSingle_le x
          simp only [stdWordPairing_logConst, hlen] at h1
          have hlog : Nat.log 2 r ≤ r := Nat.log_le_self 2 r
          omega
        have hup : ((stdWordPairing α).encodeSingle x).length ^ g < r ^ (g + 1) := by
          have hr9 : 9 ^ g < r := by have : 9 ^ g + 3 ≤ r := le_max_right N _; omega
          have hrpos : 0 < r ^ g := Nat.pow_pos (by omega)
          calc
            ((stdWordPairing α).encodeSingle x).length ^ g ≤ (9 * r) ^ g :=
              Nat.pow_le_pow_left hsingle g
            _ = 9 ^ g * r ^ g := Nat.mul_pow 9 r g
            _ < r * r ^ g := Nat.mul_lt_mul_of_pos_right hr9 hrpos
            _ = r ^ (g + 1) := by rw [pow_succ']
        omega
    · let r := Nat.pair (Nat.pair c e) N
      let x := List.replicate (2 * r) (stdSym0 α)
      have hlen : x.length = 2 * r := List.length_replicate
      have hrN : N ≤ r := Nat.right_le_pair _ N
      have hN2 : 2 ≤ N := le_max_left 2 _
      have hbodd : (2 * r).bodd = false := by simp [Nat.bodd_mul]
      have hdiv : (2 * r).div2 = r := by rw [Nat.div2_val]; omega
      have hcost₀ : ∀ w : List α, w.length = (2 * r) ^ c →
          ∃ m ∈ Φ₀.cost e ((stdWordPairing α).pair x w),
            m ≤ ((stdWordPairing α).encodeSingle x).length ^ (g + 1) := by
        intro w hw
        obtain ⟨m, hm, hle⟩ :=
          hon_of_ge (x := x) (by omega) w (by simpa [hlen] using hw)
        simp only [Φ, cost_overrideOnTotalMeasure, hee, false_and, ↓reduceIte] at hm
        have hpos : 1 ≤ ((stdWordPairing α).encodeSingle x).length := by
          simp [length_stdWordPairing_encodeSingle]
        exact ⟨m, hm, hle.trans (Nat.pow_le_pow_right hpos (Nat.le_succ g))⟩
      have hlhs : x ∈ Kd (g + 1) ↔
          ¬ ∃ w : List α, w.length = x.length ^ c ∧
            [stdSym1 α] ∈ (stdWordNumbering α).eval e ((stdWordPairing α).pair x w) := by
        rw [hKd_iff_of_two_le (by omega)]
        simp only [decideUniformGap, hlen, hbodd, Bool.false_eq_true, ↓reduceIte, hdiv, r,
          Nat.unpair_pair, hfold_all, mem_enumWordsLen_iff]
        push Not
        refine forall_congr' fun w ↦ imp_congr_right fun hw ↦ ?_
        rw [← Bool.not_eq_true, fuelAcceptsWithin_eq_true_iff_of_cost_le α (hcost₀ w hw)]
      have hiff := hlhs.symm.trans (hagree x)
      by_cases hex : ∃ w : List α, w.length = x.length ^ c ∧
          [stdSym1 α] ∈ (stdWordNumbering α).eval e ((stdWordPairing α).pair x w)
      · exact (hiff.mpr hex) hex
      · exact hex (hiff.mp hex)
  refine ⟨Φ, fun g hsub ↦ ?_, fun h hsub ↦ ?_⟩
  · obtain ⟨j, e, -, hon, -, hspec⟩ := mem_altBlumClass_iff.mp (hsub (hKd_mem_both (g + 1)).1)
    refine hKd_escape g (j 0) e (hon.mono fun x hx w hw ↦ ?_) fun x ↦ ?_
    · simpa [WordPairing.encodeTuple_one, polyCollection_apply] using
        hx (fun _ ↦ w)
          (fun r ↦ by rw [Subsingleton.elim r 0]; simpa [polyCollection_apply] using hw)
    · simpa [altQuant_true_succ, WordPairing.encodeTuple_one, polyCollection_apply] using hspec x
  · obtain ⟨c, e, -, hon, -, hspec⟩ := mem_witnessBlumClass_iff.mp (hsub (hKd_mem_both (h + 1)).2)
    refine hKd_escape h c e
      (hon.mono fun x hx w hw ↦ by
        simpa [polyCollection_apply] using hx w (by simpa [polyCollection_apply] using hw))
      fun x ↦ ⟨fun hx ↦ ?_, fun ⟨w, hw, hw1⟩ ↦ ?_⟩
    · have hall := progWitnessCount_eq_alphabetSizePow_iff.mp ((hspec x).1 hx)
      exact ⟨List.replicate (x.length ^ c) (stdSym0 α), List.length_replicate,
        hall _ (by simp [polyCollection_apply])⟩
    · by_contra hnot
      have hall := progWitnessCount_eq_zero_iff.mp ((hspec x).2 hnot)
      exact hall w (by simpa [polyCollection_apply] using hw) hw1

end UniformBoundCounterexample

end Papers.arxiv_2406_08600
