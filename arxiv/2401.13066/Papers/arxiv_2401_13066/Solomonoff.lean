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

public import Papers.arxiv_2401_13066.UniversalPredictor

import PaperLib.Computability.AlgorithmicRandomness.Basic
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Computability.Enumeration.Domain

/-!
# Section 5 (Part I): Solomonoff Predictors, Levin's Equivalence, and Universal Processes

Formalizes the first part of Section 5 of Lenhart K. Schubert, *Predictability and Randomness*
(`arXiv:2401.13066v1`):

- Basic properties of processes, process encodings, and Solomonoff predictors
  (`isPrefixFree_isProcessEncoding`, `solomonoffPredictor_nonneg`, `solomonoffPredictor_le_one`,
  `tsum_two_inv_pow_length_le_of_cylinder_subset`, `isPredictor_solomonoffPredictor`).
- **Theorem 12 (Levin)** (`isIncrementablePredictor_iff_isSolomonoffPredictor`): a total function
  `p : List Bool → ℝ` is an incrementable predictor iff it is a Solomonoff predictor.
- **Corollary of Theorem 12** (`isOptimalUniversalPredictor_of_isUniversalProcess`): if `f` is a
  universal process, then `solomonoffPredictor f` is an optimal universal predictor.

## Source correspondence

- `main.tex`:
  - Processes and Solomonoff predictors (`main.tex:1607-1630`)
  - Theorem 12 (`main.tex:1652-1687`, `Fig. 1` at `main.tex:1691-1716`)
  - Universal processes and Corollary (`main.tex:1719-1735`)
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology
open scoped ENNReal

/-! ### Basic Properties of Solomonoff Predictors -/

/-- For any partial function `f` and target word `y`, `{x | IsProcessEncoding f x y}` is
prefix-free. -/
lemma isPrefixFree_isProcessEncoding (f : List Bool →. List Bool) (y : List Bool) :
    InformationTheory.IsPrefixFree {x : List Bool | IsProcessEncoding f x y} := by
  intro x₁ hx₁ x₂ hx₂ hpref; by_contra hne
  exact (isProcessEncoding_iff.mp hx₂).2 x₁ hpref hne (isProcessEncoding_iff.mp hx₁).1

/-- Every Solomonoff predictor takes nonnegative values. -/
lemma solomonoffPredictor_nonneg (f : List Bool →. List Bool) (y : List Bool) :
    0 ≤ solomonoffPredictor f y :=
  solomonoffPredictor_def f y ▸ tsum_nonneg fun _ ↦ by positivity

/-- Every Solomonoff predictor takes values at most `1` (by Kraft's inequality). -/
lemma solomonoffPredictor_le_one (f : List Bool →. List Bool) (y : List Bool) :
    solomonoffPredictor f y ≤ 1 :=
  solomonoffPredictor_def f y ▸
    (isPrefixFree_isProcessEncoding f y).tsum_two_inv_pow_length_le_one

/-- Cylinder-inclusion Kraft comparison: if `A, B : Set (List Bool)` are prefix-free and every
word in `A` extends some word in `B`, then the Kraft sum over `A` is at most that over `B`. -/
lemma tsum_two_inv_pow_length_le_of_cylinder_subset {A B : Set (List Bool)}
    (hA : InformationTheory.IsPrefixFree A) (hB : InformationTheory.IsPrefixFree B)
    (hsub : ∀ a ∈ A, ∃ b ∈ B, b <+: a) :
    (∑' a : A, (2 : ℝ)⁻¹ ^ a.1.length) ≤ ∑' b : B, (2 : ℝ)⁻¹ ^ b.1.length := by
  have hcyl : (⋃ a ∈ A, PiNat.wordCylinder a) ⊆ ⋃ b ∈ B, PiNat.wordCylinder b := fun z hz ↦ by
    rcases Set.mem_iUnion₂.mp hz with ⟨a, ha, hza⟩; obtain ⟨b, hb, hba⟩ := hsub a ha
    exact Set.mem_iUnion₂.mpr ⟨b, hb, hba.wordCylinder_subset hza⟩
  have hm := MeasureTheory.measure_mono (μ := Computability.fairCoinMeasure) hcyl
  rw [Computability.fairCoinMeasure_biUnion_of_isPrefixFree hA,
    Computability.fairCoinMeasure_biUnion_of_isPrefixFree hB] at hm
  have hB_ne : (∑' b : B, (2 : ℝ≥0∞)⁻¹ ^ b.1.length) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hB.tsum_ennreal_two_inv_pow_length_le_one
  have hconv (S : Set (List Bool)) :
      (∑' s : S, (2 : ℝ≥0∞)⁻¹ ^ s.1.length).toReal = ∑' s : S, (2 : ℝ)⁻¹ ^ s.1.length := by
    rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)]
    exact tsum_congr fun s ↦ by rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  simpa only [hconv] using ENNReal.toReal_mono hB_ne hm

private lemma not_prefix_both_children {y u : List Bool}
    (h0 : y ++ [false] <+: u) (h1 : y ++ [true] <+: u) : False := by
  rcases h0 with ⟨t0, ht0⟩; rcases h1 with ⟨t1, ht1⟩; rw [List.append_assoc] at ht0 ht1
  have hbit := congr_arg (fun l : List Bool ↦ l[y.length]?) ht0; rw [← ht1] at hbit; simp at hbit

/-- For any process `f`, `solomonoffPredictor f` is a predictor (`main.tex:1656-1659`). -/
lemma isPredictor_solomonoffPredictor {f : List Bool →. List Bool} (hf : IsProcess f) :
    IsPredictor (solomonoffPredictor f) := by
  refine isPredictor_iff.mpr
    ⟨fun y ↦ ⟨solomonoffPredictor_nonneg f y, solomonoffPredictor_le_one f y⟩, fun y ↦ ?_⟩
  let E0 : Set (List Bool) := {x | IsProcessEncoding f x (y ++ [false])}
  let E1 : Set (List Bool) := {x | IsProcessEncoding f x (y ++ [true])}
  have hE0 := isPrefixFree_isProcessEncoding f (y ++ [false])
  have hE1 := isPrefixFree_isProcessEncoding f (y ++ [true])
  have hdisj : Disjoint E0 E1 := Set.disjoint_left.mpr fun x hx0 hx1 ↦ by
    obtain ⟨u0, hu0, hp0⟩ := (isProcessEncoding_iff.mp hx0).1
    obtain ⟨u1, hu1, hp1⟩ := (isProcessEncoding_iff.mp hx1).1
    exact not_prefix_both_children hp0 (Part.mem_unique hu0 hu1 ▸ hp1)
  have hcross {x1 x2 : List Bool} (h1 : IsProcessEncoding f x1 (y ++ [false]))
      (h2 : IsProcessEncoding f x2 (y ++ [true])) : ¬ x1 <+: x2 ∧ ¬ x2 <+: x1 := by
    obtain ⟨u1, hu1, hp1⟩ := (isProcessEncoding_iff.mp h1).1
    obtain ⟨u2, hu2, hp2⟩ := (isProcessEncoding_iff.mp h2).1
    exact ⟨fun ⟨_, ht⟩ ↦ not_prefix_both_children
        (hp1.trans ((isProcess_iff.mp hf).2 _ _ _ _ hu1 (ht ▸ hu2))) hp2,
      fun ⟨_, ht⟩ ↦ not_prefix_both_children hp1
        (hp2.trans ((isProcess_iff.mp hf).2 _ _ _ _ hu2 (ht ▸ hu1)))⟩
  have hunion_pf : InformationTheory.IsPrefixFree (E0 ∪ E1) := fun x1 hx1 x2 hx2 hpref ↦ by
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    exacts [hE0 x1 h1 x2 h2 hpref, absurd hpref (hcross h1 h2).1,
      absurd hpref (hcross h2 h1).2, hE1 x1 h1 x2 h2 hpref]
  have hsub : ∀ a ∈ E0 ∪ E1, ∃ b ∈ {x | IsProcessEncoding f x y}, b <+: a := fun a ha ↦ by
    have haS : a ∈ {w | ∃ u ∈ f w, y <+: u} := by
      rcases ha with ha | ha <;> obtain ⟨u, hu, hp⟩ := (isProcessEncoding_iff.mp ha).1
      exacts [⟨u, hu, (List.prefix_append y [false]).trans hp⟩,
        ⟨u, hu, (List.prefix_append y [true]).trans hp⟩]
    obtain ⟨b, hb, hba⟩ := Computability.exists_mem_minimalPrefixes_isPrefix haS
    exact ⟨b, isProcessEncoding_iff.mpr ⟨hb.1, fun x' hx' hne hS' ↦ hne (hb.2 x' hS' hx')⟩, hba⟩
  have htsum_union := (Summable.tsum_union_of_disjoint
    (f := fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length) hdisj
    hE0.summable_two_inv_pow_length hE1.summable_two_inv_pow_length).symm
  rw [solomonoffPredictor_def, solomonoffPredictor_def, solomonoffPredictor_def]
  change (∑' x : E0, (2 : ℝ)⁻¹ ^ x.1.length) + (∑' x : E1, (2 : ℝ)⁻¹ ^ x.1.length) ≤
    ∑' x : {x | IsProcessEncoding f x y}, (2 : ℝ)⁻¹ ^ x.1.length
  rw [htsum_union]
  exact tsum_two_inv_pow_length_le_of_cylinder_subset hunion_pf
    (isPrefixFree_isProcessEncoding f y) hsub

/-! ### Reusable `Primrec` and `Computable` Combinators -/

private lemma list_sum_toFinset {α β : Type*} [DecidableEq β] [AddCommMonoid α]
    {l : List β} (hl : l.Nodup) (f : β → α) : ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp hl.1), List.map_cons,
      List.sum_cons, ih hl.2]

private lemma primrec_pow2 : Primrec fun n : ℕ ↦ 2 ^ n :=
  (Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun n ↦ by
    induction n <;> simp [Nat.pow_succ, *]

private lemma primrecRel_isPrefix_bool : PrimrecRel (fun a b : List Bool ↦ a <+: b) :=
  ((Primrec.eq.comp Primrec.fst (Primrec.list_take.comp
    (Primrec.list_length.comp Primrec.fst) Primrec.snd)).of_eq
    fun _ ↦ List.prefix_iff_eq_take.symm).primrecRel

private lemma computable_list_foldl {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a) := by
  have hstep : Computable₂ fun (a : α) (q : ℕ × σ) ↦
      Option.elim (f a)[q.1]? q.2 fun b ↦ h a (q.2, b) := Computable₂.mk <|
    (Computable.option_casesOn ((Primrec.list_getElem? (α := β)).to_comp.comp
        (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd) (Computable₂.mk <| hh.comp
        (Computable.fst.comp Computable.fst)
        ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))).of_eq
      fun p ↦ by cases (f p.1)[p.2.1]? <;> rfl
  refine (Computable.nat_rec (Primrec.list_length.to_comp.comp hf) hg hstep).of_eq fun a ↦ ?_
  suffices ∀ k, @Nat.rec (fun _ ↦ σ) (g a)
      (fun i acc ↦ Option.elim (f a)[i]? acc fun b ↦ h a (acc, b)) k =
      ((f a).take k).foldl (fun s b ↦ h a (s, b)) (g a) by simpa using this (f a).length
  intro k; induction k with | zero => rfl | succ i ih =>
    dsimp only; rw [ih]; by_cases hi : i < (f a).length
    · rw [List.getElem?_eq_getElem hi, List.take_succ_eq_append_getElem hi, List.foldl_append]
      rfl
    · have hle := not_lt.mp hi; rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ i))]; rfl

private lemma list_foldl_add_rat (acc : ℚ) (l : List ℚ) : l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc <;> simp [*, add_assoc]

private lemma computable_rat_list_sum : Computable fun l : List ℚ ↦ l.sum :=
  (computable_list_foldl Computable.id (Computable.const (0 : ℚ))
    (Computability.computable_rat_add.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂).of_eq
    fun l ↦ by dsimp only [id_eq]; rw [list_foldl_add_rat, zero_add]

private lemma computable_ite_rat_le {α σ : Type*} [Primcodable α] [Primcodable σ]
    {a b : α → ℚ} {t e : α → σ} (ha : Computable a) (hb : Computable b)
    (ht : Computable t) (he : Computable e) :
    Computable fun x ↦ if a x ≤ b x then t x else e x := by
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp Computability.computablePred_rat_le
  have hiff (x : α) : f (a x, b x) = true ↔ a x ≤ b x :=
    (by simpa using congr_fun hfeq (a x, b x) : _ ↔ f (a x, b x) = true).symm
  exact (Computable.cond (hf.comp (ha.pair hb)) ht he).of_eq
    fun x ↦ by simp [Bool.cond_eq_ite, hiff]

private lemma computable_rat_max : Computable₂ (Max.max : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (computable_ite_rat_le Computable.fst Computable.snd Computable.snd
    Computable.fst).of_eq fun p ↦ by by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

/-! ### Theorem 12 (Backward): Every Solomonoff Predictor is Incrementable -/

private def stageOut (c : Nat.Partrec.Code) (n : ℕ) (x : List Bool) : Option (List Bool) :=
  if Computability.binaryWordEquiv.symm x < n then
    (Nat.Partrec.Code.evaln n c (Computability.binaryWordEquiv.symm x)).map
      Computability.binaryWordEquiv
  else none

private def stageHasPrefix (c : Nat.Partrec.Code) (n : ℕ) (y x : List Bool) : Bool :=
  match stageOut c n x with | none => false | some u => decide (y <+: u)

private def stageIsEnc (c : Nat.Partrec.Code) (n : ℕ) (y x : List Bool) : Bool :=
  stageHasPrefix c n y x && !(List.range x.length).any fun i ↦ stageHasPrefix c n y (x.take i)

private def stageEncList (c : Nat.Partrec.Code) (n : ℕ) (y : List Bool) : List (List Bool) :=
  ((List.range n).map Computability.binaryWordEquiv).filter (stageIsEnc c n y)

private def stageApproxRaw (c : Nat.Partrec.Code) (y : List Bool) (n : ℕ) : ℚ :=
  ((stageEncList c n y).map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum

private lemma stageApproxRaw_nonneg (c : Nat.Partrec.Code) (y : List Bool) (n : ℕ) :
    0 ≤ stageApproxRaw c y n :=
  List.sum_nonneg fun _ h ↦ by rcases List.mem_map.mp h with ⟨_, _, rfl⟩; positivity

private lemma stageOut_sound {f : List Bool →. List Bool} {c : Nat.Partrec.Code}
    (hc : ∀ k, (f (Computability.binaryWordEquiv k)).map Computability.binaryWordEquiv.symm =
      c.eval k) {n : ℕ} {x u : List Bool} (h : stageOut c n x = some u) : u ∈ f x := by
  simp only [stageOut] at h; split_ifs at h
  simp only [Option.map_eq_some_iff] at h; obtain ⟨m, hm, rfl⟩ := h
  have hev := Nat.Partrec.Code.evaln_sound hm; rw [← hc _, Equiv.apply_symm_apply] at hev
  obtain ⟨u', hu', hsym⟩ := (Part.mem_map_iff _).mp hev
  obtain rfl : u' = Computability.binaryWordEquiv m := by
    simpa using congr_arg Computability.binaryWordEquiv hsym
  exact hu'

private lemma stageOut_complete {f : List Bool →. List Bool} {c : Nat.Partrec.Code}
    (hc : ∀ k, (f (Computability.binaryWordEquiv k)).map Computability.binaryWordEquiv.symm =
      c.eval k) {x u : List Bool} (hu : u ∈ f x) : ∃ N, ∀ n ≥ N, stageOut c n x = some u := by
  have hev : Computability.binaryWordEquiv.symm u ∈
      c.eval (Computability.binaryWordEquiv.symm x) := by
    rw [← hc _, Equiv.apply_symm_apply]; exact (Part.mem_map_iff _).mpr ⟨u, hu, rfl⟩
  obtain ⟨N0, hN0⟩ := Nat.Partrec.Code.evaln_complete.mp hev
  refine ⟨max N0 (Computability.binaryWordEquiv.symm x + 1), fun n hn ↦ ?_⟩
  have hm := Nat.Partrec.Code.evaln_mono ((le_max_left _ _).trans hn) hN0
  rw [Option.mem_def] at hm
  simp [stageOut, lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn), hm]

private lemma stageEncList_isPrefixFree (c : Nat.Partrec.Code) (n : ℕ) (y : List Bool) :
    InformationTheory.IsPrefixFree {x : List Bool | x ∈ stageEncList c n y} := by
  intro x1 hx1 x2 hx2 ⟨t, ht⟩; by_contra hne
  simp only [Set.mem_ofPred_eq, stageEncList, List.mem_filter, stageIsEnc, Bool.and_eq_true,
    Bool.not_eq_true', List.any_eq_false] at hx1 hx2
  have hlt : x1.length < x2.length := by
    cases t with | nil => simp [← ht] at hne | cons _ _ => simp [← ht]
  have hf := hx2.2.2 x1.length (List.mem_range.mpr hlt)
  rw [← ht, List.take_left] at hf; simp [hx1.2.1] at hf

private lemma stageApproxRaw_cast_eq (c : Nat.Partrec.Code) (y : List Bool) (n : ℕ) :
    (stageApproxRaw c y n : ℝ) = ∑ x ∈ (stageEncList c n y).toFinset, (2 : ℝ)⁻¹ ^ x.length := by
  have hnd : (stageEncList c n y).Nodup :=
    (List.nodup_range.map Computability.binaryWordEquiv.injective).filter _
  rw [stageApproxRaw, Rat.cast_list_sum, List.map_map,
    show ((stageEncList c n y).map (Rat.cast ∘ fun x : List Bool ↦ (2 : ℚ)⁻¹ ^ x.length)) =
      (stageEncList c n y).map (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length) from
      List.map_congr_left fun x _ ↦ by simp,
    ← list_sum_toFinset hnd]

private lemma stageApproxRaw_le_solomonoff {f : List Bool →. List Bool} {c : Nat.Partrec.Code}
    (hc : ∀ k, (f (Computability.binaryWordEquiv k)).map Computability.binaryWordEquiv.symm =
      c.eval k) (y : List Bool) (n : ℕ) : (stageApproxRaw c y n : ℝ) ≤ solomonoffPredictor f y := by
  have hsub : ∀ a ∈ {x | x ∈ stageEncList c n y}, ∃ b ∈ {x | IsProcessEncoding f x y}, b <+: a :=
    fun a ha ↦ by
      simp only [Set.mem_ofPred_eq, stageEncList, List.mem_filter, stageIsEnc, Bool.and_eq_true,
        stageHasPrefix] at ha
      cases hout : stageOut c n a with
      | none => simp [hout] at ha
      | some u =>
        simp only [hout, decide_eq_true_eq] at ha
        obtain ⟨b, hb, hba⟩ := Computability.exists_mem_minimalPrefixes_isPrefix
          (S := {w : List Bool | ∃ v ∈ f w, y <+: v}) ⟨u, stageOut_sound hc hout, ha.2.1⟩
        exact ⟨b, isProcessEncoding_iff.mpr ⟨hb.1, fun x' hx' hne hS' ↦ hne (hb.2 x' hS' hx')⟩,
          hba⟩
  rw [stageApproxRaw_cast_eq, solomonoffPredictor_def,
    ← Finset.tsum_subtype' (stageEncList c n y).toFinset fun a : List Bool ↦ (2 : ℝ)⁻¹ ^ a.length]
  exact (tsum_congr_set_coe (fun a : List Bool ↦ (2 : ℝ)⁻¹ ^ a.length) (by ext; simp)).trans_le <|
    tsum_two_inv_pow_length_le_of_cylinder_subset
      (stageEncList_isPrefixFree c n y) (isPrefixFree_isProcessEncoding f y) hsub

private lemma primrec_stageOut (c : Nat.Partrec.Code) :
    Primrec fun nx : ℕ × List Bool ↦ stageOut c nx.1 nx.2 := by
  have hk : Primrec fun nx : ℕ × List Bool ↦ Computability.binaryWordEquiv.symm nx.2 :=
    Computability.primrec_binaryWordEquiv_symm.comp Primrec.snd
  have hmap := Primrec.option_map
    (Nat.Partrec.Code.primrec_evaln.comp ((Primrec.fst.pair (Primrec.const c)).pair hk))
    (Computability.primrec_binaryWordEquiv.comp Primrec.snd).to₂
  exact (Primrec.ite (Primrec.nat_lt.comp hk Primrec.fst) hmap (Primrec.const none)).of_eq
    fun _ ↦ rfl

private lemma primrec_stageHasPrefix (c : Nat.Partrec.Code) :
    Primrec fun nyx : (ℕ × List Bool) × List Bool ↦ stageHasPrefix c nyx.1.1 nyx.1.2 nyx.2 :=
  (Primrec.option_casesOn ((primrec_stageOut c).comp ((Primrec.fst.comp Primrec.fst).pair
      Primrec.snd)) (Primrec.const false) (Primrec₂.mk <| primrecRel_isPrefix_bool.decide.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).of_eq
    fun nyx ↦ by dsimp only [stageHasPrefix]; cases stageOut c nyx.1.1 nyx.2 <;> rfl

private lemma primrec_stageEncList (c : Nat.Partrec.Code) :
    Primrec fun yn : List Bool × ℕ ↦ stageEncList c yn.2 yn.1 := by
  have hhas := primrec_stageHasPrefix c
  have hR_any : PrimrecRel fun (i : ℕ) (nyx : (ℕ × List Bool) × List Bool) ↦
      stageHasPrefix c nyx.1.1 nyx.1.2 (nyx.2.take i) = true :=
    Primrec.primrecPred <| Primrec.eq.decide.comp
      (hhas.comp ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.list_take.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))) (Primrec.const true)
  have hany : PrimrecPred fun nyx : (ℕ × List Bool) × List Bool ↦
      ∃ i ∈ List.range nyx.2.length, stageHasPrefix c nyx.1.1 nyx.1.2 (nyx.2.take i) = true :=
    hR_any.exists_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      Primrec.id
  let sw : List Bool × List Bool × ℕ → (ℕ × List Bool) × List Bool := fun p ↦ ((p.2.2, p.2.1), p.1)
  have hsw : Primrec sw :=
    ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)).pair Primrec.fst
  have his : PrimrecRel fun (x : List Bool) (yn : List Bool × ℕ) ↦
      stageIsEnc c yn.2 yn.1 x = true :=
    ((Primrec.primrecPred (Primrec.eq.decide.comp (hhas.comp hsw) (Primrec.const true))).and
      (hany.comp hsw).not).primrecRel.of_eq fun _ _ ↦ by simp [sw, stageIsEnc, Bool.and_eq_true]
  exact (his.listFilter.comp (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Computability.primrec_binaryWordEquiv.comp Primrec.snd).to₂) Primrec.id).of_eq
    fun yn ↦ List.filter_congr fun x _ ↦ by cases h : stageIsEnc c yn.2 yn.1 x <;> simp [h]

private lemma computable_stageApproxRaw (c : Nat.Partrec.Code) :
    Computable fun yn : List Bool × ℕ ↦ stageApproxRaw c yn.1 yn.2 :=
  computable_rat_list_sum.comp ((Computable.list_map Computable.id
    ((Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      Primrec.list_length.to_comp).comp Computable.snd).to₂).comp
    (primrec_stageEncList c).to_comp)
attribute [local irreducible] stageOut stageHasPrefix stageIsEnc stageEncList stageApproxRaw

private def stageApproxMax (c : Nat.Partrec.Code) (y : List Bool) : ℕ → ℚ
  | 0 => stageApproxRaw c y 0
  | n + 1 => max (stageApproxMax c y n) (stageApproxRaw c y (n + 1))

private lemma computable_stageApproxMax (c : Nat.Partrec.Code) :
    Computable fun yn : List Bool × ℕ ↦ stageApproxMax c yn.1 yn.2 := by
  let f : List Bool × ℕ → ℕ → ℚ := fun yn k ↦ stageApproxRaw c yn.1 k
  have hf : Computable₂ f := Computable₂.mk <| (computable_stageApproxRaw c).comp
    ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hstep : Computable₂ fun (yn : List Bool × ℕ) (nk : ℕ × ℚ) ↦ max nk.2 (f yn (nk.1 + 1)) :=
    Computable₂.mk <| computable_rat_max.comp (Computable.snd.comp Computable.snd)
      (hf.comp Computable.fst (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec (α := List Bool × ℕ) (σ := ℚ)
    Computable.snd (hf.comp Computable.id (Computable.const 0)) hstep).of_eq fun ⟨y, n⟩ ↦ ?_
  suffices ∀ k m, Nat.rec (f (y, m) 0) (fun i acc ↦ max acc (f (y, m) (i + 1))) k =
      stageApproxMax c y k from this n n
  intro k m; induction k with | zero => rfl | succ i ih => dsimp only; rw [ih]; rfl
attribute [local irreducible] stageApproxMax

private lemma isIncrementablePredictor_solomonoffPredictor {f : List Bool →. List Bool}
    (hf : IsProcess f) : IsIncrementablePredictor (solomonoffPredictor f) := by
  refine isIncrementablePredictor_iff.mpr ⟨isPredictor_solomonoffPredictor hf, ?_⟩
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp <| Partrec.nat_iff.mp <|
    Partrec.map ((isProcess_iff.mp hf).1.comp Computability.computable_binaryWordEquiv)
      (Computability.computable_binaryWordEquiv_symm.comp Computable.snd).to₂
  have hc_eval : ∀ k,
      (f (Computability.binaryWordEquiv k)).map Computability.binaryWordEquiv.symm =
        c.eval k := fun k ↦ (congr_fun hc k).symm
  have hle_sol (y : List Bool) (n : ℕ) : (stageApproxMax c y n : ℝ) ≤ solomonoffPredictor f y := by
    induction n with
    | zero => simpa [stageApproxMax] using stageApproxRaw_le_solomonoff hc_eval y 0
    | succ n ih =>
      simp only [stageApproxMax, Rat.cast_max]
      exact max_le ih (stageApproxRaw_le_solomonoff hc_eval y (n + 1))
  have hmono : ∀ y, Monotone (stageApproxMax c y) :=
    fun y ↦ monotone_nat_of_le_succ fun k ↦ by simp [stageApproxMax]
  have hbnds (y : List Bool) (n : ℕ) : 0 ≤ stageApproxMax c y n ∧ stageApproxMax c y n ≤ 1 :=
    ⟨(stageApproxRaw_nonneg c y 0).trans
        (by simpa [stageApproxMax] using hmono y (Nat.zero_le n)),
      Rat.cast_le (K := ℝ).mp ((hle_sol y n).trans (by simpa using solomonoffPredictor_le_one f y))⟩
  refine isIncrementable_iff.mpr ⟨fun yn ↦ stageApproxMax c yn.1 yn.2,
    underlies_iff.mpr ⟨computable_stageApproxMax c, hbnds, hmono, fun y ↦ ?_⟩⟩
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨F, hF⟩ := (((solomonoffPredictor_def f y ▸
    (isPrefixFree_isProcessEncoding f y).summable_two_inv_pow_length.hasSum) :
    Tendsto (fun F : Finset {x : List Bool // IsProcessEncoding f x y} ↦
      ∑ x ∈ F, (2 : ℝ)⁻¹ ^ x.1.length) atTop (𝓝 (solomonoffPredictor f y))).eventually
    (lt_mem_nhds (sub_lt_self _ hε))).exists
  have hper (a : {x : List Bool // IsProcessEncoding f x y}) :
      ∃ N, ∀ n ≥ N, a.1 ∈ stageEncList c n y := by
    obtain ⟨u, hu, hyu⟩ := (isProcessEncoding_iff.mp a.2).1
    obtain ⟨N0, hN0⟩ := stageOut_complete hc_eval hu
    refine ⟨max N0 (Computability.binaryWordEquiv.symm a.1 + 1), fun n hn ↦ ?_⟩
    simp only [stageEncList, List.mem_filter, List.mem_map, List.mem_range, stageIsEnc,
      Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
    refine ⟨⟨_, lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hn),
        Equiv.apply_symm_apply _ _⟩,
      by simp [stageHasPrefix, hN0 n ((le_max_left _ _).trans hn), hyu], fun i hi ↦ ?_⟩
    simp only [stageHasPrefix]; cases hout : stageOut c n (a.1.take i) with
    | none => simp
    | some u' =>
      simp only [decide_eq_true_eq]; intro hyu'
      exact (isProcessEncoding_iff.mp a.2).2 (a.1.take i) (List.take_prefix i a.1)
        (fun h ↦ by have := congr_arg List.length h; simp only [List.length_take] at this; omega)
        ⟨u', stageOut_sound hc_eval hout, hyu'⟩
  choose Nx hNx using hper; refine ⟨F.sup Nx, fun n hn ↦ ?_⟩
  have hsub_fin : F.image Subtype.val ⊆ (stageEncList c n y).toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact List.mem_toFinset.mpr (hNx a n ((Finset.le_sup ha).trans hn))
  have hlow : ∑ a ∈ F, (2 : ℝ)⁻¹ ^ a.1.length ≤ (stageApproxMax c y n : ℝ) := by
    calc ∑ a ∈ F, (2 : ℝ)⁻¹ ^ a.1.length
        = ∑ x ∈ F.image Subtype.val, (2 : ℝ)⁻¹ ^ x.length :=
          (Finset.sum_image (f := fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length)
            fun _ _ _ _ h ↦ Subtype.ext h).symm
      _ ≤ (stageApproxRaw c y n : ℝ) := stageApproxRaw_cast_eq c y n ▸
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ by positivity
      _ ≤ (stageApproxMax c y n : ℝ) :=
          Rat.cast_le (K := ℝ).mpr (by cases n <;> simp [stageApproxMax])
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle_sol y n)), neg_sub]; linarith

/-! ### Theorem 12 (Forward): Dyadic Subadditive Approximation and Prefix-Tree Process -/

private def dyadTrunc (q : ℚ) (n : ℕ) : ℚ :=
  let m := q * (2 ^ n : ℚ)
  if 0 ≤ q then ((m.num.natAbs / m.den : ℕ) : ℚ) / (2 ^ n : ℚ) else 0

private lemma dyadTrunc_eq_ediv {q : ℚ} (hq : 0 ≤ q) (n : ℕ) : dyadTrunc q n =
    (((q * (2 ^ n : ℚ)).num / ((q * (2 ^ n : ℚ)).den : ℤ) : ℤ) : ℚ) / (2 ^ n : ℚ) := by
  dsimp only [dyadTrunc]; simp only [hq, ↓reduceIte]; set m := q * (2 ^ n : ℚ)
  have hnum : 0 ≤ m.num := Rat.num_nonneg.mpr (mul_nonneg hq (by positivity))
  rw [← Rat.intCast_natCast (m.num.natAbs / m.den), Int.natCast_ediv, Int.natAbs_of_nonneg hnum]

private lemma dyadTrunc_le {q : ℚ} (hq : 0 ≤ q) (n : ℕ) : dyadTrunc q n ≤ q := by
  rw [dyadTrunc_eq_ediv hq n, div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ n)]
  set m := q * (2 ^ n : ℚ)
  exact ((le_div_iff₀ (Nat.cast_pos.mpr m.den_pos : (0 : ℚ) < m.den)).mpr <| by
    exact_mod_cast Int.ediv_mul_le m.num (Nat.cast_pos.mpr m.den_pos).ne').trans_eq
    (Rat.num_div_den m)

private lemma sub_two_inv_pow_lt_dyadTrunc {q : ℚ} (hq : 0 ≤ q) (n : ℕ) :
    q - (2 : ℚ)⁻¹ ^ n < dyadTrunc q n := by
  rw [dyadTrunc_eq_ediv hq n]; set m := q * (2 ^ n : ℚ)
  have hm_lt : m < ((m.num / (m.den : ℤ) : ℤ) : ℚ) + 1 := by
    conv_lhs => rw [← Rat.num_div_den m]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr m.den_pos : (0 : ℚ) < m.den)]; exact_mod_cast
      (by have := Int.emod_lt_of_pos m.num (Nat.cast_pos.mpr m.den_pos)
          have := Int.mul_ediv_add_emod m.num (m.den : ℤ); linarith :
        m.num < ((m.num / (m.den : ℤ)) + 1) * (m.den : ℤ))
  have hdiv_lt : q < (((m.num / (m.den : ℤ) : ℤ) : ℚ) + 1) / (2 ^ n : ℚ) :=
    (lt_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ n)).mpr hm_lt
  rw [add_div, one_div, ← inv_pow] at hdiv_lt; linarith

private lemma nat_div_pow_two_le_dyadTrunc {m : ℕ} {q : ℚ} {n : ℕ}
    (hq : 0 ≤ q) (hle : (m : ℚ) / (2 ^ n : ℚ) ≤ q) : (m : ℚ) / (2 ^ n : ℚ) ≤ dyadTrunc q n := by
  rw [dyadTrunc_eq_ediv hq n]; have hpow : (0 : ℚ) < 2 ^ n := by positivity
  refine div_le_div_of_nonneg_right ?_ hpow.le; set r := q * (2 ^ n : ℚ)
  have hle_num : (m : ℤ) * (r.den : ℤ) ≤ r.num := Int.cast_le (R := ℚ).mp <| by
    push_cast; rw [← le_div_iff₀ (Nat.cast_pos.mpr r.den_pos : (0 : ℚ) < r.den),
      Rat.num_div_den]; exact (div_le_iff₀ hpow).mp hle
  exact_mod_cast Int.le_ediv_of_mul_le (Nat.cast_pos.mpr r.den_pos) hle_num

private lemma computable_dyadTrunc {g : List Bool × ℕ → ℚ} (hg : Computable g) :
    Computable fun xn : List Bool × ℕ ↦ dyadTrunc (g xn) xn.2 := by
  have hpow2 : Computable fun xn : List Bool × ℕ ↦ (2 : ℚ) ^ xn.2 :=
    Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)) Computable.snd
  have hdiv := Computability.computable_rat_ofNat.comp <| Primrec.nat_div.to_comp.comp
    (Computability.primrec_int_natAbs.to_comp.comp Computability.computable_rat_num)
    Computability.computable_rat_den
  exact (computable_ite_rat_le (Computable.const (0 : ℚ)) hg
    (Computability.computable_rat_div.comp (hdiv.comp (Computability.computable_rat_mul.comp hg
      hpow2)) hpow2) (Computable.const (0 : ℚ))).of_eq fun _ ↦ rfl

private def dyadSubadd (h : List Bool × ℕ → ℚ) (y : List Bool) (n : ℕ) : ℚ :=
  if y.length < n then dyadTrunc (h (y, n)) n else 0

private lemma computable_dyadSubadd {h : List Bool × ℕ → ℚ} (hh : Computable h) :
    Computable fun yn : List Bool × ℕ ↦ dyadSubadd h yn.1 yn.2 :=
  (Computable.cond (Primrec.nat_lt.decide.comp (Primrec.list_length.comp Primrec.fst)
    Primrec.snd).to_comp (computable_dyadTrunc hh) (Computable.const (0 : ℚ))).of_eq
    fun ⟨y, n⟩ ↦ by by_cases hyn : y.length < n <;> simp [dyadSubadd, hyn]

private lemma dyadSubadd_isIntMultiple {h : List Bool × ℕ → ℚ} (hh0 : ∀ y n, 0 ≤ h (y, n))
    (y : List Bool) (n : ℕ) : ∃ m : ℕ, dyadSubadd h y n = (m : ℚ) / (2 ^ n : ℚ) := by
  by_cases hyn : y.length < n
  · exact ⟨(h (y, n) * (2 ^ n : ℚ)).num.natAbs / (h (y, n) * (2 ^ n : ℚ)).den,
      by simp [dyadSubadd, dyadTrunc, hyn, hh0 y n]⟩
  · exact ⟨0, by simp [dyadSubadd, hyn]⟩

private lemma dyadSubadd_bounds {h : List Bool × ℕ → ℚ}
    (hh_bnds : ∀ y n, 0 ≤ h (y, n) ∧ h (y, n) ≤ 1) (y : List Bool) (n : ℕ) :
    0 ≤ dyadSubadd h y n ∧ dyadSubadd h y n ≤ 1 := by
  by_cases hyn : y.length < n
  · simp only [dyadSubadd, hyn, ↓reduceIte]
    exact ⟨by dsimp [dyadTrunc]; split_ifs <;> positivity,
      (dyadTrunc_le (hh_bnds y n).1 n).trans (hh_bnds y n).2⟩
  · simp [dyadSubadd, hyn]

private lemma dyadSubadd_mono {h : List Bool × ℕ → ℚ}
    (hh0 : ∀ y n, 0 ≤ h (y, n)) (hh_mono : ∀ y, Monotone fun n ↦ h (y, n)) (y : List Bool) :
    Monotone (dyadSubadd h y) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  by_cases hyn : y.length < n
  · obtain ⟨m, hm⟩ := dyadSubadd_isIntMultiple hh0 y n
    have hm_eq : dyadSubadd h y n = ((2 * m : ℕ) : ℚ) / (2 ^ (n + 1) : ℚ) := by
      rw [hm, Nat.cast_mul, Nat.cast_ofNat, pow_succ]; ring
    have hle : ((2 * m : ℕ) : ℚ) / (2 ^ (n + 1) : ℚ) ≤ h (y, n + 1) := by
      rw [← hm_eq]; simp only [dyadSubadd, hyn, ↓reduceIte]
      exact (dyadTrunc_le (hh0 y n) n).trans (hh_mono y (Nat.le_succ n))
    rw [hm_eq]; simp only [dyadSubadd, lt_trans hyn (Nat.lt_succ_self n), ↓reduceIte]
    exact nat_div_pow_two_le_dyadTrunc (hh0 y (n + 1)) hle
  · simp only [dyadSubadd, hyn, ↓reduceIte]; split_ifs
    · dsimp [dyadTrunc]; split_ifs <;> positivity
    · exact le_rfl

private lemma dyadSubadd_children_sum_le {h : List Bool × ℕ → ℚ} (hh0 : ∀ y n, 0 ≤ h (y, n))
    (hh_sub : ∀ y n, h (y ++ [false], n) + h (y ++ [true], n) ≤ h (y, n))
    (y : List Bool) (n : ℕ) :
    dyadSubadd h (y ++ [false]) n + dyadSubadd h (y ++ [true]) n ≤ dyadSubadd h y n := by
  by_cases hyn : y.length + 1 < n
  · obtain ⟨m0, hm0⟩ := dyadSubadd_isIntMultiple hh0 (y ++ [false]) n
    obtain ⟨m1, hm1⟩ := dyadSubadd_isIntMultiple hh0 (y ++ [true]) n
    have hsum_eq : dyadSubadd h (y ++ [false]) n + dyadSubadd h (y ++ [true]) n =
        ((m0 + m1 : ℕ) : ℚ) / (2 ^ n : ℚ) := by rw [hm0, hm1, Nat.cast_add, add_div]
    have hle : ((m0 + m1 : ℕ) : ℚ) / (2 ^ n : ℚ) ≤ h (y, n) := by
      rw [← hsum_eq]; simp only [dyadSubadd, List.length_append, List.length_singleton, hyn,
        ↓reduceIte]
      exact (add_le_add (dyadTrunc_le (hh0 _ _) _) (dyadTrunc_le (hh0 _ _) _)).trans (hh_sub y n)
    rw [hsum_eq]; simp only [dyadSubadd, show y.length < n by omega, ↓reduceIte]
    exact nat_div_pow_two_le_dyadTrunc (hh0 y n) hle
  · simp only [dyadSubadd, List.length_append, List.length_singleton, hyn, ↓reduceIte, add_zero]
    split_ifs
    · dsimp [dyadTrunc]; split_ifs <;> positivity
    · exact le_rfl

private lemma dyadSubadd_tendsto_of_underlies {h : List Bool × ℕ → ℚ} {p : List Bool → ℝ}
    (hh : Underlies h p) (y : List Bool) :
    Tendsto (fun n : ℕ ↦ (dyadSubadd h y n : ℝ)) atTop (𝓝 (p y)) := by
  obtain ⟨_, hh_bnds, hh_mono, hh_tend⟩ := underlies_iff.mp hh
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ :=
    ((hh_tend y).eventually (lt_mem_nhds (sub_lt_self (p y) (half_pos hε)))).exists
  obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨max (max N₁ N₂) (y.length + 1), fun n hn ↦ ?_⟩
  have hyn : y.length < n := by omega
  have h1 : p y - ε / 2 < (h (y, n) : ℝ) :=
    hN₁.trans_le (Rat.cast_le (K := ℝ).mpr (hh_mono y (by omega)))
  have h2 : ((2 : ℚ)⁻¹ ^ n : ℝ) < ε / 2 := by
    simpa using (pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num) (by omega : N₂ ≤ n)).trans_lt hN₂
  have h3 : (h (y, n) : ℝ) - ((2 : ℚ)⁻¹ ^ n : ℝ) < (dyadSubadd h y n : ℝ) := by
    simp only [dyadSubadd, hyn, ↓reduceIte]
    exact_mod_cast sub_two_inv_pow_lt_dyadTrunc (hh_bnds y n).1 n
  have hle0 : (dyadSubadd h y n : ℝ) ≤ (h (y, n) : ℝ) := Rat.cast_le.mpr <| by
    simp only [dyadSubadd, hyn, ↓reduceIte]; exact dyadTrunc_le (hh_bnds y n).1 n
  have hup : (dyadSubadd h y n : ℝ) ≤ p y := hle0.trans (ge_of_tendsto (hh_tend y)
    (eventually_atTop.mpr ⟨n, fun _ hm ↦ Rat.cast_le.mpr (hh_mono y hm)⟩))
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hup), neg_sub]; linarith
attribute [local irreducible] dyadTrunc dyadSubadd

private lemma card_sdiff_prefix_filter {A B : List (List Bool)} {l : ℕ}
    (hA_len : ∀ a ∈ A, a.length ≤ l) (hA_pf : InformationTheory.IsPrefixFree {a | a ∈ A})
    (hB_len : ∀ b ∈ B, b.length ≤ l) (hB_pf : InformationTheory.IsPrefixFree {b | b ∈ B})
    (hB_sub : ∀ b ∈ B, ∃ a ∈ A, a <+: b) :
    ((Computability.wordsOfLength l).filter
      (fun w ↦ A.any (fun a ↦ decide (a <+: w)) && !B.any (fun b ↦ decide (b <+: w)))).length =
      (∑ a ∈ A.toFinset, 2 ^ (l - a.length)) - ∑ b ∈ B.toFinset, 2 ^ (l - b.length) := by
  have hcard (S : List (List Bool)) (hS_len : ∀ s ∈ S, s.length ≤ l)
      (hS_pf : InformationTheory.IsPrefixFree {s | s ∈ S}) :
      (Computability.coveredWordsOfLength S l).length = ∑ s ∈ S.toFinset, 2 ^ (l - s.length) := by
    have hm := Computability.fairCoinMeasure_biUnion_eq_coveredWordsOfLength hS_len
    rw [show (⋃ s ∈ S, PiNat.wordCylinder s) = ⋃ s ∈ {s | s ∈ S}, PiNat.wordCylinder s from rfl,
      Computability.fairCoinMeasure_biUnion_of_isPrefixFree hS_pf,
      tsum_congr_set_coe (fun s : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ s.length)
        (by ext; simp : {s | s ∈ S} = (S.toFinset : Set (List Bool))),
      Finset.tsum_subtype' S.toFinset fun s : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ s.length] at hm
    have hsum : ((∑ s ∈ S.toFinset, 2 ^ (l - s.length) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ l =
        ∑ s ∈ S.toFinset, (2 : ℝ≥0∞)⁻¹ ^ s.length := by
      rw [Nat.cast_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Nat.cast_pow, Nat.cast_ofNat]; nth_rw 2 [show l = (l - s.length) + s.length from
        (Nat.sub_add_cancel (hS_len s (List.mem_toFinset.mp hs))).symm]
      rw [pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
        one_pow, one_mul]
    exact_mod_cast ((ENNReal.mul_left_inj (pow_ne_zero l (ENNReal.inv_ne_zero.mpr
      ENNReal.ofNat_ne_top)) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))).mp
      (hsum.trans hm)).symm
  have hsub : (Computability.coveredWordsOfLength B l).toFinset ⊆
      (Computability.coveredWordsOfLength A l).toFinset := fun w hw ↦ by
    simp only [List.mem_toFinset, Computability.mem_coveredWordsOfLength_iff] at hw ⊢
    obtain ⟨hwl, b, hb, hbw⟩ := hw; obtain ⟨a, ha, hab⟩ := hB_sub b hb
    exact ⟨hwl, a, ha, hab.trans hbw⟩
  have hsdiff : ((Computability.wordsOfLength l).filter
      (fun w ↦ A.any (fun a ↦ decide (a <+: w)) && !B.any (fun b ↦ decide (b <+: w)))).toFinset =
      (Computability.coveredWordsOfLength A l).toFinset \
        (Computability.coveredWordsOfLength B l).toFinset := by
    ext w; simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true', Computability.mem_coveredWordsOfLength_iff,
        Computability.mem_wordsOfLength,
      List.any_eq_true, List.any_eq_false, decide_eq_true_eq]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun ⟨_, b, hb, hbw⟩ ↦ h3 b hb hbw⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun b hb hbw ↦ h3 ⟨h1, b, hb, hbw⟩⟩⟩
  rw [← List.toFinset_card_of_nodup ((Computability.nodup_wordsOfLength l).filter _), hsdiff,
    Finset.card_sdiff_of_subset hsub,
    List.toFinset_card_of_nodup (Computability.nodup_coveredWordsOfLength _ l),
    List.toFinset_card_of_nodup (Computability.nodup_coveredWordsOfLength _ l),
    hcard A hA_len hA_pf, hcard B hB_len hB_pf]

private def dyadNum (d : List Bool × ℕ → ℚ) (y : List Bool) (n : ℕ) : ℕ :=
  (d (y, n) * (2 ^ n : ℚ)).num.natAbs

private lemma eq_dyadNum_div {d : List Bool × ℕ → ℚ} {y : List Bool} {n m : ℕ}
    (hm : d (y, n) = (m : ℚ) / (2 ^ n : ℚ)) :
    dyadNum d y n = m ∧ d (y, n) = (dyadNum d y n : ℚ) / (2 ^ n : ℚ) := by
  have hnum : dyadNum d y n = m := by
    simp [dyadNum, hm, div_mul_cancel₀ _ (by positivity : (2 ^ n : ℚ) ≠ 0)]
  exact ⟨hnum, hnum ▸ hm⟩

private lemma computable_dyadNum {d : List Bool × ℕ → ℚ} (hd : Computable d) :
    Computable fun yn : List Bool × ℕ ↦ dyadNum d yn.1 yn.2 :=
  Computability.primrec_int_natAbs.to_comp.comp <| Computability.computable_rat_num.comp <|
    Computability.computable_rat_mul.comp hd
      (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)) Computable.snd)
attribute [local irreducible] dyadNum

private def stageNodes (n : ℕ) : List (List Bool) :=
  (List.range n).flatMap Computability.wordsOfLength

private lemma mem_stageNodes_iff {n : ℕ} {y : List Bool} : y ∈ stageNodes n ↔ y.length < n := by
  simp only [stageNodes, List.mem_flatMap, List.mem_range, Computability.mem_wordsOfLength]
  exact ⟨fun ⟨k, hk, hl⟩ ↦ hl ▸ hk, fun hy ↦ ⟨y.length, hy, rfl⟩⟩

private lemma stageNodes_nodup (n : ℕ) : (stageNodes n).Nodup := by
  rw [stageNodes, List.nodup_flatMap]
  refine ⟨fun k _ ↦ Computability.nodup_wordsOfLength k, ?_⟩
  rw [List.pairwise_iff_forall_sublist]; intro k1 k2 hsub
  have hne : k1 ≠ k2 := fun heq ↦ by simpa [heq] using (List.nodup_range (n := n)).sublist hsub
  exact List.disjoint_left.mpr fun y h1 h2 ↦ hne
    ((Computability.mem_wordsOfLength.mp h1).symm.trans (Computability.mem_wordsOfLength.mp h2))

private lemma stageNodes_pairwise_length (n : ℕ) :
    (stageNodes n).Pairwise fun u v ↦ u.length ≤ v.length := by
  rw [stageNodes, List.pairwise_flatMap]
  refine ⟨fun k _ ↦ List.pairwise_of_forall_mem_list fun a ha b hb ↦ by
      rw [Computability.mem_wordsOfLength.mp ha, Computability.mem_wordsOfLength.mp hb],
    List.pairwise_lt_range.imp fun hlt u hu v hv ↦ by
      rw [Computability.mem_wordsOfLength.mp hu, Computability.mem_wordsOfLength.mp hv]; omega⟩

private lemma primrec_stageNodes : Primrec stageNodes := Primrec.list_flatMap Primrec.list_range
  (Computability.primrec_wordsOfLength.comp Primrec.snd).to₂

private def parentNodes (cur : List (List Bool × List Bool)) (y : List Bool) : List (List Bool) :=
  if y = [] then [[]] else (cur.filter fun p ↦ decide (p.2 = y.dropLast)).map Prod.fst

private def childNodes (cur : List (List Bool × List Bool)) (y : List Bool) : List (List Bool) :=
  if y = [] then (cur.filter fun p ↦ decide (p.2 = [])).map Prod.fst
  else (cur.filter fun p ↦
    decide (p.2 = y.dropLast ++ [false] || p.2 = y.dropLast ++ [true])).map Prod.fst

private def freeNodesFor (cur : List (List Bool × List Bool)) (y : List Bool) (l : ℕ) :
    List (List Bool) :=
  (Computability.wordsOfLength l).filter fun w ↦
    (parentNodes cur y).any (fun x' ↦ decide (x' <+: w)) &&
      !(childNodes cur y).any fun c ↦ decide (c <+: w)

private lemma mem_freeNodesFor_iff {cur : List (List Bool × List Bool)} {y : List Bool} {l : ℕ}
    {w : List Bool} : w ∈ freeNodesFor cur y l ↔ w.length = l ∧
      (∃ x' ∈ parentNodes cur y, x' <+: w) ∧ ∀ c ∈ childNodes cur y, ¬ c <+: w := by
  simp [freeNodesFor]

private lemma primrec_dropLast : Primrec (List.dropLast : List Bool → List Bool) :=
  (Primrec.list_take.comp (Primrec.pred.comp Primrec.list_length) Primrec.id).of_eq fun _ ↦
    List.dropLast_eq_take.symm

private lemma primrec_parentNodes : Primrec₂ parentNodes := by
  have hR : PrimrecRel (fun (q : List Bool × List Bool) (yp : List Bool) ↦ q.2 = yp) :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).primrecRel
  have hfil : Primrec fun cy : List (List Bool × List Bool) × List Bool ↦
      (cy.1.filter fun q ↦ decide (q.2 = cy.2.dropLast)).map Prod.fst :=
    Primrec.list_map ((hR.listFilter.comp Primrec.fst (primrec_dropLast.comp Primrec.snd)).of_eq
      fun _ ↦ List.filter_congr fun _ _ ↦ by simp) (Primrec.fst.comp Primrec.snd).to₂
  exact Primrec₂.mk <| (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const []))
    (Primrec.const [[]]) hfil).of_eq fun ⟨_, _⟩ ↦ rfl

private lemma primrec_childNodes : Primrec₂ childNodes := by
  have hR0 : PrimrecRel (fun (q : List Bool × List Bool) (_ : Unit) ↦ q.2 = []) :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const [])).primrecRel
  have hnil : Primrec fun cy : List (List Bool × List Bool) × List Bool ↦
      (cy.1.filter fun q ↦ decide (q.2 = [])).map Prod.fst :=
    Primrec.list_map ((hR0.listFilter.comp Primrec.fst (Primrec.const ())).of_eq
      fun _ ↦ List.filter_congr fun _ _ ↦ by simp) (Primrec.fst.comp Primrec.snd).to₂
  have hR_ch : PrimrecRel (fun (q : List Bool × List Bool) (yp : List Bool) ↦
      q.2 = yp ++ [false] ∨ q.2 = yp ++ [true]) :=
    ((Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_concat.comp Primrec.snd (Primrec.const false))).or
      (Primrec.eq.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_concat.comp Primrec.snd (Primrec.const true)))).primrecRel
  have hne : Primrec fun cy : List (List Bool × List Bool) × List Bool ↦
      (cy.1.filter fun q ↦
        decide (q.2 = cy.2.dropLast ++ [false] || q.2 = cy.2.dropLast ++ [true])).map Prod.fst :=
    Primrec.list_map ((hR_ch.listFilter.comp Primrec.fst
      (primrec_dropLast.comp Primrec.snd)).of_eq fun _ ↦ List.filter_congr fun _ _ ↦ by
        simp [Bool.decide_or]) (Primrec.fst.comp Primrec.snd).to₂
  exact Primrec₂.mk <|
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const [])) hnil hne).of_eq fun ⟨_, _⟩ ↦ rfl

private lemma primrec_freeNodesFor :
    Primrec fun p : List (List Bool × List Bool) × List Bool × ℕ ↦
      freeNodesFor p.1 p.2.1 p.2.2 := by
  have hmem : PrimrecRel (fun (w : List Bool) (A : List (List Bool)) ↦ ∃ a ∈ A, a <+: w) :=
    (PrimrecRel.exists_mem_list primrecRel_isPrefix_bool).swap
  have hR : PrimrecRel (fun (w : List Bool) (pc : List (List Bool) × List (List Bool)) ↦
      (∃ x' ∈ pc.1, x' <+: w) ∧ ¬ ∃ c ∈ pc.2, c <+: w) :=
    (hmem.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).and
      (hmem.not.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact (hR.listFilter.comp (Computability.primrec_wordsOfLength.comp
    (Primrec.snd.comp Primrec.snd)) ((primrec_parentNodes.comp Primrec.fst
      (Primrec.fst.comp Primrec.snd)).pair
    (primrec_childNodes.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))).of_eq fun _ ↦
      List.filter_congr fun _ _ ↦ by rw [Bool.eq_iff_iff]; simp [Bool.and_eq_true, List.any_eq_true]

private def stageLevel (n : ℕ) (y : List Bool) : ℕ := n * n + y.length

private lemma n_le_stageLevel (n : ℕ) (y : List Bool) : n ≤ stageLevel n y := by
  rw [stageLevel]; rcases n with _ | k <;> [simp; exact (Nat.le_mul_self _).trans (by omega)]

private lemma prev_stageLevel_lt {n : ℕ} (hn : 1 ≤ n) {z y : List Bool} (hz : z.length < n - 1) :
    stageLevel (n - 1) z < stageLevel n y := by
  rw [stageLevel, stageLevel]; rcases n with _ | k; · omega
  · simp only [Nat.add_sub_cancel] at hz ⊢; nlinarith

private def allocStep (d : List Bool × ℕ → ℚ) (n : ℕ) (cur : List (List Bool × List Bool))
    (y : List Bool) : List (List Bool × List Bool) :=
  let prev := if n = 0 then 0 else dyadNum d y (n - 1) * 2
  let need := (dyadNum d y n - prev) * 2 ^ (stageLevel n y - n)
  cur ++ ((freeNodesFor cur y (stageLevel n y)).take need).map fun x ↦ (x, y)

private def allocLoop (d : List Bool × ℕ → ℚ) (n : ℕ)
    (ys : List (List Bool)) (cur : List (List Bool × List Bool)) : List (List Bool × List Bool) :=
  ys.foldl (allocStep d n) cur

private def stageAlloc (d : List Bool × ℕ → ℚ) : ℕ → List (List Bool × List Bool)
  | 0 => []
  | n + 1 => allocLoop d (n + 1) (stageNodes (n + 1)) (stageAlloc d n)

private lemma eq_of_prefix_of_length_eq {u v : List Bool}
    (hpref : u <+: v) (hlen : u.length = v.length) : u = v := by
  obtain ⟨t, rfl⟩ := hpref; cases t with | nil => simp | cons _ _ => simp at hlen

private def treeAllocInv (cur : List (List Bool × List Bool))
    (d : List Bool × ℕ → ℚ) (n : ℕ) (done : List (List Bool)) : Prop :=
  (∀ p ∈ cur,
    p.1.length ≤ (if p.2 ∈ done then stageLevel n p.2 else stageLevel (n - 1) p.2)) ∧
  cur.Nodup ∧ (∀ y, InformationTheory.IsPrefixFree {x | (x, y) ∈ cur}) ∧
  (∀ p q, p ∈ cur → q ∈ cur → p.1 <+: q.1 → p.2 <+: q.2) ∧
  (∀ p ∈ cur, p.2 ∈ (if p.2 ∈ done then stageNodes n else stageNodes (n - 1))) ∧
  (∀ p ∈ cur, p.2 ≠ [] → ∃ x', (x', p.2.dropLast) ∈ cur ∧ x' <+: p.1 ∧ x' ≠ p.1) ∧
  (∀ y : List Bool,
    (∑ p ∈ (cur.filter fun p ↦ decide (p.2 = y)).toFinset, (2 : ℚ)⁻¹ ^ p.1.length) =
      if y ∈ done then d (y, n) else if n = 0 then 0 else d (y, n - 1))

private lemma treeAllocInv_len_le {cur d n done} (h : treeAllocInv cur d n done) :
    ∀ p ∈ cur,
      p.1.length ≤ if p.2 ∈ done then stageLevel n p.2 else stageLevel (n - 1) p.2 := h.1
private lemma treeAllocInv_nodup_cur {cur d n done} (h : treeAllocInv cur d n done) : cur.Nodup :=
  h.2.1
private lemma treeAllocInv_pf_target {cur d n done} (h : treeAllocInv cur d n done) :
    ∀ y, InformationTheory.IsPrefixFree {x | (x, y) ∈ cur} := h.2.2.1
private lemma treeAllocInv_mono {cur d n done} (h : treeAllocInv cur d n done) :
    ∀ p q, p ∈ cur → q ∈ cur → p.1 <+: q.1 → p.2 <+: q.2 := h.2.2.2.1
private lemma treeAllocInv_in_stage {cur d n done} (h : treeAllocInv cur d n done) :
    ∀ p ∈ cur, p.2 ∈ if p.2 ∈ done then stageNodes n else stageNodes (n - 1) := h.2.2.2.2.1
private lemma treeAllocInv_parent_ext {cur d n done} (h : treeAllocInv cur d n done) :
    ∀ p ∈ cur, p.2 ≠ [] → ∃ x', (x', p.2.dropLast) ∈ cur ∧ x' <+: p.1 ∧ x' ≠ p.1 := h.2.2.2.2.2.1
private lemma treeAllocInv_weight_eq {cur d n done} (h : treeAllocInv cur d n done) :
    ∀ y : List Bool,
      (∑ p ∈ (cur.filter fun p ↦ decide (p.2 = y)).toFinset, (2 : ℚ)⁻¹ ^ p.1.length) =
        if y ∈ done then d (y, n) else if n = 0 then 0 else d (y, n - 1) := h.2.2.2.2.2.2

private lemma treeAllocInv_compat {cur : List (List Bool × List Bool)} {d : List Bool × ℕ → ℚ}
    {n : ℕ} {done : List (List Bool)} (hinv : treeAllocInv cur d n done)
    {p q : List Bool × List Bool} (hp : p ∈ cur) (hq : q ∈ cur) (heq : p.1 = q.1) : p.2 = q.2 :=
  eq_of_prefix_of_length_eq (treeAllocInv_mono hinv p q hp hq (heq ▸ List.prefix_refl _))
    (le_antisymm (treeAllocInv_mono hinv p q hp hq (heq ▸ List.prefix_refl _)).length_le
      (treeAllocInv_mono hinv q p hq hp (heq ▸ List.prefix_refl _)).length_le)

private lemma treeAllocInv_nodup_fst {cur : List (List Bool × List Bool)} {d : List Bool × ℕ → ℚ}
    {n : ℕ} {done : List (List Bool)} (hinv : treeAllocInv cur d n done) :
    (cur.map Prod.fst).Nodup :=
  (treeAllocInv_nodup_cur hinv).map_on fun _ hp _ hq heq ↦
    Prod.ext heq (treeAllocInv_compat hinv hp hq heq)

private lemma sum_fst_filter_eq {cur : List (List Bool × List Bool)} {d : List Bool × ℕ → ℚ}
    {n : ℕ} {done : List (List Bool)} (hinv : treeAllocInv cur d n done)
    (Q : List Bool × List Bool → Bool) {α : Type*} [AddCommMonoid α] (f : List Bool → α) :
    ∑ x ∈ ((cur.filter Q).map Prod.fst).toFinset, f x = ∑ p ∈ (cur.filter Q).toFinset, f p.1 := by
  rw [← show (cur.filter Q).toFinset.image Prod.fst = ((cur.filter Q).map Prod.fst).toFinset from
    by ext x; simp, Finset.sum_image]
  intro p hp q hq heq; rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hp hq
  exact Prod.ext heq (treeAllocInv_compat hinv hp.1 hq.1 heq)

private lemma treeAllocInv_root_anc {cur : List (List Bool × List Bool)} {d : List Bool × ℕ → ℚ}
    {n : ℕ} {done : List (List Bool)} (hinv : treeAllocInv cur d n done)
    {p : List Bool × List Bool} (hp : p ∈ cur) : ∃ r, (r, ([] : List Bool)) ∈ cur ∧ r <+: p.1 := by
  obtain ⟨m, hm⟩ : ∃ m, p.2.length = m := ⟨_, rfl⟩
  induction m generalizing p with
  | zero => exact ⟨p.1, List.length_eq_zero_iff.mp hm ▸ hp, List.prefix_refl _⟩
  | succ k ih =>
    obtain ⟨x', hx', hx'p, _⟩ := treeAllocInv_parent_ext hinv p hp fun h ↦ by simp [h] at hm
    obtain ⟨r, hr, hrx'⟩ := ih hx' (by rw [List.length_dropLast]; omega)
    exact ⟨r, hr, hrx'.trans hx'p⟩

private lemma treeAllocInv_child_anc {cur : List (List Bool × List Bool)} {d : List Bool × ℕ → ℚ}
    {n : ℕ} {done : List (List Bool)} (hinv : treeAllocInv cur d n done)
    {p : List Bool × List Bool} (hp : p ∈ cur) {yp : List Bool} (hyp : yp <+: p.2)
    (hne : yp ≠ p.2) : ∃ c b, (c, yp ++ [b]) ∈ cur ∧ c <+: p.1 := by
  obtain ⟨m, hm⟩ : ∃ m, p.2.length = m := ⟨_, rfl⟩
  induction m generalizing p with
  | zero => rw [List.length_eq_zero_iff.mp hm] at hyp hne; exact absurd (List.prefix_nil.mp hyp) hne
  | succ k ih =>
    have hp0 : p.2 ≠ [] := fun h ↦ by simp [h] at hm
    by_cases heq_dl : yp = p.2.dropLast
    · exact ⟨p.1, p.2.getLast hp0, by rw [heq_dl, List.dropLast_append_getLast hp0]; exact hp,
        List.prefix_refl _⟩
    · obtain ⟨t, ht⟩ := hyp
      have hlen_lt : yp.length < p.2.length := by
        cases t with | nil => simp_all | cons _ _ => rw [← ht, List.length_append]; simp
      have hdl_pref : yp <+: p.2.dropLast := by
        rw [List.prefix_iff_eq_take, List.dropLast_eq_take, List.take_take,
          Nat.min_eq_left (by omega), ← List.prefix_iff_eq_take]; exact ⟨t, ht⟩
      obtain ⟨x', hx', hx'p, _⟩ := treeAllocInv_parent_ext hinv p hp hp0
      obtain ⟨c, b, hc, hcx'⟩ := ih hx' hdl_pref heq_dl (by rw [List.length_dropLast]; omega)
      exact ⟨c, b, hc, hcx'.trans hx'p⟩

private lemma cur_len_le_of_not_done {cur : List (List Bool × List Bool)} {d : List Bool × ℕ → ℚ}
    {n : ℕ} {done : List (List Bool)} (hinv : treeAllocInv cur d n done) (hn : 1 ≤ n)
    {p : List Bool × List Bool} (hp : p ∈ cur) (hpd : p.2 ∉ done) {y : List Bool} :
    p.1.length < stageLevel n y := by
  have h1 := treeAllocInv_len_le hinv p hp; have h2 := treeAllocInv_in_stage hinv p hp
  simp only [hpd, ↓reduceIte,
    mem_stageNodes_iff] at h1 h2; exact h1.trans_lt (prev_stageLevel_lt hn h2)

private lemma mem_parentNodes_iff {cur : List (List Bool × List Bool)} {y a : List Bool} :
    a ∈ parentNodes cur y ↔ (y = [] ∧ a = []) ∨ (y ≠ [] ∧ (a, y.dropLast) ∈ cur) := by
  by_cases hy : y = [] <;> simp [parentNodes, hy]

private lemma mem_childNodes_iff {cur : List (List Bool × List Bool)} {y c : List Bool} :
    c ∈ childNodes cur y ↔ (y = [] ∧ (c, []) ∈ cur) ∨
      (y ≠ [] ∧ ((c, y.dropLast ++ [false]) ∈ cur ∨ (c, y.dropLast ++ [true]) ∈ cur)) := by
  by_cases hy : y = []
  · simp [childNodes, hy]
  · simp only [childNodes, hy, ↓reduceIte, List.mem_map, List.mem_filter, Bool.decide_or,
      Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨by rintro ⟨⟨_, _⟩, ⟨hm, rfl | rfl⟩, rfl⟩ <;> simp [hy, hm], ?_⟩
    rintro (⟨h0, _⟩ | ⟨_, h | h⟩)
    exacts [h0.elim, ⟨(c, _), ⟨h, Or.inl rfl⟩, rfl⟩, ⟨(c, _), ⟨h, Or.inr rfl⟩, rfl⟩]

private lemma card_freeNodesFor {cur : List (List Bool × List Bool)} {d : List Bool × ℕ → ℚ}
    {n : ℕ} {done : List (List Bool)} (hinv : treeAllocInv cur d n done) (hn : 1 ≤ n)
    {y : List Bool} (hy_not : y ∉ done) (hy_par : y ≠ [] → y.dropLast ∈ done) :
    (freeNodesFor cur y (stageLevel n y)).length =
      (∑ a ∈ (parentNodes cur y).toFinset, 2 ^ (stageLevel n y - a.length)) -
        ∑ c ∈ (childNodes cur y).toFinset, 2 ^ (stageLevel n y - c.length) := by
  let l := stageLevel n y
  have hP_len : ∀ a ∈ parentNodes cur y, a.length ≤ l := fun a ha ↦ by
    rcases mem_parentNodes_iff.mp ha with ⟨rfl, rfl⟩ | ⟨hy0, hm⟩; · simp
    have h1 := treeAllocInv_len_le hinv (a, y.dropLast) hm
    simp only [hy_par hy0, ↓reduceIte] at h1
    have := (List.dropLast_prefix y).length_le; dsimp only [l, stageLevel] at *; omega
  have hP_pf : InformationTheory.IsPrefixFree {a | a ∈ parentNodes cur y} :=
    fun a ha b hb hab ↦ by
      rcases mem_parentNodes_iff.mp ha with ⟨hy0, rfl⟩ | ⟨hy0, ha'⟩ <;>
        rcases mem_parentNodes_iff.mp hb with ⟨hy0', rfl⟩ | ⟨hy0', hb'⟩
      exacts [rfl, absurd hy0 hy0', absurd hy0' hy0,
        treeAllocInv_pf_target hinv _ _ ha' _ hb' hab]
  have hC_br {c : List Bool} {b : Bool} (hy0 : y ≠ []) (hm : (c, y.dropLast ++ [b]) ∈ cur) :
      c.length ≤ l := by
    by_cases hpd : y.dropLast ++ [b] ∈ done
    · have h1 := treeAllocInv_len_le hinv _ hm; have := List.length_pos_of_ne_nil hy0
      dsimp only [l, stageLevel] at *
      simp only [hpd, ↓reduceIte, List.length_append, List.length_singleton,
        List.length_dropLast] at h1; omega
    · exact (cur_len_le_of_not_done hinv hn hm hpd).le
  have hC_len : ∀ c ∈ childNodes cur y, c.length ≤ l := fun c hc ↦ by
    rcases mem_childNodes_iff.mp hc with ⟨rfl, hm⟩ | ⟨hy0, hm | hm⟩
    exacts [(cur_len_le_of_not_done hinv hn hm hy_not).le, hC_br hy0 hm, hC_br hy0 hm]
  have hC_cross {c1 c2 : List Bool} {b1 b2 : Bool} (hb : b1 ≠ b2)
      (h1 : (c1, y.dropLast ++ [b1]) ∈ cur) (h2 : (c2, y.dropLast ++ [b2]) ∈ cur) :
      ¬ c1 <+: c2 := fun hab ↦ by
    obtain ⟨r, hr⟩ := treeAllocInv_mono hinv _ _ h1 h2 hab; rw [List.append_assoc] at hr
    have hget := congr_arg (fun lst : List Bool ↦ lst[y.dropLast.length]?) hr
    simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.cons_append,
      List.getElem?_cons_zero, Option.some.injEq] at hget; exact hb hget
  have hC_pf : InformationTheory.IsPrefixFree {c | c ∈ childNodes cur y} :=
    fun c1 hc1 c2 hc2 hab ↦ by
      rcases mem_childNodes_iff.mp hc1 with ⟨hy0, h1⟩ | ⟨hy0, h1 | h1⟩ <;>
        rcases mem_childNodes_iff.mp hc2 with ⟨hy0', h2⟩ | ⟨hy0', h2 | h2⟩
      exacts [treeAllocInv_pf_target hinv [] _ h1 _ h2 hab, absurd hy0 hy0', absurd hy0 hy0',
        absurd hy0' hy0, treeAllocInv_pf_target hinv _ _ h1 _ h2 hab,
        absurd hab (hC_cross Bool.false_ne_true h1 h2), absurd hy0' hy0,
        absurd hab (hC_cross Bool.false_ne_true.symm h1 h2),
        treeAllocInv_pf_target hinv _ _ h1 _ h2 hab]
  have hC_sub : ∀ c ∈ childNodes cur y, ∃ a ∈ parentNodes cur y, a <+: c := fun c hc ↦ by
    rcases mem_childNodes_iff.mp hc with ⟨rfl, _⟩ | ⟨hy0, hm⟩
    · exact ⟨[], mem_parentNodes_iff.mpr (Or.inl ⟨rfl, rfl⟩), List.nil_prefix⟩
    · rcases hm with hm | hm <;>
        (obtain ⟨x', hx', hx'c, _⟩ :=
           treeAllocInv_parent_ext hinv (c, y.dropLast ++ _) hm (by simp)
         simp only [List.dropLast_concat] at hx'
         exact ⟨x', mem_parentNodes_iff.mpr (Or.inr ⟨hy0, hx'⟩), hx'c⟩)
  exact card_sdiff_prefix_filter hP_len hP_pf hC_len hC_pf hC_sub

private lemma weight_mul_two_pow_filter {cur : List (List Bool × List Bool)} {L : ℕ}
    {P : List Bool × List Bool → Bool} (hlen : ∀ p ∈ cur, P p = true → p.1.length ≤ L) :
    ((∑ p ∈ (cur.filter P).toFinset, 2 ^ (L - p.1.length) : ℕ) : ℚ) / (2 ^ L : ℚ) =
      ∑ p ∈ (cur.filter P).toFinset, (2 : ℚ)⁻¹ ^ p.1.length := by
  rw [Nat.cast_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hm := List.mem_filter.mp (List.mem_toFinset.mp hp)
  rw [Nat.cast_pow, Nat.cast_ofNat, inv_pow, div_eq_inv_mul]
  field_simp; norm_cast; rw [← pow_add, Nat.sub_add_cancel (hlen p hm.1 hm.2)]

private lemma allocStep_inv {cur : List (List Bool × List Bool)} {d : List Bool × ℕ → ℚ}
    {n : ℕ} {done : List (List Bool)} {y : List Bool}
    (hd_bnds : ∀ z k, 0 ≤ d (z, k) ∧ d (z, k) ≤ 1) (hd_mono : ∀ z, Monotone fun k ↦ d (z, k))
    (hd_sub : ∀ z k, d (z ++ [false], k) + d (z ++ [true], k) ≤ d (z, k))
    (hd_int : ∀ z k, ∃ m : ℕ, d (z, k) = (m : ℚ) / (2 ^ k : ℚ))
    (hn : 1 ≤ n) (hy_stage : y ∈ stageNodes n) (hy_not_done : y ∉ done)
    (hy_parent_done : y ≠ [] → y.dropLast ∈ done)
    (hdone_len : ∀ z ∈ done, z.length ≤ y.length) (hinv : treeAllocInv cur d n done) :
    treeAllocInv (allocStep d n cur y) d n (y :: done) := by
  let l := stageLevel n y; let prev := if n = 0 then 0 else dyadNum d y (n - 1) * 2
  let need := (dyadNum d y n - prev) * 2 ^ (l - n); let picked := (freeNodesFor cur y l).take need
  obtain ⟨_, hn_eq⟩ := eq_dyadNum_div (hd_int y n).choose_spec
  have hprev_eq : (prev : ℚ) / (2 ^ n : ℚ) = d (y, n - 1) := by
    obtain ⟨_, hp_eq⟩ := eq_dyadNum_div (hd_int y (n - 1)).choose_spec
    simp only [prev, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : n ≠ 0), hp_eq,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [show (2 : ℚ) ^ n = (2 : ℚ) ^ (n - 1) * 2 from
      by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]]; ring
  have hprev_le_n : prev ≤ dyadNum d y n := Nat.cast_le.mp <|
    (div_le_div_iff_of_pos_right (by positivity : (0 : ℚ) < 2 ^ n)).mp <| by
      rw [hprev_eq, ← hn_eq]; exact hd_mono y (Nat.sub_le n 1)
  have hpow_l : (2 : ℚ) ^ l = (2 : ℚ) ^ n * (2 : ℚ) ^ (l - n) := by
    rw [← pow_add, Nat.add_sub_cancel' (n_le_stageLevel n y)]
  have hmul_div (m : ℕ) : ((m * 2 ^ (l - n) : ℕ) : ℚ) / (2 ^ l : ℚ) = (m : ℚ) / (2 ^ n : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow_l]; field_simp
  have hlen_cur : ∀ p ∈ cur,
      p.1.length < l ∨ (p.1.length = l ∧ p.2 ∈ done ∧ p.2.length = y.length) := fun p hp ↦ by
    by_cases hpd : p.2 ∈ done
    · have h1 := treeAllocInv_len_le hinv p hp; have hpdl := hdone_len p.2 hpd
      simp only [hpd, ↓reduceIte, stageLevel] at h1; dsimp only [l, stageLevel]
      rcases lt_or_eq_of_le (by omega : p.1.length ≤ n * n + y.length) with hlt | heq
      exacts [Or.inl hlt, Or.inr ⟨heq, hpd, by omega⟩]
    · exact Or.inl (cur_len_le_of_not_done hinv hn hp hpd)
  have hlen_le_l : ∀ p ∈ cur, p.1.length ≤ l :=
    fun p hp ↦ by rcases hlen_cur p hp with h | ⟨h, _⟩ <;> omega
  have hweight_rat (z : List Bool) :
      ((∑ p ∈ (cur.filter fun p ↦ decide (p.2 = z)).toFinset, 2 ^ (l - p.1.length) : ℕ) : ℚ) /
        (2 ^ l : ℚ) = if z ∈ done then d (z, n) else if n = 0 then 0 else d (z, n - 1) := by
    rw [weight_mul_two_pow_filter (fun p hp _ ↦ hlen_le_l p hp), treeAllocInv_weight_eq hinv z]
  have h2l : (0 : ℚ) < 2 ^ l := by positivity
  have hsum_y : ∑ p ∈ (cur.filter fun p ↦ decide (p.2 = y)).toFinset, 2 ^ (l - p.1.length) =
      prev * 2 ^ (l - n) := by
    have hw := hweight_rat y
    simp only [hy_not_done, ↓reduceIte, show n ≠ 0 by omega, ← hprev_eq, ← hmul_div prev] at hw
    exact_mod_cast (div_left_inj₀ h2l.ne').mp hw
  have hneed_le : need ≤ (freeNodesFor cur y l).length := by
    rw [card_freeNodesFor hinv hn hy_not_done hy_parent_done]
    have hneed_eq : need = dyadNum d y n * 2 ^ (l - n) - prev * 2 ^ (l - n) := Nat.sub_mul _ _ _
    by_cases hy0 : y = []
    · subst hy0; have hnum_le : dyadNum d [] n * 2 ^ (l - n) ≤ 2 ^ l := by
        rw [← Nat.cast_le (α := ℚ), show ((2 ^ l : ℕ) : ℚ) = (2 : ℚ) ^ l by norm_cast,
          ← div_le_one h2l, hmul_div, ← hn_eq]; exact (hd_bnds [] n).2
      change need ≤ (∑ a ∈ (parentNodes cur []).toFinset, 2 ^ (l - a.length)) -
        ∑ c ∈ (childNodes cur []).toFinset, 2 ^ (l - c.length)
      rw [hneed_eq, show ∑ a ∈ (parentNodes cur []).toFinset, 2 ^ (l - a.length) = 2 ^ l from
          by simp [parentNodes, l],
        show ∑ c ∈ (childNodes cur []).toFinset, 2 ^ (l - c.length) = prev * 2 ^ (l - n) from by
          simp only [childNodes, ↓reduceIte, sum_fst_filter_eq hinv]; exact hsum_y]
      exact Nat.sub_le_sub_right hnum_le _
    · have hpar := hy_parent_done hy0; let b := y.getLast hy0; let sib := y.dropLast ++ [!b]
      have hy_eq : y = y.dropLast ++ [b] := (List.dropLast_append_getLast hy0).symm
      have hysib : y ≠ sib := fun h ↦ by
        have h' := hy_eq.symm.trans h; dsimp only [sib] at h'
        rw [List.append_cancel_left_eq, List.cons.injEq] at h'
        by_cases hb : b = true <;> simp [hb] at h'
      have hC_eq : ∑ c ∈ (childNodes cur y).toFinset, 2 ^ (stageLevel n y - c.length) =
          prev * 2 ^ (l - n) +
            ∑ p ∈ (cur.filter fun p ↦ decide (p.2 = sib)).toFinset, 2 ^ (l - p.1.length) := by
        simp only [childNodes, hy0, ↓reduceIte, sum_fst_filter_eq hinv]
        rw [← hsum_y, ← Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at h1 h2
          exact hysib (h1.2.symm.trans h2.2))]
        congr 1; ext p; simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter,
          Bool.decide_or, Bool.or_eq_true, decide_eq_true_eq, sib]
        rw [hy_eq]; cases b <;> simp <;> tauto
      have hsum_le : dyadNum d y n * 2 ^ (l - n) +
          ∑ p ∈ (cur.filter fun p : List Bool × List Bool ↦ decide (p.2 = sib)).toFinset,
            2 ^ (l - p.1.length) ≤ ∑ a ∈ (parentNodes cur y).toFinset, 2 ^ (l - a.length) := by
        have hP : ((∑ a ∈ (parentNodes cur y).toFinset, 2 ^ (l - a.length) : ℕ) : ℚ) /
            (2 ^ l : ℚ) = d (y.dropLast, n) := by
          simp only [parentNodes, hy0, ↓reduceIte, sum_fst_filter_eq hinv, hweight_rat, hpar]
        have hsub_sib : d (y, n) + d (sib, n) ≤ d (y.dropLast, n) := by
          have h0 : d (y.dropLast ++ [b], n) + d (y.dropLast ++ [!b], n) ≤ d (y.dropLast, n) :=
            by cases b <;> [exact hd_sub _ _; exact (add_comm _ _).trans_le (hd_sub _ _)]
          rwa [← hy_eq] at h0
        have hsib_le : (if sib ∈ done then d (sib, n) else
            if n = 0 then 0 else d (sib, n - 1)) ≤ d (sib, n) := by
          split_ifs; exacts [le_rfl, absurd ‹n = 0› (by omega), hd_mono sib (Nat.sub_le n 1)]
        exact Nat.cast_le.mp <| (div_le_div_iff_of_pos_right h2l).mp <| by
          rw [Nat.cast_add, add_div, hmul_div, hweight_rat sib, hP, ← hn_eq]; linarith
      have hpm := Nat.mul_le_mul_right (2 ^ (l - n)) hprev_le_n
      change need ≤ (∑ a ∈ (parentNodes cur y).toFinset, 2 ^ (l - a.length)) -
        ∑ c ∈ (childNodes cur y).toFinset, 2 ^ (stageLevel n y - c.length)
      rw [hneed_eq, hC_eq]; omega
  have hpicked_nd : picked.Nodup := ((Computability.nodup_wordsOfLength l).filter _).take
  have hpicked_mem : ∀ x ∈ picked, x ∈ freeNodesFor cur y l := fun _ hx ↦ List.mem_of_mem_take hx
  have hpicked_disj : ∀ x ∈ picked, ∀ p ∈ cur,
      (x <+: p.1 → False) ∧ (p.1 <+: x → p.2 <+: y ∧ p.2 ≠ y) := fun x hx p hp ↦ by
    obtain ⟨_, ⟨x', hx'par, hx'x⟩, hno_ch⟩ := mem_freeNodesFor_iff.mp (hpicked_mem x hx)
    refine ⟨fun hxp ↦ ?_, fun hpx ↦ ?_⟩
    · rcases hlen_cur p hp with hlt | ⟨heq, hpd, hpl⟩; · have := hxp.length_le; omega
      have hx_eq := eq_of_prefix_of_length_eq hxp (by omega)
      rcases mem_parentNodes_iff.mp hx'par with ⟨rfl, _⟩ | ⟨hy0, hx''⟩
      · exact hy_not_done (List.length_eq_zero_iff.mp hpl ▸ hpd)
      obtain ⟨c, b, hcb, hcp⟩ := treeAllocInv_child_anc hinv hp
        (treeAllocInv_mono hinv _ p hx'' hp (hx_eq ▸ hx'x)) fun h2 ↦ by
          have := congr_arg List.length h2; rw [List.length_dropLast] at this
          have := List.length_pos_of_ne_nil hy0; omega
      refine hno_ch c (mem_childNodes_iff.mpr (Or.inr ⟨hy0, ?_⟩)) (hx_eq ▸ hcp)
      cases b <;> simp [hcb]
    · rcases mem_parentNodes_iff.mp hx'par with ⟨rfl, _⟩ | ⟨hy0, hx''⟩
      · obtain ⟨r, hr, hrp⟩ := treeAllocInv_root_anc hinv hp
        exact absurd (hrp.trans hpx) (hno_ch r (mem_childNodes_iff.mpr (Or.inl ⟨rfl, hr⟩)))
      have hp_ne_y : p.2 ≠ y := fun heqy ↦ hno_ch p.1 (mem_childNodes_iff.mpr (Or.inr ⟨hy0, by
        have hm' : (p.1, y) ∈ cur := heqy ▸ (Prod.eta p ▸ hp)
        rw [← List.dropLast_append_getLast hy0] at hm'
        cases hlast : y.getLast hy0 <;>
          [exact Or.inl (hlast ▸ hm'); exact Or.inr (hlast ▸ hm')]⟩)) hpx
      refine ⟨?_, hp_ne_y⟩
      rcases List.prefix_or_prefix_of_prefix hpx hx'x with hpx' | hx'p
      · exact (treeAllocInv_mono hinv p _ hp hx'' hpx').trans (List.dropLast_prefix y)
      by_cases heq_dl : y.dropLast = p.2; · exact heq_dl ▸ List.dropLast_prefix y
      obtain ⟨c, b, hcb, hcp⟩ :=
        treeAllocInv_child_anc hinv hp (treeAllocInv_mono hinv _ p hx'' hp hx'p) heq_dl
      refine absurd (hcp.trans hpx) (hno_ch c (mem_childNodes_iff.mpr (Or.inr ⟨hy0, ?_⟩)))
      cases b <;> simp [hcb]
  have hnew_not_mem : ∀ x ∈ picked, (x, y) ∉ cur :=
    fun x hx hm ↦ (hpicked_disj x hx (x, y) hm).1 (List.prefix_refl x)
  have hlen_x : ∀ x ∈ picked, x.length = l :=
    fun x hx ↦ (mem_freeNodesFor_iff.mp (hpicked_mem x hx)).1
  have hmem_step {p : List Bool × List Bool} :
      p ∈ allocStep d n cur y ↔ p ∈ cur ∨ ∃ x ∈ picked, (x, y) = p := by
    change p ∈ cur ++ picked.map (fun x ↦ (x, y)) ↔ _; simp [eq_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rcases hmem_step.mp hp with hp | ⟨x, hx, rfl⟩
    · have h1 := treeAllocInv_len_le hinv p hp; by_cases hpd : p.2 ∈ done; · simpa [hpd] using h1
      by_cases hpy : p.2 = y <;> [simpa [hpy, l] using hlen_le_l p hp; simpa [hpd, hpy] using h1]
    · simpa [l] using (hlen_x x hx).le
  · refine (treeAllocInv_nodup_cur hinv).append (hpicked_nd.map fun _ _ h ↦ by simpa using h) ?_
    intro _ ha hb; rcases List.mem_map.mp hb with ⟨x, hx, rfl⟩; exact hnew_not_mem x hx ha
  · intro z a ha b hb hab
    rcases hmem_step.mp ha with ha | ⟨x1, hx1, heq1⟩ <;>
      rcases hmem_step.mp hb with hb | ⟨x2, hx2, heq2⟩
    · exact treeAllocInv_pf_target hinv z a ha b hb hab
    · obtain ⟨rfl, rfl⟩ := heq2; exact absurd rfl ((hpicked_disj b hx2 (a, y) ha).2 hab).2
    · obtain ⟨rfl, rfl⟩ := heq1; exact absurd hab (hpicked_disj a hx1 (b, y) hb).1
    · obtain ⟨rfl, rfl⟩ := heq1; obtain ⟨rfl, rfl⟩ := heq2
      exact eq_of_prefix_of_length_eq hab ((hlen_x a hx1).trans (hlen_x b hx2).symm)
  · intro p q hp hq hpref; rcases hmem_step.mp hp with hp | ⟨_, _, rfl⟩
    · rcases hmem_step.mp hq with hq | ⟨x2, hx2, rfl⟩
      exacts [treeAllocInv_mono hinv p q hp hq hpref, ((hpicked_disj x2 hx2 p hp).2 hpref).1]
    · rcases hmem_step.mp hq with hq | ⟨_, _, rfl⟩
      exacts [absurd hpref (hpicked_disj _ ‹_› q hq).1, List.prefix_refl y]
  · intro p hp; rcases hmem_step.mp hp with hp | ⟨_, _, rfl⟩
    · have hst := treeAllocInv_in_stage hinv p hp
      by_cases hpd : p.2 ∈ done; · simpa [hpd] using hst
      by_cases hpy : p.2 = y <;> [simpa [hpy] using hy_stage; simpa [hpd, hpy] using hst]
    · simpa using hy_stage
  · intro p hp hp0; rcases hmem_step.mp hp with hp | ⟨x, hx, rfl⟩
    · obtain ⟨x', hx', hx'p, hne⟩ := treeAllocInv_parent_ext hinv p hp hp0
      exact ⟨x', hmem_step.mpr (Or.inl hx'), hx'p, hne⟩
    · obtain ⟨_, ⟨x', hx'par, hx'x⟩, _⟩ := mem_freeNodesFor_iff.mp (hpicked_mem x hx)
      rcases mem_parentNodes_iff.mp hx'par with ⟨hy0, _⟩ | ⟨_, hx''⟩; · exact absurd hy0 hp0
      have h1 := treeAllocInv_len_le hinv (x', y.dropLast) hx''
      simp only [hy_parent_done hp0, ↓reduceIte, stageLevel] at h1
      have := List.length_pos_of_ne_nil hp0; rw [List.length_dropLast] at h1
      have := hlen_x x hx; dsimp only [l, stageLevel] at this
      exact ⟨x', hmem_step.mpr (Or.inl hx''), hx'x,
        fun h ↦ by have hlen := congr_arg List.length h; dsimp only at *; omega⟩
  · intro z; by_cases hzy : z = y
    · subst hzy; let Q : List Bool × List Bool → Bool := fun p ↦ decide (p.2 = z)
      have hdisj : Disjoint (cur.filter Q).toFinset ((picked.map fun x ↦ (x,
        z)).filter Q).toFinset :=
        Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          simp only [List.mem_toFinset, List.mem_filter, List.mem_map] at h1 h2
          obtain ⟨⟨x, hx, rfl⟩, _⟩ := h2; exact hnew_not_mem x hx h1.1
      have hneed_rat : (need : ℚ) * (2 : ℚ)⁻¹ ^ l = ((dyadNum d z n : ℚ) - prev) / 2 ^ n := by
        dsimp only [need]; rw [Nat.cast_mul, Nat.cast_sub hprev_le_n, Nat.cast_pow,
          Nat.cast_ofNat, inv_pow, ← div_eq_mul_inv, hpow_l]; field_simp
      have hmap_fil : (picked.map fun x ↦ (x, z)).filter Q = picked.map fun x ↦ (x, z) :=
        List.filter_eq_self.mpr fun p hp ↦ by rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; simp [Q]
      have hsum_picked : (∑ p ∈ (picked.map fun x ↦ (x, z)).toFinset, (2 : ℚ)⁻¹ ^ p.1.length) =
          (picked.length : ℚ) * (2 : ℚ)⁻¹ ^ l := by
        rw [list_sum_toFinset (hpicked_nd.map fun _ _ h ↦ (Prod.ext_iff.mp h).1), List.map_map,
          List.map_congr_left (g := fun _ ↦ (2 : ℚ)⁻¹ ^ l) fun x hx ↦ by simp [hlen_x x hx],
          List.map_const', List.sum_replicate, nsmul_eq_mul]
      rw [show allocStep d n cur z = cur ++ picked.map fun x ↦ (x, z) from rfl,
        List.filter_append, List.toFinset_append, Finset.sum_union hdisj,
        treeAllocInv_weight_eq hinv z, hmap_fil, hsum_picked, List.length_take_of_le hneed_le]
      simp only [hy_not_done, ↓reduceIte, show n ≠ 0 by omega, List.mem_cons_self, ← hprev_eq,
        hn_eq, hneed_rat]; ring
    · have hnil : ((picked.map fun x ↦ (x, y)).filter fun p ↦ decide (p.2 = z)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hp ↦ by
          rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; simp [Ne.symm hzy]
      rw [show allocStep d n cur y = cur ++ picked.map fun x ↦ (x, y) from rfl,
        List.filter_append, hnil, List.append_nil, treeAllocInv_weight_eq hinv z]
      by_cases hzd : z ∈ done <;> simp [hzy, hzd]

private lemma allocLoop_inv {d : List Bool × ℕ → ℚ}
    (hd_bnds : ∀ z k, 0 ≤ d (z, k) ∧ d (z, k) ≤ 1) (hd_mono : ∀ z, Monotone fun k ↦ d (z, k))
    (hd_sub : ∀ z k, d (z ++ [false], k) + d (z ++ [true], k) ≤ d (z, k))
    (hd_int : ∀ z k, ∃ m : ℕ, d (z, k) = (m : ℚ) / (2 ^ k : ℚ)) {n : ℕ} (hn : 1 ≤ n)
    {ys done : List (List Bool)} {cur : List (List Bool × List Bool)} (hys_nodup : ys.Nodup)
    (hys_disj : ∀ y ∈ ys, y ∉ done) (hys_stage : ∀ y ∈ ys, y ∈ stageNodes n)
    (hys_pair : ys.Pairwise fun u v ↦ u.length ≤ v.length)
    (hys_done_len : ∀ y ∈ ys, ∀ z ∈ done, z.length ≤ y.length)
    (hys_parent : ∀ y ∈ ys, y ≠ [] → y.dropLast ∈ done ∨ y.dropLast ∈ ys)
    (hinv : treeAllocInv cur d n done) :
    treeAllocInv (allocLoop d n ys cur) d n (ys.reverse ++ done) := by
  induction ys generalizing cur done with
  | nil => simpa [allocLoop] using hinv
  | cons y ys ih =>
    rw [List.nodup_cons] at hys_nodup; rw [List.pairwise_cons] at hys_pair
    have hy_par : y ≠ [] → y.dropLast ∈ done := fun hy0 ↦ by
      rcases hys_parent y List.mem_cons_self hy0 with h | h; · exact h
      have := List.length_pos_of_ne_nil hy0; rcases List.mem_cons.mp h with heq | hm
      · have := congr_arg List.length heq; rw [List.length_dropLast] at this; omega
      · have := hys_pair.1 y.dropLast hm; rw [List.length_dropLast] at this; omega
    have hih := ih hys_nodup.2 (fun z hz hm ↦ (List.mem_cons.mp hm).elim
        (fun h ↦ hys_nodup.1 (by rwa [← h])) (hys_disj z (List.mem_cons_of_mem y hz)))
      (fun z hz ↦ hys_stage z (List.mem_cons_of_mem y hz)) hys_pair.2
      (fun z hz w hw ↦ (List.mem_cons.mp hw).elim (fun h ↦ by subst h; exact hys_pair.1 z hz)
        (hys_done_len z (List.mem_cons_of_mem y hz) w))
      (fun z hz hz0 ↦ (hys_parent z (List.mem_cons_of_mem y hz) hz0).elim
        (fun h ↦ Or.inl (List.mem_cons_of_mem y h))
        (fun h ↦ (List.mem_cons.mp h).elim (fun h' ↦ Or.inl (h' ▸ List.mem_cons_self)) Or.inr))
      (allocStep_inv hd_bnds hd_mono hd_sub hd_int hn (hys_stage y List.mem_cons_self)
        (hys_disj y List.mem_cons_self) hy_par (hys_done_len y List.mem_cons_self) hinv)
    simpa [allocLoop, List.reverse_cons, List.append_assoc] using hih

private lemma stageAlloc_inv {d : List Bool × ℕ → ℚ}
    (hd_bnds : ∀ z k, 0 ≤ d (z, k) ∧ d (z, k) ≤ 1) (hd_mono : ∀ z, Monotone fun k ↦ d (z, k))
    (hd_sub : ∀ z k, d (z ++ [false], k) + d (z ++ [true], k) ≤ d (z, k))
    (hd_int : ∀ z k, ∃ m : ℕ, d (z, k) = (m : ℚ) / (2 ^ k : ℚ))
    (hd_le : ∀ z k, k ≤ z.length → d (z, k) = 0) (n : ℕ) :
    treeAllocInv (stageAlloc d n) d n (stageNodes n) := by
  induction n with
  | zero => exact ⟨fun _ h ↦ by simp [stageAlloc] at h, by simp [stageAlloc],
      fun _ _ h ↦ by simp [stageAlloc] at h, fun _ _ h ↦ by simp [stageAlloc] at h,
      fun _ h ↦ by simp [stageAlloc] at h, fun _ h ↦ by simp [stageAlloc] at h,
      fun y ↦ by simp [stageAlloc, stageNodes]⟩
  | succ n ih =>
    have hn0 : ∀ p ∈ stageAlloc d n, p.2 ∈ stageNodes n := fun p hp ↦ by
      have h2 := treeAllocInv_in_stage ih p hp; by_cases hpd : p.2 ∈ stageNodes n; · exact hpd
      rcases n with _ | k; · simp [stageNodes] at h2
      simp only [hpd, ↓reduceIte, mem_stageNodes_iff] at h2; rw [mem_stageNodes_iff] at hpd; omega
    have hinv_n1 : treeAllocInv (stageAlloc d n) d (n + 1) [] := by
      refine ⟨fun p hp ↦ by simpa [hn0 p hp] using treeAllocInv_len_le ih p hp,
        treeAllocInv_nodup_cur ih, treeAllocInv_pf_target ih, treeAllocInv_mono ih,
        fun p hp ↦ by simp [hn0 p hp], treeAllocInv_parent_ext ih, fun y ↦ ?_⟩
      simp only [List.not_mem_nil, ↓reduceIte, Nat.add_sub_cancel, Nat.add_one_ne_zero]
      have hw := treeAllocInv_weight_eq ih y
      by_cases hyd : y ∈ stageNodes n; · simpa [hyd] using hw
      have hy_len : n ≤ y.length := not_lt.mp (mt mem_stageNodes_iff.mpr hyd)
      simp only [hyd, ↓reduceIte] at hw; rw [hd_le y n hy_len, hw]
      split_ifs <;> [rfl; exact hd_le y (n - 1) (by omega)]
    have hloop := allocLoop_inv hd_bnds hd_mono hd_sub hd_int (Nat.succ_pos n)
      (stageNodes_nodup (n + 1)) (fun _ _ ↦ List.not_mem_nil) (fun _ h ↦ h)
      (stageNodes_pairwise_length (n + 1)) (fun _ _ _ h ↦ (List.not_mem_nil h).elim)
      (fun y hy hy0 ↦ Or.inr <| mem_stageNodes_iff.mpr <| by
        rw [mem_stageNodes_iff] at hy; rw [List.length_dropLast]
        have := List.length_pos_of_ne_nil hy0; omega) hinv_n1
    exact ⟨fun p hp ↦ by simpa [stageAlloc] using treeAllocInv_len_le hloop p hp,
      treeAllocInv_nodup_cur hloop, treeAllocInv_pf_target hloop, treeAllocInv_mono hloop,
      fun p hp ↦ by simpa [stageAlloc] using treeAllocInv_in_stage hloop p hp,
      treeAllocInv_parent_ext hloop,
      fun y ↦ by simpa [stageAlloc] using treeAllocInv_weight_eq hloop y⟩

private lemma mem_stageAlloc_mono {d : List Bool × ℕ → ℚ} {m n : ℕ} (hmn : m ≤ n)
    {p : List Bool × List Bool} (hp : p ∈ stageAlloc d m) : p ∈ stageAlloc d n := by
  have hloop (k : ℕ) (ys : List (List Bool)) (cur : List (List Bool × List Bool)) :
      cur <+: allocLoop d k ys cur := by
    induction ys generalizing cur with
    | nil => exact List.prefix_refl cur
    | cons y ys ih => exact List.IsPrefix.trans ⟨_, rfl⟩ (ih _)
  have hlist : stageAlloc d m <+: stageAlloc d n := by
    induction hmn with
    | refl => exact List.prefix_refl _ | step _ ih => exact ih.trans (hloop _ _ _)
  exact hlist.subset hp

private lemma stageLevel_eq (n : ℕ) (y : List Bool) : stageLevel n y = n * n + y.length := rfl
attribute [local irreducible] stageNodes parentNodes childNodes freeNodesFor stageLevel

private lemma computable_allocStep {d : List Bool × ℕ → ℚ} (hd : Computable d) :
    Computable fun p : (ℕ × List (List Bool × List Bool)) × List Bool ↦
      allocStep d p.1.1 p.1.2 p.2 := by
  let P := (ℕ × List (List Bool × List Bool)) × List Bool
  have hn : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hcur : Computable fun p : P ↦ p.1.2 := Computable.snd.comp Computable.fst
  have hy : Computable fun p : P ↦ p.2 := Computable.snd; have hdn := computable_dyadNum hd
  have hprev : Computable fun p : P ↦ if p.1.1 = 0 then 0 else dyadNum d p.2 (p.1.1 - 1) * 2 :=
    (Computable.cond (Primrec.eq.decide.to_comp.comp hn (Computable.const 0)) (Computable.const 0)
      (Primrec.nat_mul.to_comp.comp (hdn.comp (hy.pair (Primrec.pred.to_comp.comp hn)))
        (Computable.const 2))).of_eq fun ⟨⟨n, _⟩, _⟩ ↦ by cases n <;> rfl
  have hl : Computable fun p : P ↦ stageLevel p.1.1 p.2 :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp hn hn)
      (Primrec.list_length.to_comp.comp hy)).of_eq fun p ↦ (stageLevel_eq p.1.1 p.2).symm
  have hpicked := Primrec.list_take.to_comp.comp (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_sub.to_comp.comp (hdn.comp (hy.pair hn)) hprev)
      (primrec_pow2.to_comp.comp (Primrec.nat_sub.to_comp.comp hl hn)))
    (primrec_freeNodesFor.to_comp.comp (hcur.pair (hy.pair hl)))
  exact (Primrec.list_append.to_comp.comp hcur
    (Computable.list_map hpicked (Computable.snd.pair (hy.comp Computable.fst)).to₂)).of_eq
    fun _ ↦ rfl
attribute [local irreducible] allocStep

private lemma computable_allocLoop {d : List Bool × ℕ → ℚ} (hd : Computable d) :
    Computable fun p : ℕ × List (List Bool) × List (List Bool × List Bool) ↦
      allocLoop d p.1 p.2.1 p.2.2 :=
  (computable_list_foldl (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
    (h := fun p sb ↦ allocStep d p.1 sb.1 sb.2)
    (Computable₂.mk <| ((computable_allocStep hd).comp
      (((Computable.fst.comp Computable.fst).pair (Computable.fst.comp Computable.snd)).pair
        (Computable.snd.comp Computable.snd))).of_eq fun _ ↦ rfl)).of_eq fun _ ↦ rfl
attribute [local irreducible] allocLoop

private lemma computable_stageAlloc {d : List Bool × ℕ → ℚ} (hd : Computable d) :
    Computable (stageAlloc d) := by
  let S := List (List Bool × List Bool)
  have hsuc : Computable fun z : ℕ × ℕ × S ↦ z.2.1 + 1 :=
    Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)
  have hstep : Computable₂ fun (_ : ℕ) (ns : ℕ × S) ↦
      allocLoop d (ns.1 + 1) (stageNodes (ns.1 + 1)) ns.2 :=
    Computable₂.mk <| ((computable_allocLoop hd).comp (hsuc.pair
      ((primrec_stageNodes.to_comp.comp hsuc).pair (Computable.snd.comp Computable.snd)))).of_eq
      fun _ ↦ rfl
  refine (Computable.nat_rec (α := ℕ) (σ := S) Computable.id (Computable.const ([] : S))
    hstep).of_eq fun n ↦ ?_
  induction n with | zero => rfl | succ k ih => exact congrArg (allocLoop d (k + 1) _) ih
attribute [local irreducible] stageAlloc

private def lookupPair : List (List Bool × List Bool) → List Bool → Option (List Bool)
  | [], _ => none
  | (a, b) :: xs, x => if a = x then some b else lookupPair xs x

private lemma primrec₂_lookupPair : Primrec₂ lookupPair := by
  have hstep : Primrec₂ fun (lx : List (List Bool × List Bool) × List Bool)
      (p : (List Bool × List Bool) × List (List Bool × List Bool) × Option (List Bool)) ↦
      if p.1.1 = lx.2 then some p.1.2 else p.2.2 := Primrec₂.mk <| Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst))
    (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_rec Primrec.fst (Primrec.const none) hstep).to₂.of_eq fun l x ↦ ?_
  induction l with | nil => rfl | cons p xs ih => cases p; simp [lookupPair, ih]

private lemma lookupPair_eq_some_iff {l : List (List Bool × List Bool)}
    (hl : (l.map Prod.fst).Nodup) {x y : List Bool} : lookupPair l x = some y ↔ (x, y) ∈ l := by
  induction l with
  | nil => simp [lookupPair]
  | cons p xs ih =>
    rcases p with ⟨a, b⟩; simp only [List.map_cons, List.nodup_cons, List.mem_map] at hl
    simp only [lookupPair, List.mem_cons, Prod.mk.injEq]; by_cases h : a = x
    · subst h; simp only [↓reduceIte, Option.some.injEq, true_and]
      refine ⟨fun hby ↦ Or.inl hby.symm, ?_⟩
      rintro (rfl | hm); exacts [rfl, absurd ⟨(a, y), hm, rfl⟩ hl.1]
    · simp only [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h), ih hl.2]
      exact ⟨Or.inr, fun hm ↦ hm.resolve_left fun h' ↦ h h'.1.symm⟩

private def stageProc (d : List Bool × ℕ → ℚ) : List Bool →. List Bool := fun x ↦
  Nat.rfindOpt fun n ↦ lookupPair (stageAlloc d n) x

section StageProcProps
variable {d : List Bool × ℕ → ℚ}
  (hd_bnds : ∀ z k, 0 ≤ d (z, k) ∧ d (z, k) ≤ 1) (hd_mono : ∀ z, Monotone fun k ↦ d (z, k))
  (hd_sub : ∀ z k, d (z ++ [false], k) + d (z ++ [true], k) ≤ d (z, k))
  (hd_int : ∀ z k, ∃ m : ℕ, d (z, k) = (m : ℚ) / (2 ^ k : ℚ))
  (hd_le : ∀ z k, k ≤ z.length → d (z, k) = 0)
include hd_bnds hd_mono hd_sub hd_int hd_le

private lemma stageProc_mem_iff {x y : List Bool} :
    y ∈ stageProc d x ↔ ∃ n : ℕ, (x, y) ∈ stageAlloc d n := by
  have hlkp (n : ℕ) {w : List Bool} : lookupPair (stageAlloc d n) x = some w ↔
      (x, w) ∈ stageAlloc d n :=
    lookupPair_eq_some_iff (treeAllocInv_nodup_fst (stageAlloc_inv hd_bnds hd_mono hd_sub hd_int
      hd_le n))
  rw [stageProc, Nat.rfindOpt_mono fun {a m n} hmn ha ↦ by
    rw [Option.mem_def, hlkp] at ha ⊢; exact mem_stageAlloc_mono hmn ha]
  simp only [Option.mem_def, hlkp]

private lemma isProcess_stageProc (hd : Computable d) : IsProcess (stageProc d) := by
  refine isProcess_iff.mpr ⟨Partrec.rfindOpt <| Computable₂.mk <| primrec₂_lookupPair.to_comp.comp
    ((computable_stageAlloc hd).comp Computable.snd) Computable.fst, fun x y u v hu hv ↦ ?_⟩
  obtain ⟨m, hm⟩ := (stageProc_mem_iff hd_bnds hd_mono hd_sub hd_int hd_le).mp hu
  obtain ⟨n, hn⟩ := (stageProc_mem_iff hd_bnds hd_mono hd_sub hd_int hd_le).mp hv
  exact treeAllocInv_mono (stageAlloc_inv hd_bnds hd_mono hd_sub hd_int hd_le (max m n))
    (x, u) (x ++ y, v) (mem_stageAlloc_mono (le_max_left m n) hm)
    (mem_stageAlloc_mono (le_max_right m n) hn) (List.prefix_append x y)

private lemma isProcessEncoding_stageProc_iff {x y : List Bool} :
    IsProcessEncoding (stageProc d) x y ↔ ∃ n : ℕ, (x, y) ∈ stageAlloc d n := by
  have hmem := @stageProc_mem_iff d hd_bnds hd_mono hd_sub hd_int hd_le; constructor
  · intro hx; obtain ⟨u, hu, hyu⟩ := (isProcessEncoding_iff.mp hx).1
    obtain ⟨n, hxn⟩ := hmem.mp hu; by_cases huy : u = y; · exact ⟨n, huy ▸ hxn⟩
    obtain ⟨t, ht⟩ := hyu; have ht_ne : t ≠ [] := fun h0 ↦ huy (by simp [← ht, h0])
    obtain ⟨x', hx', hx'x, hne⟩ :=
      treeAllocInv_parent_ext (stageAlloc_inv hd_bnds hd_mono hd_sub hd_int hd_le n)
        (x, u) hxn (fun h0 ↦ by cases t <;> simp_all)
    have hlen : y.length ≤ u.dropLast.length := by
      rw [List.length_dropLast, ← ht, List.length_append]
      have := List.length_pos_of_ne_nil ht_ne; omega
    exact absurd ⟨u.dropLast, hmem.mpr ⟨n, hx'⟩, by
      rw [List.prefix_iff_eq_take, List.dropLast_eq_take, List.take_take,
        Nat.min_eq_left (by rw [List.length_dropLast] at hlen; exact hlen),
        ← List.prefix_iff_eq_take]; exact ⟨t, ht⟩⟩
      ((isProcessEncoding_iff.mp hx).2 x' hx'x hne)
  · rintro ⟨n, hxn⟩
    refine isProcessEncoding_iff.mpr ⟨⟨y, hmem.mpr ⟨n, hxn⟩, List.prefix_refl y⟩, ?_⟩
    rintro x' hx' hne ⟨u, hu, hyu⟩; obtain ⟨m, hm⟩ := hmem.mp hu
    have hinv := stageAlloc_inv hd_bnds hd_mono hd_sub hd_int hd_le (max n m)
    have hmono := treeAllocInv_mono hinv (x', u) (x, y) (mem_stageAlloc_mono (le_max_right n m) hm)
      (mem_stageAlloc_mono (le_max_left n m) hxn) hx'
    obtain rfl : y = u :=
      eq_of_prefix_of_length_eq hyu (le_antisymm hyu.length_le hmono.length_le)
    exact hne (treeAllocInv_pf_target hinv y x' (mem_stageAlloc_mono (le_max_right n m) hm)
      x (mem_stageAlloc_mono (le_max_left n m) hxn) hx')

private lemma solomonoffPredictor_stageProc_eq {p : List Bool → ℝ}
    (hd_tend : ∀ y : List Bool, Tendsto (fun n : ℕ ↦ (d (y, n) : ℝ)) atTop (𝓝 (p y))) :
    solomonoffPredictor (stageProc d) = p := by
  funext y; rw [solomonoffPredictor_def]
  let E : Set (List Bool) := {x | IsProcessEncoding (stageProc d) x y}
  have hsum_E := (isPrefixFree_isProcessEncoding (stageProc d) y).summable_two_inv_pow_length
  let Fn (n : ℕ) : Finset (List Bool) :=
    (((stageAlloc d n).filter fun q ↦ decide (q.2 = y)).map Prod.fst).toFinset
  have hsum_n (n : ℕ) (hn : n > y.length) : ∑ x ∈ Fn n, (2 : ℝ)⁻¹ ^ x.length = (d (y, n) : ℝ) := by
    have hinv := stageAlloc_inv hd_bnds hd_mono hd_sub hd_int hd_le n
    have hw := treeAllocInv_weight_eq hinv y; simp only [mem_stageNodes_iff.mpr hn,
      ↓reduceIte] at hw
    rw [sum_fst_filter_eq hinv]; simpa using congrArg (Rat.cast : ℚ → ℝ) hw
  have hle_p (n : ℕ) : ∑ x ∈ Fn n, (2 : ℝ)⁻¹ ^ x.length ≤ ∑' x : E, (2 : ℝ)⁻¹ ^ x.1.length := by
    let f : {x // x ∈ Fn n} → E := fun x ↦ ⟨x.1, by
      have hx := x.2; simp only [Fn, List.mem_toFinset, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hx
      obtain ⟨⟨a, b⟩, ⟨hab, heq⟩, hax⟩ := hx; change a = x.1 at hax; change b = y at heq
      subst hax; subst heq
      exact (isProcessEncoding_stageProc_iff hd_bnds hd_mono hd_sub hd_int hd_le).mpr ⟨n, hab⟩⟩
    have himg : ∑ a ∈ (Fn n).attach.image f, (2 : ℝ)⁻¹ ^ a.1.length =
        ∑ a ∈ (Fn n).attach, (2 : ℝ)⁻¹ ^ (f a).1.length :=
      Finset.sum_image (f := fun a : E ↦ (2 : ℝ)⁻¹ ^ a.1.length)
        fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : E → List Bool) h)
    rw [← Finset.sum_attach (Fn n) fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length, ← himg]
    exact hsum_E.sum_le_tsum ((Fn n).attach.image f) fun _ _ ↦ by positivity
  have h_all_le : ∑' x : E, (2 : ℝ)⁻¹ ^ x.1.length ≤ p y := by
    classical
    refine hsum_E.tsum_le_of_sum_le fun F ↦ ?_
    have hmem (a : E) : ∃ n, n > y.length ∧ (a.1, y) ∈ stageAlloc d n := by
      obtain ⟨n, hn⟩ := (isProcessEncoding_stageProc_iff hd_bnds hd_mono hd_sub hd_int hd_le).mp a.2
      exact ⟨max n (y.length + 1), by omega, mem_stageAlloc_mono (le_max_left _ _) hn⟩
    choose nx _ hnx_mem using hmem; let N := max (y.length + 1) (F.sup nx)
    have hsub : F.image (Subtype.val : E → List Bool) ⊆ Fn N := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      simp only [Fn, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨(a.1, y), ⟨mem_stageAlloc_mono ((Finset.le_sup ha).trans (le_max_right _ _))
        (hnx_mem a), rfl⟩, rfl⟩
    calc ∑ a ∈ F, (2 : ℝ)⁻¹ ^ a.1.length
        = ∑ x ∈ F.image (Subtype.val : E → List Bool), (2 : ℝ)⁻¹ ^ x.length :=
          (Finset.sum_image (f := fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length)
            fun _ _ _ _ h ↦ Subtype.ext h).symm
      _ ≤ (d (y, N) : ℝ) := hsum_n N (by omega) ▸
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ p y := ge_of_tendsto (hd_tend y)
          (eventually_atTop.mpr ⟨N, fun _ hNm ↦ by exact_mod_cast hd_mono y hNm⟩)
  exact le_antisymm h_all_le <| le_of_tendsto (hd_tend y)
    (eventually_atTop.mpr ⟨y.length + 1, fun n hn ↦ by rw [← hsum_n n hn]; exact hle_p n⟩)
end StageProcProps

/-- **Theorem 12** (`main.tex:1652-1687`, Levin): A function `p : List Bool → ℝ` is an
incrementable predictor iff it is a Solomonoff predictor. -/
theorem isIncrementablePredictor_iff_isSolomonoffPredictor (p : List Bool → ℝ) :
    IsIncrementablePredictor p ↔ IsSolomonoffPredictor p := by
  constructor
  · intro hp
    obtain ⟨h_enum, P, hh_comp, hh_sub, hP_spec, hP_surj⟩ :=
      exists_subadditive_enum_incrementablePredictors
    obtain ⟨i, rfl⟩ := hP_surj p hp; let h : List Bool × ℕ → ℚ := fun yn ↦ h_enum i yn
    obtain ⟨_, hh_bnds, hh_mono, _⟩ := underlies_iff.mp (hP_spec i).1
    have hh0 : ∀ z k, 0 ≤ h (z, k) := fun z k ↦ (hh_bnds z k).1
    let d : List Bool × ℕ → ℚ := fun yn ↦ dyadSubadd h yn.1 yn.2
    have hd_le : ∀ z k, k ≤ z.length → d (z, k) = 0 :=
      fun z k hk ↦ by simp [d, dyadSubadd, not_lt.mpr hk]
    exact isSolomonoffPredictor_iff.mpr ⟨stageProc d,
      isProcess_stageProc (dyadSubadd_bounds hh_bnds) (dyadSubadd_mono hh0 hh_mono)
        (dyadSubadd_children_sum_le hh0 (fun w m ↦ hh_sub i w m))
        (dyadSubadd_isIntMultiple hh0) hd_le (computable_dyadSubadd <| (hh_comp.comp
          ((Computable.const (α := List Bool × ℕ) i).pair Computable.id)).of_eq fun _ ↦ rfl),
      (solomonoffPredictor_stageProc_eq (dyadSubadd_bounds hh_bnds) (dyadSubadd_mono hh0 hh_mono)
        (dyadSubadd_children_sum_le hh0 (fun w m ↦ hh_sub i w m))
        (dyadSubadd_isIntMultiple hh0) hd_le
        (dyadSubadd_tendsto_of_underlies (hP_spec i).1)).symm⟩
  · intro hp; obtain ⟨f, hf, rfl⟩ := isSolomonoffPredictor_iff.mp hp
    exact isIncrementablePredictor_solomonoffPredictor hf

/-- **Corollary of Theorem 12** (`main.tex:1725-1735`): If `f` is a universal process, then
`solomonoffPredictor f` is an optimal universal predictor. -/
theorem isOptimalUniversalPredictor_of_isUniversalProcess {f : List Bool →. List Bool}
    (hf : IsUniversalProcess f) : IsOptimalUniversalPredictor (solomonoffPredictor f) := by
  obtain ⟨hf_proc, hf_univ⟩ := isUniversalProcess_iff.mp hf
  obtain ⟨p, hp_opt⟩ := exists_optimalUniversalPredictor
  obtain ⟨hp_inc, hp_dom⟩ := isOptimalUniversalPredictor_iff.mp hp_opt
  obtain ⟨f', hf'_proc, hp_eq⟩ := isSolomonoffPredictor_iff.mp
    ((isIncrementablePredictor_iff_isSolomonoffPredictor p).mp hp_inc)
  obtain ⟨x, hx⟩ := hf_univ f' hf'_proc
  have hdom_f' (z : List Bool) :
      solomonoffPredictor f' z ≤ (2 : ℝ) ^ x.length * solomonoffPredictor f z := by
    by_cases hex : ∃ (x' u : List Bool), x' <+: x ∧ u ∈ f x' ∧ z <+: u
    · obtain ⟨x', u, hx'x, hu, hzu⟩ := hex
      obtain ⟨x'', hx'', hx''x'⟩ := Computability.exists_mem_minimalPrefixes_isPrefix
        (S := {w : List Bool | ∃ v ∈ f w, z <+: v}) ⟨u, hu, hzu⟩
      have hterm_ge : (2 : ℝ)⁻¹ ^ x.length ≤ solomonoffPredictor f z := by
        rw [solomonoffPredictor_def]
        exact (pow_le_pow_of_le_one (by positivity) (by norm_num)
          (hx''x'.trans hx'x).length_le).trans <|
          (isPrefixFree_isProcessEncoding f z).summable_two_inv_pow_length.le_tsum
            ⟨x'', isProcessEncoding_iff.mpr ⟨hx''.1, fun w hw hne hS ↦ hne (hx''.2 w hS hw)⟩⟩
            fun _ _ ↦ by positivity
      exact (solomonoffPredictor_le_one f' z).trans <|
        (show (2 : ℝ) ^ x.length * (2 : ℝ)⁻¹ ^ x.length = 1 by rw [← mul_pow]; norm_num) ▸
          mul_le_mul_of_nonneg_left hterm_ge (by positivity)
    · let E' : Set (List Bool) := {y | IsProcessEncoding f' y z}
      let A : Set (List Bool) := (x ++ ·) '' E'
      have hA_pf : InformationTheory.IsPrefixFree A := by
        rintro _ ⟨y1, hy1, rfl⟩ _ ⟨y2, hy2, rfl⟩ hp; rw [List.prefix_append_right_inj] at hp
        rw [isPrefixFree_isProcessEncoding f' z y1 hy1 y2 hy2 hp]
      have hA_sub : ∀ a ∈ A, ∃ b ∈ {w | IsProcessEncoding f w z}, b <+: a := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨x ++ y, isProcessEncoding_iff.mpr ⟨?_, ?_⟩, List.prefix_refl _⟩
        · obtain ⟨u, hu, hzu⟩ := (isProcessEncoding_iff.mp hy).1; exact ⟨u, (hx y).symm ▸ hu, hzu⟩
        · rintro w hw hne ⟨u, hu, hzu⟩
          rcases List.prefix_or_prefix_of_prefix hw (List.prefix_append x y) with hwx | hxw
          · exact hex ⟨w, u, hwx, hu, hzu⟩
          · obtain ⟨y', rfl⟩ := hxw; rw [List.prefix_append_right_inj] at hw
            exact (isProcessEncoding_iff.mp hy).2 y' hw (fun h ↦ hne (congrArg (x ++ ·) h))
              ⟨u, (hx y') ▸ hu, hzu⟩
      have htsum_A : ∑' a : A, (2 : ℝ)⁻¹ ^ a.1.length =
          (2 : ℝ)⁻¹ ^ x.length * solomonoffPredictor f' z := by
        let e : E' ≃ A := Equiv.Set.image (x ++ ·) E' (List.append_right_injective x)
        rw [solomonoffPredictor_def, ← e.tsum_eq, ← tsum_mul_left]
        exact tsum_congr fun y ↦ by
          rw [show ((e y : A) : List Bool) = x ++ y.1 from rfl, List.length_append, pow_add]
      have hle_sol : (2 : ℝ)⁻¹ ^ x.length * solomonoffPredictor f' z ≤
          solomonoffPredictor f z := by
        rw [← htsum_A, solomonoffPredictor_def]
        exact tsum_two_inv_pow_length_le_of_cylinder_subset
          hA_pf (isPrefixFree_isProcessEncoding f z) hA_sub
      calc solomonoffPredictor f' z =
          (2 : ℝ) ^ x.length * ((2 : ℝ)⁻¹ ^ x.length * solomonoffPredictor f' z) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
        _ ≤ (2 : ℝ) ^ x.length * solomonoffPredictor f z :=
          mul_le_mul_of_nonneg_left hle_sol (by positivity)
  refine isOptimalUniversalPredictor_iff.mpr
    ⟨isIncrementablePredictor_solomonoffPredictor hf_proc, fun p' hp' ↦ ?_⟩
  obtain ⟨c, hc⟩ := hp_dom p' hp'; refine ⟨c + x.length, fun z ↦ ?_⟩
  have h2 : wordRedundancyEReal p z ≤
      wordRedundancyEReal (solomonoffPredictor f) z + ((x.length : ℝ) : EReal) := by
    rw [hp_eq, wordRedundancyEReal_def, wordRedundancyEReal_def]
    by_cases h0 : solomonoffPredictor f' z ≤ 0; · simp [h0]
    push Not at h0
    have hfz_pos : 0 < solomonoffPredictor f z := by
      have hdom := hdom_f' z; by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 ^ x.length) hle]
    simp only [not_le.mpr h0, not_le.mpr hfz_pos, ↓reduceIte]; norm_cast
    have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) h0 (by positivity)).mpr (hdom_f' z)
    rw [Real.logb_mul (by positivity) hfz_pos.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog; linarith
  calc wordRedundancyEReal p' z ≤ wordRedundancyEReal p z + (c : EReal) := hc z
    _ ≤ (wordRedundancyEReal (solomonoffPredictor f) z + ((x.length : ℝ) : EReal)) + (c : EReal) :=
        add_le_add h2 le_rfl
    _ = wordRedundancyEReal (solomonoffPredictor f) z + ((c + x.length : ℝ) : EReal) := by
        rw [add_assoc, ← EReal.coe_add, add_comm (x.length : ℝ) c]

end Papers.arxiv_2401_13066
