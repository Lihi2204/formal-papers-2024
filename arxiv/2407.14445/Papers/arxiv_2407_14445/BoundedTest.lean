module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Computability.AlgorithmicRandomness.RealRandomness
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2407_14445.BoundedComb
public import Papers.arxiv_2407_14445.Defs

import Mathlib.Computability.PartrecCode
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic
import Papers.arxiv_2407_14445.BoundedStair

/-!
# Martin-Löf Boundedness Test for Monotone Translation Functions

This module formalizes the uniform computable graph enumeration of partial computable rational
functions and the Martin-Löf boundedness test from Section 2.1 of Ivan Titov, "Extending the Limit
Theorem of Barmpalias and Lewis-Pye to all reals" (`arXiv:2407.14445`), proved completely under
standard Lean axioms:

- Uniform computable stage-by-stage sorted graph enumeration (`IsGraphApproxSeq`,
  `exists_computable_graph_approx`, `exists_isGraphApproxSeq`, and the finite-domain projection
  `domFinsetSeq`) for any partial computable `g : ℚ →. ℚ`.
- Stage test unions `boundedStageSet` ($Y_i^n$) and level unions `boundedLevelSet` ($Y_i$), their
  stage monotonicity (`boundedStageSet_mono_succ`, `boundedStageSet_mono`), and Lebesgue measure
  bounds (`volume_boundedStageSet_lt`, `volume_boundedLevelSet_le`).
- Derivation of Solovay reducibility when a real avoids level $Y_i$
  (`le_two_pow_succ_of_not_mem_boundedLevelSet`, `solovayRedVia_of_not_mem_boundedLevelSet_of_gt`,
  `solovayRedVia_of_not_mem_boundedLevelSet`), together with a genuine-carrier counterexample
  refuting the literal constant $2^{-i}$ (`solovayRedVia_two_neg_i_counterexample`).
- Boundedness of difference quotients and Solovay reducibility for every Martin-Löf random real
  $\beta \in (0, 1)$ and nondecreasing translation function $g$ from $\beta$ to $\alpha$
  (`exists_level_solovayRedVia_of_isMonotoneTranslationFn`,
  `exists_solovayRedVia_of_isMonotoneTranslationFn`,
  `monotoneSolovayRed_of_isMonotoneTranslationFn`, `solovayRed_of_isMonotoneTranslationFn`,
  `exists_quotient_bounds_of_isMonotoneTranslationFn`,
  `isBoundedUnder_quotient_of_isMonotoneTranslationFn`).

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - Effective domain enumeration $Q_n$ (`main.tex` line 397): `IsGraphApproxSeq`,
    `exists_computable_graph_approx`, `domFinsetSeq`.
  - Claim 1 and level-union measure bound (`main.tex` lines 416–421, 437):
    `volume_boundedStageSet_lt`, `volume_boundedLevelSet_le`.
  - Claim 2 (`main.tex` lines 423–428, 664–669):
    `boundedStageSet_mono_succ`, `boundedStageSet_mono`.
  - Claim 3 (`main.tex` lines 430–435, 670–696; see `README.md` Formalization Notes for the
    repaired Solovay constant $2^{i+2}$ vs. $2^{-i}$):
    `le_two_pow_succ_of_not_mem_boundedLevelSet`, `solovayRedVia_of_not_mem_boundedLevelSet`,
    `solovayRedVia_two_neg_i_counterexample`.
  - Eq. (14) (`main.tex` lines 403–406, 443–445):
    `exists_solovayRedVia_of_isMonotoneTranslationFn`,
    `exists_quotient_bounds_of_isMonotoneTranslationFn`.
-/

public section

namespace Papers.arxiv_2407_14445

open MeasureTheory Computability
open scoped ENNReal Topology

/-! ### Uniform computable sorted graph enumeration -/

/-- A sequence `pts : ℕ → List (ℚ × ℚ)` is a computable sorted graph approximation of a partial
function `g : ℚ →. ℚ` if `pts` is computable, each stage list has strictly increasing first
coordinates, the lists grow monotonically with `n`, and their union coincides with the graph of
`g`. -/
def IsGraphApproxSeq (g : ℚ →. ℚ) (pts : ℕ → List (ℚ × ℚ)) : Prop :=
  Computable pts ∧
  (∀ n : ℕ, ((pts n).map Prod.fst).Pairwise (· < ·)) ∧
  (∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → p ∈ pts (n + 1)) ∧
  (∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → ∃ h : (g p.1).Dom, p.2 = (g p.1).get h) ∧
  (∀ (q : ℚ) (h : (g q).Dom), ∃ n : ℕ, (q, (g q).get h) ∈ pts n)

/-- Unfolding identity for `IsGraphApproxSeq`. -/
theorem isGraphApproxSeq_def (g : ℚ →. ℚ) (pts : ℕ → List (ℚ × ℚ)) :
    IsGraphApproxSeq g pts =
      (Computable pts ∧
        (∀ n : ℕ, ((pts n).map Prod.fst).Pairwise (· < ·)) ∧
        (∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → p ∈ pts (n + 1)) ∧
        (∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → ∃ h : (g p.1).Dom, p.2 = (g p.1).get h) ∧
        (∀ (q : ℚ) (h : (g q).Dom), ∃ n : ℕ, (q, (g q).get h) ∈ pts n)) := by rfl

@[simp, grind =]
theorem isGraphApproxSeq_iff {g : ℚ →. ℚ} {pts : ℕ → List (ℚ × ℚ)} :
    IsGraphApproxSeq g pts ↔
      Computable pts ∧
      (∀ n : ℕ, ((pts n).map Prod.fst).Pairwise (· < ·)) ∧
      (∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → p ∈ pts (n + 1)) ∧
      (∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → ∃ h : (g p.1).Dom, p.2 = (g p.1).get h) ∧
      (∀ (q : ℚ) (h : (g q).Dom), ∃ n : ℕ, (q, (g q).get h) ∈ pts n) := Iff.rfl

private def insertPtSorted (p : ℚ × ℚ) (l : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  (l.filter fun q ↦ decide (q.1 < p.1)) ++ p :: (l.filter fun q ↦ decide (p.1 < q.1))

private lemma mem_insertPtSorted_sub {p r : ℚ × ℚ} {l : List (ℚ × ℚ)}
    (hr : r ∈ insertPtSorted p l) : r = p ∨ r ∈ l := by
  simp only [insertPtSorted, List.mem_append, List.mem_cons, List.mem_filter] at hr
  rcases hr with ⟨hrl, _⟩ | rfl | ⟨hrl, _⟩
  · exact Or.inr hrl
  · exact Or.inl rfl
  · exact Or.inr hrl

private lemma self_mem_insertPtSorted (p : ℚ × ℚ) (l : List (ℚ × ℚ)) :
    p ∈ insertPtSorted p l := by
  simp [insertPtSorted]

private lemma pairwise_fst_insertPtSorted (p : ℚ × ℚ) {l : List (ℚ × ℚ)}
    (hl : (l.map Prod.fst).Pairwise (· < ·)) :
    ((insertPtSorted p l).map Prod.fst).Pairwise (· < ·) := by
  have hlt : (((l.filter fun q ↦ decide (q.1 < p.1)).map Prod.fst)).Pairwise (· < ·) :=
    hl.sublist ((List.filter_sublist).map _)
  have hgt : (((l.filter fun q ↦ decide (p.1 < q.1)).map Prod.fst)).Pairwise (· < ·) :=
    hl.sublist ((List.filter_sublist).map _)
  simp only [insertPtSorted, List.map_append, List.map_cons]
  rw [List.pairwise_append]
  refine ⟨hlt, List.pairwise_cons.mpr ⟨?_, hgt⟩, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · intro x hx y hy
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    have hqp : q.1 < p.1 := of_decide_eq_true (List.mem_filter.mp hq).2
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hqp
    · rcases List.mem_map.mp hy' with ⟨r, hr, rfl⟩
      exact hqp.trans (of_decide_eq_true (List.mem_filter.mp hr).2)

private lemma computable_filter_pts {P : (ℚ × ℚ) → (ℚ × ℚ) → Bool} (hP : Computable₂ P) :
    Computable₂ fun (p : ℚ × ℚ) (l : List (ℚ × ℚ)) ↦ l.filter (P p) := by
  have hstep : Computable₂ fun (pl : (ℚ × ℚ) × List (ℚ × ℚ)) (q : ℚ × ℚ) ↦
      cond (P pl.1 q) [q] ([] : List (ℚ × ℚ)) :=
    Computable₂.mk <| Computable.cond
      (hP.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.list_cons.comp Computable.snd (Computable.const []))
      (Computable.const [])
  have haux : Computable fun pl : (ℚ × ℚ) × List (ℚ × ℚ) ↦
      (pl.2.map fun q ↦ cond (P pl.1 q) [q] []).flatten :=
    Primrec.list_flatten.to_comp.comp (Computable.list_map Computable.snd hstep)
  refine Computable₂.mk <| haux.of_eq fun ⟨p, l⟩ ↦ ?_
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.flatten_cons, List.filter_cons, ih]
    cases P p q <;> rfl

private lemma computable_insertPtSorted : Computable₂ insertPtSorted := by
  have hlt1 : Computable₂ fun p q : ℚ × ℚ ↦ decide (q.1 < p.1) :=
    Computable₂.mk <| computable_decide_rat_lt
      (Computable.fst.comp Computable.snd) (Computable.fst.comp Computable.fst)
  have hlt2 : Computable₂ fun p q : ℚ × ℚ ↦ decide (p.1 < q.1) :=
    Computable₂.mk <| computable_decide_rat_lt
      (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  exact Computable₂.mk <| Computable.list_append.comp
    ((computable_filter_pts hlt1).comp Computable.fst Computable.snd)
    (Computable.list_cons.comp Computable.fst
      ((computable_filter_pts hlt2).comp Computable.fst Computable.snd))

private def encRat : ℚ → ℕ := @Encodable.encode ℚ Primcodable.toEncodable

private def decRat : ℕ → Option ℚ := @Encodable.decode ℚ Primcodable.toEncodable

private lemma computable_encRat : Computable encRat := Computable.encode

private lemma computable_decRat : Computable decRat := Computable.decode

private lemma decRat_encRat (q : ℚ) : decRat (encRat q) = some q :=
  @Encodable.encodek ℚ Primcodable.toEncodable q

private def stageGraphOpt (c : Nat.Partrec.Code) (s : ℕ) : Option (ℚ × ℚ) :=
  Option.bind (decRat s.unpair.1) fun q ↦
    Option.bind (Nat.Partrec.Code.evaln s.unpair.2 c s.unpair.1) fun m ↦
      Option.map (fun y ↦ (q, y)) (decRat m)

private lemma computable_stageGraphOpt_aux {dec : ℕ → Option ℚ} (hdec : Computable dec)
    {ev : ℕ → Option ℕ} (hev : Computable ev) :
    Computable fun s : ℕ ↦
      Option.bind (dec s.unpair.1) fun q ↦
        Option.bind (ev s) fun m ↦ Option.map (fun y ↦ (q, y)) (dec m) := by
  have hk : Computable fun s : ℕ ↦ s.unpair.1 := Computable.fst.comp Computable.unpair
  have hinner : Computable₂ fun (sq : ℕ × ℚ) (m : ℕ) ↦ Option.map (fun y ↦ (sq.2, y)) (dec m) :=
    Computable₂.mk <| Computable.option_map (hdec.comp Computable.snd)
      (Computable₂.mk <|
        (Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd)
  have hmid : Computable₂ fun (s : ℕ) (q : ℚ) ↦
      Option.bind (ev s) fun m ↦ Option.map (fun y ↦ (q, y)) (dec m) :=
    Computable₂.mk <| Computable.option_bind (hev.comp Computable.fst) hinner
  exact Computable.option_bind (hdec.comp hk) hmid

private lemma computable_stageGraphOpt (c : Nat.Partrec.Code) :
    Computable (stageGraphOpt c) := by
  have hk : Computable fun s : ℕ ↦ s.unpair.1 := Computable.fst.comp Computable.unpair
  have hfuel : Computable fun s : ℕ ↦ s.unpair.2 := Computable.snd.comp Computable.unpair
  have heval :=
    Nat.Partrec.Code.primrec_evaln.to_comp.comp ((hfuel.pair (Computable.const c)).pair hk)
  exact (computable_stageGraphOpt_aux computable_decRat heval).of_eq fun _ ↦ rfl

private def graphPtsAux (c : Nat.Partrec.Code) : ℕ → List (ℚ × ℚ)
  | 0 => []
  | s + 1 =>
    match stageGraphOpt c s with
    | none => graphPtsAux c s
    | some p => insertPtSorted p (graphPtsAux c s)

private lemma computable_graphPtsAux (c : Nat.Partrec.Code) : Computable (graphPtsAux c) := by
  have hstep := Computable.option_casesOn
    (o := fun p : ℕ × (ℕ × List (ℚ × ℚ)) ↦ stageGraphOpt c p.2.1)
    (f := fun p ↦ p.2.2) (g := fun p pt ↦ insertPtSorted pt p.2.2)
    ((computable_stageGraphOpt c).comp (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (Computable₂.mk <| computable_insertPtSorted.comp
      Computable.snd (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  refine (Computable.nat_rec Computable.id (Computable.const ([] : List (ℚ × ℚ)))
    hstep.to₂).of_eq fun n ↦ ?_
  dsimp only [id]
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [graphPtsAux] at ih ⊢; rw [ih]; cases stageGraphOpt c n <;> rfl

/-- Every partial computable function `g : ℚ →. ℚ` admits a computable sequence of strictly
first-coordinate-sorted finite stage lists whose union is the graph of `g`. -/
theorem exists_computable_graph_approx {g : ℚ →. ℚ} (hg : Partrec g) :
    ∃ pts : ℕ → List (ℚ × ℚ), Computable pts ∧
      (∀ n : ℕ, ((pts n).map Prod.fst).Pairwise (· < ·)) ∧
      (∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → p ∈ pts (n + 1)) ∧
      (∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → ∃ h : (g p.1).Dom, p.2 = (g p.1).get h) ∧
      (∀ (q : ℚ) (h : (g q).Dom), ∃ n : ℕ, (q, (g q).get h) ∈ pts n) := by
  let fNat : ℕ →. ℕ := fun k ↦ (decRat k : Part ℚ).bind fun q ↦ (g q).map encRat
  have hfNat : Partrec fNat :=
    (computable_decRat.ofOption.bind
      ((hg.comp Computable.snd).map (computable_encRat.comp Computable.snd).to₂).to₂).of_eq
      fun _ ↦ rfl
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hfNat)
  have hstage_sound : ∀ {s : ℕ} {p : ℚ × ℚ},
      stageGraphOpt c s = some p → ∃ h : (g p.1).Dom, p.2 = (g p.1).get h := by
    intro s p hs
    simp only [stageGraphOpt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hs
    rcases hs with ⟨q, hdec_k, m, heval_m, y, hdec_m, rfl⟩
    have hm_eval : m ∈ c.eval s.unpair.1 := Nat.Partrec.Code.evaln_sound heval_m
    rw [hc] at hm_eval
    simp only [fNat, hdec_k, Part.coe_some, Part.bind_some, Part.mem_map_iff] at hm_eval
    rcases hm_eval with ⟨y', hy', rfl⟩
    rw [decRat_encRat] at hdec_m; injection hdec_m with hy_eq; subst hy_eq
    exact ⟨hy'.fst, (Part.get_eq_of_mem hy' hy'.fst).symm⟩
  have hsound : ∀ (n : ℕ) (p : ℚ × ℚ),
      p ∈ graphPtsAux c n → ∃ h : (g p.1).Dom, p.2 = (g p.1).get h := by
    intro n; induction n with
    | zero => intro _ hp; simp [graphPtsAux] at hp
    | succ n ih =>
      intro r hr; simp only [graphPtsAux] at hr
      cases hs : stageGraphOpt c n with
      | none => rw [hs] at hr; exact ih r hr
      | some p =>
        rw [hs] at hr
        exact (mem_insertPtSorted_sub hr).elim (fun h ↦ h ▸ hstage_sound hs) (ih r)
  have hpw : ∀ n : ℕ, (((graphPtsAux c n).map Prod.fst).Pairwise (· < ·)) := by
    intro n; induction n with
    | zero => simp [graphPtsAux]
    | succ n ih =>
      simp only [graphPtsAux]
      cases stageGraphOpt c n with
      | none => exact ih
      | some p => exact pairwise_fst_insertPtSorted p ih
  have hmono : ∀ (n : ℕ) (r : ℚ × ℚ), r ∈ graphPtsAux c n → r ∈ graphPtsAux c (n + 1) := by
    intro n r hr; simp only [graphPtsAux]
    cases hs : stageGraphOpt c n with
    | none => exact hr
    | some p =>
      rcases lt_trichotomy r.1 p.1 with hlt | heq | hgt
      · simp only [insertPtSorted, List.mem_append, List.mem_filter, decide_eq_true_eq]
        exact Or.inl ⟨hr, hlt⟩
      · obtain ⟨_, hr_eq⟩ := hsound n r hr; obtain ⟨_, hp_eq⟩ := hstage_sound hs
        have hrp : r = p := Prod.ext heq (by simp [hr_eq, hp_eq, heq])
        exact hrp ▸ self_mem_insertPtSorted p _
      · simp only [insertPtSorted, List.mem_append, List.mem_cons, List.mem_filter,
          decide_eq_true_eq]
        exact Or.inr (Or.inr ⟨hr, hgt⟩)
  have hcomp : ∀ (q : ℚ) (h : (g q).Dom), ∃ n : ℕ, (q, (g q).get h) ∈ graphPtsAux c n := by
    intro q h
    let k : ℕ := encRat q; let m : ℕ := encRat ((g q).get h)
    have hm_eval : m ∈ c.eval k := by
      rw [hc]
      simp only [fNat, k, decRat_encRat, Part.coe_some, Part.bind_some, Part.mem_map_iff]
      exact ⟨(g q).get h, Part.get_mem h, rfl⟩
    obtain ⟨fuel, hfuel⟩ := Nat.Partrec.Code.evaln_complete.mp hm_eval
    have hfuel_eq : Nat.Partrec.Code.evaln fuel c k = some m := Option.mem_def.mp hfuel
    refine ⟨Nat.pair k fuel + 1, ?_⟩
    have hs : stageGraphOpt c (Nat.pair k fuel) = some (q, (g q).get h) := by
      simp [stageGraphOpt, Nat.unpair_pair, k, m, hfuel_eq, decRat_encRat]
    simp only [graphPtsAux, hs]; exact self_mem_insertPtSorted _ _
  exact ⟨graphPtsAux c, computable_graphPtsAux c, hpw, hmono, hsound, hcomp⟩

/-- Bundled `IsGraphApproxSeq` wrapper around `exists_computable_graph_approx`. -/
theorem exists_isGraphApproxSeq {g : ℚ →. ℚ} (hg : Partrec g) :
    ∃ pts : ℕ → List (ℚ × ℚ), IsGraphApproxSeq g pts :=
  exists_computable_graph_approx hg

/-- Stage monotonicity across arbitrary index inequalities `m ≤ n`. -/
theorem IsGraphApproxSeq.mem_of_le {g : ℚ →. ℚ} {pts : ℕ → List (ℚ × ℚ)}
    (hpts : IsGraphApproxSeq g pts) {m n : ℕ} (hmn : m ≤ n) {p : ℚ × ℚ} (hp : p ∈ pts m) :
    p ∈ pts n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hp
  | succ k _ ih => exact hpts.2.2.1 k p ih

/-- Every pair in `pts n` lies in the domain of `g` and evaluates to `partRatVal g`. -/
theorem IsGraphApproxSeq.dom_and_snd_eq_partRatVal {g : ℚ →. ℚ} {pts : ℕ → List (ℚ × ℚ)}
    (hpts : IsGraphApproxSeq g pts) {n : ℕ} {p : ℚ × ℚ} (hp : p ∈ pts n) :
    (g p.1).Dom ∧ p.2 = partRatVal g p.1 := by
  obtain ⟨h, hp2⟩ := hpts.2.2.2.1 n p hp
  exact ⟨h, hp2.trans (partRatVal_eq_get h).symm⟩

/-- Finite set $Q_n \subseteq \mathbb{Q}$ of first coordinates present in `pts n` at stage `n`. -/
def domFinsetSeq (pts : ℕ → List (ℚ × ℚ)) (n : ℕ) : Finset ℚ :=
  ((pts n).map Prod.fst).toFinset

/-- Unfolding identity for `domFinsetSeq`. -/
theorem domFinsetSeq_def (pts : ℕ → List (ℚ × ℚ)) (n : ℕ) :
    domFinsetSeq pts n = ((pts n).map Prod.fst).toFinset := by rfl

@[simp, grind =]
theorem mem_domFinsetSeq_iff {pts : ℕ → List (ℚ × ℚ)} {n : ℕ} {q : ℚ} :
    q ∈ domFinsetSeq pts n ↔ ∃ y : ℚ, (q, y) ∈ pts n := by simp [domFinsetSeq_def]

/-- `domFinsetSeq pts` is monotone in `n` whenever `pts` grows monotonically in elements. -/
theorem domFinsetSeq_mono {pts : ℕ → List (ℚ × ℚ)}
    (hmono : ∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → p ∈ pts (n + 1)) :
    Monotone (domFinsetSeq pts) :=
  monotone_nat_of_le_succ fun n _ hq ↦ by
    rcases mem_domFinsetSeq_iff.mp hq with ⟨y, hy⟩
    exact mem_domFinsetSeq_iff.mpr ⟨y, hmono n (_, y) hy⟩

/-- Sorting `domFinsetSeq pts n` under `(· ≤ ·)` recovers `(pts n).map Prod.fst` whenever `pts n`
has strictly increasing first coordinates. -/
theorem sort_domFinsetSeq {pts : ℕ → List (ℚ × ℚ)} {n : ℕ}
    (hfst : ((pts n).map Prod.fst).Pairwise (· < ·)) :
    (domFinsetSeq pts n).sort (· ≤ ·) = (pts n).map Prod.fst := by
  rw [domFinsetSeq_def]
  exact (List.toFinset_sort (· ≤ ·) (hfst.imp ne_of_lt)).mpr (hfst.imp le_of_lt)

/-- Pairing the sorted elements of `domFinsetSeq pts n` with `partRatVal g` recovers `pts n`
identically for any `IsGraphApproxSeq g pts`. -/
theorem IsGraphApproxSeq.map_partRatVal_sort_domFinsetSeq {g : ℚ →. ℚ}
    {pts : ℕ → List (ℚ × ℚ)} (hpts : IsGraphApproxSeq g pts) (n : ℕ) :
    (((domFinsetSeq pts n).sort (· ≤ ·)).map fun q ↦ (q, partRatVal g q)) = pts n := by
  rw [sort_domFinsetSeq (hpts.2.1 n), List.map_map]
  conv_rhs => rw [← List.map_id (pts n)]
  exact List.map_congr_left fun p hp ↦ Prod.ext rfl (hpts.dom_and_snd_eq_partRatVal hp).2.symm

/-! ### Stage and level test unions and Lebesgue measure bounds -/

/-- The real union $Y_i^n$ of all closed test intervals generated by `pts n` at level `i`. -/
def boundedStageSet (pts : ℕ → List (ℚ × ℚ)) (i n : ℕ) : Set ℝ := boundedUnion i (pts n)

/-- Unfolding identity for `boundedStageSet`. -/
theorem boundedStageSet_def (pts : ℕ → List (ℚ × ℚ)) (i n : ℕ) :
    boundedStageSet pts i n = boundedUnion i (pts n) := by rfl

/-- The countable level union $Y_i = \bigcup_{n \in \mathbb{N}} Y_i^n$ at level `i`. -/
def boundedLevelSet (pts : ℕ → List (ℚ × ℚ)) (i : ℕ) : Set ℝ := ⋃ n : ℕ, boundedStageSet pts i n

/-- Unfolding identity for `boundedLevelSet`. -/
theorem boundedLevelSet_def (pts : ℕ → List (ℚ × ℚ)) (i : ℕ) :
    boundedLevelSet pts i = ⋃ n : ℕ, boundedStageSet pts i n := by rfl

@[simp, grind =]
theorem mem_boundedLevelSet_iff {pts : ℕ → List (ℚ × ℚ)} {i : ℕ} {x : ℝ} :
    x ∈ boundedLevelSet pts i ↔ ∃ n : ℕ, x ∈ boundedStageSet pts i n := by
  rw [boundedLevelSet_def, Set.mem_iUnion]

/-- One-step inclusion $Y_i^n \subseteq Y_i^{n+1}$ between consecutive stages. -/
theorem boundedStageSet_mono_succ {pts : ℕ → List (ℚ × ℚ)} (i n : ℕ)
    (hmono : ∀ p ∈ pts n, p ∈ pts (n + 1)) :
    boundedStageSet pts i n ⊆ boundedStageSet pts i (n + 1) := by
  rw [boundedStageSet_def, boundedStageSet_def]; exact boundedUnion_mono hmono

/-- Stage monotonicity $m \le n \implies Y_i^m \subseteq Y_i^n$ across all stages. -/
theorem boundedStageSet_mono {pts : ℕ → List (ℚ × ℚ)} (i : ℕ)
    (hmono : ∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → p ∈ pts (n + 1)) :
    Monotone (boundedStageSet pts i) :=
  monotone_nat_of_le_succ fun n ↦ boundedStageSet_mono_succ i n (hmono n)

/-- For any monotone translation function `g` and stage sequence `pts` sound for the graph of `g`,
each finite stage union $Y_i^n$ has Lebesgue measure strictly less than $2^{-(i+1)}$. -/
theorem volume_boundedStageSet_lt {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsMonotoneTranslationFn g β α) {pts : ℕ → List (ℚ × ℚ)}
    (hsound : ∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → ∃ h : (g p.1).Dom, p.2 = (g p.1).get h)
    (i n : ℕ) :
    volume (boundedStageSet pts i n) < (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
  obtain ⟨htrans, hmono_g⟩ := isMonotoneTranslationFn_iff.mp hg
  obtain ⟨_, _, hunit, _, _⟩ := isTranslationFn_iff.mp htrans
  rw [boundedStageSet_def]
  refine volume_boundedUnion_lt (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_)
  · obtain ⟨h, hp2⟩ := hsound n p hp; obtain ⟨h1, h2, h3, h4⟩ := hunit p.1 h
    exact ⟨h1, h2, hp2 ▸ h3, hp2 ▸ h4⟩
  · obtain ⟨hp_dom, hp2⟩ := hsound n p hp; obtain ⟨hq_dom, hq2⟩ := hsound n q hq
    rw [hp2, hq2]; exact hmono_g hp_dom hq_dom hpq

/-- For any monotone translation function `g` and monotone graph-sound sequence `pts`, the full
level union $Y_i = \bigcup_n Y_i^n$ has Lebesgue measure at most $2^{-(i+1)}$. -/
theorem volume_boundedLevelSet_le {g : ℚ →. ℚ} {β α : ℝ}
    (hg : IsMonotoneTranslationFn g β α) {pts : ℕ → List (ℚ × ℚ)}
    (hmono : ∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → p ∈ pts (n + 1))
    (hsound : ∀ (n : ℕ) (p : ℚ × ℚ), p ∈ pts n → ∃ h : (g p.1).Dom, p.2 = (g p.1).get h)
    (i : ℕ) :
    volume (boundedLevelSet pts i) ≤ (2 : ℝ≥0∞)⁻¹ ^ (i + 1) := by
  rw [boundedLevelSet_def, (boundedStageSet_mono i hmono).measure_iUnion]
  exact iSup_le fun n ↦ (volume_boundedStageSet_lt hg hsound i n).le

/-! ### Solovay reducibility from avoiding $Y_i$ and counterexample to $2^{-i}$ -/

/-- If $\beta \in (0, 1)$ avoids $Y_i$, then every rational $q \in [0, \beta)$ satisfies the sharp
difference bound $\alpha - g(q) \le 2^{i+1}(\beta - q)$. -/
theorem le_two_pow_succ_of_not_mem_boundedLevelSet {g : ℚ →. ℚ} {β α : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hg : IsMonotoneTranslationFn g β α)
    {pts : ℕ → List (ℚ × ℚ)} (hpts : IsGraphApproxSeq g pts) {i : ℕ}
    (hnot : β ∉ boundedLevelSet pts i) (q : ℚ) (hq0 : 0 ≤ q) (hqβ : (q : ℝ) < β) :
    ∃ h : (g q).Dom, α - ((g q).get h : ℝ) ≤ (2 : ℝ) ^ (i + 1) * (β - (q : ℝ)) := by
  obtain ⟨htrans, _⟩ := isMonotoneTranslationFn_iff.mp hg
  obtain ⟨_, _, _, hdom_lt, htend⟩ := isTranslationFn_iff.mp htrans
  obtain ⟨hq_dom, _⟩ := hdom_lt q hq0 hqβ
  refine ⟨hq_dom, ?_⟩
  by_contra hgt; push Not at hgt
  let ε : ℝ := α - ((g q).get hq_dom : ℝ) - (2 : ℝ) ^ (i + 1) * (β - (q : ℝ))
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨δ, hδβ, hclose⟩ := tendsto_ratLeftFilter_iff.mp htend ε hε
  obtain ⟨p, hlo_p, hpβ⟩ := exists_rat_btwn (max_lt hqβ hδβ)
  have hqp : q < p := Rat.cast_lt.mp (lt_of_le_of_lt (le_max_left _ _) hlo_p)
  have hp0 : 0 ≤ p := hq0.trans hqp.le
  have hδp : δ < (p : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlo_p
  obtain ⟨hp_dom, _⟩ := hdom_lt p hp0 hpβ
  have hdist : |(((g p).get hp_dom : ℝ) - α)| < ε := by
    simpa only [partRatVal_eq_get hp_dom] using hclose p hδp hpβ
  have hlow : α - ε < ((g p).get hp_dom : ℝ) := by linarith [(abs_lt.mp hdist).1]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
  have hslope : (2 : ℝ) ^ (i + 1) * (β - (q : ℝ)) <
      ((g p).get hp_dom : ℝ) - ((g q).get hq_dom : ℝ) := by dsimp only [ε] at hlow; linarith
  have hβ_bound : β < (q : ℝ) +
      (((g p).get hp_dom : ℝ) - ((g q).get hq_dom : ℝ)) / (2 : ℝ) ^ (i + 1) := by
    linarith [(lt_div_iff₀' hpow).mpr hslope]
  obtain ⟨n₁, hn₁⟩ := hpts.2.2.2.2 q hq_dom; obtain ⟨n₂, hn₂⟩ := hpts.2.2.2.2 p hp_dom
  have hmem_q := hpts.mem_of_le (le_max_left n₁ n₂) hn₁
  have hmem_p := hpts.mem_of_le (le_max_right n₁ n₂) hn₂
  have hmem_stage : β ∈ boundedStageSet pts i (max n₁ n₂) := by
    rw [boundedStageSet_def]
    exact mem_boundedUnion_of_lt_bound hmem_q hmem_p hqp hp0 hpβ hβ.2 hβ_bound
  exact hnot (mem_boundedLevelSet_iff.mpr ⟨max n₁ n₂, hmem_stage⟩)

/-- If $\beta \in (0, 1)$ avoids $Y_i$, then $\alpha$ is Solovay reducible to $\beta$ via $g$ with
every Solovay constant $c > 2^{i+1}$. -/
theorem solovayRedVia_of_not_mem_boundedLevelSet_of_gt {g : ℚ →. ℚ} {β α c : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hg : IsMonotoneTranslationFn g β α)
    {pts : ℕ → List (ℚ × ℚ)} (hpts : IsGraphApproxSeq g pts) {i : ℕ}
    (hnot : β ∉ boundedLevelSet pts i) (hc : (2 : ℝ) ^ (i + 1) < c) :
    SolovayRedVia α β c g := by
  obtain ⟨htrans, _⟩ := isMonotoneTranslationFn_iff.mp hg
  obtain ⟨_, _, _, hdom_lt, _⟩ := isTranslationFn_iff.mp htrans
  rw [solovayRedVia_iff]
  refine ⟨htrans, fun q hq0 hqβ ↦ ?_⟩
  obtain ⟨h, hle⟩ := le_two_pow_succ_of_not_mem_boundedLevelSet hβ hg hpts hnot q hq0 hqβ
  obtain ⟨h', hlt_α⟩ := hdom_lt q hq0 hqβ
  have hget_eq : (g q).get h = (g q).get h' := rfl
  have hlt_c := mul_lt_mul_of_pos_right hc (sub_pos.mpr hqβ)
  exact ⟨h, by rw [hget_eq]; linarith, hle.trans_lt hlt_c⟩

/-- Repaired implication from avoiding $Y_i$: if $\beta \in (0, 1)$ avoids $Y_i$, then $\alpha$ is
Solovay reducible to $\beta$ via $g$ with Solovay constant $2^{i+2}$. -/
theorem solovayRedVia_of_not_mem_boundedLevelSet {g : ℚ →. ℚ} {β α : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hg : IsMonotoneTranslationFn g β α)
    {pts : ℕ → List (ℚ × ℚ)} (hpts : IsGraphApproxSeq g pts) {i : ℕ}
    (hnot : β ∉ boundedLevelSet pts i) :
    SolovayRedVia α β ((2 : ℝ) ^ (i + 2)) g :=
  solovayRedVia_of_not_mem_boundedLevelSet_of_gt hβ hg hpts hnot
    (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self (i + 1)))

private def counterexampleTransOpt (q : ℚ) : Option ℚ :=
  cond (decide (0 ≤ q) && decide (q < 2⁻¹)) (some ((3 / 2 : ℚ) * q)) none

private lemma computable_counterexampleTransOpt : Computable counterexampleTransOpt :=
  Computable.cond
    (computable_bool_and
      (computable_decide_rat_le (Computable.const 0) Computable.id)
      (computable_decide_rat_lt Computable.id (Computable.const (2⁻¹ : ℚ))))
    (Computable.option_some.comp
      (computable_rat_mul.comp (Computable.const (3 / 2 : ℚ)) Computable.id))
    (Computable.const none)

/-- Counterexample on genuine Martin-Löf random reals $\alpha, \beta \in (0, 1)$ showing that
avoiding $Y_i$ does not imply `SolovayRedVia α β ((2 : ℝ)⁻¹ ^ i) g` for any $i \in \mathbb{N}$. -/
theorem solovayRedVia_two_neg_i_counterexample :
    ∃ (α β : ℝ) (g : ℚ →. ℚ) (pts : ℕ → List (ℚ × ℚ)),
      α ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsRealMartinLofRandom α ∧ IsRealMartinLofRandom β ∧
      IsMonotoneTranslationFn g β α ∧ IsGraphApproxSeq g pts ∧
      (∀ i : ℕ, boundedLevelSet pts i = ∅) ∧
      (∀ i : ℕ, β ∉ boundedLevelSet pts i) ∧
      (∀ i : ℕ, ¬ SolovayRedVia α β ((2 : ℝ)⁻¹ ^ i) g) := by
  obtain ⟨x, hxIoo, hx_rand⟩ := exists_isRealMartinLofRandom_Ioo
  let β : ℝ := ((2⁻¹ : ℚ) : ℝ) * x
  let α : ℝ := ((3 / 2 : ℚ) : ℝ) * β
  let g : ℚ →. ℚ := fun q ↦ (counterexampleTransOpt q : Part ℚ)
  have hβ_Ioo : β ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [β]; push_cast; exact ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩
  have hβ_half : β < ((2⁻¹ : ℚ) : ℝ) := by dsimp only [β]; push_cast; linarith [hxIoo.2]
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [α, β]; push_cast; exact ⟨by linarith [hxIoo.1], by linarith [hxIoo.2]⟩
  have hβ_rand : IsRealMartinLofRandom β :=
    (isRealMartinLofRandom_mul_rat_pos_iff (by norm_num : (0 : ℚ) < 2⁻¹)).mpr hx_rand
  have hα_rand : IsRealMartinLofRandom α :=
    (isRealMartinLofRandom_mul_rat_pos_iff (by norm_num : (0 : ℚ) < 3 / 2)).mpr hβ_rand
  have hg_part : Partrec g := computable_counterexampleTransOpt.ofOption
  have hg_spec : ∀ q : ℚ, (∀ h : (g q).Dom, 0 ≤ q ∧ q < 2⁻¹ ∧ (g q).get h = (3 / 2 : ℚ) * q) ∧
      (0 ≤ q → q < 2⁻¹ → (g q).Dom) := fun q ↦ ⟨fun h ↦ by
        dsimp only [g, counterexampleTransOpt] at h ⊢
        by_cases h0 : 0 ≤ q
        · by_cases hhalf : q < 2⁻¹ <;> [simp [h0, hhalf]; simp [h0, hhalf] at h]
        · simp [h0] at h,
      fun h0 hhalf ↦ by dsimp only [g, counterexampleTransOpt]; simp [h0, hhalf]⟩
  have hsol2 : SolovayRedVia α β 2 g := by
    refine solovayRedVia_of_solovay_cond hβ_Ioo.1 hg_part (fun q h ↦ ?_) (fun q hq0 hqβ ↦ ?_)
    · obtain ⟨h0, hhalf, hval⟩ := (hg_spec q).1 h
      exact ⟨h0, by linarith, by rw [hval]; linarith, by rw [hval]; linarith⟩
    · have hdom : (g q).Dom := (hg_spec q).2 hq0 (Rat.cast_lt.mp (hqβ.trans hβ_half))
      obtain ⟨_, _, hval⟩ := (hg_spec q).1 hdom
      exact ⟨hdom, by rw [hval]; dsimp only [α]; push_cast; linarith,
        by rw [hval]; dsimp only [α]; push_cast; linarith⟩
  have hg_mono : IsMonotoneTranslationFn g β α := by
    rw [isMonotoneTranslationFn_iff]
    refine ⟨(solovayRedVia_iff.mp hsol2).1, fun p q hp hq hpq ↦ ?_⟩
    rw [((hg_spec p).1 hp).2.2, ((hg_spec q).1 hq).2.2]; linarith
  obtain ⟨pts, hpts⟩ := exists_isGraphApproxSeq hg_part
  have hempty : ∀ i : ℕ, boundedLevelSet pts i = ∅ := fun i ↦ by
    rw [boundedLevelSet_def, Set.iUnion_eq_empty]; intro n
    rw [boundedStageSet_def, boundedUnion_def]
    suffices hnil : boundedTestList i (pts n) = [] by simp [hnil]
    rw [boundedTestList_def, List.flatMap_eq_nil_iff]; intro p hp
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]; intro q hq
    simp only [decide_eq_true_eq, not_and, not_le]; intro hpq
    obtain ⟨hp_dom, hp2⟩ := hpts.2.2.2.1 n p hp; obtain ⟨hq_dom, hq2⟩ := hpts.2.2.2.1 n q hq
    rw [hp2, hq2, ((hg_spec p.1).1 hp_dom).2.2, ((hg_spec q.1).1 hq_dom).2.2]
    have hpow_ge : (2 : ℚ) ≤ (2 : ℚ) ^ (i + 1) := by
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ i := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    have hmul := mul_le_mul_of_nonneg_right hpow_ge (sub_pos.mpr hpq).le
    linarith
  refine ⟨α, β, g, pts, hα_Ioo, hβ_Ioo, hα_rand, hβ_rand, hg_mono, hpts, hempty,
    fun i ↦ by simp [hempty i], fun i hsol ↦ ?_⟩
  obtain ⟨_, hcond⟩ := solovayRedVia_iff.mp hsol
  obtain ⟨h0_dom, _, hlt0⟩ := hcond 0 le_rfl (by simpa using hβ_Ioo.1)
  rw [((hg_spec 0).1 h0_dom).2.2] at hlt0
  have hpow_le : (2 : ℝ)⁻¹ ^ i ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hmul_le : (2 : ℝ)⁻¹ ^ i * (β - ((0 : ℚ) : ℝ)) ≤ 1 * β := by
    simpa using mul_le_mul_of_nonneg_right hpow_le hβ_Ioo.1.le
  dsimp only [α] at hlt0; push_cast at hlt0; linarith [hβ_Ioo.1]

/-! ### Boundedness of difference quotients for Martin-Löf random reals -/

/-- Every Martin-Löf random real $\beta \in (0, 1)$ avoids some level $Y_i$ of the boundedness
test associated with a monotone translation function `g` and computable graph approximation
`pts`. -/
theorem exists_level_not_mem_boundedLevelSet {g : ℚ →. ℚ} {β α : ℝ}
    (hrand : IsRealMartinLofRandom β) (hg : IsMonotoneTranslationFn g β α)
    {pts : ℕ → List (ℚ × ℚ)} (hpts : IsGraphApproxSeq g pts) :
    ∃ i : ℕ, β ∉ boundedLevelSet pts i := by
  let L : ℕ → ℕ → List (ℚ × ℚ) := fun i n ↦ boundedTestList i (pts n)
  have hL : Computable₂ L :=
    Computable₂.mk <| computable_boundedTestList.comp Computable.fst (hpts.1.comp Computable.snd)
  have hL_eq : ∀ i : ℕ,
      (⋃ n : ℕ, ⋃ p ∈ L i n, Set.Icc (p.1 : ℝ) (p.2 : ℝ)) = boundedLevelSet pts i := fun i ↦ by
    simp only [L, boundedLevelSet_def, boundedStageSet_def, boundedUnion_def]
  have hmeas : ∀ i : ℕ,
      volume (⋃ n : ℕ, ⋃ p ∈ L i n, Set.Icc (p.1 : ℝ) (p.2 : ℝ)) ≤ (2 : ℝ≥0∞)⁻¹ ^ (i + 1) :=
    fun i ↦ by rw [hL_eq i]; exact volume_boundedLevelSet_le hg hpts.2.2.1 hpts.2.2.2.1 i
  obtain ⟨i, hi⟩ := exists_not_mem_iUnion_Icc_of_isRealMartinLofRandom hL hmeas hrand
  exact ⟨i, hL_eq i ▸ hi⟩

/-- For every Martin-Löf random real $\beta \in (0, 1)$ and every nondecreasing translation
function $g$ from $\beta$ to $\alpha$, there exists $i \in \mathbb{N}$ such that $g$ witnesses
Solovay reducibility from $\alpha$ to $\beta$ with constant $2^{i+2}$. -/
theorem exists_level_solovayRedVia_of_isMonotoneTranslationFn {g : ℚ →. ℚ} {β α : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hrand : IsRealMartinLofRandom β)
    (hg : IsMonotoneTranslationFn g β α) :
    ∃ i : ℕ, SolovayRedVia α β ((2 : ℝ) ^ (i + 2)) g := by
  have hg_part : Partrec g := (isTranslationFn_iff.mp (isMonotoneTranslationFn_iff.mp hg).1).2.1
  obtain ⟨pts, hpts⟩ := exists_isGraphApproxSeq hg_part
  obtain ⟨i, hi⟩ := exists_level_not_mem_boundedLevelSet hrand hg hpts
  exact ⟨i, solovayRedVia_of_not_mem_boundedLevelSet hβ hg hpts hi⟩

/-- Every nondecreasing translation function $g$ from a Martin-Löf random real $\beta \in (0, 1)$
to any real $\alpha$ witnesses `SolovayRedVia α β c g` for some positive constant $c > 0$. -/
theorem exists_solovayRedVia_of_isMonotoneTranslationFn {g : ℚ →. ℚ} {β α : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hrand : IsRealMartinLofRandom β)
    (hg : IsMonotoneTranslationFn g β α) :
    ∃ c : ℝ, 0 < c ∧ SolovayRedVia α β c g := by
  obtain ⟨i, hi⟩ := exists_level_solovayRedVia_of_isMonotoneTranslationFn hβ hrand hg
  exact ⟨(2 : ℝ) ^ (i + 2), by positivity, hi⟩

/-- Existence of a nondecreasing translation function from a Martin-Löf random real
$\beta \in (0, 1)$ to $\alpha$ implies `MonotoneSolovayRed α β`. -/
theorem monotoneSolovayRed_of_isMonotoneTranslationFn {g : ℚ →. ℚ} {β α : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hrand : IsRealMartinLofRandom β)
    (hg : IsMonotoneTranslationFn g β α) :
    MonotoneSolovayRed α β := by
  obtain ⟨c, _, hc⟩ := exists_solovayRedVia_of_isMonotoneTranslationFn hβ hrand hg
  rw [monotoneSolovayRed_iff]
  exact ⟨c, monotoneSolovayRedWithConst_iff.mpr ⟨g, hg, hc⟩⟩

/-- Existence of a nondecreasing translation function from a Martin-Löf random real
$\beta \in (0, 1)$ to $\alpha$ implies `SolovayRed α β`. -/
theorem solovayRed_of_isMonotoneTranslationFn {g : ℚ →. ℚ} {β α : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hrand : IsRealMartinLofRandom β)
    (hg : IsMonotoneTranslationFn g β α) :
    SolovayRed α β := by
  obtain ⟨c, _, hc⟩ := exists_solovayRedVia_of_isMonotoneTranslationFn hβ hrand hg
  rw [solovayRed_iff]
  exact ⟨c, solovayRedWithConst_iff.mpr ⟨g, hc⟩⟩

/-- For every Martin-Löf random real $\beta \in (0, 1)$ and nondecreasing translation function $g$
from $\beta$ to $\alpha$, there exists $c > 0$ such that
$0 < (\alpha - g(q)) / (\beta - q) < c$ for all rationals $q \in [0, \beta)$. -/
theorem exists_quotient_bounds_of_isMonotoneTranslationFn {g : ℚ →. ℚ} {β α : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hrand : IsRealMartinLofRandom β)
    (hg : IsMonotoneTranslationFn g β α) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℚ, 0 ≤ q → (q : ℝ) < β →
      0 < (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)) ∧
        (α - (partRatVal g q : ℝ)) / (β - (q : ℝ)) < c := by
  obtain ⟨c, hc_pos, hsol⟩ := exists_solovayRedVia_of_isMonotoneTranslationFn hβ hrand hg
  obtain ⟨_, hcond⟩ := solovayRedVia_iff.mp hsol
  refine ⟨c, hc_pos, fun q hq0 hqβ ↦ ?_⟩
  obtain ⟨h, hpos, hlt⟩ := hcond q hq0 hqβ
  have hsub : 0 < β - (q : ℝ) := sub_pos.mpr hqβ
  rw [partRatVal_eq_get h]
  exact ⟨div_pos hpos hsub, (div_lt_iff₀ hsub).mpr hlt⟩

/-- Along `ratLeftFilter β`, the difference quotient $(\alpha - g(q)) / (\beta - q)$ of any
nondecreasing translation function from a Martin-Löf random real $\beta \in (0, 1)$ to $\alpha$ is
bounded both above and below. -/
theorem isBoundedUnder_quotient_of_isMonotoneTranslationFn {g : ℚ →. ℚ} {β α : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hrand : IsRealMartinLofRandom β)
    (hg : IsMonotoneTranslationFn g β α) :
    Filter.IsBoundedUnder (· ≤ ·) (ratLeftFilter β)
        (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ))) ∧
      Filter.IsBoundedUnder (· ≥ ·) (ratLeftFilter β)
        (fun q : ℚ ↦ (α - (partRatVal g q : ℝ)) / (β - (q : ℝ))) := by
  obtain ⟨c, _, hbound⟩ := exists_quotient_bounds_of_isMonotoneTranslationFn hβ hrand hg
  refine ⟨⟨c, ?_⟩, ⟨0, ?_⟩⟩
  · simp only [Filter.eventually_map, eventually_ratLeftFilter_iff]
    exact ⟨0, hβ.1, fun q hq0 hqβ ↦ (hbound q (Rat.cast_nonneg.mp hq0.le) hqβ).2.le⟩
  · simp only [Filter.eventually_map, eventually_ratLeftFilter_iff]
    exact ⟨0, hβ.1, fun q hq0 hqβ ↦ (hbound q (Rat.cast_nonneg.mp hq0.le) hqβ).1.le⟩

end Papers.arxiv_2407_14445
