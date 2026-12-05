module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Buss, Emre Yolcu, "Regular resolution
   effectively simulates resolution", arXiv:2402.15871, https://arxiv.org/abs/2402.15871.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import Papers.arxiv_2402_15871.Completeness
public import Papers.arxiv_2402_15871.EffectiveSimulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cook–Reckhow Proof Systems for Resolution and Regular Resolution, and Effective Simulation

This module packages general resolution and regular resolution as Cook–Reckhow proof systems
(`Cslib.Complexity.ProofSystem encCNF UNSAT`), defines effective simulation
(Definition 1.1; Pitassi–Santhanam 2010, Definition 2.5) and strict effective simulation
(Remark 1.2, Question 3.2), proves polynomial-time computability of `bussYolcuFormula`, and
establishes Theorem 3.1 (`regularResolution_effectivelySimulates_resolution`).

## Main definitions

* `Papers.arxiv_2402_15871.resolutionProofSystem`: Cook–Reckhow proof system for general
  resolution over `UNSAT`.
* `Papers.arxiv_2402_15871.regularResolutionProofSystem`: Cook–Reckhow proof system for regular
  resolution over `UNSAT` (with a polynomial-time checkable reachability-matrix certificate).
* `Papers.arxiv_2402_15871.EffectivelySimulates`: effective simulation
  (`def:effective-simulation`).
* `Papers.arxiv_2402_15871.StrictlyEffectivelySimulates`: strict effective simulation
  (Remark 1.2).
* `Papers.arxiv_2402_15871.RegularStrictlyEffectivelySimulatesResolution`: open problem stated in
  Question 3.2 (`qn:regular-strictly-effectively-general`).

## Main results

* `Papers.arxiv_2402_15871.computableInPolyTime_bussYolcuFormula`: `bussYolcuFormula` is
  computable in polynomial time in `|(encCNF φ)| + h`.
* `Papers.arxiv_2402_15871.regularResolution_effectivelySimulates_resolution`: regular resolution
  effectively simulates resolution (`thm:regular-effectively-general`).
-/

public section

namespace Papers.arxiv_2402_15871

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Raw encodings, decoders, and polynomial-time proof verifiers -/

/-- Raw encoded step justification: `none` for `.init`, `some ((i, j), x)` for `.resolve i j x`. -/
abbrev RawJust : Type := Option ((ℕ × ℕ) × ℕ)

/-- Raw encoded resolution step: clause paired with raw justification. -/
abbrev RawStep : Type := Clause ℕ × RawJust

/-- Raw resolution certificate: formula paired with its list of steps. -/
abbrev ResCert : Type := CNF ℕ × List RawStep

/-- Raw regular-resolution certificate: resolution certificate paired with a reachability matrix. -/
abbrev RegCert : Type := ResCert × List (List Bool)

/-- Convert a `RawStep` to a `ResStep ℕ`. -/
@[expose] def toResStep (s : RawStep) : ResStep ℕ :=
  match s.2 with
  | none => ⟨s.1, .init⟩
  | some ((i, j), x) => ⟨s.1, .resolve i j x⟩

/-- Convert a `ResStep ℕ` to a `RawStep`. -/
@[expose] def ofResStep (s : ResStep ℕ) : RawStep :=
  match s.just with
  | .init => (s.clause, none)
  | .resolve i j x => (s.clause, some ((i, j), x))

@[simp] theorem toResStep_ofResStep (s : ResStep ℕ) : toResStep (ofResStep s) = s := by
  obtain ⟨c, j⟩ := s
  cases j <;> rfl

@[simp] theorem toResStep_clause (s : RawStep) : (toResStep s).clause = s.1 := by
  rcases s with ⟨c, _ | ⟨⟨i, j⟩, x⟩⟩ <;> rfl

theorem toResStep_just_none {s : RawStep} (h : s.2 = none) :
    (toResStep s).just = .init := by
  rcases s with ⟨c, _ | ⟨⟨i, j⟩, x⟩⟩ <;> simp_all [toResStep]

theorem toResStep_just_some {s : RawStep} {i j x : ℕ} (h : s.2 = some ((i, j), x)) :
    (toResStep s).just = .resolve i j x := by
  rcases s with ⟨c, _ | ⟨⟨i', j'⟩, x'⟩⟩ <;> simp_all [toResStep]

@[simp] theorem ofResStep_fst (s : ResStep ℕ) : (ofResStep s).1 = s.clause := by
  rcases s with ⟨c, _ | ⟨i, j, x⟩⟩ <;> rfl

/-- Encoding of a clause over `ℕ` (matching `encCNF`). -/
abbrev encClauseNat : Clause ℕ ↪ List Bool :=
  encList (encPair encNat encBool)

/-- Encoding of `RawJust` with unary step indices and binary pivot variable. -/
abbrev encRawJust : RawJust ↪ List Bool :=
  encOption (encPair (encPair encUnary encUnary) encNat)

/-- Encoding of `RawStep`. -/
abbrev encRawStep : RawStep ↪ List Bool :=
  encPair encClauseNat encRawJust

/-- Encoding of `ResCert`. -/
abbrev encResCert : ResCert ↪ List Bool :=
  encPair encCNF (encList encRawStep)

/-- Encoding of `RegCert`. -/
abbrev encRegCert : RegCert ↪ List Bool :=
  encPair encResCert (encList (encList encBool))

/-- Total decoder for `ResCert`. -/
@[expose] def resCertDecoder : Decoder encResCert :=
  .pair cnfDecoder (.list (.pair (.list (.pair .nat .bool))
    (.option (.pair (.pair .unary .unary) .nat))))

/-- Total decoder for `RegCert`. -/
@[expose] def regCertDecoder : Decoder encRegCert :=
  .pair resCertDecoder (.list (.list .bool))

/-- Boolean subset test on clauses. -/
@[expose] def clauseSubsetBool (c₁ c₂ : Clause ℕ) : Bool :=
  c₁.all fun l => decide (l ∈ c₂)

/-- Boolean literal-set equality test on clauses. -/
@[expose] def clauseSetEqBool (c₁ c₂ : Clause ℕ) : Bool :=
  clauseSubsetBool c₁ c₂ && clauseSubsetBool c₂ c₁

theorem clauseSetEqBool_eq_true_iff {c₁ c₂ : Clause ℕ} :
    clauseSetEqBool c₁ c₂ = true ↔ Clause.SetEq c₁ c₂ := by
  simp only [clauseSetEqBool, clauseSubsetBool, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, Clause.setEq_iff]
  exact ⟨fun ⟨h1, h2⟩ l => ⟨h1 l, h2 l⟩, fun h => ⟨fun l hl => (h l).1 hl, fun l hl => (h l).2 hl⟩⟩

/-- Boolean checker for `IsResolvent c₁ c₂ r x`. -/
@[expose] def isResolventBool (c₁ c₂ r : Clause ℕ) (x : ℕ) : Bool :=
  decide ((x, true) ∈ c₁) && !decide ((x, false) ∈ c₁) &&
  decide ((x, false) ∈ c₂) && !decide ((x, true) ∈ c₂) &&
  (r.all fun l =>
    (decide (l ∈ c₁) && decide (l ≠ (x, true))) ||
    (decide (l ∈ c₂) && decide (l ≠ (x, false)))) &&
  (c₁.all fun l => decide (l = (x, true)) || decide (l ∈ r)) &&
  (c₂.all fun l => decide (l = (x, false)) || decide (l ∈ r))

theorem isResolventBool_eq_true_iff {c₁ c₂ r : Clause ℕ} {x : ℕ} :
    isResolventBool c₁ c₂ r x = true ↔ IsResolvent c₁ c₂ r x := by
  simp only [isResolventBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, isResolvent_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨h1, h2, h3, h4, fun l => ⟨h5 l, ?_⟩⟩
    rintro (⟨hl, hne⟩ | ⟨hl, hne⟩)
    · exact (h6 l hl).resolve_left hne
    · exact (h7 l hl).resolve_left hne
  · rintro ⟨h1, h2, h3, h4, hiff⟩
    refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun l hl => (hiff l).1 hl⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
    · by_cases heq : l = (x, true)
      · exact Or.inl heq
      · exact Or.inr ((hiff l).2 (Or.inl ⟨hl, heq⟩))
    · by_cases heq : l = (x, false)
      · exact Or.inl heq
      · exact Or.inr ((hiff l).2 (Or.inr ⟨hl, heq⟩))

/-- Boolean checker for a single step `(s, k)` of a resolution derivation. -/
@[expose] def checkResStep (φ : CNF ℕ) (raw : List RawStep) (s : RawStep) (k : ℕ) : Bool :=
  s.2.elim (φ.any fun c => clauseSetEqBool c s.1) fun t =>
    decide (t.1.1 < k) && decide (t.1.2 < k) &&
      isResolventBool (raw.getD t.1.1 ([], none)).1 (raw.getD t.1.2 ([], none)).1 s.1 t.2

/-- Boolean verifier for `IsResRefutation φ (raw.map toResStep)`. -/
@[expose] def checkResCert (cert : ResCert) : Bool :=
  let φ := cert.1
  let raw := cert.2
  !raw.isEmpty &&
  (raw.getD (raw.length - 1) ([], none)).1.isEmpty &&
  (raw.zipIdx.all fun sk => checkResStep φ raw sk.1 sk.2) &&
  (raw.zipIdx.all fun s₁ => raw.zipIdx.all fun s₂ =>
    decide (s₁.2 = s₂.2) || !clauseSetEqBool s₁.1.1 s₂.1.1)

/-- Boolean reachability-matrix regularity checker for `raw`. -/
@[expose] def checkReachMatrix (raw : List RawStep) (reach : List (List Bool)) : Bool :=
  let n := raw.length
  ((List.range n).all fun k => (reach.getD k []).getD k false) &&
  (raw.zipIdx.all fun sk =>
    sk.1.2.elim true fun t =>
      (List.range n).all fun m =>
        (!(reach.getD t.1.1 []).getD m false || (reach.getD sk.2 []).getD m false) &&
        (!(reach.getD t.1.2 []).getD m false || (reach.getD sk.2 []).getD m false) &&
        ((!(reach.getD t.1.1 []).getD m false && !(reach.getD t.1.2 []).getD m false) ||
          (raw.getD m ([], none)).2.elim true fun tm => decide (tm.2 ≠ t.2)))

/-- Boolean verifier for a regular resolution certificate. -/
@[expose] def checkRegCert (cert : RegCert) : Bool :=
  checkResCert cert.1 && checkReachMatrix cert.1.2 cert.2

theorem checkRegCert_eq_true_iff {cert : RegCert} :
    checkRegCert cert = true ↔
      checkResCert cert.1 = true ∧ checkReachMatrix cert.1.2 cert.2 = true := by
  simp [checkRegCert]

theorem checkResCert_eq_true_iff {φ : CNF ℕ} {raw : List RawStep} :
    checkResCert (φ, raw) = true ↔ IsResRefutation φ (raw.map toResStep) := by
  simp only [checkResCert, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.isEmpty_iff, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hne, hlast⟩, hsteps⟩, hdist⟩
    have hpos : 0 < raw.length := List.length_pos_of_ne_nil hne
    have hlast_lt : raw.length - 1 < raw.length := Nat.sub_lt hpos Nat.one_pos
    refine ⟨⟨?_, ?_⟩, by simpa using hpos, ?_⟩
    · intro k hk
      have hk_raw : k < raw.length := by simpa using hk
      have hmem : (raw[k], k) ∈ raw.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [hk_raw]
      have hchk := hsteps (raw[k], k) hmem
      refine ⟨hk, ?_⟩
      simp only [List.getElem_map, checkResStep] at hchk ⊢
      cases hj : raw[k].2 with
      | none =>
        rw [hj] at hchk
        rw [toResStep_just_none hj]
        simp only [Option.elim_none, List.any_eq_true, clauseSetEqBool_eq_true_iff] at hchk
        simpa [toResStep_clause] using hchk
      | some t =>
        obtain ⟨⟨i, j⟩, x⟩ := t
        rw [hj] at hchk
        rw [toResStep_just_some hj]
        simp only [Option.elim_some, Bool.and_eq_true, decide_eq_true_eq,
          isResolventBool_eq_true_iff] at hchk
        obtain ⟨⟨hi, hjk⟩, hres⟩ := hchk
        refine ⟨hi, hjk, ?_⟩
        have hgi : raw.getD i ([], none) = raw[i]'(hi.trans hk_raw) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hi.trans hk_raw)]
        have hgj : raw.getD j ([], none) = raw[j]'(hjk.trans hk_raw) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hjk.trans hk_raw)]
        rw [hgi, hgj] at hres
        simpa [toResStep_clause] using hres
    · intro i j hi hj hset
      have hi' : i < raw.length := by simpa using hi
      have hj' : j < raw.length := by simpa using hj
      have hmi : (raw[i], i) ∈ raw.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; simp [hi']
      have hmj : (raw[j], j) ∈ raw.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; simp [hj']
      rcases hdist _ hmi _ hmj with heq | hne
      · exact heq
      · exfalso
        simp only [List.getElem_map, toResStep_clause] at hset
        have ht := clauseSetEqBool_eq_true_iff.2 hset
        exact Bool.noConfusion (hne.symm.trans ht)
    · simp only [List.length_map, List.getElem_map, toResStep_clause]
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_lt] using hlast
  · rintro ⟨⟨hdag, hdist⟩, hpos, hlast⟩
    have hpos' : 0 < raw.length := by simpa using hpos
    have hlast_lt : raw.length - 1 < raw.length := Nat.sub_lt hpos' Nat.one_pos
    refine ⟨⟨⟨List.ne_nil_of_length_pos hpos', ?_⟩, ?_⟩, ?_⟩
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlast_lt, Option.getD_some]
      simpa [List.length_map, List.getElem_map, toResStep_clause] using hlast
    · intro ⟨s, k⟩ hmem
      rw [List.mem_zipIdx_iff_getElem?] at hmem
      simp only [List.getElem?_eq_some_iff] at hmem
      obtain ⟨hk, rfl⟩ := hmem
      obtain ⟨_, hval⟩ := hdag k (by simpa using hk)
      simp only [List.getElem_map, checkResStep] at hval ⊢
      cases hj : raw[k].2 with
      | none =>
        rw [toResStep_just_none hj] at hval
        simp only [Option.elim_none, List.any_eq_true, clauseSetEqBool_eq_true_iff]
        simpa [toResStep_clause] using hval
      | some t =>
        obtain ⟨⟨i, j⟩, x⟩ := t
        rw [toResStep_just_some hj] at hval
        obtain ⟨hi, hjk, hres⟩ := hval
        simp only [Option.elim_some, Bool.and_eq_true, decide_eq_true_eq,
          isResolventBool_eq_true_iff]
        refine ⟨⟨hi, hjk⟩, ?_⟩
        have hgi : raw.getD i ([], none) = raw[i]'(hi.trans hk) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hi.trans hk)]
        have hgj : raw.getD j ([], none) = raw[j]'(hjk.trans hk) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hjk.trans hk)]
        rw [hgi, hgj]
        simpa [toResStep_clause] using hres
    · intro ⟨s₁, i⟩ hmi ⟨s₂, j⟩ hmj
      rw [List.mem_zipIdx_iff_getElem?] at hmi hmj
      simp only [List.getElem?_eq_some_iff] at hmi hmj
      obtain ⟨hi, rfl⟩ := hmi
      obtain ⟨hj, rfl⟩ := hmj
      by_cases heq : i = j
      · exact Or.inl heq
      · right
        rw [Bool.eq_false_iff, Ne, clauseSetEqBool_eq_true_iff]
        intro hset
        exact heq (hdist i j (by simpa using hi) (by simpa using hj)
          (by simpa [toResStep_clause] using hset))

theorem isRegular_of_checkReachMatrix {raw : List RawStep} {reach : List (List Bool)}
    (h : checkReachMatrix raw reach = true) : IsRegular (raw.map toResStep) := by
  simp only [checkReachMatrix, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hrefl, hsteps⟩ := h
  have hreach_true : ∀ {u v}, StepPath (raw.map toResStep) u v →
      (reach.getD v []).getD u false = true := by
    intro u v p
    induction p with
    | nil i hi =>
      exact hrefl i (by simpa using hi)
    | @cons a b c he q ih =>
      -- We prove the stronger claim: for every `m < raw.length`, if `reach[a][m] = true` then
      -- `reach[c][m] = true`.
      suffices ∀ {x y} (r : StepPath (raw.map toResStep) x y) (m : ℕ), m < raw.length →
          (reach.getD x []).getD m false = true → (reach.getD y []).getD m false = true by
        exact this (.cons he q) a (by simpa using he.left_lt) (hrefl a (by simpa using he.left_lt))
      intro x y r m hm hx
      induction r with
      | nil _ _ => exact hx
      | @cons x₁ x₂ y₁ he₁ _ ihr =>
        apply ihr
        obtain ⟨_, hx₂, j, piv, hj₁ | hj₁⟩ := he₁
        · have hx₂' : x₂ < raw.length := by simpa using hx₂
          have hmem : (raw[x₂], x₂) ∈ raw.zipIdx := by
            rw [List.mem_zipIdx_iff_getElem?]; simp [hx₂']
          have hchk := hsteps _ hmem
          simp only [List.getElem_map, toResStep] at hj₁
          cases hraw : raw[x₂].2 with
          | none => rw [hraw] at hj₁; cases hj₁
          | some t =>
            obtain ⟨⟨i', j'⟩, piv'⟩ := t
            rw [hraw] at hj₁ hchk
            injection hj₁ with hi_eq hj_eq hp_eq
            subst hi_eq; subst hj_eq; subst hp_eq
            simp only [Option.elim_some, List.all_eq_true, List.mem_range, Bool.and_eq_true,
              Bool.or_eq_true, Bool.not_eq_true'] at hchk
            rcases (hchk m hm).1.1 with hf | ht
            · exact Bool.noConfusion (hf.symm.trans hx)
            · exact ht
        · have hx₂' : x₂ < raw.length := by simpa using hx₂
          have hmem : (raw[x₂], x₂) ∈ raw.zipIdx := by
            rw [List.mem_zipIdx_iff_getElem?]; simp [hx₂']
          have hchk := hsteps _ hmem
          simp only [List.getElem_map, toResStep] at hj₁
          cases hraw : raw[x₂].2 with
          | none => rw [hraw] at hj₁; cases hj₁
          | some t =>
            obtain ⟨⟨i', j'⟩, piv'⟩ := t
            rw [hraw] at hj₁ hchk
            injection hj₁ with hi_eq hj_eq hp_eq
            subst hi_eq; subst hj_eq; subst hp_eq
            simp only [Option.elim_some, List.all_eq_true, List.mem_range, Bool.and_eq_true,
              Bool.or_eq_true, Bool.not_eq_true'] at hchk
            rcases (hchk m hm).1.2 with hf | ht
            · exact Bool.noConfusion (hf.symm.trans hx)
            · exact ht
  intro u v ⟨p, hp⟩ x hu hv
  have hlast : ∀ {a b} (q : StepPath (raw.map toResStep) a b), 0 < q.length →
      ∃ w, StepReach (raw.map toResStep) a w ∧ StepEdge (raw.map toResStep) w b := by
    intro a b q hq
    induction q with
    | nil _ _ => simp at hq
    | @cons a₁ a₂ b₁ he q' ih =>
      cases q' with
      | nil _ _ => exact ⟨a₁, StepReach.refl he.left_lt, he⟩
      | cons he' q'' =>
        obtain ⟨w, h1, h2⟩ := ih (Nat.succ_pos _)
        exact ⟨w, StepReach.trans ⟨.cons he (.nil a₂ he.right_lt)⟩ h1, h2⟩
  obtain ⟨w, ⟨pw⟩, hewv⟩ := hlast p hp
  have hw_reach : (reach.getD w []).getD u false = true := hreach_true pw
  have hu_lt : u < raw.length := by simpa using p.left_lt
  have hv_lt : v < raw.length := by simpa using hewv.right_lt
  have hmem_v : (raw[v], v) ∈ raw.zipIdx := by rw [List.mem_zipIdx_iff_getElem?]; simp [hv_lt]
  have hchk := hsteps _ hmem_v
  obtain ⟨_, hv', j, y, hjv | hjv⟩ := hewv
  · simp only [List.getElem_map, toResStep] at hjv
    cases hraw : raw[v].2 with
    | none => rw [hraw] at hjv; cases hjv
    | some t =>
      obtain ⟨⟨i', j'⟩, y'⟩ := t
      rw [hraw] at hjv hchk
      injection hjv with hi_eq hj_eq hy_eq
      subst hi_eq; subst hj_eq; subst hy_eq
      have hyx : y' = x := by
        rw [stepPivot_eq_just_pivot hv'] at hv
        simp only [List.getElem_map, toResStep, hraw, ResJust.pivot_resolve, Option.some.injEq]
          at hv
        exact hv
      subst hyx
      simp only [Option.elim_some, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases (hchk u hu_lt).2 with ⟨hf, _⟩ | hne
      · exact Bool.noConfusion (hf.symm.trans hw_reach)
      · rw [stepPivot_eq_just_pivot p.left_lt] at hu
        simp only [List.getElem_map, toResStep] at hu
        have hgu : raw.getD u ([], none) = raw[u] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt]
        rw [hgu] at hne
        cases hru : raw[u].2 with
        | none => rw [hru] at hu; simp at hu
        | some tu =>
          rw [hru] at hu hne
          simp only [Option.elim_some, decide_eq_true_eq] at hne
          simp only [ResJust.pivot_resolve, Option.some.injEq] at hu
          exact hne hu
  · simp only [List.getElem_map, toResStep] at hjv
    cases hraw : raw[v].2 with
    | none => rw [hraw] at hjv; cases hjv
    | some t =>
      obtain ⟨⟨i', j'⟩, y'⟩ := t
      rw [hraw] at hjv hchk
      injection hjv with hi_eq hj_eq hy_eq
      subst hi_eq; subst hj_eq; subst hy_eq
      have hyx : y' = x := by
        rw [stepPivot_eq_just_pivot hv'] at hv
        simp only [List.getElem_map, toResStep, hraw, ResJust.pivot_resolve, Option.some.injEq]
          at hv
        exact hv
      subst hyx
      simp only [Option.elim_some, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hchk
      rcases (hchk u hu_lt).2 with ⟨_, hf⟩ | hne
      · exact Bool.noConfusion (hf.symm.trans hw_reach)
      · rw [stepPivot_eq_just_pivot p.left_lt] at hu
        simp only [List.getElem_map, toResStep] at hu
        have hgu : raw.getD u ([], none) = raw[u] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt]
        rw [hgu] at hne
        cases hru : raw[u].2 with
        | none => rw [hru] at hu; simp at hu
        | some tu =>
          rw [hru] at hu hne
          simp only [Option.elim_some, decide_eq_true_eq] at hne
          simp only [ResJust.pivot_resolve, Option.some.injEq] at hu
          exact hne hu

/-- Construct the canonical `s × s` reachability matrix of a regular resolution derivation. -/
private noncomputable def canonicalReachMatrix (steps : List (ResStep ℕ)) : List (List Bool) :=
  (List.range steps.length).map fun k =>
    (List.range steps.length).map fun m =>
      @decide (StepReach steps m k) (Classical.propDecidable _)

private theorem checkReachMatrix_canonical {φ : CNF ℕ} {steps : List (ResStep ℕ)}
    (hdag : IsResDAG φ steps) (hreg : IsRegular steps) :
    checkReachMatrix (steps.map ofResStep) (canonicalReachMatrix steps) = true := by
  classical
  have hget : ∀ k m, k < steps.length → m < steps.length →
      ((canonicalReachMatrix steps).getD k []).getD m false = decide (StepReach steps m k) := by
    intro k m hk hm
    simp [canonicalReachMatrix, List.getD_eq_getElem?_getD, hk, hm]
  simp only [checkReachMatrix, List.length_map, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  refine ⟨fun k hk => by rw [hget k k hk hk]; exact decide_eq_true (StepReach.refl hk), ?_⟩
  intro ⟨s, k⟩ hmem
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  simp only [List.getElem?_eq_some_iff, List.length_map] at hmem
  obtain ⟨hk, hs⟩ := hmem
  rw [List.getElem_map] at hs
  subst hs
  obtain ⟨_, hval⟩ := hdag k hk
  cases hj : steps[k].just with
  | init => simp [ofResStep, hj]
  | resolve i j x =>
    rw [hj] at hval
    obtain ⟨hik, hjk, _⟩ := hval
    have hil : i < steps.length := hik.trans hk
    have hjl : j < steps.length := hjk.trans hk
    simp only [ofResStep, hj, Option.elim_some, List.all_eq_true, List.mem_range,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    intro m hm
    have hgi : ((canonicalReachMatrix steps).getD i []).getD m false =
        decide (StepReach steps m i) := hget i m hil hm
    have hgj : ((canonicalReachMatrix steps).getD j []).getD m false =
        decide (StepReach steps m j) := hget j m hjl hm
    have hgk : ((canonicalReachMatrix steps).getD k []).getD m false =
        decide (StepReach steps m k) := hget k m hk hm
    have hreach_i : StepReach steps m i → StepReachPlus steps m k := fun hr =>
      hr.trans_plus (StepReachPlus.of_edge ⟨hik, hk, j, x, Or.inl hj⟩)
    have hreach_j : StepReach steps m j → StepReachPlus steps m k := fun hr =>
      hr.trans_plus (StepReachPlus.of_edge ⟨hjk, hk, i, x, Or.inr hj⟩)
    have hne_piv : StepReachPlus steps m k →
        ((steps.map ofResStep).getD m ([], none)).2.elim true (fun tm => decide (tm.2 ≠ x)) =
          true := by
      intro hp
      have hgm : (steps.map ofResStep).getD m ([], none) = ofResStep steps[m] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hm :
          m < (steps.map ofResStep).length)]
      rw [hgm]
      cases hjm : steps[m].just with
      | init => simp [ofResStep, hjm]
      | resolve a b y =>
        simp only [ofResStep, hjm, Option.elim_some, decide_eq_true_eq]
        intro hyx
        subst hyx
        exact hreg m k hp y
          (by rw [stepPivot_eq_just_pivot hm]; simp [hjm])
          (by rw [stepPivot_eq_just_pivot hk]; simp [hj])
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases hmi : StepReach steps m i
      · exact Or.inr (by rw [hgk, decide_eq_true_eq]; obtain ⟨p, _⟩ := hreach_i hmi; exact ⟨p⟩)
      · exact Or.inl (by rw [hgi, decide_eq_false_iff_not]; exact hmi)
    · by_cases hmj : StepReach steps m j
      · exact Or.inr (by rw [hgk, decide_eq_true_eq]; obtain ⟨p, _⟩ := hreach_j hmj; exact ⟨p⟩)
      · exact Or.inl (by rw [hgj, decide_eq_false_iff_not]; exact hmj)
    · by_cases hmi : StepReach steps m i
      · exact Or.inr (hne_piv (hreach_i hmi))
      · by_cases hmj : StepReach steps m j
        · exact Or.inr (hne_piv (hreach_j hmj))
        · exact Or.inl ⟨by rw [hgi, decide_eq_false_iff_not]; exact hmi,
            by rw [hgj, decide_eq_false_iff_not]; exact hmj⟩

/-! ### Polynomial-time certificates for the verifiers -/

private theorem computableInPolyTime_clauseSubsetBool :
    ComputableInPolyTime (fun p : Clause ℕ × Clause ℕ => clauseSubsetBool p.1 p.2)
      (encPair encClauseNat encClauseNat) encBool := by
  unfold clauseSubsetBool
  exact allWithInput (fst _ _) (decide_mem (fst _ _).snd' (snd _ _))

theorem computableInPolyTime_clauseSetEqBool :
    ComputableInPolyTime (fun p : Clause ℕ × Clause ℕ => clauseSetEqBool p.1 p.2)
      (encPair encClauseNat encClauseNat) encBool := by
  unfold clauseSetEqBool
  exact bool_and' computableInPolyTime_clauseSubsetBool
    (computableInPolyTime_clauseSubsetBool.comp ((snd _ _).prod (fst _ _)))

private theorem computableInPolyTime_isResolventBool :
    ComputableInPolyTime
      (fun p : ((Clause ℕ × Clause ℕ) × Clause ℕ) × ℕ => isResolventBool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encClauseNat encClauseNat) encClauseNat) encNat) encBool := by
  unfold isResolventBool
  have hp := id' (encIn :=
    encPair (encPair (encPair encClauseNat encClauseNat) encClauseNat) encNat)
  have hc1 := hp.fst'.fst'.fst'
  have hc2 := hp.fst'.fst'.snd'
  have hr := hp.fst'.snd'
  have hx := hp.snd'
  have h1 := decide_mem hc1 (hx.prod (const true))
  have h2 := bool_not.comp (decide_mem hc1 (hx.prod (const false)))
  have h3 := decide_mem hc2 (hx.prod (const false))
  have h4 := bool_not.comp (decide_mem hc2 (hx.prod (const true)))
  have h5 : ComputableInPolyTime
      (fun p : ((Clause ℕ × Clause ℕ) × Clause ℕ) × ℕ =>
        p.1.2.all fun l =>
          (decide (l ∈ p.1.1.1) && decide (l ≠ (p.2, true))) ||
          (decide (l ∈ p.1.1.2) && decide (l ≠ (p.2, false))))
      (encPair (encPair (encPair encClauseNat encClauseNat) encClauseNat) encNat) encBool :=
    allWithInput hr (bool_or'
      (bool_and' (decide_mem (hc1.comp (fst _ _)) (snd _ _))
        (decide_not (decide_eq' (snd _ _) ((hx.comp (fst _ _)).prod (const true)))))
      (bool_and' (decide_mem (hc2.comp (fst _ _)) (snd _ _))
        (decide_not (decide_eq' (snd _ _) ((hx.comp (fst _ _)).prod (const false))))))
  have h6 : ComputableInPolyTime
      (fun p : ((Clause ℕ × Clause ℕ) × Clause ℕ) × ℕ =>
        p.1.1.1.all fun l => decide (l = (p.2, true)) || decide (l ∈ p.1.2))
      (encPair (encPair (encPair encClauseNat encClauseNat) encClauseNat) encNat) encBool :=
    allWithInput hc1 (bool_or'
      (decide_eq' (snd _ _) ((hx.comp (fst _ _)).prod (const true)))
      (decide_mem (hr.comp (fst _ _)) (snd _ _)))
  have h7 : ComputableInPolyTime
      (fun p : ((Clause ℕ × Clause ℕ) × Clause ℕ) × ℕ =>
        p.1.1.2.all fun l => decide (l = (p.2, false)) || decide (l ∈ p.1.2))
      (encPair (encPair (encPair encClauseNat encClauseNat) encClauseNat) encNat) encBool :=
    allWithInput hc2 (bool_or'
      (decide_eq' (snd _ _) ((hx.comp (fst _ _)).prod (const false)))
      (decide_mem (hr.comp (fst _ _)) (snd _ _)))
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5) h6) h7

theorem computableInPolyTime_checkResCert :
    ComputableInPolyTime checkResCert encResCert encBool := by
  unfold checkResCert
  have hc := id' (encIn := encResCert)
  have hφ := hc.fst'
  have hraw := hc.snd'
  have h1 := bool_not.comp ((listIsEmpty' encRawStep).comp hraw)
  have hlen := (length_list encRawStep).comp hraw
  have h2 := (listIsEmpty' (encPair encNat encBool)).comp
    ((listGetDWithInput hraw (unary_sub' hlen (const 1)) ([], none)).fst')
  have hzip := (zipIdx encRawStep).comp hraw
  have hstep_body : ComputableInPolyTime
      (fun p : ResCert × (RawStep × ℕ) => checkResStep p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair encResCert (encPair encRawStep encUnary)) encBool := by
    unfold checkResStep
    have hp := id' (encIn := encPair encResCert (encPair encRawStep encUnary))
    have hnone : ComputableInPolyTime
        (fun p : ResCert × (RawStep × ℕ) => p.1.1.any fun c => clauseSetEqBool c p.2.1.1)
        (encPair encResCert (encPair encRawStep encUnary)) encBool :=
      anyWithInput hp.fst'.fst'
        (computableInPolyTime_clauseSetEqBool.comp ((snd _ _).prod (fst _ _).snd'.fst'.fst'))
    have hsome : ComputableInPolyTime
        (fun q : (ResCert × (RawStep × ℕ)) × ((ℕ × ℕ) × ℕ) =>
          decide (q.2.1.1 < q.1.2.2) && decide (q.2.1.2 < q.1.2.2) &&
            isResolventBool (q.1.1.2.getD q.2.1.1 ([], none)).1
              (q.1.1.2.getD q.2.1.2 ([], none)).1 q.1.2.1.1 q.2.2)
        (encPair (encPair encResCert (encPair encRawStep encUnary))
          (encPair (encPair encUnary encUnary) encNat)) encBool := by
      have hq := id' (encIn := encPair (encPair encResCert (encPair encRawStep encUnary))
        (encPair (encPair encUnary encUnary) encNat))
      have hlt1 := unary_lt.comp (hq.snd'.fst'.fst'.prod hq.fst'.snd'.snd')
      have hlt2 := unary_lt.comp (hq.snd'.fst'.snd'.prod hq.fst'.snd'.snd')
      have hc1 := (listGetDWithInput hq.fst'.fst'.snd' hq.snd'.fst'.fst' ([], none)).fst'
      have hc2 := (listGetDWithInput hq.fst'.fst'.snd' hq.snd'.fst'.snd' ([], none)).fst'
      have hres := computableInPolyTime_isResolventBool.comp
        (((hc1.prod hc2).prod hq.fst'.snd'.fst'.fst').prod hq.snd'.snd')
      exact bool_and' (bool_and' hlt1 hlt2) hres
    exact optionElimWithInput hp.snd'.fst'.snd' hnone hsome
  have h3 : ComputableInPolyTime
      (fun cert : ResCert => cert.2.zipIdx.all fun sk => checkResStep cert.1 cert.2 sk.1 sk.2)
      encResCert encBool :=
    allWithInput hzip hstep_body
  have h4 : ComputableInPolyTime
      (fun cert : ResCert => cert.2.zipIdx.all fun s₁ => cert.2.zipIdx.all fun s₂ =>
        decide (s₁.2 = s₂.2) || !clauseSetEqBool s₁.1.1 s₂.1.1)
      encResCert encBool := by
    refine allWithInput hzip ?_
    refine allWithInput (hzip.comp (fst _ _)) ?_
    have hq := id' (encIn := encPair (encPair encResCert (encPair encRawStep encUnary))
      (encPair encRawStep encUnary))
    exact bool_or' (decide_eq' hq.fst'.snd'.snd' hq.snd'.snd')
      (bool_not.comp (computableInPolyTime_clauseSetEqBool.comp
        (hq.fst'.snd'.fst'.fst'.prod hq.snd'.fst'.fst')))
  exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4

private theorem computableInPolyTime_checkReachMatrix :
    ComputableInPolyTime (fun p : List RawStep × List (List Bool) => checkReachMatrix p.1 p.2)
      (encPair (encList encRawStep) (encList (encList encBool))) encBool := by
  unfold checkReachMatrix
  have hp := id' (encIn := encPair (encList encRawStep) (encList (encList encBool)))
  have hraw := hp.fst'
  have hmat := hp.snd'
  have hrng := range.comp ((length_list encRawStep).comp hraw)
  have h1 : ComputableInPolyTime
      (fun p : List RawStep × List (List Bool) =>
        (List.range p.1.length).all fun k => (p.2.getD k []).getD k false)
      (encPair (encList encRawStep) (encList (encList encBool))) encBool :=
    allWithInput hrng (listGetDWithInput (listGetDWithInput (fst _ _).snd' (snd _ _) [])
      (snd _ _) false)
  have hzip := (zipIdx encRawStep).comp hraw
  have hstep : ComputableInPolyTime
      (fun q : (List RawStep × List (List Bool)) × (RawStep × ℕ) =>
        q.2.1.2.elim true fun t =>
          (List.range q.1.1.length).all fun m =>
            (!(q.1.2.getD t.1.1 []).getD m false || (q.1.2.getD q.2.2 []).getD m false) &&
            (!(q.1.2.getD t.1.2 []).getD m false || (q.1.2.getD q.2.2 []).getD m false) &&
            ((!(q.1.2.getD t.1.1 []).getD m false && !(q.1.2.getD t.1.2 []).getD m false) ||
              (q.1.1.getD m ([], none)).2.elim true fun tm => decide (tm.2 ≠ t.2)))
      (encPair (encPair (encList encRawStep) (encList (encList encBool)))
        (encPair encRawStep encUnary)) encBool := by
    have hq := id' (encIn := encPair (encPair (encList encRawStep) (encList (encList encBool)))
      (encPair encRawStep encUnary))
    refine optionElimWithInput hq.snd'.fst'.snd' (const true) ?_
    have hr := id' (encIn :=
      encPair (encPair (encPair (encList encRawStep) (encList (encList encBool)))
        (encPair encRawStep encUnary)) (encPair (encPair encUnary encUnary) encNat))
    refine allWithInput (range.comp ((length_list encRawStep).comp hr.fst'.fst'.fst')) ?_
    have hs := id' (encIn := encPair (encPair (encPair (encPair (encList encRawStep)
      (encList (encList encBool))) (encPair encRawStep encUnary))
      (encPair (encPair encUnary encUnary) encNat)) encUnary)
    have hmat_s := hs.fst'.fst'.fst'.snd'
    have hraw_s := hs.fst'.fst'.fst'.fst'
    have hk_s := hs.fst'.fst'.snd'.snd'
    have hi_s := hs.fst'.snd'.fst'.fst'
    have hj_s := hs.fst'.snd'.fst'.snd'
    have hx_s := hs.fst'.snd'.snd'
    have hm_s := hs.snd'
    have hri := listGetDWithInput (listGetDWithInput hmat_s hi_s []) hm_s false
    have hrj := listGetDWithInput (listGetDWithInput hmat_s hj_s []) hm_s false
    have hrk := listGetDWithInput (listGetDWithInput hmat_s hk_s []) hm_s false
    have hne_piv : ComputableInPolyTime
        (fun s : (((List RawStep × List (List Bool)) × (RawStep × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ =>
          (s.1.1.1.1.getD s.2 ([], none)).2.elim true fun tm => decide (tm.2 ≠ s.1.2.2))
        (encPair (encPair (encPair (encPair (encList encRawStep) (encList (encList encBool)))
          (encPair encRawStep encUnary)) (encPair (encPair encUnary encUnary) encNat)) encUnary)
        encBool :=
      optionElimWithInput ((listGetDWithInput hraw_s hm_s ([], none)).snd') (const true)
        (decide_not (decide_eq' (snd _ _).snd' (hx_s.comp (fst _ _))))
    exact bool_and' (bool_and'
      (bool_or' (bool_not.comp hri) hrk)
      (bool_or' (bool_not.comp hrj) hrk))
      (bool_or' (bool_and' (bool_not.comp hri) (bool_not.comp hrj)) hne_piv)
  exact bool_and' h1 (allWithInput hzip hstep)

/-! ### The Cook–Reckhow proof systems `resolutionProofSystem` and `regularResolutionProofSystem` -/

private theorem nil_mem_UNSAT : ([[]] : CNF ℕ) ∈ UNSAT := by
  rintro ⟨σ, hσ⟩
  simp at hσ

/-- **General resolution** as a Cook–Reckhow proof system for `UNSAT`. -/
def resolutionProofSystem : ProofSystem encCNF UNSAT where
  toFun π :=
    let cert := resCertDecoder.decode π
    if checkResCert cert then cert.1 else [[]]
  computable := by
    obtain ⟨_, _, hD⟩ := resCertDecoder.computable
    have hdec : ComputableInPolyTime resCertDecoder.decode encBits encResCert :=
      hD.computableInPolyTime
    exact (computableInPolyTime_checkResCert.comp hdec).ite'
      ((fst encCNF (encList encRawStep)).comp hdec) (const [[]])
  range_eq := by
    refine Set.Subset.antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with h
      · exact (checkResCert_eq_true_iff.1 h).not_satisfiable
      · exact nil_mem_UNSAT
    · obtain ⟨steps, href⟩ := exists_refutation_iff_not_satisfiable.2 hφ
      refine ⟨encResCert (φ, steps.map ofResStep), ?_⟩
      dsimp only
      rw [resCertDecoder.decode_enc]
      have hchk : checkResCert (φ, steps.map ofResStep) = true := by
        rw [checkResCert_eq_true_iff, List.map_map]
        have hid : toResStep ∘ ofResStep = id := funext toResStep_ofResStep
        simpa [hid] using href
      simp [hchk]

/-- **Regular resolution** as a Cook–Reckhow proof system for `UNSAT`. -/
def regularResolutionProofSystem : ProofSystem encCNF UNSAT where
  toFun π :=
    let cert := regCertDecoder.decode π
    if checkRegCert cert then cert.1.1 else [[]]
  computable := by
    obtain ⟨_, _, hD⟩ := regCertDecoder.computable
    have hdec : ComputableInPolyTime regCertDecoder.decode encBits encRegCert :=
      hD.computableInPolyTime
    have hchk : ComputableInPolyTime checkRegCert encRegCert encBool :=
      bool_and' (computableInPolyTime_checkResCert.comp (fst _ _))
        (computableInPolyTime_checkReachMatrix.comp
          (((snd encCNF (encList encRawStep)).comp (fst _ _)).prod (snd _ _)))
    exact (hchk.comp hdec).ite'
      ((fst encCNF (encList encRawStep)).comp ((fst _ _).comp hdec)) (const [[]])
  range_eq := by
    refine Set.Subset.antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with h
      · simp only [checkRegCert, Bool.and_eq_true] at h
        exact (checkResCert_eq_true_iff.1 h.1).not_satisfiable
      · exact nil_mem_UNSAT
    · obtain ⟨steps, href, hreg⟩ := exists_regular_refutation_iff_not_satisfiable.2 hφ
      refine ⟨encRegCert ((φ, steps.map ofResStep), canonicalReachMatrix steps), ?_⟩
      dsimp only
      rw [regCertDecoder.decode_enc]
      have hchk1 : checkResCert (φ, steps.map ofResStep) = true := by
        rw [checkResCert_eq_true_iff, List.map_map]
        have hid : toResStep ∘ ofResStep = id := funext toResStep_ofResStep
        simpa [hid] using href
      have hchk2 : checkReachMatrix (steps.map ofResStep) (canonicalReachMatrix steps) = true :=
        checkReachMatrix_canonical href.1.1 hreg
      simp [checkRegCert, hchk1, hchk2]

/-- Evaluation formula for `resolutionProofSystem`. -/
theorem resolutionProofSystem_apply (π : List Bool) :
    resolutionProofSystem π =
      if checkResCert (resCertDecoder.decode π) then (resCertDecoder.decode π).1 else [[]] := by
  rfl

/-- Evaluation formula for `regularResolutionProofSystem`. -/
theorem regularResolutionProofSystem_apply (π : List Bool) :
    regularResolutionProofSystem π =
      if checkRegCert (regCertDecoder.decode π) then (regCertDecoder.decode π).1.1 else [[]] := by
  rfl

/-- Polynomial-time computability of `checkRegCert`. -/
theorem computableInPolyTime_checkRegCert :
    ComputableInPolyTime checkRegCert encRegCert encBool :=
  bool_and' (computableInPolyTime_checkResCert.comp (fst _ _))
    (computableInPolyTime_checkReachMatrix.comp
      (((snd encCNF (encList encRawStep)).comp (fst _ _)).prod (snd _ _)))

/-! ### Bit-length ↔ clause-count size transfer -/

/-- `(frames w).length ≤ w.length` for every word `w` (including malformed words). -/
private theorem length_frames_le : ∀ w : List Bool, (frames w).length ≤ w.length := by
  intro w
  induction w using frames.induct with
  | case1 => simp
  | case2 w hne ih =>
    rw [frames_of_ne_nil hne, List.length_cons]
    have hlt := length_dropFrame_lt hne
    omega

/-- Deduplicating literals inside every clause of a resolution refutation preserves validity,
size, height, and regularity. -/
private theorem dedup_clauses_refutation {φ : CNF ℕ} {steps : List (ResStep ℕ)}
    (href : IsResRefutation φ steps) :
    let steps' := steps.map fun s => ⟨s.clause.dedup, s.just⟩
    IsResRefutation φ steps' ∧
    steps'.length = steps.length ∧
    (IsRegular steps → IsRegular steps') ∧
    ∀ k (hk : k < steps'.length), steps'[k].clause.Nodup := by
  dsimp only
  let steps' : List (ResStep ℕ) := steps.map fun s => ⟨s.clause.dedup, s.just⟩
  have hlen : steps'.length = steps.length := List.length_map _
  have hset : ∀ k (hk : k < steps.length),
      Clause.SetEq (steps'[k]'(hlen.symm ▸ hk)).clause steps[k].clause := fun k hk l => by
    simp [steps', List.getElem_map]
  have hpiv : ∀ k, stepPivot steps' k = stepPivot steps k := by
    intro k
    by_cases hk : k < steps.length
    · rw [stepPivot_eq_just_pivot (hlen.symm ▸ hk), stepPivot_eq_just_pivot hk]
      simp [steps', List.getElem_map]
    · rw [stepPivot_eq_none_of_length_le (by omega),
        stepPivot_eq_none_of_length_le (Nat.le_of_not_lt hk)]
  have hedge : ∀ a b, StepEdge steps' a b ↔ StepEdge steps a b := by
    intro a b
    simp only [stepEdge_iff, hlen]
    exact and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => by simp [steps']
  have hdag' : IsResDAG φ steps' := by
    intro k hk
    have hk' : k < steps.length := hlen ▸ hk
    obtain ⟨_, hval⟩ := href.1.1 k hk'
    refine ⟨hk, ?_⟩
    simp only [steps', List.getElem_map]
    cases hj : steps[k].just with
    | init =>
      rw [hj] at hval
      obtain ⟨c, hc, hce⟩ := hval
      exact ⟨c, hc, hce.trans (fun _ => List.mem_dedup.symm)⟩
    | resolve i j x =>
      rw [hj] at hval
      obtain ⟨hi, hjk, hres⟩ := hval
      refine ⟨hi, hjk, ?_⟩
      refine ⟨List.mem_dedup.2 hres.1, fun h => hres.2.1 (List.mem_dedup.1 h),
        List.mem_dedup.2 hres.2.2.1, fun h => hres.2.2.2.1 (List.mem_dedup.1 h), fun l => ?_⟩
      simp only [List.mem_dedup]
      exact hres.2.2.2.2 l
  have hdist' : ∀ i j (hi : i < steps'.length) (hj : j < steps'.length),
      Clause.SetEq steps'[i].clause steps'[j].clause → i = j := by
    intro i j hi hj hse
    exact href.1.2 i j (hlen ▸ hi) (hlen ▸ hj)
      ((hset i (hlen ▸ hi)).symm.trans (hse.trans (hset j (hlen ▸ hj))))
  have hlast' : (steps'[steps'.length - 1]'(Nat.sub_lt (hlen.symm ▸ href.2.1) Nat.one_pos)).clause
      = [] := by
    simp [steps', hlen, href.2.2]
  have hreg_pres : IsRegular steps → IsRegular steps' := by
    intro hreg u v ⟨p, hp⟩ x hu hv
    have hpath : ∀ {a b} (q : StepPath steps' a b),
        ∃ q' : StepPath steps a b, q'.length = q.length := by
      intro a b q
      induction q with
      | nil i hi => exact ⟨.nil i (hlen ▸ hi), rfl⟩
      | cons he _ ih =>
        obtain ⟨q', hq'⟩ := ih
        exact ⟨.cons ((hedge _ _).1 he) q', by simp [hq']⟩
    obtain ⟨q', hq'⟩ := hpath p
    rw [hpiv u] at hu
    rw [hpiv v] at hv
    exact hreg u v ⟨q', by rwa [hq']⟩ x hu hv
  exact ⟨⟨⟨hdag', hdist'⟩, hlen.symm ▸ href.2.1, hlast'⟩, hlen, hreg_pres,
    fun k hk => by simp [List.nodup_dedup]⟩

/-- Every variable occurring in `φ` has binary encoding length bounded by `(encCNF φ).length`. -/
private theorem length_encNat_le_encCNF {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.vars) :
    (encNat v).length ≤ (encCNF φ).length := by
  obtain ⟨c, hc, b, hl⟩ := CNF.mem_vars.1 hv
  have h1 : (encNat v).length ≤ (encPair encNat encBool (v, b)).length := by
    simp only [length_encPair]; omega
  have h2 : (encPair encNat encBool (v, b)).length ≤ (encClauseNat c).length := by
    have hsum := sum_length_le_length_encList (encPair encNat encBool) c
    have hmem : (encPair encNat encBool (v, b)).length ≤
        (c.map fun l => (encPair encNat encBool l).length).sum := by
      have : ∀ {ls : List ℕ} {a : ℕ}, a ∈ ls → a ≤ ls.sum := by
        intro ls a ha
        induction ls with
        | nil => cases ha
        | cons x xs ih =>
          rcases List.mem_cons.1 ha with rfl | hxs
          · simp only [List.sum_cons]; omega
          · have := ih hxs; simp only [List.sum_cons]; omega
      exact this (List.mem_map.2 ⟨(v, b), hl, rfl⟩)
    exact hmem.trans hsum
  have h3 : (encClauseNat c).length ≤ (encCNF φ).length := by
    have hsum := sum_length_le_length_encList encClauseNat φ
    have hmem : (encClauseNat c).length ≤ (φ.map fun d => (encClauseNat d).length).sum := by
      have : ∀ {ls : List ℕ} {a : ℕ}, a ∈ ls → a ≤ ls.sum := by
        intro ls a ha
        induction ls with
        | nil => cases ha
        | cons x xs ih =>
          rcases List.mem_cons.1 ha with rfl | hxs
          · simp only [List.sum_cons]; omega
          · have := ih hxs; simp only [List.sum_cons]; omega
      exact this (List.mem_map.2 ⟨c, hc, rfl⟩)
    exact hmem.trans hsum
  exact h1.trans (h2.trans h3)

/-- Helper bound on `encList` length from a uniform element-length bound. -/
private theorem length_encList_le_mul {α : Type} (enc : α ↪ List Bool) (l : List α) (M : ℕ)
    (hM : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := hM a List.mem_cons_self
    have ht := ih fun b hb => hM b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul t.length]
    omega

/-- Bit-length bound for an encoded deduplicated resolution refutation certificate. -/
private theorem length_encResCert_dedup_le {φ : CNF ℕ} {steps₁ : List (ResStep ℕ)}
    (href₁ : IsResRefutation φ steps₁)
    (hnodup₁ : ∀ k (hk : k < steps₁.length), steps₁[k].clause.Nodup) :
    (encResCert (φ, steps₁.map ofResStep)).length ≤
      100 * ((encCNF φ).length + steps₁.length + 1) ^ 3 := by
  classical
  set B := (encCNF φ).length + steps₁.length + 1
  have hB1 : 1 ≤ B := by omega
  have hB_sq : 1 ≤ B ^ 2 := by nlinarith
  have hB_le_sq : B ≤ B ^ 2 := by nlinarith
  have hB_le_cb : B ≤ B ^ 3 := by nlinarith
  have hB_sq_cb : B ^ 2 ≤ B ^ 3 := by nlinarith
  have hstep_bound : ∀ s ∈ steps₁.map ofResStep, (encRawStep s).length ≤ 48 * B ^ 2 := by
    intro s hs
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hs
    have hk₁ : k < steps₁.length := by simpa using hk
    rw [List.getElem_map] at hget
    subst hget
    have hcl_len : steps₁[k].clause.length ≤ 2 * B := by
      have hsub : steps₁[k].clause.toFinset ⊆
          φ.vars.toFinset.image (·, true) ∪ φ.vars.toFinset.image (·, false) := by
        rintro ⟨v, b⟩ hl
        have hv : v ∈ φ.vars.toFinset :=
          List.mem_toFinset.2 (href₁.1.1.mem_vars_of_mem_clause k hk₁ (List.mem_toFinset.1 hl))
        cases b <;> simpa using hv
      have hcard : steps₁[k].clause.length ≤ 2 * (encCNF φ).length :=
        calc steps₁[k].clause.length = steps₁[k].clause.toFinset.card :=
              (List.toFinset_card_of_nodup (hnodup₁ k hk₁)).symm
          _ ≤ (φ.vars.toFinset.image (·, true) ∪ φ.vars.toFinset.image (·, false)).card :=
              Finset.card_le_card hsub
          _ ≤ (φ.vars.toFinset.image (·, true)).card + (φ.vars.toFinset.image (·, false)).card :=
              Finset.card_union_le _ _
          _ ≤ φ.vars.toFinset.card + φ.vars.toFinset.card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ φ.vars.length + φ.vars.length :=
              Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
          _ ≤ 2 * (encCNF φ).length := by have := SAT.length_vars_le φ; omega
      omega
    have hcl_enc : (encClauseNat steps₁[k].clause).length ≤ 18 * B ^ 2 := by
      have hlit : ∀ l ∈ steps₁[k].clause, (encPair encNat encBool l).length ≤ 2 * B + 2 := by
        intro l hl
        have hv := href₁.1.1.mem_vars_of_mem_clause k hk₁ hl
        have hvn := length_encNat_le_encCNF hv
        have hb : (encBool l.2).length = 1 := by cases l.2 <;> rfl
        simp only [length_encPair, hb]
        omega
      have h1 := length_encList_le_mul (encPair encNat encBool) steps₁[k].clause (2 * B + 2) hlit
      have h2 : 2 * (2 * B + 2) + 1 ≤ 9 * B := by omega
      calc (encClauseNat steps₁[k].clause).length
          ≤ steps₁[k].clause.length * (2 * (2 * B + 2) + 1) := h1
        _ ≤ (2 * B) * (9 * B) := Nat.mul_le_mul hcl_len h2
        _ = 18 * B ^ 2 := by ring
    have hjust_enc : (encRawJust (ofResStep steps₁[k]).2).length ≤ 11 * B ^ 2 := by
      obtain ⟨_, hval⟩ := href₁.1.1 k hk₁
      cases hj : steps₁[k].just with
      | init => simp [ofResStep, hj]
      | resolve i j x =>
        rw [hj] at hval
        obtain ⟨hi, hjk, hres⟩ := hval
        have hx_var : x ∈ φ.vars :=
          href₁.1.1.mem_vars_of_mem_clause i (hi.trans hk₁) hres.1
        have hxn : (encNat x).length ≤ (encCNF φ).length := length_encNat_le_encCNF hx_var
        simp only [ofResStep, hj, encOption_some, List.length_cons, length_encPair,
          encUnary_apply, List.length_replicate]
        have hlin : 2 * (2 * i + 1 + j) + 1 + (encNat x).length + 1 ≤ 11 * B := by omega
        exact hlin.trans (Nat.mul_le_mul_left 11 hB_le_sq)
    simp only [encRawStep, length_encPair, ofResStep_fst]
    omega
  have hraw_enc : (encList encRawStep (steps₁.map ofResStep)).length ≤ 97 * B ^ 3 := by
    have h1 := length_encList_le_mul encRawStep (steps₁.map ofResStep) (48 * B ^ 2) hstep_bound
    have hlen_raw : (steps₁.map ofResStep).length ≤ B := by simp; omega
    have h2 : 2 * (48 * B ^ 2) + 1 ≤ 97 * B ^ 2 := by omega
    calc (encList encRawStep (steps₁.map ofResStep)).length
        ≤ (steps₁.map ofResStep).length * (2 * (48 * B ^ 2) + 1) := h1
      _ ≤ B * (97 * B ^ 2) := Nat.mul_le_mul hlen_raw h2
      _ = 97 * B ^ 3 := by ring
  simp only [encResCert, length_encPair]
  omega

/-- Any resolution refutation of `φ` yields a `resolutionProofSystem` proof of polynomial
bit-length `≤ 100 * ((encCNF φ).length + steps.length + 1) ^ 3`. -/
theorem exists_resolutionProof_of_isResRefutation {φ : CNF ℕ}
    {steps : List (ResStep ℕ)} (href : IsResRefutation φ steps) :
    ∃ π : List Bool, resolutionProofSystem π = φ ∧
      π.length ≤ 100 * ((encCNF φ).length + steps.length + 1) ^ 3 := by
  obtain ⟨href_d, hlen_d, -, hnodup_d⟩ := dedup_clauses_refutation href
  let steps₁ : List (ResStep ℕ) := steps.map fun s => ⟨s.clause.dedup, s.just⟩
  let raw := steps₁.map ofResStep
  let π := encResCert (φ, raw)
  refine ⟨π, ?_, ?_⟩
  · change (if checkResCert (resCertDecoder.decode π) then
      (resCertDecoder.decode π).1 else [[]]) = φ
    rw [resCertDecoder.decode_enc]
    have hchk : checkResCert (φ, raw) = true := by
      rw [checkResCert_eq_true_iff, List.map_map]
      have hid : toResStep ∘ ofResStep = id := funext toResStep_ofResStep
      simpa [raw, hid] using href_d
    simp [hchk]
  · have h := length_encResCert_dedup_le href_d hnodup_d
    rw [hlen_d] at h
    exact h

/-- Any regular resolution refutation of `φ` yields a `regularResolutionProofSystem` proof of
polynomial bit-length `≤ 300 * ((encCNF φ).length + steps.length + 1) ^ 3`. -/
theorem exists_regularResolutionProof_of_isRegularResRefutation {φ : CNF ℕ}
    {steps : List (ResStep ℕ)} (hreg : IsRegularResRefutation φ steps) :
    ∃ π : List Bool, regularResolutionProofSystem π = φ ∧
      π.length ≤ 300 * ((encCNF φ).length + steps.length + 1) ^ 3 := by
  classical
  obtain ⟨href_d, hlen_d, hreg_d_fn, hnodup_d⟩ := dedup_clauses_refutation hreg.1
  let steps₁ : List (ResStep ℕ) := steps.map fun s => ⟨s.clause.dedup, s.just⟩
  have hreg_d : IsRegular steps₁ := hreg_d_fn hreg.2
  let raw := steps₁.map ofResStep
  let mat := canonicalReachMatrix steps₁
  let π := encRegCert ((φ, raw), mat)
  have hproof : regularResolutionProofSystem π = φ := by
    change (if checkRegCert (regCertDecoder.decode π) then
      (regCertDecoder.decode π).1.1 else [[]]) = φ
    rw [regCertDecoder.decode_enc]
    have hchk1 : checkResCert (φ, raw) = true := by
      rw [checkResCert_eq_true_iff, List.map_map]
      have hid : toResStep ∘ ofResStep = id := funext toResStep_ofResStep
      simpa [raw, hid] using href_d
    have hchk2 : checkReachMatrix raw mat = true :=
      checkReachMatrix_canonical href_d.1.1 hreg_d
    simp [checkRegCert, hchk1, hchk2]
  set B := (encCNF φ).length + steps.length + 1
  have hB1 : 1 ≤ B := by omega
  have hB_sq : 1 ≤ B ^ 2 := by nlinarith
  have hB_le_sq : B ≤ B ^ 2 := by nlinarith
  have hB_sq_cb : B ^ 2 ≤ B ^ 3 := by nlinarith
  have hres_enc : (encResCert (φ, raw)).length ≤ 100 * B ^ 3 := by
    have h := length_encResCert_dedup_le href_d hnodup_d
    rw [hlen_d] at h
    exact h
  have hlen_s1 : steps₁.length = steps.length := hlen_d
  have hmat_enc : (encList (encList encBool) mat).length ≤ 7 * B ^ 2 := by
    have hrow : ∀ r ∈ mat, (encList encBool r).length ≤ 3 * B := by
      intro r hr
      simp only [mat, canonicalReachMatrix, List.mem_map] at hr
      obtain ⟨k, _, rfl⟩ := hr
      have h1 := length_encList_le_mul encBool
        ((List.range steps₁.length).map fun m => decide (StepReach steps₁ m k)) 1
        (fun b _ => by cases b <;> simp)
      have hlen_r : ((List.range steps₁.length).map fun m =>
          decide (StepReach steps₁ m k)).length ≤ B := by
        simp only [List.length_map, List.length_range, hlen_s1]; omega
      exact h1.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 3 hlen_r)
    have h1 := length_encList_le_mul (encList encBool) mat (3 * B) hrow
    have hlen_m : mat.length ≤ B := by
      simp only [mat, canonicalReachMatrix, List.length_map, List.length_range, hlen_s1]; omega
    have h2 : 2 * (3 * B) + 1 ≤ 7 * B := by omega
    calc (encList (encList encBool) mat).length
        ≤ mat.length * (2 * (3 * B) + 1) := h1
      _ ≤ B * (7 * B) := Nat.mul_le_mul hlen_m h2
      _ = 7 * B ^ 2 := by ring
  refine ⟨π, hproof, ?_⟩
  calc π.length
      = 2 * (encResCert (φ, raw)).length + 1 + (encList (encList encBool) mat).length :=
        length_encPair ((φ, raw), mat)
    _ ≤ 2 * (100 * B ^ 3) + 1 + 7 * B ^ 2 := by omega
    _ ≤ 300 * B ^ 3 := by nlinarith

/-- Any `regularResolutionProofSystem` proof `π` of `φ` yields a regular resolution refutation of
`φ` with at most `π.length + 1` clauses. -/
theorem exists_isRegularResRefutation_of_regularResolutionProof {φ : CNF ℕ} {π : List Bool}
    (hπ : regularResolutionProofSystem π = φ) :
    ∃ steps : List (ResStep ℕ), IsRegularResRefutation φ steps ∧ steps.length ≤ π.length + 1 := by
  change (if checkRegCert (regCertDecoder.decode π) then
    (regCertDecoder.decode π).1.1 else [[]]) = φ at hπ
  split_ifs at hπ with hchk
  · subst hπ
    simp only [checkRegCert, Bool.and_eq_true] at hchk
    refine ⟨(regCertDecoder.decode π).1.2.map toResStep,
      ⟨checkResCert_eq_true_iff.1 hchk.1, isRegular_of_checkReachMatrix hchk.2⟩, ?_⟩
    simp only [List.length_map]
    -- `(regCertDecoder.decode π).1.2 = (frames (dropFrame (unframe π))).map ...`
    have hlen_raw : (regCertDecoder.decode π).1.2.length ≤ π.length := by
      simp only [regCertDecoder, resCertDecoder, Decoder.pair, Decoder.list, List.length_map]
      have h1 := length_frames_le (dropFrame (unframe π))
      have h2 := length_unframe_add_dropFrame_le (unframe π)
      have h3 := length_unframe_add_dropFrame_le π
      omega
    omega
  · subst hπ
    refine ⟨[⟨[], .init⟩], ⟨⟨⟨?_, ?_⟩, Nat.one_pos, rfl⟩, ?_⟩, by simp⟩
    · intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      exact ⟨hk, ⟨[], List.mem_singleton_self _, Clause.SetEq.refl []⟩⟩
    · intro i j hi hj _
      simp at hi hj; omega
    · intro u v ⟨p, _⟩ x hu
      have hu_lt := p.left_lt
      have hu0 : u = 0 := by simp at hu_lt; omega
      subst hu0
      rw [stepPivot_eq_just_pivot hu_lt] at hu
      simp at hu

/-- Any `resolutionProofSystem` proof `π` of `φ` yields a resolution refutation of `φ` with at most
`π.length + 1` clauses and height at most `π.length`. -/
theorem exists_isResRefutation_of_resolutionProof {φ : CNF ℕ} {π : List Bool}
    (hπ : resolutionProofSystem π = φ) :
    ∃ steps : List (ResStep ℕ), IsResRefutation φ steps ∧
      steps.length ≤ π.length + 1 ∧ derivationHeight steps ≤ π.length := by
  change (if checkResCert (resCertDecoder.decode π) then
    (resCertDecoder.decode π).1 else [[]]) = φ at hπ
  split_ifs at hπ with hchk
  · subst hπ
    have href := checkResCert_eq_true_iff.1 hchk
    have hlen_raw : (resCertDecoder.decode π).2.length ≤ π.length := by
      simp only [resCertDecoder, Decoder.pair, Decoder.list, List.length_map]
      have h1 := length_frames_le (dropFrame π)
      have h2 := length_unframe_add_dropFrame_le π
      omega
    refine ⟨(resCertDecoder.decode π).2.map toResStep, href, by simp; omega, ?_⟩
    have hdh := derivationHeight_le_length ((resCertDecoder.decode π).2.map toResStep)
    simp only [List.length_map] at hdh
    omega
  · subst hπ
    refine ⟨[⟨[], .init⟩], ⟨⟨?_, ?_⟩, Nat.one_pos, rfl⟩, by simp, ?_⟩
    · intro k hk
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      exact ⟨hk, ⟨[], List.mem_singleton_self _, Clause.SetEq.refl []⟩⟩
    · intro i j hi hj _
      simp at hi hj; omega
    · refine derivationHeight_le_iff.2 fun k hk => ?_
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      rw [nodeHeight_init hk rfl]
      exact Nat.zero_le _

/-! ### Effective simulation (Definition 1.1, Remark 1.2, Question 3.2) and Theorem 3.1 -/

/-- **Effective simulation** (Definition 1.1; Pitassi–Santhanam 2010, Definition 2.5):
`P` effectively simulates `Q` if there exists a polynomial-time transformation
`f : CNF ℕ × ℕ → CNF ℕ` (with second argument in unary) preserving unsatisfiability such that
whenever `s` is at least the size of a `Q`-proof of `φ`, `f (φ, s)` has a `P`-proof of length
polynomial in `|(encCNF φ)| + s`. -/
@[expose] def EffectivelySimulates (P Q : ProofSystem encCNF UNSAT) : Prop :=
  ∃ (f : CNF ℕ × ℕ → CNF ℕ),
    ComputableInPolyTime f (encPair encCNF encUnary) encCNF ∧
    (∀ φ s, φ ∈ UNSAT ↔ f (φ, s) ∈ UNSAT) ∧
    ∃ p : Polynomial ℕ, ∀ (φ : CNF ℕ) (s : ℕ) (π : List Bool),
      Q π = φ → π.length ≤ s →
      ∃ π' : List Bool, P π' = f (φ, s) ∧ π'.length ≤ p.eval ((encCNF φ).length + s)

/-- **Strict effective simulation** (Remark 1.2): an effective simulation whose formula
transformation `f : CNF ℕ → CNF ℕ` does not depend on the proof-size parameter `s`. -/
@[expose] def StrictlyEffectivelySimulates (P Q : ProofSystem encCNF UNSAT) : Prop :=
  ∃ (f : CNF ℕ → CNF ℕ),
    ComputableInPolyTime f encCNF encCNF ∧
    (∀ φ, φ ∈ UNSAT ↔ f φ ∈ UNSAT) ∧
    ∃ p : Polynomial ℕ, ∀ (π : List Bool),
      ∃ π' : List Bool, P π' = f (Q π) ∧ π'.length ≤ p.eval π.length

/-- **Question 3.2 (`qn:regular-strictly-effectively-general`)**: open problem asking whether
regular resolution strictly effectively simulates resolution. -/
@[expose] def RegularStrictlyEffectivelySimulatesResolution : Prop :=
  StrictlyEffectivelySimulates regularResolutionProofSystem resolutionProofSystem

/-- `freshBase` is computable in polynomial time. -/
theorem computableInPolyTime_freshBase :
    ComputableInPolyTime freshBase encCNF encNat :=
  (binary_add' (binary_sum.comp SAT.computableInPolyTime_vars) (const 1)).of_enc_eq fun _ => rfl

/-- `levelVar` is computable in polynomial time. -/
theorem computableInPolyTime_levelVar :
    ComputableInPolyTime
      (fun q : ((CNF ℕ × ℕ) × ℕ) × ℕ => levelVar q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encCNF encUnary) encNat) encUnary) encNat := by
  have hq := id' (encIn := encPair (encPair (encPair encCNF encUnary) encNat) encUnary)
  have hcond := decide_eq' hq.snd' hq.fst'.fst'.snd'
  have hidx := idxOfWithInput
    (SAT.computableInPolyTime_distinctVars.comp hq.fst'.fst'.fst') hq.fst'.snd'
  have hidx_bin := unary_to_binary.comp hidx
  have hh_bin := unary_to_binary.comp hq.fst'.fst'.snd'
  have hj_bin := unary_to_binary.comp hq.snd'
  have helse := binary_add'
    (binary_add' (computableInPolyTime_freshBase.comp hq.fst'.fst'.fst')
      (binary_mul' hidx_bin hh_bin)) hj_bin
  exact (hcond.ite' hq.fst'.snd' helse).of_enc_eq fun q => by
    by_cases heq : q.2 = q.1.1.2
    · rw [heq]; simp [levelVar_top]
    · simp [heq, levelVar_of_ne heq]

/-- The Buss–Yolcu formula transformation `bussYolcuFormula` is computable in polynomial time. -/
theorem computableInPolyTime_bussYolcuFormula :
    ComputableInPolyTime (fun p : CNF ℕ × ℕ => bussYolcuFormula p.1 p.2)
      (encPair encCNF encUnary) encCNF := by
  have hp := id' (encIn := encPair encCNF encUnary)
  have hφ := hp.fst'
  have hdvars : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.distinctVars)
      (encPair encCNF encUnary) (encList encNat) :=
    SAT.computableInPolyTime_distinctVars.comp hφ
  have hinner : ComputableInPolyTime
      (fun r : (CNF ℕ × ℕ) × ℕ =>
        (List.range (r.1.2 - 1)).flatMap fun j =>
          [[(levelVar r.1.1 r.1.2 r.2 (j + 1), false), (levelVar r.1.1 r.1.2 r.2 (j + 2), true)],
           [(levelVar r.1.1 r.1.2 r.2 (j + 1), true), (levelVar r.1.1 r.1.2 r.2 (j + 2), false)]])
      (encPair (encPair encCNF encUnary) encNat) encCNF := by
    have hr := id' (encIn := encPair (encPair encCNF encUnary) encNat)
    refine flatMapWithInput (range.comp (unary_sub' hr.fst'.snd' (const 1))) ?_
    have hs := id' (encIn := encPair (encPair (encPair encCNF encUnary) encNat) encUnary)
    have hv1 := computableInPolyTime_levelVar.comp (hs.fst'.prod (unary_add' hs.snd' (const 1)))
    have hv2 := computableInPolyTime_levelVar.comp (hs.fst'.prod (unary_add' hs.snd' (const 2)))
    have hc1 := cons' (hv1.prod (const (encOut := encBool) false))
      (cons' (hv2.prod (const (encOut := encBool) true)) (const (encOut := encClauseNat) []))
    have hc2 := cons' (hv1.prod (const (encOut := encBool) true))
      (cons' (hv2.prod (const (encOut := encBool) false)) (const (encOut := encClauseNat) []))
    exact cons' hc1 (cons' hc2 (const (encOut := encCNF) []))
  exact (listAppend' hφ (flatMapWithInput hdvars hinner)).of_enc_eq fun _ => rfl

/-- **Theorem 3.1 (`thm:regular-effectively-general`, Buss–Yolcu)**: regular resolution effectively
simulates general resolution. -/
theorem regularResolution_effectivelySimulates_resolution :
    EffectivelySimulates regularResolutionProofSystem resolutionProofSystem := by
  refine ⟨fun p => bussYolcuFormula p.1 p.2, computableInPolyTime_bussYolcuFormula, ?_, ?_⟩
  · intro φ s
    simp only [mem_UNSAT, satisfiable_bussYolcuFormula_iff]
  · -- Polynomial bound on `(encCNF (bussYolcuFormula φ s)).length` from `computableInPolyTime`.
    obtain ⟨c_f, d_f, hf_len⟩ :=
      computableInPolyTime_bussYolcuFormula.polyBounded_length.exists_le
    -- Upper bound polynomial `p(X) = 300 * (c_f * (3 * X + 4)^d_f + 6 * (X + 1)^3 + 2)^3`.
    let q_f : Polynomial ℕ := .C c_f * (3 * .X + 4) ^ d_f
    let p_step : Polynomial ℕ := 6 * (.X + 1) ^ 3 + 1
    let p : Polynomial ℕ := .C 300 * (q_f + p_step + 1) ^ 3
    refine ⟨p, fun φ s π hQ hπs => ?_⟩
    obtain ⟨steps, href, hlen_s, hdh_s⟩ := exists_isResRefutation_of_resolutionProof hQ
    obtain ⟨steps', hreg', hsize', -⟩ :=
      exists_regular_refutation_bussYolcuFormula href (hdh_s.trans hπs)
    obtain ⟨π', hP', hlen'⟩ :=
      exists_regularResolutionProof_of_isRegularResRefutation hreg'
    refine ⟨π', hP', ?_⟩
    set X := (encCNF φ).length + s
    have henc_f : (encCNF (bussYolcuFormula φ s)).length ≤ q_f.eval X := by
      have h1 := hf_len (φ, s)
      have hpair : (encPair encCNF encUnary (φ, s)).length + 1 ≤ 3 * X + 4 := by
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have h2 := Nat.mul_le_mul_left c_f (Nat.pow_le_pow_left hpair d_f)
      simpa [q_f] using h1.trans h2
    have hnv : φ.numVars ≤ X := by
      rw [← CNF.length_distinctVars]
      have h1 : φ.distinctVars.length ≤ φ.vars.length := by
        rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)]
        calc φ.distinctVars.toFinset.card = φ.vars.toFinset.card := by
              congr 1; ext v; simp [CNF.mem_distinctVars]
          _ ≤ φ.vars.length := List.toFinset_card_le _
      have h2 := SAT.length_vars_le φ
      omega
    have hs_le : steps.length ≤ X + 1 := by omega
    have hsteps'_le : steps'.length ≤ p_step.eval X := by
      have h6 : 6 * s * φ.numVars * steps.length ≤ 6 * (X + 1) ^ 3 := by
        have h1 : s ≤ X + 1 := by omega
        have h2 : φ.numVars ≤ X + 1 := by omega
        calc 6 * s * φ.numVars * steps.length
            = 6 * (s * (φ.numVars * steps.length)) := by ring
          _ ≤ 6 * ((X + 1) * ((X + 1) * (X + 1))) :=
            Nat.mul_le_mul_left 6 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 hs_le))
          _ = 6 * (X + 1) ^ 3 := by ring
      have hmax : max 1 (6 * s * φ.numVars * steps.length) ≤ 6 * (X + 1) ^ 3 + 1 := by omega
      simpa [p_step] using hsize'.trans hmax
    have hsum : (encCNF (bussYolcuFormula φ s)).length + steps'.length + 1 ≤
        (q_f + p_step + 1).eval X := by
      simp only [Polynomial.eval_add, Polynomial.eval_one]
      omega
    have hfin : 300 * ((encCNF (bussYolcuFormula φ s)).length + steps'.length + 1) ^ 3 ≤
        p.eval X := by
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
      exact Nat.mul_le_mul_left 300 (Nat.pow_le_pow_left hsum 3)
    exact hlen'.trans hfin

end Papers.arxiv_2402_15871
