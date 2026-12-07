module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, Tao Gu, David J.
   Pym, "Inferentialist Resource Semantics", arXiv:2402.09217 (v6),
   https://arxiv.org/abs/2402.09217v6, DOI: https://doi.org/10.46298/entics.14727. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Substructural.BunchedLogic.BaseExtension
public import PaperLib.Logic.Substructural.BunchedLogic.Bunch
public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.SetNotation

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Generic Distributed-System Examples, Compositionality, and Refinement

Formalization of Sections 4 and 5 of Alexander V. Gheorghiu, Tao Gu, and David J. Pym,
*Inferentialist Resource Semantics* (`arXiv:2402.09217v6`,
`mfps.tex`), proved entirely from standard Lean axioms:

1. **Airport Security Architecture (`AirportAtom`, `airportPhi1`, `airportPsi1`, `airportChi1`,
   `airportChi2`, `airportChi3`, `airportDelta2`, `airportPsi2`, `airportGamma2`, `airportPhi2`,
   `airportPhi3`, `airportPolicy`, `airportUnionBase`)**: parametric and concrete BI policy
   formulas, bunches, sequent derivations across check-in, hold-baggage screening, cabin
   security, passport control, boarding gate, and aircraft takeoff, base-extension execution
   (`airport_end_to_end_wand`, `airport_passport_grants_flight`), and an explicit six-location
   union base supporting all policies while preventing boarding without a passport
   (`airportUnionBase_not_derives_flight_from_mulUnit`).
2. **Check-In Base Discrepancy Counterexample & Repaired Coarse/Refined Bases
   (`coarseCheckInBasePrinted`, `not_baseSupports_airportPhi1_coarseCheckInBasePrinted`,
   `airport_printed_checkin_counterexample`, `coarseCheckInBase`, `refinedCheckInBase`)**: proof
   that the printed single-premise check-in base supports `p -* (h * t)` at `∅ₓ` but refutes
   `p -* ((p ∧ t) * h)`, together with repaired coarse and refined check-in bases supporting
   `airportPhi1`.
3. **Multi-Factor Authentication (`mfaPolicy`, `mfa_two_factors_grant_access`,
   `mfaCanonicalBase`, `mfa_duplicate_password_denied`, `mfa_shared_factors_denied`,
   `mfa_single_factor_denied`)**: Bunched Money two-of-three separated-factor policy, positive
   access derivations for every separated factor pair, and security-separation proofs ruling out
   duplicated single factors, non-separated shared factors, and single factors.
4. **Compositional Union & Subsystem Refinement (`distributedUnionBase`,
   `distributed_union_supports`, `distributedUnionBase_derives_le`, `refinement_by_extension`,
   `coarseCheckInBase_derives_le_refinedCheckInBase`, `airportRefinedUnionBase`)**: general
   indexed-family compositionality lifting component support along `Bunch.map` and `Bunch.bind`
   together with interface base entailment, and monotonic subsystem refinement instantiated on the
   refined check-in subsystem.

## Main declarations

- `Papers.arxiv_2402_09217.AirportAtom`
- `Papers.arxiv_2402_09217.airportPhi1`..`Papers.arxiv_2402_09217.airportPolicy`
- `Papers.arxiv_2402_09217.airport_passenger_branch`,
  `Papers.arxiv_2402_09217.airport_parallel_bifurcation`,
  `Papers.arxiv_2402_09217.airport_end_to_end_wand`,
  `Papers.arxiv_2402_09217.airport_passport_grants_flight`,
  `Papers.arxiv_2402_09217.airportUnionBase`,
  `Papers.arxiv_2402_09217.airportUnionBase_passport_derives_flight`,
  `Papers.arxiv_2402_09217.airportUnionBase_not_derives_flight_from_mulUnit`
- `Papers.arxiv_2402_09217.coarseCheckInBasePrinted`,
  `Papers.arxiv_2402_09217.coarseCheckInBasePrinted_supports_wand_mand`,
  `Papers.arxiv_2402_09217.not_baseSupports_airportPhi1_coarseCheckInBasePrinted`,
  `Papers.arxiv_2402_09217.airport_printed_checkin_counterexample`,
  `Papers.arxiv_2402_09217.coarseCheckInBase`,
  `Papers.arxiv_2402_09217.coarseCheckInBase_supports_airportPhi1`,
  `Papers.arxiv_2402_09217.refinedCheckInBase`,
  `Papers.arxiv_2402_09217.refinedCheckInBase_supports_airportPhi1`
- `Papers.arxiv_2402_09217.mfaPolicy`,
  `Papers.arxiv_2402_09217.mfa_two_factors_grant_access`,
  `Papers.arxiv_2402_09217.mfaCanonicalBase`,
  `Papers.arxiv_2402_09217.mfaCanonicalBase_supports_mfaPolicy`,
  `Papers.arxiv_2402_09217.mfa_duplicate_password_denied`,
  `Papers.arxiv_2402_09217.mfa_shared_factors_denied`,
  `Papers.arxiv_2402_09217.mfa_single_factor_denied`
- `Papers.arxiv_2402_09217.distributedUnionBase`,
  `Papers.arxiv_2402_09217.distributed_union_supports`,
  `Papers.arxiv_2402_09217.distributedUnionBase_derives_le`,
  `Papers.arxiv_2402_09217.refinement_by_extension`,
  `Papers.arxiv_2402_09217.coarseCheckInBase_derives_le_refinedCheckInBase`

## Source correspondence

- Section 4:
  - Section 4.1 (`\label{subsec:airport}`, Figure 4 `\label{fig:airport}`, `mfps.tex:837–898`):
    `AirportAtom`, `airportPhi1`..`airportPolicy`, `airport_passenger_branch`,
    `airport_parallel_bifurcation`, `airport_end_to_end_wand`, `airport_passport_grants_flight`,
    `airportUnionBase`, `coarseCheckInBasePrinted`, `coarseCheckInBase`, `refinedCheckInBase`.
  - Section 4.2 (`\label{subsec:mfa}`, `mfps.tex:905–923`):
    `mfaPolicy`, `mfa_two_factors_grant_access`, `mfaCanonicalBase`,
    `mfa_duplicate_password_denied`, `mfa_shared_factors_denied`, `mfa_single_factor_denied`.
- Section 5 (`\label{sec:generality}`, Figure 5 `\label{fig:generic}`, `mfps.tex:924–981`):
  - Remark at `mfps.tex:946–948`: `distributedUnionBase`, `distributed_union_supports`.
  - Remark at `mfps.tex:950–954`: `distributedUnionBase_derives_le`, `refinement_by_extension`,
    `coarseCheckInBase_derives_le_refinedCheckInBase`, `airportRefinedUnionBase`.

## Formalization Notes

- In Section 4.1 (`mfps.tex:878–896`), the prose at `mfps.tex:878–883` requires check-in base
  `B₁` to support `φ₁ = p -* ((p ∧ t) * h)` at `∅ₓ` by reducing `U((p ; t) , h)` to `U(p)`,
  whereas the displayed rules at `mfps.tex:886, 894` omit `p ; ·` and write `U(h , t) ▷ x`. As
  proved in `coarseCheckInBasePrinted_supports_wand_mand` and
  `airport_printed_checkin_counterexample`, `U(h , t) ▷ x ⟹ U(p) ▷ x` supports `p -* (h * t)` at
  `∅ₓ` rather than `p -* ((p ∧ t) * h)`. Restoring `U((p ; t) , h) ▷ x` in `coarseCheckInBase`
  and `refinedCheckInBase` supports `airportPhi1` at `∅ₓ`.
-/

public section

universe u v w

namespace Papers.arxiv_2402_09217

open PaperLib.BunchedLogic

/-! ### Internal Structural Cost, Leaf Presence, and Sequent Combinators -/

private def bunchCost {α : Type u} (c : α → ℕ) : Bunch α → ℕ
  | .leaf a => c a
  | .addUnit | .mulUnit => 0
  | .add A B => max (bunchCost c A) (bunchCost c B)
  | .mul A B => bunchCost c A + bunchCost c B

private lemma bunchCost_of_equiv {α : Type u} (c : α → ℕ) {A B : Bunch α}
    (heq : A ≡ B) : bunchCost c A = bunchCost c B := by
  induction heq <;> simp_all [bunchCost, Nat.max_comm, Nat.max_assoc, Nat.add_comm, Nat.add_assoc]

private lemma bunchCost_fill_mono {α : Type u} (c : α → ℕ) (C : BunchContext α)
    {A B : Bunch α} (h : bunchCost c A ≤ bunchCost c B) :
    bunchCost c (C.fill A) ≤ bunchCost c (C.fill B) := by
  induction C <;>
    simp only [BunchContext.fill_hole, BunchContext.fill_addLeft, BunchContext.fill_addRight,
      BunchContext.fill_mulLeft, BunchContext.fill_mulRight, bunchCost] <;> omega

private lemma bunchCost_fill_eq {α : Type u} (c : α → ℕ) (C : BunchContext α)
    {A B : Bunch α} (h : bunchCost c A = bunchCost c B) :
    bunchCost c (C.fill A) = bunchCost c (C.fill B) :=
  Nat.le_antisymm (bunchCost_fill_mono c C h.le) (bunchCost_fill_mono c C h.ge)

private lemma bunchCost_le_of_derives {α : Type u} (c : α → ℕ) {X : BunchAtomicBase α}
    (hX : ∀ r ∈ X, (∀ pr ∈ r.premises, c pr.2 ≤ bunchCost c pr.1) →
      c r.concl ≤ bunchCost c r.ant)
    {R : Bunch α} {q : α} (hder : BunchBaseDerives X R q) :
    c q ≤ bunchCost c R := by
  induction hder with
  | taut => exact le_rfl
  | initial h => exact hX _ h (by simp)
  | rule h _ ih => exact hX _ h ih
  | weak C _ _ _ ih => exact ih.trans (bunchCost_fill_mono c C (Nat.le_max_left _ _))
  | cont C Q _ ih =>
    rwa [bunchCost_fill_eq c C (by simp [bunchCost] : bunchCost c (.add Q Q) = bunchCost c Q)]
      at ih
  | exch C _ heq ih => rwa [← bunchCost_of_equiv c (BunchEquiv.fill_congr heq)]
  | cut C _ _ _ ih₁ ih₂ => exact ih₂.trans (bunchCost_fill_mono c C ih₁)

private def hasLeaf {α : Type u} : Bunch α → Bool
  | .leaf _ => true
  | .addUnit | .mulUnit => false
  | .add A B | .mul A B => hasLeaf A || hasLeaf B

private lemma hasLeaf_of_equiv {α : Type u} {A B : Bunch α} (heq : A ≡ B) :
    hasLeaf A = hasLeaf B := by
  induction heq <;> simp_all [hasLeaf, Bool.or_comm, Bool.or_assoc]

private lemma hasLeaf_fill_congr {α : Type u} (C : BunchContext α) {A B : Bunch α}
    (h : hasLeaf A = hasLeaf B) : hasLeaf (C.fill A) = hasLeaf (C.fill B) := by
  induction C <;> simp_all [hasLeaf]

private lemma hasLeaf_fill_mono {α : Type u} (C : BunchContext α) {A B : Bunch α}
    (h : hasLeaf A = true → hasLeaf B = true) :
    hasLeaf (C.fill A) = true → hasLeaf (C.fill B) = true := by
  induction C with
  | hole => exact h
  | addLeft _ _ ih | mulLeft _ _ ih =>
    simp only [BunchContext.fill_addLeft, BunchContext.fill_mulLeft, hasLeaf, Bool.or_eq_true]
    exact Or.imp_left ih
  | addRight _ _ ih | mulRight _ _ ih =>
    simp only [BunchContext.fill_addRight, BunchContext.fill_mulRight, hasLeaf, Bool.or_eq_true]
    exact Or.imp_right ih

private lemma hasLeaf_of_derives {α : Type u} {X : BunchAtomicBase α}
    (hX : ∀ r ∈ X, (∀ pr ∈ r.premises, hasLeaf pr.1 = true) → hasLeaf r.ant = true)
    {R : Bunch α} {q : α} (hder : BunchBaseDerives X R q) : hasLeaf R = true := by
  induction hder with
  | taut => rfl
  | initial h => exact hX _ h (by simp)
  | rule h _ ih => exact hX _ h ih
  | weak C Q _ _ ih => exact hasLeaf_fill_mono C (fun hQ ↦ by simp [hasLeaf, hQ]) ih
  | cont C Q _ ih =>
    rwa [hasLeaf_fill_congr C (by simp [hasLeaf] : hasLeaf (.add Q Q) = hasLeaf Q)] at ih
  | exch C _ heq ih => rwa [← hasLeaf_of_equiv (BunchEquiv.fill_congr heq)]
  | cut C T _ _ ih₁ ih₂ => exact hasLeaf_fill_mono C (fun _ ↦ ih₁) ih₂

private lemma biDeriv_add_left {α : Type u} {Γ Δ : Bunch (BIFormula α)} {φ : BIFormula α}
    (h : BIDeriv Γ φ) : BIDeriv (.add Γ Δ) φ := BIDeriv.weak .hole Γ Δ h

private lemma biDeriv_add_right {α : Type u} {Γ Δ : Bunch (BIFormula α)} {φ : BIFormula α}
    (h : BIDeriv Δ φ) : BIDeriv (.add Γ Δ) φ :=
  (BIDeriv.weak .hole Δ Γ h).of_equiv (.add_comm Δ Γ)

private lemma biDeriv_and_intro {α : Type u} {Γ : Bunch (BIFormula α)} {φ ψ : BIFormula α}
    (h₁ : BIDeriv Γ φ) (h₂ : BIDeriv Γ ψ) : BIDeriv Γ (.and φ ψ) :=
  BIDeriv.cont .hole Γ (BIDeriv.andR h₁ h₂)

private lemma biDeriv_imp_mp {α : Type u} {Γ : Bunch (BIFormula α)} {φ ψ : BIFormula α}
    (hφ : BIDeriv Γ φ) (himp : BIDeriv Γ (.imp φ ψ)) : BIDeriv Γ ψ :=
  BIDeriv.cont .hole Γ
    (BIDeriv.cut (.addRight Γ .hole) Γ himp (BIDeriv.impL .hole φ ψ hφ (.id ψ)))

private lemma biDeriv_wand_mp {α : Type u} {Γ Δ : Bunch (BIFormula α)} {φ ψ : BIFormula α}
    (hw : BIDeriv Γ (.wand φ ψ)) (hφ : BIDeriv Δ φ) : BIDeriv (.mul Γ Δ) ψ :=
  (BIDeriv.cut (.mulRight Δ .hole) Γ hw (BIDeriv.wandL .hole φ ψ hφ (.id ψ))).of_equiv
    (.mul_comm Δ Γ)

private lemma derives_of_and_var_supports {α : Type u} {X : BunchAtomicBase α} {U : Bunch α}
    {a b : α} (h : (BIFormula.and (.var a) (.var b)).BaseSupports X U) :
    BunchBaseDerives X U a ∧ BunchBaseDerives X U b := by
  rw [BIFormula.baseSupports_and] at h
  refine ⟨h X Set.Subset.rfl .hole a fun Y _ V ⟨Q₁, _, hV₁, _, hQ₁, _⟩ ↦ ?_,
    h X Set.Subset.rfl .hole b fun Y _ V ⟨_, Q₂, _, hV₂, _, hQ₂⟩ ↦ ?_⟩
  · rw [BIFormula.baseSupports_var] at hQ₁; exact BunchBaseDerives.of_bunchExt hV₁ hQ₁
  · rw [BIFormula.baseSupports_var] at hQ₂; exact BunchBaseDerives.of_bunchExt hV₂ hQ₂

private lemma derives_of_mand_var_axiom {α : Type u} {X : BunchAtomicBase α} {U : Bunch α}
    {a b c : α} (hax : BunchAtomicRule.axiomRule (.mul (.leaf a) (.leaf b)) c ∈ X)
    (hmand : (BIFormula.mand (.var a) (.var b)).BaseSupports X U) :
    BunchBaseDerives X U c := by
  rw [BIFormula.baseSupports_mand] at hmand
  refine hmand X Set.Subset.rfl .hole c fun Y hXY V ⟨Q₁, Q₂, hV, hQ₁, hQ₂⟩ ↦ ?_
  rw [BIFormula.baseSupports_var] at hQ₁ hQ₂
  have hrule : BunchBaseDerives Y (.mul (.leaf a) (.leaf b)) c :=
    BunchBaseDerives.initial (hXY hax)
  have hcut₁ := BunchBaseDerives.cut (.mulLeft .hole (.leaf b)) Q₁ hQ₁ hrule
  exact BunchBaseDerives.of_bunchExt hV
    (BunchBaseDerives.cut (.mulRight Q₁ .hole) Q₂ hQ₂ hcut₁)

/-! ### Airport Security Processes -/

/-- Concrete atomic resource alphabet for the departure airport security architecture:
passport (`passport`), ticket (`ticket`), hold-baggage label (`baggageLabel`), security clearance
tokens (`secHold`, `secCab`, `secPass`, `secGate`), flight (`flight`), passport data fields
(`passportName`, `passportDob`, `passportNum`), and a distinct probe atom (`probeAtom`). -/
inductive AirportAtom : Type where
  | passport | ticket | baggageLabel | secHold | secCab | secPass
  | secGate | flight | passportName | passportDob | passportNum | probeAtom
  deriving DecidableEq, Repr

/-- Canonical `Inhabited` instance on `AirportAtom`. -/
instance instInhabitedAirportAtom : Inhabited AirportAtom := ⟨.passport⟩

/-- Check-in location policy `φ₁ = p -* ((p ∧ t) * h)`. -/
def airportPhi1 {α : Type u} (p t h : α) : BIFormula α :=
  .wand (.var p) (.mand (.and (.var p) (.var t)) (.var h))

theorem airportPhi1_def {α : Type u} (p t h : α) :
    airportPhi1 p t h = .wand (.var p) (.mand (.and (.var p) (.var t)) (.var h)) := by rfl

/-- Hold-baggage screening policy `ψ₁ = h -* s_hold`. -/
def airportPsi1 {α : Type u} (h sHold : α) : BIFormula α := .wand (.var h) (.var sHold)

theorem airportPsi1_def {α : Type u} (h sHold : α) :
    airportPsi1 h sHold = .wand (.var h) (.var sHold) := by rfl

/-- Cabin-security gate policy `χ₁ = t → s_cab`. -/
def airportChi1 {α : Type u} (t sCab : α) : BIFormula α := .imp (.var t) (.var sCab)

theorem airportChi1_def {α : Type u} (t sCab : α) :
    airportChi1 t sCab = .imp (.var t) (.var sCab) := by rfl

/-- Passport-control policy `χ₂ = (s_cab ∧ p) → s_pass`. -/
def airportChi2 {α : Type u} (p sCab sPass : α) : BIFormula α :=
  .imp (.and (.var sCab) (.var p)) (.var sPass)

theorem airportChi2_def {α : Type u} (p sCab sPass : α) :
    airportChi2 p sCab sPass = .imp (.and (.var sCab) (.var p)) (.var sPass) := by rfl

/-- Boarding-gate policy `χ₃ = ((s_pass ∧ p) ∧ t) → s_gate`. -/
def airportChi3 {α : Type u} (p t sPass sGate : α) : BIFormula α :=
  .imp (.and (.and (.var sPass) (.var p)) (.var t)) (.var sGate)

theorem airportChi3_def {α : Type u} (p t sPass sGate : α) :
    airportChi3 p t sPass sGate =
      .imp (.and (.and (.var sPass) (.var p)) (.var t)) (.var sGate) := by rfl

/-- Shared passenger-branch policy bunch `Δ₂ = (χ₁ ; χ₂) ; χ₃`. -/
def airportDelta2 {α : Type u} (p t sCab sPass sGate : α) : Bunch (BIFormula α) :=
  .add (.add (.leaf (airportChi1 t sCab)) (.leaf (airportChi2 p sCab sPass)))
    (.leaf (airportChi3 p t sPass sGate))

theorem airportDelta2_def {α : Type u} (p t sCab sPass sGate : α) :
    airportDelta2 p t sCab sPass sGate =
      .add (.add (.leaf (airportChi1 t sCab)) (.leaf (airportChi2 p sCab sPass)))
        (.leaf (airportChi3 p t sPass sGate)) := by rfl

/-- Formula translation `ψ₂ = (χ₁ ∧ χ₂) ∧ χ₃` of `airportDelta2`. -/
def airportPsi2 {α : Type u} (p t sCab sPass sGate : α) : BIFormula α :=
  .and (.and (airportChi1 t sCab) (airportChi2 p sCab sPass)) (airportChi3 p t sPass sGate)

theorem airportPsi2_def {α : Type u} (p t sCab sPass sGate : α) :
    airportPsi2 p t sCab sPass sGate =
      .and (.and (airportChi1 t sCab) (airportChi2 p sCab sPass))
        (airportChi3 p t sPass sGate) := by rfl

/-- Parallel middle-stage policy bunch `Γ₂ = ψ₁ , Δ₂`. -/
def airportGamma2 {α : Type u} (p t h sHold sCab sPass sGate : α) : Bunch (BIFormula α) :=
  .mul (.leaf (airportPsi1 h sHold)) (airportDelta2 p t sCab sPass sGate)

theorem airportGamma2_def {α : Type u} (p t h sHold sCab sPass sGate : α) :
    airportGamma2 p t h sHold sCab sPass sGate =
      .mul (.leaf (airportPsi1 h sHold)) (airportDelta2 p t sCab sPass sGate) := by rfl

/-- Formula translation `φ₂ = ψ₁ * ψ₂` of `airportGamma2`. -/
def airportPhi2 {α : Type u} (p t h sHold sCab sPass sGate : α) : BIFormula α :=
  .mand (airportPsi1 h sHold) (airportPsi2 p t sCab sPass sGate)

theorem airportPhi2_def {α : Type u} (p t h sHold sCab sPass sGate : α) :
    airportPhi2 p t h sHold sCab sPass sGate =
      .mand (airportPsi1 h sHold) (airportPsi2 p t sCab sPass sGate) := by rfl

/-- Aircraft boarding and departure policy `φ₃ = (s_gate * s_hold) -* f`. -/
def airportPhi3 {α : Type u} (sGate sHold f : α) : BIFormula α :=
  .wand (.mand (.var sGate) (.var sHold)) (.var f)

theorem airportPhi3_def {α : Type u} (sGate sHold f : α) :
    airportPhi3 sGate sHold f = .wand (.mand (.var sGate) (.var sHold)) (.var f) := by rfl

/-- Composed three-stage airport policy formula `φ₁ -* ((ψ₁ * ψ₂) -* φ₃)`. -/
def airportPolicy {α : Type u} (p t h sHold sCab sPass sGate f : α) : BIFormula α :=
  .wand (airportPhi1 p t h)
    (.wand (airportPhi2 p t h sHold sCab sPass sGate) (airportPhi3 sGate sHold f))

theorem airportPolicy_def {α : Type u} (p t h sHold sCab sPass sGate f : α) :
    airportPolicy p t h sHold sCab sPass sGate f =
      .wand (airportPhi1 p t h)
        (.wand (airportPhi2 p t h sHold sCab sPass sGate) (airportPhi3 sGate sHold f)) := by rfl

/-- Check-in sequent derivation: `φ₁ , p ⊢_BI (p ∧ t) * h`. -/
theorem airport_checkin_branch {α : Type u} (p t h : α) :
    BIDeriv (.mul (.leaf (airportPhi1 p t h)) (.leaf (.var p)))
      (.mand (.and (.var p) (.var t)) (.var h)) :=
  biDeriv_wand_mp (.id _) (.id _)

/-- Passenger-branch sequent derivation across security, passport control, and gate:
`Δ₂ ; (p ; t) ⊢_BI s_gate`. -/
theorem airport_passenger_branch {α : Type u} (p t sCab sPass sGate : α) :
    BIDeriv (.add (airportDelta2 p t sCab sPass sGate)
      (.add (.leaf (.var p)) (.leaf (.var t)))) (.var sGate) := by
  rw [airportDelta2_def, airportChi1_def, airportChi2_def, airportChi3_def]
  let Γ : Bunch (BIFormula α) :=
    .add (.add (.add (.leaf (.imp (.var t) (.var sCab)))
        (.leaf (.imp (.and (.var sCab) (.var p)) (.var sPass))))
      (.leaf (.imp (.and (.and (.var sPass) (.var p)) (.var t)) (.var sGate))))
      (.add (.leaf (.var p)) (.leaf (.var t)))
  have hp : BIDeriv Γ (.var p) := biDeriv_add_right (biDeriv_add_left (.id _))
  have ht : BIDeriv Γ (.var t) := biDeriv_add_right (biDeriv_add_right (.id _))
  have hχ₁ : BIDeriv Γ (.imp (.var t) (.var sCab)) :=
    biDeriv_add_left (biDeriv_add_left (biDeriv_add_left (.id _)))
  have hχ₂ : BIDeriv Γ (.imp (.and (.var sCab) (.var p)) (.var sPass)) :=
    biDeriv_add_left (biDeriv_add_left (biDeriv_add_right (.id _)))
  have hχ₃ : BIDeriv Γ (.imp (.and (.and (.var sPass) (.var p)) (.var t)) (.var sGate)) :=
    biDeriv_add_left (biDeriv_add_right (.id _))
  have hsCab := biDeriv_imp_mp ht hχ₁
  have hsPass := biDeriv_imp_mp (biDeriv_and_intro hsCab hp) hχ₂
  exact biDeriv_imp_mp (biDeriv_and_intro (biDeriv_and_intro hsPass hp) ht) hχ₃

/-- Formula-translated passenger-branch derivation: `ψ₂ ; (p ∧ t) ⊢_BI s_gate`. -/
theorem airport_passenger_branch_formula {α : Type u} (p t sCab sPass sGate : α) :
    BIDeriv (.add (.leaf (airportPsi2 p t sCab sPass sGate))
      (.leaf (.and (.var p) (.var t)))) (.var sGate) := by
  rw [airportPsi2_def]
  refine BIDeriv.andL (.addRight _ .hole) (.var p) (.var t) ?_
  refine BIDeriv.andL (.addLeft .hole _) _ _ ?_
  refine BIDeriv.andL (.addLeft (.addLeft .hole _) _) _ _ ?_
  exact airport_passenger_branch p t sCab sPass sGate

/-- Parallel bifurcation sequent derivation combining the passenger branch `Δ₂ ; (p ; t)` and
hold-baggage screening `ψ₁ , h` into `s_gate * s_hold`. -/
theorem airport_parallel_bifurcation {α : Type u} (p t h sHold sCab sPass sGate : α) :
    BIDeriv (.mul (.add (airportDelta2 p t sCab sPass sGate)
      (.add (.leaf (.var p)) (.leaf (.var t))))
      (.mul (.leaf (airportPsi1 h sHold)) (.leaf (.var h))))
      (.mand (.var sGate) (.var sHold)) :=
  BIDeriv.mandR (airport_passenger_branch p t sCab sPass sGate)
    (biDeriv_wand_mp (.id _) (.id _))

/-- Post-check-in pipeline sequent derivation combining parallel screening and aircraft policy
`φ₃` into flight `f`. -/
theorem airport_post_checkin_pipeline {α : Type u} (p t h sHold sCab sPass sGate f : α) :
    BIDeriv (.mul (.leaf (airportPhi3 sGate sHold f))
      (.mul (.add (airportDelta2 p t sCab sPass sGate)
        (.add (.leaf (.var p)) (.leaf (.var t))))
        (.mul (.leaf (airportPsi1 h sHold)) (.leaf (.var h)))))
      (.var f) :=
  biDeriv_wand_mp (.id _) (airport_parallel_bifurcation p t h sHold sCab sPass sGate)

/-- Compositional `BIDeriv` elimination of `airportPolicy` against `airportPhi1` and
`airportGamma2` yielding `airportPhi3`. -/
theorem airport_policy_entails_aircraft {α : Type u} (p t h sHold sCab sPass sGate f : α) :
    BIDeriv (.mul (.mul (.leaf (airportPolicy p t h sHold sCab sPass sGate f))
      (.leaf (airportPhi1 p t h))) (airportGamma2 p t h sHold sCab sPass sGate))
      (airportPhi3 sGate sHold f) := by
  have hΔ₂ : BIDeriv (airportDelta2 p t sCab sPass sGate) (airportPsi2 p t sCab sPass sGate) := by
    rw [airportDelta2_def, airportPsi2_def]
    exact BIDeriv.andR (BIDeriv.andR (.id _) (.id _)) (.id _)
  have hΓ₂ : BIDeriv (airportGamma2 p t h sHold sCab sPass sGate)
      (airportPhi2 p t h sHold sCab sPass sGate) := by
    rw [airportGamma2_def, airportPhi2_def]; exact BIDeriv.mandR (.id _) hΔ₂
  exact biDeriv_wand_mp (biDeriv_wand_mp (.id _) (.id _)) hΓ₂

/-- End-to-end Base-extension Semantics theorem for the six-location airport architecture: in any
atomic base `B` supporting `φ₁`, `ψ₁`, and `φ₃` at `∅ₓ` and `ψ₂` at `∅₊`, `B` supports `p -* f` at
`∅ₓ`. -/
theorem airport_end_to_end_wand {α : Type u} {B : BunchAtomicBase α}
    {p t h sHold sCab sPass sGate f : α}
    (hφ₁ : (airportPhi1 p t h).BaseSupports B .mulUnit)
    (hψ₁ : (airportPsi1 h sHold).BaseSupports B .mulUnit)
    (hψ₂ : (airportPsi2 p t sCab sPass sGate).BaseSupports B .addUnit)
    (hφ₃ : (airportPhi3 sGate sHold f).BaseSupports B .mulUnit) :
    (BIFormula.wand (.var p) (.var f)).BaseSupports B .mulUnit := by
  rw [BIFormula.baseSupports_wand]
  intro X hBX U hp
  refine BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left U).symm ?_
  rw [BIFormula.baseSupports_var]
  have hmand : (BIFormula.mand (.and (.var p) (.var t)) (.var h)).BaseSupports X U := by
    rw [airportPhi1_def, BIFormula.baseSupports_wand] at hφ₁
    exact BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left U) (hφ₁ X hBX U hp)
  rw [BIFormula.baseSupports_mand] at hmand
  refine hmand X Set.Subset.rfl .hole f fun Y hXY V ⟨Q₁, Q₂, hV, hQ₁, hQ₂⟩ ↦ ?_
  have hBY : B ⊆ Y := hBX.trans hXY
  have hadd : (Bunch.add (.leaf (airportPsi2 p t sCab sPass sGate))
      (.leaf (.and (.var p) (.var t)))).BaseSupports Y Q₁ := by
    rw [Bunch.baseSupports_add]
    exact ⟨.addUnit, Q₁, BunchExt.addUnit_le Q₁, BunchExt.refl Q₁, hψ₂.mono_base hBY, hQ₁⟩
  have hsGate : (BIFormula.var sGate).BaseSupports Y Q₁ :=
    (Bunch.baseEntails_iff _ _).mp
      (BIDeriv.baseEntails (airport_passenger_branch_formula p t sCab sPass sGate)) Y Q₁ hadd
  have hsHold : (BIFormula.var sHold).BaseSupports Y Q₂ := by
    rw [airportPsi1_def, BIFormula.baseSupports_wand] at hψ₁
    exact BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left Q₂) (hψ₁ Y hBY Q₂ hQ₂)
  have hmul : (Bunch.mul (.leaf (.var sGate)) (.leaf (.var sHold))).BaseSupports Y V := by
    rw [Bunch.baseSupports_mul]; exact ⟨Q₁, Q₂, hV, hsGate, hsHold⟩
  have hmandGH : (BIFormula.mand (.var sGate) (.var sHold)).BaseSupports Y V :=
    (Bunch.baseEntails_iff _ _).mp (BIDeriv.baseEntails (BIDeriv.mandR (.id _) (.id _))) Y V hmul
  rw [airportPhi3_def, BIFormula.baseSupports_wand] at hφ₃
  have hf := BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left V) (hφ₃ Y hBY V hmandGH)
  rwa [BIFormula.baseSupports_var] at hf

/-- Supplying passport `.leaf p` to any base `B` supporting `φ₁`, `ψ₁`, and `φ₃` at `∅ₓ` and `ψ₂`
at `∅₊` yields flight `f`. -/
theorem airport_passport_grants_flight {α : Type u} {B : BunchAtomicBase α}
    {p t h sHold sCab sPass sGate f : α}
    (hφ₁ : (airportPhi1 p t h).BaseSupports B .mulUnit)
    (hψ₁ : (airportPsi1 h sHold).BaseSupports B .mulUnit)
    (hψ₂ : (airportPsi2 p t sCab sPass sGate).BaseSupports B .addUnit)
    (hφ₃ : (airportPhi3 sGate sHold f).BaseSupports B .mulUnit) :
    (BIFormula.var f).BaseSupports B (.leaf p) := by
  have hwand := airport_end_to_end_wand hφ₁ hψ₁ hψ₂ hφ₃
  rw [BIFormula.baseSupports_wand] at hwand
  exact BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left (.leaf p))
    (hwand B Set.Subset.rfl (.leaf p) (BunchBaseDerives.taut p))

/-! ### Check-In Base Discrepancy Counterexample and Repaired Bases -/

/-- Printed coarse check-in base `{ U(h , t) ▷ x ⟹ U(p) ▷ x }` omitting `p ; ·` from the premise
resource bunch. -/
def coarseCheckInBasePrinted {α : Type u} (p t h : α) : BunchAtomicBase α :=
  { r | ∃ (U : BunchContext α) (x : α),
      r = BunchAtomicRule.rule (U.fill (.leaf p)) x
        [(U.fill (.mul (.leaf h) (.leaf t)), x)] }

theorem coarseCheckInBasePrinted_def {α : Type u} (p t h : α) :
    coarseCheckInBasePrinted p t h =
      { r | ∃ (U : BunchContext α) (x : α),
          r = BunchAtomicRule.rule (U.fill (.leaf p)) x
            [(U.fill (.mul (.leaf h) (.leaf t)), x)] } := by rfl

@[simp] theorem mem_coarseCheckInBasePrinted_iff {α : Type u} (p t h : α)
    (r : BunchAtomicRule α) :
    r ∈ coarseCheckInBasePrinted p t h ↔
      ∃ (U : BunchContext α) (x : α),
        r = BunchAtomicRule.rule (U.fill (.leaf p)) x
          [(U.fill (.mul (.leaf h) (.leaf t)), x)] := by rfl

/-- The printed coarse check-in base supports `p -* (h * t)` at `∅ₓ`. -/
theorem coarseCheckInBasePrinted_supports_wand_mand {α : Type u} (p t h : α) :
    (BIFormula.wand (.var p) (.mand (.var h) (.var t))).BaseSupports
      (coarseCheckInBasePrinted p t h) .mulUnit := by
  rw [BIFormula.baseSupports_wand]
  intro X hBX W hp
  rw [BIFormula.baseSupports_var] at hp
  refine BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left W).symm ?_
  rw [BIFormula.baseSupports_mand]
  intro Y hXY U x hprem
  have hht : BunchBaseDerives Y (U.fill (.mul (.leaf h) (.leaf t))) x :=
    hprem Y Set.Subset.rfl (.mul (.leaf h) (.leaf t))
      ⟨.leaf h, .leaf t, BunchExt.refl _, BunchBaseDerives.taut h, BunchBaseDerives.taut t⟩
  have hmem := hXY (hBX (mem_coarseCheckInBasePrinted_iff p t h _ |>.mpr ⟨U, x, rfl⟩))
  exact BunchBaseDerives.cut U W (hp.mono_base hXY)
    (BunchBaseDerives.rule hmem (by simp [hht]))

/-- General counterexample refuting `(airportPhi1 p t h).BaseSupports
(coarseCheckInBasePrinted p t h) .mulUnit` whenever `p, t, h, x₀` satisfy distinctness. -/
theorem not_baseSupports_airportPhi1_coarseCheckInBasePrinted {α : Type u}
    {p t h x₀ : α} (hpx : p ≠ x₀) (htx : t ≠ x₀) (hhx : h ≠ x₀)
    (hhp : h ≠ p) (htp : t ≠ p) :
    ¬ (airportPhi1 p t h).BaseSupports (coarseCheckInBasePrinted p t h) .mulUnit := by
  classical
  intro hsupp
  let r₀ : BunchAtomicRule α :=
    BunchAtomicRule.axiomRule (.mul (.add (.leaf p) (.leaf t)) (.leaf h)) x₀
  let X : BunchAtomicBase α := coarseCheckInBasePrinted p t h ∪ {r₀}
  rw [airportPhi1_def, BIFormula.baseSupports_wand] at hsupp
  have hmand : (BIFormula.mand (.and (.var p) (.var t)) (.var h)).BaseSupports X (.leaf p) :=
    BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left (.leaf p))
      (hsupp X Set.subset_union_left (.leaf p) (BunchBaseDerives.taut p))
  rw [BIFormula.baseSupports_mand] at hmand
  have hder : BunchBaseDerives X (.leaf p) x₀ := by
    refine hmand X Set.Subset.rfl .hole x₀ fun Y hXY V ⟨Q₁, Q₂, hV, hQ₁, hQ₂⟩ ↦ ?_
    obtain ⟨hQ₁p, hQ₁t⟩ := derives_of_and_var_supports hQ₁
    rw [BIFormula.baseSupports_var] at hQ₂
    have hr₀ : BunchBaseDerives Y (.mul (.add (.leaf p) (.leaf t)) (.leaf h)) x₀ :=
      BunchBaseDerives.initial (hXY (Or.inr rfl))
    have hc₁ := BunchBaseDerives.cut (.mulLeft (.addLeft .hole (.leaf t)) (.leaf h)) Q₁ hQ₁p hr₀
    have hc₂ := BunchBaseDerives.cut (.mulLeft (.addRight Q₁ .hole) (.leaf h)) Q₁ hQ₁t hc₁
    have hc₃ := BunchBaseDerives.cont (.mulLeft .hole (.leaf h)) Q₁ hc₂
    exact BunchBaseDerives.of_bunchExt hV
      (BunchBaseDerives.cut (.mulRight Q₁ .hole) Q₂ hQ₂ hc₃)
  let c : α → ℕ := fun a ↦
    if a = x₀ then 3 else if a = p then 2 else if a = h ∨ a = t then 1 else 0
  have hcx : c x₀ = 3 := by simp [c]
  have hcp : c p = 2 := by simp [c, hpx]
  have hch : c h = 1 := by simp [c, hhx, hhp]
  have hct : c t = 1 := by simp [c, htx, htp]
  have hcost := bunchCost_le_of_derives c (X := X) ?_ hder
  · simp [bunchCost, hcx, hcp] at hcost
  · intro r hr hprem
    simp only [X, Set.mem_union, mem_coarseCheckInBasePrinted_iff, Set.mem_singleton_iff] at hr
    rcases hr with ⟨U, x, rfl⟩ | rfl
    · have hpre := hprem (U.fill (.mul (.leaf h) (.leaf t)), x) (by simp)
      have heq : bunchCost c (.leaf p) = bunchCost c (.mul (.leaf h) (.leaf t)) := by
        simp [bunchCost, hcp, hch, hct]
      simpa [BunchAtomicRule.rule_concl, BunchAtomicRule.rule_ant,
        bunchCost_fill_eq c U heq] using hpre
    · simp [r₀, BunchAtomicRule.axiomRule_concl, BunchAtomicRule.axiomRule_ant,
        bunchCost, hcx, hcp, hct, hch]

/-- Concrete instantiation of the printed check-in base counterexample on `AirportAtom`. -/
theorem airport_printed_checkin_counterexample :
    ¬ (airportPhi1 AirportAtom.passport .ticket .baggageLabel).BaseSupports
      (coarseCheckInBasePrinted .passport .ticket .baggageLabel) .mulUnit :=
  not_baseSupports_airportPhi1_coarseCheckInBasePrinted (x₀ := .probeAtom)
    nofun nofun nofun nofun nofun

/-- Instantiation of the printed check-in base counterexample on `ℕ`. -/
theorem airport_printed_checkin_counterexample_nat :
    ¬ (airportPhi1 0 1 2).BaseSupports (coarseCheckInBasePrinted 0 1 2) .mulUnit :=
  not_baseSupports_airportPhi1_coarseCheckInBasePrinted (x₀ := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Repaired coarse check-in base `{ U((p ; t) , h) ▷ x ⟹ U(p) ▷ x }`. -/
def coarseCheckInBase {α : Type u} (p t h : α) : BunchAtomicBase α :=
  { r | ∃ (U : BunchContext α) (x : α),
      r = BunchAtomicRule.rule (U.fill (.leaf p)) x
        [(U.fill (.mul (.add (.leaf p) (.leaf t)) (.leaf h)), x)] }

theorem coarseCheckInBase_def {α : Type u} (p t h : α) :
    coarseCheckInBase p t h =
      { r | ∃ (U : BunchContext α) (x : α),
          r = BunchAtomicRule.rule (U.fill (.leaf p)) x
            [(U.fill (.mul (.add (.leaf p) (.leaf t)) (.leaf h)), x)] } := by rfl

@[simp] theorem mem_coarseCheckInBase_iff {α : Type u} (p t h : α) (r : BunchAtomicRule α) :
    r ∈ coarseCheckInBase p t h ↔
      ∃ (U : BunchContext α) (x : α),
        r = BunchAtomicRule.rule (U.fill (.leaf p)) x
          [(U.fill (.mul (.add (.leaf p) (.leaf t)) (.leaf h)), x)] := by rfl

/-- The repaired coarse check-in base supports `airportPhi1 p t h` at `∅ₓ`. -/
theorem coarseCheckInBase_supports_airportPhi1 {α : Type u} (p t h : α) :
    (airportPhi1 p t h).BaseSupports (coarseCheckInBase p t h) .mulUnit := by
  rw [airportPhi1_def, BIFormula.baseSupports_wand]
  intro X hBX W hp
  rw [BIFormula.baseSupports_var] at hp
  refine BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left W).symm ?_
  rw [BIFormula.baseSupports_mand]
  intro Y hXY U x hprem
  have hand : (BIFormula.and (.var p) (.var t)).BaseSupports Y (.add (.leaf p) (.leaf t)) := by
    refine (Bunch.baseEntails_iff _ _).mp (BIDeriv.baseEntails (BIDeriv.andR (.id _) (.id _)))
      Y (.add (.leaf p) (.leaf t)) ?_
    rw [Bunch.baseSupports_add]
    exact ⟨.leaf p, .leaf t, BunchExt.add_left _ _, BunchExt.add_right _ _,
      BunchBaseDerives.taut p, BunchBaseDerives.taut t⟩
  have hpt_h := hprem Y Set.Subset.rfl (.mul (.add (.leaf p) (.leaf t)) (.leaf h))
    ⟨.add (.leaf p) (.leaf t), .leaf h, BunchExt.refl _, hand, BunchBaseDerives.taut h⟩
  have hmem := hXY (hBX (mem_coarseCheckInBase_iff p t h _ |>.mpr ⟨U, x, rfl⟩))
  exact BunchBaseDerives.cut U W (hp.mono_base hXY)
    (BunchBaseDerives.rule hmem (by simp [hpt_h]))

/-- Repaired refined check-in base modeling passport field extraction, ticket and baggage-label
issuance, and the multi-premise check-in rule. -/
def refinedCheckInBase {α : Type u} (p pName pDob pNum t h : α) : BunchAtomicBase α :=
  { BunchAtomicRule.axiomRule (.leaf p) pName,
    BunchAtomicRule.axiomRule (.leaf p) pDob,
    BunchAtomicRule.axiomRule (.leaf p) pNum,
    BunchAtomicRule.axiomRule (.leaf pNum) t,
    BunchAtomicRule.axiomRule (.mul (.leaf pName) (.leaf t)) h } ∪
  { r | ∃ (U : BunchContext α) (x : α),
      r = BunchAtomicRule.rule (U.fill (.leaf p)) x
        [(.leaf pNum, t), (.mul (.leaf pName) (.leaf t), h),
         (U.fill (.mul (.add (.leaf p) (.leaf t)) (.leaf h)), x)] }

theorem refinedCheckInBase_def {α : Type u} (p pName pDob pNum t h : α) :
    refinedCheckInBase p pName pDob pNum t h =
      { BunchAtomicRule.axiomRule (.leaf p) pName,
        BunchAtomicRule.axiomRule (.leaf p) pDob,
        BunchAtomicRule.axiomRule (.leaf p) pNum,
        BunchAtomicRule.axiomRule (.leaf pNum) t,
        BunchAtomicRule.axiomRule (.mul (.leaf pName) (.leaf t)) h } ∪
      { r | ∃ (U : BunchContext α) (x : α),
          r = BunchAtomicRule.rule (U.fill (.leaf p)) x
            [(.leaf pNum, t), (.mul (.leaf pName) (.leaf t), h),
             (U.fill (.mul (.add (.leaf p) (.leaf t)) (.leaf h)), x)] } := by rfl

@[simp] theorem mem_refinedCheckInBase_iff {α : Type u} (p pName pDob pNum t h : α)
    (r : BunchAtomicRule α) :
    r ∈ refinedCheckInBase p pName pDob pNum t h ↔
      (r = BunchAtomicRule.axiomRule (.leaf p) pName ∨
       r = BunchAtomicRule.axiomRule (.leaf p) pDob ∨
       r = BunchAtomicRule.axiomRule (.leaf p) pNum ∨
       r = BunchAtomicRule.axiomRule (.leaf pNum) t ∨
       r = BunchAtomicRule.axiomRule (.mul (.leaf pName) (.leaf t)) h) ∨
      ∃ (U : BunchContext α) (x : α),
        r = BunchAtomicRule.rule (U.fill (.leaf p)) x
          [(.leaf pNum, t), (.mul (.leaf pName) (.leaf t), h),
           (U.fill (.mul (.add (.leaf p) (.leaf t)) (.leaf h)), x)] := by
  simp [refinedCheckInBase]

/-- Every atomic derivation over `coarseCheckInBase p t h ∪ X` lifts to
`refinedCheckInBase p pName pDob pNum t h ∪ X`. -/
theorem coarseCheckInBase_derives_le_refinedCheckInBase {α : Type u}
    (p pName pDob pNum t h : α) (X : BunchAtomicBase α) (P : Bunch α) (q : α)
    (hder : BunchBaseDerives (coarseCheckInBase p t h ∪ X) P q) :
    BunchBaseDerives (refinedCheckInBase p pName pDob pNum t h ∪ X) P q := by
  induction hder with
  | taut a => exact BunchBaseDerives.taut a
  | initial hr =>
    simp only [Set.mem_union, mem_coarseCheckInBase_iff] at hr
    rcases hr with ⟨U, x, hEq⟩ | hrX
    · have hnil := congrArg BunchAtomicRule.premises hEq; simp at hnil
    · exact BunchBaseDerives.initial (Or.inr hrX)
  | @rule P₀ q₀ premises hr _ ih =>
    simp only [Set.mem_union, mem_coarseCheckInBase_iff] at hr
    rcases hr with ⟨U, x, hEq⟩ | hrX
    · have hP : P₀ = U.fill (.leaf p) := by simpa using congrArg BunchAtomicRule.ant hEq
      have hq : q₀ = x := by simpa using congrArg BunchAtomicRule.concl hEq
      subst hP; subst hq
      have hpr : premises = [(U.fill (.mul (.add (.leaf p) (.leaf t)) (.leaf h)), q₀)] := by
        simpa using congrArg BunchAtomicRule.premises hEq
      subst hpr
      let R := refinedCheckInBase p pName pDob pNum t h ∪ X
      have ht_der : BunchBaseDerives R (.leaf pNum) t :=
        BunchBaseDerives.initial (Set.mem_union_left X
          ((mem_refinedCheckInBase_iff _ _ _ _ _ _ _).mpr
            (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      have hh_der : BunchBaseDerives R (.mul (.leaf pName) (.leaf t)) h :=
        BunchBaseDerives.initial (Set.mem_union_left X
          ((mem_refinedCheckInBase_iff _ _ _ _ _ _ _).mpr
            (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      have hx_der := ih (U.fill (.mul (.add (.leaf p) (.leaf t)) (.leaf h)), q₀) (by simp)
      have hrmem : BunchAtomicRule.rule (U.fill (.leaf p)) q₀
          [(.leaf pNum, t), (.mul (.leaf pName) (.leaf t), h),
           (U.fill (.mul (.add (.leaf p) (.leaf t)) (.leaf h)), q₀)] ∈ R :=
        Set.mem_union_left X ((mem_refinedCheckInBase_iff _ _ _ _ _ _ _).mpr
          (Or.inr ⟨U, q₀, rfl⟩))
      refine BunchBaseDerives.rule hrmem ?_
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · exact ht_der
      · exact hh_der
      · exact hx_der
    · exact BunchBaseDerives.rule (Or.inr hrX) ih
  | weak C Q Q' _ ih => exact BunchBaseDerives.weak C Q Q' ih
  | cont C Q _ ih => exact BunchBaseDerives.cont C Q ih
  | exch C _ heq ih => exact BunchBaseDerives.exch C ih heq
  | cut C T _ _ ih₁ ih₂ => exact BunchBaseDerives.cut C T ih₁ ih₂

/-- The repaired refined check-in base supports `airportPhi1 p t h` at `∅ₓ`. -/
theorem refinedCheckInBase_supports_airportPhi1 {α : Type u} (p pName pDob pNum t h : α) :
    (airportPhi1 p t h).BaseSupports (refinedCheckInBase p pName pDob pNum t h) .mulUnit :=
  (coarseCheckInBase_supports_airportPhi1 p t h).of_derives_le
    (coarseCheckInBase_derives_le_refinedCheckInBase p pName pDob pNum t h)

/-! ### Explicit Six-Location Union Base and Non-Vacuity -/

/-- Atomic base `B₂` for hold-baggage screening (`h ▷ s_hold`). -/
def airportBase2 {α : Type u} (h sHold : α) : BunchAtomicBase α :=
  { BunchAtomicRule.axiomRule (.leaf h) sHold }

theorem airportBase2_def {α : Type u} (h sHold : α) :
    airportBase2 h sHold = { BunchAtomicRule.axiomRule (.leaf h) sHold } := by rfl

@[simp] theorem mem_airportBase2_iff {α : Type u} (h sHold : α) (r : BunchAtomicRule α) :
    r ∈ airportBase2 h sHold ↔ r = BunchAtomicRule.axiomRule (.leaf h) sHold := by rfl

/-- Atomic base `B₃` for cabin security (`t ▷ s_cab`). -/
def airportBase3 {α : Type u} (t sCab : α) : BunchAtomicBase α :=
  { BunchAtomicRule.axiomRule (.leaf t) sCab }

theorem airportBase3_def {α : Type u} (t sCab : α) :
    airportBase3 t sCab = { BunchAtomicRule.axiomRule (.leaf t) sCab } := by rfl

@[simp] theorem mem_airportBase3_iff {α : Type u} (t sCab : α) (r : BunchAtomicRule α) :
    r ∈ airportBase3 t sCab ↔ r = BunchAtomicRule.axiomRule (.leaf t) sCab := by rfl

/-- Atomic base `B₄` for passport control (`s_cab ; p ▷ s_pass`). -/
def airportBase4 {α : Type u} (p sCab sPass : α) : BunchAtomicBase α :=
  { BunchAtomicRule.axiomRule (.add (.leaf sCab) (.leaf p)) sPass }

theorem airportBase4_def {α : Type u} (p sCab sPass : α) :
    airportBase4 p sCab sPass =
      { BunchAtomicRule.axiomRule (.add (.leaf sCab) (.leaf p)) sPass } := by rfl

@[simp] theorem mem_airportBase4_iff {α : Type u} (p sCab sPass : α) (r : BunchAtomicRule α) :
    r ∈ airportBase4 p sCab sPass ↔
      r = BunchAtomicRule.axiomRule (.add (.leaf sCab) (.leaf p)) sPass := by rfl

/-- Atomic base `B₅` for the boarding gate (`(s_pass ; p) ; t ▷ s_gate`). -/
def airportBase5 {α : Type u} (p t sPass sGate : α) : BunchAtomicBase α :=
  { BunchAtomicRule.axiomRule (.add (.add (.leaf sPass) (.leaf p)) (.leaf t)) sGate }

theorem airportBase5_def {α : Type u} (p t sPass sGate : α) :
    airportBase5 p t sPass sGate =
      { BunchAtomicRule.axiomRule (.add (.add (.leaf sPass) (.leaf p)) (.leaf t)) sGate } := by
  rfl

@[simp] theorem mem_airportBase5_iff {α : Type u} (p t sPass sGate : α)
    (r : BunchAtomicRule α) :
    r ∈ airportBase5 p t sPass sGate ↔
      r = BunchAtomicRule.axiomRule (.add (.add (.leaf sPass) (.leaf p)) (.leaf t)) sGate := by
  rfl

/-- Atomic base `B₆` for aircraft departure (`s_gate , s_hold ▷ f`). -/
def airportBase6 {α : Type u} (sGate sHold f : α) : BunchAtomicBase α :=
  { BunchAtomicRule.axiomRule (.mul (.leaf sGate) (.leaf sHold)) f }

theorem airportBase6_def {α : Type u} (sGate sHold f : α) :
    airportBase6 sGate sHold f =
      { BunchAtomicRule.axiomRule (.mul (.leaf sGate) (.leaf sHold)) f } := by rfl

@[simp] theorem mem_airportBase6_iff {α : Type u} (sGate sHold f : α) (r : BunchAtomicRule α) :
    r ∈ airportBase6 sGate sHold f ↔
      r = BunchAtomicRule.axiomRule (.mul (.leaf sGate) (.leaf sHold)) f := by rfl

/-- Explicit union base `B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆` for the six-location airport system. -/
def airportSystemUnionBase {α : Type u} (p t h sHold sCab sPass sGate f : α) :
    BunchAtomicBase α :=
  coarseCheckInBase p t h ∪ airportBase2 h sHold ∪ airportBase3 t sCab ∪
    airportBase4 p sCab sPass ∪ airportBase5 p t sPass sGate ∪ airportBase6 sGate sHold f

theorem airportSystemUnionBase_def {α : Type u} (p t h sHold sCab sPass sGate f : α) :
    airportSystemUnionBase p t h sHold sCab sPass sGate f =
      coarseCheckInBase p t h ∪ airportBase2 h sHold ∪ airportBase3 t sCab ∪
        airportBase4 p sCab sPass ∪ airportBase5 p t sPass sGate ∪
          airportBase6 sGate sHold f := by rfl

/-- Concrete six-location union base instantiated on `AirportAtom`. -/
def airportUnionBase : BunchAtomicBase AirportAtom :=
  airportSystemUnionBase .passport .ticket .baggageLabel .secHold .secCab .secPass .secGate
    .flight

theorem airportUnionBase_def :
    airportUnionBase =
      airportSystemUnionBase .passport .ticket .baggageLabel .secHold .secCab .secPass .secGate
        .flight := by rfl

/-- `airportBase2` supports `airportPsi1 h sHold` at `∅ₓ`. -/
theorem airportBase2_supports_airportPsi1 {α : Type u} (h sHold : α) :
    (airportPsi1 h sHold).BaseSupports (airportBase2 h sHold) .mulUnit := by
  rw [airportPsi1_def, BIFormula.baseSupports_wand]
  intro X hBX U hh
  rw [BIFormula.baseSupports_var] at hh
  refine BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left U).symm ?_
  rw [BIFormula.baseSupports_var]
  exact BunchBaseDerives.cut .hole U hh
    (BunchBaseDerives.initial (hBX ((mem_airportBase2_iff h sHold _).mpr rfl)))

/-- `airportBase3` supports `airportChi1 t sCab` at every resource bunch `S`. -/
theorem airportBase3_supports_airportChi1 {α : Type u} (t sCab : α) (S : Bunch α) :
    (airportChi1 t sCab).BaseSupports (airportBase3 t sCab) S := by
  rw [airportChi1_def, BIFormula.baseSupports_imp]
  intro X hBX U ht
  rw [BIFormula.baseSupports_var] at ht ⊢
  exact BunchBaseDerives.of_bunchExt (BunchExt.add_right S U)
    (BunchBaseDerives.cut .hole U ht
      (BunchBaseDerives.initial (hBX ((mem_airportBase3_iff t sCab _).mpr rfl))))

/-- `airportBase4` supports `airportChi2 p sCab sPass` at every resource bunch `S`. -/
theorem airportBase4_supports_airportChi2 {α : Type u} (p sCab sPass : α) (S : Bunch α) :
    (airportChi2 p sCab sPass).BaseSupports (airportBase4 p sCab sPass) S := by
  rw [airportChi2_def, BIFormula.baseSupports_imp]
  intro X hBX U hand
  obtain ⟨hsCab, hp⟩ := derives_of_and_var_supports hand
  rw [BIFormula.baseSupports_var]
  refine BunchBaseDerives.of_bunchExt (BunchExt.add_right S U) ?_
  have hrule : BunchBaseDerives X (.add (.leaf sCab) (.leaf p)) sPass :=
    BunchBaseDerives.initial (hBX ((mem_airportBase4_iff p sCab sPass _).mpr rfl))
  have hc₁ := BunchBaseDerives.cut (.addLeft .hole (.leaf p)) U hsCab hrule
  exact BunchBaseDerives.cont .hole U (BunchBaseDerives.cut (.addRight U .hole) U hp hc₁)

/-- `airportBase5` supports `airportChi3 p t sPass sGate` at every resource bunch `S`. -/
theorem airportBase5_supports_airportChi3 {α : Type u} (p t sPass sGate : α) (S : Bunch α) :
    (airportChi3 p t sPass sGate).BaseSupports (airportBase5 p t sPass sGate) S := by
  rw [airportChi3_def, BIFormula.baseSupports_imp]
  intro X hBX U hand
  rw [BIFormula.baseSupports_and] at hand
  rw [BIFormula.baseSupports_var]
  refine BunchBaseDerives.of_bunchExt (BunchExt.add_right S U) ?_
  refine hand X Set.Subset.rfl .hole sGate fun Y hXY V ⟨Q₁, Q₂, hV₁, hV₂, hQ₁, hQ₂⟩ ↦ ?_
  obtain ⟨hsPass, hp⟩ := derives_of_and_var_supports hQ₁
  rw [BIFormula.baseSupports_var] at hQ₂
  have hrule : BunchBaseDerives Y (.add (.add (.leaf sPass) (.leaf p)) (.leaf t)) sGate :=
    BunchBaseDerives.initial (hXY (hBX ((mem_airportBase5_iff p t sPass sGate _).mpr rfl)))
  have hc₁ := BunchBaseDerives.cut (.addLeft (.addLeft .hole (.leaf p)) (.leaf t)) V
    (BunchBaseDerives.of_bunchExt hV₁ hsPass) hrule
  have hc₂ := BunchBaseDerives.cut (.addLeft (.addRight V .hole) (.leaf t)) V
    (BunchBaseDerives.of_bunchExt hV₁ hp) hc₁
  have hc₃ := BunchBaseDerives.cont (.addLeft .hole (.leaf t)) V hc₂
  exact BunchBaseDerives.cont .hole V
    (BunchBaseDerives.cut (.addRight V .hole) V (BunchBaseDerives.of_bunchExt hV₂ hQ₂) hc₃)

/-- `airportBase6` supports `airportPhi3 sGate sHold f` at `∅ₓ`. -/
theorem airportBase6_supports_airportPhi3 {α : Type u} (sGate sHold f : α) :
    (airportPhi3 sGate sHold f).BaseSupports (airportBase6 sGate sHold f) .mulUnit := by
  rw [airportPhi3_def, BIFormula.baseSupports_wand]
  intro X hBX U hmand
  refine BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left U).symm ?_
  rw [BIFormula.baseSupports_var]
  exact derives_of_mand_var_axiom (hBX ((mem_airportBase6_iff sGate sHold f _).mpr rfl)) hmand

/-- `airportSystemUnionBase` supports all six location policies simultaneously. -/
theorem airportSystemUnionBase_supports_all {α : Type u} (p t h sHold sCab sPass sGate f : α) :
    (airportPhi1 p t h).BaseSupports
      (airportSystemUnionBase p t h sHold sCab sPass sGate f) .mulUnit ∧
    (airportPsi1 h sHold).BaseSupports
      (airportSystemUnionBase p t h sHold sCab sPass sGate f) .mulUnit ∧
    (airportPsi2 p t sCab sPass sGate).BaseSupports
      (airportSystemUnionBase p t h sHold sCab sPass sGate f) .addUnit ∧
    (airportPhi2 p t h sHold sCab sPass sGate).BaseSupports
      (airportSystemUnionBase p t h sHold sCab sPass sGate f) .mulUnit ∧
    (airportPhi3 sGate sHold f).BaseSupports
      (airportSystemUnionBase p t h sHold sCab sPass sGate f) .mulUnit := by
  let B := airportSystemUnionBase p t h sHold sCab sPass sGate f
  have hB : B = coarseCheckInBase p t h ∪ airportBase2 h sHold ∪ airportBase3 t sCab ∪
      airportBase4 p sCab sPass ∪ airportBase5 p t sPass sGate ∪ airportBase6 sGate sHold f :=
    airportSystemUnionBase_def _ _ _ _ _ _ _ _
  have hsub₁ : coarseCheckInBase p t h ⊆ B := by
    rw [hB]; intro _ hr; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr))))
  have hsub₂ : airportBase2 h sHold ⊆ B := by
    rw [hB]; intro _ hr; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr))))
  have hsub₃ : airportBase3 t sCab ⊆ B := by
    rw [hB]; intro _ hr; exact Or.inl (Or.inl (Or.inl (Or.inr hr)))
  have hsub₄ : airportBase4 p sCab sPass ⊆ B := by
    rw [hB]; intro _ hr; exact Or.inl (Or.inl (Or.inr hr))
  have hsub₅ : airportBase5 p t sPass sGate ⊆ B := by
    rw [hB]; intro _ hr; exact Or.inl (Or.inr hr)
  have hsub₆ : airportBase6 sGate sHold f ⊆ B := by rw [hB]; intro _ hr; exact Or.inr hr
  have hφ₁ := (coarseCheckInBase_supports_airportPhi1 p t h).mono_base hsub₁
  have hψ₁ := (airportBase2_supports_airportPsi1 h sHold).mono_base hsub₂
  have hφ₃ := (airportBase6_supports_airportPhi3 sGate sHold f).mono_base hsub₆
  have hψ₂_any : ∀ S : Bunch α, (airportPsi2 p t sCab sPass sGate).BaseSupports B S := by
    intro S
    have hΔ₂ : (airportDelta2 p t sCab sPass sGate).BaseSupports B S := by
      rw [airportDelta2_def, Bunch.baseSupports_add]
      refine ⟨S, S, BunchExt.refl S, BunchExt.refl S, ?_,
        (airportBase5_supports_airportChi3 p t sPass sGate S).mono_base hsub₅⟩
      rw [Bunch.baseSupports_add]
      exact ⟨S, S, BunchExt.refl S, BunchExt.refl S,
        (airportBase3_supports_airportChi1 t sCab S).mono_base hsub₃,
        (airportBase4_supports_airportChi2 p sCab sPass S).mono_base hsub₄⟩
    have hder : BIDeriv (airportDelta2 p t sCab sPass sGate)
        (airportPsi2 p t sCab sPass sGate) := by
      rw [airportDelta2_def, airportPsi2_def]
      exact BIDeriv.andR (BIDeriv.andR (.id _) (.id _)) (.id _)
    exact (Bunch.baseEntails_iff _ _).mp (BIDeriv.baseEntails hder) B S hΔ₂
  have hφ₂ : (airportPhi2 p t h sHold sCab sPass sGate).BaseSupports B .mulUnit := by
    rw [airportPhi2_def]
    refine (Bunch.baseEntails_iff _ _).mp (BIDeriv.baseEntails (BIDeriv.mandR (.id _) (.id _)))
      B .mulUnit ?_
    rw [Bunch.baseSupports_mul]
    exact ⟨.mulUnit, .mulUnit, BunchExt.of_equiv (BunchEquiv.mul_unit_left .mulUnit).symm,
      hψ₁, hψ₂_any .mulUnit⟩
  exact ⟨hφ₁, hψ₁, hψ₂_any .addUnit, hφ₂, hφ₃⟩

/-- In `airportSystemUnionBase`, supplying passport `.leaf p` derives flight `f`. -/
theorem airportSystemUnionBase_passport_derives_flight {α : Type u}
    (p t h sHold sCab sPass sGate f : α) :
    BunchBaseDerives (airportSystemUnionBase p t h sHold sCab sPass sGate f) (.leaf p) f := by
  obtain ⟨hφ₁, hψ₁, hψ₂, _, hφ₃⟩ :=
    airportSystemUnionBase_supports_all p t h sHold sCab sPass sGate f
  exact airport_passport_grants_flight hφ₁ hψ₁ hψ₂ hφ₃

/-- Non-vacuity of `airportSystemUnionBase`: no atom `q` is derivable from `.mulUnit` (`∅ₓ`). -/
theorem airportSystemUnionBase_not_derives_from_mulUnit {α : Type u}
    (p t h sHold sCab sPass sGate f q : α) :
    ¬ BunchBaseDerives (airportSystemUnionBase p t h sHold sCab sPass sGate f) .mulUnit q := by
  intro hder
  have hleaf := hasLeaf_of_derives (X := airportSystemUnionBase p t h sHold sCab sPass sGate f)
    ?_ hder
  · simp [hasLeaf] at hleaf
  · intro r hr hprem
    rw [airportSystemUnionBase_def] at hr
    simp only [Set.mem_union, mem_coarseCheckInBase_iff, mem_airportBase2_iff,
      mem_airportBase3_iff, mem_airportBase4_iff, mem_airportBase5_iff,
      mem_airportBase6_iff] at hr
    rcases hr with ((((⟨U, x, rfl⟩ | rfl) | rfl) | rfl) | rfl) | rfl
    · have hpre := hprem (U.fill (.mul (.add (.leaf p) (.leaf t)) (.leaf h)), x) (by simp)
      have heq : hasLeaf (.leaf p) = hasLeaf (.mul (.add (.leaf p) (.leaf t)) (.leaf h)) := rfl
      simpa [BunchAtomicRule.rule_ant, hasLeaf_fill_congr U heq] using hpre
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

/-- Concrete instantiation on `AirportAtom`: passport `.passport` derives `.flight`. -/
theorem airportUnionBase_passport_derives_flight :
    BunchBaseDerives airportUnionBase (.leaf .passport) .flight := by
  rw [airportUnionBase_def]
  exact airportSystemUnionBase_passport_derives_flight _ _ _ _ _ _ _ _

/-- Concrete non-vacuity on `AirportAtom`: `.flight` is not derivable from `.mulUnit`. -/
theorem airportUnionBase_not_derives_flight_from_mulUnit :
    ¬ BunchBaseDerives airportUnionBase .mulUnit .flight := by
  rw [airportUnionBase_def]
  exact airportSystemUnionBase_not_derives_from_mulUnit _ _ _ _ _ _ _ _ _

/-! ### Multi-Factor Authentication (`Bunched Money`) -/

/-- Two-of-three separated MFA policy `((p * o) ∨ (p * f) ∨ (o * f)) -* s_acc`. -/
def mfaPolicy {α : Type u} (p o f sAcc : α) : BIFormula α :=
  .wand (.or (.or (.mand (.var p) (.var o)) (.mand (.var p) (.var f)))
    (.mand (.var o) (.var f))) (.var sAcc)

theorem mfaPolicy_def {α : Type u} (p o f sAcc : α) :
    mfaPolicy p o f sAcc =
      .wand (.or (.or (.mand (.var p) (.var o)) (.mand (.var p) (.var f)))
        (.mand (.var o) (.var f))) (.var sAcc) := by rfl

/-- In any base `B` supporting `mfaPolicy` at `∅ₓ`, every separated pair of authentication factors
`p , o`, `p , f`, and `o , f` grants access `sAcc`. -/
theorem mfa_two_factors_grant_access {α : Type u} {B : BunchAtomicBase α} {p o f sAcc : α}
    (hB : (mfaPolicy p o f sAcc).BaseSupports B .mulUnit) :
    (BIFormula.var sAcc).BaseSupports B (.mul (.leaf p) (.leaf o)) ∧
    (BIFormula.var sAcc).BaseSupports B (.mul (.leaf p) (.leaf f)) ∧
    (BIFormula.var sAcc).BaseSupports B (.mul (.leaf o) (.leaf f)) := by
  rw [mfaPolicy_def, BIFormula.baseSupports_wand] at hB
  let D : BIFormula α :=
    .or (.or (.mand (.var p) (.var o)) (.mand (.var p) (.var f))) (.mand (.var o) (.var f))
  have hpair : ∀ {a b : α}, BIDeriv (.mul (.leaf (.var a)) (.leaf (.var b))) D →
      (BIFormula.var sAcc).BaseSupports B (.mul (.leaf a) (.leaf b)) := by
    intro a b hder
    have hsupp : D.BaseSupports B (.mul (.leaf a) (.leaf b)) := by
      refine (Bunch.baseEntails_iff _ _).mp (BIDeriv.baseEntails hder)
        B (.mul (.leaf a) (.leaf b)) ?_
      rw [Bunch.baseSupports_mul]
      exact ⟨.leaf a, .leaf b, BunchExt.refl _, BunchBaseDerives.taut a, BunchBaseDerives.taut b⟩
    exact BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left _)
      (hB B Set.Subset.rfl _ hsupp)
  exact ⟨hpair (BIDeriv.orR₁ _ _ (BIDeriv.orR₁ _ _ (BIDeriv.mandR (.id _) (.id _)))),
    hpair (BIDeriv.orR₁ _ _ (BIDeriv.orR₂ _ _ (BIDeriv.mandR (.id _) (.id _)))),
    hpair (BIDeriv.orR₂ _ _ (BIDeriv.mandR (.id _) (.id _)))⟩

/-- Canonical atomic base for Bunched Money MFA containing the three separated pair rules. -/
def mfaCanonicalBase {α : Type u} (p o f sAcc : α) : BunchAtomicBase α :=
  { BunchAtomicRule.axiomRule (.mul (.leaf p) (.leaf o)) sAcc,
    BunchAtomicRule.axiomRule (.mul (.leaf p) (.leaf f)) sAcc,
    BunchAtomicRule.axiomRule (.mul (.leaf o) (.leaf f)) sAcc }

theorem mfaCanonicalBase_def {α : Type u} (p o f sAcc : α) :
    mfaCanonicalBase p o f sAcc =
      { BunchAtomicRule.axiomRule (.mul (.leaf p) (.leaf o)) sAcc,
        BunchAtomicRule.axiomRule (.mul (.leaf p) (.leaf f)) sAcc,
        BunchAtomicRule.axiomRule (.mul (.leaf o) (.leaf f)) sAcc } := by rfl

@[simp] theorem mem_mfaCanonicalBase_iff {α : Type u} (p o f sAcc : α)
    (r : BunchAtomicRule α) :
    r ∈ mfaCanonicalBase p o f sAcc ↔
      r = BunchAtomicRule.axiomRule (.mul (.leaf p) (.leaf o)) sAcc ∨
      r = BunchAtomicRule.axiomRule (.mul (.leaf p) (.leaf f)) sAcc ∨
      r = BunchAtomicRule.axiomRule (.mul (.leaf o) (.leaf f)) sAcc := by
  simp [mfaCanonicalBase]

/-- `mfaCanonicalBase p o f sAcc` supports `mfaPolicy p o f sAcc` at `∅ₓ`. -/
theorem mfaCanonicalBase_supports_mfaPolicy {α : Type u} (p o f sAcc : α) :
    (mfaPolicy p o f sAcc).BaseSupports (mfaCanonicalBase p o f sAcc) .mulUnit := by
  rw [mfaPolicy_def, BIFormula.baseSupports_wand]
  intro X hBX U hor
  refine BIFormula.BaseSupports.of_equiv (BunchEquiv.mul_unit_left U).symm ?_
  rw [BIFormula.baseSupports_var]
  rw [BIFormula.baseSupports_or] at hor
  have hm₁ := hBX ((mem_mfaCanonicalBase_iff p o f sAcc _).mpr (Or.inl rfl))
  have hm₂ := hBX ((mem_mfaCanonicalBase_iff p o f sAcc _).mpr (Or.inr (Or.inl rfl)))
  have hm₃ := hBX ((mem_mfaCanonicalBase_iff p o f sAcc _).mpr (Or.inr (Or.inr rfl)))
  refine hor X Set.Subset.rfl .hole sAcc (fun Y hXY V hor₁ ↦ ?_) (fun Y hXY V hof ↦ ?_)
  · rw [BIFormula.baseSupports_or] at hor₁
    exact hor₁ Y Set.Subset.rfl .hole sAcc
      (fun Z hYZ W hpo ↦ derives_of_mand_var_axiom (hYZ (hXY hm₁)) hpo)
      (fun Z hYZ W hpf ↦ derives_of_mand_var_axiom (hYZ (hXY hm₂)) hpf)
  · exact derives_of_mand_var_axiom (hXY hm₃) hof

/-- Security separation property 1: duplicated password `p , p` does not grant access. -/
theorem mfa_duplicate_password_denied {α : Type u} {p o f sAcc : α}
    (hpo : p ≠ o) (hpf : p ≠ f) (hps : p ≠ sAcc) :
    ¬ (BIFormula.var sAcc).BaseSupports (mfaCanonicalBase p o f sAcc)
      (.mul (.leaf p) (.leaf p)) := by
  classical
  rw [BIFormula.baseSupports_var]
  intro hder
  let c : α → ℕ := fun a ↦ if a = p then 0 else 1
  have hcost := bunchCost_le_of_derives c (X := mfaCanonicalBase p o f sAcc) ?_ hder
  · simp [bunchCost, c, hps.symm] at hcost
  · intro r hr _
    rw [mem_mfaCanonicalBase_iff] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [BunchAtomicRule.axiomRule_concl, BunchAtomicRule.axiomRule_ant, bunchCost, c,
        hpo.symm, hpf.symm, hps.symm]

/-- Security separation property 2: shared non-separated factors `p ; o` do not grant access. -/
theorem mfa_shared_factors_denied {α : Type u} {p o f sAcc : α}
    (hps : p ≠ sAcc) (hos : o ≠ sAcc) (hfs : f ≠ sAcc) :
    ¬ (BIFormula.var sAcc).BaseSupports (mfaCanonicalBase p o f sAcc)
      (.add (.leaf p) (.leaf o)) := by
  classical
  rw [BIFormula.baseSupports_var]
  intro hder
  let c : α → ℕ := fun a ↦ if a = sAcc then 2 else 1
  have hcost := bunchCost_le_of_derives c (X := mfaCanonicalBase p o f sAcc) ?_ hder
  · simp [bunchCost, c, hps, hos] at hcost
  · intro r hr _
    rw [mem_mfaCanonicalBase_iff] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [BunchAtomicRule.axiomRule_concl, BunchAtomicRule.axiomRule_ant, bunchCost, c,
        hps, hos, hfs]

/-- Security separation property 3: a single authentication factor `.leaf p` does not grant
access. -/
theorem mfa_single_factor_denied {α : Type u} {p o f sAcc : α}
    (hps : p ≠ sAcc) (hos : o ≠ sAcc) (hfs : f ≠ sAcc) :
    ¬ (BIFormula.var sAcc).BaseSupports (mfaCanonicalBase p o f sAcc) (.leaf p) :=
  fun hsupp ↦ mfa_shared_factors_denied hps hos hfs
    (hsupp.of_bunchExt (BunchExt.add_left (.leaf p) (.leaf o)))

/-! ### Distributed System Compositionality and Subsystem Refinement -/

/-- Compositional distributed-system base `(⋃ i, B i) ∪ C` combining component bases with an
interface base `C`. -/
def distributedUnionBase {ι : Type v} {α : Type u}
    (B : ι → BunchAtomicBase α) (C : BunchAtomicBase α) : BunchAtomicBase α :=
  (⋃ i, B i) ∪ C

theorem distributedUnionBase_def {ι : Type v} {α : Type u}
    (B : ι → BunchAtomicBase α) (C : BunchAtomicBase α) :
    distributedUnionBase B C = (⋃ i, B i) ∪ C := by rfl

@[simp] theorem mem_distributedUnionBase_iff {ι : Type v} {α : Type u}
    (B : ι → BunchAtomicBase α) (C : BunchAtomicBase α) (r : BunchAtomicRule α) :
    r ∈ distributedUnionBase B C ↔ (∃ i, r ∈ B i) ∨ r ∈ C := by
  simp [distributedUnionBase]

/-- Every component base `B i` is contained in `distributedUnionBase B C`. -/
theorem component_subset_distributedUnionBase {ι : Type v} {α : Type u}
    (B : ι → BunchAtomicBase α) (C : BunchAtomicBase α) (i : ι) :
    B i ⊆ distributedUnionBase B C := by
  rw [distributedUnionBase_def]; exact (Set.subset_iUnion B i).trans Set.subset_union_left

/-- The interface base `C` is contained in `distributedUnionBase B C`. -/
theorem interface_subset_distributedUnionBase {ι : Type v} {α : Type u}
    (B : ι → BunchAtomicBase α) (C : BunchAtomicBase α) :
    C ⊆ distributedUnionBase B C := by
  rw [distributedUnionBase_def]; exact Set.subset_union_right

/-- General compositionality of Base-extension Semantics for distributed systems: lifting local
component support `(φ i).BaseSupports (B i) (S i)` to `D = distributedUnionBase B C` across any
bunched architecture `Γ : Bunch ι` and executing interface entailment `BaseEntailsIn C R ψ`. -/
theorem distributed_union_supports {ι : Type v} {α : Type u}
    {φ : ι → BIFormula α} {B : ι → BunchAtomicBase α} {S : ι → Bunch α}
    (C : BunchAtomicBase α) (hcomp : ∀ i, (φ i).BaseSupports (B i) (S i)) :
    (∀ i, (φ i).BaseSupports (distributedUnionBase B C) (S i)) ∧
    (∀ Γ : Bunch ι, (Γ.map φ).BaseSupports (distributedUnionBase B C) (Γ.bind S)) ∧
    (∀ (Γ : Bunch ι) (R : BunchContext α) (ψ : BIFormula α),
      (Γ.map φ).BaseEntailsIn C R ψ →
      ψ.BaseSupports (distributedUnionBase B C) (R.fill (Γ.bind S))) := by
  have hcompD : ∀ i, (φ i).BaseSupports (distributedUnionBase B C) (S i) :=
    fun i ↦ (hcomp i).mono_base (component_subset_distributedUnionBase B C i)
  have harch : ∀ Γ : Bunch ι,
      (Γ.map φ).BaseSupports (distributedUnionBase B C) (Γ.bind S) := by
    intro Γ
    induction Γ with
    | leaf i =>
      rw [Bunch.map_leaf, Bunch.bind_leaf, Bunch.baseSupports_leaf]; exact hcompD i
    | addUnit =>
      rw [Bunch.map_addUnit, Bunch.bind_addUnit, Bunch.baseSupports_addUnit]; trivial
    | mulUnit =>
      rw [Bunch.map_mulUnit, Bunch.bind_mulUnit, Bunch.baseSupports_mulUnit]
    | add Γ₁ Γ₂ ih₁ ih₂ =>
      rw [Bunch.map_add, Bunch.bind_add, Bunch.baseSupports_add]
      exact ⟨Γ₁.bind S, Γ₂.bind S, BunchExt.add_left _ _, BunchExt.add_right _ _, ih₁, ih₂⟩
    | mul Γ₁ Γ₂ ih₁ ih₂ =>
      rw [Bunch.map_mul, Bunch.bind_mul, Bunch.baseSupports_mul]
      exact ⟨Γ₁.bind S, Γ₂.bind S, BunchExt.refl _, ih₁, ih₂⟩
  refine ⟨hcompD, harch, fun Γ R ψ hent ↦ ?_⟩
  rw [Bunch.baseEntailsIn_def] at hent
  exact hent (distributedUnionBase B C) (interface_subset_distributedUnionBase B C)
    (Γ.bind S) (harch Γ)

/-- Family-wide atomic derivation lifting across component refinements `B i ⇝ B' i`. -/
theorem distributedUnionBase_derives_le {ι : Type v} {α : Type u}
    {B B' : ι → BunchAtomicBase α} (C : BunchAtomicBase α)
    (href : ∀ (i : ι) (X : BunchAtomicBase α) (P : Bunch α) (q : α),
      BunchBaseDerives (B i ∪ X) P q → BunchBaseDerives (B' i ∪ X) P q)
    (X : BunchAtomicBase α) (P : Bunch α) (q : α)
    (h : BunchBaseDerives (distributedUnionBase B C ∪ X) P q) :
    BunchBaseDerives (distributedUnionBase B' C ∪ X) P q := by
  have hsubB' : ∀ i, B' i ∪ (distributedUnionBase B' C ∪ X) ⊆
      distributedUnionBase B' C ∪ X := by
    intro i r hr
    rcases hr with hr | hr
    · exact Or.inl (component_subset_distributedUnionBase B' C i hr)
    · exact hr
  induction h with
  | taut a => exact BunchBaseDerives.taut a
  | initial hr =>
    simp only [Set.mem_union, mem_distributedUnionBase_iff] at hr
    rcases hr with (⟨i, hi⟩ | hrC) | hrX
    · exact (href i (distributedUnionBase B' C ∪ X) _ _
        (BunchBaseDerives.initial (Or.inl hi))).mono_base (hsubB' i)
    · exact BunchBaseDerives.initial (Or.inl (interface_subset_distributedUnionBase B' C hrC))
    · exact BunchBaseDerives.initial (Or.inr hrX)
  | rule hr _ ih =>
    simp only [Set.mem_union, mem_distributedUnionBase_iff] at hr
    rcases hr with (⟨i, hi⟩ | hrC) | hrX
    · have hrule_i : BunchBaseDerives (B i ∪ (distributedUnionBase B' C ∪ X)) _ _ :=
        BunchBaseDerives.rule (Or.inl hi) fun pr hpr ↦
          (ih pr hpr).mono_base Set.subset_union_right
      exact (href i (distributedUnionBase B' C ∪ X) _ _ hrule_i).mono_base (hsubB' i)
    · exact BunchBaseDerives.rule (Or.inl (interface_subset_distributedUnionBase B' C hrC)) ih
    · exact BunchBaseDerives.rule (Or.inr hrX) ih
  | weak K Q Q' _ ih => exact BunchBaseDerives.weak K Q Q' ih
  | cont K Q _ ih => exact BunchBaseDerives.cont K Q ih
  | exch K _ heq ih => exact BunchBaseDerives.exch K ih heq
  | cut K T _ _ ih₁ ih₂ => exact BunchBaseDerives.cut K T ih₁ ih₂

/-- Subsystem refinement by substitution: replacing `B i₀` inside `distributedUnionBase B C` with
a sub-architecture base `distributedUnionBase BSub CSub` whose atomic derivations extend `B i₀`
preserves both local support of `φ₀` and global support of every formula `ψ` and bunch `Γ`. -/
theorem refinement_by_extension {ι : Type v} {κ : Type w} {α : Type u} [DecidableEq ι]
    {B : ι → BunchAtomicBase α} {C : BunchAtomicBase α} (i₀ : ι)
    {BSub : κ → BunchAtomicBase α} {CSub : BunchAtomicBase α}
    {φ₀ : BIFormula α} {S₀ : Bunch α}
    (hlocal : φ₀.BaseSupports (B i₀) S₀)
    (href : ∀ (X : BunchAtomicBase α) (P : Bunch α) (q : α),
      BunchBaseDerives (B i₀ ∪ X) P q →
      BunchBaseDerives (distributedUnionBase BSub CSub ∪ X) P q) :
    φ₀.BaseSupports (distributedUnionBase BSub CSub) S₀ ∧
    (∀ (ψ : BIFormula α) (R : Bunch α),
      ψ.BaseSupports (distributedUnionBase B C) R →
      ψ.BaseSupports
        (distributedUnionBase (Function.update B i₀ (distributedUnionBase BSub CSub)) C) R) ∧
    (∀ (Γ : Bunch (BIFormula α)) (R : Bunch α),
      Γ.BaseSupports (distributedUnionBase B C) R →
      Γ.BaseSupports
        (distributedUnionBase (Function.update B i₀ (distributedUnionBase BSub CSub)) C) R) := by
  have hfam : ∀ (i : ι) (X : BunchAtomicBase α) (P : Bunch α) (q : α),
      BunchBaseDerives (B i ∪ X) P q →
      BunchBaseDerives (Function.update B i₀ (distributedUnionBase BSub CSub) i ∪ X) P q := by
    intro i X P q hder
    by_cases hi : i = i₀
    · subst hi; simpa [Function.update_self] using href X P q hder
    · simpa [Function.update_of_ne hi] using hder
  have hD := distributedUnionBase_derives_le C hfam
  exact ⟨hlocal.of_derives_le href,
    fun ψ R hψ ↦ hψ.of_derives_le hD,
    fun Γ R hΓ ↦ hΓ.of_derives_le hD⟩

/-- Refined airport security union base substituting `refinedCheckInBase` for `coarseCheckInBase`
at location `l₁`. -/
def airportRefinedSystemUnionBase {α : Type u}
    (p pName pDob pNum t h sHold sCab sPass sGate f : α) : BunchAtomicBase α :=
  refinedCheckInBase p pName pDob pNum t h ∪ airportBase2 h sHold ∪ airportBase3 t sCab ∪
    airportBase4 p sCab sPass ∪ airportBase5 p t sPass sGate ∪ airportBase6 sGate sHold f

theorem airportRefinedSystemUnionBase_def {α : Type u}
    (p pName pDob pNum t h sHold sCab sPass sGate f : α) :
    airportRefinedSystemUnionBase p pName pDob pNum t h sHold sCab sPass sGate f =
      refinedCheckInBase p pName pDob pNum t h ∪ airportBase2 h sHold ∪ airportBase3 t sCab ∪
        airportBase4 p sCab sPass ∪ airportBase5 p t sPass sGate ∪
          airportBase6 sGate sHold f := by rfl

/-- Concrete refined airport union base on `AirportAtom`. -/
def airportRefinedUnionBase : BunchAtomicBase AirportAtom :=
  airportRefinedSystemUnionBase .passport .passportName .passportDob .passportNum .ticket
    .baggageLabel .secHold .secCab .secPass .secGate .flight

theorem airportRefinedUnionBase_def :
    airportRefinedUnionBase =
      airportRefinedSystemUnionBase .passport .passportName .passportDob .passportNum .ticket
        .baggageLabel .secHold .secCab .secPass .secGate .flight := by rfl

/-- Concrete instantiation of subsystem refinement on the airport security system: substituting
`refinedCheckInBase` for `coarseCheckInBase` preserves support of every global policy formula `ψ`
supported by `airportSystemUnionBase`. -/
theorem airportSystemUnionBase_refines_to_refined {α : Type u}
    (p pName pDob pNum t h sHold sCab sPass sGate f : α)
    {ψ : BIFormula α} {R : Bunch α}
    (hψ : ψ.BaseSupports (airportSystemUnionBase p t h sHold sCab sPass sGate f) R) :
    ψ.BaseSupports
      (airportRefinedSystemUnionBase p pName pDob pNum t h sHold sCab sPass sGate f) R := by
  let rest : BunchAtomicBase α :=
    airportBase2 h sHold ∪ airportBase3 t sCab ∪ airportBase4 p sCab sPass ∪
      airportBase5 p t sPass sGate ∪ airportBase6 sGate sHold f
  have hEq₁ : airportSystemUnionBase p t h sHold sCab sPass sGate f =
      coarseCheckInBase p t h ∪ rest := by
    rw [airportSystemUnionBase_def]; simp [rest, Set.union_assoc]
  have hEq₂ : airportRefinedSystemUnionBase p pName pDob pNum t h sHold sCab sPass sGate f =
      refinedCheckInBase p pName pDob pNum t h ∪ rest := by
    rw [airportRefinedSystemUnionBase_def]; simp [rest, Set.union_assoc]
  rw [hEq₁] at hψ
  rw [hEq₂]
  refine hψ.of_derives_le fun X P q hder ↦ ?_
  have hder' : BunchBaseDerives (coarseCheckInBase p t h ∪ (rest ∪ X)) P q := by
    simpa [Set.union_assoc] using hder
  have href :=
    coarseCheckInBase_derives_le_refinedCheckInBase p pName pDob pNum t h (rest ∪ X) P q hder'
  simpa [Set.union_assoc] using href

end Papers.arxiv_2402_09217
