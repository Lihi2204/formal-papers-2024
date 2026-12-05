module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Pantelis, "RA: A machine based rational
   agent, Part 2, Preliminary test", arXiv:2405.16613, https://arxiv.org/abs/2405.16613.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Papers.arxiv_2405_16613.Defs
public import Papers.arxiv_2405_16613.Soundness

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Basic

/-!
# Appendix A2: The 28 Axioms, `Cslib.Logic.InferenceSystem` Instance, and Soundness

Formalizes the 28 axioms discovered by RA for `nat[pname mach]` in Appendix A2 of G. Pantelis,
*RA: A machine based rational agent, Part 2, Preliminary test* (`arXiv:2405.16613`), instantiates
the upstream `Cslib.Logic.InferenceSystem` typeclass, proves well-formedness and semantic
soundness for every machine `mnat ≥ 1`, and provides instantiation rules for the 79 theorem
derivations in Appendix A2.

## Main definitions

- `ax1`–`ax99`, `natAxiomsList`, `natAxioms`: the 28 axioms of Appendix A2.
- `PecrNatSystem`, `instInferenceSystemPecrNat`: `Cslib.Logic.InferenceSystem` instance for
  PECR derivations over `natAxioms`.
- `cutRel`, `cutOut`, `useThmRel`, `useThmOut`, `useThmFalsum`, `useAx1`–`useAx99`: derivation
  combinators for Appendix A2 proofs.

## Main results

- `natAxiomsList_length`: `natAxiomsList.length = 28`.
- `natAxioms_wellFormed`, `natAxioms_valid`: well-formedness and semantic validity of all 28
  axioms on every machine `mnat ≥ 1`.
- `pecrNat_sound`, `pecrNat_derivableIn_sound`: every IEP derivable in `PecrNatSystem` is
  semantically valid for all `mnat ≥ 1`.
-/

public section

namespace Papers.arxiv_2405_16613

/-! ### The 28 Axioms of Appendix A2 -/

/-- Appendix A2 Axiom 1 (`paper.md:582`): `typen [a] [], typen [b] [] ⊢ trich [a b] []`. -/
@[expose] def ax1 : IEP ℕ :=
  ⟨[.typen (.var 1), .typen (.var 2)], .atom (.trich (.var 1) (.var 2))⟩

/-- Appendix A2 Axiom 7 (`paper.md:618`): `typen [a] [] ⊢ mult [1 a] [c]`. -/
@[expose] def ax7 : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.mult (.cst .one) (.var 1) 2)⟩

/-- Appendix A2 Axiom 9 (`paper.md:624`): `lt [a a] [] ⊢ false`. -/
@[expose] def ax9 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 1)], .falsum⟩

/-- Appendix A2 Axiom 12 (`paper.md:649`): `add [a b] [c] ⊢ add [b a] [d]`. -/
@[expose] def ax12 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3], .atom (.add (.var 2) (.var 1) 4)⟩

/-- Appendix A2 Axiom 13 (`paper.md:652`): `mult [a b] [c] ⊢ mult [b a] [d]`. -/
@[expose] def ax13 : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3], .atom (.mult (.var 2) (.var 1) 4)⟩

/-- Appendix A2 Axiom 15 (`paper.md:663`): `lt [a b] [] ⊢ le [a b] []`. -/
@[expose] def ax15 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2)], .atom (.le (.var 1) (.var 2))⟩

/-- Appendix A2 Axiom 16 (`paper.md:666`): `add [a b] [c] ⊢ le [a c] []`. -/
@[expose] def ax16 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3], .atom (.le (.var 1) (.var 3))⟩

/-- Appendix A2 Axiom 17 (`paper.md:669`): `add [0 a] [b] ⊢ eqn [b a] []`. -/
@[expose] def ax17 : IEP ℕ :=
  ⟨[.add (.cst .zero) (.var 1) 2], .atom (.eqn (.var 2) (.var 1))⟩

/-- Appendix A2 Axiom 24 (`paper.md:736`): `mult [0 a] [b] ⊢ eqn [b 0] []`. -/
@[expose] def ax24 : IEP ℕ :=
  ⟨[.mult (.cst .zero) (.var 1) 2], .atom (.eqn (.var 2) (.cst .zero))⟩

/-- Appendix A2 Axiom 28 (`paper.md:765`): `mult [1 a] [b] ⊢ eqn [b a] []`. -/
@[expose] def ax28 : IEP ℕ :=
  ⟨[.mult (.cst .one) (.var 1) 2], .atom (.eqn (.var 2) (.var 1))⟩

/-- Appendix A2 Axiom 30 (`paper.md:779`): `⊢ lt [0 1] []`. -/
@[expose] def ax30 : IEP ℕ :=
  ⟨[], .atom (.lt (.cst .zero) (.cst .one))⟩

/-- Appendix A2 Axiom 44 (`paper.md:897`): `lt [a b] [], mult [b c] [d] ⊢ add [a c] [f]`. -/
@[expose] def ax44 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .mult (.var 2) (.var 3) 4], .atom (.add (.var 1) (.var 3) 5)⟩

/-- Appendix A2 Axiom 48 (`paper.md:940`, conclusion pinned by Theorem 41/49):
`le [a b] [], lt [b c] [] ⊢ lt [a c] []`. -/
@[expose] def ax48 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .lt (.var 2) (.var 3)], .atom (.lt (.var 1) (.var 3))⟩

/-- Appendix A2 Axiom 50 (`paper.md:960`, conclusion pinned by Theorem 43/60):
`le [a b] [], add [b c] [d] ⊢ add [a c] [e]`. -/
@[expose] def ax50 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .add (.var 2) (.var 3) 4], .atom (.add (.var 1) (.var 3) 5)⟩

/-- Appendix A2 Axiom 51 (`paper.md:965`, conclusion pinned by Theorem 45/61):
`le [a b] [], mult [b c] [d] ⊢ mult [a c] [e]`. -/
@[expose] def ax51 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .mult (.var 2) (.var 3) 4], .atom (.mult (.var 1) (.var 3) 5)⟩

/-- Appendix A2 Axiom 55 (`paper.md:1004`):
`add [a b] [c], add [b a] [d] ⊢ eqn [d c] []`. -/
@[expose] def ax55 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 2) (.var 1) 4], .atom (.eqn (.var 4) (.var 3))⟩

/-- Appendix A2 Axiom 57 (`paper.md:1018`):
`mult [a b] [c], mult [b a] [d] ⊢ eqn [d c] []`. -/
@[expose] def ax57 : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3, .mult (.var 2) (.var 1) 4], .atom (.eqn (.var 4) (.var 3))⟩

/-- Appendix A2 Axiom 66 (`paper.md:1132`):
`add [a b] [c], add [c d] [e], add [b d] [f] ⊢ add [a f] [m]`. -/
@[expose] def ax66 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 3) (.var 4) 5, .add (.var 2) (.var 4) 6],
    .atom (.add (.var 1) (.var 6) 7)⟩

/-- Appendix A2 Axiom 67 (`paper.md:1141`):
`add [a b] [c], mult [c d] [e], mult [b d] [f] ⊢ add [a f] [m]`. -/
@[expose] def ax67 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .mult (.var 3) (.var 4) 5, .mult (.var 2) (.var 4) 6],
    .atom (.add (.var 1) (.var 6) 7)⟩

/-- Appendix A2 Axiom 69 (`paper.md:1169`):
`mult [a b] [c], mult [c d] [e], mult [b d] [f] ⊢ mult [a f] [m]`. -/
@[expose] def ax69 : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3, .mult (.var 3) (.var 4) 5, .mult (.var 2) (.var 4) 6],
    .atom (.mult (.var 1) (.var 6) 7)⟩

/-- Appendix A2 Axiom 72 (`paper.md:1215`, conclusion pinned by Theorem 62/105):
`le [a b] [], lt [c d] [], mult [b d] [e] ⊢ le [a e] []`. -/
@[expose] def ax72 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .lt (.var 3) (.var 4), .mult (.var 2) (.var 4) 5],
    .atom (.le (.var 1) (.var 5))⟩

/-- Appendix A2 Axiom 79 (`paper.md:1349`):
`add [a b] [c], add [c d] [e], add [b d] [f], add [a f] [g] ⊢ eqn [g e] []`. -/
@[expose] def ax79 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 3) (.var 4) 5, .add (.var 2) (.var 4) 6,
    .add (.var 1) (.var 6) 7], .atom (.eqn (.var 7) (.var 5))⟩

/-- Appendix A2 Axiom 81 (`paper.md:1358`):
`mult [a b] [c], mult [c d] [e], mult [b d] [f], mult [a f] [g] ⊢ eqn [g e] []`. -/
@[expose] def ax81 : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3, .mult (.var 3) (.var 4) 5, .mult (.var 2) (.var 4) 6,
    .mult (.var 1) (.var 6) 7], .atom (.eqn (.var 7) (.var 5))⟩

/-- Appendix A2 Axiom 84 (`paper.md:1382`, conclusion pinned by Theorem 70/85/91):
`lt [a b] [], add [a c] [d], add [b c] [e] ⊢ lt [d e] []`. -/
@[expose] def ax84 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .add (.var 1) (.var 3) 4, .add (.var 2) (.var 3) 5],
    .atom (.lt (.var 4) (.var 5))⟩

/-- Appendix A2 Axiom 88 (`paper.md:1411`):
`le [a b] [], mult [a c] [d], mult [b c] [e] ⊢ le [d e] []`. -/
@[expose] def ax88 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .mult (.var 1) (.var 3) 4, .mult (.var 2) (.var 3) 5],
    .atom (.le (.var 4) (.var 5))⟩

/-- Appendix A2 Axiom 90 (`paper.md:1420`, conclusion pinned by Theorem 102):
`lt [a b] [], lt [0 c] [], mult [a c] [d], mult [b c] [e] ⊢ lt [d e] []`. -/
@[expose] def ax90 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .lt (.cst .zero) (.var 3), .mult (.var 1) (.var 3) 4,
    .mult (.var 2) (.var 3) 5], .atom (.lt (.var 4) (.var 5))⟩

/-- Appendix A2 Axiom 94 (`paper.md:1432`):
`add [a b] [c], add [d b] [e], lt [e c] [] ⊢ lt [d a] []`. -/
@[expose] def ax94 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 4) (.var 2) 5, .lt (.var 5) (.var 3)],
    .atom (.lt (.var 4) (.var 1))⟩

/-- Appendix A2 Axiom 99 (`paper.md:1499`):
`mult [a b] [c], mult [d b] [e], lt [e c] [] ⊢ lt [d a] []`. -/
@[expose] def ax99 : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3, .mult (.var 4) (.var 2) 5, .lt (.var 5) (.var 3)],
    .atom (.lt (.var 4) (.var 1))⟩

/-- Ordered list of all 28 axioms identified by RA in Appendix A2 (`paper.md:1774`). -/
@[expose] def natAxiomsList : List (IEP ℕ) :=
  [ax1, ax7, ax9, ax12, ax13, ax15, ax16, ax17, ax24, ax28, ax30, ax44, ax48, ax50,
   ax51, ax55, ax57, ax66, ax67, ax69, ax72, ax79, ax81, ax84, ax88, ax90, ax94, ax99]

/-- Exact count of axioms reported in Section 8 and Appendix A2 (`paper.md:455, 1774`). -/
theorem natAxiomsList_length : natAxiomsList.length = 28 := rfl

/-- The axiom set of RA's `nat[pname mach]` sub-application in Appendix A2. -/
def natAxioms : Set (IEP ℕ) := {e | e ∈ natAxiomsList}

/-- Membership characterization for `natAxioms`. -/
theorem mem_natAxioms_iff (e : IEP ℕ) : e ∈ natAxioms ↔ e ∈ natAxiomsList := Iff.rfl

/-- System tag for the `Cslib.Logic.InferenceSystem` instance of PECR on `natAxioms`. -/
inductive PecrNatSystem : Type
  /-- Canonical tag constructor. -/
  | mk
  deriving DecidableEq, Repr

/-- `Cslib.Logic.InferenceSystem` instance associating each IEP `e` with PECR derivations
`Derives natAxioms e.premise e.conclusion`. -/
instance instInferenceSystemPecrNat : Cslib.Logic.InferenceSystem PecrNatSystem (IEP ℕ) where
  derivation e := Derives natAxioms e.premise e.conclusion

/-- Characterization of `Cslib.Logic.InferenceSystem.DerivableIn PecrNatSystem`. -/
theorem derivableIn_pecrNat_iff (e : IEP ℕ) :
    Cslib.Logic.InferenceSystem.DerivableIn PecrNatSystem e ↔
      Derives natAxioms e.premise e.conclusion :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-! ### Well-Formedness and Semantic Soundness of All 28 Axioms -/

private lemma p0 {mnat : ℕ} {ρ : ℕ → ℕ} {a : Atom ℕ} {r : List (Atom ℕ)}
    (hp : Program.Holds mnat ρ (a :: r)) : a.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp a List.mem_cons_self

private lemma p1 {mnat : ℕ} {ρ : ℕ → ℕ} {a b : Atom ℕ} {r : List (Atom ℕ)}
    (hp : Program.Holds mnat ρ (a :: b :: r)) : b.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp b (List.mem_cons_of_mem _ List.mem_cons_self)

private lemma p2 {mnat : ℕ} {ρ : ℕ → ℕ} {a b c : Atom ℕ} {r : List (Atom ℕ)}
    (hp : Program.Holds mnat ρ (a :: b :: c :: r)) : c.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp c
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private lemma p3 {mnat : ℕ} {ρ : ℕ → ℕ} {a b c d : Atom ℕ} {r : List (Atom ℕ)}
    (hp : Program.Holds mnat ρ (a :: b :: c :: d :: r)) : d.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp d
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

private lemma wf_rel {p : List (Atom ℕ)} {a : Atom ℕ} (hout : a.outVar? = none)
    (hin : ∀ v ∈ a.inVars, v ∈ Program.vars p) : (IEP.mk p (.atom a)).WellFormed := by
  rw [IEP.wellFormed_iff, Conclusion.inVarsIn_iff, Conclusion.freshFor_iff]
  exact ⟨hin, fun _ hz ↦ by rw [Conclusion.outVar?_atom, hout] at hz; cases hz⟩

private lemma wf_out {p : List (Atom ℕ)} {a : Atom ℕ} {z : ℕ} (hout : a.outVar? = some z)
    (hz : z ∉ Program.vars p) (hin : ∀ v ∈ a.inVars, v ∈ Program.vars p) :
    (IEP.mk p (.atom a)).WellFormed := by
  rw [IEP.wellFormed_iff, Conclusion.inVarsIn_iff, Conclusion.freshFor_iff]
  exact ⟨hin, fun w hw ↦ by rw [Conclusion.outVar?_atom, hout] at hw; cases hw; exact hz⟩

private lemma wf_falsum {p : List (Atom ℕ)} : (IEP.mk p .falsum).WellFormed := by
  rw [IEP.wellFormed_iff, Conclusion.inVarsIn_iff, Conclusion.freshFor_iff]
  exact ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩

/-- Every axiom in `natAxioms` is well-formed (premise-closed inputs, fresh conclusion output). -/
theorem natAxioms_wellFormed {e : IEP ℕ} (he : e ∈ natAxioms) : e.WellFormed := by
  rw [mem_natAxioms_iff] at he
  simp only [natAxiomsList, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wf_rel rfl (by decide)
  · exact wf_out rfl (by decide) (by decide)
  · exact wf_falsum
  · exact wf_out rfl (by decide) (by decide)
  · exact wf_out rfl (by decide) (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_out rfl (by decide) (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_out rfl (by decide) (by decide)
  · exact wf_out rfl (by decide) (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_out rfl (by decide) (by decide)
  · exact wf_out rfl (by decide) (by decide)
  · exact wf_out rfl (by decide) (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)
  · exact wf_rel rfl (by decide)

/-- Semantic validity of all 28 Appendix A2 axioms on every machine `mnat ≥ 1`. -/
theorem natAxioms_valid {mnat : ℕ} (hm : 1 ≤ mnat) {e : IEP ℕ} (he : e ∈ natAxioms) :
    e.Valid mnat := by
  rw [mem_natAxioms_iff] at he
  simp only [natAxiomsList, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact IEP.valid_of_holds (fun ρ hp ↦ (Atom.holds_trich_iff mnat ρ _ _).mpr
      ⟨(Atom.holds_typen_iff mnat ρ _).mp (p0 hp), (Atom.holds_typen_iff mnat ρ _).mp (p1 hp)⟩)
  · exact IEP.valid_mult_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
      have h1 := (Atom.holds_typen_iff mnat ρ _).mp (p0 hp)
      simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_one, Nat.one_mul] at h1 ⊢
      exact ⟨hm, h1, h1⟩)
  · rw [ax9, IEP.valid_falsum_iff]
    intro ρ hp
    exact Nat.lt_irrefl _ ((Atom.holds_lt_iff mnat ρ _ _).mp (p0 hp)).2.2
  · exact IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
      have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p0 hp)
      simp only [Term.eval_var] at h1 ⊢
      exact ⟨h1.2.1, h1.1, by omega⟩)
  · exact IEP.valid_mult_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
      have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p0 hp)
      simp only [Term.eval_var] at h1 ⊢
      exact ⟨h1.2.1, h1.1, by rw [Nat.mul_comm, h1.2.2.2]; exact h1.2.2.1⟩)
  · exact IEP.valid_of_holds (fun ρ hp ↦ le_intro_lt (p0 hp))
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p0 hp)
      rw [Atom.holds_le_iff]; simp only [Term.eval_var] at h1 ⊢
      exact ⟨h1.1, h1.2.2.1, by omega⟩)
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p0 hp)
      rw [Atom.holds_eqn_iff]
      simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero] at h1 ⊢
      exact ⟨h1.2.2.1, h1.2.1, by omega⟩)
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p0 hp)
      rw [Atom.holds_eqn_iff]
      simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero, Nat.zero_mul] at h1 ⊢
      exact ⟨h1.2.2.1, Nat.zero_le mnat, h1.2.2.2.symm⟩)
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p0 hp)
      rw [Atom.holds_eqn_iff]
      simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_one, Nat.one_mul] at h1 ⊢
      exact ⟨h1.2.2.1, h1.2.1, h1.2.2.2.symm⟩)
  · exact IEP.valid_of_holds (fun ρ _ ↦ by rw [Atom.holds_lt_iff]; simp [hm])
  · exact IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
      have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (p0 hp)
      have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p1 hp)
      simp only [Term.eval_var] at h1 h2 ⊢
      refine ⟨h1.1, h2.2.1, ?_⟩
      cases hc : ρ 3 with
      | zero => omega
      | succ k =>
          have hstep : ρ 1 + (k + 1) ≤ (ρ 1 + 1) * (k + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
            exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)) _
          have hstep2 : (ρ 1 + 1) * (k + 1) ≤ ρ 2 * (k + 1) :=
            Nat.mul_le_mul_right _ h1.2.2
          rw [hc] at h2
          omega)
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_le_iff mnat ρ _ _).mp (p0 hp)
      have h2 := (Atom.holds_lt_iff mnat ρ _ _).mp (p1 hp)
      rw [Atom.holds_lt_iff]
      exact ⟨h1.1, h2.2.1, Nat.lt_of_le_of_lt h1.2.2 h2.2.2⟩)
  · exact IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
      have h1 := (Atom.holds_le_iff mnat ρ _ _).mp (p0 hp)
      have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p1 hp)
      simp only [Term.eval_var] at h1 h2 ⊢
      exact ⟨h1.1, h2.2.1, by omega⟩)
  · exact IEP.valid_mult_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
      have h1 := (Atom.holds_le_iff mnat ρ _ _).mp (p0 hp)
      have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p1 hp)
      simp only [Term.eval_var] at h1 h2 ⊢
      refine ⟨h1.1, h2.2.1, ?_⟩
      exact le_trans (Nat.mul_le_mul_right _ h1.2.2) (h2.2.2.2.symm ▸ h2.2.2.1))
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p0 hp)
      have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p1 hp)
      rw [Atom.holds_eqn_iff]; simp only [Term.eval_var] at h1 h2 ⊢
      exact ⟨h2.2.2.1, h1.2.2.1, by omega⟩)
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p0 hp)
      have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p1 hp)
      rw [Atom.holds_eqn_iff]; simp only [Term.eval_var] at h1 h2 ⊢
      exact ⟨h2.2.2.1, h1.2.2.1, by rw [← h2.2.2.2, ← h1.2.2.2, Nat.mul_comm]⟩)
  · exact IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
      have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p0 hp)
      have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p1 hp)
      have h3 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p2 hp)
      simp only [Term.eval_var] at h1 h2 h3 ⊢
      exact ⟨h1.1, h3.2.2.1, by omega⟩)
  · exact IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
      have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p0 hp)
      have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p1 hp)
      have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p2 hp)
      simp only [Term.eval_var] at h1 h2 h3 ⊢
      refine ⟨h1.1, h3.2.2.1, ?_⟩
      cases hd : ρ 4 with
      | zero => rw [hd, Nat.mul_zero] at h3; omega
      | succ k =>
          rw [hd] at h2 h3
          have hmul : ρ 1 * (k + 1) + ρ 2 * (k + 1) = ρ 5 := by
            rw [← Nat.add_mul, h1.2.2.2, h2.2.2.2]
          have h1le : ρ 1 ≤ ρ 1 * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
          omega)
  · exact IEP.valid_mult_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
      have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p0 hp)
      have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p1 hp)
      have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p2 hp)
      simp only [Term.eval_var] at h1 h2 h3 ⊢
      refine ⟨h1.1, h3.2.2.1, ?_⟩
      rw [← h3.2.2.2, ← Nat.mul_assoc, h1.2.2.2, h2.2.2.2]
      exact h2.2.2.1)
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_le_iff mnat ρ _ _).mp (p0 hp)
      have h2 := (Atom.holds_lt_iff mnat ρ _ _).mp (p1 hp)
      have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p2 hp)
      rw [Atom.holds_le_iff]; simp only [Term.eval_var] at h1 h2 h3 ⊢
      refine ⟨h1.1, h3.2.2.1, ?_⟩
      have hdpos : 0 < ρ 4 := by omega
      exact le_trans h1.2.2 (h3.2.2.2 ▸ Nat.le_mul_of_pos_right _ hdpos))
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p0 hp)
      have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p1 hp)
      have h3 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p2 hp)
      have h4 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p3 hp)
      rw [Atom.holds_eqn_iff]; simp only [Term.eval_var] at h1 h2 h3 h4 ⊢
      exact ⟨h4.2.2.1, h2.2.2.1, by omega⟩)
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p0 hp)
      have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p1 hp)
      have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p2 hp)
      have h4 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p3 hp)
      rw [Atom.holds_eqn_iff]; simp only [Term.eval_var] at h1 h2 h3 h4 ⊢
      refine ⟨h4.2.2.1, h2.2.2.1, ?_⟩
      rw [← h4.2.2.2, ← h3.2.2.2, ← Nat.mul_assoc, h1.2.2.2, h2.2.2.2])
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (p0 hp)
      have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p1 hp)
      have h3 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p2 hp)
      rw [Atom.holds_lt_iff]; simp only [Term.eval_var] at h1 h2 h3 ⊢
      exact ⟨h2.2.2.1, h3.2.2.1, by omega⟩)
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_le_iff mnat ρ _ _).mp (p0 hp)
      have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p1 hp)
      have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p2 hp)
      rw [Atom.holds_le_iff]; simp only [Term.eval_var] at h1 h2 h3 ⊢
      refine ⟨h2.2.2.1, h3.2.2.1, ?_⟩
      rw [← h2.2.2.2, ← h3.2.2.2]
      exact Nat.mul_le_mul_right _ h1.2.2)
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (p0 hp)
      have h2 := (Atom.holds_lt_iff mnat ρ _ _).mp (p1 hp)
      have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p2 hp)
      have h4 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p3 hp)
      rw [Atom.holds_lt_iff]
      simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero] at h1 h2 h3 h4 ⊢
      refine ⟨h3.2.2.1, h4.2.2.1, ?_⟩
      rw [← h3.2.2.2, ← h4.2.2.2]
      exact Nat.mul_lt_mul_of_pos_right h1.2.2 h2.2.2)
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p0 hp)
      have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (p1 hp)
      have h3 := (Atom.holds_lt_iff mnat ρ _ _).mp (p2 hp)
      rw [Atom.holds_lt_iff]; simp only [Term.eval_var] at h1 h2 h3 ⊢
      exact ⟨h2.1, h1.1, by omega⟩)
  · exact IEP.valid_of_holds (fun ρ hp ↦ by
      have h1 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p0 hp)
      have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (p1 hp)
      have h3 := (Atom.holds_lt_iff mnat ρ _ _).mp (p2 hp)
      rw [Atom.holds_lt_iff]; simp only [Term.eval_var] at h1 h2 h3 ⊢
      refine ⟨h2.1, h1.1, ?_⟩
      by_contra hnot
      have hle : ρ 1 ≤ ρ 4 := Nat.le_of_not_lt hnot
      have hmul : ρ 1 * ρ 2 ≤ ρ 4 * ρ 2 := Nat.mul_le_mul_right _ hle
      rw [h1.2.2.2, h2.2.2.2] at hmul
      omega)

/-- **Master Soundness Theorem for `PecrNatSystem`**: Every IEP derivable from the 28 Appendix A2
axioms is semantically valid on every machine `mnat ≥ 1`. -/
theorem pecrNat_sound {e : IEP ℕ} (h : Derives natAxioms e.premise e.conclusion) :
    e.ValidForAllMachines := by
  rw [IEP.validForAllMachines_iff]
  intro mnat hm
  exact derives_sound (fun _ ha ↦ natAxioms_valid hm ha) h

/-- Soundness stated directly via `Cslib.Logic.InferenceSystem.DerivableIn`. -/
theorem pecrNat_derivableIn_sound {e : IEP ℕ}
    (h : Cslib.Logic.InferenceSystem.DerivableIn PecrNatSystem e) :
    e.ValidForAllMachines :=
  pecrNat_sound ((derivableIn_pecrNat_iff e).mp h)

/-! ### Ergonomic Proof Combinators and Axiom Instantiation Helpers -/

/-- Append a derived relation atom (`outVar? = none`) to the context. -/
theorem cutRel {Γ : List (Atom ℕ)} {a : Atom ℕ} {C : Conclusion ℕ}
    (ha : Derives natAxioms Γ (.atom a)) (hout : a.outVar? = none)
    (hclosed : ∀ v ∈ C.inVars, v ∈ Program.vars Γ)
    (hnext : Derives natAxioms (Γ ++ [a]) C) :
    Derives natAxioms Γ C :=
  .cut ha ((Conclusion.freshFor_iff _ _).mpr (fun _ hz ↦ by
    rw [Conclusion.outVar?_atom, hout] at hz; cases hz))
    ((Conclusion.inVarsIn_iff _ _).mpr hclosed) hnext

/-- Append a derived computation atom (`add`/`mult` with fresh output `z`) to the context. -/
theorem cutOut {Γ : List (Atom ℕ)} {a : Atom ℕ} {z : ℕ} {C : Conclusion ℕ}
    (ha : Derives natAxioms Γ (.atom a)) (hout : a.outVar? = some z)
    (hz : z ∉ Program.vars Γ) (hclosed : ∀ v ∈ C.inVars, v ∈ Program.vars Γ)
    (hnext : Derives natAxioms (Γ ++ [a]) C) :
    Derives natAxioms Γ C :=
  .cut ha ((Conclusion.freshFor_iff _ _).mpr (fun _ hw ↦ by
    rw [Conclusion.outVar?_atom, hout] at hw; cases hw; exact hz))
    ((Conclusion.inVarsIn_iff _ _).mpr hclosed) hnext

private lemma useAxRel {Γ : List (Atom ℕ)} {e : IEP ℕ} {σ : ℕ → Term ℕ}
    {p' : List (Atom ℕ)} {c' : Atom ℕ}
    (he : e ∈ natAxiomsList) (hp : List.Forall₂ (Atom.SubstApplies σ) e.premise p')
    (hsub : ∀ a ∈ p', a ∈ Γ) (hc : Conclusion.SubstApplies σ e.conclusion (.atom c'))
    (hout : c'.outVar? = none) :
    Derives natAxioms Γ (.atom c') :=
  .applyIEP he (natAxioms_wellFormed he) hp hsub hc
    ((Conclusion.freshFor_iff _ _).mpr (fun _ hz ↦ by
      rw [Conclusion.outVar?_atom, hout] at hz; cases hz))

private lemma useAxOut {Γ : List (Atom ℕ)} {e : IEP ℕ} {σ : ℕ → Term ℕ}
    {p' : List (Atom ℕ)} {c' : Atom ℕ} {z : ℕ}
    (he : e ∈ natAxiomsList) (hp : List.Forall₂ (Atom.SubstApplies σ) e.premise p')
    (hsub : ∀ a ∈ p', a ∈ Γ) (hc : Conclusion.SubstApplies σ e.conclusion (.atom c'))
    (hout : c'.outVar? = some z) (hz : z ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom c') :=
  .applyIEP he (natAxioms_wellFormed he) hp hsub hc
    ((Conclusion.freshFor_iff _ _).mpr (fun _ hw ↦ by
      rw [Conclusion.outVar?_atom, hout] at hw; cases hw; exact hz))

private lemma useAxFalsum {Γ : List (Atom ℕ)} {e : IEP ℕ} {σ : ℕ → Term ℕ}
    {p' : List (Atom ℕ)} (he : e ∈ natAxiomsList)
    (hp : List.Forall₂ (Atom.SubstApplies σ) e.premise p')
    (hsub : ∀ a ∈ p', a ∈ Γ) (hc : Conclusion.SubstApplies σ e.conclusion .falsum) :
    Derives natAxioms Γ .falsum :=
  .applyIEP he (natAxioms_wellFormed he) hp hsub hc
    ((Conclusion.freshFor_iff _ _).mpr (fun _ h ↦ nomatch h))

/-- Helper to instantiate a previously derived relation theorem. -/
theorem useThmRel {Γ : List (Atom ℕ)} {e : IEP ℕ} {σ : ℕ → Term ℕ}
    {p' : List (Atom ℕ)} {c' : Atom ℕ}
    (hder : Derives natAxioms e.premise e.conclusion)
    (hp : List.Forall₂ (Atom.SubstApplies σ) e.premise p')
    (hsub : ∀ a ∈ p', a ∈ Γ) (hc : Conclusion.SubstApplies σ e.conclusion (.atom c'))
    (hout : c'.outVar? = none) :
    Derives natAxioms Γ (.atom c') :=
  Derives.applyDerived hder hp hsub hc
    ((Conclusion.freshFor_iff _ _).mpr (fun _ hz ↦ by
      rw [Conclusion.outVar?_atom, hout] at hz; cases hz))

/-- Helper to instantiate a previously derived computation theorem with fresh output `z`. -/
theorem useThmOut {Γ : List (Atom ℕ)} {e : IEP ℕ} {σ : ℕ → Term ℕ}
    {p' : List (Atom ℕ)} {c' : Atom ℕ} {z : ℕ}
    (hder : Derives natAxioms e.premise e.conclusion)
    (hp : List.Forall₂ (Atom.SubstApplies σ) e.premise p')
    (hsub : ∀ a ∈ p', a ∈ Γ) (hc : Conclusion.SubstApplies σ e.conclusion (.atom c'))
    (hout : c'.outVar? = some z) (hz : z ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom c') :=
  Derives.applyDerived hder hp hsub hc
    ((Conclusion.freshFor_iff _ _).mpr (fun _ hw ↦ by
      rw [Conclusion.outVar?_atom, hout] at hw; cases hw; exact hz))

/-- Helper to instantiate a previously derived falsity theorem. -/
theorem useThmFalsum {Γ : List (Atom ℕ)} {e : IEP ℕ} {σ : ℕ → Term ℕ}
    {p' : List (Atom ℕ)} (hder : Derives natAxioms e.premise e.conclusion)
    (hp : List.Forall₂ (Atom.SubstApplies σ) e.premise p')
    (hsub : ∀ a ∈ p', a ∈ Γ) (hc : Conclusion.SubstApplies σ e.conclusion .falsum) :
    Derives natAxioms Γ .falsum :=
  Derives.applyDerived hder hp hsub hc
    ((Conclusion.freshFor_iff _ _).mpr (fun _ h ↦ nomatch h))

/-- Construct a substitution mapping variable codes `1..k` to a list of terms. -/
@[expose] def mkSubst (ts : List (Term ℕ)) (v : ℕ) : Term ℕ :=
  match v with
  | 0 => .var 0
  | n + 1 => ts.getD n (.var (n + 1))

/-- Apply Axiom 1 (`typen a, typen b ⊢ trich a b`). -/
theorem useAx1 {Γ : List (Atom ℕ)} {a b : Term ℕ}
    (h1 : .typen a ∈ Γ) (h2 : .typen b ∈ Γ) : Derives natAxioms Γ (.atom (.trich a b)) :=
  useAxRel (e := ax1) (σ := mkSubst [a, b]) (by simp [natAxiomsList])
    (.cons (.typen _) (.cons (.typen _) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.trich _ _)) rfl

/-- Apply Axiom 7 (`typen a ⊢ mult 1 a c`). -/
theorem useAx7 {Γ : List (Atom ℕ)} {a : Term ℕ} {c : ℕ}
    (h1 : .typen a ∈ Γ) (hc : c ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.mult (.cst .one) a c)) :=
  useAxOut (e := ax7) (σ := mkSubst [a, .var c]) (by simp [natAxiomsList])
    (.cons (.typen _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.mult _ _ _ _ rfl)) rfl hc

/-- Apply Axiom 9 (`lt a a ⊢ false`). -/
theorem useAx9 {Γ : List (Atom ℕ)} {a : Term ℕ} (h1 : .lt a a ∈ Γ) :
    Derives natAxioms Γ .falsum :=
  useAxFalsum (e := ax9) (σ := mkSubst [a]) (by simp [natAxiomsList])
    (.cons (.lt _ _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    .falsum

/-- Apply Axiom 12 (`add a b c ⊢ add b a d`). -/
theorem useAx12 {Γ : List (Atom ℕ)} {a b : Term ℕ} {c d : ℕ}
    (h1 : .add a b c ∈ Γ) (hd : d ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.add b a d)) :=
  useAxOut (e := ax12) (σ := mkSubst [a, b, .var c, .var d]) (by simp [natAxiomsList])
    (.cons (.add _ _ _ _ rfl) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.add _ _ _ _ rfl)) rfl hd

/-- Apply Axiom 13 (`mult a b c ⊢ mult b a d`). -/
theorem useAx13 {Γ : List (Atom ℕ)} {a b : Term ℕ} {c d : ℕ}
    (h1 : .mult a b c ∈ Γ) (hd : d ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.mult b a d)) :=
  useAxOut (e := ax13) (σ := mkSubst [a, b, .var c, .var d]) (by simp [natAxiomsList])
    (.cons (.mult _ _ _ _ rfl) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.mult _ _ _ _ rfl)) rfl hd

/-- Apply Axiom 15 (`lt a b ⊢ le a b`). -/
theorem useAx15 {Γ : List (Atom ℕ)} {a b : Term ℕ} (h1 : .lt a b ∈ Γ) :
    Derives natAxioms Γ (.atom (.le a b)) :=
  useAxRel (e := ax15) (σ := mkSubst [a, b]) (by simp [natAxiomsList])
    (.cons (.lt _ _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.le _ _)) rfl

/-- Apply Axiom 16 (`add a b c ⊢ le a c`). -/
theorem useAx16 {Γ : List (Atom ℕ)} {a b : Term ℕ} {c : ℕ} (h1 : .add a b c ∈ Γ) :
    Derives natAxioms Γ (.atom (.le a (.var c))) :=
  useAxRel (e := ax16) (σ := mkSubst [a, b, .var c]) (by simp [natAxiomsList])
    (.cons (.add _ _ _ _ rfl) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.le _ _)) rfl

/-- Apply Axiom 17 (`add 0 a b ⊢ eqn b a`). -/
theorem useAx17 {Γ : List (Atom ℕ)} {a : Term ℕ} {b : ℕ} (h1 : .add (.cst .zero) a b ∈ Γ) :
    Derives natAxioms Γ (.atom (.eqn (.var b) a)) :=
  useAxRel (e := ax17) (σ := mkSubst [a, .var b]) (by simp [natAxiomsList])
    (.cons (.add _ _ _ _ rfl) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.eqn _ _)) rfl

/-- Apply Axiom 24 (`mult 0 a b ⊢ eqn b 0`). -/
theorem useAx24 {Γ : List (Atom ℕ)} {a : Term ℕ} {b : ℕ} (h1 : .mult (.cst .zero) a b ∈ Γ) :
    Derives natAxioms Γ (.atom (.eqn (.var b) (.cst .zero))) :=
  useAxRel (e := ax24) (σ := mkSubst [a, .var b]) (by simp [natAxiomsList])
    (.cons (.mult _ _ _ _ rfl) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.eqn _ _)) rfl

/-- Apply Axiom 28 (`mult 1 a b ⊢ eqn b a`). -/
theorem useAx28 {Γ : List (Atom ℕ)} {a : Term ℕ} {b : ℕ} (h1 : .mult (.cst .one) a b ∈ Γ) :
    Derives natAxioms Γ (.atom (.eqn (.var b) a)) :=
  useAxRel (e := ax28) (σ := mkSubst [a, .var b]) (by simp [natAxiomsList])
    (.cons (.mult _ _ _ _ rfl) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.eqn _ _)) rfl

/-- Apply Axiom 30 (`⊢ lt 0 1`). -/
theorem useAx30 {Γ : List (Atom ℕ)} : Derives natAxioms Γ (.atom (.lt (.cst .zero) (.cst .one))) :=
  useAxRel (e := ax30) (σ := mkSubst []) (by simp [natAxiomsList])
    .nil (fun _ h ↦ nomatch h) (.atom (.lt _ _)) rfl

/-- Apply Axiom 44 (`lt a b, mult b c d ⊢ add a c f`). -/
theorem useAx44 {Γ : List (Atom ℕ)} {a b c : Term ℕ} {d f : ℕ}
    (h1 : .lt a b ∈ Γ) (h2 : .mult b c d ∈ Γ) (hf : f ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.add a c f)) :=
  useAxOut (e := ax44) (σ := mkSubst [a, b, c, .var d, .var f]) (by simp [natAxiomsList])
    (.cons (.lt _ _) (.cons (.mult _ _ _ _ rfl) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.add _ _ _ _ rfl)) rfl hf

/-- Apply Axiom 48 (`le a b, lt b c ⊢ lt a c`). -/
theorem useAx48 {Γ : List (Atom ℕ)} {a b c : Term ℕ}
    (h1 : .le a b ∈ Γ) (h2 : .lt b c ∈ Γ) : Derives natAxioms Γ (.atom (.lt a c)) :=
  useAxRel (e := ax48) (σ := mkSubst [a, b, c]) (by simp [natAxiomsList])
    (.cons (.le _ _) (.cons (.lt _ _) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.lt _ _)) rfl

/-- Apply Axiom 50 (`le a b, add b c d ⊢ add a c e`). -/
theorem useAx50 {Γ : List (Atom ℕ)} {a b c : Term ℕ} {d e : ℕ}
    (h1 : .le a b ∈ Γ) (h2 : .add b c d ∈ Γ) (he : e ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.add a c e)) :=
  useAxOut (e := ax50) (σ := mkSubst [a, b, c, .var d, .var e]) (by simp [natAxiomsList])
    (.cons (.le _ _) (.cons (.add _ _ _ _ rfl) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.add _ _ _ _ rfl)) rfl he

/-- Apply Axiom 51 (`le a b, mult b c d ⊢ mult a c e`). -/
theorem useAx51 {Γ : List (Atom ℕ)} {a b c : Term ℕ} {d e : ℕ}
    (h1 : .le a b ∈ Γ) (h2 : .mult b c d ∈ Γ) (he : e ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.mult a c e)) :=
  useAxOut (e := ax51) (σ := mkSubst [a, b, c, .var d, .var e]) (by simp [natAxiomsList])
    (.cons (.le _ _) (.cons (.mult _ _ _ _ rfl) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.mult _ _ _ _ rfl)) rfl he

/-- Apply Axiom 55 (`add a b c, add b a d ⊢ eqn d c`). -/
theorem useAx55 {Γ : List (Atom ℕ)} {a b : Term ℕ} {c d : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .add b a d ∈ Γ) :
    Derives natAxioms Γ (.atom (.eqn (.var d) (.var c))) :=
  useAxRel (e := ax55) (σ := mkSubst [a, b, .var c, .var d]) (by simp [natAxiomsList])
    (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.eqn _ _)) rfl

/-- Apply Axiom 57 (`mult a b c, mult b a d ⊢ eqn d c`). -/
theorem useAx57 {Γ : List (Atom ℕ)} {a b : Term ℕ} {c d : ℕ}
    (h1 : .mult a b c ∈ Γ) (h2 : .mult b a d ∈ Γ) :
    Derives natAxioms Γ (.atom (.eqn (.var d) (.var c))) :=
  useAxRel (e := ax57) (σ := mkSubst [a, b, .var c, .var d]) (by simp [natAxiomsList])
    (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.eqn _ _)) rfl

/-- Apply Axiom 66 (`add a b c, add c d e, add b d f ⊢ add a f m`). -/
theorem useAx66 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e f m : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .add (.var c) d e ∈ Γ) (h3 : .add b d f ∈ Γ)
    (hm : m ∉ Program.vars Γ) : Derives natAxioms Γ (.atom (.add a (.var f) m)) :=
  useAxOut (e := ax66) (σ := mkSubst [a, b, .var c, d, .var e, .var f, .var m])
    (by simp [natAxiomsList])
    (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.add _ _ _ _ rfl)) rfl hm

/-- Apply Axiom 67 (`add a b c, mult c d e, mult b d f ⊢ add a f m`). -/
theorem useAx67 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e f m : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .mult (.var c) d e ∈ Γ) (h3 : .mult b d f ∈ Γ)
    (hm : m ∉ Program.vars Γ) : Derives natAxioms Γ (.atom (.add a (.var f) m)) :=
  useAxOut (e := ax67) (σ := mkSubst [a, b, .var c, d, .var e, .var f, .var m])
    (by simp [natAxiomsList])
    (.cons (.add _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.add _ _ _ _ rfl)) rfl hm

/-- Apply Axiom 69 (`mult a b c, mult c d e, mult b d f ⊢ mult a f m`). -/
theorem useAx69 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e f m : ℕ}
    (h1 : .mult a b c ∈ Γ) (h2 : .mult (.var c) d e ∈ Γ) (h3 : .mult b d f ∈ Γ)
    (hm : m ∉ Program.vars Γ) : Derives natAxioms Γ (.atom (.mult a (.var f) m)) :=
  useAxOut (e := ax69) (σ := mkSubst [a, b, .var c, d, .var e, .var f, .var m])
    (by simp [natAxiomsList])
    (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.mult _ _ _ _ rfl)) rfl hm

/-- Apply Axiom 72 (`le a b, lt c d, mult b d e ⊢ le a e`). -/
theorem useAx72 {Γ : List (Atom ℕ)} {a b c d : Term ℕ} {e : ℕ}
    (h1 : .le a b ∈ Γ) (h2 : .lt c d ∈ Γ) (h3 : .mult b d e ∈ Γ) :
    Derives natAxioms Γ (.atom (.le a (.var e))) :=
  useAxRel (e := ax72) (σ := mkSubst [a, b, c, d, .var e]) (by simp [natAxiomsList])
    (.cons (.le _ _) (.cons (.lt _ _) (.cons (.mult _ _ _ _ rfl) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.le _ _)) rfl

/-- Apply Axiom 79 (`add a b c, add c d e, add b d f, add a f g ⊢ eqn g e`). -/
theorem useAx79 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e f g : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .add (.var c) d e ∈ Γ) (h3 : .add b d f ∈ Γ)
    (h4 : .add a (.var f) g ∈ Γ) : Derives natAxioms Γ (.atom (.eqn (.var g) (.var e))) :=
  useAxRel (e := ax79) (σ := mkSubst [a, b, .var c, d, .var e, .var f, .var g])
    (by simp [natAxiomsList])
    (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl)
      (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) .nil))))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (.atom (.eqn _ _)) rfl

/-- Apply Axiom 81 (`mult a b c, mult c d e, mult b d f, mult a f g ⊢ eqn g e`). -/
theorem useAx81 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e f g : ℕ}
    (h1 : .mult a b c ∈ Γ) (h2 : .mult (.var c) d e ∈ Γ) (h3 : .mult b d f ∈ Γ)
    (h4 : .mult a (.var f) g ∈ Γ) : Derives natAxioms Γ (.atom (.eqn (.var g) (.var e))) :=
  useAxRel (e := ax81) (σ := mkSubst [a, b, .var c, d, .var e, .var f, .var g])
    (by simp [natAxiomsList])
    (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl)
      (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) .nil))))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (.atom (.eqn _ _)) rfl

/-- Apply Axiom 84 (`lt a b, add a c d, add b c e ⊢ lt d e`). -/
theorem useAx84 {Γ : List (Atom ℕ)} {a b c : Term ℕ} {d e : ℕ}
    (h1 : .lt a b ∈ Γ) (h2 : .add a c d ∈ Γ) (h3 : .add b c e ∈ Γ) :
    Derives natAxioms Γ (.atom (.lt (.var d) (.var e))) :=
  useAxRel (e := ax84) (σ := mkSubst [a, b, c, .var d, .var e]) (by simp [natAxiomsList])
    (.cons (.lt _ _) (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.lt _ _)) rfl

/-- Apply Axiom 88 (`le a b, mult a c d, mult b c e ⊢ le d e`). -/
theorem useAx88 {Γ : List (Atom ℕ)} {a b c : Term ℕ} {d e : ℕ}
    (h1 : .le a b ∈ Γ) (h2 : .mult a c d ∈ Γ) (h3 : .mult b c e ∈ Γ) :
    Derives natAxioms Γ (.atom (.le (.var d) (.var e))) :=
  useAxRel (e := ax88) (σ := mkSubst [a, b, c, .var d, .var e]) (by simp [natAxiomsList])
    (.cons (.le _ _) (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.le _ _)) rfl

/-- Apply Axiom 90 (`lt a b, lt 0 c, mult a c d, mult b c e ⊢ lt d e`). -/
theorem useAx90 {Γ : List (Atom ℕ)} {a b c : Term ℕ} {d e : ℕ}
    (h1 : .lt a b ∈ Γ) (h2 : .lt (.cst .zero) c ∈ Γ)
    (h3 : .mult a c d ∈ Γ) (h4 : .mult b c e ∈ Γ) :
    Derives natAxioms Γ (.atom (.lt (.var d) (.var e))) :=
  useAxRel (e := ax90) (σ := mkSubst [a, b, c, .var d, .var e]) (by simp [natAxiomsList])
    (.cons (.lt _ _) (.cons (.lt _ _) (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) .nil))))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (.atom (.lt _ _)) rfl

/-- Apply Axiom 94 (`add a b c, add d b e, lt e c ⊢ lt d a`). -/
theorem useAx94 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .add d b e ∈ Γ) (h3 : .lt (.var e) (.var c) ∈ Γ) :
    Derives natAxioms Γ (.atom (.lt d a)) :=
  useAxRel (e := ax94) (σ := mkSubst [a, b, .var c, d, .var e]) (by simp [natAxiomsList])
    (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) (.cons (.lt _ _) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.lt _ _)) rfl

/-- Apply Axiom 99 (`mult a b c, mult d b e, lt e c ⊢ lt d a`). -/
theorem useAx99 {Γ : List (Atom ℕ)} {a b d : Term ℕ} {c e : ℕ}
    (h1 : .mult a b c ∈ Γ) (h2 : .mult d b e ∈ Γ) (h3 : .lt (.var e) (.var c) ∈ Γ) :
    Derives natAxioms Γ (.atom (.lt d a)) :=
  useAxRel (e := ax99) (σ := mkSubst [a, b, .var c, d, .var e]) (by simp [natAxiomsList])
    (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) (.cons (.lt _ _) .nil)))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (.atom (.lt _ _)) rfl

end Papers.arxiv_2405_16613
