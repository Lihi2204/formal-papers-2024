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

public import Papers.arxiv_2405_16613.Axioms
public import Papers.arxiv_2405_16613.Defs
public import Papers.arxiv_2405_16613.Soundness

/-!
# Appendix A2 Core Theorems (Theorems 2–59)

Formalizes all 40 PECR theorems numbered `2` through `59` from Appendix A2 of G. Pantelis,
*RA: A machine based rational agent, Part 2, Preliminary test* (`arXiv:2405.16613`), faithfully
reproducing RA's formal derivations inside `Derives natAxioms` (equality reflexivity/symmetry,
order reflexivity/transitivity/antisymmetry, `0`/`1` identities, empty-premise existence
Theorems 31–33, and monotonicity existence rules), plus Section 9's observation that transitivity
of equality (`Nat 1c`) follows directly from substitution rule `sr1`.

## Main definitions

- `thm2`–`thm59`, `coreTheoremsList`: the 40 theorems in Appendix A2 numbered `2` through `59`.

## Main results

- `thm2_derives`–`thm59_derives`: formal PECR proofs in `Derives natAxioms` following Appendix A2.
- `coreTheorems_derives`, `coreTheorems_valid`: batch derivability and semantic validity across
  all machines `mnat ≥ 1`.
- `nat1c_derives`: Section 9 remark (`paper.md:478`) deriving `Nat 1c` via `sr1`.
-/

public section

namespace Papers.arxiv_2405_16613

/-! ### Helpers for `iot` and `sr1` Steps -/

private lemma cutIot {Γ : List (Atom ℕ)} {C : Conclusion ℕ} (a : Atom ℕ) (t : Term ℕ)
    (ha : a ∈ Γ) (ht : t ∈ a.allTerms) (hclosed : ∀ v ∈ C.inVars, v ∈ Program.vars Γ)
    (hnext : Derives natAxioms (Γ ++ [.typen t]) C) : Derives natAxioms Γ C :=
  cutRel (.iot ha ht) rfl hclosed hnext

/-- Derive a relation atom via PECR substitution rule `sr1`. -/
theorem sr1Rel {Γ : List (Atom ℕ)} {s t : Term ℕ} {a a' : Atom ℕ}
    (heq : .eqn s t ∈ Γ) (ha : a ∈ Γ) (hstep : Atom.Sr1Step s t a a')
    (hout : a'.outVar? = none) : Derives natAxioms Γ (.atom a') :=
  .sr1 heq ha hstep ((Conclusion.freshFor_iff _ _).mpr (fun _ hz ↦ by
    rw [Conclusion.outVar?_atom, hout] at hz; cases hz))

/-- Derive a computation atom (`add`/`mult`) with fresh output via `sr1`. -/
theorem sr1Out {Γ : List (Atom ℕ)} {s t : Term ℕ} {a a' : Atom ℕ} {z : ℕ}
    (heq : .eqn s t ∈ Γ) (ha : a ∈ Γ) (hstep : Atom.Sr1Step s t a a')
    (hout : a'.outVar? = some z) (hz : z ∉ Program.vars Γ) : Derives natAxioms Γ (.atom a') :=
  .sr1 heq ha hstep ((Conclusion.freshFor_iff _ _).mpr (fun _ hw ↦ by
    rw [Conclusion.outVar?_atom, hout] at hw; cases hw; exact hz))

/-- Unchanged term witness for `Term.Sr1Equiv`. -/
theorem sr1Refl {s t' : Term ℕ} (t : Term ℕ) : Term.Sr1Equiv s t' t t :=
  (Term.sr1Equiv_iff _ _ _ _).mpr (Or.inl rfl)

/-- Replaced term witness (`s ↦ t`) for `Term.Sr1Equiv`. -/
theorem sr1Rep {s t : Term ℕ} : Term.Sr1Equiv s t s t :=
  (Term.sr1Equiv_iff _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)

/-! ### Theorems 3, 2, 4, 45, 5, 6 -/

/-- Appendix A2 Theorem 3 (`paper.md:599`, deps `[1 9]`): `typen [a] [] ⊢ le [a a] []`. -/
@[expose] def thm3 : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.le (.var 1) (.var 1))⟩

/-- Derivation of Theorem 3 (`[1 9]`). -/
theorem thm3_derives : Derives natAxioms thm3.premise thm3.conclusion := by
  dsimp only [thm3]
  refine cutRel (useAx1 (a := .var 1) (b := .var 1) (by simp) (by simp)) rfl (by decide) ?_
  exact .dcr2_trich (by simp) (useAx9 (a := .var 1) (by simp))

/-- Instantiate Theorem 3 (`typen a ⊢ le a a`). -/
theorem useThm3 {Γ : List (Atom ℕ)} {a : Term ℕ} (h1 : .typen a ∈ Γ) :
    Derives natAxioms Γ (.atom (.le a a)) :=
  useThmRel thm3_derives (σ := mkSubst [a])
    (.cons (.typen _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.le _ _)) rfl

/-- Appendix A2 Theorem 2 (`paper.md:588`, deps `[3 9]`): `typen [a] [] ⊢ eqn [a a] []`.
Corresponds to Section 5 `Nat 1a` (reflexivity of equality, Section 9 `paper.md:478`). -/
@[expose] def thm2 : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.eqn (.var 1) (.var 1))⟩

/-- Derivation of Theorem 2 (`[3 9]`). -/
theorem thm2_derives : Derives natAxioms thm2.premise thm2.conclusion := by
  dsimp only [thm2]
  refine cutRel (useThm3 (a := .var 1) (by simp)) rfl (by decide) ?_
  exact .dcr2_le (by simp) (useAx9 (a := .var 1) (by simp))

/-- Instantiate Theorem 2 (`typen a ⊢ eqn a a`). -/
theorem useThm2 {Γ : List (Atom ℕ)} {a : Term ℕ} (h1 : .typen a ∈ Γ) :
    Derives natAxioms Γ (.atom (.eqn a a)) :=
  useThmRel thm2_derives (σ := mkSubst [a])
    (.cons (.typen _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.eqn _ _)) rfl

/-- Appendix A2 Theorem 4 (`paper.md:609`, deps `[7 30 44]`):
`typen [a] [] ⊢ add [0 a] [c]`. -/
@[expose] def thm4 : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.add (.cst .zero) (.var 1) 2)⟩

/-- Derivation of Theorem 4 (`[7 30 44]`). -/
theorem thm4_derives : Derives natAxioms thm4.premise thm4.conclusion := by
  dsimp only [thm4]
  refine cutOut (useAx7 (a := .var 1) (c := 3) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutRel useAx30 rfl (by decide) ?_
  exact useAx44 (a := .cst .zero) (b := .cst .one) (c := .var 1) (d := 3) (f := 2)
    (by simp) (by simp) (by decide)

/-- Instantiate Theorem 4 (`typen a ⊢ add 0 a c`). -/
theorem useThm4 {Γ : List (Atom ℕ)} {a : Term ℕ} {c : ℕ}
    (h1 : .typen a ∈ Γ) (hc : c ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.add (.cst .zero) a c)) :=
  useThmOut thm4_derives (σ := mkSubst [a, .var c])
    (.cons (.typen _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.add _ _ _ _ rfl)) rfl hc

/-- Appendix A2 Theorem 45 (`paper.md:901`, deps `[15 51]`):
`lt [a b] [], mult [b c] [d] ⊢ mult [a c] [e]`. -/
@[expose] def thm45 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .mult (.var 2) (.var 3) 4], .atom (.mult (.var 1) (.var 3) 5)⟩

/-- Derivation of Theorem 45 (`[15 51]`). -/
theorem thm45_derives : Derives natAxioms thm45.premise thm45.conclusion := by
  dsimp only [thm45]
  refine cutRel (useAx15 (a := .var 1) (b := .var 2) (by simp)) rfl (by decide) ?_
  exact useAx51 (a := .var 1) (b := .var 2) (c := .var 3) (d := 4) (e := 5)
    (by simp) (by simp) (by decide)

/-- Instantiate Theorem 45 (`lt a b, mult b c d ⊢ mult a c e`). -/
theorem useThm45 {Γ : List (Atom ℕ)} {a b c : Term ℕ} {d e : ℕ}
    (h1 : .lt a b ∈ Γ) (h2 : .mult b c d ∈ Γ) (he : e ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.mult a c e)) :=
  useThmOut thm45_derives (σ := mkSubst [a, b, c, .var d, .var e])
    (.cons (.lt _ _) (.cons (.mult _ _ _ _ rfl) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.mult _ _ _ _ rfl)) rfl he

/-- Appendix A2 Theorem 5 (`paper.md:612`, deps `[7 30 45]`):
`typen [a] [] ⊢ mult [0 a] [c]`. -/
@[expose] def thm5 : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.mult (.cst .zero) (.var 1) 2)⟩

/-- Derivation of Theorem 5 (`[7 30 45]`). -/
theorem thm5_derives : Derives natAxioms thm5.premise thm5.conclusion := by
  dsimp only [thm5]
  refine cutOut (useAx7 (a := .var 1) (c := 3) (by simp) (by decide)) rfl (by decide) (by decide) ?_
  refine cutRel useAx30 rfl (by decide) ?_
  exact useThm45 (a := .cst .zero) (b := .cst .one) (c := .var 1) (d := 3) (e := 2)
    (by simp) (by simp) (by decide)

/-- Instantiate Theorem 5 (`typen a ⊢ mult 0 a c`). -/
theorem useThm5 {Γ : List (Atom ℕ)} {a : Term ℕ} {c : ℕ}
    (h1 : .typen a ∈ Γ) (hc : c ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.mult (.cst .zero) a c)) :=
  useThmOut thm5_derives (σ := mkSubst [a, .var c])
    (.cons (.typen _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.mult _ _ _ _ rfl)) rfl hc

/-- Appendix A2 Theorem 6 (`paper.md:615`, deps `[4 16 17]`):
`typen [a] [] ⊢ le [0 a] []`. -/
@[expose] def thm6 : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.le (.cst .zero) (.var 1))⟩

/-- Derivation of Theorem 6 (`[4 16 17]`). -/
theorem thm6_derives : Derives natAxioms thm6.premise thm6.conclusion := by
  dsimp only [thm6]
  refine cutOut (useThm4 (a := .var 1) (c := 2) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx16 (a := .cst .zero) (b := .var 1) (c := 2) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx17 (a := .var 1) (b := 2) (by simp)) rfl (by decide) ?_
  exact sr1Rel (s := .var 2) (t := .var 1) (a := .le (.cst .zero) (.var 2))
    (by simp) (by simp) (.le (sr1Refl (.cst .zero)) sr1Rep) rfl

/-- Instantiate Theorem 6 (`typen a ⊢ le 0 a`). -/
theorem useThm6 {Γ : List (Atom ℕ)} {a : Term ℕ} (h1 : .typen a ∈ Γ) :
    Derives natAxioms Γ (.atom (.le (.cst .zero) a)) :=
  useThmRel thm6_derives (σ := mkSubst [a])
    (.cons (.typen _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.le _ _)) rfl

/-! ### Theorems 10, 11, 14, 18–29 (Equality, Order, and Zero/One Identities) -/

/-- Appendix A2 Theorem 10 (`paper.md:627`, deps `[2]`): `eqn [a b] [] ⊢ eqn [b a] []`.
Corresponds to Section 5 `Nat 1b` (symmetry of equality, Section 9 `paper.md:478`). -/
@[expose] def thm10 : IEP ℕ :=
  ⟨[.eqn (.var 1) (.var 2)], .atom (.eqn (.var 2) (.var 1))⟩

/-- Derivation of Theorem 10 (`[2]`). -/
theorem thm10_derives : Derives natAxioms thm10.premise thm10.conclusion := by
  dsimp only [thm10]
  refine cutIot (.eqn (.var 1) (.var 2)) (.var 1) (by simp) (by simp) (by decide) ?_
  refine cutRel (useThm2 (a := .var 1) (by simp)) rfl (by decide) ?_
  exact sr1Rel (s := .var 1) (t := .var 2) (a := .eqn (.var 1) (.var 1))
    (by simp) (by simp) (.eqn sr1Rep (sr1Refl (.var 1))) rfl

/-- Instantiate Theorem 10 (`eqn a b ⊢ eqn b a`). -/
theorem useThm10 {Γ : List (Atom ℕ)} {a b : Term ℕ} (h1 : .eqn a b ∈ Γ) :
    Derives natAxioms Γ (.atom (.eqn b a)) :=
  useThmRel thm10_derives (σ := mkSubst [a, b])
    (.cons (.eqn _ _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.eqn _ _)) rfl

/-- Section 9 remark (`paper.md:478`): Transitivity of equality (`Nat 1c`:
`eqn [a b] [], eqn [b c] [] ⊢ eqn [a c] []`) follows directly from PECR substitution rule `sr1`. -/
theorem nat1c_derives :
    Derives natAxioms [.eqn (.var 1) (.var 2), .eqn (.var 2) (.var 3)]
      (.atom (.eqn (.var 1) (.var 3))) :=
  sr1Rel (s := .var 2) (t := .var 3) (a := .eqn (.var 1) (.var 2))
    (by simp) (by simp) (.eqn (sr1Refl (.var 1)) sr1Rep) rfl

/-- Appendix A2 Theorem 11 (`paper.md:640`, deps `[1 9]`): `eqn [a b] [] ⊢ le [b a] []`. -/
@[expose] def thm11 : IEP ℕ :=
  ⟨[.eqn (.var 1) (.var 2)], .atom (.le (.var 2) (.var 1))⟩

/-- Derivation of Theorem 11 (`[1 9]`). -/
theorem thm11_derives : Derives natAxioms thm11.premise thm11.conclusion := by
  dsimp only [thm11]
  refine cutIot (.eqn (.var 1) (.var 2)) (.var 1) (by simp) (by simp) (by decide) ?_
  refine cutRel (useAx1 (a := .var 1) (b := .var 1) (by simp) (by simp)) rfl (by decide) ?_
  refine .elim_trich (a := .var 1) (b := .var 1) (by simp) ?_ ?_
  · exact .exfalso (useAx9 (a := .var 1) (by simp)) ((Conclusion.inVarsIn_iff _ _).mpr (by decide))
  · exact sr1Rel (s := .var 1) (t := .var 2) (a := .le (.var 1) (.var 1))
      (by simp) (by simp) (.le sr1Rep (sr1Refl (.var 1))) rfl

/-- Instantiate Theorem 11 (`eqn a b ⊢ le b a`). -/
theorem useThm11 {Γ : List (Atom ℕ)} {a b : Term ℕ} (h1 : .eqn a b ∈ Γ) :
    Derives natAxioms Γ (.atom (.le b a)) :=
  useThmRel thm11_derives (σ := mkSubst [a, b])
    (.cons (.eqn _ _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.le _ _)) rfl

/-- Appendix A2 Theorem 14 (`paper.md:655`, deps `[10 11]`): `eqn [a b] [] ⊢ le [a b] []`. -/
@[expose] def thm14 : IEP ℕ :=
  ⟨[.eqn (.var 1) (.var 2)], .atom (.le (.var 1) (.var 2))⟩

/-- Derivation of Theorem 14 (`[10 11]`). -/
theorem thm14_derives : Derives natAxioms thm14.premise thm14.conclusion := by
  dsimp only [thm14]
  refine cutRel (useThm10 (a := .var 1) (b := .var 2) (by simp)) rfl (by decide) ?_
  exact useThm11 (a := .var 2) (b := .var 1) (by simp)

/-- Instantiate Theorem 14 (`eqn a b ⊢ le a b`). -/
theorem useThm14 {Γ : List (Atom ℕ)} {a b : Term ℕ} (h1 : .eqn a b ∈ Γ) :
    Derives natAxioms Γ (.atom (.le a b)) :=
  useThmRel thm14_derives (σ := mkSubst [a, b])
    (.cons (.eqn _ _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.le _ _)) rfl

/-- Appendix A2 Theorem 18 (`paper.md:672`, deps `[17 14]`): `add [0 a] [b] ⊢ le [b a] []`. -/
@[expose] def thm18 : IEP ℕ :=
  ⟨[.add (.cst .zero) (.var 1) 2], .atom (.le (.var 2) (.var 1))⟩

/-- Derivation of Theorem 18 (`[17 14]`). -/
theorem thm18_derives : Derives natAxioms thm18.premise thm18.conclusion := by
  dsimp only [thm18]
  refine cutRel (useAx17 (a := .var 1) (b := 2) (by simp)) rfl (by decide) ?_
  exact useThm14 (a := .var 2) (b := .var 1) (by simp)

/-- Appendix A2 Theorem 19 (`paper.md:684`, deps `[4 24 10]`):
`mult [0 a] [b] ⊢ add [b a] [d]`. -/
@[expose] def thm19 : IEP ℕ :=
  ⟨[.mult (.cst .zero) (.var 1) 2], .atom (.add (.var 2) (.var 1) 3)⟩

/-- Derivation of Theorem 19 (`[4 24 10]`). -/
theorem thm19_derives : Derives natAxioms thm19.premise thm19.conclusion := by
  dsimp only [thm19]
  refine cutIot (.mult (.cst .zero) (.var 1) 2) (.var 1) (by simp) (by simp) (by decide) ?_
  refine cutOut (useThm4 (a := .var 1) (c := 4) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutRel (useAx24 (a := .var 1) (b := 2) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm10 (a := .var 2) (b := .cst .zero) (by simp)) rfl (by decide) ?_
  exact sr1Out (s := .cst .zero) (t := .var 2) (a := .add (.cst .zero) (.var 1) 4)
    (by simp) (by simp) (.add (c' := 3) sr1Rep (sr1Refl (.var 1))) rfl (by decide)

/-- Appendix A2 Theorem 20 (`paper.md:695`, deps `[24 10]`):
`mult [0 a] [b] ⊢ mult [b a] [c]`. -/
@[expose] def thm20 : IEP ℕ :=
  ⟨[.mult (.cst .zero) (.var 1) 2], .atom (.mult (.var 2) (.var 1) 3)⟩

/-- Derivation of Theorem 20 (`[24 10]`). -/
theorem thm20_derives : Derives natAxioms thm20.premise thm20.conclusion := by
  dsimp only [thm20]
  refine cutRel (useAx24 (a := .var 1) (b := 2) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm10 (a := .var 2) (b := .cst .zero) (by simp)) rfl (by decide) ?_
  exact sr1Out (s := .cst .zero) (t := .var 2) (a := .mult (.cst .zero) (.var 1) 2)
    (by simp) (by simp) (.mult (c' := 3) sr1Rep (sr1Refl (.var 1))) rfl (by decide)

/-- Appendix A2 Theorem 21 (`paper.md:704`, deps `[6 24 10]`):
`mult [0 a] [b] ⊢ le [b a] []`. -/
@[expose] def thm21 : IEP ℕ :=
  ⟨[.mult (.cst .zero) (.var 1) 2], .atom (.le (.var 2) (.var 1))⟩

/-- Derivation of Theorem 21 (`[6 24 10]`). -/
theorem thm21_derives : Derives natAxioms thm21.premise thm21.conclusion := by
  dsimp only [thm21]
  refine cutIot (.mult (.cst .zero) (.var 1) 2) (.var 1) (by simp) (by simp) (by decide) ?_
  refine cutRel (useThm6 (a := .var 1) (by simp)) rfl (by decide) ?_
  refine cutRel (useAx24 (a := .var 1) (b := 2) (by simp)) rfl (by decide) ?_
  refine cutRel (useThm10 (a := .var 2) (b := .cst .zero) (by simp)) rfl (by decide) ?_
  exact sr1Rel (s := .cst .zero) (t := .var 2) (a := .le (.cst .zero) (.var 1))
    (by simp) (by simp) (.le sr1Rep (sr1Refl (.var 1))) rfl

/-- Appendix A2 Theorem 22 (`paper.md:715`, deps `[4 12]`):
`add [0 a] [b] ⊢ add [b 0] [d]`. -/
@[expose] def thm22 : IEP ℕ :=
  ⟨[.add (.cst .zero) (.var 1) 2], .atom (.add (.var 2) (.cst .zero) 3)⟩

/-- Derivation of Theorem 22 (`[4 12]`). -/
theorem thm22_derives : Derives natAxioms thm22.premise thm22.conclusion := by
  dsimp only [thm22]
  refine cutIot (.add (.cst .zero) (.var 1) 2) (.var 2) (by simp) (by simp) (by decide) ?_
  refine cutOut (useThm4 (a := .var 2) (c := 4) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx12 (a := .cst .zero) (b := .var 2) (c := 4) (d := 3) (by simp) (by decide)

/-- Appendix A2 Theorem 23 (`paper.md:724`, deps `[5 13]`):
`add [0 a] [b] ⊢ mult [b 0] [d]`. -/
@[expose] def thm23 : IEP ℕ :=
  ⟨[.add (.cst .zero) (.var 1) 2], .atom (.mult (.var 2) (.cst .zero) 3)⟩

/-- Derivation of Theorem 23 (`[5 13]`). -/
theorem thm23_derives : Derives natAxioms thm23.premise thm23.conclusion := by
  dsimp only [thm23]
  refine cutIot (.add (.cst .zero) (.var 1) 2) (.var 2) (by simp) (by simp) (by decide) ?_
  refine cutOut (useThm5 (a := .var 2) (c := 4) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx13 (a := .cst .zero) (b := .var 2) (c := 4) (d := 3) (by simp) (by decide)

/-- Instantiate Theorem 23 (`add 0 a b ⊢ mult b 0 d`). -/
theorem useThm23 {Γ : List (Atom ℕ)} {a : Term ℕ} {b d : ℕ}
    (h1 : .add (.cst .zero) a b ∈ Γ) (hd : d ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.mult (.var b) (.cst .zero) d)) :=
  useThmOut thm23_derives (σ := mkSubst [a, .var b, .var d])
    (.cons (.add _ _ _ _ rfl) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.mult _ _ _ _ rfl)) rfl hd

/-- Appendix A2 Theorem 25 (`paper.md:739`, deps `[4 12]`):
`mult [0 a] [b] ⊢ add [b 0] [d]`. -/
@[expose] def thm25 : IEP ℕ :=
  ⟨[.mult (.cst .zero) (.var 1) 2], .atom (.add (.var 2) (.cst .zero) 3)⟩

/-- Derivation of Theorem 25 (`[4 12]`). -/
theorem thm25_derives : Derives natAxioms thm25.premise thm25.conclusion := by
  dsimp only [thm25]
  refine cutIot (.mult (.cst .zero) (.var 1) 2) (.var 2) (by simp) (by simp) (by decide) ?_
  refine cutOut (useThm4 (a := .var 2) (c := 4) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx12 (a := .cst .zero) (b := .var 2) (c := 4) (d := 3) (by simp) (by decide)

/-- Appendix A2 Theorem 26 (`paper.md:748`, deps `[5 13]`):
`mult [0 a] [b] ⊢ mult [b 0] [d]`. -/
@[expose] def thm26 : IEP ℕ :=
  ⟨[.mult (.cst .zero) (.var 1) 2], .atom (.mult (.var 2) (.cst .zero) 3)⟩

/-- Derivation of Theorem 26 (`[5 13]`). -/
theorem thm26_derives : Derives natAxioms thm26.premise thm26.conclusion := by
  dsimp only [thm26]
  refine cutIot (.mult (.cst .zero) (.var 1) 2) (.var 2) (by simp) (by simp) (by decide) ?_
  refine cutOut (useThm5 (a := .var 2) (c := 4) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx13 (a := .cst .zero) (b := .var 2) (c := 4) (d := 3) (by simp) (by decide)

/-- Appendix A2 Theorem 27 (`paper.md:757`, deps `[24 14]`):
`mult [0 a] [b] ⊢ le [b 0] []`. -/
@[expose] def thm27 : IEP ℕ :=
  ⟨[.mult (.cst .zero) (.var 1) 2], .atom (.le (.var 2) (.cst .zero))⟩

/-- Derivation of Theorem 27 (`[24 14]`). -/
theorem thm27_derives : Derives natAxioms thm27.premise thm27.conclusion := by
  dsimp only [thm27]
  refine cutRel (useAx24 (a := .var 1) (b := 2) (by simp)) rfl (by decide) ?_
  exact useThm14 (a := .var 2) (b := .cst .zero) (by simp)

/-- Appendix A2 Theorem 29 (`paper.md:768`, deps `[28 14]`):
`mult [1 a] [b] ⊢ le [b a] []`. -/
@[expose] def thm29 : IEP ℕ :=
  ⟨[.mult (.cst .one) (.var 1) 2], .atom (.le (.var 2) (.var 1))⟩

/-- Derivation of Theorem 29 (`[28 14]`). -/
theorem thm29_derives : Derives natAxioms thm29.premise thm29.conclusion := by
  dsimp only [thm29]
  refine cutRel (useAx28 (a := .var 1) (b := 2) (by simp)) rfl (by decide) ?_
  exact useThm14 (a := .var 2) (b := .var 1) (by simp)

/-! ### Theorems 31–40 (Empty-Premise Rules and IOT Existence Theorems) -/

/-- Appendix A2 Theorem 33 (`paper.md:801`, deps `[30 15]`): `⊢ le [0 1] []`. -/
@[expose] def thm33 : IEP ℕ :=
  ⟨[], .atom (.le (.cst .zero) (.cst .one))⟩

/-- Derivation of Theorem 33 (`[30 15]`). -/
theorem thm33_derives : Derives natAxioms thm33.premise thm33.conclusion := by
  dsimp only [thm33]
  refine cutRel useAx30 rfl (by decide) ?_
  exact useAx15 (a := .cst .zero) (b := .cst .one) (by simp)

/-- Instantiate Theorem 33 (`⊢ le 0 1`). -/
theorem useThm33 {Γ : List (Atom ℕ)} :
    Derives natAxioms Γ (.atom (.le (.cst .zero) (.cst .one))) :=
  useThmRel thm33_derives (σ := mkSubst []) .nil (fun _ h ↦ nomatch h) (.atom (.le _ _)) rfl

/-- Appendix A2 Theorem 35 (`paper.md:817`, deps `[7]`): `eqn [0 a] [] ⊢ mult [1 a] [b]`. -/
@[expose] def thm35 : IEP ℕ :=
  ⟨[.eqn (.cst .zero) (.var 1)], .atom (.mult (.cst .one) (.var 1) 2)⟩

/-- Derivation of Theorem 35 (`[7]`). -/
theorem thm35_derives : Derives natAxioms thm35.premise thm35.conclusion := by
  dsimp only [thm35]
  refine cutIot (.eqn (.cst .zero) (.var 1)) (.var 1) (by simp) (by simp) (by decide) ?_
  exact useAx7 (a := .var 1) (c := 2) (by simp) (by decide)

/-- Instantiate Theorem 35 (`eqn 0 a ⊢ mult 1 a b`). -/
theorem useThm35 {Γ : List (Atom ℕ)} {a : Term ℕ} {b : ℕ}
    (h1 : .eqn (.cst .zero) a ∈ Γ) (hb : b ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.mult (.cst .one) a b)) :=
  useThmOut thm35_derives (σ := mkSubst [a, .var b])
    (.cons (.eqn _ _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.mult _ _ _ _ rfl)) rfl hb

/-- Appendix A2 Theorem 36 (`paper.md:828`, deps `[7]`): `lt [0 a] [] ⊢ mult [1 a] [b]`. -/
@[expose] def thm36 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1)], .atom (.mult (.cst .one) (.var 1) 2)⟩

/-- Derivation of Theorem 36 (`[7]`). -/
theorem thm36_derives : Derives natAxioms thm36.premise thm36.conclusion := by
  dsimp only [thm36]
  refine cutIot (.lt (.cst .zero) (.var 1)) (.var 1) (by simp) (by simp) (by decide) ?_
  exact useAx7 (a := .var 1) (c := 2) (by simp) (by decide)

/-- Instantiate Theorem 36 (`lt 0 a ⊢ mult 1 a b`). -/
theorem useThm36 {Γ : List (Atom ℕ)} {a : Term ℕ} {b : ℕ}
    (h1 : .lt (.cst .zero) a ∈ Γ) (hb : b ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.mult (.cst .one) a b)) :=
  useThmOut thm36_derives (σ := mkSubst [a, .var b])
    (.cons (.lt _ _) .nil)
    (by intro x hx; simp only [List.mem_singleton] at hx; rwa [hx])
    (.atom (.mult _ _ _ _ rfl)) rfl hb

/-- Appendix A2 Theorem 31 (`paper.md:782`, Section 9 `paper.md:509–516`,
deps `[30 33 36 35 44]`): `⊢ add [0 1] [b]`. -/
@[expose] def thm31 : IEP ℕ :=
  ⟨[], .atom (.add (.cst .zero) (.cst .one) 1)⟩

/-- Derivation of Theorem 31 (`[30 33 36 35 44]`), reproducing RA's disjunction split on
`le [0 1] []` via Theorems 36 and 35 highlighted in Section 9. -/
theorem thm31_derives : Derives natAxioms thm31.premise thm31.conclusion := by
  dsimp only [thm31]
  refine cutRel useAx30 rfl (by decide) ?_
  refine cutRel useThm33 rfl (by decide) ?_
  refine cutOut (a := .mult (.cst .one) (.cst .one) 2) (z := 2)
    (.elim_le (a := .cst .zero) (b := .cst .one) (by simp)
      (useThm36 (a := .cst .one) (b := 2) (by simp) (by decide))
      (useThm35 (a := .cst .one) (b := 2) (by simp) (by decide)))
    rfl (by decide) (by decide) ?_
  exact useAx44 (a := .cst .zero) (b := .cst .one) (c := .cst .one) (d := 2) (f := 1)
    (by simp) (by simp) (by decide)

/-- Instantiate Theorem 31 (`⊢ add 0 1 b`). -/
theorem useThm31 {Γ : List (Atom ℕ)} {b : ℕ} (hb : b ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.add (.cst .zero) (.cst .one) b)) :=
  useThmOut thm31_derives (σ := mkSubst [.var b]) .nil (fun _ h ↦ nomatch h)
    (.atom (.add _ _ _ _ rfl)) rfl hb

/-- Appendix A2 Theorem 32 (`paper.md:791`, deps `[31 17 23 13]`): `⊢ mult [0 1] [d]`. -/
@[expose] def thm32 : IEP ℕ :=
  ⟨[], .atom (.mult (.cst .zero) (.cst .one) 1)⟩

/-- Derivation of Theorem 32 (`[31 17 23 13]`). -/
theorem thm32_derives : Derives natAxioms thm32.premise thm32.conclusion := by
  dsimp only [thm32]
  refine cutOut (useThm31 (b := 2) (by decide)) rfl (by decide) (by decide) ?_
  refine cutRel (useAx17 (a := .cst .one) (b := 2) (by simp)) rfl (by decide) ?_
  refine cutOut (useThm23 (a := .cst .one) (b := 2) (d := 3) (by simp) (by decide))
    rfl (by decide) (by decide) ?_
  refine cutOut (sr1Out (s := .var 2) (t := .cst .one) (a := .mult (.var 2) (.cst .zero) 3)
    (by simp) (by simp) (.mult (c' := 4) sr1Rep (sr1Refl (.cst .zero))) rfl (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx13 (a := .cst .one) (b := .cst .zero) (c := 4) (d := 1) (by simp) (by decide)

/-- Appendix A2 Theorem 34 (`paper.md:808`, deps `[31 12]`): `eqn [0 a] [] ⊢ add [1 a] [d]`. -/
@[expose] def thm34 : IEP ℕ :=
  ⟨[.eqn (.cst .zero) (.var 1)], .atom (.add (.cst .one) (.var 1) 2)⟩

/-- Derivation of Theorem 34 (`[31 12]`). -/
theorem thm34_derives : Derives natAxioms thm34.premise thm34.conclusion := by
  dsimp only [thm34]
  refine cutOut (useThm31 (b := 3) (by decide)) rfl (by decide) (by decide) ?_
  refine cutOut (sr1Out (s := .cst .zero) (t := .var 1) (a := .add (.cst .zero) (.cst .one) 3)
    (by simp) (by simp) (.add (c' := 4) sr1Rep (sr1Refl (.cst .one))) rfl (by decide))
    rfl (by decide) (by decide) ?_
  exact useAx12 (a := .var 1) (b := .cst .one) (c := 4) (d := 2) (by simp) (by decide)

/-- Appendix A2 Theorem 38 (`paper.md:839`, deps `[7]`): `add [0 a] [b] ⊢ mult [1 a] [c]`. -/
@[expose] def thm38 : IEP ℕ :=
  ⟨[.add (.cst .zero) (.var 1) 2], .atom (.mult (.cst .one) (.var 1) 3)⟩

/-- Derivation of Theorem 38 (`[7]`). -/
theorem thm38_derives : Derives natAxioms thm38.premise thm38.conclusion := by
  dsimp only [thm38]
  refine cutIot (.add (.cst .zero) (.var 1) 2) (.var 1) (by simp) (by simp) (by decide) ?_
  exact useAx7 (a := .var 1) (c := 3) (by simp) (by decide)

/-- Appendix A2 Theorem 39 (`paper.md:848`, deps `[7]`): `mult [0 a] [b] ⊢ mult [1 a] [c]`. -/
@[expose] def thm39 : IEP ℕ :=
  ⟨[.mult (.cst .zero) (.var 1) 2], .atom (.mult (.cst .one) (.var 1) 3)⟩

/-- Derivation of Theorem 39 (`[7]`). -/
theorem thm39_derives : Derives natAxioms thm39.premise thm39.conclusion := by
  dsimp only [thm39]
  refine cutIot (.mult (.cst .zero) (.var 1) 2) (.var 1) (by simp) (by simp) (by decide) ?_
  exact useAx7 (a := .var 1) (c := 3) (by simp) (by decide)

/-- Appendix A2 Theorem 40 (`paper.md:856`, deps `[7]`): `le [0 a] [] ⊢ mult [1 a] [b]`. -/
@[expose] def thm40 : IEP ℕ :=
  ⟨[.le (.cst .zero) (.var 1)], .atom (.mult (.cst .one) (.var 1) 2)⟩

/-- Derivation of Theorem 40 (`[7]`). -/
theorem thm40_derives : Derives natAxioms thm40.premise thm40.conclusion := by
  dsimp only [thm40]
  refine cutIot (.le (.cst .zero) (.var 1)) (.var 1) (by simp) (by simp) (by decide) ?_
  exact useAx7 (a := .var 1) (c := 2) (by simp) (by decide)

/-! ### Theorems 41–59 (Order Transitivity, Antisymmetry, and Monotonicity) -/

/-- Appendix A2 Theorem 41 (`paper.md:864`, Section 9 `paper.md:523`, deps `[15 48]`):
`lt [a b] [], lt [b c] [] ⊢ lt [a c] []`. -/
@[expose] def thm41 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .lt (.var 2) (.var 3)], .atom (.lt (.var 1) (.var 3))⟩

/-- Derivation of Theorem 41 (`[15 48]`). -/
theorem thm41_derives : Derives natAxioms thm41.premise thm41.conclusion := by
  dsimp only [thm41]
  refine cutRel (useAx15 (a := .var 1) (b := .var 2) (by simp)) rfl (by decide) ?_
  exact useAx48 (a := .var 1) (b := .var 2) (c := .var 3) (by simp) (by simp)

/-- Instantiate Theorem 41 (`lt a b, lt b c ⊢ lt a c`). -/
theorem useThm41 {Γ : List (Atom ℕ)} {a b c : Term ℕ}
    (h1 : .lt a b ∈ Γ) (h2 : .lt b c ∈ Γ) : Derives natAxioms Γ (.atom (.lt a c)) :=
  useThmRel thm41_derives (σ := mkSubst [a, b, c])
    (.cons (.lt _ _) (.cons (.lt _ _) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.lt _ _)) rfl

/-- Appendix A2 Theorem 42 (`paper.md:877`, deps `[41 15]`):
`lt [a b] [], lt [b c] [] ⊢ le [a c] []`. -/
@[expose] def thm42 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .lt (.var 2) (.var 3)], .atom (.le (.var 1) (.var 3))⟩

/-- Derivation of Theorem 42 (`[41 15]`). -/
theorem thm42_derives : Derives natAxioms thm42.premise thm42.conclusion := by
  dsimp only [thm42]
  refine cutRel (useThm41 (a := .var 1) (b := .var 2) (c := .var 3) (by simp) (by simp))
    rfl (by decide) ?_
  exact useAx15 (a := .var 1) (b := .var 3) (by simp)

/-- Appendix A2 Theorem 43 (`paper.md:887`, deps `[15 50]`):
`lt [a b] [], add [b c] [d] ⊢ add [a c] [e]`. -/
@[expose] def thm43 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .add (.var 2) (.var 3) 4], .atom (.add (.var 1) (.var 3) 5)⟩

/-- Derivation of Theorem 43 (`[15 50]`). -/
theorem thm43_derives : Derives natAxioms thm43.premise thm43.conclusion := by
  dsimp only [thm43]
  refine cutRel (useAx15 (a := .var 1) (b := .var 2) (by simp)) rfl (by decide) ?_
  exact useAx50 (a := .var 1) (b := .var 2) (c := .var 3) (d := 4) (e := 5)
    (by simp) (by simp) (by decide)

/-- Instantiate Theorem 43 (`lt a b, add b c d ⊢ add a c e`). -/
theorem useThm43 {Γ : List (Atom ℕ)} {a b c : Term ℕ} {d e : ℕ}
    (h1 : .lt a b ∈ Γ) (h2 : .add b c d ∈ Γ) (he : e ∉ Program.vars Γ) :
    Derives natAxioms Γ (.atom (.add a c e)) :=
  useThmOut thm43_derives (σ := mkSubst [a, b, c, .var d, .var e])
    (.cons (.lt _ _) (.cons (.add _ _ _ _ rfl) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.add _ _ _ _ rfl)) rfl he

/-- Appendix A2 Theorem 46 (`paper.md:911`, deps `[41]`):
`lt [a b] [], le [b c] [] ⊢ lt [a c] []`. -/
@[expose] def thm46 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .le (.var 2) (.var 3)], .atom (.lt (.var 1) (.var 3))⟩

/-- Derivation of Theorem 46 (`[41]`). -/
theorem thm46_derives : Derives natAxioms thm46.premise thm46.conclusion := by
  dsimp only [thm46]
  refine .elim_le (a := .var 2) (b := .var 3) (by simp) ?_ ?_
  · exact useThm41 (a := .var 1) (b := .var 2) (c := .var 3) (by simp) (by simp)
  · exact sr1Rel (s := .var 2) (t := .var 3) (a := .lt (.var 1) (.var 2))
      (by simp) (by simp) (.lt (sr1Refl (.var 1)) sr1Rep) rfl

/-- Instantiate Theorem 46 (`lt a b, le b c ⊢ lt a c`). -/
theorem useThm46 {Γ : List (Atom ℕ)} {a b c : Term ℕ}
    (h1 : .lt a b ∈ Γ) (h2 : .le b c ∈ Γ) : Derives natAxioms Γ (.atom (.lt a c)) :=
  useThmRel thm46_derives (σ := mkSubst [a, b, c])
    (.cons (.lt _ _) (.cons (.le _ _) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.lt _ _)) rfl

/-- Appendix A2 Theorem 47 (`paper.md:925`, deps `[46 15]`):
`lt [a b] [], le [b c] [] ⊢ le [a c] []`. -/
@[expose] def thm47 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .le (.var 2) (.var 3)], .atom (.le (.var 1) (.var 3))⟩

/-- Derivation of Theorem 47 (`[46 15]`). -/
theorem thm47_derives : Derives natAxioms thm47.premise thm47.conclusion := by
  dsimp only [thm47]
  refine cutRel (useThm46 (a := .var 1) (b := .var 2) (c := .var 3) (by simp) (by simp))
    rfl (by decide) ?_
  exact useAx15 (a := .var 1) (b := .var 3) (by simp)

/-- Appendix A2 Theorem 49 (`paper.md:945`, deps `[48 15]`):
`le [a b] [], lt [b c] [] ⊢ le [a c] []`. -/
@[expose] def thm49 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .lt (.var 2) (.var 3)], .atom (.le (.var 1) (.var 3))⟩

/-- Derivation of Theorem 49 (`[48 15]`). -/
theorem thm49_derives : Derives natAxioms thm49.premise thm49.conclusion := by
  dsimp only [thm49]
  refine cutRel (useAx48 (a := .var 1) (b := .var 2) (c := .var 3) (by simp) (by simp))
    rfl (by decide) ?_
  exact useAx15 (a := .var 1) (b := .var 3) (by simp)

/-- Instantiate Theorem 49 (`le a b, lt b c ⊢ le a c`). -/
theorem useThm49 {Γ : List (Atom ℕ)} {a b c : Term ℕ}
    (h1 : .le a b ∈ Γ) (h2 : .lt b c ∈ Γ) : Derives natAxioms Γ (.atom (.le a c)) :=
  useThmRel thm49_derives (σ := mkSubst [a, b, c])
    (.cons (.le _ _) (.cons (.lt _ _) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.le _ _)) rfl

/-- Appendix A2 Theorem 52 (`paper.md:970`, deps `[49]`):
`le [a b] [], le [b c] [] ⊢ le [a c] []`. -/
@[expose] def thm52 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .le (.var 2) (.var 3)], .atom (.le (.var 1) (.var 3))⟩

/-- Derivation of Theorem 52 (`[49]`). -/
theorem thm52_derives : Derives natAxioms thm52.premise thm52.conclusion := by
  dsimp only [thm52]
  refine .elim_le (a := .var 2) (b := .var 3) (by simp) ?_ ?_
  · exact useThm49 (a := .var 1) (b := .var 2) (c := .var 3) (by simp) (by simp)
  · exact sr1Rel (s := .var 2) (t := .var 3) (a := .le (.var 1) (.var 2))
      (by simp) (by simp) (.le (sr1Refl (.var 1)) sr1Rep) rfl

/-- Instantiate Theorem 52 (`le a b, le b c ⊢ le a c`). -/
theorem useThm52 {Γ : List (Atom ℕ)} {a b c : Term ℕ}
    (h1 : .le a b ∈ Γ) (h2 : .le b c ∈ Γ) : Derives natAxioms Γ (.atom (.le a c)) :=
  useThmRel thm52_derives (σ := mkSubst [a, b, c])
    (.cons (.le _ _) (.cons (.le _ _) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.le _ _)) rfl

/-- Appendix A2 Theorem 53 (`paper.md:981`, deps `[41 9]`):
`lt [a b] [], lt [b a] [] ⊢ false`. -/
@[expose] def thm53 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .lt (.var 2) (.var 1)], .falsum⟩

/-- Derivation of Theorem 53 (`[41 9]`). -/
theorem thm53_derives : Derives natAxioms thm53.premise thm53.conclusion := by
  dsimp only [thm53]
  refine cutRel (useThm41 (a := .var 1) (b := .var 2) (c := .var 1) (by simp) (by simp))
    rfl (by decide) ?_
  exact useAx9 (a := .var 1) (by simp)

/-- Appendix A2 Theorem 54 (`paper.md:994`, deps `[46 9]`):
`lt [a b] [], le [b a] [] ⊢ false`. -/
@[expose] def thm54 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .le (.var 2) (.var 1)], .falsum⟩

/-- Derivation of Theorem 54 (`[46 9]`). -/
theorem thm54_derives : Derives natAxioms thm54.premise thm54.conclusion := by
  dsimp only [thm54]
  refine cutRel (useThm46 (a := .var 1) (b := .var 2) (c := .var 1) (by simp) (by simp))
    rfl (by decide) ?_
  exact useAx9 (a := .var 1) (by simp)

/-- Instantiate Theorem 54 (`lt a b, le b a ⊢ false`). -/
theorem useThm54 {Γ : List (Atom ℕ)} {a b : Term ℕ}
    (h1 : .lt a b ∈ Γ) (h2 : .le b a ∈ Γ) : Derives natAxioms Γ .falsum :=
  useThmFalsum thm54_derives (σ := mkSubst [a, b])
    (.cons (.lt _ _) (.cons (.le _ _) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    .falsum

/-- Appendix A2 Theorem 56 (`paper.md:1008`, deps `[55 11]`):
`add [a b] [c], add [b a] [d] ⊢ le [d c] []`. -/
@[expose] def thm56 : IEP ℕ :=
  ⟨[.add (.var 1) (.var 2) 3, .add (.var 2) (.var 1) 4], .atom (.le (.var 4) (.var 3))⟩

/-- Derivation of Theorem 56 (`[55 11]`). -/
theorem thm56_derives : Derives natAxioms thm56.premise thm56.conclusion := by
  dsimp only [thm56]
  refine cutRel (useAx55 (a := .var 2) (b := .var 1) (c := 4) (d := 3) (by simp) (by simp))
    rfl (by decide) ?_
  exact useThm11 (a := .var 3) (b := .var 4) (by simp)

/-- Instantiate Theorem 56 (`add a b c, add b a d ⊢ le d c`). -/
theorem useThm56 {Γ : List (Atom ℕ)} {a b : Term ℕ} {c d : ℕ}
    (h1 : .add a b c ∈ Γ) (h2 : .add b a d ∈ Γ) :
    Derives natAxioms Γ (.atom (.le (.var d) (.var c))) :=
  useThmRel thm56_derives (σ := mkSubst [a, b, .var c, .var d])
    (.cons (.add _ _ _ _ rfl) (.cons (.add _ _ _ _ rfl) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.le _ _)) rfl

/-- Appendix A2 Theorem 58 (`paper.md:1022`, deps `[57 11]`):
`mult [a b] [c], mult [b a] [d] ⊢ le [d c] []`. -/
@[expose] def thm58 : IEP ℕ :=
  ⟨[.mult (.var 1) (.var 2) 3, .mult (.var 2) (.var 1) 4], .atom (.le (.var 4) (.var 3))⟩

/-- Derivation of Theorem 58 (`[57 11]`). -/
theorem thm58_derives : Derives natAxioms thm58.premise thm58.conclusion := by
  dsimp only [thm58]
  refine cutRel (useAx57 (a := .var 2) (b := .var 1) (c := 4) (d := 3) (by simp) (by simp))
    rfl (by decide) ?_
  exact useThm11 (a := .var 3) (b := .var 4) (by simp)

/-- Instantiate Theorem 58 (`mult a b c, mult b a d ⊢ le d c`). -/
theorem useThm58 {Γ : List (Atom ℕ)} {a b : Term ℕ} {c d : ℕ}
    (h1 : .mult a b c ∈ Γ) (h2 : .mult b a d ∈ Γ) :
    Derives natAxioms Γ (.atom (.le (.var d) (.var c))) :=
  useThmRel thm58_derives (σ := mkSubst [a, b, .var c, .var d])
    (.cons (.mult _ _ _ _ rfl) (.cons (.mult _ _ _ _ rfl) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.le _ _)) rfl

/-- Appendix A2 Theorem 59 (`paper.md:1037`, deps `[54]`):
`le [a b] [], le [b a] [] ⊢ eqn [a b] []` (antisymmetry of `≤`). -/
@[expose] def thm59 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .le (.var 2) (.var 1)], .atom (.eqn (.var 1) (.var 2))⟩

/-- Derivation of Theorem 59 (`[54]`). -/
theorem thm59_derives : Derives natAxioms thm59.premise thm59.conclusion := by
  dsimp only [thm59]
  exact .dcr2_le (by simp) (useThm54 (a := .var 1) (b := .var 2) (by simp) (by simp))

/-- Instantiate Theorem 59 (`le a b, le b a ⊢ eqn a b`). -/
theorem useThm59 {Γ : List (Atom ℕ)} {a b : Term ℕ}
    (h1 : .le a b ∈ Γ) (h2 : .le b a ∈ Γ) : Derives natAxioms Γ (.atom (.eqn a b)) :=
  useThmRel thm59_derives (σ := mkSubst [a, b])
    (.cons (.le _ _) (.cons (.le _ _) .nil))
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
    (.atom (.eqn _ _)) rfl

/-! ### Summary for Appendix A2 Theorems 2–59 -/

/-- Ordered list of all 40 Appendix A2 theorems numbered `2` through `59`. -/
@[expose] def coreTheoremsList : List (IEP ℕ) :=
  [thm2, thm3, thm4, thm5, thm6, thm10, thm11, thm14, thm18, thm19, thm20, thm21, thm22, thm23,
   thm25, thm26, thm27, thm29, thm31, thm32, thm33, thm34, thm35, thm36, thm38, thm39, thm40,
   thm41, thm42, thm43, thm45, thm46, thm47, thm49, thm52, thm53, thm54, thm56, thm58, thm59]

/-- Exact count of Appendix A2 theorems in `2..59`. -/
theorem coreTheoremsList_length : coreTheoremsList.length = 40 := rfl

/-- All 40 theorems in `coreTheoremsList` are formally derivable from `natAxioms`. -/
theorem coreTheorems_derives {e : IEP ℕ} (he : e ∈ coreTheoremsList) :
    Derives natAxioms e.premise e.conclusion := by
  simp only [coreTheoremsList, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thm2_derives
  · exact thm3_derives
  · exact thm4_derives
  · exact thm5_derives
  · exact thm6_derives
  · exact thm10_derives
  · exact thm11_derives
  · exact thm14_derives
  · exact thm18_derives
  · exact thm19_derives
  · exact thm20_derives
  · exact thm21_derives
  · exact thm22_derives
  · exact thm23_derives
  · exact thm25_derives
  · exact thm26_derives
  · exact thm27_derives
  · exact thm29_derives
  · exact thm31_derives
  · exact thm32_derives
  · exact thm33_derives
  · exact thm34_derives
  · exact thm35_derives
  · exact thm36_derives
  · exact thm38_derives
  · exact thm39_derives
  · exact thm40_derives
  · exact thm41_derives
  · exact thm42_derives
  · exact thm43_derives
  · exact thm45_derives
  · exact thm46_derives
  · exact thm47_derives
  · exact thm49_derives
  · exact thm52_derives
  · exact thm53_derives
  · exact thm54_derives
  · exact thm56_derives
  · exact thm58_derives
  · exact thm59_derives

/-- All 40 theorems in `coreTheoremsList` are semantically valid on every machine `mnat ≥ 1`. -/
theorem coreTheorems_valid {e : IEP ℕ} (he : e ∈ coreTheoremsList) : e.ValidForAllMachines :=
  pecrNat_sound (coreTheorems_derives he)

end Papers.arxiv_2405_16613
