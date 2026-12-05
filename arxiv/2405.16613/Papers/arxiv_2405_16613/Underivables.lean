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

import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic

/-!
# Appendix A2: Underivable IEPs and Syntactic Independence of `UD 8`

Formalizes the underivable IEPs (`UD 8`, `UD 37`, `UD 87`, `UD 89`, `UD 101`, `UD 104`, `UD 113`)
reported in Appendix A2 of G. Pantelis, *RA: A machine based rational agent, Part 2, Preliminary
test* (`arXiv:2405.16613`), proves their semantic validity across all machines, and establishes
genuine syntactic independence (`¬ Derives natAxioms …`) of `UD 8`.

## Main definitions

- `ud8`, `ud37`, `ud87`, `ud89`, `ud101`, `ud104`, `ud113`: underivable IEPs from Appendix A2.

## Main results

- `ud8_valid`, `ud37_valid`, `ud87_valid`, `ud89_valid`, `ud101_valid`, `ud104_valid`,
  `ud113_valid`: semantic validity of the underivable IEPs on every machine.
- `ud8_not_derivable`: syntactic independence of `UD 8` (`typen [a] [] ⊢ le [a mnat] []`) from
  `natAxioms`.
-/

public section

namespace Papers.arxiv_2405_16613

/-! ### Underivable IEPs of Appendix A2 -/

/-- Appendix A2 `UD 8` (`paper.md:621`): `typen [a] [] ⊢ le [a mnat] []`. -/
@[expose] def ud8 : IEP ℕ :=
  ⟨[.typen (.var 1)], .atom (.le (.var 1) (.cst .mnat))⟩

/-- Appendix A2 `UD 37` (`paper.md:836`): `lt [0 a] [] ⊢ le [1 a] []`. -/
@[expose] def ud37 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1)], .atom (.le (.cst .one) (.var 1))⟩

/-- Appendix A2 `UD 87` (`paper.md:1409`):
`le [a b] [], add [a c] [d], add [b c] [e] ⊢ le [d e] []`. -/
@[expose] def ud87 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .add (.var 1) (.var 3) 4, .add (.var 2) (.var 3) 5],
    .atom (.le (.var 4) (.var 5))⟩

/-- Appendix A2 `UD 89` (`paper.md:1414`):
`lt [a b] [], lt [0 c] [], add [a c] [d], mult [b c] [e] ⊢ le [d e] []`. -/
@[expose] def ud89 : IEP ℕ :=
  ⟨[.lt (.var 1) (.var 2), .lt (.cst .zero) (.var 3), .add (.var 1) (.var 3) 4,
    .mult (.var 2) (.var 3) 5], .atom (.le (.var 4) (.var 5))⟩

/-- Appendix A2 `UD 101` (`paper.md:1516`):
`le [a b] [], mult [c b] [d], lt [d e] [] ⊢ add [c a] [f]`. -/
@[expose] def ud101 : IEP ℕ :=
  ⟨[.le (.var 1) (.var 2), .mult (.var 3) (.var 2) 4, .lt (.var 4) (.var 5)],
    .atom (.add (.var 3) (.var 1) 6)⟩

/-- Appendix A2 `UD 104` (`paper.md:1564`):
`lt [0 a] [], add [b a] [c], mult [d a] [e], lt [e c] [] ⊢ le [d b] []`. -/
@[expose] def ud104 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .add (.var 2) (.var 1) 3, .mult (.var 4) (.var 1) 5,
    .lt (.var 5) (.var 3)], .atom (.le (.var 4) (.var 2))⟩

/-- Appendix A2 `UD 113` (`paper.md:1767`, sum-existence conclusion matching Theorems 105–109):
`lt [0 a] [], mult [b a] [c], mult [d a] [e], add [e c] [f] ⊢ add [d b] [g]`. -/
@[expose] def ud113 : IEP ℕ :=
  ⟨[.lt (.cst .zero) (.var 1), .mult (.var 2) (.var 1) 3, .mult (.var 4) (.var 1) 5,
    .add (.var 5) (.var 3) 6], .atom (.add (.var 4) (.var 2) 7)⟩

private lemma u0 {mnat : ℕ} {ρ : ℕ → ℕ} {a : Atom ℕ} {r : List (Atom ℕ)}
    (hp : Program.Holds mnat ρ (a :: r)) : a.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp a List.mem_cons_self

private lemma u1 {mnat : ℕ} {ρ : ℕ → ℕ} {a b : Atom ℕ} {r : List (Atom ℕ)}
    (hp : Program.Holds mnat ρ (a :: b :: r)) : b.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp b (List.mem_cons_of_mem _ List.mem_cons_self)

private lemma u2 {mnat : ℕ} {ρ : ℕ → ℕ} {a b c : Atom ℕ} {r : List (Atom ℕ)}
    (hp : Program.Holds mnat ρ (a :: b :: c :: r)) : c.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp c
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

private lemma u3 {mnat : ℕ} {ρ : ℕ → ℕ} {a b c d : Atom ℕ} {r : List (Atom ℕ)}
    (hp : Program.Holds mnat ρ (a :: b :: c :: d :: r)) : d.Holds mnat ρ :=
  (Program.holds_iff mnat ρ _).mp hp d
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- `UD 8` is semantically valid on every machine. -/
theorem ud8_valid (mnat : ℕ) : ud8.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_typen_iff mnat ρ _).mp (u0 hp)
    rw [Atom.holds_le_iff]; simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_mnat] at h1 ⊢
    exact ⟨h1, le_refl mnat, h1⟩)

/-- `UD 37` is semantically valid on every machine. -/
theorem ud37_valid (mnat : ℕ) : ud37.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (u0 hp)
    rw [Atom.holds_le_iff]
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero, ArithConst.eval_one] at h1 ⊢
    exact ⟨by omega, h1.2.1, by omega⟩)

/-- `UD 87` is semantically valid on every machine. -/
theorem ud87_valid (mnat : ℕ) : ud87.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_le_iff mnat ρ _ _).mp (u0 hp)
    have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (u1 hp)
    have h3 := (Atom.holds_add_iff mnat ρ _ _ _).mp (u2 hp)
    rw [Atom.holds_le_iff]; simp only [Term.eval_var] at h1 h2 h3 ⊢
    exact ⟨h2.2.2.1, h3.2.2.1, by omega⟩)

/-- `UD 89` is semantically valid on every machine. -/
theorem ud89_valid (mnat : ℕ) : ud89.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (u0 hp)
    have h2 := (Atom.holds_lt_iff mnat ρ _ _).mp (u1 hp)
    have h3 := (Atom.holds_add_iff mnat ρ _ _ _).mp (u2 hp)
    have h4 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (u3 hp)
    rw [Atom.holds_le_iff]
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero] at h1 h2 h3 h4 ⊢
    refine ⟨h3.2.2.1, h4.2.2.1, ?_⟩
    cases hc : ρ 3 with
    | zero => omega
    | succ k =>
        rw [hc] at h3 h4
        have hstep1 : ρ 1 + (k + 1) ≤ (ρ 1 + 1) * (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)) _
        have hstep2 : (ρ 1 + 1) * (k + 1) ≤ ρ 2 * (k + 1) :=
          Nat.mul_le_mul_right _ h1.2.2
        omega)

/-- `UD 101` is semantically valid on every machine (`(c - 1)(b - 1) ≥ 0` and `d < e`). -/
theorem ud101_valid (mnat : ℕ) : ud101.Valid mnat :=
  IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_le_iff mnat ρ _ _).mp (u0 hp)
    have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (u1 hp)
    have h3 := (Atom.holds_lt_iff mnat ρ _ _).mp (u2 hp)
    simp only [Term.eval_var] at h1 h2 h3 ⊢
    refine ⟨h2.1, h1.1, ?_⟩
    cases hb : ρ 2 with
    | zero => omega
    | succ b' =>
        cases hc : ρ 3 with
        | zero => omega
        | succ c' =>
            rw [hb] at h1 h2
            rw [hc] at h2
            have hineq : (c' + 1) + (b' + 1) ≤ (c' + 1) * (b' + 1) + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
              omega
            omega)

/-- `UD 104` is semantically valid on every machine. -/
theorem ud104_valid (mnat : ℕ) : ud104.Valid mnat :=
  IEP.valid_of_holds (fun ρ hp ↦ by
    have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (u0 hp)
    have h2 := (Atom.holds_add_iff mnat ρ _ _ _).mp (u1 hp)
    have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (u2 hp)
    have h4 := (Atom.holds_lt_iff mnat ρ _ _).mp (u3 hp)
    rw [Atom.holds_le_iff]
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero] at h1 h2 h3 h4 ⊢
    refine ⟨h3.1, h2.1, ?_⟩
    by_contra hnot
    have hlt : ρ 2 + 1 ≤ ρ 4 := by omega
    have hmul : (ρ 2 + 1) * ρ 1 ≤ ρ 4 * ρ 1 := Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hble : ρ 2 ≤ ρ 2 * ρ 1 := Nat.le_mul_of_pos_right _ h1.2.2
    omega)

/-- `UD 113` is semantically valid on every machine. -/
theorem ud113_valid (mnat : ℕ) : ud113.Valid mnat :=
  IEP.valid_add_fresh (by decide) (by decide) (by decide) (fun ρ hp ↦ by
    have h1 := (Atom.holds_lt_iff mnat ρ _ _).mp (u0 hp)
    have h2 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (u1 hp)
    have h3 := (Atom.holds_mult_iff mnat ρ _ _ _).mp (u2 hp)
    have h4 := (Atom.holds_add_iff mnat ρ _ _ _).mp (u3 hp)
    simp only [Term.eval_var, Term.eval_cst, ArithConst.eval_zero] at h1 h2 h3 h4 ⊢
    refine ⟨h3.1, h2.1, ?_⟩
    have hb : ρ 2 ≤ ρ 2 * ρ 1 := Nat.le_mul_of_pos_right _ h1.2.2
    have hd : ρ 4 ≤ ρ 4 * ρ 1 := Nat.le_mul_of_pos_right _ h1.2.2
    omega)

/-! ### Syntactic Independence of `UD 8` from `natAxioms` -/

private def evalAltTerm (ρ : ℕ → ℕ) : Term ℕ → ℕ
  | .var v => ρ v
  | .cst .zero => 0
  | .cst .one => 1
  | .cst .mnat => 0

private lemma evalAltTerm_subst (ρ : ℕ → ℕ) (σ : ℕ → Term ℕ) (t : Term ℕ) :
    evalAltTerm ρ (t.subst σ) = evalAltTerm (fun v ↦ evalAltTerm ρ (σ v)) t := by
  cases t with
  | var _ => rfl
  | cst c => cases c <;> rfl

private lemma evalAltTerm_congr {ρ₁ ρ₂ : ℕ → ℕ} {t : Term ℕ}
    (h : ∀ v ∈ t.vars, ρ₁ v = ρ₂ v) : evalAltTerm ρ₁ t = evalAltTerm ρ₂ t := by
  cases t with
  | var v => exact h v (List.mem_singleton_self v)
  | cst c => cases c <;> rfl

private def HoldsAlt (ρ : ℕ → ℕ) : Atom ℕ → Prop
  | .typen a => evalAltTerm ρ a ≤ 2
  | .eqn a b => evalAltTerm ρ a ≤ 2 ∧ evalAltTerm ρ b ≤ 2 ∧ evalAltTerm ρ a = evalAltTerm ρ b
  | .lt a b => evalAltTerm ρ a ≤ 2 ∧ evalAltTerm ρ b ≤ 2 ∧ evalAltTerm ρ a < evalAltTerm ρ b
  | .add a b c => evalAltTerm ρ a ≤ 2 ∧ evalAltTerm ρ b ≤ 2 ∧ ρ c ≤ 2 ∧
      evalAltTerm ρ a + evalAltTerm ρ b = ρ c
  | .mult a b c => evalAltTerm ρ a ≤ 2 ∧ evalAltTerm ρ b ≤ 2 ∧ ρ c ≤ 2 ∧
      evalAltTerm ρ a * evalAltTerm ρ b = ρ c
  | .le a b => evalAltTerm ρ a ≤ 2 ∧ evalAltTerm ρ b ≤ 2 ∧ evalAltTerm ρ a ≤ evalAltTerm ρ b
  | .trich a b => evalAltTerm ρ a ≤ 2 ∧ evalAltTerm ρ b ≤ 2

private def noMnatTerm : Term ℕ → Bool
  | .cst .mnat => false
  | _ => true

private def noMnatAtom (a : Atom ℕ) : Bool :=
  a.inTerms.all noMnatTerm

private def noMnatIEP (e : IEP ℕ) : Bool :=
  e.premise.all noMnatAtom &&
    match e.conclusion with
    | .falsum => true
    | .atom c => noMnatAtom c

private lemma natAxiomsList_noMnat : natAxiomsList.all noMnatIEP = true := by decide

private lemma evalAlt_eq_eval2 {ρ : ℕ → ℕ} {t : Term ℕ} (ht : noMnatTerm t = true) :
    evalAltTerm ρ t = t.eval 2 ρ := by
  cases t with
  | var _ => rfl
  | cst c => cases c with
    | zero => rfl
    | one => rfl
    | mnat => simp [noMnatTerm] at ht

private lemma holdsAlt_iff_holds2 {ρ : ℕ → ℕ} {a : Atom ℕ} (ha : noMnatAtom a = true) :
    HoldsAlt ρ a ↔ a.Holds 2 ρ := by
  cases a with
  | typen x =>
      simp only [noMnatAtom, Atom.inTerms_typen, List.all_cons, List.all_nil, Bool.and_true] at ha
      rw [HoldsAlt, Atom.holds_typen_iff, evalAlt_eq_eval2 ha]
  | eqn x y =>
      simp only [noMnatAtom, Atom.inTerms_eqn, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at ha
      rw [HoldsAlt, Atom.holds_eqn_iff, evalAlt_eq_eval2 ha.1, evalAlt_eq_eval2 ha.2]
  | lt x y =>
      simp only [noMnatAtom, Atom.inTerms_lt, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at ha
      rw [HoldsAlt, Atom.holds_lt_iff, evalAlt_eq_eval2 ha.1, evalAlt_eq_eval2 ha.2]
  | add x y c =>
      simp only [noMnatAtom, Atom.inTerms_add, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at ha
      rw [HoldsAlt, Atom.holds_add_iff, evalAlt_eq_eval2 ha.1, evalAlt_eq_eval2 ha.2]
  | mult x y c =>
      simp only [noMnatAtom, Atom.inTerms_mult, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at ha
      rw [HoldsAlt, Atom.holds_mult_iff, evalAlt_eq_eval2 ha.1, evalAlt_eq_eval2 ha.2]
  | le x y =>
      simp only [noMnatAtom, Atom.inTerms_le, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at ha
      rw [HoldsAlt, Atom.holds_le_iff, evalAlt_eq_eval2 ha.1, evalAlt_eq_eval2 ha.2]
  | trich x y =>
      simp only [noMnatAtom, Atom.inTerms_trich, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true] at ha
      rw [HoldsAlt, Atom.holds_trich_iff, evalAlt_eq_eval2 ha.1, evalAlt_eq_eval2 ha.2]

private lemma holdsAlt_congr {ρ₁ ρ₂ : ℕ → ℕ} {a : Atom ℕ}
    (h : ∀ v ∈ a.vars, ρ₁ v = ρ₂ v) : HoldsAlt ρ₁ a ↔ HoldsAlt ρ₂ a := by
  cases a with
  | typen x =>
      have hx := evalAltTerm_congr (t := x) (fun v hv ↦ h v (by simp [hv]))
      simp [HoldsAlt, hx]
  | eqn x y =>
      have hx := evalAltTerm_congr (t := x) (fun v hv ↦ h v (by simp [hv]))
      have hy := evalAltTerm_congr (t := y) (fun v hv ↦ h v (by simp [hv]))
      simp [HoldsAlt, hx, hy]
  | lt x y =>
      have hx := evalAltTerm_congr (t := x) (fun v hv ↦ h v (by simp [hv]))
      have hy := evalAltTerm_congr (t := y) (fun v hv ↦ h v (by simp [hv]))
      simp [HoldsAlt, hx, hy]
  | add x y c =>
      have hx := evalAltTerm_congr (t := x) (fun v hv ↦ h v (by simp [hv]))
      have hy := evalAltTerm_congr (t := y) (fun v hv ↦ h v (by simp [hv]))
      have hc : ρ₁ c = ρ₂ c := h c (by simp)
      simp [HoldsAlt, hx, hy, hc]
  | mult x y c =>
      have hx := evalAltTerm_congr (t := x) (fun v hv ↦ h v (by simp [hv]))
      have hy := evalAltTerm_congr (t := y) (fun v hv ↦ h v (by simp [hv]))
      have hc : ρ₁ c = ρ₂ c := h c (by simp)
      simp [HoldsAlt, hx, hy, hc]
  | le x y =>
      have hx := evalAltTerm_congr (t := x) (fun v hv ↦ h v (by simp [hv]))
      have hy := evalAltTerm_congr (t := y) (fun v hv ↦ h v (by simp [hv]))
      simp [HoldsAlt, hx, hy]
  | trich x y =>
      have hx := evalAltTerm_congr (t := x) (fun v hv ↦ h v (by simp [hv]))
      have hy := evalAltTerm_congr (t := y) (fun v hv ↦ h v (by simp [hv]))
      simp [HoldsAlt, hx, hy]

private lemma holdsAlt_substApplies {σ : ℕ → Term ℕ} {a a' : Atom ℕ}
    (h : Atom.SubstApplies σ a a') (ρ : ℕ → ℕ) :
    HoldsAlt ρ a' ↔ HoldsAlt (fun v ↦ evalAltTerm ρ (σ v)) a := by
  cases h with
  | typen _ => simp [HoldsAlt, evalAltTerm_subst]
  | eqn _ _ => simp [HoldsAlt, evalAltTerm_subst]
  | lt _ _ => simp [HoldsAlt, evalAltTerm_subst]
  | add _ _ c c' hc =>
      have hcc : evalAltTerm ρ (σ c) = ρ c' := by rw [hc]; rfl
      simp [HoldsAlt, evalAltTerm_subst, hcc]
  | mult _ _ c c' hc =>
      have hcc : evalAltTerm ρ (σ c) = ρ c' := by rw [hc]; rfl
      simp [HoldsAlt, evalAltTerm_subst, hcc]
  | le _ _ => simp [HoldsAlt, evalAltTerm_subst]
  | trich _ _ => simp [HoldsAlt, evalAltTerm_subst]

private def ValidAlt (e : IEP ℕ) : Prop :=
  match e.conclusion with
  | .falsum => ∀ ρ : ℕ → ℕ, ¬ ∀ a ∈ e.premise, HoldsAlt ρ a
  | .atom c => ∀ ρ : ℕ → ℕ, (∀ a ∈ e.premise, HoldsAlt ρ a) →
      ∃ ρ' : ℕ → ℕ, (∀ v ∈ Program.vars e.premise, ρ' v = ρ v) ∧
        ∀ a ∈ e.premise ++ [c], HoldsAlt ρ' a

private lemma natAxioms_validAlt {e : IEP ℕ} (he : e ∈ natAxioms) : ValidAlt e := by
  have hnm : noMnatIEP e = true :=
    List.all_eq_true.mp natAxiomsList_noMnat e ((mem_natAxioms_iff e).mp he)
  have hv2 : e.Valid 2 := natAxioms_valid (by omega) he
  cases e with
  | mk p C =>
      simp only [noMnatIEP, Bool.and_eq_true, List.all_eq_true] at hnm
      cases C with
      | falsum =>
          intro ρ hp
          rw [IEP.valid_falsum_iff] at hv2
          exact hv2 ρ ((Program.holds_iff 2 ρ p).mpr (fun a ha ↦
            (holdsAlt_iff_holds2 (hnm.1 a ha)).mp (hp a ha)))
      | atom c =>
          intro ρ hp
          rw [IEP.valid_atom_iff] at hv2
          rcases hv2 ρ ((Program.holds_iff 2 ρ p).mpr (fun a ha ↦
            (holdsAlt_iff_holds2 (hnm.1 a ha)).mp (hp a ha))) with ⟨ρ', hag, hh⟩
          refine ⟨ρ', hag, fun a ha ↦ ?_⟩
          rw [List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · exact (holdsAlt_iff_holds2 (hnm.1 a ha)).mpr
              ((Program.holds_iff 2 ρ' _).mp hh a (by simp [ha]))
          · exact (holdsAlt_iff_holds2 hnm.2).mpr
              ((Program.holds_iff 2 ρ' _).mp hh a (by simp))

private lemma sr1Equiv_evalAlt {ρ : ℕ → ℕ} {s t u u' : Term ℕ}
    (heq : evalAltTerm ρ s = evalAltTerm ρ t) (h : Term.Sr1Equiv s t u u') :
    evalAltTerm ρ u' = evalAltTerm ρ u := by
  rw [Term.sr1Equiv_iff] at h
  rcases h with rfl | ⟨rfl, rfl⟩
  · rfl
  · exact heq.symm

private lemma holdsAlt_valid_of_holds {p : List (Atom ℕ)} {c : Atom ℕ}
    (h : ∀ ρ, (∀ a ∈ p, HoldsAlt ρ a) → HoldsAlt ρ c) : ValidAlt ⟨p, .atom c⟩ := by
  intro ρ hp
  refine ⟨ρ, fun _ _ ↦ rfl, fun a ha ↦ ?_⟩
  rw [List.mem_append, List.mem_singleton] at ha
  exact ha.elim (hp a) (fun r ↦ r ▸ h ρ hp)

private lemma holdsAlt_valid_out {p : List (Atom ℕ)} {c : Atom ℕ} {z : ℕ}
    (hzp : z ∉ Program.vars p) (hval : ∀ ρ, (∀ a ∈ p, HoldsAlt ρ a) →
      ∃ v, HoldsAlt (Function.update ρ z v) c) : ValidAlt ⟨p, .atom c⟩ := by
  intro ρ hp
  rcases hval ρ hp with ⟨v, hv⟩
  let ρ' := Function.update ρ z v
  have hag : ∀ w ∈ Program.vars p, ρ' w = ρ w := fun w hw ↦
    Function.update_of_ne (by rintro rfl; exact hzp hw) _ _
  refine ⟨ρ', hag, fun a ha ↦ ?_⟩
  rw [List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact (holdsAlt_congr (fun w hw ↦ hag w (Program.mem_vars_iff.mpr ⟨a, ha, hw⟩))).mpr (hp a ha)
  · exact hv

private lemma forall₂_subst_mem {σ : ℕ → Term ℕ} {ps p' : List (Atom ℕ)}
    (hp : List.Forall₂ (Atom.SubstApplies σ) ps p') {a : Atom ℕ} (ha : a ∈ ps) :
    ∃ a' ∈ p', Atom.SubstApplies σ a a' := by
  induction hp with
  | nil => cases ha
  | cons hr _ ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨_, List.mem_cons_self, hr⟩
      · rcases ih ha' with ⟨b, hb, hrb⟩; exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

private lemma derives_natAxioms_validAlt {Γ : List (Atom ℕ)} {C : Conclusion ℕ}
    (h : Derives natAxioms Γ C) : ValidAlt ⟨Γ, C⟩ := by
  induction h with
  | assump ha => exact holdsAlt_valid_of_holds (fun ρ hp ↦ hp _ ha)
  | @iot Γ a t ha ht =>
      refine holdsAlt_valid_of_holds (fun ρ hp ↦ ?_)
      have hha := hp _ ha
      cases a with
      | typen x =>
          simp only [Atom.allTerms_typen, List.mem_singleton] at ht; subst ht; exact hha
      | eqn x y =>
          simp only [Atom.allTerms_eqn, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hha.1
          · exact hha.2.1
      | lt x y =>
          simp only [Atom.allTerms_lt, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hha.1
          · exact hha.2.1
      | add x y c =>
          simp only [Atom.allTerms_add, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact hha.1
          · exact hha.2.1
          · exact hha.2.2.1
      | mult x y c =>
          simp only [Atom.allTerms_mult, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · exact hha.1
          · exact hha.2.1
          · exact hha.2.2.1
      | le x y =>
          simp only [Atom.allTerms_le, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hha.1
          · exact hha.2.1
      | trich x y =>
          simp only [Atom.allTerms_trich, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact hha.1
          · exact hha.2
  | @sr1 Γ s t a a' heq ha hstep hfresh =>
      have hinVars := (Derives.sr1 (Ax := natAxioms) heq ha hstep hfresh).inVarsIn
      rw [Conclusion.inVarsIn_iff] at hinVars
      rw [Conclusion.freshFor_iff] at hfresh
      cases hstep with
      | typen hx =>
          exact holdsAlt_valid_of_holds (fun ρ hp ↦ by
            rw [HoldsAlt, sr1Equiv_evalAlt (hp _ heq).2.2 hx]; exact hp _ ha)
      | eqn hx hy =>
          exact holdsAlt_valid_of_holds (fun ρ hp ↦ by
            rw [HoldsAlt, sr1Equiv_evalAlt (hp _ heq).2.2 hx, sr1Equiv_evalAlt (hp _ heq).2.2 hy]
            exact hp _ ha)
      | lt hx hy =>
          exact holdsAlt_valid_of_holds (fun ρ hp ↦ by
            rw [HoldsAlt, sr1Equiv_evalAlt (hp _ heq).2.2 hx, sr1Equiv_evalAlt (hp _ heq).2.2 hy]
            exact hp _ ha)
      | le hx hy =>
          exact holdsAlt_valid_of_holds (fun ρ hp ↦ by
            rw [HoldsAlt, sr1Equiv_evalAlt (hp _ heq).2.2 hx, sr1Equiv_evalAlt (hp _ heq).2.2 hy]
            exact hp _ ha)
      | trich hx hy =>
          exact holdsAlt_valid_of_holds (fun ρ hp ↦ by
            rw [HoldsAlt, sr1Equiv_evalAlt (hp _ heq).2.2 hx, sr1Equiv_evalAlt (hp _ heq).2.2 hy]
            exact hp _ ha)
      | @add x x' y y' c c' hx hy =>
          have hc' : c' ∉ Program.vars Γ := hfresh c' rfl
          refine holdsAlt_valid_out hc' (fun ρ hp ↦ ⟨ρ c, ?_⟩)
          have hha := hp _ ha
          have hx' := evalAltTerm_congr (t := x') (ρ₁ := Function.update ρ c' (ρ c)) (ρ₂ := ρ)
            (fun w hw ↦ Function.update_of_ne
              (by rintro rfl; exact hc' (hinVars w (by simp [hw]))) _ _)
          have hy' := evalAltTerm_congr (t := y') (ρ₁ := Function.update ρ c' (ρ c)) (ρ₂ := ρ)
            (fun w hw ↦ Function.update_of_ne
              (by rintro rfl; exact hc' (hinVars w (by simp [hw]))) _ _)
          rw [HoldsAlt, hx', hy', sr1Equiv_evalAlt (hp _ heq).2.2 hx,
            sr1Equiv_evalAlt (hp _ heq).2.2 hy, Function.update_self]
          exact hha
      | @mult x x' y y' c c' hx hy =>
          have hc' : c' ∉ Program.vars Γ := hfresh c' rfl
          refine holdsAlt_valid_out hc' (fun ρ hp ↦ ⟨ρ c, ?_⟩)
          have hha := hp _ ha
          have hx' := evalAltTerm_congr (t := x') (ρ₁ := Function.update ρ c' (ρ c)) (ρ₂ := ρ)
            (fun w hw ↦ Function.update_of_ne
              (by rintro rfl; exact hc' (hinVars w (by simp [hw]))) _ _)
          have hy' := evalAltTerm_congr (t := y') (ρ₁ := Function.update ρ c' (ρ c)) (ρ₂ := ρ)
            (fun w hw ↦ Function.update_of_ne
              (by rintro rfl; exact hc' (hinVars w (by simp [hw]))) _ _)
          rw [HoldsAlt, hx', hy', sr1Equiv_evalAlt (hp _ heq).2.2 hx,
            sr1Equiv_evalAlt (hp _ heq).2.2 hy, Function.update_self]
          exact hha
  | @applyIEP Γ e σ p' C' he hwf hp hsub hc hfresh =>
      have hinVars := (Derives.applyIEP he hwf hp hsub hc hfresh).inVarsIn
      rw [Conclusion.inVarsIn_iff] at hinVars
      rw [Conclusion.freshFor_iff] at hfresh
      rw [IEP.wellFormed_iff, Conclusion.inVarsIn_iff] at hwf
      have hev := natAxioms_validAlt he
      have hprem : ∀ ρ, (∀ a ∈ Γ, HoldsAlt ρ a) →
          ∀ a ∈ e.premise, HoldsAlt (fun v ↦ evalAltTerm ρ (σ v)) a := by
        intro ρ hρ a ha
        rcases forall₂_subst_mem hp ha with ⟨a', ha', haa'⟩
        exact (holdsAlt_substApplies haa' ρ).mp (hρ a' (hsub a' ha'))
      cases e with
      | mk ep ec =>
          cases hc with
          | falsum => intro ρ hρ; exact hev (fun v ↦ evalAltTerm ρ (σ v)) (hprem ρ hρ)
          | @atom c c' hcc =>
              cases hcc with
              | typen x =>
                  refine holdsAlt_valid_of_holds (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ evalAltTerm ρ (σ v)) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hxeq := evalAltTerm_congr (t := x)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simpa))).symm)
                  rw [HoldsAlt, evalAltTerm_subst, hxeq]
                  exact hh (.typen x) (by simp)
              | eqn x y =>
                  refine holdsAlt_valid_of_holds (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ evalAltTerm ρ (σ v)) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hxeq := evalAltTerm_congr (t := x)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  have hyeq := evalAltTerm_congr (t := y)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  rw [HoldsAlt, evalAltTerm_subst, evalAltTerm_subst, hxeq, hyeq]
                  exact hh (.eqn x y) (by simp)
              | lt x y =>
                  refine holdsAlt_valid_of_holds (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ evalAltTerm ρ (σ v)) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hxeq := evalAltTerm_congr (t := x)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  have hyeq := evalAltTerm_congr (t := y)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  rw [HoldsAlt, evalAltTerm_subst, evalAltTerm_subst, hxeq, hyeq]
                  exact hh (.lt x y) (by simp)
              | le x y =>
                  refine holdsAlt_valid_of_holds (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ evalAltTerm ρ (σ v)) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hxeq := evalAltTerm_congr (t := x)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  have hyeq := evalAltTerm_congr (t := y)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  rw [HoldsAlt, evalAltTerm_subst, evalAltTerm_subst, hxeq, hyeq]
                  exact hh (.le x y) (by simp)
              | trich x y =>
                  refine holdsAlt_valid_of_holds (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ evalAltTerm ρ (σ v)) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  have hxeq := evalAltTerm_congr (t := x)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  have hyeq := evalAltTerm_congr (t := y)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  rw [HoldsAlt, evalAltTerm_subst, evalAltTerm_subst, hxeq, hyeq]
                  exact hh (.trich x y) (by simp)
              | add x y z z' _ =>
                  have hz' : z' ∉ Program.vars Γ := hfresh z' rfl
                  refine holdsAlt_valid_out hz' (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ evalAltTerm ρ (σ v)) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  refine ⟨ρ₀' z, ?_⟩
                  have hx1 := evalAltTerm_congr (t := x.subst σ)
                    (ρ₁ := Function.update ρ z' (ρ₀' z)) (ρ₂ := ρ)
                    (fun w hw ↦ Function.update_of_ne
                      (by rintro rfl; exact hz' (hinVars w (by simp [hw]))) _ _)
                  have hy1 := evalAltTerm_congr (t := y.subst σ)
                    (ρ₁ := Function.update ρ z' (ρ₀' z)) (ρ₂ := ρ)
                    (fun w hw ↦ Function.update_of_ne
                      (by rintro rfl; exact hz' (hinVars w (by simp [hw]))) _ _)
                  have hxeq := evalAltTerm_congr (t := x)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  have hyeq := evalAltTerm_congr (t := y)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  rw [HoldsAlt, hx1, hy1, evalAltTerm_subst, evalAltTerm_subst, hxeq, hyeq,
                    Function.update_self]
                  exact hh (.add x y z) (by simp)
              | mult x y z z' _ =>
                  have hz' : z' ∉ Program.vars Γ := hfresh z' rfl
                  refine holdsAlt_valid_out hz' (fun ρ hρ ↦ ?_)
                  rcases hev (fun v ↦ evalAltTerm ρ (σ v)) (hprem ρ hρ) with ⟨ρ₀', hag, hh⟩
                  refine ⟨ρ₀' z, ?_⟩
                  have hx1 := evalAltTerm_congr (t := x.subst σ)
                    (ρ₁ := Function.update ρ z' (ρ₀' z)) (ρ₂ := ρ)
                    (fun w hw ↦ Function.update_of_ne
                      (by rintro rfl; exact hz' (hinVars w (by simp [hw]))) _ _)
                  have hy1 := evalAltTerm_congr (t := y.subst σ)
                    (ρ₁ := Function.update ρ z' (ρ₀' z)) (ρ₂ := ρ)
                    (fun w hw ↦ Function.update_of_ne
                      (by rintro rfl; exact hz' (hinVars w (by simp [hw]))) _ _)
                  have hxeq := evalAltTerm_congr (t := x)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  have hyeq := evalAltTerm_congr (t := y)
                    (ρ₁ := fun v ↦ evalAltTerm ρ (σ v)) (ρ₂ := ρ₀')
                    (fun v hv ↦ (hag v (hwf.1 v (by simp [hv]))).symm)
                  rw [HoldsAlt, hx1, hy1, evalAltTerm_subst, evalAltTerm_subst, hxeq, hyeq,
                    Function.update_self]
                  exact hh (.mult x y z) (by simp)
  | @cut Γ a C _ _ _ _ iha ihnext =>
      cases C with
      | falsum =>
          intro ρ hρ
          rcases iha ρ hρ with ⟨ρ₁, _, hρ₁⟩
          exact ihnext ρ₁ hρ₁
      | atom c =>
          intro ρ hρ
          rcases iha ρ hρ with ⟨ρ₁, hag₁, hρ₁⟩
          rcases ihnext ρ₁ hρ₁ with ⟨ρ₂, hag₂, hρ₂⟩
          refine ⟨ρ₂, fun v hv ↦ (hag₂ v (by simp [hv])).trans (hag₁ v hv), fun b hb ↦ ?_⟩
          rw [List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact hρ₂ b (by simp [hb])
          · exact hρ₂ b (by simp)
  | @exfalso Γ C _ _ ihf =>
      cases C with
      | falsum => exact ihf
      | atom _ => intro ρ hρ; exact False.elim (ihf ρ hρ)
  | @elim_le Γ a b C hle _ _ ih_lt ih_eq =>
      have hbr : ∀ ρ, (∀ x ∈ Γ, HoldsAlt ρ x) →
          HoldsAlt ρ (.lt a b) ∨ HoldsAlt ρ (.eqn a b) := fun ρ hρ ↦ by
        have h := hρ _ hle
        rcases Nat.lt_or_eq_of_le h.2.2 with hlt | heq
        · exact Or.inl ⟨h.1, h.2.1, hlt⟩
        · exact Or.inr ⟨h.1, h.2.1, heq⟩
      cases C with
      | falsum =>
          intro ρ hρ
          rcases hbr ρ hρ with h1 | h2
          · exact ih_lt ρ (fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              exact hx.elim (hρ x) (fun r ↦ r ▸ h1))
          · exact ih_eq ρ (fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              exact hx.elim (hρ x) (fun r ↦ r ▸ h2))
      | atom c =>
          intro ρ hρ
          rcases hbr ρ hρ with h1 | h2
          · rcases ih_lt ρ (fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              exact hx.elim (hρ x) (fun r ↦ r ▸ h1)) with ⟨ρ', hag, hh⟩
            exact ⟨ρ', fun v hv ↦ hag v (by simp [hv]), fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hh x (by simp [hx])
              · exact hh x (by simp)⟩
          · rcases ih_eq ρ (fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              exact hx.elim (hρ x) (fun r ↦ r ▸ h2)) with ⟨ρ', hag, hh⟩
            exact ⟨ρ', fun v hv ↦ hag v (by simp [hv]), fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hh x (by simp [hx])
              · exact hh x (by simp)⟩
  | @elim_trich Γ a b C htr _ _ ih_lt ih_le =>
      have hbr : ∀ ρ, (∀ x ∈ Γ, HoldsAlt ρ x) →
          HoldsAlt ρ (.lt b a) ∨ HoldsAlt ρ (.le a b) := fun ρ hρ ↦ by
        have h := hρ _ htr
        rcases lt_or_ge (evalAltTerm ρ b) (evalAltTerm ρ a) with hlt | hle
        · exact Or.inl ⟨h.2, h.1, hlt⟩
        · exact Or.inr ⟨h.1, h.2, hle⟩
      cases C with
      | falsum =>
          intro ρ hρ
          rcases hbr ρ hρ with h1 | h2
          · exact ih_lt ρ (fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              exact hx.elim (hρ x) (fun r ↦ r ▸ h1))
          · exact ih_le ρ (fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              exact hx.elim (hρ x) (fun r ↦ r ▸ h2))
      | atom c =>
          intro ρ hρ
          rcases hbr ρ hρ with h1 | h2
          · rcases ih_lt ρ (fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              exact hx.elim (hρ x) (fun r ↦ r ▸ h1)) with ⟨ρ', hag, hh⟩
            exact ⟨ρ', fun v hv ↦ hag v (by simp [hv]), fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hh x (by simp [hx])
              · exact hh x (by simp)⟩
          · rcases ih_le ρ (fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              exact hx.elim (hρ x) (fun r ↦ r ▸ h2)) with ⟨ρ', hag, hh⟩
            exact ⟨ρ', fun v hv ↦ hag v (by simp [hv]), fun x hx ↦ by
              rw [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hh x (by simp [hx])
              · exact hh x (by simp)⟩

/-- **Syntactic independence of `UD 8` (Appendix A2, `paper.md:621`)**: `UD 8`
(`typen [a] [] ⊢ le [a mnat] []`) is genuinely underivable from RA's 28 axioms in `natAxioms`,
because no axiom constrains the constant `mnat` (witnessed by interpreting `mnat` as `0` inside
the machine universe `{0, 1, 2}` at `a = 1`). -/
theorem ud8_not_derivable : ¬ Derives natAxioms ud8.premise ud8.conclusion := by
  intro hder
  have hval := derives_natAxioms_validAlt hder
  rcases hval (fun _ ↦ 1) (fun a ha ↦ by
    simp only [ud8, List.mem_singleton] at ha; subst ha; exact Nat.le_succ 1) with ⟨ρ', hag, hh⟩
  have h1 : ρ' 1 = 1 := hag 1 (by decide)
  have hle := hh (.le (.var 1) (.cst .mnat)) (by simp)
  rw [HoldsAlt] at hle
  simp only [evalAltTerm, h1] at hle
  omega

end Papers.arxiv_2405_16613
