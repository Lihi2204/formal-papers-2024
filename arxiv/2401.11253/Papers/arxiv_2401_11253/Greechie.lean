module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Girth
import Mathlib.Tactic.Linarith

/-!
# Greechie Hypergraphs, Quantum Event Logics, and Probability States

This module formalizes the basic event structures and quantum probability states from Section 3 of
Mirko Navara and Jan Ševic, *"Maximum Likelihood Estimators of Quantum Probabilities"*
(`arXiv:2401.11253v1`):

1. **Outcome hypergraphs and linear Greechie conditions**: finite non-empty outcome hypergraphs
   covered by non-empty operations (`IsOutcomeHypergraph`), the block difference condition `(G1)`
   (`HasBlockDiffTwo`), and the linear Greechie diagram conditions `(G1)` + `(G2)` with Berge
   girth at least `4` for orthomodular posets (`IsLinearGreechieOMP`) and at least `5` for
   orthomodular lattices (`IsLinearGreechieOML`).
2. **Quantum probability assignments and states**: real-valued probability assignments on
   outcome hypergraphs (`IsProb`, `ProbState`) and finitely additive probability states on
   orthoposets and orthomodular posets (`OrthoposetProbState`).
3. **Orthomodular shared-complement identities**: the event equality $a \lor c = e^c = b \lor d$
   for intersecting three-outcome operations in an orthomodular poset, together with its
   probabilistic consequences.
4. **Classical and single-outcome models**: single-operation classical hypergraphs
   (`classicalHypergraph`), the single-outcome Greechie diagram $(\{e\}, \{\{e\}\})$
   (`singleOutcome`), and uniqueness of probability states on `Bool` (Remark 1).

## Main declarations

- `IsOutcomeHypergraph`, `HasBlockDiffTwo`, `IsLinearGreechieOMP`, `IsLinearGreechieOML`:
  outcome hypergraph and linear Greechie diagram predicates.
- `IsProb`, `ProbState`, `OrthoposetProbState`: quantum probability assignments and bundled states
  on hypergraphs and orthoposets.
- `orthJoin_eq_compl_of_isLUB_triple_top`, `orthJoin_eq_orthJoin_of_shared_top_triple`:
  orthomodular shared-complement identity $a \lor c = e^c = b \lor d$.
- `classicalHypergraph`, `singleOutcome`, `isLinearGreechieOML_singleOutcome`,
  `existsUnique_orthoposetProbState_bool`: classical and two-element Boolean models.

## Source correspondence

- Section 3 (`\label{sum}`, `(G1)`, `(G2)`, lines 178–286): `IsOutcomeHypergraph`,
  `HasBlockDiffTwo`, `IsLinearGreechieOMP`, `IsLinearGreechieOML`, `IsProb`, `ProbState`,
  `OrthoposetProbState`, `orthJoin_eq_compl_of_isLUB_triple_top`,
  `orthJoin_eq_orthJoin_of_shared_top_triple`.
- Section 3, Remark 1 (`\label{rem:single}`, lines 287–289): `singleOutcome`,
  `isLinearGreechieOML_singleOutcome`, `existsUnique_orthoposetProbState_bool`.
- Section 4 (`(A, {A})`, line 346): `classicalHypergraph`, `isOutcomeHypergraph_classical`.

## Formalization Notes

None in the definitions and results of this module; see `Papers/arxiv_2401_11253/README.md`
(`## Formalization Notes`) for statement discrepancies in later sections.
-/

public section

/-- An *orthoposet* (orthocomplemented poset): a bounded partial order with an order-reversing
involution `ᶜ` such that `x ∨ xᶜ = ⊤` and `x ∧ xᶜ = ⊥`. -/
class Orthoposet (P : Type*) extends PartialOrder P, BoundedOrder P, Compl P where
  /-- Orthocomplementation is an involution. -/
  compl_compl : ∀ x : P, xᶜᶜ = x
  /-- Orthocomplementation is antitone. -/
  compl_anti : ∀ {x y : P}, x ≤ y → yᶜ ≤ xᶜ
  /-- The least upper bound of `{x, xᶜ}` is `⊤`. -/
  isLUB_compl : ∀ x : P, IsLUB ({x, xᶜ} : Set P) ⊤
  /-- The greatest lower bound of `{x, xᶜ}` is `⊥`. -/
  isGLB_compl : ∀ x : P, IsGLB ({x, xᶜ} : Set P) ⊥

namespace Orthoposet

variable {P : Type*} [Orthoposet P]

/-- Orthocomplement of `⊤` is `⊥`. -/
theorem compl_top : (⊤ : P)ᶜ = ⊥ :=
  le_antisymm ((isGLB_compl (⊤ : P)).2 (by
    rintro u (rfl | rfl)
    · exact le_top
    · exact le_rfl)) bot_le

/-- Orthocomplement of `⊥` is `⊤`. -/
theorem compl_bot : (⊥ : P)ᶜ = ⊤ := by
  rw [← compl_top (P := P), compl_compl]

/-- Orthogonality relation `x ⊥ y` in an orthoposet, defined as `x ≤ yᶜ`. -/
@[expose] def Orthogonal (x y : P) : Prop := x ≤ yᶜ

/-- Definitional characterization of `Orthoposet.Orthogonal`. -/
theorem orthogonal_iff (x y : P) : Orthogonal x y ↔ x ≤ yᶜ := Iff.rfl

/-- Orthogonality is symmetric. -/
theorem Orthogonal.symm {x y : P} (h : Orthogonal x y) : Orthogonal y x := by
  rw [orthogonal_iff, ← compl_compl y]
  exact compl_anti h

instance instSymmOrthogonal : Std.Symm (Orthogonal (P := P)) := ⟨fun _ _ h ↦ h.symm⟩

/-- Every element is orthogonal to its orthocomplement. -/
theorem orthogonal_self_compl (x : P) : Orthogonal x xᶜ := by
  rw [orthogonal_iff, compl_compl]

/-- A least upper bound of elements orthogonal to `a` is orthogonal to `a`. -/
theorem orthogonal_of_isLUB_of_forall_orthogonal {s : Set P} {z a : P} (hz : IsLUB s z)
    (h : ∀ x ∈ s, Orthogonal x a) : Orthogonal z a :=
  hz.2 fun x hx ↦ h x hx

end Orthoposet

/-- An *orthomodular poset*: an orthoposet in which orthogonal pairs have least upper bounds and
every comparable pair `x ≤ y` admits an orthogonal complement `d` of `x` in `y`. -/
class OrthomodularPoset (P : Type*) extends Orthoposet P where
  /-- Every orthogonal pair has a least upper bound. -/
  exists_isLUB_of_orthogonal :
    ∀ {x y : P}, Orthoposet.Orthogonal x y → ∃ z : P, IsLUB ({x, y} : Set P) z
  /-- Orthomodular law: if `x ≤ y`, there is `d` orthogonal to `x` with `IsLUB {x, d} y`. -/
  orthomodular_exists :
    ∀ {x y : P}, x ≤ y → ∃ d : P, Orthoposet.Orthogonal x d ∧ IsLUB ({x, d} : Set P) y

namespace OrthomodularPoset

open Orthoposet

variable {P : Type*} [OrthomodularPoset P]

/-- Least upper bound of an orthogonal pair in an orthomodular poset. -/
noncomputable def orthJoin {x y : P} (h : Orthogonal x y) : P :=
  Classical.choose (exists_isLUB_of_orthogonal h)

/-- `orthJoin h` is the least upper bound of `{x, y}`. -/
theorem isLUB_orthJoin {x y : P} (h : Orthogonal x y) : IsLUB ({x, y} : Set P) (orthJoin h) :=
  Classical.choose_spec (exists_isLUB_of_orthogonal h)

/-- Left injection into `orthJoin`. -/
theorem le_orthJoin_left {x y : P} (h : Orthogonal x y) : x ≤ orthJoin h :=
  (isLUB_orthJoin h).1 (Set.mem_insert x _)

/-- Right injection into `orthJoin`. -/
theorem le_orthJoin_right {x y : P} (h : Orthogonal x y) : y ≤ orthJoin h :=
  (isLUB_orthJoin h).1 (Set.mem_insert_of_mem x rfl)

/-- Universal property of `orthJoin`. -/
theorem orthJoin_le {x y z : P} (h : Orthogonal x y) (hx : x ≤ z) (hy : y ≤ z) :
    orthJoin h ≤ z :=
  (isLUB_orthJoin h).2 (by
    rintro u (rfl | rfl)
    · exact hx
    · exact hy)

/-- Relative orthogonal difference `d` with `x ⊥ d` and `IsLUB {x, d} y` for `x ≤ y`. -/
noncomputable def orthDiff {x y : P} (h : x ≤ y) : P :=
  Classical.choose (orthomodular_exists h)

/-- `x` is orthogonal to `orthDiff h`. -/
theorem orthogonal_orthDiff {x y : P} (h : x ≤ y) : Orthogonal x (orthDiff h) :=
  (Classical.choose_spec (orthomodular_exists h)).1

/-- `y` is the least upper bound of `{x, orthDiff h}`. -/
theorem isLUB_orthDiff {x y : P} (h : x ≤ y) : IsLUB ({x, orthDiff h} : Set P) y :=
  (Classical.choose_spec (orthomodular_exists h)).2

/-- If `x ≤ y` and `IsLUB {x, yᶜ} ⊤`, then `x = y`. -/
theorem eq_of_le_of_isLUB_compl_top {x y : P} (hxy : x ≤ y) (htop : IsLUB ({x, yᶜ} : Set P) ⊤) :
    x = y := by
  obtain ⟨d, hxd, hlub⟩ := orthomodular_exists hxy
  have hdy : d ≤ y := hlub.1 (Set.mem_insert_of_mem x rfl)
  have hdc : dᶜ = ⊤ := top_unique <| htop.2 <| by
    rintro u (rfl | rfl)
    · exact hxd
    · exact Orthoposet.compl_anti hdy
  have hd : d = ⊥ := by rw [← Orthoposet.compl_compl d, hdc, Orthoposet.compl_top]
  refine le_antisymm hxy (hlub.2 ?_)
  rintro u (rfl | rfl)
  · exact le_rfl
  · rw [hd]; exact bot_le

/-- Every finite pairwise orthogonal set in an orthomodular poset has a least upper bound. -/
theorem exists_isLUB_finset_of_pairwise_orthogonal (t : Finset P)
    (ht : (t : Set P).Pairwise Orthogonal) : ∃ z : P, IsLUB (t : Set P) z := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨⊥, by rw [Finset.coe_empty]; exact isLUB_empty⟩
  | insert a r har ih =>
    rw [Finset.coe_insert, Set.pairwise_insert_of_symm] at ht
    obtain ⟨z, hz⟩ := ih ht.1
    have haz : Orthogonal a z :=
      (orthogonal_of_isLUB_of_forall_orthogonal hz
        fun x hx ↦ (ht.2 x hx fun hxa ↦ har (hxa ▸ hx)).symm).symm
    refine ⟨orthJoin haz, ?_⟩
    rw [Finset.coe_insert]
    refine ⟨?_, fun u hu ↦ orthJoin_le haz (hu (Set.mem_insert a _))
      (hz.2 fun x hx ↦ hu (Set.mem_insert_of_mem a hx))⟩
    rintro x (rfl | hx)
    · exact le_orthJoin_left haz
    · exact (hz.1 hx).trans (le_orthJoin_right haz)

/-- Least upper bound of a finite pairwise orthogonal set in an orthomodular poset. -/
noncomputable def finsetOrthJoin (t : Finset P) (ht : (t : Set P).Pairwise Orthogonal) : P :=
  Classical.choose (exists_isLUB_finset_of_pairwise_orthogonal t ht)

/-- `finsetOrthJoin t ht` is the least upper bound of `t`. -/
theorem isLUB_finsetOrthJoin {t : Finset P} (ht : (t : Set P).Pairwise Orthogonal) :
    IsLUB (t : Set P) (finsetOrthJoin t ht) :=
  Classical.choose_spec (exists_isLUB_finset_of_pairwise_orthogonal t ht)

/-- Membership lower bound for `finsetOrthJoin`. -/
theorem le_finsetOrthJoin {t : Finset P} (ht : (t : Set P).Pairwise Orthogonal) {x : P}
    (hx : x ∈ (t : Set P)) : x ≤ finsetOrthJoin t ht :=
  (isLUB_finsetOrthJoin ht).1 hx

end OrthomodularPoset

/-- Orthoposet instance on the two-element Boolean algebra `Bool`. -/
instance instOrthoposetBool : Orthoposet Bool where
  compl_compl x := by cases x <;> rfl
  compl_anti {x y} h := by cases x <;> cases y <;> simp_all
  isLUB_compl x := by
    refine ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
    cases x <;> cases u
    · exact hu (Set.mem_insert_of_mem false rfl)
    · exact le_rfl
    · exact hu (Set.mem_insert true _)
    · exact le_rfl
  isGLB_compl x := by
    refine ⟨fun _ _ ↦ bot_le, fun u hu ↦ ?_⟩
    cases x <;> cases u
    · exact le_rfl
    · exact hu (Set.mem_insert false _)
    · exact le_rfl
    · exact hu (Set.mem_insert_of_mem true rfl)

/-- Orthomodular poset instance on `Bool`. -/
instance instOrthomodularPosetBool : OrthomodularPoset Bool where
  exists_isLUB_of_orthogonal {x y} _ := ⟨x ⊔ y, isLUB_pair⟩
  orthomodular_exists {x y} hxy := by
    cases x <;> cases y
    · exact ⟨false, (Orthoposet.orthogonal_iff _ _).mpr (by decide), isLUB_pair⟩
    · exact ⟨true, (Orthoposet.orthogonal_iff _ _).mpr (by decide), isLUB_pair⟩
    · exact absurd hxy (by decide)
    · exact ⟨false, (Orthoposet.orthogonal_iff _ _).mpr (by decide), isLUB_pair⟩

/-- Direct product of orthoposets. -/
instance Prod.instOrthoposet {P Q : Type*} [Orthoposet P] [Orthoposet Q] :
    Orthoposet (P × Q) where
  compl x := (x.1ᶜ, x.2ᶜ)
  compl_compl x := Prod.ext (Orthoposet.compl_compl x.1) (Orthoposet.compl_compl x.2)
  compl_anti h := ⟨Orthoposet.compl_anti h.1, Orthoposet.compl_anti h.2⟩
  isLUB_compl x := by
    refine ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
    exact ⟨(Orthoposet.isLUB_compl x.1).2 (by
        rintro a (rfl | rfl)
        · exact (hu (Set.mem_insert x _)).1
        · exact (hu (Set.mem_insert_of_mem x rfl)).1),
      (Orthoposet.isLUB_compl x.2).2 (by
        rintro b (rfl | rfl)
        · exact (hu (Set.mem_insert x _)).2
        · exact (hu (Set.mem_insert_of_mem x rfl)).2)⟩
  isGLB_compl x := by
    refine ⟨fun _ _ ↦ bot_le, fun u hu ↦ ?_⟩
    exact ⟨(Orthoposet.isGLB_compl x.1).2 (by
        rintro a (rfl | rfl)
        · exact (hu (Set.mem_insert x _)).1
        · exact (hu (Set.mem_insert_of_mem x rfl)).1),
      (Orthoposet.isGLB_compl x.2).2 (by
        rintro b (rfl | rfl)
        · exact (hu (Set.mem_insert x _)).2
        · exact (hu (Set.mem_insert_of_mem x rfl)).2)⟩

/-- Coordinatewise characterization of orthogonality in a product orthoposet. -/
theorem Prod.orthogonal_iff {P Q : Type*} [Orthoposet P] [Orthoposet Q] {x y : P × Q} :
    Orthoposet.Orthogonal x y ↔ Orthoposet.Orthogonal x.1 y.1 ∧ Orthoposet.Orthogonal x.2 y.2 :=
  Iff.rfl

/-- Direct product of orthomodular posets. -/
instance Prod.instOrthomodularPoset {P Q : Type*} [OrthomodularPoset P]
    [OrthomodularPoset Q] : OrthomodularPoset (P × Q) where
  exists_isLUB_of_orthogonal {x y} h := by
    obtain ⟨z₁, hz₁⟩ := OrthomodularPoset.exists_isLUB_of_orthogonal h.1
    obtain ⟨z₂, hz₂⟩ := OrthomodularPoset.exists_isLUB_of_orthogonal h.2
    refine ⟨(z₁, z₂), ?_, fun u hu ↦ ⟨hz₁.2 ?_, hz₂.2 ?_⟩⟩
    · rintro u (hu | hu)
      · rw [hu]; exact ⟨hz₁.1 (Set.mem_insert x.1 _), hz₂.1 (Set.mem_insert x.2 _)⟩
      · rw [Set.mem_singleton_iff.mp hu]
        exact ⟨hz₁.1 (Set.mem_insert_of_mem x.1 rfl), hz₂.1 (Set.mem_insert_of_mem x.2 rfl)⟩
    · rintro a (rfl | rfl)
      · exact (hu (Set.mem_insert x _)).1
      · exact (hu (Set.mem_insert_of_mem x rfl)).1
    · rintro b (rfl | rfl)
      · exact (hu (Set.mem_insert x _)).2
      · exact (hu (Set.mem_insert_of_mem x rfl)).2
  orthomodular_exists {x y} h := by
    obtain ⟨d₁, hd₁, hlub₁⟩ := OrthomodularPoset.orthomodular_exists h.1
    obtain ⟨d₂, hd₂, hlub₂⟩ := OrthomodularPoset.orthomodular_exists h.2
    refine ⟨(d₁, d₂), ⟨hd₁, hd₂⟩, ?_, fun u hu ↦ ⟨hlub₁.2 ?_, hlub₂.2 ?_⟩⟩
    · rintro u (hu | hu)
      · rw [hu]; exact ⟨hlub₁.1 (Set.mem_insert x.1 _), hlub₂.1 (Set.mem_insert x.2 _)⟩
      · rw [Set.mem_singleton_iff.mp hu]
        exact ⟨hlub₁.1 (Set.mem_insert_of_mem x.1 rfl), hlub₂.1 (Set.mem_insert_of_mem x.2 rfl)⟩
    · rintro a (rfl | rfl)
      · exact (hu (Set.mem_insert x _)).1
      · exact (hu (Set.mem_insert_of_mem x rfl)).1
    · rintro b (rfl | rfl)
      · exact (hu (Set.mem_insert x _)).2
      · exact (hu (Set.mem_insert_of_mem x rfl)).2

/-- Height-2 modular lattice `M_ι` with bottom `bot`, atoms `atom i`, and top `top`. -/
inductive ModularM (ι : Type*)
  /-- Least element. -/
  | bot
  /-- Atom indexed by `i : ι`. -/
  | atom (i : ι)
  /-- Greatest element. -/
  | top
  deriving DecidableEq

namespace ModularM

instance instPartialOrder {ι : Type*} : PartialOrder (ModularM ι) where
  le x y := x = .bot ∨ y = .top ∨ x = y
  le_refl x := Or.inr (Or.inr rfl)
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hyz with h | rfl | rfl
      · nomatch h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · exact hyz
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl | rfl
    · rcases hyx with rfl | h | rfl
      · rfl
      · nomatch h
      · rfl
    · rcases hyx with h | rfl | rfl
      · nomatch h
      · rfl
      · rfl
    · rfl

/-- Characterization of `≤` in `ModularM ι`. -/
theorem le_def {ι : Type*} {x y : ModularM ι} : x ≤ y ↔ x = .bot ∨ y = .top ∨ x = y := Iff.rfl

instance instBoundedOrder {ι : Type*} : BoundedOrder (ModularM ι) where
  bot := .bot
  bot_le _ := Or.inl rfl
  top := .top
  le_top _ := Or.inr (Or.inl rfl)

instance instSemilatticeSup {ι : Type*} [DecidableEq ι] :
    SemilatticeSup (ModularM ι) where
  sup x y := match x, y with
    | .bot, y => y
    | x, .bot => x
    | .top, _ => .top
    | _, .top => .top
    | .atom i, .atom j => if i = j then .atom i else .top
  le_sup_left x y := by
    cases x <;> cases y
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · rename_i i j
      change ModularM.atom i ≤ if i = j then ModularM.atom i else ModularM.top
      split_ifs
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
  le_sup_right x y := by
    cases x <;> cases y
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · rename_i i j
      change ModularM.atom j ≤ if i = j then ModularM.atom i else ModularM.top
      split_ifs with h
      · subst h; exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
  sup_le x y z hxz hyz := by
    cases x <;> cases y
    · exact hyz
    · exact hyz
    · exact hyz
    · exact hxz
    · rename_i i j
      change (if i = j then ModularM.atom i else ModularM.top) ≤ z
      split_ifs with h
      · exact hxz
      · rcases le_def.mp hxz with h1 | h1 | h1
        · nomatch h1
        · exact Or.inr (Or.inl h1)
        · rcases le_def.mp hyz with h2 | h2 | h2
          · nomatch h2
          · exact Or.inr (Or.inl h2)
          · exact absurd (atom.inj (h1.trans h2.symm)) h
    · exact hyz
    · exact hxz
    · exact hxz
    · exact hxz

/-- Left bottom identity for join in `ModularM ι`. -/
theorem bot_sup {ι : Type*} [DecidableEq ι] (y : ModularM ι) : ModularM.bot ⊔ y = y := rfl

/-- Right bottom identity for join in `ModularM ι`. -/
theorem sup_bot {ι : Type*} [DecidableEq ι] (x : ModularM ι) : x ⊔ ModularM.bot = x := by
  cases x <;> rfl

/-- Join of distinct atoms in `ModularM ι` is `ModularM.top`. -/
theorem atom_sup_atom_of_ne {ι : Type*} [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    ModularM.atom i ⊔ ModularM.atom j = ModularM.top := by
  change (if i = j then ModularM.atom i else ModularM.top) = ModularM.top
  exact ite_eq_right h

/-- Paired orthocomplementation on `ModularM (α ⊕ α)` (`MO_{|α|}`). -/
instance instComplSum {α : Type*} : Compl (ModularM (α ⊕ α)) where
  compl
    | .bot => .top
    | .atom (.inl i) => .atom (.inr i)
    | .atom (.inr i) => .atom (.inl i)
    | .top => .bot

/-- Orthocomplement of `bot` in `ModularM (α ⊕ α)` is `top`. -/
theorem compl_bot_sum {α : Type*} : (ModularM.bot : ModularM (α ⊕ α))ᶜ = ModularM.top := rfl

/-- Orthocomplement of `atom (.inr i)` in `ModularM (α ⊕ α)` is `atom (.inl i)`. -/
theorem compl_atom_inr {α : Type*} (i : α) :
    (ModularM.atom (.inr i) : ModularM (α ⊕ α))ᶜ = ModularM.atom (.inl i) := rfl

/-- Orthoposet structure on `ModularM (α ⊕ α)`. -/
instance instOrthoposetSum {α : Type*} : Orthoposet (ModularM (α ⊕ α)) where
  compl_compl x := by rcases x with _ | (i | i) | _ <;> rfl
  compl_anti {x y} h := by
    rcases h with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  isLUB_compl x := by
    refine ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩
    rcases x with _ | (i | i) | _
    · exact hu (Set.mem_insert_of_mem _ rfl)
    · rcases le_def.mp (hu (Set.mem_insert _ _)) with h | h | h1
      · nomatch h
      · exact Or.inr (Or.inl h)
      · rcases le_def.mp (hu (Set.mem_insert_of_mem _ rfl)) with h | h | h2
        · nomatch h
        · exact Or.inr (Or.inl h)
        · exact absurd (atom.inj (h1.trans h2.symm)) Sum.inl_ne_inr
    · rcases le_def.mp (hu (Set.mem_insert _ _)) with h | h | h1
      · nomatch h
      · exact Or.inr (Or.inl h)
      · rcases le_def.mp (hu (Set.mem_insert_of_mem _ rfl)) with h | h | h2
        · nomatch h
        · exact Or.inr (Or.inl h)
        · exact absurd (atom.inj (h1.trans h2.symm)) Sum.inr_ne_inl
    · exact hu (Set.mem_insert _ _)
  isGLB_compl x := by
    refine ⟨fun _ _ ↦ bot_le, fun u hu ↦ ?_⟩
    rcases x with _ | (i | i) | _
    · exact hu (Set.mem_insert _ _)
    · rcases le_def.mp (hu (Set.mem_insert _ _)) with h | h | h1
      · exact Or.inl h
      · nomatch h
      · rcases le_def.mp (hu (Set.mem_insert_of_mem _ rfl)) with h | h | h2
        · exact Or.inl h
        · nomatch h
        · exact absurd (atom.inj (h1.symm.trans h2)) Sum.inl_ne_inr
    · rcases le_def.mp (hu (Set.mem_insert _ _)) with h | h | h1
      · exact Or.inl h
      · nomatch h
      · rcases le_def.mp (hu (Set.mem_insert_of_mem _ rfl)) with h | h | h2
        · exact Or.inl h
        · nomatch h
        · exact absurd (atom.inj (h1.symm.trans h2)) Sum.inr_ne_inl
    · exact hu (Set.mem_insert_of_mem _ rfl)

/-- Orthomodular poset structure on `ModularM (α ⊕ α)`. -/
instance instOrthomodularPosetSum {α : Type*} :
    OrthomodularPoset (ModularM (α ⊕ α)) where
  exists_isLUB_of_orthogonal {x y} _ := by
    classical
    exact ⟨x ⊔ y, isLUB_pair⟩
  orthomodular_exists {x y} h := by
    rcases h with rfl | rfl | rfl
    · refine ⟨y, Or.inl rfl, ?_, fun u hu ↦ hu (Set.mem_insert_of_mem _ rfl)⟩
      rintro u (rfl | rfl)
      · exact bot_le
      · exact le_rfl
    · exact ⟨xᶜ, Orthoposet.orthogonal_self_compl x, Orthoposet.isLUB_compl x⟩
    · refine ⟨.bot, Or.inr (Or.inl rfl), ?_, fun u hu ↦ hu (Set.mem_insert _ _)⟩
      rintro u (rfl | rfl)
      · exact le_rfl
      · exact bot_le

end ModularM

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph

section OutcomeHypergraphsAndGreechie

variable {α : Type*}

/-- A hypergraph `H` on `α` is a finite *outcome hypergraph* (Section 3, lines 180–204) if its
outcome set `V(H)` is finite and non-empty, every operation `B ∈ E(H)` is non-empty, and the
operations cover `V(H)` (`⋃₀ E(H) = V(H)`). -/
def IsOutcomeHypergraph (H : Hypergraph α) : Prop :=
  V(H).Finite ∧ V(H).Nonempty ∧ H.HasNonemptyEdges ∧ ⋃₀ E(H) = V(H)

/-- Definitional unfolding of `IsOutcomeHypergraph`. -/
lemma isOutcomeHypergraph_def (H : Hypergraph α) :
    IsOutcomeHypergraph H ↔
      V(H).Finite ∧ V(H).Nonempty ∧ H.HasNonemptyEdges ∧ ⋃₀ E(H) = V(H) := by
  rfl

@[simp, grind =]
theorem isOutcomeHypergraph_iff {H : Hypergraph α} :
    IsOutcomeHypergraph H ↔
      V(H).Finite ∧ V(H).Nonempty ∧ H.HasNonemptyEdges ∧ ⋃₀ E(H) = V(H) := by
  rfl

/-- The vertex set `V(H)` of an outcome hypergraph is finite. -/
theorem IsOutcomeHypergraph.vertexSet_finite {H : Hypergraph α} (hH : IsOutcomeHypergraph H) :
    V(H).Finite := hH.1

/-- The vertex set `V(H)` of an outcome hypergraph is non-empty. -/
theorem IsOutcomeHypergraph.vertexSet_nonempty {H : Hypergraph α} (hH : IsOutcomeHypergraph H) :
    V(H).Nonempty := hH.2.1

/-- Every operation `B ∈ E(H)` of an outcome hypergraph is non-empty. -/
theorem IsOutcomeHypergraph.hasNonemptyEdges {H : Hypergraph α} (hH : IsOutcomeHypergraph H) :
    H.HasNonemptyEdges := hH.2.2.1

/-- The operations of an outcome hypergraph cover its outcome set (`⋃₀ E(H) = V(H)`). -/
theorem IsOutcomeHypergraph.sUnion_edgeSet {H : Hypergraph α} (hH : IsOutcomeHypergraph H) :
    ⋃₀ E(H) = V(H) := hH.2.2.2

/-- Every operation `B ∈ E(H)` of an outcome hypergraph is non-empty. -/
theorem IsOutcomeHypergraph.nonempty_of_mem_edgeSet {H : Hypergraph α}
    (hH : IsOutcomeHypergraph H) {B : Set α} (hB : B ∈ E(H)) : B.Nonempty :=
  hH.hasNonemptyEdges B hB

/-- Every outcome `x ∈ V(H)` of an outcome hypergraph belongs to at least one operation
`B ∈ E(H)`. -/
theorem IsOutcomeHypergraph.exists_mem_edgeSet_of_mem_vertexSet {H : Hypergraph α}
    (hH : IsOutcomeHypergraph H) {x : α} (hx : x ∈ V(H)) : ∃ B ∈ E(H), x ∈ B := by
  rwa [← hH.sUnion_edgeSet, Set.mem_sUnion] at hx

/-- An outcome hypergraph has at least one operation (`E(H).Nonempty`). -/
theorem IsOutcomeHypergraph.edgeSet_nonempty {H : Hypergraph α} (hH : IsOutcomeHypergraph H) :
    E(H).Nonempty := by
  obtain ⟨x, hx⟩ := hH.vertexSet_nonempty
  obtain ⟨B, hB, -⟩ := hH.exists_mem_edgeSet_of_mem_vertexSet hx
  exact ⟨B, hB⟩

/-- The operation set `E(H)` of an outcome hypergraph is finite. -/
theorem IsOutcomeHypergraph.edgeSet_finite {H : Hypergraph α} (hH : IsOutcomeHypergraph H) :
    E(H).Finite :=
  H.finite_edgeSet_of_finite_vertexSet hH.vertexSet_finite

/-- Every operation `B ∈ E(H)` of an outcome hypergraph is finite. -/
theorem IsOutcomeHypergraph.finite_of_mem_edgeSet {H : Hypergraph α} (hH : IsOutcomeHypergraph H)
    {B : Set α} (hB : B ∈ E(H)) : B.Finite :=
  H.finite_of_mem_edgeSet hH.vertexSet_finite hB

/-- Condition `(G1)` (Section 3, line 277): for every pair of distinct operations
`B₁, B₂ ∈ E(H)` with `B₁ ≠ B₂`, the set difference `B₁ \ B₂` has cardinality at least `2`. -/
def HasBlockDiffTwo (H : Hypergraph α) : Prop :=
  ∀ ⦃B₁ : Set α⦄, B₁ ∈ E(H) → ∀ ⦃B₂ : Set α⦄, B₂ ∈ E(H) → B₁ ≠ B₂ → 2 ≤ (B₁ \ B₂).ncard

/-- Definitional unfolding of `HasBlockDiffTwo`. -/
lemma hasBlockDiffTwo_def (H : Hypergraph α) :
    HasBlockDiffTwo H ↔
      ∀ ⦃B₁ : Set α⦄, B₁ ∈ E(H) → ∀ ⦃B₂ : Set α⦄, B₂ ∈ E(H) → B₁ ≠ B₂ → 2 ≤ (B₁ \ B₂).ncard := by
  rfl

@[simp, grind =]
theorem hasBlockDiffTwo_iff {H : Hypergraph α} :
    HasBlockDiffTwo H ↔
      ∀ ⦃B₁ : Set α⦄, B₁ ∈ E(H) → ∀ ⦃B₂ : Set α⦄, B₂ ∈ E(H) → B₁ ≠ B₂ → 2 ≤ (B₁ \ B₂).ncard := by
  rfl

/-- A hypergraph `H` satisfies the *linear Greechie orthomodular poset* conditions
(Section 3, lines 275–283) if it is a finite outcome hypergraph in which every pair of distinct
operations shares at most one outcome (`H.IsLinear`), satisfies `(G1)` (`HasBlockDiffTwo H`), and
has Berge girth at least `4` (`(G2)` for orthomodular posets). -/
def IsLinearGreechieOMP (H : Hypergraph α) : Prop :=
  IsOutcomeHypergraph H ∧ H.IsLinear ∧ HasBlockDiffTwo H ∧ 4 ≤ H.egirth

/-- Definitional unfolding of `IsLinearGreechieOMP`. -/
lemma isLinearGreechieOMP_def (H : Hypergraph α) :
    IsLinearGreechieOMP H ↔
      IsOutcomeHypergraph H ∧ H.IsLinear ∧ HasBlockDiffTwo H ∧ 4 ≤ H.egirth := by
  rfl

@[simp, grind =]
theorem isLinearGreechieOMP_iff {H : Hypergraph α} :
    IsLinearGreechieOMP H ↔
      IsOutcomeHypergraph H ∧ H.IsLinear ∧ HasBlockDiffTwo H ∧ 4 ≤ H.egirth := by
  rfl

/-- Projection of `IsLinearGreechieOMP` to `IsOutcomeHypergraph`. -/
theorem IsLinearGreechieOMP.isOutcomeHypergraph {H : Hypergraph α} (h : IsLinearGreechieOMP H) :
    IsOutcomeHypergraph H := h.1

/-- Projection of `IsLinearGreechieOMP` to `H.IsLinear`. -/
theorem IsLinearGreechieOMP.isLinear {H : Hypergraph α} (h : IsLinearGreechieOMP H) :
    H.IsLinear := h.2.1

/-- Projection of `IsLinearGreechieOMP` to `HasBlockDiffTwo`. -/
theorem IsLinearGreechieOMP.hasBlockDiffTwo {H : Hypergraph α} (h : IsLinearGreechieOMP H) :
    HasBlockDiffTwo H := h.2.2.1

/-- Projection of `IsLinearGreechieOMP` to `4 ≤ H.egirth`. -/
theorem IsLinearGreechieOMP.four_le_egirth {H : Hypergraph α} (h : IsLinearGreechieOMP H) :
    4 ≤ H.egirth := h.2.2.2

/-- A hypergraph `H` satisfies the *linear Greechie orthomodular lattice* conditions
(Section 3, lines 275–283) if it is a finite outcome hypergraph in which every pair of distinct
operations shares at most one outcome (`H.IsLinear`), satisfies `(G1)` (`HasBlockDiffTwo H`), and
has Berge girth at least `5` (`(G2)` for orthomodular lattices). -/
def IsLinearGreechieOML (H : Hypergraph α) : Prop :=
  IsOutcomeHypergraph H ∧ H.IsLinear ∧ HasBlockDiffTwo H ∧ 5 ≤ H.egirth

/-- Definitional unfolding of `IsLinearGreechieOML`. -/
lemma isLinearGreechieOML_def (H : Hypergraph α) :
    IsLinearGreechieOML H ↔
      IsOutcomeHypergraph H ∧ H.IsLinear ∧ HasBlockDiffTwo H ∧ 5 ≤ H.egirth := by
  rfl

@[simp, grind =]
theorem isLinearGreechieOML_iff {H : Hypergraph α} :
    IsLinearGreechieOML H ↔
      IsOutcomeHypergraph H ∧ H.IsLinear ∧ HasBlockDiffTwo H ∧ 5 ≤ H.egirth := by
  rfl

/-- Projection of `IsLinearGreechieOML` to `IsOutcomeHypergraph`. -/
theorem IsLinearGreechieOML.isOutcomeHypergraph {H : Hypergraph α} (h : IsLinearGreechieOML H) :
    IsOutcomeHypergraph H := h.1

/-- Projection of `IsLinearGreechieOML` to `H.IsLinear`. -/
theorem IsLinearGreechieOML.isLinear {H : Hypergraph α} (h : IsLinearGreechieOML H) :
    H.IsLinear := h.2.1

/-- Projection of `IsLinearGreechieOML` to `HasBlockDiffTwo`. -/
theorem IsLinearGreechieOML.hasBlockDiffTwo {H : Hypergraph α} (h : IsLinearGreechieOML H) :
    HasBlockDiffTwo H := h.2.2.1

/-- Projection of `IsLinearGreechieOML` to `5 ≤ H.egirth`. -/
theorem IsLinearGreechieOML.five_le_egirth {H : Hypergraph α} (h : IsLinearGreechieOML H) :
    5 ≤ H.egirth := h.2.2.2

/-- Every linear Greechie orthomodular lattice diagram is a linear Greechie orthomodular poset
diagram (`5 ≤ H.egirth` implies `4 ≤ H.egirth`). -/
theorem IsLinearGreechieOML.isLinearGreechieOMP {H : Hypergraph α} (h : IsLinearGreechieOML H) :
    IsLinearGreechieOMP H :=
  ⟨h.1, h.2.1, h.2.2.1, le_trans (by decide : (4 : ℕ∞) ≤ 5) h.2.2.2⟩

end OutcomeHypergraphsAndGreechie

section ProbabilitiesOnHypergraphs

variable {α : Type*}

/-- A real evaluation `p : α → ℝ` is a *quantum probability assignment* on `H`
(Section 3, equation `(2)` / `\label{sum}`, line 250) if `p x ∈ [0, 1]` for every outcome
`x ∈ V(H)` and `∑ᶠ x ∈ B, p x = 1` for every operation `B ∈ E(H)`. -/
def IsProb (H : Hypergraph α) (p : α → ℝ) : Prop :=
  (∀ x ∈ V(H), p x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ B ∈ E(H), (∑ᶠ x ∈ B, p x) = 1

/-- Definitional unfolding of `IsProb`. -/
lemma isProb_def (H : Hypergraph α) (p : α → ℝ) :
    IsProb H p ↔ (∀ x ∈ V(H), p x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ B ∈ E(H), (∑ᶠ x ∈ B, p x) = 1 := by
  rfl

@[simp, grind =]
theorem isProb_iff {H : Hypergraph α} {p : α → ℝ} :
    IsProb H p ↔ (∀ x ∈ V(H), p x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ B ∈ E(H), (∑ᶠ x ∈ B, p x) = 1 := by
  rfl

/-- Under `IsProb H p`, every outcome `x ∈ V(H)` has probability in `[0, 1]`. -/
theorem IsProb.mem_Icc {H : Hypergraph α} {p : α → ℝ} (hp : IsProb H p) {x : α} (hx : x ∈ V(H)) :
    p x ∈ Set.Icc (0 : ℝ) 1 := hp.1 x hx

/-- Under `IsProb H p`, every outcome `x ∈ V(H)` has non-negative probability `0 ≤ p x`. -/
theorem IsProb.nonneg {H : Hypergraph α} {p : α → ℝ} (hp : IsProb H p) {x : α} (hx : x ∈ V(H)) :
    0 ≤ p x := (hp.1 x hx).1

/-- Under `IsProb H p`, every outcome `x ∈ V(H)` has probability at most `1` (`p x ≤ 1`). -/
theorem IsProb.le_one {H : Hypergraph α} {p : α → ℝ} (hp : IsProb H p) {x : α} (hx : x ∈ V(H)) :
    p x ≤ 1 := (hp.1 x hx).2

/-- Under `IsProb H p`, the probabilities of outcomes in any operation `B ∈ E(H)` sum to `1`. -/
theorem IsProb.finsum_eq_one {H : Hypergraph α} {p : α → ℝ} (hp : IsProb H p) {B : Set α}
    (hB : B ∈ E(H)) : (∑ᶠ x ∈ B, p x) = 1 := hp.2 B hB

/-- Under `IsProb H p`, the `Finset.sum` of `p` over any finite operation `B ∈ E(H)` equals `1`. -/
theorem IsProb.sum_toFinset_eq_one {H : Hypergraph α} {p : α → ℝ} (hp : IsProb H p) {B : Set α}
    (hB : B ∈ E(H)) (hBf : B.Finite) : ∑ x ∈ hBf.toFinset, p x = 1 := by
  rw [← finsum_mem_eq_finite_toFinset_sum p hBf]
  exact hp.2 B hB

/-- `IsProb H` depends only on the values of `p` on `V(H)`. -/
theorem IsProb.congr {H : Hypergraph α} {p q : α → ℝ} (hpq : Set.EqOn p q V(H)) :
    IsProb H p ↔ IsProb H q := by
  refine and_congr ⟨fun h x hx ↦ hpq hx ▸ h x hx, fun h x hx ↦ hpq hx ▸ h x hx⟩
    (forall₂_congr fun B hB ↦ ?_)
  rw [finsum_mem_congr rfl fun x hx ↦ hpq (H.mem_vertexSet_of_mem_edgeSet hB hx)]

/-- Finset-sum characterization of `IsProb H p` when `V(H)` is finite. -/
theorem isProb_iff_sum_toFinset {H : Hypergraph α} (hV : V(H).Finite) {p : α → ℝ} :
    IsProb H p ↔
      (∀ x ∈ V(H), p x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ B (hB : B ∈ E(H)), ∑ x ∈ (H.finite_of_mem_edgeSet hV hB).toFinset, p x = 1 := by
  rw [isProb_iff]
  refine and_congr_right' (forall_congr' fun B ↦
    ⟨fun h hB ↦ by
      rw [← finsum_mem_eq_finite_toFinset_sum p (H.finite_of_mem_edgeSet hV hB)]; exact h hB,
     fun h hB ↦ by
      rw [finsum_mem_eq_finite_toFinset_sum p (H.finite_of_mem_edgeSet hV hB)]; exact h hB⟩)

/-- A bundled *probability state* $p : A \to [0, 1]$ on the outcome set `V(H)` of a hypergraph `H`
(Section 3, line 247, equation `(2)` / `\label{sum}`). -/
structure ProbState (H : Hypergraph α) where
  /-- Underlying probability map on the outcome subtype `V(H)`. -/
  toFun : V(H) → ℝ
  /-- Every outcome `x : V(H)` has probability in `[0, 1]`. -/
  mem_Icc' : ∀ x : V(H), toFun x ∈ Set.Icc (0 : ℝ) 1
  /-- For every operation `B ∈ E(H)`, the probabilities of outcomes in `B` sum to `1`. -/
  finsum_preimage_eq_one' : ∀ B ∈ E(H), (∑ᶠ x ∈ Subtype.val ⁻¹' B, toFun x) = 1

namespace ProbState

variable {H : Hypergraph α}

/-- `FunLike` coercion from `ProbState H` to functions `V(H) → ℝ`. -/
instance instFunLike : FunLike (ProbState H) V(H) ℝ where
  coe := toFun
  coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr

@[ext]
theorem ext {s₁ s₂ : ProbState H} (h : ∀ x : V(H), s₁ x = s₂ x) : s₁ = s₂ :=
  DFunLike.ext s₁ s₂ h

/-- Every outcome `x : V(H)` receives a probability in `[0, 1]`. -/
theorem mem_Icc (s : ProbState H) (x : V(H)) : s x ∈ Set.Icc (0 : ℝ) 1 := s.mem_Icc' x

/-- Every outcome `x : V(H)` receives a non-negative probability `0 ≤ s x`. -/
theorem apply_nonneg (s : ProbState H) (x : V(H)) : 0 ≤ s x := (s.mem_Icc x).1

/-- Every outcome `x : V(H)` receives a probability at most `1` (`s x ≤ 1`). -/
theorem apply_le_one (s : ProbState H) (x : V(H)) : s x ≤ 1 := (s.mem_Icc x).2

/-- For every operation `B ∈ E(H)`, the finite sum of `s` over `Subtype.val ⁻¹' B` equals `1`. -/
theorem finsum_preimage_eq_one (s : ProbState H) {B : Set α} (hB : B ∈ E(H)) :
    (∑ᶠ x ∈ Subtype.val ⁻¹' B, s x) = 1 := s.finsum_preimage_eq_one' B hB

/-- Zero-extension of a probability state `s : ProbState H` from `V(H)` to the ambient type `α`. -/
noncomputable def extend (s : ProbState H) (x : α) : ℝ :=
  have := Classical.propDecidable (x ∈ V(H))
  if hx : x ∈ V(H) then s ⟨x, hx⟩ else 0

/-- Definitional unfolding of `ProbState.extend`. -/
lemma extend_def (s : ProbState H) (x : α) :
    s.extend x =
      (have := Classical.propDecidable (x ∈ V(H)); if hx : x ∈ V(H) then s ⟨x, hx⟩ else 0) := by
  rfl

@[simp, grind =]
theorem extend_of_mem (s : ProbState H) {x : α} (hx : x ∈ V(H)) :
    s.extend x = s ⟨x, hx⟩ := by
  classical
  simp [extend_def, hx]

/-- Evaluation of `s.extend` on a subtype element `v : V(H)` recovers `s v`. -/
@[grind =]
theorem extend_coe (s : ProbState H) (v : V(H)) :
    s.extend (v : α) = s v := s.extend_of_mem v.2

@[simp, grind =]
theorem extend_of_notMem (s : ProbState H) {x : α} (hx : x ∉ V(H)) :
    s.extend x = 0 := by
  classical
  simp [extend_def, hx]

private lemma image_coe_preimage_eq_of_subset {B : Set α} (hB : B ⊆ V(H)) :
    Subtype.val '' (Subtype.val ⁻¹' B : Set V(H)) = B := by
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_self_of_subset_left hB]

/-- For any function `p : α → ℝ` and any subset `B ⊆ V(H)`, the `finsum` of `p` over `B` equals the
`finsum` of `fun v : V(H) ↦ p v` over `Subtype.val ⁻¹' B`. -/
theorem finsum_preimage_coe_eq {p : α → ℝ} {B : Set α} (hB : B ⊆ V(H)) :
    (∑ᶠ v ∈ (Subtype.val ⁻¹' B : Set V(H)), p (v : α)) = ∑ᶠ x ∈ B, p x := by
  have himg := finsum_mem_image (f := p) (s := (Subtype.val ⁻¹' B : Set V(H)))
    Subtype.coe_injective.injOn
  rwa [image_coe_preimage_eq_of_subset hB, eq_comm] at himg

/-- The zero-extension `s.extend` of any state `s : ProbState H` satisfies `IsProb H s.extend`. -/
theorem isProb_extend (s : ProbState H) : IsProb H s.extend := by
  refine ⟨fun x hx ↦ by rw [s.extend_of_mem hx]; exact s.mem_Icc ⟨x, hx⟩, fun B hB ↦ ?_⟩
  rw [← finsum_preimage_coe_eq (H.subset_vertexSet_of_mem_edgeSet hB)]
  simp only [s.extend_coe]
  exact s.finsum_preimage_eq_one hB

/-- Restriction of a probability assignment `p : α → ℝ` satisfying `IsProb H p` to a bundled state
`ProbState H` on `V(H)`. -/
def ofIsProb {p : α → ℝ} (hp : IsProb H p) : ProbState H where
  toFun v := p v
  mem_Icc' v := hp.mem_Icc v.2
  finsum_preimage_eq_one' B hB := by
    rw [finsum_preimage_coe_eq (H.subset_vertexSet_of_mem_edgeSet hB)]
    exact hp.finsum_eq_one hB

@[simp, grind =]
theorem ofIsProb_apply {p : α → ℝ} (hp : IsProb H p) (v : V(H)) :
    ofIsProb hp v = p v := by rfl

/-- The zero-extension of `ProbState.ofIsProb hp` agrees with `p` on `V(H)`. -/
theorem eqOn_extend_ofIsProb {p : α → ℝ} (hp : IsProb H p) :
    Set.EqOn (ofIsProb hp).extend p V(H) :=
  fun _ hx ↦ by rw [extend_of_mem _ hx, ofIsProb_apply]

@[simp]
theorem ofIsProb_isProb_extend (s : ProbState H) :
    ofIsProb s.isProb_extend = s := by ext v; simp

end ProbState

end ProbabilitiesOnHypergraphs

section OrthoposetStatesAndIdentities

open Orthoposet OrthomodularPoset

/-- A real-valued *quantum probability state* on an orthoposet `P` (Section 3, lines 244–269):
a map `s : P → ℝ` with `s x ≥ 0`, `s ⊤ = 1`, and finite additivity `s z = s x + s y` whenever
`x ⊥ y` and `z` is a least upper bound of `{x, y}`. -/
structure OrthoposetProbState (P : Type*) [Orthoposet P] where
  /-- Underlying real-valued evaluation of a quantum probability state. -/
  toFun : P → ℝ
  /-- Every event receives a non-negative probability. -/
  apply_nonneg' : ∀ x : P, 0 ≤ toFun x
  /-- The top (certain) event `⊤` has probability `1`. -/
  map_top' : toFun ⊤ = 1
  /-- Additivity across least upper bounds of orthogonal event pairs. -/
  map_orthogonal_isLUB' :
    ∀ {x y z : P}, Orthogonal x y → IsLUB {x, y} z → toFun z = toFun x + toFun y

namespace OrthoposetProbState

section GeneralOrthoposet

variable {P : Type*} [Orthoposet P]

/-- `FunLike` coercion from `OrthoposetProbState P` to functions `P → ℝ`. -/
instance instFunLike : FunLike (OrthoposetProbState P) P ℝ where
  coe := toFun
  coe_injective s₁ s₂ h := by cases s₁; cases s₂; congr

@[ext]
theorem ext {s₁ s₂ : OrthoposetProbState P} (h : ∀ x : P, s₁ x = s₂ x) : s₁ = s₂ :=
  DFunLike.ext s₁ s₂ h

@[simp, grind =]
theorem map_top (s : OrthoposetProbState P) : s ⊤ = 1 := s.map_top'

/-- Every event `x : P` has non-negative probability `0 ≤ s x`. -/
theorem apply_nonneg (s : OrthoposetProbState P) (x : P) : 0 ≤ s x := s.apply_nonneg' x

/-- Additivity of a probability state across least upper bounds of orthogonal pairs. -/
theorem map_orthogonal_isLUB (s : OrthoposetProbState P) {x y z : P} (hxy : Orthogonal x y)
    (hz : IsLUB {x, y} z) : s z = s x + s y :=
  s.map_orthogonal_isLUB' hxy hz

/-- Partition of unity across an event and its orthocomplement: `s x + s xᶜ = 1`. -/
theorem apply_add_compl (s : OrthoposetProbState P) (x : P) : s x + s xᶜ = 1 := by
  have htop := s.map_orthogonal_isLUB (orthogonal_self_compl x) (isLUB_compl x)
  rw [s.map_top] at htop
  exact htop.symm

/-- Probability of an orthocomplement (negation): `s xᶜ = 1 - s x` (Section 3, line 254). -/
@[simp, grind =]
theorem map_compl (s : OrthoposetProbState P) (x : P) : s xᶜ = 1 - s x :=
  eq_sub_of_add_eq' (s.apply_add_compl x)

@[simp, grind =]
theorem map_bot (s : OrthoposetProbState P) : s ⊥ = 0 := by
  rw [← _root_.Orthoposet.compl_top, s.map_compl, s.map_top, sub_self]

/-- Every event `x : P` has probability at most `1` (`s x ≤ 1`). -/
theorem apply_le_one (s : OrthoposetProbState P) (x : P) : s x ≤ 1 := by
  linarith [s.apply_add_compl x, s.apply_nonneg xᶜ]

/-- Every event `x : P` has probability in `Set.Icc 0 1`. -/
theorem mem_Icc (s : OrthoposetProbState P) (x : P) : s x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨s.apply_nonneg x, s.apply_le_one x⟩

end GeneralOrthoposet

section OrthomodularPoset

variable {P : Type*} [OrthomodularPoset P]

/-- Every probability state on an orthomodular poset is monotone (`x ≤ y → s x ≤ s y`). -/
theorem mono (s : OrthoposetProbState P) : Monotone s := by
  intro x y hxy
  obtain ⟨d, hxd, hlub⟩ := OrthomodularPoset.orthomodular_exists hxy
  linarith [s.map_orthogonal_isLUB hxd hlub, s.apply_nonneg d]

/-- On an orthomodular poset, a probability state is additive on orthogonal joins `orthJoin`. -/
@[simp, grind =]
theorem map_orthJoin (s : OrthoposetProbState P) {x y : P} (h : Orthogonal x y) :
    s (orthJoin h) = s x + s y :=
  s.map_orthogonal_isLUB h (isLUB_orthJoin h)

/-- On an orthomodular poset, the sum of probabilities of two orthogonal events is at most `1`. -/
theorem apply_add_le_one_of_orthogonal (s : OrthoposetProbState P) {x y : P}
    (h : Orthogonal x y) : s x + s y ≤ 1 := by
  rw [← s.map_orthJoin h]
  exact s.apply_le_one _

/-- On an orthomodular poset, a probability state maps the relative orthogonal difference
`orthDiff h` (`h : x ≤ y`) to `s y - s x`. -/
@[simp, grind =]
theorem map_orthDiff (s : OrthoposetProbState P) {x y : P} (h : x ≤ y) :
    s (orthDiff h) = s y - s x := by
  linarith [s.map_orthogonal_isLUB (orthogonal_orthDiff h) (isLUB_orthDiff h)]

/-- Finite pairwise-orthogonal additivity `s z = ∑ x ∈ t, s x` of a probability state on an
orthomodular poset. -/
theorem map_finset_pairwise_orthogonal_isLUB (s : OrthoposetProbState P) {t : Finset P} {z : P}
    (ht : (t : Set P).Pairwise Orthogonal) (hz : IsLUB (t : Set P) z) :
    s z = ∑ x ∈ t, s x := by
  classical
  induction t using Finset.induction_on generalizing z with
  | empty =>
    rw [Finset.coe_empty] at hz
    obtain rfl := hz.unique isLUB_empty
    simp
  | insert a r har ih =>
    rw [Finset.coe_insert, Set.pairwise_insert_of_symm] at ht
    have hau : Orthogonal a (finsetOrthJoin r ht.1) :=
      (orthogonal_of_isLUB_of_forall_orthogonal (isLUB_finsetOrthJoin ht.1)
        fun x hx ↦ (ht.2 x hx fun hxa ↦ har (hxa ▸ hx)).symm).symm
    have hzu : IsLUB {a, finsetOrthJoin r ht.1} z := by
      rw [Finset.coe_insert] at hz
      refine ⟨?_, fun b hb ↦ hz.2 ?_⟩
      · rintro u (hua | hu)
        · exact hua ▸ hz.1 (Set.mem_insert a _)
        · rw [Set.mem_singleton_iff.mp hu]
          exact (isLUB_finsetOrthJoin ht.1).2 fun x hx ↦
            hz.1 (Set.mem_insert_of_mem a hx)
      · rintro x (hxa | hx)
        · exact hxa ▸ hb (Set.mem_insert a _)
        · exact (le_finsetOrthJoin ht.1 hx).trans (hb (Set.mem_insert_of_mem a rfl))
    rw [s.map_orthogonal_isLUB hau hzu, ih ht.1 (isLUB_finsetOrthJoin ht.1),
      Finset.sum_insert har]

/-- Additivity of a probability state on `OrthomodularPoset.finsetOrthJoin`. -/
@[simp, grind =]
theorem map_finsetOrthJoin (s : OrthoposetProbState P) (t : Finset P)
    (ht : (t : Set P).Pairwise Orthogonal) :
    s (finsetOrthJoin t ht) = ∑ x ∈ t, s x :=
  s.map_finset_pairwise_orthogonal_isLUB ht (isLUB_finsetOrthJoin ht)

end OrthomodularPoset

end OrthoposetProbState

section MotivatingEventIdentity

variable {P : Type*} [OrthomodularPoset P]

/-- **Orthomodular triple-partition complement identity** (Section 3, equations `(3)`–`(4)`,
lines 253–267): if `{a, c, e}` are pairwise orthogonal events in an orthomodular poset `P` with
least upper bound `⊤`, then the orthogonal join $a \lor c$ equals the orthocomplement $e^c$. -/
theorem orthJoin_eq_compl_of_isLUB_triple_top {a c e : P}
    (hac : Orthogonal a c) (hae : Orthogonal a e) (hce : Orthogonal c e)
    (hlub : IsLUB ({a, c, e} : Set P) ⊤) :
    orthJoin hac = eᶜ := by
  refine eq_of_le_of_isLUB_compl_top (orthJoin_le hac hae hce) ?_
  rw [Orthoposet.compl_compl]
  refine ⟨fun _ _ ↦ le_top, fun u hu ↦ hlub.2 ?_⟩
  have hj : orthJoin hac ≤ u := hu (Set.mem_insert (orthJoin hac) {e})
  have he : e ≤ u := hu (Set.mem_insert_of_mem (orthJoin hac) rfl)
  rintro x (hxa | hxc | hxe)
  · exact hxa ▸ (le_orthJoin_left hac).trans hj
  · exact hxc ▸ (le_orthJoin_right hac).trans hj
  · exact Set.mem_singleton_iff.mp hxe ▸ he

/-- **Shared-outcome event identification** (Section 3, equations `(3)`–`(5)`, lines 253–267):
if two three-element operations `{a, c, e}` and `{b, d, e}` in an orthomodular poset `P` share the
outcome `e` and both have least upper bound `⊤`, then $a \lor c$ and $b \lor d$ are equal as
elements of `P` (both equal to $e^c$, *"the match was not cancelled"*). -/
theorem orthJoin_eq_orthJoin_of_shared_top_triple {a b c d e : P}
    (hac : Orthogonal a c) (hae : Orthogonal a e) (hce : Orthogonal c e)
    (hlub₁ : IsLUB ({a, c, e} : Set P) ⊤)
    (hbd : Orthogonal b d) (hbe : Orthogonal b e) (hde : Orthogonal d e)
    (hlub₂ : IsLUB ({b, d, e} : Set P) ⊤) :
    orthJoin hac = orthJoin hbd :=
  (orthJoin_eq_compl_of_isLUB_triple_top hac hae hce hlub₁).trans
    (orthJoin_eq_compl_of_isLUB_triple_top hbd hbe hde hlub₂).symm

/-- For any quantum probability state `s : OrthoposetProbState P` and pairwise orthogonal triple
`{a, c, e}` with least upper bound `⊤`, equations `(3)` (line 254) hold:
$s(a \lor c) = s(a) + s(c) = 1 - s(e) = s(e^c)$. -/
theorem OrthoposetProbState.map_orthJoin_triple_eq_compl (s : OrthoposetProbState P)
    {a c e : P} (hac : Orthogonal a c) (hae : Orthogonal a e) (hce : Orthogonal c e)
    (hlub : IsLUB ({a, c, e} : Set P) ⊤) :
    s (orthJoin hac) = s a + s c ∧ s a + s c = 1 - s e ∧ 1 - s e = s eᶜ := by
  have hjoin : orthJoin hac = eᶜ := orthJoin_eq_compl_of_isLUB_triple_top hac hae hce hlub
  refine ⟨s.map_orthJoin hac, ?_, (s.map_compl e).symm⟩
  rw [← s.map_orthJoin hac, hjoin, s.map_compl]

/-- For any quantum probability state `s : OrthoposetProbState P` and two pairwise orthogonal
triples `{a, c, e}` and `{b, d, e}` sharing `e` with least upper bound `⊤`, equation `(5)`
(line 263) holds: $s(a) + s(c) = s(b) + s(d)$. -/
theorem OrthoposetProbState.add_eq_add_of_shared_top_triple (s : OrthoposetProbState P)
    {a b c d e : P} (hac : Orthogonal a c) (hae : Orthogonal a e) (hce : Orthogonal c e)
    (hlub₁ : IsLUB ({a, c, e} : Set P) ⊤)
    (hbd : Orthogonal b d) (hbe : Orthogonal b e) (hde : Orthogonal d e)
    (hlub₂ : IsLUB ({b, d, e} : Set P) ⊤) :
    s a + s c = s b + s d := by
  rw [← s.map_orthJoin hac, ← s.map_orthJoin hbd,
    orthJoin_eq_orthJoin_of_shared_top_triple hac hae hce hlub₁ hbd hbe hde hlub₂]

end MotivatingEventIdentity

end OrthoposetStatesAndIdentities

section ClassicalAndSingleOutcome

variable {α : Type*}

/-- The *classical single-operation hypergraph* `(A, {A})` on an outcome set `A : Set α`
(Section 4, line 346). -/
def classicalHypergraph (A : Set α) : Hypergraph α where
  vertexSet := A
  edgeSet := {A}
  subset_vertexSet_of_mem_edgeSet' _ hB := (Set.mem_singleton_iff.mp hB).subset

/-- Definitional unfolding of `classicalHypergraph`. -/
lemma classicalHypergraph_def (A : Set α) :
    V(classicalHypergraph A) = A ∧ E(classicalHypergraph A) = {A} := ⟨rfl, rfl⟩

@[simp, grind =]
theorem classicalHypergraph_vertexSet (A : Set α) : V(classicalHypergraph A) = A := by rfl

@[simp, grind =]
theorem classicalHypergraph_edgeSet (A : Set α) : E(classicalHypergraph A) = {A} := by rfl

/-- If `A` is finite and non-empty, `classicalHypergraph A` is an outcome hypergraph. -/
theorem isOutcomeHypergraph_classical {A : Set α} (hA : A.Finite) (hne : A.Nonempty) :
    IsOutcomeHypergraph (classicalHypergraph A) := by
  refine ⟨hA, hne, ?_, by simp⟩
  rintro B hB
  rw [classicalHypergraph_edgeSet, Set.mem_singleton_iff] at hB
  exact hB ▸ hne

/-- Every finite non-empty classical hypergraph satisfies the linear Greechie orthomodular lattice
conditions `IsLinearGreechieOML` (since it has only one block). -/
theorem isLinearGreechieOML_classical {A : Set α} (hA : A.Finite) (hne : A.Nonempty) :
    IsLinearGreechieOML (classicalHypergraph A) := by
  refine ⟨isOutcomeHypergraph_classical hA hne, ?_, ?_, ?_⟩
  · rw [Hypergraph.isLinear_def]
    intro B₁ hB₁ B₂ hB₂ hneB
    rw [classicalHypergraph_edgeSet, Set.mem_singleton_iff] at hB₁ hB₂
    exact (hneB (hB₁.trans hB₂.symm)).elim
  · rw [hasBlockDiffTwo_iff]
    intro B₁ hB₁ B₂ hB₂ hneB
    rw [classicalHypergraph_edgeSet, Set.mem_singleton_iff] at hB₁ hB₂
    exact (hneB (hB₁.trans hB₂.symm)).elim
  · change ((5 : ℕ) : ℕ∞) ≤ (classicalHypergraph A).egirth
    rw [Hypergraph.le_egirth]
    intro u w hw
    rcases w with _ | ⟨B₁, hB₁, _, _, _, _ | ⟨B₂, hB₂, _, _, _, _⟩⟩
    · exact (Nat.not_succ_le_zero _ hw.1).elim
    · exact (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hw.1)).elim
    · rw [classicalHypergraph_edgeSet, Set.mem_singleton_iff] at hB₁ hB₂
      have hed := hw.2.2
      simp only [Hypergraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hed
      exact (hed.1 (Or.inl (hB₁.trans hB₂.symm))).elim

/-- Characterization of `IsProb` on `classicalHypergraph A` for finite `A`. -/
theorem isProb_classical_iff {A : Set α} (hA : A.Finite) {p : α → ℝ} :
    IsProb (classicalHypergraph A) p ↔
      (∀ x ∈ A, p x ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ x ∈ hA.toFinset, p x = 1 := by
  rw [isProb_iff_sum_toFinset hA]
  simp only [classicalHypergraph_vertexSet, classicalHypergraph_edgeSet, Set.mem_singleton_iff]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h B hB ↦ ?_⟩
  · have hA_eq :
        ((classicalHypergraph A).finite_of_mem_edgeSet hA rfl).toFinset = hA.toFinset := by
      ext x; simp
    rw [← hA_eq]; exact h A rfl
  · subst hB
    have hA_eq :
        ((classicalHypergraph B).finite_of_mem_edgeSet hA rfl).toFinset = hA.toFinset := by
      ext x; simp
    rwa [hA_eq]

/-- The *single-outcome Greechie diagram* `({e}, {{e}})` corresponding to the two-element
Boolean algebra (Section 3, Remark 1 `\label{rem:single}`, line 288). -/
def singleOutcome (e : α) : Hypergraph α :=
  classicalHypergraph {e}

/-- Definitional unfolding of `singleOutcome`. -/
lemma singleOutcome_def (e : α) : singleOutcome e = classicalHypergraph {e} := by rfl

@[simp, grind =]
theorem singleOutcome_vertexSet (e : α) : V(singleOutcome e) = {e} := by rfl

@[simp, grind =]
theorem singleOutcome_edgeSet (e : α) : E(singleOutcome e) = {{e}} := by rfl

/-- The single-outcome Greechie diagram `({e}, {{e}})` satisfies `IsLinearGreechieOML`
(Remark 1 `\label{rem:single}`, line 288). -/
theorem isLinearGreechieOML_singleOutcome (e : α) :
    IsLinearGreechieOML (singleOutcome e) :=
  isLinearGreechieOML_classical (Set.finite_singleton e) (Set.singleton_nonempty e)

/-- Characterization of probability assignments on `singleOutcome e`: `p e = 1`. -/
theorem isProb_singleOutcome_iff {e : α} {p : α → ℝ} :
    IsProb (singleOutcome e) p ↔ p e = 1 := by
  rw [singleOutcome_def, isProb_classical_iff (Set.finite_singleton e)]
  simp only [Set.mem_singleton_iff, forall_eq, Set.Finite.toFinset_singleton, Finset.sum_singleton]
  exact ⟨fun ⟨_, h1⟩ ↦ h1, fun h1 ↦ ⟨h1.symm ▸ ⟨zero_le_one, le_rfl⟩, h1⟩⟩

/-- There is a unique probability state on the two-element Boolean algebra `Bool`, matching
`singleOutcome e` (Section 3, Remark 1 `\label{rem:single}`, line 288). -/
theorem existsUnique_orthoposetProbState_bool :
    ∃! s : OrthoposetProbState Bool, s true = 1 ∧ s false = 0 := by
  refine ⟨{ toFun := fun b ↦ if b then 1 else 0
            apply_nonneg' := fun b ↦ by cases b <;> norm_num
            map_top' := rfl
            map_orthogonal_isLUB' := by
              intro x y z hxy hz
              cases x <;> cases y <;> cases z
              · norm_num
              · have hle : (true : Bool) ≤ false := hz.2
                  (show false ∈ upperBounds ({false, false} : Set Bool) by
                    rintro u (rfl | rfl) <;> decide)
                exact absurd hle (by decide)
              · exact absurd (hz.1 (Set.mem_insert_of_mem false rfl)) (by decide)
              · norm_num
              · exact absurd (hz.1 (Set.mem_insert true _)) (by decide)
              · norm_num
              · exact absurd ((Orthoposet.orthogonal_iff _ _).mp hxy) (by decide)
              · exact absurd ((Orthoposet.orthogonal_iff _ _).mp hxy) (by decide) },
    ⟨rfl, rfl⟩, fun s _ ↦ ?_⟩
  ext b
  cases b
  · exact s.map_bot
  · exact s.map_top

end ClassicalAndSingleOutcome

end Papers.arxiv_2401_11253
