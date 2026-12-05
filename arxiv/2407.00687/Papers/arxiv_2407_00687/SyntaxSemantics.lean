module

/- Source paper attribution (adapted work):
Title: Field Knowledge as a Dual to Distributed Knowledge: A Characterization by Weighted Modal
Logic
Authors: Xiaolong Liang, Yì N. Wáng
Source: arXiv:2407.00687 (v1), https://arxiv.org/abs/2407.00687v1
Published in: Liao et al. (eds.) Fourth International Workshop on Logics for New-Generation
Artificial Intelligence (LNGAI 2024), pp. 9--31, College Publications, 2024.
Copyright: Copyright (c) 2024 Xiaolong Liang, Yì N. Wáng
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

/-!
# Syntax and Weighted Similarity Semantics of Group Epistemic Logics

Syntax, the eight epistemic sublanguages, weighted similarity models, Tarskian satisfaction
semantics, universe lifting, and metalogical semantic notions for epistemic logics with individual
knowledge ($K_a$), mutual knowledge ($E_G$), common knowledge ($C_G$), ability-pooled distributed
knowledge ($D_G$), and shared-ability field knowledge ($F_G$).

## Main declarations

* `Papers.arxiv_2407_00687.Group`: finite nonempty groups of agents (`Group.singleton`,
  `Group.pair`, `Group.univ`).
* `Papers.arxiv_2407_00687.Formula`: full epistemic syntax ($p$, $\neg$, $\to$, $K_a$, $C_G$,
  $D_G$, $F_G$), derived connectives, finite conjunctions/disjunctions (`Formula.conjNonempty`,
  `Formula.conjFinset`, `Formula.conjList`, `Formula.disjList`), `Formula.everyone` ($E_G$),
  `Formula.iterEveryone` ($E_G^n$), `Formula.length`, `Formula.modalDepth`, and
  `Formula.commonDepth`.
* `Papers.arxiv_2407_00687.Language`, `Papers.arxiv_2407_00687.LFormula`: the Boolean cube of
  eight epistemic languages (`langEL`--`langELCDF`) and `Formula.inLanguage`.
* `Papers.arxiv_2407_00687.SimilarityModel`: universe-polymorphic weighted similarity models
  with `SimilarityModel.ulift`, capability sets/relations, `SimilarityModel.Satisfies`,
  `SimilarityModel.satisfies_common_iff_transGen`, `Papers.arxiv_2407_00687.IsSatisfiable`,
  `Papers.arxiv_2407_00687.IsSetSatisfiable`, `Papers.arxiv_2407_00687.IsValid`, and
  `Papers.arxiv_2407_00687.SemanticallyEntails`.

## Source correspondence

* Section 2.1, Definition 2.1 (`main.tex` lines 187--203): `Group`, `Formula`, `Formula.everyone`,
  `Language`, `langEL`--`langELCDF`, `Formula.inLanguage`, `LFormula`.
* Section 2.2, Definition 2.2 (`\label{def:models}`, lines 213--230): `SimilarityModel`.
* Section 2.2, Definition 2.4 (`\label{def:semantics}`, lines 296--312): `Formula.iterEveryone`,
  `SimilarityModel.Satisfies`, `IsSatisfiable`, `IsSetSatisfiable`, `IsValid`,
  `SemanticallyEntails`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for discrepancies in Example 2.3 and
Lemma 3.16).
-/

@[expose] public section

namespace Papers.arxiv_2407_00687

/-! ### Agents and Finite Nonempty Groups -/

/-- A group of agents is a finite nonempty subset of the agent type `Ag`. -/
@[ext]
structure Group (Ag : Type*) where
  /-- Underlying finite set of agents in the group. -/
  carrier : Finset Ag
  /-- Nonemptiness of the group of agents. -/
  nonempty : carrier.Nonempty

/-- Decidable equality on groups induced by extensionality of their `Finset` carriers. -/
instance instDecidableEqGroup {Ag : Type*} [DecidableEq Ag] : DecidableEq (Group Ag) :=
  fun G H ↦ decidable_of_iff (G.carrier = H.carrier) Group.ext_iff.symm

/-- Membership of an agent in a group is membership in its underlying `Finset`. -/
instance instMembershipGroup {Ag : Type*} : Membership Ag (Group Ag) := ⟨fun G a ↦ a ∈ G.carrier⟩

/-- Inclusion between groups is inclusion between their underlying `Finset`s. -/
instance instHasSubsetGroup {Ag : Type*} : HasSubset (Group Ag) := ⟨fun G H ↦ G.carrier ⊆ H.carrier⟩

namespace Group

variable {Ag : Type*}

theorem mem_def {G : Group Ag} {a : Ag} : a ∈ G ↔ a ∈ G.carrier := Iff.rfl
@[simp, grind =] theorem mem_carrier {G : Group Ag} {a : Ag} : a ∈ G.carrier ↔ a ∈ G := Iff.rfl
theorem subset_def {G H : Group Ag} : G ⊆ H ↔ ∀ ⦃a : Ag⦄, a ∈ G → a ∈ H := Iff.rfl
@[simp, grind =] theorem carrier_subset_iff {G H : Group Ag} : G.carrier ⊆ H.carrier ↔ G ⊆ H :=
  Iff.rfl
theorem subset_iff {G H : Group Ag} : G ⊆ H ↔ G.carrier ⊆ H.carrier := Iff.rfl
/-- Every group contains at least one agent. -/
theorem exists_mem (G : Group Ag) : ∃ a : Ag, a ∈ G := G.nonempty
@[simp] theorem subset_refl (G : Group Ag) : G ⊆ G := Finset.Subset.refl G.carrier
theorem subset_trans {G H K : Group Ag} (hGH : G ⊆ H) (hHK : H ⊆ K) : G ⊆ K :=
  Finset.Subset.trans hGH hHK

/-- Canonical equivalence between `Group Ag` and nonempty finite subsets of `Ag`. -/
def equivNonemptyFinset : Group Ag ≃ {s : Finset Ag // s.Nonempty} where
  toFun G := ⟨G.carrier, G.nonempty⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv G := by cases G; rfl
  right_inv s := by cases s; rfl

@[simp, grind =] theorem equivNonemptyFinset_apply (G : Group Ag) :
    (equivNonemptyFinset G).1 = G.carrier := rfl
@[simp, grind =] theorem equivNonemptyFinset_symm_apply (s : {s : Finset Ag // s.Nonempty}) :
    (equivNonemptyFinset.symm s).carrier = s.1 := rfl

/-- Singleton group `{a}` formed by a single agent `a`. -/
def singleton (a : Ag) : Group Ag := ⟨{a}, Finset.singleton_nonempty a⟩
/-- Universal group consisting of all agents in a finite nonempty agent type. -/
def univ [Fintype Ag] [Nonempty Ag] : Group Ag := ⟨Finset.univ, Finset.univ_nonempty⟩

theorem singleton_def (a : Ag) : (singleton a).carrier = {a} := rfl
theorem univ_def [Fintype Ag] [Nonempty Ag] : (univ : Group Ag).carrier = Finset.univ := rfl
@[simp, grind =] theorem mem_singleton_iff {a b : Ag} : b ∈ singleton a ↔ b = a :=
  Finset.mem_singleton
@[simp] theorem mem_univ [Fintype Ag] [Nonempty Ag] (a : Ag) : a ∈ (univ : Group Ag) :=
  Finset.mem_univ a
@[simp, grind =] theorem singleton_subset_iff {a : Ag} {G : Group Ag} : singleton a ⊆ G ↔ a ∈ G :=
  Finset.singleton_subset_iff
@[simp] theorem subset_univ [Fintype Ag] [Nonempty Ag] (G : Group Ag) : G ⊆ univ :=
  Finset.subset_univ G.carrier

section Pair

variable [DecidableEq Ag]

/-- Two-agent group `{a, b}` (collapsing to `{a}` when `a = b`). -/
def pair (a b : Ag) : Group Ag := ⟨{a, b}, Finset.insert_nonempty a {b}⟩

theorem pair_def (a b : Ag) : (pair a b).carrier = {a, b} := rfl
@[simp, grind =] theorem mem_pair_iff {a b c : Ag} : c ∈ pair a b ↔ c = a ∨ c = b := by
  change c ∈ ({a, b} : Finset Ag) ↔ c = a ∨ c = b; simp
@[simp, grind =] theorem pair_subset_iff {a b : Ag} {G : Group Ag} :
    pair a b ⊆ G ↔ a ∈ G ∧ b ∈ G := by
  change ({a, b} : Finset Ag) ⊆ G.carrier ↔ a ∈ G ∧ b ∈ G; simp [Finset.insert_subset_iff]
@[simp, grind =] theorem pair_self (a : Ag) : pair a a = singleton a := by ext x; simp
theorem pair_comm (a b : Ag) : pair a b = pair b a := by ext x; simp [or_comm]

end Pair

/-- Over a subsingleton agent type, every group equals the singleton of any agent. -/
theorem eq_singleton_of_subsingleton [Subsingleton Ag] (G : Group Ag) (a : Ag) :
    G = singleton a := by
  ext x; simp only [mem_carrier, mem_singleton_iff]
  refine ⟨fun _ ↦ Subsingleton.elim x a, fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := G.exists_mem; exact (Subsingleton.elim y x).trans (h.trans h.symm) ▸ hy

end Group

/-- Finite agent types have finitely many groups. -/
instance instFintypeGroup {Ag : Type*} [Fintype Ag] : Fintype (Group Ag) :=
  Fintype.ofEquiv {s : Finset Ag // s.Nonempty} Group.equivNonemptyFinset.symm

/-- Nonempty agent types have at least one group. -/
instance instNonemptyGroup {Ag : Type*} [Nonempty Ag] : Nonempty (Group Ag) :=
  Nonempty.map Group.singleton ‹Nonempty Ag›

/-! ### Epistemic Formulas and Derived Connectives -/

/-- Formulas of multi-agent epistemic logic with common, distributed, and field knowledge. -/
inductive Formula (PropVar Ag : Type*) : Type _
  | var (p : PropVar) : Formula PropVar Ag
  | neg (φ : Formula PropVar Ag) : Formula PropVar Ag
  | imp (φ ψ : Formula PropVar Ag) : Formula PropVar Ag
  | know (a : Ag) (φ : Formula PropVar Ag) : Formula PropVar Ag
  | common (G : Group Ag) (φ : Formula PropVar Ag) : Formula PropVar Ag
  | dist (G : Group Ag) (φ : Formula PropVar Ag) : Formula PropVar Ag
  | field (G : Group Ag) (φ : Formula PropVar Ag) : Formula PropVar Ag

/-- Structural decidable equality on epistemic formulas. -/
instance instDecidableEqFormula {PropVar Ag : Type*} [DecidableEq PropVar] [DecidableEq Ag] :
    DecidableEq (Formula PropVar Ag)
  | .var p, .var q => decidable_of_iff (p = q) (by simp)
  | .neg φ, .neg ψ => have := instDecidableEqFormula φ ψ; decidable_of_iff (φ = ψ) (by simp)
  | .imp φ₁ ψ₁, .imp φ₂ ψ₂ =>
    have := instDecidableEqFormula φ₁ φ₂; have := instDecidableEqFormula ψ₁ ψ₂
    decidable_of_iff (φ₁ = φ₂ ∧ ψ₁ = ψ₂) (by simp)
  | .know a φ, .know b ψ =>
    have := instDecidableEqFormula φ ψ; decidable_of_iff (a = b ∧ φ = ψ) (by simp)
  | .common G φ, .common H ψ | .dist G φ, .dist H ψ | .field G φ, .field H ψ =>
    have := instDecidableEqFormula φ ψ; decidable_of_iff (G = H ∧ φ = ψ) (by simp)
  | .var _, .neg _ | .var _, .imp _ _ | .var _, .know _ _ | .var _, .common _ _
  | .var _, .dist _ _ | .var _, .field _ _ | .neg _, .var _ | .neg _, .imp _ _
  | .neg _, .know _ _ | .neg _, .common _ _ | .neg _, .dist _ _ | .neg _, .field _ _
  | .imp _ _, .var _ | .imp _ _, .neg _ | .imp _ _, .know _ _ | .imp _ _, .common _ _
  | .imp _ _, .dist _ _ | .imp _ _, .field _ _ | .know _ _, .var _ | .know _ _, .neg _
  | .know _ _, .imp _ _ | .know _ _, .common _ _ | .know _ _, .dist _ _ | .know _ _, .field _ _
  | .common _ _, .var _ | .common _ _, .neg _ | .common _ _, .imp _ _ | .common _ _, .know _ _
  | .common _ _, .dist _ _ | .common _ _, .field _ _ | .dist _ _, .var _ | .dist _ _, .neg _
  | .dist _ _, .imp _ _ | .dist _ _, .know _ _ | .dist _ _, .common _ _ | .dist _ _, .field _ _
  | .field _ _, .var _ | .field _ _, .neg _ | .field _ _, .imp _ _ | .field _ _, .know _ _
  | .field _ _, .common _ _ | .field _ _, .dist _ _ => isFalse nofun

namespace Formula

variable {PropVar Ag : Type*}

/-- Derived disjunction `φ ∨ ψ := ¬φ → ψ`. -/
def or (φ ψ : Formula PropVar Ag) : Formula PropVar Ag := .imp (.neg φ) ψ
/-- Derived conjunction `φ ∧ ψ := ¬(φ → ¬ψ)`. -/
def and (φ ψ : Formula PropVar Ag) : Formula PropVar Ag := .neg (.imp φ (.neg ψ))
/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
def iff (φ ψ : Formula PropVar Ag) : Formula PropVar Ag := (φ.imp ψ).and (ψ.imp φ)
/-- Truth constant `⊤` built from a chosen propositional variable `p → p`. -/
def topOf (p : PropVar) : Formula PropVar Ag := .imp (.var p) (.var p)
/-- Falsity constant `⊥` built from a chosen propositional variable `¬(p → p)`. -/
def botOf (p : PropVar) : Formula PropVar Ag := .neg (topOf p)
/-- Canonical truth constant `⊤` over an inhabited propositional-variable type. -/
def top [Inhabited PropVar] : Formula PropVar Ag := topOf default
/-- Canonical falsity constant `⊥` over an inhabited propositional-variable type. -/
def bot [Inhabited PropVar] : Formula PropVar Ag := botOf default

theorem or_def (φ ψ : Formula PropVar Ag) : φ.or ψ = .imp (.neg φ) ψ := rfl
theorem and_def (φ ψ : Formula PropVar Ag) : φ.and ψ = .neg (.imp φ (.neg ψ)) := rfl
theorem iff_def (φ ψ : Formula PropVar Ag) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl
theorem topOf_def (p : PropVar) : (topOf p : Formula PropVar Ag) = .imp (.var p) (.var p) := rfl
theorem botOf_def (p : PropVar) : (botOf p : Formula PropVar Ag) = .neg (topOf p) := rfl
theorem top_def [Inhabited PropVar] : (top : Formula PropVar Ag) = topOf default := rfl
theorem bot_def [Inhabited PropVar] : (bot : Formula PropVar Ag) = botOf default := rfl

/-- Right-associated conjunction of a head formula with a list of formulas, requiring no `⊤`. -/
def conjNonempty : Formula PropVar Ag → List (Formula PropVar Ag) → Formula PropVar Ag
  | φ, [] => φ | φ, ψ :: l => φ.and (conjNonempty ψ l)

@[simp, grind =] theorem conjNonempty_nil (φ : Formula PropVar Ag) : conjNonempty φ [] = φ := rfl
@[simp, grind =] theorem conjNonempty_cons (φ ψ : Formula PropVar Ag)
    (l : List (Formula PropVar Ag)) : conjNonempty φ (ψ :: l) = φ.and (conjNonempty ψ l) := rfl

/-- Conjunction of `f x` over a nonempty `Finset`, requiring neither `PropVar` inhabitation nor a
linear order on the index type. -/
noncomputable def conjFinset {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → Formula PropVar Ag) : Formula PropVar Ag :=
  match h : s.toList.map f with
  | [] => False.elim (hs.ne_empty (Finset.toList_eq_nil.mp (List.map_eq_nil_iff.mp h)))
  | φ :: l => conjNonempty φ l

@[simp, grind =] theorem conjFinset_singleton {α : Type*} (a : α) (f : α → Formula PropVar Ag) :
    conjFinset ({a} : Finset α) (Finset.singleton_nonempty a) f = f a := by
  unfold conjFinset; split
  · next h => rw [Finset.toList_singleton, List.map_singleton] at h; cases h
  · next φ l h =>
    rw [Finset.toList_singleton, List.map_singleton] at h; injection h with h₁ h₂
    subst h₁ h₂; rfl

private lemma conjNonempty_induction {P : Formula PropVar Ag → Prop}
    (hand : ∀ φ ψ : Formula PropVar Ag, P φ → P ψ → P (φ.and ψ)) :
    ∀ (φ : Formula PropVar Ag) (l : List (Formula PropVar Ag)),
      P φ → (∀ ψ ∈ l, P ψ) → P (conjNonempty φ l)
  | _, [], hφ, _ => hφ
  | φ, ψ :: l, hφ, hl => hand φ (conjNonempty ψ l) hφ
      (conjNonempty_induction hand ψ l (hl ψ List.mem_cons_self)
        (fun χ hχ ↦ hl χ (List.mem_cons_of_mem ψ hχ)))

private lemma conjNonempty_elim {P : Formula PropVar Ag → Prop}
    (hleft : ∀ φ ψ : Formula PropVar Ag, P φ → P (φ.and ψ))
    (hright : ∀ φ ψ : Formula PropVar Ag, P ψ → P (φ.and ψ)) :
    ∀ (φ : Formula PropVar Ag) (l : List (Formula PropVar Ag)) (θ : Formula PropVar Ag),
      θ ∈ φ :: l → P θ → P (conjNonempty φ l)
  | _, [], _, hmem, hθ => List.mem_singleton.mp hmem ▸ hθ
  | φ, ψ :: l, θ, hmem, hθ => by
    rcases List.mem_cons.mp hmem with hθφ | htail
    · exact hleft φ (conjNonempty ψ l) (hθφ ▸ hθ)
    · exact hright φ (conjNonempty ψ l) (conjNonempty_elim hleft hright ψ l θ htail hθ)

/-- Structural induction principle for `Formula.conjFinset`. -/
theorem conjFinset_induction {α : Type*} {P : Formula PropVar Ag → Prop}
    (s : Finset α) (hs : s.Nonempty) (f : α → Formula PropVar Ag) (hbase : ∀ x ∈ s, P (f x))
    (hand : ∀ φ ψ : Formula PropVar Ag, P φ → P ψ → P (φ.and ψ)) : P (conjFinset s hs f) := by
  unfold conjFinset
  have hall : ∀ ψ ∈ s.toList.map f, P ψ := fun ψ hψ ↦ by
    rcases List.mem_map.mp hψ with ⟨x, hx, rfl⟩; exact hbase x (Finset.mem_toList.mp hx)
  split
  · next h => exact False.elim (hs.ne_empty (Finset.toList_eq_nil.mp (List.map_eq_nil_iff.mp h)))
  · next φ l h =>
    rw [h] at hall
    exact conjNonempty_induction hand φ l (hall φ List.mem_cons_self)
      (fun ψ hψ ↦ hall ψ (List.mem_cons_of_mem φ hψ))

/-- Projection/elimination principle for `Formula.conjFinset`. -/
theorem conjFinset_elim {α : Type*} {P : Formula PropVar Ag → Prop}
    (s : Finset α) (hs : s.Nonempty) (f : α → Formula PropVar Ag) {x : α} (hx : x ∈ s)
    (hxP : P (f x)) (hleft : ∀ φ ψ : Formula PropVar Ag, P φ → P (φ.and ψ))
    (hright : ∀ φ ψ : Formula PropVar Ag, P ψ → P (φ.and ψ)) : P (conjFinset s hs f) := by
  unfold conjFinset
  have hmem : f x ∈ s.toList.map f := List.mem_map_of_mem (Finset.mem_toList.mpr hx)
  split
  · next h => exact False.elim (hs.ne_empty (Finset.toList_eq_nil.mp (List.map_eq_nil_iff.mp h)))
  · next φ l h => rw [h] at hmem; exact conjNonempty_elim hleft hright φ l (f x) hmem hxP

/-- Finite conjunction over an arbitrary list of formulas, defaulting to `topOf p₀` on `[]`. -/
def conjList (p₀ : PropVar) : List (Formula PropVar Ag) → Formula PropVar Ag
  | [] => topOf p₀ | φ :: l => φ.and (conjList p₀ l)
/-- Finite disjunction over an arbitrary list of formulas, defaulting to `botOf p₀` on `[]`. -/
def disjList (p₀ : PropVar) : List (Formula PropVar Ag) → Formula PropVar Ag
  | [] => botOf p₀ | φ :: l => φ.or (disjList p₀ l)

@[simp, grind =] theorem conjList_nil (p₀ : PropVar) :
    (conjList p₀ [] : Formula PropVar Ag) = topOf p₀ := rfl
@[simp, grind =] theorem conjList_cons (p₀ : PropVar) (φ : Formula PropVar Ag)
    (l : List (Formula PropVar Ag)) : conjList p₀ (φ :: l) = φ.and (conjList p₀ l) := rfl
@[simp, grind =] theorem disjList_nil (p₀ : PropVar) :
    (disjList p₀ [] : Formula PropVar Ag) = botOf p₀ := rfl
@[simp, grind =] theorem disjList_cons (p₀ : PropVar) (φ : Formula PropVar Ag)
    (l : List (Formula PropVar Ag)) : disjList p₀ (φ :: l) = φ.or (disjList p₀ l) := rfl

/-- Mutual (everyone's) knowledge `E_G φ := ⋀_{a ∈ G} K_a φ`. -/
noncomputable def everyone (G : Group Ag) (φ : Formula PropVar Ag) : Formula PropVar Ag :=
  conjFinset G.carrier G.nonempty (fun a ↦ know a φ)
theorem everyone_def (G : Group Ag) (φ : Formula PropVar Ag) :
    everyone G φ = conjFinset G.carrier G.nonempty (fun a ↦ know a φ) := rfl
@[simp, grind =] theorem everyone_singleton (a : Ag) (φ : Formula PropVar Ag) :
    everyone (Group.singleton a) φ = know a φ := by simp [everyone, Group.singleton]

/-- Induction principle for `Formula.everyone`. -/
theorem everyone_induction {P : Formula PropVar Ag → Prop} (G : Group Ag) (φ : Formula PropVar Ag)
    (hbase : ∀ a ∈ G, P (know a φ)) (hand : ∀ ψ χ : Formula PropVar Ag, P ψ → P χ → P (ψ.and χ)) :
    P (everyone G φ) := conjFinset_induction G.carrier G.nonempty (fun a ↦ know a φ) hbase hand

/-- Elimination principle for `Formula.everyone`. -/
theorem everyone_elim {P : Formula PropVar Ag → Prop} (G : Group Ag) (φ : Formula PropVar Ag)
    {a : Ag} (ha : a ∈ G) (haP : P (know a φ))
    (hleft : ∀ ψ χ : Formula PropVar Ag, P ψ → P (ψ.and χ))
    (hright : ∀ ψ χ : Formula PropVar Ag, P χ → P (ψ.and χ)) : P (everyone G φ) :=
  conjFinset_elim G.carrier G.nonempty (fun b ↦ know b φ) ha haP hleft hright

/-- Iterated mutual knowledge `E_G^n φ`, with `E_G^0 φ = φ` and `E_G^{n+1} φ = E_G (E_G^n φ)`. -/
noncomputable def iterEveryone (G : Group Ag) : ℕ → Formula PropVar Ag → Formula PropVar Ag
  | 0, φ => φ | n + 1, φ => everyone G (iterEveryone G n φ)

@[simp, grind =] theorem iterEveryone_zero (G : Group Ag) (φ : Formula PropVar Ag) :
    iterEveryone G 0 φ = φ := rfl
@[simp, grind =] theorem iterEveryone_succ (G : Group Ag) (n : ℕ) (φ : Formula PropVar Ag) :
    iterEveryone G (n + 1) φ = everyone G (iterEveryone G n φ) := rfl
theorem iterEveryone_one (G : Group Ag) (φ : Formula PropVar Ag) :
    iterEveryone G 1 φ = everyone G φ := rfl
theorem iterEveryone_add (G : Group Ag) (m n : ℕ) (φ : Formula PropVar Ag) :
    iterEveryone G (m + n) φ = iterEveryone G m (iterEveryone G n φ) := by
  induction m with | zero => simp | succ m ih => simp [Nat.succ_add, ih]

/-- Structural symbol count (length) of an epistemic formula. -/
def length : Formula PropVar Ag → ℕ
  | .var _ => 1 | .imp φ ψ => φ.length + ψ.length + 1
  | .neg φ | .know _ φ | .common _ φ | .dist _ φ | .field _ φ => φ.length + 1

/-- Modal operator nesting depth of an epistemic formula. -/
def modalDepth : Formula PropVar Ag → ℕ
  | .var _ => 0 | .neg φ => φ.modalDepth | .imp φ ψ => max φ.modalDepth ψ.modalDepth
  | .know _ φ | .common _ φ | .dist _ φ | .field _ φ => φ.modalDepth + 1

/-- Nesting depth of `common` operators `C_G` in a formula. -/
def commonDepth : Formula PropVar Ag → ℕ
  | .var _ => 0 | .neg φ | .know _ φ | .dist _ φ | .field _ φ => φ.commonDepth
  | .imp φ ψ => max φ.commonDepth ψ.commonDepth | .common _ φ => φ.commonDepth + 1

section Measures

variable (p : PropVar) (a : Ag) (G : Group Ag) (n : ℕ) (φ ψ : Formula PropVar Ag)

@[simp, grind =] theorem length_var : (var p : Formula PropVar Ag).length = 1 := rfl
@[simp, grind =] theorem length_neg : φ.neg.length = φ.length + 1 := rfl
@[simp, grind =] theorem length_imp : (φ.imp ψ).length = φ.length + ψ.length + 1 := rfl
@[simp, grind =] theorem length_know : (know a φ).length = φ.length + 1 := rfl
@[simp, grind =] theorem length_common : (common G φ).length = φ.length + 1 := rfl
@[simp, grind =] theorem length_dist : (dist G φ).length = φ.length + 1 := rfl
@[simp, grind =] theorem length_field : (field G φ).length = φ.length + 1 := rfl
/-- Every epistemic formula has length at least `1`. -/
theorem one_le_length : 1 ≤ φ.length := by cases φ <;> simp
/-- Every epistemic formula has positive length. -/
theorem length_pos : 0 < φ.length := one_le_length φ

@[simp, grind =] theorem modalDepth_var : (var p : Formula PropVar Ag).modalDepth = 0 := rfl
@[simp, grind =] theorem modalDepth_neg : φ.neg.modalDepth = φ.modalDepth := rfl
@[simp, grind =] theorem modalDepth_imp : (φ.imp ψ).modalDepth = max φ.modalDepth ψ.modalDepth :=
  rfl
@[simp, grind =] theorem modalDepth_know : (know a φ).modalDepth = φ.modalDepth + 1 := rfl
@[simp, grind =] theorem modalDepth_common : (common G φ).modalDepth = φ.modalDepth + 1 := rfl
@[simp, grind =] theorem modalDepth_dist : (dist G φ).modalDepth = φ.modalDepth + 1 := rfl
@[simp, grind =] theorem modalDepth_field : (field G φ).modalDepth = φ.modalDepth + 1 := rfl
@[simp, grind =] theorem modalDepth_or : (φ.or ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by
  simp [or]
@[simp, grind =] theorem modalDepth_and : (φ.and ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by
  simp [and]
@[simp, grind =] theorem modalDepth_iff : (φ.iff ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by
  simp [iff, max_comm]
@[simp, grind =] theorem modalDepth_topOf : (topOf p : Formula PropVar Ag).modalDepth = 0 := by
  simp [topOf]
@[simp, grind =] theorem modalDepth_botOf : (botOf p : Formula PropVar Ag).modalDepth = 0 := by
  simp [botOf]
@[simp, grind =] theorem modalDepth_everyone : (everyone G φ).modalDepth = φ.modalDepth + 1 :=
  everyone_induction (P := fun χ ↦ χ.modalDepth = φ.modalDepth + 1) G φ
    (fun _ _ ↦ rfl) (fun _ _ hψ hχ ↦ by simp [hψ, hχ])
@[simp, grind =] theorem modalDepth_iterEveryone :
    (iterEveryone G n φ).modalDepth = φ.modalDepth + n := by
  induction n with | zero => simp | succ n ih => simp [ih, Nat.add_assoc]

/-- The modal depth of any formula is strictly less than its symbol length. -/
theorem modalDepth_lt_length : φ.modalDepth < φ.length := by
  induction φ with
  | var _ => simp
  | neg _ ih | know _ _ ih | common _ _ ih | dist _ _ ih | field _ _ ih => simp; omega
  | imp _ _ ihφ ihψ => simp; omega

/-- The modal depth of any formula is at most its symbol length. -/
theorem modalDepth_le_length : φ.modalDepth ≤ φ.length := Nat.le_of_lt (modalDepth_lt_length φ)

@[simp, grind =] theorem commonDepth_var : (var p : Formula PropVar Ag).commonDepth = 0 := rfl
@[simp, grind =] theorem commonDepth_neg : φ.neg.commonDepth = φ.commonDepth := rfl
@[simp, grind =] theorem commonDepth_imp :
    (φ.imp ψ).commonDepth = max φ.commonDepth ψ.commonDepth := rfl
@[simp, grind =] theorem commonDepth_know : (know a φ).commonDepth = φ.commonDepth := rfl
@[simp, grind =] theorem commonDepth_common : (common G φ).commonDepth = φ.commonDepth + 1 := rfl
@[simp, grind =] theorem commonDepth_dist : (dist G φ).commonDepth = φ.commonDepth := rfl
@[simp, grind =] theorem commonDepth_field : (field G φ).commonDepth = φ.commonDepth := rfl
@[simp, grind =] theorem commonDepth_and :
    (φ.and ψ).commonDepth = max φ.commonDepth ψ.commonDepth := by simp [and]
@[simp, grind =] theorem commonDepth_everyone : (everyone G φ).commonDepth = φ.commonDepth :=
  everyone_induction (P := fun χ ↦ χ.commonDepth = φ.commonDepth) G φ
    (fun _ _ ↦ rfl) (fun _ _ hψ hχ ↦ by simp [hψ, hχ])
@[simp, grind =] theorem commonDepth_iterEveryone :
    (iterEveryone G n φ).commonDepth = φ.commonDepth := by
  induction n with | zero => rfl | succ _ ih => simp [ih]

end Measures

end Formula

/-! ### The Eight Epistemic Sublanguages -/

/-- Specification of one of the eight epistemic languages via Boolean flags for `C_G`, `D_G`, and
`F_G`. -/
@[ext]
structure Language where
  /-- Whether the common knowledge modality `C_G` is included. -/
  hasC : Bool
  /-- Whether the distributed knowledge modality `D_G` is included. -/
  hasD : Bool
  /-- Whether the field knowledge modality `F_G` is included. -/
  hasF : Bool
  deriving DecidableEq

/-- Canonical equivalence between `Language` and triples of Booleans. -/
def Language.equivBoolProd : Language ≃ Bool × Bool × Bool where
  toFun L := (L.hasC, L.hasD, L.hasF)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv L := by cases L; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

@[simp, grind =] theorem Language.equivBoolProd_apply (L : Language) :
    Language.equivBoolProd L = (L.hasC, L.hasD, L.hasF) := rfl
@[simp, grind =] theorem Language.equivBoolProd_symm_apply (t : Bool × Bool × Bool) :
    Language.equivBoolProd.symm t = ⟨t.1, t.2.1, t.2.2⟩ := rfl

/-- The type of epistemic languages is finite. -/
instance instFintypeLanguage : Fintype Language :=
  Fintype.ofEquiv (Bool × Bool × Bool) Language.equivBoolProd.symm

/-- There are exactly eight epistemic languages in the cube of group modalities. -/
@[simp] theorem card_language : Fintype.card Language = 8 := by
  rw [Fintype.card_congr Language.equivBoolProd]; decide

/-- Inclusion order on epistemic languages (`L₁ ≤ L₂`). -/
instance instPartialOrderLanguage : PartialOrder Language where
  le L₁ L₂ := (L₁.hasC = true → L₂.hasC = true) ∧
    (L₁.hasD = true → L₂.hasD = true) ∧ (L₁.hasF = true → L₂.hasF = true)
  le_refl _ := ⟨id, id, id⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₂₃.1 ∘ h₁₂.1, h₂₃.2.1 ∘ h₁₂.2.1, h₂₃.2.2 ∘ h₁₂.2.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := Language.ext (Bool.eq_iff_iff.mpr ⟨h₁₂.1, h₂₁.1⟩)
    (Bool.eq_iff_iff.mpr ⟨h₁₂.2.1, h₂₁.2.1⟩) (Bool.eq_iff_iff.mpr ⟨h₁₂.2.2, h₂₁.2.2⟩)

@[simp, grind =] theorem Language.le_iff {L₁ L₂ : Language} :
    L₁ ≤ L₂ ↔ (L₁.hasC = true → L₂.hasC = true) ∧
      (L₁.hasD = true → L₂.hasD = true) ∧ (L₁.hasF = true → L₂.hasF = true) := Iff.rfl

/-- Decidability of the language inclusion relation `L₁ ≤ L₂`. -/
instance instDecidableRelLanguageLE : DecidableRel (· ≤ · : Language → Language → Prop) :=
  fun _ _ ↦ decidable_of_iff _ Language.le_iff.symm

/-- Base multi-agent epistemic language `EL` (`K_a` only). -/
def langEL : Language := ⟨false, false, false⟩
/-- Epistemic language `ELC` (`K_a`, `C_G`). -/
def langELC : Language := ⟨true, false, false⟩
/-- Epistemic language `ELD` (`K_a`, `D_G`). -/
def langELD : Language := ⟨false, true, false⟩
/-- Epistemic language `ELF` (`K_a`, `F_G`). -/
def langELF : Language := ⟨false, false, true⟩
/-- Epistemic language `ELCD` (`K_a`, `C_G`, `D_G`). -/
def langELCD : Language := ⟨true, true, false⟩
/-- Epistemic language `ELCF` (`K_a`, `C_G`, `F_G`). -/
def langELCF : Language := ⟨true, false, true⟩
/-- Epistemic language `ELDF` (`K_a`, `D_G`, `F_G`). -/
def langELDF : Language := ⟨false, true, true⟩
/-- Full epistemic language `ELCDF` (`K_a`, `C_G`, `D_G`, `F_G`). -/
def langELCDF : Language := ⟨true, true, true⟩

@[simp, grind =] theorem langEL_hasC : langEL.hasC = false := rfl
@[simp, grind =] theorem langEL_hasD : langEL.hasD = false := rfl
@[simp, grind =] theorem langEL_hasF : langEL.hasF = false := rfl
@[simp, grind =] theorem langELC_hasC : langELC.hasC = true := rfl
@[simp, grind =] theorem langELC_hasD : langELC.hasD = false := rfl
@[simp, grind =] theorem langELC_hasF : langELC.hasF = false := rfl
@[simp, grind =] theorem langELD_hasC : langELD.hasC = false := rfl
@[simp, grind =] theorem langELD_hasD : langELD.hasD = true := rfl
@[simp, grind =] theorem langELD_hasF : langELD.hasF = false := rfl
@[simp, grind =] theorem langELF_hasC : langELF.hasC = false := rfl
@[simp, grind =] theorem langELF_hasD : langELF.hasD = false := rfl
@[simp, grind =] theorem langELF_hasF : langELF.hasF = true := rfl
@[simp, grind =] theorem langELCD_hasC : langELCD.hasC = true := rfl
@[simp, grind =] theorem langELCD_hasD : langELCD.hasD = true := rfl
@[simp, grind =] theorem langELCD_hasF : langELCD.hasF = false := rfl
@[simp, grind =] theorem langELCF_hasC : langELCF.hasC = true := rfl
@[simp, grind =] theorem langELCF_hasD : langELCF.hasD = false := rfl
@[simp, grind =] theorem langELCF_hasF : langELCF.hasF = true := rfl
@[simp, grind =] theorem langELDF_hasC : langELDF.hasC = false := rfl
@[simp, grind =] theorem langELDF_hasD : langELDF.hasD = true := rfl
@[simp, grind =] theorem langELDF_hasF : langELDF.hasF = true := rfl
@[simp, grind =] theorem langELCDF_hasC : langELCDF.hasC = true := rfl
@[simp, grind =] theorem langELCDF_hasD : langELCDF.hasD = true := rfl
@[simp, grind =] theorem langELCDF_hasF : langELCDF.hasF = true := rfl
theorem langEL_le (L : Language) : langEL ≤ L := by simp
theorem le_langELCDF (L : Language) : L ≤ langELCDF := by simp

/-- Decidable syntactic membership predicate checking whether a formula belongs to `L`. -/
def Formula.inLanguage {PropVar Ag : Type*} (L : Language) : Formula PropVar Ag → Bool
  | .var _ => true | .neg φ | .know _ φ => φ.inLanguage L
  | .imp φ ψ => φ.inLanguage L && ψ.inLanguage L
  | .common _ φ => L.hasC && φ.inLanguage L
  | .dist _ φ => L.hasD && φ.inLanguage L
  | .field _ φ => L.hasF && φ.inLanguage L

/-- The subtype of formulas belonging to the epistemic sublanguage `L`. -/
abbrev LFormula (L : Language) (PropVar Ag : Type*) : Type _ :=
  {φ : Formula PropVar Ag // φ.inLanguage L = true}

section InLanguage

variable {PropVar Ag : Type*} (L : Language) (p p₀ : PropVar) (a : Ag)
  (G : Group Ag) (n : ℕ) (φ ψ : Formula PropVar Ag) (l : List (Formula PropVar Ag))

@[simp, grind =] theorem Formula.inLanguage_var :
    (Formula.var p : Formula PropVar Ag).inLanguage L = true := rfl
@[simp, grind =] theorem Formula.inLanguage_neg : φ.neg.inLanguage L = φ.inLanguage L := rfl
@[simp, grind =] theorem Formula.inLanguage_imp :
    (φ.imp ψ).inLanguage L = (φ.inLanguage L && ψ.inLanguage L) := rfl
@[simp, grind =] theorem Formula.inLanguage_know :
    (Formula.know a φ).inLanguage L = φ.inLanguage L := rfl
@[simp, grind =] theorem Formula.inLanguage_common :
    (Formula.common G φ).inLanguage L = (L.hasC && φ.inLanguage L) := rfl
@[simp, grind =] theorem Formula.inLanguage_dist :
    (Formula.dist G φ).inLanguage L = (L.hasD && φ.inLanguage L) := rfl
@[simp, grind =] theorem Formula.inLanguage_field :
    (Formula.field G φ).inLanguage L = (L.hasF && φ.inLanguage L) := rfl
@[simp, grind =] theorem Formula.inLanguage_or :
    (φ.or ψ).inLanguage L = (φ.inLanguage L && ψ.inLanguage L) := by simp [Formula.or]
@[simp, grind =] theorem Formula.inLanguage_and :
    (φ.and ψ).inLanguage L = (φ.inLanguage L && ψ.inLanguage L) := by simp [Formula.and]
@[simp, grind =] theorem Formula.inLanguage_iff :
    (φ.iff ψ).inLanguage L = (φ.inLanguage L && ψ.inLanguage L) := by
  simp only [Formula.iff_def, Formula.inLanguage_and, Formula.inLanguage_imp]
  cases φ.inLanguage L <;> cases ψ.inLanguage L <;> rfl
@[simp, grind =] theorem Formula.inLanguage_topOf :
    (Formula.topOf p : Formula PropVar Ag).inLanguage L = true := by simp [Formula.topOf]
@[simp, grind =] theorem Formula.inLanguage_botOf :
    (Formula.botOf p : Formula PropVar Ag).inLanguage L = true := by simp [Formula.botOf]
@[simp, grind =] theorem Formula.inLanguage_top [Inhabited PropVar] :
    (Formula.top : Formula PropVar Ag).inLanguage L = true := by simp [Formula.top]
@[simp, grind =] theorem Formula.inLanguage_bot [Inhabited PropVar] :
    (Formula.bot : Formula PropVar Ag).inLanguage L = true := by simp [Formula.bot]
@[simp, grind =] theorem Formula.inLanguage_conjNonempty :
    ((Formula.conjNonempty φ l).inLanguage L = true) ↔
      φ.inLanguage L = true ∧ ∀ χ ∈ l, χ.inLanguage L = true := by
  induction l generalizing φ with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem Formula.inLanguage_conjFinset {α : Type*} (s : Finset α)
    (hs : s.Nonempty) (f : α → Formula PropVar Ag) :
    ((Formula.conjFinset s hs f).inLanguage L = true) ↔ ∀ x ∈ s, (f x).inLanguage L = true := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦
    Formula.conjFinset_induction (P := fun χ ↦ χ.inLanguage L = true) s hs f h
      (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂])⟩
  exact Formula.conjFinset_elim (P := fun χ ↦ χ.inLanguage L = true → (f x).inLanguage L = true)
    s hs f hx id
    (fun _ _ ih h ↦ by simp only [Formula.inLanguage_and, Bool.and_eq_true] at h; exact ih h.1)
    (fun _ _ ih h ↦ by simp only [Formula.inLanguage_and, Bool.and_eq_true] at h; exact ih h.2) h
@[simp, grind =] theorem Formula.inLanguage_conjList :
    ((Formula.conjList p₀ l).inLanguage L = true) ↔ ∀ χ ∈ l, χ.inLanguage L = true := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem Formula.inLanguage_disjList :
    ((Formula.disjList p₀ l).inLanguage L = true) ↔ ∀ χ ∈ l, χ.inLanguage L = true := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem Formula.inLanguage_everyone :
    (Formula.everyone G φ).inLanguage L = φ.inLanguage L := by
  refine Bool.eq_iff_iff.mpr ?_; rw [Formula.everyone_def, Formula.inLanguage_conjFinset]
  exact ⟨fun h ↦ let ⟨b, hb⟩ := G.exists_mem; h b hb, fun h _ _ ↦ h⟩
@[simp, grind =] theorem Formula.inLanguage_iterEveryone :
    (Formula.iterEveryone G n φ).inLanguage L = φ.inLanguage L := by
  induction n with | zero => rfl | succ _ ih => simp [ih]
@[simp, grind =] theorem Formula.inLanguage_langELCDF : φ.inLanguage langELCDF = true := by
  induction φ <;> simp_all

end InLanguage

/-- Monotonicity of language membership along `L₁ ≤ L₂`. -/
theorem Formula.inLanguage_mono {PropVar Ag : Type*} {L₁ L₂ : Language}
    (h : L₁ ≤ L₂) {φ : Formula PropVar Ag} (hφ : φ.inLanguage L₁ = true) :
    φ.inLanguage L₂ = true := by
  induction φ with
  | var _ => rfl | neg _ ih | know _ _ ih => exact ih hφ
  | imp _ _ ihφ ihψ =>
    simp only [Formula.inLanguage_imp, Bool.and_eq_true] at hφ ⊢; exact ⟨ihφ hφ.1, ihψ hφ.2⟩
  | common _ _ ih =>
    simp only [Formula.inLanguage_common, Bool.and_eq_true] at hφ ⊢; exact ⟨h.1 hφ.1, ih hφ.2⟩
  | dist _ _ ih =>
    simp only [Formula.inLanguage_dist, Bool.and_eq_true] at hφ ⊢; exact ⟨h.2.1 hφ.1, ih hφ.2⟩
  | field _ _ ih =>
    simp only [Formula.inLanguage_field, Bool.and_eq_true] at hφ ⊢; exact ⟨h.2.2 hφ.1, ih hφ.2⟩

/-- Inclusion map between formula subtypes associated with `L₁ ≤ L₂`. -/
def LFormula.castLE {PropVar Ag : Type*} {L₁ L₂ : Language} (h : L₁ ≤ L₂)
    (φ : LFormula L₁ PropVar Ag) : LFormula L₂ PropVar Ag := ⟨φ.1, Formula.inLanguage_mono h φ.2⟩
@[simp, grind =] theorem LFormula.coe_castLE {PropVar Ag : Type*}
    {L₁ L₂ : Language} (h : L₁ ≤ L₂) (φ : LFormula L₁ PropVar Ag) :
    (LFormula.castLE h φ : Formula PropVar Ag) = φ.1 := rfl

/-! ### Weighted Similarity Models and Tarskian Semantics -/

/-- A weighted similarity model `(W, A, E, C, ν)` with nonempty state domain `World`, ability set
`Ability`, symmetric positive similarity-edge labeling `edge`, capability assignment `cap`, and
valuation `val`. -/
structure SimilarityModel.{u, v, w, w'} (PropVar : Type u) (Ag : Type v) :
    Type (max u v (w + 1) (w' + 1)) where
  /-- Nonempty domain of states `W`. -/
  World : Type w
  /-- Nonemptiness of the state domain `W`. -/
  world_nonempty : Nonempty World
  /-- Arbitrary set of abstract epistemic abilities `A` (empty, finite, or infinite). -/
  Ability : Type w'
  /-- Edge function `E : W × W → ℘(A)`. -/
  edge : World → World → Set Ability
  /-- Capability function `C : Ag → ℘(A)`. -/
  cap : Ag → Set Ability
  /-- Valuation `ν : W → ℘(Prop)`. -/
  val : World → Set PropVar
  /-- Positivity: if `E(s, t) = A`, then `s = t`. -/
  positivity : ∀ s t : World, edge s t = Set.univ → s = t
  /-- Symmetry: `E(s, t) = E(t, s)`. -/
  symm : ∀ s t : World, edge s t = edge t s

/-- The state domain `M.World` of every similarity model is nonempty. -/
instance instNonemptySimilarityModelWorld {PropVar : Type*} {Ag : Type*}
    (M : SimilarityModel PropVar Ag) : Nonempty M.World := M.world_nonempty

/-- Universe lift of a similarity model along `ULift.{w₁} M.World` and `ULift.{w₂} M.Ability`,
preserving positivity, symmetry, and satisfaction. -/
def SimilarityModel.ulift.{w₁, w₂, u, v, w, w'} {PropVar : Type u} {Ag : Type v}
    (M : SimilarityModel.{u, v, w, w'} PropVar Ag) :
    SimilarityModel.{u, v, max w w₁, max w' w₂} PropVar Ag where
  World := ULift.{w₁} M.World
  world_nonempty := Nonempty.map ULift.up M.world_nonempty
  Ability := ULift.{w₂} M.Ability
  edge s t := ULift.down ⁻¹' M.edge s.down t.down
  cap a := ULift.down ⁻¹' M.cap a
  val s := M.val s.down
  positivity s t h := ULift.ext <| M.positivity s.down t.down <|
    Set.eq_univ_of_forall fun x ↦ by
      have hx : ULift.up.{w₂} x ∈ ULift.down ⁻¹' M.edge s.down t.down := h.symm ▸ trivial
      exact hx
  symm s t := by simp [M.symm s.down t.down]

namespace SimilarityModel

universe u v w w' w₁ w₂

section Individual

variable {PropVar : Type u} {Ag : Type v} (M : SimilarityModel.{u, v, w, w'} PropVar Ag)

/-- Individual epistemic indistinguishability relation `C(a) ⊆ E(s, t)`. -/
def indRel (a : Ag) (s t : M.World) : Prop := M.cap a ⊆ M.edge s t
theorem indRel_def (a : Ag) (s t : M.World) : M.indRel a s t = (M.cap a ⊆ M.edge s t) := rfl
@[simp, grind =] theorem indRel_iff (a : Ag) (s t : M.World) :
    M.indRel a s t ↔ M.cap a ⊆ M.edge s t := Iff.rfl
theorem indRel_symm {a : Ag} {s t : M.World} (h : M.indRel a s t) : M.indRel a t s := by
  simpa [M.symm t s] using h

end Individual

section GroupSemantics

variable {PropVar : Type u} {Ag : Type v}
  (M : SimilarityModel.{u, v, w, w'} PropVar Ag)

/-- Pooled group capability set `⋃_{a ∈ G} C(a)` interpreting distributed knowledge. -/
def distCap (G : Group Ag) : Set M.Ability := ⋃ a ∈ G.carrier, M.cap a
/-- Shared group capability set `⋂_{a ∈ G} C(a)` interpreting field knowledge. -/
def fieldCap (G : Group Ag) : Set M.Ability := ⋂ a ∈ G.carrier, M.cap a
/-- Distributed-knowledge indistinguishability relation `(⋃_{a ∈ G} C(a)) ⊆ E(s, t)`. -/
def distRel (G : Group Ag) (s t : M.World) : Prop := M.distCap G ⊆ M.edge s t
/-- Field-knowledge indistinguishability relation `(⋂_{a ∈ G} C(a)) ⊆ E(s, t)`. -/
def fieldRel (G : Group Ag) (s t : M.World) : Prop := M.fieldCap G ⊆ M.edge s t
/-- Single `G`-step relation `∃ a ∈ G, C(a) ⊆ E(s, t)` underlying mutual and common knowledge. -/
def groupStep (G : Group Ag) (s t : M.World) : Prop := ∃ a ∈ G.carrier, M.cap a ⊆ M.edge s t

theorem distCap_def (G : Group Ag) : M.distCap G = ⋃ a ∈ G.carrier, M.cap a := rfl
theorem fieldCap_def (G : Group Ag) : M.fieldCap G = ⋂ a ∈ G.carrier, M.cap a := rfl
theorem distRel_def (G : Group Ag) (s t : M.World) : M.distRel G s t = (M.distCap G ⊆ M.edge s t) :=
  rfl
theorem fieldRel_def (G : Group Ag) (s t : M.World) :
    M.fieldRel G s t = (M.fieldCap G ⊆ M.edge s t) := rfl
theorem groupStep_def (G : Group Ag) (s t : M.World) :
    M.groupStep G s t = (∃ a ∈ G.carrier, M.cap a ⊆ M.edge s t) := rfl
@[simp, grind =] theorem mem_distCap_iff (G : Group Ag) (x : M.Ability) :
    x ∈ M.distCap G ↔ ∃ a ∈ G, x ∈ M.cap a := by simp [distCap]
@[simp, grind =] theorem mem_fieldCap_iff (G : Group Ag) (x : M.Ability) :
    x ∈ M.fieldCap G ↔ ∀ a ∈ G, x ∈ M.cap a := by simp [fieldCap]
@[simp, grind =] theorem distCap_singleton (a : Ag) : M.distCap (Group.singleton a) = M.cap a := by
  ext x; simp
@[simp, grind =] theorem fieldCap_singleton (a : Ag) :
    M.fieldCap (Group.singleton a) = M.cap a := by ext x; simp
theorem distCap_mono {G H : Group Ag} (h : G ⊆ H) : M.distCap G ⊆ M.distCap H := fun x hx ↦ by
  rcases (M.mem_distCap_iff G x).mp hx with ⟨a, ha, hax⟩
  exact (M.mem_distCap_iff H x).mpr ⟨a, h ha, hax⟩
theorem fieldCap_anti {G H : Group Ag} (h : H ⊆ G) : M.fieldCap G ⊆ M.fieldCap H := fun x hx ↦
  (M.mem_fieldCap_iff H x).mpr fun a ha ↦ (M.mem_fieldCap_iff G x).mp hx a (h ha)
@[simp, grind =] theorem distRel_iff (G : Group Ag) (s t : M.World) :
    M.distRel G s t ↔ M.distCap G ⊆ M.edge s t := Iff.rfl
theorem distRel_iff_forall (G : Group Ag) (s t : M.World) :
    M.distRel G s t ↔ ∀ a ∈ G, M.cap a ⊆ M.edge s t := by simp [distRel, distCap]
@[simp, grind =] theorem fieldRel_iff (G : Group Ag) (s t : M.World) :
    M.fieldRel G s t ↔ M.fieldCap G ⊆ M.edge s t := Iff.rfl
@[simp, grind =] theorem groupStep_iff (G : Group Ag) (s t : M.World) :
    M.groupStep G s t ↔ ∃ a ∈ G, M.cap a ⊆ M.edge s t := by simp [groupStep]
theorem distRel_symm {G : Group Ag} {s t : M.World} (h : M.distRel G s t) : M.distRel G t s := by
  simpa [M.symm t s] using h
theorem fieldRel_symm {G : Group Ag} {s t : M.World} (h : M.fieldRel G s t) : M.fieldRel G t s := by
  simpa [M.symm t s] using h
theorem groupStep_symm {G : Group Ag} {s t : M.World} (h : M.groupStep G s t) :
    M.groupStep G t s := by rcases h with ⟨a, ha, hcap⟩; exact ⟨a, ha, M.symm s t ▸ hcap⟩

/-- Tarskian satisfaction `M, s ⊨ φ` in a weighted similarity model `M`. -/
def Satisfies (s : M.World) : Formula PropVar Ag → Prop
  | .var p => p ∈ M.val s
  | .neg ψ => ¬ Satisfies s ψ
  | .imp ψ χ => Satisfies s ψ → Satisfies s χ
  | .know a ψ => ∀ t : M.World, M.cap a ⊆ M.edge s t → Satisfies t ψ
  | .common G ψ => ∀ n : ℕ, 0 < n → Satisfies s (Formula.iterEveryone G n ψ)
  | .dist G ψ => ∀ t : M.World, (⋃ a ∈ G.carrier, M.cap a) ⊆ M.edge s t → Satisfies t ψ
  | .field G ψ => ∀ t : M.World, (⋂ a ∈ G.carrier, M.cap a) ⊆ M.edge s t → Satisfies t ψ
termination_by φ => (φ.commonDepth, φ.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · cases Nat.lt_or_eq_of_le (Nat.le_max_left ψ.commonDepth χ.commonDepth) with
    | inl h => exact Prod.Lex.left _ _ h
    | inr h => rw [h]; exact Prod.Lex.right _ (by simp; omega)
  · cases Nat.lt_or_eq_of_le (Nat.le_max_right ψ.commonDepth χ.commonDepth) with
    | inl h => exact Prod.Lex.left _ _ h
    | inr h => rw [h]; exact Prod.Lex.right _ (by simp; omega)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left; simp
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)

@[simp, grind =] theorem satisfies_var (s : M.World) (p : PropVar) :
    M.Satisfies s (.var p) ↔ p ∈ M.val s := by rw [Satisfies.eq_1]
@[simp, grind =] theorem satisfies_neg (s : M.World) (ψ : Formula PropVar Ag) :
    M.Satisfies s (.neg ψ) ↔ ¬ M.Satisfies s ψ := by rw [Satisfies.eq_2]
@[simp, grind =] theorem satisfies_imp (s : M.World) (ψ χ : Formula PropVar Ag) :
    M.Satisfies s (.imp ψ χ) ↔ (M.Satisfies s ψ → M.Satisfies s χ) := by rw [Satisfies.eq_3]
@[simp, grind =] theorem satisfies_know (s : M.World) (a : Ag) (ψ : Formula PropVar Ag) :
    M.Satisfies s (.know a ψ) ↔ ∀ t : M.World, M.cap a ⊆ M.edge s t → M.Satisfies t ψ := by
  rw [Satisfies.eq_4]
@[simp, grind =] theorem satisfies_common (s : M.World) (G : Group Ag) (ψ : Formula PropVar Ag) :
    M.Satisfies s (.common G ψ) ↔
      ∀ n : ℕ, 0 < n → M.Satisfies s (Formula.iterEveryone G n ψ) := by rw [Satisfies.eq_5]
@[simp, grind =] theorem satisfies_dist (s : M.World) (G : Group Ag) (ψ : Formula PropVar Ag) :
    M.Satisfies s (.dist G ψ) ↔ ∀ t : M.World, M.distCap G ⊆ M.edge s t → M.Satisfies t ψ := by
  rw [Satisfies.eq_6, distCap]
@[simp, grind =] theorem satisfies_field (s : M.World) (G : Group Ag) (ψ : Formula PropVar Ag) :
    M.Satisfies s (.field G ψ) ↔ ∀ t : M.World, M.fieldCap G ⊆ M.edge s t → M.Satisfies t ψ := by
  rw [Satisfies.eq_7, fieldCap]
@[simp, grind =] theorem satisfies_or (s : M.World) (ψ χ : Formula PropVar Ag) :
    M.Satisfies s (ψ.or χ) ↔ M.Satisfies s ψ ∨ M.Satisfies s χ := by
  classical simp only [Formula.or_def, satisfies_imp, satisfies_neg]; tauto
@[simp, grind =] theorem satisfies_and (s : M.World) (ψ χ : Formula PropVar Ag) :
    M.Satisfies s (ψ.and χ) ↔ M.Satisfies s ψ ∧ M.Satisfies s χ := by
  classical simp only [Formula.and_def, satisfies_neg, satisfies_imp]; tauto
@[simp, grind =] theorem satisfies_iff (s : M.World) (ψ χ : Formula PropVar Ag) :
    M.Satisfies s (ψ.iff χ) ↔ (M.Satisfies s ψ ↔ M.Satisfies s χ) := by
  simp only [Formula.iff_def, satisfies_and, satisfies_imp]; tauto
@[simp] theorem satisfies_topOf (s : M.World) (p : PropVar) : M.Satisfies s (Formula.topOf p) := by
  simp [Formula.topOf]
@[simp] theorem satisfies_botOf (s : M.World) (p : PropVar) :
    ¬ M.Satisfies s (Formula.botOf p) := by simp [Formula.botOf]
@[simp] theorem satisfies_top [Inhabited PropVar] (s : M.World) : M.Satisfies s Formula.top := by
  simp [Formula.top]
@[simp] theorem satisfies_bot [Inhabited PropVar] (s : M.World) : ¬ M.Satisfies s Formula.bot := by
  simp [Formula.bot]
@[simp, grind =] theorem satisfies_conjNonempty (s : M.World) (φ : Formula PropVar Ag)
    (l : List (Formula PropVar Ag)) :
    M.Satisfies s (Formula.conjNonempty φ l) ↔
      M.Satisfies s φ ∧ ∀ ψ ∈ l, M.Satisfies s ψ := by
  induction l generalizing φ with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem satisfies_conjFinset {α : Type*} (s : M.World) (uSet : Finset α)
    (hu : uSet.Nonempty) (f : α → Formula PropVar Ag) :
    M.Satisfies s (Formula.conjFinset uSet hu f) ↔ ∀ x ∈ uSet, M.Satisfies s (f x) := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦
    Formula.conjFinset_induction (P := M.Satisfies s) uSet hu f h
      (fun φ ψ hφ hψ ↦ (M.satisfies_and s φ ψ).mpr ⟨hφ, hψ⟩)⟩
  exact Formula.conjFinset_elim (P := fun χ ↦ M.Satisfies s χ → M.Satisfies s (f x))
    uSet hu f hx id
    (fun φ ψ ih hφψ ↦ ih ((M.satisfies_and s φ ψ).mp hφψ).1)
    (fun φ ψ ih hφψ ↦ ih ((M.satisfies_and s φ ψ).mp hφψ).2) h
@[simp, grind =] theorem satisfies_conjList (s : M.World) (p₀ : PropVar)
    (l : List (Formula PropVar Ag)) :
    M.Satisfies s (Formula.conjList p₀ l) ↔ ∀ φ ∈ l, M.Satisfies s φ := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem satisfies_disjList (s : M.World) (p₀ : PropVar)
    (l : List (Formula PropVar Ag)) :
    M.Satisfies s (Formula.disjList p₀ l) ↔ ∃ φ ∈ l, M.Satisfies s φ := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]
@[simp, grind =] theorem satisfies_everyone (s : M.World) (G : Group Ag)
    (ψ : Formula PropVar Ag) :
    M.Satisfies s (Formula.everyone G ψ) ↔ ∀ a ∈ G, M.Satisfies s (.know a ψ) := by
  simp [Formula.everyone]

/-- Mutual knowledge `E_G ψ` holds at `s` iff `ψ` holds at every one-step `G`-successor of `s`. -/
theorem satisfies_everyone_iff_groupStep (s : M.World) (G : Group Ag) (ψ : Formula PropVar Ag) :
    M.Satisfies s (Formula.everyone G ψ) ↔ ∀ t : M.World, M.groupStep G s t → M.Satisfies t ψ := by
  simp only [satisfies_everyone, satisfies_know, groupStep_iff]
  exact ⟨fun h t ⟨a, ha, hcap⟩ ↦ h a ha t hcap, fun h a ha t hcap ↦ h t ⟨a, ha, hcap⟩⟩

private def iterGroupStep (G : Group Ag) : ℕ → M.World → M.World → Prop
  | 0, s, t => s = t | n + 1, s, u => ∃ t : M.World, M.groupStep G s t ∧ iterGroupStep G n t u

private lemma satisfies_iterEveryone_iff_iterGroupStep (G : Group Ag) (n : ℕ)
    (ψ : Formula PropVar Ag) (s : M.World) :
    M.Satisfies s (Formula.iterEveryone G n ψ) ↔
      ∀ u : M.World, iterGroupStep M G n s u → M.Satisfies u ψ := by
  induction n generalizing s with
  | zero => simp [iterGroupStep]
  | succ n ih =>
    rw [Formula.iterEveryone_succ, M.satisfies_everyone_iff_groupStep]
    exact ⟨fun h u ⟨t, hst, htu⟩ ↦ (ih t).mp (h t hst) u htu,
      fun h t hst ↦ (ih t).mpr fun u htu ↦ h u ⟨t, hst, htu⟩⟩

private lemma iterGroupStep_of_add (G : Group Ag) :
    ∀ (m n : ℕ) {s t u : M.World},
      iterGroupStep M G m s t → iterGroupStep M G n t u → iterGroupStep M G (m + n) s u
  | 0, _, _, _, _, rfl, htu => by simpa using htu
  | m + 1, n, _, _, _, ⟨w, hsw, hwt⟩, htu => by
    rw [Nat.succ_add]; exact ⟨w, hsw, iterGroupStep_of_add G m n hwt htu⟩

private lemma transGen_iff_exists_iterGroupStep (G : Group Ag) (s u : M.World) :
    Relation.TransGen (M.groupStep G) s u ↔ ∃ n : ℕ, 0 < n ∧ iterGroupStep M G n s u := by
  constructor
  · intro h; induction h with
    | @single b hsb => exact ⟨1, Nat.zero_lt_one, ⟨b, hsb, rfl⟩⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨n, hn, hsn⟩
      exact ⟨n + 1, Nat.succ_pos n, iterGroupStep_of_add M G n 1 hsn ⟨c, hbc, rfl⟩⟩
  · rintro ⟨n, hn, hpath⟩; induction n generalizing s with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ n ih =>
      rcases hpath with ⟨t, hst, htu⟩
      cases n with
      | zero => cases htu; exact Relation.TransGen.single hst
      | succ m => exact Relation.TransGen.head hst (ih t (Nat.succ_pos m) htu)

/-- Positive-length `G`-path characterization of common knowledge (`Relation.TransGen`). -/
theorem satisfies_common_iff_transGen (s : M.World) (G : Group Ag) (ψ : Formula PropVar Ag) :
    M.Satisfies s (.common G ψ) ↔
      ∀ t : M.World, Relation.TransGen (M.groupStep G) s t → M.Satisfies t ψ := by
  rw [satisfies_common]; refine ⟨fun h t hpath ↦ ?_, fun h n hn ↦ ?_⟩
  · rcases (transGen_iff_exists_iterGroupStep M G s t).mp hpath with ⟨n, hn, hiter⟩
    exact (satisfies_iterEveryone_iff_iterGroupStep M G n ψ s).mp (h n hn) t hiter
  · exact (satisfies_iterEveryone_iff_iterGroupStep M G n ψ s).mpr fun t hiter ↦
      h t ((transGen_iff_exists_iterGroupStep M G s t).mpr ⟨n, hn, hiter⟩)

private lemma ulift_preimage_subset_iff {α : Type w'} (S T : Set α) :
    (ULift.down.{w₂} ⁻¹' S ⊆ ULift.down.{w₂} ⁻¹' T) ↔ S ⊆ T :=
  ⟨fun h x hx ↦ @h (ULift.up x) hx, Set.preimage_mono⟩

private lemma ulift_distCap (G : Group Ag) :
    (M.ulift.{w₁, w₂, u, v, w, w'}).distCap G = ULift.down ⁻¹' M.distCap G := by
  ext x; rw [mem_distCap_iff]; exact (M.mem_distCap_iff G x.down).symm

private lemma ulift_fieldCap (G : Group Ag) :
    (M.ulift.{w₁, w₂, u, v, w, w'}).fieldCap G = ULift.down ⁻¹' M.fieldCap G := by
  ext x; rw [mem_fieldCap_iff]; exact (M.mem_fieldCap_iff G x.down).symm

private lemma satisfies_ulift_aux :
    ∀ (m : ℕ) (φ : Formula PropVar Ag), φ.commonDepth ≤ m →
      ∀ s : (M.ulift.{w₁, w₂, u, v, w, w'}).World,
        (M.ulift.{w₁, w₂, u, v, w, w'}).Satisfies s φ ↔ M.Satisfies s.down φ := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ihm =>
    intro φ hm; induction φ with
    | var p => intro s; rw [satisfies_var, satisfies_var]; rfl
    | neg ψ ih => intro s; simp [ih hm s]
    | imp ψ χ ihψ ihχ =>
      intro s
      simp [ihψ (le_trans (Nat.le_max_left _ _) hm) s, ihχ (le_trans (Nat.le_max_right _ _) hm) s]
    | know a ψ ih =>
      intro s; simp only [satisfies_know]
      exact ⟨fun h t hc ↦ (ih hm (.up t)).mp (h (.up t) ((ulift_preimage_subset_iff _ _).mpr hc)),
        fun h t hc ↦ (ih hm t).mpr (h t.down ((ulift_preimage_subset_iff _ _).mp hc))⟩
    | common G ψ _ =>
      intro s; simp only [satisfies_common]
      refine forall_congr' fun n ↦ imp_congr_right fun _ ↦ ?_
      exact ihm ψ.commonDepth (by simp at hm; omega) (Formula.iterEveryone G n ψ) (by simp) s
    | dist G ψ ih =>
      intro s; simp only [satisfies_dist, ulift_distCap]
      exact ⟨fun h t hc ↦ (ih hm (.up t)).mp (h (.up t) ((ulift_preimage_subset_iff _ _).mpr hc)),
        fun h t hc ↦ (ih hm t).mpr (h t.down ((ulift_preimage_subset_iff _ _).mp hc))⟩
    | field G ψ ih =>
      intro s; simp only [satisfies_field, ulift_fieldCap]
      exact ⟨fun h t hc ↦ (ih hm (.up t)).mp (h (.up t) ((ulift_preimage_subset_iff _ _).mpr hc)),
        fun h t hc ↦ (ih hm t).mpr (h t.down ((ulift_preimage_subset_iff _ _).mp hc))⟩

/-- Lifting a similarity model via `SimilarityModel.ulift` preserves formula satisfaction. -/
@[simp, grind =] theorem satisfies_ulift_iff (s : (M.ulift.{w₁, w₂, u, v, w, w'}).World)
    (φ : Formula PropVar Ag) :
    (M.ulift.{w₁, w₂, u, v, w, w'}).Satisfies s φ ↔ M.Satisfies s.down φ :=
  satisfies_ulift_aux M φ.commonDepth φ le_rfl s

/-- Satisfaction of a set of formulas `Φ` at a state `s` in a similarity model `M`. -/
def SatisfiesSet (s : M.World) (Φ : Set (Formula PropVar Ag)) : Prop := ∀ φ ∈ Φ, M.Satisfies s φ
theorem satisfiesSet_def (s : M.World) (Φ : Set (Formula PropVar Ag)) :
    M.SatisfiesSet s Φ = (∀ φ ∈ Φ, M.Satisfies s φ) := rfl
@[simp, grind =] theorem satisfiesSet_iff (s : M.World) (Φ : Set (Formula PropVar Ag)) :
    M.SatisfiesSet s Φ ↔ ∀ φ ∈ Φ, M.Satisfies s φ := Iff.rfl
@[grind =] theorem satisfiesSet_ulift_iff (s : (M.ulift.{w₁, w₂, u, v, w, w'}).World)
    (Φ : Set (Formula PropVar Ag)) :
    (M.ulift.{w₁, w₂, u, v, w, w'}).SatisfiesSet s Φ ↔ M.SatisfiesSet s.down Φ := by simp

end GroupSemantics

end SimilarityModel

/-- Satisfiability of a single formula `φ` in some similarity model at universes `(w, w')`. -/
def IsSatisfiable.{u, v, w, w'} {PropVar : Type u} {Ag : Type v} (φ : Formula PropVar Ag) : Prop :=
  ∃ (M : SimilarityModel.{u, v, w, w'} PropVar Ag) (s : M.World), M.Satisfies s φ

/-- Satisfiability of a set of formulas `Φ` in some similarity model at universes `(w, w')`. -/
def IsSetSatisfiable.{u, v, w, w'} {PropVar : Type u} {Ag : Type v}
    (Φ : Set (Formula PropVar Ag)) : Prop :=
  ∃ (M : SimilarityModel.{u, v, w, w'} PropVar Ag) (s : M.World), M.SatisfiesSet s Φ

/-- Validity of a formula `φ` across all similarity models at universes `(w, w')`. -/
def IsValid.{u, v, w, w'} {PropVar : Type u} {Ag : Type v} (φ : Formula PropVar Ag) : Prop :=
  ∀ (M : SimilarityModel.{u, v, w, w'} PropVar Ag) (s : M.World), M.Satisfies s φ

/-- Semantic entailment `Φ ⊨ φ` across all similarity models at universes `(w, w')`. -/
def SemanticallyEntails.{u, v, w, w'} {PropVar : Type u} {Ag : Type v}
    (Φ : Set (Formula PropVar Ag)) (φ : Formula PropVar Ag) : Prop :=
  ∀ (M : SimilarityModel.{u, v, w, w'} PropVar Ag) (s : M.World),
    M.SatisfiesSet s Φ → M.Satisfies s φ

section MetaSemantics

universe u v w w' w₁ w₂

variable {PropVar : Type u} {Ag : Type v}

theorem isSatisfiable_def (φ : Formula PropVar Ag) :
    IsSatisfiable.{u, v, w, w'} φ ↔
      ∃ (M : SimilarityModel.{u, v, w, w'} PropVar Ag) (s : M.World), M.Satisfies s φ := Iff.rfl
theorem isSetSatisfiable_def (Φ : Set (Formula PropVar Ag)) :
    IsSetSatisfiable.{u, v, w, w'} Φ ↔
      ∃ (M : SimilarityModel.{u, v, w, w'} PropVar Ag) (s : M.World), M.SatisfiesSet s Φ := Iff.rfl
theorem isValid_def (φ : Formula PropVar Ag) :
    IsValid.{u, v, w, w'} φ ↔
      ∀ (M : SimilarityModel.{u, v, w, w'} PropVar Ag) (s : M.World), M.Satisfies s φ := Iff.rfl
theorem semanticallyEntails_def (Φ : Set (Formula PropVar Ag)) (φ : Formula PropVar Ag) :
    SemanticallyEntails.{u, v, w, w'} Φ φ ↔
      ∀ (M : SimilarityModel.{u, v, w, w'} PropVar Ag) (s : M.World),
        M.SatisfiesSet s Φ → M.Satisfies s φ := Iff.rfl

/-- Satisfiability transfers upward across universe levels via `SimilarityModel.ulift`. -/
theorem IsSatisfiable.ulift {φ : Formula PropVar Ag} (h : IsSatisfiable.{u, v, w, w'} φ) :
    IsSatisfiable.{u, v, max w w₁, max w' w₂} φ :=
  let ⟨M, s, hs⟩ := h
  ⟨M.ulift.{w₁, w₂, u, v, w, w'}, ULift.up s,
    (SimilarityModel.satisfies_ulift_iff M (ULift.up s) φ).mpr hs⟩

/-- Set satisfiability transfers upward across universe levels via `SimilarityModel.ulift`. -/
theorem IsSetSatisfiable.ulift {Φ : Set (Formula PropVar Ag)}
    (h : IsSetSatisfiable.{u, v, w, w'} Φ) : IsSetSatisfiable.{u, v, max w w₁, max w' w₂} Φ :=
  let ⟨M, s, hs⟩ := h
  ⟨M.ulift.{w₁, w₂, u, v, w, w'}, ULift.up s,
    (SimilarityModel.satisfiesSet_ulift_iff M (ULift.up s) Φ).mpr hs⟩

/-- Validity at higher universes restricts downward via `SimilarityModel.ulift`. -/
theorem IsValid.of_max {φ : Formula PropVar Ag}
    (h : IsValid.{u, v, max w w₁, max w' w₂} φ) : IsValid.{u, v, w, w'} φ := fun M s ↦
  (SimilarityModel.satisfies_ulift_iff M (ULift.up s) φ).mp
    (h (M.ulift.{w₁, w₂, u, v, w, w'}) (ULift.up s))

/-- Semantic entailment at higher universes restricts downward via `SimilarityModel.ulift`. -/
theorem SemanticallyEntails.of_max {Φ : Set (Formula PropVar Ag)} {φ : Formula PropVar Ag}
    (h : SemanticallyEntails.{u, v, max w w₁, max w' w₂} Φ φ) :
    SemanticallyEntails.{u, v, w, w'} Φ φ := fun M s hs ↦
  (SimilarityModel.satisfies_ulift_iff M (ULift.up s) φ).mp
    (h (M.ulift.{w₁, w₂, u, v, w, w'}) (ULift.up s)
      ((SimilarityModel.satisfiesSet_ulift_iff M (ULift.up s) Φ).mpr hs))

theorem isValid_iff_not_isSatisfiable_neg (φ : Formula PropVar Ag) :
    IsValid.{u, v, w, w'} φ ↔ ¬ IsSatisfiable.{u, v, w, w'} φ.neg := by
  classical simp [IsValid, IsSatisfiable]
theorem isValid_iff_semanticallyEntails_empty (φ : Formula PropVar Ag) :
    IsValid.{u, v, w, w'} φ ↔ SemanticallyEntails.{u, v, w, w'} ∅ φ := by
  simp [IsValid, SemanticallyEntails]
theorem semanticallyEntails_iff_not_isSetSatisfiable_insert_neg
    (Φ : Set (Formula PropVar Ag)) (φ : Formula PropVar Ag) :
    SemanticallyEntails.{u, v, w, w'} Φ φ ↔
      ¬ IsSetSatisfiable.{u, v, w, w'} (insert φ.neg Φ) := by
  classical
  simp only [SemanticallyEntails, IsSetSatisfiable, SimilarityModel.satisfiesSet_iff,
    Set.mem_insert_iff, forall_eq_or_imp, SimilarityModel.satisfies_neg]
  exact ⟨fun h ⟨M, s, hneg, hΦ⟩ ↦ hneg (h M s hΦ),
    fun h M s hΦ ↦ Classical.byContradiction fun hneg ↦ h ⟨M, s, hneg, hΦ⟩⟩

end MetaSemantics

end Papers.arxiv_2407_00687
