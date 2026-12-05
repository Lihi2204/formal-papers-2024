module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Navid Talebanfard,
   "Bounded-Depth Frege Lower Bounds for Random 3-CNFs via Deterministic Restrictions",
   arXiv:2403.02275, https://arxiv.org/abs/2403.02275. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02275.WeakExpander
public import Papers.arxiv_2403_02275.Frege
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Random 3-CNFs: Unsatisfiability, Boundary Expansion, and 3-XOR Encoding

Formalizes the probabilistic foundation used in Theorem 1 (`new1.tex:88-90, 381-384`) of
S. Gryaznov and N. Talebanfard, *Bounded-Depth Frege Lower Bounds for Random 3-CNFs via
Deterministic
Restrictions* (`arXiv:2403.02275`):

* Uniform random 3-CNF model `Fin m → ThreeClause n` (each clause chooses 3 distinct variables in
  `Fin n` and 3 literal signs uniformly and independently).
* Translation `toCNF` to `Cslib.Logic.PL.CNF (Fin n)` and `toLinearSystem` to a 3-XOR
  `LinearSystem (Fin m) (Fin n)` with identical incidence graph such that every model of
  `toLinearSystem F` satisfies `toCNF F` (`new1.tex:383`).
* Exact first-moment proofs (under standard Lean axioms) that for any `C ≥ 8 * Real.log 2`, with
  `m = ⌈C * n⌉` clauses, a uniformly random 3-CNF `F : Fin m → ThreeClause n` is both unsatisfiable
  and `(⌊δ * n⌋, 3, 1/2)`-boundary expanding with probability tending to `1` as `n → ∞`
  (`random3CNF_unsat_and_boundaryExpander_whp`).
-/

public section

namespace Papers.arxiv_2403_02275

open Cslib Cslib.Logic.PL Finset Filter

/-! ### 3-clauses, random 3-CNFs, and 3-XOR linear systems -/

/-- A 3-clause over `Fin n` consisting of three distinct variables and three literal signs. -/
@[ext]
structure ThreeClause (n : ℕ) where
  /-- First variable. -/
  v₁ : Fin n
  /-- Second variable. -/
  v₂ : Fin n
  /-- Third variable. -/
  v₃ : Fin n
  /-- Distinctness `v₁ ≠ v₂`. -/
  h₁₂ : v₁ ≠ v₂
  /-- Distinctness `v₁ ≠ v₃`. -/
  h₁₃ : v₁ ≠ v₃
  /-- Distinctness `v₂ ≠ v₃`. -/
  h₂₃ : v₂ ≠ v₃
  /-- Sign of `v₁` (`true` = positive literal, `false` = negated literal). -/
  s₁ : Bool
  /-- Sign of `v₂`. -/
  s₂ : Bool
  /-- Sign of `v₃`. -/
  s₃ : Bool
  deriving DecidableEq

namespace ThreeClause

/-- The 3-element set of variables occurring in `c`. -/
@[expose] def vars {n : ℕ} (c : ThreeClause n) : Finset (Fin n) :=
  {c.v₁, c.v₂, c.v₃}

theorem card_vars {n : ℕ} (c : ThreeClause n) : #c.vars = 3 := by
  simp [vars, c.h₁₂, c.h₁₃, c.h₂₃]

/-- Convert a `ThreeClause n` to a `Cslib.Logic.PL.Clause (Fin n)`. -/
@[expose] def toClause {n : ℕ} (c : ThreeClause n) : Clause (Fin n) :=
  [(c.v₁, c.s₁), (c.v₂, c.s₂), (c.v₃, c.s₃)]

theorem length_toClause {n : ℕ} (c : ThreeClause n) : c.toClause.length = 3 := rfl

/-- Variables of `c.toClause` equal `c.vars`. -/
theorem vars_toClause {n : ℕ} (c : ThreeClause n) :
    c.toClause.toFinset.image Prod.fst = c.vars := by
  ext v
  simp [toClause, vars]

/-- The 3-XOR parity equation associated to `c` (`new1.tex:383`):
`x_{v₁} ⊕ x_{v₂} ⊕ x_{v₃} = s₁ ⊕ s₂ ⊕ s₃`. -/
@[expose] def toParityEq {n : ℕ} (c : ThreeClause n) : ParityEquation (Fin n) :=
  ⟨c.vars, xor c.s₁ (xor c.s₂ c.s₃)⟩

/-- Every assignment satisfying `c.toParityEq` satisfies `c.toClause`. -/
theorem eval_toClause_of_parityEq {n : ℕ} (c : ThreeClause n) {α : Fin n → Bool}
    (h : parityOn c.toParityEq.vars α = c.toParityEq.rhs) :
    c.toClause.eval α = true := by
  have hp : parityOn c.vars α = xor (α c.v₁) (xor (α c.v₂) (α c.v₃)) := by
    rw [vars]
    have h1 : c.v₁ ∉ ({c.v₂, c.v₃} : Finset (Fin n)) := by
      simp [c.h₁₂, c.h₁₃]
    have h2 : c.v₂ ∉ ({c.v₃} : Finset (Fin n)) := by simp [c.h₂₃]
    rw [parityOn_insert h1, parityOn_insert h2, parityOn_singleton]
  simp only [toParityEq] at h
  rw [hp] at h
  simp only [toClause, Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false]
  cases h1 : α c.v₁ <;> cases h2 : α c.v₂ <;> cases h3 : α c.v₃ <;>
    cases hs1 : c.s₁ <;> cases hs2 : c.s₂ <;> cases hs3 : c.s₃ <;>
    simp_all

/-- Equivalence identifying `ThreeClause n` with distinct triples times `Bool³`. -/
def equivTripleBool (n : ℕ) :
    ThreeClause n ≃
      {t : Fin n × Fin n × Fin n // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} ×
        (Bool × Bool × Bool) where
  toFun c := (⟨(c.v₁, c.v₂, c.v₃), c.h₁₂, c.h₁₃, c.h₂₃⟩, (c.s₁, c.s₂, c.s₃))
  invFun p := ⟨p.1.1.1, p.1.1.2.1, p.1.1.2.2, p.1.2.1, p.1.2.2.1, p.1.2.2.2,
    p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨⟨⟨_, _, _⟩, _, _, _⟩, _, _, _⟩; rfl

noncomputable instance instFintype (n : ℕ) : Fintype (ThreeClause n) := by
  classical
  exact Fintype.ofEquiv _ (equivTripleBool n).symm

/-- Number of ordered distinct triples inside a finite set `T`. -/
theorem card_distinct_triples_in {α : Type*} [DecidableEq α] (T : Finset α) :
    #{t ∈ T ×ˢ (T ×ˢ T) | t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} =
      #T * (#T - 1) * (#T - 2) := by
  classical
  have hbi : {t ∈ T ×ˢ (T ×ˢ T) | t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} =
      T.biUnion fun a => (T.erase a).biUnion fun b =>
        ((T.erase a).erase b).image fun c => (a, b, c) := by
    ext ⟨a, b, c⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩
      exact ⟨a, ha, b, ⟨hab.symm, hb⟩, c, ⟨hbc.symm, hac.symm, hc⟩, rfl, rfl, rfl⟩
    · rintro ⟨a', ha', b', ⟨hb'a', hb'⟩, c', ⟨hc'b', hc'a', hc'⟩, rfl, rfl, rfl⟩
      exact ⟨⟨ha', hb', hc'⟩, hb'a'.symm, hc'a'.symm, hc'b'.symm⟩
  rw [hbi, Finset.card_biUnion]
  · calc ∑ a ∈ T, #((T.erase a).biUnion fun b => ((T.erase a).erase b).image fun c => (a, b, c))
        = ∑ a ∈ T, ∑ b ∈ T.erase a, #(((T.erase a).erase b).image fun c => (a, b, c)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.card_biUnion ?_
            intro b₁ _ b₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx1
            obtain ⟨_, _, heq⟩ := Finset.mem_image.1 hx2
            exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      _ = ∑ a ∈ T, ∑ b ∈ T.erase a, #((T.erase a).erase b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.card_image_of_injective _ fun c₁ c₂ h => (Prod.mk.inj (Prod.mk.inj h).2).2
      _ = ∑ a ∈ T, ∑ _b ∈ T.erase a, (#T - 2) := by
            refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
            rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
            omega
      _ = ∑ _a ∈ T, (#T - 1) * (#T - 2) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.sum_const, Finset.card_erase_of_mem ha, smul_eq_mul]
      _ = #T * (#T - 1) * (#T - 2) := by
            rw [Finset.sum_const, smul_eq_mul, mul_assoc]
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, hx1'⟩ := Finset.mem_biUnion.1 hx1
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hx1'
    obtain ⟨_, _, hx2'⟩ := Finset.mem_biUnion.1 hx2
    obtain ⟨_, _, heq⟩ := Finset.mem_image.1 hx2'
    exact hne (Prod.mk.inj heq).1.symm

/-- Exact cardinality of `ThreeClause n`: `n * (n - 1) * (n - 2) * 8`. -/
theorem card_threeClause (n : ℕ) : Fintype.card (ThreeClause n) = n * (n - 1) * (n - 2) * 8 := by
  classical
  rw [Fintype.card_congr (equivTripleBool n), Fintype.card_prod]
  have hbool : Fintype.card (Bool × Bool × Bool) = 8 := by decide
  rw [hbool]
  congr 1
  rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun t : Fin n × Fin n × Fin n =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) =
      {t ∈ (Finset.univ : Finset (Fin n)) ×ˢ ((Finset.univ : Finset (Fin n)) ×ˢ
        (Finset.univ : Finset (Fin n))) | t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} := by
    ext ⟨a, b, c⟩; simp
  rw [hfilt, card_distinct_triples_in]
  simp

/-- Exact count of 3-clauses satisfied by a fixed assignment `α`: `7 * (n * (n - 1) * (n - 2))`. -/
theorem card_eval_eq_true (n : ℕ) (α : Fin n → Bool) :
    #(Finset.univ.filter fun c : ThreeClause n => c.toClause.eval α = true) =
      n * (n - 1) * (n - 2) * 7 := by
  classical
  have hcomp : #{c : ThreeClause n | c.toClause.eval α = true} +
      #{c : ThreeClause n | c.toClause.eval α = false} = Fintype.card (ThreeClause n) := by
    have hdisj : Disjoint (Finset.univ.filter fun c : ThreeClause n => c.toClause.eval α = true)
        (Finset.univ.filter fun c : ThreeClause n => c.toClause.eval α = false) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      have h1' := (Finset.mem_filter.1 h1).2
      have h2' := (Finset.mem_filter.1 h2).2
      rw [h1'] at h2'; exact Bool.false_ne_true h2'.symm
    have hunion : (Finset.univ.filter fun c : ThreeClause n => c.toClause.eval α = true) ∪
        (Finset.univ.filter fun c : ThreeClause n => c.toClause.eval α = false) = Finset.univ := by
      ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases c.toClause.eval α <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hfalse : #{c : ThreeClause n | c.toClause.eval α = false} = n * (n - 1) * (n - 2) := by
    let Tset := {t ∈ (Finset.univ : Finset (Fin n)) ×ˢ ((Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ : Finset (Fin n))) | t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
    have hcard : #{c : ThreeClause n | c.toClause.eval α = false} = #Tset := by
      refine Finset.card_bij (fun c _ => (c.v₁, c.v₂, c.v₃)) ?_ ?_ ?_
      · intro c hc
        simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨c.h₁₂, c.h₁₃, c.h₂₃⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        have hf1 := (Finset.mem_filter.1 hc₁).2
        have hf2 := (Finset.mem_filter.1 hc₂).2
        simp only [toClause, Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hf1 hf2
        have hv1 : c₁.v₁ = c₂.v₁ := (Prod.mk.inj heq).1
        have hv2 : c₁.v₂ = c₂.v₂ := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hv3 : c₁.v₃ = c₂.v₃ := (Prod.mk.inj (Prod.mk.inj heq).2).2
        have hs1 : c₁.s₁ = c₂.s₁ := by
          rw [hv1] at hf1
          cases h1 : c₁.s₁ <;> cases h2 : c₂.s₁ <;> cases hα : α c₂.v₁ <;> simp_all
        have hs2 : c₁.s₂ = c₂.s₂ := by
          rw [hv2] at hf1
          cases h1 : c₁.s₂ <;> cases h2 : c₂.s₂ <;> cases hα : α c₂.v₂ <;> simp_all
        have hs3 : c₁.s₃ = c₂.s₃ := by
          rw [hv3] at hf1
          cases h1 : c₁.s₃ <;> cases h2 : c₂.s₃ <;> cases hα : α c₂.v₃ <;> simp_all
        exact ThreeClause.ext hv1 hv2 hv3 hs1 hs2 hs3
      · intro t ht
        simp only [Tset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at ht
        refine ⟨⟨t.1, t.2.1, t.2.2, ht.1, ht.2.1, ht.2.2, !(α t.1), !(α t.2.1), !(α t.2.2)⟩,
          ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, toClause, Clause.eval,
          Literal.eval, List.any_cons, List.any_nil, Bool.or_false]
        cases α t.1 <;> cases α t.2.1 <;> cases α t.2.2 <;> decide
    rw [hcard, card_distinct_triples_in]; simp
  rw [hfalse, card_threeClause] at hcomp
  omega

/-- Exact count of 3-clauses whose variables all lie in `T : Finset (Fin n)`. -/
theorem card_vars_subset (n : ℕ) (T : Finset (Fin n)) :
    #(Finset.univ.filter fun c : ThreeClause n => c.vars ⊆ T) =
      #T * (#T - 1) * (#T - 2) * 8 := by
  classical
  let Tset := {t ∈ T ×ˢ (T ×ˢ T) | t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
  let Bset : Finset (Bool × Bool × Bool) := Finset.univ
  have hbij : #(Finset.univ.filter fun c : ThreeClause n => c.vars ⊆ T) = #(Tset ×ˢ Bset) := by
    refine Finset.card_bij (fun c _ => ((c.v₁, c.v₂, c.v₃), (c.s₁, c.s₂, c.s₃))) ?_ ?_ ?_
    · intro c hc
      have hsub := (Finset.mem_filter.1 hc).2
      have hv1 : c.v₁ ∈ T := hsub (by simp [vars])
      have hv2 : c.v₂ ∈ T := hsub (by simp [vars])
      have hv3 : c.v₃ ∈ T := hsub (by simp [vars])
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨hv1, Finset.mem_product.2 ⟨hv2, hv3⟩⟩, c.h₁₂, c.h₁₃, c.h₂₃⟩, Finset.mem_univ _⟩
    · intro c₁ _ c₂ _ heq
      have ht := (Prod.mk.inj heq).1
      have hs := (Prod.mk.inj heq).2
      exact ThreeClause.ext (Prod.mk.inj ht).1 (Prod.mk.inj (Prod.mk.inj ht).2).1
        (Prod.mk.inj (Prod.mk.inj ht).2).2 (Prod.mk.inj hs).1
        (Prod.mk.inj (Prod.mk.inj hs).2).1 (Prod.mk.inj (Prod.mk.inj hs).2).2
    · rintro ⟨⟨v₁, v₂, v₃⟩, ⟨s₁, s₂, s₃⟩⟩ hp
      have ht := Finset.mem_filter.1 (Finset.mem_product.1 hp).1
      have hv1 : v₁ ∈ T := (Finset.mem_product.1 ht.1).1
      have hv2 : v₂ ∈ T := (Finset.mem_product.1 (Finset.mem_product.1 ht.1).2).1
      have hv3 : v₃ ∈ T := (Finset.mem_product.1 (Finset.mem_product.1 ht.1).2).2
      refine ⟨⟨v₁, v₂, v₃, ht.2.1, ht.2.2.1, ht.2.2.2, s₁, s₂, s₃⟩, ?_, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      intro v hv
      simp only [vars, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
  rw [hbij, Finset.card_product, card_distinct_triples_in]
  have hB : #Bset = 8 := by decide
  rw [hB]

end ThreeClause

/-- Convert a 3-CNF instance `F : Fin m → ThreeClause n` to a `Cslib.Logic.PL.CNF (Fin n)`. -/
@[expose] def ThreeCNF.toCNF {n m : ℕ} (F : Fin m → ThreeClause n) : CNF (Fin n) :=
  (List.finRange m).map fun i => (F i).toClause

theorem ThreeCNF.length_toCNF {n m : ℕ} (F : Fin m → ThreeClause n) :
    (ThreeCNF.toCNF F).length = m := by
  simp [ThreeCNF.toCNF]

theorem ThreeCNF.is3CNF {n m : ℕ} (F : Fin m → ThreeClause n) :
    ∀ c ∈ ThreeCNF.toCNF F, c.length ≤ 3 := by
  intro c hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  simp [ThreeClause.length_toClause]

/-- Convert a 3-CNF instance `F : Fin m → ThreeClause n` to its 3-XOR linear system
(`new1.tex:383`). -/
@[expose] def ThreeCNF.toLinearSystem {n m : ℕ} (F : Fin m → ThreeClause n) :
    LinearSystem (Fin m) (Fin n) where
  eqs i := (F i).toParityEq

/-- Every solution of `ThreeCNF.toLinearSystem F` satisfies `ThreeCNF.toCNF F`. -/
theorem ThreeCNF.eval_toCNF_of_satisfies_linearSystem {n m : ℕ} (F : Fin m → ThreeClause n)
    {α : Fin n → Bool} (h : (ThreeCNF.toLinearSystem F).Satisfies α) :
    (ThreeCNF.toCNF F).eval α = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  exact (F i).eval_toClause_of_parityEq (h i)

/-- Unsatisfiability transfers from `ThreeCNF.toCNF F` to `ThreeCNF.toLinearSystem F`. -/
theorem ThreeCNF.unsat_linearSystem_of_unsat_toCNF {n m : ℕ} (F : Fin m → ThreeClause n)
    (hunsat : ∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) :
    ¬ (ThreeCNF.toLinearSystem F).IsSatisfiable := by
  rintro ⟨α, hα⟩
  have ht := ThreeCNF.eval_toCNF_of_satisfies_linearSystem F hα
  rw [hunsat α] at ht
  exact Bool.false_ne_true ht

/-- Uniform probability of an event `P` on `Fin m → ThreeClause n`. -/
@[expose] noncomputable def uniformProb {n m : ℕ} (P : (Fin m → ThreeClause n) → Prop) : ℝ :=
  (#(@Finset.filter _ P (Classical.decPred P) Finset.univ) : ℝ) /
    (Fintype.card (Fin m → ThreeClause n) : ℝ)

private theorem uniformProb_eq {n m : ℕ} (P : (Fin m → ThreeClause n) → Prop)
    [DecidablePred P] :
    uniformProb P = (#(Finset.univ.filter P) : ℝ) / (Fintype.card (Fin m → ThreeClause n) : ℝ) := by
  unfold uniformProb
  congr 1; congr 1; congr 1; ext F; simp

/-- Monotonicity of `uniformProb`. -/
theorem uniformProb_mono {n m : ℕ} {P Q : (Fin m → ThreeClause n) → Prop}
    (hPQ : ∀ F, P F → Q F) : uniformProb P ≤ uniformProb Q := by
  classical
  rw [uniformProb_eq P, uniformProb_eq Q]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun F hF =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hPQ F (Finset.mem_filter.1 hF).2⟩

/-- `uniformProb P ≤ 1` for every event `P`. -/
theorem uniformProb_le_one {n m : ℕ} (P : (Fin m → ThreeClause n) → Prop) :
    uniformProb P ≤ 1 := by
  classical
  rw [uniformProb_eq P]
  by_cases h0 : Fintype.card (Fin m → ThreeClause n) = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card (Fin m → ThreeClause n) : ℝ) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).2 (by exact_mod_cast Finset.card_le_univ _)

/-! ### Elementary inequalities for first-moment bounds -/

private theorem choose_le_exp_pow (N k : ℕ) (hk : 1 ≤ k) :
    (N.choose k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  have h1 : (N.choose k : ℝ) * (k.factorial : ℝ) ≤ (N : ℝ) ^ k := by
    have hnat : N.choose k * k.factorial ≤ N ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow N k
    exact_mod_cast hnat
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (k : ℝ)) (Nat.cast_nonneg k) (k + 1)
    have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
        (fun i _ => div_nonneg (pow_nonneg (Nat.cast_nonneg k) i)
          (Nat.cast_nonneg (Nat.factorial i)))
        (Finset.mem_range.2 (Nat.lt_succ_self k))
    exact hterm.trans hsum
  have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp] at h2
  have hchoose_le : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfact_pos).2 h1
  calc (N.choose k : ℝ)
      ≤ (N : ℝ) ^ k / (k.factorial : ℝ) := hchoose_le
    _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * ((N : ℝ) / (k : ℝ)) ^ k := by
        rw [div_pow]; field_simp
    _ ≤ (Real.exp 1) ^ k * ((N : ℝ) / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (div_nonneg (Nat.cast_nonneg N) hkpos.le) k)
    _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow, mul_div_assoc]

private theorem triple_ratio_le_cube {t n : ℕ} (hn : 3 ≤ n) (htn : t ≤ n) :
    ((t * (t - 1) * (t - 2) : ℕ) : ℝ) / ((n * (n - 1) * (n - 2) : ℕ) : ℝ) ≤
      ((t : ℝ) / (n : ℝ)) ^ 3 := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hden_pos : (0 : ℝ) < ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
    have : 0 < n * (n - 1) * (n - 2) := by
      have h1 : 0 < n := by omega
      have h2 : 0 < n - 1 := by omega
      have h3 : 0 < n - 2 := by omega
      positivity
    exact_mod_cast this
  by_cases ht2 : t ≤ 2
  · have hzero : t * (t - 1) * (t - 2) = 0 := by
      have : t - 2 = 0 := by omega
      simp [this]
    rw [hzero]; simp only [Nat.cast_zero, zero_div]
    positivity
  · push Not at ht2
    rw [div_le_iff₀ hden_pos, div_pow]
    have h1 : (t - 1 : ℕ) * n ≤ t * (n - 1) := by
      zify [show 1 ≤ t by omega, show 1 ≤ n by omega]; nlinarith
    have h2 : (t - 2 : ℕ) * n ≤ t * (n - 2) := by
      zify [show 2 ≤ t by omega, show 2 ≤ n by omega]; nlinarith
    have hnat : t * (t - 1) * (t - 2) * (n * n * n) ≤
        (t * t * t) * (n * (n - 1) * (n - 2)) := by
      calc t * (t - 1) * (t - 2) * (n * n * n)
          = (t * n) * ((t - 1) * n) * ((t - 2) * n) := by ring
        _ ≤ (t * n) * (t * (n - 1)) * (t * (n - 2)) := by
            gcongr
        _ = (t * t * t) * (n * (n - 1) * (n - 2)) := by ring
    have hR : ((t * (t - 1) * (t - 2) : ℕ) : ℝ) * (n : ℝ) ^ 3 ≤
        (t : ℝ) ^ 3 * ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
      have : ((t * (t - 1) * (t - 2) * (n * n * n) : ℕ) : ℝ) ≤
          (((t * t * t) * (n * (n - 1) * (n - 2)) : ℕ) : ℝ) := by exact_mod_cast hnat
      simp only [Nat.cast_mul] at this ⊢
      linarith [show (n : ℝ) ^ 3 = (n : ℝ) * n * n by ring,
        show (t : ℝ) ^ 3 = (t : ℝ) * t * t by ring]
    have hnp : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hnp]
    linarith

/-! ### Unsatisfiability w.h.p. for `C ≥ 8 * Real.log 2` -/

/-- Upper bound on the satisfiability probability of a random 3-CNF with `m` clauses on `n ≥ 3`
variables: `Pr[F satisfiable] ≤ 2^n * (7/8)^m`. -/
theorem uniformProb_sat_le {n m : ℕ} (hn : 3 ≤ n) :
    uniformProb (n := n) (m := m) (fun F => ∃ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = true) ≤
      (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ m := by
  classical
  have hcard_pos : 0 < Fintype.card (ThreeClause n) := by
    rw [ThreeClause.card_threeClause]
    have h1 : 0 < n := by omega
    have h2 : 0 < n - 1 := by omega
    have h3 : 0 < n - 2 := by omega
    positivity
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin m → ThreeClause n) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.cast_pos.2 (pow_pos hcard_pos m)
  have hsub : (Finset.univ.filter fun F : Fin m → ThreeClause n =>
      ∃ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = true) ⊆
      (Finset.univ : Finset (Fin n → Bool)).biUnion fun α =>
        Finset.univ.filter fun F : Fin m → ThreeClause n => (ThreeCNF.toCNF F).eval α = true := by
    intro F hF
    obtain ⟨α, hα⟩ := (Finset.mem_filter.1 hF).2
    exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hα⟩⟩
  have hcard_α : ∀ α : Fin n → Bool,
      #(Finset.univ.filter fun F : Fin m → ThreeClause n => (ThreeCNF.toCNF F).eval α = true) =
        (n * (n - 1) * (n - 2) * 7) ^ m := by
    intro α
    let good : Finset (ThreeClause n) :=
      Finset.univ.filter fun c : ThreeClause n => c.toClause.eval α = true
    have hpi : (Finset.univ.filter fun F : Fin m → ThreeClause n =>
        (ThreeCNF.toCNF F).eval α = true) =
        Fintype.piFinset (fun _ : Fin m => good) := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, good,
        ThreeCNF.toCNF, CNF.eval_eq_true_iff, List.mem_map, List.mem_finRange]
      constructor
      · intro h i; exact h (F i).toClause ⟨i, rfl⟩
      · rintro h c ⟨i, rfl⟩; exact h i
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ThreeClause.card_eval_eq_true]
  have hcard_le : #(Finset.univ.filter fun F : Fin m → ThreeClause n =>
      ∃ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = true) ≤
      2 ^ n * (n * (n - 1) * (n - 2) * 7) ^ m := by
    calc #(Finset.univ.filter fun F : Fin m → ThreeClause n =>
            ∃ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = true)
        ≤ ∑ α : Fin n → Bool, #(Finset.univ.filter fun F : Fin m → ThreeClause n =>
            (ThreeCNF.toCNF F).eval α = true) :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ _α : Fin n → Bool, (n * (n - 1) * (n - 2) * 7) ^ m :=
          Finset.sum_congr rfl fun α _ => hcard_α α
      _ = 2 ^ n * (n * (n - 1) * (n - 2) * 7) ^ m := by
          simp
  have hcard_leR : (#(Finset.univ.filter fun F : Fin m → ThreeClause n =>
      ∃ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = true) : ℝ) ≤
      (2 : ℝ) ^ n * ((n * (n - 1) * (n - 2) * 7 : ℕ) : ℝ) ^ m := by
    exact_mod_cast hcard_le
  rw [uniformProb_eq]
  rw [div_le_iff₀ htot_pos, Fintype.card_fun, Fintype.card_fin, ThreeClause.card_threeClause]
  have hrew : ((2 : ℝ) ^ n * (7 / 8 : ℝ) ^ m) * ((n * (n - 1) * (n - 2) * 8 : ℕ) : ℝ) ^ m =
      (2 : ℝ) ^ n * ((n * (n - 1) * (n - 2) * 7 : ℕ) : ℝ) ^ m := by
    rw [mul_assoc, ← mul_pow]
    congr 1; congr 1
    push_cast; ring
  rw [Nat.cast_pow, hrew]
  exact hcard_leR

/-- For `C ≥ 8 * Real.log 2` and `m n = ⌈C * n⌉`, `2^n * (7/8)^(m n) → 0` as `n → ∞`. -/
theorem tendsto_sat_bound_zero {C : ℝ} (hC : 8 * Real.log 2 ≤ C) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (Nat.ceil (C * (n : ℝ)))) atTop (nhds 0) := by
  have hlog : Real.log (7 / 8 : ℝ) < -1 / 8 := by
    have hlt := Real.log_lt_sub_one_of_pos (x := (7 / 8 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have hCpos : 0 < C := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  let q : ℝ := 2 * (7 / 8 : ℝ) ^ C
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt_one : q < 1 := by
    have hpow : (7 / 8 : ℝ) ^ C = Real.exp (C * Real.log (7 / 8)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7 / 8), mul_comm]
    have h2 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    have hqeq : q = Real.exp (Real.log 2 + C * Real.log (7 / 8)) := by
      calc q = Real.exp (Real.log 2) * Real.exp (C * Real.log (7 / 8)) := by
            simp only [q, hpow, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        _ = Real.exp (Real.log 2 + C * Real.log (7 / 8)) := (Real.exp_add _ _).symm
    rw [hqeq, Real.exp_lt_one_iff]
    have hmul : C * Real.log (7 / 8) < C * (-1 / 8) := mul_lt_mul_of_pos_left hlog hCpos
    linarith
  have hle : ∀ n : ℕ, (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (Nat.ceil (C * (n : ℝ))) ≤ q ^ n := by
    intro n
    have hceil : C * (n : ℝ) ≤ (Nat.ceil (C * (n : ℝ)) : ℝ) := Nat.le_ceil _
    have h78 : (7 / 8 : ℝ) ^ (Nat.ceil (C * (n : ℝ))) ≤ (7 / 8 : ℝ) ^ (C * (n : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hceil
    have hqn : q ^ n = (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (C * (n : ℝ)) := by
      simp only [q, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [hqn]
    exact mul_le_mul_of_nonneg_left h78 (by positivity)
  exact squeeze_zero (fun n => by positivity) hle
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one)

/-! ### Boundary expansion w.h.p. (`(⌊δ * n⌋, 3, 1/2)`-boundary expander) -/

/-- Probability that a random 3-CNF `F : Fin m → ThreeClause n` fails to have vertex expansion
`7/4` on sets of size `s` (`2 ≤ s ≤ n`), bounded by `choose m s * choose n t * (t/n)^(3s)` where
`t = (7 * s - 1) / 4`. -/
private theorem uniformProb_bad_size_le {n m s : ℕ} (hn : 3 ≤ n) (hs : 2 ≤ s)
    (htn : (7 * s - 1) / 4 ≤ n) :
    let t := (7 * s - 1) / 4
    uniformProb (n := n) (m := m) (fun F =>
      ∃ I : Finset (Fin m), #I = s ∧
        (#((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) : ℝ) < (7 / 4 : ℝ) * (s : ℝ)) ≤
      (m.choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (3 * s) := by
  classical
  intro t
  have hcard_pos : 0 < Fintype.card (ThreeClause n) := by
    rw [ThreeClause.card_threeClause]
    have h1 : 0 < n := by omega
    have h2 : 0 < n - 1 := by omega
    have h3 : 0 < n - 2 := by omega
    positivity
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin m → ThreeClause n) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.cast_pos.2 (pow_pos hcard_pos m)
  let Isets := (Finset.univ : Finset (Fin m)).powersetCard s
  let Tsets := (Finset.univ : Finset (Fin n)).powersetCard t
  have hsub : (Finset.univ.filter fun F : Fin m → ThreeClause n =>
      ∃ I : Finset (Fin m), #I = s ∧
        (#((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) : ℝ) < (7 / 4 : ℝ) * (s : ℝ)) ⊆
      (Isets ×ˢ Tsets).biUnion fun p =>
        Finset.univ.filter fun F : Fin m → ThreeClause n => ∀ i ∈ p.1, (F i).vars ⊆ p.2 := by
    intro F hF
    obtain ⟨I, hIcard, hNlt⟩ := (Finset.mem_filter.1 hF).2
    have hNle : #((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) ≤ t := by
      have h4 : 4 * #((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) < 7 * s := by
        have h4R : (4 : ℝ) * (#((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) : ℝ) <
            (7 : ℝ) * (s : ℝ) := by linarith
        exact_mod_cast h4R
      omega
    obtain ⟨T', hNsubT', hT'card⟩ := Finset.exists_superset_card_eq hNle (by simpa using htn)
    refine Finset.mem_biUnion.2 ⟨(I, T'), Finset.mem_product.2
      ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hIcard⟩,
        Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hT'card⟩⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi v hv => ?_⟩⟩
    exact hNsubT' ((ThreeCNF.toLinearSystem F).incidenceGraph.mem_neighbors.2 ⟨i, hi, hv⟩)
  have hcard_pair : ∀ p ∈ Isets ×ˢ Tsets,
      (#(Finset.univ.filter fun F : Fin m → ThreeClause n =>
          ∀ i ∈ p.1, (F i).vars ⊆ p.2) : ℝ) /
        (Fintype.card (Fin m → ThreeClause n) : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ (3 * s) := by
    intro ⟨I, T⟩ hp
    have hIcard : #I = s := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hp).1).2
    have hTcard : #T = t := (Finset.mem_powersetCard.1 (Finset.mem_product.1 hp).2).2
    let good : Finset (ThreeClause n) := Finset.univ.filter fun c => c.vars ⊆ T
    have hpi : (Finset.univ.filter fun F : Fin m → ThreeClause n => ∀ i ∈ I, (F i).vars ⊆ T) =
        Fintype.piFinset (fun i : Fin m => if i ∈ I then good else Finset.univ) := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, good]
      constructor
      · intro h i
        split_ifs with hi
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h i hi⟩
        · exact Finset.mem_univ _
      · intro h i hi
        have hhi := h i
        simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hhi
        exact hhi
    have hcard_eq : #(Finset.univ.filter fun F : Fin m → ThreeClause n =>
        ∀ i ∈ I, (F i).vars ⊆ T) = (#good) ^ s * (Fintype.card (ThreeClause n)) ^ (m - s) := by
      rw [hpi, Fintype.card_piFinset]
      have hsplit : (∏ i : Fin m, #(if i ∈ I then good else Finset.univ)) =
          (∏ i ∈ I, #good) * (∏ i ∈ Finset.univ \ I, Fintype.card (ThreeClause n)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
        congr 1
        · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.prod_congr rfl fun i hi => by simp [hi]
        · have hnot : Finset.univ.filter (fun i : Fin m => i ∉ I) = Finset.univ \ I := by
            ext i; simp
          rw [hnot]
          exact Finset.prod_congr rfl fun i hi => by
            simp [(Finset.mem_sdiff.1 hi).2]
      rw [hsplit, Finset.prod_const, Finset.prod_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
        hIcard]
    have hs_le_m : s ≤ m := by
      rw [← hIcard]
      exact (Finset.card_le_univ I).trans_eq (Fintype.card_fin m)
    rw [hcard_eq, Fintype.card_fun, Fintype.card_fin]
    have hratio : ((#good) ^ s * (Fintype.card (ThreeClause n)) ^ (m - s) : ℝ) /
        ((Fintype.card (ThreeClause n)) ^ m : ℝ) =
        ((#good : ℝ) / (Fintype.card (ThreeClause n) : ℝ)) ^ s := by
      have hne : (Fintype.card (ThreeClause n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hcard_pos.ne'
      rw [div_pow]
      have hm_eq : m = s + (m - s) := by omega
      have hpow_m : (Fintype.card (ThreeClause n) : ℝ) ^ m =
          (Fintype.card (ThreeClause n) : ℝ) ^ s *
            (Fintype.card (ThreeClause n) : ℝ) ^ (m - s) := by
        conv_lhs => rw [hm_eq, pow_add]
      rw [hpow_m, mul_div_mul_right _ _ (pow_ne_zero _ hne)]
    push_cast
    rw [hratio]
    have hsingle : (#good : ℝ) / (Fintype.card (ThreeClause n) : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ 3 := by
      rw [ThreeClause.card_vars_subset, ThreeClause.card_threeClause, hTcard]
      have h8 : (((t * (t - 1) * (t - 2) * 8 : ℕ) : ℝ)) /
          (((n * (n - 1) * (n - 2) * 8 : ℕ) : ℝ)) =
          ((t * (t - 1) * (t - 2) : ℕ) : ℝ) / ((n * (n - 1) * (n - 2) : ℕ) : ℝ) := by
        push_cast; field_simp
      rw [h8]
      exact triple_ratio_le_cube hn htn
    calc ((#good : ℝ) / (Fintype.card (ThreeClause n) : ℝ)) ^ s
        ≤ (((t : ℝ) / (n : ℝ)) ^ 3) ^ s :=
          pow_le_pow_left₀ (by positivity) hsingle s
      _ = ((t : ℝ) / (n : ℝ)) ^ (3 * s) := by rw [← pow_mul]
  have hsum_le : (#(Finset.univ.filter fun F : Fin m → ThreeClause n =>
      ∃ I : Finset (Fin m), #I = s ∧
        (#((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) : ℝ) < (7 / 4 : ℝ) * (s : ℝ))
          : ℝ) /
      (Fintype.card (Fin m → ThreeClause n) : ℝ) ≤
      ∑ p ∈ Isets ×ˢ Tsets,
        (#(Finset.univ.filter fun F : Fin m → ThreeClause n =>
            ∀ i ∈ p.1, (F i).vars ⊆ p.2) : ℝ) / (Fintype.card (Fin m → ThreeClause n) : ℝ) := by
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ htot_pos.le
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc uniformProb (n := n) (m := m) (fun F =>
        ∃ I : Finset (Fin m), #I = s ∧
          (#((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) : ℝ) < (7 / 4 : ℝ) * (s : ℝ))
      = (#(Finset.univ.filter fun F : Fin m → ThreeClause n =>
          ∃ I : Finset (Fin m), #I = s ∧
            (#((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) : ℝ) <
              (7 / 4 : ℝ) * (s : ℝ)) : ℝ) /
          (Fintype.card (Fin m → ThreeClause n) : ℝ) := uniformProb_eq _
    _ ≤ ∑ p ∈ Isets ×ˢ Tsets,
          (#(Finset.univ.filter fun F : Fin m → ThreeClause n =>
              ∀ i ∈ p.1, (F i).vars ⊆ p.2) : ℝ) / (Fintype.card (Fin m → ThreeClause n) : ℝ) :=
        hsum_le
    _ ≤ ∑ _p ∈ Isets ×ˢ Tsets, ((t : ℝ) / (n : ℝ)) ^ (3 * s) :=
        Finset.sum_le_sum hcard_pair
    _ = (#(Isets ×ˢ Tsets) : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (3 * s) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (m.choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (3 * s) := by
        simp [Isets, Tsets, Finset.card_product, Finset.card_powersetCard, Nat.cast_mul]

/-- Fourth-power simplification of `choose m s * choose n t * (t/n)^(3s)` (completely avoiding
fractional real exponents): for `t = (7*s - 1)/4`, `2 ≤ s`, `m ≤ (C + 1) * n`, `2 * s ≤ n`,
`P_s^4 ≤ (B * s / n)^s` where `B = exp 11 * (C + 1)^4 * 32`. -/
private theorem bad_term_pow_four_le {n m s : ℕ} {C : ℝ} (hC : 0 < C)
    (hm : (m : ℝ) ≤ (C + 1) * (n : ℝ)) (hs : 2 ≤ s) (h2s : 2 * s ≤ n) :
    let t := (7 * s - 1) / 4
    let B := Real.exp 11 * (C + 1) ^ 4 * 32
    ((m.choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (3 * s)) ^ 4 ≤
      (B * (s : ℝ) / (n : ℝ)) ^ s := by
  intro t B
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 (by omega)
  have ht1 : 1 ≤ t := by omega
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (by omega)
  have h4t : 4 * t ≤ 7 * s := by omega
  have ht_le_2s : (t : ℝ) ≤ 2 * (s : ℝ) := by
    have : t ≤ 2 * s := by omega
    exact_mod_cast this
  have htn_le_1 : (t : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnpos]
    have : t ≤ n := by omega
    exact_mod_cast this
  have hcm := choose_le_exp_pow m s (by omega)
  have hcn := choose_le_exp_pow n t ht1
  have hprod : (m.choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (3 * s) ≤
      (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s * (Real.exp 1) ^ t *
        ((t : ℝ) / (n : ℝ)) ^ (3 * s - t) := by
    have hsplit : (Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ (3 * s) =
        (Real.exp 1) ^ t * ((t : ℝ) / (n : ℝ)) ^ (3 * s - t) := by
      have h3st : 3 * s = t + (3 * s - t) := by omega
      conv_lhs => rw [h3st, pow_add, mul_div_assoc, mul_pow]
      have hcancel : ((n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t = 1 := by
        rw [← mul_pow]; field_simp; simp
      calc (Real.exp 1) ^ t * ((n : ℝ) / (t : ℝ)) ^ t *
              (((t : ℝ) / (n : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ (3 * s - t))
          = (Real.exp 1) ^ t * (((n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ t) *
              ((t : ℝ) / (n : ℝ)) ^ (3 * s - t) := by ring
        _ = (Real.exp 1) ^ t * ((t : ℝ) / (n : ℝ)) ^ (3 * s - t) := by rw [hcancel, mul_one]
    calc (m.choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (3 * s)
        ≤ (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s *
            ((Real.exp 1 * (n : ℝ) / (t : ℝ)) ^ t * ((t : ℝ) / (n : ℝ)) ^ (3 * s)) := by
          rw [mul_assoc]
          exact mul_le_mul hcm
            (mul_le_mul_of_nonneg_right hcn (by positivity)) (by positivity) (by positivity)
      _ = (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s * (Real.exp 1) ^ t *
            ((t : ℝ) / (n : ℝ)) ^ (3 * s - t) := by rw [hsplit, mul_assoc]
  have hpow4 := pow_le_pow_left₀ (by positivity) hprod 4
  have hge5s : 5 * s ≤ 4 * (3 * s - t) := by omega
  have hstep1 : ((t : ℝ) / (n : ℝ)) ^ (4 * (3 * s - t)) ≤ ((2 * (s : ℝ)) / (n : ℝ)) ^ (5 * s) :=
    (pow_le_pow_of_le_one (by positivity) htn_le_1 hge5s).trans
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ht_le_2s hnpos.le) (5 * s))
  have hstep2 : (Real.exp 1) ^ (4 * t) ≤ (Real.exp 1) ^ (7 * s) :=
    pow_le_pow_right₀ (by have := Real.add_one_le_exp (1 : ℝ); linarith) h4t
  have hstep3 : (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ (4 * s) ≤
      (Real.exp 1 * ((C + 1) * (n : ℝ)) / (s : ℝ)) ^ (4 * s) := by
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm (Real.exp_pos 1).le) hspos.le
  calc ((m.choose s : ℝ) * (n.choose t : ℝ) * ((t : ℝ) / (n : ℝ)) ^ (3 * s)) ^ 4
      ≤ ((Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ s * (Real.exp 1) ^ t *
          ((t : ℝ) / (n : ℝ)) ^ (3 * s - t)) ^ 4 := hpow4
    _ = (Real.exp 1 * (m : ℝ) / (s : ℝ)) ^ (4 * s) * (Real.exp 1) ^ (4 * t) *
          ((t : ℝ) / (n : ℝ)) ^ (4 * (3 * s - t)) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        ring_nf
    _ ≤ (Real.exp 1 * ((C + 1) * (n : ℝ)) / (s : ℝ)) ^ (4 * s) * (Real.exp 1) ^ (7 * s) *
          ((2 * (s : ℝ)) / (n : ℝ)) ^ (5 * s) := by
        gcongr
    _ = (B * (s : ℝ) / (n : ℝ)) ^ s := by
        have hexp11 : Real.exp 11 = (Real.exp 1) ^ 11 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hlhs : (Real.exp 1 * ((C + 1) * (n : ℝ)) / (s : ℝ)) ^ (4 * s) *
            (Real.exp 1) ^ (7 * s) * ((2 * (s : ℝ)) / (n : ℝ)) ^ (5 * s) =
            (((Real.exp 1 * ((C + 1) * (n : ℝ)) / (s : ℝ)) ^ 4 * (Real.exp 1) ^ 7 *
              ((2 * (s : ℝ)) / (n : ℝ)) ^ 5)) ^ s := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        rw [hlhs]
        congr 1
        simp only [B, hexp11]
        field_simp
        ring

/-- **Random 3-CNF unsatisfiability and boundary expansion w.h.p.** (`new1.tex:381`):
For every `C ≥ 8 * Real.log 2`, there exists `δ > 0` such that with `m n = ⌈C * n⌉`, the
probability that a uniformly random 3-CNF `F : Fin (m n) → ThreeClause n` is BOTH unsatisfiable
AND has an `(⌊δ * n⌋, 3, 1/2)`-boundary expanding incidence graph tends to `1` as `n → ∞`. -/
theorem random3CNF_unsat_and_boundaryExpander_whp {C : ℝ} (hC : 8 * Real.log 2 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun n : ℕ =>
        let m := Nat.ceil (C * (n : ℝ))
        uniformProb (n := n) (m := m) fun F =>
          (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
          (ThreeCNF.toLinearSystem F).IsBoundaryExpanding (Nat.floor (δ * (n : ℝ))) 3 (1 / 2))
        atTop (nhds 1) := by
  classical
  have hCpos : 0 < C := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  let B : ℝ := Real.exp 11 * (C + 1) ^ 4 * 32
  have hBpos : 0 < B := by positivity
  let δ : ℝ := min (1 / 4) (1 / (16 * B))
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_qtr : δ ≤ 1 / 4 := min_le_left _ _
  have hBδ : B * δ ≤ 1 / 16 := by
    have h1 : δ ≤ 1 / (16 * B) := min_le_right _ _
    calc B * δ ≤ B * (1 / (16 * B)) := mul_le_mul_of_nonneg_left h1 hBpos.le
      _ = 1 / 16 := by field_simp
  refine ⟨δ, hδpos, ?_⟩
  -- Bound failure probability `1 - p_good(n) ≤ p_sat(n) + p_nonexp(n) → 0`.
  let failProb : ℕ → ℝ := fun n =>
    let m := Nat.ceil (C * (n : ℝ))
    1 - uniformProb (n := n) (m := m) fun F =>
      (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
      (ThreeCNF.toLinearSystem F).IsBoundaryExpanding (Nat.floor (δ * (n : ℝ))) 3 (1 / 2)
  let upper : ℕ → ℝ := fun n =>
    (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (Nat.ceil (C * (n : ℝ))) +
      Real.sqrt (2 * B / (n : ℝ)) +
      Real.sqrt (3 * B / (n : ℝ)) +
      2 * B * (Nat.sqrt n : ℝ) / (n : ℝ) +
      2 * (1 / 2 : ℝ) ^ (Nat.sqrt n)
  have hfail_bound : ∀ᶠ n : ℕ in atTop, failProb n ≤ upper n := by
    filter_upwards [eventually_ge_atTop (max 16 (Nat.ceil (3 * B) + 1))] with n hn
    have hn3 : 3 ≤ n := by omega
    have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
    have hn3B : 3 * B ≤ (n : ℝ) := by
      have : Nat.ceil (3 * B) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    let m := Nat.ceil (C * (n : ℝ))
    have hm_le : (m : ℝ) ≤ (C + 1) * (n : ℝ) := by
      have h1 : (m : ℝ) ≤ C * (n : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    have htot_pos : (0 : ℝ) < (Fintype.card (Fin m → ThreeClause n) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, ThreeClause.card_threeClause]
      have h1 : 0 < n := by omega
      have h2 : 0 < n - 1 := by omega
      have h3 : 0 < n - 2 := by omega
      exact Nat.cast_pos.2 (pow_pos (by positivity) m)
    -- If every `I` with `2 ≤ #I ≤ ⌊δn⌋` has `#N(I) ≥ (7/4)#I`, then `toLinearSystem F` is a
    -- `(⌊δn⌋, 3, 1/2)`-boundary expander!
    have hexp_of_vert : ∀ F : Fin m → ThreeClause n,
        (∀ s ∈ Finset.Icc 2 (Nat.floor (δ * (n : ℝ))),
          ¬ ∃ I : Finset (Fin m), #I = s ∧
            (#((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) : ℝ) <
              (7 / 4 : ℝ) * (s : ℝ)) →
        (ThreeCNF.toLinearSystem F).IsBoundaryExpanding (Nat.floor (δ * (n : ℝ))) 3 (1 / 2) := by
      intro F hno
      have hLB : (ThreeCNF.toLinearSystem F).incidenceGraph.IsLeftBounded 3 := by
        intro i
        have heq : (ThreeCNF.toLinearSystem F).incidenceGraph.neighbors {i} = (F i).vars := by
          ext v
          simp [BipartiteRel.mem_neighbors, ThreeCNF.toLinearSystem, ThreeClause.toParityEq]
        rw [heq, (F i).card_vars]
      refine ⟨hLB, ?_⟩
      · intro I hI
        by_cases hI0 : #I = 0
        · simp [hI0]
        · have hI1 : 1 ≤ #I := by omega
          have h2N : 2 * #((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) ≤
              #((ThreeCNF.toLinearSystem F).incidenceGraph.boundary I) + 3 * #I :=
            (ThreeCNF.toLinearSystem F).incidenceGraph.two_mul_card_neighbors_le hLB I
          have h2NR : 2 * (#((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) : ℝ) ≤
              (#((ThreeCNF.toLinearSystem F).incidenceGraph.boundary I) : ℝ) + 3 * (#I : ℝ) := by
            exact_mod_cast h2N
          by_cases hIeq1 : #I = 1
          · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hIeq1
            have hbd : (ThreeCNF.toLinearSystem F).incidenceGraph.boundary {i} = (F i).vars := by
              rw [BipartiteRel.boundary_singleton]
              ext v
              simp [BipartiteRel.mem_neighbors, ThreeCNF.toLinearSystem, ThreeClause.toParityEq]
            rw [hbd, (F i).card_vars, Finset.card_singleton]; norm_num
          · have hIge2 : 2 ≤ #I := by omega
            have hIle : #I ≤ Nat.floor (δ * (n : ℝ)) := by exact_mod_cast hI
            have hge := hno #I (Finset.mem_Icc.2 ⟨hIge2, hIle⟩)
            push Not at hge
            have hNge := hge I rfl
            linarith
    -- Complement bound: `failProb n ≤ Pr[sat] + ∑_{s ∈ Icc 2 ⌊δn⌋} Pr[bad_s]`
    let Pgood := fun F : Fin m → ThreeClause n =>
      (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
      (ThreeCNF.toLinearSystem F).IsBoundaryExpanding (Nat.floor (δ * (n : ℝ))) 3 (1 / 2)
    let Psat := fun F : Fin m → ThreeClause n =>
      ∃ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = true
    let Pbad (s : ℕ) := fun F : Fin m → ThreeClause n =>
      ∃ I : Finset (Fin m), #I = s ∧
        (#((ThreeCNF.toLinearSystem F).incidenceGraph.neighbors I) : ℝ) < (7 / 4 : ℝ) * (s : ℝ)
    have hcomp_sub : Finset.univ.filter (fun F => ¬ Pgood F) ⊆
        Finset.univ.filter Psat ∪
          (Finset.Icc 2 (Nat.floor (δ * (n : ℝ)))).biUnion fun s => Finset.univ.filter (Pbad s)
            := by
      intro F hF
      have hng := (Finset.mem_filter.1 hF).2
      by_cases hsat : Psat F
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsat⟩)
      · apply Finset.mem_union_right
        have hunsat : ∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false := by
          intro α
          cases h : (ThreeCNF.toCNF F).eval α
          · rfl
          · exact absurd ⟨α, h⟩ hsat
        have hnotexp : ¬ (ThreeCNF.toLinearSystem F).IsBoundaryExpanding
            (Nat.floor (δ * (n : ℝ))) 3 (1 / 2) := fun he => hng ⟨hunsat, he⟩
        have hexbad : ∃ s ∈ Finset.Icc 2 (Nat.floor (δ * (n : ℝ))), Pbad s F := by
          by_contra hall
          push Not at hall
          exact hnotexp (hexp_of_vert F hall)
        obtain ⟨s, hs, hbad⟩ := hexbad
        exact Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbad⟩⟩
    have h1sub : failProb n = uniformProb (n := n) (m := m) (fun F => ¬ Pgood F) := by
      change 1 - uniformProb (n := n) (m := m) Pgood =
        uniformProb (n := n) (m := m) (fun F => ¬ Pgood F)
      rw [uniformProb_eq Pgood, uniformProb_eq (fun F => ¬ Pgood F)]
      have hdisj : Disjoint (Finset.univ.filter Pgood) (Finset.univ.filter fun F => ¬ Pgood F) :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
      have hunion : Finset.univ.filter Pgood ∪ Finset.univ.filter (fun F => ¬ Pgood F) =
          Finset.univ := by ext F; simp [em]
      have hsum : (#(Finset.univ.filter Pgood) : ℝ) +
          (#(Finset.univ.filter fun F => ¬ Pgood F) : ℝ) =
          (Fintype.card (Fin m → ThreeClause n) : ℝ) := by
        exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ])
      field_simp [htot_pos.ne']
      linarith
    have hfail_sum : failProb n ≤ uniformProb (n := n) (m := m) Psat +
        ∑ s ∈ Finset.Icc 2 (Nat.floor (δ * (n : ℝ))), uniformProb (n := n) (m := m) (Pbad s) := by
      rw [h1sub, uniformProb_eq (fun F => ¬ Pgood F), uniformProb_eq Psat]
      have hsum_eq : ∑ s ∈ Finset.Icc 2 (Nat.floor (δ * (n : ℝ))),
          uniformProb (n := n) (m := m) (Pbad s) =
          ∑ s ∈ Finset.Icc 2 (Nat.floor (δ * (n : ℝ))),
            (#(Finset.univ.filter (Pbad s)) : ℝ) / (Fintype.card (Fin m → ThreeClause n) : ℝ) :=
        Finset.sum_congr rfl fun s _ => uniformProb_eq (Pbad s)
      rw [hsum_eq, ← Finset.sum_div, ← add_div]
      apply div_le_div_of_nonneg_right _ htot_pos.le
      have hcard : #(Finset.univ.filter fun F => ¬ Pgood F) ≤
          #(Finset.univ.filter Psat) +
            ∑ s ∈ Finset.Icc 2 (Nat.floor (δ * (n : ℝ))), #(Finset.univ.filter (Pbad s)) :=
        (Finset.card_le_card hcomp_sub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      exact_mod_cast hcard
    -- Bound each term `Pbad s` using `bad_term_pow_four_le`!
    let M := Nat.sqrt n
    have hterm_le : ∀ s ∈ Finset.Icc 2 (Nat.floor (δ * (n : ℝ))),
        uniformProb (n := n) (m := m) (Pbad s) ≤
          if s = 2 then Real.sqrt (2 * B / (n : ℝ))
          else if s = 3 then Real.sqrt (3 * B / (n : ℝ))
          else if s ≤ M then (B * (M : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ (s - 4)
          else (1 / 2 : ℝ) ^ s := by
      intro s hs
      have hs2 : 2 ≤ s := (Finset.mem_Icc.1 hs).1
      have hsδ : (s : ℝ) ≤ δ * (n : ℝ) :=
        (Nat.cast_le.2 (Finset.mem_Icc.1 hs).2).trans (Nat.floor_le (by positivity))
      have h2s : 2 * s ≤ n := by
        have : (2 * s : ℝ) ≤ (n : ℝ) := by nlinarith
        exact_mod_cast this
      have htn : (7 * s - 1) / 4 ≤ n := by omega
      have hprob_le := uniformProb_bad_size_le (n := n) (m := m) (s := s) hn3 hs2 htn
      have h4_le := bad_term_pow_four_le (n := n) (m := m) (s := s) hCpos hm_le hs2 h2s
      have hp4 : (uniformProb (n := n) (m := m) (Pbad s)) ^ 4 ≤ (B * (s : ℝ) / (n : ℝ)) ^ s :=
        (pow_le_pow_left₀ (by unfold uniformProb; positivity) hprob_le 4).trans h4_le
      have hBsn_le : B * (s : ℝ) / (n : ℝ) ≤ 1 / 16 := by
        rw [div_le_iff₀ hnpos]
        calc B * (s : ℝ) ≤ B * (δ * (n : ℝ)) := mul_le_mul_of_nonneg_left hsδ hBpos.le
          _ = (B * δ) * (n : ℝ) := by ring
          _ ≤ (1 / 16) * (n : ℝ) := mul_le_mul_of_nonneg_right hBδ hnpos.le
      have hp_nonneg : 0 ≤ uniformProb (n := n) (m := m) (Pbad s) := by
        unfold uniformProb; positivity
      -- Helper: `a^4 ≤ b^4 → a ≤ b` for `0 ≤ a, 0 ≤ b`.
      have root4 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 4 ≤ b ^ 4 → a ≤ b := by
        intro a b ha hb hle
        by_contra hlt; push Not at hlt
        have : b ^ 4 < a ^ 4 := pow_lt_pow_left₀ hlt hb (by norm_num)
        linarith
      split_ifs with h2 h3 hM
      · subst h2
        apply root4 _ _ hp_nonneg (Real.sqrt_nonneg _)
        have hsq : (Real.sqrt (2 * B / (n : ℝ))) ^ 4 = (2 * B / (n : ℝ)) ^ 2 := by
          have : (Real.sqrt (2 * B / (n : ℝ))) ^ 4 =
              ((Real.sqrt (2 * B / (n : ℝ))) ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt (by positivity)]
        rw [hsq]
        have heq2 : B * ((2 : ℕ) : ℝ) / (n : ℝ) = 2 * B / (n : ℝ) := by push_cast; ring
        rwa [heq2] at hp4
      · subst h3
        apply root4 _ _ hp_nonneg (Real.sqrt_nonneg _)
        have hsq : (Real.sqrt (3 * B / (n : ℝ))) ^ 4 = (3 * B / (n : ℝ)) ^ 2 := by
          have : (Real.sqrt (3 * B / (n : ℝ))) ^ 4 =
              ((Real.sqrt (3 * B / (n : ℝ))) ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt (by positivity)]
        rw [hsq]
        have hle1 : 3 * B / (n : ℝ) ≤ 1 := (div_le_one hnpos).2 hn3B
        have hcube : (3 * B / (n : ℝ)) ^ 3 ≤ (3 * B / (n : ℝ)) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) hle1 (by norm_num)
        have heq3 : B * ((3 : ℕ) : ℝ) / (n : ℝ) = 3 * B / (n : ℝ) := by push_cast; ring
        rw [heq3] at hp4
        exact hp4.trans hcube
      · have hs4 : 4 ≤ s := by omega
        apply root4 _ _ hp_nonneg (by positivity)
        have hrhs : ((B * (M : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ (s - 4)) ^ 4 =
            (B * (M : ℝ) / (n : ℝ)) ^ 4 * (1 / 16 : ℝ) ^ (s - 4) := by
          rw [mul_pow, ← pow_mul, mul_comm (s - 4) 4, pow_mul]
          norm_num
        rw [hrhs]
        have hsplit : (B * (s : ℝ) / (n : ℝ)) ^ s =
            (B * (s : ℝ) / (n : ℝ)) ^ 4 * (B * (s : ℝ) / (n : ℝ)) ^ (s - 4) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit] at hp4
        have hsM : B * (s : ℝ) / (n : ℝ) ≤ B * (M : ℝ) / (n : ℝ) := by
          gcongr
        exact hp4.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hsM 4)
          (pow_le_pow_left₀ (by positivity) hBsn_le (s - 4)) (by positivity) (by positivity))
      · apply root4 _ _ hp_nonneg (by positivity)
        have hrhs : ((1 / 2 : ℝ) ^ s) ^ 4 = (1 / 16 : ℝ) ^ s := by
          rw [← pow_mul, mul_comm s 4, pow_mul]; norm_num
        rw [hrhs]
        exact hp4.trans (pow_le_pow_left₀ (by positivity) hBsn_le s)
    -- Sum the piecewise upper bound over `s ∈ Icc 2 ⌊δn⌋`.
    have hgeom : ∀ (k : ℕ), ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
      intro k
      have h := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) k
      rw [h]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      have heq : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) := by ring
      linarith
    have hsum_bad : ∑ s ∈ Finset.Icc 2 (Nat.floor (δ * (n : ℝ))),
          uniformProb (n := n) (m := m) (Pbad s) ≤
        Real.sqrt (2 * B / (n : ℝ)) + Real.sqrt (3 * B / (n : ℝ)) +
          2 * B * (M : ℝ) / (n : ℝ) + 2 * (1 / 2 : ℝ) ^ M := by
      let S := Finset.Icc 2 (Nat.floor (δ * (n : ℝ)))
      have h1 := Finset.sum_le_sum hterm_le
      have hpw : ∀ s ∈ S,
          (if s = 2 then Real.sqrt (2 * B / (n : ℝ))
          else if s = 3 then Real.sqrt (3 * B / (n : ℝ))
          else if s ≤ M then (B * (M : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ (s - 4)
          else (1 / 2 : ℝ) ^ s) ≤
          (if s = 2 then Real.sqrt (2 * B / (n : ℝ)) else 0) +
          (if s = 3 then Real.sqrt (3 * B / (n : ℝ)) else 0) +
          (if 4 ≤ s ∧ s ≤ M then (B * (M : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ (s - 4) else 0) +
          (if M < s then (1 / 2 : ℝ) ^ s else 0) := by
        intro s hs
        have hs2 : 2 ≤ s := (Finset.mem_Icc.1 hs).1
        have hp1 : (0 : ℝ) ≤ Real.sqrt (2 * B / (n : ℝ)) := Real.sqrt_nonneg _
        have hp2 : (0 : ℝ) ≤ Real.sqrt (3 * B / (n : ℝ)) := Real.sqrt_nonneg _
        have hp3 : (0 : ℝ) ≤ (B * (M : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ (s - 4) := by positivity
        have hp4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by positivity
        split_ifs <;> first | omega | linarith
      have h2 := h1.trans (Finset.sum_le_sum hpw)
      simp only [Finset.sum_add_distrib] at h2
      have hsum2 : ∑ s ∈ S, (if s = 2 then Real.sqrt (2 * B / (n : ℝ)) else 0) ≤
          Real.sqrt (2 * B / (n : ℝ)) := by
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact Real.sqrt_nonneg _
      have hsum3 : ∑ s ∈ S, (if s = 3 then Real.sqrt (3 * B / (n : ℝ)) else 0) ≤
          Real.sqrt (3 * B / (n : ℝ)) := by
        rw [Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact Real.sqrt_nonneg _
      have hsumMid : ∑ s ∈ S, (if 4 ≤ s ∧ s ≤ M then (B * (M : ℝ) / (n : ℝ)) *
          (1 / 2 : ℝ) ^ (s - 4) else 0) ≤ 2 * B * (M : ℝ) / (n : ℝ) := by
        rw [← Finset.sum_filter]
        have hsub_mid : S.filter (fun s => 4 ≤ s ∧ s ≤ M) ⊆
            (Finset.range (M + 1)).image (· + 4) := by
          intro s hs
          have hcond := (Finset.mem_filter.1 hs).2
          exact Finset.mem_image.2 ⟨s - 4, Finset.mem_range.2 (by omega), by omega⟩
        calc ∑ s ∈ S.filter (fun s => 4 ≤ s ∧ s ≤ M),
                (B * (M : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ (s - 4)
            ≤ ∑ s ∈ (Finset.range (M + 1)).image (· + 4),
                (B * (M : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ (s - 4) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_mid fun _ _ _ => by positivity
          _ = ∑ j ∈ Finset.range (M + 1), (B * (M : ℝ) / (n : ℝ)) * (1 / 2 : ℝ) ^ j := by
              rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
              refine Finset.sum_congr rfl fun j _ => by simp
          _ = (B * (M : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j := by
              rw [← Finset.mul_sum]
          _ ≤ (B * (M : ℝ) / (n : ℝ)) * 2 :=
              mul_le_mul_of_nonneg_left (hgeom (M + 1)) (by positivity)
          _ = 2 * B * (M : ℝ) / (n : ℝ) := by ring
      have hsumHi : ∑ s ∈ S, (if M < s then (1 / 2 : ℝ) ^ s else 0) ≤ 2 * (1 / 2 : ℝ) ^ M := by
        rw [← Finset.sum_filter]
        have hsub_hi : S.filter (fun s => M < s) ⊆
            (Finset.range (Nat.floor (δ * (n : ℝ)) + 1)).image (· + M) := by
          intro s hs
          have hs1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hs).1).2
          have hs2 := (Finset.mem_filter.1 hs).2
          exact Finset.mem_image.2 ⟨s - M, Finset.mem_range.2 (by omega), by omega⟩
        calc ∑ s ∈ S.filter (fun s => M < s), (1 / 2 : ℝ) ^ s
            ≤ ∑ s ∈ (Finset.range (Nat.floor (δ * (n : ℝ)) + 1)).image (· + M), (1 / 2 : ℝ) ^ s :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun _ _ _ => by positivity
          _ = ∑ j ∈ Finset.range (Nat.floor (δ * (n : ℝ)) + 1), (1 / 2 : ℝ) ^ (j + M) := by
              rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
          _ = (1 / 2 : ℝ) ^ M * ∑ j ∈ Finset.range (Nat.floor (δ * (n : ℝ)) + 1),
                (1 / 2 : ℝ) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by rw [pow_add, mul_comm]
          _ ≤ (1 / 2 : ℝ) ^ M * 2 :=
              mul_le_mul_of_nonneg_left (hgeom _) (by positivity)
          _ = 2 * (1 / 2 : ℝ) ^ M := by ring
      linarith
    have hsat_le := uniformProb_sat_le (n := n) (m := m) hn3
    simp only [upper]
    linarith
  -- Show `upper n → 0` as `n → ∞`.
  have htend_inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htend_sqrt_nat : Tendsto (fun n : ℕ => Nat.sqrt n) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * b, fun n hn => ?_⟩
    exact Nat.le_sqrt.2 hn
  have htend1 := tendsto_sat_bound_zero hC
  have htend2 : Tendsto (fun n : ℕ => Real.sqrt (2 * B / (n : ℝ))) atTop (nhds 0) := by
    have hinner : Tendsto (fun n : ℕ => 2 * B / (n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 2 * B)).mul htend_inv
    have h := (Real.continuous_sqrt.tendsto 0).comp hinner
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  have htend3 : Tendsto (fun n : ℕ => Real.sqrt (3 * B / (n : ℝ))) atTop (nhds 0) := by
    have hinner : Tendsto (fun n : ℕ => 3 * B / (n : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 3 * B)).mul htend_inv
    have h := (Real.continuous_sqrt.tendsto 0).comp hinner
    simpa only [Function.comp_def, Real.sqrt_zero] using h
  have htend4 : Tendsto (fun n : ℕ => 2 * B * (Nat.sqrt n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hbound : ∀ n : ℕ, 2 * B * (Nat.sqrt n : ℝ) / (n : ℝ) ≤ 2 * B * Real.sqrt ((n : ℝ)⁻¹) := by
      intro n
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
        have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hnpos.le]
          have : Nat.sqrt n ^ 2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
          exact_mod_cast this
        calc 2 * B * (Nat.sqrt n : ℝ) / (n : ℝ)
            ≤ 2 * B * Real.sqrt (n : ℝ) / (n : ℝ) := by gcongr
          _ = 2 * B * Real.sqrt ((n : ℝ)⁻¹) := by
              rw [Real.sqrt_inv, mul_div_assoc]
              congr 1
              have hsp : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
              field_simp [hnpos.ne', hsp.ne']
              exact Real.sq_sqrt hnpos.le
    have htend_rhs : Tendsto (fun n : ℕ => 2 * B * Real.sqrt ((n : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 2 * B)).mul
        ((Real.continuous_sqrt.tendsto 0).comp htend_inv)
    exact squeeze_zero (fun n => by positivity) hbound htend_rhs
  have htend5 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ (Nat.sqrt n)) atTop (nhds 0) := by
    have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hpow.comp htend_sqrt_nat)
  have htend_upper : Tendsto upper atTop (nhds 0) := by
    simpa [upper] using (((htend1.add htend2).add htend3).add htend4).add htend5
  have hfail_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ failProb n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    simp only [failProb]
    rw [uniformProb_eq]
    have hle1 : (#(Finset.univ.filter fun F : Fin (Nat.ceil (C * (n : ℝ))) → ThreeClause n =>
        (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
        (ThreeCNF.toLinearSystem F).IsBoundaryExpanding (Nat.floor (δ * (n : ℝ))) 3 (1 / 2)) : ℝ) ≤
        (Fintype.card (Fin (Nat.ceil (C * (n : ℝ))) → ThreeClause n) : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    have htot : (0 : ℝ) < (Fintype.card (Fin (Nat.ceil (C * (n : ℝ))) → ThreeClause n) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, ThreeClause.card_threeClause]
      have h1 : 0 < n := by omega
      have h2 : 0 < n - 1 := by omega
      have h3 : 0 < n - 2 := by omega
      exact Nat.cast_pos.2 (pow_pos (by positivity) _)
    have hdiv : (#(Finset.univ.filter fun F : Fin (Nat.ceil (C * (n : ℝ))) → ThreeClause n =>
        (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
        (ThreeCNF.toLinearSystem F).IsBoundaryExpanding (Nat.floor (δ * (n : ℝ))) 3 (1 / 2)) : ℝ) /
        (Fintype.card (Fin (Nat.ceil (C * (n : ℝ))) → ThreeClause n) : ℝ) ≤ 1 :=
      (div_le_one htot).2 hle1
    linarith
  have htend_fail : Tendsto failProb atTop (nhds 0) :=
    squeeze_zero' hfail_nonneg hfail_bound htend_upper
  have hrew : (fun n : ℕ =>
      let m := Nat.ceil (C * (n : ℝ))
      uniformProb (n := n) (m := m) fun F =>
        (∀ α : Fin n → Bool, (ThreeCNF.toCNF F).eval α = false) ∧
        (ThreeCNF.toLinearSystem F).IsBoundaryExpanding (Nat.floor (δ * (n : ℝ))) 3 (1 / 2)) =
      fun n => 1 - failProb n := by
    funext n; simp [failProb]
  rw [hrew]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend_fail

end Papers.arxiv_2403_02275
