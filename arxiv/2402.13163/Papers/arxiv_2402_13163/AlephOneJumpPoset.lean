module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Andrews, Steffen Lempp, Alberto
   Marcone, Joseph S. Miller, Manlio Valenti, "A jump operator on the Weihrauch degrees",
   arXiv:2402.13163, https://arxiv.org/abs/2402.13163v2, DOI:
   https://doi.org/10.1177/22113568241309768. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13163.AbstractJump
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.SetTheory.Cardinal.Regular

/-!
# An $\aleph_1$-Sized Upper-Directed Poset Without a Jump Operator

This module formalizes the uncountable counterexample from Section 5 of Uri Andrews, Steffen
Lempp, Alberto Marcone, Joseph S. Miller, and Manlio Valenti, *A jump operator on the Weihrauch
degrees* (`arXiv:2402.13163v2`), under standard Lean axioms:

- The type `Omega1Idx` of countable ordinals $\alpha < \omega_1$ and the $\aleph_1$-sized partial
  order `AlephOneDirectedPoset` decomposing as $Q \sqcup R$, where $Q = \omega_1$ is ordered as an
  antichain and $R$ consists of all nonempty finite subsets of $\omega_1$ ordered by inclusion,
  with $\alpha \le_P t$ whenever $\alpha \le \gamma$ for some $\gamma \in t$.
- Equivalence between the explicit partial order on `AlephOneDirectedPoset` and the transitive
  closure of the generating relation $\le_Q \cup \le_R \cup \{(\alpha, \{\gamma\}) : \alpha \le
  \gamma\}$ (`AlephOneDirectedStep`, `alephOneDirectedPoset_le_iff_transGen`).
- Upper-directedness (`instIsDirectedAlephOneDirectedPoset`), absence of a maximum element
  (`instNoMaxOrderAlephOneDirectedPoset`), cardinality $\aleph_1$ (`mk_alephOneDirectedPoset`),
  and nonexistence of any jump operator (`not_exists_isJumpOperator_alephOneDirectedPoset`,
  `exists_aleph_one_isDirected_noMaxOrder_not_exists_isJumpOperator`).

## Main declarations

- `Papers.arxiv_2402_13163.Omega1Idx`, `Papers.arxiv_2402_13163.AlephOneDirectedPoset`,
  `Papers.arxiv_2402_13163.AlephOneDirectedPoset.ofSum`,
  `Papers.arxiv_2402_13163.AlephOneDirectedPoset.inl`,
  `Papers.arxiv_2402_13163.AlephOneDirectedPoset.inr`.
- `Papers.arxiv_2402_13163.alephOneDirectedLe`,
  `Papers.arxiv_2402_13163.instPartialOrderAlephOneDirectedPoset`,
  `Papers.arxiv_2402_13163.AlephOneDirectedStep`,
  `Papers.arxiv_2402_13163.alephOneDirectedPoset_le_iff_transGen`.
- `Papers.arxiv_2402_13163.instIsDirectedAlephOneDirectedPoset`,
  `Papers.arxiv_2402_13163.instNoMaxOrderAlephOneDirectedPoset`,
  `Papers.arxiv_2402_13163.mk_alephOneDirectedPoset`.
- `Papers.arxiv_2402_13163.not_exists_isJumpOperator_alephOneDirectedPoset`,
  `Papers.arxiv_2402_13163.exists_aleph_one_isDirected_noMaxOrder_not_exists_isJumpOperator`.

## Source correspondence

- `jump.tex` (`arXiv:2402.13163v2`):
  - Section 5, Remark 5.1 (`\label{sec:conclusions}`, lines 1934–1966): `Omega1Idx`,
    `AlephOneDirectedPoset`, `AlephOneDirectedStep`, `alephOneDirectedPoset_le_iff_transGen`,
    `instIsDirectedAlephOneDirectedPoset`, `instNoMaxOrderAlephOneDirectedPoset`,
    `mk_alephOneDirectedPoset`, `not_exists_isJumpOperator_alephOneDirectedPoset`,
    `exists_aleph_one_isDirected_noMaxOrder_not_exists_isJumpOperator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13163

/-! ### An $\aleph_1$-sized upper-directed poset without maximum admitting no jump operator -/

section AlephOneCounterexample

/-- The type of countable ordinals $\alpha < \omega_1$, defined as the initial segment below
`(Cardinal.aleph 1).ord` in `Ordinal.{0}`. -/
@[expose]
def Omega1Idx : Type 1 :=
  {α : Ordinal.{0} // α < (Cardinal.aleph 1).ord}

/-- Standard linear order on `Omega1Idx` inherited from `Ordinal.{0}`. -/
noncomputable instance instLinearOrderOmega1Idx : LinearOrder Omega1Idx :=
  Subtype.instLinearOrder _

/-- Well-foundedness of `<` on `Omega1Idx`. -/
instance instWellFoundedLTOmega1Idx : WellFoundedLT Omega1Idx :=
  Subtype.wellFoundedLT _

/-- The $\aleph_1$-sized partial order $P = Q \sqcup R$, where $Q = \omega_1$ is ordered as an
antichain and $R$ is the collection of nonempty finite subsets of $\omega_1$ ordered by inclusion,
with $\alpha <_P s$ whenever $\exists \gamma \in s,\, \alpha \le \gamma$. -/
@[expose]
def AlephOneDirectedPoset : Type 1 :=
  Omega1Idx ⊕ {s : Finset Omega1Idx // s.Nonempty}

/-- Canonical bijection between `Omega1Idx ⊕ {s : Finset Omega1Idx // s.Nonempty}` and
`AlephOneDirectedPoset`. -/
def AlephOneDirectedPoset.ofSum :
    (Omega1Idx ⊕ {s : Finset Omega1Idx // s.Nonempty}) ≃ AlephOneDirectedPoset :=
  Equiv.refl _

/-- Left injection of a countable ordinal into the antichain part $Q$ of
`AlephOneDirectedPoset`. -/
def AlephOneDirectedPoset.inl (α : Omega1Idx) : AlephOneDirectedPoset :=
  AlephOneDirectedPoset.ofSum (Sum.inl α)

/-- Definitional equality for `AlephOneDirectedPoset.inl`. -/
theorem AlephOneDirectedPoset.inl_def (α : Omega1Idx) :
    AlephOneDirectedPoset.inl α = AlephOneDirectedPoset.ofSum (Sum.inl α) := by rfl

/-- Right injection of a nonempty finite set of countable ordinals into $R$ inside
`AlephOneDirectedPoset`. -/
def AlephOneDirectedPoset.inr (s : {s : Finset Omega1Idx // s.Nonempty}) :
    AlephOneDirectedPoset := AlephOneDirectedPoset.ofSum (Sum.inr s)

/-- Definitional equality for `AlephOneDirectedPoset.inr`. -/
theorem AlephOneDirectedPoset.inr_def (s : {s : Finset Omega1Idx // s.Nonempty}) :
    AlephOneDirectedPoset.inr s = AlephOneDirectedPoset.ofSum (Sum.inr s) := by rfl

/-- `AlephOneDirectedPoset.ofSum` sends `Sum.inl α` to `AlephOneDirectedPoset.inl α`. -/
@[simp, grind =] theorem AlephOneDirectedPoset.ofSum_inl (α : Omega1Idx) :
    AlephOneDirectedPoset.ofSum (Sum.inl α) = AlephOneDirectedPoset.inl α := by rfl

/-- `AlephOneDirectedPoset.ofSum` sends `Sum.inr s` to `AlephOneDirectedPoset.inr s`. -/
@[simp, grind =] theorem AlephOneDirectedPoset.ofSum_inr
    (s : {s : Finset Omega1Idx // s.Nonempty}) :
    AlephOneDirectedPoset.ofSum (Sum.inr s) = AlephOneDirectedPoset.inr s := by rfl

/-- `AlephOneDirectedPoset.ofSum.symm` sends `AlephOneDirectedPoset.inl α` to `Sum.inl α`. -/
@[simp, grind =] theorem AlephOneDirectedPoset.ofSum_symm_inl (α : Omega1Idx) :
    AlephOneDirectedPoset.ofSum.symm (AlephOneDirectedPoset.inl α) = Sum.inl α := by rfl

/-- `AlephOneDirectedPoset.ofSum.symm` sends `AlephOneDirectedPoset.inr s` to `Sum.inr s`. -/
@[simp, grind =] theorem AlephOneDirectedPoset.ofSum_symm_inr
    (s : {s : Finset Omega1Idx // s.Nonempty}) :
    AlephOneDirectedPoset.ofSum.symm (AlephOneDirectedPoset.inr s) = Sum.inr s := by rfl

/-- Explicit partial order relation on `AlephOneDirectedPoset`. -/
def alephOneDirectedLe (x y : AlephOneDirectedPoset) : Prop :=
  match AlephOneDirectedPoset.ofSum.symm x, AlephOneDirectedPoset.ofSum.symm y with
  | Sum.inl α, Sum.inl β => α = β
  | Sum.inr s, Sum.inr t => s.1 ⊆ t.1
  | Sum.inl α, Sum.inr t => ∃ γ ∈ t.1, α ≤ γ
  | Sum.inr _, Sum.inl _ => False

/-- Definitional characterization of `alephOneDirectedLe`. -/
theorem alephOneDirectedLe_def (x y : AlephOneDirectedPoset) :
    alephOneDirectedLe x y =
      match AlephOneDirectedPoset.ofSum.symm x, AlephOneDirectedPoset.ofSum.symm y with
      | Sum.inl α, Sum.inl β => α = β
      | Sum.inr s, Sum.inr t => s.1 ⊆ t.1
      | Sum.inl α, Sum.inr t => ∃ γ ∈ t.1, α ≤ γ
      | Sum.inr _, Sum.inl _ => False := by rfl

/-- Partial order instance on `AlephOneDirectedPoset`. -/
instance instPartialOrderAlephOneDirectedPoset : PartialOrder AlephOneDirectedPoset where
  le := alephOneDirectedLe
  le_refl x := by
    obtain ⟨sx, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective x
    rcases sx with α | s <;> [rfl; exact Finset.Subset.refl s.1]
  le_trans x y z hxy hyz := by
    obtain ⟨sx, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective x
    obtain ⟨sy, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective y
    obtain ⟨sz, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective z
    rcases sx with α | r <;> rcases sy with β | s <;> rcases sz with δ | t
    · exact hxy.trans hyz
    · change ∃ γ ∈ t.1, α ≤ γ; rwa [show α = β from hxy]
    · exact False.elim hyz
    · obtain ⟨γ, hγ, hαγ⟩ := hxy; exact ⟨γ, hyz hγ, hαγ⟩
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact hxy.trans hyz
  le_antisymm x y hxy hyx := by
    obtain ⟨sx, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective x
    obtain ⟨sy, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective y
    rcases sx with α | s <;> rcases sy with β | t
    · exact congrArg AlephOneDirectedPoset.ofSum (congrArg Sum.inl hxy)
    · exact False.elim hyx
    · exact False.elim hxy
    · exact congrArg AlephOneDirectedPoset.ofSum
        (congrArg Sum.inr (Subtype.ext (Finset.Subset.antisymm hxy hyx)))

/-- `alephOneDirectedLe` coincides with `≤` on `AlephOneDirectedPoset`. -/
@[simp, grind =] theorem alephOneDirectedLe_iff {x y : AlephOneDirectedPoset} :
    alephOneDirectedLe x y ↔ x ≤ y := by rfl

/-- Two elements of the antichain $Q$ in `AlephOneDirectedPoset` are comparable iff equal. -/
@[simp, grind =] theorem alephOneDirectedPoset_inl_le_inl_iff {α β : Omega1Idx} :
    AlephOneDirectedPoset.inl α ≤ AlephOneDirectedPoset.inl β ↔ α = β := by rfl

/-- Elements of $R$ in `AlephOneDirectedPoset` are ordered by finite-set inclusion. -/
@[simp, grind =] theorem alephOneDirectedPoset_inr_le_inr_iff
    {s t : {s : Finset Omega1Idx // s.Nonempty}} :
    AlephOneDirectedPoset.inr s ≤ AlephOneDirectedPoset.inr t ↔ s.1 ⊆ t.1 := by rfl

/-- An ordinal $\alpha \in Q$ lies below $t \in R$ iff $\alpha \le \gamma$ for some
$\gamma \in t$. -/
@[simp, grind =] theorem alephOneDirectedPoset_inl_le_inr_iff {α : Omega1Idx}
    {t : {s : Finset Omega1Idx // s.Nonempty}} :
    AlephOneDirectedPoset.inl α ≤ AlephOneDirectedPoset.inr t ↔ ∃ γ ∈ t.1, α ≤ γ := by rfl

/-- No finite-set element of $R$ lies below an ordinal element of $Q$ in
`AlephOneDirectedPoset`. -/
@[simp] theorem not_alephOneDirectedPoset_inr_le_inl
    {s : {s : Finset Omega1Idx // s.Nonempty}} {α : Omega1Idx} :
    ¬ (AlephOneDirectedPoset.inr s ≤ AlephOneDirectedPoset.inl α) := fun h ↦ h

/-- Generating relation $\le_Q \cup \le_R \cup \{(\alpha, \{\gamma\}) : \alpha \le \gamma\}$ on
`AlephOneDirectedPoset` prior to taking the transitive closure. -/
def AlephOneDirectedStep (x y : AlephOneDirectedPoset) : Prop :=
  match AlephOneDirectedPoset.ofSum.symm x, AlephOneDirectedPoset.ofSum.symm y with
  | Sum.inl α, Sum.inl β => α = β
  | Sum.inr s, Sum.inr t => s.1 ⊆ t.1
  | Sum.inl α, Sum.inr t => ∃ γ : Omega1Idx, α ≤ γ ∧ t = ⟨{γ}, Finset.singleton_nonempty γ⟩
  | Sum.inr _, Sum.inl _ => False

/-- Definitional equality for `AlephOneDirectedStep`. -/
theorem alephOneDirectedStep_def (x y : AlephOneDirectedPoset) :
    AlephOneDirectedStep x y =
      match AlephOneDirectedPoset.ofSum.symm x, AlephOneDirectedPoset.ofSum.symm y with
      | Sum.inl α, Sum.inl β => α = β
      | Sum.inr s, Sum.inr t => s.1 ⊆ t.1
      | Sum.inl α, Sum.inr t => ∃ γ : Omega1Idx, α ≤ γ ∧ t = ⟨{γ}, Finset.singleton_nonempty γ⟩
      | Sum.inr _, Sum.inl _ => False := by rfl

/-- Characterization of `AlephOneDirectedStep` as the union of equality on $Q$, subset inclusion
on $R$, and singleton comparison pairs $\{(\alpha, \{\gamma\}) : \alpha \le \gamma\}$. -/
@[simp, grind =] theorem alephOneDirectedStep_iff {x y : AlephOneDirectedPoset} :
    AlephOneDirectedStep x y ↔
      (∃ α β : Omega1Idx,
        x = AlephOneDirectedPoset.inl α ∧ y = AlephOneDirectedPoset.inl β ∧ α = β) ∨
      (∃ s t : {s : Finset Omega1Idx // s.Nonempty},
        x = AlephOneDirectedPoset.inr s ∧ y = AlephOneDirectedPoset.inr t ∧ s.1 ⊆ t.1) ∨
      (∃ α γ : Omega1Idx, α ≤ γ ∧ x = AlephOneDirectedPoset.inl α ∧
        y = AlephOneDirectedPoset.inr ⟨{γ}, Finset.singleton_nonempty γ⟩) := by
  obtain ⟨sx, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective x
  obtain ⟨sy, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective y
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases sx with α | s <;> rcases sy with β | t
    · exact Or.inl ⟨α, β, rfl, rfl, h⟩
    · obtain ⟨γ, hle, ht⟩ := h
      exact Or.inr (Or.inr ⟨α, γ, hle, rfl, congrArg AlephOneDirectedPoset.inr ht⟩)
    · exact False.elim h
    · exact Or.inr (Or.inl ⟨s, t, rfl, rfl, h⟩)
  · rcases h with ⟨α, β, hx, hy, rfl⟩ | ⟨s, t, hx, hy, hst⟩ | ⟨α, γ, hle, hx, hy⟩
    · rw [hx, hy]; rfl
    · rw [hx, hy]; exact hst
    · rw [hx, hy]; exact ⟨γ, hle, rfl⟩

private lemma le_of_alephOneDirectedStep {a b : AlephOneDirectedPoset}
    (h : AlephOneDirectedStep a b) : a ≤ b := by
  obtain ⟨sa, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective a
  obtain ⟨sb, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective b
  rcases sa with α | s <;> rcases sb with β | t
  · exact h
  · obtain ⟨γ, hαγ, rfl⟩ := h; exact ⟨γ, Finset.mem_singleton_self γ, hαγ⟩
  · exact False.elim h
  · exact h

/-- The partial order on `AlephOneDirectedPoset` coincides with the transitive closure of
`AlephOneDirectedStep`. -/
theorem alephOneDirectedPoset_le_iff_transGen {x y : AlephOneDirectedPoset} :
    x ≤ y ↔ Relation.TransGen AlephOneDirectedStep x y := by
  refine ⟨fun hxy ↦ ?_, fun htr ↦ ?_⟩
  · obtain ⟨sx, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective x
    obtain ⟨sy, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective y
    rcases sx with α | s <;> rcases sy with β | t
    · exact Relation.TransGen.single hxy
    · obtain ⟨γ, hγ, hαγ⟩ := hxy
      exact Relation.TransGen.tail
        (b := AlephOneDirectedPoset.inr ⟨{γ}, Finset.singleton_nonempty γ⟩)
        (Relation.TransGen.single ⟨γ, hαγ, rfl⟩) (Finset.singleton_subset_iff.mpr hγ)
    · exact False.elim hxy
    · exact Relation.TransGen.single hxy
  · induction htr with
    | single h => exact le_of_alephOneDirectedStep h
    | tail _ hbc ih => exact ih.trans (le_of_alephOneDirectedStep hbc)

/-- `AlephOneDirectedPoset` is upper-directed: any two elements admit a common upper bound in
$R$. -/
instance instIsDirectedAlephOneDirectedPoset : IsDirected AlephOneDirectedPoset (· ≤ ·) where
  directed x y := by
    classical
    let liftToSet (z : AlephOneDirectedPoset) : {s : Finset Omega1Idx // s.Nonempty} :=
      match AlephOneDirectedPoset.ofSum.symm z with
      | Sum.inl α => ⟨{α}, Finset.singleton_nonempty α⟩
      | Sum.inr s => s
    have hle_lift : ∀ z : AlephOneDirectedPoset,
        z ≤ AlephOneDirectedPoset.inr (liftToSet z) := fun z ↦ by
      obtain ⟨sz, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective z
      rcases sz with α | s <;> [exact ⟨α, Finset.mem_singleton_self α, le_rfl⟩; rfl]
    refine ⟨AlephOneDirectedPoset.inr ⟨(liftToSet x).1 ∪ (liftToSet y).1,
        (liftToSet x).2.mono Finset.subset_union_left⟩,
      (hle_lift x).trans (alephOneDirectedPoset_inr_le_inr_iff.mpr Finset.subset_union_left),
      (hle_lift y).trans (alephOneDirectedPoset_inr_le_inr_iff.mpr Finset.subset_union_right)⟩

private noncomputable def zeroOmega1Idx : Omega1Idx := ⟨0, Cardinal.isRegular_aleph_one.ord_pos⟩

private noncomputable def succOmega1Idx (α : Omega1Idx) : Omega1Idx :=
  ⟨Order.succ α.1, (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt α.2⟩

private lemma lt_succOmega1Idx (α : Omega1Idx) : α < succOmega1Idx α := Order.lt_succ α.1

/-- `AlephOneDirectedPoset` has no maximum element. -/
instance instNoMaxOrderAlephOneDirectedPoset : NoMaxOrder AlephOneDirectedPoset where
  exists_gt x := by
    classical
    obtain ⟨sx, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective x
    rcases sx with α | s
    · refine ⟨AlephOneDirectedPoset.inr ⟨{α}, Finset.singleton_nonempty α⟩,
        lt_of_le_not_ge (alephOneDirectedPoset_inl_le_inr_iff.mpr
          ⟨α, Finset.mem_singleton_self α, le_rfl⟩) not_alephOneDirectedPoset_inr_le_inl⟩
    · let μ : Omega1Idx := s.1.max' s.2
      let δ : Omega1Idx := succOmega1Idx μ
      have hδ_not_mem : δ ∉ s.1 := fun hmem ↦
        (lt_succOmega1Idx μ).not_ge (Finset.le_max' s.1 δ hmem)
      refine ⟨AlephOneDirectedPoset.inr ⟨insert δ s.1, Finset.insert_nonempty δ s.1⟩,
        lt_of_le_not_ge (alephOneDirectedPoset_inr_le_inr_iff.mpr (Finset.subset_insert δ s.1))
          fun hsub ↦ hδ_not_mem (alephOneDirectedPoset_inr_le_inr_iff.mp hsub
            (Finset.mem_insert_self δ s.1))⟩

private lemma mk_omega1Idx : Cardinal.mk Omega1Idx = Cardinal.aleph 1 := by
  change Cardinal.mk (Set.Iio (Cardinal.aleph.{0} 1).ord) = Cardinal.aleph 1
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, Cardinal.lift_aleph, Ordinal.lift_one]

/-- The cardinality of `AlephOneDirectedPoset` is $\aleph_1$. -/
theorem mk_alephOneDirectedPoset : Cardinal.mk AlephOneDirectedPoset = Cardinal.aleph 1 := by
  have hQ : Cardinal.mk Omega1Idx = Cardinal.aleph 1 := mk_omega1Idx
  have hinf : Infinite Omega1Idx := Cardinal.infinite_iff.mpr (hQ ▸ Cardinal.aleph0_le_aleph 1)
  have hR_le : Cardinal.mk {s : Finset Omega1Idx // s.Nonempty} ≤ Cardinal.aleph 1 :=
    (Cardinal.mk_subtype_le _).trans ((Cardinal.mk_finset_of_infinite Omega1Idx).trans hQ).le
  have hle : Cardinal.mk AlephOneDirectedPoset ≤ Cardinal.aleph 1 := by
    calc Cardinal.mk AlephOneDirectedPoset
      _ = Cardinal.mk Omega1Idx + Cardinal.mk {s : Finset Omega1Idx // s.Nonempty} := by
        simp [AlephOneDirectedPoset, Cardinal.mk_sum]
      _ ≤ Cardinal.aleph 1 + Cardinal.aleph 1 := add_le_add hQ.le hR_le
      _ = Cardinal.aleph 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  have hge : Cardinal.aleph 1 ≤ Cardinal.mk AlephOneDirectedPoset :=
    hQ ▸ Cardinal.mk_le_of_injective
      (AlephOneDirectedPoset.ofSum.injective.comp Sum.inl_injective)
  exact le_antisymm hle hge

/-- `AlephOneDirectedPoset` does not admit any jump operator. -/
theorem not_exists_isJumpOperator_alephOneDirectedPoset :
    ¬ ∃ j : AlephOneDirectedPoset → AlephOneDirectedPoset, IsJumpOperator j := by
  classical
  rintro ⟨j, hj⟩
  have hj_inr : ∀ x : AlephOneDirectedPoset,
      ∃ t : {s : Finset Omega1Idx // s.Nonempty}, j x = AlephOneDirectedPoset.inr t :=
    fun x ↦ by
      have hlt := hj.lt x
      obtain ⟨sj, hsj⟩ := AlephOneDirectedPoset.ofSum.surjective (j x)
      rcases sj with β | t
      · rw [AlephOneDirectedPoset.ofSum_inl] at hsj; rw [← hsj] at hlt
        obtain ⟨sx, rfl⟩ := AlephOneDirectedPoset.ofSum.surjective x
        rcases sx with α | s
        · exact False.elim (hlt.ne (congrArg AlephOneDirectedPoset.inl
            (alephOneDirectedPoset_inl_le_inl_iff.mp hlt.le)))
        · exact False.elim (not_alephOneDirectedPoset_inr_le_inl hlt.le)
      · exact ⟨t, hsj.symm⟩
  let J : AlephOneDirectedPoset → {s : Finset Omega1Idx // s.Nonempty} :=
    fun x ↦ (hj_inr x).choose
  have hJ_eq : ∀ x, j x = AlephOneDirectedPoset.inr (J x) := fun x ↦ (hj_inr x).choose_spec
  have hex_beta : ∀ α : Omega1Idx,
      ∃ β ∈ (J (AlephOneDirectedPoset.inl α)).1, α ≤ β := fun α ↦ by
    have hle := (hj.lt (AlephOneDirectedPoset.inl α)).le
    rw [hJ_eq] at hle; exact alephOneDirectedPoset_inl_le_inr_iff.mp hle
  let chooseBeta : Omega1Idx → Omega1Idx := fun α ↦ (hex_beta α).choose
  have hbeta_mem : ∀ α, chooseBeta α ∈ (J (AlephOneDirectedPoset.inl α)).1 :=
    fun α ↦ (hex_beta α).choose_spec.1
  have hbeta_ge : ∀ α, α ≤ chooseBeta α := fun α ↦ (hex_beta α).choose_spec.2
  have hbeta_in_singleton : ∀ {α γ : Omega1Idx}, α ≤ γ →
      chooseBeta α ∈ (J (AlephOneDirectedPoset.inr ⟨{γ}, Finset.singleton_nonempty γ⟩)).1 := by
    intro α γ hαγ
    have hinl_le : AlephOneDirectedPoset.inl α ≤
        AlephOneDirectedPoset.inr ⟨{γ}, Finset.singleton_nonempty γ⟩ :=
      alephOneDirectedPoset_inl_le_inr_iff.mpr ⟨γ, Finset.mem_singleton_self γ, hαγ⟩
    have hj_le := hj.monotone hinl_le
    rw [hJ_eq, hJ_eq] at hj_le
    exact (alephOneDirectedPoset_inr_le_inr_iff.mp hj_le) (hbeta_mem α)
  let αseq : ℕ → Omega1Idx := Nat.rec zeroOmega1Idx fun _ αn ↦
    succOmega1Idx
      ((J (AlephOneDirectedPoset.inl αn)).1.max' (J (AlephOneDirectedPoset.inl αn)).2)
  let βseq : ℕ → Omega1Idx := fun n ↦ chooseBeta (αseq n)
  have hβ_lt_αsucc : ∀ n : ℕ, βseq n < αseq (n + 1) := fun n ↦
    (Finset.le_max' _ _ (hbeta_mem (αseq n))).trans_lt (lt_succOmega1Idx _)
  have hβ_strictMono : StrictMono βseq :=
    strictMono_nat_of_lt_succ fun n ↦ (hβ_lt_αsucc n).trans_le (hbeta_ge (αseq (n + 1)))
  let αOrd : ℕ → Ordinal.{0} := fun n ↦ (αseq n).1
  have hsup_lt : (⨆ n : ℕ, αOrd n) < (Cardinal.aleph 1).ord := by
    rw [Cardinal.ord_aleph]
    exact Ordinal.iSup_lt_omega_one fun n ↦ lt_of_lt_of_eq (αseq n).2 (Cardinal.ord_aleph 1)
  let γ : Omega1Idx := ⟨⨆ n : ℕ, αOrd n, hsup_lt⟩
  have hbdd : BddAbove (Set.range αOrd) :=
    ⟨(Cardinal.aleph 1).ord, by rintro _ ⟨n, rfl⟩; exact (αseq n).2.le⟩
  have hα_le_γ : ∀ n : ℕ, αseq n ≤ γ := fun n ↦ le_ciSup hbdd n
  let tγ : {s : Finset Omega1Idx // s.Nonempty} := ⟨{γ}, Finset.singleton_nonempty γ⟩
  have hrange_sub : Set.range βseq ⊆ ↑((J (AlephOneDirectedPoset.inr tγ)).1) := by
    rintro _ ⟨n, rfl⟩; exact hbeta_in_singleton (hα_le_γ n)
  exact ((J (AlephOneDirectedPoset.inr tγ)).1.finite_toSet).not_infinite
    ((Set.infinite_range_of_injective hβ_strictMono.injective).mono hrange_sub)

private def AlephOnePosetZero : Type :=
  (Cardinal.aleph.{0} 1).ord.ToType ⊕
    {s : Finset (Cardinal.aleph.{0} 1).ord.ToType // s.Nonempty}

private noncomputable def alephOnePosetZeroEquiv : AlephOneDirectedPoset ≃ AlephOnePosetZero :=
  let eQ : Omega1Idx ≃ (Cardinal.aleph.{0} 1).ord.ToType :=
    (Ordinal.ToType.mk (o := (Cardinal.aleph.{0} 1).ord)).toEquiv
  let eR : {s : Finset Omega1Idx // s.Nonempty} ≃
      {s : Finset (Cardinal.aleph.{0} 1).ord.ToType // s.Nonempty} :=
    { toFun := fun s ↦ ⟨s.1.map eQ.toEmbedding, s.2.map⟩
      invFun := fun s ↦ ⟨s.1.map eQ.symm.toEmbedding, s.2.map⟩
      left_inv := fun s ↦ Subtype.ext (by ext x; simp)
      right_inv := fun s ↦ Subtype.ext (by ext x; simp) }
  Equiv.sumCongr eQ eR

private noncomputable instance instPartialOrderAlephOnePosetZero :
    PartialOrder AlephOnePosetZero :=
  PartialOrder.lift alephOnePosetZeroEquiv.symm alephOnePosetZeroEquiv.symm.injective

private noncomputable def alephOnePosetZeroOrderIso :
    AlephOneDirectedPoset ≃o AlephOnePosetZero :=
  { alephOnePosetZeroEquiv with
    map_rel_iff' := by
      intro a b
      change alephOnePosetZeroEquiv.symm (alephOnePosetZeroEquiv a) ≤
        alephOnePosetZeroEquiv.symm (alephOnePosetZeroEquiv b) ↔ a ≤ b
      simp }

/-- In `Type`, there exists an upper-directed partial order without maximum of cardinality
$\aleph_1$ that admits no jump operator. -/
theorem exists_aleph_one_isDirected_noMaxOrder_not_exists_isJumpOperator :
    ∃ (P : Type) (_ : PartialOrder P),
      IsDirected P (· ≤ ·) ∧ NoMaxOrder P ∧
      Cardinal.mk P = Cardinal.aleph 1 ∧ ¬ ∃ j : P → P, IsJumpOperator j := by
  let eIso := alephOnePosetZeroOrderIso
  refine ⟨AlephOnePosetZero, inferInstance, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w, hwu, hwv⟩ := directed_of (· ≤ ·) (eIso.symm u) (eIso.symm v)
    exact ⟨eIso w, by simpa using eIso.monotone hwu, by simpa using eIso.monotone hwv⟩
  · refine ⟨fun u ↦ ?_⟩
    obtain ⟨w, hw⟩ := exists_gt (eIso.symm u)
    exact ⟨eIso w, by simpa using eIso.lt_iff_lt.mpr hw⟩
  · apply Cardinal.lift_inj.{0, 1}.mp
    calc Cardinal.lift.{1} (Cardinal.mk AlephOnePosetZero)
      _ = Cardinal.mk AlephOneDirectedPoset := by
        simpa only [Cardinal.lift_uzero, Cardinal.lift_id] using
          (Cardinal.lift_mk_eq'.mpr ⟨alephOnePosetZeroEquiv.symm⟩)
      _ = Cardinal.aleph 1 := mk_alephOneDirectedPoset
      _ = Cardinal.lift.{1} (Cardinal.aleph 1) := by rw [Cardinal.lift_aleph, Ordinal.lift_one]
  · intro hj
    exact not_exists_isJumpOperator_alephOneDirectedPoset
      ((exists_isJumpOperator_iff_of_orderIso eIso).mpr hj)

end AlephOneCounterexample

end Papers.arxiv_2402_13163
