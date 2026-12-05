module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Quasimodules over bounded lattices", arXiv:2411.00730,
https://arxiv.org/abs/2411.00730. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Lattice.Pentagon
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2411_00730.ProductClosed

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Examples of Quasimodules over the Pentagon Lattice $\mathbf{N}_5$

This module formalizes the concrete examples on the five-element pentagon lattice
`PentagonN5` ($\mathbf{N}_5 = \{0 < a < c < 1,\; 0 < b < 1\}$ in the paper's notation, mapped to
`PentagonN5.bot < .a < .b < .top` and `PentagonN5.bot < .c < .top`):
non-modularity and $0$-distributivity of $\mathbf{N}_5$; orthogonal companions and closed
subquasimodules of $\mathbf{N}_5$ and $\mathbf{N}_5^n$; and the subquasimodule lattice,
orthogonal bases, orthogonality/closure tables, and closed subquasimodule Boolean algebra of
$\mathbf{Q} := \mathbf{N}_5 \times [0, a]$.

## Main declarations

- `n5_not_isModularLattice`, `n5_isZeroDistributive`, `n5_not_distrib`, `n5_not_distrib_witness`:
  $\mathbf{N}_5$ is $0$-distributive yet neither modular nor distributive.
- `N5Single`, `n5Vec`, `orthComp_singleton_n5Vec_bot`, `orthComp_singleton_n5Vec_a`,
  `orthComp_singleton_n5Vec_c`, `orthComp_singleton_n5Vec_b`, `orthComp_singleton_n5Vec_top`,
  `n5ClosedC`, `n5ClosedAB`, `eq_of_closedSubquasimodule_n5Single`, `n5ClosedOrderIsoBoolProd`,
  `card_closedSubquasimodule_n5Single`: singleton orthogonal companions and $4$-element Boolean
  algebra of closed subquasimodules of $\mathbf{N}_5$.
- `N5Pow`, `n5PowClosedOrderIso`, `card_closedSubquasimodule_n5Pow`: order isomorphism
  `ClosedSubquasimodule PentagonN5 (N5Pow n) ≃o (Fin n → Bool × Bool)` and cardinality
  `2 ^ (2 * n)` for all `n : ℕ`.
- `n5ProdFamily`, `N5Prod`, `n5ProdVec`, `n5ProdSubMem`, `P`, `n5ProdExtraSub`, `P_injective`,
  `n5ProdExtraSub_ne_P`, `exists_subquasimodule_ne_P`, `eq_P_or_extra_of_subquasimodule`,
  `n5ProdSubEquivFin21`, `card_subquasimodule_n5Prod`, `card_subquasimodule_n5Prod_ne_20`: the
  $20$ listed subquasimodules `P 0, ..., P 19` of $\mathbf{N}_5 \times [0, a]$, the omitted $21$st
  subquasimodule `n5ProdExtraSub`, and exhaustive classification giving cardinality $21$.
- `n5ProdBasis1`, `n5ProdBasis2`, `n5ProdBasis1_isOrthogonalBasis`,
  `n5ProdBasis2_isOrthogonalBasis`, `n5ProdBasis1_ncard`, `n5ProdBasis2_ncard`,
  `span_n5ProdBasis1`, `span_n5Prod_0a`, `span_n5Prod_10`, `span_n5ProdBasis2`,
  `span_n5Prod_0a_b0`, `span_n5Prod_0a_c0`, `span_n5Prod_0a_c0_ne_P7`, `span_n5Prod_b0_c0`:
  orthogonal bases of sizes $2$ and $3$, all span equations, and the repaired span identity.
- `orthIndex`, `closureIndex`, `orthCompSub_P`, `orthClosureSub_P`,
  `orthCompSub_n5ProdExtraSub`, `orthClosureSub_n5ProdExtraSub`,
  `closedSubquasimodule_n5Prod_iff`, `n5ProdClosedOrderIso`, `card_closedSubquasimodule_n5Prod`:
  full $20$-entry orthogonal/closure tables and $8$-element closed subquasimodule Boolean algebra.

## Source correspondence

From `main.tex`:

- Example (`\label{ex2}`, lines 105–133): `n5_not_isModularLattice`, `n5_isZeroDistributive`,
  `n5_not_distrib`, `n5_not_distrib_witness`.
- Example (`\label{ex1}`, lines 423–432): `N5Single`, `n5Vec`,
  `orthComp_singleton_n5Vec_bot`, `orthComp_singleton_n5Vec_a`, `orthComp_singleton_n5Vec_c`,
  `orthComp_singleton_n5Vec_b`, `orthComp_singleton_n5Vec_top`, `n5ClosedC`, `n5ClosedAB`,
  `eq_of_closedSubquasimodule_n5Single`, `n5ClosedOrderIsoBoolProd`,
  `card_closedSubquasimodule_n5Single`, `N5Pow`, `n5PowClosedOrderIso`,
  `card_closedSubquasimodule_n5Pow`.
- Example (`\label{ex1}`, lines 432–470 and 595–624): `n5ProdFamily`, `N5Prod`, `n5ProdVec`,
  `P`, `n5ProdExtraSub`, `P_injective`, `n5ProdExtraSub_ne_P`, `exists_subquasimodule_ne_P`,
  `eq_P_or_extra_of_subquasimodule`, `n5ProdSubEquivFin21`, `card_subquasimodule_n5Prod`,
  `n5ProdBasis1`, `n5ProdBasis2`, `n5ProdBasis1_isOrthogonalBasis`,
  `n5ProdBasis2_isOrthogonalBasis`, `span_n5ProdBasis1`, `span_n5Prod_0a`, `span_n5Prod_10`,
  `span_n5ProdBasis2`, `span_n5Prod_0a_b0`, `span_n5Prod_0a_c0`, `span_n5Prod_0a_c0_ne_P7`,
  `span_n5Prod_b0_c0`, `orthIndex`, `closureIndex`, `orthCompSub_P`, `orthClosureSub_P`,
  `closedSubquasimodule_n5Prod_iff`, `n5ProdClosedOrderIso`, `card_closedSubquasimodule_n5Prod`.

-/

public section

namespace Papers.arxiv_2411_00730

section ExampleEx2

/-- The five-element pentagon lattice `PentagonN5` ($\mathbf{N}_5$) is not modular. -/
theorem n5_not_isModularLattice : ¬ IsModularLattice PentagonN5 :=
  PentagonN5.not_isModularLattice

/-- The five-element pentagon lattice `PentagonN5` ($\mathbf{N}_5$) is $0$-distributive. -/
theorem n5_isZeroDistributive : IsZeroDistributive PentagonN5 :=
  PentagonN5.instIsZeroDistributive

/-- No `DistribLattice` instance on `PentagonN5` extends `PentagonN5.instLattice`. -/
theorem n5_not_distrib :
    ¬ ∃ d : DistribLattice PentagonN5, d.toLattice = PentagonN5.instLattice :=
  PentagonN5.not_exists_distribLattice

/-- Explicit triple witnessing failure of distributivity in `PentagonN5`. -/
theorem n5_not_distrib_witness :
    ∃ x y z : PentagonN5, ¬ ((x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) :=
  PentagonN5.not_distrib

end ExampleEx2

section ExampleN5SingleAndPow

/-- The single-factor canonical quasimodule over `PentagonN5` ($\mathbf{N}_5$). -/
abbrev N5Single : Type := IdealQuasimodule (⊤ : Order.Ideal PentagonN5)

/-- Canonical embedding of `PentagonN5` into `N5Single`. -/
@[expose] def n5Vec (x : PentagonN5) : N5Single :=
  (IdealQuasimodule.topOrderIso PentagonN5).symm x

@[simp, grind =] theorem n5Vec_val (x : PentagonN5) : (n5Vec x).val = x := rfl

/-- The canonical embedding `n5Vec` from `PentagonN5` into `N5Single` is injective. -/
theorem n5Vec_injective : Function.Injective n5Vec := fun _ _ h ↦
  (n5Vec_val _).symm.trans ((congrArg IdealQuasimodule.val h).trans (n5Vec_val _))

@[simp, grind =] theorem n5Vec_inj {x y : PentagonN5} : n5Vec x = n5Vec y ↔ x = y :=
  n5Vec_injective.eq_iff

private lemma n5Vec_bot_eq_bot : n5Vec .bot = ⊥ := IdealQuasimodule.ext rfl

/-- `n5Vec .bot` equals `0` in `N5Single`. -/
theorem n5Vec_bot : n5Vec .bot = 0 := IdealQuasimodule.ext rfl

/-- Addition in `N5Single` corresponds to join in `PentagonN5`. -/
@[grind =] theorem n5Vec_add (x y : PentagonN5) : n5Vec x + n5Vec y = n5Vec (x ⊔ y) :=
  IdealQuasimodule.ext rfl

@[simp, grind =] theorem n5Vec_smul (s x : PentagonN5) : s • n5Vec x = n5Vec (s ⊓ x) :=
  IdealQuasimodule.ext rfl

/-- Every element of `N5Single` equals `n5Vec u.val`. -/
theorem eq_n5Vec (u : N5Single) : u = n5Vec u.val := IdealQuasimodule.ext rfl

private theorem orthComp_singleton_n5Vec_eq (y : PentagonN5) (S : Set N5Single)
    (h : ∀ x : PentagonN5, PentagonN5.infFun x y = .bot ↔ n5Vec x ∈ S) :
    Quasimodule.orthComp ({n5Vec y} : Set N5Single) = S := by
  ext u
  rw [eq_n5Vec u, Quasimodule.mem_orthComp_iff, ← h]
  refine ⟨fun hdisj ↦ ?_, fun hinf _ hz ↦ ?_⟩
  · have hd := hdisj (n5Vec y) rfl
    rwa [IdealQuasimodule.orth_iff, n5Vec_val, n5Vec_val, PentagonN5.inf_eq_infFun,
      PentagonN5.bot_eq] at hd
  · rw [Set.mem_singleton_iff.1 hz, IdealQuasimodule.orth_iff, n5Vec_val, n5Vec_val,
      PentagonN5.inf_eq_infFun, PentagonN5.bot_eq]
    exact hinf

/-- In `N5Single`, `0^⊥ = {0, a, b, c, 1}` (`Set.univ`). -/
theorem orthComp_singleton_n5Vec_bot :
    Quasimodule.orthComp ({n5Vec .bot} : Set N5Single) = Set.univ := by
  rw [n5Vec_bot]; exact IdealQuasimodule.singleton_zero_orthComp

/-- In `N5Single`, `a^⊥ = {0, b}` (`{.bot, .c}`). -/
theorem orthComp_singleton_n5Vec_a :
    Quasimodule.orthComp ({n5Vec .a} : Set N5Single) = {n5Vec .bot, n5Vec .c} :=
  orthComp_singleton_n5Vec_eq .a _ fun x ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, n5Vec_inj]; revert x; decide

/-- In `N5Single`, `b^⊥ = {0, a, c}` (`{.bot, .a, .b}`). -/
theorem orthComp_singleton_n5Vec_c :
    Quasimodule.orthComp ({n5Vec .c} : Set N5Single) = {n5Vec .bot, n5Vec .a, n5Vec .b} :=
  orthComp_singleton_n5Vec_eq .c _ fun x ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, n5Vec_inj]; revert x; decide

/-- In `N5Single`, `c^⊥ = {0, b}` (`{.bot, .c}`). -/
theorem orthComp_singleton_n5Vec_b :
    Quasimodule.orthComp ({n5Vec .b} : Set N5Single) = {n5Vec .bot, n5Vec .c} :=
  orthComp_singleton_n5Vec_eq .b _ fun x ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, n5Vec_inj]; revert x; decide

/-- In `N5Single`, `1^⊥ = {0}` (`{.bot}`). -/
theorem orthComp_singleton_n5Vec_top :
    Quasimodule.orthComp ({n5Vec .top} : Set N5Single) = {n5Vec .bot} :=
  orthComp_singleton_n5Vec_eq .top _ fun x ↦ by
    simp only [Set.mem_singleton_iff, n5Vec_inj]; revert x; decide

/-- The closed subquasimodule `{0, b}` (`{.bot, .c}`) of `N5Single`. -/
@[expose] def n5ClosedC : ClosedSubquasimodule PentagonN5 N5Single where
  toSubquasimodule := IdealQuasimodule.orthCompSub {n5Vec .a}
  isClosed' := Quasimodule.isClosed_orthComp _

/-- The closed subquasimodule `{0, a, c}` (`{.bot, .a, .b}`) of `N5Single`. -/
@[expose] def n5ClosedAB : ClosedSubquasimodule PentagonN5 N5Single where
  toSubquasimodule := IdealQuasimodule.orthCompSub {n5Vec .c}
  isClosed' := Quasimodule.isClosed_orthComp _

@[simp, grind =] theorem coe_n5ClosedC :
    (n5ClosedC : Set N5Single) = {n5Vec .bot, n5Vec .c} := by
  change (IdealQuasimodule.orthCompSub {n5Vec .a} : Set N5Single) = _
  rw [IdealQuasimodule.coe_orthCompSub, orthComp_singleton_n5Vec_a]

@[simp, grind =] theorem coe_n5ClosedAB :
    (n5ClosedAB : Set N5Single) = {n5Vec .bot, n5Vec .a, n5Vec .b} := by
  change (IdealQuasimodule.orthCompSub {n5Vec .c} : Set N5Single) = _
  rw [IdealQuasimodule.coe_orthCompSub, orthComp_singleton_n5Vec_c]

@[simp] theorem mem_n5ClosedC_iff {u : N5Single} :
    u ∈ n5ClosedC ↔ u = n5Vec .bot ∨ u = n5Vec .c := by
  rw [← SetLike.mem_coe, coe_n5ClosedC]; rfl

@[simp] theorem mem_n5ClosedAB_iff {u : N5Single} :
    u ∈ n5ClosedAB ↔ u = n5Vec .bot ∨ u = n5Vec .a ∨ u = n5Vec .b := by
  rw [← SetLike.mem_coe, coe_n5ClosedAB]; rfl

private lemma n5Single_a_mem_of_b_or_top {C : ClosedSubquasimodule PentagonN5 N5Single}
    {x : PentagonN5} (hx : x = .b ∨ x = .top) (hmem : n5Vec x ∈ C) : n5Vec .a ∈ C := by
  have hs : (.a : PentagonN5) • n5Vec x = n5Vec .a := by
    rcases hx with rfl | rfl <;> simp [PentagonN5.inf_eq_infFun]
  exact hs ▸ C.toSubquasimodule.smul_mem .a hmem

private lemma n5Closed_eq_ab_of_c_notMem_of_a_mem
    {C : ClosedSubquasimodule PentagonN5 N5Single}
    (hc : n5Vec .c ∉ C) (ha : n5Vec .a ∈ C) : C = n5ClosedAB := by
  have htop : n5Vec .top ∉ C := fun ht ↦ hc <| by
    have hs : (.c : PentagonN5) • n5Vec .top = n5Vec .c := by simp [PentagonN5.inf_eq_infFun]
    exact hs ▸ C.toSubquasimodule.smul_mem .c ht
  have hc_orth : n5Vec .c ∈ Quasimodule.orthComp (C : Set N5Single) := fun y hy ↦ by
    rw [eq_n5Vec y] at hy ⊢
    rw [IdealQuasimodule.orth_iff, n5Vec_val, n5Vec_val, PentagonN5.inf_eq_infFun,
      PentagonN5.bot_eq]
    cases hyval : y.val with
    | bot | a | b => rfl
    | c => exact absurd (hyval ▸ hy) hc
    | top => exact absurd (hyval ▸ hy) htop
  have horth_sub : Quasimodule.orthComp (C : Set N5Single) ⊆ {n5Vec .bot, n5Vec .c} := by
    rw [← orthComp_singleton_n5Vec_a]
    exact Quasimodule.orthComp_anti (Set.singleton_subset_iff.mpr ha)
  have hsub1 : (C : Set N5Single) ⊆ {n5Vec .bot, n5Vec .a, n5Vec .b} := by
    rw [← C.isClosed, ← orthComp_singleton_n5Vec_c]
    exact Quasimodule.orthComp_anti (Set.singleton_subset_iff.mpr hc_orth)
  have hsub2 : {n5Vec .bot, n5Vec .a, n5Vec .b} ⊆ (C : Set N5Single) := by
    have hcc := Quasimodule.orthComp_anti horth_sub
    rw [C.isClosed] at hcc
    refine Set.Subset.trans ?_ hcc
    rintro u (rfl | rfl | rfl) y (rfl | rfl) <;>
      simp [IdealQuasimodule.orth_iff, PentagonN5.inf_eq_infFun, PentagonN5.bot_eq,
        n5Vec_bot_eq_bot]
  exact SetLike.coe_injective (by rw [coe_n5ClosedAB]; exact Set.Subset.antisymm hsub1 hsub2)

/-- `N5Single` has exactly four closed subquasimodules: `⊥`, `n5ClosedC`, `n5ClosedAB`, and `⊤`. -/
theorem eq_of_closedSubquasimodule_n5Single (C : ClosedSubquasimodule PentagonN5 N5Single) :
    C = ⊥ ∨ C = n5ClosedC ∨ C = n5ClosedAB ∨ C = ⊤ := by
  classical
  by_cases hc : n5Vec .c ∈ C <;> by_cases ha : n5Vec .a ∈ C
  · refine Or.inr (Or.inr (Or.inr (eq_top_iff.2 fun u _ ↦ ?_)))
    have htop : n5Vec .top ∈ C := by
      have hs : n5Vec .c + n5Vec .a = n5Vec .top := by
        rw [n5Vec_add, PentagonN5.sup_eq_supFun, PentagonN5.supFun_c_a]
      exact hs ▸ C.toSubquasimodule.add_mem hc ha
    have hsmul : u.val • n5Vec .top = u := by
      rw [n5Vec_smul, ← PentagonN5.top_eq, inf_top_eq, ← eq_n5Vec]
    exact hsmul ▸ C.toSubquasimodule.smul_mem u.val htop
  · refine Or.inr (Or.inl (ClosedSubquasimodule.ext fun u ↦ ?_))
    rw [mem_n5ClosedC_iff]
    refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
    · rw [eq_n5Vec u] at hu ⊢
      cases hval : u.val with
      | bot => exact Or.inl rfl
      | c => exact Or.inr rfl
      | a => exact absurd (hval ▸ hu) ha
      | b => exact absurd (n5Single_a_mem_of_b_or_top (Or.inl rfl) (hval ▸ hu)) ha
      | top => exact absurd (n5Single_a_mem_of_b_or_top (Or.inr rfl) (hval ▸ hu)) ha
    · rcases h with rfl | rfl
      · exact n5Vec_bot ▸ C.toSubquasimodule.zero_mem
      · exact hc
  · exact Or.inr (Or.inr (Or.inl (n5Closed_eq_ab_of_c_notMem_of_a_mem hc ha)))
  · refine Or.inl (eq_bot_iff.2 fun u hu ↦ ?_)
    rw [IdealQuasimodule.mem_bot_closedSubquasimodule, ← n5Vec_bot, eq_n5Vec u]
    rw [eq_n5Vec u] at hu
    cases hval : u.val with
    | bot => rfl
    | c => exact absurd (hval ▸ hu) hc
    | a => exact absurd (hval ▸ hu) ha
    | b => exact absurd (n5Single_a_mem_of_b_or_top (Or.inl rfl) (hval ▸ hu)) ha
    | top => exact absurd (n5Single_a_mem_of_b_or_top (Or.inr rfl) (hval ▸ hu)) ha

private lemma n5Single_closed_left_inv (C : ClosedSubquasimodule PentagonN5 N5Single) :
    let := Classical.propDecidable
    (match (decide (n5Vec .c ∈ C), decide (n5Vec .a ∈ C)) with
      | (false, false) => (⊥ : ClosedSubquasimodule PentagonN5 N5Single)
      | (true, false) => n5ClosedC
      | (false, true) => n5ClosedAB
      | (true, true) => ⊤) = C := by
  let := Classical.propDecidable
  rcases eq_of_closedSubquasimodule_n5Single C with rfl | rfl | rfl | rfl <;>
    simp [IdealQuasimodule.mem_bot_closedSubquasimodule, ← n5Vec_bot_eq_bot]

/-- Order isomorphism between the lattice of closed subquasimodules of `N5Single` ($\mathbf{N}_5$)
and the four-element Boolean algebra `Bool × Bool`. -/
@[expose] noncomputable def n5ClosedOrderIsoBoolProd :
    ClosedSubquasimodule PentagonN5 N5Single ≃o (Bool × Bool) where
  toFun C :=
    let := Classical.propDecidable
    (decide (n5Vec .c ∈ C), decide (n5Vec .a ∈ C))
  invFun
    | (false, false) => ⊥
    | (true, false) => n5ClosedC
    | (false, true) => n5ClosedAB
    | (true, true) => ⊤
  left_inv C := by exact n5Single_closed_left_inv C
  right_inv p := by
    let := Classical.propDecidable
    rcases p with ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;>
      simp [IdealQuasimodule.mem_bot_closedSubquasimodule, ← n5Vec_bot_eq_bot]
  map_rel_iff' {C₁ C₂} := by
    let := Classical.propDecidable
    refine ⟨fun h ↦ ?_, fun h ↦
      ⟨Bool.le_iff_imp.2 fun hc ↦ decide_eq_true (h (of_decide_eq_true hc)),
       Bool.le_iff_imp.2 fun ha ↦ decide_eq_true (h (of_decide_eq_true ha))⟩⟩
    have hc : decide (n5Vec .c ∈ C₁) ≤ decide (n5Vec .c ∈ C₂) := h.1
    have ha : decide (n5Vec .a ∈ C₁) ≤ decide (n5Vec .a ∈ C₂) := h.2
    have hfalse : ∀ {b : Bool}, true ≤ b → b = false → False :=
      fun hle hf ↦ Bool.false_ne_true ((hf ▸ hle) rfl)
    rcases eq_of_closedSubquasimodule_n5Single C₁ with rfl | rfl | rfl | rfl <;>
      rcases eq_of_closedSubquasimodule_n5Single C₂ with rfl | rfl | rfl | rfl
    · exact le_rfl
    · exact bot_le
    · exact bot_le
    · exact bot_le
    · exact (hfalse (by simpa using hc) (by simp [← n5Vec_bot_eq_bot])).elim
    · exact le_rfl
    · exact (hfalse (by simpa using hc) (by simp)).elim
    · exact le_top
    · exact (hfalse (by simpa using ha) (by simp [← n5Vec_bot_eq_bot])).elim
    · exact (hfalse (by simpa using ha) (by simp)).elim
    · exact le_rfl
    · exact le_top
    · exact (hfalse (by simpa using hc) (by simp [← n5Vec_bot_eq_bot])).elim
    · exact (hfalse (by simpa using ha) (by simp)).elim
    · exact (hfalse (by simpa using hc) (by simp)).elim
    · exact le_rfl

theorem n5ClosedOrderIsoBoolProd_def (C : ClosedSubquasimodule PentagonN5 N5Single) :
    n5ClosedOrderIsoBoolProd C =
      let := Classical.propDecidable
      (decide (n5Vec .c ∈ C), decide (n5Vec .a ∈ C)) := rfl

@[simp, grind =] theorem n5ClosedOrderIsoBoolProd_symm_bot :
    n5ClosedOrderIsoBoolProd.symm (false, false) = ⊥ := rfl

@[simp, grind =] theorem n5ClosedOrderIsoBoolProd_symm_c :
    n5ClosedOrderIsoBoolProd.symm (true, false) = n5ClosedC := rfl

@[simp, grind =] theorem n5ClosedOrderIsoBoolProd_symm_ab :
    n5ClosedOrderIsoBoolProd.symm (false, true) = n5ClosedAB := rfl

@[simp, grind =] theorem n5ClosedOrderIsoBoolProd_symm_top :
    n5ClosedOrderIsoBoolProd.symm (true, true) = ⊤ := rfl

/-- Finiteness of `ClosedSubquasimodule PentagonN5 N5Single`. -/
noncomputable instance instFintypeClosedN5Single :
    Fintype (ClosedSubquasimodule PentagonN5 N5Single) :=
  Fintype.ofEquiv (Bool × Bool) n5ClosedOrderIsoBoolProd.symm.toEquiv

/-- The closed subquasimodule lattice of $\mathbf{N}_5$ has cardinality $4$. -/
theorem card_closedSubquasimodule_n5Single :
    Fintype.card (ClosedSubquasimodule PentagonN5 N5Single) = 4 := by
  rw [Fintype.card_congr n5ClosedOrderIsoBoolProd.toEquiv, Fintype.card_prod, Fintype.card_bool]

/-- The $n$-fold canonical product $\mathbf{N}_5^n$ over `PentagonN5`. -/
abbrev N5Pow (n : ℕ) : Type :=
  CanonicalQuasimodule (fun _ : Fin n ↦ (⊤ : Order.Ideal PentagonN5))

/-- Order isomorphism between `ClosedSubquasimodule PentagonN5 (N5Pow n)` and the $2^{2n}$-element
Boolean algebra `Fin n → Bool × Bool`. -/
@[expose] noncomputable def n5PowClosedOrderIso (n : ℕ) :
    ClosedSubquasimodule PentagonN5 (N5Pow n) ≃o (Fin n → Bool × Bool) :=
  (CanonicalQuasimodule.closedSubquasimoduleOrderIsoPi PentagonN5
      (fun _ : Fin n ↦ (⊤ : Order.Ideal PentagonN5))).trans
    { toFun := fun f i ↦ n5ClosedOrderIsoBoolProd (f i)
      invFun := fun g i ↦ n5ClosedOrderIsoBoolProd.symm (g i)
      left_inv := fun f ↦ funext fun i ↦ n5ClosedOrderIsoBoolProd.symm_apply_apply (f i)
      right_inv := fun g ↦ funext fun i ↦ n5ClosedOrderIsoBoolProd.apply_symm_apply (g i)
      map_rel_iff' :=
        ⟨fun h i ↦ n5ClosedOrderIsoBoolProd.map_rel_iff.1 (h i),
         fun h i ↦ n5ClosedOrderIsoBoolProd.map_rel_iff.2 (h i)⟩ }

theorem n5PowClosedOrderIso_def (n : ℕ) (C : ClosedSubquasimodule PentagonN5 (N5Pow n)) :
    n5PowClosedOrderIso n C = fun i ↦
      n5ClosedOrderIsoBoolProd (ClosedSubquasimodule.projClosed i C) := rfl

@[simp, grind =] theorem n5PowClosedOrderIso_apply (n : ℕ)
    (C : ClosedSubquasimodule PentagonN5 (N5Pow n)) (i : Fin n) :
    n5PowClosedOrderIso n C i = n5ClosedOrderIsoBoolProd (ClosedSubquasimodule.projClosed i C) :=
  rfl

@[simp, grind =] theorem n5PowClosedOrderIso_symm_apply (n : ℕ) (g : Fin n → Bool × Bool) :
    (n5PowClosedOrderIso n).symm g =
      ClosedSubquasimodule.pi (fun i ↦ n5ClosedOrderIsoBoolProd.symm (g i)) := rfl

/-- Finiteness of `ClosedSubquasimodule PentagonN5 (N5Pow n)`. -/
noncomputable instance instFintypeClosedN5Pow (n : ℕ) :
    Fintype (ClosedSubquasimodule PentagonN5 (N5Pow n)) :=
  Fintype.ofEquiv (Fin n → Bool × Bool) (n5PowClosedOrderIso n).symm.toEquiv

/-- For every `n : ℕ` (in particular every positive integer `n`), the closed subquasimodule
lattice of $\mathbf{N}_5^n$ has cardinality $2^{2n}$. -/
theorem card_closedSubquasimodule_n5Pow (n : ℕ) :
    Fintype.card (ClosedSubquasimodule PentagonN5 (N5Pow n)) = 2 ^ (2 * n) := by
  rw [Fintype.card_congr (n5PowClosedOrderIso n).toEquiv, Fintype.card_pi]
  simp [Fintype.card_bool, pow_mul]

end ExampleN5SingleAndPow

section ExampleN5Prod

/-- The two-factor ideal family `[⊤, [0, a]]` on `Fin 2` over `PentagonN5`, yielding
$\mathbf{Q} := \mathbf{N}_5 \times [0, a]$. -/
@[expose] def n5ProdFamily : Fin 2 → Order.Ideal PentagonN5 :=
  fun i ↦ if i = 0 then ⊤ else Order.Ideal.principal .a

@[simp, grind =] theorem n5ProdFamily_zero : n5ProdFamily 0 = ⊤ := rfl

@[simp, grind =] theorem n5ProdFamily_one : n5ProdFamily 1 = Order.Ideal.principal .a := by
  simp [n5ProdFamily]

/-- The canonical product quasimodule $\mathbf{Q} := \mathbf{N}_5 \times [0, a]$. -/
abbrev N5Prod : Type := CanonicalQuasimodule n5ProdFamily

/-- Element `(x, 0)` (when `b = false`) or `(x, a)` (when `b = true`) of `N5Prod`. -/
@[expose] def n5ProdVec (x : PentagonN5) (b : Bool) : N5Prod
  | 0 => ⟨x, trivial⟩
  | 1 => ⟨if b then .a else .bot, by
      rw [n5ProdFamily_one, Order.Ideal.mem_principal]
      cases b <;> decide⟩

@[simp, grind =] theorem n5ProdVec_zero_val (x : PentagonN5) (b : Bool) :
    (n5ProdVec x b 0).val = x := rfl

@[simp, grind =] theorem n5ProdVec_one_false_val (x : PentagonN5) :
    (n5ProdVec x false 1).val = .bot := rfl

@[simp, grind =] theorem n5ProdVec_one_true_val (x : PentagonN5) :
    (n5ProdVec x true 1).val = .a := rfl

/-- The map `(x, b) ↦ n5ProdVec x b` into `N5Prod` is injective. -/
theorem n5ProdVec_injective :
    Function.Injective (fun p : PentagonN5 × Bool ↦ n5ProdVec p.1 p.2) := by
  rintro ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ h
  have h0 : x₁ = x₂ := congrArg (fun v : N5Prod ↦ (v 0).val) h
  have h1 : (n5ProdVec x₁ b₁ 1).val = (n5ProdVec x₂ b₂ 1).val :=
    congrArg (fun v : N5Prod ↦ (v 1).val) h
  cases b₁ <;> cases b₂ <;> first | exact Prod.ext h0 rfl | cases h1

@[simp, grind =] theorem n5ProdVec_inj {x₁ x₂ : PentagonN5} {b₁ b₂ : Bool} :
    n5ProdVec x₁ b₁ = n5ProdVec x₂ b₂ ↔ x₁ = x₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ Prod.ext_iff.mp (n5ProdVec_injective (a₁ := (x₁, b₁)) (a₂ := (x₂, b₂)) h),
   fun ⟨hx, hb⟩ ↦ hx ▸ hb ▸ rfl⟩

@[simp, grind =] theorem n5ProdVec_bot_false : n5ProdVec .bot false = 0 := by
  ext i; revert i; rw [Fin.forall_fin_two]; exact ⟨rfl, rfl⟩

private def leA : PentagonN5 → Bool | .a | .b | .top => true | .bot | .c => false

@[simp] private lemma decide_a_le (s : PentagonN5) : decide (PentagonN5.a ≤ s) = leA s := by
  cases s <;> rfl

/-- Addition in `N5Prod` acts componentwise by join on `PentagonN5` and `||` on `Bool`. -/
@[grind =] theorem n5ProdVec_add (x₁ x₂ : PentagonN5) (b₁ b₂ : Bool) :
    n5ProdVec x₁ b₁ + n5ProdVec x₂ b₂ = n5ProdVec (x₁ ⊔ x₂) (b₁ || b₂) := by
  ext i; revert i; rw [Fin.forall_fin_two]
  refine ⟨by simp only [Pi.add_apply, IdealQuasimodule.val_add, n5ProdVec_zero_val,
    PentagonN5.sup_eq_supFun], ?_⟩
  cases b₁ <;> cases b₂ <;> simp [PentagonN5.sup_eq_supFun]

@[simp, grind =] theorem n5ProdVec_smul (s x : PentagonN5) (b : Bool) :
    s • n5ProdVec x b = n5ProdVec (s ⊓ x) (b && decide (PentagonN5.a ≤ s)) := by
  ext i; revert i; rw [Fin.forall_fin_two]
  refine ⟨by simp only [Pi.smul_apply, IdealQuasimodule.val_smul, n5ProdVec_zero_val,
    PentagonN5.inf_eq_infFun], ?_⟩
  cases b <;> cases s <;> simp [PentagonN5.inf_eq_infFun, leA]

private theorem n5Prod_one_eq_bot_or_a (u : IdealQuasimodule (n5ProdFamily 1)) :
    u.val = .bot ∨ u.val = .a := by
  have hm : u.val ∈ Order.Ideal.principal PentagonN5.a := n5ProdFamily_one ▸ u.mem
  rw [Order.Ideal.mem_principal] at hm
  cases h : u.val with
  | bot => exact Or.inl rfl | a => exact Or.inr rfl
  | b | c | top => exfalso; rw [h] at hm; exact absurd hm (by decide)

private def n5ProdBool (v : N5Prod) : Bool := decide ((v 1).val = .a)

@[simp] private lemma n5ProdBool_vec (x : PentagonN5) (b : Bool) :
    n5ProdBool (n5ProdVec x b) = b := by cases b <;> simp [n5ProdBool]

/-- Every element of `N5Prod` has the canonical form
`n5ProdVec (v 0).val (decide ((v 1).val = .a))`. -/
theorem eq_n5ProdVec (v : N5Prod) : v = n5ProdVec (v 0).val (decide ((v 1).val = .a)) := by
  ext i; revert i; rw [Fin.forall_fin_two]; refine ⟨rfl, ?_⟩
  rcases n5Prod_one_eq_bot_or_a (v 1) with hv | hv <;> simp [hv]

private lemma n5ProdBool_add (v w : N5Prod) :
    n5ProdBool (v + w) = (n5ProdBool v || n5ProdBool w) := by
  conv_lhs => rw [eq_n5ProdVec v, eq_n5ProdVec w, n5ProdVec_add]
  exact n5ProdBool_vec _ _

private lemma n5ProdBool_smul (s : PentagonN5) (v : N5Prod) :
    n5ProdBool (s • v) = (n5ProdBool v && decide (PentagonN5.a ≤ s)) := by
  conv_lhs => rw [eq_n5ProdVec v, n5ProdVec_smul]
  exact n5ProdBool_vec _ _

private theorem n5ProdVec_disjoint_iff (x₁ x₂ : PentagonN5) (b₁ b₂ : Bool) :
    Disjoint (n5ProdVec x₁ b₁) (n5ProdVec x₂ b₂) ↔
      PentagonN5.infFun x₁ x₂ = .bot ∧ !(b₁ && b₂) = true := by
  rw [CanonicalQuasimodule.orth_iff_forall, Fin.forall_fin_two]
  simp only [n5ProdVec_zero_val, PentagonN5.inf_eq_infFun, PentagonN5.bot_eq]
  cases b₁ <;> cases b₂ <;> simp

private abbrev N5Code := Bool × Bool × Bool × Bool × Bool × Bool

private def codeTuple : Fin 21 → N5Code :=
  ![(false, false, false, false, false, false), (true,  false, false, false, false, false),
    (false, false, true,  false, false, false), (false, false, false, true,  false, false),
    (false, true,  false, false, false, false), (true,  false, false, true,  false, false),
    (false, false, true,  true,  false, false), (false, false, true,  false, true,  false),
    (false, false, false, true,  false, true),  (true,  false, true,  true,  false, false),
    (true,  false, false, true,  false, true),  (true,  true,  false, false, false, false),
    (true,  false, true,  true,  false, true),  (false, false, true,  true,  true,  true),
    (false, true,  true,  false, true,  false), (false, true,  false, true,  false, true),
    (true,  false, true,  true,  true,  true),  (true,  true,  false, true,  false, true),
    (false, true,  true,  true,  true,  true),  (true,  true,  true,  true,  true,  true),
    (false, false, true,  true,  false, true)]

private def codeMem (d : N5Code) : PentagonN5 → Bool → Bool
  | .bot, false => true | .bot, true => d.1
  | .c, false => d.2.1 | .c, true => d.1 && d.2.1
  | .a, false => d.2.2.1 | .a, true => d.2.2.2.1
  | .b, false => d.2.2.2.2.1 | .b, true => d.2.2.2.2.2
  | .top, false => d.2.2.1 && d.2.1 | .top, true => d.2.2.2.1 && d.2.1

/-- Boolean membership table for the $21$ subquasimodules of `N5Prod` (`0..19` correspond to
$P_1, \dots, P_{20}$, and `20` corresponds to `n5ProdExtraSub`). -/
@[expose] def n5ProdSubMem : Fin 21 → PentagonN5 → Bool → Bool :=
  ![fun x b ↦ match x, b with | .bot, false => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, _ => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, false | .a, false => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, false | .a, true => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, false | .c, false => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, _ | .a, true => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, false | .a, _ => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, false | .a, false | .b, false => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, false | .a, true | .b, true => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, _ | .a, _ => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, _ | .a, true | .b, true => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, _ | .c, _ => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, _ | .a, _ | .b, true => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, false | .a, _ | .b, _ => true | _, _ => false,
    fun x b ↦ match x, b with | _, false => true | _, _ => false,
    fun x b ↦ match x, b with
      | .bot, false | .c, false | .a, true | .b, true | .top, true => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, _ | .a, _ | .b, _ => true | _, _ => false,
    fun x b ↦ match x, b with
      | .bot, _ | .c, _ | .a, true | .b, true | .top, true => true | _, _ => false,
    fun x b ↦ match x, b with | .bot, true | .c, true => false | _, _ => true,
    fun _ _ ↦ true,
    fun x b ↦ match x, b with | .bot, false | .a, _ | .b, true => true | _, _ => false]

private lemma n5ProdSubMem_eq_codeMem : ∀ k : Fin 21, ∀ x b,
    n5ProdSubMem k x b = codeMem (codeTuple k) x b := by intro k; fin_cases k <;> decide

private def validCode (d : N5Code) : Bool :=
  (!d.2.2.2.2.1 || d.2.2.1) && (!d.2.2.2.2.2 || d.2.2.2.1) &&
  (!(d.1 && d.2.2.1) || d.2.2.2.1) && (!(d.1 && d.2.2.2.2.1) || d.2.2.2.2.2) &&
  (!(d.2.2.1 && d.2.1) || d.2.2.2.2.1) && (!(d.2.2.2.1 && d.2.1) || d.2.2.2.2.2) &&
  (!(d.2.2.2.1 && d.2.2.2.2.1) || d.2.2.2.2.2)

private def fin21OfCode (d : N5Code) : Option (Fin 21) :=
  (List.finRange 21).find? fun k ↦ codeTuple k == d

private lemma fin21OfCode_codeTuple : ∀ k : Fin 21, fin21OfCode (codeTuple k) = some k := by decide

private lemma codeTuple_injective : Function.Injective codeTuple := fun _ _ h ↦
  Option.some.inj (by simpa [fin21OfCode_codeTuple] using congrArg fin21OfCode h)

private lemma validCode_codeTuple : ∀ k : Fin 21, validCode (codeTuple k) = true := by decide

private lemma exists_codeTuple_of_validCode (d : N5Code) (hd : validCode d = true) :
    ∃ k : Fin 21, d = codeTuple k := by
  have hdec : ∀ u : N5Code, validCode u = true →
      Option.any (fun k ↦ decide (u = codeTuple k)) (fin21OfCode u) = true := by decide
  have hm := hdec d hd
  cases hf : fin21OfCode d with
  | none => rw [hf] at hm; simp at hm
  | some k => rw [hf] at hm; simp only [Option.any_some, decide_eq_true_eq] at hm; exact ⟨k, hm⟩

private lemma validCode_add (d : N5Code) (hd : validCode d = true) :
    ∀ x₁ : PentagonN5, ∀ b₁ : Bool, ∀ x₂ : PentagonN5, ∀ b₂ : Bool,
      codeMem d x₁ b₁ = true → codeMem d x₂ b₂ = true →
        codeMem d (x₁ ⊔ x₂) (b₁ || b₂) = true := by
  obtain ⟨k, rfl⟩ := exists_codeTuple_of_validCode d hd; fin_cases k <;> decide

private lemma validCode_smul (d : N5Code) (hd : validCode d = true) :
    ∀ s x : PentagonN5, ∀ b : Bool,
      codeMem d x b = true → codeMem d (s ⊓ x) (b && decide (PentagonN5.a ≤ s)) = true := by
  obtain ⟨k, rfl⟩ := exists_codeTuple_of_validCode d hd; fin_cases k <;> decide

private def mkCodeSub (d : N5Code) (hd : validCode d = true) :
    Subquasimodule PentagonN5 N5Prod where
  carrier := {v | codeMem d (v 0).val (n5ProdBool v) = true}
  zero_mem' := by
    change codeMem d ((0 : N5Prod) 0).val (n5ProdBool 0) = true
    rw [← n5ProdVec_bot_false, n5ProdVec_zero_val, n5ProdBool_vec]; rfl
  add_mem' {x y} hx hy := by
    change codeMem d ((x + y) 0).val (n5ProdBool (x + y)) = true
    rw [Pi.add_apply, IdealQuasimodule.val_add, n5ProdBool_add]
    exact validCode_add d hd _ _ _ _ hx hy
  smul_mem' s {x} hx := by
    change codeMem d ((s • x) 0).val (n5ProdBool (s • x)) = true
    rw [Pi.smul_apply, IdealQuasimodule.val_smul, n5ProdBool_smul]
    exact validCode_smul d hd s _ _ hx

/-- The $20$ subquasimodules `P 0, ..., P 19` corresponding in exact order to
$P_1, \dots, P_{20}$ of $\mathbf{Q} = \mathbf{N}_5 \times [0, a]$. -/
def P (k : Fin 20) : Subquasimodule PentagonN5 N5Prod :=
  mkCodeSub (codeTuple k.castSucc) (validCode_codeTuple k.castSucc)

/-- The four-element chain subquasimodule $\{(0, 0), (a, 0), (a, a), (c, a)\}$ of
$\mathbf{Q} = \mathbf{N}_5 \times [0, a]$ (in `PentagonN5`: $\{(\bot, \bot), (a, \bot), (a, a),
(b, a)\}$), equal to `P 6 ⊔ P 8` and `P 12 ⊓ P 13` and distinct from every `P k`. -/
def n5ProdExtraSub : Subquasimodule PentagonN5 N5Prod :=
  mkCodeSub (codeTuple 20) (validCode_codeTuple 20)

private lemma mem_mkCodeSub_n5ProdVec_iff (d : N5Code) (hd : validCode d = true)
    (x : PentagonN5) (b : Bool) :
    n5ProdVec x b ∈ mkCodeSub d hd ↔ codeMem d x b = true := by
  change codeMem d (n5ProdVec x b 0).val (n5ProdBool (n5ProdVec x b)) = true ↔ _
  rw [n5ProdVec_zero_val, n5ProdBool_vec]

@[simp, grind =] theorem mem_P_n5ProdVec_iff (k : Fin 20) (x : PentagonN5) (b : Bool) :
    n5ProdVec x b ∈ P k ↔ n5ProdSubMem k.castSucc x b = true := by
  rw [n5ProdSubMem_eq_codeMem]; exact mem_mkCodeSub_n5ProdVec_iff _ _ x b

@[simp, grind =] theorem mem_n5ProdExtraSub_n5ProdVec_iff (x : PentagonN5) (b : Bool) :
    n5ProdVec x b ∈ n5ProdExtraSub ↔ n5ProdSubMem 20 x b = true := by
  rw [n5ProdSubMem_eq_codeMem]; exact mem_mkCodeSub_n5ProdVec_iff _ _ x b

/-- `P 0` ($P_1$) is the trivial subquasimodule `⊥`. -/
@[simp] theorem P_zero_eq_bot : P 0 = ⊥ := by
  ext v
  rw [eq_n5ProdVec v, mem_P_n5ProdVec_iff, Subquasimodule.mem_bot, ← n5ProdVec_bot_false,
    n5ProdVec_inj, n5ProdSubMem_eq_codeMem]
  have hcast : (0 : Fin 20).castSucc = 0 := rfl; rw [hcast]
  cases (v 0).val <;> cases decide ((v 1).val = .a) <;> simp [codeTuple, codeMem]

/-- `P 19` ($P_{20}$) is the whole quasimodule `⊤`. -/
@[simp] theorem P_nineteen_eq_top : P 19 = ⊤ := by
  rw [eq_top_iff]; intro v _; rw [eq_n5ProdVec v, mem_P_n5ProdVec_iff]; rfl

private lemma codeTuple_eq_of_sub_eq {d₁ d₂ : N5Code} {hd₁ : validCode d₁ = true}
    {hd₂ : validCode d₂ = true} (h : mkCodeSub d₁ hd₁ = mkCodeSub d₂ hd₂) : d₁ = d₂ := by
  have heq : ∀ x b, codeMem d₁ x b = codeMem d₂ x b := fun x b ↦ by
    rw [Bool.eq_iff_iff, ← mem_mkCodeSub_n5ProdVec_iff d₁ hd₁,
      ← mem_mkCodeSub_n5ProdVec_iff d₂ hd₂, h]
  rcases d₁ with ⟨a1, a2, a3, a4, a5, a6⟩; rcases d₂ with ⟨b1, b2, b3, b4, b5, b6⟩
  have h0a : a1 = b1 := heq .bot true; have hb0 : a2 = b2 := heq .c false
  have ha0 : a3 = b3 := heq .a false; have haa : a4 = b4 := heq .a true
  have hc0 : a5 = b5 := heq .b false; have hca : a6 = b6 := heq .b true
  simp [h0a, hb0, ha0, haa, hc0, hca]

/-- All $20$ listed subquasimodules `P 0, ..., P 19` are pairwise distinct. -/
theorem P_injective : Function.Injective P := fun i j hij ↦ by
  have hcast : i.castSucc = j.castSucc := codeTuple_injective (codeTuple_eq_of_sub_eq hij)
  exact Fin.ext (congrArg (fun k : Fin 21 ↦ k.1) hcast)

/-- The $21$st subquasimodule `n5ProdExtraSub` is distinct from all $20$ subquasimodules `P k`. -/
theorem n5ProdExtraSub_ne_P (k : Fin 20) : n5ProdExtraSub ≠ P k := fun h ↦ by
  have h20k : (20 : Fin 21) = k.castSucc := codeTuple_injective (codeTuple_eq_of_sub_eq h)
  have hval := congrArg (fun m : Fin 21 ↦ m.1) h20k
  change 20 = k.1 at hval
  exact absurd hval (Nat.ne_of_gt k.isLt)

/-- Counterexample showing that `P 0, ..., P 19` does not exhaust
`Subquasimodule PentagonN5 N5Prod`: `n5ProdExtraSub` is not in the range of `P`. -/
theorem exists_subquasimodule_ne_P :
    ∃ S : Subquasimodule PentagonN5 N5Prod, ∀ k : Fin 20, S ≠ P k :=
  ⟨n5ProdExtraSub, n5ProdExtraSub_ne_P⟩

private lemma smul_n5Prod_aux {S : Subquasimodule PentagonN5 N5Prod} {s x : PentagonN5} {b : Bool}
    (hx : n5ProdVec x b ∈ S) : n5ProdVec (s ⊓ x) (b && decide (PentagonN5.a ≤ s)) ∈ S := by
  rw [← n5ProdVec_smul]; exact S.smul_mem s hx

private lemma add_n5Prod_aux {S : Subquasimodule PentagonN5 N5Prod} {x₁ x₂ : PentagonN5}
    {b₁ b₂ : Bool} (h1 : n5ProdVec x₁ b₁ ∈ S) (h2 : n5ProdVec x₂ b₂ ∈ S) :
    n5ProdVec (x₁ ⊔ x₂) (b₁ || b₂) ∈ S := by
  rw [← n5ProdVec_add]; exact S.add_mem h1 h2

private lemma vec_join_iff_of_smul {S : Subquasimodule PentagonN5 N5Prod}
    (x y z : PentagonN5) (bx by_ bz : Bool)
    (h1 : (.a : PentagonN5) • n5ProdVec z bz = n5ProdVec x bx)
    (h2 : (.c : PentagonN5) • n5ProdVec z bz = n5ProdVec y by_)
    (h3 : n5ProdVec x bx + n5ProdVec y by_ = n5ProdVec z bz) :
    n5ProdVec z bz ∈ S ↔ n5ProdVec x bx ∈ S ∧ n5ProdVec y by_ ∈ S :=
  ⟨fun h ↦ ⟨h1 ▸ S.smul_mem .a h, h2 ▸ S.smul_mem .c h⟩, fun ⟨hx, hy⟩ ↦ h3 ▸ S.add_mem hx hy⟩

private lemma validCode_of_bool_imps (a1 a2 a3 a4 a5 a6 : Bool)
    (h1 : a5 = true → a3 = true) (h2 : a6 = true → a4 = true)
    (h3 : a1 = true → a3 = true → a4 = true) (h4 : a1 = true → a5 = true → a6 = true)
    (h5 : a3 = true → a2 = true → a5 = true) (h6 : a4 = true → a2 = true → a6 = true)
    (h7 : a4 = true → a5 = true → a6 = true) :
    validCode (a1, a2, a3, a4, a5, a6) = true := by
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> cases a6 <;>
    simp_all [validCode]

private lemma sub_code_mem_iff (S : Subquasimodule PentagonN5 N5Prod) :
    let := Classical.propDecidable
    let d : N5Code :=
      (decide (n5ProdVec .bot true ∈ S), decide (n5ProdVec .c false ∈ S),
       decide (n5ProdVec .a false ∈ S), decide (n5ProdVec .a true ∈ S),
       decide (n5ProdVec .b false ∈ S), decide (n5ProdVec .b true ∈ S))
    validCode d = true ∧ ∀ x b, n5ProdVec x b ∈ S ↔ codeMem d x b = true := by
  let := Classical.propDecidable
  have hba : n5ProdVec .c true ∈ S ↔ n5ProdVec .bot true ∈ S ∧ n5ProdVec .c false ∈ S :=
    vec_join_iff_of_smul .bot .c .c true false true
      (by rw [n5ProdVec_smul, PentagonN5.inf_eq_infFun]; rfl)
      (by rw [n5ProdVec_smul, PentagonN5.inf_eq_infFun, decide_a_le]; rfl)
      (by rw [n5ProdVec_add, ← PentagonN5.bot_eq, bot_sup_eq]; rfl)
  have h10 : n5ProdVec .top false ∈ S ↔ n5ProdVec .a false ∈ S ∧ n5ProdVec .c false ∈ S :=
    vec_join_iff_of_smul .a .c .top false false false
      (by rw [n5ProdVec_smul, ← PentagonN5.top_eq, inf_top_eq]; rfl)
      (by rw [n5ProdVec_smul, ← PentagonN5.top_eq, inf_top_eq]; rfl)
      (by rw [n5ProdVec_add, PentagonN5.sup_eq_supFun]; rfl)
  have h1a : n5ProdVec .top true ∈ S ↔ n5ProdVec .a true ∈ S ∧ n5ProdVec .c false ∈ S :=
    vec_join_iff_of_smul .a .c .top true false true
      (by rw [n5ProdVec_smul, ← PentagonN5.top_eq, inf_top_eq, decide_a_le]; rfl)
      (by rw [n5ProdVec_smul, ← PentagonN5.top_eq, inf_top_eq, decide_a_le]; rfl)
      (by rw [n5ProdVec_add, PentagonN5.sup_eq_supFun]; rfl)
  refine ⟨validCode_of_bool_imps _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun x b ↦ ?_⟩
  · intro h; simp only [decide_eq_true_eq] at h ⊢
    simpa [PentagonN5.inf_eq_infFun] using smul_n5Prod_aux (s := .a) h
  · intro h; simp only [decide_eq_true_eq] at h ⊢
    simpa [PentagonN5.inf_eq_infFun] using smul_n5Prod_aux (s := .a) h
  · intro h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢
    simpa [← PentagonN5.bot_eq] using add_n5Prod_aux h1 h2
  · intro h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢
    simpa [← PentagonN5.bot_eq] using add_n5Prod_aux h1 h2
  · intro h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢
    simpa [PentagonN5.inf_eq_infFun] using smul_n5Prod_aux (s := .b) (h10.mpr ⟨h1, h2⟩)
  · intro h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢
    simpa [PentagonN5.inf_eq_infFun, leA] using smul_n5Prod_aux (s := .b) (h1a.mpr ⟨h1, h2⟩)
  · intro h1 h2; simp only [decide_eq_true_eq] at h1 h2 ⊢
    simpa [PentagonN5.sup_eq_supFun] using add_n5Prod_aux h1 h2
  · cases x <;> cases b
    · rw [n5ProdVec_bot_false]; exact iff_of_true S.zero_mem rfl
    all_goals simp [codeMem, hba, h10, h1a]

/-- Repaired exhaustive classification of `Subquasimodule PentagonN5 N5Prod`: every subquasimodule
is either one of `P 0, ..., P 19` or `n5ProdExtraSub`. -/
theorem eq_P_or_extra_of_subquasimodule (S : Subquasimodule PentagonN5 N5Prod) :
    (∃ k : Fin 20, S = P k) ∨ S = n5ProdExtraSub := by
  let := Classical.propDecidable
  obtain ⟨hvalid, hmem⟩ := sub_code_mem_iff S
  obtain ⟨k, hk⟩ := exists_codeTuple_of_validCode _ hvalid
  have hS : S = mkCodeSub (codeTuple k) (validCode_codeTuple k) := by
    ext v; rw [eq_n5ProdVec v, hmem]; simp only [hk, mem_mkCodeSub_n5ProdVec_iff]
  by_cases h20 : (k : ℕ) < 20
  · refine Or.inl ⟨⟨k.1, h20⟩, hS.trans ?_⟩
    have hcast : (⟨k.1, h20⟩ : Fin 20).castSucc = k := Fin.ext rfl
    exact SetLike.coe_injective (by
      ext v; rw [eq_n5ProdVec v, SetLike.mem_coe, SetLike.mem_coe, mem_mkCodeSub_n5ProdVec_iff,
        mem_P_n5ProdVec_iff, n5ProdSubMem_eq_codeMem, hcast])
  · have hk20 : k = 20 := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp h20) k.isLt)
    exact Or.inr (hS.trans (hk20 ▸ rfl))

private lemma decide_eq_true_eq_self (b : Bool) [d : Decidable (b = true)] :
    @decide (b = true) d = b := by
  cases b
  · exact decide_eq_false Bool.false_ne_true
  · exact decide_eq_true rfl

private lemma sub_codeTuple_mkCodeSub (k : Fin 21) :
    let := Classical.propDecidable
    (decide (n5ProdVec .bot true ∈ mkCodeSub (codeTuple k) (validCode_codeTuple k)),
     decide (n5ProdVec .c false ∈ mkCodeSub (codeTuple k) (validCode_codeTuple k)),
     decide (n5ProdVec .a false ∈ mkCodeSub (codeTuple k) (validCode_codeTuple k)),
     decide (n5ProdVec .a true ∈ mkCodeSub (codeTuple k) (validCode_codeTuple k)),
     decide (n5ProdVec .b false ∈ mkCodeSub (codeTuple k) (validCode_codeTuple k)),
     decide (n5ProdVec .b true ∈ mkCodeSub (codeTuple k) (validCode_codeTuple k))) =
      codeTuple k := by
  let := Classical.propDecidable
  dsimp only
  have hm : ∀ x b, decide (n5ProdVec x b ∈ mkCodeSub (codeTuple k) (validCode_codeTuple k)) =
      codeMem (codeTuple k) x b := fun x b ↦ by
    rw [← decide_eq_true_eq_self (codeMem (codeTuple k) x b)]
    exact decide_eq_decide.2 (mem_mkCodeSub_n5ProdVec_iff _ _ x b)
  rw [hm .bot true, hm .c false, hm .a false, hm .a true, hm .b false, hm .b true]
  rcases codeTuple k with ⟨a1, a2, a3, a4, a5, a6⟩
  rfl

/-- Explicit bijection between `Subquasimodule PentagonN5 N5Prod` and `Fin 21`. -/
noncomputable def n5ProdSubEquivFin21 : Subquasimodule PentagonN5 N5Prod ≃ Fin 21 where
  toFun S :=
    let := Classical.propDecidable
    match fin21OfCode
      (decide (n5ProdVec .bot true ∈ S), decide (n5ProdVec .c false ∈ S),
       decide (n5ProdVec .a false ∈ S), decide (n5ProdVec .a true ∈ S),
       decide (n5ProdVec .b false ∈ S), decide (n5ProdVec .b true ∈ S)) with
    | some k => k | none => 0
  invFun k := if h : k.1 < 20 then P ⟨k.1, h⟩ else n5ProdExtraSub
  left_inv S := by
    let := Classical.propDecidable
    rcases eq_P_or_extra_of_subquasimodule S with ⟨k, rfl⟩ | rfl
    · have hc : _ = codeTuple k.castSucc := sub_codeTuple_mkCodeSub k.castSucc
      dsimp only; rw [show P k = mkCodeSub (codeTuple k.castSucc) (validCode_codeTuple k.castSucc)
        from rfl, hc, fin21OfCode_codeTuple]
      dsimp only; split_ifs with hlt
      · rfl
      · exact absurd k.isLt hlt
    · have hc : _ = codeTuple 20 := sub_codeTuple_mkCodeSub 20
      dsimp only; rw [show n5ProdExtraSub = mkCodeSub (codeTuple 20) (validCode_codeTuple 20)
        from rfl, hc, fin21OfCode_codeTuple]
      dsimp only; split_ifs with hlt
      · exact absurd hlt (Nat.lt_irrefl 20)
      · rfl
  right_inv k := by
    let := Classical.propDecidable
    dsimp only; split_ifs with hk
    · have hcast : (⟨k.1, hk⟩ : Fin 20).castSucc = k := Fin.ext rfl
      have hc : _ = codeTuple (⟨k.1, hk⟩ : Fin 20).castSucc :=
        sub_codeTuple_mkCodeSub (⟨k.1, hk⟩ : Fin 20).castSucc
      rw [show P ⟨k.1, hk⟩ = mkCodeSub (codeTuple (⟨k.1, hk⟩ : Fin 20).castSucc)
        (validCode_codeTuple _) from rfl, hc, hcast, fin21OfCode_codeTuple]
    · have hk20 : k = 20 := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hk) k.isLt)
      subst hk20
      have hc : _ = codeTuple 20 := sub_codeTuple_mkCodeSub 20
      rw [show n5ProdExtraSub = mkCodeSub (codeTuple 20) (validCode_codeTuple 20) from rfl,
        hc, fin21OfCode_codeTuple]

/-- Finiteness of `Subquasimodule PentagonN5 N5Prod`. -/
noncomputable instance instFintypeSubquasimoduleN5Prod :
    Fintype (Subquasimodule PentagonN5 N5Prod) :=
  Fintype.ofEquiv (Fin 21) n5ProdSubEquivFin21.symm

/-- Repaired cardinality of `Subquasimodule PentagonN5 N5Prod`: there are $21$ subquasimodules
($P_1, \dots, P_{20}$ together with `n5ProdExtraSub`). -/
theorem card_subquasimodule_n5Prod :
    Fintype.card (Subquasimodule PentagonN5 N5Prod) = 21 := by
  rw [Fintype.card_congr n5ProdSubEquivFin21, Fintype.card_fin]

/-- Consequently, `Subquasimodule PentagonN5 N5Prod` does not have cardinality $20$. -/
theorem card_subquasimodule_n5Prod_ne_20 :
    Fintype.card (Subquasimodule PentagonN5 N5Prod) ≠ 20 := by
  rw [card_subquasimodule_n5Prod]; decide

end ExampleN5Prod

section ExampleN5ProdBases

/-- The two-element orthogonal basis `{(0, a), (1, 0)}` of `N5Prod`. -/
@[expose] def n5ProdBasis1 : Set N5Prod := {n5ProdVec .bot true, n5ProdVec .top false}

/-- The three-element orthogonal basis `{(0, a), (b, 0), (c, 0)}` of `N5Prod`
(in `PentagonN5`: `{(0, a), (.c, 0), (.b, 0)}`). -/
@[expose] def n5ProdBasis2 : Set N5Prod :=
  {n5ProdVec .bot true, n5ProdVec .c false, n5ProdVec .b false}

private lemma span_n5Prod_10_mem {A : Set N5Prod}
    (h10 : n5ProdVec .top false ∈ Subquasimodule.span PentagonN5 A)
    (x : PentagonN5) : n5ProdVec x false ∈ Subquasimodule.span PentagonN5 A := by
  have hsmul : x • n5ProdVec .top false = n5ProdVec x false := by
    rw [n5ProdVec_smul, ← PentagonN5.top_eq, inf_top_eq]; rfl
  exact hsmul ▸ Subquasimodule.smul_mem _ x h10

private lemma span_n5Prod_top_of_0a_10 {A : Set N5Prod}
    (h0a : n5ProdVec .bot true ∈ Subquasimodule.span PentagonN5 A)
    (h10 : n5ProdVec .top false ∈ Subquasimodule.span PentagonN5 A) :
    Subquasimodule.span PentagonN5 A = P 19 := by
  rw [P_nineteen_eq_top, eq_top_iff]; intro v _; rw [eq_n5ProdVec v]
  cases decide ((v 1).val = .a)
  · exact span_n5Prod_10_mem h10 (v 0).val
  · have hsum : n5ProdVec (v 0).val false + n5ProdVec .bot true = n5ProdVec (v 0).val true := by
      rw [n5ProdVec_add, ← PentagonN5.bot_eq, sup_bot_eq]; rfl
    exact hsum ▸ Subquasimodule.add_mem _ (span_n5Prod_10_mem h10 (v 0).val) h0a

private lemma span_n5Prod_bot_layer_eq_P14 {A : Set N5Prod}
    (hA : A ⊆ (P 14 : Set N5Prod))
    (h10 : n5ProdVec .top false ∈ Subquasimodule.span PentagonN5 A) :
    Subquasimodule.span PentagonN5 A = P 14 := by
  refine le_antisymm (Subquasimodule.span_le.2 hA) fun v hv ↦ ?_
  rw [eq_n5ProdVec v, mem_P_n5ProdVec_iff, n5ProdSubMem_eq_codeMem] at hv
  have hb : decide ((v 1).val = .a) = false := by
    have hcast : (14 : Fin 20).castSucc = 14 := rfl; rw [hcast] at hv
    cases hx : (v 0).val <;> cases hbd : decide ((v 1).val = .a) <;>
      first | rfl | (rw [hx, hbd] at hv; cases hv)
  rw [eq_n5ProdVec v, hb]
  exact span_n5Prod_10_mem h10 (v 0).val

private lemma span_mem_true_of_false {A : Set N5Prod} {x : PentagonN5}
    (h0a : n5ProdVec .bot true ∈ Subquasimodule.span PentagonN5 A)
    (hx0 : n5ProdVec x false ∈ Subquasimodule.span PentagonN5 A) :
    n5ProdVec x true ∈ Subquasimodule.span PentagonN5 A := by
  have hsum : n5ProdVec .bot true + n5ProdVec x false = n5ProdVec x true := by
    rw [n5ProdVec_add, ← PentagonN5.bot_eq, bot_sup_eq]; rfl
  exact hsum ▸ Subquasimodule.add_mem _ h0a hx0

/-- `⟨{(0, a)}⟩ = P₂` (`P 1`). -/
theorem span_n5Prod_0a :
    Subquasimodule.span PentagonN5 ({n5ProdVec .bot true} : Set N5Prod) = P 1 := by
  refine le_antisymm (Subquasimodule.span_le.2 ?_) fun v hv ↦ ?_
  · rintro _ rfl; rw [SetLike.mem_coe, mem_P_n5ProdVec_iff]; rfl
  · rw [eq_n5ProdVec v, mem_P_n5ProdVec_iff, n5ProdSubMem_eq_codeMem] at hv
    have hcast : (1 : Fin 20).castSucc = 1 := rfl; rw [hcast] at hv
    rw [eq_n5ProdVec v]
    cases hx : (v 0).val <;> cases hb : decide ((v 1).val = .a) <;>
      rw [hx, hb] at hv
    · rw [n5ProdVec_bot_false]; exact zero_mem _
    · exact Subquasimodule.subset_span rfl
    all_goals cases hv

/-- `⟨{(1, 0)}⟩ = P₁₅` (`P 14`). -/
theorem span_n5Prod_10 :
    Subquasimodule.span PentagonN5 ({n5ProdVec .top false} : Set N5Prod) = P 14 :=
  span_n5Prod_bot_layer_eq_P14
    (by rintro _ rfl; rw [SetLike.mem_coe, mem_P_n5ProdVec_iff]; rfl)
    (Subquasimodule.subset_span rfl)

/-- `⟨{(0, a), (1, 0)}⟩ = P₂₀` (`P 19`). -/
theorem span_n5ProdBasis1 : Subquasimodule.span PentagonN5 n5ProdBasis1 = P 19 :=
  span_n5Prod_top_of_0a_10
    (Subquasimodule.subset_span (Or.inl rfl)) (Subquasimodule.subset_span (Or.inr rfl))

/-- `⟨{(b, 0), (c, 0)}⟩ = P₁₅` (`P 14`). -/
theorem span_n5Prod_b0_c0 :
    Subquasimodule.span PentagonN5 {n5ProdVec .c false, n5ProdVec .b false} = P 14 := by
  refine span_n5Prod_bot_layer_eq_P14
    (by rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, mem_P_n5ProdVec_iff] <;> rfl) ?_
  have hsum : n5ProdVec .c false + n5ProdVec .b false = n5ProdVec .top false := by
    rw [n5ProdVec_add, PentagonN5.sup_eq_supFun, PentagonN5.supFun_c_b]; rfl
  exact hsum ▸ Subquasimodule.add_mem _
    (Subquasimodule.subset_span (Or.inl rfl)) (Subquasimodule.subset_span (Or.inr rfl))

/-- `⟨{(0, a), (b, 0)}⟩ = P₁₂` (`P 11`). -/
theorem span_n5Prod_0a_b0 :
    Subquasimodule.span PentagonN5 {n5ProdVec .bot true, n5ProdVec .c false} = P 11 := by
  refine le_antisymm (Subquasimodule.span_le.2 ?_) fun v hv ↦ ?_
  · rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, mem_P_n5ProdVec_iff] <;> rfl
  · have h0a : n5ProdVec .bot true ∈
        Subquasimodule.span PentagonN5 {n5ProdVec .bot true, n5ProdVec .c false} :=
      Subquasimodule.subset_span (Or.inl rfl)
    have hb0 : n5ProdVec .c false ∈
        Subquasimodule.span PentagonN5 {n5ProdVec .bot true, n5ProdVec .c false} :=
      Subquasimodule.subset_span (Or.inr rfl)
    have hba := span_mem_true_of_false h0a hb0
    rw [eq_n5ProdVec v, mem_P_n5ProdVec_iff, n5ProdSubMem_eq_codeMem] at hv
    have hcast : (11 : Fin 20).castSucc = 11 := rfl; rw [hcast] at hv
    rw [eq_n5ProdVec v]
    cases hx : (v 0).val <;> cases hb : decide ((v 1).val = .a) <;> rw [hx, hb] at hv
    · rw [n5ProdVec_bot_false]; exact zero_mem _
    · exact h0a
    · cases hv
    · cases hv
    · cases hv
    · cases hv
    · exact hb0
    · exact hba
    all_goals cases hv

/-- In `N5Prod`, the subquasimodule generated by `{(0, a), (c, 0)}` equals `P₁₇` (`P 16`). -/
theorem span_n5Prod_0a_c0 :
    Subquasimodule.span PentagonN5 {n5ProdVec .bot true, n5ProdVec .b false} = P 16 := by
  refine le_antisymm (Subquasimodule.span_le.2 ?_) fun v hv ↦ ?_
  · rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, mem_P_n5ProdVec_iff] <;> rfl
  · have h0a : n5ProdVec .bot true ∈
        Subquasimodule.span PentagonN5 {n5ProdVec .bot true, n5ProdVec .b false} :=
      Subquasimodule.subset_span (Or.inl rfl)
    have hc0 : n5ProdVec .b false ∈
        Subquasimodule.span PentagonN5 {n5ProdVec .bot true, n5ProdVec .b false} :=
      Subquasimodule.subset_span (Or.inr rfl)
    have ha0 : n5ProdVec .a false ∈
        Subquasimodule.span PentagonN5 {n5ProdVec .bot true, n5ProdVec .b false} := by
      have hsmul : (.a : PentagonN5) • n5ProdVec .b false = n5ProdVec .a false := by
        rw [n5ProdVec_smul, PentagonN5.inf_eq_infFun, PentagonN5.infFun_a_b]; rfl
      exact hsmul ▸ Subquasimodule.smul_mem _ .a hc0
    have haa := span_mem_true_of_false h0a ha0
    have hca := span_mem_true_of_false h0a hc0
    rw [eq_n5ProdVec v, mem_P_n5ProdVec_iff, n5ProdSubMem_eq_codeMem] at hv
    have hcast : (16 : Fin 20).castSucc = 16 := rfl; rw [hcast] at hv
    rw [eq_n5ProdVec v]
    cases hx : (v 0).val <;> cases hb : decide ((v 1).val = .a) <;>
      rw [hx, hb] at hv
    · rw [n5ProdVec_bot_false]; exact zero_mem _
    · exact h0a
    · exact ha0
    · exact haa
    · exact hc0
    · exact hca
    all_goals cases hv

/-- In `N5Prod`, the subquasimodule generated by `{(0, a), (c, 0)}` is distinct from `P₈`
(`P 7`), witnessed by `(0, a) ∈ ⟨{(0, a), (c, 0)}⟩` whereas `(0, a) ∉ P₈`. -/
theorem span_n5Prod_0a_c0_ne_P7 :
    Subquasimodule.span PentagonN5 {n5ProdVec .bot true, n5ProdVec .b false} ≠ P 7 := by
  intro heq
  have hmem : n5ProdVec .bot true ∈ P 7 := by
    rw [← heq]; exact Subquasimodule.subset_span (Or.inl rfl)
  rw [mem_P_n5ProdVec_iff] at hmem
  cases hmem

/-- `⟨{(0, a), (b, 0), (c, 0)}⟩ = P₂₀` (`P 19`). -/
theorem span_n5ProdBasis2 : Subquasimodule.span PentagonN5 n5ProdBasis2 = P 19 := by
  have h0a : n5ProdVec .bot true ∈ Subquasimodule.span PentagonN5 n5ProdBasis2 :=
    Subquasimodule.subset_span (Or.inl rfl)
  have hb0 : n5ProdVec .c false ∈ Subquasimodule.span PentagonN5 n5ProdBasis2 :=
    Subquasimodule.subset_span (Or.inr (Or.inl rfl))
  have hc0 : n5ProdVec .b false ∈ Subquasimodule.span PentagonN5 n5ProdBasis2 :=
    Subquasimodule.subset_span (Or.inr (Or.inr rfl))
  have h10 : n5ProdVec .top false ∈ Subquasimodule.span PentagonN5 n5ProdBasis2 := by
    have hsum : n5ProdVec .c false + n5ProdVec .b false = n5ProdVec .top false := by
      rw [n5ProdVec_add, PentagonN5.sup_eq_supFun, PentagonN5.supFun_c_b]; rfl
    exact hsum ▸ Subquasimodule.add_mem _ hb0 hc0
  exact span_n5Prod_top_of_0a_10 h0a h10

private lemma ne_of_span_eq_P {A : Set N5Prod} {k : Fin 20} (hk : k ≠ 19)
    (hA : Subquasimodule.span PentagonN5 A = P k) : Subquasimodule.span PentagonN5 A ≠ ⊤ := by
  rw [hA, ← P_nineteen_eq_top]; exact fun heq ↦ hk (P_injective heq)

/-- `n5ProdBasis1 = {(0, a), (1, 0)}` is an orthogonal basis of `N5Prod`. -/
theorem n5ProdBasis1_isOrthogonalBasis :
    Subquasimodule.IsOrthogonalBasis PentagonN5 n5ProdBasis1 := by
  rw [Subquasimodule.isOrthogonalBasis_iff, Quasimodule.isOrthogonalSet_iff,
    Subquasimodule.isBasis_iff_erase]
  refine ⟨?_, by rw [span_n5ProdBasis1, P_nineteen_eq_top], ?_⟩
  · rintro x (rfl | rfl) y (rfl | rfl) hxy <;>
      first | exact (hxy rfl).elim | (rw [n5ProdVec_disjoint_iff]; simp)
  · rintro v (rfl | rfl)
    · rw [show n5ProdBasis1 \ {n5ProdVec .bot true} = {n5ProdVec .top false} by
        ext w; simp [n5ProdBasis1]]
      exact ne_of_span_eq_P (by decide) span_n5Prod_10
    · rw [show n5ProdBasis1 \ {n5ProdVec .top false} = {n5ProdVec .bot true} by
        ext w; simp [n5ProdBasis1]]
      exact ne_of_span_eq_P (by decide) span_n5Prod_0a

/-- `n5ProdBasis2 = {(0, a), (b, 0), (c, 0)}` is an orthogonal basis of `N5Prod`. -/
theorem n5ProdBasis2_isOrthogonalBasis :
    Subquasimodule.IsOrthogonalBasis PentagonN5 n5ProdBasis2 := by
  rw [Subquasimodule.isOrthogonalBasis_iff, Quasimodule.isOrthogonalSet_iff,
    Subquasimodule.isBasis_iff_erase]
  refine ⟨?_, by rw [span_n5ProdBasis2, P_nineteen_eq_top], ?_⟩
  · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy <;>
      first | exact (hxy rfl).elim | (rw [n5ProdVec_disjoint_iff]; simp)
  · rintro v (rfl | rfl | rfl)
    · rw [show n5ProdBasis2 \ {n5ProdVec .bot true} =
          {n5ProdVec .c false, n5ProdVec .b false} by ext w; simp [n5ProdBasis2]]
      exact ne_of_span_eq_P (by decide) span_n5Prod_b0_c0
    · rw [show n5ProdBasis2 \ {n5ProdVec .c false} =
          {n5ProdVec .bot true, n5ProdVec .b false} by
        ext w; simp only [n5ProdBasis2, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hw, hne⟩ ↦ ?_, fun hw ↦ ?_⟩
        · rcases hw with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hne rfl).elim
          · exact Or.inr rfl
        · rcases hw with rfl | rfl
          · exact ⟨Or.inl rfl, by simp⟩
          · exact ⟨Or.inr (Or.inr rfl), by simp⟩]
      exact ne_of_span_eq_P (by decide) span_n5Prod_0a_c0
    · rw [show n5ProdBasis2 \ {n5ProdVec .b false} =
          {n5ProdVec .bot true, n5ProdVec .c false} by
        ext w; simp only [n5ProdBasis2, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hw, hne⟩ ↦ ?_, fun hw ↦ ?_⟩
        · rcases hw with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hne rfl).elim
        · rcases hw with rfl | rfl
          · exact ⟨Or.inl rfl, by simp⟩
          · exact ⟨Or.inr (Or.inl rfl), by simp⟩]
      exact ne_of_span_eq_P (by decide) span_n5Prod_0a_b0

/-- The orthogonal basis `n5ProdBasis1` has cardinality $2$. -/
theorem n5ProdBasis1_ncard : n5ProdBasis1.ncard = 2 := by
  have hne : n5ProdVec .bot true ≠ n5ProdVec .top false := by simp
  rw [n5ProdBasis1, Set.ncard_pair hne]

/-- The orthogonal basis `n5ProdBasis2` has cardinality $3$. -/
theorem n5ProdBasis2_ncard : n5ProdBasis2.ncard = 3 := by
  have h12 : n5ProdVec .bot true ≠ n5ProdVec .c false := by simp
  have h13 : n5ProdVec .bot true ≠ n5ProdVec .b false := by simp
  have h23 : n5ProdVec .c false ≠ n5ProdVec .b false := by simp
  rw [n5ProdBasis2, Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]

end ExampleN5ProdBases

section ExampleN5ProdOrthTable

/-- Index map $k \mapsto k^\perp$ for the $20$ subquasimodules $P_1, \dots, P_{20}$. -/
@[expose] def orthIndex : Fin 20 → Fin 20 :=
  ![19, 14, 11, 4, 16, 4, 4, 11, 4, 4, 4, 7, 4, 4, 1, 0, 4, 0, 0, 0]

/-- Index map $k \mapsto k^{\perp\perp}$ for the $20$ subquasimodules $P_1, \dots, P_{20}$. -/
@[expose] def closureIndex : Fin 20 → Fin 20 :=
  ![0, 1, 7, 16, 4, 16, 16, 7, 16, 16, 16, 11, 16, 16, 14, 19, 16, 19, 19, 19]

private lemma orthIndex_orthIndex : ∀ k : Fin 20, orthIndex (orthIndex k) = closureIndex k := by
  decide

private noncomputable def threeBits (S : Subquasimodule PentagonN5 N5Prod) : Fin 3 → Bool :=
  let := Classical.propDecidable
  ![decide (n5ProdVec .c false ∈ S),
    decide (n5ProdVec .a false ∈ S ∨ n5ProdVec .a true ∈ S),
    decide (n5ProdVec .bot true ∈ S ∨ n5ProdVec .a true ∈ S)]

private def codeOfThreeBits (f : Fin 3 → Bool) : N5Code :=
  (f 2, f 0, f 1, f 1 && f 2, f 1, f 1 && f 2)

private lemma codeMem_codeOfThreeBits_iff (f : Fin 3 → Bool) (x : PentagonN5) (b : Bool) :
    codeMem (codeOfThreeBits f) x b = true ↔
      (f 0 = false → x = .bot ∨ x = .a ∨ x = .b) ∧
      (f 1 = false → x = .bot ∨ x = .c) ∧ (f 2 = false → b = false) := by
  cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;>
    cases x <;> cases b <;> simp [codeOfThreeBits, codeMem, hf0, hf1, hf2]

private lemma threeBits_mem_a_of_abtop {S : Subquasimodule PentagonN5 N5Prod} {y : N5Prod}
    (hy : y ∈ S) (hx : (y 0).val = .a ∨ (y 0).val = .b ∨ (y 0).val = .top) :
    n5ProdVec .a false ∈ S ∨ n5ProdVec .a true ∈ S := by
  rw [eq_n5ProdVec y] at hy
  have hs := smul_n5Prod_aux (s := .a) hy
  rcases hx with hx | hx | hx <;> cases hb : decide ((y 1).val = .a) <;>
    simp_all [PentagonN5.inf_eq_infFun]

private lemma mem_orthComp_threeBits_iff (S : Subquasimodule PentagonN5 N5Prod)
    (x : PentagonN5) (b : Bool) :
    n5ProdVec x b ∈ Quasimodule.orthComp (S : Set N5Prod) ↔
      codeMem (codeOfThreeBits (fun i ↦ !(threeBits S i))) x b = true := by
  rw [codeMem_codeOfThreeBits_iff]
  simp only [Bool.not_eq_false', Quasimodule.mem_orthComp_iff]
  let := Classical.propDecidable
  constructor
  · intro horth
    refine ⟨fun hB ↦ ?_, fun hA ↦ ?_, fun hSnd ↦ ?_⟩
    · have hb0 : n5ProdVec .c false ∈ S := by simpa [threeBits] using hB
      have hd := (n5ProdVec_disjoint_iff x .c b false).1 (horth _ hb0)
      cases x <;> simp_all
    · have ha : n5ProdVec .a false ∈ S ∨ n5ProdVec .a true ∈ S := by simpa [threeBits] using hA
      rcases ha with ha0 | haa
      · have hd := (n5ProdVec_disjoint_iff x .a b false).1 (horth _ ha0)
        cases x <;> simp_all
      · have hd := (n5ProdVec_disjoint_iff x .a b true).1 (horth _ haa)
        cases x <;> simp_all
    · have hsnd : n5ProdVec .bot true ∈ S ∨ n5ProdVec .a true ∈ S := by
        simpa [threeBits] using hSnd
      rcases hsnd with h0a | haa
      · have hd := (n5ProdVec_disjoint_iff x .bot b true).1 (horth _ h0a)
        cases b <;> simp_all
      · have hd := (n5ProdVec_disjoint_iff x .a b true).1 (horth _ haa)
        cases b <;> simp_all
  · rintro ⟨hB, hA, hSnd⟩ y hy
    rw [eq_n5ProdVec y] at hy ⊢; rw [n5ProdVec_disjoint_iff]
    refine ⟨?_, ?_⟩
    · cases hy0 : (y 0).val with
      | bot => simp
      | c =>
        have hc0 : n5ProdVec .c false ∈ S := by
          simpa [hy0, PentagonN5.inf_eq_infFun, leA] using smul_n5Prod_aux (s := .c) hy
        have hB' : threeBits S 0 = true := by simp [threeBits, hc0]
        rcases hB hB' with rfl | rfl | rfl <;> rfl
      | a =>
        have ha := threeBits_mem_a_of_abtop hy (Or.inl hy0)
        have hA' : threeBits S 1 = true := by simp [threeBits, ha]
        rcases hA hA' with rfl | rfl <;> rfl
      | b =>
        have ha := threeBits_mem_a_of_abtop hy (Or.inr (Or.inl hy0))
        have hA' : threeBits S 1 = true := by simp [threeBits, ha]
        rcases hA hA' with rfl | rfl <;> rfl
      | top =>
        have hc0 : n5ProdVec .c false ∈ S := by
          simpa [hy0, PentagonN5.inf_eq_infFun, leA] using smul_n5Prod_aux (s := .c) hy
        have ha := threeBits_mem_a_of_abtop hy (Or.inr (Or.inr hy0))
        have hB' : threeBits S 0 = true := by simp [threeBits, hc0]
        have hA' : threeBits S 1 = true := by simp [threeBits, ha]
        rcases hB hB' with hxb | hxa | hxbb <;> rcases hA hA' with hbot | hxc
        · rw [hbot]; rfl
        · rw [hxb] at hxc; cases hxc
        · rw [hxa] at hbot; cases hbot
        · rw [hxa] at hxc; cases hxc
        · rw [hxbb] at hbot; cases hbot
        · rw [hxbb] at hxc; cases hxc
    · cases hb : decide ((y 1).val = .a)
      · have hbn : decide ((y 1).val = .a) = false := hb; simp [hbn]
      · have hsnd : n5ProdVec .bot true ∈ S ∨ n5ProdVec .a true ∈ S := by
          have hs := smul_n5Prod_aux (s := .a) hy
          cases hy0 : (y 0).val <;> simp_all [PentagonN5.inf_eq_infFun]
        have hSnd' : threeBits S 2 = true := by simp [threeBits, hsnd]
        rw [hSnd hSnd']; simp

private def threeBitsToClosedIndex (f : Fin 3 → Bool) : Fin 20 :=
  match f 0, f 1, f 2 with
  | false, false, false => 0 | false, false, true => 1 | true, false, false => 4
  | false, true, false => 7 | true, false, true => 11 | true, true, false => 14
  | false, true, true => 16 | true, true, true => 19

private lemma codeOfThreeBits_eq_codeTuple (f : Fin 3 → Bool) :
    codeOfThreeBits f = codeTuple (threeBitsToClosedIndex f).castSucc := by
  cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;>
    simp [codeOfThreeBits, threeBitsToClosedIndex, hf0, hf1, hf2, codeTuple]

private lemma orthCompSub_eq_P_threeBits (S : Subquasimodule PentagonN5 N5Prod) :
    CanonicalQuasimodule.orthCompSub (S : Set N5Prod) =
      P (threeBitsToClosedIndex (fun i ↦ !(threeBits S i))) := by
  ext v
  rw [eq_n5ProdVec v, CanonicalQuasimodule.mem_orthCompSub_iff, ← Quasimodule.mem_orthComp_iff,
    mem_orthComp_threeBits_iff, mem_P_n5ProdVec_iff, n5ProdSubMem_eq_codeMem,
    codeOfThreeBits_eq_codeTuple]

private def codeThreeBits (d : N5Code) : Fin 3 → Bool :=
  ![d.2.1, d.2.2.1 || d.2.2.2.1, d.1 || d.2.2.2.1]

private lemma threeBits_mkCodeSub (d : N5Code) (hd : validCode d = true) :
    threeBits (mkCodeSub d hd) = codeThreeBits d := by
  let := Classical.propDecidable
  ext i
  fin_cases i <;> simp [threeBits, codeThreeBits, mem_mkCodeSub_n5ProdVec_iff, codeMem]

private lemma threeBitsToClosedIndex_codeThreeBits :
    ∀ k : Fin 20, threeBitsToClosedIndex (fun i ↦ !(codeThreeBits (codeTuple k.castSucc) i)) =
      orthIndex k := by decide

/-- Complete verification of the $P_k^\perp$ table for all $k = 0, \dots, 19$
($P_1, \dots, P_{20}$). -/
theorem orthCompSub_P (k : Fin 20) :
    CanonicalQuasimodule.orthCompSub (P k : Set N5Prod) = P (orthIndex k) := by
  rw [orthCompSub_eq_P_threeBits]
  have hbits : threeBits (P k) = codeThreeBits (codeTuple k.castSucc) := threeBits_mkCodeSub _ _
  rw [hbits, threeBitsToClosedIndex_codeThreeBits]

/-- Complete verification of the $P_k^{\perp\perp}$ table for all $k = 0, \dots, 19$
($P_1, \dots, P_{20}$). -/
theorem orthClosureSub_P (k : Fin 20) :
    (CanonicalQuasimodule.orthClosureSub (P k : Set N5Prod)).toSubquasimodule =
      P (closureIndex k) := by
  apply SetLike.coe_injective
  rw [ClosedSubquasimodule.coe_toSubquasimodule, CanonicalQuasimodule.coe_orthClosureSub,
    ← CanonicalQuasimodule.coe_orthCompSub (P k : Set N5Prod), orthCompSub_P k,
    ← CanonicalQuasimodule.coe_orthCompSub (P (orthIndex k) : Set N5Prod),
    orthCompSub_P (orthIndex k), orthIndex_orthIndex]

/-- The $21$st subquasimodule `n5ProdExtraSub` has orthogonal companion `P 4` ($P_5$). -/
theorem orthCompSub_n5ProdExtraSub :
    CanonicalQuasimodule.orthCompSub (n5ProdExtraSub : Set N5Prod) = P 4 := by
  rw [orthCompSub_eq_P_threeBits]
  have hbits : threeBits n5ProdExtraSub = codeThreeBits (codeTuple 20) := threeBits_mkCodeSub _ _
  rw [hbits]; rfl

/-- The $21$st subquasimodule `n5ProdExtraSub` has double-orthogonal closure `P 16` ($P_{17}$),
so it is not closed. -/
theorem orthClosureSub_n5ProdExtraSub :
    (CanonicalQuasimodule.orthClosureSub (n5ProdExtraSub : Set N5Prod)).toSubquasimodule =
      P 16 := by
  apply SetLike.coe_injective
  rw [ClosedSubquasimodule.coe_toSubquasimodule, CanonicalQuasimodule.coe_orthClosureSub,
    ← CanonicalQuasimodule.coe_orthCompSub (n5ProdExtraSub : Set N5Prod),
    orthCompSub_n5ProdExtraSub,
    ← CanonicalQuasimodule.coe_orthCompSub (P 4 : Set N5Prod), orthCompSub_P 4]
  rfl

end ExampleN5ProdOrthTable

section ExampleN5ProdClosed

private lemma mem_P_threeBitsToClosedIndex_iff (f : Fin 3 → Bool) (x : PentagonN5) (b : Bool) :
    n5ProdVec x b ∈ P (threeBitsToClosedIndex f) ↔
      (f 0 = false → x = .bot ∨ x = .a ∨ x = .b) ∧
      (f 1 = false → x = .bot ∨ x = .c) ∧ (f 2 = false → b = false) := by
  rw [mem_P_n5ProdVec_iff, n5ProdSubMem_eq_codeMem, ← codeOfThreeBits_eq_codeTuple,
    codeMem_codeOfThreeBits_iff]

/-- A subquasimodule `S` of `N5Prod` is closed if and only if it belongs to the $8$-element list
`{P 0, P 1, P 4, P 7, P 11, P 14, P 16, P 19}` ($\{P_1, P_2, P_5, P_8, P_{12}, P_{15}, P_{17},
P_{20}\}$). -/
theorem closedSubquasimodule_n5Prod_iff (S : Subquasimodule PentagonN5 N5Prod) :
    (∃ C : ClosedSubquasimodule PentagonN5 N5Prod, C.toSubquasimodule = S) ↔
      S ∈ ({P 0, P 1, P 4, P 7, P 11, P 14, P 16, P 19} :
        Set (Subquasimodule PentagonN5 N5Prod)) := by
  constructor
  · rintro ⟨C, rfl⟩
    let S' : Subquasimodule PentagonN5 N5Prod := CanonicalQuasimodule.orthCompSub (C : Set N5Prod)
    have hC : C.toSubquasimodule = CanonicalQuasimodule.orthCompSub (S' : Set N5Prod) := by
      apply SetLike.coe_injective
      rw [ClosedSubquasimodule.coe_toSubquasimodule, CanonicalQuasimodule.coe_orthCompSub]
      exact C.isClosed.symm
    rw [hC, orthCompSub_eq_P_threeBits]
    set f : Fin 3 → Bool := fun i ↦ !(threeBits S' i)
    cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;>
      simp [threeBitsToClosedIndex, hf0, hf1, hf2]
  · intro hS
    rw [CanonicalQuasimodule.mem_closedSubquasimodule_iff_exists_orthComp]
    have hmk : ∀ k : Fin 20, ∃ D : Set N5Prod,
        (P (orthIndex k) : Set N5Prod) = Quasimodule.orthComp D :=
      fun k ↦ ⟨(P k : Set N5Prod), by rw [← CanonicalQuasimodule.coe_orthCompSub, orthCompSub_P]⟩
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hmk 19 | exact hmk 14 | exact hmk 16 | exact hmk 11 | exact hmk 7 |
        exact hmk 1 | exact hmk 4 | exact hmk 0

private lemma n5ProdClosed_left_inv_aux (C : ClosedSubquasimodule PentagonN5 N5Prod) :
    let := Classical.propDecidable
    P (threeBitsToClosedIndex
      ![decide (n5ProdVec .c false ∈ C), decide (n5ProdVec .a false ∈ C),
        decide (n5ProdVec .bot true ∈ C)]) = C.toSubquasimodule := by
  let := Classical.propDecidable
  have hmem := (closedSubquasimodule_n5Prod_iff C.toSubquasimodule).1 ⟨C, rfl⟩
  have hstep : ∀ k : Fin 20, C.toSubquasimodule = P k →
      threeBitsToClosedIndex ![codeMem (codeTuple k.castSucc) .c false,
        codeMem (codeTuple k.castSucc) .a false,
        codeMem (codeTuple k.castSucc) .bot true] = k →
      P (threeBitsToClosedIndex
        ![decide (n5ProdVec .c false ∈ C), decide (n5ProdVec .a false ∈ C),
          decide (n5ProdVec .bot true ∈ C)]) = C.toSubquasimodule := by
    intro k hk hidx
    rw [hk]; congr 1
    simp only [← ClosedSubquasimodule.mem_toSubquasimodule, hk, mem_P_n5ProdVec_iff,
      n5ProdSubMem_eq_codeMem, decide_eq_true_eq_self]
    exact hidx
  rcases hmem with h | h | h | h | h | h | h | h <;>
    first | exact hstep 0 h rfl | exact hstep 1 h rfl | exact hstep 4 h rfl |
      exact hstep 7 h rfl | exact hstep 11 h rfl | exact hstep 14 h rfl |
      exact hstep 16 h rfl | exact hstep 19 h rfl

private lemma threeBitsSub_mem_iff (f : Fin 3 → Bool) (v : N5Prod) :
    ((f 0 = true ∨ (v 0).val = .bot ∨ (v 0).val = .a ∨ (v 0).val = .b) ∧
      (f 1 = true ∨ (v 0).val = .bot ∨ (v 0).val = .c) ∧
      (f 2 = true ∨ (v 1).val = .bot)) ↔ v ∈ P (threeBitsToClosedIndex f) := by
  rw [eq_n5ProdVec v, mem_P_threeBitsToClosedIndex_iff]
  simp only [n5ProdVec_zero_val]
  have h1 : (n5ProdVec (v 0).val (decide ((v 1).val = .a)) 1).val = .bot ↔
      decide ((v 1).val = .a) = false := by cases decide ((v 1).val = .a) <;> simp
  rw [h1]; cases f 0 <;> cases f 1 <;> cases f 2 <;> simp

private lemma threeBitsSet_eq_P (f : Fin 3 → Bool) :
    {v : N5Prod |
      (f 0 = true ∨ (v 0).val = .bot ∨ (v 0).val = .a ∨ (v 0).val = .b) ∧
      (f 1 = true ∨ (v 0).val = .bot ∨ (v 0).val = .c) ∧
      (f 2 = true ∨ (v 1).val = .bot)} = (P (threeBitsToClosedIndex f) : Set N5Prod) :=
  Set.ext (threeBitsSub_mem_iff f)

private lemma threeBitsSub_add (f : Fin 3 → Bool) {x y : N5Prod}
    (hx : (f 0 = true ∨ (x 0).val = .bot ∨ (x 0).val = .a ∨ (x 0).val = .b) ∧
      (f 1 = true ∨ (x 0).val = .bot ∨ (x 0).val = .c) ∧ (f 2 = true ∨ (x 1).val = .bot))
    (hy : (f 0 = true ∨ (y 0).val = .bot ∨ (y 0).val = .a ∨ (y 0).val = .b) ∧
      (f 1 = true ∨ (y 0).val = .bot ∨ (y 0).val = .c) ∧ (f 2 = true ∨ (y 1).val = .bot)) :
    (f 0 = true ∨ ((x + y) 0).val = .bot ∨ ((x + y) 0).val = .a ∨ ((x + y) 0).val = .b) ∧
      (f 1 = true ∨ ((x + y) 0).val = .bot ∨ ((x + y) 0).val = .c) ∧
      (f 2 = true ∨ ((x + y) 1).val = .bot) :=
  (threeBitsSub_mem_iff f _).2 <| (P (threeBitsToClosedIndex f)).add_mem
    ((threeBitsSub_mem_iff f x).1 hx) ((threeBitsSub_mem_iff f y).1 hy)

private lemma threeBitsSub_smul (f : Fin 3 → Bool) (s : PentagonN5) {x : N5Prod}
    (hx : (f 0 = true ∨ (x 0).val = .bot ∨ (x 0).val = .a ∨ (x 0).val = .b) ∧
      (f 1 = true ∨ (x 0).val = .bot ∨ (x 0).val = .c) ∧ (f 2 = true ∨ (x 1).val = .bot)) :
    (f 0 = true ∨ ((s • x) 0).val = .bot ∨ ((s • x) 0).val = .a ∨ ((s • x) 0).val = .b) ∧
      (f 1 = true ∨ ((s • x) 0).val = .bot ∨ ((s • x) 0).val = .c) ∧
      (f 2 = true ∨ ((s • x) 1).val = .bot) :=
  (threeBitsSub_mem_iff f _).2 <| (P (threeBitsToClosedIndex f)).smul_mem s
    ((threeBitsSub_mem_iff f x).1 hx)

private lemma threeBitsSub_isClosed (f : Fin 3 → Bool) :
    Quasimodule.IsClosed {v : N5Prod |
      (f 0 = true ∨ (v 0).val = .bot ∨ (v 0).val = .a ∨ (v 0).val = .b) ∧
      (f 1 = true ∨ (v 0).val = .bot ∨ (v 0).val = .c) ∧ (f 2 = true ∨ (v 1).val = .bot)} := by
  rw [threeBitsSet_eq_P, Quasimodule.isClosed_iff, ← CanonicalQuasimodule.coe_orthClosureSub]
  have hcl : (CanonicalQuasimodule.orthClosureSub
        (P (threeBitsToClosedIndex f) : Set N5Prod)).toSubquasimodule =
      P (threeBitsToClosedIndex f) := by
    rw [orthClosureSub_P]
    cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;>
      simp [threeBitsToClosedIndex, hf0, hf1, hf2, closureIndex]
  rw [← ClosedSubquasimodule.coe_toSubquasimodule, hcl]

/-- Order isomorphism between the lattice of closed subquasimodules of
$\mathbf{Q} = \mathbf{N}_5 \times [0, a]$ and the eight-element Boolean algebra `Fin 3 → Bool`. -/
@[expose] noncomputable def n5ProdClosedOrderIso :
    ClosedSubquasimodule PentagonN5 N5Prod ≃o (Fin 3 → Bool) where
  toFun C :=
    let := Classical.propDecidable
    ![decide (n5ProdVec .c false ∈ C),
      decide (n5ProdVec .a false ∈ C),
      decide (n5ProdVec .bot true ∈ C)]
  invFun f :=
    { carrier := {v : N5Prod |
        (f 0 = true ∨ (v 0).val = .bot ∨ (v 0).val = .a ∨ (v 0).val = .b) ∧
        (f 1 = true ∨ (v 0).val = .bot ∨ (v 0).val = .c) ∧
        (f 2 = true ∨ (v 1).val = .bot)}
      zero_mem' := ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inr rfl⟩
      add_mem' := by exact threeBitsSub_add f
      smul_mem' := by exact threeBitsSub_smul f
      isClosed' := by exact threeBitsSub_isClosed f }
  left_inv C := by
    let := Classical.propDecidable
    apply ClosedSubquasimodule.toSubquasimodule_injective
    have heq : ∀ f : Fin 3 → Bool,
        ({ carrier := {v : N5Prod |
            (f 0 = true ∨ (v 0).val = .bot ∨ (v 0).val = .a ∨ (v 0).val = .b) ∧
            (f 1 = true ∨ (v 0).val = .bot ∨ (v 0).val = .c) ∧
            (f 2 = true ∨ (v 1).val = .bot)}
           zero_mem' := ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inr rfl⟩
           add_mem' := threeBitsSub_add f
           smul_mem' := threeBitsSub_smul f
           isClosed' := threeBitsSub_isClosed f } :
            ClosedSubquasimodule PentagonN5 N5Prod).toSubquasimodule =
        P (threeBitsToClosedIndex f) :=
      fun f ↦ SetLike.coe_injective (threeBitsSet_eq_P f)
    rw [heq]; exact n5ProdClosed_left_inv_aux C
  right_inv f := by
    let := Classical.propDecidable
    ext i
    fin_cases i
    · change decide ((f 0 = true ∨ (n5ProdVec .c false 0).val = .bot ∨
          (n5ProdVec .c false 0).val = .a ∨ (n5ProdVec .c false 0).val = .b) ∧
        (f 1 = true ∨ (n5ProdVec .c false 0).val = .bot ∨ (n5ProdVec .c false 0).val = .c) ∧
        (f 2 = true ∨ (n5ProdVec .c false 1).val = .bot)) = f 0
      cases hf0 : f 0 <;> simp
    · change decide ((f 0 = true ∨ (n5ProdVec .a false 0).val = .bot ∨
          (n5ProdVec .a false 0).val = .a ∨ (n5ProdVec .a false 0).val = .b) ∧
        (f 1 = true ∨ (n5ProdVec .a false 0).val = .bot ∨ (n5ProdVec .a false 0).val = .c) ∧
        (f 2 = true ∨ (n5ProdVec .a false 1).val = .bot)) = f 1
      cases hf1 : f 1 <;> simp
    · change decide ((f 0 = true ∨ (n5ProdVec .bot true 0).val = .bot ∨
          (n5ProdVec .bot true 0).val = .a ∨ (n5ProdVec .bot true 0).val = .b) ∧
        (f 1 = true ∨ (n5ProdVec .bot true 0).val = .bot ∨ (n5ProdVec .bot true 0).val = .c) ∧
        (f 2 = true ∨ (n5ProdVec .bot true 1).val = .bot)) = f 2
      cases hf2 : f 2 <;> simp
  map_rel_iff' {C₁ C₂} := by
    let := Classical.propDecidable
    constructor
    · intro h v hv
      have h1 := congrArg (fun S : Subquasimodule PentagonN5 N5Prod ↦ v ∈ S)
        (n5ProdClosed_left_inv_aux C₁)
      have h2 := congrArg (fun S : Subquasimodule PentagonN5 N5Prod ↦ v ∈ S)
        (n5ProdClosed_left_inv_aux C₂)
      rw [ClosedSubquasimodule.mem_toSubquasimodule] at h1 h2
      rw [← h1, eq_n5ProdVec v, mem_P_threeBitsToClosedIndex_iff] at hv
      rw [← h2, eq_n5ProdVec v, mem_P_threeBitsToClosedIndex_iff]
      have hstep : ∀ {b₁ b₂ : Bool}, b₁ ≤ b₂ → b₂ = false → b₁ = false := fun hle hf ↦
        Bool.eq_false_iff.2 fun ht ↦ Bool.false_ne_true ((ht ▸ hf ▸ hle) rfl)
      exact ⟨fun hg0 ↦ hv.1 (hstep (h 0) hg0), fun hg1 ↦ hv.2.1 (hstep (h 1) hg1),
        fun hg2 ↦ hv.2.2 (hstep (h 2) hg2)⟩
    · intro h i
      fin_cases i <;>
        exact Bool.le_iff_imp.2 fun hx ↦ decide_eq_true (h (of_decide_eq_true hx))

theorem n5ProdClosedOrderIso_def (C : ClosedSubquasimodule PentagonN5 N5Prod) :
    n5ProdClosedOrderIso C =
      let := Classical.propDecidable
      ![decide (n5ProdVec .c false ∈ C), decide (n5ProdVec .a false ∈ C),
        decide (n5ProdVec .bot true ∈ C)] := rfl

@[simp, grind =] theorem n5ProdClosedOrderIso_apply_zero
    (C : ClosedSubquasimodule PentagonN5 N5Prod) :
    n5ProdClosedOrderIso C 0 =
      let := Classical.propDecidable; decide (n5ProdVec .c false ∈ C) := rfl

@[simp, grind =] theorem n5ProdClosedOrderIso_apply_one
    (C : ClosedSubquasimodule PentagonN5 N5Prod) :
    n5ProdClosedOrderIso C 1 =
      let := Classical.propDecidable; decide (n5ProdVec .a false ∈ C) := rfl

@[simp, grind =] theorem n5ProdClosedOrderIso_apply_two
    (C : ClosedSubquasimodule PentagonN5 N5Prod) :
    n5ProdClosedOrderIso C 2 =
      let := Classical.propDecidable; decide (n5ProdVec .bot true ∈ C) := rfl

/-- Finiteness of `ClosedSubquasimodule PentagonN5 N5Prod`. -/
noncomputable instance instFintypeClosedN5Prod :
    Fintype (ClosedSubquasimodule PentagonN5 N5Prod) :=
  Fintype.ofEquiv (Fin 3 → Bool) n5ProdClosedOrderIso.symm.toEquiv

/-- The closed subquasimodule lattice $\mathbf{L}_C(\mathbf{N}_5 \times [0, a])$ has
cardinality $8$. -/
theorem card_closedSubquasimodule_n5Prod :
    Fintype.card (ClosedSubquasimodule PentagonN5 N5Prod) = 8 := by
  rw [Fintype.card_congr n5ProdClosedOrderIso.toEquiv, Fintype.card_pi]
  simp [Fintype.card_bool]

end ExampleN5ProdClosed

end Papers.arxiv_2411_00730
