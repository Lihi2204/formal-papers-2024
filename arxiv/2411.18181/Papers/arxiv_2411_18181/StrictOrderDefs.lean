module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Semenov, S. F. Soprunov, "On a
   lattice of relational spaces (reducts) for the order of integers", arXiv:2411.18181,
   https://arxiv.org/abs/2411.18181. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import Papers.arxiv_2411_18181.SpaceDefs

/-!
# Strict-Order Formulas and Canonical Definability Spaces

Defines explicit `Language.strictOrder` formulas for `<`, `B`, `C`, `S`, `E`, `+1`, `neigh`, and
$A_{1,1}$, proves their realization and `∅`-definability on `ℚ`, `ℤ`, and `ℚ ×ₗ ℤ`, and
defines the canonical definability spaces on each structure.

## Main declarations

- `ltFormula`, `betweenFormula`, `cycleFormula`, `sepFormula`, `equipollenceFormula`,
  `succFormula`, `neighFormula`, `codir1Formula`: explicit strict-order formulas.
- `ratSpaceEq`, `ratSpaceS`, `ratSpaceB`, `ratSpaceC`, `ratSpaceOrder`: spaces on `ℚ`.
- `intSpaceCodir1`, `intSpaceSucc`, `intSpaceS`, `intSpaceB`, `intSpaceC`, `intSpaceOrder`,
  `intSpaceNeigh`, `intSpaceE`: spaces on `ℤ`.
- `qzSpaceCodir1`, `qzSpaceSucc`, `qzSpaceS`, `qzSpaceB`, `qzSpaceC`, `qzSpaceOrder`,
  `qzSpaceNeigh`, `qzSpaceE`: spaces on `ℚ ×ₗ ℤ`.

## Source correspondence

- `main.tex:92-127, 187-218`: strict-order definability of all diagram relations.
-/

public section

namespace Papers.arxiv_2411_18181

open FirstOrder FirstOrder.Language Set
open FirstOrder.Language.BoundedFormula

section StrictOrderFormulas

/-- Strict-order formula for `<` on `Fin 2`. -/
def ltFormula : Language.strictOrder.Formula (Fin 2) :=
  Term.bdLt (.var (Sum.inl 0)) (.var (Sum.inl 1))

/-- Strict-order formula for betweenness `B` on `Fin 3`. -/
def betweenFormula : Language.strictOrder.Formula (Fin 3) :=
  (Term.bdLt (.var (Sum.inl 0)) (.var (Sum.inl 1)) ⊓
      Term.bdLt (.var (Sum.inl 1)) (.var (Sum.inl 2))) ⊔
    (Term.bdLt (.var (Sum.inl 2)) (.var (Sum.inl 1)) ⊓
      Term.bdLt (.var (Sum.inl 1)) (.var (Sum.inl 0)))

/-- Strict-order formula for cyclic order `C` on `Fin 3`. -/
def cycleFormula : Language.strictOrder.Formula (Fin 3) :=
  (Term.bdLt (.var (Sum.inl 0)) (.var (Sum.inl 1)) ⊓
      Term.bdLt (.var (Sum.inl 1)) (.var (Sum.inl 2))) ⊔
    (Term.bdLt (.var (Sum.inl 1)) (.var (Sum.inl 2)) ⊓
      Term.bdLt (.var (Sum.inl 2)) (.var (Sum.inl 0))) ⊔
    (Term.bdLt (.var (Sum.inl 2)) (.var (Sum.inl 0)) ⊓
      Term.bdLt (.var (Sum.inl 0)) (.var (Sum.inl 1)))

/-- Strict-order formula for separation `S` on `Fin 4`. -/
def sepFormula : Language.strictOrder.Formula (Fin 4) :=
  let b (i j k : Fin 4) : Language.strictOrder.Formula (Fin 4) :=
    (Term.bdLt (.var (Sum.inl i)) (.var (Sum.inl j)) ⊓
        Term.bdLt (.var (Sum.inl j)) (.var (Sum.inl k))) ⊔
      (Term.bdLt (.var (Sum.inl k)) (.var (Sum.inl j)) ⊓
        Term.bdLt (.var (Sum.inl j)) (.var (Sum.inl i)))
  (b 0 1 2 ⊔ b 0 3 2) ⊓ (b 1 0 3 ⊔ b 1 2 3)

/-- Strict-order formula for equipollence `E` on `Fin 4`. -/
def equipollenceFormula : Language.strictOrder.Formula (Fin 4) :=
  (Term.bdLt (.var (Sum.inl 0)) (.var (Sum.inl 1)) ⊓
      Term.bdLt (.var (Sum.inl 2)) (.var (Sum.inl 3))) ⊔
    (Term.bdLt (.var (Sum.inl 1)) (.var (Sum.inl 0)) ⊓
      Term.bdLt (.var (Sum.inl 3)) (.var (Sum.inl 2)))

/-- Strict-order formula for immediate successor `+1` (`x 0 < x 1` with nothing between). -/
def succFormula : Language.strictOrder.Formula (Fin 2) :=
  Term.bdLt (.var (Sum.inl 0)) (.var (Sum.inl 1)) ⊓
    ∼(∃' (Term.bdLt (.var (Sum.inl 0)) (.var (Sum.inr 0)) ⊓
      Term.bdLt (.var (Sum.inr 0)) (.var (Sum.inl 1))))

/-- Strict-order formula for neighborhood (`succ(0,1) ∨ succ(1,0)`). -/
def neighFormula : Language.strictOrder.Formula (Fin 2) :=
  succFormula ⊔ succFormula.relabel ![1, 0]

/-- Strict-order formula for `1`-codirection $A_{1,1}$. -/
def codir1Formula : Language.strictOrder.Formula (Fin 4) :=
  (succFormula.relabel ![0, 1] ⊓ succFormula.relabel ![2, 3]) ⊔
    (succFormula.relabel ![1, 0] ⊓ succFormula.relabel ![3, 2])

@[simp] theorem realize_ltFormula {α : Type*} [LT α] (x : Fin 2 → α) :
    @Formula.Realize Language.strictOrder α (strictOrderStructure α) _ ltFormula x ↔
      x 0 < x 1 := by
  let _ := strictOrderStructure α
  rw [ltFormula, Formula.Realize, Term.realize_bdLt]
  rfl

@[simp] theorem realize_betweenFormula {α : Type*} [LinearOrder α] (x : Fin 3 → α) :
    @Formula.Realize Language.strictOrder α (strictOrderStructure α) _ betweenFormula x ↔
      betweenRel (x 0) (x 1) (x 2) := by
  let _ := strictOrderStructure α
  simp only [betweenFormula, Formula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, Term.realize_bdLt, Term.realize_var, Sum.elim_inl, betweenRel_iff]

@[simp] theorem realize_cycleFormula {α : Type*} [LinearOrder α] (x : Fin 3 → α) :
    @Formula.Realize Language.strictOrder α (strictOrderStructure α) _ cycleFormula x ↔
      cycleRel (x 0) (x 1) (x 2) := by
  let _ := strictOrderStructure α
  simp only [cycleFormula, Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    Term.realize_bdLt, Term.realize_var, Sum.elim_inl, cycleRel_iff, or_assoc]

@[simp] theorem realize_sepFormula {α : Type*} [LinearOrder α] (x : Fin 4 → α) :
    @Formula.Realize Language.strictOrder α (strictOrderStructure α) _ sepFormula x ↔
      sepRel (x 0) (x 1) (x 2) (x 3) := by
  let _ := strictOrderStructure α
  simp only [sepFormula, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    Term.realize_bdLt, Term.realize_var, Sum.elim_inl, sepRel_iff, betweenRel_iff]

@[simp] theorem realize_equipollenceFormula {α : Type*} [LinearOrder α] (x : Fin 4 → α) :
    @Formula.Realize Language.strictOrder α (strictOrderStructure α) _
        equipollenceFormula x ↔
      equipollenceRel (x 0) (x 1) (x 2) (x 3) := by
  let _ := strictOrderStructure α
  simp only [equipollenceFormula, Formula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, Term.realize_bdLt, Term.realize_var, Sum.elim_inl,
    equipollenceRel_iff]

@[simp] theorem realize_succFormula {α : Type*} [LT α] (x : Fin 2 → α) :
    @Formula.Realize Language.strictOrder α (strictOrderStructure α) _ succFormula x ↔
      x 0 < x 1 ∧ ¬ ∃ y : α, x 0 < y ∧ y < x 1 := by
  let _ := strictOrderStructure α
  simp only [succFormula, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, Term.realize_bdLt, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    Fin.snoc_zero]

/-- Realization of `succFormula` on `ℤ` matches `succIntSet`. -/
theorem succIntSet_iff_succFormula (x : Fin 2 → ℤ) :
    x ∈ succIntSet ↔
      @Formula.Realize Language.strictOrder ℤ (strictOrderStructure ℤ) _ succFormula x := by
  rw [mem_succIntSet_iff, realize_succFormula]
  constructor
  · intro h; refine ⟨by omega, fun ⟨y, hy1, hy2⟩ ↦ by omega⟩
  · rintro ⟨hlt, hno⟩
    by_contra hne
    exact hno ⟨x 0 + 1, by omega, by omega⟩

/-- Realization of `succFormula` on `ℚ ×ₗ ℤ` matches `succQZSet`. -/
theorem succQZSet_iff_succFormula (x : Fin 2 → ℚ ×ₗ ℤ) :
    x ∈ succQZSet ↔
      @Formula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) _
        succFormula x := by
  rw [mem_succQZSet_iff, realize_succFormula]
  constructor
  · rintro ⟨hq, hz⟩
    refine ⟨qz_lt_iff.mpr (Or.inr ⟨hq, by omega⟩), ?_⟩
    rintro ⟨y, hy1, hy2⟩
    rw [qz_lt_iff] at hy1 hy2
    rcases hy1 with h1 | ⟨hq1, hz1⟩ <;> rcases hy2 with h2 | ⟨hq2, hz2⟩
    · exact absurd (h1.trans h2) (hq ▸ lt_irrefl _)
    · exact absurd h1 (hq ▸ hq2 ▸ lt_irrefl _)
    · exact absurd h2 (hq ▸ hq1 ▸ lt_irrefl _)
    · omega
  · rintro ⟨hlt, hno⟩
    rw [qz_lt_iff] at hlt
    rcases hlt with hltq | ⟨hq, hltz⟩
    · obtain ⟨r, hr1, hr2⟩ := exists_between hltq
      refine False.elim (hno ⟨qzMk r 0, qz_lt_iff.mpr (Or.inl ?_), qz_lt_iff.mpr (Or.inl ?_)⟩)
      · rw [qzFst_qzMk]; exact hr1
      · rw [qzFst_qzMk]; exact hr2
    · refine ⟨hq, ?_⟩
      by_contra hne
      refine hno ⟨qzMk (qzFst (x 0)) (qzSnd (x 0) + 1),
        qz_lt_iff.mpr (Or.inr ⟨by rw [qzFst_qzMk], by rw [qzSnd_qzMk]; omega⟩),
        qz_lt_iff.mpr (Or.inr ⟨by rw [qzFst_qzMk]; exact hq, by rw [qzSnd_qzMk]; omega⟩)⟩

/-- Realization of `neighFormula` on `ℤ` matches `neighIntSet`. -/
theorem neighIntSet_iff_neighFormula (x : Fin 2 → ℤ) :
    x ∈ neighIntSet ↔
      @Formula.Realize Language.strictOrder ℤ (strictOrderStructure ℤ) _ neighFormula x := by
  simp only [neighFormula, Formula.Realize, BoundedFormula.realize_sup]
  have hs : ∀ u : Fin 0 → ℤ,
      (@BoundedFormula.Realize Language.strictOrder ℤ (strictOrderStructure ℤ) _ 0
        succFormula x u) ↔ x ∈ succIntSet := fun u ↦ by
    rw [Subsingleton.elim u default]
    exact (succIntSet_iff_succFormula x).symm
  have hrel : ∀ u : Fin 0 → ℤ,
      (@BoundedFormula.Realize Language.strictOrder ℤ (strictOrderStructure ℤ) _ 0
        (succFormula.relabel ![1, 0]) x u) ↔ ![x 1, x 0] ∈ succIntSet := fun u ↦ by
    rw [Subsingleton.elim u default]
    change (@Formula.Realize Language.strictOrder ℤ (strictOrderStructure ℤ) _
      (succFormula.relabel ![1, 0]) x) ↔ _
    rw [@Formula.realize_relabel Language.strictOrder ℤ (strictOrderStructure ℤ),
      ← succIntSet_iff_succFormula]
    refine iff_of_eq (congrArg (· ∈ succIntSet) ?_)
    ext i; fin_cases i <;> rfl
  rw [hs _, hrel _]
  simp only [mem_succIntSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one, mem_neighIntSet_iff]
  omega

/-- Realization of `codir1Formula` on `ℤ` matches `codirIntSet 1`. -/
theorem codir1IntSet_iff_codir1Formula (x : Fin 4 → ℤ) :
    x ∈ codirIntSet 1 ↔
      @Formula.Realize Language.strictOrder ℤ (strictOrderStructure ℤ) _ codir1Formula x := by
  simp only [codir1Formula, Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf]
  have hr : ∀ (f : Fin 2 → Fin 4) (u : Fin 0 → ℤ),
      (@BoundedFormula.Realize Language.strictOrder ℤ (strictOrderStructure ℤ) _ 0
        (succFormula.relabel f) x u) ↔
      ![x (f 0), x (f 1)] ∈ succIntSet := fun f u ↦ by
    rw [Subsingleton.elim u default]
    change (@Formula.Realize Language.strictOrder ℤ (strictOrderStructure ℤ) _
      (succFormula.relabel f) x) ↔ _
    rw [@Formula.realize_relabel Language.strictOrder ℤ (strictOrderStructure ℤ),
      ← succIntSet_iff_succFormula]
    refine iff_of_eq (congrArg (· ∈ succIntSet) ?_)
    ext i; fin_cases i <;> rfl
  rw [hr (![0, 1]) _, hr (![2, 3]) _, hr (![1, 0]) _, hr (![3, 2]) _]
  simp only [mem_succIntSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one, mem_codirIntSet_iff]
  omega

/-- Realization of `neighFormula` on `ℚ ×ₗ ℤ` matches `neighQZSet`. -/
theorem neighQZSet_iff_neighFormula (x : Fin 2 → ℚ ×ₗ ℤ) :
    x ∈ neighQZSet ↔
      @Formula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) _
        neighFormula x := by
  simp only [neighFormula, Formula.Realize, BoundedFormula.realize_sup]
  have hs : ∀ u : Fin 0 → ℚ ×ₗ ℤ,
      (@BoundedFormula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _ 0
        succFormula x u) ↔ x ∈ succQZSet := fun u ↦ by
    rw [Subsingleton.elim u default]
    exact (succQZSet_iff_succFormula x).symm
  have hrel : ∀ u : Fin 0 → ℚ ×ₗ ℤ,
      (@BoundedFormula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _ 0
        (succFormula.relabel ![1, 0]) x u) ↔ ![x 1, x 0] ∈ succQZSet := fun u ↦ by
    rw [Subsingleton.elim u default]
    change (@Formula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _
      (succFormula.relabel ![1, 0]) x) ↔ _
    rw [@Formula.realize_relabel Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _),
      ← succQZSet_iff_succFormula]
    refine iff_of_eq (congrArg (· ∈ succQZSet) ?_)
    ext i; fin_cases i <;> rfl
  rw [hs _, hrel _]
  simp only [mem_succQZSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one, mem_neighQZSet_iff]
  constructor
  · rintro ⟨hq, habs⟩
    have hcases : qzSnd (x 1) = qzSnd (x 0) + 1 ∨ qzSnd (x 0) = qzSnd (x 1) + 1 := by omega
    rcases hcases with h | h
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq.symm, h⟩
  · rintro (⟨hq, h⟩ | ⟨hq, h⟩)
    · exact ⟨hq, by omega⟩
    · exact ⟨hq.symm, by omega⟩

/-- Realization of `codir1Formula` on `ℚ ×ₗ ℤ` matches `codirQZSet 1`. -/
theorem codir1QZSet_iff_codir1Formula (x : Fin 4 → ℚ ×ₗ ℤ) :
    x ∈ codirQZSet 1 ↔
      @Formula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) _
        codir1Formula x := by
  simp only [codir1Formula, Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf]
  have hr : ∀ (f : Fin 2 → Fin 4) (u : Fin 0 → ℚ ×ₗ ℤ),
      (@BoundedFormula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _ 0
        (succFormula.relabel f) x u) ↔
      ![x (f 0), x (f 1)] ∈ succQZSet := fun f u ↦ by
    rw [Subsingleton.elim u default]
    change (@Formula.Realize Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) _
      (succFormula.relabel f) x) ↔ _
    rw [@Formula.realize_relabel Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _),
      ← succQZSet_iff_succFormula]
    refine iff_of_eq (congrArg (· ∈ succQZSet) ?_)
    ext i; fin_cases i <;> rfl
  rw [hr (![0, 1]) _, hr (![2, 3]) _, hr (![1, 0]) _, hr (![3, 2]) _]
  simp only [mem_succQZSet_iff, Matrix.cons_val_zero, Matrix.cons_val_one, mem_codirQZSet_iff]
  constructor
  · rintro ⟨hq01, hq23, hdiff, habs⟩
    have hcases : qzSnd (x 1) = qzSnd (x 0) + 1 ∨ qzSnd (x 0) = qzSnd (x 1) + 1 := by omega
    rcases hcases with h | h
    · exact Or.inl ⟨⟨hq01, h⟩, ⟨hq23, by omega⟩⟩
    · exact Or.inr ⟨⟨hq01.symm, h⟩, ⟨hq23.symm, by omega⟩⟩
  · rintro (⟨⟨hq01, hs01⟩, ⟨hq23, hs23⟩⟩ | ⟨⟨hq10, hs10⟩, ⟨hq32, hs32⟩⟩)
    · exact ⟨hq01, hq23, by omega, by omega⟩
    · exact ⟨hq10.symm, hq32.symm, by omega, by omega⟩

/-- Strict order `<` is `∅`-definable in `Language.strictOrder`. -/
theorem definable_ltRelSet (α : Type*) [LinearOrder α] :
    @Set.Definable α ∅ Language.strictOrder (strictOrderStructure α) (Fin 2) (ltRelSet α) := by
  rw [@Set.empty_definable_iff α Language.strictOrder (strictOrderStructure α) _ _]
  exact ⟨ltFormula, by ext x; simp⟩

/-- Betweenness `B` is `∅`-definable in `Language.strictOrder`. -/
theorem definable_betweenRelSet (α : Type*) [LinearOrder α] :
    @Set.Definable α ∅ Language.strictOrder (strictOrderStructure α) (Fin 3)
      (betweenRelSet α) := by
  rw [@Set.empty_definable_iff α Language.strictOrder (strictOrderStructure α) _ _]
  exact ⟨betweenFormula, by ext x; simp⟩

/-- Cyclic order `C` is `∅`-definable in `Language.strictOrder`. -/
theorem definable_cycleRelSet (α : Type*) [LinearOrder α] :
    @Set.Definable α ∅ Language.strictOrder (strictOrderStructure α) (Fin 3) (cycleRelSet α) := by
  rw [@Set.empty_definable_iff α Language.strictOrder (strictOrderStructure α) _ _]
  exact ⟨cycleFormula, by ext x; simp⟩

/-- Separation `S` is `∅`-definable in `Language.strictOrder`. -/
theorem definable_sepRelSet (α : Type*) [LinearOrder α] :
    @Set.Definable α ∅ Language.strictOrder (strictOrderStructure α) (Fin 4) (sepRelSet α) := by
  rw [@Set.empty_definable_iff α Language.strictOrder (strictOrderStructure α) _ _]
  exact ⟨sepFormula, by ext x; simp⟩

/-- Equipollence `E` is `∅`-definable in `Language.strictOrder`. -/
theorem definable_equipollenceRelSet (α : Type*) [LinearOrder α] :
    @Set.Definable α ∅ Language.strictOrder (strictOrderStructure α) (Fin 4)
      (equipollenceRelSet α) := by
  rw [@Set.empty_definable_iff α Language.strictOrder (strictOrderStructure α) _ _]
  exact ⟨equipollenceFormula, by ext x; simp⟩

/-- Successor `+1` on `ℤ` is `∅`-definable in `Language.strictOrder`. -/
theorem definable_succIntSet :
    @Set.Definable ℤ ∅ Language.strictOrder (strictOrderStructure ℤ) (Fin 2) succIntSet := by
  rw [@Set.empty_definable_iff ℤ Language.strictOrder (strictOrderStructure ℤ) _ _]
  refine ⟨succFormula, by ext x; simp only [Set.mem_ofPred_eq]; exact succIntSet_iff_succFormula x⟩

/-- Neighborhood on `ℤ` is `∅`-definable in `Language.strictOrder`. -/
theorem definable_neighIntSet :
    @Set.Definable ℤ ∅ Language.strictOrder (strictOrderStructure ℤ) (Fin 2) neighIntSet := by
  rw [@Set.empty_definable_iff ℤ Language.strictOrder (strictOrderStructure ℤ) _ _]
  refine ⟨neighFormula,
    by ext x; simp only [Set.mem_ofPred_eq]; exact neighIntSet_iff_neighFormula x⟩

/-- 1-codirection $A_{1,1}$ on `ℤ` is `∅`-definable in `Language.strictOrder`. -/
theorem definable_codir1IntSet :
    @Set.Definable ℤ ∅ Language.strictOrder (strictOrderStructure ℤ) (Fin 4) (codirIntSet 1) := by
  rw [@Set.empty_definable_iff ℤ Language.strictOrder (strictOrderStructure ℤ) _ _]
  refine ⟨codir1Formula,
    by ext x; simp only [Set.mem_ofPred_eq]; exact codir1IntSet_iff_codir1Formula x⟩

/-- Successor `+1` on `ℚ ×ₗ ℤ` is `∅`-definable in `Language.strictOrder`. -/
theorem definable_succQZSet :
    @Set.Definable (ℚ ×ₗ ℤ) ∅ Language.strictOrder (strictOrderStructure (ℚ ×ₗ ℤ)) (Fin 2)
      succQZSet := by
  rw [@Set.empty_definable_iff (ℚ ×ₗ ℤ) Language.strictOrder (strictOrderStructure _) _ _]
  refine ⟨succFormula, by ext x; simp only [Set.mem_ofPred_eq]; exact succQZSet_iff_succFormula x⟩

/-- Neighborhood on `ℚ ×ₗ ℤ` is `∅`-definable in `Language.strictOrder`. -/
theorem definable_neighQZSet :
    @Set.Definable (ℚ ×ₗ ℤ) ∅ Language.strictOrder (strictOrderStructure (ℚ ×ₗ ℤ)) (Fin 2)
      neighQZSet := by
  rw [@Set.empty_definable_iff (ℚ ×ₗ ℤ) Language.strictOrder (strictOrderStructure _) _ _]
  refine ⟨neighFormula,
    by ext x; simp only [Set.mem_ofPred_eq]; exact neighQZSet_iff_neighFormula x⟩

/-- 1-codirection $A_{1,1}$ on `ℚ ×ₗ ℤ` is `∅`-definable in `Language.strictOrder`. -/
theorem definable_codir1QZSet :
    @Set.Definable (ℚ ×ₗ ℤ) ∅ Language.strictOrder (strictOrderStructure (ℚ ×ₗ ℤ)) (Fin 4)
      (codirQZSet 1) := by
  rw [@Set.empty_definable_iff (ℚ ×ₗ ℤ) Language.strictOrder (strictOrderStructure _) _ _]
  refine ⟨codir1Formula,
    by ext x; simp only [Set.mem_ofPred_eq]; exact codir1QZSet_iff_codir1Formula x⟩

/-- Equality-only definability space `O` on `(ℚ, <)`. -/
noncomputable def ratSpaceEq :
    @DefinabilitySpace Language.strictOrder ℚ (strictOrderStructure ℚ) := ⊥

/-- Separation definability space `S` on `(ℚ, <)`. -/
noncomputable def ratSpaceS :
    @DefinabilitySpace Language.strictOrder ℚ (strictOrderStructure ℚ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℚ (strictOrderStructure ℚ) 4 (sepRelSet ℚ)
    (definable_sepRelSet ℚ)

/-- Betweenness definability space `B` on `(ℚ, <)`. -/
noncomputable def ratSpaceB :
    @DefinabilitySpace Language.strictOrder ℚ (strictOrderStructure ℚ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℚ (strictOrderStructure ℚ) 3 (betweenRelSet ℚ)
    (definable_betweenRelSet ℚ)

/-- Cyclic-order definability space `C` on `(ℚ, <)`. -/
noncomputable def ratSpaceC :
    @DefinabilitySpace Language.strictOrder ℚ (strictOrderStructure ℚ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℚ (strictOrderStructure ℚ) 3 (cycleRelSet ℚ)
    (definable_cycleRelSet ℚ)

/-- Full order definability space `<` on `(ℚ, <)`. -/
noncomputable def ratSpaceOrder :
    @DefinabilitySpace Language.strictOrder ℚ (strictOrderStructure ℚ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℚ (strictOrderStructure ℚ) 2 (ltRelSet ℚ)
    (definable_ltRelSet ℚ)

/-- 1-codirection definability space $A_{1,1}$ on `(ℤ, <)`. -/
noncomputable def intSpaceCodir1 :
    @DefinabilitySpace Language.strictOrder ℤ (strictOrderStructure ℤ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℤ (strictOrderStructure ℤ) 4 (codirIntSet 1)
    definable_codir1IntSet

/-- Successor definability space `+1` on `(ℤ, <)`. -/
noncomputable def intSpaceSucc :
    @DefinabilitySpace Language.strictOrder ℤ (strictOrderStructure ℤ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℤ (strictOrderStructure ℤ) 2 succIntSet
    definable_succIntSet

/-- Separation definability space `S` on `(ℤ, <)`. -/
noncomputable def intSpaceS :
    @DefinabilitySpace Language.strictOrder ℤ (strictOrderStructure ℤ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℤ (strictOrderStructure ℤ) 4 (sepRelSet ℤ)
    (definable_sepRelSet ℤ)

/-- Betweenness definability space `B` on `(ℤ, <)`. -/
noncomputable def intSpaceB :
    @DefinabilitySpace Language.strictOrder ℤ (strictOrderStructure ℤ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℤ (strictOrderStructure ℤ) 3 (betweenRelSet ℤ)
    (definable_betweenRelSet ℤ)

/-- Cyclic-order definability space `C` on `(ℤ, <)`. -/
noncomputable def intSpaceC :
    @DefinabilitySpace Language.strictOrder ℤ (strictOrderStructure ℤ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℤ (strictOrderStructure ℤ) 3 (cycleRelSet ℤ)
    (definable_cycleRelSet ℤ)

/-- Full order definability space `<` on `(ℤ, <)`. -/
noncomputable def intSpaceOrder :
    @DefinabilitySpace Language.strictOrder ℤ (strictOrderStructure ℤ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℤ (strictOrderStructure ℤ) 2 (ltRelSet ℤ)
    (definable_ltRelSet ℤ)

/-- Neighborhood definability space on `(ℤ, <)`. -/
noncomputable def intSpaceNeigh :
    @DefinabilitySpace Language.strictOrder ℤ (strictOrderStructure ℤ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℤ (strictOrderStructure ℤ) 2 neighIntSet
    definable_neighIntSet

/-- Equipollence definability space `E` on `(ℤ, <)`. -/
noncomputable def intSpaceE :
    @DefinabilitySpace Language.strictOrder ℤ (strictOrderStructure ℤ) :=
  @DefinabilitySpace.ofRel Language.strictOrder ℤ (strictOrderStructure ℤ) 4 (equipollenceRelSet ℤ)
    (definable_equipollenceRelSet ℤ)

/-- 1-codirection definability space $A_{1,1}$ on `(ℚ ×ₗ ℤ, <)`. -/
noncomputable def qzSpaceCodir1 :
    @DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) :=
  @DefinabilitySpace.ofRel Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) 4
    (codirQZSet 1) definable_codir1QZSet

/-- Successor definability space `+1` on `(ℚ ×ₗ ℤ, <)`. -/
noncomputable def qzSpaceSucc :
    @DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) :=
  @DefinabilitySpace.ofRel Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) 2
    succQZSet definable_succQZSet

/-- Separation definability space `S` on `(ℚ ×ₗ ℤ, <)`. -/
noncomputable def qzSpaceS :
    @DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) :=
  @DefinabilitySpace.ofRel Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) 4
    (sepRelSet (ℚ ×ₗ ℤ)) (definable_sepRelSet (ℚ ×ₗ ℤ))

/-- Betweenness definability space `B` on `(ℚ ×ₗ ℤ, <)`. -/
noncomputable def qzSpaceB :
    @DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) :=
  @DefinabilitySpace.ofRel Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) 3
    (betweenRelSet (ℚ ×ₗ ℤ)) (definable_betweenRelSet (ℚ ×ₗ ℤ))

/-- Cyclic-order definability space `C` on `(ℚ ×ₗ ℤ, <)`. -/
noncomputable def qzSpaceC :
    @DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) :=
  @DefinabilitySpace.ofRel Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) 3
    (cycleRelSet (ℚ ×ₗ ℤ)) (definable_cycleRelSet (ℚ ×ₗ ℤ))

/-- Full order definability space `<` on `(ℚ ×ₗ ℤ, <)`. -/
noncomputable def qzSpaceOrder :
    @DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) :=
  @DefinabilitySpace.ofRel Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) 2
    (ltRelSet (ℚ ×ₗ ℤ)) (definable_ltRelSet (ℚ ×ₗ ℤ))

/-- Neighborhood definability space on `(ℚ ×ₗ ℤ, <)`. -/
noncomputable def qzSpaceNeigh :
    @DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) :=
  @DefinabilitySpace.ofRel Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) 2
    neighQZSet definable_neighQZSet

/-- Equipollence definability space `E` on `(ℚ ×ₗ ℤ, <)`. -/
noncomputable def qzSpaceE :
    @DefinabilitySpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure (ℚ ×ₗ ℤ)) :=
  @DefinabilitySpace.ofRel Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _) 4
    (equipollenceRelSet (ℚ ×ₗ ℤ)) (definable_equipollenceRelSet (ℚ ×ₗ ℤ))

@[simp] theorem autGroupSpace_ratSpaceEq :
    @DefinabilitySpace.autGroupSpace Language.strictOrder ℚ (strictOrderStructure ℚ)
      ratSpaceEq = ⊤ := by
  rw [ratSpaceEq]
  exact @DefinabilitySpace.autGroupSpace_bot Language.strictOrder ℚ (strictOrderStructure ℚ)

@[simp] theorem autGroupSpace_ratSpaceS :
    @DefinabilitySpace.autGroupSpace Language.strictOrder ℚ (strictOrderStructure ℚ)
      ratSpaceS = autS ℚ := by
  let _ := strictOrderStructure ℚ
  rw [ratSpaceS, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_sepRelSet_iff, mem_autS_iff]
  exact ⟨fun h a b c d ↦ h ![a, b, c, d], fun h x ↦ h (x 0) (x 1) (x 2) (x 3)⟩

@[simp] theorem autGroupSpace_ratSpaceB :
    @DefinabilitySpace.autGroupSpace Language.strictOrder ℚ (strictOrderStructure ℚ)
      ratSpaceB = autB ℚ := by
  let _ := strictOrderStructure ℚ
  rw [ratSpaceB, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_betweenRelSet_iff, mem_autB_iff]
  exact ⟨fun h a b c ↦ h ![a, b, c], fun h x ↦ h (x 0) (x 1) (x 2)⟩

@[simp] theorem autGroupSpace_ratSpaceC :
    @DefinabilitySpace.autGroupSpace Language.strictOrder ℚ (strictOrderStructure ℚ)
      ratSpaceC = autC ℚ := by
  let _ := strictOrderStructure ℚ
  rw [ratSpaceC, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_cycleRelSet_iff, mem_autC_iff]
  exact ⟨fun h a b c ↦ h ![a, b, c], fun h x ↦ h (x 0) (x 1) (x 2)⟩

@[simp] theorem autGroupSpace_ratSpaceOrder :
    @DefinabilitySpace.autGroupSpace Language.strictOrder ℚ (strictOrderStructure ℚ)
      ratSpaceOrder = autOrder ℚ := by
  let _ := strictOrderStructure ℚ
  rw [ratSpaceOrder, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_ltRelSet_iff, mem_autOrder_iff]
  constructor
  · intro h a b hab
    exact (h ![a, b]).mpr hab
  · intro h x
    have hsm : StrictMono g := h
    exact hsm.lt_iff_lt

@[simp] theorem autGroupSpace_qzSpaceCodir1 :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceCodir1 = autCodir1QZ := by
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  rw [qzSpaceCodir1, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_autCodir1QZ_iff]
  constructor
  · intro h a b c d
    have hcomp : g ∘ ![a, b, c, d] = ![g a, g b, g c, g d] := by ext i; fin_cases i <;> rfl
    simpa [hcomp] using h ![a, b, c, d]
  · intro h x
    have hx : ![x 0, x 1, x 2, x 3] = x := by ext i; fin_cases i <;> rfl
    have hgx : ![g (x 0), g (x 1), g (x 2), g (x 3)] = g ∘ x := by ext i; fin_cases i <;> rfl
    simpa [hx, hgx] using h (x 0) (x 1) (x 2) (x 3)

@[simp] theorem autGroupSpace_qzSpaceSucc :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceSucc = autSuccQZ := by
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  rw [qzSpaceSucc, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_succQZSet_iff, mem_autSuccQZ_iff]
  exact ⟨fun h a b ↦ h ![a, b], fun h x ↦ h (x 0) (x 1)⟩

@[simp] theorem autGroupSpace_qzSpaceS :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceS = autS (ℚ ×ₗ ℤ) := by
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  rw [qzSpaceS, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_sepRelSet_iff, mem_autS_iff]
  exact ⟨fun h a b c d ↦ h ![a, b, c, d], fun h x ↦ h (x 0) (x 1) (x 2) (x 3)⟩

@[simp] theorem autGroupSpace_qzSpaceB :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceB = autB (ℚ ×ₗ ℤ) := by
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  rw [qzSpaceB, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_betweenRelSet_iff, mem_autB_iff]
  exact ⟨fun h a b c ↦ h ![a, b, c], fun h x ↦ h (x 0) (x 1) (x 2)⟩

@[simp] theorem autGroupSpace_qzSpaceC :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceC = autC (ℚ ×ₗ ℤ) := by
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  rw [qzSpaceC, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_cycleRelSet_iff, mem_autC_iff]
  exact ⟨fun h a b c ↦ h ![a, b, c], fun h x ↦ h (x 0) (x 1) (x 2)⟩

@[simp] theorem autGroupSpace_qzSpaceOrder :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceOrder = autOrder (ℚ ×ₗ ℤ) := by
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  rw [qzSpaceOrder, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_ltRelSet_iff, mem_autOrder_iff]
  constructor
  · intro h a b hab
    exact (h ![a, b]).mpr hab
  · intro h x
    have hsm : StrictMono g := h
    exact hsm.lt_iff_lt

@[simp] theorem autGroupSpace_qzSpaceNeigh :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceNeigh = autNeighQZ := by
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  rw [qzSpaceNeigh, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_neighQZSet_iff, mem_autNeighQZ_iff]
  exact ⟨fun h a b ↦ h ![a, b], fun h x ↦ h (x 0) (x 1)⟩

@[simp] theorem autGroupSpace_qzSpaceE :
    @DefinabilitySpace.autGroupSpace Language.strictOrder (ℚ ×ₗ ℤ) (strictOrderStructure _)
      qzSpaceE = autE (ℚ ×ₗ ℤ) := by
  let _ := strictOrderStructure (ℚ ×ₗ ℤ)
  rw [qzSpaceE, DefinabilitySpace.autGroupSpace_ofRel]
  ext g
  simp only [mem_relAutSubgroup_iff, mem_equipollenceRelSet_iff, mem_autE_iff]
  exact ⟨fun h a b c d ↦ h ![a, b, c, d], fun h x ↦ h (x 0) (x 1) (x 2) (x 3)⟩

end StrictOrderFormulas

end Papers.arxiv_2411_18181
