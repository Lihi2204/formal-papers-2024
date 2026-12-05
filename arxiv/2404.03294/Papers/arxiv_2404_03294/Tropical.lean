module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Otero Sánchez, Daniel Camazón, Juan
   Antonio López Ramos, "On the solutions of linear systems over additively idempotent
   semirings", arXiv:2404.03294 (v1), https://arxiv.org/abs/2404.03294. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Monoid.TypeTags
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Papers.arxiv_2404_03294.Semirings

import Mathlib.Algebra.Group.InjSurj
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Generalized Tropical Semirings and Linear Systems

This module formalizes the theory of Section 3 of *On the solutions of linear systems over
additively idempotent semirings* (`arXiv:2404.03294v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

It develops generalized tropical semirings and their total induced order, the tropicalization
`Trop(S) = MaxTropical (WithTop S)` of a linearly ordered semigroup, the group-case explicit
maximum `C_i = min_j (y_j a_{i,j}^{-1})` of `W_i` together with the repaired maximal-solution
theorem and corollary under compatibility `∃ X, aiVecMul X A = Y`, the cancellative commutative
semigroup embedding into `TropicalCompletion R` (`Theorem \ref{ThmEmb}`), complete solution-set
characterizations for `XA = Y` and `AX = Y` (`Theorem \ref{ThmChar}`, `Corollary \ref{CorCharSol}`,
`Remark \ref{RCaracterizacion}`), and the `O(nm)` algorithm via `Row(i)` and `Index(j)`.

## Main declarations

- `IsGeneralizedTropical`, `addLinearOrder`, `tropInfty`, `tropCoe`,
  `withTopMaxTropicalAddIdempSemiring`.
- `tropMaxVec`, `mul_addLE_iff_addLE_mul_inv`, `tropMaxVec_isMax_wSet`,
  `mem_wSet_iff_addLE_of_isMax`, `exists_sol_iff_tropMaxVec_sol`,
  `solucion_semianillo_tropical_repaired`, `caracterizacion_maximo_repaired`.
- `nonempty_group_embedding_iff_isCancelMul`, `TropicalFractionGroup`, `TropicalCompletion`,
  `tropicalCompletionMap`, `thm_emb`.
- `thm_char`, `unital_thm_char`, `cor_char_sol`, `cor_char_sol_of_embedding`, `aiMulVec`,
  `r_caracterizacion`, `tropMaxColVec`, `cor_char_sol_mulVec`, `tropQuotMatrix`, `rowMinSet`,
  `colIndexSet`, `solution_iff_le_and_exists_mem_colIndexSet`,
  `exists_sol_iff_forall_colIndexSet_nonempty`, `solveAlgorithmCost_le`,
  `cancellative_system_sol_iff_embedding_sol`.

## Source correspondence

- Source file: `Fuzzy.tex` (Section 3, lines 225–484).
- Generalized tropical semirings and total order (`Fuzzy.tex:229–240`): `IsGeneralizedTropical`,
  `addLE_total`, `addLinearOrder`.
- Tropicalized semiring `Trop(S)` (`Fuzzy.tex:248–262`): `tropInfty`, `tropCoe`,
  `trop_mul_infty`, `infty_mul_trop`, `trop_add_infty`, `infty_add_trop`,
  `withTopMaxTropicalAddIdempSemiring`.
- Repaired group-case maximal solution (`Fuzzy.tex:266–294`): `tropMaxVec`,
  `solucion_semianillo_tropical_repaired`, `caracterizacion_maximo_repaired`.
- Semigroup-to-group embedding and Theorem `\ref{ThmEmb}` (`Fuzzy.tex:298–321`):
  `nonempty_group_embedding_iff_isCancelMul`, `TropicalFractionGroup`, `TropicalCompletion`,
  `thm_emb`.
- Lemma `\ref{CiWi}` (`Fuzzy.tex:329–340`): `mem_wSet_iff_addLE_of_isMax`.
- Complete characterization & `O(nm)` algorithm (`Fuzzy.tex:344–477`): `thm_char`,
  `cor_char_sol`, `r_caracterizacion`, `colIndexSet`,
  `solution_iff_le_and_exists_mem_colIndexSet`, `exists_sol_iff_forall_colIndexSet_nonempty`,
  `solveAlgorithmCost_le`, `cancellative_system_sol_iff_embedding_sol`.
-/

public section

namespace Papers.arxiv_2404_03294

open scoped Matrix

/-! ### Generalized Tropical Semirings and Induced Total Order -/

/-- A generalized tropical semiring satisfies `a + b = a ∨ a + b = b` for all `a, b`. -/
class IsGeneralizedTropical (R : Type*) [Add R] : Prop where
  /-- Binary addition selects either the left or the right summand. -/
  add_eq_left_or_right (a b : R) : a + b = a ∨ a + b = b

section GeneralizedTropicalAPI

/-- Definitional unfolding of `IsGeneralizedTropical`. -/
theorem isGeneralizedTropical_def (R : Type*) [Add R] :
    IsGeneralizedTropical R ↔ ∀ a b : R, a + b = a ∨ a + b = b :=
  ⟨fun h ↦ h.add_eq_left_or_right, fun h ↦ ⟨h⟩⟩

/-- Equational characterization of `IsGeneralizedTropical`. -/
@[simp, grind =]
theorem isGeneralizedTropical_iff (R : Type*) [Add R] :
    IsGeneralizedTropical R ↔ ∀ a b : R, a + b = a ∨ a + b = b :=
  isGeneralizedTropical_def R

/-- Every generalized tropical semiring is additively idempotent. -/
instance instIsAddIdempotentOfIsGeneralizedTropical {R : Type*} [Add R]
    [IsGeneralizedTropical R] : IsAddIdempotent R where
  add_idem a := by
    rcases IsGeneralizedTropical.add_eq_left_or_right a a with h | h <;> exact h

/-- Every `MaxTropical R` over a linear order is a generalized tropical semiring. -/
instance instIsGeneralizedTropicalMaxTropical {R : Type*} [LinearOrder R] :
    IsGeneralizedTropical (MaxTropical R) where
  add_eq_left_or_right a b := by
    rcases le_total b a with h | h
    · exact Or.inl (MaxTropical.add_eq_left h)
    · exact Or.inr (MaxTropical.add_eq_right h)

/-- Every `MinTropical R` over a linear order is a generalized tropical semiring. -/
instance instIsGeneralizedTropicalMinTropical {R : Type*} [LinearOrder R] :
    IsGeneralizedTropical (MinTropical R) where
  add_eq_left_or_right a b := by
    rcases le_total a b with h | h
    · exact Or.inl (MinTropical.add_eq_left h)
    · exact Or.inr (MinTropical.add_eq_right h)

/-- `BoolSemifield` is a generalized tropical semiring. -/
instance instIsGeneralizedTropicalBoolSemifield : IsGeneralizedTropical BoolSemifield where
  add_eq_left_or_right a b := by
    cases a with | mk a =>
    cases b with | mk b =>
    cases a <;> cases b <;> decide

/-- Over any generalized tropical semiring with commutative addition, `addLE` is total. -/
theorem addLE_total {R : Type*} [AddCommMagma R] [IsGeneralizedTropical R] (a b : R) :
    addLE a b ∨ addLE b a := by
  rcases IsGeneralizedTropical.add_eq_left_or_right a b with h | h
  · exact Or.inr (by rw [addLE_iff, add_comm, h])
  · exact Or.inl (by rw [addLE_iff, h])

/-- Total linear order on a generalized tropical semiring with commutative associative addition,
with `≤ := addLE` and `max := (· + ·)` (kept as a `def` rather than a global `instance`). -/
@[instance_reducible]
noncomputable def addLinearOrder (R : Type*) [AddCommSemigroup R] [IsGeneralizedTropical R] :
    LinearOrder R where
  __ := addPartialOrder R
  le_total := addLE_total
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _
  max := (· + ·)
  max_def a b := by
    classical
    change a + b = @ite R (addLE a b) (Classical.propDecidable _) b a
    by_cases h : addLE a b
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), addLE_iff.mp h]
    · have hba : addLE b a := (addLE_total a b).resolve_left h
      rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy h), add_comm, addLE_iff.mp hba]

/-- Characterization of `(addLinearOrder R).le`. -/
theorem addLinearOrder_le {R : Type*} [AddCommSemigroup R] [IsGeneralizedTropical R]
    (a b : R) : (addLinearOrder R).le a b ↔ addLE a b :=
  Iff.rfl

/-- Characterization of `(addLinearOrder R).max`. -/
theorem addLinearOrder_max {R : Type*} [AddCommSemigroup R] [IsGeneralizedTropical R]
    (a b : R) : (addLinearOrder R).max a b = a + b := by
  rfl

/-- Strict order characterization under `addLinearOrder R`. -/
theorem addLinearOrder_lt_iff {R : Type*} [AddCommSemigroup R] [IsGeneralizedTropical R]
    (a b : R) : @LT.lt R (addLinearOrder R).toLT a b ↔ addLE a b ∧ a ≠ b := by
  let _ := addLinearOrder R
  exact lt_iff_le_and_ne

end GeneralizedTropicalAPI

/-! ### Tropicalized Semiring `Trop(S) = MaxTropical (WithTop S)` -/

section Tropicalization

/-- The absorbing infinity element `∞` of `MaxTropical (WithTop S)`. -/
def tropInfty {S : Type*} : MaxTropical (WithTop S) :=
  MaxTropical.trop ⊤

/-- Definitional unfolding of `tropInfty`. -/
theorem tropInfty_def {S : Type*} :
    (tropInfty : MaxTropical (WithTop S)) = MaxTropical.trop ⊤ := by
  rfl

/-- Underlying `WithTop S` value of `tropInfty`. -/
@[simp, grind =]
theorem untrop_tropInfty {S : Type*} :
    MaxTropical.untrop (tropInfty : MaxTropical (WithTop S)) = ⊤ := by
  rw [tropInfty_def, MaxTropical.untrop_trop]

/-- Embedding of `s : S` into `MaxTropical (WithTop S)`. -/
def tropCoe {S : Type*} (s : S) : MaxTropical (WithTop S) :=
  MaxTropical.trop (s : WithTop S)

/-- Definitional unfolding of `tropCoe`. -/
theorem tropCoe_def {S : Type*} (s : S) :
    tropCoe s = MaxTropical.trop (s : WithTop S) := by
  rfl

/-- Underlying `WithTop S` value of `tropCoe s`. -/
@[simp, grind =]
theorem untrop_tropCoe {S : Type*} (s : S) :
    MaxTropical.untrop (tropCoe s) = (s : WithTop S) := by
  rw [tropCoe_def, MaxTropical.untrop_trop]

/-- `tropCoe` is injective. -/
theorem tropCoe_injective {S : Type*} :
    Function.Injective (tropCoe : S → MaxTropical (WithTop S)) :=
  fun _ _ h ↦ WithTop.coe_injective (MaxTropical.trop_injective (by simpa [tropCoe_def] using h))

/-- `tropCoe` preserves multiplication `a + b ↦ tropCoe a * tropCoe b`. -/
@[simp, grind =]
theorem tropCoe_add {S : Type*} [Add S] (a b : S) :
    tropCoe (a + b) = tropCoe a * tropCoe b := by
  rw [tropCoe_def, tropCoe_def, tropCoe_def, WithTop.coe_add, MaxTropical.trop_add]

/-- `tropCoe` preserves `max` as tropical addition. -/
@[simp, grind =]
theorem tropCoe_max {S : Type*} [LinearOrder S] (a b : S) :
    tropCoe (max a b) = tropCoe a + tropCoe b := by
  apply MaxTropical.untrop_injective
  simp

/-- Right multiplicative absorption `a * ∞ = ∞` in `MaxTropical (WithTop S)`. -/
@[simp]
theorem trop_mul_infty {S : Type*} [Add S] (a : MaxTropical (WithTop S)) :
    a * tropInfty = tropInfty := by
  apply MaxTropical.untrop_injective
  simp [WithTop.add_top]

/-- Left multiplicative absorption `∞ * a = ∞` in `MaxTropical (WithTop S)`. -/
@[simp]
theorem infty_mul_trop {S : Type*} [Add S] (a : MaxTropical (WithTop S)) :
    tropInfty * a = tropInfty := by
  apply MaxTropical.untrop_injective
  simp [WithTop.top_add]

/-- Right additive absorption `a + ∞ = ∞` in `MaxTropical (WithTop S)`. -/
@[simp]
theorem trop_add_infty {S : Type*} [LinearOrder S] (a : MaxTropical (WithTop S)) :
    a + tropInfty = tropInfty := by
  apply MaxTropical.untrop_injective
  simp [le_top]

/-- Left additive absorption `∞ + a = ∞` in `MaxTropical (WithTop S)`. -/
@[simp]
theorem infty_add_trop {S : Type*} [LinearOrder S] (a : MaxTropical (WithTop S)) :
    tropInfty + a = tropInfty := by
  apply MaxTropical.untrop_injective
  simp [le_top]

/-- `MaxTropical (WithTop S)` forms a constant-free `AddIdempSemiring` (which also satisfies
`IsGeneralizedTropical` via `instIsGeneralizedTropicalMaxTropical`). -/
@[instance_reducible]
def withTopMaxTropicalAddIdempSemiring (S : Type*) [LinearOrder S] [AddSemigroup S]
    [AddLeftMono S] [AddRightMono S] : AddIdempSemiring (MaxTropical (WithTop S)) :=
  maxTropicalAddIdempSemiring (WithTop S)

/-- Definitional unfolding of `withTopMaxTropicalAddIdempSemiring`. -/
theorem withTopMaxTropicalAddIdempSemiring_def (S : Type*) [LinearOrder S] [AddSemigroup S]
    [AddLeftMono S] [AddRightMono S] :
    withTopMaxTropicalAddIdempSemiring S = maxTropicalAddIdempSemiring (WithTop S) := by
  rfl

end Tropicalization

/-! ### Group-Case Maximal Candidate `tropMaxVec` and Repaired Theorems -/

section GroupCase

/-- Helper turning `[AddCommSemigroup R] [Group R] [LeftDistribClass R] [RightDistribClass R]
[IsGeneralizedTropical R]` into a constant-free `AddIdempSemiring R` without overlapping
typeclasses. -/
@[expose, instance_reducible]
def groupAddIdempSemiring (R : Type*) [AddCommSemigroup R] [Group R] [LeftDistribClass R]
    [RightDistribClass R] [IsGeneralizedTropical R] : AddIdempSemiring R where
  left_distrib := left_distrib
  right_distrib := right_distrib
  add_self := IsAddIdempotent.add_idem

/-- Candidate maximal vector `C_i = min_j (y_j * a_{i,j}⁻¹)` over a generalized tropical semiring
whose multiplicative structure is a group. -/
noncomputable def tropMaxVec {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R)
    (i : ι) : R :=
  @Finset.inf' R κ (@LinearOrder.toLattice R (addLinearOrder R)).toSemilatticeInf Finset.univ
    Finset.univ_nonempty (fun j ↦ Y j * (A i j)⁻¹)

/-- Definitional unfolding of `tropMaxVec`. -/
theorem tropMaxVec_def {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R)
    (i : ι) :
    tropMaxVec A Y i =
      @Finset.inf' R κ (@LinearOrder.toLattice R (addLinearOrder R)).toSemilatticeInf Finset.univ
        Finset.univ_nonempty (fun j ↦ Y j * (A i j)⁻¹) := by
  rfl

/-- Coordinate characterization of `tropMaxVec`. -/
@[simp, grind =]
theorem tropMaxVec_apply {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R)
    (i : ι) :
    tropMaxVec A Y i =
      @Finset.inf' R κ (@LinearOrder.toLattice R (addLinearOrder R)).toSemilatticeInf Finset.univ
        Finset.univ_nonempty (fun j ↦ Y j * (A i j)⁻¹) := by
  rfl

/-- `x ≤ tropMaxVec A Y i` in `addLE` iff `x ≤ Y j * (A i j)⁻¹` for every `j`. -/
theorem addLE_tropMaxVec_iff {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] {A : Matrix ι κ R} {Y : κ → R}
    {i : ι} {x : R} :
    addLE x (tropMaxVec A Y i) ↔ ∀ j, addLE x (Y j * (A i j)⁻¹) := by
  let _ := addLinearOrder R
  rw [tropMaxVec_apply, ← addLinearOrder_le, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, true_implies, addLinearOrder_le]

/-- `tropMaxVec A Y i` lies below every term `Y j * (A i j)⁻¹`. -/
theorem tropMaxVec_le {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R)
    (i : ι) (j : κ) :
    addLE (tropMaxVec A Y i) (Y j * (A i j)⁻¹) :=
  addLE_tropMaxVec_iff.mp (addLE_refl _) j

/-- The minimum `tropMaxVec A Y i` is attained at some column index `j : κ`. -/
theorem exists_eq_tropMaxVec {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R)
    (i : ι) :
    ∃ j : κ, tropMaxVec A Y i = Y j * (A i j)⁻¹ := by
  let _ := addLinearOrder R
  obtain ⟨j, _, hj⟩ := @Finset.exists_mem_eq_sup' Rᵒᵈ κ _ Finset.univ Finset.univ_nonempty
    (fun j ↦ OrderDual.toDual (Y j * (A i j)⁻¹))
  exact ⟨j, congrArg OrderDual.ofDual hj⟩

/-- Non-commutative group cancellation compatibility with `addLE`: `x * a ≤ y ↔ x ≤ y * a⁻¹`. -/
theorem mul_addLE_iff_addLE_mul_inv {R : Type*} [Add R] [Group R] [RightDistribClass R]
    {x a y : R} :
    addLE (x * a) y ↔ addLE x (y * a⁻¹) := by
  constructor
  · intro h
    have h1 : addLE ((x * a) * a⁻¹) (y * a⁻¹) := mul_addLE_mul_right h a⁻¹
    simpa only [mul_inv_cancel_right] using h1
  · intro h
    have h1 : addLE (x * a) ((y * a⁻¹) * a) := mul_addLE_mul_right h a
    simpa only [inv_mul_cancel_right] using h1

/-- Non-commutative left-multiplication cancellation compatibility with `addLE`:
`a * x ≤ y ↔ x ≤ a⁻¹ * y`. -/
theorem mul_addLE_iff_addLE_inv_mul {R : Type*} [Add R] [Group R] [LeftDistribClass R]
    {a x y : R} :
    addLE (a * x) y ↔ addLE x (a⁻¹ * y) := by
  constructor
  · intro h
    have h1 : addLE (a⁻¹ * (a * x)) (a⁻¹ * y) := mul_addLE_mul_left a⁻¹ h
    simpa only [inv_mul_cancel_left] using h1
  · intro h
    have h1 : addLE (a * x) (a * (a⁻¹ * y)) := mul_addLE_mul_left a h
    simpa only [mul_inv_cancel_left] using h1

/-- Membership in `wSet A Y i` is equivalent to `addLE x (tropMaxVec A Y i)`. -/
theorem mem_wSet_iff_addLE_tropMaxVec {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [RightDistribClass R] [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ]
    {A : Matrix ι κ R} {Y : κ → R} {i : ι} {x : R} :
    x ∈ wSet A Y i ↔ addLE x (tropMaxVec A Y i) := by
  rw [mem_wSet_iff_forall, addLE_tropMaxVec_iff]
  exact forall_congr' fun j ↦ mul_addLE_iff_addLE_mul_inv

/-- `tropMaxVec A Y i` is the unique maximum of `wSet A Y i` in `addLE`. -/
theorem tropMaxVec_isMax_wSet {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [RightDistribClass R] [IsGeneralizedTropical R] [Fintype κ] [Nonempty κ]
    (A : Matrix ι κ R) (Y : κ → R) (i : ι) :
    tropMaxVec A Y i ∈ wSet A Y i ∧ ∀ x ∈ wSet A Y i, addLE x (tropMaxVec A Y i) :=
  ⟨mem_wSet_iff_addLE_tropMaxVec.mpr (addLE_refl _),
   fun _ hx ↦ mem_wSet_iff_addLE_tropMaxVec.mp hx⟩

/-- **Lemma `\ref{CiWi}`**: over any additively idempotent semiring, if `C` is the maximum of
`wSet A Y i`, then `x ∈ wSet A Y i ↔ addLE x C`. -/
theorem mem_wSet_iff_addLE_of_isMax {ι κ R : Type*} [AddCommSemigroup R] [Mul R]
    [RightDistribClass R] {A : Matrix ι κ R} {Y : κ → R} {i : ι} {C : R}
    (hC : C ∈ wSet A Y i ∧ ∀ z ∈ wSet A Y i, addLE z C) {x : R} :
    x ∈ wSet A Y i ↔ addLE x C := by
  refine ⟨fun hx ↦ hC.2 x hx, fun hle ↦ ?_⟩
  rw [mem_wSet_iff_forall]
  intro j
  have hxj : addLE (x * A i j) (C * A i j) := mul_addLE_mul_right hle (A i j)
  have hCj : addLE (C * A i j) (Y j) := mem_wSet_iff_forall.mp hC.1 j
  exact addLE_trans hxj hCj

/-- `tropMaxVec A Y` always satisfies `vecLE (aiVecMul (tropMaxVec A Y) A) Y`. -/
theorem aiVecMul_tropMaxVec_le {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [LeftDistribClass R] [RightDistribClass R] [IsGeneralizedTropical R]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R) :
    vecLE (@aiVecMul ι κ R (groupAddIdempSemiring R) _ _ (tropMaxVec A Y) A) Y := by
  let _ := groupAddIdempSemiring R
  intro j
  rw [addLE_iff_natLE, aiVecMul_apply]
  refine (AddIdempSemiring.finsetSum_natLE_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
  exact mem_wSet_iff_forall.mp (tropMaxVec_isMax_wSet A Y i).1 j

/-- Every solution `X` of `aiVecMul X A = Y` lies componentwise below `tropMaxVec A Y`. -/
theorem le_tropMaxVec_of_sol {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [LeftDistribClass R] [RightDistribClass R] [IsGeneralizedTropical R]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ]
    {A : Matrix ι κ R} {Y : κ → R} {X : ι → R}
    (hX : @aiVecMul ι κ R (groupAddIdempSemiring R) _ _ X A = Y) :
    vecLE X (tropMaxVec A Y) := by
  let _ := groupAddIdempSemiring R
  intro i
  exact (tropMaxVec_isMax_wSet A Y i).2 (X i) (sol_mem_wSet hX i)

/-- Compatibility criterion: `aiVecMul X A = Y` has a solution iff `tropMaxVec A Y` is one. -/
theorem exists_sol_iff_tropMaxVec_sol {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [LeftDistribClass R] [RightDistribClass R] [IsGeneralizedTropical R]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R) :
    (∃ X : ι → R, @aiVecMul ι κ R (groupAddIdempSemiring R) _ _ X A = Y) ↔
      @aiVecMul ι κ R (groupAddIdempSemiring R) _ _ (tropMaxVec A Y) A = Y := by
  let _ := groupAddIdempSemiring R
  refine ⟨fun hsol ↦ ?_, fun h ↦ ⟨tropMaxVec A Y, h⟩⟩
  rcases hsol with ⟨X, hX⟩
  have hlower : vecLE Y (aiVecMul (tropMaxVec A Y) A) := by
    simpa only [hX] using aiVecMul_mono_left (le_tropMaxVec_of_sol hX) A
  exact vecLE_antisymm (aiVecMul_tropMaxVec_le A Y) hlower

/-- **Repaired Theorem `\ref{solucionSemianilloTropical}`**: over a generalized tropical semiring
whose multiplicative part is a group, if `aiVecMul X A = Y` admits a solution, then
`tropMaxVec A Y` is its maximal solution. -/
theorem solucion_semianillo_tropical_repaired {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [LeftDistribClass R] [RightDistribClass R] [IsGeneralizedTropical R]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R)
    (hsol : ∃ X : ι → R, @aiVecMul ι κ R (groupAddIdempSemiring R) _ _ X A = Y) :
    @IsMaximalSolution ι κ R (groupAddIdempSemiring R) _ _ A Y (tropMaxVec A Y) := by
  let _ := groupAddIdempSemiring R
  exact solucion_sistema_general (fun i ↦ tropMaxVec_isMax_wSet A Y i) hsol

/-- **Repaired Corollary `\ref{caracterizacionMaximo}`**: over a generalized tropical semiring
whose multiplicative part is a group, if `aiVecMul X A = Y` is compatible, then
`(M_1, ..., M_n)` with `M_i = min_j (y_j a_{i,j}⁻¹)` solves `XA = Y` and is its maximal
solution. -/
theorem caracterizacion_maximo_repaired {ι κ R : Type*} [AddCommSemigroup R] [Group R]
    [LeftDistribClass R] [RightDistribClass R] [IsGeneralizedTropical R]
    [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] (A : Matrix ι κ R) (Y : κ → R)
    (hsol : ∃ X : ι → R, @aiVecMul ι κ R (groupAddIdempSemiring R) _ _ X A = Y) :
    @aiVecMul ι κ R (groupAddIdempSemiring R) _ _ (tropMaxVec A Y) A = Y ∧
      @IsMaximalSolution ι κ R (groupAddIdempSemiring R) _ _ A Y (tropMaxVec A Y) :=
  ⟨(exists_sol_iff_tropMaxVec_sol A Y).mp hsol, solucion_semianillo_tropical_repaired A Y hsol⟩

end GroupCase

/-! ### Commutative Semigroup Embedding and Theorem `\ref{ThmEmb}` -/

universe u

section SemigroupEmbedding

private def cancelFracSetoid (R : Type u) [CommSemigroup R] [IsCancelMul R] : Setoid (R × R) where
  r p q := p.1 * q.2 = q.1 * p.2
  iseqv :=
    ⟨fun _ ↦ rfl,
     fun h ↦ h.symm,
     fun {p q r} hpq hqr ↦ by
       apply mul_left_cancel (a := q.2)
       calc
         q.2 * (p.1 * r.2) = (p.1 * q.2) * r.2 := by rw [← mul_assoc, mul_comm q.2 p.1]
         _ = (q.1 * p.2) * r.2 := by rw [hpq]
         _ = (q.1 * r.2) * p.2 := by rw [mul_assoc, mul_comm p.2 r.2, ← mul_assoc]
         _ = (r.1 * q.2) * p.2 := by rw [hqr]
         _ = q.2 * (r.1 * p.2) := by rw [← mul_assoc, mul_comm q.2 r.1, mul_assoc, mul_comm q.2]⟩

private abbrev CancelFracCore (R : Type u) [CommSemigroup R] [IsCancelMul R] : Type u :=
  Quotient (cancelFracSetoid R)

section CancelFracCoreAPI

variable {R : Type u} [CommSemigroup R] [IsCancelMul R]

private def cancelFracMk (a b : R) : CancelFracCore R :=
  Quotient.mk (cancelFracSetoid R) (a, b)

private theorem cancelFracMk_eq_iff {a b c d : R} :
    cancelFracMk a b = cancelFracMk c d ↔ a * d = c * b :=
  Quotient.eq (r := cancelFracSetoid R)

private noncomputable def cancelFracOne [Nonempty R] : CancelFracCore R :=
  cancelFracMk (Classical.arbitrary R) (Classical.arbitrary R)

private theorem cancelFracOne_eq {a : R} :
    let _ : Nonempty R := ⟨a⟩
    cancelFracOne (R := R) = cancelFracMk a a := by
  let _ : Nonempty R := ⟨a⟩
  change cancelFracMk (Classical.arbitrary R) (Classical.arbitrary R) = cancelFracMk a a
  rw [cancelFracMk_eq_iff, mul_comm]

private def cancelFracMul : CancelFracCore R → CancelFracCore R → CancelFracCore R :=
  Quotient.lift₂ (fun p q ↦ cancelFracMk (p.1 * q.1) (p.2 * q.2)) fun p₁ p₂ q₁ q₂ h₁ h₂ ↦ by
    apply Quotient.sound
    change (p₁.1 * p₂.1) * (q₁.2 * q₂.2) = (q₁.1 * q₂.1) * (p₁.2 * p₂.2)
    have h₁' : p₁.1 * q₁.2 = q₁.1 * p₁.2 := h₁
    have h₂' : p₂.1 * q₂.2 = q₂.1 * p₂.2 := h₂
    calc
      (p₁.1 * p₂.1) * (q₁.2 * q₂.2)
        = (p₁.1 * q₁.2) * (p₂.1 * q₂.2) := by simp only [mul_left_comm, mul_comm]
      _ = (q₁.1 * p₁.2) * (q₂.1 * p₂.2) := by rw [h₁', h₂']
      _ = (q₁.1 * q₂.1) * (p₁.2 * p₂.2) := by simp only [mul_left_comm, mul_comm]

private def cancelFracInv : CancelFracCore R → CancelFracCore R :=
  Quotient.lift (fun p ↦ cancelFracMk p.2 p.1) fun p q h ↦ by
    apply Quotient.sound
    change p.2 * q.1 = q.2 * p.1
    have h' : p.1 * q.2 = q.1 * p.2 := h
    rw [mul_comm p.2 q.1, mul_comm q.2 p.1, h'.symm]

private theorem cancelFracMk_mul (a b c d : R) :
    cancelFracMul (cancelFracMk a b) (cancelFracMk c d) = cancelFracMk (a * c) (b * d) :=
  rfl

private theorem cancelFracMk_inv (a b : R) :
    cancelFracInv (cancelFracMk a b) = cancelFracMk b a :=
  rfl

private noncomputable instance cancelFracCoreCommGroup [Nonempty R] :
    CommGroup (CancelFracCore R) where
  mul := cancelFracMul
  mul_assoc x y z := by
    induction x using Quotient.ind with | _ x =>
    induction y using Quotient.ind with | _ y =>
    induction z using Quotient.ind with | _ z =>
    change cancelFracMul (cancelFracMul (cancelFracMk x.1 x.2) (cancelFracMk y.1 y.2))
      (cancelFracMk z.1 z.2) =
      cancelFracMul (cancelFracMk x.1 x.2)
        (cancelFracMul (cancelFracMk y.1 y.2) (cancelFracMk z.1 z.2))
    simp only [cancelFracMk_mul, mul_assoc]
  one := cancelFracOne
  one_mul x := by
    induction x using Quotient.ind with | _ x =>
    change cancelFracMul cancelFracOne (cancelFracMk x.1 x.2) = cancelFracMk x.1 x.2
    rw [cancelFracOne_eq (a := x.1), cancelFracMk_mul, cancelFracMk_eq_iff]
    simp only [mul_left_comm, mul_comm]
  mul_one x := by
    induction x using Quotient.ind with | _ x =>
    change cancelFracMul (cancelFracMk x.1 x.2) cancelFracOne = cancelFracMk x.1 x.2
    rw [cancelFracOne_eq (a := x.1), cancelFracMk_mul, cancelFracMk_eq_iff]
    simp only [mul_left_comm, mul_comm]
  mul_comm x y := by
    induction x using Quotient.ind with | _ x =>
    induction y using Quotient.ind with | _ y =>
    change cancelFracMul (cancelFracMk x.1 x.2) (cancelFracMk y.1 y.2) =
      cancelFracMul (cancelFracMk y.1 y.2) (cancelFracMk x.1 x.2)
    simp only [cancelFracMk_mul, mul_comm]
  inv := cancelFracInv
  inv_mul_cancel x := by
    induction x using Quotient.ind with | _ x =>
    change cancelFracMul (cancelFracInv (cancelFracMk x.1 x.2)) (cancelFracMk x.1 x.2) =
      cancelFracOne
    rw [cancelFracMk_inv, cancelFracMk_mul, cancelFracOne_eq (a := x.1), cancelFracMk_eq_iff]
    simp only [mul_comm]

private noncomputable def cancelFracCoreOf [Nonempty R] : R →ₙ* CancelFracCore R where
  toFun a := cancelFracMk (a * a) a
  map_mul' a b := by
    change cancelFracMk ((a * b) * (a * b)) (a * b) =
      cancelFracMul (cancelFracMk (a * a) a) (cancelFracMk (b * b) b)
    rw [cancelFracMk_mul, cancelFracMk_eq_iff]
    simp only [mul_left_comm, mul_comm]

private theorem cancelFracCoreOf_injective [Nonempty R] :
    Function.Injective (cancelFracCoreOf (R := R)) := by
  intro a b h
  change cancelFracMk (a * a) a = cancelFracMk (b * b) b at h
  rw [cancelFracMk_eq_iff] at h
  have h' : (a * b) * a = (a * b) * b := by
    calc
      (a * b) * a = (a * a) * b := by simp only [mul_left_comm, mul_comm]
      _ = (b * b) * a := h
      _ = (a * b) * b := by simp only [mul_left_comm, mul_comm]
  exact mul_left_cancel h'

end CancelFracCoreAPI

/-- A commutative semigroup `M` embeds into a commutative group if and only if `M` is
cancellative (`Fuzzy.tex:298–300`). -/
theorem nonempty_group_embedding_iff_isCancelMul {M : Type u} [CommSemigroup M] :
    Nonempty (Σ (G : Type u) (_ : CommGroup G), { f : M →ₙ* G // Function.Injective f }) ↔
      IsCancelMul M := by
  constructor
  · rintro ⟨G, _, f, hf⟩
    exact @Function.Injective.isCancelMul M G _ _ inferInstance f hf (fun x y ↦ f.map_mul x y)
  · intro _
    rcases isEmpty_or_nonempty M with hEmpty | hNe
    · exact ⟨PUnit, inferInstance, ⟨fun a ↦ hEmpty.elim a, fun a _ ↦ hEmpty.elim a⟩,
        fun a ↦ hEmpty.elim a⟩
    · exact ⟨CancelFracCore M, cancelFracCoreCommGroup, cancelFracCoreOf,
        cancelFracCoreOf_injective⟩

/-- Equivalence relation on `Option (R × R)` for the formal fraction group `Q(R)`:
`none` represents the formal identity `1` (the sole element when `R` is empty), and
`some (a, b)` represents `a / b`, identified via `∃ e, e * (a * d) = e * (c * b)`
(equivalently `a * d = c * b` when `[IsCancelMul R]`), with `none ~ some (a, b)` iff
`∃ e, e * a = e * b`. -/
def fracOptRel {R : Type u} [CommSemigroup R] :
    Option (R × R) → Option (R × R) → Prop
  | none, none => True
  | none, some q => ∃ e : R, e * q.1 = e * q.2
  | some p, none => ∃ e : R, e * p.1 = e * p.2
  | some p, some q => ∃ e : R, e * (p.1 * q.2) = e * (q.1 * p.2)

private theorem fracOptRel_refl {R : Type u} [CommSemigroup R] (x : Option (R × R)) :
    fracOptRel x x := by
  cases x with
  | none => trivial
  | some p => exact ⟨p.1, rfl⟩

private theorem fracOptRel_symm {R : Type u} [CommSemigroup R] {x y : Option (R × R)}
    (h : fracOptRel x y) : fracOptRel y x := by
  cases x <;> cases y <;> simp only [fracOptRel] at h ⊢
  · exact h
  · exact h
  · rcases h with ⟨e, he⟩; exact ⟨e, he.symm⟩

private theorem fracOptRel_trans {R : Type u} [CommSemigroup R] {x y z : Option (R × R)}
    (hxy : fracOptRel x y) (hyz : fracOptRel y z) : fracOptRel x z := by
  cases x with
  | none =>
    cases y with
    | none => exact hyz
    | some p =>
      cases z with
      | none => trivial
      | some q =>
        rcases hxy with ⟨e₁, h₁⟩
        rcases hyz with ⟨e₂, h₂⟩
        refine ⟨e₁ * e₂ * p.2, ?_⟩
        calc
          (e₁ * e₂ * p.2) * q.1 = e₁ * (e₂ * (p.2 * q.1)) := by
            simp only [mul_left_comm, mul_comm]
          _ = e₁ * (e₂ * (q.2 * p.1)) := by
            rw [mul_comm p.2 q.1, mul_comm q.2 p.1, h₂.symm]
          _ = e₂ * ((e₁ * p.1) * q.2) := by
            simp only [mul_left_comm, mul_comm]
          _ = e₂ * ((e₁ * p.2) * q.2) := by rw [h₁]
          _ = (e₁ * e₂ * p.2) * q.2 := by
            simp only [mul_left_comm, mul_comm]
  | some p =>
    cases y with
    | none =>
      cases z with
      | none => exact hxy
      | some q =>
        rcases hxy with ⟨e₁, h₁⟩
        rcases hyz with ⟨e₂, h₂⟩
        refine ⟨e₁ * e₂, ?_⟩
        calc
          (e₁ * e₂) * (p.1 * q.2) = (e₁ * p.1) * (e₂ * q.2) := by
            simp only [mul_left_comm, mul_comm]
          _ = (e₁ * p.2) * (e₂ * q.1) := by rw [h₁, h₂.symm]
          _ = (e₁ * e₂) * (q.1 * p.2) := by
            simp only [mul_left_comm, mul_comm]
    | some r =>
      cases z with
      | none =>
        rcases hxy with ⟨e₁, h₁⟩
        rcases hyz with ⟨e₂, h₂⟩
        refine ⟨e₁ * e₂ * r.2, ?_⟩
        calc
          (e₁ * e₂ * r.2) * p.1 = e₂ * (e₁ * (p.1 * r.2)) := by
            simp only [mul_left_comm, mul_comm]
          _ = e₂ * (e₁ * (r.1 * p.2)) := by rw [h₁]
          _ = e₁ * ((e₂ * r.1) * p.2) := by
            simp only [mul_left_comm, mul_comm]
          _ = e₁ * ((e₂ * r.2) * p.2) := by rw [h₂]
          _ = (e₁ * e₂ * r.2) * p.2 := by
            simp only [mul_left_comm, mul_comm]
      | some q =>
        rcases hxy with ⟨e₁, h₁⟩
        rcases hyz with ⟨e₂, h₂⟩
        refine ⟨e₁ * e₂ * r.2, ?_⟩
        calc
          (e₁ * e₂ * r.2) * (p.1 * q.2) = e₂ * ((e₁ * (p.1 * r.2)) * q.2) := by
            simp only [mul_left_comm, mul_comm]
          _ = e₂ * ((e₁ * (r.1 * p.2)) * q.2) := by rw [h₁]
          _ = e₁ * ((e₂ * (r.1 * q.2)) * p.2) := by
            simp only [mul_left_comm, mul_comm]
          _ = e₁ * ((e₂ * (q.1 * r.2)) * p.2) := by rw [h₂]
          _ = (e₁ * e₂ * r.2) * (q.1 * p.2) := by
            simp only [mul_left_comm, mul_comm]

/-- Setoid on `Option (R × R)` induced by `fracOptRel`. -/
def fracSetoid (R : Type u) [CommSemigroup R] : Setoid (Option (R × R)) where
  r := fracOptRel
  iseqv := ⟨fracOptRel_refl, fracOptRel_symm, fracOptRel_trans⟩

/-- Formal fraction group `Q(R)` of a commutative semigroup `R` (identifying `(a, b) ~ (c, d)`
when `a * d = c * b` under cancellation, with `1` adjoined uniformly across empty/nonempty `R`). -/
@[ext]
structure TropicalFractionGroup (R : Type u) [CommSemigroup R] where
  /-- Underlying quotient element in `Quotient (fracSetoid R)`. -/
  val : Quotient (fracSetoid R)

section TropicalFractionGroupAPI

variable {R : Type u} [CommSemigroup R]

/-- Formal fraction `a / b` in `TropicalFractionGroup R`. -/
def TropicalFractionGroup.frac (a b : R) : TropicalFractionGroup R :=
  ⟨Quotient.mk (fracSetoid R) (some (a, b))⟩

/-- Definitional unfolding of `TropicalFractionGroup.frac`. -/
theorem TropicalFractionGroup.frac_def (a b : R) :
    TropicalFractionGroup.frac a b = ⟨Quotient.mk (fracSetoid R) (some (a, b))⟩ := by
  rfl

/-- Canonical embedding `a ↦ (a * a) / a` of `R` into `TropicalFractionGroup R`. -/
def TropicalFractionGroup.of (a : R) : TropicalFractionGroup R :=
  TropicalFractionGroup.frac (a * a) a

/-- Definitional unfolding of `TropicalFractionGroup.of`. -/
theorem TropicalFractionGroup.of_def (a : R) :
    TropicalFractionGroup.of a = TropicalFractionGroup.frac (a * a) a := by
  rfl

/-- Raw multiplication on `Option (R × R)` representatives for `TropicalFractionGroup R`. -/
def fracOptMul : Option (R × R) → Option (R × R) → Option (R × R)
  | none, y => y
  | x, none => x
  | some p, some q => some (p.1 * q.1, p.2 * q.2)

/-- Raw inversion on `Option (R × R)` representatives for `TropicalFractionGroup R`. -/
def fracOptInv : Option (R × R) → Option (R × R)
  | none => none
  | some p => some (p.2, p.1)

/-- Congruence of `fracOptMul` with respect to `fracOptRel`. -/
theorem fracOptMul_respects {x₁ x₂ y₁ y₂ : Option (R × R)}
    (hx : fracOptRel x₁ x₂) (hy : fracOptRel y₁ y₂) :
    fracOptRel (fracOptMul x₁ y₁) (fracOptMul x₂ y₂) := by
  have hleft : ∀ (p : R × R) (a b : Option (R × R)), fracOptRel a b →
      fracOptRel (fracOptMul (some p) a) (fracOptMul (some p) b) := by
    intro p a b hab
    cases a with
    | none =>
      cases b with
      | none => exact fracOptRel_refl _
      | some q =>
        rcases hab with ⟨e, he⟩
        refine ⟨e, ?_⟩
        change e * (p.1 * (p.2 * q.2)) = e * ((p.1 * q.1) * p.2)
        calc
          e * (p.1 * (p.2 * q.2)) = (p.1 * p.2) * (e * q.2) := by
            simp only [mul_left_comm, mul_comm]
          _ = (p.1 * p.2) * (e * q.1) := by rw [he]
          _ = e * ((p.1 * q.1) * p.2) := by simp only [mul_left_comm, mul_comm]
    | some q =>
      cases b with
      | none =>
        rcases hab with ⟨e, he⟩
        refine ⟨e, ?_⟩
        change e * ((p.1 * q.1) * p.2) = e * (p.1 * (p.2 * q.2))
        calc
          e * ((p.1 * q.1) * p.2) = (p.1 * p.2) * (e * q.1) := by
            simp only [mul_left_comm, mul_comm]
          _ = (p.1 * p.2) * (e * q.2) := by rw [he]
          _ = e * (p.1 * (p.2 * q.2)) := by simp only [mul_left_comm, mul_comm]
      | some r =>
        rcases hab with ⟨e, he⟩
        refine ⟨e, ?_⟩
        change e * ((p.1 * q.1) * (p.2 * r.2)) = e * ((p.1 * r.1) * (p.2 * q.2))
        have h' : e * (q.1 * r.2) = e * (r.1 * q.2) := he
        calc
          e * ((p.1 * q.1) * (p.2 * r.2)) = (p.1 * p.2) * (e * (q.1 * r.2)) := by
            simp only [mul_left_comm, mul_comm]
          _ = (p.1 * p.2) * (e * (r.1 * q.2)) := by rw [h']
          _ = e * ((p.1 * r.1) * (p.2 * q.2)) := by
            simp only [mul_left_comm, mul_comm]
  have hcomm : ∀ a b : Option (R × R), fracOptMul a b = fracOptMul b a := by
    intro a b
    cases a <;> cases b <;> simp [fracOptMul, mul_comm]
  have h1 : fracOptRel (fracOptMul x₁ y₁) (fracOptMul x₁ y₂) := by
    cases x₁ with
    | none => simpa [fracOptMul] using hy
    | some p => exact hleft p y₁ y₂ hy
  have h2 : fracOptRel (fracOptMul x₁ y₂) (fracOptMul x₂ y₂) := by
    rw [hcomm x₁ y₂, hcomm x₂ y₂]
    cases y₂ with
    | none => simpa [fracOptMul] using hx
    | some p => exact hleft p x₁ x₂ hx
  exact fracOptRel_trans h1 h2

/-- Congruence of `fracOptInv` with respect to `fracOptRel`. -/
theorem fracOptInv_respects {x y : Option (R × R)} (h : fracOptRel x y) :
    fracOptRel (fracOptInv x) (fracOptInv y) := by
  cases x <;> cases y <;> simp only [fracOptInv, fracOptRel] at h ⊢
  · rcases h with ⟨e, he⟩; exact ⟨e, he.symm⟩
  · rcases h with ⟨e, he⟩; exact ⟨e, he.symm⟩
  · rcases h with ⟨e, he⟩
    refine ⟨e, ?_⟩
    simpa only [mul_comm] using he.symm

private theorem fracOptRel_mul_self (x : Option (R × R)) :
    fracOptRel (fracOptMul (fracOptInv x) x) none := by
  cases x with
  | none => trivial
  | some p => exact ⟨p.1, by simp [mul_comm]⟩

/-- Commutative group structure on `TropicalFractionGroup R`. -/
instance TropicalFractionGroup.instCommGroup : CommGroup (TropicalFractionGroup R) where
  one := ⟨Quotient.mk (fracSetoid R) none⟩
  mul x y := ⟨Quotient.liftOn₂ x.val y.val (fun a b ↦ Quotient.mk (fracSetoid R) (fracOptMul a b))
    (fun _ _ _ _ ha hb ↦ by
      change fracOptRel _ _ at ha hb
      exact Quotient.sound (fracOptMul_respects ha hb))⟩
  inv x := ⟨Quotient.liftOn x.val (fun a ↦ Quotient.mk (fracSetoid R) (fracOptInv a))
    (fun _ _ h ↦ by
      change fracOptRel _ _ at h
      exact Quotient.sound (fracOptInv_respects h))⟩
  mul_assoc x y z := by
    ext1
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩; rcases z with ⟨qz⟩
    induction qx using Quotient.ind with | _ a =>
    induction qy using Quotient.ind with | _ b =>
    induction qz using Quotient.ind with | _ c =>
    apply Quotient.sound
    cases a <;> cases b <;> cases c <;> simp only [fracOptMul, mul_assoc] <;>
      exact fracOptRel_refl _
  one_mul x := by
    ext1
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with | _ a =>
    apply Quotient.sound
    exact fracOptRel_refl _
  mul_one x := by
    ext1
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with | _ a =>
    apply Quotient.sound
    cases a <;> exact fracOptRel_refl _
  mul_comm x y := by
    ext1
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
    induction qx using Quotient.ind with | _ a =>
    induction qy using Quotient.ind with | _ b =>
    apply Quotient.sound
    cases a <;> cases b <;> simp only [fracOptMul, mul_comm] <;> exact fracOptRel_refl _
  inv_mul_cancel x := by
    ext1
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with | _ a =>
    apply Quotient.sound
    exact fracOptRel_mul_self a

/-- Definitional unfolding of `1 : TropicalFractionGroup R`. -/
theorem TropicalFractionGroup.one_def :
    (1 : TropicalFractionGroup R) = ⟨Quotient.mk (fracSetoid R) none⟩ := by
  rfl

/-- Multiplication of formal fractions `frac a b * frac c d = frac (a * c) (b * d)`. -/
@[simp, grind =]
theorem TropicalFractionGroup.frac_mul_frac (a b c d : R) :
    TropicalFractionGroup.frac a b * TropicalFractionGroup.frac c d =
      TropicalFractionGroup.frac (a * c) (b * d) := by
  rfl

/-- Inverse of a formal fraction `(frac a b)⁻¹ = frac b a`. -/
@[simp, grind =]
theorem TropicalFractionGroup.frac_inv (a b : R) :
    (TropicalFractionGroup.frac a b)⁻¹ = TropicalFractionGroup.frac b a := by
  rfl

/-- Diagonal formal fraction `frac a a` equals `1`. -/
@[simp, grind =]
theorem TropicalFractionGroup.frac_self (a : R) :
    TropicalFractionGroup.frac a a = 1 := by
  ext1
  exact Quotient.sound ⟨a, rfl⟩

/-- Equality of formal fractions under multiplicative cancellation:
`frac a b = frac c d ↔ a * d = c * b`. -/
@[simp, grind =]
theorem TropicalFractionGroup.frac_eq_iff [IsCancelMul R] {a b c d : R} :
    TropicalFractionGroup.frac a b = TropicalFractionGroup.frac c d ↔ a * d = c * b := by
  rw [TropicalFractionGroup.frac_def, TropicalFractionGroup.frac_def, TropicalFractionGroup.ext_iff,
    Quotient.eq (r := fracSetoid R)]
  exact ⟨fun ⟨e, he⟩ ↦ mul_left_cancel he, fun h ↦ ⟨a, by rw [h]⟩⟩

/-- `TropicalFractionGroup.of` preserves multiplication. -/
theorem TropicalFractionGroup.of_mul (a b : R) :
    TropicalFractionGroup.of (a * b) =
      TropicalFractionGroup.of a * TropicalFractionGroup.of b := by
  rw [TropicalFractionGroup.of_def, TropicalFractionGroup.of_def, TropicalFractionGroup.of_def,
    TropicalFractionGroup.frac_mul_frac]
  ext1
  apply Quotient.sound
  refine ⟨a, ?_⟩
  change a * (((a * b) * (a * b)) * (a * b)) = a * (((a * a) * (b * b)) * (a * b))
  simp only [mul_left_comm, mul_comm]

/-- `TropicalFractionGroup.of` is injective when `R` is cancellative. -/
theorem TropicalFractionGroup.of_injective [IsCancelMul R] :
    Function.Injective (TropicalFractionGroup.of : R → TropicalFractionGroup R) := by
  intro a b h
  rw [TropicalFractionGroup.of_def, TropicalFractionGroup.of_def,
    TropicalFractionGroup.frac_eq_iff] at h
  have h' : (a * b) * a = (a * b) * b := by
    calc
      (a * b) * a = (a * a) * b := by simp only [mul_left_comm, mul_comm]
      _ = (b * b) * a := h
      _ = (a * b) * b := by simp only [mul_left_comm, mul_comm]
  exact mul_left_cancel h'

/-- Every formal fraction factors as `of a * (of b)⁻¹`. -/
theorem TropicalFractionGroup.of_mul_frac (a b : R) :
    TropicalFractionGroup.of a * (TropicalFractionGroup.of b)⁻¹ =
      TropicalFractionGroup.frac a b := by
  rw [TropicalFractionGroup.of_def, TropicalFractionGroup.of_def, TropicalFractionGroup.frac_inv,
    TropicalFractionGroup.frac_mul_frac]
  ext1
  apply Quotient.sound
  refine ⟨a, ?_⟩
  simp only [mul_left_comm, mul_comm]

/-- Any element of `TropicalFractionGroup R` is either `1` (the sole element if `R` is empty) or
`TropicalFractionGroup.frac a b`. -/
theorem TropicalFractionGroup.eq_one_or_frac (x : TropicalFractionGroup R) :
    x = 1 ∨ ∃ a b : R, x = TropicalFractionGroup.frac a b := by
  rcases x with ⟨qx⟩
  induction qx using Quotient.ind with | _ opt =>
  cases opt with
  | none => exact Or.inl rfl
  | some p => exact Or.inr ⟨p.1, p.2, rfl⟩

/-- When `R` is nonempty, every element of `TropicalFractionGroup R` has the form `frac a b`. -/
theorem TropicalFractionGroup.exists_frac [Nonempty R] (x : TropicalFractionGroup R) :
    ∃ a b : R, x = TropicalFractionGroup.frac a b := by
  rcases x.eq_one_or_frac with rfl | h
  · obtain ⟨a⟩ := ‹Nonempty R›
    exact ⟨a, a, (TropicalFractionGroup.frac_self a).symm⟩
  · exact h

section OrderedFractionGroup

/-- Raw preorder on `Option (R × R)` representatives for `TropicalFractionGroup R`. -/
def fracOptLE [Add R] : Option (R × R) → Option (R × R) → Prop
  | none, none => True
  | none, some q => addLE q.2 q.1
  | some p, none => addLE p.1 p.2
  | some p, some q => addLE (p.1 * q.2) (q.1 * p.2)

private theorem fracOptLE_refl [Add R] [IsAddIdempotent R]
    (x : Option (R × R)) : fracOptLE x x := by
  cases x with
  | none => trivial
  | some p => exact addLE_refl _

private theorem fracOptLE_inv_iff [Add R] (a b : Option (R × R)) :
    fracOptLE (fracOptInv b) (fracOptInv a) ↔ fracOptLE a b := by
  cases a <;> cases b <;> simp only [fracOptInv, fracOptLE]
  simp only [mul_comm]

private theorem fracOptLE_antisymm [AddCommMagma R] {x y : Option (R × R)}
    (hxy : fracOptLE x y) (hyx : fracOptLE y x) : fracOptRel x y := by
  cases x with
  | none =>
    cases y with
    | none => trivial
    | some q => exact ⟨q.1, congrArg (q.1 * ·) (addLE_antisymm hyx hxy)⟩
  | some p =>
    cases y with
    | none => exact ⟨p.1, congrArg (p.1 * ·) (addLE_antisymm hxy hyx)⟩
    | some q => exact ⟨p.1, congrArg (p.1 * ·) (addLE_antisymm hxy hyx)⟩

private theorem fracOptLE_total [AddCommMagma R] [IsGeneralizedTropical R]
    (x y : Option (R × R)) : fracOptLE x y ∨ fracOptLE y x := by
  cases x with
  | none =>
    cases y with
    | none => exact Or.inl trivial
    | some q => exact (addLE_total q.1 q.2).symm
  | some p =>
    cases y with
    | none => exact addLE_total p.1 p.2
    | some q => exact addLE_total (p.1 * q.2) (q.1 * p.2)

section OrderedFractionOrder

variable [AddCommSemigroup R] [RightDistribClass R] [IsCancelMul R]

private theorem addLE_mul_cancel_right {a b c : R} : addLE (a * c) (b * c) ↔ addLE a b := by
  rw [addLE_iff, ← right_distrib, addLE_iff]
  exact ⟨fun h ↦ mul_right_cancel h, fun h ↦ by rw [h]⟩

private theorem fracOptLE_respects_right [IsAddIdempotent R] {x y₁ y₂ : Option (R × R)}
    (hy : fracOptRel y₁ y₂) (hxy : fracOptLE x y₁) : fracOptLE x y₂ := by
  cases x with
  | none =>
    cases y₁ with
    | none =>
      cases y₂ with
      | none => trivial
      | some q =>
        rcases hy with ⟨e, he⟩
        change addLE q.2 q.1
        rw [show q.1 = q.2 from mul_left_cancel he]
    | some p =>
      cases y₂ with
      | none => trivial
      | some q =>
        rcases hy with ⟨e, he⟩
        have hpq : p.1 * q.2 = q.1 * p.2 := mul_left_cancel he
        have h1 : addLE (p.2 * q.2) (p.1 * q.2) := mul_addLE_mul_right hxy q.2
        have h2 : addLE (q.2 * p.2) (q.1 * p.2) := by
          simpa only [mul_comm p.2 q.2, hpq] using h1
        exact addLE_mul_cancel_right.mp h2
  | some p =>
    cases y₁ with
    | none =>
      cases y₂ with
      | none => exact hxy
      | some q =>
        rcases hy with ⟨e, he⟩
        have hq : q.1 = q.2 := mul_left_cancel he
        change addLE (p.1 * q.2) (q.1 * p.2)
        rw [hq, mul_comm q.2 p.2]
        exact mul_addLE_mul_right hxy q.2
    | some r =>
      cases y₂ with
      | none =>
        rcases hy with ⟨e, he⟩
        have hr : r.1 = r.2 := mul_left_cancel he
        have h1 : addLE (p.1 * r.2) (r.1 * p.2) := hxy
        rw [hr, mul_comm r.2 p.2] at h1
        exact addLE_mul_cancel_right.mp h1
      | some q =>
        rcases hy with ⟨e, he⟩
        have hrq : r.1 * q.2 = q.1 * r.2 := mul_left_cancel he
        have h1 : addLE ((p.1 * q.2) * r.2) ((r.1 * q.2) * p.2) := by
          simpa only [mul_left_comm, mul_comm] using mul_addLE_mul_right hxy q.2
        have h2 : addLE ((p.1 * q.2) * r.2) ((q.1 * p.2) * r.2) := by
          simpa only [hrq, mul_left_comm, mul_comm] using h1
        exact addLE_mul_cancel_right.mp h2

private theorem fracOptLE_respects_left [IsAddIdempotent R] {x₁ x₂ y : Option (R × R)}
    (hx : fracOptRel x₁ x₂) (hxy : fracOptLE x₁ y) : fracOptLE x₂ y := by
  rw [← fracOptLE_inv_iff]
  exact fracOptLE_respects_right (fracOptInv_respects hx) ((fracOptLE_inv_iff x₁ y).mpr hxy)

private theorem fracOptLE_respects [IsAddIdempotent R] {x₁ x₂ y₁ y₂ : Option (R × R)}
    (hx : fracOptRel x₁ x₂) (hy : fracOptRel y₁ y₂) (hxy : fracOptLE x₁ y₁) :
    fracOptLE x₂ y₂ :=
  fracOptLE_respects_right hy (fracOptLE_respects_left hx hxy)

private theorem fracOptLE_trans {x y z : Option (R × R)}
    (hxy : fracOptLE x y) (hyz : fracOptLE y z) : fracOptLE x z := by
  cases x with
  | none =>
    cases y with
    | none => exact hyz
    | some p =>
      cases z with
      | none => trivial
      | some q =>
        have hpq : addLE (q.2 * p.2) (q.1 * p.2) :=
          addLE_trans (by simpa only [mul_comm p.2 q.2] using mul_addLE_mul_right hxy q.2) hyz
        exact addLE_mul_cancel_right.mp hpq
  | some p =>
    cases y with
    | none =>
      cases z with
      | none => exact hxy
      | some q =>
        have h1 : addLE (p.1 * q.2) (p.2 * q.2) := mul_addLE_mul_right hxy q.2
        have h2 : addLE (q.2 * p.2) (q.1 * p.2) := mul_addLE_mul_right hyz p.2
        exact addLE_trans h1 (by simpa only [mul_comm q.2 p.2] using h2)
    | some r =>
      cases z with
      | none =>
        have hB : addLE (r.1 * p.2) (p.2 * r.2) := by
          rw [mul_comm p.2 r.2]
          exact mul_addLE_mul_right hyz p.2
        exact addLE_mul_cancel_right.mp (addLE_trans hxy hB)
      | some q =>
        have ha : addLE ((p.1 * r.2) * q.2) ((r.1 * p.2) * q.2) := mul_addLE_mul_right hxy q.2
        have hb : addLE ((r.1 * q.2) * p.2) ((q.1 * r.2) * p.2) := mul_addLE_mul_right hyz p.2
        have h1 : addLE ((p.1 * q.2) * r.2) ((q.1 * p.2) * r.2) :=
          addLE_trans (by simpa only [mul_left_comm, mul_comm] using ha)
            (by simpa only [mul_left_comm, mul_comm] using hb)
        exact addLE_mul_cancel_right.mp h1

/-- Linear order on `TropicalFractionGroup R` given by `a / b ≤ c / d ↔ addLE (a * d) (c * b)`. -/
@[instance_reducible]
noncomputable def TropicalFractionGroup.linearOrder [IsGeneralizedTropical R] :
    LinearOrder (TropicalFractionGroup R) where
  le x y := Quotient.liftOn₂ x.val y.val fracOptLE fun _ _ _ _ ha hb ↦ by
    change fracOptRel _ _ at ha hb
    exact propext ⟨fracOptLE_respects ha hb,
      fracOptLE_respects (fracOptRel_symm ha) (fracOptRel_symm hb)⟩
  le_refl x := by
    rcases x with ⟨qx⟩
    induction qx using Quotient.ind with | _ a =>
    exact fracOptLE_refl a
  le_trans x y z hxy hyz := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩; rcases z with ⟨qz⟩
    induction qx using Quotient.ind with | _ a =>
    induction qy using Quotient.ind with | _ b =>
    induction qz using Quotient.ind with | _ c =>
    exact fracOptLE_trans hxy hyz
  le_antisymm x y hxy hyx := by
    ext1
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
    induction qx using Quotient.ind with | _ a =>
    induction qy using Quotient.ind with | _ b =>
    exact Quotient.sound (fracOptLE_antisymm hxy hyx)
  le_total x y := by
    rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
    induction qx using Quotient.ind with | _ a =>
    induction qy using Quotient.ind with | _ b =>
    exact fracOptLE_total a b
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

attribute [local instance] TropicalFractionGroup.linearOrder

@[simp, grind =]
theorem TropicalFractionGroup.frac_le_frac_iff [IsGeneralizedTropical R] {a b c d : R} :
    TropicalFractionGroup.frac a b ≤ TropicalFractionGroup.frac c d ↔ addLE (a * d) (c * b) := by
  rfl

@[simp, grind =]
theorem TropicalFractionGroup.of_le_of_iff [IsGeneralizedTropical R] {a b : R} :
    TropicalFractionGroup.of a ≤ TropicalFractionGroup.of b ↔ addLE a b := by
  rw [TropicalFractionGroup.of_def, TropicalFractionGroup.of_def,
    TropicalFractionGroup.frac_le_frac_iff]
  calc
    addLE ((a * a) * b) ((b * b) * a)
      ↔ addLE (a * (a * b)) (b * (a * b)) := by
        simp only [mul_left_comm, mul_comm]
    _ ↔ addLE a b := addLE_mul_cancel_right

/-- Left multiplication monotonicity on `TropicalFractionGroup R`. -/
theorem TropicalFractionGroup.mulLeftMono [IsGeneralizedTropical R] :
    MulLeftMono (TropicalFractionGroup R) where
  elim z x y h := by
    rcases z with ⟨qz⟩; rcases x with ⟨qx⟩; rcases y with ⟨qy⟩
    induction qz using Quotient.ind with | _ c =>
    induction qx using Quotient.ind with | _ a =>
    induction qy using Quotient.ind with | _ b =>
    change fracOptLE (fracOptMul c a) (fracOptMul c b)
    change fracOptLE a b at h
    cases c with
    | none => exact h
    | some p =>
      cases a with
      | none =>
        cases b with
        | none => exact fracOptLE_refl _
        | some q =>
          change addLE (p.1 * (p.2 * q.2)) ((p.1 * q.1) * p.2)
          have hp : addLE (q.2 * (p.1 * p.2)) (q.1 * (p.1 * p.2)) :=
            mul_addLE_mul_right h (p.1 * p.2)
          simpa only [mul_left_comm, mul_comm] using hp
      | some a =>
        cases b with
        | none =>
          change addLE ((p.1 * a.1) * p.2) (p.1 * (p.2 * a.2))
          have hp : addLE (a.1 * (p.1 * p.2)) (a.2 * (p.1 * p.2)) :=
            mul_addLE_mul_right h (p.1 * p.2)
          simpa only [mul_left_comm, mul_comm] using hp
        | some b =>
          change addLE ((p.1 * a.1) * (p.2 * b.2)) ((p.1 * b.1) * (p.2 * a.2))
          have hp : addLE ((a.1 * b.2) * (p.1 * p.2)) ((b.1 * a.2) * (p.1 * p.2)) :=
            mul_addLE_mul_right h (p.1 * p.2)
          simpa only [mul_left_comm, mul_comm] using hp

/-- Right multiplication monotonicity on `TropicalFractionGroup R`. -/
theorem TropicalFractionGroup.mulRightMono [IsGeneralizedTropical R] :
    MulRightMono (TropicalFractionGroup R) where
  elim z x y h := by
    dsimp only [Function.swap]
    rw [mul_comm x z, mul_comm y z]
    exact TropicalFractionGroup.mulLeftMono.elim z h

end OrderedFractionOrder

end OrderedFractionGroup

end TropicalFractionGroupAPI

/-- Completion `Q(R) = MaxTropical (Additive (TropicalFractionGroup R))` of a cancellative
generalized tropical semiring (`Theorem \ref{ThmEmb}`): a generalized tropical semiring whose
multiplicative part is a commutative group. -/
abbrev TropicalCompletion (R : Type u) [CommSemigroup R] :=
  MaxTropical (Additive (TropicalFractionGroup R))

/-- Canonical embedding `R → TropicalCompletion R` mapping `a ↦ trop (Additive.ofMul (of a))`. -/
def tropicalCompletionMap {R : Type u} [CommSemigroup R] (a : R) : TropicalCompletion R :=
  MaxTropical.trop (Additive.ofMul (TropicalFractionGroup.of a))

/-- Definitional unfolding of `tropicalCompletionMap`. -/
theorem tropicalCompletionMap_def {R : Type u} [CommSemigroup R] (a : R) :
    tropicalCompletionMap a = MaxTropical.trop (Additive.ofMul (TropicalFractionGroup.of a)) := by
  rfl

/-- Underlying `Additive (TropicalFractionGroup R)` value of `tropicalCompletionMap a`. -/
@[simp, grind =]
theorem untrop_tropicalCompletionMap {R : Type u} [CommSemigroup R] (a : R) :
    MaxTropical.untrop (tropicalCompletionMap a) = Additive.ofMul (TropicalFractionGroup.of a) := by
  rw [tropicalCompletionMap_def, MaxTropical.untrop_trop]

/-- `tropicalCompletionMap` is injective when multiplication on `R` is cancellative. -/
theorem tropicalCompletionMap_injective {R : Type u} [CommSemigroup R] [IsCancelMul R] :
    Function.Injective (tropicalCompletionMap : R → TropicalCompletion R) := by
  intro a b h
  have h1 : Additive.ofMul (TropicalFractionGroup.of a) =
      Additive.ofMul (TropicalFractionGroup.of b) := by
    simpa only [untrop_tropicalCompletionMap] using congrArg MaxTropical.untrop h
  exact TropicalFractionGroup.of_injective (Additive.ofMul.injective h1)

/-- `tropicalCompletionMap` preserves multiplication. -/
theorem tropicalCompletionMap_mul {R : Type u} [CommSemigroup R] (a b : R) :
    tropicalCompletionMap (a * b) = tropicalCompletionMap a * tropicalCompletionMap b := by
  apply MaxTropical.untrop_injective
  simp only [untrop_tropicalCompletionMap, MaxTropical.untrop_mul, TropicalFractionGroup.of_mul,
    ofMul_mul]

section CompletionOrder

attribute [local instance] TropicalFractionGroup.linearOrder
attribute [local instance] TropicalFractionGroup.mulLeftMono
attribute [local instance] TropicalFractionGroup.mulRightMono

/-- Order reflection and preservation of `tropicalCompletionMap` with respect to `addLE`. -/
@[simp, grind =]
theorem tropicalCompletionMap_le_iff {R : Type u} [AddCommSemigroup R] [CommSemigroup R]
    [RightDistribClass R] [IsGeneralizedTropical R] [IsCancelMul R]
    {a b : R} :
    tropicalCompletionMap a ≤ tropicalCompletionMap b ↔ addLE a b := by
  rw [← MaxTropical.untrop_le_iff, untrop_tropicalCompletionMap, untrop_tropicalCompletionMap,
    Additive.ofMul_le, TropicalFractionGroup.of_le_of_iff]

/-- `tropicalCompletionMap` preserves addition. -/
theorem tropicalCompletionMap_add {R : Type u} [AddCommSemigroup R] [CommSemigroup R]
    [RightDistribClass R] [IsGeneralizedTropical R] [IsCancelMul R]
    (a b : R) :
    tropicalCompletionMap (a + b) = tropicalCompletionMap a + tropicalCompletionMap b := by
  rcases addLE_total a b with hab | hba
  · have h1 : a + b = b := addLE_iff.mp hab
    have h2 : tropicalCompletionMap a ≤ tropicalCompletionMap b :=
      tropicalCompletionMap_le_iff.mpr hab
    rw [h1, MaxTropical.add_eq_right h2]
  · have h1 : a + b = a := by rw [add_comm, addLE_iff.mp hba]
    have h2 : tropicalCompletionMap b ≤ tropicalCompletionMap a :=
      tropicalCompletionMap_le_iff.mpr hba
    rw [h1, MaxTropical.add_eq_left h2]

/-- `AddIdempSemiring` instance on `TropicalCompletion R`. -/
@[expose, instance_reducible]
noncomputable def tropicalCompletionAddIdempSemiring (R : Type u) [AddCommSemigroup R]
    [CommSemigroup R] [RightDistribClass R] [IsGeneralizedTropical R] [IsCancelMul R] :
    AddIdempSemiring (TropicalCompletion R) :=
  let _ : AddLeftMono (Additive (TropicalFractionGroup R)) :=
    ⟨fun a _ _ h ↦ TropicalFractionGroup.mulLeftMono.elim a.toMul h⟩
  let _ : AddRightMono (Additive (TropicalFractionGroup R)) :=
    ⟨fun a _ _ h ↦ TropicalFractionGroup.mulRightMono.elim a.toMul h⟩
  maxTropicalAddIdempSemiring (Additive (TropicalFractionGroup R))

/-- **Theorem `\ref{ThmEmb}`**: every cancellative generalized tropical semiring `(R, +, ·)` with
commutative multiplication embeds via an injective `(+, ·)`-preserving map into a generalized
tropical semiring `(S, +, ·)` whose multiplicative part is a commutative group. -/
theorem thm_emb (R : Type u) [AddCommSemigroup R] [CommSemigroup R]
    [RightDistribClass R] [IsGeneralizedTropical R] [IsCancelMul R] :
    ∃ (S : Type u) (_ : AddCommSemigroup S) (_ : CommGroup S) (_ : LeftDistribClass S)
      (_ : RightDistribClass S) (_ : IsGeneralizedTropical S) (f : R → S),
      Function.Injective f ∧ (∀ a b, f (a + b) = f a + f b) ∧
        (∀ a b, f (a * b) = f a * f b) :=
  ⟨TropicalCompletion R, inferInstance, inferInstance,
    ⟨fun a b c ↦ by
      let _ := tropicalCompletionAddIdempSemiring R
      exact left_distrib a b c⟩,
    ⟨fun a b c ↦ by
      let _ := tropicalCompletionAddIdempSemiring R
      exact right_distrib a b c⟩,
    inferInstance, tropicalCompletionMap, tropicalCompletionMap_injective,
    tropicalCompletionMap_add, tropicalCompletionMap_mul⟩

end CompletionOrder

end SemigroupEmbedding

end Papers.arxiv_2404_03294

