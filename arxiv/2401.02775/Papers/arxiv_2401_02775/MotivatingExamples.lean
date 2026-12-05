/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas D. H. Coleman, Isaac K. Dilley,
   "Every group-embeddable monoid arises as the bimorphism monoid of some graph",
   arXiv:2401.02775, https://arxiv.org/abs/2401.02775, DOI: https://doi.org/10.5070/c64264240.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Bimorphism
public import PaperLib.GroupTheory.Semigroup.GroupEmbeddable

/-!
# Bimorphism Group-Embeddability, Cancellation Remarks, and Motivating Examples

This module formalizes the introductory converse observation, Section 3 cancellation remarks, and
all Section 2 motivating examples from Thomas D. H. Coleman, *Every group-embeddable monoid is
isomorphic to the bimorphism monoid of a graph* (`main.tex`).

## Main declarations

- **Group-embeddability and one-sided cancellation remarks**:
  -  `Papers.arxiv_2401_02775.isGroupEmbeddable_bimorphism`: for every simple graph `Γ`, its
    bimorphism monoid
    `Γ.Bimorphism` embeds into `Equiv.Perm V` and is therefore group-embeddable.
  -  `Papers.arxiv_2401_02775.isCancelMul_bimorphism`,
    `Papers.arxiv_2401_02775.isCancelMul_bimorphism_mulOpposite`,
    `Papers.arxiv_2401_02775.isLeftCancelMul_monoEnd`,
    `Papers.arxiv_2401_02775.isRightCancelMul_epiEnd`,
    `Papers.arxiv_2401_02775.instIsRightCancelMulMonoEndMulOpposite`,
    `Papers.arxiv_2401_02775.instIsLeftCancelMulEpiEndMulOpposite`,
    `Papers.arxiv_2401_02775.MonoEnd.unop_mul_apply`,
    `Papers.arxiv_2401_02775.EpiEnd.unop_mul_apply`,
    `Papers.arxiv_2401_02775.not_isLeftCancelMul_monoEnd_mulOpposite_bot_nat`,
    `Papers.arxiv_2401_02775.not_isRightCancelMul_epiEnd_mulOpposite_bot_nat`: cancellation laws
    for
    `Bimorphism`, `MonoEnd`, and `EpiEnd` bridging Mathlib's right-to-left composition
    `(f * g) v = f (g v)` and left-to-right composition `(f * g) v = g (f v)` via `MulOpposite`.
- **One-way infinite ray example (`SimpleGraph.natRayGraph`)**:
  -  `Papers.arxiv_2401_02775.natRayGraph_bimorphism_eq_one`,
    `Papers.arxiv_2401_02775.natRayGraph_bimorphism_apply`,
    `Papers.arxiv_2401_02775.natRayGraphBimorphismMulEquivPUnit`,
    `Papers.arxiv_2401_02775.natRayGraph_bimorphism_mulEquiv_punit`,
    `Papers.arxiv_2401_02775.isEmpty_natRayGraph_bimorphism_mulEquiv_multiplicative_nat`: the
    undirected graph
    underlying the Cayley graph of `(ℕ, +)` with generator `{1}` has trivial bimorphism monoid
    isomorphic to `PUnit`, and in particular is not isomorphic to `Multiplicative ℕ`.
- **Literal-relation errata disproofs for Coleman's half-ladder example**:
  -  `Papers.arxiv_2401_02775.colemanLiteralRel`,
    `Papers.arxiv_2401_02775.colemanLiteralRel_zero_one`,
    `Papers.arxiv_2401_02775.not_colemanLiteralRel_one_zero`,
    `Papers.arxiv_2401_02775.not_symmetric_colemanLiteralRel`,
    `Papers.arxiv_2401_02775.not_exists_simpleGraph_adj_iff_colemanLiteralRel`: the literal
    top-layer clause
    `$a \le 0$ and $|a - b| = 1$` is asymmetric at `(0, 1)` vs `(1, 1)` and defines no undirected
    `SimpleGraph`.
  -  `Papers.arxiv_2401_02775.colemanSymmetrizedGraph`,
    `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_adj_zero_one`,
    `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_neighborFinset_zero_one`,
    `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_neighborSet_zero_one`,
    `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_ncard_neighborSet_zero_one`,
    `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_ncard_neighborSet_zero_one_ne_two`,
    `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_degree_zero_one`,
    `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_degree_zero_one_ne_two`: symmetrizing via
    `SimpleGraph.fromRel` makes `(0, 1)` and `(1, 1)` adjacent and gives `(0, 1)` degree `3 ≠ 2`.
- **Repaired Coleman half-ladder graph (`Papers.arxiv_2401_02775.colemanLadderGraph`)**:
  -  `Papers.arxiv_2401_02775.colemanLadderGraph`,
    `Papers.arxiv_2401_02775.instLocallyFiniteColemanLadderGraph`,
    `Papers.arxiv_2401_02775.colemanLadderGraph_degree_zero`,
    `Papers.arxiv_2401_02775.colemanLadderGraph_degree_zero_one`,
    `Papers.arxiv_2401_02775.colemanLadderGraph_degree_one_of_lt_zero`,
    `Papers.arxiv_2401_02775.colemanLadderGraph_degree_one_of_pos`,
    `Papers.arxiv_2401_02775.colemanLadderGraph_degree_eq_two_iff`: exact neighborhoods, vertex
    degrees, and
    uniqueness of `(0, 1)` as a degree-`2` vertex.
  -  `Papers.arxiv_2401_02775.colemanLadderGraph_aut_eq_one`,
    `Papers.arxiv_2401_02775.isRigid_colemanLadderGraph`,
    `Papers.arxiv_2401_02775.instSubsingletonUnitsColemanLadderBimorphism`: triviality of the
    automorphism
    group and of the group of units of `colemanLadderGraph.Bimorphism`.
  - `Papers.arxiv_2401_02775.colemanShift`, `Papers.arxiv_2401_02775.colemanShift_pow_apply`,
    `Papers.arxiv_2401_02775.not_colemanLadderGraph_adj_zero_one`,
    `Papers.arxiv_2401_02775.colemanLadderGraph_adj_colemanShift_zero_one`,
    `Papers.arxiv_2401_02775.not_isUnit_colemanShift`: the leftward shift bimorphism `(a, i) ↦ (a
    - 1, i)`
    sending the non-edge `{(0, 1), (1, 1)}` to the edge `{(-1, 1), (0, 1)}`.
  - `Papers.arxiv_2401_02775.existsUnique_colemanShift_pow_eq`,
    `Papers.arxiv_2401_02775.colemanLadderBimorphismMulEquiv`,
    `Papers.arxiv_2401_02775.instInfiniteColemanLadderBimorphism`,
    `Papers.arxiv_2401_02775.closure_singleton_colemanShift`,
    `Papers.arxiv_2401_02775.colemanLadderBimorphismMulEquiv_symm_eq_closureSingleton`: complete
    classification
    of bimorphisms of `colemanLadderGraph` as powers `colemanShift ^ n` and monoid isomorphism
    `colemanLadderGraph.Bimorphism ≃* Multiplicative ℕ`.

## Source correspondence

- `main.tex`:
  - Section 1, line 169 (every bimorphism monoid $\mathrm{Bi}(\Gamma)$ is group-embeddable):
    `Papers.arxiv_2401_02775.isGroupEmbeddable_bimorphism`
  - Section 3, lines 883–890 (cancellativity of $\mathrm{Bi}(\Gamma)$ and one-sided cancellation of
    $\mathrm{MonoEnd}(\Gamma)$ and $\mathrm{EpiEnd}(\Gamma)$ under left-to-right composition, ahead
    of Questions `\label{q1}` and `\label{q2}`):
    `Papers.arxiv_2401_02775.isCancelMul_bimorphism`,
    `Papers.arxiv_2401_02775.isCancelMul_bimorphism_mulOpposite`,
    `Papers.arxiv_2401_02775.instIsRightCancelMulMonoEndMulOpposite`,
    `Papers.arxiv_2401_02775.instIsLeftCancelMulEpiEndMulOpposite`,
    `Papers.arxiv_2401_02775.MonoEnd.unop_mul_apply`,
    `Papers.arxiv_2401_02775.EpiEnd.unop_mul_apply`
  - Section 2, lines 189–255 (unlabelled ray example, Figures `\label{1fig}` and `\label{2fig}`):
    `Papers.arxiv_2401_02775.natRayGraph_bimorphism_eq_one`,
    `Papers.arxiv_2401_02775.natRayGraphBimorphismMulEquivPUnit`,
    `Papers.arxiv_2401_02775.natRayGraph_bimorphism_mulEquiv_punit`,
    `Papers.arxiv_2401_02775.isEmpty_natRayGraph_bimorphism_mulEquiv_multiplicative_nat`
  - Section 2, lines 267–345 (Coleman's half-ladder example `\label{urexample}`, Figure
    `\label{3fig}`, and its Claim $\mathrm{Bi}(\Gamma) \cong (\mathbb{N}_0, +)$):
    `Papers.arxiv_2401_02775.colemanLadderGraph`,
    `Papers.arxiv_2401_02775.colemanLadderGraph_degree_eq_two_iff`,
    `Papers.arxiv_2401_02775.colemanLadderGraph_aut_eq_one`,
    `Papers.arxiv_2401_02775.isRigid_colemanLadderGraph`,
    `Papers.arxiv_2401_02775.colemanShift`,
    `Papers.arxiv_2401_02775.existsUnique_colemanShift_pow_eq`,
    `Papers.arxiv_2401_02775.colemanLadderBimorphismMulEquiv`,
    `Papers.arxiv_2401_02775.colemanLadderBimorphismMulEquiv_symm_eq_closureSingleton`

## Formalization Notes

- **Section 2, Example `\label{urexample}`, line 272**:
  1. *Location*: `main.tex`, line 272 defines top-layer adjacency by
     "$(a, 1) \sim (b, 1)$ if and only if $a \le 0$ and $|a - b| = 1$".
  2. *Counterexample*: For $(a, b) = (0, 1)$, $0 \le 0$ and $|0 - 1| = 1$ hold, whereas for
     $(a, b) = (1, 0)$, $1 \le 0$ fails. Thus the literal relation is not symmetric and cannot be
     the adjacency relation of any undirected graph; moreover, symmetrizing the literal relation via
     `SimpleGraph.fromRel` adds the edge $(0, 1) \sim (1, 1)$ and gives $(0, 1)$ neighborhood
     $\{(-1, 1), (1, 1), (0, 0)\}$ of degree $3 \ne 2$, refuting both line 324 ("$(0, 1)$ is the
     only vertex of degree $2$") and line 326 ("the non-edge between $(0, 1)$ and $(1, 1)$").
  3. *Lean disproofs*: `Papers.arxiv_2401_02775.colemanLiteralRel_zero_one`,
     `Papers.arxiv_2401_02775.not_colemanLiteralRel_one_zero`,
     `Papers.arxiv_2401_02775.not_symmetric_colemanLiteralRel`,
     `Papers.arxiv_2401_02775.not_exists_simpleGraph_adj_iff_colemanLiteralRel`,
     `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_adj_zero_one`,
     `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_neighborSet_zero_one`,
     `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_ncard_neighborSet_zero_one_ne_two`,
     `Papers.arxiv_2401_02775.colemanSymmetrizedGraph_degree_zero_one_ne_two`.
  4. *Sharp repair*: Replacing $a \le 0$ on line 272 by the symmetric condition $a \le 0 \land
     b \le 0$ (`Papers.arxiv_2401_02775.colemanLadderGraph`) matches Figure `\label{3fig}` and
     lines 324–342,
     restoring $(0, 1)$ as the unique degree-$2$ vertex, rigidity, and $\mathrm{Bi}(\Gamma) \cong
     (\mathbb{N}_0, +)$ (`Papers.arxiv_2401_02775.colemanLadderBimorphismMulEquiv`).-/

@[expose] public section

namespace Papers.arxiv_2401_02775

open SimpleGraph

/-! ### 1. Group-Embeddability of Bimorphism Monoids and Cancellation Remarks -/

section ConverseAndCancellation

variable {V : Type*}

/-- For every simple graph `Γ`, its bimorphism monoid `Γ.Bimorphism` embeds into the symmetric
group `Equiv.Perm V` via `Bimorphism.toPerm Γ` and is therefore group-embeddable. -/
theorem isGroupEmbeddable_bimorphism (Γ : SimpleGraph V) :
    Monoid.IsGroupEmbeddable Γ.Bimorphism :=
  Monoid.IsGroupEmbeddable.of_injective (Bimorphism.toPerm Γ) (Bimorphism.toPerm_injective Γ)

/-- For every simple graph `Γ`, `Γ.Bimorphism` is two-sided cancellative. -/
theorem isCancelMul_bimorphism (Γ : SimpleGraph V) : IsCancelMul Γ.Bimorphism :=
  inferInstance

/-- Under left-to-right composition in `Γ.Bimorphismᵐᵒᵖ`, the bimorphism monoid remains two-sided
cancellative. -/
theorem isCancelMul_bimorphism_mulOpposite (Γ : SimpleGraph V) : IsCancelMul Γ.Bimorphismᵐᵒᵖ :=
  inferInstance

/-- Under right-to-left function composition `(f * g) v = f (g v)`, the monomorphism monoid
`Γ.MonoEnd` is left-cancellative. -/
theorem isLeftCancelMul_monoEnd (Γ : SimpleGraph V) : IsLeftCancelMul Γ.MonoEnd :=
  inferInstance

/-- Under right-to-left function composition `(f * g) v = f (g v)`, the epimorphism monoid
`Γ.EpiEnd` is right-cancellative. -/
theorem isRightCancelMul_epiEnd (Γ : SimpleGraph V) : IsRightCancelMul Γ.EpiEnd :=
  inferInstance

/-- Under left-to-right composition `(MulOpposite.op f * MulOpposite.op g).unop v = g (f v)`, the
opposite monomorphism monoid `Γ.MonoEndᵐᵒᵖ` is right-cancellative. -/
instance instIsRightCancelMulMonoEndMulOpposite (Γ : SimpleGraph V) :
    IsRightCancelMul Γ.MonoEndᵐᵒᵖ :=
  inferInstance

/-- Under left-to-right composition `(MulOpposite.op f * MulOpposite.op g).unop v = g (f v)`, the
opposite epimorphism monoid `Γ.EpiEndᵐᵒᵖ` is left-cancellative. -/
instance instIsLeftCancelMulEpiEndMulOpposite (Γ : SimpleGraph V) :
    IsLeftCancelMul Γ.EpiEndᵐᵒᵖ :=
  inferInstance

/-- Explicit bridge from `MulOpposite` multiplication on `Γ.MonoEndᵐᵒᵖ` to left-to-right vertex
evaluation `g (f v)`. -/
@[simp, grind =]
theorem MonoEnd.unop_mul_apply {Γ : SimpleGraph V} (f g : Γ.MonoEnd) (v : V) :
    (MulOpposite.op f * MulOpposite.op g).unop v = g (f v) :=
  rfl

/-- Explicit bridge from `MulOpposite` multiplication on `Γ.EpiEndᵐᵒᵖ` to left-to-right vertex
evaluation `g (f v)`. -/
@[simp, grind =]
theorem EpiEnd.unop_mul_apply {Γ : SimpleGraph V} (f g : Γ.EpiEnd) (v : V) :
    (MulOpposite.op f * MulOpposite.op g).unop v = g (f v) :=
  rfl

/-- Under left-to-right composition, `(MonoEnd (⊥ : SimpleGraph ℕ))ᵐᵒᵖ` is right-cancellative but
not left-cancellative. -/
theorem not_isLeftCancelMul_monoEnd_mulOpposite_bot_nat :
    ¬ IsLeftCancelMul (MonoEnd (⊥ : SimpleGraph ℕ))ᵐᵒᵖ := by
  intro hlc
  refine not_isRightCancelMul_monoEnd_bot_nat ⟨fun b a c h ↦ MulOpposite.op_injective ?_⟩
  change a * b = c * b at h
  exact mul_left_cancel (a := MulOpposite.op b)
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, h])

/-- Under left-to-right composition, `(EpiEnd (⊥ : SimpleGraph ℕ))ᵐᵒᵖ` is left-cancellative but
not right-cancellative. -/
theorem not_isRightCancelMul_epiEnd_mulOpposite_bot_nat :
    ¬ IsRightCancelMul (EpiEnd (⊥ : SimpleGraph ℕ))ᵐᵒᵖ := by
  intro hrc
  refine not_isLeftCancelMul_epiEnd_bot_nat ⟨fun a b c h ↦ MulOpposite.op_injective ?_⟩
  change a * b = a * c at h
  exact mul_right_cancel (b := MulOpposite.op a)
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, h])

end ConverseAndCancellation

/-! ### 2. Unlabelled Motivating Example: The One-Way Infinite Ray `natRayGraph` -/

section NatRayMotivatingExample

/-- Every bimorphism of the infinite one-way ray `natRayGraph` is the identity bimorphism `1`. -/
theorem natRayGraph_bimorphism_eq_one (β : natRayGraph.Bimorphism) : β = 1 :=
  (isBimorphismRigid_iff_forall_eq_one natRayGraph).mp isBimorphismRigid_natRayGraph β

/-- Every bimorphism of `natRayGraph` fixes every vertex `n : ℕ`. -/
theorem natRayGraph_bimorphism_apply (β : natRayGraph.Bimorphism) (n : ℕ) : β n = n := by
  rw [natRayGraph_bimorphism_eq_one β, Bimorphism.one_apply]

/-- Canonical monoid isomorphism between `natRayGraph.Bimorphism` and the trivial monoid `PUnit`. -/
def natRayGraphBimorphismMulEquivPUnit : natRayGraph.Bimorphism ≃* PUnit where
  toFun _ := PUnit.unit
  invFun _ := 1
  left_inv β := (natRayGraph_bimorphism_eq_one β).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

lemma natRayGraphBimorphismMulEquivPUnit_def (β : natRayGraph.Bimorphism) :
    natRayGraphBimorphismMulEquivPUnit β = PUnit.unit := rfl

@[simp, grind =]
lemma natRayGraphBimorphismMulEquivPUnit_apply (β : natRayGraph.Bimorphism) :
    natRayGraphBimorphismMulEquivPUnit β = PUnit.unit := rfl

@[simp, grind =]
lemma natRayGraphBimorphismMulEquivPUnit_symm_apply (u : PUnit) :
    natRayGraphBimorphismMulEquivPUnit.symm u = 1 := rfl

/-- The bimorphism monoid of `natRayGraph` is isomorphic to the trivial monoid `PUnit`. -/
theorem natRayGraph_bimorphism_mulEquiv_punit : Nonempty (natRayGraph.Bimorphism ≃* PUnit) :=
  ⟨natRayGraphBimorphismMulEquivPUnit⟩

/-- The bimorphism monoid of `natRayGraph` is not isomorphic to `Multiplicative ℕ`. -/
theorem isEmpty_natRayGraph_bimorphism_mulEquiv_multiplicative_nat :
    IsEmpty (natRayGraph.Bimorphism ≃* Multiplicative ℕ) :=
  ⟨fun e ↦ by
    have h01 : Multiplicative.ofAdd (0 : ℕ) = Multiplicative.ofAdd (1 : ℕ) :=
      e.symm.injective
        ((natRayGraph_bimorphism_eq_one _).trans (natRayGraph_bimorphism_eq_one _).symm)
    exact Nat.zero_ne_one (Multiplicative.ofAdd.injective h01)⟩

end NatRayMotivatingExample

/-! ### 3. Errata Disproofs for the Literal Top-Layer Relation on `ℤ × Fin 2` -/

section ColemanLiteralErrata

/-- The literal vertex relation on `ℤ × Fin 2` with rung pairs `(a, 0) ~ (a, 1)`, bottom-layer unit
steps `|a - b| = 1`, and asymmetric top-layer condition `a ≤ 0 ∧ |a - b| = 1`. -/
def colemanLiteralRel (x y : ℤ × Fin 2) : Prop :=
  (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = y.1) ∨
  (x.2 = 1 ∧ y.2 = 0 ∧ x.1 = y.1) ∨
  (x.2 = 0 ∧ y.2 = 0 ∧ |x.1 - y.1| = 1) ∨
  (x.2 = 1 ∧ y.2 = 1 ∧ x.1 ≤ 0 ∧ |x.1 - y.1| = 1)

lemma colemanLiteralRel_def (x y : ℤ × Fin 2) :
    colemanLiteralRel x y =
      ((x.2 = 0 ∧ y.2 = 1 ∧ x.1 = y.1) ∨
      (x.2 = 1 ∧ y.2 = 0 ∧ x.1 = y.1) ∨
      (x.2 = 0 ∧ y.2 = 0 ∧ |x.1 - y.1| = 1) ∨
      (x.2 = 1 ∧ y.2 = 1 ∧ x.1 ≤ 0 ∧ |x.1 - y.1| = 1)) := rfl

/-- Decidability of `SimpleGraph.colemanLiteralRel`. -/
instance instDecidableRelColemanLiteralRel : DecidableRel colemanLiteralRel := fun x y ↦
  inferInstanceAs <| Decidable <|
    (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = y.1) ∨
    (x.2 = 1 ∧ y.2 = 0 ∧ x.1 = y.1) ∨
    (x.2 = 0 ∧ y.2 = 0 ∧ |x.1 - y.1| = 1) ∨
    (x.2 = 1 ∧ y.2 = 1 ∧ x.1 ≤ 0 ∧ |x.1 - y.1| = 1)

@[simp, grind =]
lemma colemanLiteralRel_mk_zero_mk_one (a b : ℤ) :
    colemanLiteralRel (a, 0) (b, 1) ↔ a = b := by
  simp [colemanLiteralRel_def]

@[simp, grind =]
lemma colemanLiteralRel_mk_one_mk_zero (a b : ℤ) :
    colemanLiteralRel (a, 1) (b, 0) ↔ a = b := by
  simp [colemanLiteralRel_def]

@[simp, grind =]
lemma colemanLiteralRel_mk_zero_mk_zero (a b : ℤ) :
    colemanLiteralRel (a, 0) (b, 0) ↔ |a - b| = 1 := by
  simp [colemanLiteralRel_def]

@[simp, grind =]
lemma colemanLiteralRel_mk_one_mk_one (a b : ℤ) :
    colemanLiteralRel (a, 1) (b, 1) ↔ a ≤ 0 ∧ |a - b| = 1 := by
  simp [colemanLiteralRel_def]

/-- Under `colemanLiteralRel`, `(0, 1)` is related to `(1, 1)` because `0 ≤ 0` and `|0 - 1| = 1`. -/
theorem colemanLiteralRel_zero_one : colemanLiteralRel (0, 1) (1, 1) := by
  rw [colemanLiteralRel_mk_one_mk_one]
  exact ⟨le_rfl, by norm_num⟩

/-- Under `colemanLiteralRel`, `(1, 1)` is not related to `(0, 1)` because `1 ≤ 0` is false. -/
theorem not_colemanLiteralRel_one_zero : ¬ colemanLiteralRel (1, 1) (0, 1) := by
  rw [colemanLiteralRel_mk_one_mk_one]
  omega

/-- The literal relation `colemanLiteralRel` is not symmetric (`¬ Std.Symm colemanLiteralRel`). -/
theorem not_symmetric_colemanLiteralRel : ¬ Std.Symm colemanLiteralRel :=
  fun ⟨hsymm⟩ ↦ not_colemanLiteralRel_one_zero (hsymm _ _ colemanLiteralRel_zero_one)

/-- No undirected `SimpleGraph (ℤ × Fin 2)` has adjacency relation equivalent to
`colemanLiteralRel`. -/
theorem not_exists_simpleGraph_adj_iff_colemanLiteralRel :
    ¬ ∃ Γ : SimpleGraph (ℤ × Fin 2), ∀ x y, Γ.Adj x y ↔ colemanLiteralRel x y := by
  rintro ⟨Γ, hΓ⟩
  have hadj : Γ.Adj (1, 1) (0, 1) := ((hΓ _ _).mpr colemanLiteralRel_zero_one).symm
  exact not_colemanLiteralRel_one_zero ((hΓ _ _).mp hadj)

/-- The undirected simple graph obtained by symmetrizing `colemanLiteralRel` via
`SimpleGraph.fromRel`. -/
def colemanSymmetrizedGraph : SimpleGraph (ℤ × Fin 2) :=
  SimpleGraph.fromRel colemanLiteralRel

lemma colemanSymmetrizedGraph_def :
    colemanSymmetrizedGraph = SimpleGraph.fromRel colemanLiteralRel := rfl

@[simp, grind =]
lemma colemanSymmetrizedGraph_adj (x y : ℤ × Fin 2) :
    colemanSymmetrizedGraph.Adj x y ↔
      x ≠ y ∧ (colemanLiteralRel x y ∨ colemanLiteralRel y x) :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.colemanSymmetrizedGraph`. -/
instance instDecidableRelColemanSymmetrizedGraphAdj :
    DecidableRel colemanSymmetrizedGraph.Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ (colemanLiteralRel x y ∨ colemanLiteralRel y x)))

/-- In `colemanSymmetrizedGraph`, `(0, 1)` and `(1, 1)` are adjacent rather than forming a
non-edge. -/
theorem colemanSymmetrizedGraph_adj_zero_one : colemanSymmetrizedGraph.Adj (0, 1) (1, 1) :=
  ⟨by decide, Or.inl colemanLiteralRel_zero_one⟩

private lemma abs_sub_eq_one_iff (a b : ℤ) : |a - b| = 1 ↔ b = a - 1 ∨ b = a + 1 := by
  rw [abs_eq (by omega)]
  omega

/-- Bottom-to-top adjacency characterization in `colemanSymmetrizedGraph`. -/
theorem colemanSymmetrizedGraph_adj_mk_zero_mk_one (a b : ℤ) :
    colemanSymmetrizedGraph.Adj (a, 0) (b, 1) ↔ b = a := by
  have hne : ((a, (0 : Fin 2)) : ℤ × Fin 2) ≠ (b, 1) := fun h ↦
    Fin.zero_ne_one (congrArg Prod.snd h)
  rw [colemanSymmetrizedGraph_adj, colemanLiteralRel_mk_zero_mk_one,
    colemanLiteralRel_mk_one_mk_zero]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim Eq.symm id, fun h ↦ ⟨hne, Or.inr h⟩⟩

/-- Top-to-bottom adjacency characterization in `colemanSymmetrizedGraph`. -/
theorem colemanSymmetrizedGraph_adj_mk_one_mk_zero (a b : ℤ) :
    colemanSymmetrizedGraph.Adj (a, 1) (b, 0) ↔ b = a := by
  rw [adj_comm, colemanSymmetrizedGraph_adj_mk_zero_mk_one, eq_comm]

/-- Bottom-layer adjacency characterization in `colemanSymmetrizedGraph`. -/
theorem colemanSymmetrizedGraph_adj_mk_zero_mk_zero (a b : ℤ) :
    colemanSymmetrizedGraph.Adj (a, 0) (b, 0) ↔ b = a - 1 ∨ b = a + 1 := by
  rw [colemanSymmetrizedGraph_adj, colemanLiteralRel_mk_zero_mk_zero,
    colemanLiteralRel_mk_zero_mk_zero, abs_sub_eq_one_iff, abs_sub_eq_one_iff]
  constructor
  · rintro ⟨_, h⟩
    omega
  · intro h
    refine ⟨fun heq ↦ ?_, Or.inl h⟩
    have hab := congrArg Prod.fst heq
    dsimp only at hab
    omega

/-- Top-layer adjacency characterization in `colemanSymmetrizedGraph`. -/
theorem colemanSymmetrizedGraph_adj_mk_one_mk_one (a b : ℤ) :
    colemanSymmetrizedGraph.Adj (a, 1) (b, 1) ↔
      (a ≤ 0 ∨ b ≤ 0) ∧ (b = a - 1 ∨ b = a + 1) := by
  rw [colemanSymmetrizedGraph_adj, colemanLiteralRel_mk_one_mk_one,
    colemanLiteralRel_mk_one_mk_one, abs_sub_eq_one_iff, abs_sub_eq_one_iff]
  constructor
  · rintro ⟨_, h⟩
    omega
  · rintro ⟨hle, hstep⟩
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have hab := congrArg Prod.fst heq
      dsimp only at hab
      omega
    · omega

/-- Exact neighbor set of `(0, 1)` in `colemanSymmetrizedGraph`: `{(-1, 1), (1, 1), (0, 0)}`. -/
theorem colemanSymmetrizedGraph_neighborSet_zero_one :
    colemanSymmetrizedGraph.neighborSet (0, 1) = {(-1, 1), (1, 1), (0, 0)} := by
  have h01 : ¬ ((0 : Fin 2) = 1) := Fin.zero_ne_one
  have h10 : ¬ ((1 : Fin 2) = 0) := Fin.zero_ne_one.symm
  ext ⟨b, j⟩
  rcases (eq_or_ne j 0).imp_right (Fin.eq_one_of_ne_zero j) with rfl | rfl
  · rw [mem_neighborSet, colemanSymmetrizedGraph_adj_mk_one_mk_zero]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, h01, and_false, and_true,
      false_or]
  · rw [mem_neighborSet, colemanSymmetrizedGraph_adj_mk_one_mk_one]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, h10, and_false, and_true,
      or_false]
    omega

/-- Local finiteness of `colemanSymmetrizedGraph`. -/
instance instLocallyFiniteColemanSymmetrizedGraph : colemanSymmetrizedGraph.LocallyFinite := by
  have h01 : ¬ ((0 : Fin 2) = 1) := Fin.zero_ne_one
  have h10 : ¬ ((1 : Fin 2) = 0) := Fin.zero_ne_one.symm
  rintro ⟨a, i⟩
  by_cases hi : i = 0
  · subst hi
    refine Fintype.ofFinset {(a - 1, 0), (a + 1, 0), (a, 1)} fun ⟨b, j⟩ ↦ ?_
    rcases (eq_or_ne j 0).imp_right (Fin.eq_one_of_ne_zero j) with rfl | rfl
    · rw [mem_neighborSet, colemanSymmetrizedGraph_adj_mk_zero_mk_zero]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h01, and_false, and_true,
        or_false]
    · rw [mem_neighborSet, colemanSymmetrizedGraph_adj_mk_zero_mk_one]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h10, and_false, and_true,
        false_or]
  · obtain rfl := Fin.eq_one_of_ne_zero i hi
    refine Fintype.ofFinset
      (if a ≤ 0 then {(a - 1, 1), (a + 1, 1), (a, 0)}
       else if a = 1 then {(0, 1), (1, 0)}
       else {(a, 0)}) fun ⟨b, j⟩ ↦ ?_
    rcases (eq_or_ne j 0).imp_right (Fin.eq_one_of_ne_zero j) with rfl | rfl
    · rw [mem_neighborSet, colemanSymmetrizedGraph_adj_mk_one_mk_zero]
      split_ifs
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h01, and_false,
          and_true, false_or]
      · rename_i hle ha1
        subst ha1
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h01, and_false,
          and_true, false_or]
      · simp only [Finset.mem_singleton, Prod.mk.injEq, and_true]
    · rw [mem_neighborSet, colemanSymmetrizedGraph_adj_mk_one_mk_one]
      split_ifs with hle ha1
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h10, and_false,
          and_true, or_false]
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h10, and_false,
          and_true, or_false]
        omega
      · simp only [Finset.mem_singleton, Prod.mk.injEq, h10, and_false, false_iff]
        rintro ⟨ha0 | hb0, hstep⟩ <;> omega

/-- Exact neighbor finset of `(0, 1)` in `colemanSymmetrizedGraph`. -/
theorem colemanSymmetrizedGraph_neighborFinset_zero_one :
    colemanSymmetrizedGraph.neighborFinset (0, 1) = {(-1, 1), (1, 1), (0, 0)} := by
  ext v
  rw [mem_neighborFinset, ← mem_neighborSet, colemanSymmetrizedGraph_neighborSet_zero_one]
  simp

/-- The neighborhood of `(0, 1)` in `colemanSymmetrizedGraph` has `Set.ncard` equal to `3`. -/
theorem colemanSymmetrizedGraph_ncard_neighborSet_zero_one :
    (colemanSymmetrizedGraph.neighborSet (0, 1)).ncard = 3 := by
  rw [colemanSymmetrizedGraph_neighborSet_zero_one, Set.ncard_insert_of_notMem,
    Set.ncard_pair (by decide)]
  simp

/-- In `colemanSymmetrizedGraph`, `(0, 1)` does not have neighborhood cardinality `2`. -/
theorem colemanSymmetrizedGraph_ncard_neighborSet_zero_one_ne_two :
    (colemanSymmetrizedGraph.neighborSet (0, 1)).ncard ≠ 2 := by
  rw [colemanSymmetrizedGraph_ncard_neighborSet_zero_one]
  decide

/-- In `colemanSymmetrizedGraph`, `(0, 1)` has degree `3`. -/
theorem colemanSymmetrizedGraph_degree_zero_one :
    colemanSymmetrizedGraph.degree (0, 1) = 3 := by
  rw [← card_neighborFinset_eq_degree, colemanSymmetrizedGraph_neighborFinset_zero_one]
  decide

/-- In `colemanSymmetrizedGraph`, `(0, 1)` does not have degree `2`. -/
theorem colemanSymmetrizedGraph_degree_zero_one_ne_two :
    colemanSymmetrizedGraph.degree (0, 1) ≠ 2 := by
  rw [colemanSymmetrizedGraph_degree_zero_one]
  decide

end ColemanLiteralErrata

/-! ### 4. Repaired Coleman Half-Ladder Graph, Degrees, Shift Bimorphism, and Classification -/

section ColemanLadderGraph

/-- The infinite half-ladder simple graph on `ℤ × Fin 2`, with rung edges `(a, 0) ~ (a, 1)` for
all `a : ℤ`, bottom-layer edges `(a, 0) ~ (b, 0)` for `|a - b| = 1`, and top-layer edges
`(a, 1) ~ (b, 1)` for `a ≤ 0 ∧ b ≤ 0 ∧ |a - b| = 1`. -/
def colemanLadderGraph : SimpleGraph (ℤ × Fin 2) where
  Adj x y :=
    (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = y.1) ∨
    (x.2 = 1 ∧ y.2 = 0 ∧ x.1 = y.1) ∨
    (x.2 = 0 ∧ y.2 = 0 ∧ |x.1 - y.1| = 1) ∨
    (x.2 = 1 ∧ y.2 = 1 ∧ x.1 ≤ 0 ∧ y.1 ≤ 0 ∧ |x.1 - y.1| = 1)
  symm := ⟨fun x y h ↦ by
    rw [abs_sub_comm] at h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, ha, hb, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, hb, ha, h3⟩))⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩ | ⟨_, _, _, _, h3⟩
    · exact Fin.zero_ne_one (h1.symm.trans h2)
    · exact Fin.zero_ne_one (h2.symm.trans h1)
    · simp at h3
    · simp at h3⟩

lemma colemanLadderGraph_def (x y : ℤ × Fin 2) :
    colemanLadderGraph.Adj x y =
      ((x.2 = 0 ∧ y.2 = 1 ∧ x.1 = y.1) ∨
      (x.2 = 1 ∧ y.2 = 0 ∧ x.1 = y.1) ∨
      (x.2 = 0 ∧ y.2 = 0 ∧ |x.1 - y.1| = 1) ∨
      (x.2 = 1 ∧ y.2 = 1 ∧ x.1 ≤ 0 ∧ y.1 ≤ 0 ∧ |x.1 - y.1| = 1)) := rfl

@[simp, grind =]
lemma colemanLadderGraph_adj (x y : ℤ × Fin 2) :
    colemanLadderGraph.Adj x y ↔
      (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = y.1) ∨
      (x.2 = 1 ∧ y.2 = 0 ∧ x.1 = y.1) ∨
      (x.2 = 0 ∧ y.2 = 0 ∧ |x.1 - y.1| = 1) ∨
      (x.2 = 1 ∧ y.2 = 1 ∧ x.1 ≤ 0 ∧ y.1 ≤ 0 ∧ |x.1 - y.1| = 1) := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.colemanLadderGraph`. -/
instance instDecidableRelColemanLadderGraphAdj : DecidableRel colemanLadderGraph.Adj := fun x y ↦
  inferInstanceAs <| Decidable <|
    (x.2 = 0 ∧ y.2 = 1 ∧ x.1 = y.1) ∨
    (x.2 = 1 ∧ y.2 = 0 ∧ x.1 = y.1) ∨
    (x.2 = 0 ∧ y.2 = 0 ∧ |x.1 - y.1| = 1) ∨
    (x.2 = 1 ∧ y.2 = 1 ∧ x.1 ≤ 0 ∧ y.1 ≤ 0 ∧ |x.1 - y.1| = 1)

/-- Bottom-to-top rung adjacency characterization in `colemanLadderGraph`. -/
theorem colemanLadderGraph_adj_mk_zero_mk_one (a b : ℤ) :
    colemanLadderGraph.Adj (a, 0) (b, 1) ↔ b = a := by
  rw [colemanLadderGraph_adj]
  constructor
  · rintro (⟨_, _, hab⟩ | ⟨hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨hbad, _⟩)
    · exact hab.symm
    · exact (Fin.zero_ne_one hbad).elim
    · exact (Fin.zero_ne_one.symm hbad).elim
    · exact (Fin.zero_ne_one hbad).elim
  · intro h
    exact Or.inl ⟨rfl, rfl, h.symm⟩

/-- Top-to-bottom rung adjacency characterization in `colemanLadderGraph`. -/
theorem colemanLadderGraph_adj_mk_one_mk_zero (a b : ℤ) :
    colemanLadderGraph.Adj (a, 1) (b, 0) ↔ b = a := by
  rw [adj_comm, colemanLadderGraph_adj_mk_zero_mk_one, eq_comm]

/-- Bottom-layer adjacency characterization in `colemanLadderGraph`. -/
theorem colemanLadderGraph_adj_mk_zero_mk_zero (a b : ℤ) :
    colemanLadderGraph.Adj (a, 0) (b, 0) ↔ b = a - 1 ∨ b = a + 1 := by
  rw [colemanLadderGraph_adj, abs_sub_eq_one_iff]
  constructor
  · rintro (⟨_, hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, h⟩ | ⟨hbad, _⟩)
    · exact (Fin.zero_ne_one hbad).elim
    · exact (Fin.zero_ne_one hbad).elim
    · exact h
    · exact (Fin.zero_ne_one hbad).elim
  · intro h
    exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩))

/-- Top-layer adjacency characterization in `colemanLadderGraph`. -/
theorem colemanLadderGraph_adj_mk_one_mk_one (a b : ℤ) :
    colemanLadderGraph.Adj (a, 1) (b, 1) ↔ a ≤ 0 ∧ b ≤ 0 ∧ (b = a - 1 ∨ b = a + 1) := by
  rw [colemanLadderGraph_adj, abs_sub_eq_one_iff]
  constructor
  · rintro (⟨hbad, _⟩ | ⟨_, hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, ha, hb, h⟩)
    · exact (Fin.zero_ne_one.symm hbad).elim
    · exact (Fin.zero_ne_one.symm hbad).elim
    · exact (Fin.zero_ne_one.symm hbad).elim
    · exact ⟨ha, hb, h⟩
  · rintro ⟨ha, hb, h⟩
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ha, hb, h⟩))

/-- Explicit finite-set characterization of `colemanLadderGraph.neighborSet v` for every vertex
`v : ℤ × Fin 2`. -/
theorem colemanLadderGraph_mem_neighborSet_iff (v w : ℤ × Fin 2) :
    w ∈ colemanLadderGraph.neighborSet v ↔
      w ∈ (if v.2 = 0 then {(v.1 - 1, 0), (v.1 + 1, 0), (v.1, 1)}
        else if v.1 < 0 then {(v.1 - 1, 1), (v.1 + 1, 1), (v.1, 0)}
        else if v.1 = 0 then {(-1, 1), (0, 0)}
        else {(v.1, 0)} : Finset (ℤ × Fin 2)) := by
  have h01 : ¬ ((0 : Fin 2) = 1) := Fin.zero_ne_one
  have h10 : ¬ ((1 : Fin 2) = 0) := Fin.zero_ne_one.symm
  rcases v with ⟨a, i⟩
  rcases w with ⟨b, j⟩
  dsimp only
  rcases (eq_or_ne i 0).imp_right (Fin.eq_one_of_ne_zero i) with rfl | rfl
  · simp only [↓reduceIte]
    rcases (eq_or_ne j 0).imp_right (Fin.eq_one_of_ne_zero j) with rfl | rfl
    · rw [mem_neighborSet, colemanLadderGraph_adj_mk_zero_mk_zero]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h01, and_false, and_true,
        or_false]
    · rw [mem_neighborSet, colemanLadderGraph_adj_mk_zero_mk_one]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h10, and_false, and_true,
        false_or]
  · simp only [h10, ↓reduceIte]
    rcases (eq_or_ne j 0).imp_right (Fin.eq_one_of_ne_zero j) with rfl | rfl
    · rw [mem_neighborSet, colemanLadderGraph_adj_mk_one_mk_zero]
      split_ifs with hlt ha0
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h01, and_false,
          and_true, false_or]
      · subst ha0
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h01, and_false,
          and_true, false_or]
      · simp only [Finset.mem_singleton, Prod.mk.injEq, and_true]
    · rw [mem_neighborSet, colemanLadderGraph_adj_mk_one_mk_one]
      split_ifs with hlt ha0
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h10, and_false,
          and_true, or_false]
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h10, and_false,
          and_true, or_false]
        omega
      · simp only [Finset.mem_singleton, Prod.mk.injEq, h10, and_false, iff_false]
        rintro ⟨hle, _⟩
        omega

/-- Local finiteness of `SimpleGraph.colemanLadderGraph`. -/
instance instLocallyFiniteColemanLadderGraph : colemanLadderGraph.LocallyFinite := fun v ↦
  Fintype.ofFinset _ fun w ↦ (colemanLadderGraph_mem_neighborSet_iff v w).symm

/-- Unified neighbor-finset formula for every vertex `v : ℤ × Fin 2` in `colemanLadderGraph`. -/
theorem colemanLadderGraph_neighborFinset (v : ℤ × Fin 2) :
    colemanLadderGraph.neighborFinset v =
      if v.2 = 0 then {(v.1 - 1, 0), (v.1 + 1, 0), (v.1, 1)}
      else if v.1 < 0 then {(v.1 - 1, 1), (v.1 + 1, 1), (v.1, 0)}
      else if v.1 = 0 then {(-1, 1), (0, 0)}
      else {(v.1, 0)} := by
  ext w
  rw [mem_neighborFinset, ← mem_neighborSet, colemanLadderGraph_mem_neighborSet_iff]

/-- Exact neighbor finset of every bottom-layer vertex `(a, 0)` in `colemanLadderGraph`. -/
@[simp, grind =]
theorem colemanLadderGraph_neighborFinset_zero (a : ℤ) :
    colemanLadderGraph.neighborFinset (a, 0) = {(a - 1, 0), (a + 1, 0), (a, 1)} := by
  simp [colemanLadderGraph_neighborFinset]

/-- Exact neighbor finset of `(0, 1)` in `colemanLadderGraph`. -/
@[simp, grind =]
theorem colemanLadderGraph_neighborFinset_zero_one :
    colemanLadderGraph.neighborFinset (0, 1) = {(-1, 1), (0, 0)} := by
  simp [colemanLadderGraph_neighborFinset]

/-- Exact neighbor finset of a negative top-layer vertex `(a, 1)` (`a < 0`) in
`colemanLadderGraph`. -/
theorem colemanLadderGraph_neighborFinset_one_of_lt_zero {a : ℤ} (ha : a < 0) :
    colemanLadderGraph.neighborFinset (a, 1) = {(a - 1, 1), (a + 1, 1), (a, 0)} := by
  simp [colemanLadderGraph_neighborFinset, ha]

/-- Exact neighbor finset of a positive top-layer vertex `(a, 1)` (`0 < a`) in
`colemanLadderGraph`. -/
theorem colemanLadderGraph_neighborFinset_one_of_pos {a : ℤ} (ha : 0 < a) :
    colemanLadderGraph.neighborFinset (a, 1) = {(a, 0)} := by
  simp [colemanLadderGraph_neighborFinset, not_lt.mpr ha.le, ha.ne']

private lemma card_insert_three {α : Type*} [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
  simp [hxy, hxz]

/-- Every bottom-layer vertex `(a, 0)` in `colemanLadderGraph` has degree `3`. -/
@[simp, grind =]
theorem colemanLadderGraph_degree_zero (a : ℤ) : colemanLadderGraph.degree (a, 0) = 3 := by
  rw [← card_neighborFinset_eq_degree, colemanLadderGraph_neighborFinset_zero]
  refine card_insert_three (fun h ↦ ?_) (by simp) (by simp)
  have h1 := congrArg Prod.fst h
  dsimp only at h1
  omega

/-- The vertex `(0, 1)` in `colemanLadderGraph` has degree `2`. -/
@[simp, grind =]
theorem colemanLadderGraph_degree_zero_one : colemanLadderGraph.degree (0, 1) = 2 := by
  rw [← card_neighborFinset_eq_degree, colemanLadderGraph_neighborFinset_zero_one]
  decide

/-- For `a < 0`, the top-layer vertex `(a, 1)` in `colemanLadderGraph` has degree `3`. -/
theorem colemanLadderGraph_degree_one_of_lt_zero {a : ℤ} (ha : a < 0) :
    colemanLadderGraph.degree (a, 1) = 3 := by
  rw [← card_neighborFinset_eq_degree, colemanLadderGraph_neighborFinset_one_of_lt_zero ha]
  refine card_insert_three (fun h ↦ ?_) (by simp) (by simp)
  have h1 := congrArg Prod.fst h
  dsimp only at h1
  omega

/-- For `0 < a`, the top-layer vertex `(a, 1)` in `colemanLadderGraph` has degree `1`. -/
theorem colemanLadderGraph_degree_one_of_pos {a : ℤ} (ha : 0 < a) :
    colemanLadderGraph.degree (a, 1) = 1 := by
  rw [← card_neighborFinset_eq_degree, colemanLadderGraph_neighborFinset_one_of_pos ha,
    Finset.card_singleton]

/-- In `colemanLadderGraph`, `(0, 1)` is the unique vertex of degree `2`. -/
theorem colemanLadderGraph_degree_eq_two_iff (v : ℤ × Fin 2) :
    colemanLadderGraph.degree v = 2 ↔ v = (0, 1) := by
  rcases v with ⟨a, i⟩
  rcases (eq_or_ne i 0).imp_right (Fin.eq_one_of_ne_zero i) with rfl | rfl
  · simp [colemanLadderGraph_degree_zero]
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [colemanLadderGraph_degree_one_of_lt_zero ha]
      simp [ha.ne]
    · simp
    · rw [colemanLadderGraph_degree_one_of_pos ha]
      simp [ha.ne']

/-- Characterization of degree-`1` vertices in `colemanLadderGraph`. -/
theorem colemanLadderGraph_degree_eq_one_iff (v : ℤ × Fin 2) :
    colemanLadderGraph.degree v = 1 ↔ ∃ a : ℤ, 0 < a ∧ v = (a, 1) := by
  rcases v with ⟨a, i⟩
  rcases (eq_or_ne i 0).imp_right (Fin.eq_one_of_ne_zero i) with rfl | rfl
  · simp [colemanLadderGraph_degree_zero]
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [colemanLadderGraph_degree_one_of_lt_zero ha]
      simp only [Nat.reduceEqDiff, Prod.mk.injEq, and_true, false_iff, not_exists]
      omega
    · simp
    · rw [colemanLadderGraph_degree_one_of_pos ha]
      exact ⟨fun _ ↦ ⟨a, ha, rfl⟩, fun _ ↦ rfl⟩

/-- Characterization of vertices of degree at most `2` in `colemanLadderGraph`. -/
theorem colemanLadderGraph_degree_le_two_iff (v : ℤ × Fin 2) :
    colemanLadderGraph.degree v ≤ 2 ↔ ∃ b : ℤ, 0 ≤ b ∧ v = (b, 1) := by
  rcases v with ⟨a, i⟩
  rcases (eq_or_ne i 0).imp_right (Fin.eq_one_of_ne_zero i) with rfl | rfl
  · simp [colemanLadderGraph_degree_zero]
  · rcases lt_trichotomy a 0 with ha | rfl | ha
    · rw [colemanLadderGraph_degree_one_of_lt_zero ha]
      simp only [show ¬ (3 ≤ 2) by decide, Prod.mk.injEq, and_true, false_iff, not_exists]
      omega
    · simp
    · rw [colemanLadderGraph_degree_one_of_pos ha]
      exact ⟨fun _ ↦ ⟨a, ha.le, rfl⟩, fun _ ↦ by decide⟩

/-- The vertex `(0, 0)` has a degree-`1` vertex `(1, 1)` at walk distance `2` in
`colemanLadderGraph`, whereas `(-1, 1)` has no degree-`1` vertex within two steps. -/
theorem colemanLadderGraph_dist_two_degree_one_witness :
    (∃ u w : ℤ × Fin 2,
      colemanLadderGraph.Adj (0, 0) u ∧ colemanLadderGraph.Adj u w ∧
        colemanLadderGraph.degree w = 1) ∧
    ¬ ∃ u w : ℤ × Fin 2,
      colemanLadderGraph.Adj (-1, 1) u ∧ colemanLadderGraph.Adj u w ∧
        colemanLadderGraph.degree w = 1 := by
  refine ⟨⟨(1, 0), (1, 1), by simp, by simp, colemanLadderGraph_degree_one_of_pos zero_lt_one⟩, ?_⟩
  rintro ⟨u, w, hu, huw, hdeg⟩
  rw [colemanLadderGraph_degree_eq_one_iff] at hdeg
  obtain ⟨a, ha, rfl⟩ := hdeg
  have hu_mem : u ∈ colemanLadderGraph.neighborFinset (-1, 1) := by
    rw [mem_neighborFinset]; exact hu
  rw [colemanLadderGraph_neighborFinset_one_of_lt_zero (by omega)] at hu_mem
  have hw_mem : u ∈ colemanLadderGraph.neighborFinset (a, 1) := by
    rw [mem_neighborFinset]; exact huw.symm
  rw [colemanLadderGraph_neighborFinset_one_of_pos ha] at hw_mem
  simp only [Finset.mem_singleton] at hw_mem
  subst hw_mem
  have h01 : ¬ ((0 : Fin 2) = 1) := Fin.zero_ne_one
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h01, and_false,
    and_true, false_or] at hu_mem
  omega

/-- The leftward unit shift `(a, i) ↦ (a - 1, i)` as a bimorphism of `colemanLadderGraph`. -/
def colemanShift : colemanLadderGraph.Bimorphism where
  toEquiv :=
    { toFun := fun v ↦ (v.1 - 1, v.2)
      invFun := fun v ↦ (v.1 + 1, v.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  map_adj' {x y} hadj := by
    simp only [Equiv.coe_fn_mk]
    rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, ha, hb, h3⟩
    · exact Or.inl ⟨h1, h2, by omega⟩
    · exact Or.inr (Or.inl ⟨h1, h2, by omega⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨h1, h2, ?_⟩))
      have heq : x.1 - 1 - (y.1 - 1) = x.1 - y.1 := by ring
      exact heq ▸ h3
    · refine Or.inr (Or.inr (Or.inr ⟨h1, h2, by omega, by omega, ?_⟩))
      have heq : x.1 - 1 - (y.1 - 1) = x.1 - y.1 := by ring
      exact heq ▸ h3

lemma colemanShift_def (v : ℤ × Fin 2) : colemanShift v = (v.1 - 1, v.2) := rfl

@[simp, grind =]
lemma colemanShift_apply (v : ℤ × Fin 2) : colemanShift v = (v.1 - 1, v.2) := rfl

@[simp, grind =]
lemma colemanShift_symm_apply (v : ℤ × Fin 2) : colemanShift.toEquiv.symm v = (v.1 + 1, v.2) := rfl

@[simp, grind =]
lemma colemanShift_iterate_apply (n : ℕ) (v : ℤ × Fin 2) :
    (colemanShift : (ℤ × Fin 2) → (ℤ × Fin 2))^[n] v = (v.1 - n, v.2) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, colemanShift_apply, ih]
    exact Prod.ext (by dsimp only; omega) rfl

/-- Iterating `colemanShift ^ n` shifts the integer coordinate leftward by `n` while preserving the
layer coordinate `i : Fin 2`. -/
@[grind =]
theorem colemanShift_pow_apply (n : ℕ) (a : ℤ) (i : Fin 2) :
    (colemanShift ^ n) (a, i) = (a - n, i) := by
  rw [Bimorphism.pow_apply, colemanShift_iterate_apply]

/-- In `colemanLadderGraph`, `(0, 1)` and `(1, 1)` are not adjacent. -/
theorem not_colemanLadderGraph_adj_zero_one : ¬ colemanLadderGraph.Adj (0, 1) (1, 1) := by
  simp

/-- Applying `colemanShift` maps the non-edge `{(0, 1), (1, 1)}` to the edge `{(-1, 1), (0, 1)}`. -/
theorem colemanLadderGraph_adj_colemanShift_zero_one :
    colemanLadderGraph.Adj (colemanShift (0, 1)) (colemanShift (1, 1)) := by
  simp

/-- `colemanShift` is not a unit in `colemanLadderGraph.Bimorphism`. -/
theorem not_isUnit_colemanShift : ¬ IsUnit colemanShift := by
  rw [Bimorphism.isUnit_iff_exists_aut]
  rintro ⟨φ, hφ⟩
  have hadj := colemanLadderGraph_adj_colemanShift_zero_one
  have h0 : colemanShift (0, 1) = φ (0, 1) := DFunLike.congr_fun hφ.symm (0, 1)
  have h1 : colemanShift (1, 1) = φ (1, 1) := DFunLike.congr_fun hφ.symm (1, 1)
  rw [h0, h1] at hadj
  exact not_colemanLadderGraph_adj_zero_one (φ.map_adj_iff.mp hadj)

/-! #### Case Analysis Classifying Every Bimorphism of `colemanLadderGraph` -/

private lemma coleman_adj_bottom_step (a ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    colemanLadderGraph.Adj (a, 0) (a + ε, 0) := by
  refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))
  rcases hε with rfl | rfl <;> simp

private lemma coleman_adj_rung (a : ℤ) : colemanLadderGraph.Adj (a, 0) (a, 1) :=
  Or.inl ⟨rfl, rfl, rfl⟩

private lemma coleman_three_neighbors_exhaust {β : colemanLadderGraph.Bimorphism}
    {u u₁ u₂ u₃ w₁ w₂ w₃ : ℤ × Fin 2}
    (hadj₂ : colemanLadderGraph.Adj u u₂) (hadj₃ : colemanLadderGraph.Adj u u₃)
    (hne₁₂ : u₁ ≠ u₂) (hne₁₃ : u₁ ≠ u₃) (hne₂₃ : u₂ ≠ u₃)
    (hN : colemanLadderGraph.neighborFinset (β u) = {w₁, w₂, w₃})
    (h₁ : β u₁ = w₁) :
    (β u₂ = w₂ ∧ β u₃ = w₃) ∨ (β u₂ = w₃ ∧ β u₃ = w₂) := by
  have hm₂ : β u₂ ∈ ({w₁, w₂, w₃} : Finset (ℤ × Fin 2)) := by
    rw [← hN, mem_neighborFinset]
    exact β.map_adj hadj₂
  have hm₃ : β u₃ ∈ ({w₁, w₂, w₃} : Finset (ℤ × Fin 2)) := by
    rw [← hN, mem_neighborFinset]
    exact β.map_adj hadj₃
  have hne_w₁₂ : β u₂ ≠ w₁ := fun h ↦ hne₁₂ (β.injective (h₁.trans h.symm))
  have hne_w₁₃ : β u₃ ≠ w₁ := fun h ↦ hne₁₃ (β.injective (h₁.trans h.symm))
  have hne_img : β u₂ ≠ β u₃ := fun h ↦ hne₂₃ (β.injective h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm₂ hm₃
  rcases hm₂ with h₂₁ | h₂₂ | h₂₃
  · exact (hne_w₁₂ h₂₁).elim
  · rcases hm₃ with h₃₁ | h₃₂ | h₃₃
    · exact (hne_w₁₃ h₃₁).elim
    · exact (hne_img (h₂₂.trans h₃₂.symm)).elim
    · exact Or.inl ⟨h₂₂, h₃₃⟩
  · rcases hm₃ with h₃₁ | h₃₂ | h₃₃
    · exact (hne_w₁₃ h₃₁).elim
    · exact Or.inr ⟨h₂₃, h₃₂⟩
    · exact (hne_img (h₂₃.trans h₃₃.symm)).elim

private lemma bottom_step_two_ne {a ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ((a, (0 : Fin 2)) : ℤ × Fin 2) ≠ (a + 2 * ε, 0) := fun h ↦ by
  have h1 := congrArg Prod.fst h
  dsimp only at h1
  rcases hε with rfl | rfl <;> omega

private lemma coleman_not_map_bottom_to_neg_one_one_aux (β : colemanLadderGraph.Bimorphism)
    (b ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hb1 : β (b, 1) = (0, 1)) (hb0 : β (b, 0) = (-1, 1))
    (hm2 : β (b - ε, 0) = (-2, 1)) (hm1 : β (b + ε, 0) = (-1, 0)) : False := by
  have hadj_2 : colemanLadderGraph.Adj (b + ε, 0) (b + 2 * ε, 0) := by
    have heq : b + 2 * ε = (b + ε) + ε := by ring
    rw [heq]
    exact coleman_adj_bottom_step (b + ε) ε hε
  have hmem_2 : β (b + 2 * ε, 0) ∈ colemanLadderGraph.neighborFinset (-1, 0) := by
    rw [← hm1, mem_neighborFinset]
    exact β.map_adj hadj_2
  rw [colemanLadderGraph_neighborFinset_zero] at hmem_2
  have hne_b : β (b + 2 * ε, 0) ≠ (-1, 1) := fun h ↦ by
    have hinj := β.injective (h.trans hb0.symm)
    simp only [Prod.mk.injEq, and_true] at hinj
    rcases hε with rfl | rfl <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_2
  have hadj_3 : colemanLadderGraph.Adj (b + 2 * ε, 0) (b + 3 * ε, 0) := by
    have heq : b + 3 * ε = (b + 2 * ε) + ε := by ring
    rw [heq]
    exact coleman_adj_bottom_step (b + 2 * ε) ε hε
  have hadj_r : colemanLadderGraph.Adj (b + 2 * ε, 0) (b + 2 * ε, 1) :=
    coleman_adj_rung (b + 2 * ε)
  have hne_13 : ((b + ε, (0 : Fin 2)) : ℤ × Fin 2) ≠ (b + 3 * ε, 0) := by
    have heq : b + 3 * ε = (b + ε) + 2 * ε := by ring
    rw [heq]
    exact bottom_step_two_ne hε
  rcases hmem_2 with h_eq_m2 | h_eq_0 | h_eq_bad
  · have hEqm2 : (-1 - 1, (0 : Fin 2)) = (-2, 0) := by ext <;> decide
    rw [hEqm2] at h_eq_m2
    have hN : colemanLadderGraph.neighborFinset (β (b + 2 * ε, 0)) =
        {(-1, 0), (-3, 0), (-2, 1)} := by
      rw [h_eq_m2, colemanLadderGraph_neighborFinset_zero]
      ext ⟨c, j⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      tauto
    have hexh := coleman_three_neighbors_exhaust hadj_3 hadj_r
      hne_13 (by simp) (by simp) hN hm1
    have h_not_m2_3 : β (b + 3 * ε, 0) ≠ (-2, 1) := fun h ↦ by
      have hinj := β.injective (h.trans hm2.symm)
      simp only [Prod.mk.injEq, and_true] at hinj
      rcases hε with rfl | rfl <;> omega
    have h_not_m2_r : β (b + 2 * ε, 1) ≠ (-2, 1) := fun h ↦ by
      have hinj := β.injective (h.trans hm2.symm)
      exact Fin.zero_ne_one (congrArg Prod.snd hinj).symm
    rcases hexh with ⟨_, hr⟩ | ⟨h3, _⟩
    · exact h_not_m2_r hr
    · exact h_not_m2_3 h3
  · have hEq0 : (-1 + 1, (0 : Fin 2)) = (0, 0) := by ext <;> decide
    rw [hEq0] at h_eq_0
    have hN : colemanLadderGraph.neighborFinset (β (b + 2 * ε, 0)) =
        {(-1, 0), (1, 0), (0, 1)} := by
      rw [h_eq_0, colemanLadderGraph_neighborFinset_zero]
      rfl
    have hexh := coleman_three_neighbors_exhaust hadj_3 hadj_r
      hne_13 (by simp) (by simp) hN hm1
    have h_not_01_3 : β (b + 3 * ε, 0) ≠ (0, 1) := fun h ↦ by
      have hinj := β.injective (h.trans hb1.symm)
      exact Fin.zero_ne_one (congrArg Prod.snd hinj)
    have h_not_01_r : β (b + 2 * ε, 1) ≠ (0, 1) := fun h ↦ by
      have hinj := β.injective (h.trans hb1.symm)
      simp only [Prod.mk.injEq, and_true] at hinj
      rcases hε with rfl | rfl <;> omega
    rcases hexh with ⟨_, hr⟩ | ⟨h3, _⟩
    · exact h_not_01_r hr
    · exact h_not_01_3 h3
  · exact hne_b h_eq_bad

private lemma coleman_bimorphism_anchor_zero_zero (β : colemanLadderGraph.Bimorphism) (b : ℤ)
    (hb1 : β (b, 1) = (0, 1)) : β (b, 0) = (0, 0) := by
  have hmem : β (b, 0) ∈ colemanLadderGraph.neighborFinset (0, 1) := by
    rw [← hb1, mem_neighborFinset]
    exact (β.map_adj (coleman_adj_rung b)).symm
  rw [colemanLadderGraph_neighborFinset_zero_one, Finset.mem_insert, Finset.mem_singleton] at hmem
  refine hmem.resolve_left fun hbad ↦ ?_
  have h01 : ¬ ((0 : Fin 2) = 1) := Fin.zero_ne_one
  have h10 : ¬ ((1 : Fin 2) = 0) := Fin.zero_ne_one.symm
  have hN : colemanLadderGraph.neighborFinset (β (b, 0)) = {(0, 1), (-2, 1), (-1, 0)} := by
    rw [hbad, colemanLadderGraph_neighborFinset_one_of_lt_zero (by omega)]
    ext ⟨c, j⟩
    rcases (eq_or_ne j 0).imp_right (Fin.eq_one_of_ne_zero j) with rfl | rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h01, and_false, and_true,
        false_or]
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, h10, and_false, and_true,
        or_false]
      omega
  have hexh := coleman_three_neighbors_exhaust
    (coleman_adj_bottom_step b (-1) (Or.inr rfl))
    (coleman_adj_bottom_step b 1 (Or.inl rfl))
    (by simp) (by simp) (fun h ↦ by have h1 := congrArg Prod.fst h; dsimp only at h1; omega) hN hb1
  have heq_sub : b + -1 = b - 1 := by ring
  rw [heq_sub] at hexh
  rcases hexh with ⟨hm2, hm1⟩ | ⟨hm1, hm2⟩
  · exact coleman_not_map_bottom_to_neg_one_one_aux β b 1 (Or.inl rfl) hb1 hbad hm2 hm1
  · have hb_add : b - -1 = b + 1 := by ring
    have hb_sub : b + -1 = b - 1 := by ring
    exact coleman_not_map_bottom_to_neg_one_one_aux β b (-1) (Or.inr rfl) hb1 hbad
      (by rwa [hb_add]) (by rwa [hb_sub])

private lemma coleman_bimorphism_pos_ray (β : colemanLadderGraph.Bimorphism) (b ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hb1 : β (b, 1) = (0, 1)) (hb0 : β (b, 0) = (0, 0))
    (hstep : β (b + ε, 0) = (1, 0)) :
    ∀ k : ℕ, β (b + (k : ℤ) * ε, 0) = ((k : ℤ), 0) ∧ β (b + (k : ℤ) * ε, 1) = ((k : ℤ), 1) := by
  have hbottom : ∀ k : ℕ,
      β (b + (k : ℤ) * ε, 0) = ((k : ℤ), 0) ∧
        β (b + ((k : ℤ) + 1) * ε, 0) = ((k : ℤ) + 1, 0) := by
    intro k
    induction k with
    | zero => simpa using ⟨hb0, hstep⟩
    | succ k ih =>
      have hk_cast : ((↑(k + 1) : ℤ)) = (k : ℤ) + 1 := by omega
      rw [hk_cast]
      refine ⟨ih.2, ?_⟩
      have hadj_next : colemanLadderGraph.Adj
          (b + ((k : ℤ) + 1) * ε, 0) (b + ((k : ℤ) + 1 + 1) * ε, 0) := by
        have heq : b + ((k : ℤ) + 1 + 1) * ε = (b + ((k : ℤ) + 1) * ε) + ε := by ring
        rw [heq]
        exact coleman_adj_bottom_step _ ε hε
      have hN : colemanLadderGraph.neighborFinset (β (b + ((k : ℤ) + 1) * ε, 0)) =
          {((k : ℤ), 0), ((k : ℤ) + 1 + 1, 0), ((k : ℤ) + 1, 1)} := by
        rw [ih.2, colemanLadderGraph_neighborFinset_zero]
        have hsub : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
        rw [hsub]
      have hne_pn :
          ((b + (k : ℤ) * ε, (0 : Fin 2)) : ℤ × Fin 2) ≠ (b + ((k : ℤ) + 1 + 1) * ε, 0) := by
        have heq : b + ((k : ℤ) + 1 + 1) * ε = (b + (k : ℤ) * ε) + 2 * ε := by ring
        rw [heq]
        exact bottom_step_two_ne hε
      have hexh := coleman_three_neighbors_exhaust hadj_next
        (coleman_adj_rung (b + ((k : ℤ) + 1) * ε))
        hne_pn (by simp) (by simp) hN ih.1
      rcases hexh with ⟨hnext, _⟩ | ⟨hbad_deg, _⟩
      · exact hnext
      · exfalso
        have hdeg_le := β.degree_le (b + ((k : ℤ) + 1 + 1) * ε, 0)
        rw [colemanLadderGraph_degree_zero, hbad_deg,
          colemanLadderGraph_degree_one_of_pos (by omega)] at hdeg_le
        omega
  intro k
  refine ⟨(hbottom k).1, ?_⟩
  rcases k with _ | k
  · simpa using hb1
  · have hk_cast : ((↑(k + 1) : ℤ)) = (k : ℤ) + 1 := by omega
    rw [hk_cast]
    have hadj_next : colemanLadderGraph.Adj
        (b + ((k : ℤ) + 1) * ε, 0) (b + ((k : ℤ) + 1 + 1) * ε, 0) := by
      have heq : b + ((k : ℤ) + 1 + 1) * ε = (b + ((k : ℤ) + 1) * ε) + ε := by ring
      rw [heq]
      exact coleman_adj_bottom_step _ ε hε
    have hN : colemanLadderGraph.neighborFinset (β (b + ((k : ℤ) + 1) * ε, 0)) =
        {((k : ℤ), 0), ((k : ℤ) + 1 + 1, 0), ((k : ℤ) + 1, 1)} := by
      rw [(hbottom k).2, colemanLadderGraph_neighborFinset_zero]
      have hsub : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      rw [hsub]
    have hne_pn :
        ((b + (k : ℤ) * ε, (0 : Fin 2)) : ℤ × Fin 2) ≠ (b + ((k : ℤ) + 1 + 1) * ε, 0) := by
      have heq : b + ((k : ℤ) + 1 + 1) * ε = (b + (k : ℤ) * ε) + 2 * ε := by ring
      rw [heq]
      exact bottom_step_two_ne hε
    have hexh := coleman_three_neighbors_exhaust hadj_next
      (coleman_adj_rung (b + ((k : ℤ) + 1) * ε))
      hne_pn (by simp) (by simp) hN (hbottom k).1
    have hnext_eq : β (b + ((k : ℤ) + 1 + 1) * ε, 0) = ((k : ℤ) + 1 + 1, 0) := by
      have h2 := (hbottom (k + 1)).2
      have hc : ((↑(k + 1) : ℤ)) + 1 = (k : ℤ) + 1 + 1 := by omega
      rwa [hc] at h2
    rcases hexh with ⟨_, hrung⟩ | ⟨hbad, _⟩
    · exact hrung
    · rw [hnext_eq] at hbad
      exact (Fin.zero_ne_one (congrArg Prod.snd hbad)).elim

private lemma coleman_bimorphism_neg_ray (β : colemanLadderGraph.Bimorphism) (b : ℤ)
    (hb1 : β (b, 1) = (0, 1)) (hb0 : β (b, 0) = (0, 0)) (hm1 : β (b - 1, 0) = (-1, 0)) :
    ∀ m : ℕ, β (b - (m : ℤ), 0) = (-(m : ℤ), 0) ∧ β (b - (m : ℤ), 1) = (-(m : ℤ), 1) := by
  have hind : ∀ m : ℕ,
      β (b - (m : ℤ), 0) = (-(m : ℤ), 0) ∧ β (b - (m : ℤ), 1) = (-(m : ℤ), 1) ∧
        β (b - ((m : ℤ) + 1), 0) = (-((m : ℤ) + 1), 0) := by
    intro m
    induction m with
    | zero => simpa using ⟨hb0, hb1, hm1⟩
    | succ m ih =>
      obtain ⟨ih0, ih1, ih_next⟩ := ih
      have hm_cast : ((↑(m + 1) : ℤ)) = (m : ℤ) + 1 := by omega
      rw [hm_cast]
      refine ⟨ih_next, ?_⟩
      have hadj_dn : colemanLadderGraph.Adj (b - ((m : ℤ) + 1), 0) (b - ((m : ℤ) + 1 + 1), 0) := by
        have heq : b - ((m : ℤ) + 1 + 1) = (b - ((m : ℤ) + 1)) + (-1) := by ring
        rw [heq]
        exact coleman_adj_bottom_step _ (-1) (Or.inr rfl)
      have hN : colemanLadderGraph.neighborFinset (β (b - ((m : ℤ) + 1), 0)) =
          {(-(m : ℤ), 0), (-((m : ℤ) + 1 + 1), 0), (-((m : ℤ) + 1), 1)} := by
        rw [ih_next, colemanLadderGraph_neighborFinset_zero]
        have heq1 : -((m : ℤ) + 1) - 1 = -((m : ℤ) + 1 + 1) := by ring
        have heq2 : -((m : ℤ) + 1) + 1 = -(m : ℤ) := by ring
        rw [heq1, heq2]
        ext ⟨c, j⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        tauto
      have hne_ud :
          ((b - (m : ℤ), (0 : Fin 2)) : ℤ × Fin 2) ≠ (b - ((m : ℤ) + 1 + 1), 0) := fun h ↦ by
        have h1 := congrArg Prod.fst h
        dsimp only at h1
        omega
      have hexh := coleman_three_neighbors_exhaust hadj_dn
        (coleman_adj_rung (b - ((m : ℤ) + 1))) hne_ud (by simp) (by simp) hN ih0
      rcases hexh with ⟨hdn, hrung⟩ | ⟨hswap, _⟩
      · exact ⟨hrung, hdn⟩
      · exfalso
        have hN_top : colemanLadderGraph.neighborFinset (β (b - ((m : ℤ) + 1 + 1), 0)) =
            {(-((m : ℤ) + 1), 0), (-((m : ℤ) + 1 + 1), 1), (-(m : ℤ), 1)} := by
          rw [hswap, colemanLadderGraph_neighborFinset_one_of_lt_zero (by omega)]
          have heq1 : -((m : ℤ) + 1) - 1 = -((m : ℤ) + 1 + 1) := by ring
          have heq2 : -((m : ℤ) + 1) + 1 = -(m : ℤ) := by ring
          rw [heq1, heq2]
          ext ⟨c, j⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          tauto
        have hadj_dn2 : colemanLadderGraph.Adj
            (b - ((m : ℤ) + 1 + 1), 0) (b - ((m : ℤ) + 1 + 1 + 1), 0) := by
          have heq : b - ((m : ℤ) + 1 + 1 + 1) = (b - ((m : ℤ) + 1 + 1)) + (-1) := by ring
          rw [heq]
          exact coleman_adj_bottom_step _ (-1) (Or.inr rfl)
        have hne_ud2 :
            ((b - ((m : ℤ) + 1), (0 : Fin 2)) : ℤ × Fin 2) ≠
              (b - ((m : ℤ) + 1 + 1 + 1), 0) := fun h ↦ by
          have h1 := congrArg Prod.fst h
          dsimp only at h1
          omega
        have hexh2 := coleman_three_neighbors_exhaust hadj_dn2
          (coleman_adj_rung (b - ((m : ℤ) + 1 + 1))) hne_ud2 (by simp) (by simp)
          hN_top ih_next
        rcases hexh2 with ⟨_, hr2⟩ | ⟨hd2, _⟩
        · have hinj := β.injective (hr2.trans ih1.symm)
          simp only [Prod.mk.injEq, and_true] at hinj
          omega
        · have hinj := β.injective (hd2.trans ih1.symm)
          exact Fin.zero_ne_one (congrArg Prod.snd hinj)
  intro m
  exact ⟨(hind m).1, (hind m).2.1⟩

/-- Every bimorphism of `colemanLadderGraph` equals `colemanShift ^ n` for a unique `n : ℕ`. -/
theorem existsUnique_colemanShift_pow_eq (β : colemanLadderGraph.Bimorphism) :
    ∃! n : ℕ, colemanShift ^ n = β := by
  have hdeg₀ : colemanLadderGraph.degree (β.toEquiv.symm (0, 1)) ≤ 2 := by
    have hle := β.degree_le (β.toEquiv.symm (0, 1))
    rwa [β.apply_symm_apply, colemanLadderGraph_degree_zero_one] at hle
  obtain ⟨b, hb, hsymm⟩ := (colemanLadderGraph_degree_le_two_iff _).mp hdeg₀
  have hx₀ : β (b, 1) = (0, 1) := by rw [← hsymm, β.apply_symm_apply]
  have hb0 : β (b, 0) = (0, 0) := coleman_bimorphism_anchor_zero_zero β b hx₀
  have hN0 : colemanLadderGraph.neighborFinset (β (b, 0)) = {(0, 1), (1, 0), (-1, 0)} := by
    rw [hb0, colemanLadderGraph_neighborFinset_zero]
    ext ⟨c, j⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    tauto
  have hexh0 := coleman_three_neighbors_exhaust
    (coleman_adj_bottom_step b 1 (Or.inl rfl))
    (coleman_adj_bottom_step b (-1) (Or.inr rfl))
    (by simp) (by simp) (fun h ↦ by have h1 := congrArg Prod.fst h; dsimp only at h1; omega) hN0 hx₀
  have hdir : β (b + 1, 0) = (1, 0) ∧ β (b - 1, 0) = (-1, 0) := by
    have hsub : b + -1 = b - 1 := by ring
    rw [hsub] at hexh0
    rcases hexh0 with hpos | ⟨hrefl_p, hrefl_m⟩
    · exact hpos
    · exfalso
      have hray := coleman_bimorphism_pos_ray β b (-1) (Or.inr rfl) hx₀ hb0
        (by simpa [hsub] using hrefl_m)
      let n := b.toNat
      have hn : (n : ℤ) = b := Int.toNat_of_nonneg hb
      have h_m1 : β (-1, 1) = ((n : ℤ) + 1, 1) := by
        have h1 := (hray (n + 1)).2
        have hc1 : b + ↑(n + 1) * (-1 : ℤ) = -1 := by omega
        have hc2 : (↑(n + 1) : ℤ) = (n : ℤ) + 1 := by omega
        rwa [hc1, hc2] at h1
      have h_m2 : β (-2, 1) = ((n : ℤ) + 2, 1) := by
        have h2 := (hray (n + 2)).2
        have hc1 : b + ↑(n + 2) * (-1 : ℤ) = -2 := by omega
        have hc2 : (↑(n + 2) : ℤ) = (n : ℤ) + 2 := by omega
        rwa [hc1, hc2] at h2
      have hadj_neg : colemanLadderGraph.Adj (-1, 1) (-2, 1) :=
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by omega, by omega, by norm_num⟩))
      have hadj_img := β.map_adj hadj_neg
      rw [h_m1, h_m2, colemanLadderGraph_adj_mk_one_mk_one] at hadj_img
      omega
  have hpos_ray := coleman_bimorphism_pos_ray β b 1 (Or.inl rfl) hx₀ hb0 hdir.1
  have hneg_ray := coleman_bimorphism_neg_ray β b hx₀ hb0 hdir.2
  have hval : ∀ (a : ℤ) (i : Fin 2), β (a, i) = (a - b, i) := fun a i ↦ by
    rcases le_or_gt b a with hba | hab
    · let k : ℕ := (a - b).toNat
      have ha : (a, i) = (b + (k : ℤ) * 1, i) := Prod.ext (by omega) rfl
      have hk : (k : ℤ) = a - b := by omega
      rw [ha]
      rcases (eq_or_ne i 0).imp_right (Fin.eq_one_of_ne_zero i) with rfl | rfl
      · rw [(hpos_ray k).1, hk]
      · rw [(hpos_ray k).2, hk]
    · let d : ℕ := (b - a).toNat
      have ha : (a, i) = (b - (d : ℤ), i) := Prod.ext (by omega) rfl
      have hd : -(d : ℤ) = a - b := by omega
      rw [ha]
      rcases (eq_or_ne i 0).imp_right (Fin.eq_one_of_ne_zero i) with rfl | rfl
      · rw [(hneg_ray d).1, hd]
      · rw [(hneg_ray d).2, hd]
  let n : ℕ := b.toNat
  have hn : (n : ℤ) = b := Int.toNat_of_nonneg hb
  refine ⟨n, Bimorphism.ext fun ⟨a, i⟩ ↦ by rw [colemanShift_pow_apply, hval, hn], fun m hm ↦ ?_⟩
  have hm0 := DFunLike.congr_fun hm (0, 0)
  rw [colemanShift_pow_apply, hval, Prod.mk.injEq] at hm0
  omega

/-- Every automorphism of `colemanLadderGraph` equals `Iso.refl`. -/
theorem colemanLadderGraph_aut_eq_one (φ : colemanLadderGraph ≃g colemanLadderGraph) :
    φ = Iso.refl := by
  obtain ⟨n, hn, _⟩ := existsUnique_colemanShift_pow_eq (Iso.toBimorphismHom colemanLadderGraph φ)
  have hdeg : colemanLadderGraph.degree (φ (0, 1)) = 2 := by
    rw [φ.degree_eq (0, 1), colemanLadderGraph_degree_zero_one]
  have hfix : φ (0, 1) = (0, 1) := (colemanLadderGraph_degree_eq_two_iff _).mp hdeg
  have hn0 : n = 0 := by
    have heval := DFunLike.congr_fun hn (0, 1)
    rw [colemanShift_pow_apply, Iso.toBimorphismHom_apply, hfix, Prod.mk.injEq] at heval
    omega
  subst hn0
  rw [pow_zero] at hn
  exact Iso.toBimorphismHom_injective colemanLadderGraph hn.symm

/-- `colemanLadderGraph` is rigid
(`∀ e : colemanLadderGraph ≃g colemanLadderGraph, e = Iso.refl`). -/
theorem isRigid_colemanLadderGraph : colemanLadderGraph.IsRigid :=
  (isRigid_iff_forall_eq_one colemanLadderGraph).mpr colemanLadderGraph_aut_eq_one

/-- The group of units `(colemanLadderGraph.Bimorphism)ˣ` is trivial. -/
instance instSubsingletonUnitsColemanLadderBimorphism :
    Subsingleton (colemanLadderGraph.Bimorphism)ˣ :=
  (Bimorphism.unitsMulEquivAut colemanLadderGraph).toEquiv.subsingleton_congr.mpr
    ((isRigid_iff_subsingleton colemanLadderGraph).mp isRigid_colemanLadderGraph)

/-- For every bimorphism `β` of `colemanLadderGraph`, the first coordinate of `β (0, 0)` is
non-positive, ensuring `Int.toNat (-(β (0, 0)).1)` is exact. -/
theorem colemanLadderGraph_bimorphism_zero_zero_fst_le_zero (β : colemanLadderGraph.Bimorphism) :
    (β (0, 0)).1 ≤ 0 := by
  obtain ⟨n, rfl, _⟩ := existsUnique_colemanShift_pow_eq β
  rw [colemanShift_pow_apply]
  omega

/-- Canonical monoid isomorphism `colemanLadderGraph.Bimorphism ≃* Multiplicative ℕ`, sending each
bimorphism `colemanShift ^ n` to `Multiplicative.ofAdd n`. -/
def colemanLadderBimorphismMulEquiv : colemanLadderGraph.Bimorphism ≃* Multiplicative ℕ where
  toFun β := Multiplicative.ofAdd (-(β (0, 0)).1).toNat
  invFun a := colemanShift ^ Multiplicative.toAdd a
  left_inv β := by
    obtain ⟨n, rfl, _⟩ := existsUnique_colemanShift_pow_eq β
    dsimp only
    rw [colemanShift_pow_apply]
    have hnat : (-((0 : ℤ) - ↑n)).toNat = n := by omega
    rw [hnat, toAdd_ofAdd]
  right_inv a := by
    let n := Multiplicative.toAdd a
    change Multiplicative.ofAdd (-(((colemanShift ^ n) (0, 0)).1)).toNat = a
    rw [colemanShift_pow_apply]
    have hnat : (-((0 : ℤ) - ↑n)).toNat = n := by omega
    rw [hnat, ofAdd_toAdd]
  map_mul' α β := by
    obtain ⟨m, rfl, _⟩ := existsUnique_colemanShift_pow_eq α
    obtain ⟨n, rfl, _⟩ := existsUnique_colemanShift_pow_eq β
    rw [← pow_add, colemanShift_pow_apply, colemanShift_pow_apply, colemanShift_pow_apply]
    have hmn : (-((0 : ℤ) - ↑(m + n))).toNat = m + n := by omega
    have hm : (-((0 : ℤ) - ↑m)).toNat = m := by omega
    have hn : (-((0 : ℤ) - ↑n)).toNat = n := by omega
    rw [hmn, hm, hn, ofAdd_add]

lemma colemanLadderBimorphismMulEquiv_def (β : colemanLadderGraph.Bimorphism) :
    colemanLadderBimorphismMulEquiv β = Multiplicative.ofAdd (-(β (0, 0)).1).toNat := rfl

@[simp, grind =]
lemma colemanLadderBimorphismMulEquiv_apply (β : colemanLadderGraph.Bimorphism) :
    colemanLadderBimorphismMulEquiv β = Multiplicative.ofAdd (-(β (0, 0)).1).toNat := rfl

@[simp, grind =]
lemma colemanLadderBimorphismMulEquiv_symm_apply (a : Multiplicative ℕ) :
    colemanLadderBimorphismMulEquiv.symm a = colemanShift ^ Multiplicative.toAdd a := rfl

@[grind =]
lemma colemanLadderBimorphismMulEquiv_symm_ofAdd (n : ℕ) :
    colemanLadderBimorphismMulEquiv.symm (Multiplicative.ofAdd n) = colemanShift ^ n := rfl

/-- Evaluating `colemanLadderBimorphismMulEquiv` on `colemanShift ^ n` returns
`Multiplicative.ofAdd n`. -/
theorem colemanLadderBimorphismMulEquiv_colemanShift_pow (n : ℕ) :
    colemanLadderBimorphismMulEquiv (colemanShift ^ n) = Multiplicative.ofAdd n :=
  colemanLadderBimorphismMulEquiv.apply_symm_apply (Multiplicative.ofAdd n)

/-- Evaluating `colemanLadderBimorphismMulEquiv` on the generator `colemanShift` returns
`Multiplicative.ofAdd 1`. -/
theorem colemanLadderBimorphismMulEquiv_colemanShift :
    colemanLadderBimorphismMulEquiv colemanShift = Multiplicative.ofAdd 1 := by
  simp

/-- `colemanLadderGraph.Bimorphism` is infinite. -/
instance instInfiniteColemanLadderBimorphism : Infinite colemanLadderGraph.Bimorphism :=
  Infinite.of_surjective colemanLadderBimorphismMulEquiv colemanLadderBimorphismMulEquiv.surjective

/-- The bimorphism monoid `colemanLadderGraph.Bimorphism` is generated as a submonoid by the single
shift element `colemanShift`. -/
theorem closure_singleton_colemanShift :
    Submonoid.closure ({colemanShift} : Set colemanLadderGraph.Bimorphism) = ⊤ := by
  rw [eq_top_iff]
  intro β _
  obtain ⟨n, rfl, _⟩ := existsUnique_colemanShift_pow_eq β
  exact pow_mem (Submonoid.subset_closure (Set.mem_singleton colemanShift)) n

/-- The inverse of `colemanLadderBimorphismMulEquiv` agrees with the canonical infinite monogenic
isomorphism `Monoid.mulEquivMultiplicativeNatOfClosureSingleton closure_singleton_colemanShift`. -/
theorem colemanLadderBimorphismMulEquiv_symm_eq_closureSingleton :
    colemanLadderBimorphismMulEquiv.symm =
      Monoid.mulEquivMultiplicativeNatOfClosureSingleton closure_singleton_colemanShift :=
  MulEquiv.ext fun _ ↦ rfl

end ColemanLadderGraph

end Papers.arxiv_2401_02775
