module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.BitVecBridge
public import Papers.arxiv_2405_13230.DezaGeneral

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Split Cayley Hexagon $\mathcal{H}(2)$ as a $q$-Deza Graph

Example `\label{ex:DezasplitCayleyhexagon}` (`lines 483–490`) of Crnković, De Boeck, Pavese,
and Švob, *$q$-Analogs of divisible design graphs and Deza graphs*
(`main.tex`), formalized under standard Lean axioms
(`{propext, Classical.choice, Quot.sound}`).

We construct the Zorn vector-matrix model `splitCayleyGraph` of $\mathcal{H}(2)$ in
$\mathrm{PG}(5, 2)$, prove vertex-transitivity under $G_2(2)$ (`exists_g2_vertex_equiv`),
$2$-regularity (`isRegular_splitCayleyGraph`), edge count `63` (`ncard_splitCayleyGraph`),
symplectic common-neighbor formulas, the $(6, 2, 1, 0; 2)$ $q$-Deza property
(`isQDeza_splitCayleyGraph`), non-strong-regularity (`not_isSRG_splitCayleyGraph`), the
hyperplane characterization (`forall_hyperplane_exists_eq_nhdSubspace_splitCayleyGraph`), and an
additional literal closed-neighborhood counterexample to Theorem `\ref{th:dezastandardequation}`
(`counterexample_dezastandardequation_splitCayley`).

## Main declarations

- `Papers.arxiv_2405_13230.cross3`, `Papers.arxiv_2405_13230.splitVec6Equiv`,
  `Papers.arxiv_2405_13230.splitCayleySympVec`,
  `Papers.arxiv_2405_13230.splitCayleySymplecticForm`,
  `Papers.arxiv_2405_13230.splitCayleyPairRel`,
  `Papers.arxiv_2405_13230.splitCayleyPairRelB`,
  `Papers.arxiv_2405_13230.splitCayleyGraph`,
  `Papers.arxiv_2405_13230.instMembershipSplitCayley`: Zorn model of $\mathcal{H}(2)$.
- `Papers.arxiv_2405_13230.isRegular_splitCayleyGraph`,
  `Papers.arxiv_2405_13230.ncard_splitCayleyGraph`,
  `Papers.arxiv_2405_13230.commonNeighbors_splitCayleyGraph_eq`,
  `Papers.arxiv_2405_13230.isQDeza_splitCayleyGraph`,
  `Papers.arxiv_2405_13230.not_constant_nonadj_splitCayleyGraph`,
  `Papers.arxiv_2405_13230.not_isSRG_splitCayleyGraph`,
  `Papers.arxiv_2405_13230.forall_hyperplane_exists_eq_nhdSubspace_splitCayleyGraph`,
  `Papers.arxiv_2405_13230.counterexample_dezastandardequation_splitCayley`: main theorems.

## Source correspondence

- `main.tex`:
  - Example `\label{ex:DezasplitCayleyhexagon}` (`lines 483–490`).
  - Theorem `\label{th:dezastandardequation}` (`lines 441–447`, closed-neighborhood witness).

## Formalization Notes

None for Example `\label{ex:DezasplitCayleyhexagon}` itself;
`counterexample_dezastandardequation_splitCayley` records a concrete $\mathcal{H}(2)$ witness to
Erratum 1 in Theorem `\ref{th:dezastandardequation}` (`closedNhd` vs `commonNeighbors`).
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph

section ModelDefs

/-- Cross product in $\mathbb{F}_2^3$. -/
@[expose] def cross3 (a b : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 :=
  ![a 1 * b 2 + a 2 * b 1, a 2 * b 0 + a 0 * b 2, a 0 * b 1 + a 1 * b 0]

/-- Definitional unfolding of `cross3`. -/
lemma cross3_def (a b : Fin 3 → ZMod 2) :
    cross3 a b = ![a 1 * b 2 + a 2 * b 1, a 2 * b 0 + a 0 * b 2, a 0 * b 1 + a 1 * b 0] := rfl

@[simp, grind =] lemma cross3_zero (a b : Fin 3 → ZMod 2) :
    cross3 a b 0 = a 1 * b 2 + a 2 * b 1 := rfl
@[simp, grind =] lemma cross3_one (a b : Fin 3 → ZMod 2) :
    cross3 a b 1 = a 2 * b 0 + a 0 * b 2 := rfl
@[simp, grind =] lemma cross3_two (a b : Fin 3 → ZMod 2) :
    cross3 a b 2 = a 0 * b 1 + a 1 * b 0 := rfl

/-- In characteristic $2$, the cross product of any vector with itself is zero. -/
lemma cross3_self (a : Fin 3 → ZMod 2) : cross3 a a = 0 := by revert a; decide

/-- Over $\mathbb{F}_2$, `cross3` is commutative. -/
lemma cross3_comm (a b : Fin 3 → ZMod 2) : cross3 a b = cross3 b a := by revert a b; decide

/-- Linear equivalence splitting $\mathbb{F}_2^6$ into $\mathbb{F}_2^3 \times \mathbb{F}_2^3$. -/
@[expose] def splitVec6Equiv :
    (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) where
  toFun x := (fun i ↦ x (Fin.castAdd 3 i), fun i ↦ x (Fin.natAdd 3 i))
  invFun p i := if h : i.1 < 3 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 3, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext i; rcases lt_or_ge i.1 3 with h | h
    · simp [h, Fin.castAdd]
    · simp only [not_lt.mpr h, ↓reduceDIte]; congr 1; ext; simp; omega
  right_inv p := by ext i <;> simp [Fin.castAdd, Fin.natAdd]

/-- Definitional unfolding of `splitVec6Equiv`. -/
lemma splitVec6Equiv_def (x : Fin 6 → ZMod 2) :
    splitVec6Equiv x = (fun i ↦ x (Fin.castAdd 3 i), fun i ↦ x (Fin.natAdd 3 i)) := rfl

@[simp, grind =] lemma splitVec6Equiv_fst (x : Fin 6 → ZMod 2) (i : Fin 3) :
    (splitVec6Equiv x).1 i = x (Fin.castAdd 3 i) := rfl

@[simp, grind =] lemma splitVec6Equiv_snd (x : Fin 6 → ZMod 2) (i : Fin 3) :
    (splitVec6Equiv x).2 i = x (Fin.natAdd 3 i) := rfl

@[simp, grind =] lemma splitVec6Equiv_symm_apply
    (p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) (i : Fin 6) :
    splitVec6Equiv.symm p i =
      if h : i.1 < 3 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 3, by omega⟩ := rfl

/-- Symplectic alternating bilinear form on $\mathbb{F}_2^6$ associated to $\mathcal{H}(2)$. -/
def splitCayleySympVec (x y : Fin 6 → ZMod 2) : ZMod 2 :=
  (splitVec6Equiv x).1 ⬝ᵥ (splitVec6Equiv y).2 + (splitVec6Equiv x).2 ⬝ᵥ (splitVec6Equiv y).1

/-- Definitional unfolding of `splitCayleySympVec`. -/
lemma splitCayleySympVec_def (x y : Fin 6 → ZMod 2) :
    splitCayleySympVec x y =
      (splitVec6Equiv x).1 ⬝ᵥ (splitVec6Equiv y).2 +
        (splitVec6Equiv x).2 ⬝ᵥ (splitVec6Equiv y).1 := by
  unfold splitCayleySympVec; rfl

/-- `splitCayleySympVec` is alternating: `splitCayleySympVec x x = 0`. -/
lemma splitCayleySympVec_self (x : Fin 6 → ZMod 2) : splitCayleySympVec x x = 0 := by
  rw [splitCayleySympVec_def, dotProduct_comm (splitVec6Equiv x).2]
  exact zmod_two_add_self _

/-- Coordinate expansion of `splitCayleySympVec`. -/
lemma splitCayleySympVec_expand (x y : Fin 6 → ZMod 2) :
    splitCayleySympVec x y =
      x 0 * y 3 + x 1 * y 4 + x 2 * y 5 + x 3 * y 0 + x 4 * y 1 + x 5 * y 2 := by
  rw [splitCayleySympVec_def, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [Fin.isValue, Fin.castAdd, Fin.natAdd]; ring

/-- Symplectic pairing on vertices of $\mathrm{PG}(5, 2)$ induced by `splitCayleySympVec`. -/
noncomputable def splitCayleySymplecticForm (X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)) : ZMod 2 :=
  splitCayleySympVec (nonzeroVec6EquivVertex.symm X).1 (nonzeroVec6EquivVertex.symm Y).1

/-- Definitional unfolding of `splitCayleySymplecticForm`. -/
lemma splitCayleySymplecticForm_def (X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)) :
    splitCayleySymplecticForm X Y =
      splitCayleySympVec
        (nonzeroVec6EquivVertex.symm X).1 (nonzeroVec6EquivVertex.symm Y).1 := by
  unfold splitCayleySymplecticForm; rfl

@[simp, grind =] lemma splitCayleySymplecticForm_lineVertex {x y : Fin 6 → ZMod 2}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    splitCayleySymplecticForm (lineVertex (ZMod 2) hx) (lineVertex (ZMod 2) hy) =
      splitCayleySympVec x y := by
  rw [splitCayleySymplecticForm_def, nonzeroVec6EquivVertex_symm_lineVertex hx,
    nonzeroVec6EquivVertex_symm_lineVertex hy]

/-- `splitCayleySymplecticForm` vanishes on the diagonal. -/
lemma splitCayleySymplecticForm_self (X : Vertex (ZMod 2) (Fin 6 → ZMod 2)) :
    splitCayleySymplecticForm X X = 0 :=
  splitCayleySympVec_self _

/-- Zorn vector-matrix closed-neighborhood relation on $\mathbb{F}_2^6$ for $\mathcal{H}(2)$. -/
def splitCayleyPairRel (x y : Fin 6 → ZMod 2) : Prop :=
  let u := (splitVec6Equiv x).1; let v := (splitVec6Equiv x).2
  let u' := (splitVec6Equiv y).1; let v' := (splitVec6Equiv y).2
  let a := u ⬝ᵥ v; let b := u' ⬝ᵥ v'
  a * b + u ⬝ᵥ v' = 0 ∧ a * b + v ⬝ᵥ u' = 0 ∧
    a • u' + b • u + cross3 v v' = 0 ∧ a • v' + b • v + cross3 u u' = 0

/-- Definitional unfolding of `splitCayleyPairRel`. -/
lemma splitCayleyPairRel_def (x y : Fin 6 → ZMod 2) :
    splitCayleyPairRel x y =
      ((splitVec6Equiv x).1 ⬝ᵥ (splitVec6Equiv x).2 *
          ((splitVec6Equiv y).1 ⬝ᵥ (splitVec6Equiv y).2) +
          (splitVec6Equiv x).1 ⬝ᵥ (splitVec6Equiv y).2 = 0 ∧
        (splitVec6Equiv x).1 ⬝ᵥ (splitVec6Equiv x).2 *
          ((splitVec6Equiv y).1 ⬝ᵥ (splitVec6Equiv y).2) +
          (splitVec6Equiv x).2 ⬝ᵥ (splitVec6Equiv y).1 = 0 ∧
        ((splitVec6Equiv x).1 ⬝ᵥ (splitVec6Equiv x).2) • (splitVec6Equiv y).1 +
          ((splitVec6Equiv y).1 ⬝ᵥ (splitVec6Equiv y).2) • (splitVec6Equiv x).1 +
          cross3 (splitVec6Equiv x).2 (splitVec6Equiv y).2 = 0 ∧
        ((splitVec6Equiv x).1 ⬝ᵥ (splitVec6Equiv x).2) • (splitVec6Equiv y).2 +
          ((splitVec6Equiv y).1 ⬝ᵥ (splitVec6Equiv y).2) • (splitVec6Equiv x).2 +
          cross3 (splitVec6Equiv x).1 (splitVec6Equiv y).1 = 0) := by
  unfold splitCayleyPairRel; rfl

private lemma splitCayleyPairRel_zero_right (x : Fin 6 → ZMod 2) : splitCayleyPairRel x 0 := by
  simp [splitCayleyPairRel, cross3]

private lemma splitCayleyPairRel_self (x : Fin 6 → ZMod 2) : splitCayleyPairRel x x := by
  rw [splitCayleyPairRel_def]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [zmod_two_mul_self]; exact zmod_two_add_self _
  · rw [zmod_two_mul_self, dotProduct_comm]; exact zmod_two_add_self _
  · rw [cross3_self, add_zero, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  · rw [cross3_self, add_zero, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]

private lemma splitCayleyPairRel_comm {x y : Fin 6 → ZMod 2} :
    splitCayleyPairRel x y ↔ splitCayleyPairRel y x := by
  suffices h : ∀ p q, splitCayleyPairRel p q → splitCayleyPairRel q p from ⟨h x y, h y x⟩
  intro p q ⟨h1, h2, h3, h4⟩; change _ ∧ _ ∧ _ ∧ _; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_comm, dotProduct_comm (splitVec6Equiv q).1 (splitVec6Equiv p).2]; exact h2
  · rw [mul_comm, dotProduct_comm (splitVec6Equiv q).2 (splitVec6Equiv p).1]; exact h1
  · rw [cross3_comm, add_comm (((splitVec6Equiv q).1 ⬝ᵥ (splitVec6Equiv q).2) • _)]; exact h3
  · rw [cross3_comm, add_comm (((splitVec6Equiv q).1 ⬝ᵥ (splitVec6Equiv q).2) • _)]; exact h4

/-- Coordinate characterization of `splitCayleyPairRel`. -/
lemma splitCayleyPairRel_iff_coords (x y : Fin 6 → ZMod 2) :
    splitCayleyPairRel x y ↔
      ((x 0 * x 3 + x 1 * x 4 + x 2 * x 5) * (y 0 * y 3 + y 1 * y 4 + y 2 * y 5) +
          (x 0 * y 3 + x 1 * y 4 + x 2 * y 5) = 0 ∧
        (x 0 * x 3 + x 1 * x 4 + x 2 * x 5) * (y 0 * y 3 + y 1 * y 4 + y 2 * y 5) +
          (x 3 * y 0 + x 4 * y 1 + x 5 * y 2) = 0 ∧
        (x 0 * x 3 + x 1 * x 4 + x 2 * x 5) * y 0 +
            (y 0 * y 3 + y 1 * y 4 + y 2 * y 5) * x 0 + (x 4 * y 5 + x 5 * y 4) = 0 ∧
        (x 0 * x 3 + x 1 * x 4 + x 2 * x 5) * y 1 +
            (y 0 * y 3 + y 1 * y 4 + y 2 * y 5) * x 1 + (x 5 * y 3 + x 3 * y 5) = 0 ∧
        (x 0 * x 3 + x 1 * x 4 + x 2 * x 5) * y 2 +
            (y 0 * y 3 + y 1 * y 4 + y 2 * y 5) * x 2 + (x 3 * y 4 + x 4 * y 3) = 0 ∧
        (x 0 * x 3 + x 1 * x 4 + x 2 * x 5) * y 3 +
            (y 0 * y 3 + y 1 * y 4 + y 2 * y 5) * x 3 + (x 1 * y 2 + x 2 * y 1) = 0 ∧
        (x 0 * x 3 + x 1 * x 4 + x 2 * x 5) * y 4 +
            (y 0 * y 3 + y 1 * y 4 + y 2 * y 5) * x 4 + (x 2 * y 0 + x 0 * y 2) = 0 ∧
        (x 0 * x 3 + x 1 * x 4 + x 2 * x 5) * y 5 +
            (y 0 * y 3 + y 1 * y 4 + y 2 * y 5) * x 5 + (x 0 * y 1 + x 1 * y 0) = 0) := by
  have hfin3 : ∀ f : Fin 3 → ZMod 2, (∀ i : Fin 3, f i = 0) ↔ f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 :=
    fun f ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [splitCayleyPairRel_def, funext_iff, funext_iff]; simp only [Pi.zero_apply]; rw [hfin3, hfin3]
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, splitVec6Equiv_fst,
    splitVec6Equiv_snd, Fin.castAdd, Fin.natAdd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cross3_zero, cross3_one, cross3_two]
  tauto

/-- Computable boolean decision procedure for `splitCayleyPairRel`. -/
@[expose] def splitCayleyPairRelB (x y : Fin 6 → ZMod 2) : Bool :=
  let a := x 0 * x 3 + x 1 * x 4 + x 2 * x 5; let b := y 0 * y 3 + y 1 * y 4 + y 2 * y 5
  decide (a * b + (x 0 * y 3 + x 1 * y 4 + x 2 * y 5) = 0 ∧
    a * b + (x 3 * y 0 + x 4 * y 1 + x 5 * y 2) = 0 ∧
    a * y 0 + b * x 0 + (x 4 * y 5 + x 5 * y 4) = 0 ∧
    a * y 1 + b * x 1 + (x 5 * y 3 + x 3 * y 5) = 0 ∧
    a * y 2 + b * x 2 + (x 3 * y 4 + x 4 * y 3) = 0 ∧
    a * y 3 + b * x 3 + (x 1 * y 2 + x 2 * y 1) = 0 ∧
    a * y 4 + b * x 4 + (x 2 * y 0 + x 0 * y 2) = 0 ∧
    a * y 5 + b * x 5 + (x 0 * y 1 + x 1 * y 0) = 0)

@[simp, grind =] lemma splitCayleyPairRelB_iff (x y : Fin 6 → ZMod 2) :
    splitCayleyPairRelB x y = true ↔ splitCayleyPairRel x y := by
  rw [splitCayleyPairRel_iff_coords, splitCayleyPairRelB, decide_eq_true_eq]

/-- First standard basis vector `(1, 0, 0, 0, 0, 0)` in $\mathbb{F}_2^6$. -/
@[expose] def e0Vec6 : Fin 6 → ZMod 2 := ![1, 0, 0, 0, 0, 0]

/-- Definitional unfolding of `e0Vec6`. -/
lemma e0Vec6_def : e0Vec6 = (![1, 0, 0, 0, 0, 0] : Fin 6 → ZMod 2) := rfl

/-- `e0Vec6` is nonzero. -/
lemma e0Vec6_ne_zero : e0Vec6 ≠ 0 := by decide

/-- Closed neighborhood subspace of `e0Vec6` in $\mathcal{H}(2)$, defined by
$y_1 = y_2 = y_3 = 0$. -/
def e0NhdSubspace : Submodule (ZMod 2) (Fin 6 → ZMod 2) where
  carrier := {y | y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  smul_mem' _ _ hy := ⟨by simp [hy.1], by simp [hy.2.1], by simp [hy.2.2]⟩

/-- Definitional unfolding of `e0NhdSubspace`. -/
lemma e0NhdSubspace_def :
    (e0NhdSubspace : Set (Fin 6 → ZMod 2)) = {y | y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0} := by
  unfold e0NhdSubspace; rfl

@[simp, grind =] lemma mem_e0NhdSubspace_iff (y : Fin 6 → ZMod 2) :
    y ∈ e0NhdSubspace ↔ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 := Iff.rfl

/-- `e0NhdSubspace` has dimension `3` over $\mathbb{F}_2$. -/
lemma finrank_e0NhdSubspace : Module.finrank (ZMod 2) e0NhdSubspace = 3 := by
  let e : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] e0NhdSubspace :=
    { toFun := fun c ↦ ⟨![c 0, 0, 0, 0, c 1, c 2], rfl, rfl, rfl⟩
      invFun := fun y ↦ ![y.1 0, y.1 4, y.1 5]
      map_add' := fun _ _ ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
      left_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun y ↦ Subtype.ext (by
        ext i; fin_cases i <;> first | rfl | exact y.2.1.symm | exact y.2.2.1.symm |
          exact y.2.2.2.symm) }
  rw [e.symm.finrank_eq, Module.finrank_fin_fun]

/-- `splitCayleyPairRel e0Vec6 y` characterizes membership of `y` in `e0NhdSubspace`. -/
lemma splitCayleyPairRel_e0_iff (y : Fin 6 → ZMod 2) :
    splitCayleyPairRel e0Vec6 y ↔ y ∈ e0NhdSubspace := by
  rw [splitCayleyPairRel_iff_coords, mem_e0NhdSubspace_iff]
  simp only [e0Vec6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul,
    mul_zero, zero_add, add_zero, mul_one, one_mul, true_and]
  exact ⟨fun ⟨h3, _, h2, h1⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h3, by simp [h1, h2, h3], h2, h1⟩⟩

/-- The set of edges of $\mathcal{H}(2)$ in $\mathrm{PG}(5, 2)$. -/
def splitCayleyGraph : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
  {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) |
    Module.finrank (ZMod 2) e = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, splitCayleyPairRel x y}

/-- Definitional unfolding of `splitCayleyGraph`. -/
lemma splitCayleyGraph_def : splitCayleyGraph = {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) |
    Module.finrank (ZMod 2) e = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, splitCayleyPairRel x y} := by
  unfold splitCayleyGraph; rfl

@[simp, grind =] lemma mem_splitCayleyGraph_iff (e : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    e ∈ splitCayleyGraph ↔
      Module.finrank (ZMod 2) e = 2 ∧ ∀ x ∈ e, ∀ y ∈ e, splitCayleyPairRel x y := Iff.rfl

/-- The split Cayley hexagon $\mathcal{H}(2)$ edge set is a subspace graph. -/
theorem isSubspaceGraph_splitCayleyGraph : IsSubspaceGraph splitCayleyGraph :=
  isSubspaceGraph_iff.mpr fun _ he ↦ he.1

/-- Natural incidence membership of $\mathrm{PG}(5, 2)$ vertices on edges of `splitCayleyGraph`.
-/
scoped instance instMembershipSplitCayley :
    Membership (Vertex (ZMod 2) (Fin 6 → ZMod 2))
      {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph} :=
  ⟨fun e X ↦ X.1 ≤ e.1⟩

@[simp, grind =] lemma mem_splitCayleyEdge_iff {X : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    {e : {e : Submodule (ZMod 2) (Fin 6 → ZMod 2) // e ∈ splitCayleyGraph}} :
    X ∈ e ↔ X.1 ≤ e.1 := Iff.rfl

end ModelDefs

section G2Transitivity

private def g2Swap : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun | x, 0 => x 3 | x, 1 => x 4 | x, 2 => x 5 | x, 3 => x 0 | x, 4 => x 1 | x, 5 => x 2
  invFun | x, 0 => x 3 | x, 1 => x 4 | x, 2 => x 5 | x, 3 => x 0 | x, 4 => x 1 | x, 5 => x 2
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

private def g2Cyc : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun | x, 0 => x 2 | x, 1 => x 0 | x, 2 => x 1 | x, 3 => x 5 | x, 4 => x 3 | x, 5 => x 4
  invFun | x, 0 => x 1 | x, 1 => x 2 | x, 2 => x 0 | x, 3 => x 4 | x, 4 => x 5 | x, 5 => x 3
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv _ := by ext i; fin_cases i <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

private def g2Trans : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun
    | x, 0 => x 0 + x 1 | x, 1 => x 1 | x, 2 => x 2
    | x, 3 => x 3 | x, 4 => x 4 + x 3 | x, 5 => x 5
  invFun
    | x, 0 => x 0 + x 1 | x, 1 => x 1 | x, 2 => x 2
    | x, 3 => x 3 | x, 4 => x 4 + x 3 | x, 5 => x 5
  map_add' _ _ := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> dsimp <;> ring
  left_inv _ := by ext i; fin_cases i <;> dsimp <;> rw [add_assoc, zmod_two_add_self, add_zero]
  right_inv _ := by ext i; fin_cases i <;> dsimp <;> rw [add_assoc, zmod_two_add_self, add_zero]

private def g2Shear : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun
    | x, 0 => x 0 | x, 1 => x 1 + x 5 | x, 2 => x 2 + x 4
    | x, 3 => x 3 + x 0 | x, 4 => x 4 | x, 5 => x 5
  invFun
    | x, 0 => x 0 | x, 1 => x 1 + x 5 | x, 2 => x 2 + x 4
    | x, 3 => x 3 + x 0 | x, 4 => x 4 | x, 5 => x 5
  map_add' _ _ := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> dsimp <;> ring
  left_inv _ := by ext i; fin_cases i <;> dsimp <;> rw [add_assoc, zmod_two_add_self, add_zero]
  right_inv _ := by ext i; fin_cases i <;> dsimp <;> rw [add_assoc, zmod_two_add_self, add_zero]

private lemma g2Swap_c (x : Fin 6 → ZMod 2) : g2Swap x 0 = x 3 ∧ g2Swap x 1 = x 4 ∧
    g2Swap x 2 = x 5 ∧ g2Swap x 3 = x 0 ∧ g2Swap x 4 = x 1 ∧ g2Swap x 5 = x 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma g2Cyc_c (x : Fin 6 → ZMod 2) : g2Cyc x 0 = x 2 ∧ g2Cyc x 1 = x 0 ∧
    g2Cyc x 2 = x 1 ∧ g2Cyc x 3 = x 5 ∧ g2Cyc x 4 = x 3 ∧ g2Cyc x 5 = x 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma g2Trans_c (x : Fin 6 → ZMod 2) : g2Trans x 0 = x 0 + x 1 ∧ g2Trans x 1 = x 1 ∧
    g2Trans x 2 = x 2 ∧ g2Trans x 3 = x 3 ∧ g2Trans x 4 = x 4 + x 3 ∧ g2Trans x 5 = x 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma g2Shear_c (x : Fin 6 → ZMod 2) : g2Shear x 0 = x 0 ∧ g2Shear x 1 = x 1 + x 5 ∧
    g2Shear x 2 = x 2 + x 4 ∧ g2Shear x 3 = x 3 + x 0 ∧ g2Shear x 4 = x 4 ∧ g2Shear x 5 = x 5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def g2Gen : Fin 4 → ((Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2))
  | 0 => g2Swap | 1 => g2Cyc | 2 => g2Trans | 3 => g2Shear

private lemma g2Gen_symp (i : Fin 4) (x y : Fin 6 → ZMod 2) :
    splitCayleySympVec (g2Gen i x) (g2Gen i y) = splitCayleySympVec x y := by
  fin_cases i <;> simp only [g2Gen, splitCayleySympVec_expand]
  · simp only [(g2Swap_c x).1, (g2Swap_c x).2.1, (g2Swap_c x).2.2.1, (g2Swap_c x).2.2.2.1,
      (g2Swap_c x).2.2.2.2.1, (g2Swap_c x).2.2.2.2.2, (g2Swap_c y).1, (g2Swap_c y).2.1,
      (g2Swap_c y).2.2.1, (g2Swap_c y).2.2.2.1, (g2Swap_c y).2.2.2.2.1, (g2Swap_c y).2.2.2.2.2]
    ring
  · simp only [(g2Cyc_c x).1, (g2Cyc_c x).2.1, (g2Cyc_c x).2.2.1, (g2Cyc_c x).2.2.2.1,
      (g2Cyc_c x).2.2.2.2.1, (g2Cyc_c x).2.2.2.2.2, (g2Cyc_c y).1, (g2Cyc_c y).2.1,
      (g2Cyc_c y).2.2.1, (g2Cyc_c y).2.2.2.1, (g2Cyc_c y).2.2.2.2.1, (g2Cyc_c y).2.2.2.2.2]
    ring
  · simp only [(g2Trans_c x).1, (g2Trans_c x).2.1, (g2Trans_c x).2.2.1, (g2Trans_c x).2.2.2.1,
      (g2Trans_c x).2.2.2.2.1, (g2Trans_c x).2.2.2.2.2, (g2Trans_c y).1, (g2Trans_c y).2.1,
      (g2Trans_c y).2.2.1, (g2Trans_c y).2.2.2.1, (g2Trans_c y).2.2.2.2.1, (g2Trans_c y).2.2.2.2.2]
    linear_combination zmod_two_add_self (x 1 * y 3) + zmod_two_add_self (x 3 * y 1)
  · simp only [(g2Shear_c x).1, (g2Shear_c x).2.1, (g2Shear_c x).2.2.1, (g2Shear_c x).2.2.2.1,
      (g2Shear_c x).2.2.2.2.1, (g2Shear_c x).2.2.2.2.2, (g2Shear_c y).1, (g2Shear_c y).2.1,
      (g2Shear_c y).2.2.1, (g2Shear_c y).2.2.2.1, (g2Shear_c y).2.2.2.2.1, (g2Shear_c y).2.2.2.2.2]
    linear_combination zmod_two_add_self (x 0 * y 0) + zmod_two_add_self (x 4 * y 5) +
      zmod_two_add_self (x 5 * y 4)

private lemma g2Swap_pairRel {x y : Fin 6 → ZMod 2} :
    splitCayleyPairRel (g2Swap x) (g2Swap y) ↔ splitCayleyPairRel x y := by
  suffices h : ∀ p q, splitCayleyPairRel p q → splitCayleyPairRel (g2Swap p) (g2Swap q) from
    ⟨fun hxy ↦ by
      have hid : ∀ z, g2Swap (g2Swap z) = z := fun z ↦ g2Swap.left_inv z
      have h' := h _ _ hxy; rwa [hid, hid] at h', h x y⟩
  intro p q hpq; rw [splitCayleyPairRel_iff_coords] at hpq ⊢
  rcases hpq with ⟨h1, h2, c0, c1, c2, d0, d1, d2⟩
  simp only [(g2Swap_c p).1, (g2Swap_c p).2.1, (g2Swap_c p).2.2.1, (g2Swap_c p).2.2.2.1,
    (g2Swap_c p).2.2.2.2.1, (g2Swap_c p).2.2.2.2.2, (g2Swap_c q).1, (g2Swap_c q).2.1,
    (g2Swap_c q).2.2.1, (g2Swap_c q).2.2.2.1, (g2Swap_c q).2.2.2.2.1, (g2Swap_c q).2.2.2.2.2]
  exact ⟨by linear_combination h2, by linear_combination h1, by linear_combination d0,
    by linear_combination d1, by linear_combination d2, by linear_combination c0,
    by linear_combination c1, by linear_combination c2⟩

private lemma g2Cyc_pairRel {x y : Fin 6 → ZMod 2} :
    splitCayleyPairRel (g2Cyc x) (g2Cyc y) ↔ splitCayleyPairRel x y := by
  suffices h : ∀ p q, splitCayleyPairRel p q → splitCayleyPairRel (g2Cyc p) (g2Cyc q) from
    ⟨fun hxy ↦ by
      have hid : ∀ z, g2Cyc (g2Cyc (g2Cyc z)) = z := fun z ↦ by ext i; fin_cases i <;> rfl
      have h3 := h _ _ (h _ _ hxy); rwa [hid, hid] at h3, h x y⟩
  intro p q hpq; rw [splitCayleyPairRel_iff_coords] at hpq ⊢
  rcases hpq with ⟨h1, h2, c0, c1, c2, d0, d1, d2⟩
  simp only [(g2Cyc_c p).1, (g2Cyc_c p).2.1, (g2Cyc_c p).2.2.1, (g2Cyc_c p).2.2.2.1,
    (g2Cyc_c p).2.2.2.2.1, (g2Cyc_c p).2.2.2.2.2, (g2Cyc_c q).1, (g2Cyc_c q).2.1,
    (g2Cyc_c q).2.2.1, (g2Cyc_c q).2.2.2.1, (g2Cyc_c q).2.2.2.2.1, (g2Cyc_c q).2.2.2.2.2]
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination c2,
    by linear_combination c0, by linear_combination c1, by linear_combination d2,
    by linear_combination d0, by linear_combination d1⟩

private lemma g2Trans_pairRel {x y : Fin 6 → ZMod 2} :
    splitCayleyPairRel (g2Trans x) (g2Trans y) ↔ splitCayleyPairRel x y := by
  suffices h : ∀ p q, splitCayleyPairRel p q → splitCayleyPairRel (g2Trans p) (g2Trans q) from
    ⟨fun hxy ↦ by
      have hid : ∀ z, g2Trans (g2Trans z) = z := fun z ↦ g2Trans.left_inv z
      have h' := h _ _ hxy; rwa [hid, hid] at h', h x y⟩
  intro p q hpq; rw [splitCayleyPairRel_iff_coords] at hpq ⊢
  rcases hpq with ⟨h1, h2, c0, c1, c2, d0, d1, d2⟩
  simp only [(g2Trans_c p).1, (g2Trans_c p).2.1, (g2Trans_c p).2.2.1, (g2Trans_c p).2.2.2.1,
    (g2Trans_c p).2.2.2.2.1, (g2Trans_c p).2.2.2.2.2, (g2Trans_c q).1, (g2Trans_c q).2.1,
    (g2Trans_c q).2.2.1, (g2Trans_c q).2.2.2.1, (g2Trans_c q).2.2.2.2.1, (g2Trans_c q).2.2.2.2.2]
  have hdp : (p 0 + p 1) * p 3 + p 1 * (p 4 + p 3) + p 2 * p 5 =
      p 0 * p 3 + p 1 * p 4 + p 2 * p 5 := by linear_combination zmod_two_add_self (p 1 * p 3)
  have hdq : (q 0 + q 1) * q 3 + q 1 * (q 4 + q 3) + q 2 * q 5 =
      q 0 * q 3 + q 1 * q 4 + q 2 * q 5 := by linear_combination zmod_two_add_self (q 1 * q 3)
  rw [hdp, hdq]
  exact ⟨by linear_combination h1 + zmod_two_add_self (p 1 * q 3),
    by linear_combination h2 + zmod_two_add_self (p 3 * q 1), by linear_combination c0 + c1,
    by linear_combination c1, by linear_combination c2 + zmod_two_add_self (p 3 * q 3),
    by linear_combination d0, by linear_combination d0 + d1,
    by linear_combination d2 + zmod_two_add_self (p 1 * q 1)⟩

private lemma g2Shear_pairRel {x y : Fin 6 → ZMod 2} :
    splitCayleyPairRel (g2Shear x) (g2Shear y) ↔ splitCayleyPairRel x y := by
  suffices h : ∀ p q, splitCayleyPairRel p q → splitCayleyPairRel (g2Shear p) (g2Shear q) from
    ⟨fun hxy ↦ by
      have hid : ∀ z, g2Shear (g2Shear z) = z := fun z ↦ g2Shear.left_inv z
      have h' := h _ _ hxy; rwa [hid, hid] at h', h x y⟩
  intro p q hpq; rw [splitCayleyPairRel_iff_coords] at hpq ⊢
  rcases hpq with ⟨h1, h2, c0, c1, c2, d0, d1, d2⟩
  simp only [(g2Shear_c p).1, (g2Shear_c p).2.1, (g2Shear_c p).2.2.1, (g2Shear_c p).2.2.2.1,
    (g2Shear_c p).2.2.2.2.1, (g2Shear_c p).2.2.2.2.2, (g2Shear_c q).1, (g2Shear_c q).2.1,
    (g2Shear_c q).2.2.1, (g2Shear_c q).2.2.2.1, (g2Shear_c q).2.2.2.2.1, (g2Shear_c q).2.2.2.2.2]
  have hpq0 := zmod_two_add_self (p 0 * q 0)
  have hz04 := zmod_two_add_self (p 0 * q 4); have hz40 := zmod_two_add_self (p 4 * q 0)
  have hz05 := zmod_two_add_self (p 0 * q 5); have hz50 := zmod_two_add_self (p 5 * q 0)
  have hdp : p 0 * (p 3 + p 0) + (p 1 + p 5) * p 4 + (p 2 + p 4) * p 5 =
      p 0 * p 3 + p 1 * p 4 + p 2 * p 5 + p 0 := by
    linear_combination zmod_two_mul_self (p 0) + zmod_two_add_self (p 4 * p 5)
  have hdq : q 0 * (q 3 + q 0) + (q 1 + q 5) * q 4 + (q 2 + q 4) * q 5 =
      q 0 * q 3 + q 1 * q 4 + q 2 * q 5 + q 0 := by
    linear_combination zmod_two_mul_self (q 0) + zmod_two_add_self (q 4 * q 5)
  have h2z : (2 : ZMod 2) = 0 := by decide
  rw [hdp, hdq]
  refine ⟨by linear_combination h1 + c0 + hpq0, by linear_combination h2 + c0 + hpq0,
    by linear_combination c0 + hpq0, by linear_combination c1 + d2 + hz05 + hz50,
    by linear_combination c2 + d1 + hz04 + hz40, ?_, by linear_combination d1 + hz04 + hz40,
    by linear_combination d2 + hz05 + hz50⟩
  have hsum0 : ((p 0 * p 3 + p 1 * p 4 + p 2 * p 5) * q 3 +
      (q 0 * q 3 + q 1 * q 4 + q 2 * q 5) * p 3 + (p 1 * q 2 + p 2 * q 1)) +
    ((p 0 * p 3 + p 1 * p 4 + p 2 * p 5) * q 0 +
      (q 0 * q 3 + q 1 * q 4 + q 2 * q 5) * p 0 + (p 4 * q 5 + p 5 * q 4)) +
    ((p 0 * p 3 + p 1 * p 4 + p 2 * p 5) * (q 0 * q 3 + q 1 * q 4 + q 2 * q 5) +
      (p 0 * q 3 + p 1 * q 4 + p 2 * q 5)) +
    ((p 0 * p 3 + p 1 * p 4 + p 2 * p 5) * (q 0 * q 3 + q 1 * q 4 + q 2 * q 5) +
      (p 3 * q 0 + p 4 * q 1 + p 5 * q 2)) = 0 := by rw [d0, c0, h1, h2]; ring
  rw [← hsum0]; ring_nf; simp [h2z]

private lemma g2Gen_pairRel (i : Fin 4) (y z : Fin 6 → ZMod 2) :
    splitCayleyPairRel (g2Gen i y) (g2Gen i z) ↔ splitCayleyPairRel y z := by
  fin_cases i; exacts [g2Swap_pairRel, g2Cyc_pairRel, g2Trans_pairRel, g2Shear_pairRel]

private def g2ParentOp : Fin 64 → Fin 4 :=
  ![0, 0, 1, 0, 1, 1, 1, 0, 0, 3, 1, 0, 2, 3, 1, 3, 1, 1, 1, 2, 3, 3, 3, 2, 2, 2, 2, 2, 3, 3, 3, 3,
    1, 0, 3, 2, 1, 1, 3, 2, 1, 3, 3, 0, 1, 3, 3, 3, 1, 1, 1, 2, 0, 0, 3, 2, 2, 2, 1, 2, 2, 1, 3, 2]

private def g2ToE0Equiv : ℕ → (Fin 6 → ZMod 2) → (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2)
  | 0, _ => LinearEquiv.refl (ZMod 2) (Fin 6 → ZMod 2)
  | n + 1, x => if x = e0Vec6 then LinearEquiv.refl (ZMod 2) (Fin 6 → ZMod 2)
    else let s := g2Gen (g2ParentOp (vec6Equiv x)); s.trans (g2ToE0Equiv n (s x))

private def g2StepBit (op : Fin 4) (k : Fin 64) : Fin 64 :=
  let b0 := k.1 % 2; let b1 := (k.1 / 2) % 2; let b2 := (k.1 / 4) % 2
  let b3 := (k.1 / 8) % 2; let b4 := (k.1 / 16) % 2; let b5 := (k.1 / 32) % 2
  match op with
  | 0 => ⟨b3 + 2 * b4 + 4 * b5 + 8 * b0 + 16 * b1 + 32 * b2, by omega⟩
  | 1 => ⟨b2 + 2 * b0 + 4 * b1 + 8 * b5 + 16 * b3 + 32 * b4, by omega⟩
  | 2 => ⟨(b0 + b1) % 2 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * ((b4 + b3) % 2) + 32 * b5, by omega⟩
  | 3 => ⟨b0 + 2 * ((b1 + b5) % 2) + 4 * ((b2 + b4) % 2) + 8 * ((b3 + b0) % 2) +
      16 * b4 + 32 * b5, by omega⟩

private lemma g2StepBit_eq (op : Fin 4) (k : Fin 64) :
    vec6Equiv (g2Gen op (vec6Equiv.symm k)) = g2StepBit op k := by
  fin_cases op <;> revert k <;> decide

private def g2ToE0StepVec : ℕ → Fin 64 → Fin 64
  | 0, k => k
  | n + 1, k => if k = 1 then k else g2ToE0StepVec n (g2StepBit (g2ParentOp k) k)

private lemma g2ToE0Equiv_succ_eq {n : ℕ} {x : Fin 6 → ZMod 2} (hx : x = e0Vec6) :
    g2ToE0Equiv (n + 1) x = LinearEquiv.refl (ZMod 2) (Fin 6 → ZMod 2) := by
  rw [g2ToE0Equiv]; split_ifs; rfl

private lemma g2ToE0Equiv_succ_ne {n : ℕ} {x : Fin 6 → ZMod 2} (hx : x ≠ e0Vec6) :
    g2ToE0Equiv (n + 1) x = (g2Gen (g2ParentOp (vec6Equiv x))).trans
      (g2ToE0Equiv n (g2Gen (g2ParentOp (vec6Equiv x)) x)) := by
  rw [g2ToE0Equiv]; split_ifs with h
  · exact (hx h).elim
  · rfl

private lemma g2ToE0StepVec_eq (n : ℕ) (x : Fin 6 → ZMod 2) :
    g2ToE0StepVec n (vec6Equiv x) = vec6Equiv (g2ToE0Equiv n x x) := by
  have he0 : vec6Equiv e0Vec6 = 1 := by decide
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases hx : x = e0Vec6
    · rw [g2ToE0Equiv_succ_eq hx, hx]; simp only [g2ToE0StepVec, he0, ↓reduceIte]; rfl
    · have hk : vec6Equiv x ≠ 1 := fun h ↦ hx (vec6Equiv.injective (h.trans he0.symm))
      rw [g2ToE0Equiv_succ_ne hx, g2ToE0StepVec]; split_ifs with h1
      · exact (hk h1).elim
      · dsimp only [LinearEquiv.trans_apply]
        rw [← g2StepBit_eq, Equiv.symm_apply_apply]; exact ih _

private lemma g2ToE0StepVec_six (k : Fin 64) (hk : k ≠ 0) :
    g2ToE0StepVec 6 k = vec6Equiv e0Vec6 := by revert k; decide

private lemma g2ToE0Equiv_preserves (n : ℕ) (x : Fin 6 → ZMod 2) :
    (∀ y z, splitCayleySympVec (g2ToE0Equiv n x y) (g2ToE0Equiv n x z) =
      splitCayleySympVec y z) ∧
    (∀ y z, splitCayleyPairRel (g2ToE0Equiv n x y) (g2ToE0Equiv n x z) ↔
      splitCayleyPairRel y z) := by
  induction n generalizing x with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
  | succ n ih =>
    by_cases hx : x = e0Vec6
    · rw [g2ToE0Equiv_succ_eq hx]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
    · rw [g2ToE0Equiv_succ_ne hx]
      have hs_s := g2Gen_symp (g2ParentOp (vec6Equiv x))
      have hs_p := g2Gen_pairRel (g2ParentOp (vec6Equiv x))
      obtain ⟨ihs, ihp⟩ := ih (g2Gen (g2ParentOp (vec6Equiv x)) x)
      refine ⟨fun y z ↦ ?_, fun y z ↦ ?_⟩ <;> simp only [LinearEquiv.trans_apply]
      · exact (ihs _ _).trans (hs_s y z)
      · exact (ihp _ _).trans (hs_p y z)

private lemma equiv_preserves_to_symm (f : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2))
    (hfs : ∀ y z, splitCayleySympVec (f y) (f z) = splitCayleySympVec y z)
    (hfp : ∀ y z, splitCayleyPairRel (f y) (f z) ↔ splitCayleyPairRel y z)
    {x : Fin 6 → ZMod 2} (hfx : f x = e0Vec6) :
    ∃ e : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2), e e0Vec6 = x ∧
      (∀ y z, splitCayleySympVec (e y) (e z) = splitCayleySympVec y z) ∧
      (∀ y z, splitCayleyPairRel (e y) (e z) ↔ splitCayleyPairRel y z) ∧
      (Submodule.map e.toLinearMap) '' splitCayleyGraph = splitCayleyGraph := by
  have hsymm_s : ∀ y z, splitCayleySympVec (f.symm y) (f.symm z) = splitCayleySympVec y z :=
    fun y z ↦ by
      have h := hfs (f.symm y) (f.symm z); rw [f.apply_symm_apply, f.apply_symm_apply] at h
      exact h.symm
  have hsymm_p : ∀ y z, splitCayleyPairRel (f.symm y) (f.symm z) ↔ splitCayleyPairRel y z :=
    fun y z ↦ by
      have h := hfp (f.symm y) (f.symm z); rw [f.apply_symm_apply, f.apply_symm_apply] at h
      exact h.symm
  refine ⟨f.symm, f.symm_apply_eq.mpr hfx.symm, hsymm_s, hsymm_p, ?_⟩; ext U
  have himg : ∀ (g : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2)),
      (∀ y z, splitCayleyPairRel (g y) (g z) ↔ splitCayleyPairRel y z) →
      ∀ V : Submodule (ZMod 2) (Fin 6 → ZMod 2),
        V.map g.toLinearMap ∈ splitCayleyGraph ↔ V ∈ splitCayleyGraph := fun g hg V ↦ by
    simp only [mem_splitCayleyGraph_iff, LinearEquiv.finrank_map_eq, and_congr_right_iff]
    intro _; exact ⟨fun hV p hp q hq ↦ (hg p q).mp (hV _ (Submodule.mem_map_of_mem hp) _
        (Submodule.mem_map_of_mem hq)),
      fun hV _ ⟨p, hp, hp'⟩ _ ⟨q, hq, hq'⟩ ↦ hp' ▸ hq' ▸ (hg p q).mpr (hV p hp q hq)⟩
  simp only [Set.mem_image]
  refine ⟨?_, fun hU ↦ ⟨U.map f.toLinearMap, (himg f hfp U).mpr hU, ?_⟩⟩
  · rintro ⟨V, hV, rfl⟩; exact (himg f.symm hsymm_p V).mpr hV
  · ext z; simp

private lemma exists_g2_equiv_of_ne_zero {x : Fin 6 → ZMod 2} (hx : x ≠ 0) :
    ∃ e : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2), e e0Vec6 = x ∧
      (∀ y z, splitCayleySympVec (e y) (e z) = splitCayleySympVec y z) ∧
      (∀ y z, splitCayleyPairRel (e y) (e z) ↔ splitCayleyPairRel y z) ∧
      (Submodule.map e.toLinearMap) '' splitCayleyGraph = splitCayleyGraph := by
  have hk : vec6Equiv x ≠ 0 := fun h ↦ hx (vec6Equiv.injective (h.trans (by decide)))
  have hfx : g2ToE0Equiv 6 x x = e0Vec6 := by
    apply vec6Equiv.injective; rw [← g2ToE0StepVec_eq, g2ToE0StepVec_six _ hk]
  obtain ⟨hfs, hfp⟩ := g2ToE0Equiv_preserves 6 x
  exact equiv_preserves_to_symm (g2ToE0Equiv 6 x) hfs hfp hfx

end G2Transitivity

section AdjacencyAndRegularity

private lemma splitCayleyPairRel_add_self_right {x y : Fin 6 → ZMod 2}
    (hxy : splitCayleyPairRel x y) : splitCayleyPairRel x (x + y) := by
  by_cases hx : x = 0
  · subst hx; simpa using hxy
  · obtain ⟨e, he0, -, hep, -⟩ := exists_g2_equiv_of_ne_zero hx
    rw [← he0, ← e.apply_symm_apply y, ← map_add, hep, splitCayleyPairRel_e0_iff]
    rw [← he0, ← e.apply_symm_apply y, hep, splitCayleyPairRel_e0_iff] at hxy
    exact e0NhdSubspace.add_mem ⟨rfl, rfl, rfl⟩ hxy

private lemma mem_splitCayleyGraph_span_pair {x y : Fin 6 → ZMod 2} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) (hrel : splitCayleyPairRel x y) :
    Submodule.span (ZMod 2) {x, y} ∈ splitCayleyGraph := by
  have hX : lineVertex (ZMod 2) hx ≠ lineVertex (ZMod 2) hy := by
    rw [ne_eq, lineVertex_eq_iff_zmod_two]; exact hxy
  refine ⟨by rw [← span_pair_eq_sup_zmod_two hx hy]; exact finrank_sup_vertex hX,
    fun p hp q hq ↦ ?_⟩
  rw [mem_span_pair_zmod_two] at hp hq
  have hqx : splitCayleyPairRel x q := by
    rcases hq with h | h | h | h <;> rw [h]
    exacts [splitCayleyPairRel_zero_right x, splitCayleyPairRel_self x, hrel,
      splitCayleyPairRel_add_self_right hrel]
  rcases hp with h | h | h | h <;> rw [h]
  · rw [splitCayleyPairRel_comm]; exact splitCayleyPairRel_zero_right q
  · exact hqx
  · rcases hq with h' | h' | h' | h' <;> rw [h']
    · exact splitCayleyPairRel_zero_right y
    · exact splitCayleyPairRel_comm.mp hrel
    · exact splitCayleyPairRel_self y
    · rw [add_comm x y]; exact splitCayleyPairRel_add_self_right (splitCayleyPairRel_comm.mp hrel)
  · rcases hq with h' | h' | h' | h' <;> rw [h']
    · exact splitCayleyPairRel_zero_right (x + y)
    · exact splitCayleyPairRel_comm.mp (splitCayleyPairRel_add_self_right hrel)
    · rw [add_comm x y]
      exact splitCayleyPairRel_comm.mp
        (splitCayleyPairRel_add_self_right (splitCayleyPairRel_comm.mp hrel))
    · exact splitCayleyPairRel_self (x + y)

/-- Adjacency in `splitCayleyGraph` is characterized by distinctness and `splitCayleyPairRel`.
-/
theorem adj_splitCayleyGraph_iff {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)} :
    Adj splitCayleyGraph X Y ↔ X ≠ Y ∧
      splitCayleyPairRel (nonzeroVec6EquivVertex.symm X).1
        (nonzeroVec6EquivVertex.symm Y).1 := by
  rw [adj_iff]
  refine ⟨fun ⟨hne, hm⟩ ↦ ⟨hne, hm.2 _ ((le_sup_left : X.1 ≤ X.1 ⊔ Y.1) (by
    rw [← span_nonzeroVec6EquivVertex_symm X]; exact Submodule.mem_span_singleton_self _))
    _ ((le_sup_right : Y.1 ≤ X.1 ⊔ Y.1) (by
    rw [← span_nonzeroVec6EquivVertex_symm Y]; exact Submodule.mem_span_singleton_self _))⟩, ?_⟩
  rintro ⟨hne, hrel⟩
  have hsup : X.1 ⊔ Y.1 = Submodule.span (ZMod 2)
      {(nonzeroVec6EquivVertex.symm X).1, (nonzeroVec6EquivVertex.symm Y).1} := by
    rw [← span_nonzeroVec6EquivVertex_symm X, ← span_nonzeroVec6EquivVertex_symm Y,
      ← coe_lineVertex (K := ZMod 2) (nonzeroVec6EquivVertex.symm X).2,
      ← coe_lineVertex (K := ZMod 2) (nonzeroVec6EquivVertex.symm Y).2]
    exact span_pair_eq_sup_zmod_two (nonzeroVec6EquivVertex.symm X).2
      (nonzeroVec6EquivVertex.symm Y).2
  exact ⟨hne, hsup ▸ mem_splitCayleyGraph_span_pair (nonzeroVec6EquivVertex.symm X).2
    (nonzeroVec6EquivVertex.symm Y).2 (fun heq ↦ hne (nonzeroVec6_inj heq)) hrel⟩

/-- Closed neighborhood membership in `splitCayleyGraph` equals `splitCayleyPairRel`. -/
theorem mem_closedNhd_splitCayleyGraph_iff {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)} :
    Y ∈ closedNhd splitCayleyGraph X ↔
      splitCayleyPairRel (nonzeroVec6EquivVertex.symm X).1
        (nonzeroVec6EquivVertex.symm Y).1 := by
  rw [mem_closedNhd_iff, adj_splitCayleyGraph_iff]
  refine ⟨?_, fun hrel ↦ by
    by_cases hXY : Y = X
    · exact Or.inl hXY
    · exact Or.inr ⟨Ne.symm hXY, hrel⟩⟩
  rintro (rfl | ⟨-, hrel⟩)
  · exact splitCayleyPairRel_self _
  · exact hrel

/-- The split Cayley hexagon $\mathcal{H}(2)$ subspace graph `splitCayleyGraph` is $2$-regular. -/
theorem isRegular_splitCayleyGraph : IsRegular splitCayleyGraph 2 := by
  refine isRegular_iff.mpr ⟨isSubspaceGraph_splitCayleyGraph, fun X ↦ ?_⟩
  obtain ⟨e, he0, -, hep, -⟩ := exists_g2_equiv_of_ne_zero (nonzeroVec6EquivVertex.symm X).2
  refine ⟨e0NhdSubspace.map e.toLinearMap, by rw [e.finrank_map_eq, finrank_e0NhdSubspace],
    fun Y ↦ ?_⟩
  rw [mem_closedNhd_splitCayleyGraph_iff, vertex_le_iff_nonzeroVec6_mem]
  let y := (nonzeroVec6EquivVertex.symm Y).1
  change splitCayleyPairRel (nonzeroVec6EquivVertex.symm X).1 y ↔
    y ∈ e0NhdSubspace.map e.toLinearMap
  rw [← he0, ← e.apply_symm_apply y, hep, splitCayleyPairRel_e0_iff]
  exact ⟨fun h ↦ ⟨e.symm y, h, by simp⟩, fun ⟨z, hz, hez⟩ ↦ by
    have hz' : z = e.symm y := e.eq_symm_apply.mpr (by simpa using hez); rwa [← hz']⟩

/-- The split Cayley hexagon $\mathcal{H}(2)$ has exactly $63$ edges. -/
theorem ncard_splitCayleyGraph : splitCayleyGraph.ncard = 63 := by
  have h := isRegular_splitCayleyGraph.ncard_edges_eq_div
  rw [ZMod.card, Module.finrank_fin_fun] at h
  have hq2 : qBinom 2 2 1 = 3 := by decide
  have hq6 : qBinom 2 6 1 = 63 := by decide
  rw [hq2, hq6] at h; exact h

/-- The closed neighborhood subspace of `splitCayleyGraph` at `⟨e0Vec6⟩` is `e0NhdSubspace`. -/
theorem nhdSubspace_splitCayley_e0 :
    isRegular_splitCayleyGraph.nhdSubspace (lineVertex (ZMod 2) e0Vec6_ne_zero) =
      e0NhdSubspace := by
  refine (isRegular_splitCayleyGraph.nhdSubspace_unique ?_).symm; intro Y
  rw [mem_closedNhd_splitCayleyGraph_iff, vertex_le_iff_nonzeroVec6_mem,
    nonzeroVec6EquivVertex_symm_lineVertex e0Vec6_ne_zero, splitCayleyPairRel_e0_iff]

/-- Every vertex `X` of $\mathrm{PG}(5, 2)$ is the image of `⟨e0Vec6⟩` under a linear equivalence
preserving `splitCayleySympVec`, `splitCayleyPairRel`, and `splitCayleyGraph`. -/
theorem exists_g2_vertex_equiv (X : Vertex (ZMod 2) (Fin 6 → ZMod 2)) :
    ∃ e : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2),
      mapVertex e (lineVertex (ZMod 2) e0Vec6_ne_zero) = X ∧
      (∀ y z, splitCayleySympVec (e y) (e z) = splitCayleySympVec y z) ∧
      (∀ y z, splitCayleyPairRel (e y) (e z) ↔ splitCayleyPairRel y z) ∧
      (Submodule.map e.toLinearMap) '' splitCayleyGraph = splitCayleyGraph ∧
      isRegular_splitCayleyGraph.nhdSubspace X = e0NhdSubspace.map e.toLinearMap := by
  obtain ⟨e, he0, hes, hep, heimg⟩ := exists_g2_equiv_of_ne_zero (nonzeroVec6EquivVertex.symm X).2
  have hmap : mapVertex e (lineVertex (ZMod 2) e0Vec6_ne_zero) = X := by
    apply Subtype.ext; rw [coe_mapVertex, coe_lineVertex, Submodule.map_span, Set.image_singleton,
      LinearEquiv.coe_coe, he0, span_nonzeroVec6EquivVertex_symm X]
  refine ⟨e, hmap, hes, hep, heimg, ?_⟩
  have hnhd := isRegular_splitCayleyGraph.nhdSubspace_map isRegular_splitCayleyGraph e heimg
    (lineVertex (ZMod 2) e0Vec6_ne_zero)
  rwa [hmap, nhdSubspace_splitCayley_e0] at hnhd

/-- Representative vector compatibility under `mapVertex e ⟨e0Vec6⟩ = X`. -/
theorem nonzeroVec6_mapVertex_e0
    {X : Vertex (ZMod 2) (Fin 6 → ZMod 2)} {e : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2)}
    (he0 : mapVertex e (lineVertex (ZMod 2) e0Vec6_ne_zero) = X) :
    (nonzeroVec6EquivVertex.symm X).1 = e e0Vec6 := by
  have hm : e e0Vec6 ∈ X.1 := by
    rw [← he0, coe_mapVertex, coe_lineVertex]
    exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
  exact ((mem_vertex_iff_eq_zero_or_nonzeroVec6 X _).mp hm).resolve_left
    (by simp [e0Vec6_ne_zero]) |>.symm

/-- Adjacent vertices in `splitCayleyGraph` are symplectically orthogonal. -/
theorem symp_eq_zero_of_adj {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    (hadj : Adj splitCayleyGraph X Y) : splitCayleySymplecticForm X Y = 0 := by
  obtain ⟨e, he0, hes, hep, -, -⟩ := exists_g2_vertex_equiv X
  have hx := nonzeroVec6_mapVertex_e0 he0
  have hy_rel : splitCayleyPairRel e0Vec6 (e.symm (nonzeroVec6EquivVertex.symm Y).1) := by
    have hrel := (adj_splitCayleyGraph_iff.mp hadj).2
    rwa [hx, ← e.apply_symm_apply (nonzeroVec6EquivVertex.symm Y).1, hep] at hrel
  rw [splitCayleyPairRel_e0_iff, mem_e0NhdSubspace_iff] at hy_rel
  rw [splitCayleySymplecticForm_def, hx, ← e.apply_symm_apply (nonzeroVec6EquivVertex.symm Y).1,
    hes, splitCayleySympVec_expand]; simp [e0Vec6, hy_rel.2.2]

end AdjacencyAndRegularity

section CommonNeighborsAndQDeza

private def e0Nhd7 : List (Fin 6 → ZMod 2) :=
  [![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
   ![1, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 1, 1]]

private lemma e0Nhd7_nodup : e0Nhd7.Nodup := by decide

private lemma mem_e0Nhd7_iff (z : Fin 6 → ZMod 2) :
    z ∈ e0Nhd7 ↔ z ≠ 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 := by revert z; decide

private lemma e0Nhd7_countP (y : Fin 6 → ZMod 2) (hy0 : y ≠ 0) (hye0 : y ≠ e0Vec6) :
    e0Nhd7.countP (fun z ↦ decide (z ≠ e0Vec6 ∧ z ≠ y) && splitCayleyPairRelB y z) =
      if y 3 = 0 then 1 else 0 := by revert y; decide

private lemma commonNeighbors_e0_aux (Y : Vertex (ZMod 2) (Fin 6 → ZMod 2))
    (hne : lineVertex (ZMod 2) e0Vec6_ne_zero ≠ Y) :
    ((simpleGraph splitCayleyGraph).commonNeighbors
      (lineVertex (ZMod 2) e0Vec6_ne_zero) Y).ncard =
      if splitCayleySymplecticForm (lineVertex (ZMod 2) e0Vec6_ne_zero) Y = 0 then 1 else 0 := by
  let E0 := lineVertex (ZMod 2) e0Vec6_ne_zero; set y := (nonzeroVec6EquivVertex.symm Y).1
  have hy0 : y ≠ 0 := (nonzeroVec6EquivVertex.symm Y).2
  have hye0 : y ≠ e0Vec6 := fun h ↦ hne (nonzeroVec6_inj (by
    rw [nonzeroVec6EquivVertex_symm_lineVertex e0Vec6_ne_zero]; exact h.symm))
  have hsymp_y : splitCayleySymplecticForm E0 Y = y 3 := by
    rw [splitCayleySymplecticForm_def, nonzeroVec6EquivVertex_symm_lineVertex e0Vec6_ne_zero]
    simp [splitCayleySympVec_expand, e0Vec6, y]
  let p : (Fin 6 → ZMod 2) → Bool :=
    fun z ↦ decide (z ≠ e0Vec6 ∧ z ≠ y) && splitCayleyPairRelB y z
  have hmem_cn : ∀ z : Fin 6 → ZMod 2, z ∈ e0Nhd7 ∧ p z = true ↔ ∃ hz : z ≠ 0,
      lineVertex (ZMod 2) hz ∈ (simpleGraph splitCayleyGraph).commonNeighbors E0 Y := by
    intro z; simp only [p, Bool.and_eq_true, decide_eq_true_eq, splitCayleyPairRelB_iff,
      mem_e0Nhd7_iff, SimpleGraph.mem_commonNeighbors, simpleGraph_adj, adj_splitCayleyGraph_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hz0, hz1, hz2, hz3⟩, ⟨hze0, hzy⟩, hrel_yz⟩
      refine ⟨hz0, ⟨fun h ↦ hze0 ?_, ?_⟩, ⟨fun h ↦ hzy ?_, ?_⟩⟩
      · have h' := congrArg (fun Z : Vertex _ _ ↦ (nonzeroVec6EquivVertex.symm Z).1) h
        rw [nonzeroVec6EquivVertex_symm_lineVertex e0Vec6_ne_zero,
          nonzeroVec6EquivVertex_symm_lineVertex hz0] at h'; exact h'.symm
      · rw [nonzeroVec6EquivVertex_symm_lineVertex e0Vec6_ne_zero,
          nonzeroVec6EquivVertex_symm_lineVertex hz0, splitCayleyPairRel_e0_iff,
          mem_e0NhdSubspace_iff]
        exact ⟨hz1, hz2, hz3⟩
      · have h' := congrArg (fun Z : Vertex _ _ ↦ (nonzeroVec6EquivVertex.symm Z).1) h
        rw [nonzeroVec6EquivVertex_symm_lineVertex hz0] at h'; exact h'.symm
      · rw [nonzeroVec6EquivVertex_symm_lineVertex hz0]; exact hrel_yz
    · rintro ⟨hz0, ⟨hne1, hrel1⟩, ⟨hne2, hrel2⟩⟩
      rw [nonzeroVec6EquivVertex_symm_lineVertex hz0] at hrel1 hrel2
      rw [nonzeroVec6EquivVertex_symm_lineVertex e0Vec6_ne_zero, splitCayleyPairRel_e0_iff,
        mem_e0NhdSubspace_iff] at hrel1
      have hze0 : z ≠ e0Vec6 := fun h ↦ hne1 (nonzeroVec6_inj (by
        rw [nonzeroVec6EquivVertex_symm_lineVertex hz0,
          nonzeroVec6EquivVertex_symm_lineVertex e0Vec6_ne_zero]; exact h.symm))
      have hzy : z ≠ y := fun h ↦ hne2 (nonzeroVec6_inj (by
        rw [nonzeroVec6EquivVertex_symm_lineVertex hz0]; exact h.symm))
      exact ⟨⟨hz0, hrel1⟩, ⟨hze0, hzy⟩, hrel2⟩
  have hbij : ((simpleGraph splitCayleyGraph).commonNeighbors E0 Y).ncard =
      (e0Nhd7.filter p).length := by
    rw [← List.toFinset_card_of_nodup (e0Nhd7_nodup.filter p), ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun Z _ ↦ (nonzeroVec6EquivVertex.symm Z).1)
      (fun Z hZ ↦ ?_) (fun _ _ _ _ h ↦ nonzeroVec6_inj h) (fun z hz ↦ ?_)
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter]
      refine (hmem_cn _).mpr ⟨(nonzeroVec6EquivVertex.symm Z).2, ?_⟩
      convert hZ using 1; apply Subtype.ext; rw [coe_lineVertex, span_nonzeroVec6EquivVertex_symm]
    · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hz
      obtain ⟨hz0, hZ⟩ := (hmem_cn z).mp hz
      exact ⟨lineVertex (ZMod 2) hz0, hZ, nonzeroVec6EquivVertex_symm_lineVertex hz0⟩
  rw [hbij, ← List.countP_eq_length_filter, e0Nhd7_countP y hy0 hye0, hsymp_y]

/-- For distinct vertices `X ≠ Y` in `splitCayleyGraph`, the number of common neighbors is `1`
if `splitCayleySymplecticForm X Y = 0` and `0` otherwise. -/
theorem commonNeighbors_splitCayleyGraph_eq
    {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)} (hne : X ≠ Y) :
    ((simpleGraph splitCayleyGraph).commonNeighbors X Y).ncard =
      if splitCayleySymplecticForm X Y = 0 then 1 else 0 := by
  obtain ⟨e, he0, hes, -, heimg, -⟩ := exists_g2_vertex_equiv X
  let iso := simpleGraphIsoOfLinearEquiv e heimg; let Y' := iso.symm Y
  have hY_eq : iso Y' = Y := iso.apply_symm_apply Y
  have hne' : lineVertex (ZMod 2) e0Vec6_ne_zero ≠ Y' := fun h ↦
    hne (by rw [← hY_eq, ← h, simpleGraphIsoOfLinearEquiv_apply]; exact he0.symm)
  have hsymp_eq : splitCayleySymplecticForm (lineVertex (ZMod 2) e0Vec6_ne_zero) Y' =
      splitCayleySymplecticForm X Y := by
    have hx_vec := nonzeroVec6_mapVertex_e0 he0
    have hy_vec : (nonzeroVec6EquivVertex.symm Y).1 = e (nonzeroVec6EquivVertex.symm Y').1 := by
      have hm : e (nonzeroVec6EquivVertex.symm Y').1 ∈ Y.1 := by
        rw [← hY_eq]; simp only [iso, simpleGraphIsoOfLinearEquiv_apply, coe_mapVertex]
        exact Submodule.mem_map_of_mem (by
          rw [← span_nonzeroVec6EquivVertex_symm Y']; exact Submodule.mem_span_singleton_self _)
      exact ((mem_vertex_iff_eq_zero_or_nonzeroVec6 Y _).mp hm).resolve_left
        (by simp [(nonzeroVec6EquivVertex.symm Y').2]) |>.symm
    rw [splitCayleySymplecticForm_def, nonzeroVec6EquivVertex_symm_lineVertex e0Vec6_ne_zero,
      splitCayleySymplecticForm_def, hx_vec, hy_vec, hes]
  have himg_cn : iso '' (simpleGraph splitCayleyGraph).commonNeighbors
      (lineVertex (ZMod 2) e0Vec6_ne_zero) Y' =
      (simpleGraph splitCayleyGraph).commonNeighbors X Y := by
    ext Z; simp only [Set.mem_image, SimpleGraph.mem_commonNeighbors]
    refine ⟨?_, fun ⟨hZ1, hZ2⟩ ↦ ⟨iso.symm Z, ⟨?_, ?_⟩, iso.apply_symm_apply Z⟩⟩
    · rintro ⟨W, ⟨hW1, hW2⟩, rfl⟩; rw [← he0, ← hY_eq]
      exact ⟨by simpa [iso] using iso.map_rel_iff.mpr hW1, iso.map_rel_iff.mpr hW2⟩
    · have hZ1' : (simpleGraph splitCayleyGraph).Adj (iso (lineVertex (ZMod 2) e0Vec6_ne_zero))
          (iso (iso.symm Z)) := by rw [iso.apply_symm_apply]; simpa [iso, he0] using hZ1
      exact iso.map_rel_iff.mp hZ1'
    · have hZ2' : (simpleGraph splitCayleyGraph).Adj (iso Y') (iso (iso.symm Z)) := by
        rw [hY_eq, iso.apply_symm_apply]; exact hZ2
      exact iso.map_rel_iff.mp hZ2'
  rw [← himg_cn, Set.ncard_image_of_injective _ iso.injective, commonNeighbors_e0_aux Y' hne',
    hsymp_eq]

/-- For `X ≠ Y` with `splitCayleySymplecticForm X Y = 0`, `X` and `Y` have `1` common neighbor. -/
theorem commonNeighbors_splitCayleyGraph_of_symplectic_eq_zero
    {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)} (hne : X ≠ Y)
    (hsymp : splitCayleySymplecticForm X Y = 0) :
    ((simpleGraph splitCayleyGraph).commonNeighbors X Y).ncard = 1 := by
  simp [commonNeighbors_splitCayleyGraph_eq hne, hsymp]

/-- If `splitCayleySymplecticForm X Y ≠ 0`, then `X` and `Y` have `0` common neighbors. -/
theorem commonNeighbors_splitCayleyGraph_of_symplectic_ne_zero
    {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)} (hsymp : splitCayleySymplecticForm X Y ≠ 0) :
    ((simpleGraph splitCayleyGraph).commonNeighbors X Y).ncard = 0 := by
  have hne : X ≠ Y := fun h ↦ by subst h; exact hsymp (splitCayleySymplecticForm_self _)
  simp [commonNeighbors_splitCayleyGraph_eq hne, hsymp]

/-- Every pair of distinct vertices `X ≠ Y` in `splitCayleyGraph` has `0` or `1` common
neighbors. -/
theorem commonNeighbors_splitCayleyGraph {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)} (hne : X ≠ Y) :
    ((simpleGraph splitCayleyGraph).commonNeighbors X Y).ncard ∈ ({0, 1} : Set ℕ) := by
  by_cases hsymp : splitCayleySymplecticForm X Y = 0
  · simp [commonNeighbors_splitCayleyGraph_of_symplectic_eq_zero hne hsymp]
  · simp [commonNeighbors_splitCayleyGraph_of_symplectic_ne_zero hsymp]

/-- Every adjacent pair of vertices in `splitCayleyGraph` has `1` common neighbor. -/
theorem commonNeighbors_splitCayleyGraph_of_adj {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    (hadj : Adj splitCayleyGraph X Y) :
    ((simpleGraph splitCayleyGraph).commonNeighbors X Y).ncard = 1 :=
  commonNeighbors_splitCayleyGraph_of_symplectic_eq_zero hadj.ne (symp_eq_zero_of_adj hadj)

/-- The split Cayley hexagon $\mathcal{H}(2)$ is a $q$-Deza graph with parameters
$(6, 2, 1, 0; 2)$. -/
theorem isQDeza_splitCayleyGraph : IsQDeza splitCayleyGraph 2 1 0 := by
  rw [isQDeza_iff]
  refine ⟨isRegular_splitCayleyGraph, by decide, fun X Y hne ↦ ?_⟩
  simpa [or_comm] using commonNeighbors_splitCayleyGraph hne

/-- Non-adjacent vertex pairs in `splitCayleyGraph` do not have constant common-neighbor counts.
-/
theorem not_constant_nonadj_splitCayleyGraph :
    ∃ X₁ Y₁ X₂ Y₂ : Vertex (ZMod 2) (Fin 6 → ZMod 2),
      X₁ ≠ Y₁ ∧ ¬ Adj splitCayleyGraph X₁ Y₁ ∧ X₂ ≠ Y₂ ∧ ¬ Adj splitCayleyGraph X₂ Y₂ ∧
      ((simpleGraph splitCayleyGraph).commonNeighbors X₁ Y₁).ncard = 1 ∧
      ((simpleGraph splitCayleyGraph).commonNeighbors X₂ Y₂).ncard = 0 := by
  have hx0 : (![1, 0, 0, 0, 0, 0] : Fin 6 → ZMod 2) ≠ 0 := by decide
  have hy1 : (![0, 1, 0, 0, 0, 0] : Fin 6 → ZMod 2) ≠ 0 := by decide
  have hy2 : (![0, 0, 0, 1, 0, 0] : Fin 6 → ZMod 2) ≠ 0 := by decide
  let X := lineVertex (ZMod 2) hx0
  let Y₁ := lineVertex (ZMod 2) hy1; let Y₂ := lineVertex (ZMod 2) hy2
  have hne1 : X ≠ Y₁ := by rw [ne_eq, lineVertex_eq_iff_zmod_two]; decide
  have hne2 : X ≠ Y₂ := by rw [ne_eq, lineVertex_eq_iff_zmod_two]; decide
  have hn1 : ¬ Adj splitCayleyGraph X Y₁ := fun h ↦ by
    rw [adj_splitCayleyGraph_iff, nonzeroVec6EquivVertex_symm_lineVertex hx0,
      nonzeroVec6EquivVertex_symm_lineVertex hy1, ← splitCayleyPairRelB_iff] at h
    exact absurd h.2 (by decide)
  have hn2 : ¬ Adj splitCayleyGraph X Y₂ := fun h ↦ by
    rw [adj_splitCayleyGraph_iff, nonzeroVec6EquivVertex_symm_lineVertex hx0,
      nonzeroVec6EquivVertex_symm_lineVertex hy2, ← splitCayleyPairRelB_iff] at h
    exact absurd h.2 (by decide)
  exact ⟨X, Y₁, X, Y₂, hne1, hn1, hne2, hn2,
    commonNeighbors_splitCayleyGraph_of_symplectic_eq_zero hne1
      (by rw [splitCayleySymplecticForm_lineVertex hx0 hy1]; decide),
    commonNeighbors_splitCayleyGraph_of_symplectic_ne_zero
      (by rw [splitCayleySymplecticForm_lineVertex hx0 hy2]; decide)⟩

/-- The split Cayley hexagon $\mathcal{H}(2)$ is not strongly regular. -/
theorem not_isSRG_splitCayleyGraph : ∀ lam mu, ¬ IsSRG splitCayleyGraph 2 lam mu := by
  intro lam mu hsrg
  obtain ⟨X₁, Y₁, X₂, Y₂, hne1, hn1, hne2, hn2, hcn1, hcn2⟩ :=
    not_constant_nonadj_splitCayleyGraph
  have h1 := hsrg.ncard_commonNeighbors_of_not_adj hne1 hn1
  have h2 := hsrg.ncard_commonNeighbors_of_not_adj hne2 hn2
  omega

end CommonNeighborsAndQDeza

section HyperplaneAndCounterexample

/-- Symplectic orthogonal complement $p^\perp$ in $\mathbb{F}_2^6$ with respect to
`splitCayleySympVec`. -/
def sympPerpSubspace (p : Fin 6 → ZMod 2) : Submodule (ZMod 2) (Fin 6 → ZMod 2) where
  carrier := {z | splitCayleySympVec p z = 0}
  zero_mem' := by simp [splitCayleySympVec_expand]
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, splitCayleySympVec_expand, Pi.add_apply] at ha hb ⊢
    linear_combination ha + hb
  smul_mem' c z hz := by
    simp only [Set.mem_ofPred_eq, splitCayleySympVec_expand, Pi.smul_apply, smul_eq_mul] at hz ⊢
    linear_combination c * hz

/-- Definitional unfolding of `sympPerpSubspace`. -/
lemma sympPerpSubspace_def (p : Fin 6 → ZMod 2) :
    (sympPerpSubspace p : Set (Fin 6 → ZMod 2)) = {z | splitCayleySympVec p z = 0} := by
  unfold sympPerpSubspace; rfl

@[simp, grind =] lemma mem_sympPerpSubspace_iff (p z : Fin 6 → ZMod 2) :
    z ∈ sympPerpSubspace p ↔ splitCayleySympVec p z = 0 := Iff.rfl

/-- Every symplectic perpendicular `sympPerpSubspace p` has dimension at least `5`. -/
theorem finrank_sympPerpSubspace_ge (p : Fin 6 → ZMod 2) :
    5 ≤ Module.finrank (ZMod 2) (sympPerpSubspace p) := by
  let f : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z ↦ splitCayleySympVec p z
      map_add' := fun z₁ z₂ ↦ by simp only [splitCayleySympVec_expand, Pi.add_apply]; ring
      map_smul' := fun c z ↦ by
        simp only [splitCayleySympVec_expand, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  have hr_le : Module.finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range f); rwa [Module.finrank_self] at this
  change Module.finrank (ZMod 2) (LinearMap.range f) +
    Module.finrank (ZMod 2) (sympPerpSubspace p) = _ at hdim
  rw [Module.finrank_fin_fun] at hdim; omega

/-- Inclusion of `nhdSubspace X` in `P^\perp` is equivalent to `X ≤ nhdSubspace P`. -/
theorem nhdSubspace_le_sympPerp_iff (X P : Vertex (ZMod 2) (Fin 6 → ZMod 2)) :
    isRegular_splitCayleyGraph.nhdSubspace X ≤
      sympPerpSubspace (nonzeroVec6EquivVertex.symm P).1 ↔
      X.1 ≤ isRegular_splitCayleyGraph.nhdSubspace P := by
  let p := (nonzeroVec6EquivVertex.symm P).1
  change (∀ z ∈ isRegular_splitCayleyGraph.nhdSubspace X, splitCayleySympVec p z = 0) ↔ _
  obtain ⟨e, he0, hes, hep, -, henhd⟩ := exists_g2_vertex_equiv X
  let q := e.symm p; rw [henhd]
  have hfor : (∀ z ∈ e0NhdSubspace.map e.toLinearMap, splitCayleySympVec p z = 0) ↔
      q ∈ e0NhdSubspace := by
    refine ⟨fun hz ↦ ?_, fun hq _ ⟨w, hw, hw'⟩ ↦ ?_⟩
    · have hq_e0 : ∀ w ∈ e0NhdSubspace, splitCayleySympVec q w = 0 := fun w hw ↦ by
        have h' := hz (e w) (Submodule.mem_map_of_mem hw)
        rw [← e.apply_symm_apply p] at h'; exact (hes (e.symm p) w).symm.trans h'
      have hs0 := hq_e0 ![1, 0, 0, 0, 0, 0] ⟨rfl, rfl, rfl⟩
      have hs4 := hq_e0 ![0, 0, 0, 0, 1, 0] ⟨rfl, rfl, rfl⟩
      have hs5 := hq_e0 ![0, 0, 0, 0, 0, 1] ⟨rfl, rfl, rfl⟩
      simp only [splitCayleySympVec_expand, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add] at hs0 hs4 hs5
      exact ⟨hs4, hs5, hs0⟩
    · rw [mem_e0NhdSubspace_iff] at hq
      change w ∈ e0NhdSubspace at hw; rw [mem_e0NhdSubspace_iff] at hw
      rw [← hw', ← e.apply_symm_apply p]; change splitCayleySympVec (e q) (e w) = 0
      rw [hes, splitCayleySympVec_expand]; simp [hq.1, hq.2.1, hq.2.2, hw.1, hw.2.1, hw.2.2]
  rw [hfor, ← splitCayleyPairRel_e0_iff, ← hep, e.apply_symm_apply, ← nonzeroVec6_mapVertex_e0 he0,
    splitCayleyPairRel_comm]
  have hmem := isRegular_splitCayleyGraph.mem_closedNhd_iff_le_nhdSubspace (X := P) (Y := X)
  rwa [mem_closedNhd_splitCayleyGraph_iff] at hmem

/-- Every hyperplane $H$ of $\mathrm{PG}(5, 2)$ satisfies $\mathcal{S}_H = \pi_P$ for some point
$P$. -/
theorem forall_hyperplane_exists_eq_nhdSubspace_splitCayleyGraph
    (H : Submodule (ZMod 2) (Fin 6 → ZMod 2)) (hH : Module.finrank (ZMod 2) H = 5) :
    ∃ P : Vertex (ZMod 2) (Fin 6 → ZMod 2),
      {X : Vertex (ZMod 2) (Fin 6 → ZMod 2) | isRegular_splitCayleyGraph.nhdSubspace X ≤ H} =
        {X : Vertex (ZMod 2) (Fin 6 → ZMod 2) |
          X.1 ≤ isRegular_splitCayleyGraph.nhdSubspace P} := by
  have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq H
  rw [hH, Module.finrank_fin_fun] at hdual
  have hne_bot : H.dualAnnihilator ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdual; omega
  obtain ⟨f, hf_mem, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hf_le : H ≤ LinearMap.ker f := fun x hx ↦ by
    simp only [Submodule.mem_dualAnnihilator] at hf_mem; exact LinearMap.mem_ker.mpr (hf_mem x hx)
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker f) = 5 := by
    have hd := LinearMap.finrank_range_add_finrank_ker f
    have hr1 : Module.finrank (ZMod 2) (LinearMap.range f) = 1 := by
      have hpos : LinearMap.range f ≠ ⊥ := fun h ↦ hf0 (LinearMap.range_eq_bot.mp h)
      have h1 : 1 ≤ Module.finrank (ZMod 2) (LinearMap.range f) :=
        Nat.pos_of_ne_zero (fun h ↦ hpos (Submodule.finrank_eq_zero.mp h))
      have h2 : Module.finrank (ZMod 2) (LinearMap.range f) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range f)
      omega
    rw [hr1, Module.finrank_fin_fun] at hd; omega
  have hf_ker : LinearMap.ker f = H :=
    (Submodule.eq_of_le_of_finrank_eq hf_le (hH.trans hker_dim.symm)).symm
  let Φ : (Fin 6 → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin 6 → ZMod 2) :=
    { toFun := fun p ↦
        { toFun := fun y ↦ splitCayleySympVec p y
          map_add' := fun y₁ y₂ ↦ by simp only [splitCayleySympVec_expand, Pi.add_apply]; ring
          map_smul' := fun c y ↦ by
            simp only [splitCayleySympVec_expand, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, splitCayleySympVec_expand,
          Pi.add_apply]; ring
      map_smul' := fun c p ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          splitCayleySympVec_expand, Pi.smul_apply, RingHom.id_apply]; ring }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro p hp; ext i
    have hdot : ∀ j : Fin 6, splitCayleySympVec p (Pi.single j 1) = 0 := fun j ↦
      LinearMap.congr_fun hp (Pi.single j 1)
    fin_cases i <;> simp only [splitCayleySympVec_expand] at hdot
    exacts [by simpa using hdot 3, by simpa using hdot 4, by simpa using hdot 5,
      by simpa using hdot 0, by simpa using hdot 1, by simpa using hdot 2]
  obtain ⟨p, hp_eq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ZMod 2) (V := Fin 6 → ZMod 2)).symm).mp hΦ_inj f
  have hp0 : p ≠ 0 := fun h ↦ hf0 (by rw [← hp_eq, h, map_zero])
  let P := lineVertex (ZMod 2) hp0
  have hH_eq : H = sympPerpSubspace (nonzeroVec6EquivVertex.symm P).1 := by
    rw [nonzeroVec6EquivVertex_symm_lineVertex hp0, ← hf_ker, ← hp_eq]; rfl
  refine ⟨P, Set.ext fun X ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, hH_eq, nhdSubspace_le_sympPerp_iff]

/-- **Erratum 1 counterexample on $\mathcal{H}(2)$**: `splitCayleyGraph` is `(6, 2, 1, 0; 2)`
$q$-Deza, yet for $X = \langle e_0 \rangle$ the literal closed-neighborhood count
`{Y | (closedNhd splitCayleyGraph X ∩ closedNhd splitCayleyGraph Y).ncard = 1}.ncard` equals `24`,
whereas the literal RHS of Theorem `\ref{th:dezastandardequation}` evaluates to `30`. -/
theorem counterexample_dezastandardequation_splitCayley :
    IsQDeza splitCayleyGraph 2 1 0 ∧
      ({Y : Vertex (ZMod 2) (Fin 6 → ZMod 2) |
        (closedNhd splitCayleyGraph (lineVertex (ZMod 2) e0Vec6_ne_zero) ∩
          closedNhd splitCayleyGraph Y).ncard = 1}).ncard = 24 ∧
      (2 * ((2 ^ (2 + 1) + 1 - 2 * 2) * (2 ^ 2 - 1) - 0 * (2 ^ (6 - 1) - 1) * (2 - 1))) /
        ((1 - 0) * (2 - 1) ^ 2) = 30 := by
  refine ⟨isQDeza_splitCayleyGraph, ?_, by decide⟩
  let X := lineVertex (ZMod 2) e0Vec6_ne_zero
  have hmem_iff (Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)) :
      (closedNhd splitCayleyGraph X ∩ closedNhd splitCayleyGraph Y).ncard = 1 ↔
        (nonzeroVec6EquivVertex.symm Y).1 3 = 0 ∧
          ¬ ((nonzeroVec6EquivVertex.symm Y).1 1 = 0 ∧
             (nonzeroVec6EquivVertex.symm Y).1 2 = 0) := by
    set y := (nonzeroVec6EquivVertex.symm Y).1
    have hsymp : splitCayleySymplecticForm X Y = y 3 := by
      rw [splitCayleySymplecticForm_def, nonzeroVec6EquivVertex_symm_lineVertex e0Vec6_ne_zero]
      simp [splitCayleySympVec_expand, e0Vec6, y]
    have hcl : Y ∈ closedNhd splitCayleyGraph X ↔ y 1 = 0 ∧ y 2 = 0 ∧ y 3 = 0 := by
      rw [mem_closedNhd_splitCayleyGraph_iff, nonzeroVec6EquivVertex_symm_lineVertex e0Vec6_ne_zero,
        splitCayleyPairRel_e0_iff, mem_e0NhdSubspace_iff]
    refine ⟨fun hc ↦ ?_, fun ⟨hy3, hy12⟩ ↦ ?_⟩
    · have hne : X ≠ Y := fun h ↦ by
        subst h; rw [Set.inter_self, isRegular_splitCayleyGraph.closedNhd_eq X, ncard_vertex_le,
          isRegular_splitCayleyGraph.finrank_nhdSubspace X, ZMod.card] at hc
        have hq : qBinom 2 (2 + 1) 1 = 7 := by decide
        omega
      have hnadj : ¬ Adj splitCayleyGraph X Y := fun hadj ↦ by
        have hsub : ({X, Y} : Set (Vertex (ZMod 2) (Fin 6 → ZMod 2))) ⊆
            closedNhd splitCayleyGraph X ∩ closedNhd splitCayleyGraph Y := by
          intro Z hZ; rcases hZ with rfl | rfl
          · exact ⟨self_mem_closedNhd _ _, mem_closedNhd_iff.mpr (Or.inr hadj.symm)⟩
          · exact ⟨mem_closedNhd_iff.mpr (Or.inr hadj), self_mem_closedNhd _ _⟩
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_pair hne] at hle; omega
      have hnot_cl : Y ∉ closedNhd splitCayleyGraph X := fun h ↦
        (mem_closedNhd_iff.mp h).elim (fun heq ↦ hne heq.symm) hnadj
      have hinter : closedNhd splitCayleyGraph X ∩ closedNhd splitCayleyGraph Y =
          (simpleGraph splitCayleyGraph).commonNeighbors X Y := by
        rw [commonNeighbors_simpleGraph_eq _ hne]; ext Z
        refine ⟨fun hZ ↦ ⟨hZ, ?_⟩, fun hZ ↦ hZ.1⟩
        rintro (rfl | rfl)
        · exact hnot_cl ((mem_closedNhd_comm).mp hZ.2)
        · exact hnot_cl hZ.1
      rw [hinter, commonNeighbors_splitCayleyGraph_eq hne, hsymp] at hc
      have hy3 : y 3 = 0 := by by_contra h; simp [h] at hc
      exact ⟨hy3, fun ⟨hy1, hy2⟩ ↦ hnot_cl (hcl.mpr ⟨hy1, hy2, hy3⟩)⟩
    · have hnot_cl : Y ∉ closedNhd splitCayleyGraph X := fun h ↦
        hy12 ⟨(hcl.mp h).1, (hcl.mp h).2.1⟩
      have hne : X ≠ Y := fun h ↦ hnot_cl (h ▸ self_mem_closedNhd _ _)
      have hinter : closedNhd splitCayleyGraph X ∩ closedNhd splitCayleyGraph Y =
          (simpleGraph splitCayleyGraph).commonNeighbors X Y := by
        rw [commonNeighbors_simpleGraph_eq _ hne]; ext Z
        refine ⟨fun hZ ↦ ⟨hZ, ?_⟩, fun hZ ↦ hZ.1⟩
        rintro (rfl | rfl)
        · exact hnot_cl ((mem_closedNhd_comm).mp hZ.2)
        · exact hnot_cl hZ.1
      rw [hinter, commonNeighbors_splitCayleyGraph_of_symplectic_eq_zero hne (hsymp.trans hy3)]
  let p : Fin 64 → Bool := fun k ↦
    decide (k.1 ≠ 0 ∧ (k.1 / 8) % 2 = 0 ∧ ¬ ((k.1 / 2) % 2 = 0 ∧ (k.1 / 4) % 2 = 0))
  have hbit (k : Fin 64) (i : Fin 6) :
      (vec6Equiv.symm k) i = 0 ↔ (k.1 / 2 ^ i.1) % 2 = 0 := by
    rw [vec6Equiv_symm_apply]
    rcases Nat.mod_two_eq_zero_or_one (k.1 / 2 ^ i.1) with h | h <;> simp [h]
  have hp_len : ((List.finRange 64).filter p).length = 24 := by
    rw [← List.countP_eq_length_filter]; decide
  have hnodup : ((List.finRange 64).filter p).Nodup := (List.nodup_finRange 64).filter p
  rw [← hp_len, ← List.toFinset_card_of_nodup hnodup, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun Y _ ↦ vec6Equiv (nonzeroVec6EquivVertex.symm Y).1)
    (fun Y hY ↦ ?_) (fun _ _ _ _ h ↦ nonzeroVec6_inj (vec6Equiv.injective h)) (fun k hk ↦ ?_)
  · obtain ⟨hy3, hy12⟩ := (hmem_iff Y).mp hY
    set k := vec6Equiv (nonzeroVec6EquivVertex.symm Y).1
    have hk0 : k.1 ≠ 0 := fun h ↦ (nonzeroVec6EquivVertex.symm Y).2
      ((vec6Equiv_eq_zero_iff _).mp (Fin.ext h))
    have hk_eq : vec6Equiv.symm k = (nonzeroVec6EquivVertex.symm Y).1 :=
      vec6Equiv.symm_apply_apply _
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      p, decide_eq_true_eq]
    exact ⟨hk0, (hbit k 3).mp (hk_eq ▸ hy3), fun h ↦ hy12
      ⟨(congrFun hk_eq 1).symm.trans ((hbit k 1).mpr h.1),
       (congrFun hk_eq 2).symm.trans ((hbit k 2).mpr h.2)⟩⟩
  · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      p, decide_eq_true_eq] at hk
    have hk0 : vec6Equiv.symm k ≠ 0 := fun h ↦
      hk.1 (by
        have h0 := congrArg vec6Equiv h
        rw [vec6Equiv.apply_symm_apply, vec6Equiv_zero] at h0
        exact congrArg Fin.val h0)
    refine ⟨lineVertex (ZMod 2) hk0, (hmem_iff _).mpr ?_, ?_⟩
    · simp only [nonzeroVec6EquivVertex_symm_lineVertex]
      exact ⟨(hbit k 3).mpr hk.2.1, fun h ↦ hk.2.2
        ⟨(hbit k 1).mp h.1, (hbit k 2).mp h.2⟩⟩
    · simp [nonzeroVec6EquivVertex_symm_lineVertex]

end HyperplaneAndCounterexample

end Papers.arxiv_2405_13230
