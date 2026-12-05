module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Andrea Švob, Tin Zrinski,
   "Construction of directed strongly regular graphs via their orbit matrices and genetic
   algorithm", arXiv:2412.14787, https://arxiv.org/abs/2412.14787. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Duval
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.PiJoin
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.OrbitMatrix
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin

/-!
# DSRG Parameter Families and Explicit Jørgensen Construction

Formalization of the parameter-admissibility framework, parameter-tuple erratum disproof, and
explicit `S_3 × S_3` construction and orbit-matrix verification of Jørgensen's `(36, 10, 5, 2, 3)`
directed strongly regular graph (DSRG) from Crnković, Švob, and Zrinski (`arXiv:2412.14787`):

1. **Proper DSRG parameter admissibility and Duval spectrum**:
   - `IsAdmissibleProperDSRGParams`: necessary feasibility conditions for a proper
     `(v, k, t, l, μ)`-DSRG (`0 < t < k < v`, quadratic regularity identity
     `k^2 = t + k l + (v - k - 1) μ`, and Duval's ordered integer non-principal eigenvalues
     `σ < ρ` with multiplicities `mρ, mσ`).
   - `isProperDSRGWith_isAdmissibleProperDSRGParams`: every nonempty proper DSRG satisfies
     `IsAdmissibleProperDSRGParams`.
   - Admissibility proofs for all five parameter families constructed in the paper:
     `(36, 10, 5, 2, 3)`, `(52, 12, 3, 2, 3)`, `(52, 15, 6, 5, 4)`, `(55, 20, 8, 6, 8)`, and
     `(55, 24, 12, 11, 10)`.
2. **Parameter-tuple erratum disproof (`(52, 15, 6, 5, 6)` vs `(52, 15, 6, 5, 4)`)**:
   - `not_isAdmissibleProperDSRGParams_52_15_6_5_6` and `erratum_not_exists_dsrg_52_15_6_5_6`:
     no DSRG on any finite vertex type can have parameters `(52, 15, 6, 5, 6)`, as
     `15^2 = 225 ≠ 297 = 6 + 15 * 5 + (52 - 15 - 1) * 6`, whereas `(52, 15, 6, 5, 4)` is
     admissible (`6 + 15 * 5 + 36 * 4 = 225`) with eigenvalues `ρ = 2` (`mρ = 12`) and
     `σ = -1` (`mσ = 39`).
3. **Explicit construction, symmetries, and orbit matrices of Jørgensen's
   `(36, 10, 5, 2, 3)`-DSRG**:
   - `S3Prod`, `t0`, `t1`, `s1`, `Bset`, `Aset`, `jorgensenConnectionSet`, `jorgensenDSRG36`, and
     `isProperDSRGWith_jorgensen36`.
   - Explicit automorphisms: left translations `jorgensenLeftMulIso` (order `36` transitive
     action) and coordinate swap `jorgensenSwapIso` (order `2` involution normalizing
     `S_3 × S_3`), together with the `72`-element semidirect-product family `jorgensenAut72`
     realizing `(S_3 × S_3) : Z_2`.
   - Explicit `Multiplicative (ZMod 3)` action `jorgensenZModThreeAction` (`12` orbits of uniform
     length `3`) and `Multiplicative (ZMod 2)` swap action `jorgensenSwapZModTwoAction` (`21`
     orbits of non-uniform lengths: `6` diagonal fixed points of length `1` and `15` off-diagonal
     pairs of length `2`), verified as `Digraph.IsAutAction` with `Digraph.IsRowOrbitMatrix` and
     `Digraph.IsColOrbitMatrix` certificates for `(36, 10, 5, 2, 3)`.

## Main declarations

- `IsAdmissibleProperDSRGParams`, `isAdmissibleProperDSRGParams_def`,
  `isAdmissibleProperDSRGParams_iff`, `isProperDSRGWith_isAdmissibleProperDSRGParams`
- `admissible_dsrg_36_10_5_2_3`, `admissible_dsrg_52_12_3_2_3`, `admissible_dsrg_52_15_6_5_4`,
  `admissible_dsrg_55_20_8_6_8`, `admissible_dsrg_55_24_12_11_10`
- `not_isAdmissibleProperDSRGParams_52_15_6_5_6`, `erratum_not_exists_dsrg_52_15_6_5_6`
- `S3Prod`, `t0`, `t1`, `s1`, `Bset`, `Aset`, `jorgensenConnectionSet`, `jorgensenDSRG36`,
  `isDSRGWith_jorgensen36`, `isProperDSRGWith_jorgensen36`
- `jorgensenLeftMulIso`, `jorgensenSwapIso`, `jorgensenSwapIso_conj_leftMul`, `jorgensenAut72`,
  `jorgensenAut72_injective`
- `jorgensenZModThreeAction`, `isAutAction_jorgensenZModThree`, `jorgensenZModThreeOrbitEquiv`,
  `ncard_orbitSet_jorgensenZModThree`, `isRowOrbitMatrix_jorgensenZModThree`,
  `isColOrbitMatrix_jorgensenZModThree`
- `jorgensenSwapZModTwoAction`, `isAutAction_jorgensenSwapZModTwo`,
  `jorgensenSwapZModTwoOrbitEquiv`, `ncard_orbitSet_jorgensenSwapZModTwo`,
  `isRowOrbitMatrix_jorgensenSwapZModTwo`, `isColOrbitMatrix_jorgensenSwapZModTwo`,
  `rowOrbitMatrix_ne_transpose_colOrbitMatrix_jorgensenSwapZModTwo`

## Source correspondence

- `main.tex`:
  - Construction section: parameter admissibility and the five parameter
    families (`\label{DSRG-36-10-5-2-3}` through `\label{DSRG-55-24-12-11-10}`), Jørgensen's
    `(36, 10, 5, 2, 3)`-DSRG on `S_3 × S_3` with `(S_3 × S_3) : Z_2` symmetry, and its `Z_3`
    and `Z_2` orbit matrices.

## Formalization Notes

- In `main.tex` (abstract, introduction, genetic-algorithm parameter
  summary, and the heading `\label{newDSRG}`), the third parameter family is written as
  `(52, 15, 6, 5, 6)`, whereas the body and table `\label{DSRG-52-15-6-5-4}` give
  `DSRG(52, 15, 6, 5, 4)`. No `(52, 15, 6, 5, 6)`-DSRG can exist because
  `15^2 = 225 ≠ 297 = 6 + 15 * 5 + (52 - 15 - 1) * 6` (`erratum_not_exists_dsrg_52_15_6_5_6`),
  while `(52, 15, 6, 5, 4)` satisfies all admissibility conditions
  (`admissible_dsrg_52_15_6_5_4`).
-/

@[expose] public section

open Finset PaperLib
open scoped Matrix

namespace Papers.arxiv_2412_14787

/-! ### 1. Proper DSRG Parameter Admissibility and Duval Eigenvalues -/

section ParameterAdmissibility

/-- Necessary admissibility conditions for proper DSRG parameters `(v, k, t, l, μ)`:
`0 < t < k < v`, the quadratic two-walk identity `k ^ 2 = t + k * l + (v - k - 1) * μ`, and
existence of Duval's strictly ordered integer non-principal eigenvalues `σ < ρ` with nonnegative
multiplicities `mρ + mσ = v - 1` summing with `k` to zero trace. -/
def IsAdmissibleProperDSRGParams (v k t l μ : ℕ) : Prop :=
  0 < t ∧ t < k ∧ k < v ∧ k ^ 2 = t + k * l + (v - k - 1) * μ ∧
    ∃ (ρ σ : ℤ) (mρ mσ : ℕ),
      σ < ρ ∧ ρ + σ = (l : ℤ) - μ ∧ ρ * σ = (μ : ℤ) - t ∧
        mρ + mσ = v - 1 ∧ (k : ℤ) + mρ * ρ + mσ * σ = 0

/-- Definitional unfolding of `IsAdmissibleProperDSRGParams`. -/
lemma isAdmissibleProperDSRGParams_def (v k t l μ : ℕ) :
    IsAdmissibleProperDSRGParams v k t l μ =
      (0 < t ∧ t < k ∧ k < v ∧ k ^ 2 = t + k * l + (v - k - 1) * μ ∧
        ∃ (ρ σ : ℤ) (mρ mσ : ℕ),
          σ < ρ ∧ ρ + σ = (l : ℤ) - μ ∧ ρ * σ = (μ : ℤ) - t ∧
            mρ + mσ = v - 1 ∧ (k : ℤ) + mρ * ρ + mσ * σ = 0) :=
  rfl

/-- Characterization of `IsAdmissibleProperDSRGParams`. -/
@[simp, grind =]
theorem isAdmissibleProperDSRGParams_iff {v k t l μ : ℕ} :
    IsAdmissibleProperDSRGParams v k t l μ ↔
      0 < t ∧ t < k ∧ k < v ∧ k ^ 2 = t + k * l + (v - k - 1) * μ ∧
        ∃ (ρ σ : ℤ) (mρ mσ : ℕ),
          σ < ρ ∧ ρ + σ = (l : ℤ) - μ ∧ ρ * σ = (μ : ℤ) - t ∧
            mρ + mσ = v - 1 ∧ (k : ℤ) + mρ * ρ + mσ * σ = 0 :=
  .rfl

/-- Every nonempty proper `(v, k, t, l, μ)`-DSRG satisfies `IsAdmissibleProperDSRGParams`. -/
theorem isProperDSRGWith_isAdmissibleProperDSRGParams {V : Type*} [Fintype V] [Nonempty V]
    {D : Digraph V} {v k t l μ : ℕ} (h : D.IsProperDSRGWith v k t l μ) :
    IsAdmissibleProperDSRGParams v k t l μ := by
  classical
  obtain ⟨ρ, σ, mρ, mσ, hσρ, hsum, hprod, hm, _, _, htr, _⟩ := h.exists_int_eigenvalues
  have hksq := h.isDSRGWith.k_sq_eq
  rw [Nat.sub_right_comm] at hksq
  exact ⟨h.t_pos, h.t_lt_k, h.isDSRGWith.k_lt_v, hksq, ρ, σ, mρ, mσ, hσρ, hsum, hprod, hm, htr⟩

/-- Admissibility of `(36, 10, 5, 2, 3)` with eigenvalues `ρ = 1` (`mρ = 20`) and
`σ = -2` (`mσ = 15`). -/
theorem admissible_dsrg_36_10_5_2_3 : IsAdmissibleProperDSRGParams 36 10 5 2 3 :=
  ⟨by decide, by decide, by decide, by decide, 1, -2, 20, 15, by norm_num⟩

/-- Admissibility of `(52, 12, 3, 2, 3)` with eigenvalues `ρ = 0` (`mρ = 39`) and
`σ = -1` (`mσ = 12`). -/
theorem admissible_dsrg_52_12_3_2_3 : IsAdmissibleProperDSRGParams 52 12 3 2 3 :=
  ⟨by decide, by decide, by decide, by decide, 0, -1, 39, 12, by norm_num⟩

/-- Admissibility of `(52, 15, 6, 5, 4)` with eigenvalues `ρ = 2` (`mρ = 12`) and
`σ = -1` (`mσ = 39`). -/
theorem admissible_dsrg_52_15_6_5_4 : IsAdmissibleProperDSRGParams 52 15 6 5 4 :=
  ⟨by decide, by decide, by decide, by decide, 2, -1, 12, 39, by norm_num⟩

/-- Admissibility of `(55, 20, 8, 6, 8)` with eigenvalues `ρ = 0` (`mρ = 44`) and
`σ = -2` (`mσ = 10`). -/
theorem admissible_dsrg_55_20_8_6_8 : IsAdmissibleProperDSRGParams 55 20 8 6 8 :=
  ⟨by decide, by decide, by decide, by decide, 0, -2, 44, 10, by norm_num⟩

/-- Admissibility of `(55, 24, 12, 11, 10)` with eigenvalues `ρ = 2` (`mρ = 10`) and
`σ = -1` (`mσ = 44`). -/
theorem admissible_dsrg_55_24_12_11_10 : IsAdmissibleProperDSRGParams 55 24 12 11 10 :=
  ⟨by decide, by decide, by decide, by decide, 2, -1, 10, 44, by norm_num⟩

end ParameterAdmissibility

/-! ### 2. Parameter-Tuple Erratum Disproof (`(52, 15, 6, 5, 6)`) -/

section ParameterErratum

/-- The tuple `(52, 15, 6, 5, 6)` fails `IsAdmissibleProperDSRGParams` because
`15 ^ 2 = 225 ≠ 297 = 6 + 15 * 5 + (52 - 15 - 1) * 6`. -/
theorem not_isAdmissibleProperDSRGParams_52_15_6_5_6 :
    ¬ IsAdmissibleProperDSRGParams 52 15 6 5 6 := by
  rw [isAdmissibleProperDSRGParams_iff]
  norm_num

/-- No finite digraph can be a `(52, 15, 6, 5, 6)`-DSRG (resolving the typographical parameter
tuple `(52, 15, 6, 5, 6)` in favor of `(52, 15, 6, 5, 4)`). -/
theorem erratum_not_exists_dsrg_52_15_6_5_6 :
    ¬ ∃ (V : Type) (_ : Fintype V) (D : Digraph V), D.IsDSRGWith 52 15 6 5 6 := by
  rintro ⟨V, _, D, h⟩
  have : Nonempty V := h.nonempty_of_pos (by decide)
  have hksq := h.k_sq_eq
  omega

end ParameterErratum

/-! ### 3. Jørgensen's `(36, 10, 5, 2, 3)`-DSRG on `S_3 × S_3` -/

section JorgensenConstruction

/-- Direct product `S_3 × S_3` of order `36`, serving as the vertex group for Jørgensen's
`(36, 10, 5, 2, 3)`-DSRG. -/
abbrev S3Prod : Type := Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)

/-- The cardinality of `S3Prod` is `36`. -/
theorem card_s3Prod : Fintype.card S3Prod = 36 := by
  decide

/-- The transposition `(1 2)` in `Equiv.Perm (Fin 3)`. -/
def t0 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Definitional unfolding of `t0`. -/
lemma t0_def : t0 = Equiv.swap 1 2 := rfl

/-- The transposition `(0 1)` in `Equiv.Perm (Fin 3)`. -/
def t1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Definitional unfolding of `t1`. -/
lemma t1_def : t1 = Equiv.swap 0 1 := rfl

/-- The `3`-cycle `(0 1 2)` in `Equiv.Perm (Fin 3)`. -/
def s1 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- Definitional unfolding of `s1`. -/
lemma s1_def : s1 = ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩ := rfl

/-- The `3`-element subset `{1, t1, s1}` of `Equiv.Perm (Fin 3)`. -/
def Bset : Finset (Equiv.Perm (Fin 3)) := {1, t1, s1}

/-- Definitional unfolding of `Bset`. -/
lemma Bset_def : Bset = {1, t1, s1} := rfl

/-- The `2`-element subset `{t1, s1}` of `Equiv.Perm (Fin 3)`. -/
def Aset : Finset (Equiv.Perm (Fin 3)) := {t1, s1}

/-- Definitional unfolding of `Aset`. -/
lemma Aset_def : Aset = {t1, s1} := rfl

/-- Jørgensen's `10`-element connection set `({t0} × B) ∪ (B × {t0}) ∪ (A × A)` in
`S_3 × S_3`. -/
def jorgensenConnectionSet : Finset S3Prod :=
  (Bset.map ⟨fun x ↦ (t0, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩) ∪
    (Bset.map ⟨fun x ↦ (x, t0), fun _ _ h ↦ (Prod.mk.inj h).1⟩) ∪
    (Aset.product Aset)

/-- Definitional unfolding of `jorgensenConnectionSet`. -/
lemma jorgensenConnectionSet_def :
    jorgensenConnectionSet =
      (Bset.map ⟨fun x ↦ (t0, x), fun _ _ h ↦ (Prod.mk.inj h).2⟩) ∪
        (Bset.map ⟨fun x ↦ (x, t0), fun _ _ h ↦ (Prod.mk.inj h).1⟩) ∪
        (Aset.product Aset) :=
  rfl

/-- `jorgensenConnectionSet` has cardinality `10`. -/
theorem jorgensenConnectionSet_card : jorgensenConnectionSet.card = 10 := by
  decide

/-- The identity element `(1, 1)` does not belong to `jorgensenConnectionSet`. -/
theorem one_notMem_jorgensenConnectionSet : (1 : S3Prod) ∉ jorgensenConnectionSet := by
  decide

/-- Jørgensen's `(36, 10, 5, 2, 3)`-DSRG defined as the Cayley digraph on `S3Prod` with
connection set `jorgensenConnectionSet`. -/
def jorgensenDSRG36 : Digraph S3Prod :=
  Digraph.cayley S3Prod (jorgensenConnectionSet : Set S3Prod)

/-- Definitional unfolding of `jorgensenDSRG36`. -/
lemma jorgensenDSRG36_def :
    jorgensenDSRG36 = Digraph.cayley S3Prod (jorgensenConnectionSet : Set S3Prod) := rfl

/-- Adjacency characterization for `jorgensenDSRG36`. -/
@[simp, grind =]
theorem jorgensenDSRG36_adj (u v : S3Prod) :
    jorgensenDSRG36.Adj u v ↔ u⁻¹ * v ∈ jorgensenConnectionSet := .rfl

/-- Scoped decidable adjacency instance for `jorgensenDSRG36`. -/
scoped instance instDecidableRelJorgensenDSRG36Adj : DecidableRel jorgensenDSRG36.Adj :=
  fun u v ↦ decidable_of_iff (u⁻¹ * v ∈ jorgensenConnectionSet) (jorgensenDSRG36_adj u v).symm

/-- `jorgensenDSRG36` is a `(36, 10, 5, 2, 3)`-DSRG. -/
theorem isDSRGWith_jorgensen36 : jorgensenDSRG36.IsDSRGWith 36 10 5 2 3 := by
  rw [jorgensenDSRG36_def, ← card_s3Prod, ← jorgensenConnectionSet_card,
    Digraph.cayley_isDSRGWith_iff]
  decide

/-- `jorgensenDSRG36` is a proper `(36, 10, 5, 2, 3)`-DSRG. -/
theorem isProperDSRGWith_jorgensen36 : jorgensenDSRG36.IsProperDSRGWith 36 10 5 2 3 :=
  ⟨isDSRGWith_jorgensen36, by decide, by decide⟩

end JorgensenConstruction

/-! ### 4. Automorphisms: Left Translations, Coordinate Swap, and `(S_3 × S_3) : Z_2` -/

section JorgensenAutomorphisms

/-- Left multiplication by `g : S3Prod` as an automorphism of `jorgensenDSRG36`. -/
def jorgensenLeftMulIso (g : S3Prod) : jorgensenDSRG36.Iso jorgensenDSRG36 :=
  Digraph.cayleyLeftMulIso S3Prod (jorgensenConnectionSet : Set S3Prod) g

/-- Definitional unfolding of `jorgensenLeftMulIso`. -/
lemma jorgensenLeftMulIso_def (g : S3Prod) :
    jorgensenLeftMulIso g =
      Digraph.cayleyLeftMulIso S3Prod (jorgensenConnectionSet : Set S3Prod) g :=
  rfl

/-- Evaluation of `jorgensenLeftMulIso`. -/
@[simp]
theorem jorgensenLeftMulIso_apply (g x : S3Prod) :
    jorgensenLeftMulIso g x = g * x := rfl

/-- Left translation automorphisms inject `S3Prod` into `Aut(jorgensenDSRG36)`. -/
theorem jorgensenLeftMulIso_injective : Function.Injective jorgensenLeftMulIso := by
  intro g h hgh
  have h1 := congrArg (fun φ : jorgensenDSRG36.Iso jorgensenDSRG36 ↦ φ 1) hgh
  simpa using h1

/-- `jorgensenDSRG36` is vertex-transitive. -/
theorem isVertexTransitive_jorgensen36 : jorgensenDSRG36.IsVertexTransitive :=
  Digraph.isVertexTransitive_cayley S3Prod (jorgensenConnectionSet : Set S3Prod)

/-- The coordinate-swap involution `(x, y) ↦ (y, x)` as an order-`2` automorphism of
`jorgensenDSRG36`. -/
def jorgensenSwapIso : jorgensenDSRG36.Iso jorgensenDSRG36 where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro p q
    simp only [Equiv.coe_fn_mk, jorgensenDSRG36_adj]
    have hswap : ∀ u v : Equiv.Perm (Fin 3),
        ((v, u) ∈ jorgensenConnectionSet) ↔ ((u, v) ∈ jorgensenConnectionSet) := by
      decide
    exact hswap (p.1⁻¹ * q.1) (p.2⁻¹ * q.2)

/-- Evaluation of `jorgensenSwapIso`. -/
@[simp]
theorem jorgensenSwapIso_apply (p : S3Prod) : jorgensenSwapIso p = (p.2, p.1) := rfl

/-- `jorgensenSwapIso` is self-inverse. -/
@[simp]
theorem jorgensenSwapIso_symm : jorgensenSwapIso.symm = jorgensenSwapIso := rfl

/-- `jorgensenSwapIso` has order `2`. -/
@[simp]
theorem jorgensenSwapIso_trans_self :
    jorgensenSwapIso.trans jorgensenSwapIso = RelIso.refl _ := by
  ext ⟨x, y⟩ <;> rfl

/-- Conjugating a left translation `jorgensenLeftMulIso (g₁, g₂)` by `jorgensenSwapIso` yields
`jorgensenLeftMulIso (g₂, g₁)`, normalizing the `S_3 × S_3` subgroup inside
`(S_3 × S_3) : Z_2`. -/
theorem jorgensenSwapIso_conj_leftMul (g : S3Prod) :
    jorgensenSwapIso.trans ((jorgensenLeftMulIso g).trans jorgensenSwapIso) =
      jorgensenLeftMulIso (g.2, g.1) := by
  ext ⟨x, y⟩ <;> rfl

/-- `jorgensenSwapIso` lies outside the left-translation subgroup `S_3 × S_3`. -/
theorem jorgensenSwapIso_notMem_range_leftMul :
    jorgensenSwapIso ∉ Set.range jorgensenLeftMulIso := by
  rintro ⟨g, hg⟩
  have h1 : g = 1 := by
    have h := congrArg (fun φ : jorgensenDSRG36.Iso jorgensenDSRG36 ↦ φ 1) hg
    simpa [Prod.ext_iff] using h
  subst h1
  have h2 := congrArg (fun φ : jorgensenDSRG36.Iso jorgensenDSRG36 ↦ φ (1, t0)) hg
  simp only [jorgensenSwapIso_apply, jorgensenLeftMulIso_apply, one_mul] at h2
  have hne : (t0, (1 : Equiv.Perm (Fin 3))) ≠ (1, t0) := by decide
  exact hne h2.symm

/-- Explicit `72`-element semidirect-product family `(S_3 × S_3) : Z_2` of automorphisms of
`jorgensenDSRG36`. -/
def jorgensenAut72 (g : S3Prod) (ε : ZMod 2) : jorgensenDSRG36.Iso jorgensenDSRG36 :=
  if ε = 0 then jorgensenLeftMulIso g else jorgensenSwapIso.trans (jorgensenLeftMulIso g)

/-- Every element `jorgensenAut72 g ε` maps the identity `(1, 1)` to `g`. -/
@[simp]
theorem jorgensenAut72_apply_one (g : S3Prod) (ε : ZMod 2) :
    jorgensenAut72 g ε 1 = g := by
  by_cases hε : ε = 0 <;> simp [jorgensenAut72, hε]

/-- Injectivity of `jorgensenAut72` on `S3Prod × ZMod 2` (of cardinality `72`). -/
theorem jorgensenAut72_injective :
    Function.Injective (fun x : S3Prod × ZMod 2 ↦ jorgensenAut72 x.1 x.2) := by
  rintro ⟨g₁, ε₁⟩ ⟨g₂, ε₂⟩ h
  have hg : g₁ = g₂ := by
    have h1 := congrArg (fun φ : jorgensenDSRG36.Iso jorgensenDSRG36 ↦ φ 1) h
    simpa using h1
  subst hg
  have hε : ε₁ = ε₂ := by
    by_contra hne
    have h2 := congrArg (fun φ : jorgensenDSRG36.Iso jorgensenDSRG36 ↦ φ (1, t0)) h
    have h01 : ∀ a b : ZMod 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases h01 ε₁ ε₂ hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [jorgensenAut72, ↓reduceIte, one_ne_zero, jorgensenLeftMulIso_apply,
        RelIso.trans_apply, jorgensenSwapIso_apply] at h2
      exact absurd (mul_left_cancel h2) (by decide)
    · simp only [jorgensenAut72, one_ne_zero, ↓reduceIte, RelIso.trans_apply,
        jorgensenSwapIso_apply, jorgensenLeftMulIso_apply] at h2
      exact absurd (mul_left_cancel h2) (by decide)
  subst hε
  rfl

/-- Cardinality of the semidirect-product index set `S3Prod × ZMod 2` is `72`. -/
theorem card_s3Prod_mul_zmodTwo : Fintype.card (S3Prod × ZMod 2) = 72 := by
  decide

end JorgensenAutomorphisms

/-! ### 5. Explicit `S_3` Enumeration and `Z_3` / `Z_2` Orbit Matrices -/

section OrbitMatrixVerifications

/-- Explicit enumeration of `Equiv.Perm (Fin 3)` by `Fin 6`, grouping the `3`-cycle coset
`{1, s1, s1^2}` at indices `0..2` and `{t0, t1, t0 * s1}` at indices `3..5`. -/
def fin6ToS3 (i : Fin 6) : Equiv.Perm (Fin 3) :=
  match i with
  | 0 => 1
  | 1 => s1
  | 2 => s1 ^ 2
  | 3 => t0
  | 4 => t1
  | 5 => t0 * s1

/-- Coordinate map from `Equiv.Perm (Fin 3)` to `Fin 6` inverse to `fin6ToS3`. -/
def s3ToFin6 (p : Equiv.Perm (Fin 3)) : Fin 6 :=
  if p 0 = 0 then (if p 1 = 1 then 0 else 3)
  else if p 0 = 1 then (if p 1 = 2 then 1 else 4)
  else if p 1 = 0 then 2
  else 5

/-- Computable equivalence `Equiv.Perm (Fin 3) ≃ Fin 6`. -/
def s3EquivFin6 : Equiv.Perm (Fin 3) ≃ Fin 6 where
  toFun := s3ToFin6
  invFun := fin6ToS3
  left_inv p := by revert p; decide
  right_inv i := by revert i; decide

/-- Left multiplication action of `Multiplicative (ZMod 3)` on `S3Prod` via
`((s1 ^ g.toAdd.val), 1)`, partitioning `S_3 × S_3` into `12` orbits of uniform length `3`. -/
@[instance_reducible]
def jorgensenZModThreeAction : MulAction (Multiplicative (ZMod 3)) S3Prod where
  smul g p := (s1 ^ g.toAdd.val, (1 : Equiv.Perm (Fin 3))) * p
  one_smul p := by
    change (s1 ^ (0 : ZMod 3).val, (1 : Equiv.Perm (Fin 3))) * p = p
    simp
  mul_smul g h p := by
    change (s1 ^ (g * h).toAdd.val, (1 : Equiv.Perm (Fin 3))) * p =
      (s1 ^ g.toAdd.val, (1 : Equiv.Perm (Fin 3))) *
        ((s1 ^ h.toAdd.val, (1 : Equiv.Perm (Fin 3))) * p)
    have hs1 : ∀ a b : ZMod 3, s1 ^ (a + b).val = s1 ^ a.val * s1 ^ b.val := by decide
    ext i
    · simp [hs1 g.toAdd h.toAdd]
    · simp

/-- Definitional unfolding of `jorgensenZModThreeAction`. -/
lemma jorgensenZModThreeAction_def :
    jorgensenZModThreeAction = {
      smul := fun g p ↦ (s1 ^ g.toAdd.val, (1 : Equiv.Perm (Fin 3))) * p
      one_smul := fun p ↦ by
        change (s1 ^ (0 : ZMod 3).val, (1 : Equiv.Perm (Fin 3))) * p = p
        simp
      mul_smul := fun g h p ↦ by
        change (s1 ^ (g * h).toAdd.val, (1 : Equiv.Perm (Fin 3))) * p =
          (s1 ^ g.toAdd.val, (1 : Equiv.Perm (Fin 3))) *
            ((s1 ^ h.toAdd.val, (1 : Equiv.Perm (Fin 3))) * p)
        have hs1 : ∀ a b : ZMod 3, s1 ^ (a + b).val = s1 ^ a.val * s1 ^ b.val := by decide
        ext i
        · simp [hs1 g.toAdd h.toAdd]
        · simp } := rfl

/-- Evaluation of `jorgensenZModThreeAction`. -/
@[simp, grind =]
theorem jorgensenZModThreeAction_smul (g : Multiplicative (ZMod 3)) (p : S3Prod) :
    jorgensenZModThreeAction.smul g p = (s1 ^ g.toAdd.val, (1 : Equiv.Perm (Fin 3))) * p := rfl

/-- Orbit index in `Fin 12` for `jorgensenZModThreeAction` on `S3Prod`. -/
def zmodThreeOrbitIndex (p : S3Prod) : Fin 12 :=
  ⟨((s3EquivFin6 p.1).val / 3) * 6 + (s3EquivFin6 p.2).val, by omega⟩

/-- Canonical orbit representative in `S3Prod` for index `i : Fin 12` under
`jorgensenZModThreeAction`. -/
def zmodThreeOrbitRep (i : Fin 12) : S3Prod :=
  (s3EquivFin6.symm ⟨(i.val / 6) * 3, by omega⟩, s3EquivFin6.symm ⟨i.val % 6, by omega⟩)

section ZModThreeOrbits

attribute [local instance] jorgensenZModThreeAction

/-- Explicit bijection between `Fin 12` and the `jorgensenZModThreeAction` orbit quotient of
`S3Prod`. -/
def jorgensenZModThreeOrbitEquiv :
    Fin 12 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 3)) S3Prod where
  toFun i := Quotient.mk'' (zmodThreeOrbitRep i)
  invFun ω := Quotient.liftOn' ω zmodThreeOrbitIndex fun a b hab ↦ by
    rcases hab with ⟨g, rfl⟩
    revert g b; decide
  left_inv i := by revert i; decide
  right_inv ω := Quotient.inductionOn' ω fun p ↦ Quotient.sound' (by
    change ∃ g : Multiplicative (ZMod 3), g • p = zmodThreeOrbitRep (zmodThreeOrbitIndex p)
    revert p; decide)

/-- Evaluation of `jorgensenZModThreeOrbitEquiv`. -/
@[simp]
theorem jorgensenZModThreeOrbitEquiv_apply (i : Fin 12) :
    jorgensenZModThreeOrbitEquiv i = Quotient.mk'' (zmodThreeOrbitRep i) := rfl

/-- Evaluation of `jorgensenZModThreeOrbitEquiv.symm` on a quotient class. -/
@[simp]
theorem jorgensenZModThreeOrbitEquiv_symm_mk (p : S3Prod) :
    jorgensenZModThreeOrbitEquiv.symm (Quotient.mk'' p) = zmodThreeOrbitIndex p := rfl

/-- `jorgensenZModThreeAction` acts by digraph automorphisms on `jorgensenDSRG36`. -/
theorem isAutAction_jorgensenZModThree :
    Digraph.IsAutAction (Multiplicative (ZMod 3)) S3Prod jorgensenDSRG36 := by
  intro g u v
  exact (jorgensenLeftMulIso (s1 ^ g.toAdd.val, (1 : Equiv.Perm (Fin 3)))).map_rel_iff

/-- Every `jorgensenZModThreeAction` orbit has uniform cardinality `3`. -/
theorem ncard_orbitSet_jorgensenZModThree (i : Fin 12) :
    (Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod (jorgensenZModThreeOrbitEquiv i)).ncard =
      3 := by
  have hset :
      Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod (jorgensenZModThreeOrbitEquiv i) =
        ((Finset.univ.filter fun p : S3Prod ↦ zmodThreeOrbitIndex p = i : Finset S3Prod) :
          Set S3Prod) := by
    ext p
    simp only [Digraph.mem_orbitSet_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [← jorgensenZModThreeOrbitEquiv.apply_symm_apply (Quotient.mk'' p),
      jorgensenZModThreeOrbitEquiv.injective.eq_iff, jorgensenZModThreeOrbitEquiv_symm_mk]
  rw [hset, Set.ncard_coe_finset]
  clear hset
  revert i; decide

/-- Entry `(i, j)` of the `12 × 12` row orbit matrix of `jorgensenDSRG36` under
`jorgensenZModThreeAction`. -/
theorem rowOrbitMatrix_jorgensenZModThree_apply (i j : Fin 12) :
    Digraph.rowOrbitMatrix (Multiplicative (ZMod 3)) jorgensenDSRG36
        (jorgensenZModThreeOrbitEquiv i) (jorgensenZModThreeOrbitEquiv j) =
      (Finset.univ.filter fun y : S3Prod ↦
        jorgensenDSRG36.Adj (zmodThreeOrbitRep i) y ∧ zmodThreeOrbitIndex y = j).card := by
  have hmem : zmodThreeOrbitRep i ∈
      Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod (jorgensenZModThreeOrbitEquiv i) :=
    Digraph.mem_orbitSet_iff.mpr rfl
  rw [isAutAction_jorgensenZModThree.rowOrbitMatrix_apply hmem (jorgensenZModThreeOrbitEquiv j)]
  have hset :
      jorgensenDSRG36.outNeighborSet (zmodThreeOrbitRep i) ∩
        Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod (jorgensenZModThreeOrbitEquiv j) =
        ((Finset.univ.filter fun y : S3Prod ↦
          jorgensenDSRG36.Adj (zmodThreeOrbitRep i) y ∧ zmodThreeOrbitIndex y = j :
            Finset S3Prod) :
          Set S3Prod) := by
    ext y
    simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, Digraph.mem_orbitSet_iff,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← jorgensenZModThreeOrbitEquiv.apply_symm_apply (Quotient.mk'' y),
      jorgensenZModThreeOrbitEquiv.injective.eq_iff, jorgensenZModThreeOrbitEquiv_symm_mk]
  rw [hset, Set.ncard_coe_finset]

/-- The `12 × 12` row orbit matrix of `jorgensenDSRG36` under `jorgensenZModThreeAction`
satisfies `Digraph.IsRowOrbitMatrix` for `(36, 10, 5, 2, 3)`. -/
theorem isRowOrbitMatrix_jorgensenZModThree :
    Digraph.IsRowOrbitMatrix
      (Matrix.of fun i j ↦
        Digraph.rowOrbitMatrix (Multiplicative (ZMod 3)) jorgensenDSRG36
          (jorgensenZModThreeOrbitEquiv i) (jorgensenZModThreeOrbitEquiv j))
      (fun i ↦
        (Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod
          (jorgensenZModThreeOrbitEquiv i)).ncard)
      36 10 5 2 3 :=
  isDSRGWith_jorgensen36.isRowOrbitMatrix isAutAction_jorgensenZModThree
    jorgensenZModThreeOrbitEquiv

/-- Uniform orbit-length `(3, ..., 3)` form of `isRowOrbitMatrix_jorgensenZModThree`. -/
theorem isRowOrbitMatrix_jorgensenZModThree_uniform :
    Digraph.IsRowOrbitMatrix
      (Matrix.of fun i j ↦
        Digraph.rowOrbitMatrix (Multiplicative (ZMod 3)) jorgensenDSRG36
          (jorgensenZModThreeOrbitEquiv i) (jorgensenZModThreeOrbitEquiv j))
      (fun _ : Fin 12 ↦ 3) 36 10 5 2 3 := by
  simpa only [ncard_orbitSet_jorgensenZModThree] using isRowOrbitMatrix_jorgensenZModThree

/-- The `12 × 12` column orbit matrix of `jorgensenDSRG36` under `jorgensenZModThreeAction`
satisfies `Digraph.IsColOrbitMatrix` for `(36, 10, 5, 2, 3)`. -/
theorem isColOrbitMatrix_jorgensenZModThree :
    Digraph.IsColOrbitMatrix
      (Matrix.of fun i j ↦
        Digraph.colOrbitMatrix (Multiplicative (ZMod 3)) jorgensenDSRG36
          (jorgensenZModThreeOrbitEquiv i) (jorgensenZModThreeOrbitEquiv j))
      (fun i ↦
        (Digraph.orbitSet (Multiplicative (ZMod 3)) S3Prod
          (jorgensenZModThreeOrbitEquiv i)).ncard)
      36 10 5 2 3 :=
  isDSRGWith_jorgensen36.isColOrbitMatrix isAutAction_jorgensenZModThree
    jorgensenZModThreeOrbitEquiv

/-- Uniform orbit-length `(3, ..., 3)` form of `isColOrbitMatrix_jorgensenZModThree`. -/
theorem isColOrbitMatrix_jorgensenZModThree_uniform :
    Digraph.IsColOrbitMatrix
      (Matrix.of fun i j ↦
        Digraph.colOrbitMatrix (Multiplicative (ZMod 3)) jorgensenDSRG36
          (jorgensenZModThreeOrbitEquiv i) (jorgensenZModThreeOrbitEquiv j))
      (fun _ : Fin 12 ↦ 3) 36 10 5 2 3 := by
  simpa only [ncard_orbitSet_jorgensenZModThree] using isColOrbitMatrix_jorgensenZModThree

/-- Because all `jorgensenZModThreeAction` orbits have uniform length `3`, the row and column
orbit matrices coincide. -/
theorem rowOrbitMatrix_eq_colOrbitMatrix_jorgensenZModThree :
    Digraph.rowOrbitMatrix (Multiplicative (ZMod 3)) jorgensenDSRG36 =
      Digraph.colOrbitMatrix (Multiplicative (ZMod 3)) jorgensenDSRG36 := by
  ext ω₁ ω₂
  obtain ⟨i, rfl⟩ := jorgensenZModThreeOrbitEquiv.surjective ω₁
  obtain ⟨j, rfl⟩ := jorgensenZModThreeOrbitEquiv.surjective ω₂
  have hrec := isAutAction_jorgensenZModThree.ncard_orbitSet_mul_rowOrbitMatrix
    (jorgensenZModThreeOrbitEquiv i) (jorgensenZModThreeOrbitEquiv j)
  rw [ncard_orbitSet_jorgensenZModThree i, ncard_orbitSet_jorgensenZModThree j] at hrec
  omega

end ZModThreeOrbits

/-- Coordinate-swap action of `Multiplicative (ZMod 2)` on `S3Prod` via `jorgensenSwapIso`,
partitioning `S_3 × S_3` into `21` orbits of non-uniform lengths (`6` diagonal fixed points of
length `1` and `15` off-diagonal pairs of length `2`). -/
@[instance_reducible]
def jorgensenSwapZModTwoAction : MulAction (Multiplicative (ZMod 2)) S3Prod where
  smul g p := if g.toAdd = 0 then p else jorgensenSwapIso p
  one_smul p := by
    change (if (0 : ZMod 2) = 0 then p else jorgensenSwapIso p) = p
    simp
  mul_smul g h p := by
    rcases p with ⟨x, y⟩
    change (if (g * h).toAdd = 0 then (x, y) else (y, x)) =
      if g.toAdd = 0 then (if h.toAdd = 0 then (x, y) else (y, x))
      else jorgensenSwapIso (if h.toAdd = 0 then (x, y) else (y, x))
    have h11 : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
    by_cases hg : g.toAdd = 0 <;> by_cases hh : h.toAdd = 0
    · simp [hg, hh]
    · simp [hg, hh]
    · simp [hg, hh]
    · simp [hg, hh, h11 g.toAdd h.toAdd hg hh]

/-- Definitional unfolding of `jorgensenSwapZModTwoAction`. -/
lemma jorgensenSwapZModTwoAction_def :
    jorgensenSwapZModTwoAction = {
      smul := fun g p ↦ if g.toAdd = 0 then p else jorgensenSwapIso p
      one_smul := fun p ↦ by
        change (if (0 : ZMod 2) = 0 then p else jorgensenSwapIso p) = p
        simp
      mul_smul := fun g h p ↦ by
        rcases p with ⟨x, y⟩
        change (if (g * h).toAdd = 0 then (x, y) else (y, x)) =
          if g.toAdd = 0 then (if h.toAdd = 0 then (x, y) else (y, x))
          else jorgensenSwapIso (if h.toAdd = 0 then (x, y) else (y, x))
        have h11 : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
        by_cases hg : g.toAdd = 0 <;> by_cases hh : h.toAdd = 0
        · simp [hg, hh]
        · simp [hg, hh]
        · simp [hg, hh]
        · simp [hg, hh, h11 g.toAdd h.toAdd hg hh] } := rfl

/-- Evaluation of `jorgensenSwapZModTwoAction`. -/
@[simp, grind =]
theorem jorgensenSwapZModTwoAction_smul (g : Multiplicative (ZMod 2)) (p : S3Prod) :
    jorgensenSwapZModTwoAction.smul g p = if g.toAdd = 0 then p else jorgensenSwapIso p := rfl

/-- Orbit index in `Fin 21` for `jorgensenSwapZModTwoAction`, mapping the `6` diagonal fixed
points to `0..5` and the `15` off-diagonal pairs to `6..20`. -/
def swapOrbitIndex (p : S3Prod) : Fin 21 :=
  let a := (s3EquivFin6 p.1).val
  let b := (s3EquivFin6 p.2).val
  let m := min a b
  let M := max a b
  if h : m = M then ⟨m, by omega⟩
  else if h0 : m = 0 then ⟨6 + (M - 1), by omega⟩
  else if h1 : m = 1 then ⟨11 + (M - 2), by omega⟩
  else if h2 : m = 2 then ⟨15 + (M - 3), by omega⟩
  else if h3 : m = 3 then ⟨18 + (M - 4), by omega⟩
  else ⟨20, by omega⟩

/-- Coordinate pair in `Fin 6 × Fin 6` representing orbit `k : Fin 21` under
`jorgensenSwapZModTwoAction`. -/
def swapOrbitPair (k : Fin 21) : Fin 6 × Fin 6 :=
  if h0 : k.val < 6 then (⟨k.val, h0⟩, ⟨k.val, h0⟩)
  else if h1 : k.val < 11 then (0, ⟨k.val - 5, by omega⟩)
  else if h2 : k.val < 15 then (1, ⟨k.val - 9, by omega⟩)
  else if h3 : k.val < 18 then (2, ⟨k.val - 12, by omega⟩)
  else if h4 : k.val < 20 then (3, ⟨k.val - 14, by omega⟩)
  else (4, 5)

/-- Canonical orbit representative in `S3Prod` for index `k : Fin 21` under
`jorgensenSwapZModTwoAction`. -/
def swapOrbitRep (k : Fin 21) : S3Prod :=
  (s3EquivFin6.symm (swapOrbitPair k).1, s3EquivFin6.symm (swapOrbitPair k).2)

section ZModTwoSwapOrbits

attribute [local instance] jorgensenSwapZModTwoAction

/-- Explicit bijection between `Fin 21` and the `jorgensenSwapZModTwoAction` orbit quotient of
`S3Prod`, indexing the `6` diagonal fixed points by `0..5` and the `15` off-diagonal pairs by
`6..20`. -/
def jorgensenSwapZModTwoOrbitEquiv :
    Fin 21 ≃ MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) S3Prod where
  toFun k := Quotient.mk'' (swapOrbitRep k)
  invFun ω := Quotient.liftOn' ω swapOrbitIndex fun a b hab ↦ by
    rcases hab with ⟨g, rfl⟩
    revert g b; decide
  left_inv k := by revert k; decide
  right_inv ω := Quotient.inductionOn' ω fun p ↦ Quotient.sound' (by
    change ∃ g : Multiplicative (ZMod 2), g • p = swapOrbitRep (swapOrbitIndex p)
    revert p; decide)

/-- Evaluation of `jorgensenSwapZModTwoOrbitEquiv`. -/
@[simp]
theorem jorgensenSwapZModTwoOrbitEquiv_apply (k : Fin 21) :
    jorgensenSwapZModTwoOrbitEquiv k = Quotient.mk'' (swapOrbitRep k) := rfl

/-- Evaluation of `jorgensenSwapZModTwoOrbitEquiv.symm` on a quotient class. -/
@[simp]
theorem jorgensenSwapZModTwoOrbitEquiv_symm_mk (p : S3Prod) :
    jorgensenSwapZModTwoOrbitEquiv.symm (Quotient.mk'' p) = swapOrbitIndex p := rfl

/-- `jorgensenSwapZModTwoAction` acts by digraph automorphisms on `jorgensenDSRG36`. -/
theorem isAutAction_jorgensenSwapZModTwo :
    Digraph.IsAutAction (Multiplicative (ZMod 2)) S3Prod jorgensenDSRG36 := by
  intro g u v
  change jorgensenDSRG36.Adj (if g.toAdd = 0 then u else jorgensenSwapIso u)
      (if g.toAdd = 0 then v else jorgensenSwapIso v) ↔
    jorgensenDSRG36.Adj u v
  split_ifs
  · rfl
  · exact jorgensenSwapIso.map_rel_iff

/-- Orbit-length distribution of `jorgensenSwapZModTwoAction`: the `6` diagonal fixed-point
orbits (`k.val < 6`) have length `1`, and the `15` off-diagonal orbits (`6 ≤ k.val`) have
length `2`. -/
theorem ncard_orbitSet_jorgensenSwapZModTwo (k : Fin 21) :
    (Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod
        (jorgensenSwapZModTwoOrbitEquiv k)).ncard =
      if k.val < 6 then 1 else 2 := by
  have hset :
      Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod (jorgensenSwapZModTwoOrbitEquiv k) =
        ((Finset.univ.filter fun p : S3Prod ↦ swapOrbitIndex p = k : Finset S3Prod) :
          Set S3Prod) := by
    ext p
    simp only [Digraph.mem_orbitSet_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [← jorgensenSwapZModTwoOrbitEquiv.apply_symm_apply (Quotient.mk'' p),
      jorgensenSwapZModTwoOrbitEquiv.injective.eq_iff, jorgensenSwapZModTwoOrbitEquiv_symm_mk]
  rw [hset, Set.ncard_coe_finset]
  clear hset
  revert k; decide

/-- Each of the `6` diagonal fixed-point orbits (`k.val < 6`) under `jorgensenSwapZModTwoAction`
has cardinality `1`. -/
theorem ncard_orbitSet_jorgensenSwapZModTwo_diag (k : Fin 21) (hk : k.val < 6) :
    (Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod
        (jorgensenSwapZModTwoOrbitEquiv k)).ncard = 1 := by
  rw [ncard_orbitSet_jorgensenSwapZModTwo]
  split_ifs; rfl

/-- Each of the `15` off-diagonal orbits (`6 ≤ k.val`) under `jorgensenSwapZModTwoAction` has
cardinality `2`. -/
theorem ncard_orbitSet_jorgensenSwapZModTwo_offDiag (k : Fin 21) (hk : 6 ≤ k.val) :
    (Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod
        (jorgensenSwapZModTwoOrbitEquiv k)).ncard = 2 := by
  rw [ncard_orbitSet_jorgensenSwapZModTwo]
  split_ifs
  · omega
  · rfl

/-- Entry `(i, j)` of the `21 × 21` row orbit matrix of `jorgensenDSRG36` under
`jorgensenSwapZModTwoAction`. -/
theorem rowOrbitMatrix_jorgensenSwapZModTwo_apply (i j : Fin 21) :
    Digraph.rowOrbitMatrix (Multiplicative (ZMod 2)) jorgensenDSRG36
        (jorgensenSwapZModTwoOrbitEquiv i) (jorgensenSwapZModTwoOrbitEquiv j) =
      (Finset.univ.filter fun y : S3Prod ↦
        jorgensenDSRG36.Adj (swapOrbitRep i) y ∧ swapOrbitIndex y = j).card := by
  have hmem : swapOrbitRep i ∈
      Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod (jorgensenSwapZModTwoOrbitEquiv i) :=
    Digraph.mem_orbitSet_iff.mpr rfl
  rw [isAutAction_jorgensenSwapZModTwo.rowOrbitMatrix_apply hmem
    (jorgensenSwapZModTwoOrbitEquiv j)]
  have hset :
      jorgensenDSRG36.outNeighborSet (swapOrbitRep i) ∩
        Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod (jorgensenSwapZModTwoOrbitEquiv j) =
        ((Finset.univ.filter fun y : S3Prod ↦
          jorgensenDSRG36.Adj (swapOrbitRep i) y ∧ swapOrbitIndex y = j : Finset S3Prod) :
          Set S3Prod) := by
    ext y
    simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, Digraph.mem_orbitSet_iff,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← jorgensenSwapZModTwoOrbitEquiv.apply_symm_apply (Quotient.mk'' y),
      jorgensenSwapZModTwoOrbitEquiv.injective.eq_iff, jorgensenSwapZModTwoOrbitEquiv_symm_mk]
  rw [hset, Set.ncard_coe_finset]

/-- Entry `(i, j)` of the `21 × 21` column orbit matrix of `jorgensenDSRG36` under
`jorgensenSwapZModTwoAction`. -/
theorem colOrbitMatrix_jorgensenSwapZModTwo_apply (i j : Fin 21) :
    Digraph.colOrbitMatrix (Multiplicative (ZMod 2)) jorgensenDSRG36
        (jorgensenSwapZModTwoOrbitEquiv i) (jorgensenSwapZModTwoOrbitEquiv j) =
      (Finset.univ.filter fun x : S3Prod ↦
        jorgensenDSRG36.Adj x (swapOrbitRep j) ∧ swapOrbitIndex x = i).card := by
  have hmem : swapOrbitRep j ∈
      Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod (jorgensenSwapZModTwoOrbitEquiv j) :=
    Digraph.mem_orbitSet_iff.mpr rfl
  rw [isAutAction_jorgensenSwapZModTwo.colOrbitMatrix_apply
    (jorgensenSwapZModTwoOrbitEquiv i) hmem]
  have hset :
      jorgensenDSRG36.inNeighborSet (swapOrbitRep j) ∩
        Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod (jorgensenSwapZModTwoOrbitEquiv i) =
        ((Finset.univ.filter fun x : S3Prod ↦
          jorgensenDSRG36.Adj x (swapOrbitRep j) ∧ swapOrbitIndex x = i : Finset S3Prod) :
          Set S3Prod) := by
    ext x
    simp only [Set.mem_inter_iff, Digraph.mem_inNeighborSet_iff, Digraph.mem_orbitSet_iff,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← jorgensenSwapZModTwoOrbitEquiv.apply_symm_apply (Quotient.mk'' x),
      jorgensenSwapZModTwoOrbitEquiv.injective.eq_iff, jorgensenSwapZModTwoOrbitEquiv_symm_mk]
  rw [hset, Set.ncard_coe_finset]

/-- The `21 × 21` row orbit matrix of `jorgensenDSRG36` under `jorgensenSwapZModTwoAction`
satisfies `Digraph.IsRowOrbitMatrix` for `(36, 10, 5, 2, 3)`. -/
theorem isRowOrbitMatrix_jorgensenSwapZModTwo :
    Digraph.IsRowOrbitMatrix
      (Matrix.of fun i j ↦
        Digraph.rowOrbitMatrix (Multiplicative (ZMod 2)) jorgensenDSRG36
          (jorgensenSwapZModTwoOrbitEquiv i) (jorgensenSwapZModTwoOrbitEquiv j))
      (fun i ↦
        (Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod
          (jorgensenSwapZModTwoOrbitEquiv i)).ncard)
      36 10 5 2 3 :=
  isDSRGWith_jorgensen36.isRowOrbitMatrix isAutAction_jorgensenSwapZModTwo
    jorgensenSwapZModTwoOrbitEquiv

/-- Explicit non-uniform orbit-length `(1^6, 2^15)` form of
`isRowOrbitMatrix_jorgensenSwapZModTwo`. -/
theorem isRowOrbitMatrix_jorgensenSwapZModTwo_lengths :
    Digraph.IsRowOrbitMatrix
      (Matrix.of fun i j ↦
        Digraph.rowOrbitMatrix (Multiplicative (ZMod 2)) jorgensenDSRG36
          (jorgensenSwapZModTwoOrbitEquiv i) (jorgensenSwapZModTwoOrbitEquiv j))
      (fun i : Fin 21 ↦ if i.val < 6 then 1 else 2) 36 10 5 2 3 := by
  simpa only [ncard_orbitSet_jorgensenSwapZModTwo] using isRowOrbitMatrix_jorgensenSwapZModTwo

/-- The `21 × 21` column orbit matrix of `jorgensenDSRG36` under `jorgensenSwapZModTwoAction`
satisfies `Digraph.IsColOrbitMatrix` for `(36, 10, 5, 2, 3)`. -/
theorem isColOrbitMatrix_jorgensenSwapZModTwo :
    Digraph.IsColOrbitMatrix
      (Matrix.of fun i j ↦
        Digraph.colOrbitMatrix (Multiplicative (ZMod 2)) jorgensenDSRG36
          (jorgensenSwapZModTwoOrbitEquiv i) (jorgensenSwapZModTwoOrbitEquiv j))
      (fun i ↦
        (Digraph.orbitSet (Multiplicative (ZMod 2)) S3Prod
          (jorgensenSwapZModTwoOrbitEquiv i)).ncard)
      36 10 5 2 3 :=
  isDSRGWith_jorgensen36.isColOrbitMatrix isAutAction_jorgensenSwapZModTwo
    jorgensenSwapZModTwoOrbitEquiv

/-- Explicit non-uniform orbit-length `(1^6, 2^15)` form of
`isColOrbitMatrix_jorgensenSwapZModTwo`. -/
theorem isColOrbitMatrix_jorgensenSwapZModTwo_lengths :
    Digraph.IsColOrbitMatrix
      (Matrix.of fun i j ↦
        Digraph.colOrbitMatrix (Multiplicative (ZMod 2)) jorgensenDSRG36
          (jorgensenSwapZModTwoOrbitEquiv i) (jorgensenSwapZModTwoOrbitEquiv j))
      (fun i : Fin 21 ↦ if i.val < 6 then 1 else 2) 36 10 5 2 3 := by
  simpa only [ncard_orbitSet_jorgensenSwapZModTwo] using isColOrbitMatrix_jorgensenSwapZModTwo

/-- Because `jorgensenSwapZModTwoAction` has non-uniform orbit lengths (`1` and `2`), its row
orbit matrix does not equal the transpose of its column orbit matrix. -/
theorem rowOrbitMatrix_ne_transpose_colOrbitMatrix_jorgensenSwapZModTwo :
    Digraph.rowOrbitMatrix (Multiplicative (ZMod 2)) jorgensenDSRG36 ≠
      (Digraph.colOrbitMatrix (Multiplicative (ZMod 2)) jorgensenDSRG36)ᵀ := by
  intro heq
  have h012 := congr_fun (congr_fun heq (jorgensenSwapZModTwoOrbitEquiv 0))
    (jorgensenSwapZModTwoOrbitEquiv 12)
  rw [Matrix.transpose_apply, rowOrbitMatrix_jorgensenSwapZModTwo_apply,
    colOrbitMatrix_jorgensenSwapZModTwo_apply] at h012
  have hrow : (Finset.univ.filter fun y : S3Prod ↦
      jorgensenDSRG36.Adj (swapOrbitRep 0) y ∧ swapOrbitIndex y = 12).card = 2 := by
    decide
  have hcol : (Finset.univ.filter fun x : S3Prod ↦
      jorgensenDSRG36.Adj x (swapOrbitRep 0) ∧ swapOrbitIndex x = 12).card = 0 := by
    decide
  omega

end ZModTwoSwapOrbits

end OrbitMatrixVerifications

end Papers.arxiv_2412_14787
