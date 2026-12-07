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
4. **Explicit DSRG witnesses for the remaining four Section 6 parameter families**:
   - `dsrg52Deg12` (`isProperDSRGWith_dsrg52_12_3_2_3`, `exists_properDSRG_52_12_3_2_3`) and
     `dsrg52Deg15` (`isProperDSRGWith_dsrg52_15_6_5_4`, `exists_properDSRG_52_15_6_5_4`)
     constructed from `PSL(3, 3)` on the `52` point-line flags of `PG(2, 3)`.
   - `dsrg55Deg20` (`isProperDSRGWith_dsrg55_20_8_6_8`, `exists_properDSRG_55_20_8_6_8`) and
     `dsrg55Deg24` (`isProperDSRGWith_dsrg55_24_12_11_10`,
     `exists_properDSRG_55_24_12_11_10`) constructed as orbital graphs of `PSL(2, 11)` on the `55`
     left cosets of `A_4`.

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
- `pg23Points`, `pg23Incident`, `pg23Flags`, `dsrg52Deg12`, `dsrg52Deg15`,
  `isProperDSRGWith_dsrg52_12_3_2_3`, `exists_properDSRG_52_12_3_2_3`,
  `isProperDSRGWith_dsrg52_15_6_5_4`, `exists_properDSRG_52_15_6_5_4`,
  `dsrg55Deg20`, `dsrg55Deg24`,
  `isProperDSRGWith_dsrg55_20_8_6_8`, `exists_properDSRG_55_20_8_6_8`,
  `isProperDSRGWith_dsrg55_24_12_11_10`, `exists_properDSRG_55_24_12_11_10`

## Source correspondence

- `main.tex`:
  - Section 6: parameter admissibility, explicit DSRG witnesses for all five
    parameter families (Tables 1–5), Jørgensen's `(36, 10, 5, 2, 3)`-DSRG on `S_3 × S_3` with
    `(S_3 × S_3) : Z_2` symmetry, and its `Z_3` and `Z_2` orbit matrices.

## Formalization Notes

- In `main.tex` (abstract, introduction, Section 4 parameter summary, and the Section 6 heading),
  the third parameter family is written as `(52, 15, 6, 5, 6)`, whereas the Section 6 body and
  Table 3 give `DSRG(52, 15, 6, 5, 4)`. No `(52, 15, 6, 5, 6)`-DSRG can exist because
  `15^2 = 225 ≠ 297 = 6 + 15 * 5 + (52 - 15 - 1) * 6` (`erratum_not_exists_dsrg_52_15_6_5_6`),
  while `(52, 15, 6, 5, 4)` satisfies all admissibility conditions
  (`admissible_dsrg_52_15_6_5_4`).
-/

public section

open Finset PaperLib
open scoped Matrix

namespace Papers.arxiv_2412_14787

/-! ### 1. Proper DSRG Parameter Admissibility and Duval Eigenvalues -/

section ParameterAdmissibility

/-- Necessary admissibility conditions for proper DSRG parameters `(v, k, t, l, μ)`:
`0 < t < k < v`, the quadratic two-walk identity `k ^ 2 = t + k * l + (v - k - 1) * μ`, and
existence of Duval's strictly ordered integer non-principal eigenvalues `σ < ρ` with nonnegative
multiplicities `mρ + mσ = v - 1` summing with `k` to zero trace. -/
@[expose] def IsAdmissibleProperDSRGParams (v k t l μ : ℕ) : Prop :=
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
@[expose] def t0 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Definitional unfolding of `t0`. -/
lemma t0_def : t0 = Equiv.swap 1 2 := rfl

/-- The transposition `(0 1)` in `Equiv.Perm (Fin 3)`. -/
@[expose] def t1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Definitional unfolding of `t1`. -/
lemma t1_def : t1 = Equiv.swap 0 1 := rfl

/-- The `3`-cycle `(0 1 2)` in `Equiv.Perm (Fin 3)`. -/
@[expose] def s1 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

/-- Definitional unfolding of `s1`. -/
lemma s1_def : s1 = ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩ := rfl

/-- The `3`-element subset `{1, t1, s1}` of `Equiv.Perm (Fin 3)`. -/
@[expose] def Bset : Finset (Equiv.Perm (Fin 3)) := {1, t1, s1}

/-- Definitional unfolding of `Bset`. -/
lemma Bset_def : Bset = {1, t1, s1} := rfl

/-- The `2`-element subset `{t1, s1}` of `Equiv.Perm (Fin 3)`. -/
@[expose] def Aset : Finset (Equiv.Perm (Fin 3)) := {t1, s1}

/-- Definitional unfolding of `Aset`. -/
lemma Aset_def : Aset = {t1, s1} := rfl

/-- Jørgensen's `10`-element connection set `({t0} × B) ∪ (B × {t0}) ∪ (A × A)` in
`S_3 × S_3`. -/
@[expose] def jorgensenConnectionSet : Finset S3Prod :=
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
@[expose] def jorgensenDSRG36 : Digraph S3Prod :=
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
@[expose] def jorgensenLeftMulIso (g : S3Prod) : jorgensenDSRG36.Iso jorgensenDSRG36 :=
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
@[expose] def jorgensenSwapIso : jorgensenDSRG36.Iso jorgensenDSRG36 where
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
@[expose] def jorgensenAut72 (g : S3Prod) (ε : ZMod 2) : jorgensenDSRG36.Iso jorgensenDSRG36 :=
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
@[expose] def fin6ToS3 (i : Fin 6) : Equiv.Perm (Fin 3) :=
  match i with
  | 0 => 1
  | 1 => s1
  | 2 => s1 ^ 2
  | 3 => t0
  | 4 => t1
  | 5 => t0 * s1

/-- Coordinate map from `Equiv.Perm (Fin 3)` to `Fin 6` inverse to `fin6ToS3`. -/
@[expose] def s3ToFin6 (p : Equiv.Perm (Fin 3)) : Fin 6 :=
  if p 0 = 0 then (if p 1 = 1 then 0 else 3)
  else if p 0 = 1 then (if p 1 = 2 then 1 else 4)
  else if p 1 = 0 then 2
  else 5

/-- Computable equivalence `Equiv.Perm (Fin 3) ≃ Fin 6`. -/
@[expose] def s3EquivFin6 : Equiv.Perm (Fin 3) ≃ Fin 6 where
  toFun := s3ToFin6
  invFun := fin6ToS3
  left_inv p := by revert p; decide
  right_inv i := by revert i; decide

/-- Left multiplication action of `Multiplicative (ZMod 3)` on `S3Prod` via
`((s1 ^ g.toAdd.val), 1)`, partitioning `S_3 × S_3` into `12` orbits of uniform length `3`. -/
@[expose, instance_reducible]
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
@[expose] def zmodThreeOrbitIndex (p : S3Prod) : Fin 12 :=
  ⟨((s3EquivFin6 p.1).val / 3) * 6 + (s3EquivFin6 p.2).val, by omega⟩

/-- Canonical orbit representative in `S3Prod` for index `i : Fin 12` under
`jorgensenZModThreeAction`. -/
@[expose] def zmodThreeOrbitRep (i : Fin 12) : S3Prod :=
  (s3EquivFin6.symm ⟨(i.val / 6) * 3, by omega⟩, s3EquivFin6.symm ⟨i.val % 6, by omega⟩)

section ZModThreeOrbits

attribute [local instance] jorgensenZModThreeAction

/-- Explicit bijection between `Fin 12` and the `jorgensenZModThreeAction` orbit quotient of
`S3Prod`. -/
@[expose] def jorgensenZModThreeOrbitEquiv :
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
@[expose, instance_reducible]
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
@[expose] def swapOrbitIndex (p : S3Prod) : Fin 21 :=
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
@[expose] def swapOrbitPair (k : Fin 21) : Fin 6 × Fin 6 :=
  if h0 : k.val < 6 then (⟨k.val, h0⟩, ⟨k.val, h0⟩)
  else if h1 : k.val < 11 then (0, ⟨k.val - 5, by omega⟩)
  else if h2 : k.val < 15 then (1, ⟨k.val - 9, by omega⟩)
  else if h3 : k.val < 18 then (2, ⟨k.val - 12, by omega⟩)
  else if h4 : k.val < 20 then (3, ⟨k.val - 14, by omega⟩)
  else (4, 5)

/-- Canonical orbit representative in `S3Prod` for index `k : Fin 21` under
`jorgensenSwapZModTwoAction`. -/
@[expose] def swapOrbitRep (k : Fin 21) : S3Prod :=
  (s3EquivFin6.symm (swapOrbitPair k).1, s3EquivFin6.symm (swapOrbitPair k).2)

section ZModTwoSwapOrbits

attribute [local instance] jorgensenSwapZModTwoAction

/-- Explicit bijection between `Fin 21` and the `jorgensenSwapZModTwoAction` orbit quotient of
`S3Prod`, indexing the `6` diagonal fixed points by `0..5` and the `15` off-diagonal pairs by
`6..20`. -/
@[expose] def jorgensenSwapZModTwoOrbitEquiv :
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

/-! ### 6. Explicit DSRG Witnesses for the Remaining Four Parameter Families -/

section NonJorgensenDSRGWitnesses

private lemma isProperDSRGWith_of_isVertexTransitive_row0 {v : ℕ} [NeZero v]
    (D : Digraph (Fin v)) (adj : Fin v → Fin v → Bool)
    (hadj : ∀ x y, D.Adj x y ↔ adj x y = true) {k t l μ : ℕ} (ht : 0 < t) (htk : t < k)
    (htrans : ∀ x : Fin v, ∃ φ : D.Iso D, φ 0 = x)
    (hloop0 : adj 0 0 = false)
    (hout0 : (List.finRange v).countP (adj 0) = k)
    (hin0 : (List.finRange v).countP (fun x ↦ adj x 0) = k)
    (hself0 : (List.finRange v).countP (fun z ↦ adj 0 z && adj z 0) = t)
    (hwalk0 : (List.finRange v).all (fun y ↦
      if y == 0 then true
      else
        let w := (List.finRange v).countP (fun z ↦ adj 0 z && adj z y)
        if adj 0 y then w == l else w == μ) = true) :
    D.IsProperDSRGWith v k t l μ := by
  classical
  have hncard : ∀ x y : Fin v, (D.outNeighborSet x ∩ D.inNeighborSet y).ncard =
      (List.finRange v).countP (fun z ↦ adj x z && adj z y) := by
    intro x y
    have hcoe : ((Finset.univ.filter fun z : Fin v ↦ D.Adj x z ∧ D.Adj z y : Finset (Fin v)) :
        Set (Fin v)) = D.outNeighborSet x ∩ D.inNeighborSet y := by
      ext z; simp
    rw [← hcoe, Set.ncard_coe_finset, List.countP_eq_length_filter]
    have hl : (List.finRange v).Nodup := List.nodup_finRange v
    rw [← List.toFinset_card_of_nodup (hl.filter _)]
    congr 1; ext z
    simp [hadj, Bool.and_eq_true]
  have hout_deg : D.outDegree 0 = k := by
    rw [D.outDegree_eq_card_filter, ← hout0, List.countP_eq_length_filter]
    have hl : (List.finRange v).Nodup := List.nodup_finRange v
    rw [← List.toFinset_card_of_nodup (hl.filter _)]
    congr 1; ext z; simp [hadj]
  have hin_deg : D.inDegree 0 = k := by
    rw [D.inDegree_eq_card_filter, ← hin0, List.countP_eq_length_filter]
    have hl : (List.finRange v).Nodup := List.nodup_finRange v
    rw [← List.toFinset_card_of_nodup (hl.filter _)]
    congr 1; ext z; simp [hadj]
  have hncard_iso : ∀ (φ : D.Iso D) (a b : Fin v),
      (D.outNeighborSet (φ a) ∩ D.inNeighborSet (φ b)).ncard =
        (D.outNeighborSet a ∩ D.inNeighborSet b).ncard := by
    intro φ a b
    refine Set.ncard_congr (fun z _ ↦ φ.symm z) ?_ ?_ ?_
    · rintro z ⟨h1, h2⟩
      exact ⟨by simpa [φ.symm_apply_apply] using (φ.symm.map_rel_iff).mpr h1,
        by simpa [φ.symm_apply_apply] using (φ.symm.map_rel_iff).mpr h2⟩
    · intro z₁ z₂ _ _ h; exact φ.symm.injective h
    · rintro w ⟨h1, h2⟩
      refine ⟨φ w, ⟨?_, ?_⟩, φ.symm_apply_apply w⟩
      · simpa using (φ.map_rel_iff).mpr h1
      · simpa using (φ.map_rel_iff).mpr h2
  have hloop : D.IsLoopless := by
    intro x hxx
    obtain ⟨φ, rfl⟩ := htrans x
    have h00 : D.Adj 0 0 := (φ.map_rel_iff).mp hxx
    rw [hadj] at h00; simp [hloop0] at h00
  have hreg : D.IsRegularOfDegree k := by
    intro x
    obtain ⟨φ, rfl⟩ := htrans x
    refine ⟨?_, ?_⟩
    · rw [D.outDegree_eq_card_filter, ← hout_deg, D.outDegree_eq_card_filter]
      refine Finset.card_bij (fun z _ ↦ φ.symm z) ?_ (fun _ _ _ _ h ↦ φ.symm.injective h) ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        simpa using (φ.symm.map_rel_iff).mpr hz
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact ⟨φ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ.map_rel_iff).mpr hw⟩,
          φ.symm_apply_apply w⟩
    · rw [D.inDegree_eq_card_filter, ← hin_deg, D.inDegree_eq_card_filter]
      refine Finset.card_bij (fun z _ ↦ φ.symm z) ?_ (fun _ _ _ _ h ↦ φ.symm.injective h) ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        simpa using (φ.symm.map_rel_iff).mpr hz
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact ⟨φ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (φ.map_rel_iff).mpr hw⟩,
          φ.symm_apply_apply w⟩
  have hwalk_all : ∀ y : Fin v, y ≠ 0 →
      let w := (D.outNeighborSet 0 ∩ D.inNeighborSet y).ncard
      if D.Adj 0 y then w = l else w = μ := by
    intro y hy0
    have hy := List.all_eq_true.mp hwalk0 y (List.mem_finRange y)
    have hbeq : (y == 0) = false := beq_false_of_ne hy0
    rw [hbeq] at hy
    dsimp only at hy
    rw [hncard 0 y]
    by_cases hadj0 : D.Adj 0 y
    · have hbt : adj 0 y = true := (hadj 0 y).mp hadj0
      simp only [hadj0, ↓reduceIte, hbt] at hy ⊢
      exact beq_iff_eq.mp hy
    · have hbf : adj 0 y = false := Bool.eq_false_iff.mpr fun ht' ↦ hadj0 ((hadj 0 y).mpr ht')
      simp only [hadj0, ↓reduceIte, hbf] at hy ⊢
      exact beq_iff_eq.mp hy
  refine ⟨⟨Fintype.card_fin v, hloop, hreg, ?_, ?_, ?_⟩, ht, htk⟩
  · intro x
    obtain ⟨φ, rfl⟩ := htrans x
    rw [hncard_iso φ 0 0, hncard 0 0]
    exact hself0
  · intro x y hxy hadjxy
    obtain ⟨φ, rfl⟩ := htrans x
    let y' := φ.symm y
    have hy'0 : y' ≠ 0 := fun h ↦ hxy (by simpa [y'] using congrArg φ h.symm)
    have hadj0y' : D.Adj 0 y' := by simpa [y'] using (φ.symm.map_rel_iff).mpr hadjxy
    have hy_eq : φ y' = y := φ.apply_symm_apply y
    rw [← hy_eq, hncard_iso φ 0 y']
    simpa [hadj0y'] using hwalk_all y' hy'0
  · intro x y hxy hnadjxy
    obtain ⟨φ, rfl⟩ := htrans x
    let y' := φ.symm y
    have hy'0 : y' ≠ 0 := fun h ↦ hxy (by simpa [y'] using congrArg φ h.symm)
    have hnadj0y' : ¬ D.Adj 0 y' := fun h ↦ hnadjxy (by simpa [y'] using (φ.map_rel_iff).mpr h)
    have hy_eq : φ y' = y := φ.apply_symm_apply y
    rw [← hy_eq, hncard_iso φ 0 y']
    simpa [hnadj0y'] using hwalk_all y' hy'0

/-- Evaluates a binary word index `n` (base-2 decomposition) with fuel `fuel` on `Fin v` using
generators `f₁, f₂`. -/
def evalWordFn {v : ℕ} (f₁ f₂ : Fin v → Fin v) : ℕ → ℕ → Fin v → Fin v
  | 0, _, x => x
  | fuel + 1, n, x =>
    if n ≤ 1 then x
    else
      let step := if n % 2 == 1 then f₂ else f₁
      evalWordFn f₁ f₂ fuel (n / 2) (step x)

private def evalWordIso {V : Type*} {D : Digraph V} (g₁ g₂ : D.Iso D) : ℕ → ℕ → D.Iso D
  | 0, _ => RelIso.refl _
  | fuel + 1, n =>
    if n ≤ 1 then RelIso.refl _
    else
      let step := if n % 2 == 1 then g₂ else g₁
      step.trans (evalWordIso g₁ g₂ fuel (n / 2))

private lemma evalWordIso_apply {v : ℕ} {D : Digraph (Fin v)} (g₁ g₂ : D.Iso D) :
    ∀ (fuel n : ℕ) (x : Fin v), evalWordIso g₁ g₂ fuel n x = evalWordFn g₁ g₂ fuel n x
  | 0, _, _ => by simp [evalWordIso, evalWordFn]
  | fuel + 1, n, x => by
    dsimp only [evalWordIso, evalWordFn]
    split_ifs <;> simp [evalWordIso_apply g₁ g₂ fuel (n / 2)]

/-! #### 6a. `DSRG(52, 12, 3, 2, 3)` and `DSRG(52, 15, 6, 5, 4)` on Flags of `PG(2, 3)` -/

/-- The `13` projective points of `PG(2, 3)`, represented as normalized triples over `Fin 3`. -/
def pg23Points : Vector (Fin 3 × Fin 3 × Fin 3) 13 :=
  #v[(0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2),
     (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2)]

/-- Incidence predicate between a point `p : Fin 13` and line `l : Fin 13` in `PG(2, 3)`. -/
def pg23Incident (p l : Fin 13) : Bool :=
  let u := pg23Points[p]
  let w := pg23Points[l]
  (u.1.val * w.1.val + u.2.1.val * w.2.1.val + u.2.2.val * w.2.2.val) % 3 == 0

/-- Enumeration of the `52` point-line flags `(p, l)` of `PG(2, 3)`. -/
def pg23Flags : Vector (Fin 13 × Fin 13) 52 :=
  #v[(0, 1), (0, 4), (0, 7), (0, 10), (1, 0), (1, 4),
     (1, 5), (1, 6), (2, 3), (2, 4), (2, 9), (2, 11),
     (3, 2), (3, 4), (3, 8), (3, 12), (4, 0), (4, 1),
     (4, 2), (4, 3), (5, 1), (5, 6), (5, 9), (5, 12),
     (6, 1), (6, 5), (6, 8), (6, 11), (7, 0), (7, 10),
     (7, 11), (7, 12), (8, 3), (8, 6), (8, 8), (8, 10),
     (9, 2), (9, 5), (9, 9), (9, 10), (10, 0), (10, 7),
     (10, 8), (10, 9), (11, 2), (11, 6), (11, 7), (11, 11),
     (12, 3), (12, 5), (12, 7), (12, 12)]

/-- Boolean adjacency function on `Fin 52` for the `(52, 12, 3, 2, 3)` flag DSRG of `PG(2, 3)`:
`(p₁, l₁) → (p₂, l₂)` iff the flags are distinct and either `p₁ = p₂`, or `p₁ ∈ l₂` and
`p₂ ∉ l₁`. -/
def dsrg52Deg12Adj (i j : Fin 52) : Bool :=
  let f₁ := pg23Flags[i]
  let f₂ := pg23Flags[j]
  (i != j) && ((f₁.1 == f₂.1) || (pg23Incident f₁.1 f₂.2 && !pg23Incident f₂.1 f₁.2))

/-- Explicit `(52, 12, 3, 2, 3)`-DSRG constructed from the flags of `PG(2, 3)` under `PSL(3, 3)`. -/
def dsrg52Deg12 : Digraph (Fin 52) where
  Adj i j := dsrg52Deg12Adj i j = true

/-- Boolean adjacency function on `Fin 52` for the `(52, 15, 6, 5, 4)` flag DSRG of `PG(2, 3)`:
`(p₁, l₁) → (p₂, l₂)` iff the flags are distinct and `p₁ = p₂`, `l₁ = l₂`, or `p₁ ∈ l₂ ∧ p₂ ∉ l₁`.
-/
def dsrg52Deg15Adj (i j : Fin 52) : Bool :=
  let f₁ := pg23Flags[i]
  let f₂ := pg23Flags[j]
  (i != j) &&
    ((f₁.1 == f₂.1) || (f₁.2 == f₂.2) || (pg23Incident f₁.1 f₂.2 && !pg23Incident f₂.1 f₁.2))

/-- Explicit `(52, 15, 6, 5, 4)`-DSRG constructed from the flags of `PG(2, 3)` under `PSL(3, 3)`. -/
def dsrg52Deg15 : Digraph (Fin 52) where
  Adj i j := dsrg52Deg15Adj i j = true

/-- First `PSL(3, 3)` flag generator permutation on `Fin 52`. -/
def pg23GenAVec : Vector (Fin 52) 52 :=
  #v[5, 4, 6, 7, 17, 16, 18, 19, 29, 28, 30, 31, 41,
     40, 42, 43, 0, 1, 2, 3, 9, 8, 11, 10, 13, 12,
     14, 15, 20, 21, 23, 22, 35, 32, 34, 33, 46, 44, 47,
     45, 24, 25, 26, 27, 50, 48, 49, 51, 39, 36, 37, 38]

/-- Inverse of `pg23GenAVec` on `Fin 52`. -/
def pg23GenAInvVec : Vector (Fin 52) 52 :=
  #v[16, 17, 18, 19, 1, 0, 2, 3, 21, 20, 23, 22, 25,
     24, 26, 27, 5, 4, 6, 7, 28, 29, 31, 30, 40, 41,
     42, 43, 9, 8, 10, 11, 33, 35, 34, 32, 49, 50, 51,
     48, 13, 12, 14, 15, 37, 39, 36, 38, 45, 46, 44, 47]

/-- Second `PSL(3, 3)` flag generator permutation on `Fin 52`. -/
def pg23GenBVec : Vector (Fin 52) 52 :=
  #v[8, 11, 9, 10, 28, 30, 31, 29, 44, 47, 45, 46, 24,
     27, 25, 26, 16, 19, 17, 18, 32, 35, 33, 34, 48, 51,
     49, 50, 40, 43, 41, 42, 36, 39, 37, 38, 20, 23, 21,
     22, 4, 5, 6, 7, 0, 3, 1, 2, 12, 15, 13, 14]

/-- Inverse of `pg23GenBVec` on `Fin 52`. -/
def pg23GenBInvVec : Vector (Fin 52) 52 :=
  #v[44, 46, 47, 45, 40, 41, 42, 43, 0, 2, 3, 1, 48,
     50, 51, 49, 16, 18, 19, 17, 36, 38, 39, 37, 12, 14,
     15, 13, 4, 7, 5, 6, 20, 22, 23, 21, 32, 34, 35,
     33, 28, 30, 31, 29, 8, 10, 11, 9, 24, 26, 27, 25]

/-- BFS reachability words from `0` to all `52` flags under `pg23GenAVec` and `pg23GenBVec`. -/
def pg23Words52 : Vector ℕ 52 :=
  #v[1, 365, 217, 114, 107, 2, 438, 29, 3, 473, 18, 361, 38,
     27, 118, 37, 4, 237, 109, 45, 457, 9, 233, 10, 102, 22,
     101, 21, 235, 5, 6, 950, 73, 41, 26, 25, 201, 19, 57,
     105, 43, 14, 182, 13, 7, 50, 329, 89, 82, 229, 11, 54]

private def pg23GenA52_12 : dsrg52Deg12.Iso dsrg52Deg12 where
  toFun i := pg23GenAVec[i]
  invFun i := pg23GenAInvVec[i]
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide
  map_rel_iff' := by
    intro i j
    change dsrg52Deg12Adj (pg23GenAVec[i]) (pg23GenAVec[j]) = true ↔ dsrg52Deg12Adj i j = true
    suffices h : ∀ a b : Fin 52, dsrg52Deg12Adj (pg23GenAVec[a]) (pg23GenAVec[b]) =
        dsrg52Deg12Adj a b by
      rw [h i j]
    decide

private def pg23GenB52_12 : dsrg52Deg12.Iso dsrg52Deg12 where
  toFun i := pg23GenBVec[i]
  invFun i := pg23GenBInvVec[i]
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide
  map_rel_iff' := by
    intro i j
    change dsrg52Deg12Adj (pg23GenBVec[i]) (pg23GenBVec[j]) = true ↔ dsrg52Deg12Adj i j = true
    suffices h : ∀ a b : Fin 52, dsrg52Deg12Adj (pg23GenBVec[a]) (pg23GenBVec[b]) =
        dsrg52Deg12Adj a b by
      rw [h i j]
    decide

private def pg23GenA52_15 : dsrg52Deg15.Iso dsrg52Deg15 where
  toFun i := pg23GenAVec[i]
  invFun i := pg23GenAInvVec[i]
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide
  map_rel_iff' := by
    intro i j
    change dsrg52Deg15Adj (pg23GenAVec[i]) (pg23GenAVec[j]) = true ↔ dsrg52Deg15Adj i j = true
    suffices h : ∀ a b : Fin 52, dsrg52Deg15Adj (pg23GenAVec[a]) (pg23GenAVec[b]) =
        dsrg52Deg15Adj a b by
      rw [h i j]
    decide

private def pg23GenB52_15 : dsrg52Deg15.Iso dsrg52Deg15 where
  toFun i := pg23GenBVec[i]
  invFun i := pg23GenBInvVec[i]
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide
  map_rel_iff' := by
    intro i j
    change dsrg52Deg15Adj (pg23GenBVec[i]) (pg23GenBVec[j]) = true ↔ dsrg52Deg15Adj i j = true
    suffices h : ∀ a b : Fin 52, dsrg52Deg15Adj (pg23GenBVec[a]) (pg23GenBVec[b]) =
        dsrg52Deg15Adj a b by
      rw [h i j]
    decide

private lemma pg23Words52_reach (x : Fin 52) :
    evalWordFn (fun i ↦ pg23GenAVec[i]) (fun i ↦ pg23GenBVec[i]) 15 (pg23Words52[x]) 0 = x := by
  revert x; decide

/-- `dsrg52Deg12` is a proper `(52, 12, 3, 2, 3)`-DSRG. -/
theorem isProperDSRGWith_dsrg52_12_3_2_3 :
    dsrg52Deg12.IsProperDSRGWith 52 12 3 2 3 :=
  isProperDSRGWith_of_isVertexTransitive_row0 dsrg52Deg12 dsrg52Deg12Adj
    (fun _ _ ↦ .rfl) (by decide) (by decide)
    (fun x ↦ ⟨evalWordIso pg23GenA52_12 pg23GenB52_12 15 (pg23Words52[x]),
      by rw [evalWordIso_apply]; exact pg23Words52_reach x⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Existence witness for a proper `(52, 12, 3, 2, 3)`-DSRG. -/
theorem exists_properDSRG_52_12_3_2_3 :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V), D.IsProperDSRGWith 52 12 3 2 3 :=
  ⟨Fin 52, inferInstance, dsrg52Deg12, isProperDSRGWith_dsrg52_12_3_2_3⟩

/-- `dsrg52Deg15` is a proper `(52, 15, 6, 5, 4)`-DSRG. -/
theorem isProperDSRGWith_dsrg52_15_6_5_4 :
    dsrg52Deg15.IsProperDSRGWith 52 15 6 5 4 :=
  isProperDSRGWith_of_isVertexTransitive_row0 dsrg52Deg15 dsrg52Deg15Adj
    (fun _ _ ↦ .rfl) (by decide) (by decide)
    (fun x ↦ ⟨evalWordIso pg23GenA52_15 pg23GenB52_15 15 (pg23Words52[x]),
      by rw [evalWordIso_apply]; exact pg23Words52_reach x⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Existence witness for a proper `(52, 15, 6, 5, 4)`-DSRG. -/
theorem exists_properDSRG_52_15_6_5_4 :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V), D.IsProperDSRGWith 52 15 6 5 4 :=
  ⟨Fin 52, inferInstance, dsrg52Deg15, isProperDSRGWith_dsrg52_15_6_5_4⟩

/-! #### 6b. `DSRG(55, 20, 8, 6, 8)` and `DSRG(55, 24, 12, 11, 10)` from `PSL(2, 11)` -/

/-- Involution generator `S` of `PSL(2, 11)` on the `55` left cosets of `A_4`. -/
def psl211GenSVec : Vector (Fin 55) 55 :=
  #v[1, 0, 52, 24, 34, 37, 23, 51, 9, 8, 46, 53, 28, 13,
     42, 48, 29, 44, 40, 19, 30, 50, 36, 6, 3, 35, 33, 47,
     12, 16, 20, 45, 38, 26, 4, 25, 22, 5, 32, 43, 18, 41,
     14, 39, 17, 31, 10, 27, 15, 54, 21, 7, 2, 11, 49]

/-- Order-`11` generator `T` of `PSL(2, 11)` on the `55` left cosets of `A_4`. -/
def psl211GenTVec : Vector (Fin 55) 55 :=
  #v[1, 46, 27, 38, 41, 26, 45, 10, 9, 51, 2, 15, 35, 53,
     32, 49, 33, 21, 22, 44, 47, 31, 39, 37, 52, 14, 18, 11,
     50, 42, 40, 7, 4, 6, 24, 36, 20, 34, 16, 43, 29, 5,
     28, 25, 48, 12, 8, 3, 13, 54, 19, 23, 0, 30, 17]

/-- Inverse of `psl211GenTVec` on `Fin 55`. -/
def psl211GenTInvVec : Vector (Fin 55) 55 :=
  #v[52, 0, 10, 47, 32, 41, 33, 31, 46, 8, 7, 27, 45, 48,
     25, 11, 38, 54, 26, 50, 36, 17, 18, 51, 34, 43, 5, 2,
     42, 40, 53, 21, 14, 16, 37, 12, 35, 23, 3, 22, 30, 4,
     29, 39, 19, 6, 1, 20, 44, 15, 28, 9, 24, 13, 49]

/-- BFS reachability words from `0` to all `55` cosets under `psl211GenSVec` and `psl211GenTVec`.
-/
def psl211Words55 : Vector ℕ 55 :=
  #v[1, 2, 26, 218, 758, 374, 182, 86, 14, 22, 10,
     122, 950, 890, 5594, 250, 986, 1786, 1466, 7606, 698, 3834,
     3514, 118, 346, 2998, 886, 58, 1462, 1498, 442, 694, 730,
     2010, 502, 1974, 4022, 246, 474, 7610, 954, 1782, 3546, 11706,
     2810, 438, 6, 90, 378, 506, 3510, 54, 42, 186, 762]

/-- Powers of `2` for bit-mask indexing on `Fin 55`. -/
def pow2Vec55 : Vector ℕ 55 :=
  #v[0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80,
     0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000, 0x8000,
     0x10000, 0x20000, 0x40000, 0x80000, 0x100000, 0x200000, 0x400000, 0x800000,
     0x1000000, 0x2000000, 0x4000000, 0x8000000, 0x10000000, 0x20000000, 0x40000000, 0x80000000,
     0x100000000, 0x200000000, 0x400000000, 0x800000000,
     0x1000000000, 0x2000000000, 0x4000000000, 0x8000000000,
     0x10000000000, 0x20000000000, 0x40000000000, 0x80000000000,
     0x100000000000, 0x200000000000, 0x400000000000, 0x800000000000,
     0x1000000000000, 0x2000000000000, 0x4000000000000, 0x8000000000000,
     0x10000000000000, 0x20000000000000, 0x40000000000000]

/-- Bit-mask adjacency rows for `dsrg55Deg20`. -/
def masks55Deg20 : Vector ℕ 55 :=
  #v[0x21a2a51930291c, 0x348a44c900ba38, 0x10d45448c2e470, 0x1a4548464b80e1,
     0x48648a326e01c2, 0x0d28a992381384, 0x243a9091a05f08, 0x0699148c817611,
     0x5211526485c423, 0x43452324570047, 0x69022b231c088e, 0x548846e804b232,
     0x0a911c0e896491, 0x11547140d2c464, 0x5221c274258123, 0x2a4708074b08c9,
     0x454c23a0561246, 0x48a08e3a2c2192, 0x29123903984c8c, 0x1528e1d0309324,
     0x22a3841d212919, 0x245e1081c25e48, 0x1190754890e434, 0x246e8091621b48,
     0x49103b229c4486, 0x32474045438869, 0x0c981c8a887690, 0x2323a11531090d,
     0x48c40e2a4e20d2, 0x1231d054a1c521, 0x648a06a9043a1a, 0x1920e9523881a4,
     0x464d02a4471243, 0x08e48c1a6a21d0, 0x0e191886895681, 0x61123321944c0e,
     0x11c4654852a074, 0x1c28c8d22893a0, 0x42319234a54503, 0x2383250d11281d,
     0x384648434a88e8, 0x047c9090e25740, 0x470923a4151207, 0x7082466904a83a,
     0x0e890c8e093291, 0x1d0869c21892a4, 0x3a0348470988a9, 0x740a42e1049a2a,
     0x68121a238c4c8a, 0x5030d270a4c522, 0x20769011e24d48, 0x40e48638662152,
     0x01d43508d26454, 0x03a1a51c312115, 0x074d2184531245]

/-- Bit-mask adjacency rows for `dsrg55Deg24`. -/
def masks55Deg24 : Vector ℕ 55 :=
  #v[0x23a3a51d31291c, 0x748a46e904ba38, 0x11d47548d2e470, 0x3a4748474b88e1,
     0x48e48e3a6e21c2, 0x1d28e9d2389384, 0x247e9091e25f08, 0x0e991c8e897611,
     0x5231d274a5c423, 0x474d23a4571047, 0x69123b239c488e, 0x748a46e904b23a,
     0x0e991c8e896691, 0x11d47548d2c474, 0x5231d274a58523, 0x3a4748474b08e9,
     0x474d23a4561247, 0x48e48e3a6c21d2, 0x69123b23984c8e, 0x1d28e9d23093a4,
     0x23a3a51d21291d, 0x247e9091c25f48, 0x11d4754892e474, 0x247e9091625f48,
     0x69123b229c4c8e, 0x3a4748454b88e9, 0x0e991c8a897691, 0x23a3a51531291d,
     0x48e48e2a6e21d2, 0x5231d254a5c523, 0x748a46a904ba3a, 0x1d28e9523893a4,
     0x474d22a4571247, 0x48e48c3a6e21d2, 0x0e99188e897691, 0x691233239c4c8e,
     0x11d46548d2e474, 0x1d28c9d23893a4, 0x52319274a5c523, 0x23a3251d31291d,
     0x3a4648474b88e9, 0x247c9091e25f48, 0x474923a4571247, 0x748246e904ba3a,
     0x0e891c8e897691, 0x1d08e9d23893a4, 0x3a0748474b88e9, 0x740a46e904ba3a,
     0x68123b239c4c8e, 0x5031d274a5c523, 0x207e9091e25f48, 0x40e48e3a6e21d2,
     0x01d47548d2e474, 0x03a3a51d31291d, 0x074d23a4571247]

/-- Decodes entry `(i, j)` from a `55`-row `ℕ` bit-mask vector. -/
def maskAdj55 (masks : Vector ℕ 55) (i j : Fin 55) : Bool :=
  (masks[i] / pow2Vec55[j]) % 2 == 1

/-- Explicit `(55, 20, 8, 6, 8)`-DSRG constructed as an orbital graph of `PSL(2, 11)` on the `55`
left cosets of `A_4`. -/
def dsrg55Deg20 : Digraph (Fin 55) where
  Adj i j := maskAdj55 masks55Deg20 i j = true

/-- Explicit `(55, 24, 12, 11, 10)`-DSRG constructed as an orbital graph of `PSL(2, 11)` on the
`55` left cosets of `A_4`. -/
def dsrg55Deg24 : Digraph (Fin 55) where
  Adj i j := maskAdj55 masks55Deg24 i j = true

private def psl211GenS55_20 : dsrg55Deg20.Iso dsrg55Deg20 where
  toFun i := psl211GenSVec[i]
  invFun i := psl211GenSVec[i]
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide
  map_rel_iff' := by
    intro i j
    change maskAdj55 masks55Deg20 (psl211GenSVec[i]) (psl211GenSVec[j]) = true ↔
      maskAdj55 masks55Deg20 i j = true
    suffices h : ∀ a b : Fin 55, maskAdj55 masks55Deg20 (psl211GenSVec[a]) (psl211GenSVec[b]) =
        maskAdj55 masks55Deg20 a b by
      rw [h i j]
    decide

private def psl211GenT55_20 : dsrg55Deg20.Iso dsrg55Deg20 where
  toFun i := psl211GenTVec[i]
  invFun i := psl211GenTInvVec[i]
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide
  map_rel_iff' := by
    intro i j
    change maskAdj55 masks55Deg20 (psl211GenTVec[i]) (psl211GenTVec[j]) = true ↔
      maskAdj55 masks55Deg20 i j = true
    suffices h : ∀ a b : Fin 55, maskAdj55 masks55Deg20 (psl211GenTVec[a]) (psl211GenTVec[b]) =
        maskAdj55 masks55Deg20 a b by
      rw [h i j]
    decide

private def psl211GenS55_24 : dsrg55Deg24.Iso dsrg55Deg24 where
  toFun i := psl211GenSVec[i]
  invFun i := psl211GenSVec[i]
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide
  map_rel_iff' := by
    intro i j
    change maskAdj55 masks55Deg24 (psl211GenSVec[i]) (psl211GenSVec[j]) = true ↔
      maskAdj55 masks55Deg24 i j = true
    suffices h : ∀ a b : Fin 55, maskAdj55 masks55Deg24 (psl211GenSVec[a]) (psl211GenSVec[b]) =
        maskAdj55 masks55Deg24 a b by
      rw [h i j]
    decide

private def psl211GenT55_24 : dsrg55Deg24.Iso dsrg55Deg24 where
  toFun i := psl211GenTVec[i]
  invFun i := psl211GenTInvVec[i]
  left_inv i := by revert i; decide
  right_inv i := by revert i; decide
  map_rel_iff' := by
    intro i j
    change maskAdj55 masks55Deg24 (psl211GenTVec[i]) (psl211GenTVec[j]) = true ↔
      maskAdj55 masks55Deg24 i j = true
    suffices h : ∀ a b : Fin 55, maskAdj55 masks55Deg24 (psl211GenTVec[a]) (psl211GenTVec[b]) =
        maskAdj55 masks55Deg24 a b by
      rw [h i j]
    decide

private lemma psl211Words55_reach (x : Fin 55) :
    evalWordFn (fun i ↦ psl211GenSVec[i]) (fun i ↦ psl211GenTVec[i]) 15 (psl211Words55[x]) 0 =
      x := by
  revert x; decide

/-- `dsrg55Deg20` is a proper `(55, 20, 8, 6, 8)`-DSRG. -/
theorem isProperDSRGWith_dsrg55_20_8_6_8 :
    dsrg55Deg20.IsProperDSRGWith 55 20 8 6 8 :=
  isProperDSRGWith_of_isVertexTransitive_row0 dsrg55Deg20 (maskAdj55 masks55Deg20)
    (fun _ _ ↦ .rfl) (by decide) (by decide)
    (fun x ↦ ⟨evalWordIso psl211GenS55_20 psl211GenT55_20 15 (psl211Words55[x]),
      by rw [evalWordIso_apply]; exact psl211Words55_reach x⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Existence witness for a proper `(55, 20, 8, 6, 8)`-DSRG. -/
theorem exists_properDSRG_55_20_8_6_8 :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V), D.IsProperDSRGWith 55 20 8 6 8 :=
  ⟨Fin 55, inferInstance, dsrg55Deg20, isProperDSRGWith_dsrg55_20_8_6_8⟩

/-- `dsrg55Deg24` is a proper `(55, 24, 12, 11, 10)`-DSRG. -/
theorem isProperDSRGWith_dsrg55_24_12_11_10 :
    dsrg55Deg24.IsProperDSRGWith 55 24 12 11 10 :=
  isProperDSRGWith_of_isVertexTransitive_row0 dsrg55Deg24 (maskAdj55 masks55Deg24)
    (fun _ _ ↦ .rfl) (by decide) (by decide)
    (fun x ↦ ⟨evalWordIso psl211GenS55_24 psl211GenT55_24 15 (psl211Words55[x]),
      by rw [evalWordIso_apply]; exact psl211Words55_reach x⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Existence witness for a proper `(55, 24, 12, 11, 10)`-DSRG. -/
theorem exists_properDSRG_55_24_12_11_10 :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V), D.IsProperDSRGWith 55 24 12 11 10 :=
  ⟨Fin 55, inferInstance, dsrg55Deg24, isProperDSRGWith_dsrg55_24_12_11_10⟩

end NonJorgensenDSRGWitnesses

end Papers.arxiv_2412_14787
