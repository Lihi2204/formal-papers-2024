module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, Ojas Parekh, "An improved
   Quantum Max Cut approximation via matching", arXiv:2401.03616,
   https://arxiv.org/abs/2401.03616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03616.Defs
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Monogamy of Entanglement and Entanglement Convexgamy

Proofs of the level-2 Quantum Lasserre SDP monogamy inequalities from Lee and Parekh,
*An improved Quantum Max Cut approximation via Maximum Matching* (`arXiv:2401.03616`),
together with a counterexample demonstrating that the sign-consistency constraint
`P₁ Q₁ = -P₂ Q₂ → v(P₁) · v(Q₁) = -v(P₂) · v(Q₂)` is required in the level-2 Lasserre SDP.

## Main definitions

* `Papers.arxiv_2401_03616.convexgamyRegion`: the convex feasible region on 2 edges bounded by
  the coordinate axes and the ellipse `3(x + y - 1)² + (x - y)² = 3/4` (`main.tex:254-256`).

## Main results

* `Papers.arxiv_2401_03616.star_monogamy` and `Papers.arxiv_2401_03616.star_monogamy_pos`:
  Monogamy of entanglement on a star (`main.tex:161-170`).
* `Papers.arxiv_2401_03616.triangle_monogamy_linear` and
  `Papers.arxiv_2401_03616.triangle_monogamy_quadratic`: Monogamy of entanglement on a triangle
  (`main.tex:234-240`).
* `Papers.arxiv_2401_03616.convexgamy_two_edges`: Entanglement convexgamy on 2 edges
  (`main.tex:254-266`).
* `Papers.arxiv_2401_03616.triangle_bound`: Corollary `\label{cor:triangle_bound}`
  (`main.tex:350-358`).
* `Papers.arxiv_2401_03616.literalLasserre_triangle_monogamy_counterexample`: explicit 3-qubit
  counterexample showing that the literal constraints of `main.tex:96-99` without the
  negative-product sign-consistency constraint violate triangle monogamy and `g_{ij} ≥ 0`.
-/

public section

namespace Papers.arxiv_2401_03616

open scoped BigOperators RealInnerProductSpace
open Finset Matrix

section BasicIdentities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper correlation sum `β_{ij} = v(I)·v(X_i X_j) + v(I)·v(Y_i Y_j) + v(I)·v(Z_i Z_j)`. -/
private noncomputable def sdpBeta (v : LasserreVec V 2) (i j : V) : ℝ :=
  ⟪v (pauliId V 2), v (pauliPair .X i j (k := 2) (by decide))⟫ +
  ⟪v (pauliId V 2), v (pauliPair .Y i j (k := 2) (by decide))⟫ +
  ⟪v (pauliId V 2), v (pauliPair .Z i j (k := 2) (by decide))⟫

/-- Helper vector `v(H_{ij}) = (v(I) - v(X_i X_j) - v(Y_i Y_j) - v(Z_i Z_j)) / 4`. -/
private noncomputable def sdpHVec (v : LasserreVec V 2) (i j : V) :
    EuclideanSpace ℝ (PauliLe V 2) :=
  (1 / 4 : ℝ) • (v (pauliId V 2) -
    v (pauliPair .X i j (k := 2) (by decide)) -
    v (pauliPair .Y i j (k := 2) (by decide)) -
    v (pauliPair .Z i j (k := 2) (by decide)))

private theorem sdpG_eq_one_sub_beta {v : LasserreVec V 2}
    (hv : IsLiteralLasserreFeasible 2 v) (i j : V) :
    sdpG v i j = (1 - sdpBeta v i j) / 4 := by
  rw [sdpG_eq, sdpBeta, hv.norm_sq_eq_one]
  ring

private theorem sdpH_eq_neg_one_add_beta {v : LasserreVec V 2}
    (hv : IsLiteralLasserreFeasible 2 v) (i j : V) :
    sdpH v i j = -(1 + sdpBeta v i j) / 4 := by
  rw [sdpH_eq, sdpG_eq_one_sub_beta hv]
  ring

private theorem inner_id_pair_eq_inner_single {v : LasserreVec V 2}
    (hv : IsLiteralLasserreFeasible 2 v) (a : SinglePauli) (i j : V) :
    ⟪v (pauliId V 2), v (pauliPair a i j (k := 2) (by decide))⟫ =
      ⟪v (pauliSingle a i (k := 2) (by decide)),
       v (pauliSingle a j (k := 2) (by decide))⟫ := by
  apply hv.mul_eq
  rw [pauliMat_id, Matrix.one_mul, pauliMat_single_mul_single]

/-- Relation between `g_{ij}` and the Gharibian-Parekh stacked vectors `v_i · v_j`
(`main.tex:406`). -/
theorem sdpG_eq_gpVec {v : LasserreVec V 2}
    (hv : IsLiteralLasserreFeasible 2 v) (i j : V) :
    sdpG v i j = (1 - 3 * ⟪gpVec v i, gpVec v j⟫) / 4 := by
  rw [sdpG_eq_one_sub_beta hv, sdpBeta, inner_gpVec,
    inner_id_pair_eq_inner_single hv .X,
    inner_id_pair_eq_inner_single hv .Y,
    inner_id_pair_eq_inner_single hv .Z]
  ring

/-- Relation `h_{ij} = -(1 + 3 v_i · v_j) / 4` (`main.tex:409`). -/
theorem sdpH_eq_gpVec {v : LasserreVec V 2}
    (hv : IsLiteralLasserreFeasible 2 v) (i j : V) :
    sdpH v i j = -(1 + 3 * ⟪gpVec v i, gpVec v j⟫) / 4 := by
  rw [sdpH_eq, sdpG_eq_gpVec hv]
  ring

theorem sdpG_self {v : LasserreVec V 2}
    (hv : IsLiteralLasserreFeasible 2 v) (i : V) :
    sdpG v i i = -(1 / 2 : ℝ) := by
  rw [sdpG_eq, pauliPair_self, pauliPair_self, pauliPair_self, hv.norm_sq_eq_one]
  ring

theorem sdpH_self {v : LasserreVec V 2}
    (hv : IsLiteralLasserreFeasible 2 v) (i : V) :
    sdpH v i i = -1 := by
  rw [sdpH_eq, sdpG_self hv]
  ring

private theorem inner_pair_X_Y {v : LasserreVec V 2}
    (hv : IsLasserreFeasible 2 v) {i j : V} (hij : i ≠ j) :
    ⟪v (pauliPair .X i j (k := 2) (by decide)),
     v (pauliPair .Y i j (k := 2) (by decide))⟫ =
      -⟪v (pauliId V 2), v (pauliPair .Z i j (k := 2) (by decide))⟫ := by
  apply hv.mul_neg_eq
  rw [pauliMat_id, Matrix.one_mul]
  exact pauliMat_pair_X_mul_Y hij (by decide)

private theorem inner_pair_Y_Z {v : LasserreVec V 2}
    (hv : IsLasserreFeasible 2 v) {i j : V} (hij : i ≠ j) :
    ⟪v (pauliPair .Y i j (k := 2) (by decide)),
     v (pauliPair .Z i j (k := 2) (by decide))⟫ =
      -⟪v (pauliId V 2), v (pauliPair .X i j (k := 2) (by decide))⟫ := by
  apply hv.mul_neg_eq
  rw [pauliMat_id, Matrix.one_mul]
  exact pauliMat_pair_Y_mul_Z hij (by decide)

private theorem inner_pair_Z_X {v : LasserreVec V 2}
    (hv : IsLasserreFeasible 2 v) {i j : V} (hij : i ≠ j) :
    ⟪v (pauliPair .Z i j (k := 2) (by decide)),
     v (pauliPair .X i j (k := 2) (by decide))⟫ =
      -⟪v (pauliId V 2), v (pauliPair .Y i j (k := 2) (by decide))⟫ := by
  apply hv.mul_neg_eq
  rw [pauliMat_id, Matrix.one_mul]
  exact pauliMat_pair_Z_mul_X hij (by decide)

private theorem inner_id_sdpHVec (v : LasserreVec V 2) (i j : V) :
    ⟪v (pauliId V 2), sdpHVec v i j⟫ = sdpG v i j := by
  rw [sdpG_eq, sdpHVec]
  simp only [inner_smul_right, inner_sub_right]

private theorem inner_sdpHVec_self {v : LasserreVec V 2}
    (hv : IsLasserreFeasible 2 v) {i j : V} (hij : i ≠ j) :
    ⟪sdpHVec v i j, sdpHVec v i j⟫ = sdpG v i j := by
  set vI := v (pauliId V 2)
  set vX := v (pauliPair .X i j (k := 2) (by decide))
  set vY := v (pauliPair .Y i j (k := 2) (by decide))
  set vZ := v (pauliPair .Z i j (k := 2) (by decide))
  have hI : ⟪vI, vI⟫ = 1 := hv.norm_sq_eq_one _
  have hX : ⟪vX, vX⟫ = 1 := hv.norm_sq_eq_one _
  have hY : ⟪vY, vY⟫ = 1 := hv.norm_sq_eq_one _
  have hZ : ⟪vZ, vZ⟫ = 1 := hv.norm_sq_eq_one _
  have hXY : ⟪vX, vY⟫ = -⟪vI, vZ⟫ := inner_pair_X_Y hv hij
  have hYZ : ⟪vY, vZ⟫ = -⟪vI, vX⟫ := inner_pair_Y_Z hv hij
  have hZX : ⟪vZ, vX⟫ = -⟪vI, vY⟫ := inner_pair_Z_X hv hij
  have hYX : ⟪vY, vX⟫ = -⟪vI, vZ⟫ := by rw [real_inner_comm]; exact hXY
  have hZY : ⟪vZ, vY⟫ = -⟪vI, vX⟫ := by rw [real_inner_comm]; exact hYZ
  have hXZ : ⟪vX, vZ⟫ = -⟪vI, vY⟫ := by rw [real_inner_comm]; exact hZX
  have hXI : ⟪vX, vI⟫ = ⟪vI, vX⟫ := real_inner_comm _ _
  have hYI : ⟪vY, vI⟫ = ⟪vI, vY⟫ := real_inner_comm _ _
  have hZI : ⟪vZ, vI⟫ = ⟪vI, vZ⟫ := real_inner_comm _ _
  rw [sdpG_eq, sdpHVec]
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial]
  change (1 / 4) * ((1 / 4) * (⟪vI, vI⟫ - ⟪vX, vI⟫ - ⟪vY, vI⟫ - ⟪vZ, vI⟫) -
     (1 / 4) * (⟪vI, vX⟫ - ⟪vX, vX⟫ - ⟪vY, vX⟫ - ⟪vZ, vX⟫) -
     (1 / 4) * (⟪vI, vY⟫ - ⟪vX, vY⟫ - ⟪vY, vY⟫ - ⟪vZ, vY⟫) -
     (1 / 4) * (⟪vI, vZ⟫ - ⟪vX, vZ⟫ - ⟪vY, vZ⟫ - ⟪vZ, vZ⟫)) =
    (1 / 4) * (⟪vI, vI⟫ - ⟪vI, vX⟫ - ⟪vI, vY⟫ - ⟪vI, vZ⟫)
  rw [hI, hX, hY, hZ, hXY, hYZ, hZX, hYX, hZY, hXZ, hXI, hYI, hZI]
  ring

/-- Every distinct pair satisfies `g_{ij} ≥ 0` in the level-2 Lasserre SDP. -/
theorem sdpG_nonneg {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {i j : V} (hij : i ≠ j) : 0 ≤ sdpG v i j := by
  rw [← inner_sdpHVec_self hv hij]
  exact real_inner_self_nonneg

private theorem sdpBeta_le_one {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {i j : V} (hij : i ≠ j) : sdpBeta v i j ≤ 1 := by
  have hg := sdpG_nonneg hv hij
  rw [sdpG_eq_one_sub_beta hv.toIsLiteralLasserreFeasible] at hg
  linarith

/-- Bounds `-1 ≤ v_i · v_j ≤ 1/3` on the Gharibian-Parekh vectors for `i ≠ j`
(`main.tex:418`). -/
theorem gpVec_inner_bounds {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {i j : V} (hij : i ≠ j) :
    -1 ≤ ⟪gpVec v i, gpVec v j⟫ ∧ ⟪gpVec v i, gpVec v j⟫ ≤ 1 / 3 := by
  have h1 : |⟪gpVec v i, gpVec v j⟫| ≤ 1 := by
    calc
      |⟪gpVec v i, gpVec v j⟫| ≤ ‖gpVec v i‖ * ‖gpVec v j‖ := abs_real_inner_le_norm _ _
      _ = 1 * 1 := by
        rw [norm_gpVec_eq_one hv.toIsLiteralLasserreFeasible,
          norm_gpVec_eq_one hv.toIsLiteralLasserreFeasible]
      _ = 1 := one_mul 1
  have hlo : -1 ≤ ⟪gpVec v i, gpVec v j⟫ := (abs_le.mp h1).1
  have hg := sdpG_nonneg hv hij
  rw [sdpG_eq_gpVec hv.toIsLiteralLasserreFeasible] at hg
  exact ⟨hlo, by linarith⟩

/-- Every distinct pair satisfies `g_{ij} ≤ 1` and `h_{ij} ≤ 1/2`. -/
theorem sdpG_le_one {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {i j : V} (hij : i ≠ j) : sdpG v i j ≤ 1 := by
  have hlo := (gpVec_inner_bounds hv hij).1
  rw [sdpG_eq_gpVec hv.toIsLiteralLasserreFeasible]
  linarith

theorem sdpH_le_half {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    (i j : V) : sdpH v i j ≤ 1 / 2 := by
  by_cases hij : i = j
  · subst hij
    rw [sdpH_self hv.toIsLiteralLasserreFeasible]
    norm_num
  · rw [sdpH_eq]
    linarith [sdpG_le_one hv hij]

theorem sdpHPos_le_half {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    (i j : V) : sdpHPos v i j ≤ 1 / 2 := by
  rw [sdpHPos_eq]
  exact max_le (sdpH_le_half hv i j) (by norm_num)

theorem sdpH_ge_neg_half {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {i j : V} (hij : i ≠ j) : -(1 / 2 : ℝ) ≤ sdpH v i j := by
  rw [sdpH_eq]
  linarith [sdpG_nonneg hv hij]

end BasicIdentities

/-! ### Lemma: Monogamy of entanglement on a star (`main.tex:161-170`) -/

section StarMonogamy

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem inner_pair_same_shared {v : LasserreVec V 2}
    (hv : IsLiteralLasserreFeasible 2 v) (a : SinglePauli) (i j l : V) :
    ⟪v (pauliPair a i j (k := 2) (by decide)),
     v (pauliPair a i l (k := 2) (by decide))⟫ =
      ⟪v (pauliId V 2), v (pauliPair a j l (k := 2) (by decide))⟫ := by
  apply hv.mul_eq
  rw [pauliPair_comm a i j, pauliMat_pair_mul_pair_same, pauliMat_id, Matrix.one_mul]

private theorem inner_pair_distinct_shared {v : LasserreVec V 2}
    (hv : IsLiteralLasserreFeasible 2 v) {a b : SinglePauli}
    (ha : a ≠ .I) (hb : b ≠ .I) (hab : a ≠ b)
    {i j l : V} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ⟪v (pauliPair a i j (k := 2) (by decide)),
     v (pauliPair b i l (k := 2) (by decide))⟫ = 0 :=
  hv.anticomm _ _ (pauliMat_pair_anticomm_distinct ha hb hab hij hil hjl (by decide))

private theorem star_monogamy_notMem {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    (i : V) (S : Finset V) (hi : i ∉ S) :
    ∑ j ∈ S, sdpH v i j ≤ 1 / 2 := by
  let w : V → EuclideanSpace ℝ (PauliLe V 2) := fun j ↦
    v (pauliPair .X i j (k := 2) (by decide)) +
    v (pauliPair .Y i j (k := 2) (by decide)) +
    v (pauliPair .Z i j (k := 2) (by decide))
  let u : EuclideanSpace ℝ (PauliLe V 2) := ∑ j ∈ S, w j
  let α : ℝ := ∑ j ∈ S, sdpBeta v i j
  have hIu : ⟪v (pauliId V 2), u⟫ = α := by
    simp only [u, w, α, sdpBeta, inner_sum, inner_add_right]
  have hdiag : ∀ j ∈ S, ⟪w j, w j⟫ = 3 - 2 * sdpBeta v i j := fun j hj ↦ by
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    set vX := v (pauliPair .X i j (k := 2) (by decide))
    set vY := v (pauliPair .Y i j (k := 2) (by decide))
    set vZ := v (pauliPair .Z i j (k := 2) (by decide))
    have hX : ⟪vX, vX⟫ = 1 := hv.norm_sq_eq_one _
    have hY : ⟪vY, vY⟫ = 1 := hv.norm_sq_eq_one _
    have hZ : ⟪vZ, vZ⟫ = 1 := hv.norm_sq_eq_one _
    have hXY : ⟪vX, vY⟫ = -⟪v (pauliId V 2), vZ⟫ := inner_pair_X_Y hv hij
    have hYZ : ⟪vY, vZ⟫ = -⟪v (pauliId V 2), vX⟫ := inner_pair_Y_Z hv hij
    have hZX : ⟪vZ, vX⟫ = -⟪v (pauliId V 2), vY⟫ := inner_pair_Z_X hv hij
    have hYX : ⟪vY, vX⟫ = -⟪v (pauliId V 2), vZ⟫ := by rw [real_inner_comm]; exact hXY
    have hZY : ⟪vZ, vY⟫ = -⟪v (pauliId V 2), vX⟫ := by rw [real_inner_comm]; exact hYZ
    have hXZ : ⟪vX, vZ⟫ = -⟪v (pauliId V 2), vY⟫ := by rw [real_inner_comm]; exact hZX
    simp only [w, sdpBeta, inner_add_left, inner_add_right]
    change (⟪vX, vX⟫ + ⟪vY, vX⟫ + ⟪vZ, vX⟫) +
      (⟪vX, vY⟫ + ⟪vY, vY⟫ + ⟪vZ, vY⟫) +
      (⟪vX, vZ⟫ + ⟪vY, vZ⟫ + ⟪vZ, vZ⟫) =
      3 - 2 * (⟪v (pauliId V 2), vX⟫ + ⟪v (pauliId V 2), vY⟫ + ⟪v (pauliId V 2), vZ⟫)
    rw [hX, hY, hZ, hXY, hYZ, hZX, hYX, hZY, hXZ]
    ring
  have hoff : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ⟪w j, w k⟫ = sdpBeta v j k := fun j hj k hk hjk ↦ by
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
    simp only [w, sdpBeta, inner_add_left, inner_add_right]
    rw [inner_pair_same_shared hv.toIsLiteralLasserreFeasible .X i j k,
      inner_pair_same_shared hv.toIsLiteralLasserreFeasible .Y i j k,
      inner_pair_same_shared hv.toIsLiteralLasserreFeasible .Z i j k,
      inner_pair_distinct_shared hv.toIsLiteralLasserreFeasible (by decide) (by decide)
        (by decide) hij hik hjk,
      inner_pair_distinct_shared hv.toIsLiteralLasserreFeasible (by decide) (by decide)
        (by decide) hij hik hjk,
      inner_pair_distinct_shared hv.toIsLiteralLasserreFeasible (by decide) (by decide)
        (by decide) hij hik hjk,
      inner_pair_distinct_shared hv.toIsLiteralLasserreFeasible (by decide) (by decide)
        (by decide) hij hik hjk,
      inner_pair_distinct_shared hv.toIsLiteralLasserreFeasible (by decide) (by decide)
        (by decide) hij hik hjk,
      inner_pair_distinct_shared hv.toIsLiteralLasserreFeasible (by decide) (by decide)
        (by decide) hij hik hjk]
    ring
  have huu : ⟪u, u⟫ ≤ (S.card : ℝ) ^ 2 + 2 * (S.card : ℝ) - 2 * α := by
    have hexpand : ⟪u, u⟫ =
        ∑ j ∈ S, (⟪w j, w j⟫ + ∑ k ∈ S.erase j, ⟪w j, w k⟫) := by
      simp only [u, sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.add_sum_erase _ _ hj]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ real_inner_comm (w j) (w k)
    rw [hexpand]
    calc
      ∑ j ∈ S, (⟪w j, w j⟫ + ∑ k ∈ S.erase j, ⟪w j, w k⟫)
        ≤ ∑ j ∈ S, ((3 - 2 * sdpBeta v i j) + ∑ _k ∈ S.erase j, (1 : ℝ)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [hdiag j hj]
          refine add_le_add le_rfl ?_
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hkS : k ∈ S := (Finset.mem_erase.mp hk).2
          rw [hoff j hj k hkS (Ne.symm hkj)]
          exact sdpBeta_le_one hv (Ne.symm hkj)
      _ = (S.card : ℝ) ^ 2 + 2 * (S.card : ℝ) - 2 * α := by
          have hcard : ∀ j ∈ S, (S.erase j).card = S.card - 1 := fun j hj ↦
            Finset.card_erase_of_mem hj
          have hsub : ∀ j ∈ S, ((S.erase j).card : ℝ) = (S.card : ℝ) - 1 := fun j hj ↦ by
            have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j, hj⟩
            rw [hcard j hj, Nat.cast_sub hpos, Nat.cast_one]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          calc
            ∑ j ∈ S, (3 - 2 * sdpBeta v i j + ((S.erase j).card : ℝ))
              = ∑ j ∈ S, ((S.card : ℝ) + 2 - 2 * sdpBeta v i j) := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [hsub j hj]
                ring
            _ = ∑ _j ∈ S, ((S.card : ℝ) + 2) - 2 * ∑ j ∈ S, sdpBeta v i j := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
            _ = (S.card : ℝ) ^ 2 + 2 * (S.card : ℝ) - 2 * α := by
                simp only [Finset.sum_const, nsmul_eq_mul, α]
                ring
  have hcs : α ^ 2 ≤ ⟪u, u⟫ := by
    have hnormI : ‖v (pauliId V 2)‖ = 1 := by
      have hsq : ‖v (pauliId V 2)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hv.norm_sq_eq_one]
      nlinarith [norm_nonneg (v (pauliId V 2))]
    have h2 : |⟪v (pauliId V 2), u⟫| ≤ ‖v (pauliId V 2)‖ * ‖u‖ :=
      abs_real_inner_le_norm _ _
    rw [hIu, hnormI, one_mul] at h2
    have h3 : α ^ 2 ≤ ‖u‖ ^ 2 := by
      nlinarith [abs_nonneg α, sq_abs α]
    rwa [← real_inner_self_eq_norm_sq] at h3
  have hsq_le : (α + 1) ^ 2 ≤ ((S.card : ℝ) + 1) ^ 2 := by linarith
  have halpha_ge : -((S.card : ℝ) + 2) ≤ α := by
    have hnonneg : (0 : ℝ) ≤ (S.card : ℝ) + 1 := by positivity
    nlinarith [hsq_le]
  have hsumH : ∑ j ∈ S, sdpH v i j = -((S.card : ℝ) + α) / 4 := by
    calc
      ∑ j ∈ S, sdpH v i j = ∑ j ∈ S, (-(1 + sdpBeta v i j) / 4) :=
        Finset.sum_congr rfl fun j _ ↦
          sdpH_eq_neg_one_add_beta hv.toIsLiteralLasserreFeasible i j
      _ = (∑ j ∈ S, -(1 + sdpBeta v i j)) / 4 := by rw [Finset.sum_div]
      _ = -((S.card : ℝ) + α) / 4 := by
        simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_one, α]
  rw [hsumH]
  linarith

/-- **Lemma (Monogamy of entanglement on a star)** (`main.tex:161-170`): for any feasible
level-2 Lasserre SDP solution, any vertex `i ∈ V`,
and any `S ⊆ V`, `∑_{j ∈ S} h_{ij} ≤ 1/2`. -/
theorem star_monogamy {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    (i : V) (S : Finset V) :
    ∑ j ∈ S, sdpH v i j ≤ 1 / 2 := by
  by_cases hi : i ∈ S
  · rw [← Finset.add_sum_erase _ _ hi, sdpH_self hv.toIsLiteralLasserreFeasible]
    have hrest := star_monogamy_notMem hv i (S.erase i) (Finset.notMem_erase i S)
    linarith
  · exact star_monogamy_notMem hv i S hi

/-- **Equation `\eqref{eq:hij_monogamy}`** (`main.tex:166-169`):
For any feasible level-2 Lasserre SDP solution on a graph `G` and any vertex `i ∈ V`,
`∑_{j ∈ N(i)} h⁺_{ij} ≤ 1/2`. -/
theorem star_monogamy_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v) (i : V) :
    ∑ j ∈ G.neighborFinset i, sdpHPos v i j ≤ 1 / 2 := by
  let S := (G.neighborFinset i).filter fun j ↦ 0 ≤ sdpH v i j
  have hEq : ∑ j ∈ G.neighborFinset i, sdpHPos v i j = ∑ j ∈ S, sdpH v i j := by
    rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset i) (fun j ↦ 0 ≤ sdpH v i j)]
    have hpos : ∑ j ∈ S, sdpHPos v i j = ∑ j ∈ S, sdpH v i j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact sdpHPos_eq_self_of_nonneg (Finset.mem_filter.mp hj).2
    have hneg :
        ∑ j ∈ (G.neighborFinset i).filter fun j ↦ ¬ 0 ≤ sdpH v i j, sdpHPos v i j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlt : sdpH v i j < 0 := lt_of_not_ge (Finset.mem_filter.mp hj).2
      exact sdpHPos_eq_zero_of_nonpos (le_of_lt hlt)
    rw [hpos, hneg, add_zero]
  rw [hEq]
  exact star_monogamy hv i S

end StarMonogamy

/-! ### Lemma: Triangle Monogamy (`main.tex:234-240`) & Corollary (`main.tex:350-358`) -/

section TriangleMonogamy

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem inner_sdpHVec_adjacent {v : LasserreVec V 2}
    (hv : IsLasserreFeasible 2 v) {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⟪sdpHVec v i j, sdpHVec v j k⟫ = (sdpG v i j + sdpG v j k - sdpG v i k) / 4 := by
  have hji : j ≠ i := Ne.symm hij
  have hEqPair : ∀ a : SinglePauli,
      ⟪v (pauliPair a i j (k := 2) (by decide)),
       v (pauliPair a j k (k := 2) (by decide))⟫ =
        ⟪v (pauliId V 2), v (pauliPair a i k (k := 2) (by decide))⟫ := fun a ↦ by
    apply hv.mul_eq
    rw [pauliMat_pair_mul_pair_same, pauliMat_id, Matrix.one_mul]
  have hAntiPair : ∀ {a b : SinglePauli}, a ≠ .I → b ≠ .I → a ≠ b →
      ⟪v (pauliPair a i j (k := 2) (by decide)),
       v (pauliPair b j k (k := 2) (by decide))⟫ = 0 := fun ha hb hab ↦ by
    rw [pauliPair_comm _ i j]
    exact inner_pair_distinct_shared hv.toIsLiteralLasserreFeasible ha hb hab hji hjk hik
  set vI := v (pauliId V 2)
  set X1 := v (pauliPair .X i j (k := 2) (by decide))
  set Y1 := v (pauliPair .Y i j (k := 2) (by decide))
  set Z1 := v (pauliPair .Z i j (k := 2) (by decide))
  set X2 := v (pauliPair .X j k (k := 2) (by decide))
  set Y2 := v (pauliPair .Y j k (k := 2) (by decide))
  set Z2 := v (pauliPair .Z j k (k := 2) (by decide))
  have hXX : ⟪X1, X2⟫ = ⟪vI, v (pauliPair .X i k (k := 2) (by decide))⟫ := hEqPair .X
  have hYY : ⟪Y1, Y2⟫ = ⟪vI, v (pauliPair .Y i k (k := 2) (by decide))⟫ := hEqPair .Y
  have hZZ : ⟪Z1, Z2⟫ = ⟪vI, v (pauliPair .Z i k (k := 2) (by decide))⟫ := hEqPair .Z
  have hXY : ⟪X1, Y2⟫ = 0 := hAntiPair (by decide) (by decide) (by decide)
  have hXZ : ⟪X1, Z2⟫ = 0 := hAntiPair (by decide) (by decide) (by decide)
  have hYX : ⟪Y1, X2⟫ = 0 := hAntiPair (by decide) (by decide) (by decide)
  have hYZ : ⟪Y1, Z2⟫ = 0 := hAntiPair (by decide) (by decide) (by decide)
  have hZX : ⟪Z1, X2⟫ = 0 := hAntiPair (by decide) (by decide) (by decide)
  have hZY : ⟪Z1, Y2⟫ = 0 := hAntiPair (by decide) (by decide) (by decide)
  have hI : ⟪vI, vI⟫ = 1 := hv.norm_sq_eq_one _
  have hX1I : ⟪X1, vI⟫ = ⟪vI, X1⟫ := real_inner_comm _ _
  have hY1I : ⟪Y1, vI⟫ = ⟪vI, Y1⟫ := real_inner_comm _ _
  have hZ1I : ⟪Z1, vI⟫ = ⟪vI, Z1⟫ := real_inner_comm _ _
  rw [sdpG_eq v i j, sdpG_eq v j k, sdpG_eq v i k, sdpHVec, sdpHVec]
  simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial]
  change (1 / 4) * ((1 / 4) * (⟪vI, vI⟫ - ⟪X1, vI⟫ - ⟪Y1, vI⟫ - ⟪Z1, vI⟫) -
     (1 / 4) * (⟪vI, X2⟫ - ⟪X1, X2⟫ - ⟪Y1, X2⟫ - ⟪Z1, X2⟫) -
     (1 / 4) * (⟪vI, Y2⟫ - ⟪X1, Y2⟫ - ⟪Y1, Y2⟫ - ⟪Z1, Y2⟫) -
     (1 / 4) * (⟪vI, Z2⟫ - ⟪X1, Z2⟫ - ⟪Y1, Z2⟫ - ⟪Z1, Z2⟫)) =
    ((1 / 4) * (⟪vI, vI⟫ - ⟪vI, X1⟫ - ⟪vI, Y1⟫ - ⟪vI, Z1⟫) +
     (1 / 4) * (⟪vI, vI⟫ - ⟪vI, X2⟫ - ⟪vI, Y2⟫ - ⟪vI, Z2⟫) -
     (1 / 4) * (⟪vI, vI⟫ - ⟪vI, v (pauliPair .X i k (k := 2) (by decide))⟫ -
       ⟪vI, v (pauliPair .Y i k (k := 2) (by decide))⟫ -
       ⟪vI, v (pauliPair .Z i k (k := 2) (by decide))⟫)) / 4
  rw [hI, hXX, hYY, hZZ, hXY, hXZ, hYX, hYZ, hZX, hZY, hX1I, hY1I, hZ1I]
  ring

private theorem sdpHVec_symm (v : LasserreVec V 2) (i j : V) :
    sdpHVec v i j = sdpHVec v j i := by
  simp only [sdpHVec, pauliPair_comm]

private theorem sdpG_triangle_nonneg {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    0 ≤ sdpG v i j ∧ 0 ≤ sdpG v j k ∧ 0 ≤ sdpG v i k :=
  ⟨sdpG_nonneg hv hij, sdpG_nonneg hv hjk, sdpG_nonneg hv hik⟩

/-- **Lemma (Monogamy of entanglement on a triangle — linear inequality)** (`main.tex:234-237`):
For distinct `i, j, k ∈ V`, `0 ≤ g_{ij} + g_{jk} + g_{ik} ≤ 3/2`. -/
theorem triangle_monogamy_linear {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    0 ≤ sdpG v i j + sdpG v j k + sdpG v i k ∧
      sdpG v i j + sdpG v j k + sdpG v i k ≤ 3 / 2 := by
  obtain ⟨hx, hy, hz⟩ := sdpG_triangle_nonneg hv hij hjk hik
  set x := sdpG v i j
  set y := sdpG v j k
  set z := sdpG v i k
  refine ⟨by linarith, ?_⟩
  let u := sdpHVec v i j + sdpHVec v j k + sdpHVec v i k
  have hIu : ⟪v (pauliId V 2), u⟫ = x + y + z := by
    simp only [u, inner_add_right, inner_id_sdpHVec, x, y, z]
  have h12 : ⟪sdpHVec v i j, sdpHVec v j k⟫ = (x + y - z) / 4 :=
    inner_sdpHVec_adjacent hv hij hjk hik
  have h23 : ⟪sdpHVec v j k, sdpHVec v i k⟫ = (y + z - x) / 4 := by
    rw [sdpHVec_symm v i k, inner_sdpHVec_adjacent hv hjk (Ne.symm hik) (Ne.symm hij),
      sdpG_symm v k i, sdpG_symm v j i]
  have h13 : ⟪sdpHVec v i j, sdpHVec v i k⟫ = (x + z - y) / 4 := by
    rw [sdpHVec_symm v i j, inner_sdpHVec_adjacent hv (Ne.symm hij) hik hjk,
      sdpG_symm v j i]
  have h21 : ⟪sdpHVec v j k, sdpHVec v i j⟫ = (x + y - z) / 4 := by
    rw [real_inner_comm]; exact h12
  have h32 : ⟪sdpHVec v i k, sdpHVec v j k⟫ = (y + z - x) / 4 := by
    rw [real_inner_comm]; exact h23
  have h31 : ⟪sdpHVec v i k, sdpHVec v i j⟫ = (x + z - y) / 4 := by
    rw [real_inner_comm]; exact h13
  have huu : ⟪u, u⟫ = (3 / 2 : ℝ) * (x + y + z) := by
    simp only [u, inner_add_left, inner_add_right]
    rw [inner_sdpHVec_self hv hij, inner_sdpHVec_self hv hjk, inner_sdpHVec_self hv hik,
      h12, h23, h13, h21, h32, h31]
    ring
  have hnormI : ‖v (pauliId V 2)‖ = 1 := by
    have hsq : ‖v (pauliId V 2)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hv.norm_sq_eq_one]
    nlinarith [norm_nonneg (v (pauliId V 2))]
  have hcs : (x + y + z) ^ 2 ≤ (3 / 2 : ℝ) * (x + y + z) := by
    have h := abs_real_inner_le_norm (v (pauliId V 2)) u
    rw [hIu, hnormI, one_mul] at h
    have hsq : (x + y + z) ^ 2 ≤ ‖u‖ ^ 2 := by
      nlinarith [abs_nonneg (x + y + z), sq_abs (x + y + z)]
    rw [← real_inner_self_eq_norm_sq, huu] at hsq
    exact hsq
  nlinarith

/-- **Lemma (Monogamy of entanglement on a triangle — quadratic inequality)** (`main.tex:234-240`):
For distinct `i, j, k ∈ V`,
`g_{ij}² + g_{jk}² + g_{ik}² ≤ 2 g_{ij} g_{jk} + 2 g_{ij} g_{ik} + 2 g_{jk} g_{ik}`. -/
theorem triangle_monogamy_quadratic {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sdpG v i j ^ 2 + sdpG v j k ^ 2 + sdpG v i k ^ 2 ≤
      2 * sdpG v i j * sdpG v j k + 2 * sdpG v i j * sdpG v i k +
      2 * sdpG v j k * sdpG v i k := by
  obtain ⟨hx, hy, hz⟩ := sdpG_triangle_nonneg hv hij hjk hik
  set x := sdpG v i j
  set y := sdpG v j k
  set z := sdpG v i k
  by_cases hsum : x + y + z = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    rw [hx0, hy0, hz0]; norm_num
  · have hpos : 0 < x + y + z := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    let f : Fin 3 → EuclideanSpace ℝ (PauliLe V 2) := ![sdpHVec v i j, sdpHVec v j k, sdpHVec v i k]
    let G : Matrix (Fin 3) (Fin 3) ℝ := fun r s ↦ ⟪f r, f s⟫
    have hG_symm : G.IsHermitian := by
      ext r s
      change ⟪f s, f r⟫ = ⟪f r, f s⟫
      exact real_inner_comm (f r) (f s)
    have hG_psd : G.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hG_symm, fun d ↦ ?_⟩
      have hquad : star d ⬝ᵥ (G *ᵥ d) = ⟪∑ r : Fin 3, d r • f r, ∑ s : Fin 3, d s • f s⟫ := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, G, sum_inner, inner_sum,
          inner_smul_left, inner_smul_right, conj_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [real_inner_comm (f r) (f s)]
        ring
      rw [hquad]
      exact real_inner_self_nonneg
    have hdet_nonneg : 0 ≤ G.det := hG_psd.det_nonneg
    have h00 : G 0 0 = x := inner_sdpHVec_self hv hij
    have h11 : G 1 1 = y := inner_sdpHVec_self hv hjk
    have h22 : G 2 2 = z := inner_sdpHVec_self hv hik
    have h01 : G 0 1 = (x + y - z) / 4 := inner_sdpHVec_adjacent hv hij hjk hik
    have h10 : G 1 0 = (x + y - z) / 4 := by rw [← h01]; exact real_inner_comm _ _
    have h12 : G 1 2 = (y + z - x) / 4 := by
      change ⟪sdpHVec v j k, sdpHVec v i k⟫ = (y + z - x) / 4
      rw [sdpHVec_symm v i k, inner_sdpHVec_adjacent hv hjk (Ne.symm hik) (Ne.symm hij),
        sdpG_symm v k i, sdpG_symm v j i]
    have h21 : G 2 1 = (y + z - x) / 4 := by rw [← h12]; exact real_inner_comm _ _
    have h02 : G 0 2 = (x + z - y) / 4 := by
      change ⟪sdpHVec v i j, sdpHVec v i k⟫ = (x + z - y) / 4
      rw [sdpHVec_symm v i j, inner_sdpHVec_adjacent hv (Ne.symm hij) hik hjk,
        sdpG_symm v j i]
    have h20 : G 2 0 = (x + z - y) / 4 := by rw [← h02]; exact real_inner_comm _ _
    have hdet_eq : G.det =
        (3 / 32 : ℝ) * (x + y + z) *
          (2 * x * y + 2 * y * z + 2 * x * z - x ^ 2 - y ^ 2 - z ^ 2) := by
      rw [Matrix.det_fin_three, h00, h11, h22, h01, h10, h12, h21, h02, h20]
      ring
    rw [hdet_eq] at hdet_nonneg
    nlinarith

/-- **Corollary (`cor:triangle_bound`, `eq:hij_triangle`, `main.tex:350-358`)**:
For any feasible level-2 Lasserre SDP solution and distinct `i, j, k ∈ V`,
`h⁺_{ij} + h⁺_{jk} + h⁺_{ik} ≤ 1/2`. -/
theorem triangle_bound {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    sdpHPos v i j + sdpHPos v j k + sdpHPos v i k ≤ 1 / 2 := by
  have hlin := (triangle_monogamy_linear hv hij hjk hik).2
  have ha_le : sdpH v i j ≤ 1 / 2 := sdpH_le_half hv i j
  have hb_le : sdpH v j k ≤ 1 / 2 := sdpH_le_half hv j k
  have hc_le : sdpH v i k ≤ 1 / 2 := sdpH_le_half hv i k
  have ha_ge : -(1 / 2 : ℝ) ≤ sdpH v i j := sdpH_ge_neg_half hv hij
  have hb_ge : -(1 / 2 : ℝ) ≤ sdpH v j k := sdpH_ge_neg_half hv hjk
  have hc_ge : -(1 / 2 : ℝ) ≤ sdpH v i k := sdpH_ge_neg_half hv hik
  have hsum : sdpH v i j + sdpH v j k + sdpH v i k ≤ 0 := by
    rw [sdpH_eq, sdpH_eq, sdpH_eq]
    linarith
  rw [sdpHPos_eq, sdpHPos_eq, sdpHPos_eq]
  rcases le_total (sdpH v i j) 0 with ha | ha <;>
    rcases le_total (sdpH v j k) 0 with hb | hb <;>
    rcases le_total (sdpH v i k) 0 with hc | hc <;>
    simp only [max_eq_left, max_eq_right, ha, hb, hc] <;>
    linarith

end TriangleMonogamy

/-! ### Lemma: Entanglement convexgamy on 2 edges (`main.tex:254-266`) -/

section Convexgamy

/-- The convex feasible region on 2 edges bounded by the `x`-axis, `y`-axis, and the ellipse
`3(x + y - 1)² + (x - y)² = 3/4` (`main.tex:254-256`, Figure 1). -/
def convexgamyRegion : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      (p.1 + p.2 ≤ 3 / 4 ∨ 3 * (p.1 + p.2 - 1) ^ 2 + (p.1 - p.2) ^ 2 ≤ 3 / 4) }

/-- Equivalent radical characterization of `convexgamyRegion`:
`x ≥ 0`, `y ≥ 0`, and `4(x + y) - 3 ≤ 4 √(xy)`. -/
theorem mem_convexgamyRegion_iff_sqrt (p : ℝ × ℝ) :
    p ∈ convexgamyRegion ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 4 * (p.1 + p.2) - 3 ≤ 4 * Real.sqrt (p.1 * p.2) := by
  constructor
  · rintro ⟨hx, hy, h | h⟩
    · refine ⟨hx, hy, ?_⟩
      have hsq : 0 ≤ Real.sqrt (p.1 * p.2) := Real.sqrt_nonneg _
      linarith
    · refine ⟨hx, hy, ?_⟩
      by_cases hsum : 4 * (p.1 + p.2) - 3 ≤ 0
      · linarith [Real.sqrt_nonneg (p.1 * p.2)]
      · push Not at hsum
        have hsq_le : (4 * (p.1 + p.2) - 3) ^ 2 ≤ (4 * Real.sqrt (p.1 * p.2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hx hy)]
          nlinarith
        nlinarith [Real.sqrt_nonneg (p.1 * p.2)]
  · rintro ⟨hx, hy, h⟩
    refine ⟨hx, hy, ?_⟩
    by_cases hsum : p.1 + p.2 ≤ 3 / 4
    · exact Or.inl hsum
    · right
      push Not at hsum
      have hpos : 0 ≤ 4 * (p.1 + p.2) - 3 := by linarith
      have hsq : (4 * (p.1 + p.2) - 3) ^ 2 ≤ (4 * Real.sqrt (p.1 * p.2)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (p.1 * p.2)]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hx hy)] at hsq
      nlinarith

/-- `convexgamyRegion` is a convex subset of `ℝ²` (`main.tex:243`). -/
theorem convex_convexgamyRegion : Convex ℝ convexgamyRegion := by
  intro p hp q hq a b ha hb hab
  rw [mem_convexgamyRegion_iff_sqrt] at hp hq ⊢
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  have h1 : 0 ≤ a * p.1 + b * q.1 := by positivity
  have h2 : 0 ≤ a * p.2 + b * q.2 := by positivity
  refine ⟨h1, h2, ?_⟩
  have hconc : a * Real.sqrt (p.1 * p.2) + b * Real.sqrt (q.1 * q.2) ≤
      Real.sqrt ((a * p.1 + b * q.1) * (a * p.2 + b * q.2)) := by
    have hnonneg : 0 ≤ a * Real.sqrt (p.1 * p.2) + b * Real.sqrt (q.1 * q.2) := by positivity
    have hsq : (a * Real.sqrt (p.1 * p.2) + b * Real.sqrt (q.1 * q.2)) ^ 2 ≤
        (a * p.1 + b * q.1) * (a * p.2 + b * q.2) := by
      have hmul : Real.sqrt (p.1 * p.2) * Real.sqrt (q.1 * q.2) =
          Real.sqrt (p.1 * q.2) * Real.sqrt (q.1 * p.2) := by
        rw [← Real.sqrt_mul (mul_nonneg hp1 hp2), ← Real.sqrt_mul (mul_nonneg hp1 hq2)]
        congr 1; ring
      have hamgm : 2 * (Real.sqrt (p.1 * q.2) * Real.sqrt (q.1 * p.2)) ≤
          p.1 * q.2 + q.1 * p.2 := by
        have hsqdiff := sq_nonneg (Real.sqrt (p.1 * q.2) - Real.sqrt (q.1 * p.2))
        have hs1 : Real.sqrt (p.1 * q.2) ^ 2 = p.1 * q.2 := Real.sq_sqrt (mul_nonneg hp1 hq2)
        have hs2 : Real.sqrt (q.1 * p.2) ^ 2 = q.1 * p.2 := Real.sq_sqrt (mul_nonneg hq1 hp2)
        nlinarith
      have hsp : Real.sqrt (p.1 * p.2) ^ 2 = p.1 * p.2 := Real.sq_sqrt (mul_nonneg hp1 hp2)
      have hsq' : Real.sqrt (q.1 * q.2) ^ 2 = q.1 * q.2 := Real.sq_sqrt (mul_nonneg hq1 hq2)
      have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
      calc
        (a * Real.sqrt (p.1 * p.2) + b * Real.sqrt (q.1 * q.2)) ^ 2
          = a ^ 2 * (Real.sqrt (p.1 * p.2) ^ 2) + b ^ 2 * (Real.sqrt (q.1 * q.2) ^ 2) +
              (a * b) * (2 * (Real.sqrt (p.1 * p.2) * Real.sqrt (q.1 * q.2))) := by ring
        _ = a ^ 2 * (p.1 * p.2) + b ^ 2 * (q.1 * q.2) +
              (a * b) * (2 * (Real.sqrt (p.1 * q.2) * Real.sqrt (q.1 * p.2))) := by
            rw [hsp, hsq', hmul]
        _ ≤ a ^ 2 * (p.1 * p.2) + b ^ 2 * (q.1 * q.2) +
              (a * b) * (p.1 * q.2 + q.1 * p.2) := by
            gcongr
        _ = (a * p.1 + b * q.1) * (a * p.2 + b * q.2) := by ring
    nlinarith [Real.sq_sqrt (mul_nonneg h1 h2),
      Real.sqrt_nonneg ((a * p.1 + b * q.1) * (a * p.2 + b * q.2))]
  have hlin : 4 * ((a * p.1 + b * q.1) + (a * p.2 + b * q.2)) - 3 =
      a * (4 * (p.1 + p.2) - 3) + b * (4 * (q.1 + q.2) - 3) := by
    calc
      4 * ((a * p.1 + b * q.1) + (a * p.2 + b * q.2)) - 3
        = 4 * ((a * p.1 + b * q.1) + (a * p.2 + b * q.2)) - 3 * (a + b) := by rw [hab, mul_one]
      _ = a * (4 * (p.1 + p.2) - 3) + b * (4 * (q.1 + q.2) - 3) := by ring
  change 4 * ((a * p.1 + b * q.1) + (a * p.2 + b * q.2)) - 3 ≤
    4 * Real.sqrt ((a * p.1 + b * q.1) * (a * p.2 + b * q.2))
  rw [hlin]
  nlinarith [mul_le_mul_of_nonneg_left hp3 ha, mul_le_mul_of_nonneg_left hq3 hb, hconc]

/-- **Lemma (Entanglement convexgamy on 2 edges)** (`main.tex:254-266`):
For any feasible level-2 Lasserre SDP solution and distinct `i, j, k ∈ V`, the edge values
`(x, y) = (g_{ij}, g_{jk})` lie in `convexgamyRegion`, and `x + y ≤ 3/2`. -/
theorem convexgamy_two_edges_general {V : Type*} [Fintype V] [DecidableEq V]
    {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (sdpG v i j, sdpG v j k) ∈ convexgamyRegion ∧ sdpG v i j + sdpG v j k ≤ 3 / 2 := by
  obtain ⟨hx, hy, hz⟩ := sdpG_triangle_nonneg hv hij hjk hik
  have hlin := (triangle_monogamy_linear hv hij hjk hik).2
  have hquad := triangle_monogamy_quadratic hv hij hjk hik
  set x := sdpG v i j
  set y := sdpG v j k
  set z := sdpG v i k
  have hsum : x + y ≤ 3 / 2 := by linarith
  refine ⟨?_, hsum⟩
  rw [mem_convexgamyRegion_iff_sqrt]
  refine ⟨hx, hy, ?_⟩
  have hz_ge : (Real.sqrt x - Real.sqrt y) ^ 2 ≤ z := by
    have h1 : (z - (x + y)) ^ 2 ≤ 4 * x * y := by nlinarith
    have h2 : |z - (x + y)| ≤ 2 * Real.sqrt (x * y) := by
      have hsq : (z - (x + y)) ^ 2 ≤ (2 * Real.sqrt (x * y)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hx hy)]
        linarith
      nlinarith [abs_nonneg (z - (x + y)), sq_abs (z - (x + y)), Real.sqrt_nonneg (x * y)]
    have h3 : -(2 * Real.sqrt (x * y)) ≤ z - (x + y) := (abs_le.mp h2).1
    have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
    have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
    have hmul : Real.sqrt x * Real.sqrt y = Real.sqrt (x * y) := (Real.sqrt_mul hx y).symm
    nlinarith
  have hsqx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hsqy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy
  have hmul : Real.sqrt x * Real.sqrt y = Real.sqrt (x * y) := (Real.sqrt_mul hx y).symm
  nlinarith

/-- Specialization of **Lemma (Entanglement convexgamy on 2 edges)** (`main.tex:254-256`)
to the 3-vertex path `V = Fin 3`, `E = {(0,1), (1,2)}`. -/
theorem convexgamy_two_edges {v : LasserreVec (Fin 3) 2} (hv : IsLasserreFeasible 2 v) :
    (sdpG v 0 1, sdpG v 1 2) ∈ convexgamyRegion ∧ sdpG v 0 1 + sdpG v 1 2 ≤ 3 / 2 :=
  convexgamy_two_edges_general hv (by decide) (by decide) (by decide)

/-- The boundary ellipse `3(x + y - 1)² + (x - y)² = 3/4` is tangent to the `x`-axis at `(3/4, 0)`,
to the `y`-axis at `(0, 3/4)`, and to `x + y = 3/2` at `(3/4, 3/4)` (`main.tex:255`). -/
theorem convexgamy_ellipse_tangency :
    (∀ x : ℝ, 3 * (x + 0 - 1) ^ 2 + (x - 0) ^ 2 ≤ 3 / 4 ↔ x = 3 / 4) ∧
    (∀ y : ℝ, 3 * (0 + y - 1) ^ 2 + (0 - y) ^ 2 ≤ 3 / 4 ↔ y = 3 / 4) ∧
    (∀ x y : ℝ, x + y = 3 / 2 →
      (3 * (x + y - 1) ^ 2 + (x - y) ^ 2 ≤ 3 / 4 ↔ x = 3 / 4 ∧ y = 3 / 4)) := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, fun x y hxy ↦ ?_⟩
  · constructor <;> intro h <;> nlinarith [sq_nonneg (2 * x - 3 / 2)]
  · constructor <;> intro h <;> nlinarith [sq_nonneg (2 * y - 3 / 2)]
  · constructor
    · intro h
      have hdiff : x - y = 0 := by nlinarith [sq_nonneg (x - y)]
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      norm_num

end Convexgamy

/-! ### Formalization Note Counterexample: Literal `main.tex:96-99` Without Sign Consistency -/

section LiteralSDPCounterexample

/-- Two-qubit canonical representative mapping `{II, XX, YY, ZZ}` to `(I, I)` and pairing
symmetric non-diagonal pairs on qubits `(0, 1)`. -/
private def ceRep01 (a b : SinglePauli) : SinglePauli × SinglePauli :=
  if a = b then (.I, .I)
  else if a = .I then (b, .I)
  else if b = .I then (a, .I)
  else if a = .X ∨ b = .X then
    if a = .Z ∨ b = .Z then (.X, .Z) else (.X, .Y)
  else (.Y, .Z)

/-- Canonical representative on 3 qubits preserving weight `≤ 2`. -/
private def ceRepString (P : PauliString (Fin 3)) : PauliString (Fin 3) :=
  fun i ↦
    match i with
    | ⟨0, _⟩ => (ceRep01 (P 0) (P 1)).1
    | ⟨1, _⟩ => (ceRep01 (P 0) (P 1)).2
    | ⟨2, _⟩ => P 2

private theorem pauliWeight_fin3 (Q : PauliString (Fin 3)) :
    pauliWeight Q = (if Q 0 ≠ .I then 1 else 0) +
      (if Q 1 ≠ .I then 1 else 0) + (if Q 2 ≠ .I then 1 else 0) := by
  rw [pauliWeight_eq, Finset.card_filter, Fin.sum_univ_three]

private theorem ceRepString_weight_le (P : PauliLe (Fin 3) 2) :
    pauliWeight (ceRepString P.1) ≤ 2 := by
  have hP := P.2
  rw [pauliWeight_fin3] at hP ⊢
  cases h0 : P.1 0 <;> cases h1 : P.1 1 <;> cases h2 : P.1 2 <;>
    simp [ceRepString, ceRep01, h0, h1, h2] at hP ⊢

private def ceRep (P : PauliLe (Fin 3) 2) : PauliLe (Fin 3) 2 :=
  ⟨ceRepString P.1, ceRepString_weight_le P⟩

/-- Explicit counterexample vector assignment `v` on 3 qubits satisfying all literal constraints
of `main.tex:96-99` (`IsLiteralLasserreFeasible`). -/
private noncomputable def ceVec : LasserreVec (Fin 3) 2 :=
  fun P ↦ EuclideanSpace.single (ceRep P) (1 : ℝ)

private theorem inner_ceVec (P Q : PauliLe (Fin 3) 2) :
    ⟪ceVec P, ceVec Q⟫ = if ceRep P = ceRep Q then 1 else 0 := by
  simp only [ceVec, EuclideanSpace.inner_single_left, PiLp.single_apply,
    conj_trivial, one_mul]

/-- Symbolic single-qubit Pauli multiplication `(phase_mod_4, result)`. -/
private def spMul : SinglePauli → SinglePauli → Fin 4 × SinglePauli
  | .I, b => (0, b)
  | a, .I => (0, a)
  | .X, .X => (0, .I)
  | .Y, .Y => (0, .I)
  | .Z, .Z => (0, .I)
  | .X, .Y => (1, .Z)
  | .Y, .X => (3, .Z)
  | .Y, .Z => (1, .X)
  | .Z, .Y => (3, .X)
  | .Z, .X => (1, .Y)
  | .X, .Z => (3, .Y)

private noncomputable def phaseVal : Fin 4 → ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => Complex.I
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -Complex.I

private theorem phaseVal_add (a b : Fin 4) : phaseVal (a + b) = phaseVal a * phaseVal b := by
  fin_cases a <;> fin_cases b <;> simp [phaseVal]

private theorem singlePauliMat_mul_eq_spMul (a b : SinglePauli) :
    singlePauliMat a * singlePauliMat b =
      phaseVal (spMul a b).1 • singlePauliMat (spMul a b).2 := by
  cases a <;> cases b <;>
    simp [spMul, phaseVal, singlePauliMat_I, singlePauliMat_X, singlePauliMat_Y, singlePauliMat_Z,
      pauliX_mul_pauliY, pauliY_mul_pauliX, pauliY_mul_pauliZ, pauliZ_mul_pauliY,
      pauliZ_mul_pauliX_eq, pauliX_mul_pauliZ_eq,
      Cslib.Quantum.pauliX_mul_self, pauliY_mul_self, Cslib.Quantum.pauliZ_mul_self]

private theorem pauliMat_mul_eq_smul {V : Type*} [Fintype V] [DecidableEq V]
    (P Q : PauliString V) :
    pauliMat P * pauliMat Q =
      (∏ v : V, phaseVal (spMul (P v) (Q v)).1) •
        pauliMat (fun v ↦ (spMul (P v) (Q v)).2) := by
  rw [pauliMat_eq_tensorMat, pauliMat_eq_tensorMat, pauliMat_eq_tensorMat, tensorMat_mul]
  ext a b
  simp only [Matrix.smul_apply, smul_eq_mul, tensorMat_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [singlePauliMat_mul_eq_spMul]
  simp

private theorem trace_pauliMat_eq {V : Type*} [Fintype V] [DecidableEq V]
    (P : PauliString V) :
    (pauliMat P).trace = if ∀ v, P v = .I then (2 : ℂ) ^ Fintype.card V else 0 := by
  rw [pauliMat_eq_tensorMat, trace_tensorMat]
  by_cases h : ∀ v, P v = .I
  · rw [show (if ∀ v, P v = .I then (2 : ℂ) ^ Fintype.card V else 0) =
        (2 : ℂ) ^ Fintype.card V by simp [h]]
    simp [h]
  · rw [show (if ∀ v, P v = .I then (2 : ℂ) ^ Fintype.card V else 0) = 0 by simp [h]]
    push Not at h
    obtain ⟨v, hv⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [trace_singlePauliMat, hv])

private theorem pauliMat_smul_eq_iff {V : Type*} [Fintype V]
    {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) {P₁ P₂ : PauliString V}
    (h : c₁ • pauliMat P₁ = c₂ • pauliMat P₂) :
    c₁ = c₂ ∧ P₁ = P₂ := by
  classical
  have hmul : c₁ • (pauliMat P₁ * pauliMat P₁) = c₂ • (pauliMat P₂ * pauliMat P₁) := by
    rw [← Matrix.smul_mul, ← Matrix.smul_mul, h]
  rw [pauliMat_mul_self, pauliMat_mul_eq_smul] at hmul
  have htr := congrArg Matrix.trace hmul
  simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_ofNat,
    trace_pauliMat_eq] at htr
  have hpow : (2 : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (by norm_num)
  by_cases hall : ∀ v, (spMul (P₂ v) (P₁ v)).2 = .I
  · have hPeq : P₁ = P₂ := by
      funext v
      have hv := hall v
      cases h1 : P₁ v <;> cases h2 : P₂ v <;> simp [h1, h2, spMul] at hv ⊢
    subst hPeq
    have hph : ∀ v, phaseVal (spMul (P₁ v) (P₁ v)).1 = 1 := fun v ↦ by
      cases P₁ v <;> simp [spMul, phaseVal]
    rw [show (if ∀ v, (spMul (P₁ v) (P₁ v)).2 = .I then (2 : ℂ) ^ Fintype.card V else 0) =
        (2 : ℂ) ^ Fintype.card V by simp [hall]] at htr
    simp only [hph, Finset.prod_const_one, one_mul] at htr
    exact ⟨mul_right_cancel₀ hpow htr, rfl⟩
  · rw [show (if ∀ v, (spMul (P₂ v) (P₁ v)).2 = .I then (2 : ℂ) ^ Fintype.card V else 0) = 0 by
        simp [hall]] at htr
    simp only [mul_zero] at htr
    exact absurd htr (mul_ne_zero hc₁ hpow)

private theorem phaseVal_ne_zero (a : Fin 4) : phaseVal a ≠ 0 := by
  fin_cases a <;> simp [phaseVal]

private theorem ceRep01_eq_iff (a b c d : SinglePauli) :
    ceRep01 a b = ceRep01 c d ↔
      ((spMul a c).1 + (spMul b d).1 = 0 ∨ (spMul a c).1 + (spMul b d).1 = 2) ∧
        (spMul a c).2 = (spMul b d).2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem ceRep_eq_iff (P Q : PauliLe (Fin 3) 2) :
    ceRep P = ceRep Q ↔
      P.1 2 = Q.1 2 ∧
      ((spMul (P.1 0) (Q.1 0)).1 + (spMul (P.1 1) (Q.1 1)).1 = 0 ∨
        (spMul (P.1 0) (Q.1 0)).1 + (spMul (P.1 1) (Q.1 1)).1 = 2) ∧
      (spMul (P.1 0) (Q.1 0)).2 = (spMul (P.1 1) (Q.1 1)).2 := by
  have h1 : ceRep P = ceRep Q ↔
      ceRep01 (P.1 0) (P.1 1) = ceRep01 (Q.1 0) (Q.1 1) ∧ P.1 2 = Q.1 2 := by
    constructor
    · intro h
      have h0 := congrFun (congrArg Subtype.val h) 0
      have h1' := congrFun (congrArg Subtype.val h) 1
      have h2 := congrFun (congrArg Subtype.val h) 2
      exact ⟨Prod.ext h0 h1', h2⟩
    · rintro ⟨h01, h2⟩
      apply Subtype.ext
      funext i
      fin_cases i
      · exact congrArg Prod.fst h01
      · exact congrArg Prod.snd h01
      · exact h2
  rw [h1, ceRep01_eq_iff, and_comm]

private theorem ceVec_isLiteralFeasible : IsLiteralLasserreFeasible 2 ceVec := by
  refine ⟨fun P ↦ by rw [inner_ceVec]; simp, ?_, ?_⟩
  · intro P₁ P₂ Q₁ Q₂ hEq
    rw [pauliMat_mul_eq_smul, pauliMat_mul_eq_smul] at hEq
    have hprod_ne : (∏ v : Fin 3, phaseVal (spMul (P₁.1 v) (Q₁.1 v)).1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ phaseVal_ne_zero _
    obtain ⟨hph, hstr⟩ := pauliMat_smul_eq_iff hprod_ne hEq
    have hph_fin :
        (spMul (P₁.1 0) (Q₁.1 0)).1 + (spMul (P₁.1 1) (Q₁.1 1)).1 +
          (spMul (P₁.1 2) (Q₁.1 2)).1 =
        (spMul (P₂.1 0) (Q₂.1 0)).1 + (spMul (P₂.1 1) (Q₂.1 1)).1 +
          (spMul (P₂.1 2) (Q₂.1 2)).1 := by
      rw [Fin.prod_univ_three, Fin.prod_univ_three, ← phaseVal_add, ← phaseVal_add,
        ← phaseVal_add, ← phaseVal_add] at hph
      generalize (spMul (P₁.1 0) (Q₁.1 0)).1 + (spMul (P₁.1 1) (Q₁.1 1)).1 +
        (spMul (P₁.1 2) (Q₁.1 2)).1 = a at hph
      generalize (spMul (P₂.1 0) (Q₂.1 0)).1 + (spMul (P₂.1 1) (Q₂.1 1)).1 +
        (spMul (P₂.1 2) (Q₂.1 2)).1 = b at hph
      fin_cases a <;> fin_cases b
      all_goals
        have hre := congrArg Complex.re hph
        have him := congrArg Complex.im hph
        simp [phaseVal] at hre him ⊢
      all_goals linarith
    have hstr0 := congrFun hstr 0
    have hstr1 := congrFun hstr 1
    have hstr2 := congrFun hstr 2
    simp only [inner_ceVec]
    have hiff : ceRep P₁ = ceRep Q₁ ↔ ceRep P₂ = ceRep Q₂ := by
      rw [ceRep_eq_iff, ceRep_eq_iff]
      have h2_iff : P₁.1 2 = Q₁.1 2 ↔ P₂.1 2 = Q₂.1 2 := by
        have hself : ∀ a b : SinglePauli, (spMul a b).2 = .I ↔ a = b := fun a b ↦ by
          cases a <;> cases b <;> simp [spMul]
        rw [← hself (P₁.1 2) (Q₁.1 2), ← hself (P₂.1 2) (Q₂.1 2), hstr2]
      have hph2_eq : P₁.1 2 = Q₁.1 2 →
          (spMul (P₁.1 2) (Q₁.1 2)).1 = 0 ∧ (spMul (P₂.1 2) (Q₂.1 2)).1 = 0 := fun h2 ↦ by
        have h2' := h2_iff.mp h2
        rw [h2, h2']
        constructor <;> cases Q₁.1 2 <;> cases Q₂.1 2 <;> simp [spMul]
      constructor
      · rintro ⟨h2, h01ph, h01s⟩
        obtain ⟨hp12, hp22⟩ := hph2_eq h2
        refine ⟨h2_iff.mp h2, ?_, ?_⟩
        · rw [hp12, hp22, add_zero, add_zero] at hph_fin
          rw [← hph_fin]
          exact h01ph
        · rw [← hstr0, ← hstr1, h01s]
      · rintro ⟨h2', h01ph', h01s'⟩
        have h2 := h2_iff.mpr h2'
        obtain ⟨hp12, hp22⟩ := hph2_eq h2
        refine ⟨h2, ?_, ?_⟩
        · rw [hp12, hp22, add_zero, add_zero] at hph_fin
          rw [hph_fin]
          exact h01ph'
        · rw [hstr0, hstr1, h01s']
    by_cases h : ceRep P₁ = ceRep Q₁
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  · intro P Q hAnti
    rw [inner_ceVec]
    have hne : ceRep P ≠ ceRep Q := by
      intro heq
      have hrep := (ceRep_eq_iff P Q).mp heq
      have hcomm : pauliMat P.1 * pauliMat Q.1 = pauliMat Q.1 * pauliMat P.1 := by
        rw [pauliMat_mul_eq_smul, pauliMat_mul_eq_smul]
        have h01 : ∀ a b c d : SinglePauli,
            ((spMul a c).1 + (spMul b d).1 = 0 ∨ (spMul a c).1 + (spMul b d).1 = 2) →
            (spMul a c).1 + (spMul b d).1 = (spMul c a).1 + (spMul d b).1 := by
          intro a b c d
          cases a <;> cases b <;> cases c <;> cases d <;> decide
        have hstr_comm : ∀ a b : SinglePauli, (spMul a b).2 = (spMul b a).2 := fun a b ↦ by
          cases a <;> cases b <;> rfl
        have hph_eq : ∏ v : Fin 3, phaseVal (spMul (P.1 v) (Q.1 v)).1 =
            ∏ v : Fin 3, phaseVal (spMul (Q.1 v) (P.1 v)).1 := by
          rw [Fin.prod_univ_three, Fin.prod_univ_three, ← phaseVal_add, ← phaseVal_add,
            ← phaseVal_add, ← phaseVal_add, hrep.1, h01 _ _ _ _ hrep.2.1]
        rw [hph_eq]
        congr 2
        funext v
        exact hstr_comm _ _
      rw [← hcomm] at hAnti
      have h2 : (2 : ℂ) • (pauliMat P.1 * pauliMat Q.1) = 0 := by
        ext a b
        have hab := congrFun (congrFun hAnti a) b
        simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
        linear_combination hab
      have hzero : pauliMat P.1 * pauliMat Q.1 = 0 :=
        (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have h1 : (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) = 0 := by
        calc
          (1 : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) = pauliMat P.1 * pauliMat P.1 :=
            (pauliMat_mul_self P.1).symm
          _ = pauliMat P.1 * 1 * pauliMat P.1 := by rw [Matrix.mul_one]
          _ = pauliMat P.1 * (pauliMat Q.1 * pauliMat Q.1) * pauliMat P.1 := by
            rw [pauliMat_mul_self]
          _ = (pauliMat P.1 * pauliMat Q.1) * (pauliMat Q.1 * pauliMat P.1) := by
            simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hzero, Matrix.zero_mul]
      have h00 := congrFun (congrFun h1 (fun _ ↦ false)) (fun _ ↦ false)
      simp at h00
    simp [hne]

/-- **Formalization-note counterexample** (`main.tex:96-99`, `main.tex:234-240`,
`main.tex:254-256`): there exists a vector assignment `v` on 3 qubits satisfying all four literal
constraints of Definition (Level-2 Quantum Lasserre SDP) in `main.tex:96-99`
(`IsLiteralLasserreFeasible 2 v`) that has `g_{01} = -1/2 < 0`, `g_{12} = g_{02} = 1/4`,
violating both the quadratic triangle monogamy inequality
and entanglement convexgamy on 2 edges. -/
theorem literalLasserre_triangle_monogamy_counterexample :
    ∃ v : LasserreVec (Fin 3) 2, IsLiteralLasserreFeasible 2 v ∧
      sdpG v 0 1 = -(1 / 2 : ℝ) ∧
      sdpG v 1 2 = 1 / 4 ∧
      sdpG v 0 2 = 1 / 4 ∧
      sdpG v 0 1 ^ 2 + sdpG v 1 2 ^ 2 + sdpG v 0 2 ^ 2 >
        2 * sdpG v 0 1 * sdpG v 1 2 + 2 * sdpG v 0 1 * sdpG v 0 2 +
        2 * sdpG v 1 2 * sdpG v 0 2 ∧
      (sdpG v 0 1, sdpG v 1 2) ∉ convexgamyRegion := by
  refine ⟨ceVec, ceVec_isLiteralFeasible, ?_⟩
  have h01_eq : ∀ a : SinglePauli,
      ceRep (pauliId (Fin 3) 2) = ceRep (pauliPair a (0 : Fin 3) 1 (k := 2) (by decide)) := by
    intro a
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [ceRep, ceRepString, ceRep01, pauliId_apply, pauliPair_apply]
  have h12_ne : ∀ a : SinglePauli, a ≠ .I →
      ceRep (pauliId (Fin 3) 2) ≠ ceRep (pauliPair a (1 : Fin 3) 2 (k := 2) (by decide)) := by
    intro a ha h
    have h2 : (ceRep (pauliId (Fin 3) 2)).1 2 =
        (ceRep (pauliPair a (1 : Fin 3) 2 (k := 2) (by decide))).1 2 :=
      congrFun (congrArg Subtype.val h) 2
    simp [ceRep, ceRepString, pauliId_apply, pauliPair_apply] at h2
    exact ha h2.symm
  have h02_ne : ∀ a : SinglePauli, a ≠ .I →
      ceRep (pauliId (Fin 3) 2) ≠ ceRep (pauliPair a (0 : Fin 3) 2 (k := 2) (by decide)) := by
    intro a ha h
    have h2 : (ceRep (pauliId (Fin 3) 2)).1 2 =
        (ceRep (pauliPair a (0 : Fin 3) 2 (k := 2) (by decide))).1 2 :=
      congrFun (congrArg Subtype.val h) 2
    simp [ceRep, ceRepString, pauliId_apply, pauliPair_apply] at h2
    exact ha h2.symm
  have h01 : sdpG ceVec 0 1 = -(1 / 2 : ℝ) := by
    rw [sdpG_eq, inner_ceVec, inner_ceVec, inner_ceVec, inner_ceVec]
    simp only [← h01_eq .X, ← h01_eq .Y, ← h01_eq .Z, ↓reduceIte]
    norm_num
  have h12 : sdpG ceVec 1 2 = 1 / 4 := by
    rw [sdpG_eq, inner_ceVec, inner_ceVec, inner_ceVec, inner_ceVec]
    simp [h12_ne .X (by decide), h12_ne .Y (by decide), h12_ne .Z (by decide)]
  have h02 : sdpG ceVec 0 2 = 1 / 4 := by
    rw [sdpG_eq, inner_ceVec, inner_ceVec, inner_ceVec, inner_ceVec]
    simp [h02_ne .X (by decide), h02_ne .Y (by decide), h02_ne .Z (by decide)]
  refine ⟨h01, h12, h02, ?_, ?_⟩
  · rw [h01, h12, h02]; norm_num
  · intro hmem
    have hx := hmem.1
    rw [h01] at hx
    norm_num at hx

end LiteralSDPCounterexample

end Papers.arxiv_2401_03616
