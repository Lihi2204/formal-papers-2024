module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sangil Han, Kyoowon Kim, Sungkyu Jung,
   "Robust SVD Made Easy: A fast and reliable algorithm for large-scale data analysis",
   arXiv:2402.09754 (v1), https://arxiv.org/abs/2402.09754. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09754.ElSvdBreakdown
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Algorithm 1 Optimality and Finite-Sample Breakdown of SpSVD

This module formalizes the weighted-median equivalence (`\eqref{eq:weighted_median}`), sequential
greedy step optimality (`\eqref{eq:spsvd_1}`–`\eqref{eq:spsvd}` of `Algorithm 1`,
`\label{alg:approx}`), and the finite-sample breakdown theorem for Spherically Normalized SVD
(`Theorem 3`, `\label{thm:bd_sph}`, `Eq. (6)`) from Han, Kim, and Jung, *"Robust SVD Made Easy: A
fast and reliable algorithm for large-scale data analysis"* (`arXiv:2402.09754v1`), together with
a concrete `4 × 2` witness demonstrating strictly higher row-wise breakdown than SVD and ELSVD.

## Main declarations

* `Papers.«arxiv-2402.09754».weightedMedianObjective`,
  `Papers.«arxiv-2402.09754».entrywiseL1Norm_rankOne_eq_weightedMedianObjective_add`,
  `Papers.«arxiv-2402.09754».isMinOn_entrywiseL1Norm_rankOne_iff_weightedMedianObjective`: exact
  decomposition and minimizer equivalence between rank-one `L₁` approximation `‖M - d u vᵀ‖_{F₁}`
  and the weighted median objective `∑_{u_i ≠ 0, v_j ≠ 0} |u_i v_j| |M_{ij} / (u_i v_j) - d|`
  (`\eqref{eq:weighted_median}`).
* `Papers.«arxiv-2402.09754».spsvd_step_isMinOn`: greedy step optimality of `Algorithm 1`
  (`\eqref{eq:spsvd_1}`, `\eqref{eq:spsvd}`).
* `Papers.«arxiv-2402.09754».spsvdRowLowerBound`, `Papers.«arxiv-2402.09754».spsvdColLowerBound`:
  the breakdown lower bounds `n_R(X)` (`Eq. (6)`) and `p_R(X) = n_R(Xᵀ)`.
* `Papers.«arxiv-2402.09754».spsvd_rightSubspace_breakdown`,
  `Papers.«arxiv-2402.09754».spsvd_leftSubspace_breakdown`: `Theorem 3` (`\label{thm:bd_sph}`),
  establishing `bp_{row}(V_R^{Sp}; X) ≥ n_R(X)`, `bp_{col}(V_R^{Sp}; X) ≤ R + 1`,
  `(n_R(X), 1) ⪯ (k, l)` for every `(k, l) ∈ BP(V_R^{Sp}; X)`, and the dual left-subspace bounds.
* `Papers.«arxiv-2402.09754».spsvd_higher_breakdown_witness`: concrete `4 × 2` matrix witness
  showing `n_1(X) ≥ 2` and `bp_{row}(V_1^{Sp}; X) ≥ 2`, strictly outperforming standard SVD and
  ELSVD (`bp_{row} = 1`).
-/

public section

open scoped InnerProductSpace Matrix
open TauCeti.finiteGrassmannian

namespace Papers.arxiv_2402_09754

noncomputable section

/-! ### 1. Weighted-Median Equivalence (`Eq. (2)`) & Greedy Step Optimality (`Algorithm 1`) -/

section AlgorithmOptimality

/-- Weighted-median objective `∑_{u_i ≠ 0, v_j ≠ 0} |u_i v_j| |M_{ij} / (u_i v_j) - d|`
(`Eq. (2)`, `\eqref{eq:weighted_median}`). -/
def weightedMedianObjective {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) (d : ℝ) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin p ↦ u.ofLp q.1 ≠ 0 ∧ v.ofLp q.2 ≠ 0),
    |u.ofLp q.1 * v.ofLp q.2| * |M q.1 q.2 / (u.ofLp q.1 * v.ofLp q.2) - d|

/-- Definitional expansion of `weightedMedianObjective`. -/
theorem weightedMedianObjective_def {n p : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin p)) (d : ℝ) :
    weightedMedianObjective M u v d =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin p ↦ u.ofLp q.1 ≠ 0 ∧ v.ofLp q.2 ≠ 0),
        |u.ofLp q.1 * v.ofLp q.2| * |M q.1 q.2 / (u.ofLp q.1 * v.ofLp q.2) - d| :=
  (rfl)

/-- **Weighted-median decomposition (`\eqref{eq:weighted_median}`)**: for any
`M : Matrix (Fin n) (Fin p) ℝ`, vectors `u, v`, and scalar `d : ℝ`, `‖M - d u vᵀ‖_{F₁}` equals
`weightedMedianObjective M u v d` plus the `d`-independent residual over entries with
`u_i = 0 ∨ v_j = 0`. -/
theorem entrywiseL1Norm_rankOne_eq_weightedMedianObjective_add {n p : ℕ}
    (M : Matrix (Fin n) (Fin p) ℝ) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin p)) (d : ℝ) :
    entrywiseL1Norm (M - d • rankOneMatrix u v) =
      weightedMedianObjective M u v d +
        ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin p ↦ ¬ (u.ofLp q.1 ≠ 0 ∧ v.ofLp q.2 ≠ 0)),
          |M q.1 q.2| := by
  let P : Fin n × Fin p → Prop := fun q ↦ u.ofLp q.1 ≠ 0 ∧ v.ofLp q.2 ≠ 0
  rw [entrywiseL1Norm_def, weightedMedianObjective_def, ← Fintype.sum_prod_type']
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n × Fin p)) P
    (fun q ↦ |(M - d • rankOneMatrix u v) q.1 q.2|)).symm
  rw [hpart]
  congr 1
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqP : u.ofLp q.1 ≠ 0 ∧ v.ofLp q.2 ≠ 0 := (Finset.mem_filter.1 hq).2
    have hc : u.ofLp q.1 * v.ofLp q.2 ≠ 0 := mul_ne_zero hqP.1 hqP.2
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
    rw [← abs_mul]
    congr 1
    rw [mul_sub, mul_div_cancel₀ _ hc, mul_comm d]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqP : ¬ (u.ofLp q.1 ≠ 0 ∧ v.ofLp q.2 ≠ 0) := (Finset.mem_filter.1 hq).2
    have hc0 : u.ofLp q.1 * v.ofLp q.2 = 0 := by
      by_contra hne
      exact hqP ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply, hc0]

/-- **Weighted-median minimizer equivalence (`\eqref{eq:weighted_median}`)**: `d₀` minimizes
`d ↦ ‖M - d u vᵀ‖_{F₁}` on `ℝ` if and only if `d₀` minimizes `weightedMedianObjective M u v`. -/
theorem isMinOn_entrywiseL1Norm_rankOne_iff_weightedMedianObjective {n p : ℕ}
    (M : Matrix (Fin n) (Fin p) ℝ) (u : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin p)) (d₀ : ℝ) :
    IsMinOn (fun d ↦ entrywiseL1Norm (M - d • rankOneMatrix u v)) Set.univ d₀ ↔
      IsMinOn (weightedMedianObjective M u v) Set.univ d₀ := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left,
    entrywiseL1Norm_rankOne_eq_weightedMedianObjective_add, add_le_add_iff_right]

private lemma spsvdState_proj {n p R : ℕ}
    (res : Matrix (Fin n) (Fin p) ℝ) (uU uV : Finset (Fin R))
    (d : Fin R → ℝ) (u : Fin R → EuclideanSpace ℝ (Fin n))
    (v : Fin R → EuclideanSpace ℝ (Fin p)) (rI cI : Fin R → Fin R) :
    ({ residual := res, usedU := uU, usedV := uV, d := d, u := u, v := v,
       rowIdx := rI, colIdx := cI } : SpsvdState n p R).residual = res ∧
    ({ residual := res, usedU := uU, usedV := uV, d := d, u := u, v := v,
       rowIdx := rI, colIdx := cI } : SpsvdState n p R).d = d ∧
    ({ residual := res, usedU := uU, usedV := uV, d := d, u := u, v := v,
       rowIdx := rI, colIdx := cI } : SpsvdState n p R).u = u ∧
    ({ residual := res, usedU := uU, usedV := uV, d := d, u := u, v := v,
       rowIdx := rI, colIdx := cI } : SpsvdState n p R).v = v :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma spsvdNext_of_lt_rem {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) (k : ℕ) (hk : k < R) (st : SpsvdState n p R)
    (hrem : (Finset.univ \ st.usedU).Nonempty ∧ (Finset.univ \ st.usedV).Nonempty) :
    let Ucand : Fin R → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ leftSingularVec (colNormalize X) (Fin.castLE hRn i)
    let Vcand : Fin R → EuclideanSpace ℝ (Fin p) :=
      fun j ↦ rightSingularVec (rowNormalize X) (Fin.castLE hRp j)
    ∃ (dRaw : ℝ) (i₀ j₀ : Fin R),
      i₀ ∈ Finset.univ \ st.usedU ∧ j₀ ∈ Finset.univ \ st.usedV ∧
      (∀ (d : ℝ) (i : Fin R) (j : Fin R),
        i ∈ Finset.univ \ st.usedU → j ∈ Finset.univ \ st.usedV →
          entrywiseL1Norm (st.residual - dRaw • rankOneMatrix (Ucand i₀) (Vcand j₀)) ≤
            entrywiseL1Norm (st.residual - d • rankOneMatrix (Ucand i) (Vcand j))) ∧
      spsvdNext X R hRn hRp k st =
        { residual := st.residual - |dRaw| •
            rankOneMatrix ((if dRaw < 0 then (-1 : ℝ) else 1) • Ucand i₀) (Vcand j₀)
          usedU := insert i₀ st.usedU
          usedV := insert j₀ st.usedV
          d := Function.update st.d ⟨k, hk⟩ |dRaw|
          u := Function.update st.u ⟨k, hk⟩ ((if dRaw < 0 then (-1 : ℝ) else 1) • Ucand i₀)
          v := Function.update st.v ⟨k, hk⟩ (Vcand j₀)
          rowIdx := Function.update st.rowIdx ⟨k, hk⟩ i₀
          colIdx := Function.update st.colIdx ⟨k, hk⟩ j₀ } := by
  intro Ucand Vcand
  let t := spsvdStepTriple st.residual Ucand Vcand st.usedU st.usedV ⟨k, hk⟩
  have hspec := spsvdStepTriple_spec st.residual Ucand Vcand hrem.1 hrem.2 ⟨k, hk⟩
  refine ⟨t.1, t.2.1, t.2.2,
    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hspec.1⟩,
    Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hspec.2.1⟩,
    fun d i j hi hj ↦ hspec.2.2 d i j (Finset.mem_sdiff.1 hi).2 (Finset.mem_sdiff.1 hj).2, ?_⟩
  rw [spsvdNext_def, dite_eq_left hk, ite_eq_left hrem]

private lemma card_used_spsvdRun_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) (k : ℕ) :
    (spsvdRun X R hRn hRp k).usedU.card ≤ k ∧
      (spsvdRun X R hRn hRp k).usedV.card ≤ k := by
  induction k with
  | zero =>
    rw [spsvdRun_zero, (spsvdInit_used X R hRn hRp).1, (spsvdInit_used X R hRn hRp).2]
    exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    change (spsvdNext X R hRn hRp k (spsvdRun X R hRn hRp k)).usedU.card ≤ k + 1 ∧
      (spsvdNext X R hRn hRp k (spsvdRun X R hRn hRp k)).usedV.card ≤ k + 1
    set st := spsvdRun X R hRn hRp k
    by_cases hk : k < R
    · by_cases hrem : (Finset.univ \ st.usedU).Nonempty ∧ (Finset.univ \ st.usedV).Nonempty
      · obtain ⟨_, i₀, j₀, _, _, _, hnext⟩ := spsvdNext_of_lt_rem X R hRn hRp k hk st hrem
        rw [hnext]
        exact ⟨(Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih.1 1),
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih.2 1)⟩
      · have hnext : spsvdNext X R hRn hRp k st = st := by
          rw [spsvdNext_def, dite_eq_left hk, ite_eq_right hrem]
        rw [hnext]
        exact ⟨ih.1.trans (Nat.le_succ k), ih.2.trans (Nat.le_succ k)⟩
    · have hnext : spsvdNext X R hRn hRp k st = st := by
        rw [spsvdNext_def, dite_eq_right hk]
      rw [hnext]
      exact ⟨ih.1.trans (Nat.le_succ k), ih.2.trans (Nat.le_succ k)⟩

/-- **Greedy step optimality (`Algorithm 1`, Equations `(1)` and `(3)`)**: at step `k < R`, the
selected triple `((spsvdRun X R hRn hRp (k + 1)).d r, u, v)` attains the minimum of
`‖X_k - d u vᵀ‖_{F₁}` over all `d ∈ ℝ` and all remaining candidate pairs
`(u, v) ∈ U_k^R × V_k^R`. -/
theorem spsvd_step_isMinOn {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (R : ℕ) (hRn : R ≤ n) (hRp : R ≤ p) {k : ℕ} (hk : k < R) :
    let st := spsvdRun X R hRn hRp k
    let st' := spsvdRun X R hRn hRp (k + 1)
    let r : Fin R := ⟨k, hk⟩
    let Ucand : Fin R → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ leftSingularVec (colNormalize X) (Fin.castLE hRn i)
    let Vcand : Fin R → EuclideanSpace ℝ (Fin p) :=
      fun j ↦ rightSingularVec (rowNormalize X) (Fin.castLE hRp j)
    st'.residual = st.residual - st'.d r • rankOneMatrix (st'.u r) (st'.v r) ∧
      ∀ (d : ℝ) (i : Fin R) (j : Fin R), i ∉ st.usedU → j ∉ st.usedV →
        entrywiseL1Norm (st.residual - st'.d r • rankOneMatrix (st'.u r) (st'.v r)) ≤
          entrywiseL1Norm (st.residual - d • rankOneMatrix (Ucand i) (Vcand j)) := by
  intro st st' r Ucand Vcand
  have hcard := card_used_spsvdRun_le X R hRn hRp k
  have hremU : (Finset.univ \ st.usedU).Nonempty := by
    rw [← Finset.card_pos]
    have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin R)) st.usedU
    rw [Finset.univ_inter, Finset.card_fin] at hsub
    have hU_le : st.usedU.card ≤ k := hcard.1
    omega
  have hremV : (Finset.univ \ st.usedV).Nonempty := by
    rw [← Finset.card_pos]
    have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin R)) st.usedV
    rw [Finset.univ_inter, Finset.card_fin] at hsub
    have hV_le : st.usedV.card ≤ k := hcard.2
    omega
  obtain ⟨dRaw, i₀, j₀, _, _, hmin, hnext⟩ :=
    spsvdNext_of_lt_rem X R hRn hRp k hk st ⟨hremU, hremV⟩
  have hst' : st' = spsvdNext X R hRn hRp k st := rfl
  have hproj := spsvdState_proj
    (st.residual - |dRaw| •
      rankOneMatrix ((if dRaw < 0 then (-1 : ℝ) else 1) • Ucand i₀) (Vcand j₀))
    (insert i₀ st.usedU) (insert j₀ st.usedV)
    (Function.update st.d r |dRaw|)
    (Function.update st.u r ((if dRaw < 0 then (-1 : ℝ) else 1) • Ucand i₀))
    (Function.update st.v r (Vcand j₀))
    (Function.update st.rowIdx r i₀) (Function.update st.colIdx r j₀)
  have hres_eq : st'.residual =
      st.residual - |dRaw| •
        rankOneMatrix ((if dRaw < 0 then (-1 : ℝ) else 1) • Ucand i₀) (Vcand j₀) := by
    rw [hst', hnext]
  have hd_eq : st'.d r = |dRaw| := by
    rw [hst', hnext, hproj.2.1, Function.update_self]
  have hu_eq : st'.u r = (if dRaw < 0 then (-1 : ℝ) else 1) • Ucand i₀ := by
    rw [hst', hnext, hproj.2.2.1, Function.update_self]
  have hv_eq : st'.v r = Vcand j₀ := by
    rw [hst', hnext, hproj.2.2.2, Function.update_self]
  have hrank1_eq :
      |dRaw| • rankOneMatrix ((if dRaw < 0 then (-1 : ℝ) else 1) • Ucand i₀) (Vcand j₀) =
        dRaw • rankOneMatrix (Ucand i₀) (Vcand j₀) := by
    rw [rankOneMatrix_smul_left, smul_smul]
    congr 1
    split_ifs with hneg
    · rw [abs_of_neg hneg]; ring
    · rw [abs_of_nonneg (not_lt.1 hneg)]; ring
  refine ⟨?_, fun d i j hi hj ↦ ?_⟩
  · rw [hres_eq, hd_eq, hu_eq, hv_eq]
  · rw [hd_eq, hu_eq, hv_eq, hrank1_eq]
    exact hmin d i j (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)
      (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hj⟩)

end AlgorithmOptimality

/-! ### 2. Submatrix Lower Bounds `n_R(X)`, `p_R(X)` (`Eq. (6)`) & `Theorem 3` -/

section SpsvdBreakdown

/-- Submatrix `A_I : Matrix I (Fin p) ℝ` obtained by selecting the rows in `I : Finset (Fin n)`. -/
def submatrixRows {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (I : Finset (Fin n)) :
    Matrix I (Fin p) ℝ :=
  Matrix.of fun i j ↦ A i.1 j

/-- Definitional expansion of `submatrixRows`. -/
theorem submatrixRows_def {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (I : Finset (Fin n)) :
    submatrixRows A I = Matrix.of fun i j ↦ A i.1 j := (rfl)

/-- Entrywise evaluation of `submatrixRows`. -/
@[simp] theorem submatrixRows_apply {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ)
    (I : Finset (Fin n)) (i : I) (j : Fin p) :
    submatrixRows A I i j = A i.1 j := (rfl)

/-- Orthogonal projection matrix `Π_V ∈ Matrix (Fin d) (Fin d) ℝ` onto `V.toEuclideanᗮ`. -/
def orthProjMatrix {d R : ℕ} (V : TauCeti.finiteGrassmannian ℝ R d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (V.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))).ofLp i

/-- Definitional expansion of `orthProjMatrix`. -/
theorem orthProjMatrix_def {d R : ℕ} (V : TauCeti.finiteGrassmannian ℝ R d) :
    orthProjMatrix V =
      Matrix.of fun i j ↦
        (V.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))).ofLp i :=
  (rfl)

/-- `(orthProjMatrix V).toEuclideanLin` acts as `V.toEuclideanᗮ.starProjection`. -/
theorem toEuclideanLin_orthProjMatrix {d R : ℕ} (V : TauCeti.finiteGrassmannian ℝ R d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (orthProjMatrix V).toEuclideanLin x = V.toEuclideanᗮ.starProjection x := by
  have hx : x = ∑ j : Fin d, x.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hcol : ∀ j : Fin d,
      (orthProjMatrix V).toEuclideanLin (EuclideanSpace.single j (1 : ℝ)) =
        V.toEuclideanᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)) := by
    intro j; ext i
    simp [orthProjMatrix_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Pi.single_apply]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, hcol j]

/-- Projection matrix `Π_R(X) ∈ Matrix (Fin p) (Fin p) ℝ` onto `(V_R^{Sp}(X))ᗮ`. -/
def spsvdOrthProjMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) : Matrix (Fin p) (Fin p) ℝ :=
  orthProjMatrix (spsvdRightSubspace X R hRn hRp)

/-- Definitional expansion of `spsvdOrthProjMatrix`. -/
theorem spsvdOrthProjMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) :
    spsvdOrthProjMatrix X R hRn hRp = orthProjMatrix (spsvdRightSubspace X R hRn hRp) := (rfl)

/-- Lower bound `n_R(X) : ℕ∞` (`Eq. (6)`) on the row-wise breakdown point of `V_R^{Sp}(X)`:
`min_{1 ≤ k ≤ n} { k | inf_{|I| = n - k} (λ_R(X̃_I)² - λ_1(X̃_I Π_R)²) ≤ k }`. -/
def spsvdRowLowerBound {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 1 ≤ k ∧ k ≤ n ∧
    ∃ I : Finset (Fin n), I.card = n - k ∧
      (submatrixRows (rowNormalize X) I).singularValue (R - 1) ^ 2 -
        ((submatrixRows (rowNormalize X) I) * spsvdOrthProjMatrix X R hRn hRp).singularValue 0 ^ 2 ≤
          (k : ℝ)})

/-- Definitional expansion of `spsvdRowLowerBound`. -/
theorem spsvdRowLowerBound_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) :
    spsvdRowLowerBound X R hRn hRp =
      sInf ((Nat.cast : ℕ → ℕ∞) '' {k : ℕ | 1 ≤ k ∧ k ≤ n ∧
        ∃ I : Finset (Fin n), I.card = n - k ∧
          (submatrixRows (rowNormalize X) I).singularValue (R - 1) ^ 2 -
            ((submatrixRows (rowNormalize X) I) *
              spsvdOrthProjMatrix X R hRn hRp).singularValue 0 ^ 2 ≤ (k : ℝ)}) :=
  (rfl)

/-- Dual lower bound `p_R(X) := n_R(Xᵀ) : ℕ∞` on the column-wise breakdown point of
`U_R^{Sp}(X)`. -/
def spsvdColLowerBound {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) : ℕ∞ :=
  spsvdRowLowerBound Xᵀ R hRp hRn

/-- Definitional expansion of `spsvdColLowerBound`. -/
theorem spsvdColLowerBound_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (R : ℕ)
    (hRn : R ≤ n) (hRp : R ≤ p) :
    spsvdColLowerBound X R hRn hRp = spsvdRowLowerBound Xᵀ R hRp hRn := (rfl)

private lemma norm_sq_toEuclideanLin_eq_sum_rows {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖A.toEuclideanLin v‖ ^ 2 = ∑ i : Fin n, ⟪WithLp.toLp 2 (A i), v⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, PiLp.inner_apply]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]

private lemma norm_sq_toEuclideanLin_submatrixRows {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin p)) :
    ‖(submatrixRows A I).toEuclideanLin v‖ ^ 2 = ∑ i ∈ I, ⟪WithLp.toLp 2 (A i), v⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsum : (∑ i : I, ‖((submatrixRows A I).toEuclideanLin v).ofLp i‖ ^ 2) =
      ∑ i : I, ⟪WithLp.toLp 2 (A i.1), v⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, PiLp.inner_apply]
    simp [submatrixRows_def, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum]
  exact Finset.sum_coe_sort I (fun i ↦ ⟪WithLp.toLp 2 (A i), v⟫_ℝ ^ 2)

private lemma singularValue_submatrixRows_le {n p R : ℕ} (hR : 1 ≤ R) (hRp : R ≤ p)
    (A : Matrix (Fin n) (Fin p) ℝ) (I : Finset (Fin n)) :
    (submatrixRows A I).singularValue (R - 1) ≤ A.singularValue (R - 1) := by
  let AI := submatrixRows A I
  let EI : Matrix (Fin n) I ℝ := Matrix.of fun i r ↦ if i = r.1 then 1 else 0
  have hEI : EI.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ i : Fin n, EIᵀ r i * EI i s) =
        ∑ i : Fin n, if i = r.1 then (if i = s.1 then (1 : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.transpose_apply, EI, Matrix.of_apply]
      split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq' Finset.univ r.1, ite_eq_left (Finset.mem_univ _)]
    by_cases hrs : r = s
    · subst hrs; simp
    · have hval : r.1 ≠ s.1 := fun h ↦ hrs (Subtype.ext h)
      simp [hrs, hval]
  let B : Matrix (Fin n) (Fin p) ℝ := EI * AI
  have hsv_eq : AI.singularValue (R - 1) = B.singularValue (R - 1) :=
    (hEI.singularValue_mul_left AI (R - 1)).symm
  rw [hsv_eq]
  let WB : TauCeti.finiteGrassmannian ℝ R p := rightSingularSubspace B R hRp
  have hcfA := courantFischer_of_isRightSingularSubspace hR A
    (isRightSingularSubspace_rightSingularSubspace A R hRp)
  have hcfB := courantFischer_of_isRightSingularSubspace hR B
    (isRightSingularSubspace_rightSingularSubspace B R hRp)
  obtain ⟨w, hwWB, hw1, hwA⟩ := hcfA.2 WB
  have hwB : B.singularValue (R - 1) ≤ ‖B.toEuclideanLin w‖ := by
    simpa [hw1] using hcfB.1 w hwWB
  have hnorm_B : ‖B.toEuclideanLin w‖ = ‖AI.toEuclideanLin w‖ := by
    have hlin : B.toEuclideanLin w = EI.toEuclideanLin (AI.toEuclideanLin w) := by
      ext i
      exact (congrFun (Matrix.mulVec_mulVec w.ofLp EI AI) i).symm
    rw [hlin, hEI.norm_toEuclideanLin]
  have hnorm_le : ‖AI.toEuclideanLin w‖ ≤ ‖A.toEuclideanLin w‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq_toEuclideanLin_submatrixRows, norm_sq_toEuclideanLin_eq_sum_rows]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ ↦ sq_nonneg _
  exact hwB.trans (hnorm_B ▸ hnorm_le.trans hwA)

private lemma spsvdRowLowerBound_le_bpRow {n p R : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) (hRp : R ≤ p)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    spsvdRowLowerBound X R hRn hRp ≤
      bpRow (fun Y ↦ spsvdRightSubspace Y R hRn hRp) X := by
  let Vstat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R p :=
    fun Y ↦ spsvdRightSubspace Y R hRn hRp
  change spsvdRowLowerBound X R hRn hRp ≤ bpRow Vstat X
  by_cases htop : bpRow Vstat X = ⊤
  · rw [htop]; exact le_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
  rw [← hm]
  obtain ⟨⟨hm1, hmn, hbd_row⟩, _⟩ := (bpRow_eq_coe_iff_minimal Vstat X m).1 hm.symm
  rw [spsvdRowLowerBound_def]
  refine sInf_le (Set.mem_image_of_mem _ ⟨hm1, hmn, ?_⟩)
  let F : Finset (Finset (Fin n)) := Finset.univ.filter fun I : Finset (Fin n) ↦ I.card = n - m
  have hF_ne : F.Nonempty := by
    obtain ⟨I, _, hI⟩ := Finset.exists_subset_card_eq
      (by simp : n - m ≤ (Finset.univ : Finset (Fin n)).card)
    exact ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ I, hI⟩⟩
  let gapVal : Finset (Fin n) → ℝ := fun I ↦
    (submatrixRows (rowNormalize X) I).singularValue (R - 1) ^ 2 -
      ((submatrixRows (rowNormalize X) I) * spsvdOrthProjMatrix X R hRn hRp).singularValue 0 ^ 2
  by_contra hnot
  push Not at hnot
  have hmin_pos : ∀ I ∈ F, 0 < gapVal I - (m : ℝ) := fun I hI ↦
    sub_pos.2 (hnot I (Finset.mem_filter.1 hI).2)
  let η : ℝ := F.inf' hF_ne fun I ↦ gapVal I - (m : ℝ)
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hF_ne).2 hmin_pos
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hm1 hmn
  let ε : ℝ := min (1 / 2) (η / (6 * (n : ℝ)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt_eta : 3 * (n : ℝ) * ε < η := by
    have h1 : ε ≤ η / (6 * (n : ℝ)) := min_le_right _ _
    have h2 : 6 * (n : ℝ) * ε ≤ η := (le_div_iff₀' (by positivity)).1 h1
    have hpos_ne : 0 < (n : ℝ) * ε := by positivity
    linarith
  rw [breaksDownAtRows_iff_forall] at hbd_row
  obtain ⟨Z, hZ_row, hang_gt⟩ := hbd_row (ε / 2) (by positivity)
  have hcos_lt : Real.cos (ε / 2) < gapDist (Vstat Z) (Vstat X) := by
    have hlt_sin : Real.sin (Real.pi / 2 - ε / 2) < Real.sin (subspaceAngle (Vstat Z) (Vstat X)) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos, Real.two_le_pi])
        (subspaceAngle_le_pi_div_two _ _) hang_gt
    rwa [Real.sin_pi_div_two_sub, sin_subspaceAngle] at hlt_sin
  obtain ⟨vOrth, hvOrth_mem, hvOrth_norm, hvOrth_orth⟩ :=
    exists_unit_mem_norm_starProjection_orthogonal_eq_gapDist hR (Vstat Z) (Vstat X)
  have hproj_lt : ‖(Vstat X).toEuclidean.starProjection vOrth‖ < ε := by
    have hpy := (Vstat X).toEuclidean.norm_sq_eq_add_norm_sq_starProjection vOrth
    rw [hvOrth_norm, one_pow] at hpy
    have hsc := Real.sin_sq_add_cos_sq (ε / 2)
    have hcos_nonneg : 0 ≤ Real.cos (ε / 2) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos, Real.two_le_pi]⟩
    have hcos_sq : Real.cos (ε / 2) ^ 2 < ‖(Vstat X).toEuclideanᗮ.starProjection vOrth‖ ^ 2 := by
      rw [hvOrth_orth]
      exact pow_lt_pow_left₀ hcos_lt hcos_nonneg two_ne_zero
    have hsin_lt : Real.sin (ε / 2) < ε :=
      (Real.sin_le (by positivity)).trans_lt (by linarith)
    have hsin_sq : Real.sin (ε / 2) ^ 2 < ε ^ 2 :=
      pow_lt_pow_left₀ hsin_lt (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [Real.pi_pos, Real.two_le_pi])) two_ne_zero
    have hsq_lt : ‖(Vstat X).toEuclidean.starProjection vOrth‖ ^ 2 < ε ^ 2 := by linarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε_pos.le two_ne_zero).1 hsq_lt
  obtain ⟨Sbad, hSbad_card, hZ_clean⟩ := hZ_row
  have hgood_card : n - m ≤ (Finset.univ \ Sbad).card := by
    have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) Sbad
    rw [Finset.univ_inter, Finset.card_fin] at hsub
    omega
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hgood_card
  have hI_mem : I ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ I, hI_card⟩
  have hZ_row_I : ∀ i ∈ I,
      WithLp.toLp 2 ((rowNormalize Z) i) = WithLp.toLp 2 ((rowNormalize X) i) := by
    intro i hi
    have hnot : i ∉ Sbad := (Finset.mem_sdiff.1 (hI_sub hi)).2
    have hrow_eq : Z i = X i := funext fun j ↦ hZ_clean i hnot j
    rw [rowNormalize_row, rowNormalize_row, hrow_eq]
  have hupper : ‖(rowNormalize Z).toEuclideanLin vOrth‖ ^ 2 ≤
      (m : ℝ) + ((submatrixRows (rowNormalize X) I *
        spsvdOrthProjMatrix X R hRn hRp).singularValue 0) ^ 2 + 3 * (n : ℝ) * ε := by
    rw [norm_sq_toEuclideanLin_eq_sum_rows]
    have hsplit : (∑ i : Fin n, ⟪WithLp.toLp 2 ((rowNormalize Z) i), vOrth⟫_ℝ ^ 2) =
        (∑ i ∈ Finset.univ \ I, ⟪WithLp.toLp 2 ((rowNormalize Z) i), vOrth⟫_ℝ ^ 2) +
          ∑ i ∈ I, ⟪WithLp.toLp 2 ((rowNormalize Z) i), vOrth⟫_ℝ ^ 2 :=
      (Finset.sum_sdiff (Finset.subset_univ I)).symm
    have hbad_sum : (∑ i ∈ Finset.univ \ I, ⟪WithLp.toLp 2 ((rowNormalize Z) i), vOrth⟫_ℝ ^ 2) ≤
        (m : ℝ) := by
      have hcard_sdiff : (Finset.univ \ I).card = m := by
        have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) I
        rw [Finset.univ_inter, Finset.card_fin, hI_card] at hsub
        omega
      calc ∑ i ∈ Finset.univ \ I, ⟪WithLp.toLp 2 ((rowNormalize Z) i), vOrth⟫_ℝ ^ 2
          ≤ ∑ _i ∈ Finset.univ \ I, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : |⟪WithLp.toLp 2 ((rowNormalize Z) i), vOrth⟫_ℝ| ≤ 1 := by
              calc |⟪WithLp.toLp 2 ((rowNormalize Z) i), vOrth⟫_ℝ|
                  ≤ ‖WithLp.toLp 2 ((rowNormalize Z) i)‖ * ‖vOrth‖ := abs_real_inner_le_norm _ _
                _ ≤ 1 * 1 := mul_le_mul (norm_rowNormalize_row_le_one Z i) hvOrth_norm.le
                    (norm_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = (m : ℝ) := by simp [hcard_sdiff]
    let pOrth := (Vstat X).toEuclideanᗮ.starProjection vOrth
    let pIn := (Vstat X).toEuclidean.starProjection vOrth
    have hp_sum : pOrth + pIn = vOrth :=
      (add_comm pOrth pIn).trans
        (Submodule.starProjection_add_starProjection_orthogonal (K := (Vstat X).toEuclidean) vOrth)
    have hpOrth_norm : ‖pOrth‖ ≤ 1 :=
      (Submodule.norm_starProjection_apply_le _ vOrth).trans hvOrth_norm.le
    have hgood_sum : (∑ i ∈ I, ⟪WithLp.toLp 2 ((rowNormalize Z) i), vOrth⟫_ℝ ^ 2) ≤
        ((submatrixRows (rowNormalize X) I *
          spsvdOrthProjMatrix X R hRn hRp).singularValue 0) ^ 2 + 3 * (n : ℝ) * ε := by
      have hterm : ∀ i ∈ I, ⟪WithLp.toLp 2 ((rowNormalize Z) i), vOrth⟫_ℝ ^ 2 ≤
          ⟪WithLp.toLp 2 ((rowNormalize X) i), pOrth⟫_ℝ ^ 2 + 3 * ε := by
        intro i hi
        rw [hZ_row_I i hi, ← hp_sum, inner_add_right]
        set xi := WithLp.toLp 2 ((rowNormalize X) i)
        have hxi_norm : ‖xi‖ ≤ 1 := norm_rowNormalize_row_le_one X i
        have ha : |⟪xi, pOrth⟫_ℝ| ≤ 1 :=
          (abs_real_inner_le_norm xi pOrth).trans
            (mul_le_mul hxi_norm hpOrth_norm (norm_nonneg _) zero_le_one |>.trans_eq (one_mul 1))
        have hb : |⟪xi, pIn⟫_ℝ| ≤ ε :=
          (abs_real_inner_le_norm xi pIn).trans
            ((mul_le_of_le_one_left (norm_nonneg _) hxi_norm).trans hproj_lt.le)
        have hprod : ⟪xi, pOrth⟫_ℝ * ⟪xi, pIn⟫_ℝ ≤ ε := by
          calc ⟪xi, pOrth⟫_ℝ * ⟪xi, pIn⟫_ℝ
              ≤ |⟪xi, pOrth⟫_ℝ * ⟪xi, pIn⟫_ℝ| := le_abs_self _
            _ = |⟪xi, pOrth⟫_ℝ| * |⟪xi, pIn⟫_ℝ| := abs_mul _ _
            _ ≤ 1 * ε := mul_le_mul ha hb (abs_nonneg _) zero_le_one
            _ = ε := one_mul ε
        have hb_sq : ⟪xi, pIn⟫_ℝ ^ 2 ≤ ε := by
          have h1 : ⟪xi, pIn⟫_ℝ ^ 2 ≤ ε ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
          nlinarith
        nlinarith
      have hproj_op :
          (∑ i ∈ I, ⟪WithLp.toLp 2 ((rowNormalize X) i), pOrth⟫_ℝ ^ 2) ≤
            ((submatrixRows (rowNormalize X) I *
              spsvdOrthProjMatrix X R hRn hRp).singularValue 0) ^ 2 := by
        let M := submatrixRows (rowNormalize X) I * spsvdOrthProjMatrix X R hRn hRp
        have hlin : M.toEuclideanLin vOrth =
            (submatrixRows (rowNormalize X) I).toEuclideanLin pOrth := by
          ext i
          have h1 : (submatrixRows (rowNormalize X) I *
                spsvdOrthProjMatrix X R hRn hRp).toEuclideanLin vOrth =
              (submatrixRows (rowNormalize X) I).toEuclideanLin
                ((spsvdOrthProjMatrix X R hRn hRp).toEuclideanLin vOrth) := by
            ext k; exact (congrFun (Matrix.mulVec_mulVec vOrth.ofLp _ _) k).symm
          rw [h1, spsvdOrthProjMatrix_def, toEuclideanLin_orthProjMatrix]
        have hnorm_sq_eq : (∑ i ∈ I, ⟪WithLp.toLp 2 ((rowNormalize X) i), pOrth⟫_ℝ ^ 2) =
            ‖M.toEuclideanLin vOrth‖ ^ 2 := by
          rw [hlin, norm_sq_toEuclideanLin_submatrixRows]
        rw [hnorm_sq_eq]
        have hle_spec : ‖M.toEuclideanLin vOrth‖ ≤ M.singularValue 0 := by
          rw [Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_def]
          simpa [hvOrth_norm] using M.toEuclideanLin.toContinuousLinearMap.le_opNorm vOrth
        exact pow_le_pow_left₀ (norm_nonneg _) hle_spec 2
      calc ∑ i ∈ I, ⟪WithLp.toLp 2 ((rowNormalize Z) i), vOrth⟫_ℝ ^ 2
          ≤ ∑ i ∈ I, (⟪WithLp.toLp 2 ((rowNormalize X) i), pOrth⟫_ℝ ^ 2 + 3 * ε) :=
            Finset.sum_le_sum hterm
        _ = (∑ i ∈ I, ⟪WithLp.toLp 2 ((rowNormalize X) i), pOrth⟫_ℝ ^ 2) +
              (I.card : ℝ) * (3 * ε) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((submatrixRows (rowNormalize X) I *
              spsvdOrthProjMatrix X R hRn hRp).singularValue 0) ^ 2 +
              (n : ℝ) * (3 * ε) := by
            gcongr
            exact Nat.cast_le.2 ((Finset.card_le_univ I).trans (by simp))
        _ = ((submatrixRows (rowNormalize X) I *
              spsvdOrthProjMatrix X R hRn hRp).singularValue 0) ^ 2 + 3 * (n : ℝ) * ε := by ring
    linarith
  have hlower : (submatrixRows (rowNormalize X) I).singularValue (R - 1) ^ 2 ≤
      ‖(rowNormalize Z).toEuclideanLin vOrth‖ ^ 2 := by
    have hvOrth_right : vOrth ∈ (rightSingularSubspace (rowNormalize Z) R hRp).toEuclidean := by
      rwa [← spsvdRightSubspace_eq_rightSingularSubspace_rowNormalize Z R hRn hRp]
    have hcf := courantFischer_of_isRightSingularSubspace hR (rowNormalize Z)
      (isRightSingularSubspace_rightSingularSubspace (rowNormalize Z) R hRp)
    have hsvZ :
        (rowNormalize Z).singularValue (R - 1) ≤ ‖(rowNormalize Z).toEuclideanLin vOrth‖ := by
      simpa [hvOrth_norm] using hcf.1 vOrth hvOrth_right
    have hsv_sub : (submatrixRows (rowNormalize X) I).singularValue (R - 1) ≤
        (rowNormalize Z).singularValue (R - 1) := by
      have hsub_eq : submatrixRows (rowNormalize X) I = submatrixRows (rowNormalize Z) I := by
        ext i j
        simp only [submatrixRows_apply]
        exact congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp j) (hZ_row_I i.1 i.2).symm
      rw [hsub_eq]
      exact singularValue_submatrixRows_le hR hRp (rowNormalize Z) I
    exact pow_le_pow_left₀ (Matrix.singularValue_nonneg _ _) (hsv_sub.trans hsvZ) 2
  have hη_le : η ≤ gapVal I - (m : ℝ) := Finset.inf'_le _ hI_mem
  dsimp only [gapVal] at hη_le
  linarith

private lemma pi_div_two_sub_lt_arcsin_sqrt_one_sub {ε : ℝ} (hε : 0 < ε) :
    let δ : ℝ := min (1 / 2) ((Real.sin (min (Real.pi / 4) (ε / 2))) ^ 2 / 4)
    Real.pi / 2 - ε < Real.arcsin (√(1 - 2 * δ)) := by
  intro δ
  set α : ℝ := min (Real.pi / 4) (ε / 2)
  have hα_pos : 0 < α := lt_min (by positivity) (by positivity)
  have hα_le : α ≤ Real.pi / 4 := min_le_left _ _
  have hα_lt_pi : α < Real.pi := hα_le.trans_lt (by linarith [Real.pi_pos])
  have hα_le_half_pi : α ≤ Real.pi / 2 := hα_le.trans (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt_pi
  have hsin_sq : Real.sin α ^ 2 ≤ 1 / 2 := by
    have h1 : Real.sin α ≤ Real.sin (Real.pi / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [Real.pi_pos]) hα_le
    rw [Real.sin_pi_div_four] at h1
    have h2 : Real.sin α ^ 2 ≤ (√2 / 2) ^ 2 := pow_le_pow_left₀ hsin_pos.le h1 2
    have hsq2 : (√2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hδ_le2 : δ ≤ Real.sin α ^ 2 / 4 := min_le_right _ _
  have hcos_nonneg : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα_le_half_pi⟩
  have h12δ : Real.cos α ≤ √(1 - 2 * δ) := by
    rw [Real.le_sqrt hcos_nonneg (by linarith)]
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith
  have harcsin_ge : Real.pi / 2 - α ≤ Real.arcsin (√(1 - 2 * δ)) := by
    have hle := Real.arcsin_le_arcsin h12δ
    rwa [← Real.sin_pi_div_two_sub,
      Real.arcsin_sin (by linarith) (by linarith)] at hle
  have hα_le_eps : α ≤ ε / 2 := min_le_right _ _
  linarith

private lemma spsvd_rightSubspace_bpCol_le {n p R : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) (hRp : R < p)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    bpCol (fun Y ↦ spsvdRightSubspace Y R hRn (Nat.le_of_lt hRp)) X ≤ ((R + 1 : ℕ) : ℕ∞) := by
  let Vstat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R p :=
    fun Y ↦ spsvdRightSubspace Y R hRn (Nat.le_of_lt hRp)
  change bpCol Vstat X ≤ ((R + 1 : ℕ) : ℕ∞)
  have hRp' : R ≤ p := Nat.le_of_lt hRp
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hR hRn
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le hR hRp'
  obtain ⟨w, hw_norm, hw_orth, hsupp_le⟩ :=
    exists_unit_supported_orthogonal_of_finrank_lt hRp (Vstat X)
  let S : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ w.ofLp j ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hw0 : w = 0 := by
      ext j; by_contra hj
      exact Finset.notMem_empty j (hemp ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
    rw [hw0, norm_zero] at hw_norm
    norm_num at hw_norm
  have hS_pos : 1 ≤ S.card := Finset.card_pos.2 hS_ne
  have hS_le_p : S.card ≤ p := (Finset.card_le_univ S).trans (by simp)
  let rVec : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦
    WithLp.toLp 2 fun j ↦ if j ∈ S then 0 else X i j
  have hr_orth : ∀ i : Fin n, ⟪w, rVec i⟫_ℝ = 0 := fun i ↦ by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · simp [rVec, hj]
    · have hw0 : w.ofLp j = 0 := by
        by_contra hne; exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
      simp [hw0]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn_pos
  let Rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ ‖rVec i‖
  have hRmax_nonneg : 0 ≤ Rmax :=
    (norm_nonneg _).trans
      (Finset.le_sup' (f := fun i : Fin n ↦ ‖rVec i‖) (Finset.mem_univ ⟨0, hn_pos⟩))
  have hbd_col : BreaksDownAtCols Vstat X S.card := by
    rw [breaksDownAtCols_iff_forall]
    intro ε hε
    let δ : ℝ := min (1 / 2) ((Real.sin (min (Real.pi / 4) (ε / 2))) ^ 2 / 4)
    have hsin_pos : 0 < Real.sin (min (Real.pi / 4) (ε / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (lt_min (by positivity) (by positivity))
        ((min_le_left _ _).trans_lt (by linarith [Real.pi_pos]))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_le_one : δ ≤ 1 := hδ_le_half.trans (by norm_num)
    let B : ℝ := 4 * (Rmax ^ 2 + Rmax) + 1
    let c : ℝ := B / δ
    have hc_pos : 0 < c := by positivity
    let Z : Matrix (Fin n) (Fin p) ℝ :=
      Matrix.of fun i j ↦ if j ∈ S then c * w.ofLp j else X i j
    have hZ_col : ColCorrupted X Z S.card := by
      refine ⟨S, le_rfl, fun i j hj ↦ ?_⟩
      simp [Z, hj]
    have hrow_eq : ∀ i : Fin n, WithLp.toLp 2 (Z i) = c • w + rVec i := fun i ↦ by
      ext j
      change (if j ∈ S then c * w.ofLp j else X i j) =
        c * w.ofLp j + (if j ∈ S then 0 else X i j)
      by_cases hj : j ∈ S
      · simp [hj]
      · have hw0 : w.ofLp j = 0 := by
          by_contra hne; exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hne⟩)
        simp [hj, hw0]
    have hrow_diff : ∀ i : Fin n,
        ‖WithLp.toLp 2 ((rowNormalize Z) i) - w‖ ≤ (Rmax ^ 2 + Rmax) / c := by
      intro i
      have hzi : WithLp.toLp 2 (Z i) = c • w + rVec i := hrow_eq i
      have hpy : ‖c • w + rVec i‖ ^ 2 = c ^ 2 + ‖rVec i‖ ^ 2 := by
        have hr_orth' : ⟪rVec i, w⟫_ℝ = 0 := by rw [real_inner_comm, hr_orth i]
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hr_orth i, hr_orth', real_inner_self_eq_norm_sq, hw_norm]
        ring
      have hnorm_ge_c : c ≤ ‖c • w + rVec i‖ := by
        refine (sq_le_sq₀ hc_pos.le (norm_nonneg _)).1 ?_
        rw [hpy]; nlinarith [sq_nonneg ‖rVec i‖]
      have hnorm_pos : 0 < ‖c • w + rVec i‖ := hc_pos.trans_le hnorm_ge_c
      have hzi_ne : c • w + rVec i ≠ 0 := norm_pos_iff.1 hnorm_pos
      have hnorm_sub : ‖c • w + rVec i‖ - c ≤ Rmax ^ 2 / c := by
        have hr_le : ‖rVec i‖ ≤ Rmax :=
          Finset.le_sup' (f := fun k : Fin n ↦ ‖rVec k‖) (Finset.mem_univ i)
        have hdiff_mul : (‖c • w + rVec i‖ - c) * (‖c • w + rVec i‖ + c) = ‖rVec i‖ ^ 2 := by
          nlinarith [hpy]
        have hsum_ge : c ≤ ‖c • w + rVec i‖ + c := by linarith
        have h1 : (‖c • w + rVec i‖ - c) * c ≤ Rmax ^ 2 := by
          calc (‖c • w + rVec i‖ - c) * c
              ≤ (‖c • w + rVec i‖ - c) * (‖c • w + rVec i‖ + c) :=
                mul_le_mul_of_nonneg_left hsum_ge (by linarith)
            _ = ‖rVec i‖ ^ 2 := hdiff_mul
            _ ≤ Rmax ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr_le 2
        exact (le_div_iff₀ hc_pos).2 h1
      have hvec_id : WithLp.toLp 2 ((rowNormalize Z) i) - w =
          ((c - ‖c • w + rVec i‖) / ‖c • w + rVec i‖) • w +
            (‖c • w + rVec i‖⁻¹) • rVec i := by
        rw [rowNormalize_row, hzi, normalizeVec_def, smul_add, smul_smul, sub_div,
          div_self hnorm_pos.ne']
        module
      rw [hvec_id]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hw_norm, mul_one,
        abs_div, abs_of_pos hnorm_pos, abs_of_pos (inv_pos.2 hnorm_pos),
        abs_of_nonpos (by linarith), neg_sub]
      have hterm1 : (‖c • w + rVec i‖ - c) / ‖c • w + rVec i‖ ≤ Rmax ^ 2 / c ^ 2 := by
        calc (‖c • w + rVec i‖ - c) / ‖c • w + rVec i‖
            ≤ (‖c • w + rVec i‖ - c) / c :=
              div_le_div_of_nonneg_left (by linarith) hc_pos hnorm_ge_c
          _ ≤ (Rmax ^ 2 / c) / c := div_le_div_of_nonneg_right hnorm_sub hc_pos.le
          _ = Rmax ^ 2 / c ^ 2 := by rw [div_div, ← sq]
      have hterm2 : ‖c • w + rVec i‖⁻¹ * ‖rVec i‖ ≤ Rmax / c := by
        rw [inv_mul_eq_div]
        have hr_le : ‖rVec i‖ ≤ Rmax :=
          Finset.le_sup' (f := fun k : Fin n ↦ ‖rVec k‖) (Finset.mem_univ i)
        calc ‖rVec i‖ / ‖c • w + rVec i‖
            ≤ Rmax / ‖c • w + rVec i‖ := div_le_div_of_nonneg_right hr_le hnorm_pos.le
          _ ≤ Rmax / c := div_le_div_of_nonneg_left hRmax_nonneg hc_pos hnorm_ge_c
      have hc_ge1 : 1 ≤ c := by
        have hB1 : 1 ≤ B := by dsimp [B]; nlinarith [sq_nonneg Rmax]
        have hδ1 : δ ≤ 1 := hδ_le_one
        exact (one_le_div hδ_pos).2 (hδ1.trans hB1)
      have hterm1' : Rmax ^ 2 / c ^ 2 ≤ Rmax ^ 2 / c :=
        div_le_div_of_nonneg_left (sq_nonneg _) hc_pos (by nlinarith)
      linarith [show Rmax ^ 2 / c + Rmax / c = (Rmax ^ 2 + Rmax) / c by ring]
    let j0 : Fin p := ⟨0, hp_pos⟩
    let v₁ : EuclideanSpace ℝ (Fin p) := rightSingularVec (rowNormalize Z) j0
    have hv₁_norm : ‖v₁‖ = 1 := norm_rightSingularVec (rowNormalize Z) j0
    have hquad_bound : ∀ x : EuclideanSpace ℝ (Fin p), ‖x‖ = 1 →
        |(1 / (n : ℝ)) * ‖(rowNormalize Z).toEuclideanLin x‖ ^ 2 - ⟪w, x⟫_ℝ ^ 2| ≤
          2 * ((Rmax ^ 2 + Rmax) / c) := by
      intro x hx1
      rw [norm_sq_toEuclideanLin_eq_sum_rows]
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn_pos).ne'
      have hrew : (1 / (n : ℝ)) * (∑ i : Fin n, ⟪WithLp.toLp 2 ((rowNormalize Z) i), x⟫_ℝ ^ 2) -
          ⟪w, x⟫_ℝ ^ 2 =
          (1 / (n : ℝ)) * ∑ i : Fin n,
            (⟪WithLp.toLp 2 ((rowNormalize Z) i), x⟫_ℝ ^ 2 - ⟪w, x⟫_ℝ ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub]
        congr 1
        field_simp [hn_ne]
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      have hterm : ∀ i : Fin n,
          |⟪WithLp.toLp 2 ((rowNormalize Z) i), x⟫_ℝ ^ 2 - ⟪w, x⟫_ℝ ^ 2| ≤
            2 * ((Rmax ^ 2 + Rmax) / c) := by
        intro i
        set zi := WithLp.toLp 2 ((rowNormalize Z) i)
        have hfac : ⟪zi, x⟫_ℝ ^ 2 - ⟪w, x⟫_ℝ ^ 2 = ⟪zi - w, x⟫_ℝ * (⟪zi, x⟫_ℝ + ⟪w, x⟫_ℝ) := by
          rw [inner_sub_left]; ring
        rw [hfac, abs_mul]
        have h1 : |⟪zi - w, x⟫_ℝ| ≤ (Rmax ^ 2 + Rmax) / c :=
          (abs_real_inner_le_norm _ _).trans
            (by simpa [hx1] using hrow_diff i)
        have h2 : |⟪zi, x⟫_ℝ + ⟪w, x⟫_ℝ| ≤ 2 := by
          have ha : |⟪zi, x⟫_ℝ| ≤ 1 :=
            (abs_real_inner_le_norm _ _).trans
              (by simpa [hx1] using norm_rowNormalize_row_le_one Z i)
          have hb : |⟪w, x⟫_ℝ| ≤ 1 :=
            (abs_real_inner_le_norm _ _).trans (by simp [hw_norm, hx1])
          exact (abs_add_le _ _).trans (by linarith)
        exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      calc (1 / (n : ℝ)) * ∑ i : Fin n,
              |⟪WithLp.toLp 2 ((rowNormalize Z) i), x⟫_ℝ ^ 2 - ⟪w, x⟫_ℝ ^ 2|
          ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (2 * ((Rmax ^ 2 + Rmax) / c)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (by positivity)
        _ = 2 * ((Rmax ^ 2 + Rmax) / c) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_ne]
    have hclose : 1 - δ ≤ |⟪v₁, w⟫_ℝ| := by
      have hw_quad := (abs_le.1 (hquad_bound w hw_norm)).1
      have hv_quad := (abs_le.1 (hquad_bound v₁ hv₁_norm)).2
      have hww : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
      have hsv_max : ‖(rowNormalize Z).toEuclideanLin w‖ ^ 2 ≤
          ‖(rowNormalize Z).toEuclideanLin v₁‖ ^ 2 := by
        have h1 : ‖(rowNormalize Z).toEuclideanLin w‖ ≤ (rowNormalize Z).singularValue 0 := by
          rw [Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_def]
          simpa [hw_norm] using (rowNormalize Z).toEuclideanLin.toContinuousLinearMap.le_opNorm w
        have h2 : ‖(rowNormalize Z).toEuclideanLin v₁‖ = (rowNormalize Z).singularValue 0 := by
          simpa [v₁, j0] using norm_toEuclideanLin_rightSingularVec (rowNormalize Z) j0
        rw [h2]
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hscaled : (1 / (n : ℝ)) * ‖(rowNormalize Z).toEuclideanLin w‖ ^ 2 ≤
          (1 / (n : ℝ)) * ‖(rowNormalize Z).toEuclideanLin v₁‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsv_max (by positivity)
      have h4bound : 4 * ((Rmax ^ 2 + Rmax) / c) ≤ δ := by
        have hc_mul : c * δ = 4 * (Rmax ^ 2 + Rmax) + 1 := div_mul_cancel₀ _ hδ_pos.ne'
        have h1 : 4 * (Rmax ^ 2 + Rmax) ≤ c * δ := by linarith
        calc 4 * ((Rmax ^ 2 + Rmax) / c)
            = (4 * (Rmax ^ 2 + Rmax)) / c := by ring
          _ ≤ (c * δ) / c := div_le_div_of_nonneg_right h1 hc_pos.le
          _ = δ := mul_div_cancel_left₀ _ hc_pos.ne'
      have hsq_ge : 1 - δ ≤ ⟪w, v₁⟫_ℝ ^ 2 := by rw [hww, one_pow] at hw_quad; linarith
      have habs_le1 : |⟪v₁, w⟫_ℝ| ≤ 1 :=
        (abs_real_inner_le_norm v₁ w).trans (by simp [hv₁_norm, hw_norm])
      rw [real_inner_comm v₁ w, ← sq_abs] at hsq_ge
      nlinarith [abs_nonneg ⟪v₁, w⟫_ℝ, habs_le1]
    have hv₁_mem : v₁ ∈ (Vstat Z).toEuclidean := by
      dsimp only [Vstat]
      rw [spsvdRightSubspace_eq_rightSingularSubspace_rowNormalize,
        toEuclidean_rightSingularSubspace]
      exact Submodule.subset_span ⟨⟨0, hR⟩, rfl⟩
    have hang_ge := subspaceAngle_ge_arcsin_sqrt_one_sub_of_unit_orthogonal_close
      (Vstat X) (Vstat Z) hw_norm hw_orth hv₁_norm hv₁_mem hδ_le_half hclose
    have hang_gt : Real.pi / 2 - ε < subspaceAngle (Vstat Z) (Vstat X) := by
      rw [subspaceAngle_comm]
      exact (pi_div_two_sub_lt_arcsin_sqrt_one_sub hε).trans_le hang_ge
    exact ⟨Z, hZ_col, hang_gt⟩
  have hbp_le_S : bpCol Vstat X ≤ (S.card : ℕ∞) :=
    sInf_le (Set.mem_image_of_mem _ ⟨hS_pos, hS_le_p, hbd_col⟩)
  exact hbp_le_S.trans (Nat.cast_le.2 hsupp_le)

/-- **Theorem 3 (ii) (`\label{thm:bd_sph}`)**: for any `n × p` real matrix `X` and `1 ≤ R ≤ n`,
`R < p`, the SpSVD right singular subspace `V_R^{Sp}(X)` satisfies:
1. `bp_{row}(V_R^{Sp}; X) ≥ n_R(X)`,
2. `bp_{col}(V_R^{Sp}; X) ≤ R + 1` (and `1 ≤ colBreakdownPoint ≤ R + 1`),
3. For every `(k, l) ∈ BP(V_R^{Sp}; X)`, `(n_R(X), 1) ⪯ (k, l)` (i.e., `n_R(X) ≤ (k : ℕ∞)` and
   `1 ≤ l`). -/
theorem spsvd_rightSubspace_breakdown {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {R : ℕ} (hR : 1 ≤ R) (hRn : R ≤ n) (hRp : R < p) :
    let Vstat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R p :=
      fun Y ↦ spsvdRightSubspace Y R hRn (Nat.le_of_lt hRp)
    spsvdRowLowerBound X R hRn (Nat.le_of_lt hRp) ≤ bpRow Vstat X ∧
      bpCol Vstat X ≤ ((R + 1 : ℕ) : ℕ∞) ∧
      1 ≤ colBreakdownPoint Vstat X ∧
      colBreakdownPoint Vstat X ≤ R + 1 ∧
      ∀ q ∈ blockBreakdownPoints Vstat X,
        spsvdRowLowerBound X R hRn (Nat.le_of_lt hRp) ≤ (q.1 : ℕ∞) ∧ 1 ≤ q.2 := by
  intro Vstat
  have hrow_ge := spsvdRowLowerBound_le_bpRow hR hRn (Nat.le_of_lt hRp) X
  have hcol_le := spsvd_rightSubspace_bpCol_le hR hRn hRp X
  have hcol_nat_pos : 1 ≤ colBreakdownPoint Vstat X := by
    rw [colBreakdownPoint_def]
    by_cases htop : bpCol Vstat X = ⊤
    · rw [htop] at hcol_le; exact absurd hcol_le (by simp)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hm, ENat.toNat_natCast]
      exact ((bpCol_eq_coe_iff_minimal Vstat X m).1 hm.symm).1.1
  have hcol_nat_le : colBreakdownPoint Vstat X ≤ R + 1 := by
    rw [colBreakdownPoint_def]
    by_cases htop : bpCol Vstat X = ⊤
    · rw [htop] at hcol_le; exact absurd hcol_le (by simp)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hm, ENat.toNat_natCast]
      exact Nat.cast_le.1 (hm ▸ hcol_le)
  refine ⟨hrow_ge, hcol_le, hcol_nat_pos, hcol_nat_le, fun q hq ↦ ?_⟩
  rcases hq with ⟨⟨hq1, hqn, hq2, hq2p⟩, hup, _⟩
  have hrow_q : BreaksDownAtRows Vstat X q.1 :=
    (breaksDownAtRows_iff_block Vstat X q.1).2
      (breaksDownAtBlock_mono le_rfl hq2p (hup q.1 q.2 le_rfl le_rfl))
  have hbp_le_q1 : bpRow Vstat X ≤ (q.1 : ℕ∞) :=
    sInf_le (Set.mem_image_of_mem _ ⟨hq1, hqn, hrow_q⟩)
  exact ⟨hrow_ge.trans hbp_le_q1, hq2⟩

/-- **Theorem 3 (i) (`\label{thm:bd_sph}`)**: for any `n × p` real matrix `X` and `1 ≤ R < n`,
`R ≤ p`, the SpSVD left singular subspace `U_R^{Sp}(X)` satisfies:
1. `bp_{row}(U_R^{Sp}; X) ≤ R + 1` (and `1 ≤ rowBreakdownPoint ≤ R + 1`),
2. `bp_{col}(U_R^{Sp}; X) ≥ p_R(X)`,
3. For every `(k, l) ∈ BP(U_R^{Sp}; X)`, `(1, p_R(X)) ⪯ (k, l)` (i.e., `1 ≤ k` and
   `p_R(X) ≤ (l : ℕ∞)`). -/
theorem spsvd_leftSubspace_breakdown {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {R : ℕ} (hR : 1 ≤ R) (hRn : R < n) (hRp : R ≤ p) :
    let Ustat : Matrix (Fin n) (Fin p) ℝ → TauCeti.finiteGrassmannian ℝ R n :=
      fun Y ↦ spsvdLeftSubspace Y R (Nat.le_of_lt hRn) hRp
    bpRow Ustat X ≤ ((R + 1 : ℕ) : ℕ∞) ∧
      spsvdColLowerBound X R (Nat.le_of_lt hRn) hRp ≤ bpCol Ustat X ∧
      1 ≤ rowBreakdownPoint Ustat X ∧
      rowBreakdownPoint Ustat X ≤ R + 1 ∧
      ∀ q ∈ blockBreakdownPoints Ustat X,
        1 ≤ q.1 ∧ spsvdColLowerBound X R (Nat.le_of_lt hRn) hRp ≤ (q.2 : ℕ∞) := by
  intro Ustat
  let VstatT : Matrix (Fin p) (Fin n) ℝ → TauCeti.finiteGrassmannian ℝ R n :=
    fun Y ↦ spsvdRightSubspace Y R hRp (Nat.le_of_lt hRn)
  have hdual : ∀ Y : Matrix (Fin n) (Fin p) ℝ, VstatT Yᵀ = Ustat Y := fun Y ↦
    (spsvdLeftSubspace_eq_spsvdRightSubspace_transpose Y R (Nat.le_of_lt hRn) hRp).symm
  obtain ⟨hrow_ge, hcol_le, hcol_nat_pos, hcol_nat_le, hbp_all⟩ :=
    spsvd_rightSubspace_breakdown Xᵀ hR hRp hRn
  refine ⟨?_, ?_, ?_, ?_, fun q hq ↦ ?_⟩
  · rw [← bpCol_transpose hdual X]; exact hcol_le
  · rw [spsvdColLowerBound_def, ← bpRow_transpose hdual X]; exact hrow_ge
  · rw [rowBreakdownPoint_def, ← bpCol_transpose hdual X]; exact hcol_nat_pos
  · rw [rowBreakdownPoint_def, ← bpCol_transpose hdual X]; exact hcol_nat_le
  · have hqT : (q.2, q.1) ∈ blockBreakdownPoints VstatT Xᵀ :=
      (mem_blockBreakdownPoints_transpose hdual X q.1 q.2).2 hq
    rcases hq with ⟨⟨hq1, _⟩, _⟩
    exact ⟨hq1, (hbp_all (q.2, q.1) hqT).1⟩

end SpsvdBreakdown

/-! ### 3. Concrete Higher-Breakdown Witness (`4 × 2` Matrix) -/

section HigherBreakdownWitness

/-- Concrete `4 × 2` clean data matrix whose rows all align with the first coordinate vector
`(1, 0)ᵀ`, giving `n_1(X) ≥ 2` and `bp_{row}(V_1^{Sp}; X) ≥ 2` (strictly outperforming standard
SVD and ELSVD, whose row-wise breakdown point for `V_1` is `1`). -/
def cleanAxisMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- On `cleanAxisMatrix`, `spsvdRightSubspace cleanAxisMatrix 1` equals `ofUnitVec e₀`. -/
theorem spsvdRightSubspace_cleanAxisMatrix :
    spsvdRightSubspace cleanAxisMatrix 1 (by decide) (by decide) =
      ofUnitVec (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (by rw [EuclideanSpace.norm_eq]; simp) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0]
  have hnorm_e0 : normalizeVec e0 = e0 := by
    rw [normalizeVec_def, he0_norm, inv_one, one_smul]
  have hrow_eq : rowNormalize cleanAxisMatrix = cleanAxisMatrix := by
    ext i j
    rw [rowNormalize_apply]
    have hri : WithLp.toLp 2 (cleanAxisMatrix i) = e0 := by
      ext k; simp [cleanAxisMatrix, e0, PiLp.single_apply]
    rw [hri, hnorm_e0]
    simp [cleanAxisMatrix, e0, PiLp.single_apply]
  let V := spsvdRightSubspace cleanAxisMatrix 1 (by decide) (by decide)
  have hV_right : isRightSingularSubspace (rowNormalize cleanAxisMatrix) V := by
    dsimp only [V]
    rw [spsvdRightSubspace_eq_rightSingularSubspace_rowNormalize]
    exact isRightSingularSubspace_rightSingularSubspace _ 1 (by decide)
  rw [hrow_eq] at hV_right
  have hsv0_ge : (2 : ℝ) ≤ cleanAxisMatrix.singularValue 0 := by
    have h1 : ‖cleanAxisMatrix.toEuclideanLin e0‖ ≤ cleanAxisMatrix.singularValue 0 := by
      rw [Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_def]
      simpa [he0_norm] using cleanAxisMatrix.toEuclideanLin.toContinuousLinearMap.le_opNorm e0
    have hsq : ‖cleanAxisMatrix.toEuclideanLin e0‖ ^ 2 = 4 := by
      rw [norm_sq_toEuclideanLin_eq_sum_rows]
      have hterm : ∀ i : Fin 4, ⟪WithLp.toLp 2 (cleanAxisMatrix i), e0⟫_ℝ ^ 2 = 1 := fun i ↦ by
        simp [cleanAxisMatrix, e0, PiLp.inner_apply, PiLp.single_apply]
      simp [hterm]
    have hnorm2 : ‖cleanAxisMatrix.toEuclideanLin e0‖ = 2 := by
      nlinarith [norm_nonneg (cleanAxisMatrix.toEuclideanLin e0)]
    linarith
  have hmem_span :
      ∀ y ∈ V.toEuclidean, y ∈ Submodule.span ℝ ({e0} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro y hy
    have hcf := (courantFischer_of_isRightSingularSubspace le_rfl cleanAxisMatrix hV_right).1 y hy
    have hcf_sq : cleanAxisMatrix.singularValue 0 ^ 2 * ‖y‖ ^ 2 ≤
        ‖cleanAxisMatrix.toEuclideanLin y‖ ^ 2 := by
      simpa [mul_pow] using
        pow_le_pow_left₀ (mul_nonneg (Matrix.singularValue_nonneg _ _) (norm_nonneg y)) hcf 2
    have hny : ‖y‖ ^ 2 = y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hAy : ‖cleanAxisMatrix.toEuclideanLin y‖ ^ 2 = 4 * y.ofLp 0 ^ 2 := by
      rw [norm_sq_toEuclideanLin_eq_sum_rows]
      have hterm : ∀ i : Fin 4, ⟪WithLp.toLp 2 (cleanAxisMatrix i), y⟫_ℝ ^ 2 = y.ofLp 0 ^ 2 := by
        intro i
        simp [cleanAxisMatrix, PiLp.inner_apply]
      simp [hterm]
    have h4le : 4 * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) ≤ 4 * y.ofLp 0 ^ 2 := by
      have hsv_sq : (4 : ℝ) ≤ cleanAxisMatrix.singularValue 0 ^ 2 := by nlinarith
      have hmul : 4 * ‖y‖ ^ 2 ≤ cleanAxisMatrix.singularValue 0 ^ 2 * ‖y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsv_sq (sq_nonneg _)
      linarith
    have hy1 : y.ofLp 1 = 0 := by nlinarith [sq_nonneg (y.ofLp 1)]
    rw [Submodule.mem_span_singleton]
    refine ⟨y.ofLp 0, ?_⟩
    ext k
    fin_cases k
    · simp [e0]
    · simp [e0, hy1]
  apply toEuclidean_injective
  rw [toEuclidean_ofUnitVec]
  refine Submodule.eq_of_le_of_finrank_eq hmem_span ?_
  rw [finrank_toEuclidean V, finrank_span_singleton (norm_pos_iff.1 (by rw [he0_norm]; norm_num))]

/-- **Higher-breakdown witness (`4 × 2` matrix)**: for `cleanAxisMatrix`, `n_1(X) ≥ 2` and
`bp_{row}(V_1^{Sp}; X) ≥ 2`, strictly exceeding the row-wise breakdown point `1` of standard SVD
and ELSVD (`Proposition 1` & `Theorem 2`). -/
theorem spsvd_higher_breakdown_witness :
    let Vstat : Matrix (Fin 4) (Fin 2) ℝ → TauCeti.finiteGrassmannian ℝ 1 2 :=
      fun Y ↦ spsvdRightSubspace Y 1 (by decide) (by decide)
    (2 : ℕ∞) ≤ spsvdRowLowerBound cleanAxisMatrix 1 (by decide) (by decide) ∧
      (2 : ℕ∞) ≤ bpRow Vstat cleanAxisMatrix := by
  intro Vstat
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e0]
  have hnorm_e0 : normalizeVec e0 = e0 := by
    rw [normalizeVec_def, he0_norm, inv_one, one_smul]
  have hrow_eq : rowNormalize cleanAxisMatrix = cleanAxisMatrix := by
    ext i j
    rw [rowNormalize_apply]
    have hri : WithLp.toLp 2 (cleanAxisMatrix i) = e0 := by
      ext k; simp [cleanAxisMatrix, e0, PiLp.single_apply]
    rw [hri, hnorm_e0]
    simp [cleanAxisMatrix, e0, PiLp.single_apply]
  have hproj_zero : ∀ I : Finset (Fin 4),
      submatrixRows (rowNormalize cleanAxisMatrix) I *
        spsvdOrthProjMatrix cleanAxisMatrix 1 (by decide) (by decide) = 0 := by
    intro I
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h0_eq : (spsvdOrthProjMatrix cleanAxisMatrix 1 (by decide) (by decide)) 0 j = 0 := by
      simp only [spsvdOrthProjMatrix_def, orthProjMatrix_def, Matrix.of_apply,
        spsvdRightSubspace_cleanAxisMatrix, toEuclidean_ofUnitVec]
      let S0 := Submodule.span ℝ ({e0} : Set (EuclideanSpace ℝ (Fin 2)))
      have hproj_mem : S0ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ)) ∈ S0ᗮ :=
        Submodule.starProjection_apply_mem S0ᗮ _
      have hinner0 : ⟪e0, S0ᗮ.starProjection (EuclideanSpace.single j (1 : ℝ))⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal S0 _).1 hproj_mem e0
          (Submodule.subset_span (Set.mem_singleton e0))
      simpa [S0, e0, PiLp.inner_apply, PiLp.single_apply] using hinner0
    rw [submatrixRows_apply, submatrixRows_apply, hrow_eq, h0_eq]
    simp [cleanAxisMatrix]
  have hn1_ge : (2 : ℕ∞) ≤ spsvdRowLowerBound cleanAxisMatrix 1 (by decide) (by decide) := by
    rw [spsvdRowLowerBound_def]
    refine le_sInf ?_
    rintro x ⟨k, ⟨hk1, hk4, I, hI_card, hbound⟩, rfl⟩
    change ((2 : ℕ) : ℕ∞) ≤ (k : ℕ∞)
    rw [Nat.cast_le]
    by_contra hlt
    have hk1_eq : k = 1 := by omega
    subst hk1_eq
    have hI3 : I.card = 3 := by omega
    rw [hproj_zero I, Matrix.singularValue_zero] at hbound
    simp only [Nat.sub_self, zero_pow two_ne_zero, sub_zero, Nat.cast_one] at hbound
    have hsv_ge :
        (3 : ℝ) ≤ (submatrixRows (rowNormalize cleanAxisMatrix) I).singularValue 0 ^ 2 := by
      let AI := submatrixRows (rowNormalize cleanAxisMatrix) I
      have hle_op : ‖AI.toEuclideanLin e0‖ ≤ AI.singularValue 0 := by
        rw [Matrix.singularValue_zero_eq_spectralNorm, Matrix.spectralNorm_def]
        simpa [he0_norm] using AI.toEuclideanLin.toContinuousLinearMap.le_opNorm e0
      have hnorm_sq : ‖AI.toEuclideanLin e0‖ ^ 2 = 3 := by
        rw [norm_sq_toEuclideanLin_submatrixRows]
        have hterm : ∀ i ∈ I, ⟪WithLp.toLp 2 ((rowNormalize cleanAxisMatrix) i), e0⟫_ℝ ^ 2 = 1 := by
          intro i _
          rw [hrow_eq]
          simp [cleanAxisMatrix, e0, PiLp.inner_apply, PiLp.single_apply]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hI3]
        norm_num
      have hsq : ‖AI.toEuclideanLin e0‖ ^ 2 ≤ AI.singularValue 0 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle_op 2
      linarith
    linarith
  exact ⟨hn1_ge,
    hn1_ge.trans (spsvdRowLowerBound_le_bpRow le_rfl (by decide) (by decide) cleanAxisMatrix)⟩

end HigherBreakdownWitness

section SpsvdMeasurability

/-- Borel measurability of `colNormalize (X ·)` for a measurable matrix family `X`. -/
theorem measurable_colNormalize {α : Type*} [MeasurableSpace α] {n p : ℕ}
    {X : α → Matrix (Fin n) (Fin p) ℝ} (hX : Measurable X) :
    Measurable (fun a ↦ colNormalize (X a)) := by
  have hnv : Measurable (normalizeVec : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    (measurable_inv.comp continuous_norm.measurable).smul measurable_id
  change Measurable (fun (a : α) (i : Fin n) (j : Fin p) ↦ colNormalize (X a) i j)
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
  simp only [colNormalize_apply]
  refine (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp (hnv.comp ?_)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
    (measurable_pi_iff.2 fun k ↦ ?_)
  exact (measurable_pi_apply j).comp ((measurable_pi_apply k).comp hX)

/-- Borel measurability of `rowNormalize (X ·)` for a measurable matrix family `X`. -/
theorem measurable_rowNormalize {α : Type*} [MeasurableSpace α] {n p : ℕ}
    {X : α → Matrix (Fin n) (Fin p) ℝ} (hX : Measurable X) :
    Measurable (fun a ↦ rowNormalize (X a)) := by
  have hnv : Measurable (normalizeVec : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :=
    (measurable_inv.comp continuous_norm.measurable).smul measurable_id
  change Measurable (fun (a : α) (i : Fin n) (j : Fin p) ↦ rowNormalize (X a) i j)
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
  simp only [rowNormalize_apply]
  refine (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp (hnv.comp ?_)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp
    (measurable_pi_iff.2 fun k ↦ ?_)
  exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp hX)

private lemma measurable_spsvdRun_components {α : Type*} [MeasurableSpace α] {n p R : ℕ}
    {X : α → Matrix (Fin n) (Fin p) ℝ} (hX : Measurable X) (hRn : R ≤ n) (hRp : R ≤ p)
    (k : ℕ) :
    Measurable (fun a ↦ (spsvdRun (X a) R hRn hRp k).residual) ∧
      (∀ i : Fin R, MeasurableSet {a : α | i ∈ (spsvdRun (X a) R hRn hRp k).usedU}) ∧
      (∀ j : Fin R, MeasurableSet {a : α | j ∈ (spsvdRun (X a) R hRn hRp k).usedV}) ∧
      (∀ r : Fin R, Measurable (fun a ↦ (spsvdRun (X a) R hRn hRp k).d r)) ∧
      (∀ r : Fin R, Measurable (fun a ↦ (spsvdRun (X a) R hRn hRp k).u r)) ∧
      (∀ r : Fin R, Measurable (fun a ↦ (spsvdRun (X a) R hRn hRp k).v r)) := by
  have hUcand_meas : ∀ i : Fin R, Measurable (fun a ↦
      leftSingularVec (colNormalize (X a)) (Fin.castLE hRn i)) := fun i ↦
    (measurable_leftSingularVec (Fin.castLE hRn i)).comp (measurable_colNormalize hX)
  have hVcand_meas : ∀ j : Fin R, Measurable (fun a ↦
      rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp j)) := fun j ↦
    (measurable_rightSingularVec (Fin.castLE hRp j)).comp (measurable_rowNormalize hX)
  induction k with
  | zero =>
    have hU0 : ∀ i : Fin R, (fun a ↦ i ∈ (spsvdRun (X a) R hRn hRp 0).usedU) = fun _ ↦ False :=
      fun i ↦ funext fun a ↦ by
        change (i ∈ (spsvdInit (X a) R hRn hRp).usedU) = False
        rw [(spsvdInit_used (X a) R hRn hRp).1]
        exact eq_false (Finset.notMem_empty i)
    have hV0 : ∀ j : Fin R, (fun a ↦ j ∈ (spsvdRun (X a) R hRn hRp 0).usedV) = fun _ ↦ False :=
      fun j ↦ funext fun a ↦ by
        change (j ∈ (spsvdInit (X a) R hRn hRp).usedV) = False
        rw [(spsvdInit_used (X a) R hRn hRp).2]
        exact eq_false (Finset.notMem_empty j)
    exact ⟨hX, fun i ↦ by simp_rw [hU0 i]; exact MeasurableSet.empty,
      fun j ↦ by simp_rw [hV0 j]; exact MeasurableSet.empty,
      fun _ ↦ measurable_const, fun i ↦ hUcand_meas i, fun j ↦ hVcand_meas j⟩
  | succ k ih =>
    obtain ⟨ih_res, ih_uU, ih_uV, ih_d, ih_u, ih_v⟩ := ih
    by_cases hk : k < R
    · let st : α → SpsvdState n p R := fun a ↦ spsvdRun (X a) R hRn hRp k
      let r : Fin R := ⟨k, hk⟩
      let pairs : List (Fin R × Fin R) :=
        (List.finRange R).flatMap fun i ↦ (List.finRange R).map fun j ↦ (i, j)
      let pred : α → Fin R × Fin R → Prop := fun a q ↦ q.1 ∉ (st a).usedU ∧ q.2 ∉ (st a).usedV
      let score : α → Fin R × Fin R → ℝ := fun a q ↦
        entrywiseL1Norm ((st a).residual -
          rankOneL1Argmin (st a).residual
            (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn q.1))
            (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp q.2)) •
            rankOneMatrix (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn q.1))
              (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp q.2)))
      let qFn : α → Fin R × Fin R := listFilteredArgmin pred score (r, r) pairs
      have ht_eq : ∀ a, spsvdStepTriple (st a).residual
          (fun i ↦ leftSingularVec (colNormalize (X a)) (Fin.castLE hRn i))
          (fun j ↦ rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp j))
          (st a).usedU (st a).usedV r =
          (rankOneL1Argmin (st a).residual
            (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1))
            (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2)), qFn a) := by
        intro a
        have hq := listFilteredArgmin_congr
          (fun (_ : Unit) q ↦ q.1 ∉ (st a).usedU ∧ q.2 ∉ (st a).usedV) pred
          (fun (_ : Unit) q ↦ entrywiseL1Norm ((st a).residual -
            rankOneL1Argmin (st a).residual
              (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn q.1))
              (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp q.2)) •
              rankOneMatrix (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn q.1))
                (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp q.2))))
          score (r, r) pairs () a (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ rfl)
        exact congrArg (fun q : Fin R × Fin R ↦
          (rankOneL1Argmin (st a).residual
            (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn q.1))
            (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp q.2)), q)) hq
      have hpred_meas : ∀ q : Fin R × Fin R, MeasurableSet {a : α | pred a q} := fun q ↦
        (ih_uU q.1).compl.inter (ih_uV q.2).compl
      have hargmin_meas : ∀ q : Fin R × Fin R, Measurable (fun a ↦
          rankOneL1Argmin (st a).residual
            (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn q.1))
            (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp q.2))) := fun q ↦
        measurable_rankOneL1Argmin (fun a ↦ (st a).residual) ih_res
          _ (hUcand_meas q.1) _ (hVcand_meas q.2)
      have hscore_meas : ∀ q : Fin R × Fin R, Measurable (fun a ↦ score a q) := fun q ↦ by
        simp only [score, entrywiseL1Norm_def]
        refine Finset.measurable_sum Finset.univ fun i _ ↦
          Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, rankOneMatrix_apply]
        have hm := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ih_res)
        have hu := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp
          (hUcand_meas q.1)
        have hv := (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp
          (hVcand_meas q.2)
        exact continuous_abs.measurable.comp (hm.sub ((hargmin_meas q).mul (hu.mul hv)))
      have hq_meas : Measurable qFn :=
        measurable_listFilteredArgmin pred hpred_meas score hscore_meas (fun _ q ↦ q)
          (fun _ ↦ measurable_const) (r, r) pairs
      have hrem_set : MeasurableSet {a : α |
          (Finset.univ \ (st a).usedU).Nonempty ∧ (Finset.univ \ (st a).usedV).Nonempty} := by
        have heq : {a : α | (Finset.univ \ (st a).usedU).Nonempty ∧
            (Finset.univ \ (st a).usedV).Nonempty} =
            (⋃ i : Fin R, {a : α | i ∈ (st a).usedU}ᶜ) ∩
              (⋃ j : Fin R, {a : α | j ∈ (st a).usedV}ᶜ) := by
          ext a
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_compl_iff,
            Finset.Nonempty, Finset.mem_sdiff, Finset.mem_univ, true_and]
        rw [heq]
        exact (MeasurableSet.iUnion fun i ↦ (ih_uU i).compl).inter
          (MeasurableSet.iUnion fun j ↦ (ih_uV j).compl)
      have hdRaw_meas : Measurable (fun a ↦ rankOneL1Argmin (st a).residual
          (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1))
          (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2))) := by
        have heq : (fun a ↦ rankOneL1Argmin (st a).residual
            (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1))
            (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2))) =
            fun a ↦ (Finset.univ.sum fun q : Fin R × Fin R ↦ if qFn a = q then
              rankOneL1Argmin (st a).residual
                (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn q.1))
                (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp q.2)) else 0) := by
          funext a; simp
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
        exact Measurable.ite (hq_meas (measurableSet_singleton q)) (hargmin_meas q) measurable_const
      have hU_sel_meas : Measurable (fun a ↦
          leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1)) := by
        have heq : (fun a ↦ leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1)) =
            fun a ↦ Finset.univ.sum fun q : Fin R × Fin R ↦ if qFn a = q then
              leftSingularVec (colNormalize (X a)) (Fin.castLE hRn q.1) else 0 := by
          funext a; simp
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
        exact Measurable.ite (hq_meas (measurableSet_singleton q))
          (hUcand_meas q.1) measurable_const
      have hV_sel_meas : Measurable (fun a ↦
          rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2)) := by
        have heq : (fun a ↦ rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2)) =
            fun a ↦ Finset.univ.sum fun q : Fin R × Fin R ↦ if qFn a = q then
              rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp q.2) else 0 := by
          funext a; simp
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun q _ ↦ ?_
        exact Measurable.ite (hq_meas (measurableSet_singleton q))
          (hVcand_meas q.2) measurable_const
      have hsgn_meas : Measurable (fun a ↦
          if rankOneL1Argmin (st a).residual
              (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1))
              (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2)) < 0
          then (-1 : ℝ) else 1) :=
        Measurable.ite (measurableSet_lt hdRaw_meas measurable_const) measurable_const
          measurable_const
      have huPos_meas : Measurable (fun a ↦
          (if rankOneL1Argmin (st a).residual
              (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1))
              (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2)) < 0
          then (-1 : ℝ) else 1) •
            leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1)) :=
        hsgn_meas.smul hU_sel_meas
      have hres_next : Measurable (fun a ↦ (spsvdRun (X a) R hRn hRp (k + 1)).residual) := by
        change Measurable (fun (a : α) (i : Fin n) (j : Fin p) ↦
          (spsvdRun (X a) R hRn hRp (k + 1)).residual i j)
        rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
        have hres_ij : Measurable (fun a ↦ (st a).residual i j) :=
          (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ih_res)
        have hu_ij : Measurable (fun a ↦
            ((if rankOneL1Argmin (st a).residual
                (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1))
                (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2)) < 0
              then (-1 : ℝ) else 1) •
              leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1)).ofLp i) :=
          (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp huPos_meas
        have hv_ij : Measurable (fun a ↦
            (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2)).ofLp j) :=
          (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp hV_sel_meas
        have heq : (fun a ↦ (spsvdRun (X a) R hRn hRp (k + 1)).residual i j) = fun a ↦
            if (Finset.univ \ (st a).usedU).Nonempty ∧ (Finset.univ \ (st a).usedV).Nonempty then
              (st a).residual i j -
                |rankOneL1Argmin (st a).residual
                  (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1))
                  (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2))| *
                  (((if rankOneL1Argmin (st a).residual
                      (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1))
                      (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2)) < 0
                    then (-1 : ℝ) else 1) •
                      leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1)).ofLp i *
                    (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2)).ofLp j)
            else (st a).residual i j := by
          funext a
          rw [spsvdRun_succ, spsvdNext_def, dite_eq_left hk]
          by_cases hrem : (Finset.univ \ (st a).usedU).Nonempty ∧
              (Finset.univ \ (st a).usedV).Nonempty
          · rw [ite_eq_left hrem, ite_eq_left hrem]; dsimp only
            rw [ht_eq a]; rfl
          · rw [ite_eq_right hrem, ite_eq_right hrem]
        rw [heq]
        exact Measurable.ite hrem_set
          (hres_ij.sub ((continuous_abs.measurable.comp hdRaw_meas).mul (hu_ij.mul hv_ij)))
          hres_ij
      have huU_next : ∀ i : Fin R, MeasurableSet
          {a : α | i ∈ (spsvdRun (X a) R hRn hRp (k + 1)).usedU} := fun i ↦ by
        have hq1_set : MeasurableSet {a : α | i = (qFn a).1} := by
          have heq : {a : α | i = (qFn a).1} = ⋃ j : Fin R, {a : α | qFn a = (i, j)} := by
            ext a; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Prod.ext_iff]
            exact ⟨fun h ↦ ⟨(qFn a).2, h.symm, rfl⟩, fun ⟨_, h, _⟩ ↦ h.symm⟩
          rw [heq]
          exact MeasurableSet.iUnion fun j ↦ hq_meas (measurableSet_singleton (i, j))
        have heq : {a : α | i ∈ (spsvdRun (X a) R hRn hRp (k + 1)).usedU} =
            ({a : α | (Finset.univ \ (st a).usedU).Nonempty ∧
              (Finset.univ \ (st a).usedV).Nonempty} ∩
              ({a : α | i = (qFn a).1} ∪ {a : α | i ∈ (st a).usedU})) ∪
            ({a : α | (Finset.univ \ (st a).usedU).Nonempty ∧
              (Finset.univ \ (st a).usedV).Nonempty}ᶜ ∩ {a : α | i ∈ (st a).usedU}) := by
          ext a
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
          rw [spsvdRun_succ, spsvdNext_def, dite_eq_left hk]
          by_cases hrem : (Finset.univ \ (st a).usedU).Nonempty ∧
              (Finset.univ \ (st a).usedV).Nonempty
          · rw [ite_eq_left hrem]; dsimp only; rw [ht_eq a]; simp [st, hrem, Finset.mem_insert]
          · rw [ite_eq_right hrem]; simp [hrem, st]
        rw [heq]
        exact (hrem_set.inter (hq1_set.union (ih_uU i))).union (hrem_set.compl.inter (ih_uU i))
      have huV_next : ∀ j : Fin R, MeasurableSet
          {a : α | j ∈ (spsvdRun (X a) R hRn hRp (k + 1)).usedV} := fun j ↦ by
        have hq2_set : MeasurableSet {a : α | j = (qFn a).2} := by
          have heq : {a : α | j = (qFn a).2} = ⋃ i : Fin R, {a : α | qFn a = (i, j)} := by
            ext a; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Prod.ext_iff]
            exact ⟨fun h ↦ ⟨(qFn a).1, rfl, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
          rw [heq]
          exact MeasurableSet.iUnion fun i ↦ hq_meas (measurableSet_singleton (i, j))
        have heq : {a : α | j ∈ (spsvdRun (X a) R hRn hRp (k + 1)).usedV} =
            ({a : α | (Finset.univ \ (st a).usedU).Nonempty ∧
              (Finset.univ \ (st a).usedV).Nonempty} ∩
              ({a : α | j = (qFn a).2} ∪ {a : α | j ∈ (st a).usedV})) ∪
            ({a : α | (Finset.univ \ (st a).usedU).Nonempty ∧
              (Finset.univ \ (st a).usedV).Nonempty}ᶜ ∩ {a : α | j ∈ (st a).usedV}) := by
          ext a
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
          rw [spsvdRun_succ, spsvdNext_def, dite_eq_left hk]
          by_cases hrem : (Finset.univ \ (st a).usedU).Nonempty ∧
              (Finset.univ \ (st a).usedV).Nonempty
          · rw [ite_eq_left hrem]; dsimp only; rw [ht_eq a]; simp [st, hrem, Finset.mem_insert]
          · rw [ite_eq_right hrem]; simp [hrem, st]
        rw [heq]
        exact (hrem_set.inter (hq2_set.union (ih_uV j))).union (hrem_set.compl.inter (ih_uV j))
      have hd_next : ∀ s : Fin R, Measurable (fun a ↦ (spsvdRun (X a) R hRn hRp (k + 1)).d s) :=
        fun s ↦ by
        by_cases hsr : s = r
        · subst hsr
          have heq : (fun a ↦ (spsvdRun (X a) R hRn hRp (k + 1)).d r) = fun a ↦
              if (Finset.univ \ (st a).usedU).Nonempty ∧ (Finset.univ \ (st a).usedV).Nonempty then
                |rankOneL1Argmin (st a).residual
                  (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1))
                  (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2))|
              else (st a).d r := by
            funext a; rw [spsvdRun_succ, spsvdNext_def, dite_eq_left hk]
            by_cases hrem : (Finset.univ \ (st a).usedU).Nonempty ∧
                (Finset.univ \ (st a).usedV).Nonempty
            · rw [ite_eq_left hrem, ite_eq_left hrem]; dsimp only; rw [ht_eq a]
              exact Function.update_self _ _ _
            · rw [ite_eq_right hrem, ite_eq_right hrem]
          rw [heq]
          exact Measurable.ite hrem_set (continuous_abs.measurable.comp hdRaw_meas) (ih_d r)
        · have heq : (fun a ↦ (spsvdRun (X a) R hRn hRp (k + 1)).d s) = fun a ↦ (st a).d s := by
            funext a; rw [spsvdRun_succ, spsvdNext_def, dite_eq_left hk]
            by_cases hrem : (Finset.univ \ (st a).usedU).Nonempty ∧
                (Finset.univ \ (st a).usedV).Nonempty
            · rw [ite_eq_left hrem]; exact Function.update_of_ne hsr _ _
            · rw [ite_eq_right hrem]
          rw [heq]; exact ih_d s
      have hu_next : ∀ s : Fin R, Measurable (fun a ↦ (spsvdRun (X a) R hRn hRp (k + 1)).u s) :=
        fun s ↦ by
        by_cases hsr : s = r
        · subst hsr
          have heq : (fun a ↦ (spsvdRun (X a) R hRn hRp (k + 1)).u r) = fun a ↦
              if (Finset.univ \ (st a).usedU).Nonempty ∧ (Finset.univ \ (st a).usedV).Nonempty then
                (if rankOneL1Argmin (st a).residual
                    (leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1))
                    (rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2)) < 0
                  then (-1 : ℝ) else 1) •
                    leftSingularVec (colNormalize (X a)) (Fin.castLE hRn (qFn a).1)
              else (st a).u r := by
            funext a; rw [spsvdRun_succ, spsvdNext_def, dite_eq_left hk]
            by_cases hrem : (Finset.univ \ (st a).usedU).Nonempty ∧
                (Finset.univ \ (st a).usedV).Nonempty
            · rw [ite_eq_left hrem, ite_eq_left hrem]; dsimp only; rw [ht_eq a]
              exact Function.update_self _ _ _
            · rw [ite_eq_right hrem, ite_eq_right hrem]
          rw [heq]; exact Measurable.ite hrem_set huPos_meas (ih_u r)
        · have heq : (fun a ↦ (spsvdRun (X a) R hRn hRp (k + 1)).u s) = fun a ↦ (st a).u s := by
            funext a; rw [spsvdRun_succ, spsvdNext_def, dite_eq_left hk]
            by_cases hrem : (Finset.univ \ (st a).usedU).Nonempty ∧
                (Finset.univ \ (st a).usedV).Nonempty
            · rw [ite_eq_left hrem]; exact Function.update_of_ne hsr _ _
            · rw [ite_eq_right hrem]
          rw [heq]; exact ih_u s
      have hv_next : ∀ s : Fin R, Measurable (fun a ↦ (spsvdRun (X a) R hRn hRp (k + 1)).v s) :=
        fun s ↦ by
        by_cases hsr : s = r
        · subst hsr
          have heq : (fun a ↦ (spsvdRun (X a) R hRn hRp (k + 1)).v r) = fun a ↦
              if (Finset.univ \ (st a).usedU).Nonempty ∧ (Finset.univ \ (st a).usedV).Nonempty then
                rightSingularVec (rowNormalize (X a)) (Fin.castLE hRp (qFn a).2)
              else (st a).v r := by
            funext a; rw [spsvdRun_succ, spsvdNext_def, dite_eq_left hk]
            by_cases hrem : (Finset.univ \ (st a).usedU).Nonempty ∧
                (Finset.univ \ (st a).usedV).Nonempty
            · rw [ite_eq_left hrem, ite_eq_left hrem]; dsimp only; rw [ht_eq a]
              exact Function.update_self _ _ _
            · rw [ite_eq_right hrem, ite_eq_right hrem]
          rw [heq]; exact Measurable.ite hrem_set hV_sel_meas (ih_v r)
        · have heq : (fun a ↦ (spsvdRun (X a) R hRn hRp (k + 1)).v s) = fun a ↦ (st a).v s := by
            funext a; rw [spsvdRun_succ, spsvdNext_def, dite_eq_left hk]
            by_cases hrem : (Finset.univ \ (st a).usedU).Nonempty ∧
                (Finset.univ \ (st a).usedV).Nonempty
            · rw [ite_eq_left hrem]; exact Function.update_of_ne hsr _ _
            · rw [ite_eq_right hrem]
          rw [heq]; exact ih_v s
      exact ⟨hres_next, huU_next, huV_next, hd_next, hu_next, hv_next⟩
    · have hst_eq : ∀ a, spsvdRun (X a) R hRn hRp (k + 1) = spsvdRun (X a) R hRn hRp k := fun a ↦ by
        rw [spsvdRun_succ, spsvdNext_def, dite_eq_right hk]
      simp_rw [hst_eq]
      exact ⟨ih_res, ih_uU, ih_uV, ih_d, ih_u, ih_v⟩

/-- Borel measurability of `(spsvd (X ·) R hRn hRp).v r` for any measurable matrix family `X`. -/
theorem measurable_spsvd_v {α : Type*} [MeasurableSpace α] {n p R : ℕ}
    {X : α → Matrix (Fin n) (Fin p) ℝ} (hX : Measurable X) (hRn : R ≤ n) (hRp : R ≤ p)
    (r : Fin R) :
    Measurable (fun a ↦ (spsvd (X a) R hRn hRp).v r) :=
  (measurable_spsvdRun_components hX hRn hRp R).2.2.2.2.2 r

end SpsvdMeasurability

end

end Papers.arxiv_2402_09754
