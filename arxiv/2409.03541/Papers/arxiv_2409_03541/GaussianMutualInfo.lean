module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Crowley, Inaki Esnaola,
   "Submodularity of Mutual Information for Multivariate Gaussian Sources with Additive Noise",
   arXiv:2409.03541 (v1), https://arxiv.org/abs/2409.03541. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SubmodularityRatio.Greedy
public import Papers.arxiv_2409_03541.GaussianChannel
public import Papers.arxiv_2409_03541.Submodularity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 1.1 and Greedy Sensor Placement for Multivariate Gaussian Sources

Formalization of the main theorem and greedy optimization guarantees in Section 1 and Section 3
("Proof of Submodularity") of George Crowley and Iñaki Esnaola, *Submodularity of Mutual
Information for Multivariate Gaussian Sources with Additive Noise* (`arXiv:2409.03541v1`):

1. **Proof of Theorem 1.1 and Section 3 intermediate equations**:
   - **Condition (2) — Submodularity**: scalar Schur-complement determinant ratio for single-sensor
     additions (`det_subsetObsCov_insert_div_eq_schurScalar`), positive semidefiniteness of the
     precision difference (`posSemidef_inv_subsetObsCov_sub_pad`), diminishing incremental returns
     (`incrementalValue_sensorMutualInfo_le_of_subset`), and submodularity of $z(\mathcal{S})$
     (`isSubmodular_sensorMutualInfo`).
   - **Condition (3) — Monotonicity**: positive definiteness of the joint covariance matrix of
     $(H_\Gamma X^n, H_{\mathcal{S}} X^n + Z^s)$ and its conditional Schur complement
     $B_{\Gamma|\mathcal{S}}$ (`posDef_jointSignalObsCov`, `posDef_condCovSchur`), the determinant
     lower bound $\det(\sigma^2 I_\gamma + B_{\Gamma|\mathcal{S}}) \ge \sigma^{2\gamma}$
     (`det_subsetObsCov_schur_ge_pow`), and monotonicity (`monotone_sensorMutualInfo`,
     `strictMono_sensorMutualInfo`).
   - **Combined Theorem 1.1**: both on the matrix/subset cost function
     (`theorem_one_sensorMutualInfo`, `isPolymatroidFn_sensorMutualInfo`) and directly on
     information-theoretic random-variable mutual information (`theorem_one_mutualInfoRV`).
2. **Greedy sensor placement approximation guarantee (Equation (5), `main.tex:93`)**:
   the $k$-step greedy sensor set (`greedySensorSet`) has exact cardinality
   $\min(k, |\mathcal{V}|)$ (`card_greedySensorSet_eq_min`), yields an observation matrix in
   $\mathcal{H}_k$ for $k \le |\mathcal{V}|$, achieves at least $1 - \left(\frac{k-1}{k}\right)^k$
   and $\frac{e-1}{e}$ of optimal mutual information (`greedy_sensorMutualInfo_approx`,
   `greedy_mutualInfoRV_approx`, `exists_greedy_linearObsMatrix_approx`), and has approximation
   factor converging to $\frac{e-1}{e}$ as $k \to \infty$ (`tendsto_greedyApproxRatio`).
3. **Correlated 3-node Gaussian network benchmark**: non-vacuity witness with strict monotonicity
   and strict diminishing returns (`exampleCovFin3`, `posDef_exampleCovFin3`,
   `sensorMutualInfo_exampleCovFin3_strict_chain`,
   `incrementalValue_exampleCovFin3_strict_submodular`).

## Main declarations

* `Papers.arxiv_2409_03541.det_subsetObsCov_insert_div_eq_schurScalar`,
  `Papers.arxiv_2409_03541.incrementalValue_sensorMutualInfo_eq_half_log_ratio`,
  `Papers.arxiv_2409_03541.posSemidef_inv_subsetObsCov_sub_pad`,
  `Papers.arxiv_2409_03541.quadForm_inv_subsetObsCov_le_of_subset`,
  `Papers.arxiv_2409_03541.det_subsetObsCov_insert_div_le_of_subset`,
  `Papers.arxiv_2409_03541.incrementalValue_sensorMutualInfo_le_of_subset`,
  `Papers.arxiv_2409_03541.isSubmodular_sensorMutualInfo`: Theorem 1.1, Condition (2) and
  Section 3 proof steps.
* `Papers.arxiv_2409_03541.posDef_jointSignalObsCov`,
  `Papers.arxiv_2409_03541.posDef_condCovSchur`,
  `Papers.arxiv_2409_03541.det_subsetObsCov_schur_ge_pow`,
  `Papers.arxiv_2409_03541.div_pow_det_subsetObsCov_mono`,
  `Papers.arxiv_2409_03541.monotone_sensorMutualInfo`,
  `Papers.arxiv_2409_03541.strictMono_sensorMutualInfo`: Theorem 1.1, Condition (3) and Section 3
  proof steps.
* `Papers.arxiv_2409_03541.theorem_one_sensorMutualInfo`,
  `Papers.arxiv_2409_03541.isPolymatroidFn_sensorMutualInfo`,
  `Papers.arxiv_2409_03541.theorem_one_mutualInfoRV`: Theorem 1.1 in both
  matrix/subset and probabilistic random-variable forms.
* `Papers.arxiv_2409_03541.greedySensorSet`,
  `Papers.arxiv_2409_03541.card_greedySensorSet_eq_min`,
  `Papers.arxiv_2409_03541.greedy_sensorMutualInfo_approx`,
  `Papers.arxiv_2409_03541.exists_greedy_linearObsMatrix_approx`,
  `Papers.arxiv_2409_03541.greedy_mutualInfoRV_approx`,
  `Papers.arxiv_2409_03541.tendsto_greedyApproxRatio`: greedy sensor placement guarantees
  (`main.tex:93`).
* `Papers.arxiv_2409_03541.exampleCovFin3`,
  `Papers.arxiv_2409_03541.posDef_exampleCovFin3`,
  `Papers.arxiv_2409_03541.sensorMutualInfo_exampleCovFin3_strict_chain`,
  `Papers.arxiv_2409_03541.incrementalValue_exampleCovFin3_strict_submodular`: correlated 3-node
  Gaussian network benchmark.

## Source correspondence

* Section 1, Theorem 1.1 (`main.tex:83-91`) and Section 3 (`main.tex:142-472`):
  `isSubmodular_sensorMutualInfo`, `monotone_sensorMutualInfo`, `strictMono_sensorMutualInfo`,
  `theorem_one_sensorMutualInfo`, `isPolymatroidFn_sensorMutualInfo`, `theorem_one_mutualInfoRV`.
* Section 1, Equation (5) (`main.tex:71-75`) and greedy guarantee
  (`main.tex:93`): `greedySensorSet`, `card_greedySensorSet_eq_min`,
  `greedy_sensorMutualInfo_approx`, `exists_greedy_linearObsMatrix_approx`,
  `greedy_mutualInfoRV_approx`, `tendsto_greedyApproxRatio`.

## Formalization notes

None in the main theorem or proof skeleton (in intermediate Equation (28),
`main.tex:289-292`, the typographic matrix $H_{\{j\}} \Sigma H_{\mathcal{S}}^\top +
\sigma^2 I_s$ inside the inverse is $H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top +
\sigma^2 I_s$, as written immediately before at `main.tex:278` and immediately
after at `main.tex:301`).
-/

public section

open Matrix MeasureTheory ProbabilityTheory Real InformationTheory
open scoped BigOperators MatrixOrder

namespace Papers.arxiv_2409_03541

/-! ### 1. Proof of Theorem 1: Condition (2) and Condition (3) -/

section CrossCovVec

variable {V : Type*}

/-- The cross-covariance vector $\Sigma_{\mathcal{S}, j} = H_{\mathcal{S}} \Sigma H_{\{j\}}^\top$
between the sensor subset $\mathcal{S}$ and a candidate node $j \in \mathcal{V}$
(`main.tex:255, 266-267`). -/
def crossCovVec (K : Matrix V V ℝ) (S : Finset V) (j : V) : S → ℝ :=
  fun i : S ↦ K (i : V) j

/-- Definitional formula for `crossCovVec`. -/
theorem crossCovVec_def (K : Matrix V V ℝ) (S : Finset V) (j : V) :
    crossCovVec K S j = fun i : S ↦ K (i : V) j := by rfl

/-- Entrywise evaluation of `crossCovVec`. -/
@[simp, grind =]
theorem crossCovVec_apply (K : Matrix V V ℝ) (S : Finset V) (j : V) (i : S) :
    crossCovVec K S j i = K (i : V) j := by rfl

end CrossCovVec

section TheoremOneProof

variable {V : Type*} [Fintype V] [DecidableEq V]

private def equivSumUnitInsert {S : Finset V} {j : V} (hj : j ∉ S) :
    S ⊕ Unit ≃ (insert j S : Finset V) where
  toFun
    | Sum.inl i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    | Sum.inr _ => ⟨j, Finset.mem_insert_self j S⟩
  invFun x :=
    if hx : (x : V) ∈ S then Sum.inl ⟨x.1, hx⟩ else Sum.inr ()
  left_inv
    | Sum.inl i => by simp [i.2]
    | Sum.inr () => by simp [hj]
  right_inv x := by
    by_cases hx : (x : V) ∈ S
    · simp [hx]
    · have hxj : (x : V) = j := by
        rcases Finset.mem_insert.mp x.2 with h1 | h2
        · exact h1
        · exact False.elim (hx h2)
      apply Subtype.ext
      dsimp
      rw [dite_eq_right_of_eq_false (eq_false hx)]
      exact hxj.symm

private lemma subsetObsCov_insert_submatrix {K : Matrix V V ℝ} (hK_symm : K.IsSymm) (σ : ℝ)
    {S : Finset V} {j : V} (hj : j ∉ S) :
    (subsetObsCov K σ (insert j S)).submatrix (equivSumUnitInsert hj) (equivSumUnitInsert hj) =
      fromBlocks (subsetObsCov K σ S)
        (replicateCol Unit (crossCovVec K S j))
        (replicateCol Unit (crossCovVec K S j))ᵀ
        (Matrix.of fun _ _ : Unit ↦ K j j + σ ^ 2) := by
  ext (i₁ | ⟨⟩) (i₂ | ⟨⟩)
  · simp only [submatrix_apply, subsetObsCov_apply, fromBlocks_apply₁₁, equivSumUnitInsert,
      Equiv.coe_fn_mk, Subtype.mk.injEq, Subtype.coe_inj]
  · have hne : (i₁ : V) ≠ j := fun h ↦ hj (h ▸ i₁.2)
    simp only [submatrix_apply, subsetObsCov_apply, fromBlocks_apply₁₂, equivSumUnitInsert,
      Equiv.coe_fn_mk, Subtype.mk.injEq, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
      add_zero, replicateCol_apply, crossCovVec_apply]
  · have hne : j ≠ (i₂ : V) := fun h ↦ hj (h.symm ▸ i₂.2)
    have hsym : K j (i₂ : V) = K (i₂ : V) j :=
      (congrFun (congrFun hK_symm j) (i₂ : V)).symm
    simp only [submatrix_apply, subsetObsCov_apply, fromBlocks_apply₂₁, equivSumUnitInsert,
      Equiv.coe_fn_mk, Subtype.mk.injEq, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
      add_zero, transpose_apply, replicateCol_apply, crossCovVec_apply, hsym]
  · simp only [submatrix_apply, subsetObsCov_apply, fromBlocks_apply₂₂, equivSumUnitInsert,
      Equiv.coe_fn_mk, ↓reduceIte, of_apply]

/-- **Single-sensor Schur-complement determinant ratio** (`\label{1}`, `\label{2}`,
`main.tex:278-285`): for $\Sigma \succ 0$, $\sigma > 0$, and $j \notin \mathcal{S}$,
$$\frac{\det(H_{\mathcal{S} \cup \{j\}} \Sigma H_{\mathcal{S} \cup \{j\}}^\top + \sigma^2 I_{s+1})}
  {\det(H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s)} =
  \Sigma_{j, j} + \sigma^2 -
  \Sigma_{\mathcal{S}, j}^\top (H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s)^{-1}
  \Sigma_{\mathcal{S}, j}.$$ -/
theorem det_subsetObsCov_insert_div_eq_schurScalar {K : Matrix V V ℝ} (hK : K.PosDef)
    {σ : ℝ} (hσ : 0 < σ) {S : Finset V} {j : V} (hj : j ∉ S) :
    (subsetObsCov K σ (insert j S)).det / (subsetObsCov K σ S).det =
      K j j + σ ^ 2 -
        crossCovVec K S j ⬝ᵥ ((subsetObsCov K σ S)⁻¹ *ᵥ crossCovVec K S j) := by
  have hK_symm : K.IsSymm := hK.isHermitian
  have hA : (subsetObsCov K σ S).PosDef := posDef_subsetObsCov hK hσ S
  have hdet_ins : (subsetObsCov K σ (insert j S)).det =
      (subsetObsCov K σ S).det *
        (K j j + σ ^ 2 -
          crossCovVec K S j ⬝ᵥ ((subsetObsCov K σ S)⁻¹ *ᵥ crossCovVec K S j)) := by
    rw [← det_submatrix_equiv_self (equivSumUnitInsert hj) (subsetObsCov K σ (insert j S)),
      subsetObsCov_insert_submatrix hK_symm σ hj,
      det_fromBlocks_of_isUnit₁₁ _ _ _ hA.isUnit]
    congr 1
    rw [det_unique]
    change (Matrix.of (fun _ _ : Unit ↦ K j j + σ ^ 2) () ()) -
        ((replicateCol Unit (crossCovVec K S j))ᵀ * (subsetObsCov K σ S)⁻¹ *
          replicateCol Unit (crossCovVec K S j)) () () =
      K j j + σ ^ 2 - crossCovVec K S j ⬝ᵥ ((subsetObsCov K σ S)⁻¹ *ᵥ crossCovVec K S j)
    simp only [of_apply, Matrix.mul_apply, transpose_apply, replicateCol_apply,
      dotProduct, mulVec, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hdet_ins, mul_div_cancel_left₀ _ hA.det_pos.ne']

/-- For $\Sigma \succ 0$, $\sigma > 0$, and $j \notin \mathcal{S}$, the scalar Schur complement
$\Sigma_{j,j} + \sigma^2 - \Sigma_{\mathcal{S}, j}^\top
(H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s)^{-1} \Sigma_{\mathcal{S}, j}$ is
strictly positive. -/
theorem schurScalar_pos {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ)
    {S : Finset V} {j : V} (hj : j ∉ S) :
    0 < K j j + σ ^ 2 -
      crossCovVec K S j ⬝ᵥ ((subsetObsCov K σ S)⁻¹ *ᵥ crossCovVec K S j) := by
  rw [← det_subsetObsCov_insert_div_eq_schurScalar hK hσ hj]
  exact div_pos (det_subsetObsCov_pos hK hσ (insert j S)) (det_subsetObsCov_pos hK hσ S)

/-- **Incremental value as half-log determinant ratio** (`\label{log_1}`, `main.tex:239-245`):
for $\Sigma \succ 0$, $\sigma > 0$, and $j \notin \mathcal{S}$,
$$\rho_j(\mathcal{S}) = z(\mathcal{S} \cup \{j\}) - z(\mathcal{S}) =
  \frac{1}{2} \log\left(\frac{1}{\sigma^2}
  \frac{\det(H_{\mathcal{S} \cup \{j\}} \Sigma H_{\mathcal{S} \cup \{j\}}^\top + \sigma^2 I_{s+1})}
  {\det(H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s)}\right).$$ -/
theorem incrementalValue_sensorMutualInfo_eq_half_log_ratio {K : Matrix V V ℝ} (hK : K.PosDef)
    {σ : ℝ} (hσ : 0 < σ) {S : Finset V} {j : V} (hj : j ∉ S) :
    incrementalValue (sensorMutualInfo K σ) j S =
      (1 / 2 : ℝ) *
        Real.log
          (1 / σ ^ 2 * ((subsetObsCov K σ (insert j S)).det / (subsetObsCov K σ S).det)) := by
  have hdetS : 0 < (subsetObsCov K σ S).det := det_subsetObsCov_pos hK hσ S
  have hdetIns : 0 < (subsetObsCov K σ (insert j S)).det :=
    det_subsetObsCov_pos hK hσ (insert j S)
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hpowS : 0 < (σ ^ 2) ^ S.card := pow_pos hσ2 S.card
  rw [incrementalValue_def, sensorMutualInfo_def, sensorMutualInfo_def,
    Finset.card_insert_of_notMem hj, pow_succ']
  have harg :
      (1 / (σ ^ 2 * (σ ^ 2) ^ S.card) * (subsetObsCov K σ (insert j S)).det) /
        (1 / (σ ^ 2) ^ S.card * (subsetObsCov K σ S).det) =
      1 / σ ^ 2 * ((subsetObsCov K σ (insert j S)).det / (subsetObsCov K σ S).det) := by
    field_simp [hσ2.ne', hpowS.ne', hdetS.ne']
  rw [← mul_sub, ← Real.log_div (by positivity) (by positivity), harg]

private def equivSumDisjointUnion {S Γ : Finset V} (hdisj : Disjoint S Γ) :
    S ⊕ Γ ≃ (S ∪ Γ : Finset V) where
  toFun
    | Sum.inl i => ⟨i.1, Finset.mem_union_left Γ i.2⟩
    | Sum.inr k => ⟨k.1, Finset.mem_union_right S k.2⟩
  invFun x :=
    if hx : (x : V) ∈ S then Sum.inl ⟨x.1, hx⟩
    else Sum.inr ⟨x.1, by
      rcases Finset.mem_union.mp x.2 with h1 | h2
      · exact False.elim (hx h1)
      · exact h2⟩
  left_inv
    | Sum.inl i => by simp [i.2]
    | Sum.inr k => by
      have hkS : (k : V) ∉ S := Finset.disjoint_right.mp hdisj k.2
      simp [hkS]
  right_inv x := by
    by_cases hx : (x : V) ∈ S <;> simp [hx]

private lemma subsetObsCov_union_submatrix {K : Matrix V V ℝ} (hK_symm : K.IsSymm) (σ : ℝ)
    {S Γ : Finset V} (hdisj : Disjoint S Γ) :
    (subsetObsCov K σ (S ∪ Γ)).submatrix
        (equivSumDisjointUnion hdisj) (equivSumDisjointUnion hdisj) =
      fromBlocks (subsetObsCov K σ S)
        (subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ)
        (subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ)ᵀ
        (subsetObsCov K σ Γ) := by
  ext (i₁ | k₁) (i₂ | k₂)
  · simp only [submatrix_apply, subsetObsCov_apply, fromBlocks_apply₁₁, equivSumDisjointUnion,
      Equiv.coe_fn_mk, Subtype.mk.injEq, Subtype.coe_inj]
  · have hne : (i₁ : V) ≠ (k₂ : V) := fun h ↦
      Finset.disjoint_left.mp hdisj i₁.2 (h ▸ k₂.2)
    simp only [submatrix_apply, subsetObsCov_apply, fromBlocks_apply₁₂, equivSumDisjointUnion,
      Equiv.coe_fn_mk, Subtype.mk.injEq, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
      add_zero, subsetObsMatrix_mul_mul_transpose]
  · have hne : (k₁ : V) ≠ (i₂ : V) := fun h ↦
      Finset.disjoint_right.mp hdisj k₁.2 (h ▸ i₂.2)
    have hsym : K (k₁ : V) (i₂ : V) = K (i₂ : V) (k₁ : V) :=
      (congrFun (congrFun hK_symm (k₁ : V)) (i₂ : V)).symm
    simp only [submatrix_apply, subsetObsCov_apply, fromBlocks_apply₂₁, equivSumDisjointUnion,
      Equiv.coe_fn_mk, Subtype.mk.injEq, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
      add_zero, transpose_apply, subsetObsMatrix_mul_mul_transpose, hsym]
  · simp only [submatrix_apply, subsetObsCov_apply, fromBlocks_apply₂₂, equivSumDisjointUnion,
      Equiv.coe_fn_mk, Subtype.mk.injEq, Subtype.coe_inj]

/-- **Positive semidefiniteness of the precision-matrix difference** (`\label{38}`, `\label{34}`,
`\label{36}`, `\label{sub_final}`, `main.tex:318-374`): for disjoint subsets $\mathcal{S}$ and
$\Gamma$, letting $A = H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s$,
$B = H_{\mathcal{S}} \Sigma H_\Gamma^\top$, and $D = H_\Gamma \Sigma H_\Gamma^\top + \sigma^2
I_\gamma$, the difference between the block-partitioned inverse
$\begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}^{-1}$ and
$\begin{pmatrix} A^{-1} & 0 \\ 0 & 0 \end{pmatrix}$ is positive semidefinite. -/
theorem posSemidef_inv_subsetObsCov_sub_pad {K : Matrix V V ℝ} (hK : K.PosDef)
    {σ : ℝ} (hσ : 0 < σ) {S Γ : Finset V} (hdisj : Disjoint S Γ) :
    let A := subsetObsCov K σ S
    let B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
    let D := subsetObsCov K σ Γ
    ((fromBlocks A B Bᵀ D)⁻¹ - fromBlocks A⁻¹ 0 0 0).PosSemidef := by
  dsimp only
  set A := subsetObsCov K σ S
  set B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
  set D := subsetObsCov K σ Γ
  have hK_symm : K.IsSymm := hK.isHermitian
  have hW_pd : (fromBlocks A B Bᵀ D).PosDef := by
    rw [← subsetObsCov_union_submatrix hK_symm σ hdisj]
    exact (posDef_subsetObsCov hK hσ (S ∪ Γ)).submatrix (equivSumDisjointUnion hdisj).injective
  obtain ⟨hA_pd, hSchur_pd⟩ := posDef_fromBlocks_iff_schur₁₁.mp hW_pd
  have hinv := posDef_inv_fromBlocks_symm_eq_add_outer hW_pd
  have hA_symm : A.IsSymm := hA_pd.isHermitian
  have hC_tr : (fromRows (-(A⁻¹ * B)) (1 : Matrix Γ Γ ℝ))ᵀ =
      fromCols (-(Bᵀ * A⁻¹)) (1 : Matrix Γ Γ ℝ) :=
    transpose_fromRows_neg_inv_mul hA_symm B
  have hsub : (fromBlocks A B Bᵀ D)⁻¹ - fromBlocks A⁻¹ 0 0 0 =
      fromRows (-(A⁻¹ * B)) (1 : Matrix Γ Γ ℝ) * (D - Bᵀ * A⁻¹ * B)⁻¹ *
        (fromRows (-(A⁻¹ * B)) (1 : Matrix Γ Γ ℝ))ᵀ := by
    rw [hinv, add_sub_cancel_left, hC_tr]
  rw [hsub]
  exact posSemidef_mul_mul_transpose_of_posDef hSchur_pd.inv _

/-- **Quadratic-form inequality across nested sensor subsets** (`\label{32}`, `\label{f_35}`,
`main.tex:289-315`): for $\Sigma \succ 0$, $\sigma > 0$, $\mathcal{S} \subseteq \mathcal{T}$, and
any node $j \in \mathcal{V}$,
$$\Sigma_{\mathcal{S}, j}^\top (H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s)^{-1}
  \Sigma_{\mathcal{S}, j} \le
  \Sigma_{\mathcal{T}, j}^\top (H_{\mathcal{T}} \Sigma H_{\mathcal{T}}^\top + \sigma^2 I_t)^{-1}
  \Sigma_{\mathcal{T}, j}.$$ -/
theorem quadForm_inv_subsetObsCov_le_of_subset {K : Matrix V V ℝ} (hK : K.PosDef)
    {σ : ℝ} (hσ : 0 < σ) {S T : Finset V} (hST : S ⊆ T) (j : V) :
    crossCovVec K S j ⬝ᵥ ((subsetObsCov K σ S)⁻¹ *ᵥ crossCovVec K S j) ≤
      crossCovVec K T j ⬝ᵥ ((subsetObsCov K σ T)⁻¹ *ᵥ crossCovVec K T j) := by
  let Γ := T \ S
  have hdisj : Disjoint S Γ := Finset.disjoint_sdiff
  have hunion : S ∪ Γ = T := Finset.union_sdiff_of_subset hST
  let e : S ⊕ Γ ≃ T :=
    (equivSumDisjointUnion hdisj).trans
      { toFun := fun x ↦ ⟨x.1, hunion ▸ x.2⟩
        invFun := fun x ↦ ⟨x.1, hunion.symm ▸ x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have he_val : ∀ x : S ⊕ Γ, (e x : V) = (equivSumDisjointUnion hdisj x : V) := fun _ ↦ rfl
  have hK_symm : K.IsSymm := hK.isHermitian
  set A := subsetObsCov K σ S
  set B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
  set D := subsetObsCov K σ Γ
  have hT_sub : (subsetObsCov K σ T).submatrix e e = fromBlocks A B Bᵀ D := by
    rw [← subsetObsCov_union_submatrix hK_symm σ hdisj]
    ext x y
    simp only [submatrix_apply, subsetObsCov_apply, Subtype.ext_iff, he_val]
  have hT_inv : ((subsetObsCov K σ T)⁻¹).submatrix e e = (fromBlocks A B Bᵀ D)⁻¹ := by
    have hmul : fromBlocks A B Bᵀ D * ((subsetObsCov K σ T)⁻¹).submatrix e e = 1 := by
      rw [← hT_sub, submatrix_mul_equiv,
        mul_nonsing_inv _ (posDef_subsetObsCov hK hσ T).det_pos.ne'.isUnit,
        submatrix_one_equiv]
    exact (inv_eq_right_inv hmul).symm
  let v : S ⊕ Γ → ℝ := fun x ↦ crossCovVec K T j (e x)
  have hv_inl : v ∘ Sum.inl = crossCovVec K S j := by
    ext i
    simp [v, crossCovVec_apply, he_val, equivSumDisjointUnion]
  have hquad_T : crossCovVec K T j ⬝ᵥ ((subsetObsCov K σ T)⁻¹ *ᵥ crossCovVec K T j) =
      v ⬝ᵥ ((fromBlocks A B Bᵀ D)⁻¹ *ᵥ v) := by
    rw [← hT_inv]
    simp only [v, dotProduct, mulVec, submatrix_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [← e.sum_comp]
  have hquad_S : crossCovVec K S j ⬝ᵥ (A⁻¹ *ᵥ crossCovVec K S j) =
      v ⬝ᵥ ((fromBlocks A⁻¹ (0 : Matrix S Γ ℝ) (0 : Matrix Γ S ℝ) (0 : Matrix Γ Γ ℝ)) *ᵥ v) := by
    rw [← hv_inl]
    simp [dotProduct, mulVec, Fintype.sum_sum_type]
  have hpsd := posSemidef_inv_subsetObsCov_sub_pad hK hσ hdisj
  have hdiff_nonneg : 0 ≤ star v ⬝ᵥ
      (((fromBlocks A B Bᵀ D)⁻¹ - fromBlocks A⁻¹ 0 0 0) *ᵥ v) :=
    hpsd.dotProduct_mulVec_nonneg v
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hdiff_nonneg
  rw [hquad_T, hquad_S]
  exact hdiff_nonneg

/-- **Determinant ratio monotonicity across nested sensor subsets** (`\label{det_calc_1}`,
`main.tex:250`): for $\Sigma \succ 0$, $\sigma > 0$, $\mathcal{S} \subseteq \mathcal{T}$, and
$j \notin \mathcal{T}$,
$$\frac{\det(H_{\mathcal{T} \cup \{j\}} \Sigma H_{\mathcal{T} \cup \{j\}}^\top + \sigma^2 I_{t+1})}
  {\det(H_{\mathcal{T}} \Sigma H_{\mathcal{T}}^\top + \sigma^2 I_t)} \le
  \frac{\det(H_{\mathcal{S} \cup \{j\}} \Sigma H_{\mathcal{S} \cup \{j\}}^\top + \sigma^2 I_{s+1})}
  {\det(H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s)}.$$ -/
theorem det_subsetObsCov_insert_div_le_of_subset {K : Matrix V V ℝ} (hK : K.PosDef)
    {σ : ℝ} (hσ : 0 < σ) {S T : Finset V} (hST : S ⊆ T) {j : V} (hjT : j ∉ T) :
    (subsetObsCov K σ (insert j T)).det / (subsetObsCov K σ T).det ≤
      (subsetObsCov K σ (insert j S)).det / (subsetObsCov K σ S).det := by
  have hjS : j ∉ S := fun hjS ↦ hjT (hST hjS)
  rw [det_subsetObsCov_insert_div_eq_schurScalar hK hσ hjT,
    det_subsetObsCov_insert_div_eq_schurScalar hK hσ hjS]
  have hq := quadForm_inv_subsetObsCov_le_of_subset hK hσ hST j
  linarith

/-- **Diminishing incremental returns for Gaussian mutual information** (`\label{log_1}`,
`main.tex:239-245`): for $\Sigma \succ 0$, $\sigma > 0$, $\mathcal{S} \subseteq \mathcal{T}$, and
$j \notin \mathcal{T}$, $\rho_j(\mathcal{T}) \le \rho_j(\mathcal{S})$. -/
theorem incrementalValue_sensorMutualInfo_le_of_subset {K : Matrix V V ℝ} (hK : K.PosDef)
    {σ : ℝ} (hσ : 0 < σ) {S T : Finset V} (hST : S ⊆ T) {j : V} (hjT : j ∉ T) :
    incrementalValue (sensorMutualInfo K σ) j T ≤
      incrementalValue (sensorMutualInfo K σ) j S := by
  have hjS : j ∉ S := fun hjS ↦ hjT (hST hjS)
  rw [incrementalValue_sensorMutualInfo_eq_half_log_ratio hK hσ hjT,
    incrementalValue_sensorMutualInfo_eq_half_log_ratio hK hσ hjS]
  have hσ2 : 0 < 1 / σ ^ 2 := one_div_pos.mpr (sq_pos_of_pos hσ)
  have hposT : 0 < (subsetObsCov K σ (insert j T)).det / (subsetObsCov K σ T).det :=
    div_pos (det_subsetObsCov_pos hK hσ (insert j T)) (det_subsetObsCov_pos hK hσ T)
  have hratio := det_subsetObsCov_insert_div_le_of_subset hK hσ hST hjT
  have hlog := Real.log_le_log (mul_pos hσ2 hposT) (mul_le_mul_of_nonneg_left hratio hσ2.le)
  linarith

/-- **Theorem 1, Condition (2): Submodularity of Mutual Information** (`\label{th1}`,
`main.tex:88, 236-375`): for any positive-definite state covariance $\Sigma \succ 0$ and noise
standard deviation $\sigma > 0$, the Gaussian mutual information set function
$z(\mathcal{S}) = \mathrm{sensorMutualInfo}\,\Sigma\,\sigma\,\mathcal{S}$ is submodular. -/
theorem isSubmodular_sensorMutualInfo {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ) :
    TauCeti.IsSubmodular (sensorMutualInfo K σ) :=
  isSubmodular_iff_incrementalValue_antitone.mpr fun _ _ hST _ hjT ↦
    incrementalValue_sensorMutualInfo_le_of_subset hK hσ hST hjT

/-- **Positive definiteness of the joint covariance of $(H_\Gamma X^n, H_{\mathcal{S}} X^n + Z^s)$**
(`\label{53}`, `\label{55}`, `main.tex:443-458`): for $\Sigma \succ 0$, $\sigma > 0$, and disjoint
subsets $\mathcal{S}$ and $\Gamma$,
$$\begin{pmatrix} H_\Gamma \Sigma H_\Gamma^\top & H_\Gamma \Sigma H_{\mathcal{S}}^\top \\
  H_{\mathcal{S}} \Sigma H_\Gamma^\top & H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s
\end{pmatrix} \succ 0.$$ -/
theorem posDef_jointSignalObsCov {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ)
    {S Γ : Finset V} (hdisj : Disjoint S Γ) :
    let B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
    (fromBlocks (subsetObsMatrix Γ * K * (subsetObsMatrix Γ)ᵀ) Bᵀ B
      (subsetObsCov K σ S)).PosDef := by
  dsimp only
  set B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
  have hK_symm : K.IsSymm := hK.isHermitian
  let emb : Γ ⊕ S → V := Sum.elim (fun k : Γ ↦ (k : V)) (fun i : S ↦ (i : V))
  have hemb_inj : Function.Injective emb := by
    rintro (k₁ | i₁) (k₂ | i₂) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exfalso
      change (k₁ : V) = (i₂ : V) at h
      exact Finset.disjoint_right.mp hdisj k₁.2 (h ▸ i₂.2)
    · exfalso
      change (i₁ : V) = (k₂ : V) at h
      exact Finset.disjoint_left.mp hdisj i₁.2 (h ▸ k₂.2)
    · exact congrArg Sum.inr (Subtype.ext h)
  have hdecomp :
      fromBlocks (subsetObsMatrix Γ * K * (subsetObsMatrix Γ)ᵀ) Bᵀ B (subsetObsCov K σ S) =
        K.submatrix emb emb +
          fromBlocks (0 : Matrix Γ Γ ℝ) 0 0 (σ ^ 2 • (1 : Matrix S S ℝ)) := by
    ext (k₁ | i₁) (k₂ | i₂)
    · simp [emb]
    · have hsym : K (i₂ : V) (k₁ : V) = K (k₁ : V) (i₂ : V) :=
        (congrFun (congrFun hK_symm (i₂ : V)) (k₁ : V)).symm
      simp [B, emb, hsym]
    · simp [B, emb]
    · simp [subsetObsCov_apply, emb, Matrix.one_apply]
  have hsub_pd : (K.submatrix emb emb).PosDef := hK.submatrix hemb_inj
  have hnoise_psd :
      (fromBlocks (0 : Matrix Γ Γ ℝ) 0 0 (σ ^ 2 • (1 : Matrix S S ℝ))).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [isHermitian_fromBlocks_iff]
      exact ⟨isHermitian_zero, by simp, by simp, (PosDef.one.smul (sq_pos_of_pos hσ)).isHermitian⟩
    · let x₂ : S → ℝ := x ∘ Sum.inr
      have hsplit :
          star x ⬝ᵥ (fromBlocks (0 : Matrix Γ Γ ℝ) 0 0 (σ ^ 2 • (1 : Matrix S S ℝ))) *ᵥ x =
            star x₂ ⬝ᵥ (σ ^ 2 • (1 : Matrix S S ℝ)) *ᵥ x₂ := by
        simp [dotProduct, mulVec, Fintype.sum_sum_type, x₂]
      rw [hsplit]
      exact (PosDef.one.smul (sq_pos_of_pos hσ)).posSemidef.dotProduct_mulVec_nonneg x₂
  rw [hdecomp]
  exact hsub_pd.add_posSemidef hnoise_psd

/-- **Positive definiteness of the conditional covariance Schur complement**
$B_{\Gamma|\mathcal{S}}$ (`\label{57}`, `main.tex:468-471`): for $\Sigma \succ 0$, $\sigma > 0$,
and disjoint subsets $\mathcal{S}$ and $\Gamma$,
$$B_{\Gamma|\mathcal{S}} := H_\Gamma \Sigma H_\Gamma^\top -
  H_\Gamma \Sigma H_{\mathcal{S}}^\top
  (H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s)^{-1}
  H_{\mathcal{S}} \Sigma H_\Gamma^\top \succ 0.$$ -/
theorem posDef_condCovSchur {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ)
    {S Γ : Finset V} (hdisj : Disjoint S Γ) :
    let B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
    (subsetObsMatrix Γ * K * (subsetObsMatrix Γ)ᵀ -
      Bᵀ * (subsetObsCov K σ S)⁻¹ * B).PosDef := by
  dsimp only
  set B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
  have hjoint := posDef_jointSignalObsCov hK hσ hdisj
  have hiff := (posDef_fromBlocks_iff_schur₂₂
    (A := subsetObsMatrix Γ * K * (subsetObsMatrix Γ)ᵀ)
    (B := Bᵀ) (D := subsetObsCov K σ S)).mp
  rw [transpose_transpose] at hiff
  exact (hiff hjoint).2

/-- **Schur-complement determinant bound for Condition (3)** (`\label{det_ineq_1}`, `\label{48}`,
`main.tex:405-430`): for $\Sigma \succ 0$, $\sigma > 0$, and disjoint subsets $\mathcal{S}$ and
$\Gamma$,
$$\det\left(H_\Gamma \Sigma H_\Gamma^\top + \sigma^2 I_\gamma -
  H_\Gamma \Sigma H_{\mathcal{S}}^\top
  (H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s)^{-1}
  H_{\mathcal{S}} \Sigma H_\Gamma^\top\right) \ge (\sigma^2)^{|\Gamma|}.$$ -/
theorem det_subsetObsCov_schur_ge_pow {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ)
    {S Γ : Finset V} (hdisj : Disjoint S Γ) :
    let B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
    (σ ^ 2) ^ Γ.card ≤
      (subsetObsCov K σ Γ - Bᵀ * (subsetObsCov K σ S)⁻¹ * B).det := by
  dsimp only
  set B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
  by_cases hΓ : Γ.Nonempty
  · have _ : Nonempty Γ := Finset.Nonempty.to_subtype hΓ
    let Aγ : Matrix Γ Γ ℝ := σ ^ 2 • (1 : Matrix Γ Γ ℝ)
    let Bγ : Matrix Γ Γ ℝ :=
      subsetObsMatrix Γ * K * (subsetObsMatrix Γ)ᵀ - Bᵀ * (subsetObsCov K σ S)⁻¹ * B
    have hAγ_pd : Aγ.PosDef := PosDef.one.smul (sq_pos_of_pos hσ)
    have hBγ_pd : Bγ.PosDef := posDef_condCovSchur hK hσ hdisj
    have hsum_eq : subsetObsCov K σ Γ - Bᵀ * (subsetObsCov K σ S)⁻¹ * B = Aγ + Bγ := by
      dsimp only [Aγ, Bγ]
      rw [subsetObsCov_def]
      abel
    have hdetAγ : Aγ.det = (σ ^ 2) ^ Γ.card := by
      dsimp only [Aγ]
      rw [det_smul, det_one, mul_one, Fintype.card_coe]
    have hlemma5 := det_add_ge_add_det_of_posSemidef hAγ_pd.posSemidef hBγ_pd.posSemidef
    have hBγ_pos : 0 < Bγ.det := hBγ_pd.det_pos
    rw [hsum_eq, ← hdetAγ]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hΓ
    subst hΓ
    simp

/-- **Normalized determinant monotonicity** (`\label{decreasing_ineq1}`,
`\label{decreasing_ineq2}`, `\label{decreasing_ineq3}`, `main.tex:391-416`): for $\Sigma \succ 0$,
$\sigma > 0$, and $\mathcal{S} \subseteq \mathcal{T}$,
$$\frac{1}{\sigma^{2 |\mathcal{S}|}}
  \det\left(H_{\mathcal{S}} \Sigma H_{\mathcal{S}}^\top + \sigma^2 I_s\right) \le
  \frac{1}{\sigma^{2 |\mathcal{T}|}}
  \det\left(H_{\mathcal{T}} \Sigma H_{\mathcal{T}}^\top + \sigma^2 I_t\right).$$ -/
theorem div_pow_det_subsetObsCov_mono {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ)
    {S T : Finset V} (hST : S ⊆ T) :
    1 / (σ ^ 2) ^ S.card * (subsetObsCov K σ S).det ≤
      1 / (σ ^ 2) ^ T.card * (subsetObsCov K σ T).det := by
  let Γ := T \ S
  have hdisj : Disjoint S Γ := Finset.disjoint_sdiff
  have hunion : S ∪ Γ = T := Finset.union_sdiff_of_subset hST
  have hcard : T.card = S.card + Γ.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hK_symm : K.IsSymm := hK.isHermitian
  set A := subsetObsCov K σ S
  set B := subsetObsMatrix S * K * (subsetObsMatrix Γ)ᵀ
  set D := subsetObsCov K σ Γ
  have hA_pd : A.PosDef := posDef_subsetObsCov hK hσ S
  have hdetT : (subsetObsCov K σ T).det = A.det * (D - Bᵀ * A⁻¹ * B).det := by
    rw [← hunion,
      ← det_submatrix_equiv_self (equivSumDisjointUnion hdisj) (subsetObsCov K σ (S ∪ Γ)),
      subsetObsCov_union_submatrix hK_symm σ hdisj,
      det_fromBlocks_of_isUnit₁₁ B Bᵀ D hA_pd.isUnit]
  have hschur_ge := det_subsetObsCov_schur_ge_pow hK hσ hdisj
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hpowS : 0 < (σ ^ 2) ^ S.card := pow_pos hσ2 S.card
  have hpowΓ : 0 < (σ ^ 2) ^ Γ.card := pow_pos hσ2 Γ.card
  have hcoef : 0 ≤ 1 / ((σ ^ 2) ^ S.card * (σ ^ 2) ^ Γ.card) * A.det :=
    (mul_pos (one_div_pos.mpr (mul_pos hpowS hpowΓ)) hA_pd.det_pos).le
  rw [hcard, pow_add, hdetT]
  calc
    1 / (σ ^ 2) ^ S.card * A.det =
        (1 / ((σ ^ 2) ^ S.card * (σ ^ 2) ^ Γ.card) * A.det) * (σ ^ 2) ^ Γ.card := by
      field_simp [hpowS.ne', hpowΓ.ne']
    _ ≤ (1 / ((σ ^ 2) ^ S.card * (σ ^ 2) ^ Γ.card) * A.det) * (D - Bᵀ * A⁻¹ * B).det :=
      mul_le_mul_of_nonneg_left hschur_ge hcoef
    _ = 1 / ((σ ^ 2) ^ S.card * (σ ^ 2) ^ Γ.card) * (A.det * (D - Bᵀ * A⁻¹ * B).det) := by
      ring

/-- **Theorem 1, Condition (3): Non-Decreasing Property of Mutual Information** (`\label{th1}`,
`\label{non-decreasing}`, `main.tex:89, 377-472`): for any positive-definite state covariance
$\Sigma \succ 0$ and noise standard deviation $\sigma > 0$, the Gaussian mutual information set
function $z(\mathcal{S}) = \mathrm{sensorMutualInfo}\,\Sigma\,\sigma\,\mathcal{S}$ is monotone
non-decreasing. -/
theorem monotone_sensorMutualInfo {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ) :
    Monotone (sensorMutualInfo K σ) := by
  intro S T hST
  rw [sensorMutualInfo_def, sensorMutualInfo_def]
  have hposS : 0 < 1 / (σ ^ 2) ^ S.card * (subsetObsCov K σ S).det :=
    mul_pos (one_div_pos.mpr (pow_pos (sq_pos_of_pos hσ) S.card)) (det_subsetObsCov_pos hK hσ S)
  have hlog := Real.log_le_log hposS (div_pow_det_subsetObsCov_mono hK hσ hST)
  linarith

/-- Strict monotonicity of `sensorMutualInfo K σ` when $\Sigma \succ 0$ and $\sigma > 0$: adding
any new sensor strictly increases mutual information (`main.tex:429, 469`). -/
theorem strictMono_sensorMutualInfo {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (sensorMutualInfo K σ) := by
  intro S T hST
  have hsub : S ⊆ T := hST.le
  obtain ⟨j, hjT, hjS⟩ := Finset.exists_of_ssubset hST
  have h1 : sensorMutualInfo K σ S < sensorMutualInfo K σ (insert j S) := by
    have hpos : 0 < incrementalValue (sensorMutualInfo K σ) j S := by
      rw [incrementalValue_sensorMutualInfo_eq_half_log_ratio hK hσ hjS,
        det_subsetObsCov_insert_div_eq_schurScalar hK hσ hjS]
      have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
      let j₀ : ({j} : Finset V) := ⟨j, Finset.mem_singleton_self j⟩
      let B : Matrix S (({j} : Finset V)) ℝ :=
        subsetObsMatrix S * K * (subsetObsMatrix {j})ᵀ
      have hdisj : Disjoint S ({j} : Finset V) := Finset.disjoint_singleton_right.mpr hjS
      have hschur_pd := posDef_condCovSchur hK hσ hdisj
      have hdet_pos : 0 < (subsetObsMatrix ({j} : Finset V) * K *
          (subsetObsMatrix ({j} : Finset V))ᵀ - Bᵀ * (subsetObsCov K σ S)⁻¹ * B).det :=
        hschur_pd.det_pos
      have hB : ∀ a : S, B a j₀ = crossCovVec K S j a := fun a ↦ by simp [B, j₀]
      have hjj :
          (subsetObsMatrix ({j} : Finset V) * K * (subsetObsMatrix ({j} : Finset V))ᵀ) j₀ j₀ =
            K j j := by
        rw [subsetObsMatrix_mul_mul_transpose]
        rfl
      have hdet_eq : (subsetObsMatrix ({j} : Finset V) * K *
          (subsetObsMatrix ({j} : Finset V))ᵀ - Bᵀ * (subsetObsCov K σ S)⁻¹ * B).det =
          K j j - crossCovVec K S j ⬝ᵥ ((subsetObsCov K σ S)⁻¹ *ᵥ crossCovVec K S j) := by
        rw [det_unique]
        have hdef : (default : ({j} : Finset V)) = j₀ := Unique.default_eq j₀
        rw [hdef]
        change
          (subsetObsMatrix ({j} : Finset V) * K * (subsetObsMatrix ({j} : Finset V))ᵀ) j₀ j₀ -
              (Bᵀ * (subsetObsCov K σ S)⁻¹ * B) j₀ j₀ =
            K j j - crossCovVec K S j ⬝ᵥ ((subsetObsCov K σ S)⁻¹ *ᵥ crossCovVec K S j)
        rw [hjj]
        congr 1
        simp only [Matrix.mul_apply, transpose_apply, hB, dotProduct, mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      rw [hdet_eq] at hdet_pos
      have hgt1 : 1 < 1 / σ ^ 2 *
          (K j j + σ ^ 2 -
            crossCovVec K S j ⬝ᵥ ((subsetObsCov K σ S)⁻¹ *ᵥ crossCovVec K S j)) := by
        rw [one_div_mul_eq_div, one_lt_div hσ2]
        linarith
      exact mul_pos (by norm_num) (Real.log_pos hgt1)
    rw [incrementalValue_def] at hpos
    linarith
  have h2 : sensorMutualInfo K σ (insert j S) ≤ sensorMutualInfo K σ T :=
    monotone_sensorMutualInfo hK hσ (Finset.insert_subset hjT hsub)
  exact h1.trans_le h2

/-- **Theorem 1 (`\label{th1}`, `main.tex:83-91`)**: under a nondegenerate multivariate Gaussian
state distribution $X^n \sim \mathcal{N}_n(\mu, \Sigma)$ with $\Sigma \succ 0$ and additive white
Gaussian noise $Z_i \sim \mathcal{N}(0, \sigma^2)$ with $\sigma > 0$, the mutual information
objective $z(\mathcal{S}) = f(H_{\mathcal{S}})$ satisfies:
1. $z(\emptyset) = 0$ (and $f(H) = 0$ for $H \in \mathcal{H}_0$);
2. $z$ is submodular;
3. $z$ is non-decreasing. -/
theorem theorem_one_sensorMutualInfo {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ) :
    sensorMutualInfo K σ ∅ = 0 ∧
      TauCeti.IsSubmodular (sensorMutualInfo K σ) ∧
      Monotone (sensorMutualInfo K σ) :=
  ⟨sensorMutualInfo_empty K σ,
    isSubmodular_sensorMutualInfo hK hσ,
    monotone_sensorMutualInfo hK hσ⟩

/-- Under $\Sigma \succ 0$ and $\sigma > 0$, `sensorMutualInfo K σ` is a normalized polymatroid
rank function (`IsPolymatroidFn`). -/
theorem isPolymatroidFn_sensorMutualInfo {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ) :
    IsPolymatroidFn (sensorMutualInfo K σ) :=
  ⟨sensorMutualInfo_empty K σ,
    monotone_sensorMutualInfo hK hσ,
    isSubmodular_sensorMutualInfo hK hσ⟩

/-- **Probabilistic Theorem 1 (`\label{th1}`, `main.tex:83-91`)**: for any probability space
carrying independent multivariate Gaussian state $X \sim \mathcal{N}(\mu, \Sigma)$
($\Sigma \succ 0$) and i.i.d. AWGN $Z \sim \mathcal{N}(0, \sigma^2 I_V)$ ($\sigma > 0$), the
true information-theoretic mutual information set function
$\mathcal{S} \mapsto I(X; (X_i + Z_i)_{i \in \mathcal{S}})$ (`mutualInfoRV` `.toReal`) vanishes
on $\emptyset$, is submodular, is monotone non-decreasing, and is strictly increasing. -/
theorem theorem_one_mutualInfoRV
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → V → ℝ} {μ : EuclideanSpace ℝ V} {K : Matrix V V ℝ} (hK : K.PosDef)
    {σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw (WithLp.toLp 2 ∘ X) (multivariateGaussian μ K) P)
    (hZ : HasLaw (WithLp.toLp 2 ∘ Z) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix V V ℝ))) P)
    (hXZ : IndepFun X Z P) :
    let mi : Finset V → ℝ := fun S ↦ (mutualInfoRV X (fun ω (i : S) ↦ X ω i + Z ω i) P).toReal
    mi ∅ = 0 ∧ TauCeti.IsSubmodular mi ∧ Monotone mi ∧ StrictMono mi := by
  intro mi
  have heq : mi = sensorMutualInfo K σ :=
    funext fun S ↦ toReal_mutualInfoRV_subsetObs_eq_sensorMutualInfo hK.posSemidef hσ hX hZ hXZ S
  rw [heq]
  exact ⟨sensorMutualInfo_empty K σ, isSubmodular_sensorMutualInfo hK hσ,
    monotone_sensorMutualInfo hK hσ, strictMono_sensorMutualInfo hK hσ⟩

end TheoremOneProof

/-! ### 2. Greedy sensor placement approximation guarantee and 3-node Gaussian benchmark -/

section GreedySensorPlacement

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The $k$-step greedy sensor placement subset $\mathcal{S}_G \subseteq \mathcal{V}$ obtained by
iteratively adjoining a sensor maximizing `sensorMutualInfo K σ (insert x S)` (`\label{max_1}`,
`main.tex:73, 93`). -/
noncomputable def greedySensorSet (K : Matrix V V ℝ) (σ : ℝ) (k : ℕ) : Finset V :=
  greedyPoolSet (fun x S ↦ sensorMutualInfo K σ (insert x S)) Finset.univ k

/-- Definitional formula for `greedySensorSet`. -/
theorem greedySensorSet_def (K : Matrix V V ℝ) (σ : ℝ) (k : ℕ) :
    greedySensorSet K σ k =
      greedyPoolSet (fun x S ↦ sensorMutualInfo K σ (insert x S)) Finset.univ k := by rfl

/-- The $k$-step greedy sensor placement selects at most $k$ sensors. -/
theorem card_greedySensorSet_le (K : Matrix V V ℝ) (σ : ℝ) (k : ℕ) :
    (greedySensorSet K σ k).card ≤ k :=
  card_greedyPoolSet_le _ Finset.univ k

/-- Under $\Sigma \succ 0$ and $\sigma > 0$, strict monotonicity of `sensorMutualInfo K σ` forces
each greedy iteration to pick a fresh sensor until all nodes are exhausted, so
$|\mathcal{S}_G| = \min(k, |\mathcal{V}|)$. -/
theorem card_greedySensorSet_eq_min {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ)
    (k : ℕ) :
    (greedySensorSet K σ k).card = min k (Fintype.card V) := by
  rw [greedySensorSet_def, greedyPoolSet_def]
  induction k with
  | zero =>
    rw [greedyPoolSeq_zero, Finset.card_empty, Nat.zero_min]
  | succ k ih =>
    set score : V → Finset V → ℝ := fun x S ↦ sensorMutualInfo K σ (insert x S)
    set S : Finset V := greedyPoolSeq score Finset.univ k
    rw [greedyPoolSeq_succ]
    by_cases hk : k < Fintype.card V
    · have hScard : S.card = k := by rw [ih, Nat.min_eq_left hk.le]
      have hne_univ : S ≠ Finset.univ := fun h ↦ by
        rw [h, Finset.card_univ] at hScard
        omega
      obtain ⟨y, hyS⟩ : ∃ y : V, y ∉ S := by
        by_contra h
        push Not at h
        exact hne_univ (Finset.eq_univ_iff_forall.mpr h)
      have huniv_ne : (Finset.univ : Finset V).Nonempty := ⟨y, Finset.mem_univ y⟩
      obtain ⟨m, _, hstep, hmax⟩ := exists_mem_greedyPoolStep (score := score) (S := S) huniv_ne
      have hmS : m ∉ S := by
        intro hmS
        have h1 : sensorMutualInfo K σ S < sensorMutualInfo K σ (insert y S) :=
          strictMono_sensorMutualInfo hK hσ (Finset.ssubset_insert hyS)
        have h2 : sensorMutualInfo K σ (insert y S) ≤ sensorMutualInfo K σ (insert m S) :=
          hmax y (Finset.mem_univ y)
        rw [Finset.insert_eq_of_mem hmS] at h2
        linarith
      rw [hstep, Finset.card_insert_of_notMem hmS, hScard, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
    · have hge : Fintype.card V ≤ k := Nat.le_of_not_lt hk
      have hScard : S.card = Fintype.card V := by rw [ih, Nat.min_eq_right hge]
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hScard
      have hnext : greedyPoolStep score Finset.univ S = Finset.univ := by
        apply Finset.Subset.antisymm (greedyPoolStep_subset (Finset.subset_univ S))
        calc
          (Finset.univ : Finset V) = S := hSuniv.symm
          _ ⊆ greedyPoolStep score Finset.univ S := subset_greedyPoolStep score Finset.univ S
      rw [hnext, Finset.card_univ, Nat.min_eq_right (le_trans hge (Nat.le_succ k))]

/-- For $k \le |\mathcal{V}|$, the $k$-step greedy sensor set selects exactly $k$ distinct
sensors. -/
theorem card_greedySensorSet_eq {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ)
    {k : ℕ} (hkV : k ≤ Fintype.card V) :
    (greedySensorSet K σ k).card = k := by
  rw [card_greedySensorSet_eq_min hK hσ k, Nat.min_eq_left hkV]

/-- **Nemhauser–Wolsey–Fisher Greedy Approximation Guarantee for Gaussian Sensor Placement**
(`\label{max_1}`, `main.tex:93`): under $\Sigma \succ 0$ and $\sigma > 0$, for $k \ge 1$ and any
sensor subset $\mathcal{T} \subseteq \mathcal{V}$ with $|\mathcal{T}| \le k$, the $k$-step greedy
solution $\mathcal{S}_G = \mathrm{greedySensorSet}\,\Sigma\,\sigma\,k$ achieves at least
$1 - \left(\frac{k - 1}{k}\right)^k$ (and at least $\frac{e - 1}{e} = 1 - e^{-1}$) times the
mutual information $z(\mathcal{T})$. -/
theorem greedy_sensorMutualInfo_approx {K : Matrix V V ℝ} (hK : K.PosDef) {σ : ℝ} (hσ : 0 < σ)
    {k : ℕ} (hk : 1 ≤ k) {T : Finset V} (hTk : T.card ≤ k) :
    (1 - (((k : ℝ) - 1) / (k : ℝ)) ^ k) * sensorMutualInfo K σ T ≤
        sensorMutualInfo K σ (greedySensorSet K σ k) ∧
      ((Real.exp 1 - 1) / Real.exp 1) * sensorMutualInfo K σ T ≤
        sensorMutualInfo K σ (greedySensorSet K σ k) := by
  have h0 : sensorMutualInfo K σ ∅ = 0 := sensorMutualInfo_empty K σ
  have hmono : Monotone (sensorMutualInfo K σ) := monotone_sensorMutualInfo hK hσ
  have hsub : TauCeti.IsSubmodular (sensorMutualInfo K σ) := isSubmodular_sensorMutualInfo hK hσ
  have hγ : submodularityRatio (sensorMutualInfo K σ) (greedySensorSet K σ k) k = 1 :=
    le_antisymm (submodularityRatio_le_one _ _ hk)
      (hsub.one_le_submodularityRatio_of_monotone hmono _ k)
  have hbounds := greedy_approx_of_submodularityRatio h0 hmono (Finset.univ : Finset V) hk
    (Finset.subset_univ T) hTk
  rw [← greedySensorSet_def, hγ] at hbounds
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac1 : 1 - (1 - 1 / (k : ℝ)) ^ k = 1 - (((k : ℝ) - 1) / (k : ℝ)) ^ k := by
    congr 2
    field_simp [hk_ne]
  have hfac2 : 1 - Real.exp (-1) = (Real.exp 1 - 1) / Real.exp 1 := by
    rw [Real.exp_neg, sub_div, div_self (Real.exp_pos 1).ne', one_div]
  rw [hfac1] at hbounds
  rw [hfac2] at hbounds
  exact hbounds

/-- **Probabilistic Greedy Approximation Guarantee (`\label{max_1}`, `main.tex:93`)**:
for genuine independent Gaussian state $X \sim \mathcal{N}(\mu, \Sigma)$ ($\Sigma \succ 0$) and
i.i.d. AWGN $Z \sim \mathcal{N}(0, \sigma^2 I_V)$ ($\sigma > 0$), the $k$-step greedy sensor set
$\mathcal{S}_G$ achieves at least $1 - \left(\frac{k-1}{k}\right)^k$ and $\frac{e-1}{e}$ of the
true random-variable mutual information $I(X; (X_i + Z_i)_{i \in \mathcal{T}})$ for every
$\mathcal{T} \subseteq \mathcal{V}$ with $|\mathcal{T}| \le k$. -/
theorem greedy_mutualInfoRV_approx
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → V → ℝ} {μ : EuclideanSpace ℝ V} {K : Matrix V V ℝ} (hK : K.PosDef)
    {σ : ℝ} (hσ : 0 < σ)
    (hX : HasLaw (WithLp.toLp 2 ∘ X) (multivariateGaussian μ K) P)
    (hZ : HasLaw (WithLp.toLp 2 ∘ Z) (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix V V ℝ))) P)
    (hXZ : IndepFun X Z P)
    {k : ℕ} (hk : 1 ≤ k) {T : Finset V} (hTk : T.card ≤ k) :
    (1 - (((k : ℝ) - 1) / (k : ℝ)) ^ k) *
          (mutualInfoRV X (fun ω (i : T) ↦ X ω i + Z ω i) P).toReal ≤
        (mutualInfoRV X (fun ω (i : greedySensorSet K σ k) ↦ X ω i + Z ω i) P).toReal ∧
      ((Real.exp 1 - 1) / Real.exp 1) *
          (mutualInfoRV X (fun ω (i : T) ↦ X ω i + Z ω i) P).toReal ≤
        (mutualInfoRV X (fun ω (i : greedySensorSet K σ k) ↦ X ω i + Z ω i) P).toReal := by
  rw [toReal_mutualInfoRV_subsetObs_eq_sensorMutualInfo hK.posSemidef hσ hX hZ hXZ T,
    toReal_mutualInfoRV_subsetObs_eq_sensorMutualInfo hK.posSemidef hσ hX hZ hXZ]
  exact greedy_sensorMutualInfo_approx hK hσ hk hTk

/-- **Asymptotic greedy approximation ratio (`main.tex:93`)**:
as $k \to \infty$, the Nemhauser–Wolsey–Fisher guarantee factor
$1 - \left(\frac{k - 1}{k}\right)^k$ converges to $\frac{e - 1}{e}$. -/
theorem tendsto_greedyApproxRatio :
    Filter.Tendsto (fun k : ℕ ↦ 1 - (((k : ℝ) - 1) / (k : ℝ)) ^ k) Filter.atTop
      (nhds ((Real.exp 1 - 1) / Real.exp 1)) := by
  have hlog : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.log (((k : ℝ) - 1) / (k : ℝ)))
      Filter.atTop (nhds (-1 : ℝ)) := by
    have hlow_lim : Filter.Tendsto (fun k : ℕ ↦ -1 - 1 / ((k : ℝ) - 1)) Filter.atTop
        (nhds (-1 : ℝ)) := by
      have hsub : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) - 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
      have hdiv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) - 1)) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop hsub
      simpa only [sub_zero] using (tendsto_const_nhds (x := (-1 : ℝ))).sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hlog_inv : Real.log ((k : ℝ) / ((k : ℝ) - 1)) ≤ (k : ℝ) / ((k : ℝ) - 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk0 hkm1)
      have hneg : Real.log (((k : ℝ) - 1) / (k : ℝ)) = -Real.log ((k : ℝ) / ((k : ℝ) - 1)) := by
        rw [← Real.log_inv, inv_div]
      have hrhs : (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) := by
        field_simp [hkm1.ne']
        ring
      have hmul : (k : ℝ) * (- (1 / ((k : ℝ) - 1))) ≤
          (k : ℝ) * Real.log (((k : ℝ) - 1) / (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hk0.le
        rw [hneg]
        linarith
      have hlhs : -1 - 1 / ((k : ℝ) - 1) = (k : ℝ) * (-(1 / ((k : ℝ) - 1))) := by
        field_simp [hkm1.ne']
        ring
      linarith
    · filter_upwards [Filter.eventually_ge_atTop 2] with k hk
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hlog_le : Real.log (((k : ℝ) - 1) / (k : ℝ)) ≤ ((k : ℝ) - 1) / (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hkm1 hk0)
      have hmul : (k : ℝ) * Real.log (((k : ℝ) - 1) / (k : ℝ)) ≤
          (k : ℝ) * (((k : ℝ) - 1) / (k : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hlog_le hk0.le
      have hrhs : (k : ℝ) * (((k : ℝ) - 1) / (k : ℝ) - 1) = -1 := by
        field_simp [hk0.ne']
        ring
      linarith
  have hexp : Filter.Tendsto (fun k : ℕ ↦ (((k : ℝ) - 1) / (k : ℝ)) ^ k) Filter.atTop
      (nhds (Real.exp (-1))) := by
    have hcomp := (Real.continuous_exp.tendsto (-1)).comp hlog
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hpos : 0 < ((k : ℝ) - 1) / (k : ℝ) := div_pos (by linarith) (by linarith)
    simp only [Function.comp_apply, Real.exp_nat_mul, Real.exp_log hpos]
  have hfac : 1 - Real.exp (-1) = (Real.exp 1 - 1) / Real.exp 1 := by
    rw [Real.exp_neg, sub_div, div_self (Real.exp_pos 1).ne', one_div]
  rw [← hfac]
  exact tendsto_const_nhds.sub hexp

end GreedySensorPlacement

section GreedyMatrixFeasibility

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- **Greedy observation matrix in $\mathcal{H}_k$ (`\label{max_1}`, `main.tex:73, 93`)**:
for $\Sigma \succ 0$, $\sigma > 0$, and $1 \le k \le |\mathcal{V}|$, there exists an observation
matrix $H_G \in \mathcal{H}_k$ (`linearObsMatrices V k`) whose matrix mutual information
$f(H_G)$ achieves at least $1 - \left(\frac{k - 1}{k}\right)^k$ and $\frac{e - 1}{e}$ times
$f(H_{\mathcal{T}})$ for every subset $\mathcal{T} \subseteq \mathcal{V}$ with
$|\mathcal{T}| \le k$. -/
theorem exists_greedy_linearObsMatrix_approx {K : Matrix V V ℝ} (hK : K.PosDef)
    {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    ∃ H_G : Matrix (Fin k) V ℝ,
      H_G ∈ linearObsMatrices V k ∧
        ∀ T : Finset V, T.card ≤ k →
          (1 - (((k : ℝ) - 1) / (k : ℝ)) ^ k) * matrixMutualInfo K σ (finSubsetObsMatrix T) ≤
              matrixMutualInfo K σ H_G ∧
            ((Real.exp 1 - 1) / Real.exp 1) * matrixMutualInfo K σ (finSubsetObsMatrix T) ≤
              matrixMutualInfo K σ H_G := by
  let S_G := greedySensorSet K σ k
  have hcard : S_G.card = k := card_greedySensorSet_eq hK hσ hkV
  let e : Fin k ≃ S_G := (S_G.orderIsoOfFin hcard).toEquiv
  let H_G : Matrix (Fin k) V ℝ := tupleObsMatrix fun j ↦ (e j : V)
  refine ⟨H_G, ?_, ?_⟩
  · rw [mem_linearObsMatrices_iff]
    exact ⟨S_G, hcard, mem_linearObsMatricesOn_iff.mpr ⟨fun j ↦ (e j : V), fun j ↦ (e j).2, rfl⟩⟩
  · intro T hTk
    rw [← sensorMutualInfo_eq_matrixMutualInfo_finSubsetObsMatrix K σ T,
      ← sensorMutualInfo_eq_matrixMutualInfo_of_equiv K σ S_G e]
    exact greedy_sensorMutualInfo_approx hK hσ hk hTk

end GreedyMatrixFeasibility

section ConcreteBenchmarkFin3

/-- Concrete non-diagonal positive-definite $3 \times 3$ covariance matrix on `Fin 3` with
diagonal variances $2$ and off-diagonal covariances $1$ (equicorrelated with $\rho = 1/2$:
$\Sigma = I_3 + \mathbf{1}\mathbf{1}^\top$). -/
def exampleCovFin3 : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.of fun _ _ ↦ 1

/-- Definitional formula for `exampleCovFin3`. -/
theorem exampleCovFin3_def :
    exampleCovFin3 = (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.of fun _ _ ↦ 1 := by rfl

/-- `exampleCovFin3` is positive definite ($\Sigma \in S_{++}^3$). -/
theorem posDef_exampleCovFin3 : exampleCovFin3.PosDef := by
  rw [exampleCovFin3_def]
  exact PosDef.one.add_posSemidef TauCeti.posSemidef_const_one

/-- Intended-domain verification on `Fin 3`: `exampleCovFin3` with $\sigma = 1 > 0$ satisfies all
hypotheses and conclusions of Theorem 1 (`\label{th1}`) and enjoys strict monotonicity
$0 = z(\emptyset) < z(\{0\}) < z(\{0, 1\}) < z(\{0, 1, 2\})$. -/
theorem sensorMutualInfo_exampleCovFin3_strict_chain :
    sensorMutualInfo exampleCovFin3 1 ∅ = 0 ∧
      TauCeti.IsSubmodular (sensorMutualInfo exampleCovFin3 1) ∧
      Monotone (sensorMutualInfo exampleCovFin3 1) ∧
      sensorMutualInfo exampleCovFin3 1 ∅ < sensorMutualInfo exampleCovFin3 1 {0} ∧
      sensorMutualInfo exampleCovFin3 1 {0} < sensorMutualInfo exampleCovFin3 1 {0, 1} ∧
      sensorMutualInfo exampleCovFin3 1 {0, 1} < sensorMutualInfo exampleCovFin3 1 {0, 1, 2} := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hthm := theorem_one_sensorMutualInfo posDef_exampleCovFin3 h1
  have hstrict := strictMono_sensorMutualInfo posDef_exampleCovFin3 h1
  refine ⟨hthm.1, hthm.2.1, hthm.2.2, ?_, ?_, ?_⟩
  · exact hstrict (by decide)
  · exact hstrict (by decide)
  · exact hstrict (by decide)

/-- Strict diminishing returns on the correlated 3-node Gaussian network `exampleCovFin3` with
$\sigma = 1$: adding node $2$ to $\{0\}$ yields strictly less mutual information gain than adding
node $2$ to $\emptyset$ ($\rho_2(\{0\}) = \frac{1}{2} \log(8/3) < \frac{1}{2} \log 3 =
\rho_2(\emptyset)$). -/
theorem incrementalValue_exampleCovFin3_strict_submodular :
    incrementalValue (sensorMutualInfo exampleCovFin3 1) (2 : Fin 3) {0} <
      incrementalValue (sensorMutualInfo exampleCovFin3 1) (2 : Fin 3) ∅ := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have h2_0 : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
  have h2_e : (2 : Fin 3) ∉ (∅ : Finset (Fin 3)) := Finset.notMem_empty 2
  rw [incrementalValue_sensorMutualInfo_eq_half_log_ratio posDef_exampleCovFin3 h1 h2_0,
    incrementalValue_sensorMutualInfo_eq_half_log_ratio posDef_exampleCovFin3 h1 h2_e,
    det_subsetObsCov_insert_div_eq_schurScalar posDef_exampleCovFin3 h1 h2_0,
    det_subsetObsCov_insert_div_eq_schurScalar posDef_exampleCovFin3 h1 h2_e]
  have hK02 : exampleCovFin3 0 2 = 1 := by simp [exampleCovFin3_def]
  have hq_empty : crossCovVec exampleCovFin3 ∅ 2 ⬝ᵥ
      ((subsetObsCov exampleCovFin3 1 ∅)⁻¹ *ᵥ crossCovVec exampleCovFin3 ∅ 2) = 0 := by
    simp [dotProduct]
  have hq_zero : 0 < crossCovVec exampleCovFin3 {0} 2 ⬝ᵥ
      ((subsetObsCov exampleCovFin3 1 {0})⁻¹ *ᵥ crossCovVec exampleCovFin3 {0} 2) := by
    have hpd := (posDef_subsetObsCov posDef_exampleCovFin3 h1 ({0} : Finset (Fin 3))).inv
    let v : ({0} : Finset (Fin 3)) → ℝ := crossCovVec exampleCovFin3 {0} 2
    have hv_ne : v ≠ 0 := by
      intro hv
      have h0 := congrFun hv ⟨0, Finset.mem_singleton_self 0⟩
      simp [v, hK02] at h0
    simpa [star_trivial] using hpd.dotProduct_mulVec_pos hv_ne
  have hschur_pos : 0 < exampleCovFin3 2 2 + 1 ^ 2 -
      crossCovVec exampleCovFin3 {0} 2 ⬝ᵥ
        ((subsetObsCov exampleCovFin3 1 {0})⁻¹ *ᵥ crossCovVec exampleCovFin3 {0} 2) :=
    schurScalar_pos posDef_exampleCovFin3 h1 h2_0
  have hlt : exampleCovFin3 2 2 + 1 ^ 2 -
      crossCovVec exampleCovFin3 {0} 2 ⬝ᵥ
        ((subsetObsCov exampleCovFin3 1 {0})⁻¹ *ᵥ crossCovVec exampleCovFin3 {0} 2) <
      exampleCovFin3 2 2 + 1 ^ 2 -
        crossCovVec exampleCovFin3 ∅ 2 ⬝ᵥ
          ((subsetObsCov exampleCovFin3 1 ∅)⁻¹ *ᵥ crossCovVec exampleCovFin3 ∅ 2) := by
    rw [hq_empty]
    linarith
  have hlog := Real.log_lt_log hschur_pos hlt
  have h11 : (1 : ℝ) / (1 : ℝ) ^ 2 = 1 := by norm_num
  rw [h11, one_mul, one_mul]
  linarith

end ConcreteBenchmarkFin3

end Papers.arxiv_2409_03541
