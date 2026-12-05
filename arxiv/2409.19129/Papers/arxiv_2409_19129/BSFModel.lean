module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Papers.arxiv_2409_19129.Asymptotics
public import Papers.arxiv_2409_19129.LaplacianSpectrum
public import Papers.arxiv_2409_19129.Notation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Bayesian Spanning Forest Model, Posterior Structure, and Nice Sets (`arXiv:2409.19129`)

Formalizes the Bayesian Spanning Forest (BSF) cluster weights, integrated partition posterior,
elementary examples, known-`K` expected Hamming distance bound, refinement ratio decomposition,
nested label oracle, clustering consistency equivalence, standing assumptions, nice sets, and
Gaussian-BSF threshold characterization from Yu Zheng, Leo L. Duan, and Arkaprava Roy,
*"Consistency of Graphical Model-based Clustering: Robust Clustering using Bayesian Spanning
Forest"* (`arXiv:2409.19129`, `CC0 1.0`). All results are proved under standard Lean axioms.

## Main declarations

* **Cluster weights**: `directedClusterWeight`,
  `directedClusterWeight_eq_sum_arborescenceWeightSum`, `symmClusterDet`,
  `symmClusterDet_singleton`, `symmClusterDet_nonneg`, `symmClusterDet_pos_of_pos`,
  `symmClusterWeight`, `directedClusterWeight_eq_symmClusterWeight`,
  `symmClusterWeight_const_root`, `symmClusterWeight_bounds_of_root_bounds`.
* **Partition weights and posteriors**: `bsfUnnormWeight`, `bsfUnnormWeightLabeled`,
  `bsfTotalWeightLabeled`, `bsfTotalWeightLabeled_eq_sum_finpartition`,
  `bsfTotalWeightLabeled_pos`, `bsfPosteriorLabeled`, `bsfPosterior`,
  `bsfPosterior_eq_factorial_mul_labeled`, `bsfPosterior_eq_sum_equivClass`,
  `sum_bsfPosterior_eq_one`, `bsfPosterior_nonneg`, `bsfPosterior_le_one`, `bsfMisclusterProb`,
  `bsfPosterior_compl_eq_one_sub`, `bsfMisclusterProb_eq_posterior_mul_sum_ratio`.
* **Elementary examples**: `bsfUnnormWeight_bot_const_root`, `bsfUnnormWeight_top_const_root`,
  `directedClusterWeight_fin_two`, `directedClusterWeight_fin_two_const_root`,
  `symmClusterDet_fin_two`, `directedClusterWeight_fin_two_symm`.
* **Known-`K` posterior and expected Hamming distance**: `bsfTotalWeightFixedK`,
  `bsfPosteriorFixedK`, `bsfExpectedHamming`, `bsfExpectedHamming_nonneg`,
  `bsfExpectedHamming_le_card`, `bsfExpectedHamming_le_card_mul_sum_ratio`.
* **Refinement ratio decomposition**: `bsfUnnormWeight_div_eq_refinement`,
  `bsfUnnormWeight_div_le_refinement`.
* **Label oracle, consistency, nice sets, and Gaussian-BSF**: `oraclePartition`,
  `oracleClusterCount`, `sameClusterPartition_oraclePartition_iff`, `oracleClusterCount_pos`,
  `oracleClusterCount_mono`, `oracleClusterCount_le`, `oraclePartition_restrict`,
  `IsClusteringConsistent`, `isClusteringConsistent_iff_expectation_tendsto_zero`,
  `SatisfiesAssump1`, `SatisfiesAssump1On`, `SatisfiesAssump2`, `InNiceSetFin`, `InNiceSetInf`,
  `niceSetFin`, `niceSetInf`, `inNiceSetFin_of_card_eq_one`, `gaussianBSFKernel`,
  `gaussianThresholdA`, `gaussianThresholdB`, `inNiceSetFin_gaussianBSFKernel_iff`,
  `niceSetFin_gaussianBSFKernel_eq`.

## Source correspondence

`main_bj.tex` (`arXiv:2409.19129`, `CC0 1.0`):
* Sections 2.2–2.3 (`L128–347`, Eqs. (1)–(4)): cluster weights, posteriors, and examples.
* Section 3.1 (`L354–392`): `oraclePartition`, `oracleClusterCount`, `oraclePartition_restrict`.
* Section 3.2 (`L410–557`, Def. 3.1, Lemma 3.2, Assumptions 1–2, Remark 4, Eqs. (5)–(6)):
  consistency, standing assumptions, nice sets, and Gaussian-BSF equivalence.
* Section 3.3 (`L592–611`) and Section S2 (`L1707–1712`, Eq. (S2.13)): fixed-`K` expected Hamming.
* Section 5.1 (`L868–877`) and Section S2 (`L1527–1536`, `L1622–1628`, Eqs. (S2.1), (S2.9)):
  refinement ratio decomposition and posterior odds factorization.
-/

public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2409_19129

/-! ### 1. Directed and Symmetric BSF Cluster Weights -/

section ClusterWeights

variable {α : Type*} [DecidableEq α]

/-- Directed BSF cluster weight on `A`: root-weighted sum of principal cofactors of the directed
outgoing Laplacian on `A`. -/
noncomputable def directedClusterWeight (r : α → ℝ) (f : α → α → ℝ) (A : Finset α) : ℝ :=
  ∑ r₀ : A, r r₀.1 *
    ((directedWeightLapMatrix (fun i j : A ↦ f i.1 j.1)).submatrix
      (fun x : {v : A // v ≠ r₀} ↦ x.1) (fun x : {v : A // v ≠ r₀} ↦ x.1)).det

/-- Definitional expansion of `directedClusterWeight`. -/
theorem directedClusterWeight_def (r : α → ℝ) (f : α → α → ℝ) (A : Finset α) :
    directedClusterWeight r f A =
      ∑ r₀ : A, r r₀.1 *
        ((directedWeightLapMatrix (fun i j : A ↦ f i.1 j.1)).submatrix
          (fun x : {v : A // v ≠ r₀} ↦ x.1) (fun x : {v : A // v ≠ r₀} ↦ x.1)).det := by rfl

/-- Directed BSF cluster weight equals the root-weighted sum of in-arborescence weight sums on
`completeLooplessDigraph A`. -/
theorem directedClusterWeight_eq_sum_arborescenceWeightSum
    (r : α → ℝ) (f : α → α → ℝ) (A : Finset α) :
    directedClusterWeight r f A =
      ∑ r₀ : A, r r₀.1 *
        (completeLooplessDigraph A).arborescenceWeightSum (fun e ↦ f e.1.1.1 e.1.2.1) r₀ := by
  rw [directedClusterWeight_def]
  exact Finset.sum_congr rfl fun r₀ _ ↦ by
    rw [det_submatrix_directedWeightLapMatrix_eq_arborescenceWeightSum]

/-- On a singleton cluster `{i}`, the directed cluster weight equals `r i`. -/
@[simp, grind =]
theorem directedClusterWeight_singleton (r : α → ℝ) (f : α → α → ℝ) (i : α) :
    directedClusterWeight r f {i} = r i := by
  rw [directedClusterWeight_def]
  have _ : Unique ({i} : Finset α) :=
    ⟨⟨⟨i, Finset.mem_singleton_self i⟩⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  rw [Fintype.sum_unique]
  have _ : IsEmpty {v : ({i} : Finset α) // v ≠ default} :=
    ⟨fun x ↦ x.2 (Subsingleton.elim x.1 default)⟩
  rw [Matrix.det_isEmpty, mul_one]
  exact congrArg r (Finset.mem_singleton.mp (default : ({i} : Finset α)).2)

/-- Symmetric BSF cluster determinant `det (L_A + |A|⁻¹ J)` for nonempty `A`, and `1` for `∅`. -/
noncomputable def symmClusterDet (f : α → α → ℝ) (A : Finset α) : ℝ :=
  if A.Nonempty then
    (weightLapMatrix (fun i j : A ↦ f i.1 j.1) + (A.card : ℝ)⁻¹ • allOnesMatrix A ℝ).det
  else 1

/-- Definitional expansion of `symmClusterDet`. -/
theorem symmClusterDet_def (f : α → α → ℝ) (A : Finset α) :
    symmClusterDet f A =
      if A.Nonempty then
        (weightLapMatrix (fun i j : A ↦ f i.1 j.1) + (A.card : ℝ)⁻¹ • allOnesMatrix A ℝ).det
      else 1 := by rfl

/-- Empty-set convention for `symmClusterDet`. -/
@[simp, grind =]
theorem symmClusterDet_empty (f : α → α → ℝ) : symmClusterDet f ∅ = 1 := by
  rw [symmClusterDet_def, ite_eq_right Finset.not_nonempty_empty]

/-- Expansion of `symmClusterDet` on a nonempty cluster `A`. -/
theorem symmClusterDet_of_nonempty (f : α → α → ℝ) {A : Finset α} (hA : A.Nonempty) :
    symmClusterDet f A =
      (weightLapMatrix (fun i j : A ↦ f i.1 j.1) + (A.card : ℝ)⁻¹ • allOnesMatrix A ℝ).det := by
  rw [symmClusterDet_def, ite_eq_left hA]

/-- On a singleton cluster `{i}`, `symmClusterDet f {i} = 1`. -/
@[simp, grind =]
theorem symmClusterDet_singleton (f : α → α → ℝ) (i : α) : symmClusterDet f {i} = 1 := by
  rw [symmClusterDet_of_nonempty f (Finset.singleton_nonempty i)]
  have _ : Unique ({i} : Finset α) :=
    ⟨⟨⟨i, Finset.mem_singleton_self i⟩⟩, fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply,
    Finset.card_singleton, Nat.cast_one, inv_one, mul_one, weightLapMatrix_apply_same]
  have herase : (Finset.univ : Finset ({i} : Finset α)).erase default = ∅ := by
    ext x; simp [Subsingleton.elim x default]
  rw [herase, Finset.sum_empty, zero_add]

/-- Principal minor identity on a nonempty cluster: for symmetric `f` on `A`, `symmClusterDet f A`
equals `A.card` times any principal `(r₀, r₀)` cofactor of `weightLapMatrix` on `A`. -/
theorem symmClusterDet_eq_card_mul_det_submatrix {f : α → α → ℝ} {A : Finset α}
    (hA : A.Nonempty) (hf : ∀ i ∈ A, ∀ j ∈ A, f i j = f j i) (r₀ : A) :
    symmClusterDet f A =
      (A.card : ℝ) *
        ((weightLapMatrix (fun i j : A ↦ f i.1 j.1)).submatrix
          (fun x : {v : A // v ≠ r₀} ↦ x.1) (fun x : {v : A // v ≠ r₀} ↦ x.1)).det := by
  rw [symmClusterDet_of_nonempty f hA]
  have _ : Nonempty A := hA.to_subtype
  let L : Matrix A A ℝ := weightLapMatrix (fun i j : A ↦ f i.1 j.1)
  have hsymm : ∀ i j : A, f i.1 j.1 = f j.1 i.1 := fun i j ↦ hf i.1 i.2 j.1 j.2
  have hL_herm : L.IsHermitian := isHermitian_weightLapMatrix hsymm
  have hL_one : L *ᵥ (fun _ ↦ 1) = 0 := weightLapMatrix_mulVec_one hsymm
  let lo : LinearOrder A :=
    LinearOrder.lift' (Fintype.equivFin A) (Fintype.equivFin A).injective
  have hdet :=
    @det_add_inv_card_smul_allOnes_eq_card_mul_det_submatrix A _ lo _ L hL_herm hL_one r₀
  let emb : Fin (Fintype.card A - 1) ↪o A := @SimpleGraph.eraseOrderEmb A _ lo r₀
  have h1 : (L + (A.card : ℝ)⁻¹ • allOnesMatrix A ℝ).det =
      (A.card : ℝ) * (L.submatrix emb emb).det := by
    rw [← Fintype.card_coe A]
    convert hdet
  change (L + (A.card : ℝ)⁻¹ • allOnesMatrix A ℝ).det = _
  rw [h1]
  congr 1
  let φ : Fin (Fintype.card A - 1) → {v : A // v ≠ r₀} :=
    fun k ↦ ⟨emb k, @SimpleGraph.eraseOrderEmb_ne A _ lo r₀ k⟩
  have hφ_inj : Function.Injective φ := fun _ _ h ↦
    emb.injective (by simpa [φ] using congrArg Subtype.val h)
  have hcard : Fintype.card (Fin (Fintype.card A - 1)) = Fintype.card {v : A // v ≠ r₀} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let e : Fin (Fintype.card A - 1) ≃ {v : A // v ≠ r₀} :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩)
  have hsub : L.submatrix emb emb =
      (L.submatrix (fun x : {v : A // v ≠ r₀} ↦ x.1)
        (fun x : {v : A // v ≠ r₀} ↦ x.1)).submatrix e e := by ext _ _; rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- `symmClusterDet f A` is nonnegative when `f` is symmetric and off-diagonal nonnegative on
`A`. -/
theorem symmClusterDet_nonneg_on {f : α → α → ℝ} {A : Finset α}
    (hf_symm : ∀ i ∈ A, ∀ j ∈ A, f i j = f j i)
    (hf_nonneg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 ≤ f i j) :
    0 ≤ symmClusterDet f A := by
  by_cases hA : A.Nonempty
  · rw [symmClusterDet_of_nonempty f hA]
    exact (posSemidef_weightLapMatrix_add_smul_allOnes (f := fun i j : A ↦ f i.1 j.1)
      (fun i j ↦ hf_symm i.1 i.2 j.1 j.2)
      (fun i j hij ↦ hf_nonneg i.1 i.2 j.1 j.2 (fun h ↦ hij (Subtype.ext h)))
      (inv_nonneg.mpr (Nat.cast_nonneg A.card))).det_nonneg
  · rw [symmClusterDet_def, ite_eq_right hA]; exact zero_le_one

/-- `symmClusterDet f A` is nonnegative for symmetric off-diagonal nonnegative weights `f`. -/
theorem symmClusterDet_nonneg {f : α → α → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) (A : Finset α) :
    0 ≤ symmClusterDet f A :=
  symmClusterDet_nonneg_on (fun i _ j _ ↦ hf_symm i j) (fun i _ j _ hij ↦ hf_nonneg i j hij)

/-- `symmClusterDet f A` is positive when `f` is symmetric and strictly positive on distinct pairs
in `A`. -/
theorem symmClusterDet_pos_on {f : α → α → ℝ} {A : Finset α}
    (hf_symm : ∀ i ∈ A, ∀ j ∈ A, f i j = f j i)
    (hf_pos : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 < f i j) :
    0 < symmClusterDet f A := by
  by_cases hA : A.Nonempty
  · rw [symmClusterDet_of_nonempty f hA]
    exact (posDef_weightLapMatrix_add_smul_allOnes_of_pos (w := fun i j : A ↦ f i.1 j.1)
      (fun i j ↦ hf_symm i.1 i.2 j.1 j.2)
      (fun i j hij ↦ hf_pos i.1 i.2 j.1 j.2 (fun h ↦ hij (Subtype.ext h)))
      (inv_pos.mpr (Nat.cast_pos.mpr hA.card_pos))).det_pos
  · rw [symmClusterDet_def, ite_eq_right hA]; exact zero_lt_one

/-- `symmClusterDet f A` is positive for symmetric strictly positive off-diagonal weights `f`. -/
theorem symmClusterDet_pos_of_pos {f : α → α → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) (hf_pos : ∀ i j, i ≠ j → 0 < f i j) (A : Finset α) :
    0 < symmClusterDet f A :=
  symmClusterDet_pos_on (fun i _ j _ ↦ hf_symm i j) (fun i _ j _ hij ↦ hf_pos i j hij)

/-- Symmetric BSF cluster weight: average root weight on `A` times `symmClusterDet f A` (or `1` on
`∅`). -/
noncomputable def symmClusterWeight (r : α → ℝ) (f : α → α → ℝ) (A : Finset α) : ℝ :=
  if A.Nonempty then ((∑ i ∈ A, r i) / (A.card : ℝ)) * symmClusterDet f A else 1

/-- Definitional expansion of `symmClusterWeight`. -/
theorem symmClusterWeight_def (r : α → ℝ) (f : α → α → ℝ) (A : Finset α) :
    symmClusterWeight r f A =
      if A.Nonempty then ((∑ i ∈ A, r i) / (A.card : ℝ)) * symmClusterDet f A else 1 := by rfl

/-- Empty-set convention for `symmClusterWeight`. -/
@[simp, grind =]
theorem symmClusterWeight_empty (r : α → ℝ) (f : α → α → ℝ) : symmClusterWeight r f ∅ = 1 := by
  rw [symmClusterWeight_def, ite_eq_right Finset.not_nonempty_empty]

/-- Expansion of `symmClusterWeight` on a nonempty cluster `A`. -/
theorem symmClusterWeight_of_nonempty (r : α → ℝ) (f : α → α → ℝ) {A : Finset α}
    (hA : A.Nonempty) :
    symmClusterWeight r f A = ((∑ i ∈ A, r i) / (A.card : ℝ)) * symmClusterDet f A := by
  rw [symmClusterWeight_def, ite_eq_left hA]

/-- On a singleton cluster `{i}`, `symmClusterWeight r f {i} = r i`. -/
@[simp, grind =]
theorem symmClusterWeight_singleton (r : α → ℝ) (f : α → α → ℝ) (i : α) :
    symmClusterWeight r f {i} = r i := by
  rw [symmClusterWeight_of_nonempty r f (Finset.singleton_nonempty i), symmClusterDet_singleton]
  simp

/-- For symmetric weights `f` and nonempty `A`, `directedClusterWeight` equals
`symmClusterWeight`. -/
theorem directedClusterWeight_eq_symmClusterWeight (r : α → ℝ) {f : α → α → ℝ}
    (hf : ∀ i j, f i j = f j i) {A : Finset α} (hA : A.Nonempty) :
    directedClusterWeight r f A = symmClusterWeight r f A := by
  rw [directedClusterWeight_def, symmClusterWeight_of_nonempty r f hA]
  have hcard_ne : (A.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA.card_pos).ne'
  have hL : directedWeightLapMatrix (fun i j : A ↦ f i.1 j.1) =
      weightLapMatrix (fun i j : A ↦ f i.1 j.1) :=
    (weightLapMatrix_eq_directedWeightLapMatrix_of_symm (fun i j ↦ hf i.1 j.1)).symm
  have hminor : ∀ r₀ : A,
      ((directedWeightLapMatrix (fun i j : A ↦ f i.1 j.1)).submatrix
        (fun x : {v : A // v ≠ r₀} ↦ x.1) (fun x : {v : A // v ≠ r₀} ↦ x.1)).det =
        symmClusterDet f A / (A.card : ℝ) := fun r₀ ↦ by
    rw [hL, symmClusterDet_eq_card_mul_det_submatrix hA (fun i _ j _ ↦ hf i j) r₀,
      mul_div_cancel_left₀ _ hcard_ne]
  calc ∑ r₀ : A, r r₀.1 *
        ((directedWeightLapMatrix (fun i j : A ↦ f i.1 j.1)).submatrix
          (fun x : {v : A // v ≠ r₀} ↦ x.1) (fun x : {v : A // v ≠ r₀} ↦ x.1)).det
      = ∑ r₀ : A, r r₀.1 * (symmClusterDet f A / (A.card : ℝ)) :=
          Finset.sum_congr rfl fun r₀ _ ↦ by rw [hminor r₀]
    _ = (∑ r₀ : A, r r₀.1) * (symmClusterDet f A / (A.card : ℝ)) := (Finset.sum_mul ..).symm
    _ = ((∑ i ∈ A, r i) / (A.card : ℝ)) * symmClusterDet f A := by
          rw [Finset.sum_coe_sort A r]; ring

/-- Under constant root kernel `r ≡ δ`, `symmClusterWeight (fun _ ↦ δ) f A` equals
`δ * symmClusterDet f A` for nonempty `A`. -/
theorem symmClusterWeight_const_root (δ : ℝ) (f : α → α → ℝ) {A : Finset α} (hA : A.Nonempty) :
    symmClusterWeight (fun _ ↦ δ) f A = δ * symmClusterDet f A := by
  have hcard_ne : (A.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA.card_pos).ne'
  rw [symmClusterWeight_of_nonempty _ f hA, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard_ne]

/-- Two-sided cluster weight bounds from pointwise bounds `C₁ * δ ≤ r i ≤ C₂ * δ`. -/
theorem symmClusterWeight_bounds_of_root_bounds {r : α → ℝ} {f : α → α → ℝ} {A : Finset α}
    {C₁ C₂ δ : ℝ} (hA : A.Nonempty) (hr : ∀ i ∈ A, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ)
    (hdet : 0 ≤ symmClusterDet f A) :
    C₁ * δ * symmClusterDet f A ≤ symmClusterWeight r f A ∧
      symmClusterWeight r f A ≤ C₂ * δ * symmClusterDet f A := by
  rw [symmClusterWeight_of_nonempty r f hA]
  have hcard : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hlo : C₁ * δ ≤ (∑ i ∈ A, r i) / (A.card : ℝ) := by
    rw [le_div_iff₀ hcard, mul_comm]
    calc (A.card : ℝ) * (C₁ * δ) = ∑ _i ∈ A, C₁ * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ A, r i := Finset.sum_le_sum fun i hi ↦ (hr i hi).1
  have hhi : (∑ i ∈ A, r i) / (A.card : ℝ) ≤ C₂ * δ := by
    rw [div_le_iff₀ hcard, mul_comm]
    calc ∑ i ∈ A, r i ≤ ∑ _i ∈ A, C₂ * δ := Finset.sum_le_sum fun i hi ↦ (hr i hi).2
      _ = (A.card : ℝ) * (C₂ * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨mul_le_mul_of_nonneg_right hlo hdet, mul_le_mul_of_nonneg_right hhi hdet⟩

/-- Nonnegativity of `symmClusterWeight r f A`. -/
theorem symmClusterWeight_nonneg {r : α → ℝ} {f : α → α → ℝ} {A : Finset α}
    (hr : ∀ i ∈ A, 0 ≤ r i) (hdet : 0 ≤ symmClusterDet f A) : 0 ≤ symmClusterWeight r f A := by
  by_cases hA : A.Nonempty
  · rw [symmClusterWeight_of_nonempty r f hA]
    exact mul_nonneg (div_nonneg (Finset.sum_nonneg hr) (Nat.cast_nonneg _)) hdet
  · rw [symmClusterWeight_def, ite_eq_right hA]; exact zero_le_one

/-- Strict positivity of `symmClusterWeight r f A`. -/
theorem symmClusterWeight_pos {r : α → ℝ} {f : α → α → ℝ} {A : Finset α}
    (hr : ∀ i ∈ A, 0 < r i) (hdet : 0 < symmClusterDet f A) : 0 < symmClusterWeight r f A := by
  by_cases hA : A.Nonempty
  · rw [symmClusterWeight_of_nonempty r f hA]
    exact mul_pos (div_pos (Finset.sum_pos hr hA) (Nat.cast_pos.mpr hA.card_pos)) hdet
  · rw [symmClusterWeight_def, ite_eq_right hA]; exact zero_lt_one

end ClusterWeights

/-! ### 2. Unnormalized Partition Weights, Normalizing Constant, and Posteriors -/

section BSFPosterior

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Unnormalized BSF posterior weight of an unordered partition `P` of `Finset.univ`. -/
noncomputable def bsfUnnormWeight (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (P : Finpartition (Finset.univ : Finset α)) : ℝ :=
  lam ^ P.parts.card * ∏ A ∈ P.parts, symmClusterWeight r f A

/-- Definitional expansion of `bsfUnnormWeight`. -/
theorem bsfUnnormWeight_def (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (P : Finpartition (Finset.univ : Finset α)) :
    bsfUnnormWeight r f lam P = lam ^ P.parts.card * ∏ A ∈ P.parts, symmClusterWeight r f A := by
  rfl

/-- Constant-root factorization of `bsfUnnormWeight`. -/
theorem bsfUnnormWeight_const_root (δ : ℝ) (f : α → α → ℝ) (lam : ℝ)
    (P : Finpartition (Finset.univ : Finset α)) :
    bsfUnnormWeight (fun _ ↦ δ) f lam P =
      (δ * lam) ^ P.parts.card * ∏ A ∈ P.parts, symmClusterDet f A := by
  rw [bsfUnnormWeight_def]
  have hprod : ∏ A ∈ P.parts, symmClusterWeight (fun _ ↦ δ) f A =
      δ ^ P.parts.card * ∏ A ∈ P.parts, symmClusterDet f A := by
    rw [Finset.prod_congr rfl fun A hA ↦
      symmClusterWeight_const_root δ f (P.nonempty_of_mem_parts hA),
      Finset.prod_mul_distrib, Finset.prod_const]
  rw [hprod, mul_pow]; ring

/-- Nonnegativity of `bsfUnnormWeight`. -/
theorem bsfUnnormWeight_nonneg {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) (P : Finpartition (Finset.univ : Finset α)) :
    0 ≤ bsfUnnormWeight r f lam P := by
  rw [bsfUnnormWeight_def]
  exact mul_nonneg (pow_nonneg hlam _) (Finset.prod_nonneg fun A _ ↦
    symmClusterWeight_nonneg (fun i _ ↦ hr i) (symmClusterDet_nonneg hf_symm hf_nonneg A))

/-- Positivity of `bsfUnnormWeight` when all cluster determinants of `P` are positive. -/
theorem bsfUnnormWeight_pos {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    {P : Finpartition (Finset.univ : Finset α)} (hlam : 0 < lam) (hr : ∀ i, 0 < r i)
    (hdet : ∀ A ∈ P.parts, 0 < symmClusterDet f A) : 0 < bsfUnnormWeight r f lam P := by
  rw [bsfUnnormWeight_def]
  exact mul_pos (pow_pos hlam _)
    (Finset.prod_pos fun A hA ↦ symmClusterWeight_pos (fun i _ ↦ hr i) (hdet A hA))

/-- Unnormalized BSF weight of a labeled `K`-partition `V`. -/
noncomputable def bsfUnnormWeightLabeled {K : ℕ} (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (V : LabeledPartition α K) : ℝ :=
  bsfUnnormWeight r f lam V.toFinpartition

theorem bsfUnnormWeightLabeled_def {K : ℕ} (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ) :
    bsfUnnormWeightLabeled (K := K) r f lam =
      fun V ↦ bsfUnnormWeight r f lam V.toFinpartition := by rfl

@[simp, grind =]
theorem bsfUnnormWeightLabeled_apply {K : ℕ} (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (V : LabeledPartition α K) :
    bsfUnnormWeightLabeled r f lam V = bsfUnnormWeight r f lam V.toFinpartition := by rfl

/-- `bsfUnnormWeightLabeled` is invariant under label permutations. -/
theorem bsfUnnormWeightLabeled_permuteLabels {K : ℕ} (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (V : LabeledPartition α K) (ψ : Equiv.Perm (Fin K)) :
    bsfUnnormWeightLabeled r f lam (V.permuteLabels ψ) = bsfUnnormWeightLabeled r f lam V := by
  rw [bsfUnnormWeightLabeled_apply, bsfUnnormWeightLabeled_apply,
    LabeledPartition.toFinpartition_permuteLabels]

/-- Summing `bsfUnnormWeightLabeled` over all labeled `K`-partitions equals `K!` times the sum
over unordered `K`-part `Finpartition`s. -/
theorem sum_bsfUnnormWeightLabeled_eq_factorial_mul (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (K : ℕ) :
    ∑ V : LabeledPartition α K, bsfUnnormWeightLabeled r f lam V =
      (K.factorial : ℝ) *
        ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset α))).filter
          (fun P ↦ P.parts.card = K), bsfUnnormWeight r f lam P := by
  classical
  have hmaps : ∀ V ∈ (Finset.univ : Finset (LabeledPartition α K)),
      V.toFinpartition ∈
        (Finset.univ : Finset (Finpartition (Finset.univ : Finset α))).filter
          (fun P ↦ P.parts.card = K) := fun V _ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.card_toFinpartition_parts⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hPK : P.parts.card = K := (Finset.mem_filter.mp hP).2
  let V₀ : LabeledPartition α K := (LabeledPartition.fromFinpartition P).cast hPK
  have hV₀ : V₀.toFinpartition = P := by
    rw [LabeledPartition.toFinpartition_cast, LabeledPartition.toFinpartition_fromFinpartition]
  rw [LabeledPartition.sum_equivClass_of_permInvariant
    (bsfUnnormWeightLabeled_permuteLabels r f lam) hV₀, bsfUnnormWeightLabeled_apply, hV₀]

/-- Total normalizing constant over all labeled `K`-partitions for `1 ≤ K ≤ Fintype.card α`. -/
noncomputable def bsfTotalWeightLabeled (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ) : ℝ :=
  ∑ K ∈ Finset.Icc 1 (Fintype.card α),
    ∑ V : LabeledPartition α K, bsfUnnormWeightLabeled r f lam V

theorem bsfTotalWeightLabeled_def (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ) :
    bsfTotalWeightLabeled r f lam =
      ∑ K ∈ Finset.Icc 1 (Fintype.card α),
        ∑ V : LabeledPartition α K, bsfUnnormWeightLabeled r f lam V := by rfl

/-- Grouping labeled partitions by equivalence class expresses `bsfTotalWeightLabeled` as the
factorial-weighted sum over unordered `Finpartition`s of `Finset.univ`. -/
theorem bsfTotalWeightLabeled_eq_sum_finpartition [Nonempty α]
    (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ) :
    bsfTotalWeightLabeled r f lam =
      ∑ P : Finpartition (Finset.univ : Finset α),
        (P.parts.card.factorial : ℝ) * bsfUnnormWeight r f lam P := by
  classical
  rw [bsfTotalWeightLabeled_def]
  have hK : ∀ K ∈ Finset.Icc 1 (Fintype.card α),
      ∑ V : LabeledPartition α K, bsfUnnormWeightLabeled r f lam V =
        ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset α))).filter
          (fun P ↦ P.parts.card = K),
          (P.parts.card.factorial : ℝ) * bsfUnnormWeight r f lam P := fun K _ ↦ by
    rw [sum_bsfUnnormWeightLabeled_eq_factorial_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
  rw [Finset.sum_congr rfl hK]
  have hmapsP : ∀ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset α))),
      P.parts.card ∈ Finset.Icc 1 (Fintype.card α) := fun P _ ↦
    Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by
      have hsup := P.sup_parts
      rw [Finset.card_eq_zero.mp h0, Finset.sup_empty] at hsup
      exact Finset.univ_nonempty.ne_empty hsup.symm,
      by simpa [Finset.card_univ] using P.card_parts_le_card⟩
  exact Finset.sum_fiberwise_of_maps_to hmapsP _

/-- Nonnegativity of `bsfTotalWeightLabeled`. -/
theorem bsfTotalWeightLabeled_nonneg [Nonempty α] {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) : 0 ≤ bsfTotalWeightLabeled r f lam := by
  rw [bsfTotalWeightLabeled_eq_sum_finpartition]
  exact Finset.sum_nonneg fun P _ ↦
    mul_nonneg (Nat.cast_nonneg _) (bsfUnnormWeight_nonneg hlam hr hf_symm hf_nonneg P)

/-- Positivity of `bsfTotalWeightLabeled`, witnessed by the discrete singleton partition `⊥`. -/
theorem bsfTotalWeightLabeled_pos [Nonempty α] {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hr : ∀ i, 0 < r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) : 0 < bsfTotalWeightLabeled r f lam := by
  rw [bsfTotalWeightLabeled_eq_sum_finpartition]
  refine Finset.sum_pos' (fun P _ ↦
    mul_nonneg (Nat.cast_nonneg _) (bsfUnnormWeight_nonneg hlam.le (fun i ↦ (hr i).le)
      hf_symm hf_nonneg P)) ⟨⊥, Finset.mem_univ _, ?_⟩
  refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (bsfUnnormWeight_pos hlam hr fun A hA ↦ ?_)
  rw [Finpartition.parts_bot, Finset.mem_map] at hA
  rcases hA with ⟨i, _, rfl⟩
  change 0 < symmClusterDet f {i}
  rw [symmClusterDet_singleton]; exact zero_lt_one

/-- Integrated BSF posterior probability `Π*(V_n = V | y)` of a labeled partition `V`. -/
noncomputable def bsfPosteriorLabeled {K : ℕ} (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (V : LabeledPartition α K) : ℝ :=
  bsfUnnormWeightLabeled r f lam V / bsfTotalWeightLabeled r f lam

/-- Definitional expansion of `bsfPosteriorLabeled`. -/
theorem bsfPosteriorLabeled_def {K : ℕ} (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (V : LabeledPartition α K) :
    bsfPosteriorLabeled r f lam V =
      bsfUnnormWeightLabeled r f lam V / bsfTotalWeightLabeled r f lam := by rfl

/-- `bsfPosteriorLabeled` is invariant under label permutations. -/
theorem bsfPosteriorLabeled_permuteLabels {K : ℕ} (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (V : LabeledPartition α K) (ψ : Equiv.Perm (Fin K)) :
    bsfPosteriorLabeled r f lam (V.permuteLabels ψ) = bsfPosteriorLabeled r f lam V := by
  rw [bsfPosteriorLabeled_def, bsfPosteriorLabeled_def, bsfUnnormWeightLabeled_permuteLabels]

/-- Integrated BSF posterior probability `Π(V_n ~ P | y)` of an unordered partition `P`. -/
noncomputable def bsfPosterior (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (P : Finpartition (Finset.univ : Finset α)) : ℝ :=
  ((P.parts.card.factorial : ℝ) * bsfUnnormWeight r f lam P) / bsfTotalWeightLabeled r f lam

/-- Definitional expansion of `bsfPosterior`. -/
theorem bsfPosterior_def (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (P : Finpartition (Finset.univ : Finset α)) :
    bsfPosterior r f lam P =
      ((P.parts.card.factorial : ℝ) * bsfUnnormWeight r f lam P) /
        bsfTotalWeightLabeled r f lam := by rfl

/-- The unordered posterior equals `K!` times the labeled posterior of any `K`-partition
representative. -/
theorem bsfPosterior_eq_factorial_mul_labeled {K : ℕ} (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (V : LabeledPartition α K) :
    bsfPosterior r f lam V.toFinpartition =
      (K.factorial : ℝ) * bsfPosteriorLabeled r f lam V := by
  rw [bsfPosterior_def, bsfPosteriorLabeled_def, V.card_toFinpartition_parts,
    bsfUnnormWeightLabeled_apply, mul_div_assoc]

/-- The unordered posterior of `P` equals the sum of labeled posteriors over its equivalence
class. -/
theorem bsfPosterior_eq_sum_equivClass {K : ℕ} (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (P : Finpartition (Finset.univ : Finset α)) (hP : P.parts.card = K) :
    bsfPosterior r f lam P =
      ∑ V ∈ Finset.univ.filter (fun V : LabeledPartition α K ↦ V.toFinpartition = P),
        bsfPosteriorLabeled r f lam V := by
  let V₀ : LabeledPartition α K := (LabeledPartition.fromFinpartition P).cast hP
  have hV₀ : V₀.toFinpartition = P := by
    rw [LabeledPartition.toFinpartition_cast, LabeledPartition.toFinpartition_fromFinpartition]
  rw [LabeledPartition.sum_equivClass_of_permInvariant
    (bsfPosteriorLabeled_permuteLabels r f lam) hV₀, ← bsfPosterior_eq_factorial_mul_labeled, hV₀]

/-- The unordered posterior probabilities sum to `1` when the normalizing constant is nonzero. -/
theorem sum_bsfPosterior_eq_one [Nonempty α] {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hZ : bsfTotalWeightLabeled r f lam ≠ 0) :
    ∑ P : Finpartition (Finset.univ : Finset α), bsfPosterior r f lam P = 1 := by
  simp only [bsfPosterior_def]
  rw [← Finset.sum_div, ← bsfTotalWeightLabeled_eq_sum_finpartition, div_self hZ]

/-- Each unordered posterior probability is nonnegative. -/
theorem bsfPosterior_nonneg [Nonempty α] {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) (P : Finpartition (Finset.univ : Finset α)) :
    0 ≤ bsfPosterior r f lam P := by
  rw [bsfPosterior_def]
  exact div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (bsfUnnormWeight_nonneg hlam hr hf_symm hf_nonneg P))
    (bsfTotalWeightLabeled_nonneg hlam hr hf_symm hf_nonneg)

/-- Each unordered posterior probability is at most `1`. -/
theorem bsfPosterior_le_one [Nonempty α] {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) (P : Finpartition (Finset.univ : Finset α)) :
    bsfPosterior r f lam P ≤ 1 := by
  rw [bsfPosterior_def]
  by_cases hZ : bsfTotalWeightLabeled r f lam = 0
  · rw [hZ, div_zero]; exact zero_le_one
  · have hZpos : 0 < bsfTotalWeightLabeled r f lam :=
      lt_of_le_of_ne (bsfTotalWeightLabeled_nonneg hlam hr hf_symm hf_nonneg) (Ne.symm hZ)
    rw [div_le_one hZpos, bsfTotalWeightLabeled_eq_sum_finpartition]
    exact Finset.single_le_sum
      (f := fun Q : Finpartition (Finset.univ : Finset α) ↦
        (Q.parts.card.factorial : ℝ) * bsfUnnormWeight r f lam Q)
      (fun Q _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (bsfUnnormWeight_nonneg hlam hr hf_symm hf_nonneg Q))
      (Finset.mem_univ P)

/-- Posterior misclustering probability `Π(V_n ≁ P₀ | y)` relative to `P₀`. -/
noncomputable def bsfMisclusterProb (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (P₀ : Finpartition (Finset.univ : Finset α)) : ℝ :=
  ∑ P ∈ Finset.univ.erase P₀, bsfPosterior r f lam P

/-- Definitional expansion of `bsfMisclusterProb`. -/
theorem bsfMisclusterProb_def (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (P₀ : Finpartition (Finset.univ : Finset α)) :
    bsfMisclusterProb r f lam P₀ = ∑ P ∈ Finset.univ.erase P₀, bsfPosterior r f lam P := by rfl

/-- Complement identity: `bsfMisclusterProb r f lam P₀ = 1 - bsfPosterior r f lam P₀`. -/
theorem bsfPosterior_compl_eq_one_sub [Nonempty α] {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hZ : bsfTotalWeightLabeled r f lam ≠ 0) (P₀ : Finpartition (Finset.univ : Finset α)) :
    bsfMisclusterProb r f lam P₀ = 1 - bsfPosterior r f lam P₀ := by
  rw [bsfMisclusterProb_def]
  have hsum := sum_bsfPosterior_eq_one hZ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P₀)] at hsum
  linarith

/-- Nonnegativity of `bsfMisclusterProb`. -/
theorem bsfMisclusterProb_nonneg [Nonempty α] {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) (P₀ : Finpartition (Finset.univ : Finset α)) :
    0 ≤ bsfMisclusterProb r f lam P₀ := by
  rw [bsfMisclusterProb_def]
  exact Finset.sum_nonneg fun P _ ↦ bsfPosterior_nonneg hlam hr hf_symm hf_nonneg P

/-- Upper bound `bsfMisclusterProb r f lam P₀ ≤ 1`. -/
theorem bsfMisclusterProb_le_one [Nonempty α] {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) (P₀ : Finpartition (Finset.univ : Finset α)) :
    bsfMisclusterProb r f lam P₀ ≤ 1 := by
  by_cases hZ : bsfTotalWeightLabeled r f lam = 0
  · rw [bsfMisclusterProb_def,
      Finset.sum_eq_zero fun P _ ↦ by rw [bsfPosterior_def, hZ, div_zero]]
    exact zero_le_one
  · rw [bsfPosterior_compl_eq_one_sub hZ P₀]
    linarith [bsfPosterior_nonneg hlam hr hf_symm hf_nonneg P₀]

/-- Posterior ratio factorization for the misclustering probability. -/
theorem bsfMisclusterProb_eq_posterior_mul_sum_ratio {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    {P₀ : Finpartition (Finset.univ : Finset α)} (hw₀ : bsfUnnormWeight r f lam P₀ ≠ 0) :
    bsfMisclusterProb r f lam P₀ =
      bsfPosterior r f lam P₀ *
        ∑ P ∈ Finset.univ.erase P₀,
          ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
            (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀) := by
  rw [bsfMisclusterProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [bsfPosterior_def, bsfPosterior_def]
  have hfac : (P₀.parts.card.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  field_simp [hfac, hw₀]

/-- Posterior odds ratio expressed as a sum of factorial-weighted unnormalized weight ratios. -/
theorem bsfMisclusterProb_div_posterior {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    {P₀ : Finpartition (Finset.univ : Finset α)} (hp₀ : bsfPosterior r f lam P₀ ≠ 0) :
    bsfMisclusterProb r f lam P₀ / bsfPosterior r f lam P₀ =
      ∑ P ∈ Finset.univ.erase P₀,
        ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
          (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀) := by
  have hw₀ : bsfUnnormWeight r f lam P₀ ≠ 0 := fun h ↦
    hp₀ (by rw [bsfPosterior_def, h, mul_zero, zero_div])
  rw [bsfMisclusterProb_eq_posterior_mul_sum_ratio hw₀, mul_div_cancel_left₀ _ hp₀]

/-- Upper bound on `bsfMisclusterProb` by the sum of factorial-weighted unnormalized weight
ratios. -/
theorem bsfMisclusterProb_le_sum_ratio [Nonempty α] {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) {P₀ : Finpartition (Finset.univ : Finset α)}
    (hw₀ : 0 < bsfUnnormWeight r f lam P₀) :
    bsfMisclusterProb r f lam P₀ ≤
      ∑ P ∈ Finset.univ.erase P₀,
        ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
          (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀) := by
  rw [bsfMisclusterProb_eq_posterior_mul_sum_ratio hw₀.ne']
  have hsum : 0 ≤ ∑ P ∈ Finset.univ.erase P₀,
      ((P.parts.card.factorial : ℝ) / (P₀.parts.card.factorial : ℝ)) *
        (bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀) :=
    Finset.sum_nonneg fun P _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (bsfUnnormWeight_nonneg hlam hr hf_symm hf_nonneg P) hw₀.le)
  exact (mul_le_mul_of_nonneg_right
    (bsfPosterior_le_one hlam hr hf_symm hf_nonneg P₀) hsum).trans_eq (one_mul _)

end BSFPosterior

/-! ### 3. Three Elementary BSF Examples -/

section ElementaryExamples

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Elementary example (`K = n`, all singletons): `bsfUnnormWeight (fun _ ↦ δ) f lam ⊥ =
(δ * lam) ^ Fintype.card α`. -/
theorem bsfUnnormWeight_bot_const_root (δ : ℝ) (f : α → α → ℝ) (lam : ℝ) :
    bsfUnnormWeight (fun _ ↦ δ) f lam (⊥ : Finpartition (Finset.univ : Finset α)) =
      (δ * lam) ^ Fintype.card α := by
  rw [bsfUnnormWeight_const_root, Finpartition.parts_bot, Finset.card_map, Finset.card_univ,
    Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk, symmClusterDet_singleton, Finset.prod_const_one,
    mul_one]

/-- Elementary example (`K = 1`, single cluster): `bsfUnnormWeight (fun _ ↦ δ) f lam ⊤ =
δ * lam * symmClusterDet f Finset.univ`. -/
theorem bsfUnnormWeight_top_const_root [Nonempty α] (δ : ℝ) (f : α → α → ℝ) (lam : ℝ) :
    bsfUnnormWeight (fun _ ↦ δ) f lam (⊤ : Finpartition (Finset.univ : Finset α)) =
      δ * lam * symmClusterDet f Finset.univ := by
  have htop : (⊤ : Finpartition (Finset.univ : Finset α)).parts = {Finset.univ} := by
    refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨?_, fun A hA ↦
      Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hA)⟩
    refine Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ ?_
    have hsup := (⊤ : Finpartition (Finset.univ : Finset α)).sup_parts
    rw [h0, Finset.sup_empty] at hsup
    exact Finset.univ_nonempty.ne_empty hsup.symm
  rw [bsfUnnormWeight_const_root, htop, Finset.card_singleton, pow_one, Finset.prod_singleton]

private theorem fin_two_minor_det (w : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) (hij : i ≠ j) :
    ((directedWeightLapMatrix (fun a b : (Finset.univ : Finset (Fin 2)) ↦ w a.1 b.1)).submatrix
      (fun x : {v : (Finset.univ : Finset (Fin 2)) // v ≠ ⟨i, Finset.mem_univ i⟩} ↦ x.1)
      (fun x : {v : (Finset.univ : Finset (Fin 2)) // v ≠ ⟨i, Finset.mem_univ i⟩} ↦ x.1)).det =
      w j i := by
  have huniq : Unique {v : (Finset.univ : Finset (Fin 2)) // v ≠ ⟨i, Finset.mem_univ i⟩} :=
    ⟨⟨⟨⟨j, Finset.mem_univ j⟩, fun h ↦ hij (congrArg Subtype.val h).symm⟩⟩, fun ⟨⟨v, _⟩, hv⟩ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases v <;> first | rfl | exact absurd rfl hij |
        exact absurd rfl hv⟩
  rw [Matrix.det_unique, Matrix.submatrix_apply]
  have hdef : (default : {v : (Finset.univ : Finset (Fin 2)) // v ≠ ⟨i, Finset.mem_univ i⟩}).1 =
      ⟨j, Finset.mem_univ j⟩ := by
    have heq := huniq.uniq ⟨⟨j, Finset.mem_univ j⟩, fun h ↦ hij (congrArg Subtype.val h).symm⟩
    exact congrArg Subtype.val heq.symm
  rw [hdef, directedWeightLapMatrix_apply_same]
  have herase : (Finset.univ : Finset (Finset.univ : Finset (Fin 2))).erase
      ⟨j, Finset.mem_univ j⟩ = {⟨i, Finset.mem_univ i⟩} := by
    ext ⟨v, _⟩; fin_cases i <;> fin_cases j <;> fin_cases v <;> simp_all
  rw [herase, Finset.sum_singleton]

/-- Elementary example (`n = 2`, general directed kernel): `directedClusterWeight r w univ`
equals `r 0 * w 1 0 + r 1 * w 0 1`. -/
theorem directedClusterWeight_fin_two (r : Fin 2 → ℝ) (w : Fin 2 → Fin 2 → ℝ) :
    directedClusterWeight r w (Finset.univ : Finset (Fin 2)) = r 0 * w 1 0 + r 1 * w 0 1 := by
  rw [directedClusterWeight_def]
  let e : Fin 2 ≃ (Finset.univ : Finset (Fin 2)) :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]
  exact congrArg₂ (· + ·)
    (congrArg (r 0 * ·) (fin_two_minor_det w 0 1 (by decide)))
    (congrArg (r 1 * ·) (fin_two_minor_det w 1 0 (by decide)))

/-- Elementary example (`n = 2`, constant root `δ`): `directedClusterWeight (fun _ ↦ δ) w univ =
δ * (w 1 0 + w 0 1)`. -/
theorem directedClusterWeight_fin_two_const_root (δ : ℝ) (w : Fin 2 → Fin 2 → ℝ) :
    directedClusterWeight (fun _ ↦ δ) w (Finset.univ : Finset (Fin 2)) =
      δ * (w 1 0 + w 0 1) := by
  rw [directedClusterWeight_fin_two]; ring

/-- Elementary example (`n = 2`, symmetric kernel): `symmClusterDet w Finset.univ = 2 * w 0 1`. -/
theorem symmClusterDet_fin_two {w : Fin 2 → Fin 2 → ℝ} (hw : ∀ i j, w i j = w j i) :
    symmClusterDet w (Finset.univ : Finset (Fin 2)) = 2 * w 0 1 := by
  have h1 := directedClusterWeight_eq_symmClusterWeight (fun _ ↦ (1 : ℝ)) hw Finset.univ_nonempty
  rw [directedClusterWeight_fin_two_const_root, symmClusterWeight_const_root _ _
    Finset.univ_nonempty, one_mul, one_mul, hw 1 0] at h1
  linarith

/-- Elementary example (`n = 2`, symmetric kernel and constant root `δ`): directed cluster weight
equals both `2 * δ * w 0 1` and `δ * symmClusterDet w Finset.univ`. -/
theorem directedClusterWeight_fin_two_symm (δ : ℝ) {w : Fin 2 → Fin 2 → ℝ}
    (hw : ∀ i j, w i j = w j i) :
    directedClusterWeight (fun _ ↦ δ) w (Finset.univ : Finset (Fin 2)) = 2 * δ * w 0 1 ∧
      directedClusterWeight (fun _ ↦ δ) w (Finset.univ : Finset (Fin 2)) =
        δ * symmClusterDet w (Finset.univ : Finset (Fin 2)) :=
  ⟨by rw [directedClusterWeight_fin_two_const_root, hw 1 0]; ring,
    by rw [directedClusterWeight_eq_symmClusterWeight _ hw Finset.univ_nonempty,
      symmClusterWeight_const_root _ _ Finset.univ_nonempty]⟩

end ElementaryExamples

/-! ### 4. Known-`K` Conditional Posterior and Expected Hamming Distance -/

section KnownK

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Unordered normalizing constant restricted to `K`-part partitions. -/
noncomputable def bsfTotalWeightFixedK (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ) (K : ℕ) : ℝ :=
  ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset α))).filter
    (fun P ↦ P.parts.card = K), bsfUnnormWeight r f lam P

/-- Definitional expansion of `bsfTotalWeightFixedK`. -/
theorem bsfTotalWeightFixedK_def (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ) (K : ℕ) :
    bsfTotalWeightFixedK r f lam K =
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset α))).filter
        (fun P ↦ P.parts.card = K), bsfUnnormWeight r f lam P := by rfl

/-- Nonnegativity of `bsfTotalWeightFixedK`. -/
theorem bsfTotalWeightFixedK_nonneg {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) (K : ℕ) : 0 ≤ bsfTotalWeightFixedK r f lam K := by
  rw [bsfTotalWeightFixedK_def]
  exact Finset.sum_nonneg fun P _ ↦ bsfUnnormWeight_nonneg hlam hr hf_symm hf_nonneg P

/-- Conditional BSF posterior probability of `P` given known cluster count `K` (`K!` cancels). -/
noncomputable def bsfPosteriorFixedK (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ) (K : ℕ)
    (P : Finpartition (Finset.univ : Finset α)) : ℝ :=
  bsfUnnormWeight r f lam P / bsfTotalWeightFixedK r f lam K

/-- Definitional expansion of `bsfPosteriorFixedK`. -/
theorem bsfPosteriorFixedK_def (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ) (K : ℕ)
    (P : Finpartition (Finset.univ : Finset α)) :
    bsfPosteriorFixedK r f lam K P =
      bsfUnnormWeight r f lam P / bsfTotalWeightFixedK r f lam K := by rfl

/-- Nonnegativity of `bsfPosteriorFixedK`. -/
theorem bsfPosteriorFixedK_nonneg {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) (K : ℕ)
    (P : Finpartition (Finset.univ : Finset α)) : 0 ≤ bsfPosteriorFixedK r f lam K P := by
  rw [bsfPosteriorFixedK_def]
  exact div_nonneg (bsfUnnormWeight_nonneg hlam hr hf_symm hf_nonneg P)
    (bsfTotalWeightFixedK_nonneg hlam hr hf_symm hf_nonneg K)

/-- `bsfPosteriorFixedK` equals the ratio of labeled equivalence-class weights (`K!` cancels). -/
theorem bsfPosteriorFixedK_eq_labeled_ratio (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ) (K : ℕ)
    (P : Finpartition (Finset.univ : Finset α)) :
    bsfPosteriorFixedK r f lam K P =
      ((K.factorial : ℝ) * bsfUnnormWeight r f lam P) /
        ∑ V : LabeledPartition α K, bsfUnnormWeightLabeled r f lam V := by
  rw [sum_bsfUnnormWeightLabeled_eq_factorial_mul, ← bsfTotalWeightFixedK_def,
    mul_div_mul_left _ _ (Nat.cast_pos.mpr (Nat.factorial_pos K)).ne', bsfPosteriorFixedK_def]

/-- Posterior expected permutation-invariant Hamming distance to `P₀` given known `K`. -/
noncomputable def bsfExpectedHamming (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (P₀ : Finpartition (Finset.univ : Finset α)) : ℝ :=
  ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset α))).filter
      (fun P ↦ P.parts.card = P₀.parts.card),
    (if h : P.parts.card = P₀.parts.card then
      (LabeledPartition.hammingDistPartition P P₀ h : ℝ)
    else 0) * bsfPosteriorFixedK r f lam P₀.parts.card P

/-- Definitional expansion of `bsfExpectedHamming`. -/
theorem bsfExpectedHamming_def (r : α → ℝ) (f : α → α → ℝ) (lam : ℝ)
    (P₀ : Finpartition (Finset.univ : Finset α)) :
    bsfExpectedHamming r f lam P₀ =
      ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset α))).filter
          (fun P ↦ P.parts.card = P₀.parts.card),
        (if h : P.parts.card = P₀.parts.card then
          (LabeledPartition.hammingDistPartition P P₀ h : ℝ)
        else 0) * bsfPosteriorFixedK r f lam P₀.parts.card P := by rfl

/-- Nonnegativity of `bsfExpectedHamming`. -/
theorem bsfExpectedHamming_nonneg {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) (P₀ : Finpartition (Finset.univ : Finset α)) :
    0 ≤ bsfExpectedHamming r f lam P₀ := by
  rw [bsfExpectedHamming_def]
  refine Finset.sum_nonneg fun P _ ↦ mul_nonneg ?_
    (bsfPosteriorFixedK_nonneg hlam hr hf_symm hf_nonneg P₀.parts.card P)
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_refl 0

/-- Upper bound `bsfExpectedHamming r f lam P₀ ≤ Fintype.card α`. -/
theorem bsfExpectedHamming_le_card {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) (P₀ : Finpartition (Finset.univ : Finset α)) :
    bsfExpectedHamming r f lam P₀ ≤ Fintype.card α := by
  rw [bsfExpectedHamming_def]
  let S := (Finset.univ : Finset (Finpartition (Finset.univ : Finset α))).filter
    (fun P ↦ P.parts.card = P₀.parts.card)
  have hle :
      ∑ P ∈ S, (if h : P.parts.card = P₀.parts.card then
          (LabeledPartition.hammingDistPartition P P₀ h : ℝ) else 0) *
          bsfPosteriorFixedK r f lam P₀.parts.card P ≤
        (Fintype.card α : ℝ) * ∑ P ∈ S, bsfPosteriorFixedK r f lam P₀.parts.card P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have hcard : P.parts.card = P₀.parts.card := (Finset.mem_filter.mp hP).2
    rw [dite_eq_left hcard]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (LabeledPartition.hammingDistPartition_le_card P P₀ hcard))
      (bsfPosteriorFixedK_nonneg hlam hr hf_symm hf_nonneg P₀.parts.card P)
  have hsum : ∑ P ∈ S, bsfPosteriorFixedK r f lam P₀.parts.card P ≤ 1 := by
    simp only [bsfPosteriorFixedK_def]; rw [← Finset.sum_div]
    change bsfTotalWeightFixedK r f lam P₀.parts.card /
      bsfTotalWeightFixedK r f lam P₀.parts.card ≤ 1
    by_cases h0 : bsfTotalWeightFixedK r f lam P₀.parts.card = 0
    · rw [h0, div_zero]; exact zero_le_one
    · rw [div_self h0]
  exact hle.trans ((mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans_eq (mul_one _))

/-- Upper bound on the posterior expected Hamming distance by `n` times the sum of fixed-`K`
unnormalized weight ratios over `P ≠ P₀`. -/
theorem bsfExpectedHamming_le_card_mul_sum_ratio {r : α → ℝ} {f : α → α → ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) (hr : ∀ i, 0 ≤ r i) (hf_symm : ∀ i j, f i j = f j i)
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) {P₀ : Finpartition (Finset.univ : Finset α)}
    (hw₀ : 0 < bsfUnnormWeight r f lam P₀) :
    bsfExpectedHamming r f lam P₀ ≤
      (Fintype.card α : ℝ) *
        ∑ P ∈ ((Finset.univ : Finset (Finpartition (Finset.univ : Finset α))).filter
          (fun P ↦ P.parts.card = P₀.parts.card)).erase P₀,
          bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ := by
  rw [bsfExpectedHamming_def]
  let S := (Finset.univ : Finset (Finpartition (Finset.univ : Finset α))).filter
    (fun P ↦ P.parts.card = P₀.parts.card)
  have hP₀_mem : P₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hdrop :
      ∑ P ∈ S, (if h : P.parts.card = P₀.parts.card then
          (LabeledPartition.hammingDistPartition P P₀ h : ℝ) else 0) *
          bsfPosteriorFixedK r f lam P₀.parts.card P =
        ∑ P ∈ S.erase P₀, (if h : P.parts.card = P₀.parts.card then
          (LabeledPartition.hammingDistPartition P P₀ h : ℝ) else 0) *
          bsfPosteriorFixedK r f lam P₀.parts.card P := by
    rw [← Finset.add_sum_erase _ _ hP₀_mem]
    have h0 : LabeledPartition.hammingDistPartition P₀ P₀ rfl = 0 :=
      (LabeledPartition.hammingDistPartition_eq_zero_iff P₀ P₀ rfl).mpr rfl
    simp [h0]
  have hle_tot : bsfUnnormWeight r f lam P₀ ≤ bsfTotalWeightFixedK r f lam P₀.parts.card := by
    rw [bsfTotalWeightFixedK_def]
    exact Finset.single_le_sum (fun P _ ↦ bsfUnnormWeight_nonneg hlam hr hf_symm hf_nonneg P)
      hP₀_mem
  rw [hdrop, Finset.mul_sum]
  refine Finset.sum_le_sum fun P hP ↦ ?_
  have hcard : P.parts.card = P₀.parts.card :=
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hP)).2
  rw [dite_eq_left hcard, bsfPosteriorFixedK_def]
  have hwP := bsfUnnormWeight_nonneg hlam hr hf_symm hf_nonneg P
  exact mul_le_mul
    (Nat.cast_le.mpr (LabeledPartition.hammingDistPartition_le_card P P₀ hcard))
    (div_le_div_of_nonneg_left hwP hw₀ hle_tot)
    (div_nonneg hwP (hw₀.le.trans hle_tot)) (Nat.cast_nonneg _)

end KnownK

/-! ### 5. Refinement Ratio Decomposition -/

section RefinementRatio

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem prod_symmClusterDet_div_eq_refinement (f : α → α → ℝ)
    (P P₀ : Finpartition (Finset.univ : Finset α))
    (hdet_inf : ∀ W ∈ (P ⊓ P₀).parts, symmClusterDet f W ≠ 0) :
    (∏ A ∈ P.parts, symmClusterDet f A) / (∏ B ∈ P₀.parts, symmClusterDet f B) =
      (∏ A : P.parts, symmClusterDet f A.1 /
        ∏ W ∈ (P₀.restrict (P.le A.2)).parts, symmClusterDet f W) *
      (∏ B : P₀.parts, (∏ W ∈ (P.restrict (P₀.le B.2)).parts, symmClusterDet f W) /
        symmClusterDet f B.1) := by
  have hinf_ne : ∏ W ∈ (P ⊓ P₀).parts, symmClusterDet f W ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hdet_inf
  have hleft :
      (∏ A : P.parts, symmClusterDet f A.1 /
        ∏ W ∈ (P₀.restrict (P.le A.2)).parts, symmClusterDet f W) =
        (∏ A ∈ P.parts, symmClusterDet f A) / ∏ W ∈ (P ⊓ P₀).parts, symmClusterDet f W := by
    rw [Finset.prod_div_distrib, Finset.prod_coe_sort, ← prod_parts_inf_eq_left]
  have hright :
      (∏ B : P₀.parts, (∏ W ∈ (P.restrict (P₀.le B.2)).parts, symmClusterDet f W) /
        symmClusterDet f B.1) =
        (∏ W ∈ (P ⊓ P₀).parts, symmClusterDet f W) / ∏ B ∈ P₀.parts, symmClusterDet f B := by
    rw [Finset.prod_div_distrib, Finset.prod_coe_sort, ← prod_parts_inf_eq_right]
  rw [hleft, hright, div_mul_div_cancel₀ hinf_ne]

/-- Exact refinement ratio decomposition for constant root kernel `r ≡ δ`. -/
theorem bsfUnnormWeight_div_eq_refinement (δ : ℝ) (f : α → α → ℝ) (lam : ℝ)
    (P P₀ : Finpartition (Finset.univ : Finset α)) (hδ : δ ≠ 0) (hlam : lam ≠ 0)
    (hdet_inf : ∀ W ∈ (P ⊓ P₀).parts, symmClusterDet f W ≠ 0) :
    bsfUnnormWeight (fun _ ↦ δ) f lam P / bsfUnnormWeight (fun _ ↦ δ) f lam P₀ =
      (δ * lam) ^ ((P.parts.card : ℤ) - (P₀.parts.card : ℤ)) *
        (∏ A : P.parts, symmClusterDet f A.1 /
          ∏ W ∈ (P₀.restrict (P.le A.2)).parts, symmClusterDet f W) *
        (∏ B : P₀.parts, (∏ W ∈ (P.restrict (P₀.le B.2)).parts, symmClusterDet f W) /
          symmClusterDet f B.1) := by
  rw [bsfUnnormWeight_const_root, bsfUnnormWeight_const_root, mul_div_mul_comm,
    ← zpow_natCast (δ * lam) P.parts.card, ← zpow_natCast (δ * lam) P₀.parts.card,
    ← zpow_sub₀ (mul_ne_zero hδ hlam),
    prod_symmClusterDet_div_eq_refinement f P P₀ hdet_inf, mul_assoc]

/-- Upper bound on the unnormalized weight ratio via the common refinement `P ⊓ P₀` under
two-sided root kernel bounds `C₁ * δ ≤ r i ≤ C₂ * δ`. -/
theorem bsfUnnormWeight_div_le_refinement {r : α → ℝ} {f : α → α → ℝ} {lam δ C₁ C₂ : ℝ}
    {P P₀ : Finpartition (Finset.univ : Finset α)}
    (hC₁ : 0 < C₁) (hδ : 0 < δ) (hlam : 0 < lam)
    (hr : ∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ)
    (hdet_P : ∀ A ∈ P.parts, 0 ≤ symmClusterDet f A)
    (hdet_P₀ : ∀ B ∈ P₀.parts, 0 < symmClusterDet f B)
    (hdet_inf : ∀ W ∈ (P ⊓ P₀).parts, 0 < symmClusterDet f W) :
    bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ ≤
      (δ * lam) ^ ((P.parts.card : ℤ) - (P₀.parts.card : ℤ)) *
        (C₂ ^ P.parts.card / C₁ ^ P₀.parts.card) *
        (∏ A : P.parts, symmClusterDet f A.1 /
          ∏ W ∈ (P₀.restrict (P.le A.2)).parts, symmClusterDet f W) *
        (∏ B : P₀.parts, (∏ W ∈ (P.restrict (P₀.le B.2)).parts, symmClusterDet f W) /
          symmClusterDet f B.1) := by
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦ (mul_pos hC₁ hδ).le.trans (hr i).1
  have hnum_le :
      bsfUnnormWeight r f lam P ≤
        (δ * lam) ^ P.parts.card * C₂ ^ P.parts.card * ∏ A ∈ P.parts, symmClusterDet f A := by
    rw [bsfUnnormWeight_def]
    have hprod : ∏ A ∈ P.parts, symmClusterWeight r f A ≤
        (C₂ * δ) ^ P.parts.card * ∏ A ∈ P.parts, symmClusterDet f A := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀
        (fun A hA ↦ symmClusterWeight_nonneg (fun i _ ↦ hr_nonneg i) (hdet_P A hA))
        (fun A hA ↦ (symmClusterWeight_bounds_of_root_bounds (P.nonempty_of_mem_parts hA)
          (fun i _ ↦ hr i) (hdet_P A hA)).2)
    exact (mul_le_mul_of_nonneg_left hprod (pow_nonneg hlam.le _)).trans_eq
      (by rw [mul_pow, mul_pow]; ring)
  have hden_pos :
      0 < (δ * lam) ^ P₀.parts.card * C₁ ^ P₀.parts.card * ∏ B ∈ P₀.parts, symmClusterDet f B :=
    mul_pos (mul_pos (pow_pos (mul_pos hδ hlam) _) (pow_pos hC₁ _)) (Finset.prod_pos hdet_P₀)
  have hden_le :
      (δ * lam) ^ P₀.parts.card * C₁ ^ P₀.parts.card * ∏ B ∈ P₀.parts, symmClusterDet f B ≤
        bsfUnnormWeight r f lam P₀ := by
    rw [bsfUnnormWeight_def]
    have hprod : (C₁ * δ) ^ P₀.parts.card * ∏ B ∈ P₀.parts, symmClusterDet f B ≤
        ∏ B ∈ P₀.parts, symmClusterWeight r f B := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀
        (fun B hB ↦ (mul_pos (mul_pos hC₁ hδ) (hdet_P₀ B hB)).le)
        (fun B hB ↦ (symmClusterWeight_bounds_of_root_bounds (P₀.nonempty_of_mem_parts hB)
          (fun i _ ↦ hr i) (hdet_P₀ B hB).le).1)
    exact (by rw [mul_pow, mul_pow]; ring :
        (δ * lam) ^ P₀.parts.card * C₁ ^ P₀.parts.card * ∏ B ∈ P₀.parts, symmClusterDet f B =
          lam ^ P₀.parts.card * ((C₁ * δ) ^ P₀.parts.card * ∏ B ∈ P₀.parts, symmClusterDet f B))
      ▸ mul_le_mul_of_nonneg_left hprod (pow_nonneg hlam.le _)
  have hnum_nonneg : 0 ≤ bsfUnnormWeight r f lam P := by
    rw [bsfUnnormWeight_def]
    exact mul_nonneg (pow_nonneg hlam.le _) (Finset.prod_nonneg fun A hA ↦
      symmClusterWeight_nonneg (fun i _ ↦ hr_nonneg i) (hdet_P A hA))
  have hstep :
      bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ ≤
        ((δ * lam) ^ P.parts.card * C₂ ^ P.parts.card * ∏ A ∈ P.parts, symmClusterDet f A) /
          ((δ * lam) ^ P₀.parts.card * C₁ ^ P₀.parts.card * ∏ B ∈ P₀.parts, symmClusterDet f B) :=
    (div_le_div_of_nonneg_right hnum_le (hden_pos.le.trans hden_le)).trans
      (div_le_div_of_nonneg_left (hnum_nonneg.trans hnum_le) hden_pos hden_le)
  refine hstep.trans_eq ?_
  rw [mul_div_mul_comm, mul_div_mul_comm,
    ← zpow_natCast (δ * lam) P.parts.card, ← zpow_natCast (δ * lam) P₀.parts.card,
    ← zpow_sub₀ (mul_pos hδ hlam).ne',
    prod_symmClusterDet_div_eq_refinement f P P₀ (fun W hW ↦ (hdet_inf W hW).ne')]
  ring

end RefinementRatio

/-! ### 6. Nested Label Oracle -/

section LabelOracle

/-- Finite oracle partition of `Fin n` induced by a cluster-label map `z : ℕ → ℕ`. -/
def oraclePartition (z : ℕ → ℕ) (n : ℕ) : Finpartition (Finset.univ : Finset (Fin n)) where
  parts :=
    (Finset.univ.image (fun i : Fin n ↦ z i.val)).image
      (fun k ↦ Finset.univ.filter (fun i : Fin n ↦ z i.val = k))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    rcases Finset.mem_image.mp hA with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨k₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hAB ?_
    rw [← (Finset.mem_filter.mp hi₁).2, (Finset.mem_filter.mp hi₂).2]
  sup_parts := by
    ext i
    simp only [Finset.mem_univ, iff_true, Finset.mem_sup, id_eq, Finset.mem_image, true_and]
    exact ⟨Finset.univ.filter (fun j : Fin n ↦ z j.val = z i.val),
      ⟨z i.val, ⟨i, rfl⟩, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨k, hk, hfilt⟩
    rcases Finset.mem_image.mp hk with ⟨i, _, hi⟩
    have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ z j.val = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hfilt] at hmem
    exact Finset.notMem_empty i hmem

/-- Explicit formula for the parts of `oraclePartition z n`. -/
theorem oraclePartition_parts (z : ℕ → ℕ) (n : ℕ) :
    (oraclePartition z n).parts =
      (Finset.univ.image (fun i : Fin n ↦ z i.val)).image
        (fun k ↦ Finset.univ.filter (fun i : Fin n ↦ z i.val = k)) := by rfl

/-- Explicit formula for the cluster of `s : Fin n` in `oraclePartition z n`. -/
theorem oraclePartition_part (z : ℕ → ℕ) (n : ℕ) (s : Fin n) :
    (oraclePartition z n).part s = Finset.univ.filter (fun i : Fin n ↦ z i.val = z s.val) :=
  (oraclePartition z n).part_eq_of_mem
    (by rw [oraclePartition_parts]
        exact Finset.mem_image.mpr
          ⟨z s.val, Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩, rfl⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩)

/-- Indices `s, t : Fin n` share a cluster in `oraclePartition z n` iff `z s.val = z t.val`. -/
theorem sameClusterPartition_oraclePartition_iff (z : ℕ → ℕ) (n : ℕ) (s t : Fin n) :
    sameClusterPartition (oraclePartition z n) s t ↔ z s.val = z t.val := by
  rw [sameClusterPartition_iff, oraclePartition_part, oraclePartition_part]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hs : s ∈ Finset.univ.filter (fun i : Fin n ↦ z i.val = z s.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ s, rfl⟩
  rw [h] at hs
  exact (Finset.mem_filter.mp hs).2

/-- Number of nonempty oracle clusters among the first `n` indices. -/
def oracleClusterCount (z : ℕ → ℕ) (n : ℕ) : ℕ := (oraclePartition z n).parts.card

theorem oracleClusterCount_def (z : ℕ → ℕ) (n : ℕ) :
    oracleClusterCount z n = (oraclePartition z n).parts.card := by rfl

/-- `oracleClusterCount z n` equals the number of distinct labels in `{z 0, ..., z (n - 1)}`. -/
theorem oracleClusterCount_eq_card_image (z : ℕ → ℕ) (n : ℕ) :
    oracleClusterCount z n = (Finset.univ.image (fun i : Fin n ↦ z i.val)).card := by
  rw [oracleClusterCount_def, oraclePartition_parts]
  refine Finset.card_image_of_injOn fun k₁ hk₁ k₂ _ heq ↦ ?_
  rcases Finset.mem_image.mp hk₁ with ⟨i, _, rfl⟩
  have hi : i ∈ Finset.univ.filter (fun j : Fin n ↦ z j.val = z i.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  rw [heq] at hi
  exact (Finset.mem_filter.mp hi).2

/-- For `0 < n`, `oracleClusterCount z n` is strictly positive. -/
theorem oracleClusterCount_pos (z : ℕ → ℕ) {n : ℕ} (hn : 0 < n) : 0 < oracleClusterCount z n := by
  rw [oracleClusterCount_eq_card_image]
  exact Finset.card_pos.mpr ⟨z 0, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩

/-- `oracleClusterCount z` is monotone nondecreasing in `n`. -/
theorem oracleClusterCount_mono (z : ℕ → ℕ) {m n : ℕ} (hmn : m ≤ n) :
    oracleClusterCount z m ≤ oracleClusterCount z n := by
  rw [oracleClusterCount_eq_card_image, oracleClusterCount_eq_card_image]
  refine Finset.card_le_card fun k hk ↦ ?_
  rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
  exact Finset.mem_image.mpr ⟨Fin.castLE hmn i, Finset.mem_univ _, rfl⟩

/-- `oracleClusterCount z n ≤ n`. -/
theorem oracleClusterCount_le (z : ℕ → ℕ) (n : ℕ) : oracleClusterCount z n ≤ n := by
  rw [oracleClusterCount_eq_card_image]
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])

/-- Nestedness of `oraclePartition`: restricting along `Fin.castSucc` preserves cluster
equivalence. -/
theorem oraclePartition_restrict (z : ℕ → ℕ) (n : ℕ) (s t : Fin n) :
    sameClusterPartition (oraclePartition z (n + 1)) s.castSucc t.castSucc ↔
      sameClusterPartition (oraclePartition z n) s t := by
  rw [sameClusterPartition_oraclePartition_iff, sameClusterPartition_oraclePartition_iff]; rfl

end LabelOracle

/-! ### 7. Clustering Consistency, Standing Assumptions, Nice Sets, and Gaussian-BSF -/

section ConsistencyFramework

/-- Clustering consistency in probability: `P₀ n {ω | ε ≤ Z n ω} → 0` for all `ε > 0`. -/
def IsClusteringConsistent {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P₀ : ∀ n, MeasureTheory.Measure (Ω n)) (Z : ∀ n, Ω n → ℝ) : Prop :=
  ∀ ε > 0, Filter.Tendsto (fun n ↦ (P₀ n).real {ω | ε ≤ Z n ω}) Filter.atTop (nhds 0)

theorem isClusteringConsistent_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P₀ : ∀ n, MeasureTheory.Measure (Ω n)) (Z : ∀ n, Ω n → ℝ) :
    IsClusteringConsistent P₀ Z =
      ∀ ε > 0, Filter.Tendsto (fun n ↦ (P₀ n).real {ω | ε ≤ Z n ω}) Filter.atTop (nhds 0) := by
  rfl

@[simp, grind =]
theorem isClusteringConsistent_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P₀ : ∀ n, MeasureTheory.Measure (Ω n)) (Z : ∀ n, Ω n → ℝ) :
    IsClusteringConsistent P₀ Z ↔
      ∀ ε > 0, Filter.Tendsto (fun n ↦ (P₀ n).real {ω | ε ≤ Z n ω}) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Convergence in probability to `0` of uniformly `[0, 1]`-bounded measurable random variables is
equivalent to convergence of their expectations to `0`. -/
theorem isClusteringConsistent_iff_expectation_tendsto_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P₀ : ∀ n, MeasureTheory.Measure (Ω n)) [∀ n, MeasureTheory.IsProbabilityMeasure (P₀ n)]
    (Z : ∀ n, Ω n → ℝ) (hmeas : ∀ n, Measurable (Z n))
    (hbound : ∀ n ω, 0 ≤ Z n ω ∧ Z n ω ≤ 1) :
    IsClusteringConsistent P₀ Z ↔
      Filter.Tendsto (fun n ↦ ∫ ω, Z n ω ∂(P₀ n)) Filter.atTop (nhds 0) := by
  have hint : ∀ n, MeasureTheory.Integrable (Z n) (P₀ n) := fun n ↦
    MeasureTheory.Integrable.of_bound (hmeas n).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hbound n ω).1]; exact (hbound n ω).2)
  constructor
  · intro hcons
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hcons (ε / 2) (half_pos hε)) (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    let A : Set (Ω n) := {ω | ε / 2 ≤ Z n ω}
    have hA_meas : MeasurableSet A := measurableSet_Ici.preimage (hmeas n)
    have hint_le : ∫ ω, Z n ω ∂(P₀ n) ≤ ε / 2 + (P₀ n).real A := by
      calc ∫ ω, Z n ω ∂(P₀ n)
          ≤ ∫ ω, (ε / 2 + A.indicator (fun _ ↦ (1 : ℝ)) ω) ∂(P₀ n) :=
              MeasureTheory.integral_mono (hint n)
                ((MeasureTheory.integrable_const _).add
                  ((MeasureTheory.integrable_const _).indicator hA_meas)) fun ω ↦ by
                by_cases hω : ω ∈ A
                · rw [Set.indicator_of_mem hω]; linarith [(hbound n ω).2]
                · rw [Set.indicator_of_notMem hω, add_zero]; exact le_of_not_ge hω
        _ = (∫ _ω, ε / 2 ∂(P₀ n)) + ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P₀ n) :=
              MeasureTheory.integral_add (MeasureTheory.integrable_const _)
                ((MeasureTheory.integrable_const _).indicator hA_meas)
        _ = ε / 2 + (P₀ n).real A := by
              rw [MeasureTheory.integral_const, MeasureTheory.integral_indicator_const _ hA_meas]
              simp [MeasureTheory.probReal_univ]
    have hprob_lt : (P₀ n).real A < ε / 2 := by
      have hdist := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg MeasureTheory.measureReal_nonneg] at hdist
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (MeasureTheory.integral_nonneg fun ω ↦ (hbound n ω).1)]
    linarith
  · intro htend ε hε
    refine squeeze_zero (fun _ ↦ MeasureTheory.measureReal_nonneg) (fun n ↦ ?_)
      (by simpa using htend.div_const ε)
    let A : Set (Ω n) := {ω | ε ≤ Z n ω}
    have hA_meas : MeasurableSet A := measurableSet_Ici.preimage (hmeas n)
    have hmarkov : (P₀ n).real A * ε ≤ ∫ ω, Z n ω ∂(P₀ n) := by
      calc (P₀ n).real A * ε = ∫ ω, A.indicator (fun _ ↦ ε) ω ∂(P₀ n) := by
              rw [MeasureTheory.integral_indicator_const _ hA_meas, smul_eq_mul]
        _ ≤ ∫ ω, Z n ω ∂(P₀ n) := MeasureTheory.integral_mono
              ((MeasureTheory.integrable_const ε).indicator hA_meas) (hint n) fun ω ↦ by
                by_cases hω : ω ∈ A
                · rw [Set.indicator_of_mem hω]; exact hω
                · rw [Set.indicator_of_notMem hω]; exact (hbound n ω).1
    exact (le_div_iff₀ hε).mpr hmarkov

/-- Uniform root-kernel standing assumption: `C₁ * δ n ≤ r n y ≤ C₂ * δ n` eventually. -/
def SatisfiesAssump1 {𝒴 : ℕ → Type*} (r : ∀ n, 𝒴 n → ℝ) (δ : ℕ → ℝ) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop, ∀ y : 𝒴 n, C₁ * δ n ≤ r n y ∧ r n y ≤ C₂ * δ n

theorem satisfiesAssump1_def {𝒴 : ℕ → Type*} (r : ∀ n, 𝒴 n → ℝ) (δ : ℕ → ℝ) :
    SatisfiesAssump1 r δ = (∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop,
      ∀ y : 𝒴 n, C₁ * δ n ≤ r n y ∧ r n y ≤ C₂ * δ n) := by rfl

@[simp, grind =]
theorem satisfiesAssump1_iff {𝒴 : ℕ → Type*} (r : ∀ n, 𝒴 n → ℝ) (δ : ℕ → ℝ) :
    SatisfiesAssump1 r δ ↔ ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop,
      ∀ y : 𝒴 n, C₁ * δ n ≤ r n y ∧ r n y ≤ C₂ * δ n := Iff.rfl

/-- Sample-specific root-kernel standing assumption along a sample sequence `y`. -/
def SatisfiesAssump1On {𝒴 : ℕ → Type*} (r : ∀ n, 𝒴 n → ℝ) (δ : ℕ → ℝ)
    (y : ∀ n, Fin n → 𝒴 n) : Prop :=
  ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop,
    ∀ i : Fin n, C₁ * δ n ≤ r n (y n i) ∧ r n (y n i) ≤ C₂ * δ n

theorem satisfiesAssump1On_def {𝒴 : ℕ → Type*} (r : ∀ n, 𝒴 n → ℝ) (δ : ℕ → ℝ)
    (y : ∀ n, Fin n → 𝒴 n) :
    SatisfiesAssump1On r δ y = (∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop,
      ∀ i : Fin n, C₁ * δ n ≤ r n (y n i) ∧ r n (y n i) ≤ C₂ * δ n) := by rfl

@[simp, grind =]
theorem satisfiesAssump1On_iff {𝒴 : ℕ → Type*} (r : ∀ n, 𝒴 n → ℝ) (δ : ℕ → ℝ)
    (y : ∀ n, Fin n → 𝒴 n) :
    SatisfiesAssump1On r δ y ↔ ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n in Filter.atTop,
      ∀ i : Fin n, C₁ * δ n ≤ r n (y n i) ∧ r n (y n i) ≤ C₂ * δ n := Iff.rfl

/-- `SatisfiesAssump1` implies `SatisfiesAssump1On` along any sample sequence `y`. -/
theorem SatisfiesAssump1.toOn {𝒴 : ℕ → Type*} {r : ∀ n, 𝒴 n → ℝ} {δ : ℕ → ℝ}
    (h : SatisfiesAssump1 r δ) (y : ∀ n, Fin n → 𝒴 n) : SatisfiesAssump1On r δ y := by
  rcases h with ⟨C₁, hC₁, C₂, hC₂, hev⟩
  exact ⟨C₁, hC₁, C₂, hC₂, hev.mono fun n hn i ↦ hn (y n i)⟩

/-- Cluster-count growth standing assumption: `K₀ n = o (√n)`. -/
def SatisfiesAssump2 (K₀ : ℕ → ℕ) : Prop := LittleO (fun n ↦ (K₀ n : ℝ)) (fun n ↦ Real.sqrt n)

theorem satisfiesAssump2_def (K₀ : ℕ → ℕ) :
    SatisfiesAssump2 K₀ = LittleO (fun n ↦ (K₀ n : ℝ)) (fun n ↦ Real.sqrt n) := by rfl

@[simp, grind =]
theorem satisfiesAssump2_iff (K₀ : ℕ → ℕ) :
    SatisfiesAssump2 K₀ ↔ LittleO (fun n ↦ (K₀ n : ℝ)) (fun n ↦ Real.sqrt n) := Iff.rfl

/-- Finite-sample nice-set condition on a pairwise kernel matrix `f : Fin n → Fin n → ℝ`. -/
def InNiceSetFin {n : ℕ} (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
    (f : Fin n → Fin n → ℝ) (δ lam c₁ c₂ ι₁ ι₂ : ℝ) : Prop :=
  (∀ s t : Fin n, ¬ sameClusterPartition P₀ s t →
    f s t / (δ * lam) ≤ c₁ * ((P₀.parts.card : ℝ) - 1 + ι₁) ^ (-(n : ℤ))) ∧
  (∀ s t : Fin n, sameClusterPartition P₀ s t → s ≠ t →
    0 < f s t ∧ (δ * lam) / f s t ≤ c₂ * ((P₀.parts.card : ℝ) + 1 + ι₂) ^ (-(n : ℤ)))

theorem inNiceSetFin_def {n : ℕ} (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
    (f : Fin n → Fin n → ℝ) (δ lam c₁ c₂ ι₁ ι₂ : ℝ) :
    InNiceSetFin P₀ f δ lam c₁ c₂ ι₁ ι₂ =
      ((∀ s t : Fin n, ¬ sameClusterPartition P₀ s t →
        f s t / (δ * lam) ≤ c₁ * ((P₀.parts.card : ℝ) - 1 + ι₁) ^ (-(n : ℤ))) ∧
      (∀ s t : Fin n, sameClusterPartition P₀ s t → s ≠ t →
        0 < f s t ∧ (δ * lam) / f s t ≤ c₂ * ((P₀.parts.card : ℝ) + 1 + ι₂) ^ (-(n : ℤ)))) := by
  rfl

@[simp, grind =]
theorem inNiceSetFin_iff {n : ℕ} (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
    (f : Fin n → Fin n → ℝ) (δ lam c₁ c₂ ι₁ ι₂ : ℝ) :
    InNiceSetFin P₀ f δ lam c₁ c₂ ι₁ ι₂ ↔
      (∀ s t : Fin n, ¬ sameClusterPartition P₀ s t →
        f s t / (δ * lam) ≤ c₁ * ((P₀.parts.card : ℝ) - 1 + ι₁) ^ (-(n : ℤ))) ∧
      (∀ s t : Fin n, sameClusterPartition P₀ s t → s ≠ t →
        0 < f s t ∧ (δ * lam) / f s t ≤ c₂ * ((P₀.parts.card : ℝ) + 1 + ι₂) ^ (-(n : ℤ))) :=
  Iff.rfl

/-- Single-cluster simplification of `InNiceSetFin` when `P₀.parts.card = 1`. -/
theorem inNiceSetFin_of_card_eq_one {n : ℕ} {P₀ : Finpartition (Finset.univ : Finset (Fin n))}
    (hK : P₀.parts.card = 1) (f : Fin n → Fin n → ℝ) (δ lam c₁ c₂ ι₁ ι₂ : ℝ) :
    InNiceSetFin P₀ f δ lam c₁ c₂ ι₁ ι₂ ↔
      ∀ s t : Fin n, s ≠ t →
        0 < f s t ∧ (δ * lam) / f s t ≤ c₂ * (2 + ι₂) ^ (-(n : ℤ)) := by
  have hsame : ∀ s t : Fin n, sameClusterPartition P₀ s t := by
    obtain ⟨A, hA⟩ := Finset.card_eq_one.mp hK
    intro s t; rw [sameClusterPartition_iff]
    exact (Finset.mem_singleton.mp (hA ▸ P₀.part_mem.mpr (Finset.mem_univ s))).trans
      (Finset.mem_singleton.mp (hA ▸ P₀.part_mem.mpr (Finset.mem_univ t))).symm
  rw [inNiceSetFin_iff, hK]
  have hbase : ((1 : ℕ) : ℝ) + 1 + ι₂ = 2 + ι₂ := by norm_num
  rw [hbase]
  exact ⟨fun h s t hne ↦ h.2 s t (hsame s t) hne,
    fun h ↦ ⟨fun s t hnot ↦ absurd (hsame s t) hnot, fun s t _ hne ↦ h s t hne⟩⟩

/-- Asymptotic nice-set condition on a sequence of pairwise kernel matrices `f`. -/
def InNiceSetInf (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (f : ∀ n, Fin n → Fin n → ℝ) (δ lam : ℕ → ℝ) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∃ ι₁ > 0, ∃ ι₂ > 0,
    ∀ᶠ n in Filter.atTop, InNiceSetFin (P₀ n) (f n) (δ n) (lam n) c₁ c₂ ι₁ ι₂

theorem inNiceSetInf_def (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (f : ∀ n, Fin n → Fin n → ℝ) (δ lam : ℕ → ℝ) :
    InNiceSetInf P₀ f δ lam = (∃ c₁ > 0, ∃ c₂ > 0, ∃ ι₁ > 0, ∃ ι₂ > 0,
      ∀ᶠ n in Filter.atTop, InNiceSetFin (P₀ n) (f n) (δ n) (lam n) c₁ c₂ ι₁ ι₂) := by rfl

@[simp, grind =]
theorem inNiceSetInf_iff (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (f : ∀ n, Fin n → Fin n → ℝ) (δ lam : ℕ → ℝ) :
    InNiceSetInf P₀ f δ lam ↔ ∃ c₁ > 0, ∃ c₂ > 0, ∃ ι₁ > 0, ∃ ι₂ > 0,
      ∀ᶠ n in Filter.atTop, InNiceSetFin (P₀ n) (f n) (δ n) (lam n) c₁ c₂ ι₁ ι₂ := Iff.rfl

/-- Eventual membership in `InNiceSetFin` for fixed positive constants implies `InNiceSetInf`. -/
theorem inNiceSetInf_of_eventually_inNiceSetFin
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))} {f : ∀ n, Fin n → Fin n → ℝ}
    {δ lam : ℕ → ℝ} {c₁ c₂ ι₁ ι₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hι₁ : 0 < ι₁)
    (hι₂ : 0 < ι₂)
    (hev : ∀ᶠ n in Filter.atTop, InNiceSetFin (P₀ n) (f n) (δ n) (lam n) c₁ c₂ ι₁ ι₂) :
    InNiceSetInf P₀ f δ lam :=
  ⟨c₁, hc₁, c₂, hc₂, ι₁, hι₁, ι₂, hι₂, hev⟩

/-- Finite-sample nice set of data configurations `y : Fin n → 𝒴`. -/
def niceSetFin {n : ℕ} {𝒴 : Type*} (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
    (k : 𝒴 → 𝒴 → ℝ) (δ lam c₁ c₂ ι₁ ι₂ : ℝ) : Set (Fin n → 𝒴) :=
  {y | InNiceSetFin P₀ (fun s t ↦ k (y s) (y t)) δ lam c₁ c₂ ι₁ ι₂}

theorem niceSetFin_def {n : ℕ} {𝒴 : Type*} (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
    (k : 𝒴 → 𝒴 → ℝ) (δ lam c₁ c₂ ι₁ ι₂ : ℝ) :
    niceSetFin P₀ k δ lam c₁ c₂ ι₁ ι₂ =
      {y | InNiceSetFin P₀ (fun s t ↦ k (y s) (y t)) δ lam c₁ c₂ ι₁ ι₂} := by rfl

@[simp, grind =]
theorem mem_niceSetFin_iff {n : ℕ} {𝒴 : Type*} (P₀ : Finpartition (Finset.univ : Finset (Fin n)))
    (k : 𝒴 → 𝒴 → ℝ) (δ lam c₁ c₂ ι₁ ι₂ : ℝ) (y : Fin n → 𝒴) :
    y ∈ niceSetFin P₀ k δ lam c₁ c₂ ι₁ ι₂ ↔
      InNiceSetFin P₀ (fun s t ↦ k (y s) (y t)) δ lam c₁ c₂ ι₁ ι₂ := Iff.rfl

/-- Asymptotic nice set of triangular data arrays `y : ∀ n, Fin n → 𝒴 n`. -/
def niceSetInf {𝒴 : ℕ → Type*} (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (k : ∀ n, 𝒴 n → 𝒴 n → ℝ) (δ lam : ℕ → ℝ) : Set (∀ n, Fin n → 𝒴 n) :=
  {y | InNiceSetInf P₀ (fun n s t ↦ k n (y n s) (y n t)) δ lam}

theorem niceSetInf_def {𝒴 : ℕ → Type*} (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (k : ∀ n, 𝒴 n → 𝒴 n → ℝ) (δ lam : ℕ → ℝ) :
    niceSetInf P₀ k δ lam =
      {y | InNiceSetInf P₀ (fun n s t ↦ k n (y n s) (y n t)) δ lam} := by rfl

@[simp, grind =]
theorem mem_niceSetInf_iff {𝒴 : ℕ → Type*}
    (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (k : ∀ n, 𝒴 n → 𝒴 n → ℝ) (δ lam : ℕ → ℝ) (y : ∀ n, Fin n → 𝒴 n) :
    y ∈ niceSetInf P₀ k δ lam ↔
      InNiceSetInf P₀ (fun n s t ↦ k n (y n s) (y n t)) δ lam := Iff.rfl

/-- Gaussian-BSF conditional kernel `ζ * exp (-(d x y ^ 2) / (2 * σ ^ 2))`. -/
noncomputable def gaussianBSFKernel {𝒴 : Type*} (ζ σ : ℝ) (d : 𝒴 → 𝒴 → ℝ) (x y : 𝒴) : ℝ :=
  ζ * Real.exp (-(d x y ^ 2) / (2 * σ ^ 2))

theorem gaussianBSFKernel_def {𝒴 : Type*} (ζ σ : ℝ) (d : 𝒴 → 𝒴 → ℝ) :
    gaussianBSFKernel ζ σ d = fun x y ↦ ζ * Real.exp (-(d x y ^ 2) / (2 * σ ^ 2)) := by rfl

@[simp, grind =]
theorem gaussianBSFKernel_apply {𝒴 : Type*} (ζ σ : ℝ) (d : 𝒴 → 𝒴 → ℝ) (x y : 𝒴) :
    gaussianBSFKernel ζ σ d x y = ζ * Real.exp (-(d x y ^ 2) / (2 * σ ^ 2)) := by rfl

/-- Positivity of `gaussianBSFKernel` when `0 < ζ`. -/
theorem gaussianBSFKernel_pos {𝒴 : Type*} {ζ : ℝ} (hζ : 0 < ζ) (σ : ℝ) (d : 𝒴 → 𝒴 → ℝ)
    (x y : 𝒴) : 0 < gaussianBSFKernel ζ σ d x y := by
  rw [gaussianBSFKernel_apply]; exact mul_pos hζ (Real.exp_pos _)

/-- Symmetry of `gaussianBSFKernel` for symmetric dissimilarity `d`. -/
theorem gaussianBSFKernel_symm {𝒴 : Type*} (ζ σ : ℝ) {d : 𝒴 → 𝒴 → ℝ}
    (hd : ∀ x y, d x y = d y x) (x y : 𝒴) :
    gaussianBSFKernel ζ σ d x y = gaussianBSFKernel ζ σ d y x := by
  rw [gaussianBSFKernel_apply, gaussianBSFKernel_apply, hd x y]

/-- Between-cluster squared-distance lower threshold `a_n` for the Gaussian-BSF nice set. -/
noncomputable def gaussianThresholdA (n K₀ : ℕ) (δ lam ζ σ c₁ ι₁ : ℝ) : ℝ :=
  2 * σ ^ 2 * ((n : ℝ) * Real.log ((K₀ : ℝ) - 1 + ι₁) - Real.log (δ * lam) +
    Real.log ζ - Real.log c₁)

theorem gaussianThresholdA_def (n K₀ : ℕ) (δ lam ζ σ c₁ ι₁ : ℝ) :
    gaussianThresholdA n K₀ δ lam ζ σ c₁ ι₁ =
      2 * σ ^ 2 * ((n : ℝ) * Real.log ((K₀ : ℝ) - 1 + ι₁) - Real.log (δ * lam) +
        Real.log ζ - Real.log c₁) := by rfl

/-- Within-cluster squared-distance upper threshold `b_n` for the Gaussian-BSF nice set. -/
noncomputable def gaussianThresholdB (n K₀ : ℕ) (δ lam ζ σ c₂ ι₂ : ℝ) : ℝ :=
  2 * σ ^ 2 * (-(n : ℝ) * Real.log ((K₀ : ℝ) + 1 + ι₂) - Real.log (δ * lam) +
    Real.log ζ + Real.log c₂)

theorem gaussianThresholdB_def (n K₀ : ℕ) (δ lam ζ σ c₂ ι₂ : ℝ) :
    gaussianThresholdB n K₀ δ lam ζ σ c₂ ι₂ =
      2 * σ ^ 2 * (-(n : ℝ) * Real.log ((K₀ : ℝ) + 1 + ι₂) - Real.log (δ * lam) +
        Real.log ζ + Real.log c₂) := by rfl

private theorem gaussian_between_iff (n K₀ : ℕ) {δ lam ζ σ c₁ ι₁ D : ℝ}
    (hdl : 0 < δ * lam) (hζ : 0 < ζ) (h2σ : 0 < 2 * σ ^ 2) (hc₁ : 0 < c₁)
    (hbase₁ : 0 < (K₀ : ℝ) - 1 + ι₁) :
    (ζ * Real.exp (-(D ^ 2) / (2 * σ ^ 2))) / (δ * lam) ≤
        c₁ * ((K₀ : ℝ) - 1 + ι₁) ^ (-(n : ℤ)) ↔
      gaussianThresholdA n K₀ δ lam ζ σ c₁ ι₁ ≤ D ^ 2 := by
  have hlhs : 0 < (ζ * Real.exp (-(D ^ 2) / (2 * σ ^ 2))) / (δ * lam) :=
    div_pos (mul_pos hζ (Real.exp_pos _)) hdl
  have hrhs : 0 < c₁ * ((K₀ : ℝ) - 1 + ι₁) ^ (-(n : ℤ)) := mul_pos hc₁ (zpow_pos hbase₁ _)
  rw [← Real.log_le_log_iff hlhs hrhs,
    Real.log_div (mul_pos hζ (Real.exp_pos _)).ne' hdl.ne',
    Real.log_mul hζ.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hc₁.ne' (zpow_pos hbase₁ _).ne', Real.log_zpow, Int.cast_neg, Int.cast_natCast,
    gaussianThresholdA_def, neg_div]
  have hlin : (n : ℝ) * Real.log ((K₀ : ℝ) - 1 + ι₁) - Real.log (δ * lam) +
      Real.log ζ - Real.log c₁ ≤ D ^ 2 / (2 * σ ^ 2) ↔
      2 * σ ^ 2 * ((n : ℝ) * Real.log ((K₀ : ℝ) - 1 + ι₁) - Real.log (δ * lam) +
        Real.log ζ - Real.log c₁) ≤ D ^ 2 := by rw [le_div_iff₀ h2σ, mul_comm]
  rw [← hlin]; constructor <;> intro h <;> linarith

private theorem gaussian_within_iff (n K₀ : ℕ) {δ lam ζ σ c₂ ι₂ D : ℝ}
    (hdl : 0 < δ * lam) (hζ : 0 < ζ) (h2σ : 0 < 2 * σ ^ 2) (hc₂ : 0 < c₂)
    (hbase₂ : 0 < (K₀ : ℝ) + 1 + ι₂) :
    (δ * lam) / (ζ * Real.exp (-(D ^ 2) / (2 * σ ^ 2))) ≤
        c₂ * ((K₀ : ℝ) + 1 + ι₂) ^ (-(n : ℤ)) ↔
      D ^ 2 ≤ gaussianThresholdB n K₀ δ lam ζ σ c₂ ι₂ := by
  have hlhs : 0 < (δ * lam) / (ζ * Real.exp (-(D ^ 2) / (2 * σ ^ 2))) :=
    div_pos hdl (mul_pos hζ (Real.exp_pos _))
  have hrhs : 0 < c₂ * ((K₀ : ℝ) + 1 + ι₂) ^ (-(n : ℤ)) := mul_pos hc₂ (zpow_pos hbase₂ _)
  rw [← Real.log_le_log_iff hlhs hrhs,
    Real.log_div hdl.ne' (mul_pos hζ (Real.exp_pos _)).ne',
    Real.log_mul hζ.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hc₂.ne' (zpow_pos hbase₂ _).ne', Real.log_zpow, Int.cast_neg, Int.cast_natCast,
    gaussianThresholdB_def, neg_div]
  have hlin : D ^ 2 / (2 * σ ^ 2) ≤
      -(n : ℝ) * Real.log ((K₀ : ℝ) + 1 + ι₂) - Real.log (δ * lam) + Real.log ζ + Real.log c₂ ↔
      D ^ 2 ≤ 2 * σ ^ 2 * (-(n : ℝ) * Real.log ((K₀ : ℝ) + 1 + ι₂) - Real.log (δ * lam) +
        Real.log ζ + Real.log c₂) := by rw [div_le_iff₀ h2σ, mul_comm]
  rw [← hlin]; constructor <;> intro h <;> linarith

/-- Equivalence between `InNiceSetFin` for `gaussianBSFKernel` and the squared-distance thresholds
`gaussianThresholdA` and `gaussianThresholdB`. -/
theorem inNiceSetFin_gaussianBSFKernel_iff {n : ℕ} {𝒴 : Type*}
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (d : 𝒴 → 𝒴 → ℝ) (y : Fin n → 𝒴)
    {δ lam ζ σ c₁ c₂ ι₁ ι₂ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (hζ : 0 < ζ) (hσ : 0 < σ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hι₁ : 0 < ι₁) (hι₂ : 0 < ι₂) (hK₀ : 0 < P₀.parts.card) :
    InNiceSetFin P₀ (fun s t ↦ gaussianBSFKernel ζ σ d (y s) (y t)) δ lam c₁ c₂ ι₁ ι₂ ↔
      (∀ s t : Fin n, ¬ sameClusterPartition P₀ s t →
        gaussianThresholdA n P₀.parts.card δ lam ζ σ c₁ ι₁ ≤ d (y s) (y t) ^ 2) ∧
      (∀ s t : Fin n, sameClusterPartition P₀ s t → s ≠ t →
        d (y s) (y t) ^ 2 ≤ gaussianThresholdB n P₀.parts.card δ lam ζ σ c₂ ι₂) := by
  have hdl : 0 < δ * lam := mul_pos hδ hlam
  have h2σ : 0 < 2 * σ ^ 2 := by positivity
  have hbase₁ : 0 < (P₀.parts.card : ℝ) - 1 + ι₁ := by
    have : (1 : ℝ) ≤ (P₀.parts.card : ℝ) := Nat.one_le_cast.mpr hK₀; linarith
  have hbase₂ : 0 < (P₀.parts.card : ℝ) + 1 + ι₂ := by positivity
  rw [inNiceSetFin_iff]
  refine and_congr
    (forall₂_congr fun s t ↦ imp_congr_right fun _ ↦ by
      rw [gaussianBSFKernel_apply]
      exact gaussian_between_iff n P₀.parts.card hdl hζ h2σ hc₁ hbase₁)
    (forall₂_congr fun s t ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ by
      rw [gaussianBSFKernel_apply]
      exact ⟨fun h ↦ (gaussian_within_iff n P₀.parts.card hdl hζ h2σ hc₂ hbase₂).mp h.2,
        fun h ↦ ⟨mul_pos hζ (Real.exp_pos _),
          (gaussian_within_iff n P₀.parts.card hdl hζ h2σ hc₂ hbase₂).mpr h⟩⟩)

/-- Set-level characterization of `niceSetFin` for `gaussianBSFKernel`. -/
theorem niceSetFin_gaussianBSFKernel_eq {n : ℕ} {𝒴 : Type*}
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) (d : 𝒴 → 𝒴 → ℝ)
    {δ lam ζ σ c₁ c₂ ι₁ ι₂ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (hζ : 0 < ζ) (hσ : 0 < σ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hι₁ : 0 < ι₁) (hι₂ : 0 < ι₂) (hK₀ : 0 < P₀.parts.card) :
    niceSetFin P₀ (gaussianBSFKernel ζ σ d) δ lam c₁ c₂ ι₁ ι₂ =
      {y | (∀ s t : Fin n, ¬ sameClusterPartition P₀ s t →
            gaussianThresholdA n P₀.parts.card δ lam ζ σ c₁ ι₁ ≤ d (y s) (y t) ^ 2) ∧
          (∀ s t : Fin n, sameClusterPartition P₀ s t → s ≠ t →
            d (y s) (y t) ^ 2 ≤ gaussianThresholdB n P₀.parts.card δ lam ζ σ c₂ ι₂)} := by
  ext y
  exact inNiceSetFin_gaussianBSFKernel_iff P₀ d y hδ hlam hζ hσ hc₁ hc₂ hι₁ hι₂ hK₀

end ConsistencyFramework

end Papers.arxiv_2409_19129
