module

public import Papers.arxiv_2409_19129.Notation
public import Papers.arxiv_2409_19129.LaplacianSpectrum

import PaperLib.Combinatorics.MatrixTree.ConeGraph
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Determinant Ratio Bounds for Weighted Graph Laplacians (`arXiv:2409.19129`)

Formalizes the cluster determinant ratio upper and lower bounds from Section 5.2 and Supplementary
Section S2 of Yu Zheng, Leo L. Duan, and Arkaprava Roy, *"Consistency of Graphical Model-based
Clustering: Robust Clustering using Bayesian Spanning Forest"* (`arXiv:2409.19129`, `CC0 1.0`).
All results are proved under standard Lean axioms.

## Main declarations

- **Cluster Laplacians and cluster determinants**: `subWeightLapMatrix`, `clusterDet`,
  `clusterDet_def`, `clusterDet_empty`, `clusterDet_of_nonempty`, `clusterDet_pos_of_pos`,
  `clusterDet_eq_prod_eigenvalues₀`, `clusterDet_eq_card_mul_minor`.
- **Lemma 5.5 (`lem:ratio_det1`) and Weyl exponential bound (Sec. S2)**:
  `det_ratio_le_of_between_le_within_pos`, `det_ratio_le_of_between_le_within`,
  `det_ratio_le_exp_of_between_le_within`.
- **Aggregated cluster Laplacian and Lemma 5.6 (`lem:ineq_L_n`)**: `aggWeight`,
  `reducedLapMatrix`, `det_submatrix_reducedLapMatrix_mul_prod_le_labeled`,
  `det_submatrix_reducedLapMatrix_mul_prod_le`, `prod_clusterDet_le_of_reducedLapMatrix`.
- **Lemma 5.7 (`lem:ratio_det2`)**: `det_submatrix_reducedLapMatrix_const_mul`,
  `det_submatrix_reducedLapMatrix_const`, `prod_clusterDet_div_le_of_lower_bound`,
  `sup_prod_clusterDet_div_le_of_lower_bound`.

## Source correspondence

`main_bj.tex` (`arXiv:2409.19129`, `CC0 1.0`):
- `\label{lem:ratio_det1}` (`L1046–1106`): `det_ratio_le_of_between_le_within`,
  `det_ratio_le_of_between_le_within_pos`.
- Supplementary Section S2 (`L1567–1597`, `\label{ineq:first_prod}`):
  `det_ratio_le_exp_of_between_le_within`.
- `\label{lem:ineq_L_n}` (`L1112–1146`): `aggWeight`, `reducedLapMatrix`,
  `det_submatrix_reducedLapMatrix_mul_prod_le_labeled`,
  `det_submatrix_reducedLapMatrix_mul_prod_le`, `prod_clusterDet_le_of_reducedLapMatrix`.
- `\label{lem:ratio_det2}` (`L1148–1184`): `det_submatrix_reducedLapMatrix_const_mul`,
  `det_submatrix_reducedLapMatrix_const`, `prod_clusterDet_div_le_of_lower_bound`,
  `sup_prod_clusterDet_div_le_of_lower_bound`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2409_19129

/-! ### 1. Cluster Sub-Laplacians and Cluster Determinants -/

section ClusterDet

/-- Weighted graph Laplacian restricted to a cluster subset `A : Finset V`. -/
noncomputable def subWeightLapMatrix {V R : Type*} [DecidableEq V] [CommRing R]
    (f : V → V → R) (A : Finset V) : Matrix A A R :=
  weightLapMatrix (fun i j : A ↦ f i.1 j.1)

/-- Definitional expansion of `subWeightLapMatrix`. -/
theorem subWeightLapMatrix_def {V R : Type*} [DecidableEq V] [CommRing R]
    (f : V → V → R) (A : Finset V) :
    subWeightLapMatrix f A = weightLapMatrix (fun i j : A ↦ f i.1 j.1) := by
  unfold subWeightLapMatrix; rfl

/-- Entry of `subWeightLapMatrix` at `i j : A`. -/
@[simp, grind =]
theorem subWeightLapMatrix_apply {V R : Type*} [DecidableEq V] [CommRing R]
    (f : V → V → R) (A : Finset V) (i j : A) :
    subWeightLapMatrix f A i j = weightLapMatrix (fun u v : A ↦ f u.1 v.1) i j := by
  rw [subWeightLapMatrix_def]

/-- Symmetry of `f` passes to `subWeightLapMatrix f A`. -/
theorem isSymm_subWeightLapMatrix {V R : Type*} [DecidableEq V] [CommRing R]
    {f : V → V → R} (hf : ∀ i j, f i j = f j i) (A : Finset V) :
    (subWeightLapMatrix f A).IsSymm := by
  rw [subWeightLapMatrix_def]; exact isSymm_weightLapMatrix fun i j : A ↦ hf i.1 j.1

/-- Over `ℝ`, symmetry of `f` makes `subWeightLapMatrix f A` Hermitian. -/
theorem isHermitian_subWeightLapMatrix {V : Type*} [DecidableEq V] {f : V → V → ℝ}
    (hf : ∀ i j, f i j = f j i) (A : Finset V) :
    (subWeightLapMatrix f A).IsHermitian := by
  rw [subWeightLapMatrix_def]; exact isHermitian_weightLapMatrix fun i j : A ↦ hf i.1 j.1

/-- Over `ℝ`, `subWeightLapMatrix f A` is positive semidefinite for symmetric off-diagonal
nonnegative weights. -/
theorem posSemidef_subWeightLapMatrix {V : Type*} [DecidableEq V] {f : V → V → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) (A : Finset V) :
    (subWeightLapMatrix f A).PosSemidef := by
  rw [subWeightLapMatrix_def]
  exact posSemidef_weightLapMatrix (fun i j : A ↦ hf_symm i.1 j.1)
    (fun i j hij ↦ hf_nonneg i.1 j.1 (fun h ↦ hij (Subtype.ext h)))

/-- `subWeightLapMatrix f A` annihilates the all-ones vector under symmetric weights. -/
theorem subWeightLapMatrix_mulVec_one {V R : Type*} [DecidableEq V] [CommRing R]
    {f : V → V → R} (hf : ∀ i j, f i j = f j i) (A : Finset V) :
    subWeightLapMatrix f A *ᵥ (fun _ ↦ (1 : R)) = 0 := by
  rw [subWeightLapMatrix_def]; exact weightLapMatrix_mulVec_one fun i j : A ↦ hf i.1 j.1

/-- Cluster determinant `|L_A + |A|⁻¹ J|` for `A : Finset V` (defaulting to `1` on `∅`). -/
noncomputable def clusterDet {V : Type*} [DecidableEq V] (f : V → V → ℝ) (A : Finset V) : ℝ :=
  if A.Nonempty then (subWeightLapMatrix f A + (A.card : ℝ)⁻¹ • allOnesMatrix A ℝ).det else 1

/-- Definitional expansion of `clusterDet`. -/
theorem clusterDet_def {V : Type*} [DecidableEq V] (f : V → V → ℝ) (A : Finset V) :
    clusterDet f A =
      if A.Nonempty then (subWeightLapMatrix f A + (A.card : ℝ)⁻¹ • allOnesMatrix A ℝ).det
      else 1 := by
  unfold clusterDet; rfl

/-- Evaluation of `clusterDet` on the empty subset. -/
@[simp, grind =]
theorem clusterDet_empty {V : Type*} [DecidableEq V] (f : V → V → ℝ) :
    clusterDet f ∅ = 1 := by
  simp [clusterDet_def]

/-- Evaluation of `clusterDet` on a nonempty subset `A`. -/
@[simp, grind =]
theorem clusterDet_of_nonempty {V : Type*} [DecidableEq V]
    (f : V → V → ℝ) {A : Finset V} (hA : A.Nonempty) :
    clusterDet f A = (subWeightLapMatrix f A + (A.card : ℝ)⁻¹ • allOnesMatrix A ℝ).det := by
  simp [clusterDet_def, hA]

/-- Strict positivity of `clusterDet f A` for symmetric strictly positive off-diagonal weights on
a nonempty cluster `A`. -/
theorem clusterDet_pos_of_pos {V : Type*} [DecidableEq V] {f : V → V → ℝ}
    (hf_symm : ∀ i j, f i j = f j i)
    {A : Finset V} (hA : A.Nonempty) (hf_pos : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 < f i j) :
    0 < clusterDet f A := by
  rw [clusterDet_of_nonempty f hA, subWeightLapMatrix_def]
  have _ : Nonempty A := hA.coe_sort
  exact (posDef_weightLapMatrix_add_smul_allOnes_of_pos
    (fun i j : A ↦ hf_symm i.1 j.1)
    (fun i j hij ↦ hf_pos i.1 i.2 j.1 j.2 (fun h ↦ hij (Subtype.ext h)))
    (inv_pos.mpr (Nat.cast_pos.mpr hA.card_pos))).det_pos

/-- Spectral product formula expressing `clusterDet f A` as the product of the `A.card - 1`
largest eigenvalues of `subWeightLapMatrix f A`. -/
theorem clusterDet_eq_prod_eigenvalues₀ {V : Type*} [DecidableEq V] {f : V → V → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j)
    {A : Finset V} (hA : A.Nonempty) :
    clusterDet f A =
      ∏ i : Fin (A.card - 1),
        (isHermitian_subWeightLapMatrix hf_symm A).eigenvalues₀
          (i.castSucc.cast
            ((Nat.sub_add_cancel hA.card_pos).trans (Fintype.card_coe A).symm)) := by
  have _ : Nonempty A := hA.coe_sort
  have hcard : Fintype.card A = A.card := Fintype.card_coe A
  have h1 := det_add_inv_card_smul_allOnes_eq_prod
    (posSemidef_subWeightLapMatrix hf_symm hf_nonneg A) (subWeightLapMatrix_mulVec_one hf_symm A)
  rw [clusterDet_of_nonempty f hA,
    show (A.card : ℝ)⁻¹ = (Fintype.card A : ℝ)⁻¹ by rw [hcard], h1]
  exact Fintype.prod_equiv (finCongr (congrArg (· - 1) hcard)) _ _ fun _ ↦ by congr 1

private theorem det_add_inv_card_smul_allOnes_eq_card_mul_adjugate {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {L : Matrix V V ℝ} (hL : L.IsHermitian)
    (hL1 : L *ᵥ (fun _ ↦ 1) = 0) (r₀ : V) :
    (L + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det =
      (Fintype.card V : ℝ) * L.adjugate r₀ r₀ := by
  let lo : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hdet := @det_add_inv_card_smul_allOnes_eq_card_mul_det_submatrix V _ lo _ L hL hL1 r₀
  have hminor :
      (@Matrix.det (Fin (Fintype.card V - 1)) _ _ ℝ _
        (L.submatrix (@SimpleGraph.eraseOrderEmb V _ lo r₀)
          (@SimpleGraph.eraseOrderEmb V _ lo r₀))) =
        L.adjugate r₀ r₀ := by
    rw [@SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate V _ lo ℝ _ L r₀ r₀]
    have hsign :
        (-1 : ℝ) ^ (@SimpleGraph.ordRank V _ lo r₀ + @SimpleGraph.ordRank V _ lo r₀) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsign, one_mul]; congr 1
  rw [hminor] at hdet; convert hdet

/-- Principal-minor formula expressing `clusterDet f A` as `A.card` times any principal cofactor
of `subWeightLapMatrix f A`. -/
theorem clusterDet_eq_card_mul_minor {V : Type*} [LinearOrder V] {f : V → V → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) {A : Finset V} (hA : A.Nonempty) (r₀ : A) :
    clusterDet f A =
      (A.card : ℝ) *
        ((subWeightLapMatrix f A).submatrix (SimpleGraph.eraseOrderEmb r₀)
          (SimpleGraph.eraseOrderEmb r₀)).det := by
  have _ : Nonempty A := hA.coe_sort
  have hcard : Fintype.card A = A.card := Fintype.card_coe A
  have hdet := det_add_inv_card_smul_allOnes_eq_card_mul_det_submatrix
    (isHermitian_subWeightLapMatrix hf_symm A) (subWeightLapMatrix_mulVec_one hf_symm A) r₀
  rw [clusterDet_of_nonempty f hA]
  convert hdet using 2 <;> simp [hcard]

end ClusterDet

/-! ### 2. Lemma 5.5 (`lem:ratio_det1`) and Weyl Exponential Bound (Section S2) -/

section Lemma5_5

private noncomputable def withinCapWeight {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (f : V → V → ℝ) (ε : ℝ) (s t : V) : ℝ :=
  if sameClusterPartition P s t then f s t else ε

private noncomputable def betweenSlackWeight {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (f : V → V → ℝ) (ε : ℝ) (s t : V) : ℝ :=
  if sameClusterPartition P s t then 0 else ε - f s t

private theorem withinCapWeight_symm {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ s t, f s t = f t s) (ε : ℝ) (s t : V) :
    withinCapWeight P f ε s t = withinCapWeight P f ε t s := by
  simp only [withinCapWeight, sameClusterPartition_comm (P := P) (s := s) (t := t)]
  split_ifs <;> simp [hf_symm s t]

private theorem betweenSlackWeight_symm {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ s t, f s t = f t s) (ε : ℝ) (s t : V) :
    betweenSlackWeight P f ε s t = betweenSlackWeight P f ε t s := by
  simp only [betweenSlackWeight, sameClusterPartition_comm (P := P) (s := s) (t := t)]
  split_ifs <;> simp [hf_symm s t]

private theorem withinCapWeight_pos_of {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ} {ε γ : ℝ}
    (hε : 0 < ε) (hγ : 0 < γ)
    (h_within : ∀ s t, sameClusterPartition P s t → s ≠ t → γ ≤ f s t)
    {s t : V} (hst : s ≠ t) : 0 < withinCapWeight P f ε s t := by
  dsimp only [withinCapWeight]
  split_ifs with hsc
  · exact lt_of_lt_of_le hγ (h_within s t hsc hst)
  · exact hε

private theorem weightLapMatrix_eq_withinCap_sub_betweenSlack {V : Type*} [Fintype V]
    [DecidableEq V] (P : Finpartition (Finset.univ : Finset V)) (f : V → V → ℝ) (ε : ℝ) :
    weightLapMatrix f =
      weightLapMatrix (withinCapWeight P f ε) - weightLapMatrix (betweenSlackWeight P f ε) := by
  have hp : ∀ s t : V, f s t = withinCapWeight P f ε s t - betweenSlackWeight P f ε s t := by
    intro s t; dsimp only [withinCapWeight, betweenSlackWeight]; split_ifs <;> ring
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.sub_apply, weightLapMatrix_apply_same, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hp k i
  · rw [Matrix.sub_apply, weightLapMatrix_apply_ne _ hij, weightLapMatrix_apply_ne _ hij,
      weightLapMatrix_apply_ne _ hij, hp i j]; ring

private noncomputable def sigmaOfPartition {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) : V ≃ (A : P.parts) × A.1 :=
  (Equiv.subtypeUnivEquiv (fun x : V ↦ Finset.mem_univ x)).symm.trans P.equivSigmaParts

@[simp]
private theorem sigmaOfPartition_symm_val {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (x : (A : P.parts) × A.1) :
    (sigmaOfPartition P).symm x = x.2.1 := rfl

private theorem sameClusterPartition_sigmaOfPartition_iff {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (x y : (A : P.parts) × A.1) :
    sameClusterPartition P x.2.1 y.2.1 ↔ x.1 = y.1 := by
  rw [sameClusterPartition_iff, P.part_eq_of_mem x.1.2 x.2.2, P.part_eq_of_mem y.1.2 y.2.2]
  exact ⟨Subtype.ext, congrArg Subtype.val⟩

private noncomputable def blockLapWithShift {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (f : V → V → ℝ) (ε : ℝ) (A : P.parts) :
    Matrix A.1 A.1 ℝ :=
  subWeightLapMatrix f A.1 +
    (((Fintype.card V : ℝ) - A.1.card) * ε) • (1 : Matrix A.1 A.1 ℝ) +
    ε • allOnesMatrix A.1 ℝ

private theorem reindex_withinCap_add_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (f : V → V → ℝ) (ε : ℝ) :
    Matrix.reindex (sigmaOfPartition P) (sigmaOfPartition P)
        (weightLapMatrix (withinCapWeight P f ε) + ε • allOnesMatrix V ℝ) =
      Matrix.blockDiagonal' (blockLapWithShift P f ε) := by
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    allOnesMatrix_apply, smul_eq_mul, mul_one, Matrix.blockDiagonal'_apply]
  simp only [sigmaOfPartition_symm_val]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceDIte, cast_eq, blockLapWithShift, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, allOnesMatrix_apply, smul_eq_mul, mul_one, subWeightLapMatrix_apply,
      weightLapMatrix_apply_same]
    have hsum_univ :
        ∑ k ∈ Finset.univ.erase x.2.1, withinCapWeight P f ε k x.2.1 =
          ∑ k ∈ x.1.1.erase x.2.1, f k x.2.1 + ∑ _k ∈ Finset.univ \ x.1.1, ε := by
      have huniv : Finset.univ.erase x.2.1 = (x.1.1.erase x.2.1) ∪ (Finset.univ \ x.1.1) := by
        ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_sdiff, true_and]
        exact ⟨fun hk ↦ if hkA : k ∈ x.1.1 then Or.inl ⟨hk, hkA⟩ else Or.inr hkA,
          fun h ↦ h.elim And.left fun hkA hEq ↦ hkA (hEq ▸ x.2.2)⟩
      have hdisj : Disjoint (x.1.1.erase x.2.1) (Finset.univ \ x.1.1) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦
          (Finset.mem_sdiff.mp hk2).2 (Finset.mem_erase.mp hk1).2
      rw [huniv, Finset.sum_union hdisj]; congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hsc := sameClusterPartition_iff_exists.mpr
          ⟨x.1.1, x.1.2, (Finset.mem_erase.mp hk).2, x.2.2⟩
        rw [withinCapWeight, ite_eq_left_iff.mpr fun h ↦ (h hsc).elim]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hnot : ¬ sameClusterPartition P k x.2.1 := fun hsc ↦ by
          have heq := sameClusterPartition_iff.mp hsc
          rw [P.part_eq_of_mem x.1.2 x.2.2] at heq
          exact (Finset.mem_sdiff.mp hk).2 (heq ▸ P.mem_part (Finset.mem_univ k))
        rw [withinCapWeight, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    have hsum_sub :
        ∑ k ∈ Finset.univ.erase x.2, f k.1 x.2.1 = ∑ k ∈ x.1.1.erase x.2.1, f k x.2.1 :=
      Finset.sum_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h), k.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).2⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    have hcard_sdiff : (Finset.univ \ x.1.1).card = Fintype.card V - x.1.1.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ x.1.1), Finset.card_univ]
    have hcard_le : x.1.1.card ≤ Fintype.card V := by
      simpa only [Finset.card_univ] using Finset.card_le_univ x.1.1
    rw [hsum_univ, hsum_sub, Finset.sum_const, nsmul_eq_mul, hcard_sdiff, Nat.cast_sub hcard_le]
  · by_cases hfst : x.1 = y.1
    · rcases x with ⟨a, ax⟩; rcases y with ⟨b, by_⟩; dsimp only at hfst; subst hfst
      have hne : ax.1 ≠ by_.1 := fun h ↦ hxy (congrArg (Sigma.mk a) (Subtype.ext h))
      have hne_sub : ax ≠ by_ := fun h ↦ hne (congrArg Subtype.val h)
      have hsc := (sameClusterPartition_sigmaOfPartition_iff P ⟨a, ax⟩ ⟨a, by_⟩).mpr rfl
      simp only [↓reduceDIte, cast_eq, blockLapWithShift, Matrix.add_apply, Matrix.smul_apply,
        allOnesMatrix_apply, smul_eq_mul, mul_one, weightLapMatrix_apply_ne _ hne,
        withinCapWeight, hsc, ↓reduceIte, subWeightLapMatrix_apply]
      rw [weightLapMatrix_apply_ne _ hne_sub, Matrix.one_apply_ne hne_sub, mul_zero, add_zero]
    · have hne : x.2.1 ≠ y.2.1 := fun heq ↦ hfst
        (Subtype.ext (P.eq_of_mem_parts x.1.2 y.1.2 x.2.2 (heq ▸ y.2.2)))
      have hnot : ¬ sameClusterPartition P x.2.1 y.2.1 := by
        rwa [sameClusterPartition_sigmaOfPartition_iff]
      simp only [hfst, ↓reduceDIte, weightLapMatrix_apply_ne _ hne, withinCapWeight, hnot,
        ↓reduceIte, neg_add_cancel]

private theorem det_withinCap_add_smul_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t) (ε : ℝ) :
    (weightLapMatrix (withinCapWeight P f ε) + ε • allOnesMatrix V ℝ).det =
      ((Fintype.card V : ℝ) * ε) ^ P.parts.card *
        ∏ A : P.parts, ∏ j : Fin (A.1.card - 1),
          ((isHermitian_subWeightLapMatrix hf_symm A.1).eigenvalues₀
            (j.castSucc.cast
              ((Nat.sub_add_cancel (P.nonempty_of_mem_parts A.2).card_pos).trans
                (Fintype.card_coe A.1).symm)) +
            ((Fintype.card V : ℝ) - A.1.card) * ε) := by
  have hre :
      (weightLapMatrix (withinCapWeight P f ε) + ε • allOnesMatrix V ℝ).det =
        (Matrix.blockDiagonal' (blockLapWithShift P f ε)).det := by
    rw [← reindex_withinCap_add_allOnes P f ε, Matrix.reindex_apply,
      Matrix.det_submatrix_equiv_self]
  rw [hre, Matrix.det_blockDiagonal']
  have hblock : ∀ A : P.parts,
      (blockLapWithShift P f ε A).det =
        ((Fintype.card V : ℝ) * ε) *
          ∏ j : Fin (A.1.card - 1),
            ((isHermitian_subWeightLapMatrix hf_symm A.1).eigenvalues₀
              (j.castSucc.cast
                ((Nat.sub_add_cancel (P.nonempty_of_mem_parts A.2).card_pos).trans
                  (Fintype.card_coe A.1).symm)) +
              ((Fintype.card V : ℝ) - A.1.card) * ε) := fun A ↦ by
    have _ : Nonempty A.1 := (P.nonempty_of_mem_parts A.2).coe_sort
    have hcard : Fintype.card A.1 = A.1.card := Fintype.card_coe A.1
    have hdet := det_add_smul_one_add_smul_allOnes
      (posSemidef_subWeightLapMatrix hf_symm hf_nonneg A.1)
      (subWeightLapMatrix_mulVec_one hf_symm A.1) (((Fintype.card V : ℝ) - A.1.card) * ε) ε
    rw [blockLapWithShift, hdet,
      show (Fintype.card A.1 : ℝ) * ε + ((Fintype.card V : ℝ) - A.1.card) * ε =
        (Fintype.card V : ℝ) * ε by rw [hcard]; ring]
    congr 1; exact Fintype.prod_equiv (finCongr (congrArg (· - 1) hcard)) _ _ fun _ ↦ by congr 2
  simp_rw [hblock, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    mul_pow]

private theorem withinCap_add_smul_inv_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ s t, f s t = f t s) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (h_within : ∀ s t, sameClusterPartition P s t → s ≠ t → γ ≤ f s t) :
    (weightLapMatrix (withinCapWeight P f ε) + ε • allOnesMatrix V ℝ)⁻¹ *ᵥ (fun _ ↦ (1 : ℝ)) =
      ((Fintype.card V : ℝ) * ε)⁻¹ • (fun _ ↦ (1 : ℝ)) := by
  let M := weightLapMatrix (withinCapWeight P f ε) + ε • allOnesMatrix V ℝ
  have hunit : IsUnit M.det :=
    (posDef_weightLapMatrix_add_smul_allOnes_of_pos (withinCapWeight_symm P hf_symm ε)
      (fun s t hst ↦ withinCapWeight_pos_of P hε hγ h_within hst) hε).det_pos.ne'.isUnit
  have hM1 : M *ᵥ (fun _ ↦ (1 : ℝ)) = ((Fintype.card V : ℝ) * ε) • (fun _ ↦ (1 : ℝ)) := by
    ext i
    rw [Matrix.add_mulVec, weightLapMatrix_mulVec_one (withinCapWeight_symm P hf_symm ε),
      zero_add, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, allOnesMatrix_apply, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]; ring
  have hM_inv : M⁻¹ *ᵥ (M *ᵥ (fun _ ↦ (1 : ℝ))) = (fun _ ↦ (1 : ℝ)) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
  rw [hM1, Matrix.mulVec_smul] at hM_inv
  have hne : (Fintype.card V : ℝ) * ε ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hε.ne'
  simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using
    congrArg (((Fintype.card V : ℝ) * ε)⁻¹ • ·) hM_inv

private theorem card_mul_le_subWeightLap_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ s t, f s t = f t s) {γ : ℝ} (hγ : 0 < γ)
    (h_within : ∀ s t, sameClusterPartition P s t → s ≠ t → γ ≤ f s t)
    (A : P.parts) (j : Fin (A.1.card - 1)) :
    (A.1.card : ℝ) * γ ≤
      (isHermitian_subWeightLapMatrix hf_symm A.1).eigenvalues₀
        (j.castSucc.cast
          ((Nat.sub_add_cancel (P.nonempty_of_mem_parts A.2).card_pos).trans
            (Fintype.card_coe A.1).symm)) := by
  have hA_ne := P.nonempty_of_mem_parts A.2
  have _ : Nonempty A.1 := hA_ne.coe_sort
  have hcard : Fintype.card A.1 = A.1.card := Fintype.card_coe A.1
  have hweyl := card_mul_le_eigenvalues₀_weightLapMatrix (W := A.1) hγ.le
    (fun s t ↦ hf_symm s.1 t.1)
    (fun s t hst ↦ h_within s.1 t.1
      (sameClusterPartition_iff_exists.mpr ⟨A.1, A.2, s.2, t.2⟩) (fun h ↦ hst (Subtype.ext h)))
    (isHermitian_subWeightLapMatrix hf_symm A.1)
    (j.castSucc.cast ((Nat.sub_add_cancel hA_ne.card_pos).trans hcard.symm)) (by simp [hcard])
  exact (show (A.1.card : ℝ) * γ = (Fintype.card A.1 : ℝ) * γ by rw [hcard]).trans_le hweyl

/-- Upper bound on the Laplacian determinant ratio when within-cluster off-diagonal weights are
at least `γ > 0` and cross-cluster weights are at most `ε > 0`. -/
theorem det_ratio_le_of_between_le_within_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (h_between : ∀ s t, ¬ sameClusterPartition P s t → f s t ≤ ε)
    (h_within : ∀ s t, sameClusterPartition P s t → s ≠ t → γ ≤ f s t) :
    (weightLapMatrix f + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det /
        ∏ A ∈ P.parts, clusterDet f A ≤
      ((Fintype.card V : ℝ) * ε) ^ (P.parts.card - 1) *
        ∏ A : P.parts, ∏ j : Fin (A.1.card - 1),
          (1 + (((Fintype.card V : ℝ) - A.1.card) * ε) /
            (isHermitian_subWeightLapMatrix hf_symm A.1).eigenvalues₀
              (j.castSucc.cast
                ((Nat.sub_add_cancel (P.nonempty_of_mem_parts A.2).card_pos).trans
                  (Fintype.card_coe A.1).symm))) := by
  let eig (A : P.parts) (j : Fin (A.1.card - 1)) : ℝ :=
    (isHermitian_subWeightLapMatrix hf_symm A.1).eigenvalues₀
      (j.castSucc.cast ((Nat.sub_add_cancel (P.nonempty_of_mem_parts A.2).card_pos).trans
        (Fintype.card_coe A.1).symm))
  let A_mat := weightLapMatrix (withinCapWeight P f ε)
  let B_mat := weightLapMatrix (betweenSlackWeight P f ε)
  have hB_psd : B_mat.PosSemidef :=
    posSemidef_weightLapMatrix (betweenSlackWeight_symm P hf_symm ε) fun s t _ ↦ by
      dsimp only [betweenSlackWeight]; split_ifs with hsc
      exacts [le_rfl, sub_nonneg.mpr (h_between s t hsc)]
  have hdet_le_A :
      (weightLapMatrix f + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det ≤
        (A_mat + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det := by
    rw [show A_mat + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ =
      (weightLapMatrix f + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ) + B_mat by
      rw [weightLapMatrix_eq_withinCap_sub_betweenSlack P f ε]; abel]
    exact det_le_det_add_of_posSemidef
      (posSemidef_weightLapMatrix_add_smul_allOnes hf_symm hf_nonneg
        (inv_nonneg.mpr (Nat.cast_nonneg _))) hB_psd
  let M := A_mat + ε • allOnesMatrix V ℝ
  have hM_unit : IsUnit M :=
    (posDef_weightLapMatrix_add_smul_allOnes_of_pos (withinCapWeight_symm P hf_symm ε)
      (fun s t hst ↦ withinCapWeight_pos_of P hε hγ h_within hst) hε).isUnit
  have hA_split :
      A_mat + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ =
        M + Matrix.vecMulVec (fun _ ↦ (Fintype.card V : ℝ)⁻¹ - ε) (fun _ ↦ 1) := by
    ext i j; simp only [M, Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, mul_one]; ring
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfactor :
      1 + (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (M⁻¹ *ᵥ (fun _ ↦ (Fintype.card V : ℝ)⁻¹ - ε)) =
        ((Fintype.card V : ℝ) * ε)⁻¹ := by
    rw [show (fun _ : V ↦ (Fintype.card V : ℝ)⁻¹ - ε) =
        ((Fintype.card V : ℝ)⁻¹ - ε) • (fun _ : V ↦ (1 : ℝ)) by ext; simp [smul_eq_mul],
      Matrix.mulVec_smul, withinCap_add_smul_inv_mulVec_one P hf_symm hε hγ h_within,
      smul_smul, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn_ne, hε.ne']; ring
  have hP_pos : 0 < P.parts.card := (P.parts_nonempty Finset.univ_nonempty.ne_empty).card_pos
  have hA_num :
      (A_mat + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det =
        ((Fintype.card V : ℝ) * ε) ^ (P.parts.card - 1) *
          ∏ A : P.parts, ∏ j : Fin (A.1.card - 1),
            (eig A j + ((Fintype.card V : ℝ) - A.1.card) * ε) := by
    rw [hA_split, matrix_determinant_lemma hM_unit, hfactor,
      det_withinCap_add_smul_allOnes P hf_symm hf_nonneg ε,
      mul_comm _ (((Fintype.card V : ℝ) * ε)⁻¹), ← mul_assoc,
      mul_comm (((Fintype.card V : ℝ) * ε)⁻¹)]
    congr 1; conv_lhs => rw [← Nat.sub_add_cancel hP_pos, pow_succ, mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero hn_ne hε.ne'), mul_one]
  have hprod_denom_pos : 0 < ∏ A ∈ P.parts, clusterDet f A :=
    Finset.prod_pos fun A hA ↦ clusterDet_pos_of_pos hf_symm (P.nonempty_of_mem_parts hA)
      fun i hi j hj hij ↦ lt_of_lt_of_le hγ
        (h_within i j (sameClusterPartition_iff_exists.mpr ⟨A, hA, hi, hj⟩) hij)
  have heig_pos : ∀ (A : P.parts) (j : Fin (A.1.card - 1)), 0 < eig A j := fun A j ↦
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (P.nonempty_of_mem_parts A.2).card_pos) hγ)
      (card_mul_le_subWeightLap_eigenvalues₀ P hf_symm hγ h_within A j)
  have hprod_eq : (∏ A ∈ P.parts, clusterDet f A) =
      ∏ A : P.parts, ∏ j : Fin (A.1.card - 1), eig A j := by
    rw [← Finset.prod_coe_sort P.parts (clusterDet f)]
    exact Fintype.prod_equiv (Equiv.refl P.parts) _ _ fun A ↦
      clusterDet_eq_prod_eigenvalues₀ hf_symm hf_nonneg (P.nonempty_of_mem_parts A.2)
  refine (div_le_div_of_nonneg_right hdet_le_A hprod_denom_pos.le).trans_eq ?_
  rw [hA_num, hprod_eq, mul_div_assoc]; congr 1
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun A _ ↦ by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      have hne := (heig_pos A j).ne'; dsimp only [eig] at hne ⊢; field_simp [hne]

/-- Upper bound on the Laplacian determinant ratio when `0 < ε` separates cross-cluster weights
(`f s t ≤ ε`) from within-cluster off-diagonal weights (`ε ≤ f s t`). -/
theorem det_ratio_le_of_between_le_within {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t)
    {ε : ℝ} (hε : 0 < ε)
    (h_between : ∀ s t, ¬ sameClusterPartition P s t → f s t ≤ ε)
    (h_within : ∀ s t, sameClusterPartition P s t → s ≠ t → ε ≤ f s t) :
    (weightLapMatrix f + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det /
        ∏ A ∈ P.parts, clusterDet f A ≤
      ((Fintype.card V : ℝ) * ε) ^ (P.parts.card - 1) *
        ∏ A : P.parts, ∏ j : Fin (A.1.card - 1),
          (1 + (((Fintype.card V : ℝ) - A.1.card) * ε) /
            (isHermitian_subWeightLapMatrix hf_symm A.1).eigenvalues₀
              (j.castSucc.cast
                ((Nat.sub_add_cancel (P.nonempty_of_mem_parts A.2).card_pos).trans
                  (Fintype.card_coe A.1).symm))) :=
  det_ratio_le_of_between_le_within_pos P hf_symm hf_nonneg hε hε h_between h_within

/-- Combined Weyl spectral and exponential upper bound on the Laplacian determinant ratio:
`det_ratio ≤ (n * ε) ^ (K - 1) * exp ((ε / γ) * ((K - 1) * n))`. -/
theorem det_ratio_le_exp_of_between_le_within {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (h_between : ∀ s t, ¬ sameClusterPartition P s t → f s t ≤ ε)
    (h_within : ∀ s t, sameClusterPartition P s t → s ≠ t → γ ≤ f s t) :
    (weightLapMatrix f + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det /
        ∏ A ∈ P.parts, clusterDet f A ≤
      ((Fintype.card V : ℝ) * ε) ^ (P.parts.card - 1) *
        Real.exp ((ε / γ) * ((P.parts.card - 1 : ℕ) * (Fintype.card V : ℝ))) := by
  let eig (A : P.parts) (j : Fin (A.1.card - 1)) : ℝ :=
    (isHermitian_subWeightLapMatrix hf_symm A.1).eigenvalues₀
      (j.castSucc.cast ((Nat.sub_add_cancel (P.nonempty_of_mem_parts A.2).card_pos).trans
        (Fintype.card_coe A.1).symm))
  have h55 := det_ratio_le_of_between_le_within_pos P hf_symm hf_nonneg hε hγ h_between h_within
  have hterm_le : ∀ (A : P.parts) (j : Fin (A.1.card - 1)),
      0 ≤ 1 + (((Fintype.card V : ℝ) - A.1.card) * ε) / eig A j ∧
      1 + (((Fintype.card V : ℝ) - A.1.card) * ε) / eig A j ≤
        Real.exp ((((Fintype.card V : ℝ) - A.1.card) * ε) / ((A.1.card : ℝ) * γ)) := fun A j ↦ by
    have heig_ge := card_mul_le_subWeightLap_eigenvalues₀ P hf_symm hγ h_within A j
    have hcm_pos : 0 < (A.1.card : ℝ) * γ :=
      mul_pos (Nat.cast_pos.mpr (P.nonempty_of_mem_parts A.2).card_pos) hγ
    have hdiff : 0 ≤ ((Fintype.card V : ℝ) - A.1.card) * ε := mul_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr (by simpa only [Finset.card_univ] using Finset.card_le_univ A.1))) hε.le
    refine ⟨add_nonneg zero_le_one (div_nonneg hdiff (lt_of_lt_of_le hcm_pos heig_ge).le), ?_⟩
    linarith [div_le_div_of_nonneg_left hdiff hcm_pos heig_ge,
      Real.add_one_le_exp ((((Fintype.card V : ℝ) - A.1.card) * ε) / ((A.1.card : ℝ) * γ))]
  have hprod_le :
      (∏ A : P.parts, ∏ j : Fin (A.1.card - 1),
        (1 + (((Fintype.card V : ℝ) - A.1.card) * ε) / eig A j)) ≤
        Real.exp (∑ A : P.parts, ((A.1.card - 1 : ℕ) : ℝ) *
          ((((Fintype.card V : ℝ) - A.1.card) * ε) / ((A.1.card : ℝ) * γ))) :=
    calc _ ≤ ∏ A : P.parts, ∏ _j : Fin (A.1.card - 1),
            Real.exp ((((Fintype.card V : ℝ) - A.1.card) * ε) / ((A.1.card : ℝ) * γ)) :=
            Finset.prod_le_prod₀ (fun A _ ↦ Finset.prod_nonneg fun j _ ↦ (hterm_le A j).1)
              fun A _ ↦ Finset.prod_le_prod₀ (fun j _ ↦ (hterm_le A j).1)
                fun j _ ↦ (hterm_le A j).2
      _ = ∏ A : P.parts, Real.exp (((A.1.card - 1 : ℕ) : ℝ) *
            ((((Fintype.card V : ℝ) - A.1.card) * ε) / ((A.1.card : ℝ) * γ))) :=
            Finset.prod_congr rfl fun A _ ↦ by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      _ = _ := (Real.exp_sum _ _).symm
  have hsum_le :
      (∑ A : P.parts, ((A.1.card - 1 : ℕ) : ℝ) *
        ((((Fintype.card V : ℝ) - A.1.card) * ε) / ((A.1.card : ℝ) * γ))) ≤
        (ε / γ) * ((P.parts.card - 1 : ℕ) * (Fintype.card V : ℝ)) := by
    have hterm_sum : ∀ A : P.parts, ((A.1.card - 1 : ℕ) : ℝ) *
        ((((Fintype.card V : ℝ) - A.1.card) * ε) / ((A.1.card : ℝ) * γ)) ≤
        (ε / γ) * ((Fintype.card V : ℝ) - A.1.card) := fun A ↦ by
      have hA_pos : (0 : ℝ) < A.1.card := Nat.cast_pos.mpr (P.nonempty_of_mem_parts A.2).card_pos
      have hdiv_le1 : ((A.1.card - 1 : ℕ) : ℝ) / (A.1.card : ℝ) ≤ 1 :=
        (div_le_one hA_pos).mpr (by exact_mod_cast Nat.sub_le A.1.card 1)
      have hmul_nonneg : 0 ≤ (ε / γ) * ((Fintype.card V : ℝ) - A.1.card) :=
        mul_nonneg (div_nonneg hε.le hγ.le) (sub_nonneg.mpr (Nat.cast_le.mpr
          (by simpa [Finset.card_univ] using Finset.card_le_univ A.1)))
      calc _ = (((A.1.card - 1 : ℕ) : ℝ) / (A.1.card : ℝ)) *
              ((ε / γ) * ((Fintype.card V : ℝ) - A.1.card)) := by field_simp [hA_pos.ne', hγ.ne']
        _ ≤ 1 * ((ε / γ) * ((Fintype.card V : ℝ) - A.1.card)) :=
              mul_le_mul_of_nonneg_right hdiv_le1 hmul_nonneg
        _ = _ := one_mul _
    have hsum_parts : ∑ A : P.parts, ((Fintype.card V : ℝ) - A.1.card) =
        ((P.parts.card - 1 : ℕ) * (Fintype.card V : ℝ)) := by
      have hsumA : (∑ A : P.parts, (A.1.card : ℝ)) = Fintype.card V := by
        rw [Finset.sum_coe_sort P.parts (fun A ↦ (A.card : ℝ)), ← Nat.cast_sum,
          P.sum_card_parts, Finset.card_univ]
      have hP_pos : 1 ≤ P.parts.card := (P.parts_nonempty Finset.univ_nonempty.ne_empty).card_pos
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, hsumA, Nat.cast_sub hP_pos, Nat.cast_one]; ring
    calc _ ≤ ∑ A : P.parts, (ε / γ) * ((Fintype.card V : ℝ) - A.1.card) :=
            Finset.sum_le_sum fun A _ ↦ hterm_sum A
      _ = _ := by rw [← Finset.mul_sum, hsum_parts]
  exact h55.trans (mul_le_mul_of_nonneg_left (hprod_le.trans (Real.exp_le_exp.mpr hsum_le))
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hε.le) _))

end Lemma5_5

/-! ### 3. Aggregated Cluster Laplacian and Lemma 5.6 (`lem:ineq_L_n`) -/

section Lemma5_6

/-- Aggregated cluster weight `τ_{AB} = ∑ i ∈ A, ∑ j ∈ B, f i j`. -/
noncomputable def aggWeight {V : Type*} (f : V → V → ℝ) (A B : Finset V) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, f i j

/-- Definitional expansion of `aggWeight`. -/
theorem aggWeight_def {V : Type*} (f : V → V → ℝ) (A B : Finset V) :
    aggWeight f A B = ∑ i ∈ A, ∑ j ∈ B, f i j := by
  unfold aggWeight; rfl

/-- Evaluation of `aggWeight`. -/
@[simp, grind =]
theorem aggWeight_apply {V : Type*} (f : V → V → ℝ) (A B : Finset V) :
    aggWeight f A B = ∑ i ∈ A, ∑ j ∈ B, f i j :=
  aggWeight_def f A B

/-- `aggWeight f` is symmetric when `f` is symmetric. -/
theorem aggWeight_symm {V : Type*} {f : V → V → ℝ} (hf_symm : ∀ i j, f i j = f j i)
    (A B : Finset V) :
    aggWeight f A B = aggWeight f B A := by
  simp only [aggWeight_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hf_symm i j

/-- `aggWeight f A B ≥ 0` when `A` and `B` are disjoint and `f` is off-diagonal nonnegative. -/
theorem aggWeight_nonneg_of_disjoint {V : Type*} {f : V → V → ℝ}
    (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) {A B : Finset V} (hAB : Disjoint A B) :
    0 ≤ aggWeight f A B := by
  rw [aggWeight_def]
  exact Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
    hf_nonneg i j (fun h ↦ Finset.disjoint_left.mp hAB hi (h ▸ hj))

/-- Reduced `|P.parts| × |P.parts|` cluster Laplacian `T_K` with weights `aggWeight f A B`. -/
noncomputable def reducedLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (f : V → V → ℝ) : Matrix P.parts P.parts ℝ :=
  weightLapMatrix (fun A B : P.parts ↦ aggWeight f A.1 B.1)

/-- Definitional expansion of `reducedLapMatrix`. -/
theorem reducedLapMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (f : V → V → ℝ) :
    reducedLapMatrix P f = weightLapMatrix (fun A B : P.parts ↦ aggWeight f A.1 B.1) := by
  unfold reducedLapMatrix; rfl

/-- Entry of `reducedLapMatrix P f` at `(A, B)`. -/
@[simp, grind =]
theorem reducedLapMatrix_apply {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (f : V → V → ℝ) (A B : P.parts) :
    reducedLapMatrix P f A B =
      weightLapMatrix (fun X Y : P.parts ↦ aggWeight f X.1 Y.1) A B := by
  rw [reducedLapMatrix_def]

/-- `reducedLapMatrix P f` is symmetric/Hermitian when `f` is symmetric. -/
theorem isHermitian_reducedLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) :
    (reducedLapMatrix P f).IsHermitian := by
  rw [reducedLapMatrix_def]
  exact isHermitian_weightLapMatrix fun A B : P.parts ↦ aggWeight_symm hf_symm A.1 B.1

/-- `reducedLapMatrix P f` is positive semidefinite when `f` is symmetric and off-diagonal
nonnegative. -/
theorem posSemidef_reducedLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) :
    (reducedLapMatrix P f).PosSemidef := by
  rw [reducedLapMatrix_def]
  exact posSemidef_weightLapMatrix (fun A B : P.parts ↦ aggWeight_symm hf_symm A.1 B.1)
    fun A B hAB ↦ aggWeight_nonneg_of_disjoint hf_nonneg
      (P.disjoint A.2 B.2 (Subtype.coe_injective.ne hAB))

/-- `reducedLapMatrix P f` annihilates the all-ones vector when `f` is symmetric. -/
theorem reducedLapMatrix_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) :
    reducedLapMatrix P f *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [reducedLapMatrix_def]
  exact weightLapMatrix_mulVec_one fun A B : P.parts ↦ aggWeight_symm hf_symm A.1 B.1

section KirchhoffProductInjection

variable {α : Type*} [Fintype α] [DecidableEq α] {K : ℕ}

private noncomputable abbrev crossEndpoints (V : LabeledPartition α K) (e : Sym2 (Fin K)) :
    Type _ :=
  { p : α × α // s(V.labelOf p.1, V.labelOf p.2) = e ∧ V.labelOf p.1 ≤ V.labelOf p.2 }

private noncomputable def crossEndpointsEquiv (V : LabeledPartition α K) {e : Sym2 (Fin K)}
    (he : ¬ e.IsDiag) :
    crossEndpoints V e ≃ V.parts (min e.out.1 e.out.2) × V.parts (max e.out.1 e.out.2) := by
  let k₁ : Fin K := min e.out.1 e.out.2
  let k₂ : Fin K := max e.out.1 e.out.2
  have hk_lt : k₁ < k₂ := min_lt_max.mpr fun h12 ↦
    he (by rw [← Sym2.mk_fst_out_snd_out e, h12]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hk_set : s(k₁, k₂) = e := by
    rcases le_total e.out.1 e.out.2 with hle | hle
    · simp only [k₁, k₂, min_eq_left hle, max_eq_right hle, Sym2.mk_fst_out_snd_out]
    · simp only [k₁, k₂, min_eq_right hle, max_eq_left hle, Sym2.eq_swap, Sym2.mk_fst_out_snd_out]
  have h_ord : ∀ p : crossEndpoints V e, V.labelOf p.1.1 = k₁ ∧ V.labelOf p.1.2 = k₂ := fun p ↦ by
    rcases Sym2.eq_iff.mp (p.2.1.trans hk_set.symm) with h | ⟨h1, h2⟩
    · exact h
    · exact absurd (le_antisymm hk_lt.le (h1 ▸ h2 ▸ p.2.2)) hk_lt.ne
  exact
    { toFun := fun p ↦ (⟨p.1.1, V.labelOf_eq_iff.mp (h_ord p).1⟩,
        ⟨p.1.2, V.labelOf_eq_iff.mp (h_ord p).2⟩)
      invFun := fun q ↦ ⟨(q.1.1, q.2.1),
        by rw [V.labelOf_eq_iff.mpr q.1.2, V.labelOf_eq_iff.mpr q.2.2, hk_set],
        by rw [V.labelOf_eq_iff.mpr q.1.2, V.labelOf_eq_iff.mpr q.2.2]; exact hk_lt.le⟩
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }

private noncomputable def treeProductAdj (V : LabeledPartition α K)
    (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (T : (k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree)
    (g : (e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1) (u v : α) : Prop :=
  (∃ (k : Fin K) (hu : u ∈ V.parts k) (hv : v ∈ V.parts k),
    (T k).toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
  (∃ e : S.toSimpleGraph.edgeFinsetClassical, s(u, v) = s((g e).1.1, (g e).1.2))

private theorem crossEndpoint_ne_of_edge (V : LabeledPartition α K)
    (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (e : S.toSimpleGraph.edgeFinsetClassical) (p : crossEndpoints V e.1) :
    V.labelOf p.1.1 ≠ V.labelOf p.1.2 := fun hlab ↦
  S.toSimpleGraph.not_isDiag_of_mem_edgeSet
    ((SimpleGraph.mem_edgeFinsetClassical S.toSimpleGraph e.1).mp e.2)
    (by rw [← p.2.1, hlab]; exact Sym2.mk_isDiag_iff.mpr rfl)

private noncomputable def treeProductGraph (V : LabeledPartition α K)
    (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (T : (k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree)
    (g : (e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1) : SimpleGraph α where
  Adj := treeProductAdj V S T g
  symm := ⟨by
    rintro u v (⟨k, hu, hv, hadj⟩ | ⟨e, he⟩)
    · exact Or.inl ⟨k, hv, hu, ((T k).toSimpleGraph.adj_comm _ _).mp hadj⟩
    · exact Or.inr ⟨e, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨by
    rintro u (⟨k, hu, _, hadj⟩ | ⟨e, he⟩)
    · exact (T k).toSimpleGraph.loopless.irrefl ⟨u, hu⟩ hadj
    · exact crossEndpoint_ne_of_edge V S e (g e)
        (congrArg V.labelOf (Sym2.mk_isDiag_iff.mp (he ▸ Sym2.mk_isDiag_iff.mpr rfl)))⟩

private theorem treeProductGraph_reachable_within (V : LabeledPartition α K)
    (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (T : (k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree)
    (g : (e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1)
    {k : Fin K} (u v : V.parts k) : (treeProductGraph V S T g).Reachable u.1 v.1 := by
  let hom : (T k).toSimpleGraph →g treeProductGraph V S T g :=
    ⟨Subtype.val, fun h ↦ Or.inl ⟨k, Subtype.prop _, Subtype.prop _, h⟩⟩
  obtain ⟨w⟩ := (T k).isTree.connected u v; exact (w.map hom).reachable

private theorem treeProductGraph_reachable_between (V : LabeledPartition α K)
    (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (T : (k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree)
    (g : (e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1)
    {k₁ k₂ : Fin K} (p : S.toSimpleGraph.Walk k₁ k₂) :
    ∀ (u : V.parts k₁) (v : V.parts k₂), (treeProductGraph V S T g).Reachable u.1 v.1 := by
  induction p with
  | nil => intro u v; exact treeProductGraph_reachable_within V S T g u v
  | @cons k₁ k' k₂ hadj _ ih =>
      intro u v
      let e : S.toSimpleGraph.edgeFinsetClassical := ⟨s(k₁, k'),
        (SimpleGraph.mem_edgeFinsetClassical S.toSimpleGraph s(k₁, k')).mpr
          ((S.toSimpleGraph.mem_edgeSet).mpr hadj)⟩
      have hcross : ∃ (a : V.parts k₁) (b : V.parts k'),
          (treeProductGraph V S T g).Adj a.1 b.1 := by
        rcases Sym2.eq_iff.mp (g e).2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨(g e).1.1, V.labelOf_eq_iff.mp h1⟩, ⟨(g e).1.2, V.labelOf_eq_iff.mp h2⟩,
            Or.inr ⟨e, rfl⟩⟩
        · exact ⟨⟨(g e).1.2, V.labelOf_eq_iff.mp h2⟩, ⟨(g e).1.1, V.labelOf_eq_iff.mp h1⟩,
            Or.inr ⟨e, Sym2.eq_swap⟩⟩
      obtain ⟨a, b, hab⟩ := hcross
      exact ((treeProductGraph_reachable_within V S T g u a).trans hab.reachable).trans (ih b v)

private noncomputable def internalEdgeFinset (V : LabeledPartition α K)
    (T : (k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree) (k : Fin K) :
    Finset (Sym2 α) :=
  (T k).toSimpleGraph.edgeFinsetClassical.map
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

private noncomputable def crossEdgeFinset (V : LabeledPartition α K)
    (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (g : (e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1) : Finset (Sym2 α) :=
  Finset.univ.image (fun e : S.toSimpleGraph.edgeFinsetClassical ↦ s((g e).1.1, (g e).1.2))

private theorem treeProductGraph_edgeFinsetClassical_eq (V : LabeledPartition α K)
    (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (T : (k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree)
    (g : (e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1) :
    (treeProductGraph V S T g).edgeFinsetClassical =
      Finset.univ.biUnion (internalEdgeFinset V T) ∪ crossEdgeFinset V S g := by
  ext e; induction e using Sym2.ind with
  | _ u v =>
      rw [SimpleGraph.mem_edgeFinsetClassical, SimpleGraph.mem_edgeSet, Finset.mem_union,
        Finset.mem_biUnion]
      change treeProductAdj V S T g u v ↔ _
      simp only [treeProductAdj, internalEdgeFinset, crossEdgeFinset, Finset.mem_univ, true_and,
        Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_image,
        SimpleGraph.mem_edgeFinsetClassical]
      constructor
      · rintro (⟨k, hu, hv, hadj⟩ | ⟨e, he⟩)
        · exact Or.inl ⟨k, s(⟨u, hu⟩, ⟨v, hv⟩), (T k).toSimpleGraph.mem_edgeSet.mpr hadj,
            by simp [Sym2.map_mk]⟩
        · exact Or.inr ⟨e, he.symm⟩
      · rintro (⟨k, e', he', hmap⟩ | ⟨e, he⟩)
        · induction e' using Sym2.ind with
          | _ x y =>
              rw [SimpleGraph.mem_edgeSet] at he'; rw [Sym2.map_mk, Sym2.eq_iff] at hmap
              rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨k, x.2, y.2, he'⟩
              · exact Or.inl ⟨k, y.2, x.2, ((T k).toSimpleGraph.adj_comm _ _).mp he'⟩
        · exact Or.inr ⟨e, he.symm⟩

private theorem internalEdgeFinset_pairwiseDisjoint (V : LabeledPartition α K)
    (T : (k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree) :
    (Set.univ : Set (Fin K)).PairwiseDisjoint (internalEdgeFinset V T) := by
  intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
  simp only [internalEdgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk] at he₁ he₂
  rcases he₁ with ⟨e₁, _, rfl⟩; rcases he₂ with ⟨e₂, _, heq⟩
  induction e₁ using Sym2.ind with
  | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | _ x₂ y₂ =>
          rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact hne (V.eq_of_mem_parts (hx ▸ x₂.2) x₁.2).symm
          · exact hne (V.eq_of_mem_parts (hx ▸ x₂.2) y₁.2).symm

private theorem disjoint_internal_crossEdgeFinset (V : LabeledPartition α K)
    (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (T : (k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree)
    (g : (e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1) :
    Disjoint (Finset.univ.biUnion (internalEdgeFinset V T)) (crossEdgeFinset V S g) := by
  rw [Finset.disjoint_left]; intro e he_int he_cross
  rcases Finset.mem_biUnion.mp he_int with ⟨k, _, hek⟩
  simp only [internalEdgeFinset, Finset.mem_map, Function.Embedding.coeFn_mk] at hek
  rcases hek with ⟨e', _, rfl⟩
  simp only [crossEdgeFinset, Finset.mem_image, Finset.mem_univ, true_and] at he_cross
  rcases he_cross with ⟨es, hes⟩
  induction e' using Sym2.ind with
  | _ x y =>
      rw [Sym2.map_mk, Sym2.eq_iff] at hes
      refine crossEndpoint_ne_of_edge V S es (g es) ?_
      rcases hes with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy, V.labelOf_eq_iff.mpr x.2, V.labelOf_eq_iff.mpr y.2]
      · rw [hx, hy, V.labelOf_eq_iff.mpr y.2, V.labelOf_eq_iff.mpr x.2]

private theorem crossEdge_inj (V : LabeledPartition α K)
    (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (g : (e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1) :
    Function.Injective
      (fun e : S.toSimpleGraph.edgeFinsetClassical ↦ s((g e).1.1, (g e).1.2)) := fun e₁ e₂ h ↦ by
  have hmap := congrArg (Sym2.map V.labelOf) h
  simp only [Sym2.map_mk, (g e₁).2.1, (g e₂).2.1] at hmap; exact Subtype.ext hmap

private theorem treeProductGraph_isTree [Nonempty α] (V : LabeledPartition α K)
    (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (T : (k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree)
    (g : (e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1) :
    (treeProductGraph V S T g).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, ?_⟩
  · obtain ⟨p⟩ := S.isTree.connected (V.labelOf u) (V.labelOf v)
    exact treeProductGraph_reachable_between V S T g p
      ⟨u, V.mem_parts_labelOf u⟩ ⟨v, V.mem_parts_labelOf v⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      ← SimpleGraph.edgeFinsetClassical_eq_edgeFinset, treeProductGraph_edgeFinsetClassical_eq,
      Finset.card_union_of_disjoint (disjoint_internal_crossEdgeFinset V S T g),
      Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ internalEdgeFinset_pairwiseDisjoint V T
        (Set.mem_univ k₁) (Set.mem_univ k₂) hne)]
    have hint_card : ∀ k : Fin K, (internalEdgeFinset V T k).card + 1 = (V.parts k).card := by
      intro k; rw [internalEdgeFinset, Finset.card_map]
      simpa [Fintype.card_coe] using SimpleGraph.card_edgeFinsetClassical_spanningTree (T k)
    have hcross_card : (crossEdgeFinset V S g).card + 1 = K := by
      rw [crossEdgeFinset, Finset.card_image_of_injective _ (crossEdge_inj V S g),
        Finset.card_univ, Fintype.card_coe]
      simpa [Fintype.card_fin] using SimpleGraph.card_edgeFinsetClassical_spanningTree S
    have hsum_parts : ∑ k : Fin K, (V.parts k).card = Fintype.card α := by
      rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ V.pairwiseDisjoint hne),
        V.biUnion_eq, Finset.card_univ]
    have hK_pos : 0 < K := Fin.pos (V.labelOf (Classical.arbitrary α))
    have hsum_int : ∑ k : Fin K, (internalEdgeFinset V T k).card + K = Fintype.card α := by
      calc ∑ k : Fin K, (internalEdgeFinset V T k).card + K
          = ∑ k : Fin K, ((internalEdgeFinset V T k).card + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_one]
        _ = ∑ k : Fin K, (V.parts k).card := Finset.sum_congr rfl fun k _ ↦ hint_card k
        _ = Fintype.card α := hsum_parts
    omega

private noncomputable def treeProductSpanning [Nonempty α] (V : LabeledPartition α K)
    (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (T : (k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree)
    (g : (e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1) :
    (⊤ : SimpleGraph α).SpanningTree :=
  ⟨treeProductGraph V S T g, le_top, treeProductGraph_isTree V S T g⟩

private theorem treeProductSpanning_injective [Nonempty α] (V : LabeledPartition α K) :
    Function.Injective
      (fun p : (Σ S : (⊤ : SimpleGraph (Fin K)).SpanningTree,
        ((k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree) ×
        ((e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1)) ↦
        treeProductSpanning V p.1 p.2.1 p.2.2) := by
  rintro ⟨S₁, T₁, g₁⟩ ⟨S₂, T₂, g₂⟩ heq
  have hgraph : treeProductGraph V S₁ T₁ g₁ = treeProductGraph V S₂ T₂ g₂ :=
    congrArg SimpleGraph.SpanningTree.toSimpleGraph heq
  have hT_iff : ∀ S T g (k : Fin K) (u v : V.parts k),
      (treeProductGraph V S T g).Adj u.1 v.1 ↔ (T k).toSimpleGraph.Adj u v := fun S T g k u v ↦
    ⟨by rintro (⟨k', hu', hv', hadj⟩ | ⟨e, he⟩)
        · have hk' : k' = k := V.eq_of_mem_parts hu' u.2; subst hk'; exact hadj
        · exfalso; have hmap := congrArg (Sym2.map V.labelOf) he
          simp only [Sym2.map_mk, (g e).2.1, V.labelOf_eq_iff.mpr u.2,
            V.labelOf_eq_iff.mpr v.2] at hmap
          exact S.toSimpleGraph.not_isDiag_of_mem_edgeSet
            ((SimpleGraph.mem_edgeFinsetClassical S.toSimpleGraph e.1).mp e.2)
            (hmap ▸ Sym2.mk_isDiag_iff.mpr rfl),
      fun h ↦ Or.inl ⟨k, u.2, v.2, h⟩⟩
  have hT_eq : T₁ = T₂ := funext fun k ↦ by
    ext u v
    exact ((hT_iff S₁ T₁ g₁ k u v).symm.trans (by rw [hgraph])).trans (hT_iff S₂ T₂ g₂ k u v)
  have hS_iff : ∀ S T g {k₁ k₂ : Fin K}, k₁ ≠ k₂ →
      (S.toSimpleGraph.Adj k₁ k₂ ↔
        ∃ (u : V.parts k₁) (v : V.parts k₂), (treeProductGraph V S T g).Adj u.1 v.1) := by
    intro S T g k₁ k₂ hkk; refine ⟨fun hadj ↦ ?_, ?_⟩
    · let e : S.toSimpleGraph.edgeFinsetClassical := ⟨s(k₁, k₂),
        (SimpleGraph.mem_edgeFinsetClassical S.toSimpleGraph s(k₁, k₂)).mpr
          ((S.toSimpleGraph.mem_edgeSet).mpr hadj)⟩
      rcases Sym2.eq_iff.mp (g e).2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨(g e).1.1, V.labelOf_eq_iff.mp h1⟩, ⟨(g e).1.2, V.labelOf_eq_iff.mp h2⟩,
          Or.inr ⟨e, rfl⟩⟩
      · exact ⟨⟨(g e).1.2, V.labelOf_eq_iff.mp h2⟩, ⟨(g e).1.1, V.labelOf_eq_iff.mp h1⟩,
          Or.inr ⟨e, Sym2.eq_swap⟩⟩
    · rintro ⟨u, v, (⟨k, hu, hv, _⟩ | ⟨e, he⟩)⟩
      · exact absurd ((V.eq_of_mem_parts u.2 hu).trans (V.eq_of_mem_parts v.2 hv).symm) hkk
      · have hmap := congrArg (Sym2.map V.labelOf) he
        simp only [Sym2.map_mk, V.labelOf_eq_iff.mpr u.2, V.labelOf_eq_iff.mpr v.2,
          (g e).2.1] at hmap
        have hmem := (SimpleGraph.mem_edgeFinsetClassical S.toSimpleGraph e.1).mp e.2
        rwa [← hmap, SimpleGraph.mem_edgeSet] at hmem
  have hS_eq : S₁ = S₂ := by
    ext k₁ k₂; by_cases hkk : k₁ = k₂
    · subst hkk; simp
    · have h1 := hS_iff S₁ T₁ g₁ hkk; rw [hgraph] at h1
      exact h1.trans (hS_iff S₂ T₂ g₂ hkk).symm
  subst hS_eq; subst hT_eq
  have hg_eq : g₁ = g₂ := funext fun e ↦ by
    have hpair1 : s((g₁ e).1.1, (g₁ e).1.2) ∈
        (treeProductGraph V S₁ T₁ g₁).edgeFinsetClassical := by
      rw [treeProductGraph_edgeFinsetClassical_eq, Finset.mem_union]
      exact Or.inr (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
    rw [hgraph, treeProductGraph_edgeFinsetClassical_eq, Finset.mem_union] at hpair1
    rcases hpair1 with hint | hcross
    · exact absurd (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩ :
        s((g₁ e).1.1, (g₁ e).1.2) ∈ crossEdgeFinset V S₁ g₁)
        (Finset.disjoint_left.mp (disjoint_internal_crossEdgeFinset V S₁ T₁ g₁) hint)
    · rcases Finset.mem_image.mp hcross with ⟨e', _, he'⟩
      have he_eq : e' = e := by
        have hmap := congrArg (Sym2.map V.labelOf) he'
        simp only [Sym2.map_mk, (g₁ e).2.1, (g₂ e').2.1] at hmap; exact Subtype.ext hmap
      subst he_eq
      rcases Sym2.eq_iff.mp he'.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · exact absurd (le_antisymm (g₁ e').2.2 (by rw [h1, h2]; exact (g₂ e').2.2))
          (crossEndpoint_ne_of_edge V S₁ e' (g₁ e'))
  subst hg_eq; rfl

private theorem prod_treeProductSpanning_eq [Nonempty α] (V : LabeledPartition α K)
    {f : α → α → ℝ} (hf_symm : ∀ i j, f i j = f j i) (S : (⊤ : SimpleGraph (Fin K)).SpanningTree)
    (T : (k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree)
    (g : (e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1) :
    (∏ e ∈ (treeProductSpanning V S T g).toSimpleGraph.edgeFinsetClassical,
        SimpleGraph.sym2Weight f e) =
      (∏ k : Fin K, ∏ e ∈ (T k).toSimpleGraph.edgeFinsetClassical,
        SimpleGraph.sym2Weight (fun i j : V.parts k ↦ f i.1 j.1) e) *
        ∏ e : S.toSimpleGraph.edgeFinsetClassical, f (g e).1.1 (g e).1.2 := by
  change (∏ e ∈ (treeProductGraph V S T g).edgeFinsetClassical, SimpleGraph.sym2Weight f e) = _
  rw [treeProductGraph_edgeFinsetClassical_eq,
    Finset.prod_union (disjoint_internal_crossEdgeFinset V S T g),
    Finset.prod_biUnion (fun k₁ _ k₂ _ hne ↦ internalEdgeFinset_pairwiseDisjoint V T
      (Set.mem_univ k₁) (Set.mem_univ k₂) hne)]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ by
      rw [internalEdgeFinset, Finset.prod_map]
      exact Finset.prod_congr rfl fun e _ ↦
        SimpleGraph.sym2Weight_map_of_symm Subtype.val hf_symm e
  · rw [crossEdgeFinset, Finset.prod_image (fun e₁ _ e₂ _ h ↦ crossEdge_inj V S g h)]
    exact Finset.prod_congr rfl fun e _ ↦ SimpleGraph.sym2Weight_mk_of_symm hf_symm _ _

private theorem sum_crossEndpoints_eq (V : LabeledPartition α K) {f : α → α → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) (S : (⊤ : SimpleGraph (Fin K)).SpanningTree) :
    ∑ g : ((e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1),
        ∏ e : S.toSimpleGraph.edgeFinsetClassical, f (g e).1.1 (g e).1.2 =
      ∏ e ∈ S.toSimpleGraph.edgeFinsetClassical,
        SimpleGraph.sym2Weight (fun k₁ k₂ : Fin K ↦ aggWeight f (V.parts k₁) (V.parts k₂)) e := by
  rw [← Fintype.prod_sum (fun e : S.toSimpleGraph.edgeFinsetClassical ↦
    fun p : crossEndpoints V e.1 ↦ f p.1.1 p.1.2),
    ← Finset.prod_coe_sort S.toSimpleGraph.edgeFinsetClassical]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hnotdiag : ¬ e.1.IsDiag := S.toSimpleGraph.not_isDiag_of_mem_edgeSet
    ((SimpleGraph.mem_edgeFinsetClassical S.toSimpleGraph e.1).mp e.2)
  rw [Fintype.sum_equiv (crossEndpointsEquiv V hnotdiag)
      (fun j : crossEndpoints V e.1 ↦ f j.1.1 j.1.2)
      (fun q : V.parts (min e.1.out.1 e.1.out.2) × V.parts (max e.1.out.1 e.1.out.2) ↦
        f q.1.1 q.2.1)
      (fun _ ↦ rfl), Fintype.sum_prod_type]
  have hmk : s(min e.1.out.1 e.1.out.2, max e.1.out.1 e.1.out.2) = e.1 := by
    have h0 := Sym2.mk_fst_out_snd_out e.1
    rcases le_total e.1.out.1 e.1.out.2 with hle | hle
    · rwa [min_eq_left hle, max_eq_right hle]
    · rwa [min_eq_right hle, max_eq_left hle, Sym2.eq_swap]
  conv_rhs =>
    rw [← hmk, SimpleGraph.sym2Weight_mk_of_symm (fun k₁ k₂ ↦ aggWeight_symm hf_symm _ _),
      aggWeight_def]
  simp only [Finset.sum_coe_sort]
  exact Finset.sum_coe_sort (V.parts (min e.1.out.1 e.1.out.2))
    (fun i ↦ ∑ j ∈ V.parts (max e.1.out.1 e.1.out.2), f i j)

end KirchhoffProductInjection

private theorem adjugate_reducedLapMatrix_mul_prod_le_labeled {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] {K : ℕ} (V : LabeledPartition α K) {f : α → α → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j)
    (r₀ : α) (k₀ : Fin K) (r : ∀ k : Fin K, V.parts k) :
    (weightLapMatrix (fun k₁ k₂ : Fin K ↦ aggWeight f (V.parts k₁) (V.parts k₂))).adjugate k₀ k₀ *
      ∏ k : Fin K, (subWeightLapMatrix f (V.parts k)).adjugate (r k) (r k) ≤
      (weightLapMatrix f).adjugate r₀ r₀ := by
  have hL : (weightLapMatrix f).adjugate r₀ r₀ =
      ∑ T : (⊤ : SimpleGraph α).SpanningTree,
        ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical, SimpleGraph.sym2Weight f e := by
    rw [weightLapMatrix_def]
    exact SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree ⊤ hf_symm r₀ r₀
  have hTK :
      (weightLapMatrix (fun k₁ k₂ : Fin K ↦
        aggWeight f (V.parts k₁) (V.parts k₂))).adjugate k₀ k₀ =
        ∑ S : (⊤ : SimpleGraph (Fin K)).SpanningTree,
          ∏ e ∈ S.toSimpleGraph.edgeFinsetClassical,
            SimpleGraph.sym2Weight
              (fun k₁ k₂ : Fin K ↦ aggWeight f (V.parts k₁) (V.parts k₂)) e := by
    rw [weightLapMatrix_def]
    exact SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree ⊤
      (fun k₁ k₂ ↦ aggWeight_symm hf_symm (V.parts k₁) (V.parts k₂)) k₀ k₀
  have hsub_mt : ∀ k : Fin K,
      (subWeightLapMatrix f (V.parts k)).adjugate (r k) (r k) =
      ∑ T : (⊤ : SimpleGraph (V.parts k)).SpanningTree,
        ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical,
          SimpleGraph.sym2Weight (fun i j : V.parts k ↦ f i.1 j.1) e := fun k ↦ by
    rw [subWeightLapMatrix_def, weightLapMatrix_def]
    exact SimpleGraph.adjugate_weightedLapMatrix_eq_sum_spanningTree ⊤
      (fun i j : V.parts k ↦ hf_symm i.1 j.1) (r k) (r k)
  rw [hL, hTK]; simp_rw [hsub_mt]
  rw [Fintype.prod_sum (fun k : Fin K ↦ fun T : (⊤ : SimpleGraph (V.parts k)).SpanningTree ↦
    ∏ e ∈ T.toSimpleGraph.edgeFinsetClassical,
      SimpleGraph.sym2Weight (fun i j : V.parts k ↦ f i.1 j.1) e), Finset.sum_mul_sum]
  let φ : (Σ S : (⊤ : SimpleGraph (Fin K)).SpanningTree,
      ((k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree) ×
      ((e : S.toSimpleGraph.edgeFinsetClassical) → crossEndpoints V e.1)) →
      (⊤ : SimpleGraph α).SpanningTree :=
    fun p ↦ treeProductSpanning V p.1 p.2.1 p.2.2
  have hsum_eq :
      (∑ S : (⊤ : SimpleGraph (Fin K)).SpanningTree,
        ∑ T : ((k : Fin K) → (⊤ : SimpleGraph (V.parts k)).SpanningTree),
          (∏ e ∈ S.toSimpleGraph.edgeFinsetClassical,
            SimpleGraph.sym2Weight
              (fun k₁ k₂ : Fin K ↦ aggWeight f (V.parts k₁) (V.parts k₂)) e) *
          (∏ k : Fin K, ∏ e ∈ (T k).toSimpleGraph.edgeFinsetClassical,
            SimpleGraph.sym2Weight (fun i j : V.parts k ↦ f i.1 j.1) e)) =
      ∑ p : _, ∏ e ∈ (φ p).toSimpleGraph.edgeFinsetClassical, SimpleGraph.sym2Weight f e := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun T _ ↦ by
        rw [← sum_crossEndpoints_eq V hf_symm S, Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ ↦ by
          rw [mul_comm, ← prod_treeProductSpanning_eq V hf_symm]
  let _ : DecidableEq (⊤ : SimpleGraph α).SpanningTree := Classical.decEq _
  have hφ_inj : Function.Injective φ := treeProductSpanning_injective V
  rw [hsum_eq, ← Finset.sum_image (f := fun H : (⊤ : SimpleGraph α).SpanningTree ↦
      ∏ e ∈ H.toSimpleGraph.edgeFinsetClassical, SimpleGraph.sym2Weight f e)
    (fun p₁ _ p₂ _ h ↦ hφ_inj h)]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun H _ _ ↦
    Finset.prod_nonneg fun e he ↦ ?_
  have hne : e.out.1 ≠ e.out.2 := fun h ↦
    H.toSimpleGraph.not_isDiag_of_mem_edgeSet
      ((SimpleGraph.mem_edgeFinsetClassical H.toSimpleGraph e).mp he)
      (by rw [← Sym2.mk_fst_out_snd_out e, h]; exact Sym2.mk_isDiag_iff.mpr rfl)
  rw [SimpleGraph.sym2Weight_def]; exact hf_nonneg e.out.1 e.out.2 hne

private theorem det_eraseOrderEmb_self_eq_adjugate {V R : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] [CommRing R] (M : Matrix V V R) (r₀ : V) :
    (M.submatrix (SimpleGraph.eraseOrderEmb r₀) (SimpleGraph.eraseOrderEmb r₀)).det =
      M.adjugate r₀ r₀ := by
  rw [SimpleGraph.det_submatrix_eraseOrderEmb_eq_sign_mul_adjugate,
    show (-1 : R) ^ (SimpleGraph.ordRank r₀ + SimpleGraph.ordRank r₀) = 1 by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow], one_mul]
  congr 1

private theorem reindex_reducedLapMatrix_fromFinpartition {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) (f : α → α → ℝ) :
    Matrix.reindex P.parts.equivFin.symm P.parts.equivFin.symm
        (weightLapMatrix (fun k₁ k₂ : Fin P.parts.card ↦
          aggWeight f ((LabeledPartition.fromFinpartition P).parts k₁)
            ((LabeledPartition.fromFinpartition P).parts k₂))) =
      reducedLapMatrix P f := by
  let e : Fin P.parts.card ≃ P.parts := P.parts.equivFin.symm
  ext A B; rw [Matrix.reindex_apply, Matrix.submatrix_apply, reducedLapMatrix_apply]
  by_cases hAB : A = B
  · subst hAB; simp only [weightLapMatrix_apply_same]
    refine Finset.sum_bij (fun k _ ↦ e k)
      (fun k hk ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (e.eq_symm_apply.mpr h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun C hC ↦ ⟨e.symm C, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hC).1 (e.symm.injective h), Finset.mem_univ _⟩,
        e.apply_symm_apply C⟩)
      (fun k _ ↦ by
        change aggWeight f (e k).1 (e (e.symm A)).1 = aggWeight f (e k).1 A.1
        rw [e.apply_symm_apply])
  · have hne : e.symm A ≠ e.symm B := fun h ↦ hAB (e.symm.injective h)
    rw [weightLapMatrix_apply_ne _ hAB, weightLapMatrix_apply_ne _ hne]
    change -aggWeight f (e (e.symm A)).1 (e (e.symm B)).1 = -aggWeight f A.1 B.1
    rw [e.apply_symm_apply, e.apply_symm_apply]

private theorem prod_clusterDet_eq_labeled {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finpartition (Finset.univ : Finset α)) {f : α → α → ℝ}
    (hf_symm : ∀ i j, f i j = f j i)
    (r : ∀ k : Fin P.parts.card, (LabeledPartition.fromFinpartition P).parts k) :
    (∏ A ∈ P.parts, clusterDet f A) =
      (∏ k : Fin P.parts.card, (((LabeledPartition.fromFinpartition P).parts k).card : ℝ)) *
        ∏ k : Fin P.parts.card,
          (subWeightLapMatrix f ((LabeledPartition.fromFinpartition P).parts k)).adjugate
            (r k) (r k) := by
  let V := LabeledPartition.fromFinpartition P
  rw [← Finset.prod_coe_sort P.parts (clusterDet f),
    ← Fintype.prod_equiv P.parts.equivFin.symm (fun k ↦ clusterDet f (V.parts k))
      (fun A : P.parts ↦ clusterDet f A.1) (fun _ ↦ rfl)]
  have h_cl : ∀ k : Fin P.parts.card,
      clusterDet f (V.parts k) =
        ((V.parts k).card : ℝ) * (subWeightLapMatrix f (V.parts k)).adjugate (r k) (r k) :=
    fun k ↦ by
      have _ : Nonempty (V.parts k) := ⟨r k⟩
      rw [clusterDet_of_nonempty f (V.nonempty k), ← Fintype.card_coe (V.parts k)]
      exact det_add_inv_card_smul_allOnes_eq_card_mul_adjugate
        (isHermitian_subWeightLapMatrix hf_symm (V.parts k))
        (subWeightLapMatrix_mulVec_one hf_symm (V.parts k)) (r k)
  simp_rw [h_cl, Finset.prod_mul_distrib]; rfl

/-- Supermultiplicative principal-minor bound for labeled partitions via spanning-tree injection:
`|T_K[k₀]| * ∏ k, |L_{V_k}[r k]| ≤ |L_n[r₀]|` for any root choices `r₀`, `k₀`, and `r k`. -/
theorem det_submatrix_reducedLapMatrix_mul_prod_le_labeled {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] {K : ℕ} (V : LabeledPartition α K) {f : α → α → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j)
    (r₀ : α) (k₀ : Fin K) (r : ∀ k : Fin K, V.parts k) :
    ((weightLapMatrix (fun k₁ k₂ : Fin K ↦ aggWeight f (V.parts k₁) (V.parts k₂))).submatrix
        (SimpleGraph.eraseOrderEmb k₀) (SimpleGraph.eraseOrderEmb k₀)).det *
      ∏ k : Fin K,
        ((subWeightLapMatrix f (V.parts k)).submatrix (SimpleGraph.eraseOrderEmb (r k))
          (SimpleGraph.eraseOrderEmb (r k))).det ≤
      ((weightLapMatrix f).submatrix (SimpleGraph.eraseOrderEmb r₀)
        (SimpleGraph.eraseOrderEmb r₀)).det := by
  rw [det_eraseOrderEmb_self_eq_adjugate, det_eraseOrderEmb_self_eq_adjugate]
  simp_rw [det_eraseOrderEmb_self_eq_adjugate]
  exact adjugate_reducedLapMatrix_mul_prod_le_labeled V hf_symm hf_nonneg r₀ k₀ r

/-- Supermultiplicative principal-minor bound for an unordered `Finpartition`:
`|T_K[A₀]| * ∏ A, |L_A[r A]| ≤ |L_n[r₀]|`. -/
theorem det_submatrix_reducedLapMatrix_mul_prod_le {α : Type*} [Fintype α] [LinearOrder α]
    [Nonempty α] (P : Finpartition (Finset.univ : Finset α)) [LinearOrder P.parts]
    {f : α → α → ℝ} (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j)
    (r₀ : α) (A₀ : P.parts) (r : ∀ A : P.parts, A.1) :
    ((reducedLapMatrix P f).submatrix (SimpleGraph.eraseOrderEmb A₀)
        (SimpleGraph.eraseOrderEmb A₀)).det *
      ∏ A : P.parts,
        ((subWeightLapMatrix f A.1).submatrix (SimpleGraph.eraseOrderEmb (r A))
          (SimpleGraph.eraseOrderEmb (r A))).det ≤
      ((weightLapMatrix f).submatrix (SimpleGraph.eraseOrderEmb r₀)
        (SimpleGraph.eraseOrderEmb r₀)).det := by
  let V := LabeledPartition.fromFinpartition P
  let e : Fin P.parts.card ≃ P.parts := P.parts.equivFin.symm
  have hadj_TK :
      (reducedLapMatrix P f).adjugate A₀ A₀ =
        (weightLapMatrix (fun k₁ k₂ : Fin P.parts.card ↦
          aggWeight f (V.parts k₁) (V.parts k₂))).adjugate (e.symm A₀) (e.symm A₀) := by
    rw [← reindex_reducedLapMatrix_fromFinpartition P f, Matrix.reindex_apply,
      Matrix.adjugate_submatrix_equiv_self]; rfl
  rw [det_eraseOrderEmb_self_eq_adjugate, det_eraseOrderEmb_self_eq_adjugate]
  simp_rw [det_eraseOrderEmb_self_eq_adjugate]
  rw [hadj_TK, ← Fintype.prod_equiv e _ _ fun _ ↦ rfl]
  exact adjugate_reducedLapMatrix_mul_prod_le_labeled V hf_symm hf_nonneg r₀ (e.symm A₀)
    (fun k ↦ r (e k))

/-- Normalized cluster-determinant form of the supermultiplicative Laplacian minor bound,
without root or order parameters on `P.parts`. -/
theorem prod_clusterDet_le_of_reducedLapMatrix {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] (P : Finpartition (Finset.univ : Finset α)) {f : α → α → ℝ}
    (hf_symm : ∀ i j, f i j = f j i) (hf_nonneg : ∀ i j, i ≠ j → 0 ≤ f i j) :
    (reducedLapMatrix P f + (P.parts.card : ℝ)⁻¹ • allOnesMatrix P.parts ℝ).det *
        ∏ A ∈ P.parts, clusterDet f A ≤
      (P.parts.card : ℝ) * (∏ A ∈ P.parts, (A.card : ℝ)) / (Fintype.card α : ℝ) *
        (weightLapMatrix f + (Fintype.card α : ℝ)⁻¹ • allOnesMatrix α ℝ).det := by
  obtain ⟨r₀⟩ := ‹Nonempty α›
  let K := P.parts.card
  let V := LabeledPartition.fromFinpartition P
  let e : Fin K ≃ P.parts := P.parts.equivFin.symm
  let k₀ : Fin K := ⟨0, (P.parts_nonempty Finset.univ_nonempty.ne_empty).card_pos⟩
  let r : ∀ k : Fin K, V.parts k := fun k ↦ ⟨(V.nonempty k).choose, (V.nonempty k).choose_spec⟩
  have h56 := adjugate_reducedLapMatrix_mul_prod_le_labeled V hf_symm hf_nonneg r₀ k₀ r
  have h_num := det_add_inv_card_smul_allOnes_eq_card_mul_adjugate
    (isHermitian_weightLapMatrix hf_symm) (weightLapMatrix_mulVec_one hf_symm) r₀
  have h_red :
      (reducedLapMatrix P f + (P.parts.card : ℝ)⁻¹ • allOnesMatrix P.parts ℝ).det =
        (P.parts.card : ℝ) *
          (weightLapMatrix (fun k₁ k₂ : Fin K ↦
            aggWeight f (V.parts k₁) (V.parts k₂))).adjugate k₀ k₀ := by
    have hre := reindex_reducedLapMatrix_fromFinpartition P f
    have hre_sum :
        (weightLapMatrix (fun k₁ k₂ : Fin K ↦ aggWeight f (V.parts k₁) (V.parts k₂)) +
          (K : ℝ)⁻¹ • allOnesMatrix (Fin K) ℝ).submatrix e.symm e.symm =
          reducedLapMatrix P f + (P.parts.card : ℝ)⁻¹ • allOnesMatrix P.parts ℝ := by
      ext A B; have hAB := congrFun (congrFun hre A) B
      rw [Matrix.reindex_apply, Matrix.submatrix_apply] at hAB; dsimp only [V, e, K]
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply,
        hAB]
    have _ : Nonempty (Fin K) := ⟨k₀⟩
    have hdet := det_add_inv_card_smul_allOnes_eq_card_mul_adjugate
      (isHermitian_weightLapMatrix (fun k₁ k₂ : Fin K ↦
        aggWeight_symm hf_symm (V.parts k₁) (V.parts k₂)))
      (weightLapMatrix_mulVec_one (fun k₁ k₂ : Fin K ↦
        aggWeight_symm hf_symm (V.parts k₁) (V.parts k₂))) k₀
    rw [Fintype.card_fin] at hdet; rw [← hre_sum, Matrix.det_submatrix_equiv_self]; exact hdet
  have hprod_cards :
      (∏ k : Fin K, ((V.parts k).card : ℝ)) = ∏ A ∈ P.parts, (A.card : ℝ) := by
    rw [← Finset.prod_coe_sort P.parts (fun A ↦ (A.card : ℝ))]
    exact Fintype.prod_equiv e (fun k ↦ ((V.parts k).card : ℝ)) (fun A : P.parts ↦ (A.1.card : ℝ))
      (fun _ ↦ rfl)
  have hprod_cl := prod_clusterDet_eq_labeled P hf_symm r; rw [hprod_cards] at hprod_cl
  have hn_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hmul := mul_le_mul_of_nonneg_left h56
    (mul_nonneg (Nat.cast_nonneg P.parts.card)
      (Finset.prod_nonneg (s := P.parts) fun A _ ↦ Nat.cast_nonneg A.card))
  rw [h_red, hprod_cl, h_num]
  calc _ = (P.parts.card : ℝ) * (∏ A ∈ P.parts, (A.card : ℝ)) *
          ((weightLapMatrix (fun k₁ k₂ : Fin K ↦
            aggWeight f (V.parts k₁) (V.parts k₂))).adjugate k₀ k₀ *
            ∏ k : Fin K, (subWeightLapMatrix f (V.parts k)).adjugate (r k) (r k)) := by ring
    _ ≤ (P.parts.card : ℝ) * (∏ A ∈ P.parts, (A.card : ℝ)) *
          (weightLapMatrix f).adjugate r₀ r₀ := hmul
    _ = (P.parts.card : ℝ) * (∏ A ∈ P.parts, (A.card : ℝ)) / (Fintype.card α : ℝ) *
          ((Fintype.card α : ℝ) * (weightLapMatrix f).adjugate r₀ r₀) := by
          rw [div_mul_eq_mul_div, mul_comm (Fintype.card α : ℝ), ← mul_assoc, mul_div_assoc,
            div_self hn_pos.ne', mul_one]

end Lemma5_6

/-! ### 4. Lemma 5.7 (`lem:ratio_det2`) -/

section Lemma5_7

/-- Exact minor formula for the rank-one weighted Laplacian `T_K^γ` with edge weights
`γ * m s * m t` (`m : Fin K → ℝ`, `∑ k, m k = N`), valid for ALL `K ≥ 1` (including `K = 1`!):
`N * |T_K^γ[last]| = (N * γ) ^ (K - 1) * ∏ k, m k`. -/
theorem det_submatrix_reducedLapMatrix_const_mul {K : ℕ} (hK : 0 < K) (m : Fin K → ℝ)
    (hm_pos : ∀ k, 0 < m k) (γ : ℝ) :
    let last : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
    (∑ k : Fin K, m k) *
        ((weightLapMatrix (fun s t : Fin K ↦ γ * m s * m t)).submatrix
          (SimpleGraph.eraseOrderEmb last) (SimpleGraph.eraseOrderEmb last)).det =
      ((∑ k : Fin K, m k) * γ) ^ (K - 1) * ∏ k : Fin K, m k := by
  intro last
  let N := ∑ k : Fin K, m k
  have hN_pos : 0 < N := Finset.sum_pos (fun k _ ↦ hm_pos k) ⟨last, Finset.mem_univ last⟩
  let ι := Fin (Fintype.card (Fin K) - 1)
  let emb := SimpleGraph.eraseOrderEmb last
  let d : ι → ℝ := fun i ↦ m (emb i) * N
  let D : Matrix ι ι ℝ := Matrix.diagonal d
  let a : ι → ℝ := fun i ↦ -m (emb i)
  let b : ι → ℝ := fun i ↦ m (emb i)
  have hM_eq : (weightLapMatrix (fun s t : Fin K ↦ γ * m s * m t)).submatrix emb emb =
      γ • (D + Matrix.vecMulVec a b) := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [weightLapMatrix_apply_same]
      have hsub : ∑ k ∈ Finset.univ.erase (emb i), m k = N - m (emb i) := by
        linarith [Finset.add_sum_erase Finset.univ m (Finset.mem_univ (emb i))]
      have hsum_erase :
          ∑ k ∈ Finset.univ.erase (emb i), γ * m k * m (emb i) =
            γ * m (emb i) * (N - m (emb i)) := by
        rw [← hsub, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      dsimp only [D]; rw [hsum_erase, Matrix.diagonal_apply_eq]; dsimp only [d, a, b]; ring
    · have hne : emb i ≠ emb j := fun h ↦ hij (emb.injective h)
      dsimp only [D]; rw [weightLapMatrix_apply_ne _ hne, Matrix.diagonal_apply_ne d hij]
      dsimp only [a, b]; ring
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (mul_pos (hm_pos _) hN_pos).ne')
  have hD_inv_mul : D⁻¹ *ᵥ a = fun _ ↦ -N⁻¹ := by
    have hD_inv : D⁻¹ *ᵥ (D *ᵥ (fun _ ↦ -N⁻¹)) = (fun _ ↦ -N⁻¹) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp
        hD_unit), Matrix.one_mulVec]
    have hDa : D *ᵥ (fun _ ↦ -N⁻¹) = a := by
      ext i; rw [Matrix.mulVec_diagonal]; dsimp only [d, a]; field_simp [hN_pos.ne']
    rwa [hDa] at hD_inv
  have hsum_erased : (∑ i : ι, m (emb i)) = N - m last := by
    have hsum : (∑ i : ι, m (emb i)) = ∑ k ∈ Finset.univ.erase last, m k := by
      rw [← SimpleGraph.image_eraseOrderEmb last, Finset.sum_image]
      exact fun u _ v _ h ↦ emb.injective h
    linarith [Finset.add_sum_erase Finset.univ m (Finset.mem_univ last)]
  have hfactor : 1 + b ⬝ᵥ (D⁻¹ *ᵥ a) = m last / N := by
    rw [hD_inv_mul]
    have hdot : b ⬝ᵥ (fun _ ↦ -N⁻¹) = -(∑ i : ι, m (emb i)) / N := by
      simp only [dotProduct, b, mul_neg, Finset.sum_neg_distrib, ← div_eq_mul_inv]
      rw [← Finset.sum_div, neg_div]
    rw [hdot, hsum_erased]; field_simp [hN_pos.ne']; ring
  have hcard_sub : Fintype.card ι = K - 1 := by simp [ι]
  have hD_prod : D.det = N ^ (K - 1) * ∏ i : ι, m (emb i) := by
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      hcard_sub, mul_comm]
  have hprod_all : (∏ i : ι, m (emb i)) * m last = ∏ k : Fin K, m k := by
    rw [← Finset.prod_image (f := m) (g := emb) (fun u _ v _ h ↦ emb.injective h),
      SimpleGraph.image_eraseOrderEmb last, Finset.prod_erase_mul _ _ (Finset.mem_univ last)]
  rw [hM_eq, Matrix.det_smul, hcard_sub, matrix_determinant_lemma hD_unit, hD_prod, hfactor]
  calc N * (γ ^ (K - 1) * ((N ^ (K - 1) * ∏ i, m (emb i)) * (m last / N)))
      = (N / N) * (γ ^ (K - 1) * N ^ (K - 1)) * ((∏ i, m (emb i)) * m last) := by ring
    _ = (N * γ) ^ (K - 1) * ∏ k : Fin K, m k := by
          rw [div_self hN_pos.ne', one_mul, ← mul_pow, mul_comm γ N, hprod_all]

/-- Exact principal cofactor formula for the rank-one weighted Laplacian with weights
`γ * m s * m t` when `2 ≤ K`: `|T_K^γ[last]| = γ ^ (K - 1) * N ^ (K - 2) * ∏ k, m k`. -/
theorem det_submatrix_reducedLapMatrix_const {K : ℕ} (hK : 2 ≤ K) (m : Fin K → ℝ)
    (hm_pos : ∀ k, 0 < m k) (γ : ℝ) :
    let last : Fin K := ⟨K - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    ((weightLapMatrix (fun s t : Fin K ↦ γ * m s * m t)).submatrix
        (SimpleGraph.eraseOrderEmb last) (SimpleGraph.eraseOrderEmb last)).det =
      γ ^ (K - 1) * (∑ k : Fin K, m k) ^ (K - 2) * ∏ k : Fin K, m k := by
  intro last
  have hmul := det_submatrix_reducedLapMatrix_const_mul (by omega) m hm_pos γ; dsimp only at hmul
  let N := ∑ k : Fin K, m k
  have hN_pos : 0 < N := Finset.sum_pos (fun k _ ↦ hm_pos k) ⟨last, Finset.mem_univ last⟩
  rw [mul_pow, show N ^ (K - 1) = N * N ^ (K - 2) by
    rw [show K - 1 = (K - 2) + 1 by omega, pow_succ']] at hmul
  exact mul_left_cancel₀ hN_pos.ne' (hmul.trans (by ring))

/-- Uniform upper bound on the inverse determinant ratio `(∏ A ∈ P.parts, clusterDet f A) /
|L_n + n⁻¹ J| ≤ (1 / (n * γ)) ^ (K - 1)` whenever `0 < γ ≤ f s t` for all `s ≠ t`. -/
theorem prod_clusterDet_div_le_of_lower_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Finpartition (Finset.univ : Finset V)) {f : V → V → ℝ}
    (hf_symm : ∀ s t, f s t = f t s) {γ : ℝ} (hγ : 0 < γ)
    (hf_ge : ∀ s t, s ≠ t → γ ≤ f s t) :
    (∏ A ∈ P.parts, clusterDet f A) /
        (weightLapMatrix f + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det ≤
      (1 / ((Fintype.card V : ℝ) * γ)) ^ (P.parts.card - 1) := by
  obtain ⟨r₀⟩ := ‹Nonempty V›
  let K := P.parts.card
  have hK_pos : 0 < K := (P.parts_nonempty Finset.univ_nonempty.ne_empty).card_pos
  let Lpart := LabeledPartition.fromFinpartition P
  let m : Fin K → ℝ := fun k ↦ ((Lpart.parts k).card : ℝ)
  have hm_pos : ∀ k : Fin K, 0 < m k := fun k ↦ Nat.cast_pos.mpr (Lpart.nonempty k).card_pos
  have hsum_m : (∑ k : Fin K, m k) = Fintype.card V := by
    have hsum_parts : ∑ k : Fin K, (Lpart.parts k).card = P.parts.sum Finset.card := by
      rw [← Finset.sum_coe_sort P.parts Finset.card]
      exact Fintype.sum_equiv P.parts.equivFin.symm (fun k ↦ (Lpart.parts k).card)
        (fun A : P.parts ↦ A.1.card) fun _ ↦ rfl
    simp only [m, ← Nat.cast_sum, hsum_parts, P.sum_card_parts, Finset.card_univ]
  let last : Fin K := ⟨K - 1, Nat.sub_lt hK_pos zero_lt_one⟩
  let r : ∀ k : Fin K, Lpart.parts k := fun k ↦
    ⟨(Lpart.nonempty k).choose, (Lpart.nonempty k).choose_spec⟩
  have h56 := adjugate_reducedLapMatrix_mul_prod_le_labeled Lpart hf_symm
    (fun s t hst ↦ hγ.le.trans (hf_ge s t hst)) r₀ last r
  let TK := weightLapMatrix (fun k₁ k₂ : Fin K ↦ aggWeight f (Lpart.parts k₁) (Lpart.parts k₂))
  let TKγ := weightLapMatrix (fun k₁ k₂ : Fin K ↦ γ * m k₁ * m k₂)
  let TKΔ := weightLapMatrix (fun k₁ k₂ : Fin K ↦ aggWeight f (Lpart.parts k₁) (Lpart.parts k₂) -
    γ * m k₁ * m k₂)
  have hTK_split : TK = TKγ + TKΔ := by
    ext k₁ k₂; dsimp only [TK, TKγ, TKΔ]; by_cases hk : k₁ = k₂
    · subst hk; rw [Matrix.add_apply, weightLapMatrix_apply_same, weightLapMatrix_apply_same,
        weightLapMatrix_apply_same, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [Matrix.add_apply, weightLapMatrix_apply_ne _ hk, weightLapMatrix_apply_ne _ hk,
        weightLapMatrix_apply_ne _ hk]; ring
  have hTKγ_psd : (TKγ.submatrix (SimpleGraph.eraseOrderEmb last)
      (SimpleGraph.eraseOrderEmb last)).PosSemidef :=
    (posSemidef_weightLapMatrix (fun _ _ ↦ by ring) fun k₁ k₂ _ ↦
      mul_nonneg (mul_nonneg hγ.le (hm_pos k₁).le) (hm_pos k₂).le).submatrix _
  have hTKΔ_psd : (TKΔ.submatrix (SimpleGraph.eraseOrderEmb last)
      (SimpleGraph.eraseOrderEmb last)).PosSemidef := by
    refine Matrix.PosSemidef.submatrix (posSemidef_weightLapMatrix
      (fun k₁ k₂ ↦ by rw [aggWeight_symm hf_symm]; ring) fun k₁ k₂ hk ↦ sub_nonneg.mpr ?_) _
    have hdisj := Lpart.pairwiseDisjoint hk
    calc γ * m k₁ * m k₂
        = ∑ _i ∈ Lpart.parts k₁, ∑ _j ∈ Lpart.parts k₂, γ := by
            simp only [m, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ Lpart.parts k₁, ∑ j ∈ Lpart.parts k₂, f i j :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
              hf_ge i j (fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj))
  have hTK_ge : TKγ.adjugate last last ≤ TK.adjugate last last := by
    rw [← det_eraseOrderEmb_self_eq_adjugate TKγ last,
      ← det_eraseOrderEmb_self_eq_adjugate TK last,
      show TK.submatrix (SimpleGraph.eraseOrderEmb last) (SimpleGraph.eraseOrderEmb last) =
        TKγ.submatrix (SimpleGraph.eraseOrderEmb last) (SimpleGraph.eraseOrderEmb last) +
        TKΔ.submatrix (SimpleGraph.eraseOrderEmb last) (SimpleGraph.eraseOrderEmb last) from
        by rw [hTK_split]; rfl]
    exact det_le_det_add_of_posSemidef hTKγ_psd hTKΔ_psd
  have hTKγ_formula := det_submatrix_reducedLapMatrix_const_mul hK_pos m hm_pos γ
  dsimp only at hTKγ_formula; rw [hsum_m, det_eraseOrderEmb_self_eq_adjugate] at hTKγ_formula
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hprod_m_pos : 0 < ∏ k : Fin K, m k := Finset.prod_pos fun k _ ↦ hm_pos k
  have hTKγ_pos : 0 < TKγ.adjugate last last := (mul_pos_iff_of_pos_left hn_pos).mp
    (hTKγ_formula ▸ mul_pos (pow_pos (mul_pos hn_pos hγ) _) hprod_m_pos)
  have hnum_eq := det_add_inv_card_smul_allOnes_eq_card_mul_adjugate
    (isHermitian_weightLapMatrix hf_symm) (weightLapMatrix_mulVec_one hf_symm) r₀
  have hnum_pos : 0 < (weightLapMatrix f + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det :=
    (posDef_weightLapMatrix_add_smul_allOnes_of_pos hf_symm
      (fun s t hst ↦ lt_of_lt_of_le hγ (hf_ge s t hst)) (inv_pos.mpr hn_pos)).det_pos
  have hstep1 :
      (∏ A ∈ P.parts, clusterDet f A) /
          (weightLapMatrix f + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det ≤
        (∏ k : Fin K, m k) / ((Fintype.card V : ℝ) * TK.adjugate last last) := by
    rw [prod_clusterDet_eq_labeled P hf_symm r, hnum_eq, div_le_div_iff₀ (hnum_eq ▸ hnum_pos)
      (mul_pos hn_pos (lt_of_lt_of_le hTKγ_pos hTK_ge))]
    linarith [mul_le_mul_of_nonneg_left h56 (mul_nonneg hn_pos.le hprod_m_pos.le)]
  have hstep2 :
      (∏ k : Fin K, m k) / ((Fintype.card V : ℝ) * TK.adjugate last last) ≤
        (∏ k : Fin K, m k) / ((Fintype.card V : ℝ) * TKγ.adjugate last last) :=
    div_le_div_of_nonneg_left hprod_m_pos.le (mul_pos hn_pos hTKγ_pos)
      (mul_le_mul_of_nonneg_left hTK_ge hn_pos.le)
  refine (hstep1.trans hstep2).trans_eq ?_
  rw [hTKγ_formula, div_eq_mul_inv, mul_inv, mul_comm (((Fintype.card V : ℝ) * γ) ^ (K - 1))⁻¹,
    ← mul_assoc, mul_inv_cancel₀ hprod_m_pos.ne', one_mul, one_div, inv_pow]

/-- Supremum upper bound on the inverse determinant ratio over all `K`-part partitions of
`Finset.univ` whenever `0 < γ ≤ f s t` for all `s ≠ t`. -/
theorem sup_prod_clusterDet_div_le_of_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {f : V → V → ℝ} (hf_symm : ∀ s t, f s t = f t s) {γ : ℝ} (hγ : 0 < γ)
    (hf_ge : ∀ s t, s ≠ t → γ ≤ f s t) {K : ℕ}
    (hK : (Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset V) ↦
      P.parts.card = K)).Nonempty) :
    (Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset V) ↦
        P.parts.card = K)).sup' hK
      (fun P ↦ (∏ A ∈ P.parts, clusterDet f A) /
        (weightLapMatrix f + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V ℝ).det) ≤
      (1 / ((Fintype.card V : ℝ) * γ)) ^ (K - 1) := by
  refine Finset.sup'_le hK _ fun P hP ↦ ?_
  have hPK : P.parts.card = K := (Finset.mem_filter.mp hP).2
  simpa only [hPK] using prod_clusterDet_div_le_of_lower_bound P hf_symm hγ hf_ge

end Lemma5_7

end Papers.arxiv_2409_19129
