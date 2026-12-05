module

public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Papers.arxiv_2409_19129.BSFModel
public import Papers.arxiv_2409_19129.DeterminantRatios
public import Papers.arxiv_2409_19129.Notation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Partition Weight Ratio Bounds and Measurability (`arXiv:2409.19129`)

This module bridges `DeterminantRatios` and `BSFModel` to prove the paper's key single-partition
unnormalized weight ratio bounds (Supplementary Section S2, Equations (S2.2) and (S2.5)–(S2.7)),
combinatorial refinement-counting bounds, and measurability of the BSF posterior and expected
Hamming distance functionals from Yu Zheng, Leo L. Duan, and Arkaprava Roy,
*"Consistency of Graphical Model-based Clustering: Robust Clustering using Bayesian Spanning
Forest"* (`arXiv:2409.19129`, `CC0 1.0`).

## Main declarations

* `Papers.«arxiv-2409.19129».clusterDet_eq_symmClusterDet`: bridge between
  `DeterminantRatios.clusterDet` and `BSFModel.symmClusterDet`.
* `Papers.«arxiv-2409.19129».subPartition`: lifting a `Finpartition A` to
  `Finpartition (Finset.univ : Finset A)`.
* `Papers.«arxiv-2409.19129».prod_clusterDet_div_restrict_le_exp`: Eq. (S2.5) first product bound.
* `Papers.«arxiv-2409.19129».prod_restrict_div_clusterDet_le`: Eq. (S2.6) second product bound.
* `Papers.«arxiv-2409.19129».bsfUnnormWeight_div_le_single_cluster`: single-cluster (`K₀ = 1`)
  unnormalized weight ratio bound (Eq. S2.2).
* `Papers.«arxiv-2409.19129».bsfUnnormWeight_div_le_single_ratio`: general single-partition
  unnormalized weight ratio bound (Eq. S2.7).
* `Papers.«arxiv-2409.19129».bsfUnnormWeight_div_le_fixedK`: fixed-`K` specialization of Eq. (S2.7).
* `Papers.«arxiv-2409.19129».card_parts_add_one_le_card_inf_of_not_le` and
  `Papers.«arxiv-2409.19129».card_refinements_succ_le`: refinement-counting bounds.
* `Papers.«arxiv-2409.19129».measurable_bsfMisclusterProb`,
  `Papers.«arxiv-2409.19129».measurable_bsfExpectedHamming`, and
  `Papers.«arxiv-2409.19129».measurableSet_niceSetFin`: measurability lemmas.

## Source correspondence

* Supplementary Section S2 (`main_bj.tex` lines 1538–1618): `bsfUnnormWeight_div_le_single_cluster`,
  `prod_clusterDet_div_restrict_le_exp`, `prod_restrict_div_clusterDet_le`,
  `bsfUnnormWeight_div_le_single_ratio`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2409_19129

/-! ### 1. Bridge Between `clusterDet` and `symmClusterDet` and Sub-Partition Transport -/

section SubPartitionTransport

variable {α : Type*} [DecidableEq α]

/-- `DeterminantRatios.clusterDet` and `BSFModel.symmClusterDet` are equal. -/
theorem clusterDet_eq_symmClusterDet (f : α → α → ℝ) (A : Finset α) :
    clusterDet f A = symmClusterDet f A := by
  rw [clusterDet_def, symmClusterDet_def, subWeightLapMatrix_def]

/-- Lift a `Finpartition A` of a subset `A : Finset α` to a `Finpartition` of
`Finset.univ : Finset A`. -/
def subPartition {A : Finset α} (Q : Finpartition A) :
    Finpartition (Finset.univ : Finset A) where
  parts := Q.parts.image fun W ↦ Finset.univ.filter fun x : A ↦ x.1 ∈ W
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ hS₁ S₂ hS₂ hne
    rcases Finset.mem_image.mp hS₁ with ⟨W₁, hW₁, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨W₂, hW₂, rfl⟩
    have hWne : W₁ ≠ W₂ := fun h ↦ hne (by rw [h])
    have hdisj : Disjoint W₁ W₂ := Q.disjoint hW₁ hW₂ hWne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
  sup_parts := by
    ext x
    simp only [Finset.mem_univ, iff_true, Finset.mem_sup, id_eq, Finset.mem_image]
    refine ⟨Finset.univ.filter fun y : A ↦ y.1 ∈ Q.part x.1, ⟨Q.part x.1, ?_, rfl⟩, ?_⟩
    · exact Q.part_mem.mpr x.2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Q.mem_part x.2⟩
  bot_notMem := by
    intro hbot
    rcases Finset.mem_image.mp hbot with ⟨W, hW, hfilt⟩
    obtain ⟨w, hw⟩ := Q.nonempty_of_mem_parts hW
    have hwA : w ∈ A := Q.le hW hw
    have hmem : (⟨w, hwA⟩ : A) ∈ Finset.univ.filter (fun x : A ↦ x.1 ∈ W) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    rw [hfilt] at hmem
    exact Finset.notMem_empty _ hmem

theorem subPartition_parts_def {A : Finset α} (Q : Finpartition A) :
    (subPartition Q).parts =
      Q.parts.image (fun W ↦ Finset.univ.filter fun x : A ↦ x.1 ∈ W) := by
  rfl

private theorem subPartition_map_injOn {A : Finset α} (Q : Finpartition A) :
    Set.InjOn (fun W : Finset α ↦ Finset.univ.filter fun x : A ↦ x.1 ∈ W) (Q.parts : Set _) := by
  intro W₁ hW₁ W₂ hW₂ heq
  dsimp only at heq
  ext w
  constructor
  · intro hw₁
    have hwA : w ∈ A := Q.le hW₁ hw₁
    have hmem : (⟨w, hwA⟩ : A) ∈ Finset.univ.filter (fun x : A ↦ x.1 ∈ W₁) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁⟩
    rw [heq] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro hw₂
    have hwA : w ∈ A := Q.le hW₂ hw₂
    have hmem : (⟨w, hwA⟩ : A) ∈ Finset.univ.filter (fun x : A ↦ x.1 ∈ W₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₂⟩
    rw [← heq] at hmem
    exact (Finset.mem_filter.mp hmem).2

/-- Lifting `Q : Finpartition A` to `subPartition Q` preserves the number of parts. -/
theorem subPartition_parts_card {A : Finset α} (Q : Finpartition A) :
    (subPartition Q).parts.card = Q.parts.card := by
  rw [subPartition_parts_def]
  exact Finset.card_image_of_injOn (subPartition_map_injOn Q)

/-- Two vertices `x, y : A` share a cluster in `subPartition Q` iff they share a part in `Q`. -/
theorem sameClusterPartition_subPartition_iff {A : Finset α} (Q : Finpartition A) (x y : A) :
    sameClusterPartition (subPartition Q) x y ↔ Q.part x.1 = Q.part y.1 := by
  have hpart : ∀ z : A, (subPartition Q).part z =
      Finset.univ.filter (fun u : A ↦ u.1 ∈ Q.part z.1) := fun z ↦
    (subPartition Q).part_eq_of_mem
      (by rw [subPartition_parts_def]; exact Finset.mem_image_of_mem _ (Q.part_mem.mpr z.2))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ z, Q.mem_part z.2⟩)
  rw [sameClusterPartition_iff, hpart x, hpart y]
  exact ⟨fun h ↦ subPartition_map_injOn Q (Q.part_mem.mpr x.2) (Q.part_mem.mpr y.2) h,
    fun h ↦ by rw [h]⟩

private theorem clusterDet_subPartition_part {A W : Finset α} (hWA : W ⊆ A) (f : α → α → ℝ) :
    clusterDet (fun i j : A ↦ f i.1 j.1) (Finset.univ.filter fun x : A ↦ x.1 ∈ W) =
      clusterDet f W := by
  let S : Finset A := Finset.univ.filter fun x : A ↦ x.1 ∈ W
  let hequiv : S ≃ W :=
    { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun w ↦ ⟨⟨w.1, hWA w.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : S.card = W.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr hequiv
  by_cases hW : W.Nonempty
  · have hS : S.Nonempty := by
      obtain ⟨w, hw⟩ := hW
      exact ⟨⟨w, hWA hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    rw [clusterDet_of_nonempty _ hS, clusterDet_of_nonempty _ hW,
      subWeightLapMatrix_def, subWeightLapMatrix_def, hcard]
    have hmat :
        weightLapMatrix (fun i j : S ↦ f i.1.1 j.1.1) + (W.card : ℝ)⁻¹ • allOnesMatrix S ℝ =
          (weightLapMatrix (fun i j : W ↦ f i.1 j.1) +
            (W.card : ℝ)⁻¹ • allOnesMatrix W ℝ).submatrix hequiv hequiv := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply, Matrix.submatrix_apply]
      congr 1
      by_cases hij : i = j
      · subst hij
        rw [weightLapMatrix_apply_same, weightLapMatrix_apply_same]
        refine Finset.sum_equiv hequiv (fun _ ↦ by simp) (fun _ _ ↦ rfl)
      · have hne : hequiv i ≠ hequiv j := hequiv.injective.ne hij
        rw [weightLapMatrix_apply_ne _ hij, weightLapMatrix_apply_ne _ hne]; rfl
    rw [hmat, Matrix.det_submatrix_equiv_self]
  · have hS : ¬ S.Nonempty := fun ⟨x, hx⟩ ↦ hW ⟨x.1, (Finset.mem_filter.mp hx).2⟩
    change clusterDet (fun i j : A ↦ f i.1 j.1) S = clusterDet f W
    simp [clusterDet_def, hS, hW]

/-- Product of `clusterDet` over `(subPartition Q).parts` equals the product over `Q.parts`. -/
theorem prod_clusterDet_subPartition {A : Finset α} (Q : Finpartition A) (f : α → α → ℝ) :
    ∏ S ∈ (subPartition Q).parts, clusterDet (fun i j : A ↦ f i.1 j.1) S =
      ∏ W ∈ Q.parts, clusterDet f W := by
  rw [subPartition_parts_def, Finset.prod_image (subPartition_map_injOn Q)]
  exact Finset.prod_congr rfl fun W hW ↦ clusterDet_subPartition_part (Q.le hW) f

end SubPartitionTransport

/-! ### 2. Single-Partition Unnormalized Weight Ratio Bounds -/

section SingleRatioBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Positivity of `bsfUnnormWeight` on `P₀` under positive root lower bound and positive
within-cluster kernel weights. -/
theorem bsfUnnormWeight_pos_of_within_pos {r : α → ℝ} {f : α → α → ℝ} {lam δ C₁ γ : ℝ}
    {P₀ : Finpartition (Finset.univ : Finset α)}
    (hC₁ : 0 < C₁) (hδ : 0 < δ) (hlam : 0 < lam) (hγ : 0 < γ)
    (hr : ∀ i, C₁ * δ ≤ r i) (hf_symm : ∀ s t, f s t = f t s)
    (h_within : ∀ s t, sameClusterPartition P₀ s t → s ≠ t → γ ≤ f s t) :
    0 < bsfUnnormWeight r f lam P₀ := by
  rw [bsfUnnormWeight_def]
  refine mul_pos (pow_pos hlam _) (Finset.prod_pos fun B hB ↦ ?_)
  have hBne : B.Nonempty := P₀.nonempty_of_mem_parts hB
  have hdet_pos : 0 < symmClusterDet f B := by
    rw [← clusterDet_eq_symmClusterDet]
    refine clusterDet_pos_of_pos hf_symm hBne fun i hi j hj hij ↦ ?_
    exact hγ.trans_le (h_within i j (sameClusterPartition_iff_exists.mpr ⟨B, hB, hi, hj⟩) hij)
  rw [symmClusterWeight_of_nonempty _ _ hBne]
  have hsum_pos : 0 < ∑ i ∈ B, r i :=
    Finset.sum_pos (fun i _ ↦ (mul_pos hC₁ hδ).trans_le (hr i)) hBne
  exact mul_pos (div_pos hsum_pos (Nat.cast_pos.mpr hBne.card_pos)) hdet_pos

/-- First product bound in Supplementary Section S2 (Equation S2.5): bounding the ratio of
cluster determinants for `P` over its refinement `P ⊓ P₀`. -/
theorem prod_clusterDet_div_restrict_le_exp
    (P P₀ : Finpartition (Finset.univ : Finset α)) {f : α → α → ℝ}
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ)
    (h_between : ∀ s t, ¬ sameClusterPartition P₀ s t → f s t ≤ ε)
    (h_within : ∀ s t, sameClusterPartition P₀ s t → s ≠ t → γ ≤ f s t) :
    (∏ A : P.parts, symmClusterDet f A.1 /
        ∏ W ∈ (P₀.restrict (P.le A.2)).parts, symmClusterDet f W) ≤
      ((Fintype.card α : ℝ) * ε) ^ ((P ⊓ P₀).parts.card - P.parts.card) *
        Real.exp (((P₀.parts.card - 1 : ℕ) : ℝ) * ((Fintype.card α : ℝ) * ε / γ)) := by
  have hterm : ∀ A : P.parts,
      symmClusterDet f A.1 / ∏ W ∈ (P₀.restrict (P.le A.2)).parts, symmClusterDet f W ≤
        ((Fintype.card α : ℝ) * ε) ^ ((P₀.restrict (P.le A.2)).parts.card - 1) *
          Real.exp ((ε / γ) *
            ((((P₀.restrict (P.le A.2)).parts.card - 1 : ℕ) : ℝ) * (A.1.card : ℝ))) := by
    intro A
    have hAne : A.1.Nonempty := P.nonempty_of_mem_parts A.2
    have : Nonempty A.1 := hAne.to_subtype
    let Q := P₀.restrict (P.le A.2)
    let Q' := subPartition Q
    have hbetween' : ∀ s t : A.1, ¬ sameClusterPartition Q' s t → f s.1 t.1 ≤ ε := by
      intro s t hnot
      have hne : Q.part s.1 ≠ Q.part t.1 := fun h ↦
        hnot ((sameClusterPartition_subPartition_iff Q s t).mpr h)
      exact h_between s.1 t.1 (not_sameCluster_of_part_restrict_ne A.2 s.2 t.2 hne)
    have hwithin' : ∀ s t : A.1, sameClusterPartition Q' s t → s ≠ t → γ ≤ f s.1 t.1 := by
      intro s t hsc hne
      have heq : Q.part s.1 = Q.part t.1 := (sameClusterPartition_subPartition_iff Q s t).mp hsc
      exact h_within s.1 t.1 ((part_restrict_eq_iff_sameCluster A.2 s.2 t.2).mp heq)
        (Subtype.coe_injective.ne hne)
    have hdet := det_ratio_le_exp_of_between_le_within Q' (f := fun i j : A.1 ↦ f i.1 j.1)
      (fun s t ↦ hf_symm s.1 t.1) (fun s t hne ↦ hf_nonneg s.1 t.1 (Subtype.coe_injective.ne hne))
      hε hγ hbetween' hwithin'
    rw [prod_clusterDet_subPartition, subPartition_parts_card, Fintype.card_coe] at hdet
    have hnum : symmClusterDet f A.1 =
        (weightLapMatrix (fun i j : A.1 ↦ f i.1 j.1) +
          (A.1.card : ℝ)⁻¹ • allOnesMatrix A.1 ℝ).det :=
      symmClusterDet_of_nonempty f hAne
    have hden : ∏ W ∈ Q.parts, symmClusterDet f W = ∏ W ∈ Q.parts, clusterDet f W :=
      Finset.prod_congr rfl fun W _ ↦ (clusterDet_eq_symmClusterDet f W).symm
    rw [hnum, hden]
    refine hdet.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hε.le) ?_ _
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (A.1.card_le_univ.trans_eq (Fintype.card_eq_nat_card.symm ▸ by simp))) hε.le
  have hnonneg : ∀ A : P.parts,
      0 ≤ symmClusterDet f A.1 / ∏ W ∈ (P₀.restrict (P.le A.2)).parts, symmClusterDet f W := by
    intro A
    refine div_nonneg (symmClusterDet_nonneg hf_symm hf_nonneg A.1)
      (Finset.prod_nonneg fun W _ ↦ symmClusterDet_nonneg hf_symm hf_nonneg W)
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun A _ ↦ hnonneg A) (fun A _ ↦ hterm A)
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum] at hprod
  have hcard_ge_one : ∀ A : P.parts, 1 ≤ (P₀.restrict (P.le A.2)).parts.card := fun A ↦
    Finset.card_pos.mpr <| by
      have hAne := P.nonempty_of_mem_parts A.2
      obtain ⟨x, hx⟩ := hAne
      exact ⟨(P₀.restrict (P.le A.2)).part x, (P₀.restrict (P.le A.2)).part_mem.mpr hx⟩
  have hsum_exp : ∑ A : P.parts, ((P₀.restrict (P.le A.2)).parts.card - 1) =
      (P ⊓ P₀).parts.card - P.parts.card := by
    have hadd :
        ∑ A : P.parts, ((P₀.restrict (P.le A.2)).parts.card - 1) + P.parts.card =
          (P ⊓ P₀).parts.card := by
      calc ∑ A : P.parts, ((P₀.restrict (P.le A.2)).parts.card - 1) + P.parts.card
          = ∑ A : P.parts, ((P₀.restrict (P.le A.2)).parts.card - 1) +
              ∑ _A : P.parts, 1 := by simp
        _ = ∑ A : P.parts, (((P₀.restrict (P.le A.2)).parts.card - 1) + 1) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ A : P.parts, (P₀.restrict (P.le A.2)).parts.card :=
              Finset.sum_congr rfl fun A _ ↦ Nat.sub_add_cancel (hcard_ge_one A)
        _ = (P ⊓ P₀).parts.card := sum_card_restrict_left P P₀
    omega
  rw [hsum_exp] at hprod
  refine hprod.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hε.le) _))
  have hcard_le : ∀ A : P.parts, (P₀.restrict (P.le A.2)).parts.card ≤ P₀.parts.card := fun A ↦ by
    rw [Finpartition.parts_restrict]
    exact (Finset.card_le_card (Finset.erase_subset _ _)).trans Finset.card_image_le
  have hsum_card : ∑ A : P.parts, (A.1.card : ℝ) = (Fintype.card α : ℝ) := by
    have hnat : ∑ A : P.parts, A.1.card = Fintype.card α := by
      rw [Finset.univ_eq_attach, Finset.sum_attach P.parts Finset.card, P.sum_card_parts,
        Finset.card_univ]
    exact_mod_cast hnat
  calc ∑ A : P.parts,
        (ε / γ) * ((((P₀.restrict (P.le A.2)).parts.card - 1 : ℕ) : ℝ) * (A.1.card : ℝ))
      ≤ ∑ A : P.parts, (ε / γ) * (((P₀.parts.card - 1 : ℕ) : ℝ) * (A.1.card : ℝ)) := by
        refine Finset.sum_le_sum fun A _ ↦
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_right (hcard_le A) 1))
              (Nat.cast_nonneg _))
            (div_nonneg hε.le hγ.le)
    _ = (ε / γ) * ((P₀.parts.card - 1 : ℕ) : ℝ) * ∑ A : P.parts, (A.1.card : ℝ) := by
        simp_rw [← mul_assoc]; rw [← Finset.mul_sum]
    _ = ((P₀.parts.card - 1 : ℕ) : ℝ) * ((Fintype.card α : ℝ) * ε / γ) := by
        rw [hsum_card]; ring

/-- Second product bound in Supplementary Section S2 (Equation S2.6): bounding the ratio of
refined cluster determinants over `P₀` via Lemma 5.7 (`prod_clusterDet_div_le_of_lower_bound`). -/
theorem prod_restrict_div_clusterDet_le
    (P P₀ : Finpartition (Finset.univ : Finset α)) {f : α → α → ℝ}
    (hf_symm : ∀ s t, f s t = f t s) {γ : ℝ} (hγ : 0 < γ)
    (h_within : ∀ s t, sameClusterPartition P₀ s t → s ≠ t → γ ≤ f s t) :
    (∏ B : P₀.parts, (∏ W ∈ (P.restrict (P₀.le B.2)).parts, symmClusterDet f W) /
        symmClusterDet f B.1) ≤
      (1 / γ) ^ ((P ⊓ P₀).parts.card - P₀.parts.card) := by
  have hterm : ∀ B : P₀.parts,
      (∏ W ∈ (P.restrict (P₀.le B.2)).parts, symmClusterDet f W) / symmClusterDet f B.1 ≤
        (1 / γ) ^ ((P.restrict (P₀.le B.2)).parts.card - 1) := by
    intro B
    have hBne : B.1.Nonempty := P₀.nonempty_of_mem_parts B.2
    have : Nonempty B.1 := hBne.to_subtype
    let Q := P.restrict (P₀.le B.2)
    let Q' := subPartition Q
    have hge : ∀ s t : B.1, s ≠ t → γ ≤ f s.1 t.1 := fun s t hne ↦
      h_within s.1 t.1 (sameClusterPartition_iff_exists.mpr ⟨B.1, B.2, s.2, t.2⟩)
        (Subtype.coe_injective.ne hne)
    have hdet := prod_clusterDet_div_le_of_lower_bound Q' (f := fun i j : B.1 ↦ f i.1 j.1)
      (fun s t ↦ hf_symm s.1 t.1) hγ hge
    rw [prod_clusterDet_subPartition, subPartition_parts_card, Fintype.card_coe] at hdet
    have hden : symmClusterDet f B.1 =
        (weightLapMatrix (fun i j : B.1 ↦ f i.1 j.1) +
          (B.1.card : ℝ)⁻¹ • allOnesMatrix B.1 ℝ).det :=
      symmClusterDet_of_nonempty f hBne
    have hnum : ∏ W ∈ Q.parts, symmClusterDet f W = ∏ W ∈ Q.parts, clusterDet f W :=
      Finset.prod_congr rfl fun W _ ↦ (clusterDet_eq_symmClusterDet f W).symm
    rw [hnum, hden]
    refine hdet.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have hcard_ge : (1 : ℝ) ≤ (B.1.card : ℝ) := by exact_mod_cast hBne.card_pos
    exact one_div_le_one_div_of_le hγ (by nlinarith)
  have hnonneg : ∀ B : P₀.parts,
      0 ≤ (∏ W ∈ (P.restrict (P₀.le B.2)).parts, symmClusterDet f W) / symmClusterDet f B.1 := by
    intro B
    have hBne : B.1.Nonempty := P₀.nonempty_of_mem_parts B.2
    have hdet_pos : 0 < symmClusterDet f B.1 := by
      rw [← clusterDet_eq_symmClusterDet]
      refine clusterDet_pos_of_pos hf_symm hBne fun i hi j hj hij ↦
        hγ.trans_le (h_within i j (sameClusterPartition_iff_exists.mpr ⟨B.1, B.2, hi, hj⟩) hij)
    refine div_nonneg (Finset.prod_nonneg fun W hW ↦ ?_) hdet_pos.le
    rw [← clusterDet_eq_symmClusterDet]
    have hWsub : W ⊆ B.1 := (P.restrict (P₀.le B.2)).le hW
    exact (clusterDet_pos_of_pos hf_symm ((P.restrict (P₀.le B.2)).nonempty_of_mem_parts hW)
      fun i hi j hj hij ↦ hγ.trans_le
        (h_within i j (sameClusterPartition_iff_exists.mpr ⟨B.1, B.2, hWsub hi, hWsub hj⟩) hij)).le
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun B _ ↦ hnonneg B) (fun B _ ↦ hterm B)
  rw [Finset.prod_pow_eq_pow_sum] at hprod
  have hcard_ge_one : ∀ B : P₀.parts, 1 ≤ (P.restrict (P₀.le B.2)).parts.card := fun B ↦
    Finset.card_pos.mpr <| by
      obtain ⟨x, hx⟩ := P₀.nonempty_of_mem_parts B.2
      exact ⟨(P.restrict (P₀.le B.2)).part x, (P.restrict (P₀.le B.2)).part_mem.mpr hx⟩
  have hsum_exp : ∑ B : P₀.parts, ((P.restrict (P₀.le B.2)).parts.card - 1) =
      (P ⊓ P₀).parts.card - P₀.parts.card := by
    have hadd :
        ∑ B : P₀.parts, ((P.restrict (P₀.le B.2)).parts.card - 1) + P₀.parts.card =
          (P ⊓ P₀).parts.card := by
      calc ∑ B : P₀.parts, ((P.restrict (P₀.le B.2)).parts.card - 1) + P₀.parts.card
          = ∑ B : P₀.parts, ((P.restrict (P₀.le B.2)).parts.card - 1) +
              ∑ _B : P₀.parts, 1 := by simp
        _ = ∑ B : P₀.parts, (((P.restrict (P₀.le B.2)).parts.card - 1) + 1) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ B : P₀.parts, (P.restrict (P₀.le B.2)).parts.card :=
              Finset.sum_congr rfl fun B _ ↦ Nat.sub_add_cancel (hcard_ge_one B)
        _ = (P ⊓ P₀).parts.card := sum_card_restrict_right P P₀
    omega
  rwa [hsum_exp] at hprod

/-- Single-cluster (`K₀ = 1`) unnormalized weight ratio bound (Supplementary Section S2, Eq. S2.2):
retains the exact `(1 / (n * γ)) ^ (K - 1)` factor from Lemma 5.7. -/
theorem bsfUnnormWeight_div_le_single_cluster [Nonempty α]
    {r : α → ℝ} {f : α → α → ℝ} {lam δ C₁ C₂ γ : ℝ}
    {P P₀ : Finpartition (Finset.univ : Finset α)}
    (hK₀ : P₀.parts.card = 1)
    (hC₁ : 0 < C₁) (hδ : 0 < δ) (hlam : 0 < lam) (hγ : 0 < γ)
    (hr : ∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ)
    (hf_symm : ∀ s t, f s t = f t s)
    (h_within : ∀ s t, s ≠ t → γ ≤ f s t) :
    bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ ≤
      (δ * lam / ((Fintype.card α : ℝ) * γ)) ^ (P.parts.card - 1) *
        (C₂ ^ P.parts.card / C₁) := by
  have hP₀_parts : P₀.parts = {Finset.univ} := by
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hK₀
    have hsup := P₀.sup_parts
    rw [hB, Finset.sup_singleton, id_eq] at hsup
    rw [hB, hsup]
  have hP_pos : 1 ≤ P.parts.card := by
    obtain ⟨x⟩ := ‹Nonempty α›
    exact Finset.card_pos.mpr ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x)⟩
  have hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t := fun s t hne ↦ hγ.le.trans (h_within s t hne)
  have hdet_P : ∀ A ∈ P.parts, 0 ≤ symmClusterDet f A := fun A _ ↦
    symmClusterDet_nonneg hf_symm hf_nonneg A
  have hdet_P₀ : ∀ B ∈ P₀.parts, 0 < symmClusterDet f B := fun B hB ↦ by
    rw [← clusterDet_eq_symmClusterDet]
    exact clusterDet_pos_of_pos hf_symm (P₀.nonempty_of_mem_parts hB)
      fun i _ j _ hij ↦ hγ.trans_le (h_within i j hij)
  have hdet_inf : ∀ W ∈ (P ⊓ P₀).parts, 0 < symmClusterDet f W := fun W hW ↦ by
    rw [← clusterDet_eq_symmClusterDet]
    exact clusterDet_pos_of_pos hf_symm ((P ⊓ P₀).nonempty_of_mem_parts hW)
      fun i _ j _ hij ↦ hγ.trans_le (h_within i j hij)
  have href := bsfUnnormWeight_div_le_refinement hC₁ hδ hlam hr hdet_P hdet_P₀ hdet_inf
  have hinf_eq : P ⊓ P₀ = P := by
    refine inf_eq_left.mpr ?_
    intro A hA
    exact ⟨Finset.univ, hP₀_parts ▸ Finset.mem_singleton_self _, Finset.subset_univ A⟩
  have hleft_one :
      (∏ A : P.parts, symmClusterDet f A.1 /
        ∏ W ∈ (P₀.restrict (P.le A.2)).parts, symmClusterDet f W) = 1 := by
    rw [Finset.prod_div_distrib, Finset.prod_coe_sort, ← prod_parts_inf_eq_left, hinf_eq]
    refine div_self (Finset.prod_ne_zero_iff.mpr fun A hA ↦ ?_)
    have hA' : A ∈ (P ⊓ P₀).parts := by rwa [hinf_eq]
    exact (hdet_inf A hA').ne'
  have hright_eq :
      (∏ B : P₀.parts, (∏ W ∈ (P.restrict (P₀.le B.2)).parts, symmClusterDet f W) /
        symmClusterDet f B.1) =
      (∏ A ∈ P.parts, clusterDet f A) /
        (weightLapMatrix f + (Fintype.card α : ℝ)⁻¹ • allOnesMatrix α ℝ).det := by
    rw [Finset.prod_div_distrib, Finset.prod_coe_sort, ← prod_parts_inf_eq_right, hinf_eq,
      hP₀_parts, Finset.prod_singleton]
    have hnum_eq : ∏ A ∈ P.parts, symmClusterDet f A = ∏ A ∈ P.parts, clusterDet f A :=
      Finset.prod_congr rfl fun A _ ↦ (clusterDet_eq_symmClusterDet f A).symm
    rw [hnum_eq]
    congr 1
    rw [symmClusterDet_of_nonempty f Finset.univ_nonempty, Finset.card_univ]
    let e : (Finset.univ : Finset α) ≃ α := Equiv.subtypeUnivEquiv Finset.mem_univ
    have hmat :
        weightLapMatrix (fun i j : (Finset.univ : Finset α) ↦ f i.1 j.1) +
            (Fintype.card α : ℝ)⁻¹ • allOnesMatrix (Finset.univ : Finset α) ℝ =
          (weightLapMatrix f + (Fintype.card α : ℝ)⁻¹ • allOnesMatrix α ℝ).submatrix e e := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply, Matrix.submatrix_apply]
      congr 1
      by_cases hij : i = j
      · subst hij
        rw [weightLapMatrix_apply_same, weightLapMatrix_apply_same]
        exact Finset.sum_equiv e (fun _ ↦ by simp) (fun _ _ ↦ rfl)
      · rw [weightLapMatrix_apply_ne _ hij, weightLapMatrix_apply_ne _ (e.injective.ne hij)]; rfl
    rw [hmat, Matrix.det_submatrix_equiv_self]
  have hbound := prod_clusterDet_div_le_of_lower_bound P hf_symm hγ h_within
  rw [hleft_one, mul_one, hright_eq, hK₀, pow_one] at href
  have hzpow : (δ * lam) ^ ((P.parts.card : ℤ) - ((1 : ℕ) : ℤ)) =
      (δ * lam) ^ (P.parts.card - 1) := by
    rw [← Nat.cast_sub hP_pos, zpow_natCast]
  rw [hzpow] at href
  have hC₂_nonneg : 0 ≤ C₂ := by
    obtain ⟨x⟩ := ‹Nonempty α›
    have hx := (hr x).1.trans (hr x).2
    nlinarith [mul_pos hC₁ hδ]
  refine href.trans ?_
  calc (δ * lam) ^ (P.parts.card - 1) * (C₂ ^ P.parts.card / C₁) *
        ((∏ A ∈ P.parts, clusterDet f A) /
          (weightLapMatrix f + (Fintype.card α : ℝ)⁻¹ • allOnesMatrix α ℝ).det)
      ≤ (δ * lam) ^ (P.parts.card - 1) * (C₂ ^ P.parts.card / C₁) *
          (1 / ((Fintype.card α : ℝ) * γ)) ^ (P.parts.card - 1) :=
        mul_le_mul_of_nonneg_left hbound
          (mul_nonneg (pow_nonneg (mul_pos hδ hlam).le _)
            (div_nonneg (pow_nonneg hC₂_nonneg _) hC₁.le))
    _ = (δ * lam / ((Fintype.card α : ℝ) * γ)) ^ (P.parts.card - 1) *
          (C₂ ^ P.parts.card / C₁) := by
        rw [div_pow, div_pow, one_pow]; ring

/-- General single-partition unnormalized weight ratio bound (Supplementary Section S2, Eq. S2.7,
`ineq:single_ratio`). -/
theorem bsfUnnormWeight_div_le_single_ratio [Nonempty α]
    {r : α → ℝ} {f : α → α → ℝ} {lam δ C₁ C₂ ε γ : ℝ}
    {P P₀ : Finpartition (Finset.univ : Finset α)}
    (hC₁ : 0 < C₁) (hδ : 0 < δ) (hlam : 0 < lam) (hε : 0 < ε) (hγ : 0 < γ)
    (hr : ∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ)
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t)
    (h_between : ∀ s t, ¬ sameClusterPartition P₀ s t → f s t ≤ ε)
    (h_within : ∀ s t, sameClusterPartition P₀ s t → s ≠ t → γ ≤ f s t) :
    bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ ≤
      (δ * lam) ^ ((P.parts.card : ℤ) - (P₀.parts.card : ℤ)) *
        (C₂ ^ P.parts.card / C₁ ^ P₀.parts.card) *
        (((Fintype.card α : ℝ) * ε) ^ ((P ⊓ P₀).parts.card - P.parts.card) /
          γ ^ ((P ⊓ P₀).parts.card - P₀.parts.card)) *
        Real.exp (((P₀.parts.card - 1 : ℕ) : ℝ) * ((Fintype.card α : ℝ) * ε / γ)) := by
  have hdet_P : ∀ A ∈ P.parts, 0 ≤ symmClusterDet f A := fun A _ ↦
    symmClusterDet_nonneg hf_symm hf_nonneg A
  have hdet_P₀ : ∀ B ∈ P₀.parts, 0 < symmClusterDet f B := fun B hB ↦ by
    rw [← clusterDet_eq_symmClusterDet]
    exact clusterDet_pos_of_pos hf_symm (P₀.nonempty_of_mem_parts hB)
      fun i hi j hj hij ↦ hγ.trans_le
        (h_within i j (sameClusterPartition_iff_exists.mpr ⟨B, hB, hi, hj⟩) hij)
  have hdet_inf : ∀ W ∈ (P ⊓ P₀).parts, 0 < symmClusterDet f W := fun W hW ↦ by
    rw [← clusterDet_eq_symmClusterDet]
    obtain ⟨B, hB, hWB⟩ := (inf_le_right : P ⊓ P₀ ≤ P₀) hW
    exact clusterDet_pos_of_pos hf_symm ((P ⊓ P₀).nonempty_of_mem_parts hW)
      fun i hi j hj hij ↦ hγ.trans_le
        (h_within i j (sameClusterPartition_iff_exists.mpr ⟨B, hB, hWB hi, hWB hj⟩) hij)
  have href := bsfUnnormWeight_div_le_refinement hC₁ hδ hlam hr hdet_P hdet_P₀ hdet_inf
  have hfirst := prod_clusterDet_div_restrict_le_exp P P₀ hf_symm hf_nonneg hε hγ h_between h_within
  have hsecond := prod_restrict_div_clusterDet_le P P₀ hf_symm hγ h_within
  have hC₂_nonneg : 0 ≤ C₂ := by
    obtain ⟨x⟩ := ‹Nonempty α›
    have hx := (hr x).1.trans (hr x).2
    nlinarith [mul_pos hC₁ hδ]
  have hcoeff_nonneg :
      0 ≤ (δ * lam) ^ ((P.parts.card : ℤ) - (P₀.parts.card : ℤ)) *
        (C₂ ^ P.parts.card / C₁ ^ P₀.parts.card) :=
    mul_nonneg (zpow_nonneg (mul_pos hδ hlam).le _)
      (div_nonneg (pow_nonneg hC₂_nonneg _) (pow_nonneg hC₁.le _))
  have hfirst_nonneg :
      0 ≤ ∏ A : P.parts, symmClusterDet f A.1 /
        ∏ W ∈ (P₀.restrict (P.le A.2)).parts, symmClusterDet f W :=
    Finset.prod_nonneg fun A _ ↦ div_nonneg (hdet_P A.1 A.2)
      (Finset.prod_nonneg fun W _ ↦ symmClusterDet_nonneg hf_symm hf_nonneg W)
  have hsecond_nonneg :
      0 ≤ ∏ B : P₀.parts, (∏ W ∈ (P.restrict (P₀.le B.2)).parts, symmClusterDet f W) /
        symmClusterDet f B.1 :=
    Finset.prod_nonneg fun B _ ↦ div_nonneg
      (Finset.prod_nonneg fun W _ ↦ symmClusterDet_nonneg hf_symm hf_nonneg W)
      (hdet_P₀ B.1 B.2).le
  have hmul :
      (∏ A : P.parts, symmClusterDet f A.1 /
          ∏ W ∈ (P₀.restrict (P.le A.2)).parts, symmClusterDet f W) *
        (∏ B : P₀.parts, (∏ W ∈ (P.restrict (P₀.le B.2)).parts, symmClusterDet f W) /
          symmClusterDet f B.1) ≤
        (((Fintype.card α : ℝ) * ε) ^ ((P ⊓ P₀).parts.card - P.parts.card) *
          Real.exp (((P₀.parts.card - 1 : ℕ) : ℝ) * ((Fintype.card α : ℝ) * ε / γ))) *
        (1 / γ) ^ ((P ⊓ P₀).parts.card - P₀.parts.card) :=
    mul_le_mul hfirst hsecond hsecond_nonneg
      (mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hε.le) _) (Real.exp_nonneg _))
  refine href.trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hmul hcoeff_nonneg).trans_eq ?_
  rw [one_div, inv_pow]
  ring

/-- Fixed-`K` specialization of `bsfUnnormWeight_div_le_single_ratio`: when
`P.parts.card = P₀.parts.card`, `P ≠ P₀`, and `n * ε / γ ≤ 1`, the `(δ * lam)` factor cancels
and the ratio is bounded by `(C₂ / C₁)^K₀ * (n * ε / γ) * exp ((K₀ - 1) * n * ε / γ)`. -/
theorem bsfUnnormWeight_div_le_fixedK [Nonempty α]
    {r : α → ℝ} {f : α → α → ℝ} {lam δ C₁ C₂ ε γ : ℝ}
    {P P₀ : Finpartition (Finset.univ : Finset α)}
    (hcard : P.parts.card = P₀.parts.card) (hne : P ≠ P₀)
    (hC₁ : 0 < C₁) (hδ : 0 < δ) (hlam : 0 < lam) (hε : 0 < ε) (hγ : 0 < γ)
    (hsmall : (Fintype.card α : ℝ) * ε / γ ≤ 1)
    (hr : ∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ)
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t)
    (h_between : ∀ s t, ¬ sameClusterPartition P₀ s t → f s t ≤ ε)
    (h_within : ∀ s t, sameClusterPartition P₀ s t → s ≠ t → γ ≤ f s t) :
    bsfUnnormWeight r f lam P / bsfUnnormWeight r f lam P₀ ≤
      (C₂ / C₁) ^ P₀.parts.card * ((Fintype.card α : ℝ) * ε / γ) *
        Real.exp (((P₀.parts.card - 1 : ℕ) : ℝ) * ((Fintype.card α : ℝ) * ε / γ)) := by
  have hsingle := bsfUnnormWeight_div_le_single_ratio (P := P) (P₀ := P₀)
    hC₁ hδ hlam hε hγ hr hf_symm hf_nonneg h_between h_within
  rw [hcard, sub_self, zpow_zero, one_mul, ← div_pow, ← div_pow] at hsingle
  have hd_ge : 1 ≤ (P ⊓ P₀).parts.card - P₀.parts.card := by
    have hgt := card_parts_add_one_le_card_inf_of_ne hcard hne
    omega
  have hpow_le : ((Fintype.card α : ℝ) * ε / γ) ^ ((P ⊓ P₀).parts.card - P₀.parts.card) ≤
      (Fintype.card α : ℝ) * ε / γ := by
    have hnn : 0 ≤ (Fintype.card α : ℝ) * ε / γ := by positivity
    simpa only [pow_one] using pow_le_pow_of_le_one hnn hsmall hd_ge
  have hC₂_nonneg : 0 ≤ C₂ := by
    obtain ⟨x⟩ := ‹Nonempty α›
    have hx := (hr x).1.trans (hr x).2
    nlinarith [mul_pos hC₁ hδ]
  refine hsingle.trans ?_
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (div_nonneg hC₂_nonneg hC₁.le) _))
    (Real.exp_nonneg _)

end SingleRatioBounds

/-! ### 3. Combinatorial Refinement-Counting Bounds -/

section RefinementCounting

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If `P` does not refine `P₀`, then the common refinement `P ⊓ P₀` has strictly more parts
than `P`. -/
theorem card_parts_add_one_le_card_inf_of_not_le
    {P P₀ : Finpartition (Finset.univ : Finset α)} (hnot : ¬ P ≤ P₀) :
    P.parts.card + 1 ≤ (P ⊓ P₀).parts.card := by
  have hle : P.parts.card ≤ (P ⊓ P₀).parts.card := card_le_card_inf_left P P₀
  have hne : (P ⊓ P₀).parts.card ≠ P.parts.card := fun h ↦
    hnot ((card_inf_eq_left_iff P P₀).mp h)
  omega

/-- The number of unordered partitions `P` refining `P₀` (`P ⊓ P₀ = P`) with
`P.parts.card = P₀.parts.card + 1` is at most `P₀.parts.card * 2 ^ Fintype.card α` (each such
refinement splits a single part `B ∈ P₀.parts` into two complementary subsets `{S, B \ S}`). -/
theorem card_refinements_succ_le (P₀ : Finpartition (Finset.univ : Finset α)) :
    ((Finset.univ : Finset (Finpartition (Finset.univ : Finset α))).filter
      (fun P : Finpartition (Finset.univ : Finset α) ↦
        P.parts.card = P₀.parts.card + 1 ∧ P ⊓ P₀ = P)).card ≤
      P₀.parts.card * 2 ^ Fintype.card α := by
  let R : Finset (Finpartition (Finset.univ : Finset α)) :=
    Finset.univ.filter fun P : Finpartition (Finset.univ : Finset α) ↦
      P.parts.card = P₀.parts.card + 1 ∧ P ⊓ P₀ = P
  let φ : Finset α × Finset α → Finset (Finset α) :=
    fun p ↦ (P₀.parts.erase p.1) ∪ {p.2, p.1 \ p.2}
  have hsub :
      R.image Finpartition.parts ⊆ (P₀.parts ×ˢ (Finset.univ : Finset (Finset α))).image φ := by
    intro Ps hPs
    rcases Finset.mem_image.mp hPs with ⟨P, hP, rfl⟩
    obtain ⟨hcard, hinf⟩ := (Finset.mem_filter.mp hP).2
    have hge1 : ∀ B : P₀.parts, 1 ≤ (P.restrict (P₀.le B.2)).parts.card := fun B ↦
      Finset.card_pos.mpr <| by
        obtain ⟨x, hx⟩ := P₀.nonempty_of_mem_parts B.2
        exact ⟨(P.restrict (P₀.le B.2)).part x, (P.restrict (P₀.le B.2)).part_mem.mpr hx⟩
    have hsum1 : ∑ B : P₀.parts, ((P.restrict (P₀.le B.2)).parts.card - 1) = 1 := by
      have htot := sum_card_restrict_right P P₀
      rw [hinf, hcard] at htot
      have hadd :
          ∑ B : P₀.parts, ((P.restrict (P₀.le B.2)).parts.card - 1) + P₀.parts.card =
            P₀.parts.card + 1 := by
        calc ∑ B : P₀.parts, ((P.restrict (P₀.le B.2)).parts.card - 1) + P₀.parts.card
            = ∑ B : P₀.parts, ((P.restrict (P₀.le B.2)).parts.card - 1) +
                ∑ _B : P₀.parts, 1 := by simp
          _ = ∑ B : P₀.parts, (((P.restrict (P₀.le B.2)).parts.card - 1) + 1) := by
                rw [← Finset.sum_add_distrib]
          _ = ∑ B : P₀.parts, (P.restrict (P₀.le B.2)).parts.card :=
                Finset.sum_congr rfl fun B _ ↦ Nat.sub_add_cancel (hge1 B)
          _ = P₀.parts.card + 1 := htot
      omega
    have hex : ∃ B₀ : P₀.parts, (P.restrict (P₀.le B₀.2)).parts.card - 1 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ B : P₀.parts, ((P.restrict (P₀.le B.2)).parts.card - 1) = 0 :=
        Finset.sum_eq_zero fun B _ ↦ hall B
      omega
    obtain ⟨B₀, hB₀_ne⟩ := hex
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset P₀.parts)
      (fun B : P₀.parts ↦ (P.restrict (P₀.le B.2)).parts.card - 1) (Finset.mem_univ B₀)
    have hB₀_eq : (P.restrict (P₀.le B₀.2)).parts.card - 1 = 1 := by omega
    have hrest_zero : ∑ B ∈ (Finset.univ : Finset P₀.parts).erase B₀,
        ((P.restrict (P₀.le B.2)).parts.card - 1) = 0 := by omega
    have hcard_B₀ : (P.restrict (P₀.le B₀.2)).parts.card = 2 := by
      have := hge1 B₀; omega
    have hcard_other : ∀ B : P₀.parts, B ≠ B₀ → (P.restrict (P₀.le B.2)).parts.card = 1 := by
      intro B hne
      have h0 : (P.restrict (P₀.le B.2)).parts.card - 1 = 0 :=
        (Finset.sum_eq_zero_iff.mp hrest_zero) B (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ B⟩)
      have := hge1 B; omega
    obtain ⟨S₁, S₂, hS₁₂, hparts_B₀⟩ := Finset.card_eq_two.mp hcard_B₀
    have hS₁_mem : S₁ ∈ (P.restrict (P₀.le B₀.2)).parts := by rw [hparts_B₀]; simp
    have hS₂_mem : S₂ ∈ (P.restrict (P₀.le B₀.2)).parts := by rw [hparts_B₀]; simp
    have hS₂_eq : S₂ = B₀.1 \ S₁ := by
      have hsup := (P.restrict (P₀.le B₀.2)).sup_parts
      rw [hparts_B₀, Finset.sup_insert, Finset.sup_singleton, id_eq] at hsup
      have hdisj : Disjoint S₁ S₂ := (P.restrict (P₀.le B₀.2)).disjoint hS₁_mem hS₂_mem hS₁₂
      ext x
      simp only [Finset.mem_sdiff]
      constructor
      · intro hx
        refine ⟨?_, fun hx₁ ↦ Finset.disjoint_left.mp hdisj hx₁ hx⟩
        rw [← hsup]; exact Finset.mem_union_right _ hx
      · rintro ⟨hxB, hx₁⟩
        rw [← hsup] at hxB
        exact (Finset.mem_union.mp hxB).resolve_left hx₁
    refine Finset.mem_image.mpr ⟨(B₀.1, S₁), Finset.mem_product.mpr ⟨B₀.2, Finset.mem_univ _⟩, ?_⟩
    have hparts_P : P.parts =
        (Finset.univ : Finset P₀.parts).biUnion (fun B ↦ (P.restrict (P₀.le B.2)).parts) := by
      rw [← parts_inf_eq_biUnion_restrict_right, hinf]
    have hother_parts : ∀ B : P₀.parts, B ≠ B₀ → (P.restrict (P₀.le B.2)).parts = {B.1} := by
      intro B hne
      obtain ⟨W, hW⟩ := Finset.card_eq_one.mp (hcard_other B hne)
      have hsup := (P.restrict (P₀.le B.2)).sup_parts
      rw [hW, Finset.sup_singleton, id_eq] at hsup
      rw [hW, hsup]
    rw [hparts_P]
    ext W
    simp only [φ, Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hWB₀, hWP₀⟩ | rfl | rfl)
      · exact ⟨⟨W, hWP₀⟩,
          by rw [hother_parts ⟨W, hWP₀⟩ (fun h ↦ hWB₀ (congrArg Subtype.val h))]; simp⟩
      · exact ⟨B₀, hS₁_mem⟩
      · exact ⟨B₀, hS₂_eq ▸ hS₂_mem⟩
    · rintro ⟨B, hWB⟩
      by_cases hB : B = B₀
      · subst hB
        rw [hparts_B₀, hS₂_eq, Finset.mem_insert, Finset.mem_singleton] at hWB
        exact Or.inr hWB
      · rw [hother_parts B hB, Finset.mem_singleton] at hWB
        subst hWB
        exact Or.inl ⟨fun heq ↦ hB (Subtype.ext heq), B.2⟩
  have hinj : Set.InjOn Finpartition.parts (R : Set (Finpartition (Finset.univ : Finset α))) :=
    fun _ _ _ _ h ↦ Finpartition.ext h
  calc R.card = (R.image Finpartition.parts).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((P₀.parts ×ˢ (Finset.univ : Finset (Finset α))).image φ).card := Finset.card_le_card hsub
    _ ≤ (P₀.parts ×ˢ (Finset.univ : Finset (Finset α))).card := Finset.card_image_le
    _ = P₀.parts.card * 2 ^ Fintype.card α := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_finset]

end RefinementCounting

/-! ### 4. Measurability of BSF Functionals and Nice Sets -/

section MeasurabilityCluster

variable {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]

/-- `symmClusterDet` is measurable whenever all pairwise kernel entries are measurable. -/
theorem measurable_symmClusterDet {f : Ω → α → α → ℝ}
    (hf : ∀ s t : α, Measurable fun ω ↦ f ω s t) (A : Finset α) :
    Measurable fun ω ↦ symmClusterDet (f ω) A := by
  by_cases hA : A.Nonempty
  · have hfun : (fun ω ↦ symmClusterDet (f ω) A) = fun ω ↦
        (weightLapMatrix (fun i j : A ↦ f ω i.1 j.1) +
          (A.card : ℝ)⁻¹ • allOnesMatrix A ℝ).det := by
      ext ω; exact symmClusterDet_of_nonempty (f ω) hA
    rw [hfun]
    simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_mul ?_ _
    refine Finset.measurable_prod _ fun i _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, allOnesMatrix_apply]
    refine Measurable.add ?_ measurable_const
    by_cases h : σ i = i
    · rw [h]
      simp_rw [weightLapMatrix_apply_same]
      exact Finset.measurable_sum _ fun j _ ↦ hf j.1 i.1
    · simp_rw [weightLapMatrix_apply_ne _ h]
      exact (hf (σ i).1 i.1).neg
  · have hfun : (fun ω ↦ symmClusterDet (f ω) A) = fun _ ↦ 1 := by
      ext ω; simp [symmClusterDet_def, hA]
    rw [hfun]
    exact measurable_const

/-- `symmClusterWeight` is measurable whenever root and pairwise kernels are measurable. -/
theorem measurable_symmClusterWeight {r : Ω → α → ℝ} {f : Ω → α → α → ℝ}
    (hr : ∀ i : α, Measurable fun ω ↦ r ω i)
    (hf : ∀ s t : α, Measurable fun ω ↦ f ω s t) (A : Finset α) :
    Measurable fun ω ↦ symmClusterWeight (r ω) (f ω) A := by
  by_cases hA : A.Nonempty
  · have hfun : (fun ω ↦ symmClusterWeight (r ω) (f ω) A) = fun ω ↦
        ((∑ i ∈ A, r ω i) / (A.card : ℝ)) * symmClusterDet (f ω) A := by
      ext ω; exact symmClusterWeight_of_nonempty (r ω) (f ω) hA
    rw [hfun]
    exact ((Finset.measurable_sum A fun i _ ↦ hr i).div_const _).mul
      (measurable_symmClusterDet hf A)
  · have hfun : (fun ω ↦ symmClusterWeight (r ω) (f ω) A) = fun _ ↦ 1 := by
      ext ω; simp [symmClusterWeight_def, hA]
    rw [hfun]
    exact measurable_const

end MeasurabilityCluster

section Measurability

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α]

/-- `bsfUnnormWeight` is measurable whenever root and pairwise kernels are measurable. -/
theorem measurable_bsfUnnormWeight {r : Ω → α → ℝ} {f : Ω → α → α → ℝ}
    (hr : ∀ i : α, Measurable fun ω ↦ r ω i)
    (hf : ∀ s t : α, Measurable fun ω ↦ f ω s t) (lam : ℝ)
    (P : Finpartition (Finset.univ : Finset α)) :
    Measurable fun ω ↦ bsfUnnormWeight (r ω) (f ω) lam P := by
  simp_rw [bsfUnnormWeight_def]
  exact measurable_const.mul
    (Finset.measurable_prod _ fun A _ ↦ measurable_symmClusterWeight hr hf A)

/-- `bsfTotalWeightLabeled` is measurable whenever root and pairwise kernels are measurable. -/
theorem measurable_bsfTotalWeightLabeled {r : Ω → α → ℝ} {f : Ω → α → α → ℝ}
    (hr : ∀ i : α, Measurable fun ω ↦ r ω i)
    (hf : ∀ s t : α, Measurable fun ω ↦ f ω s t) (lam : ℝ) :
    Measurable fun ω ↦ bsfTotalWeightLabeled (r ω) (f ω) lam := by
  simp_rw [bsfTotalWeightLabeled_def, bsfUnnormWeightLabeled_def]
  exact Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun V _ ↦
    measurable_bsfUnnormWeight hr hf lam V.toFinpartition

/-- `bsfPosterior` is measurable whenever root and pairwise kernels are measurable. -/
theorem measurable_bsfPosterior {r : Ω → α → ℝ} {f : Ω → α → α → ℝ}
    (hr : ∀ i : α, Measurable fun ω ↦ r ω i)
    (hf : ∀ s t : α, Measurable fun ω ↦ f ω s t) (lam : ℝ)
    (P : Finpartition (Finset.univ : Finset α)) :
    Measurable fun ω ↦ bsfPosterior (r ω) (f ω) lam P := by
  simp_rw [bsfPosterior_def]
  exact (measurable_const.mul (measurable_bsfUnnormWeight hr hf lam P)).div
    (measurable_bsfTotalWeightLabeled hr hf lam)

/-- `bsfMisclusterProb` is measurable whenever root and pairwise kernels are measurable. -/
theorem measurable_bsfMisclusterProb {r : Ω → α → ℝ} {f : Ω → α → α → ℝ}
    (hr : ∀ i : α, Measurable fun ω ↦ r ω i)
    (hf : ∀ s t : α, Measurable fun ω ↦ f ω s t) (lam : ℝ)
    (P₀ : Finpartition (Finset.univ : Finset α)) :
    Measurable fun ω ↦ bsfMisclusterProb (r ω) (f ω) lam P₀ := by
  simp_rw [bsfMisclusterProb_def]
  exact Finset.measurable_sum _ fun P _ ↦ measurable_bsfPosterior hr hf lam P

/-- `bsfTotalWeightFixedK` is measurable whenever root and pairwise kernels are measurable. -/
theorem measurable_bsfTotalWeightFixedK {r : Ω → α → ℝ} {f : Ω → α → α → ℝ}
    (hr : ∀ i : α, Measurable fun ω ↦ r ω i)
    (hf : ∀ s t : α, Measurable fun ω ↦ f ω s t) (lam : ℝ) (K : ℕ) :
    Measurable fun ω ↦ bsfTotalWeightFixedK (r ω) (f ω) lam K := by
  simp_rw [bsfTotalWeightFixedK_def]
  exact Finset.measurable_sum _ fun P _ ↦ measurable_bsfUnnormWeight hr hf lam P

/-- `bsfPosteriorFixedK` is measurable whenever root and pairwise kernels are measurable. -/
theorem measurable_bsfPosteriorFixedK {r : Ω → α → ℝ} {f : Ω → α → α → ℝ}
    (hr : ∀ i : α, Measurable fun ω ↦ r ω i)
    (hf : ∀ s t : α, Measurable fun ω ↦ f ω s t) (lam : ℝ) (K : ℕ)
    (P : Finpartition (Finset.univ : Finset α)) :
    Measurable fun ω ↦ bsfPosteriorFixedK (r ω) (f ω) lam K P := by
  simp_rw [bsfPosteriorFixedK_def]
  exact (measurable_bsfUnnormWeight hr hf lam P).div (measurable_bsfTotalWeightFixedK hr hf lam K)

/-- `bsfExpectedHamming` is measurable whenever root and pairwise kernels are measurable. -/
theorem measurable_bsfExpectedHamming {r : Ω → α → ℝ} {f : Ω → α → α → ℝ}
    (hr : ∀ i : α, Measurable fun ω ↦ r ω i)
    (hf : ∀ s t : α, Measurable fun ω ↦ f ω s t) (lam : ℝ)
    (P₀ : Finpartition (Finset.univ : Finset α)) :
    Measurable fun ω ↦ bsfExpectedHamming (r ω) (f ω) lam P₀ := by
  simp_rw [bsfExpectedHamming_def]
  exact Finset.measurable_sum _ fun P _ ↦
    measurable_const.mul (measurable_bsfPosteriorFixedK hr hf lam P₀.parts.card P)

/-- `niceSetFin` is measurable whenever the pairwise kernel `k` is jointly measurable. -/
theorem measurableSet_niceSetFin {n : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (P₀ : Finpartition (Finset.univ : Finset (Fin n))) {k : 𝒴 → 𝒴 → ℝ}
    (hk : Measurable (Function.uncurry k)) (δ lam c₁ c₂ ι₁ ι₂ : ℝ) :
    MeasurableSet (niceSetFin P₀ k δ lam c₁ c₂ ι₁ ι₂) := by
  rw [niceSetFin_def]
  have heq :
      {y : Fin n → 𝒴 | InNiceSetFin P₀ (fun s t ↦ k (y s) (y t)) δ lam c₁ c₂ ι₁ ι₂} =
        (⋂ s : Fin n, ⋂ t : Fin n, ⋂ (_ : ¬ sameClusterPartition P₀ s t),
          {y : Fin n → 𝒴 |
            k (y s) (y t) / (δ * lam) ≤ c₁ * ((P₀.parts.card : ℝ) - 1 + ι₁) ^ (-(n : ℤ))}) ∩
        (⋂ s : Fin n, ⋂ t : Fin n, ⋂ (_ : sameClusterPartition P₀ s t), ⋂ (_ : s ≠ t),
          {y : Fin n → 𝒴 | 0 < k (y s) (y t)} ∩
          {y : Fin n → 𝒴 |
            (δ * lam) / k (y s) (y t) ≤ c₂ * ((P₀.parts.card : ℝ) + 1 + ι₂) ^ (-(n : ℤ))}) := by
    ext y; simp [inNiceSetFin_iff]
  rw [heq]
  have hpair : ∀ s t : Fin n, Measurable (fun y : Fin n → 𝒴 ↦ k (y s) (y t)) := fun s t ↦ by
    have hcomp : Measurable (fun y : Fin n → 𝒴 ↦ Function.uncurry k (y s, y t)) :=
      hk.comp ((measurable_pi_apply s).prodMk (measurable_pi_apply t))
    exact hcomp
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun t ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_le ((hpair s t).div_const _) measurable_const
  · refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun t ↦
      MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.inter (measurableSet_lt measurable_const (hpair s t))
          (measurableSet_le (measurable_const.div (hpair s t)) measurable_const)

end Measurability

end Papers.arxiv_2409_19129
