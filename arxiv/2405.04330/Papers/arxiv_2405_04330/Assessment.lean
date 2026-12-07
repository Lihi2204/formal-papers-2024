module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Damle, Silke Glas, Alex Townsend,
   Annan Yu, "How to reveal the rank of a matrix?", arXiv:2405.04330,
   https://arxiv.org/abs/2405.04330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04330.GECPComplexity
public import Papers.arxiv_2405_04330.NecessaryConditions

import TauCeti.LinearAlgebra.Matrix.CornerMinor

/-!
# Pivot Quality Assessment Metric and Kahan Counterexamples (`arXiv:2405.04330`)

Formalizes Section 7 (`§7`, `§7.1`, `§7.2`) of Anil Damle, Silke Glas, Alex Townsend, and Annan Yu,
*"How to reveal the rank of a matrix?"* (`arXiv:2405.04330`):

- A posteriori pivot assessment (`assessment_ge`, `assessment_qr`) and converse failure criteria
  (`not_rankRevealer_or_large_interp_ge_of_metric`, `not_rankRevealer_or_large_interp_qr_of_metric`)
  via the exact metric `pivotVolumeMetric` (`eq:metric`).
- The Kahan matrix `kahanMat n c s` (`eq.kahanmat`), unpivoted CPQR/GECP certificates
  (`kahanMat_partialQR`, `kahanMat_transpose_mul_partialLU`), and exponential metric lower bounds
  `s (1 + s)^(n - 2) ≤ μ_B` for CPQR and `s² (1 + s)^(2(n - 2)) ≤ μ_B` for GECP on `K_nᵀ K_n`
  (`eq:BoundonFB`).
- Singular-value interlacing `σ_{n-1}(K_n) ≤ σ_{n-2}(R₁₁) ≤ σ_{n-2}(K_n)` (`§7.2` Remark).

## Formalization Notes

None for the declarations in this module.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### 1. A Posteriori Pivot Assessment Metric (`eq:metric`, §7) -/

section AssessmentMetric

/-- Any `γ`-near-local max-volume submatrix has `pivotVolumeMetric A u ≤ γ`. -/
theorem pivotVolumeMetric_le_of_isNearLocalMaxVol {m n p q : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {u : SubmatrixNode m n p q} {γ : ℝ} (h : IsNearLocalMaxVolSubmatrix A u γ) :
    pivotVolumeMetric A u ≤ γ := by
  rw [pivotVolumeMetric_def, Finset.fold_max_le γ]
  refine ⟨h.one_le, fun v hv ↦ ?_⟩
  have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
  rw [volumeSubmatrixGraph_adj] at hadj
  exact (div_le_iff₀ h.1).mpr (h.2 v hadj.2.1 hadj.2.2)

/-- **A posteriori GE pivot assessment (`§7`)**: every `F : PartialLU A k` automatically satisfies
`IsRankRevealerApprox` with `μ = 1 + 5 μ_B² k √(mn)` and `InterpolativeBoundsGE F μ_B`, where
`μ_B = pivotVolumeMetric A u0`. -/
theorem assessment_ge {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) :
    let u0 := nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
      ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)
    let μB := pivotVolumeMetric A u0
    IsRankRevealerApprox A F.approx k
        (1 + 5 * μB ^ 2 * (k : ℝ) * Real.sqrt ((m : ℝ) * (n : ℝ))) ∧
      InterpolativeBoundsGE F μB := by
  intro u0 μB
  let I0 : Fin k ↪ Fin m := (headEmb F.hk_m).trans F.rowPerm.toEmbedding
  let J0 : Fin k ↪ Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
  have hA11_eq : A.submatrix I0 J0 = F.A11 := by
    ext a b
    simp [I0, J0, PartialLU.A11_def, PartialLU.permuted_def, permMatrix_mul_mul_permMatrix_apply]
  have hpos : 0 < Matrix.matrixVolume (submatrixOf A u0) := by
    change 0 < Matrix.matrixVolume (submatrixOf A (nodeOfEmb I0 J0))
    rw [matrixVolume_submatrixOf_nodeOfEmb, hA11_eq, Matrix.matrixVolume_eq_abs_det]
    exact abs_pos.mpr F.hA11_det.ne_zero
  exact sufficientLUnear F (isNearLocalMaxVolSubmatrix_pivotVolumeMetric hpos)

/-- **A posteriori QR pivot assessment (`§7`)**: every `F : PartialQR A k` automatically satisfies
`IsRankRevealerApprox` with `μ = √(1 + 5 μ_B² k n)` and `InterpolativeBoundsQR F μ_B`, where
`μ_B = pivotVolumeMetric A u0`. -/
theorem assessment_qr {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) :
    let u0 := nodeOfEmb (Function.Embedding.refl (Fin m))
      ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding)
    let μB := pivotVolumeMetric A u0
    IsRankRevealerApprox A F.approx k
        (Real.sqrt (1 + 5 * μB ^ 2 * (k : ℝ) * (n : ℝ))) ∧
      InterpolativeBoundsQR F μB := by
  intro u0 μB
  let J0 : Fin k ↪ Fin n := (headEmb F.hk_n).trans F.colPerm.symm.toEmbedding
  have hsel_eq : A.submatrix id J0 = F.selectedCols := by
    ext a b
    change A a (F.colPerm.symm (headEmb F.hk_n b)) =
      (A * F.colPerm.permMatrix ℝ) a (headEmb F.hk_n b)
    have hmul : (A * F.colPerm.permMatrix ℝ) a (headEmb F.hk_n b) =
        ((1 : Equiv.Perm (Fin m)).permMatrix ℝ * A * F.colPerm.permMatrix ℝ) a
          (headEmb F.hk_n b) := by
      rw [Matrix.permMatrix_one, Matrix.one_mul]
    rw [hmul, permMatrix_mul_mul_permMatrix_apply]
    rfl
  have hQ1 : F.Q1ᵀ * F.Q1 = 1 := by
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using F.hQ1
  have hvol_sel : Matrix.matrixVolume F.selectedCols = |F.R11.det| := by
    have hsq : Matrix.matrixVolume F.selectedCols ^ 2 = F.R11.det ^ 2 := by
      rw [F.selectedCols_eq, Matrix.matrixVolume_sq_eq_det_transpose_mul_self F.hk_m]
      have hgr : (F.Q1 * F.R11)ᵀ * (F.Q1 * F.R11) = F.R11ᵀ * F.R11 := by
        calc (F.Q1 * F.R11)ᵀ * (F.Q1 * F.R11)
            = F.R11ᵀ * (F.Q1ᵀ * F.Q1) * F.R11 := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = F.R11ᵀ * F.R11 := by rw [hQ1, Matrix.mul_one]
      rw [hgr, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [← Real.sqrt_sq (Matrix.matrixVolume_nonneg _), hsq, Real.sqrt_sq_eq_abs]
  have hpos : 0 < Matrix.matrixVolume (submatrixOf A u0) := by
    change 0 < Matrix.matrixVolume (submatrixOf A (nodeOfEmb (Function.Embedding.refl (Fin m)) J0))
    rw [matrixVolume_submatrixOf_nodeOfEmb]
    have hvol_eq : Matrix.matrixVolume (A.submatrix (Function.Embedding.refl (Fin m)) J0) =
        Matrix.matrixVolume F.selectedCols :=
      congrArg Matrix.matrixVolume hsel_eq
    rw [hvol_eq, hvol_sel]
    exact abs_pos.mpr F.hR11_det.ne_zero
  exact sufficientQRnear F (isNearLocalMaxVolSubmatrix_pivotVolumeMetric hpos)

/-- **Large-metric GE obstruction (`§7`)**: if `pivotVolumeMetric A u0 > ν² + μ² (1 + √(k(m-k))ν)
(1 + √(k(n-k))ν)`, then `F` cannot simultaneously be a `μ`-rank-revealer and satisfy
`InterpolativeBoundsGE F ν`. -/
theorem not_rankRevealer_or_large_interp_ge_of_metric {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialLU A k) (hk : 1 ≤ k) {μ ν : ℝ} (hν : 1 ≤ ν)
    (hlarge : ν ^ 2 + μ ^ 2 *
        (1 + Real.sqrt ((k : ℝ) * ((m - k : ℕ) : ℝ)) * ν) *
        (1 + Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν) <
      pivotVolumeMetric A (nodeOfEmb ((headEmb F.hk_m).trans F.rowPerm.toEmbedding)
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))) :
    ¬ (IsRankRevealerApprox A F.approx k μ ∧ InterpolativeBoundsGE F ν) := by
  rintro ⟨hRR, hinterp⟩
  have hle := pivotVolumeMetric_le_of_isNearLocalMaxVol
    (necessaryLU_rankRevealer F hk hRR hinterp hν)
  linarith

/-- **Large-metric QR obstruction (`§7`)**: if `pivotVolumeMetric A u0` exceeds
`√(ν² + (1 + √(k(n-k))ν)² μ⁴)`, then `F` cannot simultaneously be a `μ`-rank-revealer and
satisfy `InterpolativeBoundsQR F ν`. -/
theorem not_rankRevealer_or_large_interp_qr_of_metric {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) (hk : 1 ≤ k) {μ ν : ℝ} (hν : 1 ≤ ν)
    (hlarge : Real.sqrt
        (ν ^ 2 + (1 + Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) * ν) ^ 2 * μ ^ 4) <
      pivotVolumeMetric A (nodeOfEmb (Function.Embedding.refl (Fin m))
        ((headEmb F.hk_n).trans F.colPerm.symm.toEmbedding))) :
    ¬ (IsRankRevealerApprox A F.approx k μ ∧ InterpolativeBoundsQR F ν) := by
  rintro ⟨hRR, hinterp⟩
  have hle := pivotVolumeMetric_le_of_isNearLocalMaxVol
    (necessaryQR_rankRevealer F hk hRR hinterp hν)
  linarith

end AssessmentMetric

/-! ### 2. Kahan Matrix, Unpivoted CPQR/GECP, and Exponential Metric Lower Bounds (`§7.1`–`§7.2`) -/

section KahanMatrix

/-- The `n × n` Kahan matrix `K_n(c, s)` (`eq.kahanmat`): upper triangular with diagonal `c^i`
and strict upper entries `-c^i s`, where `c^2 + s^2 = 1` and `c, s > 0`. -/
@[expose]
def kahanMat (n : ℕ) (c s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 < j.1 then -(c ^ i.1 * s)
    else if i.1 = j.1 then c ^ i.1
    else 0

theorem kahanMat_apply (n : ℕ) (c s : ℝ) (i j : Fin n) :
    kahanMat n c s i j =
      if i.1 < j.1 then -(c ^ i.1 * s)
      else if i.1 = j.1 then c ^ i.1
      else 0 :=
  rfl

theorem kahanMat_isUpperTriangular (n : ℕ) (c s : ℝ) :
    (kahanMat n c s).IsUpperTriangular := fun i j hij ↦ by
  have hlt : j.1 < i.1 := hij
  have h1 : ¬ i.1 < j.1 := by omega
  have h2 : i.1 ≠ j.1 := by omega
  simp [kahanMat_apply, h1, h2]

theorem kahanMat_det (n : ℕ) (c s : ℝ) :
    (kahanMat n c s).det = ∏ i : Fin n, c ^ i.1 := by
  rw [Matrix.det_of_isUpperTriangular (kahanMat_isUpperTriangular n c s)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [kahanMat_apply]

theorem kahanMat_isUnit_det {n : ℕ} {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    IsUnit (kahanMat n c s).det := by
  rw [kahanMat_det, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero i.1 hc

private lemma kahan_geom_sum (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (a d : ℕ) :
    (∑ t ∈ Finset.Ico a (a + d), c ^ (2 * t) * s ^ 2) + c ^ (2 * (a + d)) = c ^ (2 * a) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : a + d ∉ Finset.Ico a (a + d) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hpow : c ^ (2 * (a + (d + 1))) = c ^ (2 * (a + d)) * c ^ 2 := by
      rw [show 2 * (a + (d + 1)) = 2 * (a + d) + 2 by omega, pow_add]
    rw [hpow]
    calc (c ^ (2 * (a + d)) * s ^ 2 + ∑ t ∈ Finset.Ico a (a + d), c ^ (2 * t) * s ^ 2) +
          c ^ (2 * (a + d)) * c ^ 2
        = (∑ t ∈ Finset.Ico a (a + d), c ^ (2 * t) * s ^ 2) +
            c ^ (2 * (a + d)) * (c ^ 2 + s ^ 2) := by ring
      _ = (∑ t ∈ Finset.Ico a (a + d), c ^ (2 * t) * s ^ 2) + c ^ (2 * (a + d)) := by
          rw [hcs, mul_one]
      _ = c ^ (2 * a) := ih

/-- For `c² + s² = 1`, every trailing subcolumn `j ≥ r` of `kahanMat n c s` has the exact same
squared Euclidean norm `c^(2r)`. -/
theorem kahanMat_trailing_col_norm_sq {n : ℕ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {r : ℕ} {j : Fin n} (hrj : r ≤ j.1) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ r ≤ t.1), kahanMat n c s t j ^ 2) =
      c ^ (2 * r) := by
  have hsplit : (Finset.univ.filter fun t : Fin n ↦ r ≤ t.1) =
      insert j (Finset.univ.filter fun t : Fin n ↦ r ≤ t.1 ∧ t.1 < j.1) ∪
        Finset.univ.filter fun t : Fin n ↦ j.1 < t.1 := by
    ext t
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff]
    omega
  have hdisj : Disjoint
      (insert j (Finset.univ.filter fun t : Fin n ↦ r ≤ t.1 ∧ t.1 < j.1))
      (Finset.univ.filter fun t : Fin n ↦ j.1 < t.1) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have hlt : j.1 < t.1 := (Finset.mem_filter.mp ht2).2
    rcases Finset.mem_insert.mp ht1 with rfl | ht1'
    · exact lt_irrefl _ hlt
    · have := (Finset.mem_filter.mp ht1').2.2; omega
  have hnot_j : j ∉ Finset.univ.filter (fun t : Fin n ↦ r ≤ t.1 ∧ t.1 < j.1) := by simp
  have htail_zero : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ j.1 < t.1),
      kahanMat n c s t j ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hlt := (Finset.mem_filter.mp ht).2
    have h1 : ¬ t.1 < j.1 := by omega
    have h2 : t.1 ≠ j.1 := by omega
    simp [kahanMat_apply, h1, h2]
  have hj_sq : kahanMat n c s j j ^ 2 = c ^ (2 * j.1) := by
    simp only [kahanMat_apply, lt_self_iff_false, ↓reduceIte, ← pow_mul, mul_comm j.1 2]
  have hico : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ r ≤ t.1 ∧ t.1 < j.1),
      kahanMat n c s t j ^ 2) = ∑ t ∈ Finset.Ico r j.1, c ^ (2 * t) * s ^ 2 := by
    refine Finset.sum_bij (fun (t : Fin n) _ ↦ t.1) ?_ ?_ ?_ ?_
    · intro t ht
      have hmem := (Finset.mem_filter.mp ht).2
      exact Finset.mem_Ico.mpr hmem
    · intro a _ b _ hab; exact Fin.ext hab
    · intro m hm
      have hmem := Finset.mem_Ico.mp hm
      exact ⟨⟨m, hmem.2.trans j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩
    · intro t ht
      have hlt := (Finset.mem_filter.mp ht).2.2
      simp only [kahanMat_apply, hlt, ↓reduceIte, neg_sq, mul_pow, ← pow_mul, mul_comm t.1 2]
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert hnot_j, htail_zero, add_zero, hico, hj_sq,
    add_comm]
  have hsum := kahan_geom_sum c s hcs r (j.1 - r)
  have hadd : r + (j.1 - r) = j.1 := Nat.add_sub_cancel' hrj
  rwa [hadd] at hsum

/-- Unpivoted (`colPerm = 1`) partial QR factorization of `kahanMat n c s` satisfies
`IsCPQRPivot` (`§7.2`). -/
theorem kahanMat_partialQR {n k : ℕ} (hk : k ≤ n) {c s : ℝ} (hc : c ≠ 0)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ F : PartialQR (kahanMat n c s) k,
      F.colPerm = 1 ∧
      F.R11 = kahanMat k c s ∧
      F.selectedCols = (kahanMat n c s).submatrix id (headEmb hk) ∧
      IsCPQRPivot F := by
  let K := kahanMat n c s
  have hk_min : k ≤ min n n := by simpa only [min_self] using hk
  let eTailMin : Fin (min n n - k) ↪ Fin n :=
    (finCongr (by simp only [min_self] : min n n - k = n - k)).toEmbedding.trans (tailEmb hk)
  have heTailMin_val : ∀ r : Fin (min n n - k), (eTailMin r).1 = k + r.1 := fun r ↦ by
    simp [eTailMin, tailEmb_apply]
  let Q1 : Matrix (Fin n) (Fin k) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (headEmb hk)
  let Q2 : Matrix (Fin n) (Fin (min n n - k)) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id eTailMin
  let R11 : Matrix (Fin k) (Fin k) ℝ := kahanMat k c s
  let R12 : Matrix (Fin k) (Fin (n - k)) ℝ := K.submatrix (headEmb hk) (tailEmb hk)
  let R22 : Matrix (Fin (min n n - k)) (Fin (n - k)) ℝ :=
    K.submatrix eTailMin (tailEmb hk)
  have hQ1 : Q1.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Q1, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, headEmb_apply, Fin.ext_iff, Fin.val_castLE]
    rw [Finset.sum_eq_single ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩]
    · simp
    · intro r _ hr
      have hne : r.1 ≠ i.1 := fun h ↦ hr (Fin.ext h)
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hQ2 : Q2.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Q2, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (eTailMin i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : eTailMin i ≠ eTailMin j := fun h ↦ hij (eTailMin.injective h)
        simp [hij, hne]
    · intro r _ hr
      simp only [hr, ↓reduceIte, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hQ1_apply : ∀ i r, Q1 i r = if i = headEmb hk r then (1 : ℝ) else 0 := fun _ _ ↦ rfl
  have hQ2_apply : ∀ i r, Q2 i r = if i = eTailMin r then (1 : ℝ) else 0 := fun _ _ ↦ rfl
  have hQ12 : Q1ᵀ * Q2 = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp_rw [Matrix.transpose_apply, hQ1_apply, hQ2_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hir : r = headEmb hk i
    · subst hir
      have hne : headEmb hk i ≠ eTailMin j := fun h ↦ by
        have hv := congrArg Fin.val h
        rw [headEmb_apply, Fin.val_castLE, heTailMin_val] at hv
        omega
      simp only [hne, ↓reduceIte, mul_zero]
    · simp only [hir, ↓reduceIte, zero_mul]
  have hR11_tri : R11.IsUpperTriangular := kahanMat_isUpperTriangular k c s
  have hR11_det : IsUnit R11.det := kahanMat_isUnit_det hc s
  have hQ1R11 : ∀ a b, (Q1 * R11) a b = K a (headEmb hk b) := fun a b ↦ by
    rw [Matrix.mul_apply]
    simp_rw [hQ1_apply]
    by_cases ha : a.1 < k
    · rw [Finset.sum_eq_single ⟨a.1, ha⟩]
      · have ha_eq : a = headEmb hk ⟨a.1, ha⟩ := Fin.ext rfl
        have hite : (if a = headEmb hk ⟨a.1, ha⟩ then (1 : ℝ) else 0) = 1 := by
          split_ifs
          rfl
        rw [hite, one_mul]
        rfl
      · intro r _ hr
        have hne : a ≠ headEmb hk r := fun h ↦ hr (Fin.ext (congrArg Fin.val h).symm)
        simp only [hne, ↓reduceIte, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · have hleft : (∑ r : Fin k, (if a = headEmb hk r then (1 : ℝ) else 0) * R11 r b) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : a ≠ headEmb hk r := fun h ↦ by
          have := congrArg Fin.val h; simp [headEmb_apply] at this; omega
        simp only [hne, ↓reduceIte, zero_mul]
      have h1 : ¬ a.1 < b.1 := by omega
      have h2 : a.1 ≠ b.1 := by omega
      rw [hleft]
      simp only [K, kahanMat_apply, headEmb_apply, Fin.val_castLE, h1, h2, ↓reduceIte]
  have hQ1R12_plus : ∀ a b, (Q1 * R12 + Q2 * R22) a b = K a (tailEmb hk b) := fun a b ↦ by
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [hQ1_apply, hQ2_apply]
    dsimp only [R12, R22]
    simp only [Matrix.submatrix_apply]
    by_cases ha : a.1 < k
    · have h1 : (∑ r : Fin k, (if a = headEmb hk r then (1 : ℝ) else 0) *
          K (headEmb hk r) (tailEmb hk b)) = K a (tailEmb hk b) := by
        rw [Finset.sum_eq_single ⟨a.1, ha⟩]
        · have ha_eq : a = headEmb hk ⟨a.1, ha⟩ := Fin.ext rfl
          have hite : (if a = headEmb hk ⟨a.1, ha⟩ then (1 : ℝ) else 0) = 1 := by
            split_ifs
            rfl
          rw [hite, one_mul, ← ha_eq]
        · intro r _ hr
          have hne : a ≠ headEmb hk r := fun h ↦ hr (Fin.ext (congrArg Fin.val h).symm)
          simp only [hne, ↓reduceIte, zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      have h2 : (∑ r : Fin (min n n - k), (if a = eTailMin r then (1 : ℝ) else 0) *
          K (eTailMin r) (tailEmb hk b)) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : a ≠ eTailMin r := fun h ↦ by
          have hv := congrArg Fin.val h
          rw [heTailMin_val] at hv
          omega
        simp only [hne, ↓reduceIte, zero_mul]
      rw [h1, h2, add_zero]
    · have h1 : (∑ r : Fin k, (if a = headEmb hk r then (1 : ℝ) else 0) *
          K (headEmb hk r) (tailEmb hk b)) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hne : a ≠ headEmb hk r := fun h ↦ by
          have := congrArg Fin.val h; simp [headEmb_apply] at this; omega
        simp only [hne, ↓reduceIte, zero_mul]
      have h2 : (∑ r : Fin (min n n - k), (if a = eTailMin r then (1 : ℝ) else 0) *
          K (eTailMin r) (tailEmb hk b)) = K a (tailEmb hk b) := by
        let a' : Fin (min n n - k) := ⟨a.1 - k, by simp only [min_self]; omega⟩
        have ha_eq : eTailMin a' = a := Fin.ext (by rw [heTailMin_val]; dsimp [a']; omega)
        rw [Finset.sum_eq_single a']
        · have hite : (if a = eTailMin a' then (1 : ℝ) else 0) = 1 := by
            split_ifs
            · rfl
            · exact absurd ha_eq.symm ‹_›
          rw [hite, one_mul, ha_eq]
        · intro r _ hr
          have hne : a ≠ eTailMin r := fun h ↦ hr (Fin.ext (by
            have hv := congrArg Fin.val h
            rw [heTailMin_val] at hv
            dsimp [a']
            omega))
          simp only [hne, ↓reduceIte, zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [h1, h2, zero_add]
  have hfac : K * (1 : Equiv.Perm (Fin n)).permMatrix ℝ =
      mergeCols hk (Q1 * R11) (Q1 * R12 + Q2 * R22) := by
    rw [Matrix.permMatrix_one, Matrix.mul_one]
    ext a b
    rcases (splitEquiv hk).symm.surjective b with ⟨b', rfl⟩
    cases b' with
    | inl b1 =>
      rw [splitEquiv_symm_inl]
      have hm := congrFun (congrFun (mergeCols_submatrix_headEmb hk (Q1 * R11)
        (Q1 * R12 + Q2 * R22)) a) b1
      rw [Matrix.submatrix_apply, id_eq] at hm
      rw [hm, hQ1R11]
    | inr b2 =>
      rw [splitEquiv_symm_inr]
      have hm := congrFun (congrFun (mergeCols_submatrix_tailEmb hk (Q1 * R11)
        (Q1 * R12 + Q2 * R22)) a) b2
      rw [Matrix.submatrix_apply, id_eq] at hm
      rw [hm, hQ1R12_plus]
  let F : PartialQR K k := ⟨hk_min, 1, Q1, Q2, R11, R12, R22, hQ1, hQ2, hQ12, hR11_tri,
    hR11_det, hfac⟩
  have hsel : F.selectedCols = K.submatrix id (headEmb hk) := by
    rw [PartialQR.selectedCols_def, Matrix.permMatrix_one, Matrix.mul_one]
  have hcpqr : IsCPQRPivot F := by
    refine ⟨fun r j hrj ↦ ?_, fun r j' ↦ ?_⟩
    · have hsum_j := kahanMat_trailing_col_norm_sq hcs (n := k) (j := j) hrj
      have hdiag_sq : F.R11 r r ^ 2 = c ^ (2 * r.1) := by
        change kahanMat k c s r r ^ 2 = c ^ (2 * r.1)
        simp [kahanMat_apply, ← pow_mul, mul_comm r.1 2]
      change (∑ t ∈ Finset.univ.filter fun t : Fin k ↦ r.1 ≤ t.1, kahanMat k c s t j ^ 2) ≤
        F.R11 r r ^ 2
      rw [hsum_j, hdiag_sq]
    · let jfull : Fin n := tailEmb hk j'
      have hrj_full : r.1 ≤ jfull.1 := by simp only [jfull, tailEmb_apply]; omega
      have hsum_full := kahanMat_trailing_col_norm_sq hcs (n := n) (j := jfull) hrj_full
      have hdiag_sq : F.R11 r r ^ 2 = c ^ (2 * r.1) := by
        change kahanMat k c s r r ^ 2 = c ^ (2 * r.1)
        simp [kahanMat_apply, ← pow_mul, mul_comm r.1 2]
      rw [hdiag_sq, ← hsum_full]
      have heq_sum : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ r.1 ≤ t.1), K t jfull ^ 2) =
          (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ r.1 ≤ t.1), F.R12 t j' ^ 2) +
            (∑ i : Fin (min n n - k), F.R22 i j' ^ 2) := by
        let S := Finset.univ.filter (fun t : Fin n ↦ r.1 ≤ t.1)
        rw [← Finset.sum_filter_add_sum_filter_not S (fun t : Fin n ↦ t.1 < k)]
        congr 1
        · refine Finset.sum_bij (fun (t : Fin n) ht ↦
              (⟨t.1, (Finset.mem_filter.mp ht).2⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro t ht
            have htS := (Finset.mem_filter.mp ht).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htS).2⟩
          · intro a _ b _ hab
            exact Fin.ext (congrArg (Fin.val (n := k)) hab)
          · intro t ht
            have hrt := (Finset.mem_filter.mp ht).2
            exact ⟨⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt⟩, t.2⟩, rfl⟩
          · intro t _; rfl
        · refine Finset.sum_bij (fun (t : Fin n) ht ↦
              (⟨t.1 - k, by simp only [min_self]; have := (Finset.mem_filter.mp ht).2; omega⟩ :
                Fin (min n n - k))) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb hab
            have ha2 : ¬ a.1 < k := (Finset.mem_filter.mp ha).2
            have hb2 : ¬ b.1 < k := (Finset.mem_filter.mp hb).2
            have hv := congrArg (Fin.val (n := min n n - k)) hab
            exact Fin.ext (by dsimp at hv; omega)
          · intro i _
            have hi_k : k + i.1 < n := by simp only [min_self] at i; omega
            refine ⟨⟨k + i.1, hi_k⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩, Fin.ext (by simp)⟩
          · intro t ht
            have ht2 : ¬ t.1 < k := (Finset.mem_filter.mp ht).2
            have hteq : eTailMin ⟨t.1 - k, by
                simp only [min_self]; have := (Finset.mem_filter.mp ht).2; omega⟩ = t :=
              Fin.ext (by rw [heTailMin_val]; dsimp; omega)
            change K t jfull ^ 2 = K (eTailMin _) jfull ^ 2
            rw [hteq]
      exact heq_sum.ge
  exact ⟨F, rfl, rfl, hsel, hcpqr⟩

/-- Unpivoted (`rowPerm = 1`, `colPerm = 1`) partial LU factorization of `K_nᵀ * K_n` satisfies
`IsGECPPivot`, with step-`r` Schur complement equal to `K₂₂ᵀ * K₂₂` (`§7.1`). -/
theorem kahanMat_transpose_mul_partialLU {n k : ℕ} (hk : k ≤ n) {c s : ℝ} (hc : c ≠ 0)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    let A := (kahanMat n c s)ᵀ * kahanMat n c s
    ∃ G : PartialLU A k,
      G.rowPerm = 1 ∧ G.colPerm = 1 ∧ IsGECPPivot G := by
  intro A
  let K := kahanMat n c s
  have hprefix : ∀ (r : ℕ) (hr : r ≤ k),
      IsUnit (((1 : Equiv.Perm (Fin n)).permMatrix ℝ * A *
        (1 : Equiv.Perm (Fin n)).permMatrix ℝ).submatrix
        (headEmb (hr.trans hk)) (headEmb (hr.trans hk))).det := fun r hr ↦ by
    rw [Matrix.permMatrix_one, Matrix.one_mul, Matrix.mul_one]
    have hKsub : (A.submatrix (headEmb (hr.trans hk)) (headEmb (hr.trans hk))) =
        (kahanMat r c s)ᵀ * kahanMat r c s := by
      ext i j
      simp only [A, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      have hsub_zero : ∀ t : Fin n, r ≤ t.1 →
          K t (headEmb (hr.trans hk) i) * K t (headEmb (hr.trans hk) j) = 0 := fun t ht ↦ by
        have hi : ¬ t.1 < (headEmb (hr.trans hk) i).1 := by simp [headEmb_apply]; omega
        have hi2 : t.1 ≠ (headEmb (hr.trans hk) i).1 := by simp [headEmb_apply]; omega
        have hK0 : K t (headEmb (hr.trans hk) i) = 0 := by
          simp only [K, kahanMat_apply, hi, hi2, ↓reduceIte]
        rw [hK0, zero_mul]
      have hrn : r ≤ n := hr.trans hk
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (headEmb hrn)) (Finset.subset_univ _)]
      · rw [Finset.sum_image fun a _ b _ hab ↦ (headEmb hrn).injective hab]
        refine Finset.sum_congr rfl fun t _ ↦ rfl
      · intro t _ ht
        have hge : r ≤ t.1 := by
          by_contra hlt
          exact ht (Finset.mem_image.mpr ⟨⟨t.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
        exact hsub_zero t hge
    rw [hKsub, Matrix.det_mul, Matrix.det_transpose, ← sq]
    exact (kahanMat_isUnit_det (n := r) hc s).pow 2
  let G : PartialLU A k := ⟨hk, hk, 1, 1, hprefix k le_rfl⟩
  refine ⟨G, rfl, rfl, ⟨fun r hr ↦ by
      simpa [G, PartialLU.permuted_def, Matrix.permMatrix_one] using hprefix r hr,
    fun r hr a b ↦ ?_⟩⟩
  let hrn : r ≤ n := hr.le.trans hk
  have hr_lt : r < n := lt_of_lt_of_le hr hk
  let Gr : PartialLU A r := ⟨hrn, hrn, 1, 1, hprefix r hr.le⟩
  have hGr_perm : Gr.permuted = A := by
    rw [PartialLU.permuted_def, Matrix.permMatrix_one, Matrix.one_mul, Matrix.mul_one]
  let K11 : Matrix (Fin r) (Fin r) ℝ := kahanMat r c s
  let K12 : Matrix (Fin r) (Fin (n - r)) ℝ := K.submatrix (headEmb hrn) (tailEmb hrn)
  let K22 : Matrix (Fin (n - r)) (Fin (n - r)) ℝ := K.submatrix (tailEmb hrn) (tailEmb hrn)
  have hK11_unit : IsUnit K11.det := kahanMat_isUnit_det hc s
  have hK21_zero : ∀ (t : Fin (n - r)) (i : Fin r), K (tailEmb hrn t) (headEmb hrn i) = 0 :=
    fun t i ↦ by
      have h1 : ¬ (tailEmb hrn t).1 < (headEmb hrn i).1 := by
        simp [tailEmb_apply, headEmb_apply]; omega
      have h2 : (tailEmb hrn t).1 ≠ (headEmb hrn i).1 := by
        simp [tailEmb_apply, headEmb_apply]; omega
      simp only [K, kahanMat_apply, h1, h2, ↓reduceIte]
  have hsum_split : ∀ (f : Fin n → ℝ), (∑ t : Fin n, f t) =
      (∑ t1 : Fin r, f (headEmb hrn t1)) + (∑ t2 : Fin (n - r), f (tailEmb hrn t2)) := by
    intro f
    rw [← (splitEquiv hrn).symm.sum_comp f, Fintype.sum_sum_type]
    simp only [splitEquiv_symm_inl, splitEquiv_symm_inr]
  have hA11 : Gr.A11 = K11ᵀ * K11 := by
    ext i j
    rw [PartialLU.A11_def, hGr_perm, Matrix.submatrix_apply]
    change (Kᵀ * K) (headEmb hrn i) (headEmb hrn j) = (K11ᵀ * K11) i j
    rw [Matrix.mul_apply, hsum_split]
    have hzero : (∑ t2 : Fin (n - r), Kᵀ (headEmb hrn i) (tailEmb hrn t2) *
        K (tailEmb hrn t2) (headEmb hrn j)) = 0 :=
      Finset.sum_eq_zero fun t2 _ ↦ by rw [hK21_zero t2 j, mul_zero]
    rw [hzero, add_zero, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t1 _ ↦ rfl
  have hA12 : Gr.A12 = K11ᵀ * K12 := by
    ext i j
    rw [PartialLU.A12_def, hGr_perm, Matrix.submatrix_apply]
    change (Kᵀ * K) (headEmb hrn i) (tailEmb hrn j) = (K11ᵀ * K12) i j
    rw [Matrix.mul_apply, hsum_split]
    have hzero : (∑ t2 : Fin (n - r), Kᵀ (headEmb hrn i) (tailEmb hrn t2) *
        K (tailEmb hrn t2) (tailEmb hrn j)) = 0 :=
      Finset.sum_eq_zero fun t2 _ ↦ by
        rw [Matrix.transpose_apply, hK21_zero t2 i, zero_mul]
    rw [hzero, add_zero, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t1 _ ↦ rfl
  have hA21 : Gr.A21 = K12ᵀ * K11 := by
    ext i j
    rw [PartialLU.A21_def, hGr_perm, Matrix.submatrix_apply]
    change (Kᵀ * K) (tailEmb hrn i) (headEmb hrn j) = (K12ᵀ * K11) i j
    rw [Matrix.mul_apply, hsum_split]
    have hzero : (∑ t2 : Fin (n - r), Kᵀ (tailEmb hrn i) (tailEmb hrn t2) *
        K (tailEmb hrn t2) (headEmb hrn j)) = 0 :=
      Finset.sum_eq_zero fun t2 _ ↦ by rw [hK21_zero t2 j, mul_zero]
    rw [hzero, add_zero, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t1 _ ↦ rfl
  have hA22 : Gr.A22 = K12ᵀ * K12 + K22ᵀ * K22 := by
    ext i j
    rw [PartialLU.A22_def, hGr_perm, Matrix.submatrix_apply, Matrix.add_apply]
    change (Kᵀ * K) (tailEmb hrn i) (tailEmb hrn j) = (K12ᵀ * K12) i j + (K22ᵀ * K22) i j
    rw [Matrix.mul_apply, hsum_split, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  have hschur : Gr.schur = K22ᵀ * K22 := by
    rw [PartialLU.schur_def, hA22, hA21, hA11, hA12]
    have hinv : (K11ᵀ * K11)⁻¹ = K11⁻¹ * (K11ᵀ)⁻¹ := Matrix.mul_inv_rev K11ᵀ K11
    have hmid : (K12ᵀ * K11) * (K11ᵀ * K11)⁻¹ * (K11ᵀ * K12) = K12ᵀ * K12 := by
      rw [hinv]
      calc (K12ᵀ * K11) * (K11⁻¹ * (K11ᵀ)⁻¹) * (K11ᵀ * K12)
          = K12ᵀ * (K11 * K11⁻¹) * ((K11ᵀ)⁻¹ * K11ᵀ) * K12 := by simp only [Matrix.mul_assoc]
        _ = K12ᵀ * K12 := by
            rw [Matrix.mul_nonsing_inv K11 hK11_unit,
              Matrix.nonsing_inv_mul K11ᵀ (by simpa [Matrix.det_transpose] using hK11_unit),
              Matrix.mul_one, Matrix.mul_one]
    rw [hmid, add_sub_cancel_left]
  change |Gr.schur a b| ≤ |Gr.schur ⟨0, _⟩ ⟨0, _⟩|
  rw [hschur]
  have hcol_norm : ∀ x : Fin (n - r), (∑ t2 : Fin (n - r), K22 t2 x ^ 2) = c ^ (2 * r) := by
    intro x
    have hfull := kahanMat_trailing_col_norm_sq hcs (n := n) (r := r) (j := tailEmb hrn x)
      (by simp [tailEmb_apply])
    rw [← hfull]
    refine Finset.sum_bij (fun (t2 : Fin (n - r)) _ ↦ tailEmb hrn t2) ?_ ?_ ?_ ?_
    · intro t2 _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [tailEmb_apply]⟩
    · intro u _ v _ huv; exact (tailEmb hrn).injective huv
    · intro y hy
      have hry := (Finset.mem_filter.mp hy).2
      exact ⟨⟨y.1 - r, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [tailEmb_apply]; omega)⟩
    · intro _ _; rfl
  have h00 : (K22ᵀ * K22) ⟨0, Nat.sub_pos_of_lt hr_lt⟩ ⟨0, Nat.sub_pos_of_lt hr_lt⟩ =
      c ^ (2 * r) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, ← sq]
    exact hcol_norm _
  have hpow_nn : 0 ≤ c ^ (2 * r) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg c) r
  have hcs_sq : |(K22ᵀ * K22) a b| ^ 2 ≤ (c ^ (2 * r)) ^ 2 := by
    rw [sq_abs, Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t2 ↦ K22 t2 a)
      (fun t2 ↦ K22 t2 b)).trans_eq ?_
    rw [hcol_norm a, hcol_norm b, sq]
  rw [h00, abs_of_nonneg hpow_nn]
  exact (sq_le_sq₀ (abs_nonneg _) hpow_nn).mp hcs_sq

private def kahanShiftedBlock (m : ℕ) (c s : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i.1 ≤ j.1 then -(c ^ i.1 * s)
    else if i.1 = j.1 + 1 then c ^ i.1
    else 0

private lemma kahanShiftedBlock_det_step (m : ℕ) (c s : ℝ) :
    (kahanShiftedBlock (m + 2) c s).det =
      -(c ^ (m + 1) * (1 + s)) * (kahanShiftedBlock (m + 1) c s).det := by
  let jlast : Fin (m + 2) := Fin.last (m + 1)
  let jprev : Fin (m + 2) := ⟨m, by omega⟩
  have hjne : jlast ≠ jprev := fun h ↦ by
    have := congrArg Fin.val h; simp [jlast, jprev] at this
  have hdet1 : (kahanShiftedBlock (m + 2) c s).det =
      ((kahanShiftedBlock (m + 2) c s).updateCol jlast fun k ↦
        kahanShiftedBlock (m + 2) c s k jlast +
          (-1 : ℝ) • kahanShiftedBlock (m + 2) c s k jprev).det :=
    (Matrix.det_updateCol_add_smul_self (kahanShiftedBlock (m + 2) c s) hjne (-1 : ℝ)).symm
  have hcol_eq : (fun k : Fin (m + 2) ↦
      kahanShiftedBlock (m + 2) c s k jlast +
        (-1 : ℝ) • kahanShiftedBlock (m + 2) c s k jprev) =
      (-(c ^ (m + 1) * (1 + s))) • Pi.single jlast (1 : ℝ) := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, kahanShiftedBlock, Matrix.of_apply]
    by_cases hk : k = jlast
    · have hl : jlast.1 = m + 1 := by simp [jlast]
      have hp : jprev.1 = m := by simp [jprev]
      simp only [hk, ↓reduceIte, mul_one, hl, hp]
      split_ifs <;> try omega
      ring
    · have hk_lt : k.1 ≤ m := by
        have hv : k.1 ≠ m + 1 := fun h ↦ hk (Fin.ext h)
        omega
      have h1 : k.1 ≤ jlast.1 := by simp [jlast]; omega
      have h2 : k.1 ≤ jprev.1 := by dsimp only [jprev]; exact hk_lt
      simp only [hk, h1, h2, ↓reduceIte, mul_zero]
      ring
  rw [hdet1, hcol_eq, Matrix.det_updateCol_smul]
  congr 1
  change ((kahanShiftedBlock (m + 2) c s).updateCol (Fin.last (m + 1))
    (Pi.single (Fin.last (m + 1)) 1)).det = (kahanShiftedBlock (m + 1) c s).det
  rw [Matrix.det_updateCol_last_single]
  congr 1

private lemma abs_kahanShiftedBlock_det (c s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    ∀ m : ℕ, |(kahanShiftedBlock (m + 1) c s).det| =
      s * (1 + s) ^ m * (∏ j : Fin (m + 1), c ^ j.1)
  | 0 => by
    have h1 : (kahanShiftedBlock 1 c s).det = -s := by
      rw [Matrix.det_fin_one]; simp [kahanShiftedBlock]
    rw [h1, abs_neg, abs_of_nonneg hs]
    simp
  | m + 1 => by
    rw [kahanShiftedBlock_det_step m c s, abs_mul, abs_kahanShiftedBlock_det c s hc hs m]
    have hfac : |-(c ^ (m + 1) * (1 + s))| = c ^ (m + 1) * (1 + s) := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
    have hprod : ∏ j : Fin (m + 2), c ^ j.1 = (∏ j : Fin (m + 1), c ^ j.1) * c ^ (m + 1) := by
      rw [Fin.prod_univ_castSucc]
      simp
    rw [hfac, hprod, pow_succ]
    ring

private lemma abs_kahanShiftedBlock_det_sub_one {n : ℕ} (hn : 2 ≤ n) (c s : ℝ)
    (hc : 0 ≤ c) (hs : 0 ≤ s) :
    |(kahanShiftedBlock (n - 1) c s).det| =
      s * (1 + s) ^ (n - 2) * (∏ j : Fin (n - 1), c ^ j.1) := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst hm
  simpa using abs_kahanShiftedBlock_det c s hc hs m

private def shiftOneEmb (n : ℕ) : Fin (n - 1) ↪ Fin n :=
  ⟨fun j ↦ ⟨j.1 + 1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma shiftOneEmb_apply (n : ℕ) (j : Fin (n - 1)) : (shiftOneEmb n j).1 = j.1 + 1 := rfl

private lemma matrixVolume_kahanMat_headEmb {n : ℕ} {c s : ℝ} (hc : 0 < c) :
    Matrix.matrixVolume ((kahanMat n c s).submatrix id (headEmb (Nat.sub_le n 1))) =
      ∏ j : Fin (n - 1), c ^ j.1 := by
  let K := kahanMat n c s
  let hk : n - 1 ≤ n := Nat.sub_le n 1
  let B0 := K.submatrix id (headEmb hk)
  have hsq : Matrix.matrixVolume B0 ^ 2 = (∏ j : Fin (n - 1), c ^ j.1) ^ 2 := by
    rw [Matrix.matrixVolume_sq_eq_det_transpose_mul_self hk]
    have hgram : B0ᵀ * B0 = (kahanMat (n - 1) c s)ᵀ * kahanMat (n - 1) c s := by
      ext a b
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have hzero : ∀ t : Fin n, n - 1 ≤ t.1 → B0 t a * B0 t b = 0 := fun t ht ↦ by
        have h1 : ¬ t.1 < (headEmb hk a).1 := by simp [headEmb_apply]; omega
        have h2 : t.1 ≠ (headEmb hk a).1 := by simp [headEmb_apply]; omega
        have hB0 : B0 t a = 0 := by
          simp only [B0, Matrix.submatrix_apply, id_eq, K, kahanMat_apply, h1, h2, ↓reduceIte]
        rw [hB0, zero_mul]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (headEmb hk)) (Finset.subset_univ _)]
      · rw [Finset.sum_image fun u _ v _ huv ↦ (headEmb hk).injective huv]
        refine Finset.sum_congr rfl fun t _ ↦ rfl
      · intro t _ ht
        have hge : n - 1 ≤ t.1 := by
          by_contra hlt
          exact ht (Finset.mem_image.mpr ⟨⟨t.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
        exact hzero t hge
    rw [hgram, Matrix.det_mul, Matrix.det_transpose, kahanMat_det, ← sq]
  exact (sq_eq_sq₀ (Matrix.matrixVolume_nonneg B0)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hc.le _)).mp hsq

/-- **Kahan CPQR / QR column-swap volume ratio (`§7.2`, `eq:BoundonFB`)**: for `2 ≤ n`,
`c² + s² = 1`, `c, s > 0`, replacing column `0` by column `n - 1` in `K_n[:, 0..n-1)` increases
the volume by at least `s * (1 + s)^(n - 2)`. -/
theorem kahanMat_cpqr_volume_ratio_ge {n : ℕ} (hn : 2 ≤ n) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (_hcs : c ^ 2 + s ^ 2 = 1) :
    let K := kahanMat n c s
    let hk : n - 1 ≤ n := Nat.sub_le n 1
    let B0 := K.submatrix id (headEmb hk)
    let B1 := K.submatrix id fun j : Fin (n - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin n)
    s * (1 + s) ^ (n - 2) * Matrix.matrixVolume B0 ≤ Matrix.matrixVolume B1 := by
  intro K hk B0 B1
  have hB0_vol : Matrix.matrixVolume B0 = ∏ j : Fin (n - 1), c ^ j.1 :=
    matrixVolume_kahanMat_headEmb hc
  have hsub_B1 : B1.submatrix (headEmb hk) id = kahanShiftedBlock (n - 1) c s := by
    ext i j
    simp only [B1, K, Matrix.submatrix_apply, id_eq, headEmb_apply, Fin.val_castLE,
      kahanMat_apply, kahanShiftedBlock, Matrix.of_apply, Nat.lt_succ_iff]
  have hdet_B1_sub : Matrix.matrixVolume (B1.submatrix (headEmb hk) id) =
      s * (1 + s) ^ (n - 2) * (∏ j : Fin (n - 1), c ^ j.1) := by
    rw [hsub_B1, Matrix.matrixVolume_eq_abs_det]
    exact abs_kahanShiftedBlock_det_sub_one hn c s hc.le hs.le
  have hB1_ge := Matrix.matrixVolume_submatrix_le B1 (headEmb hk).injective Function.injective_id
  have hprod_B1 : ∏ j : Fin (min (n - 1) (n - 1)), Matrix.matrixSingularValue B1 j.1 =
      Matrix.matrixVolume B1 := by
    have hmin : min n (n - 1) = min (n - 1) (n - 1) := by omega
    rw [Matrix.matrixVolume_def, ← (finCongr hmin).prod_comp]
    exact Finset.prod_congr rfl fun _ _ ↦ rfl
  rw [hB0_vol, ← hdet_B1_sub]
  exact hB1_ge.trans_eq hprod_B1

/-- **Exponential growth of `pivotVolumeMetric` for CPQR on `K_n` (`§7.2`)**: for `2 ≤ n`,
the first `n - 1` columns of `K_n` satisfy `s * (1 + s)^(n - 2) ≤ pivotVolumeMetric K_n u_qr`. -/
theorem kahanMat_cpqr_metric_ge {n : ℕ} (hn : 2 ≤ n) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    let K := kahanMat n c s
    let hk : n - 1 ≤ n := Nat.sub_le n 1
    let u0 : SubmatrixNode n n n (n - 1) :=
      nodeOfEmb (Function.Embedding.refl (Fin n)) (headEmb hk)
    s * (1 + s) ^ (n - 2) ≤ pivotVolumeMetric K u0 := by
  intro K hk u0
  let e1 : Fin (n - 1) ↪ Fin n := shiftOneEmb n
  let u1 : SubmatrixNode n n n (n - 1) := nodeOfEmb (Function.Embedding.refl (Fin n)) e1
  have hadj : (volumeSubmatrixGraph n n n (n - 1)).Adj u0 u1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      let z0 : Fin n := ⟨0, by omega⟩
      have hcol := congrArg (fun u : SubmatrixNode n n n (n - 1) ↦ z0 ∈ u.2.1) h
      have h0 : z0 ∈ u0.2.1 :=
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      have hn0 : z0 ∉ u1.2.1 := by
        simp only [u1, nodeOfEmb_snd_val, Finset.mem_image, Finset.mem_univ, true_and, e1]
        rintro ⟨a, ha⟩
        have hv := (congrArg Fin.val ha).symm.trans (shiftOneEmb_apply n a)
        dsimp [z0] at hv
        omega
      exact hn0 (hcol ▸ h0)
    · have hr : u1.1.1 \ u0.1.1 = ∅ := by simp [u0, u1, nodeOfEmb_fst_val]
      rw [hr, Finset.card_empty]; exact Nat.zero_le 1
    · have hsub : u1.2.1 \ u0.2.1 ⊆ {⟨n - 1, by omega⟩} := by
        intro x hx
        have hx1 := (Finset.mem_sdiff.mp hx).1
        have hx2 := (Finset.mem_sdiff.mp hx).2
        simp only [u1, nodeOfEmb_snd_val, Finset.mem_image, Finset.mem_univ, true_and, e1] at hx1
        rcases hx1 with ⟨a, hx_eq⟩
        have hx_val : x.1 = a.1 + 1 := (congrArg Fin.val hx_eq).symm.trans (shiftOneEmb_apply n a)
        by_cases ha : a.1 + 1 < n - 1
        · exfalso; apply hx2
          simp only [u0, nodeOfEmb_snd_val, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨a.1 + 1, ha⟩, Fin.ext hx_val.symm⟩
        · exact Finset.mem_singleton.mpr (Fin.ext (by simp [hx_val]; omega))
      exact (Finset.card_le_card hsub).trans (by simp)
  have hratio := kahanMat_cpqr_volume_ratio_ge hn hc hs hcs
  dsimp only at hratio
  have hvol0 : Matrix.matrixVolume (submatrixOf K u0) =
      Matrix.matrixVolume (K.submatrix id (headEmb hk)) := by
    rw [matrixVolume_submatrixOf_nodeOfEmb]; rfl
  have hvol1 : Matrix.matrixVolume (submatrixOf K u1) =
      Matrix.matrixVolume (K.submatrix id e1) := by
    rw [matrixVolume_submatrixOf_nodeOfEmb]; rfl
  have hB1_eq : (K.submatrix id fun j : Fin (n - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin n)) =
      K.submatrix id e1 := rfl
  have hpos0 : 0 < Matrix.matrixVolume (submatrixOf K u0) := by
    rw [hvol0, matrixVolume_kahanMat_headEmb hc]
    exact Finset.prod_pos fun _ _ ↦ pow_pos hc _
  rw [← hvol0, hB1_eq, ← hvol1] at hratio
  exact ((le_div_iff₀ hpos0).mpr hratio).trans (le_pivotVolumeMetric_of_adj K hadj)

/-- **Exponential growth of `pivotVolumeMetric` for GECP on `K_nᵀ K_n` (`eq:BoundonFB`, `§7.1`)**:
for `2 ≤ n`, the principal `(n - 1) × (n - 1)` submatrix of `K_nᵀ K_n` satisfies
`s² (1 + s)^(2(n - 2)) ≤ pivotVolumeMetric (K_nᵀ * K_n) u_ge`. -/
theorem kahanMat_gecp_metric_ge {n : ℕ} (hn : 2 ≤ n) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    let K := kahanMat n c s
    let A := Kᵀ * K
    let hk : n - 1 ≤ n := Nat.sub_le n 1
    let u0 : SubmatrixNode n n (n - 1) (n - 1) := nodeOfEmb (headEmb hk) (headEmb hk)
    s ^ 2 * (1 + s) ^ (2 * (n - 2)) ≤ pivotVolumeMetric A u0 := by
  intro K A hk u0
  let e1 : Fin (n - 1) ↪ Fin n := shiftOneEmb n
  let u1 : SubmatrixNode n n (n - 1) (n - 1) := nodeOfEmb e1 e1
  have hcol_sdiff : (u1.2.1 \ u0.2.1).card ≤ 1 := by
    have hsub : u1.2.1 \ u0.2.1 ⊆ {⟨n - 1, by omega⟩} := by
      intro x hx
      have hx1 := (Finset.mem_sdiff.mp hx).1
      have hx2 := (Finset.mem_sdiff.mp hx).2
      simp only [u1, nodeOfEmb_snd_val, Finset.mem_image, Finset.mem_univ, true_and, e1] at hx1
      rcases hx1 with ⟨a, hx_eq⟩
      have hx_val : x.1 = a.1 + 1 := (congrArg Fin.val hx_eq).symm.trans (shiftOneEmb_apply n a)
      by_cases ha : a.1 + 1 < n - 1
      · exfalso; apply hx2
        simp only [u0, nodeOfEmb_snd_val, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨a.1 + 1, ha⟩, Fin.ext hx_val.symm⟩
      · exact Finset.mem_singleton.mpr (Fin.ext (by simp [hx_val]; omega))
    exact (Finset.card_le_card hsub).trans (by simp)
  have hadj : (volumeSubmatrixGraph n n (n - 1) (n - 1)).Adj u0 u1 := by
    refine ⟨?_, hcol_sdiff, hcol_sdiff⟩
    intro h
    let z0 : Fin n := ⟨0, by omega⟩
    have hcol := congrArg (fun u : SubmatrixNode n n (n - 1) (n - 1) ↦ z0 ∈ u.2.1) h
    have h0 : z0 ∈ u0.2.1 :=
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hn0 : z0 ∉ u1.2.1 := by
      simp only [u1, nodeOfEmb_snd_val, Finset.mem_image, Finset.mem_univ, true_and, e1]
      rintro ⟨a, ha⟩
      have hv := (congrArg Fin.val ha).symm.trans (shiftOneEmb_apply n a)
      dsimp [z0] at hv
      omega
    exact hn0 (hcol ▸ h0)
  let B0 := K.submatrix id (headEmb hk)
  let B1 := K.submatrix id e1
  have hB1_eq : (K.submatrix id fun j : Fin (n - 1) ↦ (⟨j.1 + 1, by omega⟩ : Fin n)) = B1 := rfl
  have hsub0 : A.submatrix (headEmb hk) (headEmb hk) = B0ᵀ * B0 := by
    ext i j; simp [A, B0, Matrix.mul_apply]
  have hsub1 : A.submatrix e1 e1 = B1ᵀ * B1 := by
    ext i j; simp [A, B1, Matrix.mul_apply]
  have hvol0 : Matrix.matrixVolume (submatrixOf A u0) = Matrix.matrixVolume B0 ^ 2 := by
    rw [matrixVolume_submatrixOf_nodeOfEmb, hsub0, Matrix.matrixVolume_transpose_mul_self hk]
  have hvol1 : Matrix.matrixVolume (submatrixOf A u1) = Matrix.matrixVolume B1 ^ 2 := by
    rw [matrixVolume_submatrixOf_nodeOfEmb, hsub1, Matrix.matrixVolume_transpose_mul_self hk]
  have hratio := kahanMat_cpqr_volume_ratio_ge hn hc hs hcs
  dsimp only at hratio
  rw [hB1_eq] at hratio
  have hpos0_B : 0 < Matrix.matrixVolume B0 := by
    rw [show Matrix.matrixVolume B0 = ∏ j : Fin (n - 1), c ^ j.1 from
      matrixVolume_kahanMat_headEmb hc]
    exact Finset.prod_pos fun _ _ ↦ pow_pos hc _
  have hpos0 : 0 < Matrix.matrixVolume (submatrixOf A u0) := by
    rw [hvol0]; exact sq_pos_of_pos hpos0_B
  have hratio_sq : s ^ 2 * (1 + s) ^ (2 * (n - 2)) * Matrix.matrixVolume B0 ^ 2 ≤
      Matrix.matrixVolume B1 ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hratio 2
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm (n - 2) 2] at hsq
    exact hsq
  rw [← hvol0, ← hvol1] at hratio_sq
  exact ((le_div_iff₀ hpos0).mpr hratio_sq).trans (le_pivotVolumeMetric_of_adj A hadj)

/-- **Singular-value interlacing for `(n - 1)`-step partial QR (`§7.2` Remark)**: for `2 ≤ n` and
any `F : PartialQR A (n - 1)`, `σ_{n-1}(A) ≤ σ_{n-2}(F.R11) ≤ σ_{n-2}(A)`. -/
theorem partialQR_singularValue_interlace_last {m n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A (n - 1)) :
    Matrix.matrixSingularValue A (n - 1) ≤ Matrix.matrixSingularValue F.R11 (n - 2) ∧
      Matrix.matrixSingularValue F.R11 (n - 2) ≤ Matrix.matrixSingularValue A (n - 2) := by
  have hR11_sel : Matrix.matrixSingularValue F.R11 (n - 2) =
      Matrix.matrixSingularValue F.selectedCols (n - 2) := by
    rw [F.selectedCols_eq, matrixSingularValue_isUnitaryCols_mul F.hQ1]
  have hperm : Matrix.matrixSingularValue (A * F.colPerm.permMatrix ℝ) (n - 1) =
      Matrix.matrixSingularValue A (n - 1) :=
    Matrix.matrixSingularValue_mul_orthogonal A (permMatrix_mem_orthogonalGroup F.colPerm) (n - 1)
  have hperm2 : Matrix.matrixSingularValue (A * F.colPerm.permMatrix ℝ) (n - 2) =
      Matrix.matrixSingularValue A (n - 2) :=
    Matrix.matrixSingularValue_mul_orthogonal A (permMatrix_mem_orthogonalGroup F.colPerm) (n - 2)
  constructor
  · let AP' : Matrix (Fin m) (Fin ((n - 1) + 1)) ℝ :=
      (A * F.colPerm.permMatrix ℝ).submatrix id (finCongr (by omega : (n - 1) + 1 = n))
    have hAP'_sv : Matrix.matrixSingularValue AP' (n - 1) =
        Matrix.matrixSingularValue (A * F.colPerm.permMatrix ℝ) (n - 1) := by
      have hsub2 : A * F.colPerm.permMatrix ℝ =
          AP'.submatrix id (finCongr (by omega : (n - 1) + 1 = n)).symm := by
        ext i j; simp [AP']
      refine le_antisymm ?_ ?_
      · exact Matrix.matrixSingularValue_submatrix_le _ Function.injective_id
          (finCongr _).injective _
      · conv_lhs => rw [hsub2]
        exact Matrix.matrixSingularValue_submatrix_le AP' Function.injective_id
          (finCongr _).symm.injective _
    have hdrop := Matrix.matrixSingularValue_succ_le_submatrix_dropCol AP' (Fin.last (n - 1))
      (n - 2)
    have hsub_eq : AP'.submatrix id (Fin.last (n - 1)).succAbove = F.selectedCols := by
      ext i j
      simp only [AP', PartialQR.selectedCols_def, Matrix.submatrix_apply, id_eq, headEmb_apply,
        finCongr_apply, Fin.succAbove_last]
      rfl
    have hn1 : (n - 2) + 1 = n - 1 := by omega
    rw [hn1, hAP'_sv, hperm, hsub_eq, ← hR11_sel] at hdrop
    exact hdrop
  · rw [hR11_sel, ← hperm2, PartialQR.selectedCols_def]
    exact Matrix.matrixSingularValue_submatrix_le _ Function.injective_id
      (headEmb F.hk_n).injective _

/-- Specialization of `partialQR_singularValue_interlace_last` to unpivoted CPQR on `K_n`
(`§7.2` Remark). -/
theorem kahanMat_singularValue_interlace_remark {n : ℕ} (hn : 2 ≤ n) {c s : ℝ} (hc : c ≠ 0)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ F : PartialQR (kahanMat n c s) (n - 1),
      F.colPerm = 1 ∧ IsCPQRPivot F ∧
      Matrix.matrixSingularValue (kahanMat n c s) (n - 1) ≤
        Matrix.matrixSingularValue F.R11 (n - 2) ∧
      Matrix.matrixSingularValue F.R11 (n - 2) ≤
        Matrix.matrixSingularValue (kahanMat n c s) (n - 2) := by
  obtain ⟨F, hperm, _, _, hC⟩ := kahanMat_partialQR (Nat.sub_le n 1) hc hcs
  obtain ⟨h1, h2⟩ := partialQR_singularValue_interlace_last hn F
  exact ⟨F, hperm, hC, h1, h2⟩

end KahanMatrix

end Papers.arxiv_2405_04330
