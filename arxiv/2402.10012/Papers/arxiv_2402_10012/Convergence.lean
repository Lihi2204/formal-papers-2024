/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanoya Chakraborty, Arijit Ghosh, Soumi
   Nandi, "A geometric proof of the infinite $(p, q)$-theorem for hyperplane piercing",
   arXiv:2402.10012, https://arxiv.org/abs/2402.10012, DOI:
   https://doi.org/10.1556/012.2026.04357. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10012.Defs

/-!
# The Convergence-Ray Dichotomy (`arXiv:2402.10012`)

Formalization of the convergence-ray dichotomy for hyperplane collections of compact connected sets
in `ℝ^d`, together with its tail-collection generalization used in the inductive construction of
$(d-1)$-independent sequences.

## Main declarations

- `tail_convergence_line`: tail-collection convergence-ray dichotomy.
- `convergence_line`: convergence-ray dichotomy for hyperplane collections.

## Source correspondence

- `hyperplane_proof.tex` (`\label{cl:convergence_line}`,
  lines 83–114): `tail_convergence_line`, `convergence_line`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_10012

open EuclideanGeometry
open scoped InnerProductSpace

section ConvergenceLine

/-- Closed polyhedral pyramid cone `closedPyramid p b δ` centered at `p` along `b ⟨0, hd⟩`
with slope width `δ > 0`, defined using an orthonormal basis `b` of `EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def closedPyramid {d : ℕ} (hd : 0 < d) (p : EuclideanSpace ℝ (Fin d))
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 ≤ ⟪b ⟨0, hd⟩, x - p⟫_ℝ ∧
    ∀ i : Fin d, i ≠ ⟨0, hd⟩ → |⟪b i, x - p⟫_ℝ| ≤ δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ}

/-- Open polyhedral pyramid cone `openPyramid p b δ` (without boundary hyperplanes). -/
private noncomputable def openPyramid {d : ℕ} (hd : 0 < d) (p : EuclideanSpace ℝ (Fin d))
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | 0 < ⟪b ⟨0, hd⟩, x - p⟫_ℝ ∧
    ∀ i : Fin d, i ≠ ⟨0, hd⟩ → |⟪b i, x - p⟫_ℝ| < δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ}

private lemma exists_orthonormalBasis_first {d : ℕ} (hd : 0 < d)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) :
    ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)), b ⟨0, hd⟩ = w := by
  have horth_dim : Module.finrank ℝ (Submodule.span ℝ ({w} : Set _))ᗮ = d - 1 := by
    have hsum :=
      (Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin d)))).finrank_add_finrank_orthogonal
    have hsp : Module.finrank ℝ (Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin d)))) = 1 := by
      rw [finrank_span_singleton]
      exact norm_ne_zero_iff.mp (by rw [hw]; norm_num)
    rw [hsp, finrank_euclideanSpace_fin] at hsum
    omega
  let b_orth := (stdOrthonormalBasis ℝ (Submodule.span ℝ ({w} : Set _))ᗮ).reindex
    (finCongr horth_dim)
  let U : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    if h : i.1 = 0 then w else (b_orth ⟨i.1 - 1, by omega⟩ : EuclideanSpace ℝ (Fin d))
  have hU : Orthonormal ℝ U := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      simp [U, hj, hij, hw]
    · have hij : i ≠ j := fun h ↦ hj (by rw [← h, hi])
      simp only [U, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem := (b_orth ⟨j.1 - 1, by omega⟩).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
      exact hmem
    · have hij : i ≠ j := fun h ↦ hi (by rw [h, hj])
      simp only [U, hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      have hmem := (b_orth ⟨i.1 - 1, by omega⟩).2
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hmem
      exact hmem
    · simp only [U, hi, hj, ↓reduceDIte]
      have hbo := (orthonormal_iff_ite.mp b_orth.orthonormal) ⟨i.1 - 1, by omega⟩
        ⟨j.1 - 1, by omega⟩
      have hfin : ((⟨i.1 - 1, by omega⟩ : Fin (d - 1)) = ⟨j.1 - 1, by omega⟩) ↔ i = j := by
        simp [Fin.ext_iff]; omega
      simpa [hfin] using hbo
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range U) := by
    have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range U)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
      rw [finrank_span_eq_card hU.linearIndependent, Fintype.card_fin, finrank_euclideanSpace_fin]
    exact (Submodule.eq_top_of_finrank_eq hcard).symm.le
  refine ⟨OrthonormalBasis.mk hU htop, ?_⟩
  rw [OrthonormalBasis.coe_mk]
  simp [U]

private lemma isOpen_openPyramid {d : ℕ} (hd : 0 < d) (p : EuclideanSpace ℝ (Fin d))
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    IsOpen (openPyramid hd p b δ) := by
  have h0 : IsOpen {x : EuclideanSpace ℝ (Fin d) | 0 < ⟪b ⟨0, hd⟩, x - p⟫_ℝ} :=
    isOpen_lt continuous_const (by fun_prop)
  have hi : ∀ i : Fin d, i ≠ ⟨0, hd⟩ →
      IsOpen {x : EuclideanSpace ℝ (Fin d) | |⟪b i, x - p⟫_ℝ| < δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ} :=
    fun i _ ↦ isOpen_lt (by fun_prop) (by fun_prop)
  have heq : openPyramid hd p b δ =
      {x | 0 < ⟪b ⟨0, hd⟩, x - p⟫_ℝ} ∩
        ⋂ i : {i : Fin d // i ≠ ⟨0, hd⟩}, {x | |⟪b i.1, x - p⟫_ℝ| < δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ} := by
    ext x
    simp [openPyramid]
  rw [heq]
  exact h0.inter (isOpen_iInter_of_finite fun i ↦ hi i.1 i.2)

private lemma isConnected_inter_openPyramid_of_disjoint_boundary {d : ℕ} (hd : 0 < d)
    (p : EuclideanSpace ℝ (Fin d)) (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {δ : ℝ} {B : Set (EuclideanSpace ℝ (Fin d))} (hB : IsConnected B)
    (hdisj0 : Disjoint B {x | ⟪b ⟨0, hd⟩, x - p⟫_ℝ = 0})
    (hdisjPlus : ∀ i : Fin d, i ≠ ⟨0, hd⟩ →
      Disjoint B {x | ⟪b i - δ • b ⟨0, hd⟩, x - p⟫_ℝ = 0})
    (hdisjMinus : ∀ i : Fin d, i ≠ ⟨0, hd⟩ →
      Disjoint B {x | ⟪b i + δ • b ⟨0, hd⟩, x - p⟫_ℝ = 0})
    (hne : (B ∩ openPyramid hd p b δ).Nonempty) :
    B ⊆ openPyramid hd p b δ := by
  obtain ⟨x₀, hx₀B, hx₀P⟩ := hne
  intro x hxB
  have h0_eq : {y : EuclideanSpace ℝ (Fin d) | ⟪b ⟨0, hd⟩, y - p⟫_ℝ = 0} =
      {y : EuclideanSpace ℝ (Fin d) | ⟪b ⟨0, hd⟩, y⟫_ℝ = ⟪b ⟨0, hd⟩, p⟫_ℝ} := by
    ext y; simp [inner_sub_right, sub_eq_zero]
  have h0_disj : Disjoint B {y | ⟪b ⟨0, hd⟩, y⟫_ℝ = ⟪b ⟨0, hd⟩, p⟫_ℝ} := by
    rwa [← h0_eq]
  have hx0_pos : 0 < ⟪b ⟨0, hd⟩, x - p⟫_ℝ := by
    rcases isConnected_subset_halfspace_of_disjoint_hyperplane hB (b ⟨0, hd⟩) ⟪b ⟨0, hd⟩, p⟫_ℝ
        h0_disj with hlt | hgt
    · have h0 := hlt x₀ hx₀B
      rw [← sub_lt_zero, ← inner_sub_right] at h0
      linarith [hx₀P.1]
    · have hx := hgt x hxB
      rw [← sub_pos, ← inner_sub_right] at hx
      exact hx
  refine ⟨hx0_pos, fun i hi ↦ ?_⟩
  have hplus_eq : {y : EuclideanSpace ℝ (Fin d) | ⟪b i - δ • b ⟨0, hd⟩, y - p⟫_ℝ = 0} =
      {y : EuclideanSpace ℝ (Fin d) |
        ⟪b i - δ • b ⟨0, hd⟩, y⟫_ℝ = ⟪b i - δ • b ⟨0, hd⟩, p⟫_ℝ} := by
    ext y; simp [inner_sub_right, sub_eq_zero]
  have hminus_eq : {y : EuclideanSpace ℝ (Fin d) | ⟪b i + δ • b ⟨0, hd⟩, y - p⟫_ℝ = 0} =
      {y : EuclideanSpace ℝ (Fin d) |
        ⟪b i + δ • b ⟨0, hd⟩, y⟫_ℝ = ⟪b i + δ • b ⟨0, hd⟩, p⟫_ℝ} := by
    ext y; simp [inner_sub_right, sub_eq_zero]
  have hplus_lt : ⟪b i, x - p⟫_ℝ < δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ := by
    have hd_plus := hdisjPlus i hi
    rw [hplus_eq] at hd_plus
    rcases isConnected_subset_halfspace_of_disjoint_hyperplane hB (b i - δ • b ⟨0, hd⟩)
        ⟪b i - δ • b ⟨0, hd⟩, p⟫_ℝ hd_plus with hlt | hgt
    · have hx := hlt x hxB
      rw [← sub_lt_zero, ← inner_sub_right, inner_sub_left, real_inner_smul_left] at hx
      linarith
    · have h0 := hgt x₀ hx₀B
      rw [← sub_pos, ← inner_sub_right, inner_sub_left, real_inner_smul_left] at h0
      have h0abs := abs_lt.mp (hx₀P.2 i hi)
      linarith
  have hminus_gt : -(δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ) < ⟪b i, x - p⟫_ℝ := by
    have hd_minus := hdisjMinus i hi
    rw [hminus_eq] at hd_minus
    rcases isConnected_subset_halfspace_of_disjoint_hyperplane hB (b i + δ • b ⟨0, hd⟩)
        ⟪b i + δ • b ⟨0, hd⟩, p⟫_ℝ hd_minus with hlt | hgt
    · have h0 := hlt x₀ hx₀B
      rw [← sub_lt_zero, ← inner_sub_right, inner_add_left, real_inner_smul_left] at h0
      have h0abs := abs_lt.mp (hx₀P.2 i hi)
      linarith
    · have hx := hgt x hxB
      rw [← sub_pos, ← inner_sub_right, inner_add_left, real_inner_smul_left] at hx
      linarith
  exact abs_lt.mpr ⟨hminus_gt, hplus_lt⟩

private lemma openPyramid_boundary_hyperplanes_finite {d : ℕ} (hd : 0 < d)
    (p : EuclideanSpace ℝ (Fin d)) (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (δ : ℝ) :
    ∃ 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))), 𝒮.Finite ∧
      𝒮 ⊆ hyperplanes (EuclideanSpace ℝ (Fin d)) ∧
      (∀ B : Set (EuclideanSpace ℝ (Fin d)), IsConnected B →
        (∀ S ∈ 𝒮, ¬ (B ∩ S).Nonempty) →
        (B ∩ openPyramid hd p b δ).Nonempty → B ⊆ openPyramid hd p b δ) := by
  let H0 : Set (EuclideanSpace ℝ (Fin d)) :=
    AffineSubspace.hyperplaneOfNormal (b ⟨0, hd⟩) ⟪b ⟨0, hd⟩, p⟫_ℝ
  let Hp : {i : Fin d // i ≠ ⟨0, hd⟩} → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
    AffineSubspace.hyperplaneOfNormal (b i.1 - δ • b ⟨0, hd⟩)
      ⟪b i.1 - δ • b ⟨0, hd⟩, p⟫_ℝ
  let Hm : {i : Fin d // i ≠ ⟨0, hd⟩} → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
    AffineSubspace.hyperplaneOfNormal (b i.1 + δ • b ⟨0, hd⟩)
      ⟪b i.1 + δ • b ⟨0, hd⟩, p⟫_ℝ
  let 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))) :=
    {H0} ∪ Set.range Hp ∪ Set.range Hm
  have h𝒮_fin : 𝒮.Finite :=
    ((Set.finite_singleton H0).union (Set.finite_range Hp)).union (Set.finite_range Hm)
  have h0_ne : b ⟨0, hd⟩ ≠ 0 := b.orthonormal.ne_zero ⟨0, hd⟩
  have hp_ne : ∀ i : {i : Fin d // i ≠ ⟨0, hd⟩}, b i.1 - δ • b ⟨0, hd⟩ ≠ 0 := fun i hcon ↦ by
    have hinner : ⟪b i.1, b i.1 - δ • b ⟨0, hd⟩⟫_ℝ = 1 := by
      rw [inner_sub_right, real_inner_smul_right,
        (orthonormal_iff_ite.mp b.orthonormal) i.1 ⟨0, hd⟩]
      simp [i.2]
    rw [hcon, inner_zero_right] at hinner
    norm_num at hinner
  have hm_ne : ∀ i : {i : Fin d // i ≠ ⟨0, hd⟩}, b i.1 + δ • b ⟨0, hd⟩ ≠ 0 := fun i hcon ↦ by
    have hinner : ⟪b i.1, b i.1 + δ • b ⟨0, hd⟩⟫_ℝ = 1 := by
      rw [inner_add_right, real_inner_smul_right,
        (orthonormal_iff_ite.mp b.orthonormal) i.1 ⟨0, hd⟩]
      simp [i.2]
    rw [hcon, inner_zero_right] at hinner
    norm_num at hinner
  have h𝒮_sub : 𝒮 ⊆ hyperplanes (EuclideanSpace ℝ (Fin d)) := by
    rintro S ((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact mem_hyperplanes_iff.mpr
        ⟨_, AffineSubspace.isAffineHyperplane_hyperplaneOfNormal h0_ne _, rfl⟩
    · exact mem_hyperplanes_iff.mpr
        ⟨_, AffineSubspace.isAffineHyperplane_hyperplaneOfNormal (hp_ne i) _, rfl⟩
    · exact mem_hyperplanes_iff.mpr
        ⟨_, AffineSubspace.isAffineHyperplane_hyperplaneOfNormal (hm_ne i) _, rfl⟩
  refine ⟨𝒮, h𝒮_fin, h𝒮_sub, fun B hB hdisj hne ↦ ?_⟩
  refine isConnected_inter_openPyramid_of_disjoint_boundary hd p b hB ?_ ?_ ?_ hne
  · rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro x ⟨hxB, hx0⟩
    apply hdisj H0 (Or.inl (Or.inl rfl))
    refine ⟨x, hxB, ?_⟩
    change x ∈ (AffineSubspace.hyperplaneOfNormal (b ⟨0, hd⟩) ⟪b ⟨0, hd⟩, p⟫_ℝ : Set _)
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal h0_ne]
    have hx0' : ⟪b ⟨0, hd⟩, x - p⟫_ℝ = 0 := hx0
    rw [inner_sub_right, sub_eq_zero] at hx0'
    exact hx0'
  · intro i hi
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro x ⟨hxB, hxp⟩
    apply hdisj (Hp ⟨i, hi⟩) (Or.inl (Or.inr ⟨⟨i, hi⟩, rfl⟩))
    refine ⟨x, hxB, ?_⟩
    change x ∈ (AffineSubspace.hyperplaneOfNormal (b i - δ • b ⟨0, hd⟩) _ : Set _)
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal (hp_ne ⟨i, hi⟩)]
    have hxp' : ⟪b i - δ • b ⟨0, hd⟩, x - p⟫_ℝ = 0 := hxp
    rw [inner_sub_right, sub_eq_zero] at hxp'
    exact hxp'
  · intro i hi
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
    intro x ⟨hxB, hxm⟩
    apply hdisj (Hm ⟨i, hi⟩) (Or.inr ⟨⟨i, hi⟩, rfl⟩)
    refine ⟨x, hxB, ?_⟩
    change x ∈ (AffineSubspace.hyperplaneOfNormal (b i + δ • b ⟨0, hd⟩) _ : Set _)
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal (hm_ne ⟨i, hi⟩)]
    have hxm' : ⟪b i + δ • b ⟨0, hd⟩, x - p⟫_ℝ = 0 := hxm
    rw [inner_sub_right, sub_eq_zero] at hxm'
    exact hxm'

private lemma mem_openPyramid_add_smul {d : ℕ} (hd : 0 < d) (p : EuclideanSpace ℝ (Fin d))
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {δ t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openPyramid hd p b δ) :
    p + t • (x - p) ∈ openPyramid hd p b δ := by
  rw [openPyramid] at hx ⊢
  simp only [Set.mem_ofPred_eq, add_sub_cancel_left, real_inner_smul_right]
  refine ⟨mul_pos ht hx.1, fun i hi ↦ ?_⟩
  rw [abs_mul, abs_of_pos ht, mul_left_comm]
  exact mul_lt_mul_of_pos_left (hx.2 i hi) ht

private lemma exists_finite_openPyramid_cover {d : ℕ} (hd : 0 < d)
    (p : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (b : Fin k → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
      ∀ x : EuclideanSpace ℝ (Fin d), x ≠ p → ∃ j : Fin k, x ∈ openPyramid hd p (b j) δ := by
  classical
  have hcover : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
        p + w.1 ∈ openPyramid hd p b δ := fun w ↦ by
    have hw : ‖w.1‖ = 1 := by
      have hw2 := w.2
      simp only [Metric.mem_sphere, dist_zero_right] at hw2
      exact hw2
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_first hd hw
    refine ⟨b, ?_⟩
    rw [openPyramid, Set.mem_ofPred_eq, add_sub_cancel_left, hb, real_inner_self_eq_norm_sq, hw,
      one_pow]
    refine ⟨by norm_num, fun i hi ↦ ?_⟩
    have h0 : ⟪b i, w.1⟫_ℝ = 0 := by
      rw [← hb]
      exact (orthonormal_iff_ite.mp b.orthonormal i ⟨0, hd⟩).trans
        (ite_eq_right_iff.mpr fun h ↦ absurd h hi)
    rw [h0, abs_zero]
    linarith
  let bOf : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := fun w ↦ (hcover w).choose
  let UOf : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → Set (EuclideanSpace ℝ (Fin d)) :=
    fun w ↦ (p + ·) ⁻¹' openPyramid hd p (bOf w) δ
  have hU_open : ∀ w, IsOpen (UOf w) := fun w ↦
    (isOpen_openPyramid hd p (bOf w) δ).preimage (continuous_const.add continuous_id)
  have hSph_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_sphere 0 1
  have hSph_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
      ⋃ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, UOf w := fun w hw ↦
    Set.mem_iUnion.mpr ⟨⟨w, hw⟩, (hcover ⟨w, hw⟩).choose_spec⟩
  obtain ⟨t, ht⟩ := hSph_comp.elim_finite_subcover UOf hU_open hSph_sub
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun j ↦ bOf (e j).1, fun x hxp ↦ ?_⟩
  let r : ℝ := ‖x - p‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
  let u : EuclideanSpace ℝ (Fin d) := r⁻¹ • (x - p)
  have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  have hu_cov := ht hu_mem
  simp only [Set.mem_iUnion, exists_prop] at hu_cov
  obtain ⟨w, hw_mem, hu_Uw⟩ := hu_cov
  let j : Fin (Fintype.card t) := e.symm ⟨w, hw_mem⟩
  have hej : (e j).1 = w := by simp [j]
  refine ⟨j, ?_⟩
  have hx_eq : x = p + r • ((p + u) - p) := by
    simp only [add_sub_cancel_left, u, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul,
      add_sub_cancel]
  rw [hx_eq]
  change p + r • (p + u - p) ∈ openPyramid hd p (bOf (e j).1) δ
  rw [hej]
  exact mem_openPyramid_add_smul hd p (bOf w) hr_pos hu_Uw

private lemma exists_closedPyramid_tail_step_all {d : ℕ} (hd : 0 < d)
    (p : EuclideanSpace ℝ (Fin d))
    {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B)
    {𝒢 : ℕ → ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (h𝒢_anti : ∀ m, 𝒢 (m + 1) ≤ 𝒢 m)
    (h𝒢_sub : ∀ m n, 𝒢 m n ⊆ ℱ n)
    (h𝒢_not_p : ∀ m n, ∀ B ∈ 𝒢 m n, p ∉ B)
    {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC_tail : ∀ m, IsTailHyperplaneCollection (fun n ↦ {B ∈ 𝒢 m n | B ⊆ C}))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      ∀ m : ℕ,
        IsTailHyperplaneCollection (fun n ↦ {B ∈ 𝒢 m n | B ⊆ C ∩ closedPyramid hd p b δ}) := by
  classical
  obtain ⟨k, b, hcover⟩ := exists_finite_openPyramid_cover hd p hδ
  let 𝒮Of : Fin k → Set (Set (EuclideanSpace ℝ (Fin d))) := fun j ↦
    (openPyramid_boundary_hyperplanes_finite hd p (b j) δ).choose
  have h𝒮Of_fin : ∀ j, (𝒮Of j).Finite := fun j ↦
    (openPyramid_boundary_hyperplanes_finite hd p (b j) δ).choose_spec.1
  have h𝒮Of_sub : ∀ j, 𝒮Of j ⊆ hyperplanes (EuclideanSpace ℝ (Fin d)) := fun j ↦
    (openPyramid_boundary_hyperplanes_finite hd p (b j) δ).choose_spec.2.1
  have h𝒮Of_prop : ∀ (j : Fin k) (B : Set (EuclideanSpace ℝ (Fin d))), IsConnected B →
      (∀ S ∈ 𝒮Of j, ¬ (B ∩ S).Nonempty) →
      (B ∩ openPyramid hd p (b j) δ).Nonempty → B ⊆ openPyramid hd p (b j) δ := fun j ↦
    (openPyramid_boundary_hyperplanes_finite hd p (b j) δ).choose_spec.2.2
  let 𝒮all : Set (Set (EuclideanSpace ℝ (Fin d))) := ⋃ j : Fin k, 𝒮Of j
  have h𝒮_fin : 𝒮all.Finite := Set.finite_iUnion h𝒮Of_fin
  have h𝒮_sub : 𝒮all ⊆ hyperplanes (EuclideanSpace ℝ (Fin d)) := Set.iUnion_subset h𝒮Of_sub
  have hj_at : ∀ m : ℕ, ∃ j : Fin k,
      IsTailHyperplaneCollection (fun n ↦ {B ∈ 𝒢 m n | B ⊆ C ∩ openPyramid hd p (b j) δ}) :=
    fun m ↦ by
      have hdiff := (hC_tail m).diff_pierced h𝒮_fin h𝒮_sub
      let ℋ : Fin k → ℕ → Set (Set (EuclideanSpace ℝ (Fin d))) := fun j n ↦
        {B ∈ 𝒢 m n | B ⊆ C ∩ openPyramid hd p (b j) δ}
      have hsub_union : ∀ n, {B ∈ {B ∈ 𝒢 m n | B ⊆ C} |
          ∀ S ∈ 𝒮all, ¬ (B ∩ S).Nonempty} ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin k)), ℋ j n := by
        intro n B ⟨⟨hBn, hBC⟩, hBdisj⟩
        have hBnF : B ∈ ℱ n := h𝒢_sub m n hBn
        obtain ⟨x₀, hx₀B⟩ := (hcomp n B hBnF).2.nonempty
        have hx₀_ne : x₀ ≠ p := fun h ↦ h𝒢_not_p m n B hBn (h ▸ hx₀B)
        obtain ⟨j, hj⟩ := hcover x₀ hx₀_ne
        refine Set.mem_biUnion (Finset.mem_univ j) ⟨hBn, Set.subset_inter hBC ?_⟩
        refine h𝒮Of_prop j B (hcomp n B hBnF).2
          (fun S hS ↦ hBdisj S (Set.mem_iUnion.mpr ⟨j, hS⟩)) ⟨x₀, hx₀B, hj⟩
      obtain ⟨j, _, hj_tail⟩ := hdiff.exists_mem_of_subset_biUnion_finset Finset.univ ℋ hsub_union
      exact ⟨j, hj_tail⟩
  let jOf : ℕ → Fin k := fun m ↦ (hj_at m).choose
  have hjOf_spec : ∀ m, IsTailHyperplaneCollection
      (fun n ↦ {B ∈ 𝒢 m n | B ⊆ C ∩ openPyramid hd p (b (jOf m)) δ}) :=
    fun m ↦ (hj_at m).choose_spec
  have hfreq : ∃ j : Fin k, ∀ M : ℕ, ∃ m ≥ M, jOf m = j := by
    by_contra hnot
    push Not at hnot
    let thr : Fin k → ℕ := fun j ↦ (hnot j).choose
    let M : ℕ := (Finset.univ : Finset (Fin k)).sup thr
    have hlt : jOf M ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
    have hM_ge : thr (jOf M) ≤ M := Finset.le_sup hlt
    exact (hnot (jOf M)).choose_spec M hM_ge rfl
  obtain ⟨j, hj_freq⟩ := hfreq
  have h𝒢_antitone : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → 𝒢 m₂ ≤ 𝒢 m₁ := by
    intro m₁ m₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step k' _ ih => exact (h𝒢_anti k').trans ih
  refine ⟨b j, fun m ↦ ?_⟩
  obtain ⟨m', hm'_ge, hm'_eq⟩ := hj_freq m
  refine (hm'_eq ▸ hjOf_spec m').mono fun n B ⟨hBn, hBsub⟩ ↦ ⟨h𝒢_antitone m m' hm'_ge n hBn, ?_⟩
  intro x hxB
  have hxp := (hBsub hxB).2
  exact ⟨(hBsub hxB).1, hxp.1.le, fun i hi ↦ (hxp.2 i hi).le⟩

private lemma isClosed_closedPyramid {d : ℕ} (hd : 0 < d) (p : EuclideanSpace ℝ (Fin d))
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    IsClosed (closedPyramid hd p b δ) := by
  have h0 : IsClosed {x : EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪b ⟨0, hd⟩, x - p⟫_ℝ} :=
    isClosed_le continuous_const (by fun_prop)
  have hi : ∀ i : Fin d, i ≠ ⟨0, hd⟩ →
      IsClosed {x : EuclideanSpace ℝ (Fin d) | |⟪b i, x - p⟫_ℝ| ≤ δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ} :=
    fun i _ ↦ isClosed_le (by fun_prop) (by fun_prop)
  have heq : closedPyramid hd p b δ =
      {x | 0 ≤ ⟪b ⟨0, hd⟩, x - p⟫_ℝ} ∩
        ⋂ i : {i : Fin d // i ≠ ⟨0, hd⟩},
          {x | |⟪b i.1, x - p⟫_ℝ| ≤ δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ} := by
    ext x; simp [closedPyramid]
  rw [heq]; exact h0.inter (isClosed_iInter fun i ↦ hi i.1 i.2)

private lemma mem_closedPyramid_add_smul {d : ℕ} (hd : 0 < d) (p : EuclideanSpace ℝ (Fin d))
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedPyramid hd p b δ) {t : ℝ} (ht : 0 ≤ t) :
    p + t • (x - p) ∈ closedPyramid hd p b δ := by
  rw [closedPyramid] at hx ⊢
  simp only [Set.mem_ofPred_eq, add_sub_cancel_left, real_inner_smul_right]
  refine ⟨mul_nonneg ht hx.1, fun i hi ↦ ?_⟩
  rw [abs_mul, abs_of_nonneg ht, mul_left_comm]; exact mul_le_mul_of_nonneg_left (hx.2 i hi) ht

private lemma closedPyramid_subset_slopeCone {d : ℕ} (hd : 0 < d) (p : EuclideanSpace ℝ (Fin d))
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) {δ σ : ℝ} (hδ : 0 ≤ δ)
    (hle : Real.sqrt d * δ ≤ σ) : closedPyramid hd p b δ ⊆ slopeCone p (b ⟨0, hd⟩) σ := by
  intro x hx; rw [mem_slopeCone_iff]
  have hx0_nonneg : 0 ≤ ⟪b ⟨0, hd⟩, x - p⟫_ℝ := hx.1
  have hpyth := norm_sq_eq_inner_sq_add_norm_orthComplProj_sq (b.orthonormal.1 ⟨0, hd⟩) (x - p)
  have hnorm_b : ‖x - p‖ ^ 2 = ∑ i : Fin d, ⟪b i, x - p⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← OrthonormalBasis.sum_inner_mul_inner b (x - p) (x - p)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (x - p) (b i), sq]
  have hsum_split : ∑ i : Fin d, ⟪b i, x - p⟫_ℝ ^ 2 =
      ⟪b ⟨0, hd⟩, x - p⟫_ℝ ^ 2 + ∑ i ∈ Finset.univ.erase ⟨0, hd⟩, ⟪b i, x - p⟫_ℝ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ⟪b i, x - p⟫_ℝ ^ 2)
      (Finset.mem_univ ⟨0, hd⟩)]
  have horth_sq : ‖orthComplProj (b ⟨0, hd⟩) (x - p)‖ ^ 2 =
      ∑ i ∈ Finset.univ.erase ⟨0, hd⟩, ⟪b i, x - p⟫_ℝ ^ 2 := by linarith
  have horth_le : ‖orthComplProj (b ⟨0, hd⟩) (x - p)‖ ^ 2 ≤
      (Real.sqrt d * δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ) ^ 2 := by
    rw [horth_sq]
    have hterm : ∀ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
        ⟪b i, x - p⟫_ℝ ^ 2 ≤ (δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ) ^ 2 := fun i hi ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx.2 i (Finset.mem_erase.mp hi).1) 2
    have hsum_le := Finset.sum_le_sum hterm
    have hcard_le : (Finset.univ.erase (⟨0, hd⟩ : Fin d)).card ≤ d :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    have hconst_le : ∑ _ ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d),
        (δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ) ^ 2 ≤ (d : ℝ) * (δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (sq_nonneg _)
    calc
      ∑ i ∈ Finset.univ.erase ⟨0, hd⟩, ⟪b i, x - p⟫_ℝ ^ 2
          ≤ (d : ℝ) * (δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ) ^ 2 := hsum_le.trans hconst_le
      _ = (Real.sqrt d * δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_assoc]
  have h1 : ‖orthComplProj (b ⟨0, hd⟩) (x - p)‖ ≤ Real.sqrt d * δ * ⟪b ⟨0, hd⟩, x - p⟫_ℝ :=
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hδ) hx0_nonneg)).mp horth_le
  exact h1.trans (mul_le_mul_of_nonneg_right hle hx0_nonneg)

private lemma norm_sub_le_of_mem_slopeCone {d : ℕ} {p v w : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {σ : ℝ} (hσ_pos : 0 < σ)
    (hy_slope : p + v ∈ slopeCone p w σ) : ‖v - w‖ ≤ 2 * σ := by
  rw [mem_slopeCone_iff, add_sub_cancel_left] at hy_slope
  have hy_dot_nonneg : 0 ≤ ⟪w, v⟫_ℝ :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hy_slope) hσ_pos
  have hpyth_v := norm_sq_eq_inner_sq_add_norm_orthComplProj_sq hw v
  have hdot_le1 : ⟪w, v⟫_ℝ ≤ 1 := by
    calc
      ⟪w, v⟫_ℝ ≤ |⟪w, v⟫_ℝ| := le_abs_self _
      _ ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
      _ = 1 := by rw [hw, hv, mul_one]
  have h1_sub_dot : 1 - ⟪w, v⟫_ℝ ^ 2 ≤ σ ^ 2 := by
    have hsq : ‖orthComplProj w v‖ ^ 2 ≤ (σ * ⟪w, v⟫_ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hσ_pos.le hy_dot_nonneg)).mpr hy_slope
    have hsq' : (σ * ⟪w, v⟫_ℝ) ^ 2 ≤ σ ^ 2 := by
      have hle1 : ⟪w, v⟫_ℝ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg σ]
    rw [hv, one_pow] at hpyth_v; linarith
  have h1_sub_le : 1 - ⟪w, v⟫_ℝ ≤ σ ^ 2 := by nlinarith
  have hvw_sq : ‖v - w‖ ^ 2 = 2 * (1 - ⟪w, v⟫_ℝ) := by
    rw [norm_sub_sq_real, hv, hw, real_inner_comm]; ring
  have hvw_sq_le : ‖v - w‖ ^ 2 ≤ (2 * σ) ^ 2 := by nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hvw_sq_le

private lemma slopeCone_subset_unboundedCone_coneDisk {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {v w : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) {m : ℕ} (hm : 0 < m)
    (hvw : ‖v - w‖ ≤ 2 * (1 / (4 * ((m + 1 : ℕ) : ℝ)))) :
    slopeCone p w (1 / (4 * ((m + 1 : ℕ) : ℝ))) ⊆ unboundedCone p (coneDisk v m) := by
  let σ : ℝ := 1 / (4 * ((m + 1 : ℕ) : ℝ))
  have hσ_pos : 0 < σ := by positivity
  have hσ_le_one : σ ≤ 1 := by
    dsimp [σ]
    have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  intro x hx_slope
  rw [mem_slopeCone_iff] at hx_slope
  have hxw_nonneg : 0 ≤ ⟪w, x - p⟫_ℝ :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hx_slope) hσ_pos
  have hcos_x : ‖x - p‖ ≤ (1 + σ) * ⟪w, x - p⟫_ℝ := by
    have htri : ‖x - p‖ ≤ ‖⟪w, x - p⟫_ℝ • w‖ + ‖orthComplProj w (x - p)‖ := by
      calc
        ‖x - p‖ = ‖⟪w, x - p⟫_ℝ • w + orthComplProj w (x - p)‖ := by
          rw [inner_smul_add_orthComplProj_of_norm_eq_one hw]
        _ ≤ ‖⟪w, x - p⟫_ℝ • w‖ + ‖orthComplProj w (x - p)‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg hxw_nonneg, hw, mul_one] at htri; linarith
  have hsin_dist : ‖orthComplProj v (x - p)‖ ≤ ‖x - p - ⟪w, x - p⟫_ℝ • v‖ := by
    calc
      ‖orthComplProj v (x - p)‖
          = ‖orthComplProj v (x - p) - orthComplProj v (⟪w, x - p⟫_ℝ • v)‖ := by
            rw [orthComplProj_smul_self, sub_zero]
      _ = ‖orthComplProj v (x - p - ⟪w, x - p⟫_ℝ • v)‖ := by rw [← map_sub]
      _ ≤ ‖x - p - ⟪w, x - p⟫_ℝ • v‖ := norm_orthComplProj_apply_le v _
  have hxw_decomp : x - p - ⟪w, x - p⟫_ℝ • v =
      orthComplProj w (x - p) + ⟪w, x - p⟫_ℝ • (w - v) := by
    have hid := inner_smul_add_orthComplProj_of_norm_eq_one hw (x - p)
    calc
      x - p - ⟪w, x - p⟫_ℝ • v
          = (⟪w, x - p⟫_ℝ • w + orthComplProj w (x - p)) - ⟪w, x - p⟫_ℝ • v := by rw [hid]
      _ = orthComplProj w (x - p) + (⟪w, x - p⟫_ℝ • w - ⟪w, x - p⟫_ℝ • v) := by abel
      _ = orthComplProj w (x - p) + ⟪w, x - p⟫_ℝ • (w - v) := by rw [← smul_sub]
  have horth_v_le : ‖orthComplProj v (x - p)‖ ≤ 3 * σ * ⟪w, x - p⟫_ℝ := by
    calc
      ‖orthComplProj v (x - p)‖ ≤ ‖x - p - ⟪w, x - p⟫_ℝ • v‖ := hsin_dist
      _ = ‖orthComplProj w (x - p) + ⟪w, x - p⟫_ℝ • (w - v)‖ := by rw [hxw_decomp]
      _ ≤ ‖orthComplProj w (x - p)‖ + ‖⟪w, x - p⟫_ℝ • (w - v)‖ := norm_add_le _ _
      _ = ‖orthComplProj w (x - p)‖ + ⟪w, x - p⟫_ℝ * ‖v - w‖ := by
        rw [norm_smul, Real.norm_of_nonneg hxw_nonneg, norm_sub_rev]
      _ ≤ σ * ⟪w, x - p⟫_ℝ + ⟪w, x - p⟫_ℝ * (2 * σ) := by gcongr
      _ = 3 * σ * ⟪w, x - p⟫_ℝ := by ring
  have hinner_diff : |⟪v - w, x - p⟫_ℝ| ≤ 2 * σ * (1 + σ) * ⟪w, x - p⟫_ℝ := by
    calc
      |⟪v - w, x - p⟫_ℝ| ≤ ‖v - w‖ * ‖x - p‖ := abs_real_inner_le_norm (v - w) (x - p)
      _ ≤ (2 * σ) * ((1 + σ) * ⟪w, x - p⟫_ℝ) := by gcongr
      _ = 2 * σ * (1 + σ) * ⟪w, x - p⟫_ℝ := by ring
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h4σ_eq : 4 * σ = 1 / ((m + 1 : ℕ) : ℝ) := by dsimp [σ]; field_simp [hm1_pos.ne']
  have hfactor_ge : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * ⟪w, x - p⟫_ℝ ≤ ⟪v, x - p⟫_ℝ := by
    have hsub : ⟪w, x - p⟫_ℝ - ⟪v, x - p⟫_ℝ = -⟪v - w, x - p⟫_ℝ := by
      rw [← inner_sub_left, (by abel : w - v = -(v - w)), inner_neg_left]
    have h2s : 2 * σ * (1 + σ) ≤ 4 * σ := by nlinarith [hσ_pos, hσ_le_one]
    have hprod_le : 2 * σ * (1 + σ) * ⟪w, x - p⟫_ℝ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * ⟪w, x - p⟫_ℝ := by
      rw [← h4σ_eq]; gcongr
    have hge : ⟪w, x - p⟫_ℝ - ⟪v, x - p⟫_ℝ ≤ (1 / ((m + 1 : ℕ) : ℝ)) * ⟪w, x - p⟫_ℝ := by
      linarith [(abs_le.mp hinner_diff).1]
    have hsplit : (1 - 1 / ((m + 1 : ℕ) : ℝ)) * ⟪w, x - p⟫_ℝ =
        ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * ⟪w, x - p⟫_ℝ := by
      push_cast; field_simp [hm1_pos.ne']; ring
    linarith
  rw [unboundedCone_coneDisk_eq_slopeCone p hv hm, mem_slopeCone_iff]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  calc
    ‖orthComplProj v (x - p)‖ ≤ 3 * σ * ⟪w, x - p⟫_ℝ := horth_v_le
    _ ≤ 4 * σ * ⟪w, x - p⟫_ℝ := by gcongr; linarith [hσ_pos]
    _ = (1 / (m : ℝ)) * (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) * ⟪w, x - p⟫_ℝ) := by
      rw [h4σ_eq]; field_simp [hm_pos.ne', hm1_pos.ne']
    _ ≤ (1 / (m : ℝ)) * ⟪v, x - p⟫_ℝ := by gcongr

private lemma tail_convergence_cone {d : ℕ} (hd : 0 < d) (p : EuclideanSpace ℝ (Fin d))
    {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    {𝒢 : ℕ → ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B)
    (h𝒢_tail : ∀ m : ℕ, IsTailHyperplaneCollection (𝒢 m))
    (h𝒢_anti : ∀ m : ℕ, 𝒢 (m + 1) ≤ 𝒢 m) (h𝒢_sub : ∀ m n : ℕ, 𝒢 m n ⊆ ℱ n)
    (h𝒢_not_p : ∀ m n, ∀ B ∈ 𝒢 m n, p ∉ B) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
      ∀ m : ℕ, 0 < m →
        IsTailHyperplaneCollection (fun n ↦ {B ∈ 𝒢 m n | B ⊆ unboundedCone p (coneDisk v m)}) := by
  classical
  let ConeState (k : ℕ) :=
    {C : Set (EuclideanSpace ℝ (Fin d)) //
      IsClosed C ∧
      (∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → p + t • (x - p) ∈ C) ∧
      (∀ m : ℕ, IsTailHyperplaneCollection (fun n ↦ {B ∈ 𝒢 m n | B ⊆ C})) ∧
      (∀ j < k, ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧
        C ⊆ slopeCone p w (1 / (4 * ((j + 1 : ℕ) : ℝ))))}
  let δ : ℕ → ℝ := fun k ↦ 1 / (4 * ((k + 1 : ℕ) : ℝ) * (Real.sqrt d + 1))
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
  let stepC : ∀ k : ℕ, ConeState k → ConeState (k + 1) := fun k st ↦
    let hex := exists_closedPyramid_tail_step_all hd p hcomp h𝒢_anti h𝒢_sub h𝒢_not_p
      st.2.2.2.1 (hδ_pos k)
    let b := hex.choose
    ⟨st.1 ∩ closedPyramid hd p b (δ k),
      st.2.1.inter (isClosed_closedPyramid hd p b (δ k)),
      (fun x hx t ht ↦ ⟨st.2.2.1 x hx.1 t ht, mem_closedPyramid_add_smul hd p b hx.2 ht⟩),
      hex.choose_spec,
      fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj_eq
        · obtain ⟨w, hw, hsub⟩ := st.2.2.2.2 j hj'
          exact ⟨w, hw, Set.inter_subset_left.trans hsub⟩
        · refine ⟨b ⟨0, hd⟩, b.orthonormal.1 ⟨0, hd⟩, ?_⟩
          refine Set.inter_subset_right.trans
            (closedPyramid_subset_slopeCone hd p b (hδ_pos k).le ?_)
          have hle_div : Real.sqrt d / (Real.sqrt d + 1) ≤ 1 :=
            (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)
          have hle_k : Real.sqrt d * δ k ≤ 1 / (4 * ((k + 1 : ℕ) : ℝ)) := by
            dsimp [δ]
            have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hs_pos : (0 : ℝ) < Real.sqrt d + 1 := by positivity
            calc
              Real.sqrt d * (1 / (4 * ((k + 1 : ℕ) : ℝ) * (Real.sqrt d + 1)))
                  = (Real.sqrt d / (Real.sqrt d + 1)) * (1 / (4 * ((k + 1 : ℕ) : ℝ))) := by
                    field_simp [hk_pos.ne', hs_pos.ne']
              _ ≤ 1 * (1 / (4 * ((k + 1 : ℕ) : ℝ))) := by gcongr
              _ = 1 / (4 * ((k + 1 : ℕ) : ℝ)) := one_mul _
          have hj_eq' : ((j + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by rw [hj_eq]
          rwa [hj_eq']⟩
  let initC : ConeState 0 :=
    ⟨Set.univ, isClosed_univ, fun _ _ _ _ ↦ Set.mem_univ _,
      fun m ↦ (h𝒢_tail m).mono fun n B hBn ↦ ⟨hBn, Set.subset_univ B⟩,
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  let coneAt : ∀ k : ℕ, ConeState k := Nat.rec initC stepC
  let S : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ (coneAt k).1 ∩ Metric.sphere p 1
  have hS_closed : ∀ k, IsClosed (S k) := fun k ↦
    (coneAt k).2.1.inter (isCompact_sphere p 1).isClosed
  have hS_compact : ∀ k, IsCompact (S k) := fun k ↦
    (isCompact_sphere p 1).of_isClosed_subset (hS_closed k) Set.inter_subset_right
  have hS_ne : ∀ k, (S k).Nonempty := fun k ↦ by
    obtain ⟨n, _, B, hBn, hBsub⟩ := ((coneAt k).2.2.2.1 0).exists_mem_ge 0
    obtain ⟨x, hxB⟩ := (hcomp n B (h𝒢_sub 0 n hBn)).2.nonempty
    have hx_ne : x ≠ p := fun h ↦ h𝒢_not_p 0 n B hBn (h ▸ hxB)
    have hr_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
    refine ⟨p + ‖x - p‖⁻¹ • (x - p),
      (coneAt k).2.2.1 x (hBsub hxB) ‖x - p‖⁻¹ (inv_nonneg.mpr hr_pos.le), ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S (fun k x ⟨hxC, hxS⟩ ↦ ⟨Set.inter_subset_left hxC, hxS⟩) hS_ne (hS_compact 0) hS_closed
  let v : EuclideanSpace ℝ (Fin d) := y - p
  have hv_norm : ‖v‖ = 1 := by
    simpa [v, Metric.mem_sphere, dist_eq_norm] using (Set.mem_iInter.mp hy 0).2
  refine ⟨v, hv_norm, fun m hm ↦ ?_⟩
  obtain ⟨w, hw_norm, hsub_w⟩ := (coneAt (m + 1)).2.2.2.2 m (Nat.lt_succ_self m)
  have hσ_pos : (0 : ℝ) < 1 / (4 * ((m + 1 : ℕ) : ℝ)) := by positivity
  have hy_slope : p + v ∈ slopeCone p w (1 / (4 * ((m + 1 : ℕ) : ℝ))) := by
    simpa [v, add_sub_cancel] using hsub_w (Set.mem_iInter.mp hy (m + 1)).1
  have hsub_slope : (coneAt (m + 1)).1 ⊆ unboundedCone p (coneDisk v m) :=
    hsub_w.trans (slopeCone_subset_unboundedCone_coneDisk p hv_norm hw_norm hm
      (norm_sub_le_of_mem_slopeCone hv_norm hw_norm hσ_pos hy_slope))
  exact ((coneAt (m + 1)).2.2.2.1 m).mono fun n B ⟨hBn, hBsub⟩ ↦ ⟨hBn, hBsub.trans hsub_slope⟩

/-- **Tail convergence-ray dichotomy**: for any tail hyperplane collection `ℱ` of compact connected
sets in `ℝ^d` (`d ≥ 1`), there exist a point `p ∈ ℝ^d` and unit direction `v` (`‖v‖ = 1`)
such that either `{B ∈ ℱ n | B ⊆ regionR p v m}` is a tail hyperplane collection for every `m ≥ 1`,
or `{B ∈ ℱ n | B ⊆ regionQ p v m}` is a tail hyperplane collection for every `m ≥ 1`. -/
theorem tail_convergence_line {d : ℕ} (hd : 0 < d)
    {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B)
    (hℱ : IsTailHyperplaneCollection ℱ) :
    ∃ (p v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 ∧
      ((∀ m : ℕ, 0 < m →
          IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | B ⊆ regionR p v m})) ∨
       (∀ m : ℕ, 0 < m →
          IsTailHyperplaneCollection (fun n ↦ {B ∈ ℱ n | B ⊆ regionQ p v m}))) := by
  classical
  obtain ⟨p, hp1 | hp2⟩ := tail_convergence_point hd hcomp hℱ
  · let u := EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    have hu : u ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h; simp [u] at h0
    let H := AffineSubspace.hyperplaneOfNormal u ⟪u, p⟫_ℝ
    have hH : H.IsAffineHyperplane :=
      AffineSubspace.isAffineHyperplane_hyperplaneOfNormal hu _
    have hpH : p ∈ (H : Set _) := (AffineSubspace.mem_hyperplaneOfNormal hu _).mpr rfl
    let 𝒢 : ℕ → ℕ → Set (Set (EuclideanSpace ℝ (Fin d))) := fun m n ↦
      {B ∈ ℱ n | B ⊆ Metric.ball p (1 / ((m + 1 : ℕ) : ℝ)) ∧ p ∉ B}
    have h𝒢_tail : ∀ m, IsTailHyperplaneCollection (𝒢 m) := fun m ↦ by
      have hball := hp1 (Metric.ball p (1 / ((m + 1 : ℕ) : ℝ))) Metric.isOpen_ball
        (Metric.mem_ball_self (by positivity)) Metric.isBounded_ball
      have hdiff := hball.diff_pierced (Set.finite_singleton (H : Set _))
        (Set.singleton_subset_iff.mpr (mem_hyperplanes_iff.mpr ⟨H, hH, rfl⟩))
      exact hdiff.mono fun n B ⟨⟨hBn, hBU⟩, hdisj⟩ ↦
        ⟨hBn, hBU, fun hpB ↦ hdisj (H : Set _) (Set.mem_singleton _) ⟨p, hpB, hpH⟩⟩
    have h𝒢_anti : ∀ m, 𝒢 (m + 1) ≤ 𝒢 m := fun m n B ⟨hBn, hBsub, hBp⟩ ↦
      ⟨hBn, hBsub.trans (Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.le_succ (m + 1)))), hBp⟩
    obtain ⟨v, hv, hv_tail⟩ := tail_convergence_cone hd p hcomp h𝒢_tail h𝒢_anti
      (fun _ _ B hB ↦ hB.1) (fun _ _ B hB ↦ hB.2.2)
    refine ⟨p, v, hv, Or.inl fun m hm ↦ ?_⟩
    exact (hv_tail m hm).mono fun n B ⟨⟨hBn, hBball, _⟩, hBcone⟩ ↦ by
      rw [regionR_def]
      exact ⟨hBn, Set.subset_inter hBcone (hBball.trans (Metric.ball_subset_ball
        (one_div_le_one_div_of_le (Nat.cast_pos.mpr hm) (by exact_mod_cast Nat.le_succ m))))⟩
  · let 𝒢 : ℕ → ℕ → Set (Set (EuclideanSpace ℝ (Fin d))) := fun m n ↦
      {B ∈ ℱ n | B ⊆ (Metric.ball p ((m + 1 : ℕ) : ℝ))ᶜ}
    have h𝒢_tail : ∀ m, IsTailHyperplaneCollection (𝒢 m) := fun m ↦
      hp2 (Metric.ball p ((m + 1 : ℕ) : ℝ)) Metric.isOpen_ball
        (Metric.mem_ball_self (by positivity)) Metric.isBounded_ball
    have h𝒢_anti : ∀ m, 𝒢 (m + 1) ≤ 𝒢 m := fun m n B ⟨hBn, hBsub⟩ ↦
      ⟨hBn, hBsub.trans (Set.compl_subset_compl.mpr
        (Metric.ball_subset_ball (by exact_mod_cast Nat.le_succ (m + 1))))⟩
    have h𝒢_not_p : ∀ m n, ∀ B ∈ 𝒢 m n, p ∉ B := fun m n B ⟨_, hBsub⟩ hpB ↦
      hBsub hpB (Metric.mem_ball_self (by positivity))
    obtain ⟨v, hv, hv_tail⟩ := tail_convergence_cone hd p hcomp h𝒢_tail h𝒢_anti
      (fun _ _ B hB ↦ hB.1) h𝒢_not_p
    refine ⟨p, v, hv, Or.inr fun m hm ↦ ?_⟩
    exact (hv_tail m hm).mono fun n B ⟨⟨hBn, hBball⟩, hBcone⟩ ↦ by
      rw [regionQ_def]
      exact ⟨hBn, Set.subset_sdiff.mpr ⟨hBcone, Set.disjoint_iff_inter_eq_empty.mpr
        (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxB, hxball⟩ ↦
          hBball hxB (Metric.ball_subset_ball
            (Nat.cast_le.mpr (Nat.le_succ m)) hxball))⟩⟩

/-- **Convergence-ray dichotomy**: for any hyperplane collection `ℱ` of compact connected sets
in `ℝ^d` (`d ≥ 1`), there exist a point `p ∈ ℝ^d` and unit direction `v` (`‖v‖ = 1`) such that
either `{B ∈ ℱ | B ⊆ regionR p v m}` is a hyperplane collection for every `m ≥ 1`, or
`{B ∈ ℱ | B ⊆ regionQ p v m}` is a hyperplane collection for every `m ≥ 1`. -/
theorem convergence_line {d : ℕ} (hd : 0 < d) {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ B ∈ ℱ, IsCompact B ∧ IsConnected B) (hℱ : IsHyperplaneCollection ℱ) :
    ∃ (p v : EuclideanSpace ℝ (Fin d)), ‖v‖ = 1 ∧
      ((∀ m : ℕ, 0 < m → IsHyperplaneCollection {B ∈ ℱ | B ⊆ regionR p v m}) ∨
       (∀ m : ℕ, 0 < m → IsHyperplaneCollection {B ∈ ℱ | B ⊆ regionQ p v m})) := by
  obtain ⟨p, v, hv, h1 | h2⟩ :=
    tail_convergence_line hd (fun _ B hB ↦ hcomp B hB)
      (isTailHyperplaneCollection_const_iff.mpr hℱ)
  · refine ⟨p, v, hv, Or.inl fun m hm ↦ ?_⟩
    exact isTailHyperplaneCollection_const_iff.mp (h1 m hm)
  · refine ⟨p, v, hv, Or.inr fun m hm ↦ ?_⟩
    exact isTailHyperplaneCollection_const_iff.mp (h2 m hm)

end ConvergenceLine

end Papers.arxiv_2402_10012
