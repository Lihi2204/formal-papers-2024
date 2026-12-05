module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.FiniteMassCenterBasic

import Papers.arxiv_2412_03080.Hyperplanes

/-!
# Multi-Dimensional Uniqueness of Finite Mass Center Systems, Lever Law, and Mass Deviation

Uniqueness of the finite mass center system on $\mathbb{X}^n \in \{\mathbb{E}^n, \mathbb{S}^n,
\mathbb{H}^n\}$ for dimension $n \ge 2$ via Ceva concurrency on triangles and rational-mass
density, together with the two-point centered-mass formulas, geodesic lever law
$m_{\mathbf{a}} \sin_X d_1 = m_{\mathbf{b}} \sin_X d_2$, and squared mass-deviation law
$m_{\mathrm{cen}}^2 - m_{\mathrm{tot}}^2 = 2 m_{\mathbf{a}} m_{\mathbf{b}} (\cos_X d - 1)$ across
Euclidean, spherical, and hyperbolic geometries, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.span_modelSet_eq_top`:
  `modelSet G n` spans the ambient vector space `Ambient n` over $\mathbb{R}$.
* `Papers.arxiv_2412_03080.MassCenterSystem.pointVec_op_nsmul_eq_of_eq_mass`,
  `Papers.arxiv_2412_03080.MassCenterSystem.toModelSpace_op_nsmul_eq_of_eq_mass`:
  integer-multiple midpoint concurrency theorem $[k \mathbf{u} \oplus l \mathbf{v}] =
  [k \mathbf{u} + l \mathbf{v}]$ for equal-mass material vectors when $n \ge 2$.
* `Papers.arxiv_2412_03080.MassCenterSystem.pointVec_op_eq_pointVec_add`,
  `Papers.arxiv_2412_03080.MassCenterSystem.op_eq_add`,
  `Papers.arxiv_2412_03080.MassCenterSystem.eval_eq_sum`,
  `Papers.arxiv_2412_03080.MassCenterSystem.eq_canonicalMassCenterSystem`,
  `Papers.arxiv_2412_03080.uniqueMassCenterSystem`:
  uniqueness of the mass center system ($\mathbf{a}_1 \oplus \dots \oplus \mathbf{a}_N =
  \mathbf{a}_1 + \dots + \mathbf{a}_N$) for $n \ge 2$.
* `Papers.arxiv_2412_03080.MaterialVec.mass_add_eq_sqrt`,
  `Papers.arxiv_2412_03080.MaterialVec.mass_add_eq_sum_mul_cosX`,
  `Papers.arxiv_2412_03080.MaterialVec.dist_add_dist_toModelSpace_add`,
  `Papers.arxiv_2412_03080.MaterialVec.lever_law_add`,
  `Papers.arxiv_2412_03080.MaterialVec.mass_add_sq_sub_add_mass_sq`,
  `Papers.arxiv_2412_03080.MassCenterSystem.lever_law`,
  `Papers.arxiv_2412_03080.MassCenterSystem.centeredMass_pair_sq_sub_totalMass_pair_sq`:
  centered mass of two material points, geodesic distance additivity $d_1 + d_2 = d$, unified
  lever law, and squared mass-deviation formulas with Euclidean, spherical, and hyperbolic
  comparison corollaries.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  3.4 (`\label{lem:integer mass, [oplus]=[+]}`, lines 682–846, Figure `triangle3.tex`) and
  Subsection 3.6 (`\label{f37}`, lines 1126–1212, Figure `line1.tex`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Ambient Linear Span of `modelSet` and Linearly Independent Companion Vectors -/

/-- The embedded model space `modelSet G n` spans the full ambient vector space `Ambient n` over
$\mathbb{R}$ in every geometry `G` and dimension `n : ℕ`. -/
theorem span_modelSet_eq_top (G : GeometryKind) (n : ℕ) :
    Submodule.span ℝ (modelSet G n) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin (n + 1), v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  cases G
  · refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · rw [← ModelSpace.val_basePoint .euclidean n]
      exact Submodule.subset_span (ModelSpace.basePoint .euclidean n).property
    · set p0 : Ambient n := (ModelSpace.basePoint .euclidean n).val
      set pk : Ambient n := EuclideanSpace.single k.castSucc 1 + p0
      have hpk : pk ∈ modelSet .euclidean n := by
        rw [mem_modelSet_euclidean]
        simp [pk, p0, Fin.castSucc_ne_last k]
      have hsub : EuclideanSpace.single k.castSucc (1 : ℝ) = pk - p0 := by simp [pk]
      rw [hsub]
      exact Submodule.sub_mem _ (Submodule.subset_span hpk)
        (Submodule.subset_span (ModelSpace.basePoint .euclidean n).property)
  · refine Submodule.subset_span ?_
    rw [mem_modelSet_spherical_iff_norm]
    simp
  · refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · rw [← ModelSpace.val_basePoint .hyperbolic n]
      exact Submodule.subset_span (ModelSpace.basePoint .hyperbolic n).property
    · set p0 : Ambient n := (ModelSpace.basePoint .hyperbolic n).val
      set pk : Ambient n := Real.sinh 1 • EuclideanSpace.single k.castSucc 1 + Real.cosh 1 • p0
      have hpk : pk ∈ modelSet .hyperbolic n := by
        rw [mem_modelSet_hyperbolic]
        refine ⟨?_, by simp [pk, p0, Fin.castSucc_ne_last k, Real.cosh_pos 1]⟩
        rw [ambientBilin_apply, deltaSign_hyperbolic]
        have hlast : pk (Fin.last n) = Real.cosh 1 := by
          simp [pk, p0, Fin.castSucc_ne_last k]
        have hsum : ∑ j : Fin n, pk j.castSucc * pk j.castSucc = Real.sinh 1 ^ 2 := by
          rw [Finset.sum_eq_single k]
          · simp [pk, p0, Fin.castSucc_ne_last k, pow_two]
          · intro j _ hjk
            have hne : j.castSucc ≠ k.castSucc := fun hc ↦ hjk (Fin.castSucc_inj.mp hc)
            simp [pk, p0, hne, Fin.castSucc_ne_last j]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
        rw [hsum, hlast]; linarith [Real.cosh_sq_sub_sinh_sq 1]
      have hsinh_ne : Real.sinh (1 : ℝ) ≠ 0 := Real.sinh_ne_zero.mpr one_ne_zero
      have hlin : EuclideanSpace.single k.castSucc (1 : ℝ) =
          (Real.sinh 1)⁻¹ • (pk - Real.cosh 1 • p0) := by
        simp [pk, smul_smul, hsinh_ne]
      rw [hlin]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span hpk)
        (Submodule.smul_mem _ _
          (Submodule.subset_span (ModelSpace.basePoint .hyperbolic n).property)))

private lemma exists_modelSpace_linearIndependent_triple {G : GeometryKind} {n : ℕ} (hn : 2 ≤ n)
    {x y : Ambient n} (hxy : LinearIndependent ℝ ![x, y]) :
    ∃ r : ModelSpace G n, LinearIndependent ℝ ![x, y, r.val] := by
  classical
  let S : Submodule ℝ (Ambient n) := Submodule.span ℝ {x, y}
  have hnot_sub : ¬ (modelSet G n ⊆ (S : Set (Ambient n))) := fun hsub ↦ by
    have htop_le : (⊤ : Submodule ℝ (Ambient n)) ≤ S := by
      rw [← span_modelSet_eq_top G n, Submodule.span_le]
      exact hsub
    have hS_top : S = ⊤ := top_unique htop_le
    have hcard : ({x, y} : Set (Ambient n)).toFinset.card ≤ 2 := by
      rw [Set.toFinset_insert, Set.toFinset_singleton]
      exact (Finset.card_insert_le x {y}).trans (by simp)
    have hle : Module.finrank ℝ S ≤ 2 :=
      (finrank_span_le_card ({x, y} : Set (Ambient n))).trans hcard
    rw [hS_top, finrank_top, finrank_euclideanSpace_fin] at hle
    omega
  rw [Set.not_subset] at hnot_sub
  rcases hnot_sub with ⟨z, hz_mem, hz_not⟩
  refine ⟨⟨z, hz_mem⟩, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
  have hc2 : c 2 = 0 := by
    by_contra hc2_ne
    apply hz_not
    have hz_eq : z = (-(c 2)⁻¹) • (c 0 • x + c 1 • y) := by
      have h1 : c 2 • z = -(c 0 • x + c 1 • y) := eq_neg_of_add_eq_zero_right hc
      calc z = (c 2)⁻¹ • (c 2 • z) := (inv_smul_smul₀ hc2_ne z).symm
        _ = (-(c 2)⁻¹) • (c 0 • x + c 1 • y) := by rw [h1, smul_neg, neg_smul]
    rw [hz_eq]
    exact Submodule.smul_mem S _ (Submodule.add_mem S
      (Submodule.smul_mem S _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem S _ (Submodule.subset_span (by simp))))
  rw [hc2, zero_smul, add_zero] at hc
  have hxy_iff := Fintype.linearIndependent_iff.mp hxy
  have hc01 : ∀ j : Fin 2, (![c 0, c 1] : Fin 2 → ℝ) j = 0 :=
    hxy_iff ![c 0, c 1] (by simpa [Fin.sum_univ_two] using hc)
  intro i
  fin_cases i
  · exact hc01 0
  · exact hc01 1
  · exact hc2

private lemma exists_materialVec_eq_mass_linearIndependent_triple {G : GeometryKind} {n : ℕ}
    (hn : 2 ≤ n) {u v : MaterialVec G n} (hlin : LinearIndependent ℝ ![u.vec, v.vec]) :
    ∃ w : MaterialVec G n, w.mass = u.mass ∧ LinearIndependent ℝ ![u.vec, v.vec, w.vec] := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have h0v : (![u.vec, v.vec] : Fin 2 → Ambient n) 0 = 0 := by simp [h0]
    exact hlin.ne_zero 0 h0v
  have hm_pos : 0 < u.mass := u.mass_pos_iff.mpr hu_ne
  obtain ⟨r, hr_lin⟩ := exists_modelSpace_linearIndependent_triple (G := G) hn hlin
  refine ⟨MaterialVec.ofMassPoint u.mass u.mass_nonneg r,
    MaterialVec.mass_ofMassPoint u.mass u.mass_nonneg r, ?_⟩
  rw [MaterialVec.vec_ofMassPoint, Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_smul] at hc
  have hr_iff := Fintype.linearIndependent_iff.mp hr_lin ![c 0, c 1, c 2 * u.mass]
    (by simpa [Fin.sum_univ_three] using hc)
  intro i
  fin_cases i
  · exact hr_iff 0
  · exact hr_iff 1
  · exact (mul_eq_zero.mp (hr_iff 2)).resolve_right hm_pos.ne'

private lemma linearIndependent_three_coeffs_eq_zero {n : ℕ} {x y z : Ambient n}
    (hlin : LinearIndependent ℝ ![x, y, z]) {a b c : ℝ}
    (h : a • x + b • y + c • z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hiff := Fintype.linearIndependent_iff.mp hlin ![a, b, c]
    (by simpa [Fin.sum_univ_three] using h)
  exact ⟨hiff 0, hiff 1, hiff 2⟩

/-! ### 2. Integer-Mass Midpoint Concurrency -/

private lemma not_linearIndependent_nsmul {G : GeometryKind} {n : ℕ}
    {u v : MaterialVec G n} (hdep : ¬ LinearIndependent ℝ ![u.vec, v.vec]) (k l : ℕ) :
    ¬ LinearIndependent ℝ ![(k • u).vec, (l • v).vec] := by
  intro hlin
  apply hdep
  have hk0 : (k : ℝ) ≠ 0 := fun hk ↦ by
    have h0 : (![(k • u).vec, (l • v).vec] : Fin 2 → Ambient n) 0 = 0 := by
      simp [MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, hk]
    exact hlin.ne_zero 0 h0
  have hl0 : (l : ℝ) ≠ 0 := fun hl ↦ by
    have h0 : (![(k • u).vec, (l • v).vec] : Fin 2 → Ambient n) 1 = 0 := by
      simp [MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, hl]
    exact hlin.ne_zero 1 h0
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hc' : (c 0 / (k : ℝ)) • (k • u).vec + (c 1 / (l : ℝ)) • (l • v).vec = 0 := by
    rw [MaterialVec.vec_nsmul, MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, div_mul_cancel₀ _ hk0,
      div_mul_cancel₀ _ hl0]
    exact hc
  have hiff := Fintype.linearIndependent_iff.mp hlin ![c 0 / (k : ℝ), c 1 / (l : ℝ)]
    (by simpa [Fin.sum_univ_two] using hc')
  intro i
  fin_cases i
  · exact (div_eq_zero_iff.mp (hiff 0)).resolve_right hk0
  · exact (div_eq_zero_iff.mp (hiff 1)).resolve_right hl0

private lemma vec_mem_span_singleton_of_pointVec_eq {G : GeometryKind} {n : ℕ}
    {x y : MaterialVec G n} (hy : y ≠ 0) (hpt : x.pointVec = y.pointVec) :
    x.vec ∈ Submodule.span ℝ {y.vec} := by
  rw [x.vec_eq_mass_smul_pointVec, hpt, MaterialVec.pointVec_of_ne_zero hy, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

private lemma op_nsmul_succ_self {G : GeometryKind} {n : ℕ} (F : MassCenterSystem G n)
    (p : ℕ) (u : MaterialVec G n) :
    F.op (p • u) u = (p + 1) • u := by
  have h := F.op_overlapping (p : ℝ) 1 (Nat.cast_nonneg p) zero_le_one u
  rw [MaterialVec.scaleNonneg_natCast, MaterialVec.scaleNonneg_one_left] at h
  refine h.trans (MaterialVec.ext ?_)
  rw [MaterialVec.vec_scaleNonneg, MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1; push_cast; ring

private lemma span_inter_ceva {n : ℕ} {u v w : Ambient n}
    (hlin : LinearIndependent ℝ ![u, v, w]) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {z : Ambient n}
    (hz1 : z ∈ Submodule.span ℝ {(a + 1) • u, b • v + w})
    (hz2 : z ∈ Submodule.span ℝ {u + w, a • u + b • v}) :
    z ∈ Submodule.span ℝ {(a + 1) • u + b • v + w} := by
  rw [Submodule.mem_span_pair] at hz1 hz2
  rcases hz1 with ⟨α₁, β₁, h1⟩
  rcases hz2 with ⟨α₂, β₂, h2⟩
  have hdiff : (α₁ * (a + 1) - (α₂ + β₂ * a)) • u + ((β₁ - β₂) * b) • v + (β₁ - α₂) • w = 0 := by
    have heq : α₁ • (a + 1) • u + β₁ • (b • v + w) - (α₂ • (u + w) + β₂ • (a • u + b • v)) = 0 :=
      sub_eq_zero.mpr (h1.trans h2.symm)
    rw [← heq]; module
  rcases linearIndependent_three_coeffs_eq_zero hlin hdiff with ⟨hc1, hc2, hc3⟩
  have hβ : β₁ = β₂ := sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_right hb.ne')
  have hα₂ : α₂ = β₁ := (sub_eq_zero.mp hc3).symm
  have hα₁ : α₁ = β₁ := by
    rw [hα₂, ← hβ] at hc1
    have hmul : (α₁ - β₁) * (a + 1) = 0 := by linear_combination hc1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (by linarith))
  rw [Submodule.mem_span_singleton]
  refine ⟨β₁, ?_⟩
  rw [← h1, hα₁]; module

private lemma vec_op_succ_mem_span_of_ih {G : GeometryKind} {n : ℕ} (hn : 2 ≤ n)
    (F : MassCenterSystem G n) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ih_11 : ∀ {x y : MaterialVec G n}, x.mass = y.mass →
      (F.op x y).pointVec = (x + y).pointVec)
    (ih_q1 : ∀ {x y : MaterialVec G n}, x.mass = y.mass →
      (F.op (q • x) y).pointVec = (q • x + y).pointVec)
    (ih_pq : ∀ {x y : MaterialVec G n}, x.mass = y.mass →
      (F.op (p • x) (q • y)).pointVec = (p • x + q • y).pointVec)
    {u v : MaterialVec G n} (hmass : u.mass = v.mass) :
    (F.op ((p + 1) • u) (q • v)).vec ∈ Submodule.span ℝ {((p + 1) • u + q • v).vec} := by
  by_cases hlin : LinearIndependent ℝ ![u.vec, v.vec]
  · obtain ⟨w, hw_mass, hlin3⟩ :=
      exists_materialVec_eq_mass_linearIndependent_triple hn hlin
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have huw_ne : u + w ≠ 0 := fun h0 ↦ by
      have hv : (1 : ℝ) • u.vec + (0 : ℝ) • v.vec + (1 : ℝ) • w.vec = 0 := by
        simpa [MaterialVec.vec_add] using congrArg MaterialVec.vec h0
      exact one_ne_zero (linearIndependent_three_coeffs_eq_zero hlin3 hv).1
    have hqvw_ne : q • v + w ≠ 0 := fun h0 ↦ by
      have hv : (0 : ℝ) • u.vec + (q : ℝ) • v.vec + (1 : ℝ) • w.vec = 0 := by
        simpa [MaterialVec.vec_add, MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] using
          congrArg MaterialVec.vec h0
      exact one_ne_zero (linearIndependent_three_coeffs_eq_zero hlin3 hv).2.2
    have hpuqv_ne : p • u + q • v ≠ 0 := fun h0 ↦ by
      have hv : (p : ℝ) • u.vec + (q : ℝ) • v.vec + (0 : ℝ) • w.vec = 0 := by
        simpa [MaterialVec.vec_add, MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] using
          congrArg MaterialVec.vec h0
      exact hp_pos.ne' (linearIndependent_three_coeffs_eq_zero hlin3 hv).1
    have hE_mem : (F.op u w).vec ∈ Submodule.span ℝ {(u + w).vec} :=
      vec_mem_span_singleton_of_pointVec_eq huw_ne (ih_11 hw_mass.symm)
    have hF_mem : (F.op (q • v) w).vec ∈ Submodule.span ℝ {(q • v + w).vec} :=
      vec_mem_span_singleton_of_pointVec_eq hqvw_ne (ih_q1 (hmass.symm.trans hw_mass.symm))
    have hG_mem : (F.op (p • u) (q • v)).vec ∈ Submodule.span ℝ {(p • u + q • v).vec} :=
      vec_mem_span_singleton_of_pointVec_eq hpuqv_ne (ih_pq hmass)
    set D := F.op ((p + 1) • u) (q • v)
    set P := F.op D w
    have hP_AF : P = F.op ((p + 1) • u) (F.op (q • v) w) := F.op_assoc _ _ _
    have hP_EG : P = F.op (F.op u w) (F.op (p • u) (q • v)) := by
      calc P = F.op (F.op (p • u) u) (F.op (q • v) w) := by
              rw [hP_AF, op_nsmul_succ_self F p u]
        _ = F.op (F.op u w) (F.op (p • u) (q • v)) := by
              rw [F.op_comm (p • u) u, F.op_assoc u (p • u) (F.op (q • v) w),
                ← F.op_assoc (p • u) (q • v) w, F.op_comm (F.op (p • u) (q • v)) w,
                ← F.op_assoc u w (F.op (p • u) (q • v))]
    have hP_span1 : P.vec ∈
        Submodule.span ℝ {((p : ℝ) + 1) • u.vec, (q : ℝ) • v.vec + w.vec} := by
      rw [hP_AF]
      refine (Submodule.span_le.mpr ?_) (F.vec_op_mem_span ((p + 1) • u) (F.op (q • v) w))
      rintro z (rfl | rfl)
      · rw [MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
        exact Submodule.subset_span (by simp)
      · rcases Submodule.mem_span_singleton.mp hF_mem with ⟨c, hc⟩
        rw [← hc, MaterialVec.vec_add, MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hP_span2 : P.vec ∈
        Submodule.span ℝ {u.vec + w.vec, (p : ℝ) • u.vec + (q : ℝ) • v.vec} := by
      rw [hP_EG]
      refine (Submodule.span_le.mpr ?_) (F.vec_op_mem_span (F.op u w) (F.op (p • u) (q • v)))
      rintro z (rfl | rfl)
      · rcases Submodule.mem_span_singleton.mp hE_mem with ⟨c, hc⟩
        rw [← hc, MaterialVec.vec_add]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rcases Submodule.mem_span_singleton.mp hG_mem with ⟨c, hc⟩
        rw [← hc, MaterialVec.vec_add, MaterialVec.vec_nsmul, MaterialVec.vec_nsmul,
          ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hP_ceva := span_inter_ceva hlin3 hp_pos hq_pos hP_span1 hP_span2
    rcases Submodule.mem_span_singleton.mp hP_ceva with ⟨γ, hγ⟩
    have hD_uv : D.vec ∈ Submodule.span ℝ {u.vec, v.vec} := by
      refine (Submodule.span_le.mpr ?_) (F.vec_op_mem_span ((p + 1) • u) (q • v))
      rintro z (rfl | rfl)
      · rw [MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    rcases Submodule.mem_span_pair.mp hD_uv with ⟨ξ₁, ξ₂, hD_eq⟩
    have hDw_ne : D + w ≠ 0 := fun h0 ↦ by
      have hv : ξ₁ • u.vec + ξ₂ • v.vec + (1 : ℝ) • w.vec = 0 := by
        have h1 := congrArg MaterialVec.vec h0
        rwa [MaterialVec.vec_add, ← hD_eq, ← one_smul ℝ w.vec, MaterialVec.vec_zero] at h1
      exact one_ne_zero (linearIndependent_three_coeffs_eq_zero hlin3 hv).2.2
    have hP_ne : P ≠ 0 := (F.op_ne_zero_iff D w).mpr hDw_ne
    have hγ_ne : γ ≠ 0 := fun h0 ↦ hP_ne (MaterialVec.ext (by rw [← hγ, h0, zero_smul]; rfl))
    rcases Submodule.mem_span_pair.mp (F.vec_op_mem_span D w) with ⟨lam, μ, hP_Dw⟩
    have hlam_ne : lam ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, zero_add] at hP_Dw
      have hv : (γ * ((p : ℝ) + 1)) • u.vec + (γ * (q : ℝ)) • v.vec + (γ - μ) • w.vec = 0 := by
        have hsub : γ • (((p : ℝ) + 1) • u.vec + (q : ℝ) • v.vec + w.vec) - μ • w.vec = 0 :=
          sub_eq_zero.mpr (hγ.trans hP_Dw.symm)
        rw [← hsub]; module
      have h1 := (linearIndependent_three_coeffs_eq_zero hlin3 hv).1
      exact hγ_ne ((mul_eq_zero.mp h1).resolve_right (by linarith))
    have hD_solve : D.vec = (lam⁻¹ * γ) • (((p : ℝ) + 1) • u.vec + (q : ℝ) • v.vec) +
        (lam⁻¹ * (γ - μ)) • w.vec := by
      have h1 : lam • D.vec = γ • (((p : ℝ) + 1) • u.vec + (q : ℝ) • v.vec + w.vec) - μ • w.vec :=
        eq_sub_of_add_eq (hP_Dw.trans hγ.symm)
      calc D.vec = lam⁻¹ • (lam • D.vec) := (inv_smul_smul₀ hlam_ne D.vec).symm
        _ = (lam⁻¹ * γ) • (((p : ℝ) + 1) • u.vec + (q : ℝ) • v.vec) +
              (lam⁻¹ * (γ - μ)) • w.vec := by rw [h1]; module
    have hlin_D : ((lam⁻¹ * γ) * ((p : ℝ) + 1) - ξ₁) • u.vec +
        ((lam⁻¹ * γ) * (q : ℝ) - ξ₂) • v.vec + (lam⁻¹ * (γ - μ)) • w.vec = 0 := by
      have hsub := sub_eq_zero.mpr (hD_solve.symm.trans hD_eq.symm)
      rw [← hsub]; module
    rcases linearIndependent_three_coeffs_eq_zero hlin3 hlin_D with ⟨_, _, hw0⟩
    rw [hw0, zero_smul, add_zero] at hD_solve
    rw [Submodule.mem_span_singleton]
    refine ⟨lam⁻¹ * γ, ?_⟩
    rw [hD_solve, MaterialVec.vec_add, MaterialVec.vec_nsmul, MaterialVec.vec_nsmul,
      ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one]
  · rw [F.op_eq_add_of_not_linearIndependent (not_linearIndependent_nsmul hlin (p + 1) q)]
    exact Submodule.subset_span rfl

private lemma pointVec_eq_of_vec_mem_span_pos_last {G : GeometryKind} (hG : G ≠ .spherical) {n : ℕ}
    {x y : MaterialVec G n} (hx : x ≠ 0) (hy : y ≠ 0)
    (hmem : x.vec ∈ Submodule.span ℝ {y.vec}) :
    x.pointVec = y.pointVec := by
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hx_last : 0 < x.vec (Fin.last n) := by
    cases G
    · rw [← MaterialVec.mass_euclidean]; exact x.mass_pos_iff.mpr hx
    · exact False.elim (hG rfl)
    · exact ((mem_materialCone_hyperbolic_iff.mp x.mem_cone).resolve_left
        (fun h0 ↦ hx (MaterialVec.ext h0))).2
  have hy_last : 0 < y.vec (Fin.last n) := by
    cases G
    · rw [← MaterialVec.mass_euclidean]; exact y.mass_pos_iff.mpr hy
    · exact False.elim (hG rfl)
    · exact ((mem_materialCone_hyperbolic_iff.mp y.mem_cone).resolve_left
        (fun h0 ↦ hy (MaterialVec.ext h0))).2
  have hlast := congrArg (fun v : Ambient n ↦ v (Fin.last n)) hc
  simp only [PiLp.smul_apply, smul_eq_mul] at hlast
  have hc_pos : 0 < c := by nlinarith
  have hx_sc : x = MaterialVec.scaleNonneg c hc_pos.le y :=
    MaterialVec.ext (hc.symm.trans (MaterialVec.vec_scaleNonneg c hc_pos.le y).symm)
  rw [hx_sc, MaterialVec.pointVec_scaleNonneg_of_pos hc_pos]

private lemma pointVec_eq_or_neg_of_vec_mem_span_spherical {n : ℕ}
    {x y : MaterialVec .spherical n} (hx : x ≠ 0) (hy : y ≠ 0)
    (hmem : x.vec ∈ Submodule.span ℝ {y.vec}) :
    x.pointVec = y.pointVec ∨ x.pointVec = -y.pointVec := by
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have hc_ne : c ≠ 0 := fun h0 ↦ hx (MaterialVec.ext (by rw [← hc, h0, zero_smul]; rfl))
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · right
    have hx_mass : x.mass = (-c) * y.mass := by
      rw [MaterialVec.mass_spherical, MaterialVec.mass_spherical, ← hc, norm_smul,
        Real.norm_eq_abs, abs_of_neg hc_neg]
    rw [MaterialVec.pointVec_of_ne_zero hx, MaterialVec.pointVec_of_ne_zero hy, ← hc, hx_mass,
      smul_smul, ← neg_smul]
    congr 1
    have hy_ne : y.mass ≠ 0 := (y.mass_pos_iff.mpr hy).ne'
    field_simp [hc_ne, hy_ne]
  · left
    have hx_sc : x = MaterialVec.scaleNonneg c hc_pos.le y :=
      MaterialVec.ext (hc.symm.trans (MaterialVec.vec_scaleNonneg c hc_pos.le y).symm)
    rw [hx_sc, MaterialVec.pointVec_scaleNonneg_of_pos hc_pos]

private lemma pointVec_op_nsmul_of_vec_mem_span_forall {G : GeometryKind} {n : ℕ}
    (F : MassCenterSystem G n) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hspan : ∀ {x y : MaterialVec G n}, x.mass = y.mass →
      (F.op (k • x) (l • y)).vec ∈ Submodule.span ℝ {(k • x + l • y).vec})
    {u v : MaterialVec G n} (hmass : u.mass = v.mass) :
    (F.op (k • u) (l • v)).pointVec = (k • u + l • v).pointVec := by
  by_cases hlin : LinearIndependent ℝ ![u.vec, v.vec]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_ne : k • u + l • v ≠ 0 := fun h0 ↦ by
      have hv : (k : ℝ) • u.vec + (l : ℝ) • v.vec = 0 := by
        simpa [MaterialVec.vec_add, MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] using
          congrArg MaterialVec.vec h0
      have hiff := Fintype.linearIndependent_iff.mp hlin ![(k : ℝ), (l : ℝ)]
        (by simpa [Fin.sum_univ_two] using hv)
      exact hk_pos.ne' (hiff 0)
    have hop_ne : F.op (k • u) (l • v) ≠ 0 := (F.op_ne_zero_iff _ _).mpr hsum_ne
    by_cases hGs : G ≠ .spherical
    · exact pointVec_eq_of_vec_mem_span_pos_last hGs hop_ne hsum_ne (hspan hmass)
    · push Not at hGs; subst hGs
      have hu : u ≠ 0 := fun h0 ↦ hlin.ne_zero 0 (by simp [h0])
      have hv : v ≠ 0 := fun h0 ↦ hlin.ne_zero 1 (by simp [h0])
      set m := u.mass
      have hm_pos : 0 < m := u.mass_pos_iff.mpr hu
      set p := u.toModelSpace hu
      set q := v.toModelSpace hv
      set w0 : Ambient n := p.val + q.val
      have hw0_ne : w0 ≠ 0 := fun h0 ↦ by
        have hpq : (1 : ℝ) • u.vec + (1 : ℝ) • v.vec = 0 := by
          rw [one_smul, one_smul, u.vec_eq_mass_smul_pointVec, v.vec_eq_mass_smul_pointVec,
            ← hmass, ← smul_add, ← MaterialVec.val_toModelSpace hu,
            ← MaterialVec.val_toModelSpace hv]
          change m • w0 = 0; rw [h0, smul_zero]
        have hiff := Fintype.linearIndependent_iff.mp hlin ![1, 1]
          (by simpa [Fin.sum_univ_two] using hpq)
        exact one_ne_zero (hiff 0)
      have hpu_pos : 0 < 1 + ⟪p.val, q.val⟫ := by
        have hsq : 0 < ‖w0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0_ne)
        rw [← real_inner_self_eq_norm_sq] at hsq
        dsimp [w0] at hsq
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm p.val q.val,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, p.norm_val_spherical,
          q.norm_val_spherical, one_pow] at hsq
        linarith
      let chord : ℝ → Ambient n := fun t ↦ (1 - t) • p.val + t • q.val
      have hchord_w0 : ∀ t : ℝ, ⟪chord t, w0⟫ = 1 + ⟪p.val, q.val⟫ := fun t ↦ by
        simp only [chord, w0, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_comm p.val q.val, real_inner_self_eq_norm_sq, p.norm_val_spherical,
          q.norm_val_spherical]; ring
      have hchord_ne : ∀ t : ℝ, chord t ≠ 0 := fun t h0 ↦ by
        have h := hchord_w0 t; rw [h0, inner_zero_left] at h; linarith
      let qt : ℝ → ModelSpace .spherical n := fun t ↦
        ⟨‖chord t‖⁻¹ • chord t, by
          rw [mem_modelSet_spherical_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hchord_ne t))]⟩
      let vt : ℝ → MaterialVec .spherical n := fun t ↦ MaterialVec.ofMassPoint m hm_pos.le (qt t)
      have hvt_cont : Continuous vt := by
        rw [(MaterialVec.isInducing_vec .spherical n).continuous_iff]
        have hchord_cont : Continuous chord :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hqt_cont : Continuous (fun t : ℝ ↦ (qt t).val) :=
          ((continuous_norm.comp hchord_cont).inv₀
            (fun t ↦ norm_ne_zero_iff.mpr (hchord_ne t))).smul hchord_cont
        have heq_vec : MaterialVec.vec ∘ vt = fun t : ℝ ↦ m • (qt t).val :=
          funext fun t ↦ MaterialVec.vec_ofMassPoint m hm_pos.le (qt t)
        rw [heq_vec]; exact hqt_cont.const_smul m
      have hlvt_cont : Continuous (fun t : ℝ ↦ l • vt t) := by
        have heq : (fun t : ℝ ↦ l • vt t) = fun t ↦ Real.toNNReal (l : ℝ) • vt t :=
          funext fun t ↦ by
            rw [← MaterialVec.scaleNonneg_natCast,
              MaterialVec.scaleNonneg_eq_toNNReal_smul (l : ℝ) (Nat.cast_nonneg l)]
        rw [heq]; exact hvt_cont.const_smul (Real.toNNReal (l : ℝ))
      have hsum_t_w0 : ∀ t : ℝ, 0 < ⟪(k • u + l • vt t).vec, w0⟫ := fun t ↦ by
        have hnorm_pos : 0 < ‖chord t‖ := norm_pos_iff.mpr (hchord_ne t)
        rw [MaterialVec.vec_add, MaterialVec.vec_nsmul, MaterialVec.vec_nsmul,
          ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
          u.vec_eq_mass_smul_pointVec, MaterialVec.vec_ofMassPoint,
          ← MaterialVec.val_toModelSpace hu, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
        have hpw0 : ⟪p.val, w0⟫ = 1 + ⟪p.val, q.val⟫ := by simpa [chord] using hchord_w0 0
        have hqtw0 : ⟪(qt t).val, w0⟫ = ‖chord t‖⁻¹ * (1 + ⟪p.val, q.val⟫) := by
          dsimp [qt]; rw [real_inner_smul_left, hchord_w0 t]
        rw [hpw0, hqtw0]; positivity
      have hsum_t_ne : ∀ t : ℝ, k • u + l • vt t ≠ 0 := fun t h0 ↦ by
        have h := hsum_t_w0 t; rw [h0, MaterialVec.vec_zero, inner_zero_left] at h; linarith
      have hpt_w0_pos : ∀ t : ℝ, 0 < ⟪(k • u + l • vt t).pointVec, w0⟫ := fun t ↦ by
        have hm_sum_pos : 0 < (k • u + l • vt t).mass :=
          (k • u + l • vt t).mass_pos_iff.mpr (hsum_t_ne t)
        rw [MaterialVec.pointVec_of_ne_zero (hsum_t_ne t), real_inner_smul_left]
        exact mul_pos (inv_pos.mpr hm_sum_pos) (hsum_t_w0 t)
      let φ : ℝ → ℝ := fun t ↦ ⟪(F.op (k • u) (l • vt t)).vec, w0⟫
      have hφ_cont : Continuous φ :=
        ((MaterialVec.continuous_vec .spherical n).comp
          (F.continuous_op_comp continuous_const hlvt_cont)).inner continuous_const
      have hφ_ne : ∀ t : ℝ, φ t ≠ 0 := fun t ↦ by
        have hmass_vt : u.mass = (vt t).mass :=
          (MaterialVec.mass_ofMassPoint m hm_pos.le (qt t)).symm
        have hop_t : F.op (k • u) (l • vt t) ≠ 0 :=
          (F.op_ne_zero_iff _ _).mpr (hsum_t_ne t)
        have hmop_pos : 0 < (F.op (k • u) (l • vt t)).mass :=
          (F.op (k • u) (l • vt t)).mass_pos_iff.mpr hop_t
        dsimp [φ]
        rw [(F.op (k • u) (l • vt t)).vec_eq_mass_smul_pointVec, real_inner_smul_left]
        rcases pointVec_eq_or_neg_of_vec_mem_span_spherical hop_t (hsum_t_ne t)
            (hspan hmass_vt) with heq | hneg
        · rw [heq]; exact (mul_pos hmop_pos (hpt_w0_pos t)).ne'
        · rw [hneg, inner_neg_left]; linarith [mul_pos hmop_pos (hpt_w0_pos t)]
      have hvt0 : vt 0 = u := by
        have hqt0 : qt 0 = p := ModelSpace.ext (by simp [qt, chord, p.norm_val_spherical])
        rw [show vt 0 = MaterialVec.ofMassPoint m hm_pos.le (qt 0) from rfl, hqt0]
        exact MaterialVec.ext (by
          rw [MaterialVec.vec_ofMassPoint, MaterialVec.val_toModelSpace]
          exact u.vec_eq_mass_smul_pointVec.symm)
      have hφ0_pos : 0 < φ 0 := by
        dsimp [φ]
        have hdep_uu : ¬ LinearIndependent ℝ ![(k • u).vec, (l • u).vec] :=
          not_linearIndependent_nsmul (fun hli ↦ by
            have hiff := Fintype.linearIndependent_iff.mp hli ![1, -1]
              (by simp [Fin.sum_univ_two])
            exact one_ne_zero (hiff 0)) k l
        have hop0 : F.op (k • u) (l • vt 0) = k • u + l • vt 0 := by
          rw [hvt0]; exact F.op_eq_add_of_not_linearIndependent hdep_uu
        rw [hop0]; exact hsum_t_w0 0
      have hvt1 : vt 1 = v := by
        have hqt1 : qt 1 = q := ModelSpace.ext (by simp [qt, chord, q.norm_val_spherical])
        rw [show vt 1 = MaterialVec.ofMassPoint m hm_pos.le (qt 1) from rfl, hqt1]
        exact MaterialVec.ext (by
          rw [MaterialVec.vec_ofMassPoint, hmass, MaterialVec.val_toModelSpace]
          exact v.vec_eq_mass_smul_pointVec.symm)
      have hφ1_pos : 0 < φ 1 := by
        by_contra hle; push Not at hle
        have hlt : φ 1 < 0 := lt_of_le_of_ne hle (hφ_ne 1)
        rcases intermediate_value_Icc' zero_le_one hφ_cont.continuousOn ⟨hlt.le, hφ0_pos.le⟩ with
          ⟨t, _, ht0⟩
        exact hφ_ne t ht0
      rcases pointVec_eq_or_neg_of_vec_mem_span_spherical hop_ne hsum_ne
          (hspan hmass) with heq | hneg
      · exact heq
      · exfalso
        have h1 : φ 1 = -(F.op (k • u) (l • v)).mass * ⟪(k • u + l • vt 1).pointVec, w0⟫ := by
          dsimp [φ]
          rw [hvt1, (F.op (k • u) (l • v)).vec_eq_mass_smul_pointVec, hneg,
            real_inner_smul_left, inner_neg_left, ← hvt1]; ring
        have hmop_pos : 0 < (F.op (k • u) (l • v)).mass :=
          (F.op (k • u) (l • v)).mass_pos_iff.mpr hop_ne
        linarith [mul_pos hmop_pos (hpt_w0_pos 1)]
  · rw [F.op_eq_add_of_not_linearIndependent (not_linearIndependent_nsmul hlin k l)]

namespace MassCenterSystem

variable {G : GeometryKind} {n : ℕ}

private lemma pointVec_op_nsmul_aux (hn : 2 ≤ n) (F : MassCenterSystem G n) :
    ∀ S : ℕ, ∀ {k l : ℕ}, k + l = S → 1 ≤ k → 1 ≤ l →
      ∀ {u v : MaterialVec G n}, u.mass = v.mass →
        (F.op (k • u) (l • v)).pointVec = (k • u + l • v).pointVec := by
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
      intro k l hkl hk hl u v hmass
      rcases eq_or_lt_of_le hk with rfl | hk2
      · rcases eq_or_lt_of_le hl with rfl | hl2
        · simp only [one_smul]
          by_cases hab : u + v = 0
          · rw [(F.op_eq_zero_iff u v).mpr hab, hab]
          · exact F.pointVec_op_eq_pointVec_add_of_eq_mass hmass hab
        · set q := l - 1
          have hq1 : 1 ≤ q := by omega
          have hl_eq : l = q + 1 := by omega
          rw [F.op_comm, add_comm, hl_eq]
          refine pointVec_op_nsmul_of_vec_mem_span_forall F (by omega) (le_refl 1)
            (fun {x y} hxy ↦ vec_op_succ_mem_span_of_ih hn F hq1 (le_refl 1)
              (fun h ↦ by simpa using ih 2 (by omega) rfl (le_refl 1) (le_refl 1) h)
              (fun h ↦ by simpa using ih 2 (by omega) rfl (le_refl 1) (le_refl 1) h)
              (fun h ↦ ih (q + 1) (by omega) rfl hq1 (le_refl 1) h) hxy)
            hmass.symm
      · set p := k - 1
        have hp1 : 1 ≤ p := by omega
        have hk_eq : k = p + 1 := by omega
        rw [hk_eq]
        exact pointVec_op_nsmul_of_vec_mem_span_forall F (by omega) hl
          (fun {x y} hxy ↦ vec_op_succ_mem_span_of_ih hn F hp1 hl
            (fun h ↦ by simpa using ih 2 (by omega) rfl (le_refl 1) (le_refl 1) h)
            (fun h ↦ by simpa using ih (l + 1) (by omega) rfl hl (le_refl 1) h)
            (fun h ↦ ih (p + l) (by omega) rfl hp1 hl h) hxy)
          hmass

/-- Integer-mass midpoint theorem: when $n \ge 2$, for any material vectors $\mathbf{u}, \mathbf{v}$
with $m_{\mathbf{u}} = m_{\mathbf{v}}$ and any positive integers $k, l \ge 1$,
$[k \mathbf{u} \oplus l \mathbf{v}] = [k \mathbf{u} + l \mathbf{v}]$. -/
theorem pointVec_op_nsmul_eq_of_eq_mass (hn : 2 ≤ n) (F : MassCenterSystem G n)
    {u v : MaterialVec G n} (hmass : u.mass = v.mass) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (F.op (k • u) (l • v)).pointVec = (k • u + l • v).pointVec :=
  pointVec_op_nsmul_aux hn F (k + l) rfl hk hl hmass

/-- `ModelSpace`-valued integer-mass midpoint theorem: when $n \ge 2$, $m_{\mathbf{u}} =
m_{\mathbf{v}}$, $k, l \ge 1$, and $k \mathbf{u} + l \mathbf{v} \neq \mathbf{0}$,
$[k \mathbf{u} \oplus l \mathbf{v}] = [k \mathbf{u} + l \mathbf{v}]$ in `ModelSpace G n`. -/
theorem toModelSpace_op_nsmul_eq_of_eq_mass (hn : 2 ≤ n) (F : MassCenterSystem G n)
    {u v : MaterialVec G n} (hmass : u.mass = v.mass) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hab : k • u + l • v ≠ 0)
    (hop : F.op (k • u) (l • v) ≠ 0 := (F.op_ne_zero_iff _ _).mpr hab) :
    (F.op (k • u) (l • v)).toModelSpace hop = (k • u + l • v).toModelSpace hab := by
  apply ModelSpace.ext
  rw [MaterialVec.val_toModelSpace, MaterialVec.val_toModelSpace]
  exact F.pointVec_op_nsmul_eq_of_eq_mass hn hmass hk hl

/-! ### 3. Uniqueness of the Finite Mass Center System for $n \ge 2$ -/

private lemma continuous_pointVec_of_ne_zero {T : Type*} [TopologicalSpace T]
    {f : T → MaterialVec G n} (hf : Continuous f) (hne : ∀ t, f t ≠ 0) :
    Continuous (fun t ↦ (f t).pointVec) := by
  have heq : (fun t ↦ (f t).pointVec) = fun t ↦ ((f t).mass)⁻¹ • (f t).vec :=
    funext fun t ↦ MaterialVec.pointVec_of_ne_zero (hne t)
  rw [heq]
  exact (((MaterialVec.continuous_mass G n).comp hf).inv₀
    (fun t ↦ ((f t).mass_pos_iff.mpr (hne t)).ne')).smul
    ((MaterialVec.continuous_vec G n).comp hf)

/-- Bracket equality for all material vector pairs when $n \ge 2$:
$[\mathbf{a} \oplus \mathbf{b}] = [\mathbf{a} + \mathbf{b}]$. -/
theorem pointVec_op_eq_pointVec_add (hn : 2 ≤ n) (F : MassCenterSystem G n)
    (a b : MaterialVec G n) :
    (F.op a b).pointVec = (a + b).pointVec := by
  by_cases hlin : LinearIndependent ℝ ![a.vec, b.vec]
  · have ha : a ≠ 0 := fun h0 ↦ hlin.ne_zero 0 (by simp [h0])
    have hb : b ≠ 0 := fun h0 ↦ hlin.ne_zero 1 (by simp [h0])
    have hma_pos : 0 < a.mass := a.mass_pos_iff.mpr ha
    have hmb_pos : 0 < b.mass := b.mass_pos_iff.mpr hb
    let b' : MaterialVec G n := MaterialVec.ofMassPoint a.mass a.mass_nonneg (b.toModelSpace hb)
    have hb'_mass : a.mass = b'.mass :=
      (MaterialVec.mass_ofMassPoint a.mass a.mass_nonneg _).symm
    set r : ℝ := b.mass / a.mass
    have hr_pos : 0 < r := div_pos hmb_pos hma_pos
    have hb_eq : Real.toNNReal r • b' = b := by
      rw [← MaterialVec.scaleNonneg_eq_toNNReal_smul r hr_pos.le b']
      apply MaterialVec.ext
      rw [MaterialVec.vec_scaleNonneg, MaterialVec.vec_ofMassPoint, MaterialVec.val_toModelSpace,
        smul_smul, div_mul_cancel₀ _ hma_pos.ne', ← b.vec_eq_mass_smul_pointVec]
    have hlin_ab' : LinearIndependent ℝ ![a.vec, b'.vec] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hb'_vec : b'.vec = r⁻¹ • b.vec := by
        rw [← hb_eq, MaterialVec.vec_smul_nnreal, Real.coe_toNNReal r hr_pos.le, smul_smul,
          inv_mul_cancel₀ hr_pos.ne', one_smul]
      rw [hb'_vec, smul_smul] at hc
      have hiff := Fintype.linearIndependent_iff.mp hlin ![c 0, c 1 * r⁻¹]
        (by simpa [Fin.sum_univ_two] using hc)
      intro i
      fin_cases i
      · exact hiff 0
      · exact (mul_eq_zero.mp (hiff 1)).resolve_right (inv_ne_zero hr_pos.ne')
    have hsum_ne : ∀ s : ℝ, a + Real.toNNReal s • b' ≠ 0 := fun s h0 ↦ by
      have hv : (1 : ℝ) • a.vec + (Real.toNNReal s : ℝ) • b'.vec = 0 := by
        simpa [MaterialVec.vec_add, MaterialVec.vec_smul_nnreal] using
          congrArg MaterialVec.vec h0
      have hiff := Fintype.linearIndependent_iff.mp hlin_ab' ![1, (Real.toNNReal s : ℝ)]
        (by simpa [Fin.sum_univ_two] using hv)
      exact one_ne_zero (hiff 0)
    have hop_ne : ∀ s : ℝ, F.op a (Real.toNNReal s • b') ≠ 0 :=
      fun s ↦ (F.op_ne_zero_iff _ _).mpr (hsum_ne s)
    let g₁ : ℝ → Ambient n := fun s ↦ (F.op a (Real.toNNReal s • b')).pointVec
    let g₂ : ℝ → Ambient n := fun s ↦ (a + Real.toNNReal s • b').pointVec
    have hg₁_cont : Continuous g₁ :=
      continuous_pointVec_of_ne_zero
        (F.continuous_op_comp continuous_const (continuous_real_toNNReal.smul continuous_const))
        hop_ne
    have hg₂_cont : Continuous g₂ :=
      continuous_pointVec_of_ne_zero
        (continuous_const.add (continuous_real_toNNReal.smul continuous_const))
        hsum_ne
    have hrat : ∀ (k l : ℕ), 1 ≤ k → 1 ≤ l → g₁ ((l : ℝ) / (k : ℝ)) = g₂ ((l : ℝ) / (k : ℝ)) :=
      fun k l hk hl ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiv_nonneg : 0 ≤ (l : ℝ) / (k : ℝ) := by positivity
        dsimp [g₁, g₂]
        rw [← MaterialVec.scaleNonneg_eq_toNNReal_smul ((l : ℝ) / (k : ℝ)) hdiv_nonneg b']
        set sc := MaterialVec.scaleNonneg ((l : ℝ) / (k : ℝ)) hdiv_nonneg b'
        have hka : MaterialVec.scaleNonneg (k : ℝ) hk_pos.le a = k • a :=
          MaterialVec.scaleNonneg_natCast k a
        have hksc : MaterialVec.scaleNonneg (k : ℝ) hk_pos.le sc = l • b' := by
          apply MaterialVec.ext
          rw [MaterialVec.vec_scaleNonneg, MaterialVec.vec_scaleNonneg, MaterialVec.vec_nsmul,
            ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hk_pos.ne']
        have hlhs : (F.op a sc).pointVec = (F.op (k • a) (l • b')).pointVec := by
          rw [← MaterialVec.pointVec_scaleNonneg_of_pos hk_pos (F.op a sc),
            ← F.op_scaleNonneg (k : ℝ) hk_pos.le a sc, hka, hksc]
        have hrhs : (a + sc).pointVec = (k • a + l • b').pointVec := by
          rw [← MaterialVec.pointVec_scaleNonneg_of_pos hk_pos (a + sc),
            MaterialVec.scaleNonneg_add_right, hka, hksc]
        rw [hlhs, hrhs]
        exact F.pointVec_op_nsmul_eq_of_eq_mass hn hb'_mass hk hl
    let seq : ℕ → ℝ := fun m ↦ ((⌊r * (m + 1 : ℝ)⌋₊ + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
    have hseq_eq : ∀ m : ℕ, g₁ (seq m) = g₂ (seq m) := fun m ↦
      hrat (m + 1) (⌊r * (m + 1 : ℝ)⌋₊ + 1) (by omega) (by omega)
    have hseq_lim : Tendsto seq atTop (𝓝 r) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ : ℕ ↦ r) (h := fun m : ℕ ↦ r + 1 / (m + 1 : ℝ))
        tendsto_const_nhds
        (by simpa [add_zero] using
          (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun m ↦ ?_) (fun m ↦ ?_)
      · dsimp [seq]
        push_cast
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hm_pos]
        exact (Nat.lt_floor_add_one (r * ((m : ℝ) + 1))).le
      · dsimp [seq]
        push_cast
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hm_pos]
        have hle := Nat.floor_le (mul_nonneg hr_pos.le hm_pos.le)
        have hmul : (r + 1 / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = r * ((m : ℝ) + 1) + 1 := by
          field_simp [hm_pos.ne']
        linarith
    have hlim1 : Tendsto (fun m ↦ g₁ (seq m)) atTop (𝓝 (g₁ r)) :=
      (hg₁_cont.tendsto r).comp hseq_lim
    have hlim2 : Tendsto (fun m ↦ g₂ (seq m)) atTop (𝓝 (g₂ r)) :=
      (hg₂_cont.tendsto r).comp hseq_lim
    simp only [hseq_eq] at hlim1
    have heq_r : g₁ r = g₂ r := tendsto_nhds_unique hlim1 hlim2
    simpa [g₁, g₂, hb_eq] using heq_r
  · rw [F.op_eq_add_of_not_linearIndependent hlin]

private lemma exists_pos_scale_of_pointVec_op_eq (hn : 2 ≤ n) (F : MassCenterSystem G n)
    {x y : MaterialVec G n} (hxy : x + y ≠ 0) :
    ∃ (k : ℝ) (hk : 0 < k), F.op x y = MaterialVec.scaleNonneg k hk.le (x + y) := by
  have hop : F.op x y ≠ 0 := (F.op_ne_zero_iff x y).mpr hxy
  have hm_op : 0 < (F.op x y).mass := (F.op x y).mass_pos_iff.mpr hop
  have hm_sum : 0 < (x + y).mass := (x + y).mass_pos_iff.mpr hxy
  refine ⟨(F.op x y).mass / (x + y).mass, div_pos hm_op hm_sum, ?_⟩
  apply MaterialVec.ext
  rw [MaterialVec.vec_scaleNonneg, (F.op x y).vec_eq_mass_smul_pointVec,
    F.pointVec_op_eq_pointVec_add hn x y, MaterialVec.pointVec_of_ne_zero hxy, smul_smul,
    div_eq_mul_inv]

/-- Binary additivity of any mass center system when $n \ge 2$:
$\mathbf{a} \oplus \mathbf{b} = \mathbf{a} + \mathbf{b}$ for all material vectors $\mathbf{a},
\mathbf{b}$. -/
theorem op_eq_add (hn : 2 ≤ n) (F : MassCenterSystem G n) (a b : MaterialVec G n) :
    F.op a b = a + b := by
  by_cases hlin : LinearIndependent ℝ ![a.vec, b.vec]
  · obtain ⟨r, hr_lin⟩ := exists_modelSpace_linearIndependent_triple (G := G) hn hlin
    let c : MaterialVec G n := MaterialVec.ofMassPoint 1 zero_le_one r
    have hlin3 : LinearIndependent ℝ ![a.vec, b.vec, c.vec] := by
      simpa [c] using hr_lin
    have hab_ne : a + b ≠ 0 := fun h0 ↦ by
      have hv : (1 : ℝ) • a.vec + (1 : ℝ) • b.vec + (0 : ℝ) • c.vec = 0 := by
        simpa [MaterialVec.vec_add] using congrArg MaterialVec.vec h0
      exact one_ne_zero (linearIndependent_three_coeffs_eq_zero hlin3 hv).1
    obtain ⟨k₁, hk₁_pos, hk₁_eq⟩ := F.exists_pos_scale_of_pointVec_op_eq hn hab_ne
    have hop_ab_c_ne : F.op a b + c ≠ 0 := fun h0 ↦ by
      have hv : k₁ • a.vec + k₁ • b.vec + (1 : ℝ) • c.vec = 0 := by
        have h1 := congrArg MaterialVec.vec h0
        rw [MaterialVec.vec_add, hk₁_eq, MaterialVec.vec_scaleNonneg, MaterialVec.vec_add,
          smul_add, ← one_smul ℝ c.vec] at h1
        exact h1
      exact one_ne_zero (linearIndependent_three_coeffs_eq_zero hlin3 hv).2.2
    obtain ⟨k₂, hk₂_pos, hk₂_eq⟩ := F.exists_pos_scale_of_pointVec_op_eq hn hop_ab_c_ne
    have hbc_ne : b + c ≠ 0 := fun h0 ↦ by
      have hv : (0 : ℝ) • a.vec + (1 : ℝ) • b.vec + (1 : ℝ) • c.vec = 0 := by
        simpa [MaterialVec.vec_add] using congrArg MaterialVec.vec h0
      exact one_ne_zero (linearIndependent_three_coeffs_eq_zero hlin3 hv).2.1
    obtain ⟨l₁, hl₁_pos, hl₁_eq⟩ := F.exists_pos_scale_of_pointVec_op_eq hn hbc_ne
    have ha_op_bc_ne : a + F.op b c ≠ 0 := fun h0 ↦ by
      have hv : (1 : ℝ) • a.vec + l₁ • b.vec + l₁ • c.vec = 0 := by
        have h1 := congrArg MaterialVec.vec h0
        rw [MaterialVec.vec_add, hl₁_eq, MaterialVec.vec_scaleNonneg, MaterialVec.vec_add,
          smul_add, ← one_smul ℝ a.vec, ← add_assoc] at h1
        exact h1
      exact one_ne_zero (linearIndependent_three_coeffs_eq_zero hlin3 hv).1
    obtain ⟨l₂, _, hl₂_eq⟩ := F.exists_pos_scale_of_pointVec_op_eq hn ha_op_bc_ne
    have hassoc_vec := congrArg MaterialVec.vec (F.op_assoc a b c)
    rw [hk₂_eq, hl₂_eq, MaterialVec.vec_scaleNonneg, MaterialVec.vec_scaleNonneg,
      MaterialVec.vec_add, MaterialVec.vec_add, hk₁_eq, hl₁_eq, MaterialVec.vec_scaleNonneg,
      MaterialVec.vec_scaleNonneg, MaterialVec.vec_add, MaterialVec.vec_add] at hassoc_vec
    have hcomb : (k₂ * k₁ - l₂) • a.vec + (k₂ * k₁ - l₂ * l₁) • b.vec +
        (k₂ - l₂ * l₁) • c.vec = 0 := by
      have hsub := sub_eq_zero.mpr hassoc_vec
      rw [← hsub]; module
    rcases linearIndependent_three_coeffs_eq_zero hlin3 hcomb with ⟨_, heq2, heq3⟩
    have hk₁_one : k₁ = 1 := by
      have hmul : k₂ * k₁ = k₂ * 1 := by linarith
      exact mul_left_cancel₀ hk₂_pos.ne' hmul
    rw [hk₁_eq]
    exact MaterialVec.ext (by rw [MaterialVec.vec_scaleNonneg, hk₁_one, one_smul])
  · exact F.op_eq_add_of_not_linearIndependent hlin

/-- Uniqueness of the finite mass center system when $n \ge 2$: every `F : MassCenterSystem G n`
equals `canonicalMassCenterSystem G n`. -/
theorem eq_canonicalMassCenterSystem (hn : 2 ≤ n) (F : MassCenterSystem G n) :
    F = canonicalMassCenterSystem G n :=
  MassCenterSystem.ext_op fun a b ↦ (F.op_eq_add hn a b).trans
    (canonicalMassCenterSystem_op a b).symm

/-- Explicit $N$-ary additive evaluation formula when $n \ge 2$:
$\mathbf{a}_1 \oplus \dots \oplus \mathbf{a}_N = \mathbf{a}_1 + \dots + \mathbf{a}_N$ for every
`F : MassCenterSystem G n`. -/
theorem eval_eq_sum (hn : 2 ≤ n) (F : MassCenterSystem G n) {N : ℕ} (hN : 1 ≤ N)
    (a : Fin N → MaterialVec G n) :
    F.eval hN a = ∑ i, a i := by
  rw [F.eq_canonicalMassCenterSystem hn, canonicalMassCenterSystem_eval]

end MassCenterSystem

/-- For $n \ge 2$, `MassCenterSystem G n` has a unique element, namely
`canonicalMassCenterSystem G n`. -/
@[instance_reducible]
def uniqueMassCenterSystem (G : GeometryKind) {n : ℕ} (hn : 2 ≤ n) :
    Unique (MassCenterSystem G n) where
  default := canonicalMassCenterSystem G n
  uniq F := F.eq_canonicalMassCenterSystem hn

/-- For $n \ge 2$, any two finite mass center systems on `ModelSpace G n` are equal. -/
theorem subsingleton_massCenterSystem (G : GeometryKind) {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (MassCenterSystem G n) :=
  (uniqueMassCenterSystem G hn).instSubsingleton

/-! ### 4. Two-Point Centered Mass, Geodesic Lever Law, and Mass Deviation -/

namespace MaterialVec

variable {G : GeometryKind} {n : ℕ}

/-- In Euclidean geometry, the mass of a sum of two material vectors equals the sum of their
masses. -/
@[grind =] theorem mass_add_euclidean (a b : MaterialVec .euclidean n) :
    (a + b).mass = a.mass + b.mass := by
  simp

/-- Squared mass of $\mathbf{a} + \mathbf{b}$ in terms of the geodesic distance
$d = d([\mathbf{a}], [\mathbf{b}])$:
$m_{\mathbf{a} + \mathbf{b}}^2 = m_{\mathbf{a}}^2 + m_{\mathbf{b}}^2 +
2 m_{\mathbf{a}} m_{\mathbf{b}} \cos_X d$. -/
theorem mass_add_sq {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a + b).mass ^ 2 = a.mass ^ 2 + b.mass ^ 2 +
      2 * a.mass * b.mass * cosX G (dist (a.toModelSpace ha) (b.toModelSpace hb)) := by
  cases G
  · rw [mass_add_euclidean, cosX_euclidean]; ring
  · have hsum := (a + b).ambientBilin_vec_self (by decide)
    have ha_self := a.ambientBilin_vec_self (by decide)
    have hb_self := b.ambientBilin_vec_self (by decide)
    have hab_cos := mass_mul_mass_mul_cosX_dist (by decide : GeometryKind.spherical ≠ .euclidean)
      ha hb
    rw [vec_add, ambientBilin_add_self, ha_self, hb_self] at hsum
    simp only [deltaSign_spherical, one_mul] at hsum hab_cos
    linarith
  · have hsum := (a + b).ambientBilin_vec_self (by decide)
    have ha_self := a.ambientBilin_vec_self (by decide)
    have hb_self := b.ambientBilin_vec_self (by decide)
    have hab_cos := mass_mul_mass_mul_cosX_dist (by decide : GeometryKind.hyperbolic ≠ .euclidean)
      ha hb
    rw [vec_add, ambientBilin_add_self, ha_self, hb_self] at hsum
    simp only [deltaSign_hyperbolic] at hsum hab_cos
    linarith

/-- Centered mass of two material vectors in terms of their geodesic separation $d$:
$m_{\mathbf{a} + \mathbf{b}} = \sqrt{m_{\mathbf{a}}^2 + m_{\mathbf{b}}^2 +
2 m_{\mathbf{a}} m_{\mathbf{b}} \cos_X d}$. -/
theorem mass_add_eq_sqrt {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a + b).mass = Real.sqrt (a.mass ^ 2 + b.mass ^ 2 +
      2 * a.mass * b.mass * cosX G (dist (a.toModelSpace ha) (b.toModelSpace hb))) := by
  rw [← mass_add_sq ha hb, Real.sqrt_sq (a + b).mass_nonneg]

/-- Projection formula for the centered mass of two material vectors:
$m_{\mathbf{a} + \mathbf{b}} = m_{\mathbf{a}} \cos_X d_1 + m_{\mathbf{b}} \cos_X d_2$, where
$d_1 = d([\mathbf{a}], [\mathbf{a} + \mathbf{b}])$ and
$d_2 = d([\mathbf{b}], [\mathbf{a} + \mathbf{b}])$. -/
theorem mass_add_eq_sum_mul_cosX {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) :
    (a + b).mass =
      a.mass * cosX G (dist (a.toModelSpace ha) ((a + b).toModelSpace hab)) +
        b.mass * cosX G (dist (b.toModelSpace hb) ((a + b).toModelSpace hab)) := by
  cases G
  · simp
  · have hM_pos : 0 < (a + b).mass := (a + b).mass_pos_iff.mpr hab
    have hsum := (a + b).ambientBilin_vec_self (by decide)
    have hd1 := mass_mul_mass_mul_cosX_dist (by decide : GeometryKind.spherical ≠ .euclidean) ha hab
    have hd2 := mass_mul_mass_mul_cosX_dist (by decide : GeometryKind.spherical ≠ .euclidean) hb hab
    have hexp : ambientBilin .spherical n (a + b).vec (a + b).vec =
        ambientBilin .spherical n a.vec (a + b).vec +
          ambientBilin .spherical n b.vec (a + b).vec := by
      conv_lhs => rw [show ambientBilin .spherical n (a + b).vec (a + b).vec =
        (ambientBilin .spherical n (a.vec + b.vec)) (a + b).vec from rfl]
      rw [map_add (ambientBilin .spherical n) a.vec b.vec, LinearMap.add_apply]
    rw [hexp] at hsum
    simp only [deltaSign_spherical, one_mul] at hsum hd1 hd2
    have hmul : (a + b).mass * (a + b).mass =
        (a + b).mass *
          (a.mass * cosX .spherical (dist (a.toModelSpace ha) ((a + b).toModelSpace hab)) +
            b.mass * cosX .spherical (dist (b.toModelSpace hb) ((a + b).toModelSpace hab))) := by
      nlinarith
    exact mul_left_cancel₀ hM_pos.ne' hmul
  · have hM_pos : 0 < (a + b).mass := (a + b).mass_pos_iff.mpr hab
    have hsum := (a + b).ambientBilin_vec_self (by decide)
    have hd1 :=
      mass_mul_mass_mul_cosX_dist (by decide : GeometryKind.hyperbolic ≠ .euclidean) ha hab
    have hd2 :=
      mass_mul_mass_mul_cosX_dist (by decide : GeometryKind.hyperbolic ≠ .euclidean) hb hab
    have hexp : ambientBilin .hyperbolic n (a + b).vec (a + b).vec =
        ambientBilin .hyperbolic n a.vec (a + b).vec +
          ambientBilin .hyperbolic n b.vec (a + b).vec := by
      conv_lhs => rw [show ambientBilin .hyperbolic n (a + b).vec (a + b).vec =
        (ambientBilin .hyperbolic n (a.vec + b.vec)) (a + b).vec from rfl]
      rw [map_add (ambientBilin .hyperbolic n) a.vec b.vec, LinearMap.add_apply]
    rw [hexp] at hsum
    simp only [deltaSign_hyperbolic] at hsum hd1 hd2
    have hmul : (a + b).mass * (a + b).mass =
        (a + b).mass *
          (a.mass * cosX .hyperbolic (dist (a.toModelSpace ha) ((a + b).toModelSpace hab)) +
            b.mass * cosX .hyperbolic (dist (b.toModelSpace hb) ((a + b).toModelSpace hab))) := by
      nlinarith
    exact mul_left_cancel₀ hM_pos.ne' hmul

private lemma mul_cosX_dist_toModelSpace_add {G : GeometryKind} (hG : G ≠ .euclidean)
    {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    (a + b).mass * cosX G (dist (a.toModelSpace ha) ((a + b).toModelSpace hab)) =
      a.mass + b.mass * cosX G (dist (a.toModelSpace ha) (b.toModelSpace hb)) := by
  have hma_pos : 0 < a.mass := a.mass_pos_iff.mpr ha
  have hd1 := mass_mul_mass_mul_cosX_dist hG ha hab
  have hd := mass_mul_mass_mul_cosX_dist hG ha hb
  have ha_self := a.ambientBilin_vec_self hG
  rw [vec_add, map_add, mul_add, ha_self, ← hd] at hd1
  have h1 : a.mass *
        ((a + b).mass * cosX G (dist (a.toModelSpace ha) ((a + b).toModelSpace hab))) =
      a.mass * (a.mass + b.mass * cosX G (dist (a.toModelSpace ha) (b.toModelSpace hb))) := by
    have hsq := deltaSign_mul_self G
    nlinarith
  exact mul_left_cancel₀ hma_pos.ne' h1

private lemma sinX_dist_nonneg {G : GeometryKind} (hG : G ≠ .euclidean)
    (p q : ModelSpace G n) : 0 ≤ sinX G (dist p q) := by
  cases G
  · exact False.elim (hG rfl)
  · rw [sinX_spherical]
    exact Real.sin_nonneg_of_mem_Icc (ModelSpace.dist_spherical_mem_Icc p q)
  · rw [sinX_hyperbolic]
    exact Real.sinh_nonneg_iff.mpr dist_nonneg

private lemma mul_sinX_dist_toModelSpace_add {G : GeometryKind} (hG : G ≠ .euclidean)
    {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    (a + b).mass * sinX G (dist (a.toModelSpace ha) ((a + b).toModelSpace hab)) =
      b.mass * sinX G (dist (a.toModelSpace ha) (b.toModelSpace hb)) := by
  set d := dist (a.toModelSpace ha) (b.toModelSpace hb)
  set d₁ := dist (a.toModelSpace ha) ((a + b).toModelSpace hab)
  have hM_nonneg : 0 ≤ (a + b).mass := (a + b).mass_nonneg
  have hmb_nonneg : 0 ≤ b.mass := b.mass_nonneg
  have hs1 : 0 ≤ sinX G d₁ := sinX_dist_nonneg hG _ _
  have hsd : 0 ≤ sinX G d := sinX_dist_nonneg hG _ _
  have hcos1 := mul_cosX_dist_toModelSpace_add hG ha hb hab
  have hM_sq := mass_add_sq ha hb
  have hp1 := cosX_sq_add_deltaSign_mul_sinX_sq hG d₁
  have hpd := cosX_sq_add_deltaSign_mul_sinX_sq hG d
  have hdelta_eq : deltaSign G * ((a + b).mass * sinX G d₁) ^ 2 =
      deltaSign G * (b.mass * sinX G d) ^ 2 := by
    calc deltaSign G * ((a + b).mass * sinX G d₁) ^ 2
        = (a + b).mass ^ 2 * (deltaSign G * sinX G d₁ ^ 2) := by ring
      _ = (a + b).mass ^ 2 * (1 - cosX G d₁ ^ 2) := by rw [← hp1]; ring
      _ = (a + b).mass ^ 2 - ((a + b).mass * cosX G d₁) ^ 2 := by ring
      _ = (a.mass ^ 2 + b.mass ^ 2 + 2 * a.mass * b.mass * cosX G d) -
            (a.mass + b.mass * cosX G d) ^ 2 := by rw [hM_sq, hcos1]
      _ = b.mass ^ 2 * (1 - cosX G d ^ 2) := by ring
      _ = b.mass ^ 2 * (deltaSign G * sinX G d ^ 2) := by rw [← hpd]; ring
      _ = deltaSign G * (b.mass * sinX G d) ^ 2 := by ring
  have hsq : ((a + b).mass * sinX G d₁) ^ 2 = (b.mass * sinX G d) ^ 2 :=
    mul_left_cancel₀ (deltaSign_ne_zero G) hdelta_eq
  exact (sq_eq_sq₀ (mul_nonneg hM_nonneg hs1) (mul_nonneg hmb_nonneg hsd)).mp hsq

private lemma pointVec_sub_barycenter_euclidean {a b : MaterialVec .euclidean n}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    a.pointVec - (a + b).pointVec =
        (b.mass / (a.mass + b.mass)) • (a.pointVec - b.pointVec) ∧
      b.pointVec - (a + b).pointVec =
        -((a.mass / (a.mass + b.mass)) • (a.pointVec - b.pointVec)) := by
  have hma_pos : 0 < a.mass := a.mass_pos_iff.mpr ha
  have hmb_pos : 0 < b.mass := b.mass_pos_iff.mpr hb
  set M := a.mass + b.mass
  have hM_pos : 0 < M := add_pos hma_pos hmb_pos
  rw [pointVec_of_ne_zero hab, vec_add, a.vec_eq_mass_smul_pointVec, b.vec_eq_mass_smul_pointVec,
    mass_add_euclidean]
  constructor
  · have hM_id : (1 : ℝ) - M⁻¹ * a.mass = b.mass / M := by
      dsimp [M]; field_simp [hM_pos.ne']; ring
    rw [smul_add, smul_smul, smul_smul, smul_sub]
    have hcomb : a.pointVec - ((M⁻¹ * a.mass) • a.pointVec + (M⁻¹ * b.mass) • b.pointVec) =
        (1 - M⁻¹ * a.mass) • a.pointVec - (M⁻¹ * b.mass) • b.pointVec := by module
    rw [hcomb, hM_id, div_eq_mul_inv, mul_comm b.mass M⁻¹]
  · have hM_id : (1 : ℝ) - M⁻¹ * b.mass = a.mass / M := by
      dsimp [M]; field_simp [hM_pos.ne']; ring
    rw [smul_add, smul_smul, smul_smul, smul_sub, neg_sub]
    have hcomb : b.pointVec - ((M⁻¹ * a.mass) • a.pointVec + (M⁻¹ * b.mass) • b.pointVec) =
        (1 - M⁻¹ * b.mass) • b.pointVec - (M⁻¹ * a.mass) • a.pointVec := by module
    rw [hcomb, hM_id, div_eq_mul_inv, mul_comm a.mass M⁻¹]

/-- Geodesic betweenness identity for two material points and their mass center:
$d([\mathbf{a}], [\mathbf{a} + \mathbf{b}]) + d([\mathbf{b}], [\mathbf{a} + \mathbf{b}]) =
d([\mathbf{a}], [\mathbf{b}])$. -/
theorem dist_add_dist_toModelSpace_add {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) :
    dist (a.toModelSpace ha) ((a + b).toModelSpace hab) +
      dist (b.toModelSpace hb) ((a + b).toModelSpace hab) =
      dist (a.toModelSpace ha) (b.toModelSpace hb) := by
  have hma_pos : 0 < a.mass := a.mass_pos_iff.mpr ha
  have hmb_pos : 0 < b.mass := b.mass_pos_iff.mpr hb
  have hM_pos : 0 < (a + b).mass := (a + b).mass_pos_iff.mpr hab
  cases G
  · rw [ModelSpace.dist_euclidean_eq, ModelSpace.dist_euclidean_eq, ModelSpace.dist_euclidean_eq,
      val_toModelSpace, val_toModelSpace, val_toModelSpace]
    rcases pointVec_sub_barycenter_euclidean ha hb hab with ⟨h1, h2⟩
    set M := a.mass + b.mass
    have hM_pos' : 0 < M := add_pos hma_pos hmb_pos
    rw [h1, h2, norm_neg, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg hmb_pos.le hM_pos'.le),
      Real.norm_of_nonneg (div_nonneg hma_pos.le hM_pos'.le), ← add_mul]
    have hsum1 : b.mass / M + a.mass / M = 1 := by
      dsimp [M]; field_simp [hM_pos'.ne']; ring
    rw [hsum1, one_mul]
  · have hG : GeometryKind.spherical ≠ .euclidean := by decide
    have hab_symm : b + a ≠ 0 := by rwa [add_comm]
    have hc_eq : (b + a).toModelSpace hab_symm = (a + b).toModelSpace hab :=
      ModelSpace.ext (by simp [add_comm])
    have hcos1 := mul_cosX_dist_toModelSpace_add hG ha hb hab
    have hsin1 := mul_sinX_dist_toModelSpace_add hG ha hb hab
    have hcos2 := mul_cosX_dist_toModelSpace_add hG hb ha hab_symm
    have hsin2 := mul_sinX_dist_toModelSpace_add hG hb ha hab_symm
    rw [hc_eq, add_comm b a, dist_comm (b.toModelSpace hb) (a.toModelSpace ha)] at hcos2 hsin2
    set d := dist (a.toModelSpace ha) (b.toModelSpace hb)
    set d₁ := dist (a.toModelSpace ha) ((a + b).toModelSpace hab)
    set d₂ := dist (b.toModelSpace hb) ((a + b).toModelSpace hab)
    simp only [cosX_spherical, sinX_spherical] at hcos1 hsin1 hcos2 hsin2
    have hM_sq := mass_add_sq ha hb
    simp only [cosX_spherical] at hM_sq
    have hpyth := Real.cos_sq_add_sin_sq d
    have hcos_sum : (a + b).mass ^ 2 * Real.cos (d₁ + d₂) = (a + b).mass ^ 2 * Real.cos d := by
      rw [Real.cos_add]
      calc (a + b).mass ^ 2 * (Real.cos d₁ * Real.cos d₂ - Real.sin d₁ * Real.sin d₂)
          = ((a + b).mass * Real.cos d₁) * ((a + b).mass * Real.cos d₂) -
              ((a + b).mass * Real.sin d₁) * ((a + b).mass * Real.sin d₂) := by ring
        _ = (a.mass + b.mass * Real.cos d) * (b.mass + a.mass * Real.cos d) -
              (b.mass * Real.sin d) * (a.mass * Real.sin d) := by
              rw [hcos1, hcos2, hsin1, hsin2]
        _ = (a.mass ^ 2 + b.mass ^ 2) * Real.cos d +
              a.mass * b.mass * (1 + Real.cos d ^ 2 - Real.sin d ^ 2) := by ring
        _ = (a.mass ^ 2 + b.mass ^ 2 + 2 * a.mass * b.mass * Real.cos d) * Real.cos d := by
              linear_combination (-a.mass * b.mass) * hpyth
        _ = (a + b).mass ^ 2 * Real.cos d := by rw [hM_sq]
    have hcos_eq : Real.cos (d₁ + d₂) = Real.cos d :=
      mul_left_cancel₀ (pow_ne_zero 2 hM_pos.ne') hcos_sum
    have hsin_sum : (a + b).mass ^ 2 * Real.sin (d₁ + d₂) = (a + b).mass ^ 2 * Real.sin d := by
      rw [Real.sin_add]
      calc (a + b).mass ^ 2 * (Real.sin d₁ * Real.cos d₂ + Real.cos d₁ * Real.sin d₂)
          = ((a + b).mass * Real.sin d₁) * ((a + b).mass * Real.cos d₂) +
              ((a + b).mass * Real.cos d₁) * ((a + b).mass * Real.sin d₂) := by ring
        _ = (b.mass * Real.sin d) * (b.mass + a.mass * Real.cos d) +
              (a.mass + b.mass * Real.cos d) * (a.mass * Real.sin d) := by
              rw [hsin1, hcos2, hcos1, hsin2]
        _ = (a + b).mass ^ 2 * Real.sin d := by rw [hM_sq]; ring
    have hsin_eq : Real.sin (d₁ + d₂) = Real.sin d :=
      mul_left_cancel₀ (pow_ne_zero 2 hM_pos.ne') hsin_sum
    have hd_Icc := ModelSpace.dist_spherical_mem_Icc (a.toModelSpace ha) (b.toModelSpace hb)
    have hd1_Icc := ModelSpace.dist_spherical_mem_Icc (a.toModelSpace ha)
      ((a + b).toModelSpace hab)
    have hd2_Icc := ModelSpace.dist_spherical_mem_Icc (b.toModelSpace hb)
      ((a + b).toModelSpace hab)
    have hsin_nonneg : 0 ≤ Real.sin (d₁ + d₂) := by
      rw [hsin_eq]; exact Real.sin_nonneg_of_mem_Icc hd_Icc
    have hsum_le_pi : d₁ + d₂ ≤ Real.pi := by
      by_contra hgt; push Not at hgt
      have hle_2pi : d₁ + d₂ ≤ 2 * Real.pi := by linarith [hd1_Icc.2, hd2_Icc.2]
      rcases eq_or_lt_of_le hle_2pi with heq_2pi | hlt_2pi
      · have hd1_pi : d₁ = Real.pi := by linarith [hd1_Icc.2, hd2_Icc.2]
        have hd2_pi : d₂ = Real.pi := by linarith [hd1_Icc.2, hd2_Icc.2]
        have hproj := mass_add_eq_sum_mul_cosX ha hb hab
        simp only [cosX_spherical] at hproj
        change (a + b).mass = a.mass * Real.cos d₁ + b.mass * Real.cos d₂ at hproj
        rw [hd1_pi, hd2_pi, Real.cos_pi] at hproj
        linarith
      · have hpos_sin : 0 < Real.sin (d₁ + d₂ - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hpos_sin
        linarith
    exact Real.injOn_cos ⟨add_nonneg hd1_Icc.1 hd2_Icc.1, hsum_le_pi⟩ hd_Icc hcos_eq
  · have hG : GeometryKind.hyperbolic ≠ .euclidean := by decide
    have hab_symm : b + a ≠ 0 := by rwa [add_comm]
    have hc_eq : (b + a).toModelSpace hab_symm = (a + b).toModelSpace hab :=
      ModelSpace.ext (by simp [add_comm])
    have hcos1 := mul_cosX_dist_toModelSpace_add hG ha hb hab
    have hsin1 := mul_sinX_dist_toModelSpace_add hG ha hb hab
    have hcos2 := mul_cosX_dist_toModelSpace_add hG hb ha hab_symm
    have hsin2 := mul_sinX_dist_toModelSpace_add hG hb ha hab_symm
    rw [hc_eq, add_comm b a, dist_comm (b.toModelSpace hb) (a.toModelSpace ha)] at hcos2 hsin2
    set d := dist (a.toModelSpace ha) (b.toModelSpace hb)
    set d₁ := dist (a.toModelSpace ha) ((a + b).toModelSpace hab)
    set d₂ := dist (b.toModelSpace hb) ((a + b).toModelSpace hab)
    simp only [cosX_hyperbolic, sinX_hyperbolic] at hcos1 hsin1 hcos2 hsin2
    have hM_sq := mass_add_sq ha hb
    simp only [cosX_hyperbolic] at hM_sq
    have hpyth := Real.cosh_sq_sub_sinh_sq d
    have hcosh_sum : (a + b).mass ^ 2 * Real.cosh (d₁ + d₂) = (a + b).mass ^ 2 * Real.cosh d := by
      rw [Real.cosh_add]
      calc (a + b).mass ^ 2 * (Real.cosh d₁ * Real.cosh d₂ + Real.sinh d₁ * Real.sinh d₂)
          = ((a + b).mass * Real.cosh d₁) * ((a + b).mass * Real.cosh d₂) +
              ((a + b).mass * Real.sinh d₁) * ((a + b).mass * Real.sinh d₂) := by ring
        _ = (a.mass + b.mass * Real.cosh d) * (b.mass + a.mass * Real.cosh d) +
              (b.mass * Real.sinh d) * (a.mass * Real.sinh d) := by
              rw [hcos1, hcos2, hsin1, hsin2]
        _ = (a.mass ^ 2 + b.mass ^ 2) * Real.cosh d +
              a.mass * b.mass * (1 + Real.cosh d ^ 2 + Real.sinh d ^ 2) := by ring
        _ = (a.mass ^ 2 + b.mass ^ 2 + 2 * a.mass * b.mass * Real.cosh d) * Real.cosh d := by
              linear_combination (-a.mass * b.mass) * hpyth
        _ = (a + b).mass ^ 2 * Real.cosh d := by rw [hM_sq]
    have hcosh_eq : Real.cosh (d₁ + d₂) = Real.cosh d :=
      mul_left_cancel₀ (pow_ne_zero 2 hM_pos.ne') hcosh_sum
    have hd12_nonneg : 0 ≤ d₁ + d₂ := add_nonneg dist_nonneg dist_nonneg
    have hd_nonneg : 0 ≤ d := dist_nonneg
    rw [← Real.arcosh_cosh hd12_nonneg, hcosh_eq, Real.arcosh_cosh hd_nonneg]

/-- Unified lever law in all three geometries:
$m_{\mathbf{a}} \sin_X d([\mathbf{a}], [\mathbf{a} + \mathbf{b}]) =
m_{\mathbf{b}} \sin_X d([\mathbf{b}], [\mathbf{a} + \mathbf{b}])$. -/
theorem lever_law_add {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    a.mass * sinX G (dist (a.toModelSpace ha) ((a + b).toModelSpace hab)) =
      b.mass * sinX G (dist (b.toModelSpace hb) ((a + b).toModelSpace hab)) := by
  by_cases hG : G = .euclidean
  · subst hG
    simp only [sinX_euclidean, ModelSpace.dist_euclidean_eq, val_toModelSpace]
    rcases pointVec_sub_barycenter_euclidean ha hb hab with ⟨h1, h2⟩
    have hma_pos : 0 < a.mass := a.mass_pos_iff.mpr ha
    have hmb_pos : 0 < b.mass := b.mass_pos_iff.mpr hb
    have hM_pos : 0 < a.mass + b.mass := add_pos hma_pos hmb_pos
    rw [h1, h2, norm_neg, norm_smul, norm_smul,
      Real.norm_of_nonneg (div_nonneg hmb_pos.le hM_pos.le),
      Real.norm_of_nonneg (div_nonneg hma_pos.le hM_pos.le)]
    ring
  · set d₁ := dist (a.toModelSpace ha) ((a + b).toModelSpace hab)
    set d₂ := dist (b.toModelSpace hb) ((a + b).toModelSpace hab)
    have hd_sum : d₁ + d₂ = dist (a.toModelSpace ha) (b.toModelSpace hb) :=
      dist_add_dist_toModelSpace_add ha hb hab
    have hf37 := mass_add_sq ha hb
    have hf38 := mass_add_eq_sum_mul_cosX ha hb hab
    have hid := lever_law_algebraic_identity hG a.mass b.mass d₁ d₂
    rw [hd_sum, ← hf37, ← hf38, sub_self] at hid
    have hsq0 : (a.mass * sinX G d₁ - b.mass * sinX G d₂) ^ 2 = 0 :=
      (mul_eq_zero.mp hid.symm).resolve_left (deltaSign_ne_zero G)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Squared deviation between centered mass and total mass of two material points:
$m_{\mathbf{a} + \mathbf{b}}^2 - (m_{\mathbf{a}} + m_{\mathbf{b}})^2 =
2 m_{\mathbf{a}} m_{\mathbf{b}} (\cos_X d - 1)$. -/
theorem mass_add_sq_sub_add_mass_sq {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a + b).mass ^ 2 - (a.mass + b.mass) ^ 2 =
      2 * a.mass * b.mass * (cosX G (dist (a.toModelSpace ha) (b.toModelSpace hb)) - 1) := by
  rw [mass_add_sq ha hb]; ring

/-- On $\mathbb{S}^n$, centered mass never exceeds total mass:
$m_{\mathbf{a} + \mathbf{b}} \le m_{\mathbf{a}} + m_{\mathbf{b}}$. -/
theorem mass_add_le_spherical (a b : MaterialVec .spherical n) :
    (a + b).mass ≤ a.mass + b.mass := by
  simp only [mass_spherical, vec_add]
  exact norm_add_le a.vec b.vec

/-- On $\mathbb{S}^n$, centered mass is strictly smaller than total mass whenever both points have
positive mass and positive geodesic separation $d > 0$. -/
theorem mass_add_lt_spherical_of_dist_pos {a b : MaterialVec .spherical n}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 0 < dist (a.toModelSpace ha) (b.toModelSpace hb)) :
    (a + b).mass < a.mass + b.mass := by
  have hma : 0 < a.mass := a.mass_pos_iff.mpr ha
  have hmb : 0 < b.mass := b.mass_pos_iff.mpr hb
  set d := dist (a.toModelSpace ha) (b.toModelSpace hb)
  have hd_Icc := ModelSpace.dist_spherical_mem_Icc (a.toModelSpace ha) (b.toModelSpace hb)
  have hcos_lt : Real.cos d < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hd_Icc hd
  have hdev := mass_add_sq_sub_add_mass_sq ha hb
  simp only [cosX_spherical] at hdev
  have hsq_lt : (a + b).mass ^ 2 < (a.mass + b.mass) ^ 2 := by
    nlinarith [mul_pos hma hmb]
  exact (sq_lt_sq₀ (a + b).mass_nonneg (add_pos hma hmb).le).mp hsq_lt

/-- On $\mathbb{S}^n$, for fixed positive masses, the centered mass strictly decreases (so the
deficit below total mass strictly increases) as the geodesic separation $d$ grows. -/
theorem mass_add_strictAnti_dist_spherical {a b a' b' : MaterialVec .spherical n}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (hma : a.mass = a'.mass) (hmb : b.mass = b'.mass)
    (hd : dist (a.toModelSpace ha) (b.toModelSpace hb) <
      dist (a'.toModelSpace ha') (b'.toModelSpace hb')) :
    (a' + b').mass < (a + b).mass := by
  have hma_pos : 0 < a.mass := a.mass_pos_iff.mpr ha
  have hmb_pos : 0 < b.mass := b.mass_pos_iff.mpr hb
  have hcos_lt : Real.cos (dist (a'.toModelSpace ha') (b'.toModelSpace hb')) <
      Real.cos (dist (a.toModelSpace ha) (b.toModelSpace hb)) :=
    Real.strictAntiOn_cos
      (ModelSpace.dist_spherical_mem_Icc (a.toModelSpace ha) (b.toModelSpace hb))
      (ModelSpace.dist_spherical_mem_Icc (a'.toModelSpace ha') (b'.toModelSpace hb')) hd
  have hsq1 := mass_add_sq ha hb
  have hsq2 := mass_add_sq ha' hb'
  simp only [cosX_spherical, ← hma, ← hmb] at hsq1 hsq2
  have hlt_sq : (a' + b').mass ^ 2 < (a + b).mass ^ 2 := by
    nlinarith [mul_pos hma_pos hmb_pos]
  exact (sq_lt_sq₀ (a' + b').mass_nonneg (a + b).mass_nonneg).mp hlt_sq

/-- On $\mathbb{H}^n$, centered mass is always at least total mass:
$m_{\mathbf{a}} + m_{\mathbf{b}} \le m_{\mathbf{a} + \mathbf{b}}$. -/
theorem le_mass_add_hyperbolic (a b : MaterialVec .hyperbolic n) :
    a.mass + b.mass ≤ (a + b).mass := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hma : 0 ≤ a.mass := a.mass_nonneg
  have hmb : 0 ≤ b.mass := b.mass_nonneg
  have hdev := mass_add_sq_sub_add_mass_sq ha hb
  simp only [cosX_hyperbolic] at hdev
  have hcosh : 1 ≤ Real.cosh (dist (a.toModelSpace ha) (b.toModelSpace hb)) := Real.one_le_cosh _
  have hsq_le : (a.mass + b.mass) ^ 2 ≤ (a + b).mass ^ 2 := by
    nlinarith [mul_nonneg hma hmb]
  exact (sq_le_sq₀ (add_nonneg hma hmb) (a + b).mass_nonneg).mp hsq_le

/-- On $\mathbb{H}^n$, centered mass is strictly greater than total mass whenever both points have
positive mass and positive geodesic separation $d > 0$. -/
theorem lt_mass_add_hyperbolic_of_dist_pos {a b : MaterialVec .hyperbolic n}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 0 < dist (a.toModelSpace ha) (b.toModelSpace hb)) :
    a.mass + b.mass < (a + b).mass := by
  have hma : 0 < a.mass := a.mass_pos_iff.mpr ha
  have hmb : 0 < b.mass := b.mass_pos_iff.mpr hb
  have hcosh_gt : 1 < Real.cosh (dist (a.toModelSpace ha) (b.toModelSpace hb)) :=
    Real.one_lt_cosh.mpr hd.ne'
  have hdev := mass_add_sq_sub_add_mass_sq ha hb
  simp only [cosX_hyperbolic] at hdev
  have hsq_lt : (a.mass + b.mass) ^ 2 < (a + b).mass ^ 2 := by
    nlinarith [mul_pos hma hmb]
  exact (sq_lt_sq₀ (add_pos hma hmb).le (a + b).mass_nonneg).mp hsq_lt

/-- On $\mathbb{H}^n$, for fixed positive masses, the centered mass strictly increases as the
geodesic separation $d$ grows. -/
theorem mass_add_strictMono_dist_hyperbolic {a b a' b' : MaterialVec .hyperbolic n}
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (hma : a.mass = a'.mass) (hmb : b.mass = b'.mass)
    (hd : dist (a.toModelSpace ha) (b.toModelSpace hb) <
      dist (a'.toModelSpace ha') (b'.toModelSpace hb')) :
    (a + b).mass < (a' + b').mass := by
  have hma_pos : 0 < a.mass := a.mass_pos_iff.mpr ha
  have hmb_pos : 0 < b.mass := b.mass_pos_iff.mpr hb
  have hcosh_lt : Real.cosh (dist (a.toModelSpace ha) (b.toModelSpace hb)) <
      Real.cosh (dist (a'.toModelSpace ha') (b'.toModelSpace hb')) := by
    by_contra hle; push Not at hle
    have habs := Real.cosh_le_cosh.mp hle
    rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at habs
    linarith
  have hsq1 := mass_add_sq ha hb
  have hsq2 := mass_add_sq ha' hb'
  simp only [cosX_hyperbolic, ← hma, ← hmb] at hsq1 hsq2
  have hlt_sq : (a + b).mass ^ 2 < (a' + b').mass ^ 2 := by
    nlinarith [mul_pos hma_pos hmb_pos]
  exact (sq_lt_sq₀ (a + b).mass_nonneg (a' + b').mass_nonneg).mp hlt_sq

end MaterialVec

namespace MassCenterSystem

variable {G : GeometryKind} {n : ℕ}

/-- Centered mass of two material points for any `MassCenterSystem G n` when $n \ge 2$:
$m_{\mathbf{a} \oplus \mathbf{b}} = \sqrt{m_{\mathbf{a}}^2 + m_{\mathbf{b}}^2 +
2 m_{\mathbf{a}} m_{\mathbf{b}} \cos_X d}$. -/
theorem mass_op_eq_sqrt (hn : 2 ≤ n) (F : MassCenterSystem G n)
    {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) :
    (F.op a b).mass = Real.sqrt (a.mass ^ 2 + b.mass ^ 2 +
      2 * a.mass * b.mass * cosX G (dist (a.toModelSpace ha) (b.toModelSpace hb))) := by
  rw [F.op_eq_add hn, MaterialVec.mass_add_eq_sqrt ha hb]

/-- Projection formula for the centered mass of two material points in any `MassCenterSystem G n`
when $n \ge 2$:
$m_{\mathbf{a} \oplus \mathbf{b}} = m_{\mathbf{a}} \cos_X d_1 + m_{\mathbf{b}} \cos_X d_2$. -/
theorem mass_op_eq_sum_mul_cosX (hn : 2 ≤ n) (F : MassCenterSystem G n)
    {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) (hop : F.op a b ≠ 0) :
    (F.op a b).mass =
      a.mass * cosX G (dist (a.toModelSpace ha) ((F.op a b).toModelSpace hop)) +
        b.mass * cosX G (dist (b.toModelSpace hb) ((F.op a b).toModelSpace hop)) := by
  have hab : a + b ≠ 0 := (F.op_ne_zero_iff a b).mp hop
  have hpt : (F.op a b).toModelSpace hop = (a + b).toModelSpace hab :=
    ModelSpace.ext (by simp [F.op_eq_add hn])
  rw [hpt, F.op_eq_add hn]
  exact MaterialVec.mass_add_eq_sum_mul_cosX ha hb hab

/-- Geodesic betweenness $d_1 + d_2 = d$ for any `MassCenterSystem G n` when $n \ge 2$. -/
theorem dist_add_dist_toModelSpace_op (hn : 2 ≤ n) (F : MassCenterSystem G n)
    {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) (hop : F.op a b ≠ 0) :
    dist (a.toModelSpace ha) ((F.op a b).toModelSpace hop) +
      dist (b.toModelSpace hb) ((F.op a b).toModelSpace hop) =
      dist (a.toModelSpace ha) (b.toModelSpace hb) := by
  have hab : a + b ≠ 0 := (F.op_ne_zero_iff a b).mp hop
  have hpt : (F.op a b).toModelSpace hop = (a + b).toModelSpace hab :=
    ModelSpace.ext (by simp [F.op_eq_add hn])
  rw [hpt]
  exact MaterialVec.dist_add_dist_toModelSpace_add ha hb hab

/-- Lever law for any `MassCenterSystem G n` when $n \ge 2$:
$m_{\mathbf{a}} \sin_X d([\mathbf{a}], [\mathbf{a} \oplus \mathbf{b}]) =
m_{\mathbf{b}} \sin_X d([\mathbf{b}], [\mathbf{a} \oplus \mathbf{b}])$. -/
theorem lever_law (hn : 2 ≤ n) (F : MassCenterSystem G n)
    {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) (hop : F.op a b ≠ 0) :
    a.mass * sinX G (dist (a.toModelSpace ha) ((F.op a b).toModelSpace hop)) =
      b.mass * sinX G (dist (b.toModelSpace hb) ((F.op a b).toModelSpace hop)) := by
  have hab : a + b ≠ 0 := (F.op_ne_zero_iff a b).mp hop
  have hpt : (F.op a b).toModelSpace hop = (a + b).toModelSpace hab :=
    ModelSpace.ext (by simp [F.op_eq_add hn])
  rw [hpt]
  exact MaterialVec.lever_law_add ha hb hab

/-- Squared deviation between `F.centeredMass` and `totalMass` of a pair `![a, b]` when $n \ge 2$:
$(m_{\mathrm{cen}}\{\mathbf{a}, \mathbf{b}\})^2 - (m_{\mathrm{tot}}\{\mathbf{a}, \mathbf{b}\})^2 =
2 m_{\mathbf{a}} m_{\mathbf{b}} (\cos_X d - 1)$. -/
theorem centeredMass_pair_sq_sub_totalMass_pair_sq (hn : 2 ≤ n) (F : MassCenterSystem G n)
    {a b : MaterialVec G n} (ha : a ≠ 0) (hb : b ≠ 0) :
    F.centeredMass (by decide : 1 ≤ 2) ![a, b] ^ 2 - totalMass ![a, b] ^ 2 =
      2 * a.mass * b.mass * (cosX G (dist (a.toModelSpace ha) (b.toModelSpace hb)) - 1) := by
  have hcen : F.centeredMass (by decide : 1 ≤ 2) ![a, b] = (a + b).mass := by
    rw [centeredMass_apply, ← op_def, F.op_eq_add hn]
  have htot : totalMass ![a, b] = a.mass + b.mass := by
    simp [totalMass_apply, Fin.sum_univ_two]
  rw [hcen, htot]
  exact MaterialVec.mass_add_sq_sub_add_mass_sq ha hb

/-- In Euclidean space ($n \ge 2$), the centered mass and total mass of two material points are
identical. -/
theorem centeredMass_pair_eq_totalMass_pair_euclidean (hn : 2 ≤ n)
    (F : MassCenterSystem .euclidean n) (a b : MaterialVec .euclidean n) :
    F.centeredMass (by decide : 1 ≤ 2) ![a, b] = totalMass ![a, b] := by
  rw [centeredMass_apply, ← op_def, F.op_eq_add hn, MaterialVec.mass_add_euclidean]
  simp [totalMass_apply, Fin.sum_univ_two]

/-- In spherical space ($n \ge 2$), the centered mass of two material points never exceeds their
total mass. -/
theorem centeredMass_pair_le_totalMass_pair_spherical (hn : 2 ≤ n)
    (F : MassCenterSystem .spherical n) (a b : MaterialVec .spherical n) :
    F.centeredMass (by decide : 1 ≤ 2) ![a, b] ≤ totalMass ![a, b] := by
  rw [centeredMass_apply, ← op_def, F.op_eq_add hn]
  have htot : totalMass ![a, b] = a.mass + b.mass := by
    simp [totalMass_apply, Fin.sum_univ_two]
  rw [htot]
  exact MaterialVec.mass_add_le_spherical a b

/-- In spherical space ($n \ge 2$), the centered mass of two material points is strictly smaller
than their total mass whenever both have positive mass and $d > 0$. -/
theorem centeredMass_pair_lt_totalMass_pair_spherical (hn : 2 ≤ n)
    (F : MassCenterSystem .spherical n) {a b : MaterialVec .spherical n}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 0 < dist (a.toModelSpace ha) (b.toModelSpace hb)) :
    F.centeredMass (by decide : 1 ≤ 2) ![a, b] < totalMass ![a, b] := by
  rw [centeredMass_apply, ← op_def, F.op_eq_add hn]
  have htot : totalMass ![a, b] = a.mass + b.mass := by
    simp [totalMass_apply, Fin.sum_univ_two]
  rw [htot]
  exact MaterialVec.mass_add_lt_spherical_of_dist_pos ha hb hd

/-- In hyperbolic space ($n \ge 2$), the centered mass of two material points is always at least
their total mass. -/
theorem totalMass_pair_le_centeredMass_pair_hyperbolic (hn : 2 ≤ n)
    (F : MassCenterSystem .hyperbolic n) (a b : MaterialVec .hyperbolic n) :
    totalMass ![a, b] ≤ F.centeredMass (by decide : 1 ≤ 2) ![a, b] := by
  rw [centeredMass_apply, ← op_def, F.op_eq_add hn]
  have htot : totalMass ![a, b] = a.mass + b.mass := by
    simp [totalMass_apply, Fin.sum_univ_two]
  rw [htot]
  exact MaterialVec.le_mass_add_hyperbolic a b

/-- In hyperbolic space ($n \ge 2$), the centered mass of two material points is strictly greater
than their total mass whenever both have positive mass and $d > 0$. -/
theorem totalMass_pair_lt_centeredMass_pair_hyperbolic (hn : 2 ≤ n)
    (F : MassCenterSystem .hyperbolic n) {a b : MaterialVec .hyperbolic n}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 0 < dist (a.toModelSpace ha) (b.toModelSpace hb)) :
    totalMass ![a, b] < F.centeredMass (by decide : 1 ≤ 2) ![a, b] := by
  rw [centeredMass_apply, ← op_def, F.op_eq_add hn]
  have htot : totalMass ![a, b] = a.mass + b.mass := by
    simp [totalMass_apply, Fin.sum_univ_two]
  rw [htot]
  exact MaterialVec.lt_mass_add_hyperbolic_of_dist_pos ha hb hd

end MassCenterSystem

end Papers.arxiv_2412_03080
