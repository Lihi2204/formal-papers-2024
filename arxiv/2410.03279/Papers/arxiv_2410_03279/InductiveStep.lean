module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Alvise Sommariva, Marco
   Vianello, "Unisolvence of Kansa collocation for elliptic equations by polyharmonic splines
   with random fictitious centers", arXiv:2410.03279, https://arxiv.org/abs/2410.03279. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03279.Collocation

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Induction Base, Laplace Expansions, and Kansa Basis Independence (`arXiv:2410.03279`)

This module formalizes the proof components of Theorem 1 in Section 2 (`elliptic4.tex`,
lines 174–286) of Mohammadi, Sommariva, and Vianello, *"Unisolvence of Kansa collocation for
elliptic equations by polyharmonic splines with random fictitious centers"* (`arXiv:2410.03279`),
under standard Lean axioms:

1. **Induction base (`N_I = 0, N_B = 1`) and exact zero loci**:
   * `det_kansaMatrix_base_dirichlet` and `det_kansaMatrix_base_neumann`.
   * `phsKernel_eq_zero_iff_of_rp`, `phsKernel_eq_zero_iff_of_tps`,
     `normalDeriv_phsKernel_eq_zero_iff_of_rp`, and `normalDeriv_phsKernel_eq_zero_iff_of_tps`.
   * `kansaMatrix_base_zero_one_ae_isUnit`.
2. **Inductive auxiliary matrices, Laplace expansions, and center non-analyticity**:
   * `kansaInternalAuxMatrix` and `kansaBoundaryAuxMatrix` with `det_kansaInternalAuxMatrix_eq`
     and `det_kansaBoundaryAuxMatrix_eq`.
   * `ellipticOp_phsKernel_eq_reversed` ($\mathcal{L}\phi_A(P) = \mathcal{L}_A^{\ominus}\phi_A(P)$).
   * `analyticOnNhd_ellipticOp_phsKernel_center`, `not_analyticAt_ellipticOp_phsKernel_center`,
     `analyticOnNhd_boundaryOp_phsKernel_center`, `not_analyticAt_boundaryOp_phsKernel_center`.
   * `linearIndependent_kansaBasis`, `volume_det_kansaInternalAuxMatrix_eq_zero_of_det_ne_zero`,
     and `volume_det_kansaBoundaryAuxMatrix_eq_zero_of_det_ne_zero`.

## Source correspondence

`elliptic4.tex` (Section 2, lines 174–286):
* Induction base `N_I = 0, N_B = 1` (lines 175–182): `det_kansaMatrix_base_dirichlet`,
  `det_kansaMatrix_base_neumann`, `phsKernel_eq_zero_iff_of_rp`, `phsKernel_eq_zero_iff_of_tps`,
  `normalDeriv_phsKernel_eq_zero_iff_of_rp`, `normalDeriv_phsKernel_eq_zero_iff_of_tps`,
  `kansaMatrix_base_zero_one_ae_isUnit`.
* Auxiliary matrices $K_I(A)$, $K_B(A)$ and Laplace expansions (lines 183–256):
  `kansaInternalAuxMatrix`, `kansaBoundaryAuxMatrix`, `kansaMatrix_snoc_interior_eq_aux`,
  `kansaMatrix_snoc_boundary_eq_aux`, `det_kansaInternalAuxMatrix_eq`,
  `det_kansaBoundaryAuxMatrix_eq`.
* Center non-analyticity, Kansa linear independence, and null auxiliary zero sets (lines 256–279):
  `ellipticOp_phsKernel_eq_reversed`, `analyticOnNhd_ellipticOp_phsKernel_center`,
  `not_analyticAt_ellipticOp_phsKernel_center`, `analyticOnNhd_boundaryOp_phsKernel_center`,
  `not_analyticAt_boundaryOp_phsKernel_center`, `linearIndependent_kansaBasis`,
  `volume_det_kansaInternalAuxMatrix_eq_zero_of_det_ne_zero`,
  `volume_det_kansaBoundaryAuxMatrix_eq_zero_of_det_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2410_03279

/-! ### 1. Base Case `N_I = 0, N_B = 1` and Exact Zero Loci -/

/-- When `N_I = 0`, `N_B = 1`, `Γ₁` and `Γ₂` are disjoint, and `Q 0 ∈ Γ₁`, the determinant of
`kansaMatrix` equals `phsKernel k (Q 0) (A 0)`. -/
theorem det_kansaMatrix_base_dirichlet {d : ℕ} (k : ℕ)
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))} (hdisj : Disjoint Γ₁ Γ₂)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin 0 → EuclideanSpace ℝ (Fin d))
    {Q : Fin 1 → EuclideanSpace ℝ (Fin d)} (hQ : Q 0 ∈ Γ₁)
    (A : Fin (0 + 1) → EuclideanSpace ℝ (Fin d)) :
    (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det = phsKernel k (Q 0) (A 0) := by
  rw [Matrix.det_fin_one]
  change kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A (Fin.natAdd 0 0) 0 = phsKernel k (Q 0) (A 0)
  rw [kansaMatrix_apply_natAdd, boundaryOp_of_mem_dirichlet hdisj ν _ hQ]

/-- When `N_I = 0`, `N_B = 1`, `Γ₁` and `Γ₂` are disjoint, and `Q 0 ∈ Γ₂`, the determinant of
`kansaMatrix` equals `normalDeriv ν (fun z ↦ phsKernel k z (A 0)) (Q 0)`. -/
theorem det_kansaMatrix_base_neumann {d : ℕ} (k : ℕ)
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))} (hdisj : Disjoint Γ₁ Γ₂)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin 0 → EuclideanSpace ℝ (Fin d))
    {Q : Fin 1 → EuclideanSpace ℝ (Fin d)} (hQ : Q 0 ∈ Γ₂)
    (A : Fin (0 + 1) → EuclideanSpace ℝ (Fin d)) :
    (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det =
      normalDeriv ν (fun z ↦ phsKernel k z (A 0)) (Q 0) := by
  rw [Matrix.det_fin_one]
  change kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A (Fin.natAdd 0 0) 0 =
    normalDeriv ν (fun z ↦ phsKernel k z (A 0)) (Q 0)
  rw [kansaMatrix_apply_natAdd, boundaryOp_of_mem_neumann hdisj ν _ hQ]

/-- Zero locus of the Radial Powers kernel: $\phi_A(Q) = 0$ if and only if $A = Q$. -/
theorem phsKernel_eq_zero_iff_of_rp {d k : ℕ} (hk : IsRPOrder k)
    (Q A : EuclideanSpace ℝ (Fin d)) :
    phsKernel k Q A = 0 ↔ A = Q := by
  rw [phsKernel_eq_phsProfile, phsProfile_of_rp hk]
  have hk0 : k ≠ 0 := by
    have := hk.three_le
    omega
  rw [pow_eq_zero_iff hk0, norm_eq_zero, sub_eq_zero, eq_comm]

/-- Zero locus of the Thin-Plate Splines kernel: $\phi_A(Q) = 0$ if and only if $A = Q$ or
$\|Q - A\| = 1$. -/
theorem phsKernel_eq_zero_iff_of_tps {d k : ℕ} (hk : IsTPSOrder k)
    (Q A : EuclideanSpace ℝ (Fin d)) :
    phsKernel k Q A = 0 ↔ A = Q ∨ ‖Q - A‖ = 1 := by
  rw [phsKernel_eq_phsProfile, phsProfile_of_tps hk]
  have hk0 : k ≠ 0 := by
    have := hk.three_le
    omega
  rw [mul_eq_zero, pow_eq_zero_iff hk0, Real.log_eq_zero]
  constructor
  · rintro (hnorm | hlog | hlog | hlog)
    · exact Or.inl ((sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm)
    · exact Or.inl ((sub_eq_zero.mp (norm_eq_zero.mp hlog)).symm)
    · exact Or.inr hlog
    · exfalso
      have hnonneg : 0 ≤ ‖Q - A‖ := norm_nonneg _
      linarith
  · rintro (rfl | h1)
    · left
      simp
    · right
      right
      left
      exact h1

/-- Zero locus of the Radial Powers normal derivative: $\partial_\nu \phi_A(Q) = 0$ if and only if
$\langle Q - A, \vec{\nu}(Q) \rangle = 0$ (which includes $A = Q$). -/
theorem normalDeriv_phsKernel_eq_zero_iff_of_rp {d k : ℕ} (hk : IsRPOrder k)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q A : EuclideanSpace ℝ (Fin d)) :
    normalDeriv ν (fun z ↦ phsKernel k z A) Q = 0 ↔ ⟪Q - A, ν Q⟫_ℝ = 0 := by
  rw [normalDeriv_phsKernel hk.three_le, polyharmonicDivR_of_rp hk]
  have hk0 : (k : ℝ) ≠ 0 := by
    have := hk.three_le
    exact Nat.cast_ne_zero.mpr (by omega)
  have hk2 : k - 2 ≠ 0 := by
    have := hk.three_le
    omega
  rw [mul_eq_zero, mul_eq_zero, pow_eq_zero_iff hk2, norm_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h | h)
    · exact h
    · exact (hk0 h).elim
    · rw [h, sub_self, inner_zero_left]
  · intro h
    exact Or.inl h

/-- Zero locus of the Thin-Plate Splines normal derivative: $\partial_\nu \phi_A(Q) = 0$ if and
only if $\langle Q - A, \vec{\nu}(Q) \rangle = 0$ or $\|Q - A\| = \exp(-1/k)$. -/
theorem normalDeriv_phsKernel_eq_zero_iff_of_tps {d k : ℕ} (hk : IsTPSOrder k)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q A : EuclideanSpace ℝ (Fin d)) :
    normalDeriv ν (fun z ↦ phsKernel k z A) Q = 0 ↔
      ⟪Q - A, ν Q⟫_ℝ = 0 ∨ ‖Q - A‖ = Real.exp (-(1 : ℝ) / k) := by
  rw [normalDeriv_phsKernel hk.three_le, polyharmonicDivR_of_tps hk]
  have hk_pos : (0 : ℝ) < k := by
    have := hk.three_le
    exact_mod_cast (by omega : 0 < k)
  have hk2 : k - 2 ≠ 0 := by
    have := hk.three_le
    omega
  rw [mul_eq_zero, mul_eq_zero, pow_eq_zero_iff hk2, norm_eq_zero]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · left
      rw [h, inner_zero_left]
    · right
      have hr : ‖Q - A‖ ≠ 0 := by
        intro h0
        rw [h0, Real.log_zero] at h
        norm_num at h
      have hlog : Real.log ‖Q - A‖ = -(1 : ℝ) / k := by
        field_simp [hk_pos.ne']
        linarith
      rw [← hlog, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hr.symm)]
  · rintro (h | h)
    · exact Or.inl h
    · right
      right
      rw [h, Real.log_exp]
      field_simp [hk_pos.ne']
      ring

/-- Induction base (`N_I = 0, N_B = 1`): for $d \ge 2$, valid TPS or RP exponent $k$, a boundary
partition $\partial \Omega = \Gamma_1 \cup \Gamma_2$, $Q_0 \in \partial \Omega$ with nonzero
normal vector when $Q_0 \in \Gamma_2$, and a random center $A_0$ admitting a Lebesgue probability
density, the `1 × 1` Kansa collocation matrix is almost surely invertible. -/
theorem kansaMatrix_base_zero_one_ae_isUnit {d k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin 0 → EuclideanSpace ℝ (Fin d))
    {Q : Fin 1 → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : Fin (0 + 1) → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hQ : Q 0 ∈ frontier Ω)
    (hν : Q 0 ∈ Γ₂ → ν (Q 0) ≠ 0)
    [HasPDF (A 0) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d)))] :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)) := by
  have hk3 : 3 ≤ k := (isTPSOrder_or_isRPOrder_iff k).mp hk
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d)
  have hS : ({Q 0} : Set (EuclideanSpace ℝ (Fin d))).Countable := Set.countable_singleton (Q 0)
  have haemeas : AEMeasurable (A 0) ℙ :=
    HasPDF.aemeasurable (A 0) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hac : ℙ.map (A 0) ≪ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    HasPDF.absolutelyContinuous (X := A 0) (ℙ := ℙ)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
  rcases mem_or_mem_of_mem_frontier hpart hQ with hQ1 | hQ2
  · let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ phsKernel k (Q 0) x
    have hf_an : AnalyticOnNhd ℝ f ({Q 0}ᶜ) := analyticOnNhd_phsKernel_center d k (Q 0)
    have hf_cont : Continuous f := by
      have hfun : f = fun x ↦ RadialBasis.polyharmonicKernel k (Q 0) x :=
        funext fun x ↦ phsKernel_def k (Q 0) x
      rw [hfun]
      exact RadialBasis.continuous_polyharmonicKernel_center (by omega : 1 ≤ k) (Q 0)
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    let x₀ : EuclideanSpace ℝ (Fin d) := Q 0 - (2 : ℝ) • e₀
    have hnorm_x₀ : ‖Q 0 - x₀‖ = 2 := by
      simp [x₀, sub_sub_cancel, norm_smul, he₀_norm]
    have hx₀_mem : x₀ ∈ ({Q 0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
      intro hx
      rw [mem_singleton_iff] at hx
      rw [hx, sub_self, norm_zero] at hnorm_x₀
      norm_num at hnorm_x₀
    have hf_ne : f x₀ ≠ 0 := by
      rcases hk with htps | hrp
      · rw [ne_eq, phsKernel_eq_zero_iff_of_tps htps]
        rintro (hx | hn)
        · exact hx₀_mem hx
        · linarith
      · rw [ne_eq, phsKernel_eq_zero_iff_of_rp hrp]
        exact hx₀_mem
    have hvol_null : (volume : Measure (EuclideanSpace ℝ (Fin d))) {x | f x = 0} = 0 :=
      RadialBasis.measure_setOf_eq_zero_of_analyticOnNhd_compl hrank hS hf_an ⟨x₀, hx₀_mem, hf_ne⟩
    have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | f x = 0} :=
      (isClosed_singleton.preimage hf_cont).measurableSet
    have hnull : ℙ (A 0 ⁻¹' {x | f x = 0}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable haemeas hmeas]
      exact hac hvol_null
    have hae : ∀ᵐ ω ∂ℙ, f (A 0 ω) ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.preimage_ofPred_eq] using hnull
    filter_upwards [hae] with ω hω
    rw [Matrix.isUnit_iff_isUnit_det,
      det_kansaMatrix_base_dirichlet k hpart.2 c b ρ ν P hQ1 (fun j ↦ A j ω)]
    exact isUnit_iff_ne_zero.mpr hω
  · let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ normalDeriv ν (fun z ↦ phsKernel k z x) (Q 0)
    have hfun : f = fun x ↦
        ⟪gradient (fun z ↦ RadialBasis.polyharmonicKernel k z x) (Q 0), ν (Q 0)⟫_ℝ :=
      funext fun x ↦ by simp only [f, normalDeriv_def, phsKernel_def]
    have hf_an : AnalyticOnNhd ℝ f ({Q 0}ᶜ) := by
      rw [hfun]
      exact RadialBasis.analyticOnNhd_normalDeriv_polyharmonicKernel_center hk3 (Q 0) (ν (Q 0))
    have hf_cont : Continuous f := by
      rw [hfun]
      exact RadialBasis.continuous_normalDeriv_polyharmonicKernel_center hk3 (Q 0) (ν (Q 0))
    have hν0 : ν (Q 0) ≠ 0 := hν hQ2
    have hν_pos : 0 < ‖ν (Q 0)‖ := norm_pos_iff.mpr hν0
    let x₀ : EuclideanSpace ℝ (Fin d) := Q 0 - ((2 / ‖ν (Q 0)‖) : ℝ) • ν (Q 0)
    have hnorm_x₀ : ‖Q 0 - x₀‖ = 2 := by
      simp only [x₀, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hν_pos]
      norm_num
      field_simp [hν_pos.ne']
    have hx₀_mem : x₀ ∈ ({Q 0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
      intro hx
      rw [mem_singleton_iff] at hx
      rw [hx, sub_self, norm_zero] at hnorm_x₀
      norm_num at hnorm_x₀
    have hinner_x₀ : ⟪Q 0 - x₀, ν (Q 0)⟫_ℝ ≠ 0 := by
      simp only [x₀, sub_sub_cancel, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hval : 2 / ‖ν (Q 0)‖ * ‖ν (Q 0)‖ ^ 2 = 2 * ‖ν (Q 0)‖ := by
        field_simp [hν_pos.ne']
      rw [hval]
      positivity
    have hf_ne : f x₀ ≠ 0 := by
      rcases hk with htps | hrp
      · rw [ne_eq, normalDeriv_phsKernel_eq_zero_iff_of_tps htps]
        rintro (hinn | hexp)
        · exact hinner_x₀ hinn
        · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
          have hlt1 : Real.exp (-(1 : ℝ) / k) < 1 :=
            Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hk_pos)
          linarith
      · rw [ne_eq, normalDeriv_phsKernel_eq_zero_iff_of_rp hrp]
        exact hinner_x₀
    have hvol_null : (volume : Measure (EuclideanSpace ℝ (Fin d))) {x | f x = 0} = 0 :=
      RadialBasis.measure_setOf_eq_zero_of_analyticOnNhd_compl hrank hS hf_an ⟨x₀, hx₀_mem, hf_ne⟩
    have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | f x = 0} :=
      (isClosed_singleton.preimage hf_cont).measurableSet
    have hnull : ℙ (A 0 ⁻¹' {x | f x = 0}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable haemeas hmeas]
      exact hac hvol_null
    have hae : ∀ᵐ ω ∂ℙ, f (A 0 ω) ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not, Set.preimage_ofPred_eq] using hnull
    filter_upwards [hae] with ω hω
    rw [Matrix.isUnit_iff_isUnit_det,
      det_kansaMatrix_base_neumann k hpart.2 c b ρ ν P hQ2 (fun j ↦ A j ω)]
    exact isUnit_iff_ne_zero.mpr hω

/-! ### 2. Inductive Auxiliary Matrices, Laplace Expansions, and Reversed Operator -/

/-- Auxiliary `(N_I + 1 + N_B) × (N_I + 1 + N_B)` Kansa matrix obtained by appending a new interior
collocation point `pNew` and placing the variable center `x` in the last column. -/
noncomputable def kansaInternalAuxMatrix {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (pNew : EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (N_I + 1 + N_B)) (Fin (N_I + 1 + N_B)) ℝ :=
  kansaMatrix k Γ₁ Γ₂ c b ρ ν (Fin.snoc P pNew) Q
    (Fin.snoc A x ∘ Fin.cast (Nat.add_right_comm N_I 1 N_B))

/-- Definitional formula for `kansaInternalAuxMatrix`. -/
theorem kansaInternalAuxMatrix_def {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (pNew : EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    kansaInternalAuxMatrix k Γ₁ Γ₂ c b ρ ν P pNew Q A x =
      kansaMatrix k Γ₁ Γ₂ c b ρ ν (Fin.snoc P pNew) Q
        (Fin.snoc A x ∘ Fin.cast (Nat.add_right_comm N_I 1 N_B)) :=
  rfl

/-- Interior row evaluation of `kansaInternalAuxMatrix`. -/
@[simp, grind =]
theorem kansaInternalAuxMatrix_apply_castAdd {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (pNew : EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (h : Fin (N_I + 1)) (col : Fin (N_I + 1 + N_B)) :
    kansaInternalAuxMatrix k Γ₁ Γ₂ c b ρ ν P pNew Q A x (Fin.castAdd N_B h) col =
      ellipticOp c b ρ
        (fun z ↦ phsKernel k z
          ((Fin.snoc A x : Fin (N_I + N_B + 1) → EuclideanSpace ℝ (Fin d))
            (Fin.cast (Nat.add_right_comm N_I 1 N_B) col)))
        ((Fin.snoc P pNew : Fin (N_I + 1) → EuclideanSpace ℝ (Fin d)) h) := by
  simp [kansaInternalAuxMatrix_def]

/-- Boundary row evaluation of `kansaInternalAuxMatrix`. -/
@[simp, grind =]
theorem kansaInternalAuxMatrix_apply_natAdd {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (pNew : EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (m : Fin N_B) (col : Fin (N_I + 1 + N_B)) :
    kansaInternalAuxMatrix k Γ₁ Γ₂ c b ρ ν P pNew Q A x (Fin.natAdd (N_I + 1) m) col =
      boundaryOp Γ₁ Γ₂ ν
        (fun z ↦ phsKernel k z
          ((Fin.snoc A x : Fin (N_I + N_B + 1) → EuclideanSpace ℝ (Fin d))
            (Fin.cast (Nat.add_right_comm N_I 1 N_B) col)))
        (Q m) := by
  simp [kansaInternalAuxMatrix_def]

/-- Auxiliary `(N_I + (N_B + 1)) × (N_I + (N_B + 1))` Kansa matrix obtained by appending a new
boundary collocation point `qNew` and placing the variable center `x` in the last column. -/
noncomputable def kansaBoundaryAuxMatrix {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (qNew : EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (N_I + (N_B + 1))) (Fin (N_I + (N_B + 1))) ℝ :=
  kansaMatrix k Γ₁ Γ₂ c b ρ ν P (Fin.snoc Q qNew) (Fin.snoc A x)

/-- Definitional formula for `kansaBoundaryAuxMatrix`. -/
theorem kansaBoundaryAuxMatrix_def {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (qNew : EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    kansaBoundaryAuxMatrix k Γ₁ Γ₂ c b ρ ν P Q qNew A x =
      kansaMatrix k Γ₁ Γ₂ c b ρ ν P (Fin.snoc Q qNew) (Fin.snoc A x) :=
  rfl

/-- Interior row evaluation of `kansaBoundaryAuxMatrix`. -/
@[simp, grind =]
theorem kansaBoundaryAuxMatrix_apply_castAdd {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (qNew : EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (h : Fin N_I) (col : Fin (N_I + (N_B + 1))) :
    kansaBoundaryAuxMatrix k Γ₁ Γ₂ c b ρ ν P Q qNew A x (Fin.castAdd (N_B + 1) h) col =
      ellipticOp c b ρ
        (fun z ↦ phsKernel k z
          ((Fin.snoc A x : Fin (N_I + N_B + 1) → EuclideanSpace ℝ (Fin d)) col))
        (P h) := by
  simp [kansaBoundaryAuxMatrix_def]

/-- Boundary row evaluation of `kansaBoundaryAuxMatrix`. -/
@[simp, grind =]
theorem kansaBoundaryAuxMatrix_apply_natAdd {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (qNew : EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d))
    (m : Fin (N_B + 1)) (col : Fin (N_I + (N_B + 1))) :
    kansaBoundaryAuxMatrix k Γ₁ Γ₂ c b ρ ν P Q qNew A x (Fin.natAdd N_I m) col =
      boundaryOp Γ₁ Γ₂ ν
        (fun z ↦ phsKernel k z
          ((Fin.snoc A x : Fin (N_I + N_B + 1) → EuclideanSpace ℝ (Fin d)) col))
        ((Fin.snoc Q qNew : Fin (N_B + 1) → EuclideanSpace ℝ (Fin d)) m) := by
  simp [kansaBoundaryAuxMatrix_def]

/-- Appending an interior collocation point `pNew` and a reindexed center array `A'` yields
`kansaInternalAuxMatrix` evaluated at the last reindexed center. -/
theorem kansaMatrix_snoc_interior_eq_aux {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (pNew : EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A' : Fin (N_I + 1 + N_B) → EuclideanSpace ℝ (Fin d)) :
    kansaMatrix k Γ₁ Γ₂ c b ρ ν (Fin.snoc P pNew) Q A' =
      kansaInternalAuxMatrix k Γ₁ Γ₂ c b ρ ν P pNew Q
        (Fin.init (A' ∘ Fin.cast (Nat.add_right_comm N_I 1 N_B).symm))
        (A' (Fin.cast (Nat.add_right_comm N_I 1 N_B).symm (Fin.last (N_I + N_B)))) := by
  rw [kansaInternalAuxMatrix_def]
  congr 1
  have hfn :
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d))
          (Fin.init (A' ∘ Fin.cast (Nat.add_right_comm N_I 1 N_B).symm))
          (A' (Fin.cast (Nat.add_right_comm N_I 1 N_B).symm (Fin.last (N_I + N_B)))) =
        A' ∘ Fin.cast (Nat.add_right_comm N_I 1 N_B).symm :=
    Fin.snoc_init_self (A' ∘ Fin.cast (Nat.add_right_comm N_I 1 N_B).symm)
  rw [hfn]
  funext col
  simp

/-- Appending a boundary collocation point `qNew` and a center array `A'` yields
`kansaBoundaryAuxMatrix` evaluated at `Fin.init A'` and `A' (Fin.last (N_I + N_B))`. -/
theorem kansaMatrix_snoc_boundary_eq_aux {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (qNew : EuclideanSpace ℝ (Fin d))
    (A' : Fin (N_I + (N_B + 1)) → EuclideanSpace ℝ (Fin d)) :
    kansaMatrix k Γ₁ Γ₂ c b ρ ν P (Fin.snoc Q qNew) A' =
      kansaBoundaryAuxMatrix k Γ₁ Γ₂ c b ρ ν P Q qNew
        (Fin.init A') (A' (Fin.last (N_I + N_B))) := by
  rw [kansaBoundaryAuxMatrix_def]
  have hfn :
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d))
          (Fin.init A') (A' (Fin.last (N_I + N_B))) = A' :=
    Fin.snoc_init_self A'
  rw [hfn]

/-- Last-column Laplace expansion of `(kansaInternalAuxMatrix ... x).det`: there exist
`x`-independent minor coefficients `α : Fin (N_I + 1) → ℝ` and `β : Fin N_B → ℝ` expanding the
determinant in `ellipticOp` and `boundaryOp` evaluations at center `x`, with
`|α (Fin.last N_I)| = |(kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det|`. -/
theorem det_kansaInternalAuxMatrix_eq {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (pNew : EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d)) :
    ∃ (α : Fin (N_I + 1) → ℝ) (β : Fin N_B → ℝ),
      (∀ x : EuclideanSpace ℝ (Fin d),
        (kansaInternalAuxMatrix k Γ₁ Γ₂ c b ρ ν P pNew Q A x).det =
          ∑ h : Fin (N_I + 1), α h * ellipticOp c b ρ (fun z ↦ phsKernel k z x)
              ((Fin.snoc P pNew : Fin (N_I + 1) → EuclideanSpace ℝ (Fin d)) h) +
            ∑ m : Fin N_B, β m * boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x) (Q m)) ∧
      |α (Fin.last N_I)| = |(kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det| := by
  let e : Fin (N_I + 1 + N_B) ≃ Fin (N_I + N_B + 1) :=
    finCongr (Nat.add_right_comm N_I 1 N_B)
  let M0 : Matrix (Fin (N_I + 1 + N_B)) (Fin (N_I + 1 + N_B)) ℝ :=
    kansaInternalAuxMatrix k Γ₁ Γ₂ c b ρ ν P pNew Q A 0
  let coeff : Fin (N_I + 1 + N_B) → ℝ := fun row ↦
    (-1 : ℝ) ^ (((e row : Fin (N_I + N_B + 1)) : ℕ) + (N_I + N_B)) *
      ((M0.reindex e e).submatrix (e row).succAbove (Fin.last (N_I + N_B)).succAbove).det
  let α : Fin (N_I + 1) → ℝ := fun h ↦ coeff (Fin.castAdd N_B h)
  let β : Fin N_B → ℝ := fun m ↦ coeff (Fin.natAdd (N_I + 1) m)
  refine ⟨α, β, fun x ↦ ?_, ?_⟩
  · let M := kansaInternalAuxMatrix k Γ₁ Γ₂ c b ρ ν P pNew Q A x
    have hsub : ∀ i : Fin (N_I + N_B + 1),
        (M.reindex e e).submatrix i.succAbove (Fin.last (N_I + N_B)).succAbove =
          (M0.reindex e e).submatrix i.succAbove (Fin.last (N_I + N_B)).succAbove := by
      intro i
      ext r s
      simp only [Matrix.submatrix_apply, Matrix.reindex_apply, Fin.succAbove_last]
      simp only [M, M0, kansaInternalAuxMatrix_def, kansaMatrix_def, Matrix.of_apply,
        Function.comp_apply, e, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
        id_eq, Fin.snoc_castSucc]
    have hlast_val : ∀ row : Fin (N_I + 1 + N_B),
        M row (e.symm (Fin.last (N_I + N_B))) =
          Fin.addCases
            (fun h ↦ ellipticOp c b ρ (fun z ↦ phsKernel k z x)
              ((Fin.snoc P pNew : Fin (N_I + 1) → EuclideanSpace ℝ (Fin d)) h))
            (fun m ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x) (Q m))
            row := by
      intro row
      simp only [M, kansaInternalAuxMatrix_def, kansaMatrix_def, Matrix.of_apply,
        Function.comp_apply, e, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_refl,
        id_eq, Fin.snoc_last]
    calc
      M.det = (M.reindex e e).det := (Matrix.det_reindex_self e M).symm
      _ = ∑ i : Fin (N_I + N_B + 1),
            (-1 : ℝ) ^ ((i : ℕ) + (N_I + N_B)) * (M.reindex e e) i (Fin.last (N_I + N_B)) *
              ((M.reindex e e).submatrix i.succAbove (Fin.last (N_I + N_B)).succAbove).det := by
            rw [Matrix.det_succ_column _ (Fin.last (N_I + N_B))]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Fin.val_last]
      _ = ∑ row : Fin (N_I + 1 + N_B), coeff row * M row (e.symm (Fin.last (N_I + N_B))) := by
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun row _ ↦ ?_
            have hME : (M.reindex e e) (e row) (Fin.last (N_I + N_B)) =
                M row (e.symm (Fin.last (N_I + N_B))) := by
              simp [Matrix.reindex_apply]
            rw [hME, hsub (e row)]
            dsimp only [coeff]
            ring
      _ = ∑ h : Fin (N_I + 1), α h * ellipticOp c b ρ (fun z ↦ phsKernel k z x)
              ((Fin.snoc P pNew : Fin (N_I + 1) → EuclideanSpace ℝ (Fin d)) h) +
            ∑ m : Fin N_B, β m * boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x) (Q m) := by
            rw [Fin.sum_univ_add]
            congr 1
            · refine Finset.sum_congr rfl fun h _ ↦ ?_
              rw [hlast_val (Fin.castAdd N_B h), Fin.addCases_left]
            · refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [hlast_val (Fin.natAdd (N_I + 1) m), Fin.addCases_right]
  · let r₀ : Fin (N_I + 1 + N_B) := Fin.castAdd N_B (Fin.last N_I)
    let i₀ : Fin (N_I + N_B + 1) := e r₀
    have hi₀_val : (i₀ : ℕ) = N_I := by
      simp [i₀, r₀, e]
    have hmat :
        (M0.reindex e e).submatrix i₀.succAbove (Fin.last (N_I + N_B)).succAbove =
          kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A := by
      ext r s
      simp only [Matrix.submatrix_apply, Matrix.reindex_apply, Fin.succAbove_last]
      by_cases hr : (r : ℕ) < N_I
      · let h : Fin N_I := ⟨r, hr⟩
        have hr_eq : r = Fin.castAdd N_B h := Fin.ext rfl
        have hlt : r.castSucc < i₀ := by
          change (r : ℕ) < (i₀ : ℕ)
          omega
        have hrow : e.symm (i₀.succAbove r) = Fin.castAdd N_B h.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt i₀ r hlt]
          exact Fin.ext rfl
        rw [hrow, hr_eq, kansaMatrix_apply_castAdd]
        change M0 (Fin.castAdd N_B h.castSucc) (e.symm s.castSucc) = _
        simp only [M0, kansaInternalAuxMatrix_apply_castAdd, e, finCongr_symm, finCongr_apply,
          Fin.cast_cast, Fin.cast_refl, id_eq, Fin.snoc_castSucc]
      · let m : Fin N_B := ⟨(r : ℕ) - N_I, by omega⟩
        have hr_eq : r = Fin.natAdd N_I m := by
          ext
          simp only [Fin.val_natAdd, m]
          omega
        have hle : i₀ ≤ r.castSucc := by
          change (i₀ : ℕ) ≤ (r : ℕ)
          omega
        have hrow : e.symm (i₀.succAbove r) = Fin.natAdd (N_I + 1) m := by
          rw [Fin.succAbove_of_le_castSucc i₀ r hle]
          ext
          simp only [e, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ,
            Fin.val_natAdd, m]
          omega
        rw [hrow, hr_eq, kansaMatrix_apply_natAdd]
        change M0 (Fin.natAdd (N_I + 1) m) (e.symm s.castSucc) = _
        simp only [M0, kansaInternalAuxMatrix_apply_natAdd, e, finCongr_symm, finCongr_apply,
          Fin.cast_cast, Fin.cast_refl, id_eq, Fin.snoc_castSucc]
    change |coeff r₀| = |(kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det|
    dsimp only [coeff]
    change |(-1 : ℝ) ^ ((i₀ : ℕ) + (N_I + N_B)) *
        ((M0.reindex e e).submatrix i₀.succAbove (Fin.last (N_I + N_B)).succAbove).det| =
      |(kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det|
    rw [hmat, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Last-column Laplace expansion of `(kansaBoundaryAuxMatrix ... x).det`: there exist
`x`-independent minor coefficients `α : Fin N_I → ℝ` and `β : Fin (N_B + 1) → ℝ` expanding the
determinant in `ellipticOp` and `boundaryOp` evaluations at center `x`, with
`β (Fin.last N_B) = (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det`. -/
theorem det_kansaBoundaryAuxMatrix_eq {d N_I N_B : ℕ} (k : ℕ)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (qNew : EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d)) :
    ∃ (α : Fin N_I → ℝ) (β : Fin (N_B + 1) → ℝ),
      (∀ x : EuclideanSpace ℝ (Fin d),
        (kansaBoundaryAuxMatrix k Γ₁ Γ₂ c b ρ ν P Q qNew A x).det =
          ∑ h : Fin N_I, α h * ellipticOp c b ρ (fun z ↦ phsKernel k z x) (P h) +
            ∑ m : Fin (N_B + 1), β m * boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x)
              ((Fin.snoc Q qNew : Fin (N_B + 1) → EuclideanSpace ℝ (Fin d)) m)) ∧
      β (Fin.last N_B) = (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det := by
  let M0 : Matrix (Fin (N_I + (N_B + 1))) (Fin (N_I + (N_B + 1))) ℝ :=
    kansaBoundaryAuxMatrix k Γ₁ Γ₂ c b ρ ν P Q qNew A 0
  let coeff : Fin (N_I + (N_B + 1)) → ℝ := fun row ↦
    (-1 : ℝ) ^ ((row : ℕ) + (N_I + N_B)) *
      (M0.submatrix row.succAbove (Fin.last (N_I + N_B)).succAbove).det
  let α : Fin N_I → ℝ := fun h ↦ coeff (Fin.castAdd (N_B + 1) h)
  let β : Fin (N_B + 1) → ℝ := fun m ↦ coeff (Fin.natAdd N_I m)
  refine ⟨α, β, fun x ↦ ?_, ?_⟩
  · let M := kansaBoundaryAuxMatrix k Γ₁ Γ₂ c b ρ ν P Q qNew A x
    have hsub : ∀ row : Fin (N_I + (N_B + 1)),
        M.submatrix row.succAbove (Fin.last (N_I + N_B)).succAbove =
          M0.submatrix row.succAbove (Fin.last (N_I + N_B)).succAbove := by
      intro row
      ext r s
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, M, M0, kansaBoundaryAuxMatrix_def,
        kansaMatrix_def, Matrix.of_apply, Fin.snoc_castSucc]
    calc
      M.det = ∑ row : Fin (N_I + (N_B + 1)),
            (-1 : ℝ) ^ ((row : ℕ) + (N_I + N_B)) * M row (Fin.last (N_I + N_B)) *
              (M.submatrix row.succAbove (Fin.last (N_I + N_B)).succAbove).det := by
            rw [Matrix.det_succ_column M (Fin.last (N_I + N_B))]
            refine Finset.sum_congr rfl fun row _ ↦ ?_
            rw [Fin.val_last]
      _ = ∑ row : Fin (N_I + (N_B + 1)), coeff row * M row (Fin.last (N_I + N_B)) := by
            refine Finset.sum_congr rfl fun row _ ↦ ?_
            rw [hsub row]
            dsimp only [coeff]
            ring
      _ = ∑ h : Fin N_I, α h * ellipticOp c b ρ (fun z ↦ phsKernel k z x) (P h) +
            ∑ m : Fin (N_B + 1), β m * boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x)
              ((Fin.snoc Q qNew : Fin (N_B + 1) → EuclideanSpace ℝ (Fin d)) m) := by
            rw [Fin.sum_univ_add]
            congr 1
            · refine Finset.sum_congr rfl fun h _ ↦ ?_
              simp [α, M, Fin.snoc_last]
            · refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp [β, M, Fin.snoc_last]
  · have hlast_eq : Fin.natAdd N_I (Fin.last N_B) = Fin.last (N_I + N_B) := by
      ext
      simp [Fin.val_last]
    have hmat :
        M0.submatrix (Fin.last (N_I + N_B)).succAbove (Fin.last (N_I + N_B)).succAbove =
          kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A := by
      ext r s
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      by_cases hr : (r : ℕ) < N_I
      · let h : Fin N_I := ⟨r, hr⟩
        have hr_eq : r = Fin.castAdd N_B h := Fin.ext rfl
        have hcast : (Fin.castAdd N_B h).castSucc = Fin.castAdd (N_B + 1) h := Fin.ext rfl
        rw [hr_eq, hcast, kansaMatrix_apply_castAdd]
        simp [M0]
      · let m : Fin N_B := ⟨(r : ℕ) - N_I, by omega⟩
        have hr_eq : r = Fin.natAdd N_I m := by
          ext
          simp only [Fin.val_natAdd, m]
          omega
        have hcast : (Fin.natAdd N_I m).castSucc = Fin.natAdd N_I m.castSucc := by
          ext
          simp
        rw [hr_eq, hcast, kansaMatrix_apply_natAdd]
        simp [M0, Fin.snoc_castSucc]
    have hsign : (-1 : ℝ) ^ (((Fin.last (N_I + N_B) : Fin (N_I + (N_B + 1))) : ℕ) +
        (N_I + N_B)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
    change coeff (Fin.natAdd N_I (Fin.last N_B)) = (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det
    rw [hlast_eq]
    dsimp only [coeff]
    rw [hsign, hmat, one_mul]

/-- Inverted-operator identity for $k \ge 3$: differentiating `phsKernel k · A` at `P` under `ℒ`
equals differentiating `phsKernel k P ·` at `A` under the constant-coefficient elliptic operator
with coefficients frozen at `P` and drift negated to `-b P`. -/
theorem ellipticOp_phsKernel_eq_reversed {d k : ℕ} (hk : 3 ≤ k)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (P A : EuclideanSpace ℝ (Fin d)) :
    ellipticOp c b ρ (fun z ↦ phsKernel k z A) P =
      ellipticOp (fun _ ↦ c P) (fun _ ↦ -b P) (fun _ ↦ ρ P) (fun A' ↦ phsKernel k P A') A := by
  have hfun : (fun A' ↦ phsKernel k P A') = fun A' ↦ phsKernel k A' P :=
    funext fun A' ↦ phsKernel_symm k P A'
  rw [hfun, ellipticOp_phsKernel hk, ellipticOp_phsKernel hk,
    norm_sub_rev P A, phsKernel_symm k A P]
  have hquad : ∑ i, ∑ j, c P i j * (A - P) i * (A - P) j =
      ∑ i, ∑ j, c P i j * (P - A) i * (P - A) j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.sub_apply]
    ring
  have hinner : ⟪A - P, -b P⟫_ℝ = ⟪P - A, b P⟫_ℝ := by
    rw [← neg_sub P A, inner_neg_neg]
  rw [hquad, hinner]

/-- Off-center real-analyticity of $A \mapsto \mathcal{L} \phi_A(P)$ on $\{P\}^c$ for $k \ge 3$
(`elliptic4.tex` line 256). -/
theorem analyticOnNhd_ellipticOp_phsKernel_center {d k : ℕ} (hk : 3 ≤ k)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (P : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun A ↦ ellipticOp c b ρ (fun z ↦ phsKernel k z A) P) {P}ᶜ := by
  have hfun : (fun A ↦ ellipticOp c b ρ (fun z ↦ phsKernel k z A) P) =
      fun A ↦ TauCeti.PDE.nonDivergenceOp c b ρ
        (fun z ↦ RadialBasis.polyharmonicKernel k z A) P := by
    ext A
    have hz : (fun z ↦ phsKernel k z A) = fun z ↦ RadialBasis.polyharmonicKernel k z A :=
      funext fun z ↦ phsKernel_def k z A
    rw [ellipticOp_def, hz]
  rw [hfun]
  exact RadialBasis.analyticOnNhd_nonDivergenceOp_polyharmonicKernel_center hk c b ρ P

/-- Center non-analyticity of $A \mapsto \mathcal{L} \phi_A(P)$ at $A = P$ for $d \ge 2$,
valid TPS or RP exponent $k$, and elliptic principal matrix $c$ on $\Omega \ni P$
(`elliptic4.tex` lines 256–265). -/
theorem not_analyticAt_ellipticOp_phsKernel_center {d k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    {P : EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k)
    (hc : IsEllipticOn c Ω) (hP : P ∈ Ω) :
    ¬ AnalyticAt ℝ (fun A ↦ ellipticOp c b ρ (fun z ↦ phsKernel k z A) P) P := by
  have hfun : (fun A ↦ ellipticOp c b ρ (fun z ↦ phsKernel k z A) P) =
      fun A ↦ TauCeti.PDE.nonDivergenceOp c b ρ
        (fun z ↦ RadialBasis.polyharmonicKernel k z A) P := by
    ext A
    have hz : (fun z ↦ phsKernel k z A) = fun z ↦ RadialBasis.polyharmonicKernel k z A :=
      funext fun z ↦ phsKernel_def k z A
    rw [ellipticOp_def, hz]
  rw [hfun]
  exact RadialBasis.not_analyticAt_nonDivergenceOp_polyharmonicKernel_center
    hd ((isTPSOrder_or_isRPOrder_iff k).mp hk) c b ρ P (fun ξ hξ ↦ hc.apply hP hξ)

/-- Off-center real-analyticity of $A \mapsto \mathcal{B} \phi_A(Q)$ on $\{Q\}^c$ for $k \ge 3$
and $Q \in \partial \Omega$ (`elliptic4.tex` line 268). -/
theorem analyticOnNhd_boundaryOp_phsKernel_center {d k : ℕ} (hk : 3 ≤ k)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Q : EuclideanSpace ℝ (Fin d)} (hQ : Q ∈ frontier Ω) :
    AnalyticOnNhd ℝ (fun A ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z A) Q) {Q}ᶜ := by
  rcases mem_or_mem_of_mem_frontier hpart hQ with hQ1 | hQ2
  · have hfun : (fun A ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z A) Q) =
        fun A ↦ phsKernel k Q A :=
      funext fun A ↦ boundaryOp_of_mem_dirichlet hpart.2 ν _ hQ1
    rw [hfun]
    exact analyticOnNhd_phsKernel_center d k Q
  · have hfun : (fun A ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z A) Q) =
        fun A ↦ ⟪gradient (fun z ↦ RadialBasis.polyharmonicKernel k z A) Q, ν Q⟫_ℝ := by
      ext A
      have hz : (fun z ↦ phsKernel k z A) = fun z ↦ RadialBasis.polyharmonicKernel k z A :=
        funext fun z ↦ phsKernel_def k z A
      rw [boundaryOp_of_mem_neumann hpart.2 ν _ hQ2, normalDeriv_def, hz]
    rw [hfun]
    exact RadialBasis.analyticOnNhd_normalDeriv_polyharmonicKernel_center hk Q (ν Q)

/-- Center non-analyticity of $A \mapsto \mathcal{B} \phi_A(Q)$ at $A = Q$ for $d \ge 1$,
valid TPS or RP exponent $k$, and $Q \in \partial \Omega$ with $\vec{\nu}(Q) \neq 0$ when
$Q \in \Gamma_2$ (`elliptic4.tex` lines 267–270). -/
theorem not_analyticAt_boundaryOp_phsKernel_center {d k : ℕ} (hd : 0 < d)
    (hk : IsTPSOrder k ∨ IsRPOrder k)
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {Q : EuclideanSpace ℝ (Fin d)} (hQ : Q ∈ frontier Ω)
    (hν : Q ∈ Γ₂ → ν Q ≠ 0) :
    ¬ AnalyticAt ℝ (fun A ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z A) Q) Q := by
  have hk3 : 3 ≤ k := (isTPSOrder_or_isRPOrder_iff k).mp hk
  rcases mem_or_mem_of_mem_frontier hpart hQ with hQ1 | hQ2
  · have hfun : (fun A ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z A) Q) =
        fun A ↦ RadialBasis.polyharmonicKernel k Q A := by
      ext A
      rw [boundaryOp_of_mem_dirichlet hpart.2 ν _ hQ1, phsKernel_def]
    rw [hfun]
    exact RadialBasis.not_analyticAt_polyharmonicKernel_center hd Q
  · have hfun : (fun A ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z A) Q) =
        fun A ↦ ⟪gradient (fun z ↦ RadialBasis.polyharmonicKernel k z A) Q, ν Q⟫_ℝ := by
      ext A
      have hz : (fun z ↦ phsKernel k z A) = fun z ↦ RadialBasis.polyharmonicKernel k z A :=
        funext fun z ↦ phsKernel_def k z A
      rw [boundaryOp_of_mem_neumann hpart.2 ν _ hQ2, normalDeriv_def, hz]
    rw [hfun]
    exact RadialBasis.not_analyticAt_normalDeriv_polyharmonicKernel_center hk3 (hν hQ2)

/-- Linear independence over $\mathbb{R}$ of the $(N_I + N_B)$ collocation basis functions
$\{A \mapsto \mathcal{L}\phi_A(P_h), A \mapsto \mathcal{B}\phi_A(Q_m)\}$ on $\mathbb{R}^d$
(`elliptic4.tex` lines 256, 271–275). -/
theorem linearIndependent_kansaBasis {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ m, Q m ∈ Γ₂ → ν (Q m) ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q) :
    LinearIndependent ℝ
      (Fin.addCases
        (fun h A ↦ ellipticOp c b ρ (fun z ↦ phsKernel k z A) (P h))
        (fun m A ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z A) (Q m)) :
        Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d) → ℝ) := by
  classical
  let e := splitBoundaryEquiv (N_I := N_I) Γ₁ Q
  have hli := RadialBasis.linearIndependent_polyharmonicKansaBasis
    (pI := P) (pD := fun m : {m : Fin N_B // Q m ∈ Γ₁} ↦ Q m.1)
    (pN := fun m : {m : Fin N_B // Q m ∉ Γ₁} ↦ Q m.1)
    (ν := fun m : {m : Fin N_B // Q m ∉ Γ₁} ↦ ν (Q m.1))
    hd ((isTPSOrder_or_isRPOrder_iff k).mp hk)
    (injective_splitBoundaryNodes hΩ hP_mem hQ_mem hP_inj hQ_inj)
    c (fun h ξ hξ ↦ hc.apply (hP_mem h) hξ) b ρ
    (fun m ↦ hν m.1 ((mem_or_mem_of_mem_frontier hpart (hQ_mem m.1)).resolve_left m.2))
  have hcomp := hli.comp e.symm e.symm.injective
  have hfg :
      ((Sum.elim
          (fun h A ↦ TauCeti.PDE.nonDivergenceOp c b ρ
            (fun z ↦ RadialBasis.polyharmonicKernel k z A) (P h))
          (Sum.elim
            (fun m A ↦ RadialBasis.polyharmonicKernel k (Q m.1) A)
            (fun m A ↦ ⟪gradient (fun z ↦ RadialBasis.polyharmonicKernel k z A) (Q m.1),
              ν (Q m.1)⟫_ℝ))) ∘ e.symm) =
        Fin.addCases
          (fun h A ↦ ellipticOp c b ρ (fun z ↦ phsKernel k z A) (P h))
          (fun m A ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z A) (Q m)) := by
    ext row A
    obtain ⟨s, rfl⟩ := e.surjective row
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases s with h | m | m
    · simp only [e, splitBoundaryEquiv_inl, Fin.addCases_left, Sum.elim_inl]
      have hz : (fun z ↦ phsKernel k z A) = fun z ↦ RadialBasis.polyharmonicKernel k z A :=
        funext fun z ↦ phsKernel_def k z A
      rw [ellipticOp_def, hz]
    · simp only [e, splitBoundaryEquiv_inr_inl, Fin.addCases_right, Sum.elim_inr, Sum.elim_inl]
      rw [boundaryOp_of_mem_dirichlet hpart.2 _ _ m.2, phsKernel_def]
    · simp only [e, splitBoundaryEquiv_inr_inr, Fin.addCases_right, Sum.elim_inr]
      have hQm2 : Q m.1 ∈ Γ₂ :=
        (mem_or_mem_of_mem_frontier hpart (hQ_mem m.1)).resolve_left m.2
      have hz : (fun z ↦ phsKernel k z A) = fun z ↦ RadialBasis.polyharmonicKernel k z A :=
        funext fun z ↦ phsKernel_def k z A
      rw [boundaryOp_of_mem_neumann hpart.2 _ _ hQm2, normalDeriv_def, hz]
  rwa [hfg] at hcomp

private lemma volume_zero_linear_comb_kansaBasis {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {α : Fin N_I → ℝ} {β : Fin N_B → ℝ}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ m, Q m ∈ Γ₂ → ν (Q m) ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hnz : ∃ r : Fin (N_I + N_B), (Fin.addCases α β : Fin (N_I + N_B) → ℝ) r ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {x : EuclideanSpace ℝ (Fin d) |
        (∑ h : Fin N_I, α h * ellipticOp c b ρ (fun z ↦ phsKernel k z x) (P h) +
          ∑ m : Fin N_B, β m * boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x) (Q m)) = 0} = 0 := by
  have hk3 : 3 ≤ k := (isTPSOrder_or_isRPOrder_iff k).mp hk
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d)
  let g : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d) → ℝ :=
    Fin.addCases
      (fun h x ↦ ellipticOp c b ρ (fun z ↦ phsKernel k z x) (P h))
      (fun m x ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x) (Q m))
  let coeff : Fin (N_I + N_B) → ℝ := Fin.addCases α β
  let S : Set (EuclideanSpace ℝ (Fin d)) := Set.range P ∪ Set.range Q
  have hS_fin : S.Finite := (Set.finite_range P).union (Set.finite_range Q)
  have hg_cont : ∀ r, Continuous (g r) := by
    refine Fin.addCases (fun h ↦ ?_) (fun m ↦ ?_)
    · simp only [g, Fin.addCases_left]
      have hfun : (fun x ↦ ellipticOp c b ρ (fun z ↦ phsKernel k z x) (P h)) =
          fun x ↦ TauCeti.PDE.nonDivergenceOp c b ρ
            (fun z ↦ RadialBasis.polyharmonicKernel k z x) (P h) := by
        ext x
        have hz : (fun z ↦ phsKernel k z x) = fun z ↦ RadialBasis.polyharmonicKernel k z x :=
          funext fun z ↦ phsKernel_def k z x
        rw [ellipticOp_def, hz]
      rw [hfun]
      exact RadialBasis.continuous_nonDivergenceOp_polyharmonicKernel_center hk3 c b ρ (P h)
    · simp only [g, Fin.addCases_right]
      rcases mem_or_mem_of_mem_frontier hpart (hQ_mem m) with hm1 | hm2
      · have hfun : (fun x ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x) (Q m)) =
            fun x ↦ RadialBasis.polyharmonicKernel k (Q m) x := by
          ext x
          rw [boundaryOp_of_mem_dirichlet hpart.2 ν _ hm1, phsKernel_def]
        rw [hfun]
        exact RadialBasis.continuous_polyharmonicKernel_center (by omega : 1 ≤ k) (Q m)
      · have hfun : (fun x ↦ boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x) (Q m)) =
            fun x ↦ ⟪gradient (fun z ↦ RadialBasis.polyharmonicKernel k z x) (Q m),
              ν (Q m)⟫_ℝ := by
          ext x
          have hz : (fun z ↦ phsKernel k z x) = fun z ↦ RadialBasis.polyharmonicKernel k z x :=
            funext fun z ↦ phsKernel_def k z x
          rw [boundaryOp_of_mem_neumann hpart.2 ν _ hm2, normalDeriv_def, hz]
        rw [hfun]
        exact RadialBasis.continuous_normalDeriv_polyharmonicKernel_center hk3 (Q m) (ν (Q m))
  have hg_an : ∀ r, AnalyticOnNhd ℝ (g r) Sᶜ := by
    refine Fin.addCases (fun h ↦ ?_) (fun m ↦ ?_)
    · simp only [g, Fin.addCases_left]
      refine (analyticOnNhd_ellipticOp_phsKernel_center hk3 c b ρ (P h)).mono fun x hx hmem ↦ ?_
      exact hx (Or.inl ⟨h, hmem.symm⟩)
    · simp only [g, Fin.addCases_right]
      refine (analyticOnNhd_boundaryOp_phsKernel_center hk3 hpart ν (hQ_mem m)).mono
        fun x hx hmem ↦ ?_
      exact hx (Or.inr ⟨m, hmem.symm⟩)
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ r : Fin (N_I + N_B), coeff r * g r x
  have hF_eq : ∀ x, F x =
      ∑ h : Fin N_I, α h * ellipticOp c b ρ (fun z ↦ phsKernel k z x) (P h) +
        ∑ m : Fin N_B, β m * boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x) (Q m) := by
    intro x
    simp only [F, coeff, g, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  have hF_an : AnalyticOnNhd ℝ F Sᶜ := fun x hx ↦
    Finset.analyticAt_fun_sum Finset.univ fun r _ ↦ analyticAt_const.mul (hg_an r x hx)
  have hli := linearIndependent_kansaBasis b ρ hd hk hΩ hpart hc hν hP_mem hP_inj hQ_mem hQ_inj
  have hdense : Dense Sᶜ :=
    (RadialBasis.isOpen_isConnected_dense_compl_of_finite hrank hS_fin).2.2.1
  have hli_res := RadialBasis.linearIndependent_domRestrict_of_dense hdense hg_cont hli
  have hF_ne : ∃ x ∈ Sᶜ, F x ≠ 0 := by
    by_contra hvan
    push Not at hvan
    obtain ⟨r₀, hr₀⟩ := hnz
    have hcomb : ∑ r : Fin (N_I + N_B), coeff r • Sᶜ.domRestrict (g r) = 0 := by
      ext ⟨x, hx⟩
      simpa [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict_apply]
        using hvan x hx
    exact hr₀ (Fintype.linearIndependent_iff.mp hli_res coeff hcomb r₀)
  have hset :
      {x : EuclideanSpace ℝ (Fin d) |
        (∑ h : Fin N_I, α h * ellipticOp c b ρ (fun z ↦ phsKernel k z x) (P h) +
          ∑ m : Fin N_B, β m * boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x) (Q m)) = 0} =
      {x : EuclideanSpace ℝ (Fin d) | F x = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, hF_eq]
  rw [hset]
  exact RadialBasis.measure_setOf_eq_zero_of_analyticOnNhd_compl hrank hS_fin.countable hF_an hF_ne

/-- Lebesgue-nullity of the zero set $Z(F) = \{A \in \mathbb{R}^d \mid \det(K_I(A)) = 0\}$ whenever
$\det(K_N) \neq 0$ (`elliptic4.tex` lines 255–279). -/
theorem volume_det_kansaInternalAuxMatrix_eq_zero_of_det_ne_zero {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {pNew : EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ m, Q m ∈ Γ₂ → ν (Q m) ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hpNew_mem : pNew ∈ Ω) (hpNew_ne : ∀ h, P h ≠ pNew)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hdet : (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {x : EuclideanSpace ℝ (Fin d) |
        (kansaInternalAuxMatrix k Γ₁ Γ₂ c b ρ ν P pNew Q A x).det = 0} = 0 := by
  let P' : Fin (N_I + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc P pNew
  have hP'_mem : ∀ h, P' h ∈ Ω := by
    refine Fin.lastCases ?_ fun h ↦ ?_
    · simpa [P'] using hpNew_mem
    · simpa [P'] using hP_mem h
  have hP'_inj : Function.Injective P' := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [P', Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact (hpNew_ne j hij.symm).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [P', Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact (hpNew_ne i hij).elim
      | cast j =>
        simp only [P', Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hP_inj hij)
  obtain ⟨α, β, hexp, hlast⟩ := det_kansaInternalAuxMatrix_eq k Γ₁ Γ₂ c b ρ ν P pNew Q A
  have hα_ne : α (Fin.last N_I) ≠ 0 := by
    intro h0
    apply abs_ne_zero.mpr hdet
    rw [← hlast, h0, abs_zero]
  have hset :
      {x : EuclideanSpace ℝ (Fin d) |
        (kansaInternalAuxMatrix k Γ₁ Γ₂ c b ρ ν P pNew Q A x).det = 0} =
      {x : EuclideanSpace ℝ (Fin d) |
        (∑ h : Fin (N_I + 1), α h * ellipticOp c b ρ (fun z ↦ phsKernel k z x) (P' h) +
          ∑ m : Fin N_B, β m * boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x) (Q m)) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, hexp x, P']
  rw [hset]
  refine volume_zero_linear_comb_kansaBasis hd hk hΩ hpart hc hν hP'_mem hP'_inj hQ_mem hQ_inj ?_
  refine ⟨Fin.castAdd N_B (Fin.last N_I), ?_⟩
  simpa using hα_ne

/-- Lebesgue-nullity of the zero set $Z(G) = \{A \in \mathbb{R}^d \mid \det(K_B(A)) = 0\}$ whenever
$\det(K_N) \neq 0$ (`elliptic4.tex` lines 255–279). -/
theorem volume_det_kansaBoundaryAuxMatrix_eq_zero_of_det_ne_zero {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {qNew : EuclideanSpace ℝ (Fin d)}
    {A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ m, Q m ∈ Γ₂ → ν (Q m) ≠ 0) (hqNew_ν : qNew ∈ Γ₂ → ν qNew ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hqNew_mem : qNew ∈ frontier Ω) (hqNew_ne : ∀ m, Q m ≠ qNew)
    (hdet : (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {x : EuclideanSpace ℝ (Fin d) |
        (kansaBoundaryAuxMatrix k Γ₁ Γ₂ c b ρ ν P Q qNew A x).det = 0} = 0 := by
  let Q' : Fin (N_B + 1) → EuclideanSpace ℝ (Fin d) := Fin.snoc Q qNew
  have hQ'_mem : ∀ m, Q' m ∈ frontier Ω := by
    refine Fin.lastCases ?_ fun m ↦ ?_
    · simpa [Q'] using hqNew_mem
    · simpa [Q'] using hQ_mem m
  have hQ'_ν : ∀ m, Q' m ∈ Γ₂ → ν (Q' m) ≠ 0 := by
    refine Fin.lastCases ?_ fun m ↦ ?_
    · simpa [Q'] using hqNew_ν
    · simpa [Q'] using hν m
  have hQ'_inj : Function.Injective Q' := by
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Q', Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact (hqNew_ne j hij.symm).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Q', Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact (hqNew_ne i hij).elim
      | cast j =>
        simp only [Q', Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hQ_inj hij)
  obtain ⟨α, β, hexp, hlast⟩ := det_kansaBoundaryAuxMatrix_eq k Γ₁ Γ₂ c b ρ ν P Q qNew A
  have hβ_ne : β (Fin.last N_B) ≠ 0 := hlast.symm ▸ hdet
  have hset :
      {x : EuclideanSpace ℝ (Fin d) |
        (kansaBoundaryAuxMatrix k Γ₁ Γ₂ c b ρ ν P Q qNew A x).det = 0} =
      {x : EuclideanSpace ℝ (Fin d) |
        (∑ h : Fin N_I, α h * ellipticOp c b ρ (fun z ↦ phsKernel k z x) (P h) +
          ∑ m : Fin (N_B + 1), β m * boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z x) (Q' m)) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, hexp x, Q']
  rw [hset]
  refine volume_zero_linear_comb_kansaBasis hd hk hΩ hpart hc hQ'_ν hP_mem hP_inj hQ'_mem hQ'_inj ?_
  refine ⟨Fin.natAdd N_I (Fin.last N_B), ?_⟩
  dsimp only
  rwa [Fin.addCases_right]

end Papers.arxiv_2410_03279
