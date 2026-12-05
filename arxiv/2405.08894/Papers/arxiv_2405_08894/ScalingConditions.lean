module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Marouan
   Handa, Jan Zeman, "Global weight optimization of frame structures under free-vibration
   eigenvalue constraints", arXiv:2405.08894, https://arxiv.org/abs/2405.08894, DOI:
   https://doi.org/10.1137/24M1713934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08894.BilevelScaling

import PaperLib.Optimization.SumOfSquares.MomentCone

/-!
# Scaling Solvability, Supremum Formula, and Linearized Initial Upper Bound

This module formalizes the remaining theorems of Section 3.2 of Marek Tyburec, Michal Kočvara,
Marouan Handa, and Jan Zeman, *Global weight optimization of frame structures under
free-vibration eigenvalue constraints* (`arXiv:2405.08894`).

## Main declarations

- Compact sphere scaling & supremum formula:
  `exists_pos_scaling_posSemidef_sub_of_strict`, `rayleighMin_le_of_mem_ker_bending`,
  `iSup_rayleighMin_eq_of_nonempty`, `exists_pos_scaling_fv_imp`,
  `exists_pos_scaling_fv_of_strict`.
- Lower-level feasibility characterization:
  `FrameProblem.nonempty_lowerFeasible_imp`,
  `FrameProblem.interior_lowerFeasible_nonempty_of_strict`.
- Linearized initial upper-bound SDP:
  `complianceBlock_neg_posSemidef_iff`,
  `FrameProblem.linearStaticK`, `FrameProblem.linearVibK`,
  `FrameProblem.range_linearStaticK_eq`, `FrameProblem.range_linearVibK_eq`,
  `FrameProblem.IsLinearInitFeasible`, `FrameProblem.exists_scaling_of_linearInit_strict`.

## Source correspondence

Corresponds to `document_siopt2.tex`:
- `\label{prop:supremum}`: `iSup_rayleighMin_eq_of_nonempty` (`Ker(K2 + K3) \ Ker(M1)`).
- `\label{prop:scaling}`: `exists_pos_scaling_fv_imp`, `exists_pos_scaling_fv_of_strict`.
- `\label{th:feasibility_cond}`: `FrameProblem.nonempty_lowerFeasible_imp`,
  `FrameProblem.interior_lowerFeasible_nonempty_of_strict`.
- `\label{lemma:initial_ub}`: `complianceBlock_neg_posSemidef_iff`,
  `FrameProblem.IsLinearInitFeasible`, `FrameProblem.exists_scaling_of_linearInit_strict`.

## Formalization Notes

- As witnessed by concrete finite-dimensional counterexamples in
  `Papers/arxiv_2405_08894/Counterexamples.lean`, and `\label{lemma:initial_ub}` require strict
  membrane
  positivity on `Ker(\hat{K}^{(2)} + \hat{K}^{(3)}) \cap Im(K)` (and positivity `0 < aHat e` or
  kernel-adapted basis for `\label{lemma:initial_ub}`) rather than non-strict `\succeq 0` on
  `Ker(\hat{K}^{(2)} + \hat{K}^{(3)}) \cap Im(M)`. The forward directions here state the exact
  necessity implications verbatim; the converses establish sufficiency under the sharp repairs.
-/

public section

open Filter Optimization.SumOfSquares Set Topology
open scoped Matrix

namespace Papers.arxiv_2405_08894

/-! ### Compact Sphere Scaling Theorem, Supremum Formula, and Feasibility -/

section FreeVibrationScaling

variable {Elem n : Type*} [Fintype Elem] [Fintype n]

private lemma dotProduct_pos_of_mem_range {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {w : n → ℝ} (hw : w ∈ LinearMap.range K.mulVecLin) (hw0 : w ≠ 0) :
    0 < dotProduct w (K.mulVec w) := by
  have hnn : 0 ≤ dotProduct w (K.mulVec w) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg w
  refine lt_of_le_of_ne hnn fun heq ↦ hw0 ?_
  have hker : K.mulVec w = 0 :=
    LinearMap.mem_ker.mp ((hK.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr heq.symm)
  obtain ⟨u, hu⟩ := hw
  rw [Matrix.mulVecLin_apply] at hu
  have hww : dotProduct w w = 0 := by
    calc dotProduct w w = dotProduct (K.mulVec u) w := by rw [hu]
      _ = dotProduct u (Kᵀ.mulVec w) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            dotProduct_comm]
      _ = dotProduct u (K.mulVec w) := by
          rw [Matrix.isHermitian_iff_isSymm.mp hK.isHermitian]
      _ = 0 := by rw [hker, dotProduct_zero]
  exact dotProduct_self_eq_zero.mp hww

private lemma continuous_quadForm (A : Matrix n n ℝ) :
    Continuous (fun v : n → ℝ ↦ dotProduct v (A.mulVec v)) := by
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  refine (continuous_apply i).mul (continuous_finsetSum _ fun j _ ↦ ?_)
  exact continuous_const.mul (continuous_apply j)

private lemma ker_le_subterms_of_range_le
    {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef)
    {M0 : Matrix n n ℝ} (hM0 : M0.PosSemidef)
    {M1 : Elem → Matrix n n ℝ} (hM1 : ∀ e, (M1 e).PosSemidef)
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    (hrange : LinearMap.range (affineMass M0 M1 aHat).mulVecLin ≤
      LinearMap.range (polyStiffness K1 K2 K3 aHat).mulVecLin)
    {v : n → ℝ} (hv : v ∈ LinearMap.ker (polyStiffness K1 K2 K3 aHat).mulVecLin) :
    v ∈ LinearMap.ker (hatStiffTerm K1 1 aHat).mulVecLin ∧
      v ∈ LinearMap.ker (hatStiffTerm K2 2 aHat).mulVecLin ∧
      v ∈ LinearMap.ker (hatStiffTerm K3 3 aHat).mulVecLin ∧
      v ∈ LinearMap.ker M0.mulVecLin ∧
      v ∈ LinearMap.ker (hatMass1 M1 aHat).mulVecLin := by
  have hhatK1 := posSemidef_hatStiffTerm hK1 1 ha
  have hhatK2 := posSemidef_hatStiffTerm hK2 2 ha
  have hhatK3 := posSemidef_hatStiffTerm hK3 3 ha
  have hhatM1 := posSemidef_hatMass1 hM1 ha
  have hK := posSemidef_polyStiffness hK1 hK2 hK3 ha
  have hM := posSemidef_affineMass hM0 hM1 ha
  rw [polyStiffness_eq_hatStiff_add, (hhatK1.add hhatK2).ker_add_eq_inf hhatK3,
    hhatK1.ker_add_eq_inf hhatK2] at hv
  rcases hv with ⟨⟨hv1, hv2⟩, hv3⟩
  have hvK : v ∈ LinearMap.ker (polyStiffness K1 K2 K3 aHat).mulVecLin := by
    rw [polyStiffness_eq_hatStiff_add, (hhatK1.add hhatK2).ker_add_eq_inf hhatK3,
      hhatK1.ker_add_eq_inf hhatK2]
    exact ⟨⟨hv1, hv2⟩, hv3⟩
  obtain ⟨ε, _, hsub⟩ :=
    (Matrix.PosSemidef.range_le_iff_exists_pos_sub_posSemidef hK hM).mp hrange
  have hvM : v ∈ LinearMap.ker (affineMass M0 M1 aHat).mulVecLin := by
    rw [hM.mem_ker_mulVecLin_iff_dotProduct_eq_zero]
    have hK0 := (hK.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hvK
    have hsub0 : 0 ≤ dotProduct v ((polyStiffness K1 K2 K3 aHat -
        ε • affineMass M0 M1 aHat).mulVec v) := by
      simpa only [star_trivial] using hsub.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hK0, zero_sub] at hsub0
    have hMnn : 0 ≤ dotProduct v ((affineMass M0 M1 aHat).mulVec v) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v
    nlinarith
  rw [affineMass_def, ← hatMass1_def, hM0.ker_add_eq_inf hhatM1] at hvM
  exact ⟨hv1, hv2, hv3, hvM.1, hvM.2⟩

private lemma dotProduct_eq_of_split_ker {P : Matrix n n ℝ} (hP : P.IsHermitian)
    {v u w : n → ℝ} (hsum : v = u + w) (hw : w ∈ LinearMap.ker P.mulVecLin) :
    dotProduct v (P.mulVec v) = dotProduct u (P.mulVec u) := by
  have hPw : P.mulVec w = 0 := LinearMap.mem_ker.mp hw
  have hwPu : dotProduct w (P.mulVec u) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.isHermitian_iff_isSymm.mp hP, hPw, zero_dotProduct]
  rw [hsum, Matrix.mulVec_add, hPw, add_zero, add_dotProduct, hwPu, add_zero]

private lemma range_polyStiffness_smul_le {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    {δ : ℝ} (hδ : 0 < δ) :
    LinearMap.range (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e)).mulVecLin ≤
      LinearMap.range (polyStiffness K1 K2 K3 aHat).mulVecLin := by
  have hK := posSemidef_polyStiffness hK1 hK2 hK3 ha
  have hKδ := posSemidef_polyStiffness hK1 hK2 hK3 (fun e ↦ mul_nonneg hδ.le (ha e))
  let Cmax : ℝ := max δ (max (δ ^ 2) (δ ^ 3))
  have hCpos : 0 < Cmax := lt_of_lt_of_le hδ (le_max_left _ _)
  refine (Matrix.PosSemidef.range_le_iff_exists_pos_sub_posSemidef hK hKδ).mpr
    ⟨Cmax⁻¹, inv_pos.mpr hCpos, ?_⟩
  have hsub : (Cmax • polyStiffness K1 K2 K3 aHat -
      polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e)).PosSemidef := by
    rw [polyStiffness_eq_hatStiff_add, polyStiffness_smul_eq_hatStiff, smul_add, smul_add]
    have hrew : Cmax • hatStiffTerm K1 1 aHat + Cmax • hatStiffTerm K2 2 aHat +
          Cmax • hatStiffTerm K3 3 aHat -
          (δ • hatStiffTerm K1 1 aHat + δ ^ 2 • hatStiffTerm K2 2 aHat +
          δ ^ 3 • hatStiffTerm K3 3 aHat) =
        (Cmax - δ) • hatStiffTerm K1 1 aHat +
          (Cmax - δ ^ 2) • hatStiffTerm K2 2 aHat +
          (Cmax - δ ^ 3) • hatStiffTerm K3 3 aHat := by
      ext i j; simp; ring
    rw [hrew]
    exact (((posSemidef_hatStiffTerm hK1 1 ha).smul (sub_nonneg.mpr (le_max_left _ _))).add
      ((posSemidef_hatStiffTerm hK2 2 ha).smul
        (sub_nonneg.mpr ((le_max_left _ _).trans (le_max_right _ _))))).add
      ((posSemidef_hatStiffTerm hK3 3 ha).smul
        (sub_nonneg.mpr ((le_max_right _ _).trans (le_max_right _ _))))
  have heq : polyStiffness K1 K2 K3 aHat -
      Cmax⁻¹ • polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) =
      Cmax⁻¹ • (Cmax • polyStiffness K1 K2 K3 aHat -
        polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul]
  rw [heq]
  exact hsub.smul (inv_nonneg.mpr hCpos.le)

/-- **Sharp Free-Vibration Scaling Theorem**: if `Im(M(aHat)) ⊆ Im(K(aHat))` and
`hatK₁ - λ hatM₁` is strictly positive on every nonzero vector in
`Ker(hatK₂ + hatK₃) ∩ Im(K(aHat))`, then there exists `δ₀ > 0` such that
`(K(δ aHat) - λ M(δ aHat)).PosSemidef` for all `δ ≥ δ₀`. -/
theorem exists_pos_scaling_posSemidef_sub_of_strict
    {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef)
    {M0 : Matrix n n ℝ} (hM0 : M0.PosSemidef)
    {M1 : Elem → Matrix n n ℝ} (hM1 : ∀ e, (M1 e).PosSemidef)
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) {lam : ℝ}
    (hrange : LinearMap.range (affineMass M0 M1 aHat).mulVecLin ≤
      LinearMap.range (polyStiffness K1 K2 K3 aHat).mulVecLin)
    (hstrict : ∀ w : n → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm K2 2 aHat + hatStiffTerm K3 3 aHat).mulVecLin →
      w ∈ LinearMap.range (polyStiffness K1 K2 K3 aHat).mulVecLin →
      w ≠ 0 →
      0 < dotProduct w ((hatStiffTerm K1 1 aHat - lam • hatMass1 M1 aHat).mulVec w)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≥ δ₀,
      (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) -
        lam • affineMass M0 M1 (fun e ↦ δ * aHat e)).PosSemidef := by
  classical
  let K := polyStiffness K1 K2 K3 aHat
  let hatK1 := hatStiffTerm K1 1 aHat
  let hatK2 := hatStiffTerm K2 2 aHat
  let hatK3 := hatStiffTerm K3 3 aHat
  let hatM1 := hatMass1 M1 aHat
  have hK := posSemidef_polyStiffness hK1 hK2 hK3 ha
  have hhatK1 := posSemidef_hatStiffTerm hK1 1 ha
  have hhatK2 := posSemidef_hatStiffTerm hK2 2 ha
  have hhatK3 := posSemidef_hatStiffTerm hK3 3 ha
  have hhatM1 := posSemidef_hatMass1 hM1 ha
  let A : Matrix n n ℝ := hatK1 - lam • hatM1
  let B : Matrix n n ℝ := hatK2 + hatK3
  have hB_psd : B.PosSemidef := hhatK2.add hhatK3
  let fA : (n → ℝ) → ℝ := fun v ↦ dotProduct v (A.mulVec v)
  let fB : (n → ℝ) → ℝ := fun v ↦ dotProduct v (B.mulVec v)
  let fM0 : (n → ℝ) → ℝ := fun v ↦ dotProduct v (M0.mulVec v)
  let S : Set (n → ℝ) :=
    Metric.sphere (0 : n → ℝ) 1 ∩ (LinearMap.range K.mulVecLin : Set (n → ℝ))
  have hS_comp : IsCompact S := (isCompact_sphere (0 : n → ℝ) 1).inter_right
    (LinearMap.range K.mulVecLin).isClosed_of_finiteDimensional
  have hsplit_vec : ∀ v : n → ℝ, ∃ u w : n → ℝ,
      v = u + w ∧ u ∈ LinearMap.range K.mulVecLin ∧ w ∈ LinearMap.ker K.mulVecLin := fun v ↦ by
    let b := hK.isHermitian.eigenvectorBasis
    let lamK := hK.isHermitian.eigenvalues
    have hinner : ∀ (i : n) (x : n → ℝ),
        inner ℝ (b i) (WithLp.toLp 2 x) = dotProduct (b i).ofLp x := fun i x ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hv_repr : v = ∑ i : n, dotProduct (b i).ofLp v • (b i).ofLp := by
      simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, hinner] using
        congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 v)).symm
    let p : n → Prop := fun i ↦ lamK i ≠ 0
    refine ⟨∑ i ∈ Finset.univ.filter p, dotProduct (b i).ofLp v • (b i).ofLp,
      ∑ i ∈ Finset.univ.filter (fun i ↦ ¬p i), dotProduct (b i).ofLp v • (b i).ofLp, ?_, ?_, ?_⟩
    · conv_lhs => rw [hv_repr]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ p _).symm
    · refine ⟨∑ i ∈ Finset.univ.filter p,
          (dotProduct (b i).ofLp v / lamK i) • (b i).ofLp, ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Matrix.mulVec_smul, hK.isHermitian.mulVec_eigenvectorBasis, smul_smul,
        div_mul_cancel₀ _ (Finset.mem_filter.mp hi).2]
    · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have hzero : hK.isHermitian.eigenvalues i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
        rw [Matrix.mulVec_smul, hK.isHermitian.mulVec_eigenvectorBasis, hzero, zero_smul,
          smul_zero]
  have hunit_imp : ∀ δ₀ : ℝ, 1 ≤ δ₀ →
      (∀ δ ≥ δ₀, ∀ u ∈ S,
        0 ≤ fA u + δ * fB u - δ⁻¹ * (max lam 0 * fM0 u)) →
      ∀ δ ≥ δ₀, (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) -
        lam • affineMass M0 M1 (fun e ↦ δ * aHat e)).PosSemidef := by
    intro δ₀ hδ₀ hS δ hδ
    have hδ1 : 1 ≤ δ := hδ₀.trans hδ
    have hδ_pos : 0 < δ := zero_lt_one.trans_le hδ1
    have hHerm : (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) -
        lam • affineMass M0 M1 (fun e ↦ δ * aHat e)).IsHermitian :=
      (posSemidef_polyStiffness hK1 hK2 hK3 (fun e ↦ mul_nonneg hδ_pos.le (ha e))).isHermitian.sub
        ((posSemidef_affineMass hM0 hM1 (fun e ↦ mul_nonneg hδ_pos.le (ha e))).isHermitian.smul
          (IsSelfAdjoint.all lam))
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    rw [star_trivial]
    obtain ⟨u, w, rfl, hu_im, hw_ker⟩ := hsplit_vec v
    obtain ⟨hw1, hw2, hw3, hwm0, hwm1⟩ :=
      ker_le_subterms_of_range_le hK1 hK2 hK3 hM0 hM1 ha hrange hw_ker
    have h1 := dotProduct_eq_of_split_ker hhatK1.isHermitian (v := u + w) (u := u) rfl hw1
    have h2 := dotProduct_eq_of_split_ker hhatK2.isHermitian (v := u + w) (u := u) rfl hw2
    have h3 := dotProduct_eq_of_split_ker hhatK3.isHermitian (v := u + w) (u := u) rfl hw3
    have hm0 := dotProduct_eq_of_split_ker hM0.isHermitian (v := u + w) (u := u) rfl hwm0
    have hm1 := dotProduct_eq_of_split_ker hhatM1.isHermitian (v := u + w) (u := u) rfl hwm1
    have hquad_eq : dotProduct (u + w)
        ((polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) -
          lam • affineMass M0 M1 (fun e ↦ δ * aHat e)).mulVec (u + w)) =
        δ * fA u + δ ^ 2 * (dotProduct u (hatK2.mulVec u)) +
          δ ^ 3 * (dotProduct u (hatK3.mulVec u)) - lam * fM0 u := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_polyStiffness_smul, dotProduct_affineMass_smul, h1, h2, h3, hm0, hm1]
      simp only [fA, A, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, fM0]
      ring
    rw [hquad_eq]
    by_cases hu0 : u = 0
    · subst hu0; simp [fA, fM0]
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let uHat : n → ℝ := ‖u‖⁻¹ • u
      have huHat_S : uHat ∈ S := by
        refine ⟨mem_sphere_zero_iff_norm.mpr ?_, Submodule.smul_mem _ _ hu_im⟩
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
      have hscale : ∀ P : Matrix n n ℝ,
          dotProduct u (P.mulVec u) = ‖u‖ ^ 2 * dotProduct uHat (P.mulVec uHat) := fun P ↦ by
        simp only [uHat, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        field_simp [hnorm_pos.ne']
      have hS_u := hS δ hδ uHat huHat_S
      have h3_nn : 0 ≤ dotProduct uHat (hatK3.mulVec uHat) := by
        simpa only [star_trivial] using hhatK3.dotProduct_mulVec_nonneg uHat
      have hsq : δ ≤ δ ^ 2 := by nlinarith
      have hB_bound : δ * fB uHat ≤
          δ * dotProduct uHat (hatK2.mulVec uHat) +
            δ ^ 2 * dotProduct uHat (hatK3.mulVec uHat) := by
        have hB_eq : fB uHat =
            dotProduct uHat (hatK2.mulVec uHat) + dotProduct uHat (hatK3.mulVec uHat) := by
          simp only [fB, B, Matrix.add_mulVec, dotProduct_add]
        rw [hB_eq]
        nlinarith
      have hm0_nn : 0 ≤ fM0 uHat := by
        simpa only [fM0, star_trivial] using hM0.dotProduct_mulVec_nonneg uHat
      have hlam_bound : lam * fM0 uHat ≤ max lam 0 * fM0 uHat :=
        mul_le_mul_of_nonneg_right (le_max_left lam 0) hm0_nn
      have hcomb : 0 ≤ fA uHat + δ * dotProduct uHat (hatK2.mulVec uHat) +
          δ ^ 2 * dotProduct uHat (hatK3.mulVec uHat) - δ⁻¹ * (lam * fM0 uHat) := by
        have := mul_le_mul_of_nonneg_left hlam_bound (inv_nonneg.mpr hδ_pos.le)
        linarith
      have hrew_prod : δ * fA u + δ ^ 2 * dotProduct u (hatK2.mulVec u) +
            δ ^ 3 * dotProduct u (hatK3.mulVec u) - lam * fM0 u =
          ‖u‖ ^ 2 * (δ * (fA uHat + δ * dotProduct uHat (hatK2.mulVec uHat) +
            δ ^ 2 * dotProduct uHat (hatK3.mulVec uHat) - δ⁻¹ * (lam * fM0 uHat))) := by
        rw [show fA u = dotProduct u (A.mulVec u) from rfl, hscale A, hscale hatK2, hscale hatK3,
          show fM0 u = dotProduct u (M0.mulVec u) from rfl, hscale M0]
        simp only [fA, fM0]
        rw [mul_sub, ← mul_assoc δ (δ⁻¹), mul_inv_cancel₀ hδ_pos.ne', one_mul]
        ring
      rw [hrew_prod]
      exact mul_nonneg (sq_nonneg ‖u‖) (mul_nonneg hδ_pos.le hcomb)
  by_cases hS_ne : S.Nonempty
  · obtain ⟨uM0, _, hmaxM0⟩ :=
      hS_comp.exists_isMaxOn hS_ne (continuous_quadForm M0).continuousOn
    obtain ⟨uAmin, _, hminA⟩ :=
      hS_comp.exists_isMinOn hS_ne (continuous_quadForm A).continuousOn
    let CM : ℝ := max (max lam 0 * fM0 uM0) 0
    have hCM_bound : ∀ u ∈ S, max lam 0 * fM0 u ≤ CM := fun u hu ↦
      (mul_le_mul_of_nonneg_left (hmaxM0 hu) (le_max_right lam 0)).trans (le_max_left _ _)
    let CA : ℝ := max (-fA uAmin) 0
    have hCA_bound : ∀ u ∈ S, -CA ≤ fA u := fun u hu ↦ by
      have : -fA uAmin ≤ CA := le_max_left _ _
      linarith [show fA uAmin ≤ fA u from hminA hu]
    let Z : Set (n → ℝ) := S ∩ fB ⁻¹' {0}
    have hZ_comp : IsCompact Z :=
      hS_comp.inter_right (isClosed_singleton.preimage (continuous_quadForm B))
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Z, 2 * ε ≤ fA u := by
      by_cases hZ_ne : Z.Nonempty
      · obtain ⟨uZ, huZ, hminZ⟩ :=
          hZ_comp.exists_isMinOn hZ_ne (continuous_quadForm A).continuousOn
        have huZ_S : uZ ∈ S := huZ.1
        have huZ_ne : uZ ≠ 0 := fun h0 ↦ by
          have hs := mem_sphere_zero_iff_norm.mp huZ_S.1
          rw [h0, norm_zero] at hs
          linarith
        have huZ_B : uZ ∈ LinearMap.ker B.mulVecLin :=
          (hB_psd.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr huZ.2
        have huZ_pos : 0 < fA uZ := hstrict uZ huZ_B huZ_S.2 huZ_ne
        refine ⟨fA uZ / 2, half_pos huZ_pos, fun u hu ↦ ?_⟩
        linarith [show fA uZ ≤ fA u from hminZ hu]
      · exact ⟨1, zero_lt_one, fun u hu ↦ False.elim (hZ_ne ⟨u, hu⟩)⟩
    obtain ⟨ε, hε_pos, hε_Z⟩ := hε_ex
    let Sbad : Set (n → ℝ) := S ∩ fA ⁻¹' Set.Iic ε
    have hSbad_comp : IsCompact Sbad :=
      hS_comp.inter_right (isClosed_Iic.preimage (continuous_quadForm A))
    have hδbad_ex : ∃ δbad : ℝ, 1 ≤ δbad ∧ ∀ δ ≥ δbad, ∀ u ∈ Sbad,
        0 ≤ fA u + δ * fB u - δ⁻¹ * (max lam 0 * fM0 u) := by
      by_cases hbad_ne : Sbad.Nonempty
      · obtain ⟨uB, huB, hminB⟩ :=
          hSbad_comp.exists_isMinOn hbad_ne (continuous_quadForm B).continuousOn
        have huB_B_nn : 0 ≤ fB uB := by
          simpa only [fB, star_trivial] using hB_psd.dotProduct_mulVec_nonneg uB
        have huB_not_Z : uB ∉ Z := fun hZ ↦ by
          have hle : fA uB ≤ ε := huB.2
          have hge : 2 * ε ≤ fA uB := hε_Z uB hZ
          linarith
        have huB_B_pos : 0 < fB uB :=
          lt_of_le_of_ne huB_B_nn fun h0 ↦ huB_not_Z ⟨huB.1, h0.symm⟩
        let δbad : ℝ := max 1 ((CA + CM) / fB uB + 1)
        refine ⟨δbad, le_max_left _ _, fun δ hδ u hu ↦ ?_⟩
        have hδ1 : 1 ≤ δ := (le_max_left _ _).trans hδ
        have hδ_pos : 0 < δ := zero_lt_one.trans_le hδ1
        have hδ_le_inv : δ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hδ1
        have hm0_le : max lam 0 * fM0 u ≤ CM := hCM_bound u hu.1
        have hm0_nn : 0 ≤ max lam 0 * fM0 u := mul_nonneg (le_max_right lam 0)
          (by simpa only [fM0, star_trivial] using hM0.dotProduct_mulVec_nonneg u)
        have hinv_CM : δ⁻¹ * (max lam 0 * fM0 u) ≤ CM := by nlinarith
        have hfB_ge : fB uB ≤ fB u := hminB hu
        have hδ_CA_CM : CA + CM ≤ δ * fB uB := by
          have hdiv : (CA + CM) / fB uB ≤ δ :=
            le_trans (by linarith) ((le_max_right 1 ((CA + CM) / fB uB + 1)).trans hδ)
          exact (div_le_iff₀ huB_B_pos).mp hdiv
        have hδB : CA + CM ≤ δ * fB u := hδ_CA_CM.trans (mul_le_mul_of_nonneg_left hfB_ge hδ_pos.le)
        linarith [hCA_bound u hu.1]
      · exact ⟨1, le_rfl, fun _ _ u hu ↦ False.elim (hbad_ne ⟨u, hu⟩)⟩
    obtain ⟨δbad, hδbad1, hδbad⟩ := hδbad_ex
    let δ₀ : ℝ := max δbad (CM / ε + 1)
    have hδ₀1 : 1 ≤ δ₀ := hδbad1.trans (le_max_left _ _)
    refine ⟨δ₀, zero_lt_one.trans_le hδ₀1, hunit_imp δ₀ hδ₀1 fun δ hδ u hu ↦ ?_⟩
    by_cases hu_bad : u ∈ Sbad
    · exact hδbad δ ((le_max_left _ _).trans hδ) u hu_bad
    · have hA_gt : ε < fA u := by
        by_contra hle
        exact hu_bad ⟨hu, not_lt.mp hle⟩
      have hfB_nn : 0 ≤ fB u := by
        simpa only [fB, star_trivial] using hB_psd.dotProduct_mulVec_nonneg u
      have hδ_pos : 0 < δ := zero_lt_one.trans_le (hδ₀1.trans hδ)
      have hCM_le : max lam 0 * fM0 u ≤ CM := hCM_bound u hu
      have hδ_CM : CM ≤ δ * ε := by
        have hdiv : CM / ε ≤ δ := le_trans (by linarith) ((le_max_right δbad _).trans hδ)
        exact (div_le_iff₀ hε_pos).mp hdiv
      have hinv_le : δ⁻¹ * (max lam 0 * fM0 u) ≤ ε :=
        (mul_le_mul_of_nonneg_left hCM_le (inv_nonneg.mpr hδ_pos.le)).trans
          ((inv_mul_le_iff₀ hδ_pos).mpr hδ_CM)
      nlinarith
  · refine ⟨1, zero_lt_one, hunit_imp 1 le_rfl fun _ _ u hu ↦ False.elim (hS_ne ⟨u, hu⟩)⟩

/-- Upper bound for `rayleighMin` at every vector in `Ker(hatK₂ + hatK₃) \ Ker(hatM₁)`. -/
theorem rayleighMin_le_of_mem_ker_bending {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef)
    {M0 : Matrix n n ℝ} (hM0 : M0.PosSemidef) {M1 : Elem → Matrix n n ℝ}
    (hM1 : ∀ e, (M1 e).PosSemidef) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    {δ : ℝ} (hδ : 0 < δ) {w : n → ℝ}
    (hwK : w ∈ LinearMap.ker (hatStiffTerm K2 2 aHat + hatStiffTerm K3 3 aHat).mulVecLin)
    (hwM1 : w ∉ LinearMap.ker (hatMass1 M1 aHat).mulVecLin) :
    rayleighMin K1 K2 K3 M0 M1 aHat δ ≤
      dotProduct w ((hatStiffTerm K1 1 aHat).mulVec w) /
        dotProduct w ((hatMass1 M1 aHat).mulVec w) := by
  have hhatK1 := posSemidef_hatStiffTerm hK1 1 ha
  have hhatK2 := posSemidef_hatStiffTerm hK2 2 ha
  have hhatK3 := posSemidef_hatStiffTerm hK3 3 ha
  have hhatM1 := posSemidef_hatMass1 hM1 ha
  have hwM : w ∉ LinearMap.ker (affineMass M0 M1 aHat).mulVecLin := by
    rw [affineMass_def, ← hatMass1_def, hM0.ker_add_eq_inf hhatM1]
    exact fun h ↦ hwM1 h.2
  rw [rayleighMin_eq_scaled K1 K2 K3 M0 M1 aHat hδ]
  have hbdd : BddBelow ((fun v : n → ℝ ↦
        (dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) +
          δ * dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) +
          δ ^ 2 * dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v)) /
        (δ⁻¹ * dotProduct v (M0.mulVec v) + dotProduct v ((hatMass1 M1 aHat).mulVec v))) ''
      {v : n → ℝ | v ∉ LinearMap.ker (affineMass M0 M1 aHat).mulVecLin}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    have hv1 : 0 ≤ dotProduct v ((hatStiffTerm K1 1 aHat).mulVec v) := by
      simpa only [star_trivial] using hhatK1.dotProduct_mulVec_nonneg v
    have hv2 : 0 ≤ dotProduct v ((hatStiffTerm K2 2 aHat).mulVec v) := by
      simpa only [star_trivial] using hhatK2.dotProduct_mulVec_nonneg v
    have hv3 : 0 ≤ dotProduct v ((hatStiffTerm K3 3 aHat).mulVec v) := by
      simpa only [star_trivial] using hhatK3.dotProduct_mulVec_nonneg v
    have hvm0 : 0 ≤ dotProduct v (M0.mulVec v) := by
      simpa only [star_trivial] using hM0.dotProduct_mulVec_nonneg v
    have hvm1 : 0 ≤ dotProduct v ((hatMass1 M1 aHat).mulVec v) := by
      simpa only [star_trivial] using hhatM1.dotProduct_mulVec_nonneg v
    exact div_nonneg (by positivity) (by positivity)
  have hcs := csInf_le hbdd ⟨w, hwM, rfl⟩
  rw [hhatK2.ker_add_eq_inf hhatK3] at hwK
  have hw2 : dotProduct w ((hatStiffTerm K2 2 aHat).mulVec w) = 0 :=
    (hhatK2.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hwK.1
  have hw3 : dotProduct w ((hatStiffTerm K3 3 aHat).mulVec w) = 0 :=
    (hhatK3.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hwK.2
  have hm1_pos : 0 < dotProduct w ((hatMass1 M1 aHat).mulVec w) :=
    lt_of_le_of_ne (by simpa only [star_trivial] using hhatM1.dotProduct_mulVec_nonneg w)
      (Ne.symm (mt (hhatM1.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr hwM1))
  have hm0_nn : 0 ≤ dotProduct w (M0.mulVec w) := by
    simpa only [star_trivial] using hM0.dotProduct_mulVec_nonneg w
  have hk1_nn : 0 ≤ dotProduct w ((hatStiffTerm K1 1 aHat).mulVec w) := by
    simpa only [star_trivial] using hhatK1.dotProduct_mulVec_nonneg w
  have hle : (dotProduct w ((hatStiffTerm K1 1 aHat).mulVec w) + δ * 0 + δ ^ 2 * 0) /
      (δ⁻¹ * dotProduct w (M0.mulVec w) + dotProduct w ((hatMass1 M1 aHat).mulVec w)) ≤
      dotProduct w ((hatStiffTerm K1 1 aHat).mulVec w) /
        dotProduct w ((hatMass1 M1 aHat).mulVec w) := by
    rw [mul_zero, add_zero, mul_zero, add_zero]
    exact div_le_div_of_nonneg_left hk1_nn hm1_pos (by nlinarith [inv_nonneg.mpr hδ.le])
  dsimp only at hcs
  rw [hw2, hw3] at hcs
  exact hcs.trans hle

/-- Exact supremum formula (`\label{prop:supremum}`, repaired on
`Ker(hatK₂ + hatK₃) \ Ker(hatM₁)`): when `Im(M(aHat)) ⊆ Im(K(aHat))` and
`Ker(hatK₂ + hatK₃) \ Ker(hatM₁)` is nonempty, `⨆_{δ > 0} λ_min(δ aHat)` equals `sInf` of
`(wᵀ hatK₁ w) / (wᵀ hatM₁ w)` over `Ker(hatK₂ + hatK₃) \ Ker(hatM₁)`. -/
theorem iSup_rayleighMin_eq_of_nonempty {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef)
    {M0 : Matrix n n ℝ} (hM0 : M0.PosSemidef)
    {M1 : Elem → Matrix n n ℝ} (hM1 : ∀ e, (M1 e).PosSemidef)
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    (hrange : LinearMap.range (affineMass M0 M1 aHat).mulVecLin ≤
      LinearMap.range (polyStiffness K1 K2 K3 aHat).mulVecLin)
    (hne : ∃ w : n → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm K2 2 aHat + hatStiffTerm K3 3 aHat).mulVecLin ∧
      w ∉ LinearMap.ker (hatMass1 M1 aHat).mulVecLin) :
    (⨆ d : Set.Ioi (0 : ℝ), rayleighMin K1 K2 K3 M0 M1 aHat d.1) =
      sInf ((fun w : n → ℝ ↦
          dotProduct w ((hatStiffTerm K1 1 aHat).mulVec w) /
            dotProduct w ((hatMass1 M1 aHat).mulVec w)) ''
        {w : n → ℝ |
          w ∈ LinearMap.ker (hatStiffTerm K2 2 aHat + hatStiffTerm K3 3 aHat).mulVecLin ∧
          w ∉ LinearMap.ker (hatMass1 M1 aHat).mulVecLin}) := by
  let Wset : Set (n → ℝ) :=
    {w : n → ℝ |
      w ∈ LinearMap.ker (hatStiffTerm K2 2 aHat + hatStiffTerm K3 3 aHat).mulVecLin ∧
      w ∉ LinearMap.ker (hatMass1 M1 aHat).mulVecLin}
  let q : (n → ℝ) → ℝ := fun w ↦
    dotProduct w ((hatStiffTerm K1 1 aHat).mulVec w) /
      dotProduct w ((hatMass1 M1 aHat).mulVec w)
  have hhatK1 := posSemidef_hatStiffTerm hK1 1 ha
  have hhatM1 := posSemidef_hatMass1 hM1 ha
  obtain ⟨w₀, hw₀K, hw₀M1⟩ := hne
  have hBdd : BddAbove (Set.range fun d : Set.Ioi (0 : ℝ) ↦
      rayleighMin K1 K2 K3 M0 M1 aHat d.1) := by
    refine ⟨q w₀, ?_⟩
    rintro _ ⟨d, rfl⟩
    exact rayleighMin_le_of_mem_ker_bending hK1 hK2 hK3 hM0 hM1 ha d.2 hw₀K hw₀M1
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun d ↦ le_csInf ⟨q w₀, ⟨w₀, ⟨hw₀K, hw₀M1⟩, rfl⟩⟩ ?_
    rintro _ ⟨w, ⟨hwK, hwM1⟩, rfl⟩
    exact rayleighMin_le_of_mem_ker_bending hK1 hK2 hK3 hM0 hM1 ha d.2 hwK hwM1
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let lam : ℝ := sInf (q '' Wset) - ε
    suffices hlam : lam ≤ ⨆ d : Set.Ioi (0 : ℝ), rayleighMin K1 K2 K3 M0 M1 aHat d.1 by
      dsimp only [lam] at hlam; linarith
    by_cases hlam0 : lam ≤ 0
    · have hr1_nn : 0 ≤ rayleighMin K1 K2 K3 M0 M1 aHat 1 := by
        rw [rayleighMin_def]
        refine le_csInf ?_ ?_
        · have hw₀M : w₀ ∉ LinearMap.ker (affineMass M0 M1 aHat).mulVecLin := by
            rw [affineMass_def, ← hatMass1_def, hM0.ker_add_eq_inf hhatM1]
            exact fun h ↦ hw₀M1 h.2
          exact ⟨_, ⟨w₀, hw₀M, rfl⟩⟩
        · rintro _ ⟨v, _, rfl⟩
          have hK_1 := posSemidef_polyStiffness hK1 hK2 hK3 (fun e ↦ mul_nonneg zero_le_one (ha e))
          have hM_1 := posSemidef_affineMass hM0 hM1 (fun e ↦ mul_nonneg zero_le_one (ha e))
          exact div_nonneg (by simpa only [star_trivial] using hK_1.dotProduct_mulVec_nonneg v)
            (by simpa only [star_trivial] using hM_1.dotProduct_mulVec_nonneg v)
      exact hlam0.trans (hr1_nn.trans (le_ciSup hBdd ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩))
    · have hlam_pos : 0 < lam := not_le.mp hlam0
      have hstrict : ∀ w : n → ℝ,
          w ∈ LinearMap.ker (hatStiffTerm K2 2 aHat + hatStiffTerm K3 3 aHat).mulVecLin →
          w ∈ LinearMap.range (polyStiffness K1 K2 K3 aHat).mulVecLin →
          w ≠ 0 →
          0 < dotProduct w ((hatStiffTerm K1 1 aHat - lam • hatMass1 M1 aHat).mulVec w) := by
        intro w hwK hw_im hw_ne
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        by_cases hwM1 : w ∈ LinearMap.ker (hatMass1 M1 aHat).mulVecLin
        · have hm1_0 : dotProduct w ((hatMass1 M1 aHat).mulVec w) = 0 :=
            (hhatM1.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hwM1
          have hhatK2 := posSemidef_hatStiffTerm hK2 2 ha
          have hhatK3 := posSemidef_hatStiffTerm hK3 3 ha
          rw [hhatK2.ker_add_eq_inf hhatK3] at hwK
          have hw2 : dotProduct w ((hatStiffTerm K2 2 aHat).mulVec w) = 0 :=
            (hhatK2.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hwK.1
          have hw3 : dotProduct w ((hatStiffTerm K3 3 aHat).mulVec w) = 0 :=
            (hhatK3.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hwK.2
          have hK_eq : dotProduct w ((hatStiffTerm K1 1 aHat).mulVec w) =
              dotProduct w ((polyStiffness K1 K2 K3 aHat).mulVec w) := by
            rw [polyStiffness_eq_hatStiff_add, Matrix.add_mulVec, Matrix.add_mulVec,
              dotProduct_add, dotProduct_add, hw2, hw3, add_zero, add_zero]
          rw [hm1_0, mul_zero, sub_zero, hK_eq]
          exact dotProduct_pos_of_mem_range (posSemidef_polyStiffness hK1 hK2 hK3 ha) hw_im hw_ne
        · have hbdd_W : BddBelow (q '' Wset) := ⟨0, by
            rintro _ ⟨u, _, rfl⟩
            exact div_nonneg
              (by simpa only [star_trivial] using hhatK1.dotProduct_mulVec_nonneg u)
              (by simpa only [star_trivial] using hhatM1.dotProduct_mulVec_nonneg u)⟩
          have hle_q : sInf (q '' Wset) ≤ q w := csInf_le hbdd_W ⟨w, ⟨hwK, hwM1⟩, rfl⟩
          have hm1_pos : 0 < dotProduct w ((hatMass1 M1 aHat).mulVec w) :=
            lt_of_le_of_ne (by simpa only [star_trivial] using hhatM1.dotProduct_mulVec_nonneg w)
              (Ne.symm (mt (hhatM1.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr hwM1))
          have hlt_q : lam < q w := by dsimp only [lam]; linarith
          dsimp only [q] at hlt_q
          rw [lt_div_iff₀ hm1_pos] at hlt_q
          linarith
      obtain ⟨δ₀, hδ₀, hpsd⟩ := exists_pos_scaling_posSemidef_sub_of_strict
        hK1 hK2 hK3 hM0 hM1 ha hrange hstrict
      have hKδ := posSemidef_polyStiffness hK1 hK2 hK3 (fun e ↦ mul_nonneg hδ₀.le (ha e))
      have hMδ := posSemidef_affineMass hM0 hM1 (fun e ↦ mul_nonneg hδ₀.le (ha e))
      have hray := (forall_rayleigh_ge_iff_posSemidef_sub hKδ hMδ).mpr (hpsd δ₀ le_rfl)
      have hle_ray : lam ≤ rayleighMin K1 K2 K3 M0 M1 aHat δ₀ := by
        rw [rayleighMin_def]
        have hw₀M : w₀ ∉ LinearMap.ker (affineMass M0 M1 aHat).mulVecLin := by
          rw [affineMass_def, ← hatMass1_def, hM0.ker_add_eq_inf hhatM1]
          exact fun h ↦ hw₀M1 h.2
        refine le_csInf ⟨_, ⟨w₀, hw₀M, rfl⟩⟩ ?_
        rintro _ ⟨v, hv, rfl⟩
        rw [← ker_affineMass_smul_eq hM0 hM1 ha hδ₀] at hv
        exact hray v hv
      exact hle_ray.trans (le_ciSup hBdd ⟨δ₀, Set.mem_Ioi.mpr hδ₀⟩)

/-- Necessity in free-vibration scaling (`\label{prop:scaling}`, forward direction): if there exists
`δ > 0` with `K(δ aHat) - λ M(δ aHat) ⪰ 0` (`λ > 0`, `aHat ≥ 0`), then `Im(M(aHat)) ⊆ Im(K(aHat))`
and `wᵀ (hatK₁ - λ hatM₁) w ≥ 0` on `Ker(hatK₂ + hatK₃)`. -/
theorem exists_pos_scaling_fv_imp {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef)
    {M0 : Matrix n n ℝ} (hM0 : M0.PosSemidef)
    {M1 : Elem → Matrix n n ℝ} (hM1 : ∀ e, (M1 e).PosSemidef)
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) {lam : ℝ} (hlam : 0 < lam)
    {δ : ℝ} (hδ : 0 < δ)
    (hpsd : (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) -
      lam • affineMass M0 M1 (fun e ↦ δ * aHat e)).PosSemidef) :
    LinearMap.range (affineMass M0 M1 aHat).mulVecLin ≤
      LinearMap.range (polyStiffness K1 K2 K3 aHat).mulVecLin ∧
    (∀ w : n → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm K2 2 aHat + hatStiffTerm K3 3 aHat).mulVecLin →
      0 ≤ dotProduct w ((hatStiffTerm K1 1 aHat - lam • hatMass1 M1 aHat).mulVec w)) := by
  have hM := posSemidef_affineMass hM0 hM1 ha
  have hMδ := posSemidef_affineMass hM0 hM1 (fun e ↦ mul_nonneg hδ.le (ha e))
  have hrangeδ : LinearMap.range (affineMass M0 M1 (fun e ↦ δ * aHat e)).mulVecLin ≤
      LinearMap.range (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e)).mulVecLin :=
    range_le_of_posSemidef_sub hMδ hlam hpsd
  have hrangeM : LinearMap.range (affineMass M0 M1 aHat).mulVecLin ≤
      LinearMap.range (affineMass M0 M1 (fun e ↦ δ * aHat e)).mulVecLin := by
    refine (Matrix.PosSemidef.range_le_iff_exists_pos_sub_posSemidef hMδ hM).mpr
      ⟨min 1 δ, lt_min zero_lt_one hδ, ?_⟩
    have hrew : affineMass M0 M1 (fun e ↦ δ * aHat e) - min 1 δ • affineMass M0 M1 aHat =
        (1 - min 1 δ) • M0 + (δ - min 1 δ) • hatMass1 M1 aHat := by
      rw [affineMass_smul_eq_hatMass, affineMass_def, ← hatMass1_def, smul_add]
      ext i j; simp; ring
    rw [hrew]
    exact (hM0.smul (sub_nonneg.mpr (min_le_left 1 δ))).add
      ((posSemidef_hatMass1 hM1 ha).smul (sub_nonneg.mpr (min_le_right 1 δ)))
  have hrangeK := range_polyStiffness_smul_le hK1 hK2 hK3 ha hδ
  refine ⟨hrangeM.trans (hrangeδ.trans hrangeK), fun w hw ↦ ?_⟩
  have hhatK2 := posSemidef_hatStiffTerm hK2 2 ha
  have hhatK3 := posSemidef_hatStiffTerm hK3 3 ha
  rw [hhatK2.ker_add_eq_inf hhatK3] at hw
  have hw2 : dotProduct w ((hatStiffTerm K2 2 aHat).mulVec w) = 0 :=
    (hhatK2.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hw.1
  have hw3 : dotProduct w ((hatStiffTerm K3 3 aHat).mulVec w) = 0 :=
    (hhatK3.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hw.2
  have hq : 0 ≤ dotProduct w ((polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) -
      lam • affineMass M0 M1 (fun e ↦ δ * aHat e)).mulVec w) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg w
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    dotProduct_polyStiffness_smul, dotProduct_affineMass_smul, hw2, hw3, mul_zero, add_zero,
    mul_zero, add_zero] at hq
  have hm0_nn : 0 ≤ dotProduct w (M0.mulVec w) := by
    simpa only [star_trivial] using hM0.dotProduct_mulVec_nonneg w
  have hδq : 0 ≤ δ * dotProduct w ((hatStiffTerm K1 1 aHat - lam • hatMass1 M1 aHat).mulVec w) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    nlinarith
  exact nonneg_of_mul_nonneg_right hδq hδ

/-- Sharp sufficiency in free-vibration scaling (`\label{prop:scaling}`, repaired converse):
under `Im(M(aHat)) ⊆ Im(K(aHat))` and strict membrane positivity on
`Ker(hatK₂ + hatK₃) ∩ Im(K(aHat))`, there exists `δ₀ > 0` with `K(δ aHat) - λ M(δ aHat) ⪰ 0`
for all `δ ≥ δ₀`. -/
theorem exists_pos_scaling_fv_of_strict {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef)
    {M0 : Matrix n n ℝ} (hM0 : M0.PosSemidef)
    {M1 : Elem → Matrix n n ℝ} (hM1 : ∀ e, (M1 e).PosSemidef)
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) {lam : ℝ}
    (hrange : LinearMap.range (affineMass M0 M1 aHat).mulVecLin ≤
      LinearMap.range (polyStiffness K1 K2 K3 aHat).mulVecLin)
    (hstrict : ∀ w : n → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm K2 2 aHat + hatStiffTerm K3 3 aHat).mulVecLin →
      w ∈ LinearMap.range (polyStiffness K1 K2 K3 aHat).mulVecLin →
      w ≠ 0 →
      0 < dotProduct w ((hatStiffTerm K1 1 aHat - lam • hatMass1 M1 aHat).mulVec w)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≥ δ₀,
      (polyStiffness K1 K2 K3 (fun e ↦ δ * aHat e) -
        lam • affineMass M0 M1 (fun e ↦ δ * aHat e)).PosSemidef :=
  exists_pos_scaling_posSemidef_sub_of_strict hK1 hK2 hK3 hM0 hM1 ha hrange hstrict

end FreeVibrationScaling

/-- Sign-flip congruence for `complianceBlock`: `[[c, fᵀ], [f, K]] ⪰ 0`
is equivalent to `[[c, -fᵀ], [-f, K]] ⪰ 0` (`complianceBlock c f K`). -/
theorem complianceBlock_neg_posSemidef_iff {n : Type*} [Finite n]
    (cBar : ℝ) (f : n → ℝ) {K : Matrix n n ℝ} (hK : K.IsHermitian) :
    (complianceBlock cBar f K).PosSemidef ↔ (complianceBlock cBar (-f) K).PosSemidef := by
  let _ := Fintype.ofFinite n
  have hflip : ∀ (f₁ f₂ : n → ℝ), f₂ = -f₁ →
      (complianceBlock cBar f₁ K).PosSemidef → (complianceBlock cBar f₂ K).PosSemidef := by
    intro f₁ f₂ hf hpsd
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (complianceBlock_isHermitian cBar f₂ hK) fun z ↦ ?_
    rw [star_trivial]
    have hz_eq : z = Sum.elim (fun _ : Fin 1 ↦ z (Sum.inl 0)) (z ∘ Sum.inr) := by
      ext i
      rcases i with i | i
      · rw [Fin.eq_zero i]; rfl
      · rfl
    have hq := hpsd.dotProduct_mulVec_nonneg
      (Sum.elim (fun _ : Fin 1 ↦ -z (Sum.inl 0)) (z ∘ Sum.inr))
    rw [star_trivial, dotProduct_complianceBlock_sumElim] at hq
    conv_rhs => rw [hz_eq]
    rw [dotProduct_complianceBlock_sumElim]
    have hneg : dotProduct f₂ (z ∘ Sum.inr) = -dotProduct f₁ (z ∘ Sum.inr) := by
      rw [hf, neg_dotProduct]
    rw [hneg]
    linarith [show cBar * (-z (Sum.inl 0)) ^ 2 -
        2 * (-z (Sum.inl 0)) * dotProduct f₁ (z ∘ Sum.inr) =
        cBar * z (Sum.inl 0) ^ 2 -
        2 * z (Sum.inl 0) * (-dotProduct f₁ (z ∘ Sum.inr)) by ring]
  exact ⟨hflip f (-f) rfl, hflip (-f) f (neg_neg f).symm⟩

/-! ### Lower-Level Feasibility and Initial UB -/

namespace FrameProblem

section FeasibilityAndInitialUB

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  [Fintype Elem] [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)]
  (P : FrameProblem Elem Ls Lfv DofS DofV)

private lemma one_le_fold_max {α : Type*} (s : Finset α) (f : α → ℝ) :
    (1 : ℝ) ≤ s.fold max 1 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact ih.trans (le_max_right _ _)

private lemma le_fold_max_mem {α : Type*} {s : Finset α} (f : α → ℝ) {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max 1 f := by
  classical
  induction s using Finset.induction_on with
  | empty => cases ha
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact (ih has).trans (le_max_right _ _)

/-- Necessity direction of `\label{th:feasibility_cond}`: if `aHat ≥ 0` and the lower-level feasible
set `{δ | P.IsLowerFeasible aHat δ}` has nonempty interior, then `aHat` is statically admissible,
mass admissible, and satisfies non-strict membrane eigenvalue domination on `Ker(hatK₂ + hatK₃)`. -/
theorem nonempty_lowerFeasible_imp {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    (hne : (interior {δ : ℝ | P.IsLowerFeasible aHat δ}).Nonempty) :
    (∀ j : Ls, P.force j ∈ LinearMap.range (P.staticK j aHat).mulVecLin) ∧
    (∀ j : Lfv, LinearMap.range (P.vibM j aHat).mulVecLin ≤
      LinearMap.range (P.vibK j aHat).mulVecLin) ∧
    (∀ j : Lfv, ∀ w : DofV j → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm (P.vibK2 j) 2 aHat +
        hatStiffTerm (P.vibK3 j) 3 aHat).mulVecLin →
      0 ≤ dotProduct w ((hatStiffTerm (P.vibK1 j) 1 aHat -
        P.lambdaBar j • hatMass1 (P.mass1 j) aHat).mulVec w)) := by
  obtain ⟨δ₀, hδ₀_int⟩ := hne
  rcases Metric.isOpen_iff.mp isOpen_interior δ₀ hδ₀_int with ⟨r, hr_pos, hr_sub⟩
  let δ : ℝ := δ₀ + r / 2
  have hδ_in : P.IsLowerFeasible aHat δ := interior_subset <| hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> dsimp only [δ] <;> linarith)
  have hδ₀_in : P.IsLowerFeasible aHat δ₀ := interior_subset (hr_sub (Metric.mem_ball_self hr_pos))
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [hδ₀_in.1, hr_pos]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hf_δ := P.force_mem_range_of_static (fun e ↦ mul_nonneg hδ_pos.le (ha e)) (hδ_in.2.1 j)
    exact range_polyStiffness_smul_le (P.staticK1PSD j) (P.staticK2PSD j)
      (P.staticK3PSD j) ha hδ_pos hf_δ
  · exact (exists_pos_scaling_fv_imp (P.vibK1PSD j) (P.vibK2PSD j) (P.vibK3PSD j)
      (P.mass0PSD j) (P.mass1PSD j) ha (P.lambdaBarPos j) hδ_pos (hδ_in.2.2 j)).1
  · exact (exists_pos_scaling_fv_imp (P.vibK1PSD j) (P.vibK2PSD j) (P.vibK3PSD j)
      (P.mass0PSD j) (P.mass1PSD j) ha (P.lambdaBarPos j) hδ_pos (hδ_in.2.2 j)).2

/-- Sharp sufficiency direction of `\label{th:feasibility_cond}`: if `[Finite Ls]`, `[Finite Lfv]`,
`aHat ≥ 0`, `aHat` is statically admissible, mass admissible, and strictly positive on every nonzero
vector in `Ker(hatK₂ + hatK₃) ∩ Im(K_j(aHat))` for each `j ∈ Lfv`, then the lower-level feasible
set `{δ | P.IsLowerFeasible aHat δ}` contains `(δ₀, ∞)` and hence has nonempty interior. -/
theorem interior_lowerFeasible_nonempty_of_strict [Finite Ls] [Finite Lfv]
    {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e)
    (hst : ∀ j : Ls, P.force j ∈ LinearMap.range (P.staticK j aHat).mulVecLin)
    (hfv_range : ∀ j : Lfv, LinearMap.range (P.vibM j aHat).mulVecLin ≤
      LinearMap.range (P.vibK j aHat).mulVecLin)
    (hfv_strict : ∀ j : Lfv, ∀ w : DofV j → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm (P.vibK2 j) 2 aHat +
        hatStiffTerm (P.vibK3 j) 3 aHat).mulVecLin →
      w ∈ LinearMap.range (P.vibK j aHat).mulVecLin →
      w ≠ 0 →
      0 < dotProduct w ((hatStiffTerm (P.vibK1 j) 1 aHat -
        P.lambdaBar j • hatMass1 (P.mass1 j) aHat).mulVec w)) :
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ Set.Ioi δ₀ ⊆ {δ : ℝ | P.IsLowerFeasible aHat δ}) ∧
      (interior {δ : ℝ | P.IsLowerFeasible aHat δ}).Nonempty := by
  cases nonempty_fintype Ls
  cases nonempty_fintype Lfv
  have hsc_c : ∀ j : Ls, ∃ δc : ℝ, 0 < δc ∧ ∀ δ ≥ δc,
      (P.staticBlock j (fun e ↦ δ * aHat e)).PosSemidef := fun j ↦
    exists_pos_scaling_compliance_of_mem_range (P.staticK1PSD j) (P.staticK2PSD j)
      (P.staticK3PSD j) ha (P.cBarPos j) (hst j)
  have hsc_fv : ∀ j : Lfv, ∃ δv : ℝ, 0 < δv ∧ ∀ δ ≥ δv,
      (P.vibK j (fun e ↦ δ * aHat e) -
        P.lambdaBar j • P.vibM j (fun e ↦ δ * aHat e)).PosSemidef := fun j ↦
    exists_pos_scaling_fv_of_strict (P.vibK1PSD j) (P.vibK2PSD j) (P.vibK3PSD j)
      (P.mass0PSD j) (P.mass1PSD j) ha (hfv_range j) (hfv_strict j)
  choose δc _ hδc_blk using hsc_c
  choose δv _ hδv_psd using hsc_fv
  let scMax : ℝ := Finset.univ.fold max 1 δc
  let fvMax : ℝ := Finset.univ.fold max 1 δv
  let δM : ℝ := max scMax fvMax
  have hsc_le : ∀ j : Ls, δc j ≤ scMax := fun j ↦ le_fold_max_mem δc (Finset.mem_univ j)
  have hfv_le : ∀ j : Lfv, δv j ≤ fvMax := fun j ↦ le_fold_max_mem δv (Finset.mem_univ j)
  have hδM_pos : 0 < δM :=
    lt_of_lt_of_le zero_lt_one ((one_le_fold_max Finset.univ δc).trans (le_max_left _ _))
  have hsub : Set.Ioi δM ⊆ {δ : ℝ | P.IsLowerFeasible aHat δ} := fun δ hδ ↦ by
    have hδ_pos : 0 < δ := hδM_pos.trans hδ
    refine ⟨hδ_pos.le, fun j ↦ hδc_blk j δ ?_, fun j ↦ hδv_psd j δ ?_⟩
    · exact (hsc_le j).trans ((le_max_left scMax fvMax).trans hδ.le)
    · exact (hfv_le j).trans ((le_max_right scMax fvMax).trans hδ.le)
  refine ⟨⟨δM, hδM_pos, hsub⟩, ⟨δM + 1, ?_⟩⟩
  exact isOpen_Ioi.subset_interior_iff.mpr hsub (by simp)

/-- Linearized static stiffness `\tilde{K}_j(\tilde{a}) = ∑ e, \tilde{a}_e (K^{(1)} + K^{(2)} +
K^{(3)})` appearing in `\label{eq:linprob}`. -/
@[expose] def linearStaticK (j : Ls) (aHat : Elem → ℝ) : Matrix (DofS j) (DofS j) ℝ :=
  ∑ e : Elem, aHat e • (P.staticK1 j e + P.staticK2 j e + P.staticK3 j e)

omit [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] in
/-- Definitional formula for `FrameProblem.linearStaticK`. -/
theorem linearStaticK_def (j : Ls) (aHat : Elem → ℝ) :
    P.linearStaticK j aHat =
      ∑ e : Elem, aHat e • (P.staticK1 j e + P.staticK2 j e + P.staticK3 j e) := rfl

/-- Linearized free-vibration stiffness `\tilde{K}_j(\tilde{a})` appearing in
`\label{eq:linprob}`. -/
@[expose] def linearVibK (j : Lfv) (aHat : Elem → ℝ) : Matrix (DofV j) (DofV j) ℝ :=
  ∑ e : Elem, aHat e • (P.vibK1 j e + P.vibK2 j e + P.vibK3 j e)

omit [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] in
/-- Definitional formula for `FrameProblem.linearVibK`. -/
theorem linearVibK_def (j : Lfv) (aHat : Elem → ℝ) :
    P.linearVibK j aHat =
      ∑ e : Elem, aHat e • (P.vibK1 j e + P.vibK2 j e + P.vibK3 j e) := rfl

omit [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] in
theorem posSemidef_linearStaticK (j : Ls) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) :
    (P.linearStaticK j aHat).PosSemidef := by
  classical
  rw [linearStaticK_def]
  exact Finset.sum_induction _ (fun M : Matrix (DofS j) (DofS j) ℝ ↦ M.PosSemidef)
    (fun _ _ haM hbM ↦ haM.add hbM) Matrix.PosSemidef.zero
    fun e _ ↦ (((P.staticK1PSD j e).add (P.staticK2PSD j e)).add (P.staticK3PSD j e)).smul (ha e)

omit [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] in
theorem posSemidef_linearVibK (j : Lfv) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) :
    (P.linearVibK j aHat).PosSemidef := by
  classical
  rw [linearVibK_def]
  exact Finset.sum_induction _ (fun M : Matrix (DofV j) (DofV j) ℝ ↦ M.PosSemidef)
    (fun _ _ haM hbM ↦ haM.add hbM) Matrix.PosSemidef.zero
    fun e _ ↦ (((P.vibK1PSD j e).add (P.vibK2PSD j e)).add (P.vibK3PSD j e)).smul (ha e)

private lemma range_linearPoly_eq_range_polyStiffness {n : Type*} [Fintype n]
    {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) :
    LinearMap.range (∑ e : Elem, aHat e • (K1 e + K2 e + K3 e)).mulVecLin =
      LinearMap.range (polyStiffness K1 K2 K3 aHat).mulVecLin := by
  classical
  let Klin : Matrix n n ℝ := ∑ e : Elem, aHat e • (K1 e + K2 e + K3 e)
  let Kpoly : Matrix n n ℝ := polyStiffness K1 K2 K3 aHat
  have hKlin : Klin.PosSemidef := Finset.sum_induction _ (fun M : Matrix n n ℝ ↦ M.PosSemidef)
    (fun _ _ haM hbM ↦ haM.add hbM) Matrix.PosSemidef.zero
    fun e _ ↦ (((hK1 e).add (hK2 e)).add (hK3 e)).smul (ha e)
  have hKpoly : Kpoly.PosSemidef := posSemidef_polyStiffness hK1 hK2 hK3 ha
  let S : Finset Elem := Finset.univ.filter (fun e : Elem ↦ 0 < aHat e)
  by_cases hS : S.Nonempty
  · let m : ℝ := S.inf' hS aHat
    let M : ℝ := S.sup' hS aHat
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hS).mpr fun e he ↦ (Finset.mem_filter.mp he).2
    obtain ⟨e₀, he₀⟩ := hS
    have hM_ge : m ≤ M := (Finset.inf'_le aHat he₀).trans (Finset.le_sup' aHat he₀)
    have hM_pos : 0 < M := hm_pos.trans_le hM_ge
    let c1 : ℝ := 1 + M + M ^ 2
    let c2 : ℝ := 1 + m⁻¹ + m⁻¹ ^ 2
    have hc1 : 0 < c1 := by positivity
    have hc2 : 0 < c2 := by positivity
    have hsub1 : (c1 • Klin - Kpoly).PosSemidef := by
      have hrew : c1 • Klin - Kpoly =
          ∑ e : Elem, ((c1 * aHat e - aHat e) • K1 e +
            (c1 * aHat e - aHat e ^ 2) • K2 e +
            (c1 * aHat e - aHat e ^ 3) • K3 e) := by
        dsimp only [Klin, Kpoly]; rw [polyStiffness_def, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        ext p q; simp; ring
      rw [hrew]
      refine Finset.sum_induction _ (fun X : Matrix n n ℝ ↦ X.PosSemidef)
        (fun _ _ haX hbX ↦ haX.add hbX) Matrix.PosSemidef.zero fun e _ ↦ ?_
      have h1 : 0 ≤ c1 * aHat e - aHat e := by have := ha e; dsimp only [c1]; nlinarith
      have h2 : 0 ≤ c1 * aHat e - aHat e ^ 2 := by
        rcases eq_or_lt_of_le (ha e) with h0 | hpos
        · simp [← h0]
        · have hle : aHat e ≤ M :=
            Finset.le_sup' aHat (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos⟩)
          dsimp only [c1]; nlinarith
      have h3 : 0 ≤ c1 * aHat e - aHat e ^ 3 := by
        rcases eq_or_lt_of_le (ha e) with h0 | hpos
        · simp [← h0]
        · have hle : aHat e ≤ M :=
            Finset.le_sup' aHat (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos⟩)
          have hsq : aHat e ^ 2 ≤ M ^ 2 := by nlinarith
          dsimp only [c1]; nlinarith
      exact (((hK1 e).smul h1).add ((hK2 e).smul h2)).add ((hK3 e).smul h3)
    have hsub2 : (c2 • Kpoly - Klin).PosSemidef := by
      have hrew : c2 • Kpoly - Klin =
          ∑ e : Elem, ((c2 * aHat e - aHat e) • K1 e +
            (c2 * aHat e ^ 2 - aHat e) • K2 e +
            (c2 * aHat e ^ 3 - aHat e) • K3 e) := by
        dsimp only [Klin, Kpoly]; rw [polyStiffness_def, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        ext p q; simp; ring
      rw [hrew]
      refine Finset.sum_induction _ (fun X : Matrix n n ℝ ↦ X.PosSemidef)
        (fun _ _ haX hbX ↦ haX.add hbX) Matrix.PosSemidef.zero fun e _ ↦ ?_
      have h1 : 0 ≤ c2 * aHat e - aHat e := by
        have := ha e; dsimp only [c2]; nlinarith [inv_nonneg.mpr hm_pos.le]
      have h2 : 0 ≤ c2 * aHat e ^ 2 - aHat e := by
        rcases eq_or_lt_of_le (ha e) with h0 | hpos
        · simp [← h0]
        · have hge : m ≤ aHat e :=
            Finset.inf'_le aHat (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos⟩)
          have h1inv : 1 ≤ m⁻¹ * aHat e := by
            rw [← div_eq_inv_mul, le_div_iff₀ hm_pos]; linarith
          have hc2_ge : m⁻¹ ≤ c2 := by dsimp only [c2]; nlinarith [inv_nonneg.mpr hm_pos.le]
          nlinarith
      have h3 : 0 ≤ c2 * aHat e ^ 3 - aHat e := by
        rcases eq_or_lt_of_le (ha e) with h0 | hpos
        · simp [← h0]
        · have hge : m ≤ aHat e :=
            Finset.inf'_le aHat (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos⟩)
          have h1inv : 1 ≤ m⁻¹ * aHat e := by
            rw [← div_eq_inv_mul, le_div_iff₀ hm_pos]; linarith
          have hsqinv : 1 ≤ (m⁻¹) ^ 2 * aHat e ^ 2 := by nlinarith
          have hc2_ge : (m⁻¹) ^ 2 ≤ c2 := by dsimp only [c2]; nlinarith [inv_nonneg.mpr hm_pos.le]
          nlinarith
      exact (((hK1 e).smul h1).add ((hK2 e).smul h2)).add ((hK3 e).smul h3)
    refine le_antisymm ?_ ?_
    · refine (Matrix.PosSemidef.range_le_iff_exists_pos_sub_posSemidef hKpoly hKlin).mpr
        ⟨c2⁻¹, inv_pos.mpr hc2, ?_⟩
      have heq : Kpoly - c2⁻¹ • Klin = c2⁻¹ • (c2 • Kpoly - Klin) := by
        ext p q
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub]
        rw [← mul_assoc, inv_mul_cancel₀ hc2.ne', one_mul]
      rw [heq]; exact hsub2.smul (inv_nonneg.mpr hc2.le)
    · refine (Matrix.PosSemidef.range_le_iff_exists_pos_sub_posSemidef hKlin hKpoly).mpr
        ⟨c1⁻¹, inv_pos.mpr hc1, ?_⟩
      have heq : Klin - c1⁻¹ • Kpoly = c1⁻¹ • (c1 • Klin - Kpoly) := by
        ext p q
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub]
        rw [← mul_assoc, inv_mul_cancel₀ hc1.ne', one_mul]
      rw [heq]; exact hsub1.smul (inv_nonneg.mpr hc1.le)
  · have ha0 : ∀ e, aHat e = 0 := fun e ↦ by
      by_contra hne
      exact hS ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, lt_of_le_of_ne (ha e) (Ne.symm hne)⟩⟩
    have hlin0 : Klin = 0 := by simp [Klin, ha0]
    have hpoly0 : Kpoly = 0 := by simp [Kpoly, polyStiffness_def, ha0]
    dsimp only [Klin, Kpoly] at hlin0 hpoly0
    rw [hlin0, hpoly0]

omit [∀ j, Fintype (DofV j)] in
/-- Range preservation for the linearized stiffness in `\label{eq:linprob}`. -/
theorem range_linearStaticK_eq (j : Ls) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) :
    LinearMap.range (P.linearStaticK j aHat).mulVecLin =
      LinearMap.range (P.staticK j aHat).mulVecLin :=
  range_linearPoly_eq_range_polyStiffness (P.staticK1PSD j) (P.staticK2PSD j) (P.staticK3PSD j) ha

omit [∀ j, Fintype (DofS j)] in
/-- Range preservation for the linearized free-vibration stiffness in `\label{eq:linprob}`. -/
theorem range_linearVibK_eq (j : Lfv) {aHat : Elem → ℝ} (ha : ∀ e, 0 ≤ aHat e) :
    LinearMap.range (P.linearVibK j aHat).mulVecLin =
      LinearMap.range (P.vibK j aHat).mulVecLin :=
  range_linearPoly_eq_range_polyStiffness (P.vibK1PSD j) (P.vibK2PSD j) (P.vibK3PSD j) ha

omit [∀ j, Fintype (DofS j)] in
/-- Kernel preservation for bending terms when `0 < aHat e` for every element `e`. -/
theorem ker_hatBending_eq_of_pos (j : Lfv) {aHat : Elem → ℝ} (hpos : ∀ e, 0 < aHat e) :
    LinearMap.ker (hatStiffTerm (P.vibK2 j) 2 aHat +
      hatStiffTerm (P.vibK3 j) 3 aHat).mulVecLin =
      LinearMap.ker (∑ e : Elem, (P.vibK2 j e + P.vibK3 j e)).mulVecLin := by
  classical
  have h2 := posSemidef_hatStiffTerm (P.vibK2PSD j) 2 (fun e ↦ (hpos e).le)
  have h3 := posSemidef_hatStiffTerm (P.vibK3PSD j) 3 (fun e ↦ (hpos e).le)
  have hsum2 : (∑ e : Elem, P.vibK2 j e).PosSemidef :=
    Finset.sum_induction _ (fun M : Matrix (DofV j) (DofV j) ℝ ↦ M.PosSemidef)
      (fun _ _ haM hbM ↦ haM.add hbM) Matrix.PosSemidef.zero fun e _ ↦ P.vibK2PSD j e
  have hsum3 : (∑ e : Elem, P.vibK3 j e).PosSemidef :=
    Finset.sum_induction _ (fun M : Matrix (DofV j) (DofV j) ℝ ↦ M.PosSemidef)
      (fun _ _ haM hbM ↦ haM.add hbM) Matrix.PosSemidef.zero fun e _ ↦ P.vibK3PSD j e
  have hsum_eq : ∑ e : Elem, (P.vibK2 j e + P.vibK3 j e) =
      (∑ e : Elem, P.vibK2 j e) + (∑ e : Elem, P.vibK3 j e) := Finset.sum_add_distrib
  rw [h2.ker_add_eq_inf h3, hsum_eq, hsum2.ker_add_eq_inf hsum3]
  ext w
  simp only [Submodule.mem_inf]
  rw [h2.mem_ker_mulVecLin_iff_dotProduct_eq_zero,
    h3.mem_ker_mulVecLin_iff_dotProduct_eq_zero,
    hsum2.mem_ker_mulVecLin_iff_dotProduct_eq_zero,
    hsum3.mem_ker_mulVecLin_iff_dotProduct_eq_zero,
    hatStiffTerm_def, hatStiffTerm_def]
  have hzero_iff : ∀ (K : Elem → Matrix (DofV j) (DofV j) ℝ) (k : ℕ),
      (∀ e, (K e).PosSemidef) →
      (dotProduct w ((∑ e : Elem, aHat e ^ k • K e).mulVec w) = 0 ↔
        dotProduct w ((∑ e : Elem, K e).mulVec w) = 0) := fun K k hK ↦ by
    have hnn_a : ∀ e ∈ Finset.univ, 0 ≤ aHat e ^ k * dotProduct w ((K e).mulVec w) := fun e _ ↦
      mul_nonneg (pow_nonneg (hpos e).le k)
        (by simpa only [star_trivial] using (hK e).dotProduct_mulVec_nonneg w)
    have hnn_1 : ∀ e ∈ Finset.univ, 0 ≤ dotProduct w ((K e).mulVec w) := fun e _ ↦ by
      simpa only [star_trivial] using (hK e).dotProduct_mulVec_nonneg w
    have hq_a : dotProduct w ((∑ e : Elem, aHat e ^ k • K e).mulVec w) =
        ∑ e : Elem, aHat e ^ k * dotProduct w ((K e).mulVec w) := by
      simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    have hq_1 : dotProduct w ((∑ e : Elem, K e).mulVec w) =
        ∑ e : Elem, dotProduct w ((K e).mulVec w) := by
      simp only [Matrix.sum_mulVec, dotProduct_sum]
    rw [hq_a, hq_1, Finset.sum_eq_zero_iff_of_nonneg hnn_a, Finset.sum_eq_zero_iff_of_nonneg hnn_1]
    refine ⟨fun h e he ↦ ?_, fun h e he ↦ by rw [h e he, mul_zero]⟩
    exact (mul_eq_zero.mp (h e he)).resolve_left (pow_ne_zero k (hpos e).ne')
  rw [hzero_iff (P.vibK2 j) 2 (P.vibK2PSD j), hzero_iff (P.vibK3 j) 3 (P.vibK3PSD j)]

/-- Linearized initial upper-bound SDP feasibility predicate, using
`complianceBlock` (PSD-congruent to the `+f_j` block in `\label{eq:linprob}` via
`complianceBlock_neg_posSemidef_iff`). -/
@[expose] def IsLinearInitFeasible (γ : ℝ) (aHat : Elem → ℝ) : Prop :=
  0 < γ ∧ (∀ e, 0 ≤ aHat e) ∧
    (∀ j : Lfv, ∀ w : DofV j → ℝ,
      w ∈ LinearMap.ker (∑ e : Elem, (P.vibK2 j e + P.vibK3 j e)).mulVecLin →
      0 ≤ dotProduct w ((hatStiffTerm (P.vibK1 j) 1 aHat -
        P.lambdaBar j • hatMass1 (P.mass1 j) aHat).mulVec w)) ∧
    (∀ j : Lfv, (P.linearVibK j aHat - γ • P.vibM j aHat).PosSemidef) ∧
    (∀ j : Ls, (complianceBlock γ⁻¹ (P.force j) (P.linearStaticK j aHat)).PosSemidef)

omit [∀ j, Fintype (DofS j)] in
/-- Definitional formula for `FrameProblem.IsLinearInitFeasible`. -/
theorem isLinearInitFeasible_def (γ : ℝ) (aHat : Elem → ℝ) :
    P.IsLinearInitFeasible γ aHat =
      (0 < γ ∧ (∀ e, 0 ≤ aHat e) ∧
        (∀ j : Lfv, ∀ w : DofV j → ℝ,
          w ∈ LinearMap.ker (∑ e : Elem, (P.vibK2 j e + P.vibK3 j e)).mulVecLin →
          0 ≤ dotProduct w ((hatStiffTerm (P.vibK1 j) 1 aHat -
            P.lambdaBar j • hatMass1 (P.mass1 j) aHat).mulVec w)) ∧
        (∀ j : Lfv, (P.linearVibK j aHat - γ • P.vibM j aHat).PosSemidef) ∧
        (∀ j : Ls, (complianceBlock γ⁻¹ (P.force j) (P.linearStaticK j aHat)).PosSemidef)) := rfl

omit [∀ j, Fintype (DofS j)] in
/-- Sharp initial upper-bound lemma (`\label{lemma:initial_ub}`, repaired): if `aHat` is feasible
for `\label{eq:linprob}` with strictly positive entries `0 < aHat e` (so the fixed-support bending
kernel equals `Ker(hatK₂ + hatK₃)`) and strict membrane positivity on
`Ker(hatK₂ + hatK₃) ∩ Im(K)`, then there exists `δ₀ > 0` such that `(aHat, δ)` is feasible for
`\label{eq:bilevel}` (and hence `δ • aHat` is feasible for `\label{eq:opt}`) for all `δ ≥ δ₀`. -/
theorem exists_scaling_of_linearInit_strict [Finite Ls] [Finite Lfv] [∀ j, Finite (DofS j)]
    {γ : ℝ} {aHat : Elem → ℝ} (hinit : P.IsLinearInitFeasible γ aHat)
    (hpos : ∀ e, 0 < aHat e)
    (hstrict : ∀ j : Lfv, ∀ w : DofV j → ℝ,
      w ∈ LinearMap.ker (∑ e : Elem, (P.vibK2 j e + P.vibK3 j e)).mulVecLin →
      w ∈ LinearMap.range (P.vibK j aHat).mulVecLin →
      w ≠ 0 →
      0 < dotProduct w ((hatStiffTerm (P.vibK1 j) 1 aHat -
        P.lambdaBar j • hatMass1 (P.mass1 j) aHat).mulVec w)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≥ δ₀,
      P.IsLowerFeasible aHat δ ∧ P.IsSdpFeasible (fun e ↦ δ * aHat e) := by
  let _ := fun j ↦ Fintype.ofFinite (DofS j)
  have ha : ∀ e, 0 ≤ aHat e := fun e ↦ (hpos e).le
  have hst : ∀ j : Ls, P.force j ∈ LinearMap.range (P.staticK j aHat).mulVecLin := fun j ↦ by
    rw [← P.range_linearStaticK_eq j ha]
    exact mem_range_of_complianceBlock_posSemidef (P.posSemidef_linearStaticK j ha).isHermitian
      (hinit.2.2.2.2 j)
  have hfv_range : ∀ j : Lfv, LinearMap.range (P.vibM j aHat).mulVecLin ≤
      LinearMap.range (P.vibK j aHat).mulVecLin := fun j ↦ by
    rw [← P.range_linearVibK_eq j ha]
    exact range_le_of_posSemidef_sub (P.posSemidef_vibM j ha) hinit.1 (hinit.2.2.2.1 j)
  have hstrict' : ∀ j : Lfv, ∀ w : DofV j → ℝ,
      w ∈ LinearMap.ker (hatStiffTerm (P.vibK2 j) 2 aHat +
        hatStiffTerm (P.vibK3 j) 3 aHat).mulVecLin →
      w ∈ LinearMap.range (P.vibK j aHat).mulVecLin →
      w ≠ 0 →
      0 < dotProduct w ((hatStiffTerm (P.vibK1 j) 1 aHat -
        P.lambdaBar j • hatMass1 (P.mass1 j) aHat).mulVec w) := fun j w hwK hw_im hw_ne ↦ by
    rw [P.ker_hatBending_eq_of_pos j hpos] at hwK
    exact hstrict j w hwK hw_im hw_ne
  obtain ⟨⟨δ₀, hδ₀_pos, hsub⟩, _⟩ :=
    P.interior_lowerFeasible_nonempty_of_strict ha hst hfv_range hstrict'
  refine ⟨δ₀ + 1, by linarith, fun δ hδ ↦ ?_⟩
  have hlow : P.IsLowerFeasible aHat δ := hsub (Set.mem_Ioi.mpr (by linarith))
  exact ⟨hlow, ((P.bilevel_feasible_iff ha).mpr hlow).2⟩

end FeasibilityAndInitialUB

end FrameProblem

end Papers.arxiv_2405_08894
