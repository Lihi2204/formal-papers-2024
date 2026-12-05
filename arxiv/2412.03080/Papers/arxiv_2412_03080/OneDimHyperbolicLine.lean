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

public import Papers.arxiv_2412_03080.OneDimDeformed

import Mathlib.Analysis.Real.Cardinality

/-!
# Deformed Mass Center Systems $\mathcal{F}_k$ on the Hyperbolic Line $\mathbb{H}^1$

Verification of the six mass center axioms for `oneDimDeformedEvalHyperbolic k` for $k \in [0, 1]$,
injectivity of $k \mapsto \mathcal{F}_k$ on $[0, \infty)$, construction of
`oneDimDeformedSystemHyperbolic k`, uncountability of `MassCenterSystem .hyperbolic 1`, and the
ambient-cone zero-mass continuity counterexample for $k > 1$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.eucToHyp_eval_zero`,
  `Papers.arxiv_2412_03080.oneDimDeformedEvalHyperbolic_single_point`,
  `Papers.arxiv_2412_03080.oneDimDeformedEvalHyperbolic_overlapping`,
  `Papers.arxiv_2412_03080.oneDimDeformedEvalHyperbolic_perm_partition`,
  `Papers.arxiv_2412_03080.oneDimDeformedEvalHyperbolic_isometry_invariant`,
  `Papers.arxiv_2412_03080.continuous_oneDimDeformedEvalHyperbolic_of_ne_zero`,
  `Papers.arxiv_2412_03080.oneDimDeformedEval_injOn_Ici_hyp`:
  algebraic, isometry-invariance, positive-mass continuity, and injectivity properties of
  $\mathcal{F}_k$ on $\mathbb{H}^1$.
* `Papers.arxiv_2412_03080.oneDimDeformedSystemHyperbolic`,
  `Papers.arxiv_2412_03080.not_countable_massCenterSystem_hyperbolic_one`:
  the family of mass center systems $\mathcal{F}_k$ ($k \in [0, 1]$) on $\mathbb{H}^1$ and
  uncountability of `MassCenterSystem .hyperbolic 1`.
* `Papers.arxiv_2412_03080.not_continuous_oneDimDeformedEvalHyperbolic_of_one_lt`:
  failure of zero-mass ambient-cone continuity for $\mathcal{F}_k$ on $\mathbb{H}^1$ when $k > 1$.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsection
  3.5.2 (lines 1081–1120).

## Formalization Notes

* Under the ambient $\mathbb{R}^2$ subspace topology on $\mathbb{R}^+ \mathbb{H}^1$ specified in
  the Axiom of Continuity (line 438), $\mathcal{F}_k$ extends continuously to $\mathbf{0}$
  precisely when $k \in [0, 1]$, whereas for $k > 1$ it is continuous on positive-mass curves but
  discontinuous along curves approaching $\mathbf{0}$ at infinity.
-/

public section
noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Hyperbolic Coordinate-Scaling Conjugation and Axiom Proofs -/

private def hypScaleCoord (c : ℝ) (v : MaterialVec .hyperbolic 1) : MaterialVec .hyperbolic 1 :=
  MaterialVec.ofMassPoint v.mass v.mass_nonneg
    (hyperbolicOneCoordEquiv.symm (c * Real.arsinh (v.pointVec 0)))

private lemma hypScaleCoord_apply (c : ℝ) (v : MaterialVec .hyperbolic 1) :
    hypScaleCoord c v = MaterialVec.ofMassPoint v.mass v.mass_nonneg
      (hyperbolicOneCoordEquiv.symm (c * Real.arsinh (v.pointVec 0))) := by rfl

private lemma hypScaleCoord_zero_arg (c : ℝ) : hypScaleCoord c 0 = 0 :=
  MaterialVec.ext (by simp [hypScaleCoord_apply])

private lemma hypScaleCoord_one (v : MaterialVec .hyperbolic 1) : hypScaleCoord 1 v = v := by
  rw [hypScaleCoord_apply, one_mul]; exact (eq_ofMassPoint_hyp v).symm

private lemma hypScaleCoord_comp (c₁ c₂ : ℝ) (v : MaterialVec .hyperbolic 1) :
    hypScaleCoord c₁ (hypScaleCoord c₂ v) = hypScaleCoord (c₁ * c₂) v := by
  by_cases hv : v = 0; · subst hv; simp [hypScaleCoord_zero_arg]
  have hpv :
      Real.arsinh ((hypScaleCoord c₂ v).pointVec 0) = c₂ * Real.arsinh (v.pointVec 0) := by
    rw [hypScaleCoord_apply, MaterialVec.pointVec_ofMassPoint_of_pos (v.mass_pos_iff.mpr hv),
      val_hyperbolicOneCoordEquiv_symm_zero, Real.arsinh_sinh]
  exact MaterialVec.ext (by
    rw [hypScaleCoord_apply c₁, hypScaleCoord_apply (c₁ * c₂), MaterialVec.vec_ofMassPoint,
      MaterialVec.vec_ofMassPoint, hpv, hypScaleCoord_apply c₂ v, MaterialVec.mass_ofMassPoint,
      mul_assoc])

private lemma hypScaleCoord_scaleNonneg (c r : ℝ) (hr : 0 ≤ r)
    (v : MaterialVec .hyperbolic 1) :
    hypScaleCoord c (MaterialVec.scaleNonneg r hr v) =
      MaterialVec.scaleNonneg r hr (hypScaleCoord c v) := by
  rcases eq_or_lt_of_le hr with rfl | hr0; · simp [hypScaleCoord_zero_arg]
  exact MaterialVec.ext (by
    rw [hypScaleCoord_apply, MaterialVec.vec_scaleNonneg, hypScaleCoord_apply,
      MaterialVec.vec_ofMassPoint, MaterialVec.vec_ofMassPoint, MaterialVec.mass_scaleNonneg,
      MaterialVec.pointVec_scaleNonneg_of_pos hr0, smul_smul])

private lemma hypScaleCoord_add_eq {k : ℝ} (hk : k ≠ 0) {N : ℕ}
    (a : Fin N → MaterialVec .hyperbolic 1) :
    oneDimDeformedEvalHyperbolic k a = hypScaleCoord k⁻¹ (∑ i, hypScaleCoord k (a i)) := by
  set m := fun i ↦ (a i).mass; set x := fun i ↦ Real.arsinh ((a i).pointVec 0)
  have hm : ∀ i, 0 ≤ m i := fun i ↦ (a i).mass_nonneg
  set M := oneDimDeformedMass k m x; set X := oneDimDeformedCoord k m x
  have hsum_v : (∑ i, hypScaleCoord k (a i)).vec =
      WithLp.toLp 2 ![∑ i, m i * Real.sinh (k * x i), ∑ i, m i * Real.cosh (k * x i)] :=
    ambient_one_ext
      (by simp [ambient_sum_apply, hypScaleCoord_apply, MaterialVec.vec_ofMassPoint, m, x])
      (by simp [ambient_sum_apply, hypScaleCoord_apply, MaterialVec.vec_ofMassPoint, m, x])
  have hsum_m : (∑ i, hypScaleCoord k (a i)).mass = M := by
    have hbilin := (∑ i, hypScaleCoord k (a i)).ambientBilin_vec_self (by decide)
    rw [hsum_v, ambientBilin_apply, deltaSign_hyperbolic] at hbilin
    simp only [Fin.sum_univ_one, Fin.castSucc_zero, Fin.last, Fin.mk_one] at hbilin
    change (∑ i, m i * Real.sinh (k * x i)) * (∑ i, m i * Real.sinh (k * x i)) +
        -1 * ((∑ i, m i * Real.cosh (k * x i)) * (∑ i, m i * Real.cosh (k * x i))) =
        -1 * (∑ i, hypScaleCoord k (a i)).mass ^ 2 at hbilin
    have hsq := oneDimDeformedMass_sq_eq_sum_cosh_sq_sub_sum_sinh_sq k hm x
    exact (sq_eq_sq₀ (MaterialVec.mass_nonneg _) (oneDimDeformedMass_nonneg k hm x)).mp
      (by linear_combination hbilin - hsq)
  by_cases hM0 : M = 0
  · have h0 : (∑ i, hypScaleCoord k (a i)) = 0 :=
      (MaterialVec.mass_eq_zero_iff _).mp (hsum_m.trans hM0)
    rw [h0, hypScaleCoord_zero_arg]; exact MaterialVec.ext (by
      rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.vec_ofMassPoint, MaterialVec.vec_zero,
        show oneDimDeformedMass k m x = M from rfl, hM0, zero_smul])
  · have hM_pos : 0 < M := lt_of_le_of_ne (oneDimDeformedMass_nonneg k hm x) (Ne.symm hM0)
    have hcoord : k⁻¹ * Real.arsinh ((∑ i, hypScaleCoord k (a i)).pointVec 0) = X := by
      rw [MaterialVec.pointVec_of_ne_zero ((MaterialVec.mass_pos_iff _).mp (hsum_m ▸ hM_pos)),
        hsum_m, hsum_v]; simp [X, oneDimDeformedCoord_def, M, hM0, hk]
    exact MaterialVec.ext (by
      rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.vec_ofMassPoint, hypScaleCoord_apply,
        MaterialVec.vec_ofMassPoint, hsum_m, hcoord])

theorem eucToHyp_eval_zero {N : ℕ} (a : Fin N → MaterialVec .hyperbolic 1) :
    oneDimDeformedEvalHyperbolic 0 a = eucToHyp (∑ i, eucToHyp.symm (a i)) := by
  set m := fun i ↦ (a i).mass; set x := fun i ↦ Real.arsinh ((a i).pointVec 0)
  have hm : ∀ i, 0 ≤ m i := fun i ↦ (a i).mass_nonneg
  have hsum_m : (∑ i, eucToHyp.symm (a i)).mass = oneDimDeformedMass 0 m x := by
    rw [MaterialVec.mass_euclidean, MaterialVec.vec_sum, ambient_sum_apply]
    simp [oneDimDeformedMass_def, eucToHyp_symm_apply, MaterialVec.vec_ofMassPoint, m]
  have hsum_v0 : (∑ i, eucToHyp.symm (a i)).vec 0 = ∑ i, m i * x i := by
    rw [MaterialVec.vec_sum, ambient_sum_apply]
    simp [eucToHyp_symm_apply, MaterialVec.vec_ofMassPoint, m, x]
  by_cases hM0 : oneDimDeformedMass 0 m x = 0
  · rw [(MaterialVec.mass_eq_zero_iff _).mp (hsum_m.trans hM0), eucToHyp_zero]
    exact MaterialVec.ext (by
      rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.vec_ofMassPoint, MaterialVec.vec_zero,
        show oneDimDeformedMass 0 m x = 0 from hM0, zero_smul])
  · have hM_pos : 0 < oneDimDeformedMass 0 m x :=
      lt_of_le_of_ne (oneDimDeformedMass_nonneg 0 hm x) (Ne.symm hM0)
    have hcoord : (∑ i, eucToHyp.symm (a i)).pointVec 0 = oneDimDeformedCoord 0 m x := by
      rw [MaterialVec.pointVec_of_ne_zero ((MaterialVec.mass_pos_iff _).mp (hsum_m ▸ hM_pos)),
        PiLp.smul_apply, smul_eq_mul, hsum_m, hsum_v0, oneDimDeformedCoord_def,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hM0 h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    exact MaterialVec.ext (by
      rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.vec_ofMassPoint, eucToHyp_apply,
        MaterialVec.vec_ofMassPoint, hsum_m, hcoord])

private lemma continuousOn_hypScaleCoord (c : ℝ) : ContinuousOn (hypScaleCoord c) {0}ᶜ :=
  continuousOn_compl_ofMassPoint hyperbolicOneCoordEquiv.symm.continuous
    (continuous_const.mul Real.continuous_arsinh)

private lemma continuous_hypScaleCoord {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    Continuous (hypScaleCoord k) := by
  refine continuous_iff_continuousAt.mpr fun v₀ ↦ ?_
  by_cases hv₀ : v₀ = 0
  · subst hv₀; rw [(MaterialVec.isInducing_vec .hyperbolic 1).continuousAt_iff, ContinuousAt,
      Function.comp_apply, hypScaleCoord_zero_arg, MaterialVec.vec_zero]
    have hcont : Continuous (fun v : MaterialVec .hyperbolic 1 ↦ (2 : ℝ) * v.vec 1) :=
      continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp
        (MaterialVec.continuous_vec .hyperbolic 1))
    have hb0 : Tendsto (fun v : MaterialVec .hyperbolic 1 ↦ (2 : ℝ) * v.vec 1) (𝓝 0) (𝓝 0) := by
      simpa [MaterialVec.vec_zero] using hcont.continuousAt (x := 0).tendsto
    refine tendsto_zero_of_vec_norm_le hb0 fun v ↦ (hyp_vec_bounds _).2.2.1.trans ?_
    rcases hyp_vec_bounds v with ⟨_, _, _, hv_eq⟩
    by_cases hv : v = 0; · subst hv; simp [hypScaleCoord_zero_arg]
    have hc : Real.cosh (k * Real.arsinh (v.pointVec 0)) ≤
        Real.cosh (Real.arsinh (v.pointVec 0)) := Real.cosh_le_cosh.mpr <| by
      rw [abs_mul, abs_of_nonneg hk0]; exact mul_le_of_le_one_left (abs_nonneg _) hk1
    rw [hypScaleCoord_apply, MaterialVec.vec_ofMassPoint, PiLp.smul_apply, smul_eq_mul,
      val_hyperbolicOneCoordEquiv_symm_one, hv_eq]
    nlinarith [mul_le_mul_of_nonneg_left hc v.mass_nonneg]
  · exact (continuousOn_hypScaleCoord k).continuousAt (isOpen_compl_singleton.mem_nhds hv₀)

theorem oneDimDeformedEvalHyperbolic_single_point (k : ℝ)
    (f : Fin 1 → MaterialVec .hyperbolic 1) : oneDimDeformedEvalHyperbolic k f = f 0 := by
  by_cases hk : k = 0
  · subst hk; rw [eucToHyp_eval_zero, Fin.sum_univ_one, Equiv.apply_symm_apply]
  · rw [hypScaleCoord_add_eq hk, Fin.sum_univ_one, hypScaleCoord_comp, inv_mul_cancel₀ hk,
      hypScaleCoord_one]

theorem oneDimDeformedEvalHyperbolic_overlapping (k r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (a : MaterialVec .hyperbolic 1) :
    oneDimDeformedEvalHyperbolic k
        ![MaterialVec.scaleNonneg r₁ hr₁ a, MaterialVec.scaleNonneg r₂ hr₂ a] =
      MaterialVec.scaleNonneg (r₁ + r₂) (add_nonneg hr₁ hr₂) a := by
  have hsymm : ∀ r (hr : 0 ≤ r), eucToHyp.symm (MaterialVec.scaleNonneg r hr a) =
      MaterialVec.scaleNonneg r hr (eucToHyp.symm a) := fun r hr ↦
    eucToHyp.injective (by simp [eucToHyp_scaleNonneg])
  by_cases hk : k = 0
  · subst hk; rw [eucToHyp_eval_zero, Fin.sum_univ_two]
    change eucToHyp (eucToHyp.symm (MaterialVec.scaleNonneg r₁ hr₁ a) +
      eucToHyp.symm (MaterialVec.scaleNonneg r₂ hr₂ a)) = _
    rw [hsymm, hsymm, MaterialVec.scaleNonneg_add r₁ r₂ hr₁ hr₂ (eucToHyp.symm a),
      eucToHyp_scaleNonneg, Equiv.apply_symm_apply]
  · rw [hypScaleCoord_add_eq hk, Fin.sum_univ_two]
    change hypScaleCoord k⁻¹ (hypScaleCoord k (MaterialVec.scaleNonneg r₁ hr₁ a) +
      hypScaleCoord k (MaterialVec.scaleNonneg r₂ hr₂ a)) = _
    rw [hypScaleCoord_scaleNonneg, hypScaleCoord_scaleNonneg,
      MaterialVec.scaleNonneg_add r₁ r₂ hr₁ hr₂ (hypScaleCoord k a),
      hypScaleCoord_scaleNonneg, hypScaleCoord_comp, inv_mul_cancel₀ hk, hypScaleCoord_one]

theorem oneDimDeformedEvalHyperbolic_perm_partition (k : ℝ) {N m : ℕ} (hmN : m < N)
    (σ : Equiv.Perm (Fin N)) (a : Fin N → MaterialVec .hyperbolic 1) :
    oneDimDeformedEvalHyperbolic k
        ![oneDimDeformedEvalHyperbolic k (fun i : Fin m ↦ a (σ (Fin.castLE hmN.le i))),
          oneDimDeformedEvalHyperbolic k (fun j : Fin (N - m) ↦ a (σ ⟨m + j.1, by omega⟩))] =
      oneDimDeformedEvalHyperbolic k a := by
  let e : Fin (m + (N - m)) ≃ Fin N := (Fin.castOrderIso (by omega)).toEquiv
  have hsplit : ∀ {G : GeometryKind} (g : MaterialVec .hyperbolic 1 → MaterialVec G 1),
      (∑ i : Fin m, g (a (σ (Fin.castLE hmN.le i)))) +
        (∑ j : Fin (N - m), g (a (σ ⟨m + j.1, by omega⟩))) = ∑ i : Fin N, g (a i) := fun g ↦ by
    rw [← Equiv.sum_comp σ fun i ↦ g (a i), ← Equiv.sum_comp e fun i ↦ g (a (σ i)),
      Fin.sum_univ_add]; congr 1
  by_cases hk : k = 0
  · subst hk; simp only [eucToHyp_eval_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Equiv.symm_apply_apply]; rw [hsplit eucToHyp.symm]
  · simp only [hypScaleCoord_add_eq hk, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hypScaleCoord_comp, mul_inv_cancel₀ hk, hypScaleCoord_one]
    rw [hsplit (hypScaleCoord k)]

theorem oneDimDeformedEvalHyperbolic_isometry_invariant (k : ℝ) {N : ℕ}
    (g : ModelSpace .hyperbolic 1 ≃ᵢ ModelSpace .hyperbolic 1)
    (a : Fin N → MaterialVec .hyperbolic 1) :
    oneDimDeformedEvalHyperbolic k (fun i ↦ MaterialVec.mapIsometry g (a i)) =
      MaterialVec.mapIsometry g (oneDimDeformedEvalHyperbolic k a) := by
  obtain ⟨s, p, hs, hsp⟩ := exists_sign_shift_of_isometry_real
    (hyperbolicOneCoordEquiv.symm.trans (g.trans hyperbolicOneCoordEquiv))
  have hg_symm :
      ∀ z : ℝ, g (hyperbolicOneCoordEquiv.symm z) = hyperbolicOneCoordEquiv.symm (s * z + p) :=
    fun z ↦ hyperbolicOneCoordEquiv.injective
      (by rw [hyperbolicOneCoordEquiv.apply_symm_apply]; exact hsp z)
  set m := fun i ↦ (a i).mass; set x := fun i ↦ Real.arsinh ((a i).pointVec 0)
  set x' := fun i ↦ Real.arsinh ((MaterialVec.mapIsometry g (a i)).pointVec 0)
  have hm : ∀ i, 0 ≤ m i := fun i ↦ (a i).mass_nonneg
  have hcongr : ∀ i, m i = 0 ∨ x' i = s * x i + p := fun i ↦ by
    by_cases hai : a i = 0; · exact Or.inl (by simp [m, hai])
    right; have hcoord : hyperbolicOneCoordEquiv ((a i).toModelSpace hai) = x i := by
      simp [x, hyperbolicOneCoordEquiv_apply, MaterialVec.val_toModelSpace]
    have hgai := (MaterialVec.mapIsometry_eq_zero_iff g (a i)).not.mpr hai
    have hlhs :
        x' i = hyperbolicOneCoordEquiv ((MaterialVec.mapIsometry g (a i)).toModelSpace hgai) := by
      simp [x', hyperbolicOneCoordEquiv_apply, MaterialVec.val_toModelSpace]
    rw [hlhs, MaterialVec.toModelSpace_mapIsometry g hai, ← hcoord,
      show g ((a i).toModelSpace hai) = hyperbolicOneCoordEquiv.symm
        (s * hyperbolicOneCoordEquiv ((a i).toModelSpace hai) + p) by
        rw [← hg_symm, hyperbolicOneCoordEquiv.symm_apply_apply],
      hyperbolicOneCoordEquiv.apply_symm_apply]
  have hM_congr : oneDimDeformedMass k m x' = oneDimDeformedMass k m (fun i ↦ s * x i + p) := by
    rw [oneDimDeformedMass_def, oneDimDeformedMass_def]; split_ifs; · rfl
    refine congrArg Real.sqrt (congrArg (_ + 2 * ·)
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_))
    rcases hcongr i with hi | hi; · simp [hi]
    rcases hcongr j with hj | hj; · simp [hj]
    rw [hi, hj]
  have hM_eq := hM_congr.trans (oneDimDeformedMass_sign_shift k m x hs p)
  have hm' : (fun i ↦ (MaterialVec.mapIsometry g (a i)).mass) = m :=
    funext fun i ↦ MaterialVec.mass_mapIsometry g (a i)
  by_cases hM0 : oneDimDeformedMass k m x = 0
  · apply MaterialVec.ext; rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.vec_ofMassPoint]
    have hr : oneDimDeformedEvalHyperbolic k a = 0 := MaterialVec.ext (by
      rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.vec_ofMassPoint, MaterialVec.vec_zero,
        show oneDimDeformedMass k m x = 0 from hM0, zero_smul])
    rw [hr, MaterialVec.mapIsometry_zero, MaterialVec.vec_zero,
      show oneDimDeformedMass k (fun i ↦ (MaterialVec.mapIsometry g (a i)).mass) x' = 0 by
        rw [hm', hM_eq, hM0], zero_smul]
  · have hX_congr :
        oneDimDeformedCoord k m x' = oneDimDeformedCoord k m (fun i ↦ s * x i + p) := by
      rw [oneDimDeformedCoord_def, oneDimDeformedCoord_def, hM_congr]
      by_cases hMp : oneDimDeformedMass k m (fun i ↦ s * x i + p) = 0; · simp [hMp]
      dsimp only
      simp only [hMp, ↓reduceIte]
      split_ifs
      · exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ by
          rcases hcongr i with h | h <;> simp [h])
      · exact congrArg (k⁻¹ * Real.arsinh ·) (congrArg (_ * ·)
          (Finset.sum_congr rfl fun i _ ↦ by rcases hcongr i with h | h <;> simp [h]))
    apply MaterialVec.ext
    rw [oneDimDeformedEvalHyperbolic_def, oneDimDeformedEvalHyperbolic_def]
    dsimp only; simp only [hm']
    rw [MaterialVec.mapIsometry_ofMassPoint, MaterialVec.vec_ofMassPoint,
      MaterialVec.vec_ofMassPoint, hM_eq,
      hX_congr.trans (oneDimDeformedCoord_sign_shift k hm x hM0 hs p), hg_symm]

theorem continuous_oneDimDeformedEvalHyperbolic_of_ne_zero (k : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {T : Type*} [TopologicalSpace T] {a : Fin N → T → MaterialVec .hyperbolic 1}
    (hcont : ∀ i, Continuous (a i)) (hne : ∀ i t, a i t ≠ 0) :
    Continuous (fun t ↦ oneDimDeformedEvalHyperbolic k (fun i ↦ a i t)) := by
  have hsum_cont : ∀ {G : GeometryKind} {M : ℕ} (f : Fin M → T → MaterialVec G 1),
      (∀ i, Continuous (f i)) → Continuous (fun t ↦ ∑ i, f i t) := by
    intro G M f hf; induction M with
    | zero => simpa using continuous_const
    | succ _ ih =>
        simp only [Fin.sum_univ_succ]; exact (hf 0).add (ih (fun j ↦ f j.succ) fun j ↦ hf j.succ)
  have hpos_mass : ∀ (f : Fin N → MaterialVec .hyperbolic 1), (∀ i, f i ≠ 0) →
      0 < (oneDimDeformedEvalHyperbolic k f).mass := fun f hf ↦ by
    rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.mass_ofMassPoint]
    exact lt_of_le_of_ne (oneDimDeformedMass_nonneg k (fun i ↦ (f i).mass_nonneg) _) fun h0 ↦
      ((f ⟨0, hN⟩).mass_pos_iff.mpr (hf ⟨0, hN⟩)).ne'
        (eq_zero_of_oneDimDeformedMass_eq_zero (fun i ↦ (f i).mass_nonneg) h0.symm ⟨0, hN⟩)
  by_cases hk : k = 0
  · subst hk
    rw [show (fun t ↦ oneDimDeformedEvalHyperbolic 0 (fun i ↦ a i t)) =
      fun t ↦ eucToHyp (∑ i, eucToHyp.symm (a i t)) from funext fun t ↦ eucToHyp_eval_zero _]
    exact continuous_iff_continuousAt.mpr fun t ↦
      (continuousOn_eucToHyp.continuousAt (isOpen_compl_singleton.mem_nhds <|
        (MaterialVec.mass_pos_iff _).mp <| by
          have h0 := hpos_mass (fun i ↦ a i t) (fun i ↦ hne i t)
          rwa [eucToHyp_eval_zero, mass_eucToHyp] at h0)).comp
        (hsum_cont _ fun i ↦ continuous_eucToHyp_symm.comp (hcont i)).continuousAt
  · rw [show (fun t ↦ oneDimDeformedEvalHyperbolic k (fun i ↦ a i t)) =
      fun t ↦ hypScaleCoord k⁻¹ (∑ i, hypScaleCoord k (a i t)) from
        funext fun t ↦ hypScaleCoord_add_eq hk _]
    have hs_cont := hsum_cont _ fun i ↦ continuous_iff_continuousAt.mpr fun t ↦
      ((continuousOn_hypScaleCoord k).continuousAt
        (isOpen_compl_singleton.mem_nhds (hne i t))).comp (hcont i).continuousAt
    refine continuous_iff_continuousAt.mpr fun t ↦
      ((continuousOn_hypScaleCoord k⁻¹).continuousAt (isOpen_compl_singleton.mem_nhds ?_)).comp
        hs_cont.continuousAt
    have h0 := hpos_mass (fun i ↦ a i t) (fun i ↦ hne i t)
    have hmass_eq : (∑ i, hypScaleCoord k (a i t)).mass =
        (oneDimDeformedEvalHyperbolic k (fun i ↦ a i t)).mass := by
      rw [hypScaleCoord_add_eq hk, hypScaleCoord_apply, MaterialVec.mass_ofMassPoint]
    exact (MaterialVec.mass_pos_iff _).mp (hmass_eq ▸ h0)

theorem oneDimDeformedEval_injOn_Ici_hyp {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (heq : ∀ a : Fin 2 → MaterialVec .hyperbolic 1,
      oneDimDeformedEvalHyperbolic k₁ a = oneDimDeformedEvalHyperbolic k₂ a) : k₁ = k₂ := by
  let u₀ := MaterialVec.ofMassPoint 1 zero_le_one (hyperbolicOneCoordEquiv.symm (-1 / 2))
  let u₁ := MaterialVec.ofMassPoint 1 zero_le_one (hyperbolicOneCoordEquiv.symm (1 / 2))
  have hx0 : Real.arsinh (u₀.pointVec 0) = -1 / 2 := by
    rw [MaterialVec.pointVec_ofMassPoint_of_pos zero_lt_one, val_hyperbolicOneCoordEquiv_symm_zero,
      Real.arsinh_sinh]
  have hx1 : Real.arsinh (u₁.pointVec 0) = 1 / 2 := by
    rw [MaterialVec.pointVec_ofMassPoint_of_pos zero_lt_one, val_hyperbolicOneCoordEquiv_symm_zero,
      Real.arsinh_sinh]
  have hmass_k : ∀ k : ℝ, (oneDimDeformedEvalHyperbolic k ![u₀, u₁]).mass = 2 * Real.cosh (k / 2) :=
    fun k ↦ by
      rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.mass_ofMassPoint]
      rw [show (fun i : Fin 2 ↦ (![u₀, u₁] i).mass) = ![1, 1] by
          ext i; fin_cases i <;> exact MaterialVec.mass_ofMassPoint _ _ _,
        show (fun i : Fin 2 ↦ Real.arsinh ((![u₀, u₁] i).pointVec 0)) = ![-1 / 2, 1 / 2] by
          ext i; fin_cases i <;> [exact hx0; exact hx1]]
      have hsq := oneDimDeformedMass_sq_eq_sum_cosh_sq_sub_sum_sinh_sq k
        (m := ![1, 1]) (fun i ↦ by fin_cases i <;> norm_num) ![-1 / 2, 1 / 2]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        show k * (-1 / 2) = -(k / 2) by ring, show k * (1 / 2) = k / 2 by ring,
        Real.cosh_neg, Real.sinh_neg] at hsq
      exact (sq_eq_sq₀ (oneDimDeformedMass_nonneg k (fun i ↦ by fin_cases i <;> norm_num) _)
        (by positivity)).mp (by linear_combination hsq)
  have hc := congrArg MaterialVec.mass (heq ![u₀, u₁]); rw [hmass_k k₁, hmass_k k₂] at hc
  have habs := le_antisymm
    (Real.cosh_le_cosh.mp (by linarith : Real.cosh (k₁ / 2) ≤ Real.cosh (k₂ / 2)))
    (Real.cosh_le_cosh.mp (by linarith : Real.cosh (k₂ / 2) ≤ Real.cosh (k₁ / 2)))
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at habs; linarith

/-! ### 2. Hyperbolic Family $\mathcal{F}_k$ ($k \in [0, 1]$) and Zero-Mass Failure ($k > 1$) -/

private lemma hyp_op_vec_one_exp_pos {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (x₁ x₂ : ℝ) :
    oneDimDeformedMass k ![m₁, m₂] ![x₁, x₂] *
        Real.exp (oneDimDeformedCoord k ![m₁, m₂] ![x₁, x₂]) ≤
      4 * Real.exp (if k = 0 then 0 else (1 - k) / (2 * k)) *
        (m₁ * Real.cosh x₁ + m₂ * Real.cosh x₂) := by
  set C := 4 * Real.exp (if k = 0 then 0 else (1 - k) / (2 * k))
  have hm_nn : ∀ i : Fin 2, 0 ≤ ![m₁, m₂] i := by
    rintro ⟨i, hi⟩; interval_cases i <;> [exact hm₁.le; exact hm₂.le]
  set M := oneDimDeformedMass k ![m₁, m₂] ![x₁, x₂]
  set X := oneDimDeformedCoord k ![m₁, m₂] ![x₁, x₂]
  have hM_pos : 0 < M := lt_of_le_of_ne (oneDimDeformedMass_nonneg k hm_nn _) fun h0 ↦
    hm₁.ne' (eq_zero_of_oneDimDeformedMass_eq_zero hm_nn h0.symm 0)
  have hc2 : ∀ z, Real.exp z ≤ 2 * Real.cosh z := fun z ↦ by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-z)]
  rcases eq_or_lt_of_le hk0 with rfl | hk_pos
  · have hM_sum : M = m₁ + m₂ := by simp [M, oneDimDeformedMass_def, Fin.sum_univ_two]
    have hMX : m₁ * (x₁ - X) + m₂ * (x₂ - X) = 0 := by
      have hX0 : X = M⁻¹ * (m₁ * x₁ + m₂ * x₂) := by
        simp [X, oneDimDeformedCoord_def, M, hM_pos.ne', Fin.sum_univ_two]
      rw [hX0, hM_sum]; field_simp [hM_pos.ne']; ring
    have hlin : (x₁ - X + 1) * (m₁ * Real.exp X) + (x₂ - X + 1) * (m₂ * Real.exp X) =
        M * Real.exp X := by rw [hM_sum]; linear_combination Real.exp X * hMX
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x₁ - X))
      (mul_pos hm₁ (Real.exp_pos X)).le
    have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x₂ - X))
      (mul_pos hm₂ (Real.exp_pos X)).le
    rw [show Real.exp (x₁ - X) * (m₁ * Real.exp X) = m₁ * Real.exp x₁ by
      rw [mul_left_comm, ← Real.exp_add, sub_add_cancel]] at h1
    rw [show Real.exp (x₂ - X) * (m₂ * Real.exp X) = m₂ * Real.exp x₂ by
      rw [mul_left_comm, ← Real.exp_add, sub_add_cancel]] at h2
    have h4C : C = 4 := by simp [C]
    have hexp_le : M * Real.exp X ≤ 2 * (m₁ * Real.cosh x₁ + m₂ * Real.cosh x₂) := by
      nlinarith [mul_le_mul_of_nonneg_left (hc2 x₁) hm₁.le,
        mul_le_mul_of_nonneg_left (hc2 x₂) hm₂.le]
    nlinarith [h4C, show 0 ≤ m₁ * Real.cosh x₁ + m₂ * Real.cosh x₂ by positivity]
  · have hsinh := oneDimDeformedMass_mul_sinh k hm_nn ![x₁, x₂]
    have hcosh := oneDimDeformedMass_mul_cosh k hm_nn ![x₁, x₂]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsinh hcosh
    have hA_plus : M * Real.exp (k * X) = m₁ * Real.exp (k * x₁) + m₂ * Real.exp (k * x₂) := by
      have := congrArg₂ (· + ·) hcosh hsinh
      rwa [← mul_add, Real.cosh_add_sinh, ← add_add_add_comm, ← mul_add, ← mul_add,
        Real.cosh_add_sinh, Real.cosh_add_sinh] at this
    have hA_minus :
        M * Real.exp (-(k * X)) = m₁ * Real.exp (-(k * x₁)) + m₂ * Real.exp (-(k * x₂)) := by
      have := congrArg₂ (· - ·) hcosh hsinh
      rwa [← mul_sub, Real.cosh_sub_sinh,
        show (m₁ * Real.cosh (k * x₁) + m₂ * Real.cosh (k * x₂)) -
          (m₁ * Real.sinh (k * x₁) + m₂ * Real.sinh (k * x₂)) =
          m₁ * (Real.cosh (k * x₁) - Real.sinh (k * x₁)) +
          m₂ * (Real.cosh (k * x₂) - Real.sinh (k * x₂)) by ring,
        Real.cosh_sub_sinh, Real.cosh_sub_sinh] at this
    have hstep : ∀ {μ : ℝ} (y : ℝ) {ν : ℝ}, 0 < μ →
        M * Real.exp (k * X) ≤ 2 * μ * Real.exp (k * y) →
        μ * Real.exp (-(k * y)) ≤ M * Real.exp (-(k * X)) → μ * Real.cosh y ≤ ν →
        M * Real.exp X ≤ C * ν := fun {μ} y {ν} hμ hup hlow hν ↦ by
      have hmul_exp := mul_le_mul_of_nonneg_right
        (mul_le_mul hup hlow (by positivity) (by positivity)) (Real.exp_pos (k * X - k * y)).le
      have hlhs_eq :
          (M * Real.exp (k * X) * (μ * Real.exp (-(k * y)))) * Real.exp (k * X - k * y) =
            (M * μ) * Real.exp (2 * k * (X - y)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
      have hrhs_eq :
          (2 * μ * Real.exp (k * y) * (M * Real.exp (-(k * X)))) * Real.exp (k * X - k * y) =
            (M * μ) * 2 := by
        rw [show 2 * μ * Real.exp (k * y) * (M * Real.exp (-(k * X))) *
          Real.exp (k * X - k * y) = (M * μ * 2) * (Real.exp (k * y) * Real.exp (-(k * X)) *
            Real.exp (k * X - k * y)) by ring, ← Real.exp_add, ← Real.exp_add,
          show k * y + -(k * X) + (k * X - k * y) = 0 by ring, Real.exp_zero, mul_one]
      rw [hlhs_eq, hrhs_eq] at hmul_exp
      have hdiff : X - y ≤ 1 / (2 * k) := (le_div_iff₀ (by positivity)).mpr <| by
        linarith [(Real.exp_le_exp (y := (1 : ℝ))).mp
          ((le_of_mul_le_mul_left hmul_exp (mul_pos hM_pos hμ)).trans
            (by linarith [Real.add_one_le_exp (1 : ℝ)]))]
      have hfin := mul_le_mul hup (Real.exp_le_exp.mpr <| by
        have := mul_le_mul_of_nonneg_left hdiff (sub_nonneg.mpr hk1)
        linarith [show (1 - k) * (1 / (2 * k)) = (1 - k) / (2 * k) by ring] :
        Real.exp (X - k * X) ≤ Real.exp (y - k * y + (1 - k) / (2 * k))) (by positivity)
        (by positivity)
      rw [mul_assoc, ← Real.exp_add, show k * X + (X - k * X) = X by ring, mul_assoc (2 * μ),
        ← Real.exp_add, show k * y + (y - k * y + (1 - k) / (2 * k)) = (1 - k) / (2 * k) + y by
          ring, Real.exp_add] at hfin
      have hcy : μ * Real.exp y ≤ 2 * ν := by nlinarith [mul_le_mul_of_nonneg_left (hc2 y) hμ.le]
      dsimp [C]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk_pos.ne']
      nlinarith [Real.exp_pos ((1 - k) / (2 * k))]
    rcases le_total (m₂ * Real.exp (k * x₂)) (m₁ * Real.exp (k * x₁)) with hle | hle
    · exact hstep x₁ hm₁ (by linarith) (by linarith [mul_pos hm₂ (Real.exp_pos (-(k * x₂)))])
        (by linarith [mul_pos hm₂ (Real.cosh_pos x₂)])
    · exact hstep x₂ hm₂ (by linarith) (by linarith [mul_pos hm₁ (Real.exp_pos (-(k * x₁)))])
        (by linarith [mul_pos hm₁ (Real.cosh_pos x₁)])

private lemma continuous_oneDimDeformedOp_hyperbolic {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    Continuous (fun p : MaterialVec .hyperbolic 1 × MaterialVec .hyperbolic 1 ↦
      oneDimDeformedEvalHyperbolic k ![p.1, p.2]) := by
  rw [(MaterialVec.isInducing_vec .hyperbolic 1).continuous_iff]
  refine continuous_iff_continuousAt.mpr fun ⟨a₀, b₀⟩ ↦ ?_
  by_cases hab₀ : a₀ = 0 ∧ b₀ = 0
  · rcases hab₀ with ⟨rfl, rfl⟩
    set C := 4 * Real.exp (if k = 0 then 0 else (1 - k) / (2 * k))
    have hC1 : 1 ≤ C := by
      dsimp [C]; split_ifs with hk; · norm_num
      have : 0 ≤ (1 - k) / (2 * k) :=
        div_nonneg (sub_nonneg.mpr hk1) (by linarith [lt_of_le_of_ne hk0 (Ne.symm hk)])
      linarith [Real.one_le_exp this]
    have h00 : (oneDimDeformedEvalHyperbolic k ![0, 0]).vec = 0 := by
      have hop : oneDimDeformedEvalHyperbolic k ![0, 0] = 0 := by
        simpa using oneDimDeformedEvalHyperbolic_overlapping k 0 0 le_rfl le_rfl 0
      simp [hop]
    rw [ContinuousAt, Function.comp_apply, h00]
    have hcont : Continuous (fun p : MaterialVec .hyperbolic 1 × MaterialVec .hyperbolic 1 ↦
        2 * C * (p.1.vec 1 + p.2.vec 1)) :=
      continuous_const.mul (((PiLp.continuous_apply 2 _ 1).comp
        ((MaterialVec.continuous_vec .hyperbolic 1).comp continuous_fst)).add
        ((PiLp.continuous_apply 2 _ 1).comp
          ((MaterialVec.continuous_vec .hyperbolic 1).comp continuous_snd)))
    have hb0 : Tendsto (fun p : MaterialVec .hyperbolic 1 × MaterialVec .hyperbolic 1 ↦
        2 * C * (p.1.vec 1 + p.2.vec 1)) (𝓝 (0, 0)) (𝓝 0) := by
      simpa [MaterialVec.vec_zero] using hcont.continuousAt (x := (0, 0)).tendsto
    refine tendsto_zero_of_vec_norm_le hb0 fun ⟨a, b⟩ ↦ (hyp_vec_bounds _).2.2.1.trans (by
      have hbd : (oneDimDeformedEvalHyperbolic k ![a, b]).vec 1 ≤ C * (a.vec 1 + b.vec 1) := by
        rcases hyp_vec_bounds a with ⟨ha1, _, _, ha_eq⟩
        rcases hyp_vec_bounds b with ⟨hb1, _, _, hb_eq⟩
        by_cases ha0 : a = 0
        · subst ha0; have hop : oneDimDeformedEvalHyperbolic k ![0, b] = b := by
            simpa using oneDimDeformedEvalHyperbolic_overlapping k 0 1 le_rfl zero_le_one b
          rw [hop]; simp only [MaterialVec.vec_zero, PiLp.zero_apply, zero_add]; nlinarith
        by_cases hb0 : b = 0
        · subst hb0; have hop : oneDimDeformedEvalHyperbolic k ![a, 0] = a := by
            simpa using oneDimDeformedEvalHyperbolic_overlapping k 1 0 zero_le_one le_rfl a
          rw [hop]; simp only [MaterialVec.vec_zero, PiLp.zero_apply, add_zero]; nlinarith
        set m₁ := a.mass; set m₂ := b.mass
        set x₁ := Real.arsinh (a.pointVec 0); set x₂ := Real.arsinh (b.pointVec 0)
        have hm₁ := a.mass_pos_iff.mpr ha0; have hm₂ := b.mass_pos_iff.mpr hb0
        have hm_nn : ∀ i : Fin 2, 0 ≤ ![m₁, m₂] i := by
          rintro ⟨i, hi⟩; interval_cases i <;> [exact hm₁.le; exact hm₂.le]
        have hlhs : (oneDimDeformedEvalHyperbolic k ![a, b]).vec 1 =
            oneDimDeformedMass k ![m₁, m₂] ![x₁, x₂] *
              Real.cosh (oneDimDeformedCoord k ![m₁, m₂] ![x₁, x₂]) := by
          rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.vec_ofMassPoint, PiLp.smul_apply,
            smul_eq_mul, val_hyperbolicOneCoordEquiv_symm_one,
            show (fun i : Fin 2 ↦ (![a, b] i).mass) = ![m₁, m₂] by ext i; fin_cases i <;> rfl,
            show (fun i : Fin 2 ↦ Real.arsinh ((![a, b] i).pointVec 0)) = ![x₁, x₂] by
              ext i; fin_cases i <;> rfl]
        have hM_ne : oneDimDeformedMass k ![m₁, m₂] ![x₁, x₂] ≠ 0 := fun h0 ↦
          hm₁.ne' (eq_zero_of_oneDimDeformedMass_eq_zero hm_nn h0 0)
        have hp := hyp_op_vec_one_exp_pos hk0 hk1 hm₁ hm₂ x₁ x₂
        have hm := hyp_op_vec_one_exp_pos hk0 hk1 hm₁ hm₂ (-x₁) (-x₂)
        rw [show ![-x₁, -x₂] = fun i : Fin 2 ↦ (-1 : ℝ) * ![x₁, x₂] i + 0 by
            ext i; fin_cases i <;> simp,
          oneDimDeformedMass_sign_shift _ _ _ (Or.inr rfl) 0,
          oneDimDeformedCoord_sign_shift _ hm_nn _ hM_ne (Or.inr rfl) 0] at hm
        simp only [neg_one_mul, add_zero, Real.cosh_neg] at hm
        rw [← ha_eq, ← hb_eq] at hp hm; rw [hlhs, Real.cosh_eq]; nlinarith
      linarith)
  · rw [← (MaterialVec.isInducing_vec .hyperbolic 1).continuousAt_iff]
    by_cases hk : k = 0
    · subst hk
      rw [show (fun p : MaterialVec .hyperbolic 1 × MaterialVec .hyperbolic 1 ↦
          oneDimDeformedEvalHyperbolic 0 ![p.1, p.2]) =
        fun p ↦ eucToHyp (eucToHyp.symm p.1 + eucToHyp.symm p.2) from funext fun p ↦ by
          rw [eucToHyp_eval_zero, Fin.sum_univ_two]; rfl]
      refine (continuousOn_eucToHyp.continuousAt (isOpen_compl_singleton.mem_nhds fun h0 ↦ ?_)).comp
        ((continuous_eucToHyp_symm.comp continuous_fst).add
          (continuous_eucToHyp_symm.comp continuous_snd)).continuousAt
      have hm0 := congrArg MaterialVec.mass h0
      rw [MaterialVec.mass_euclidean, MaterialVec.vec_add, PiLp.add_apply,
        ← MaterialVec.mass_euclidean, ← MaterialVec.mass_euclidean, mass_eucToHyp_symm,
        mass_eucToHyp_symm, MaterialVec.mass_zero] at hm0
      exact hab₀ ⟨a₀.mass_eq_zero_iff.mp (by linarith [a₀.mass_nonneg, b₀.mass_nonneg]),
        b₀.mass_eq_zero_iff.mp (by linarith [a₀.mass_nonneg, b₀.mass_nonneg])⟩
    · rw [show (fun p : MaterialVec .hyperbolic 1 × MaterialVec .hyperbolic 1 ↦
          oneDimDeformedEvalHyperbolic k ![p.1, p.2]) =
        fun p ↦ hypScaleCoord k⁻¹ (hypScaleCoord k p.1 + hypScaleCoord k p.2) from
          funext fun p ↦ by rw [hypScaleCoord_add_eq hk, Fin.sum_univ_two]; rfl]
      let S : MaterialVec .hyperbolic 1 × MaterialVec .hyperbolic 1 →
          MaterialVec .hyperbolic 1 := fun p ↦ hypScaleCoord k p.1 + hypScaleCoord k p.2
      refine ((continuousOn_hypScaleCoord k⁻¹).continuousAt (x := S (a₀, b₀))
        (isOpen_compl_singleton.mem_nhds ?_)).comp
        (((continuous_hypScaleCoord hk0 hk1).comp continuous_fst).add
          ((continuous_hypScaleCoord hk0 hk1).comp continuous_snd)).continuousAt
      change S (a₀, b₀) ≠ 0; rw [← MaterialVec.mass_pos_iff]
      have hmass := congrArg MaterialVec.mass (hypScaleCoord_add_eq hk ![a₀, b₀])
      rw [show (∑ i : Fin 2, hypScaleCoord k (![a₀, b₀] i)) = S (a₀, b₀) by
          rw [Fin.sum_univ_two]; rfl, hypScaleCoord_apply, MaterialVec.mass_ofMassPoint] at hmass
      rw [← hmass, oneDimDeformedEvalHyperbolic_def, MaterialVec.mass_ofMassPoint]
      exact lt_of_le_of_ne
        (oneDimDeformedMass_nonneg k (fun i : Fin 2 ↦ (![a₀, b₀] i).mass_nonneg) _)
        fun hz ↦ hab₀ ⟨a₀.mass_eq_zero_iff.mp (eq_zero_of_oneDimDeformedMass_eq_zero
            (fun i : Fin 2 ↦ (![a₀, b₀] i).mass_nonneg) hz.symm 0),
          b₀.mass_eq_zero_iff.mp (eq_zero_of_oneDimDeformedMass_eq_zero
            (fun i : Fin 2 ↦ (![a₀, b₀] i).mass_nonneg) hz.symm 1)⟩

/-- Deformed finite mass center system $\mathcal{F}_k$ on $\mathbb{H}^1$ for $k \in [0, 1]$. -/
def oneDimDeformedSystemHyperbolic (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    MassCenterSystem .hyperbolic 1 where
  eval {_} _ a := oneDimDeformedEvalHyperbolic k a
  single_point f := oneDimDeformedEvalHyperbolic_single_point k f
  overlapping r₁ r₂ hr₁ hr₂ a := oneDimDeformedEvalHyperbolic_overlapping k r₁ r₂ hr₁ hr₂ a
  perm_partition _ hmN σ a := (oneDimDeformedEvalHyperbolic_perm_partition k hmN σ a).symm
  isometry_invariant _ g a := oneDimDeformedEvalHyperbolic_isometry_invariant k g a
  continuous_pair _ _ ha hb := (continuous_oneDimDeformedOp_hyperbolic hk0 hk1).comp (ha.prodMk hb)

@[simp, grind =] theorem oneDimDeformedSystemHyperbolic_eval (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) (a : Fin N → MaterialVec .hyperbolic 1) :
    (oneDimDeformedSystemHyperbolic k hk0 hk1).eval hN a =
      oneDimDeformedEvalHyperbolic k a := by rfl

/-- Uncountability of finite mass center systems on $\mathbb{H}^1$. -/
theorem not_countable_massCenterSystem_hyperbolic_one :
    ¬ Countable (MassCenterSystem .hyperbolic 1) := fun _ ↦ by
  let emb : Icc (0 : ℝ) 1 → MassCenterSystem .hyperbolic 1 :=
    fun k ↦ oneDimDeformedSystemHyperbolic k.1 k.2.1 k.2.2
  have hinj : Function.Injective emb := fun k₁ k₂ heq ↦ Subtype.ext <|
    oneDimDeformedEval_injOn_Ici_hyp k₁.2.1 k₂.2.1 fun a ↦
      congrArg (fun F : MassCenterSystem .hyperbolic 1 ↦ F.eval (by decide : 1 ≤ 2) a) heq
  exact absurd (Cardinal.Real.Icc_countable_iff.mp (Set.countable_coe_iff.mp hinj.countable))
    (by norm_num)

/-- For $k > 1$, `oneDimDeformedEvalHyperbolic k` fails zero-mass continuity in
$\mathbb{R}^2$. -/
theorem not_continuous_oneDimDeformedEvalHyperbolic_of_one_lt {k : ℝ} (hk : 1 < k) :
    ∃ a b : ℝ → MaterialVec .hyperbolic 1, Continuous a ∧ Continuous b ∧
      ¬ Continuous (fun t ↦ oneDimDeformedEvalHyperbolic k ![a t, b t]) := by
  set α := (1 + k) / 2; set δ := (k - 1) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  let a : ℝ → MaterialVec .hyperbolic 1 := fun t ↦ if 0 < t then
    MaterialVec.ofMassPoint (Real.exp (-α / t)) (Real.exp_pos _).le
      (hyperbolicOneCoordEquiv.symm (1 / t)) else 0
  let b : ℝ → MaterialVec .hyperbolic 1 := fun _ ↦
    MaterialVec.ofMassPoint 1 zero_le_one (hyperbolicOneCoordEquiv.symm 0)
  have ha_cont : Continuous a := by
    rw [(MaterialVec.isInducing_vec .hyperbolic 1).continuous_iff]
    refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
    · exact (continuousAt_const (y := (0 : Ambient 1))).congr (Filter.eventually_of_mem
        (isOpen_Iio.mem_nhds ht₀) fun t (ht : t < 0) ↦ by simp [a, not_lt.mpr ht.le])
    · rw [ContinuousAt, Function.comp_apply, show (a 0).vec = 0 by simp [a]]
      have hcont : Continuous (fun t : ℝ ↦ (2 / δ) * |t|) :=
        continuous_const.mul continuous_abs
      have hb0 : Tendsto (fun t : ℝ ↦ (2 / δ) * |t|) (𝓝 0) (𝓝 0) := by
        simpa using hcont.continuousAt (x := 0).tendsto
      refine tendsto_zero_of_vec_norm_le hb0 fun t ↦ (hyp_vec_bounds _).2.2.1.trans ?_
      dsimp [a]; split_ifs with ht
      · rw [MaterialVec.vec_ofMassPoint, PiLp.smul_apply, smul_eq_mul,
          val_hyperbolicOneCoordEquiv_symm_one, abs_of_pos ht]
        have hc : Real.cosh (1 / t) ≤ Real.exp (1 / t) := by
          rw [Real.cosh_eq]; linarith [Real.exp_le_exp.mpr
            (by linarith [one_div_pos.mpr ht] : -(1 / t) ≤ 1 / t)]
        have he : Real.exp (-α / t) * Real.cosh (1 / t) ≤ Real.exp (-(δ / t)) :=
          (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le).trans_eq <| by
            rw [← Real.exp_add]; congr 1; dsimp [α, δ]; ring
        have hinv : Real.exp (-(δ / t)) ≤ t / δ := by
          rw [Real.exp_neg]; exact (inv_anti₀ (div_pos hδ ht)
            (by linarith [Real.add_one_le_exp (δ / t)])).trans_eq (inv_div δ t)
        linarith [he.trans hinv, show 2 * (t / δ) = 2 / δ * t by ring]
      · simp only [MaterialVec.vec_zero, PiLp.zero_apply, mul_zero]; positivity
    · exact ((Real.continuous_exp.continuousAt.comp
          ((continuousAt_const (y := -α)).div continuousAt_id ht₀.ne')).smul
          (ModelSpace.continuous_val.continuousAt.comp
            (hyperbolicOneCoordEquiv.symm.continuous.continuousAt.comp
              ((continuousAt_const (y := (1 : ℝ))).div continuousAt_id ht₀.ne')))).congr
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht₀) fun t (ht : 0 < t) ↦ by
          change Real.exp (-α / t) • (hyperbolicOneCoordEquiv.symm (1 / t)).val = (a t).vec
          simp [a, ht, MaterialVec.vec_ofMassPoint])
  refine ⟨a, b, ha_cont, continuous_const, fun hcont ↦ mass_at_zero_contra hcont (by
    have hop : oneDimDeformedEvalHyperbolic k ![0, b 0] = b 0 := by
      simpa using oneDimDeformedEvalHyperbolic_overlapping k 0 1 le_rfl zero_le_one (b 0)
    simp [a, hop, b]) fun r hr ↦ ?_⟩
  set t₁ := min (r / 2) (δ / 4); have ht₁ : 0 < t₁ := lt_min (by positivity) (by positivity)
  refine ⟨t₁, ht₁, (min_le_left _ _).trans_lt (by linarith), ?_⟩
  have ha_eq : a t₁ = MaterialVec.ofMassPoint (Real.exp (-α / t₁)) (Real.exp_pos _).le
      (hyperbolicOneCoordEquiv.symm (1 / t₁)) := ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h
  have hm_arr : (fun i : Fin 2 ↦ (![a t₁, b t₁] i).mass) = ![Real.exp (-α / t₁), 1] := by
    ext i; fin_cases i
    · change (a t₁).mass = _; rw [ha_eq, MaterialVec.mass_ofMassPoint]; rfl
    · exact MaterialVec.mass_ofMassPoint _ _ _
  have hx_arr : (fun i : Fin 2 ↦ Real.arsinh ((![a t₁, b t₁] i).pointVec 0)) = ![1 / t₁, 0] := by
    ext i; fin_cases i
    · change Real.arsinh ((a t₁).pointVec 0) = _
      rw [ha_eq, MaterialVec.pointVec_ofMassPoint_of_pos (Real.exp_pos _),
        val_hyperbolicOneCoordEquiv_symm_zero, Real.arsinh_sinh]; rfl
    · simp [b]
  have hbase := two_mul_cosh_le_oneDimDeformedMass_sq (k := k) (m := Real.exp (-α / t₁))
    (x := 1 / t₁) (by linarith) (Real.exp_pos _).le
  have heval_m : (oneDimDeformedEvalHyperbolic k ![a t₁, b t₁]).mass =
      oneDimDeformedMass k ![Real.exp (-α / t₁), 1] ![1 / t₁, 0] := by
    rw [oneDimDeformedEvalHyperbolic_def, MaterialVec.mass_ofMassPoint, hm_arr, hx_arr]
  have hterm : δ / t₁ ≤ 2 * Real.exp (-α / t₁) * Real.cosh (k * (1 / t₁)) := by
    rw [Real.cosh_eq, mul_assoc]
    have := mul_pos (Real.exp_pos (-α / t₁)) (Real.exp_pos (-(k * (1 / t₁))))
    have heq_e : Real.exp (-α / t₁) * Real.exp (k * (1 / t₁)) = Real.exp (δ / t₁) := by
      rw [← Real.exp_add]; congr 1; dsimp [α, δ]; ring
    linarith [Real.add_one_le_exp (δ / t₁)]
  have h4 : 4 ≤ δ / t₁ := (le_div_iff₀ ht₁).mpr (by linarith [min_le_right (r / 2) (δ / 4)])
  rw [heval_m]; linarith

end Papers.arxiv_2412_03080
