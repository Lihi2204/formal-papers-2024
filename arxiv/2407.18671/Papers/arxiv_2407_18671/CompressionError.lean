module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Garay, Hannah Mohr, Daniel
   Peterseim, Christoph Zimmer, "Hierarchical Super-Localized Orthogonal Decomposition Method",
   arXiv:2407.18671v1, https://arxiv.org/abs/2407.18671v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18671.CompressionStages
public import Papers.arxiv_2407_18671.HSLODBasis

/-!
# Overall Sparse-Compression Error Estimate and Blockwise Solution Remark

Formalizes Section 4.1 (`stage1Op_error_le`, `hslodCompanion`,
`hslodGlobalCounterpart_eq_galerkinSolOp`, `hslod_energyForm_localization_error_le`,
`hslod_stage1Op_error_le`: Theorem 4.3 / Eq. 4.3 `S-hat-Error-Estimate`), Section 4.5
(`overall_compression_error_le`, `overall_compression_error_stage3_le`: Theorem 4.11 / Eq. 4.19
`Overall-Error-Estimate`), and Remark 4.12 (`levelSubspace`, `levelGalerkinSol`,
`sum_levelGalerkinSol_eq_stage2Op`: `rem:blockwise solution`) of `arXiv:2407.18671`.

## Main declarations

* `stage1Op_error_le`, `hslodCompanion`, `hslodGlobalCounterpart_eq_galerkinSolOp`,
  `hslod_energyForm_localization_error_le`, `hslod_stage1Op_error_le`: Theorem 4.3 (`Eq. 4.3`) and
  its concrete wiring to the HSLOD basis (`HSLODBasis.lean`) and local conormal estimate
  (`Localization.lean`), bounding $\|\mathcal{A}^{-1} f - \hat{\mathcal{S}} f\|_a$ using the
  pre-Poincaré $H^1(\Omega_i)$ conormal bound, multi-level overlap multiplicity $M_{\mathrm{ov}}$,
  and a single global $H^1_0(\Omega)$ Poincaré–Friedrichs step.
* `overall_compression_error_le`, `overall_compression_error_stage3_le`: Theorem 4.11 (`Eq. 4.19`)
  and its specialization to `stage3Matrix` / `stage3Op`, combining Stages 1–4 with multi-level
  overlap multiplicity $M_{\mathrm{ov}}$ and discarded-entry sparsity $N_\epsilon^{\mathrm{disc}}$.
* `levelSubspace`, `levelGalerkinSol`, `sum_levelGalerkinSol_eq_stage2Op`: Remark 4.12
  (`rem:blockwise solution`), equating the sum of independent level-wise Galerkin solutions to the
  Stage-2 block-diagonal solution $\check{\mathcal{S}} f$.

## Source correspondence

Formalizes Section 4.1 (`S-hat-Error-Estimate`, `S-hat-error-bound-rhs2`) and Section 4.5
(`Overall-Error-Estimate`, `rem:blockwise solution`) of `arXiv:2407.18671`.

## Formalization notes

* **Repair of `Eq. 4.3` and `Eq. 4.6` (`HSLODmanuscript.tex:729–730`, Theorem 4.3 &
  Theorem 4.11 `Eq. 4.19`)**: the manuscript's `HSLODmanuscript.tex:729` applies an invalid
  interior-patch Dirichlet Poincaré–Friedrichs inequality on $\Omega_i \Subset \Omega$ inside the
  elementwise sum, and `HSLODmanuscript.tex:730` bounds multi-level overlap across all $L + 1$
  levels by the single-level patch element count $N_E$ (both refuted in
  `ErrataCounterexamples.lean`). The sharp repair keeps the pre-Poincaré $H^1(\Omega_i)$ conormal
  bound (matching `abs_energyForm_localization_error_le` and Lemma 3.5), bounds
  $\sum_i \|(\tilde u - \hat w)|_{\Omega_i}\|_{H^1(\Omega_i)}^2 \le M_{\mathrm{ov}}
  \|\tilde u - \hat w\|_{H^1(\Omega)}^2$ via the multi-level overlap multiplicity $M_{\mathrm{ov}}$,
  and applies the global $H^1_0(\Omega)$ Poincaré–Friedrichs inequality once to
  $\tilde u - \hat w \in V_h \subseteq H^1_0(\Omega)$.
-/

public section

namespace Papers.arxiv_2407_18671

open MeasureTheory Real Set TopologicalSpace TauCeti TauCeti.PDE Matrix
open scoped Topology InnerProductSpace

/-! ### Section 4.1 Theorem 4.3 (`S-hat-Error-Estimate`) and Section 4.5 Theorem 4.11
  (`Overall-Error-Estimate`) -/

section Stage1AndOverallError

open scoped Matrix.Norms.L2Operator

private lemma energyNorm_fineSolOp_sub_l2Proj_aux {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    (Vh : Submodule ℝ (W1p volume E.domain 2))
      (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    (hVh : Vh ≤ W1p0 volume E.domain 2)
    (f : Lp ℝ 2 (volume.restrict E.domSet))
    (w : W1p volume E.domain 2) (hw_mem : w ∈ Vh)
    (hw_eq : w = (E.galerkinSolOp Vh hVh hVh_cl f).1 -
      (E.galerkinSolOp Vh hVh hVh_cl ((ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f)).1) :
    E.energyNorm w ≤
      (ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / (π * Real.sqrt E.alpha)) *
        ‖f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f‖ := by
  have h1 := E.energyForm_galerkinSolOp_eq Vh hVh hVh_cl f hw_mem
  have h2 := E.energyForm_galerkinSolOp_eq Vh hVh hVh_cl
    ((ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f) hw_mem
  have hvar : E.energyForm w w =
      ⟪f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f, W1p.value w⟫_ℝ := by
    calc E.energyForm w w
        = E.energyForm ((E.galerkinSolOp Vh hVh hVh_cl f).1 -
            (E.galerkinSolOp Vh hVh hVh_cl
              ((ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f)).1) w :=
          congrArg (fun u ↦ E.energyForm u w) hw_eq
      _ = E.energyForm (E.galerkinSolOp Vh hVh hVh_cl f).1 w -
            E.energyForm (E.galerkinSolOp Vh hVh hVh_cl
              ((ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f)).1 w :=
          E.energyForm_sub_left _ _ _
      _ = ⟪f, W1p.value w⟫_ℝ -
            ⟪(ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f, W1p.value w⟫_ℝ :=
          congrArg₂ (· - ·) h1 h2
      _ = ⟪f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f, W1p.value w⟫_ℝ :=
          (inner_sub_left _ _ _).symm
  have horth : ⟪f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f,
      (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj (W1p.value w)⟫_ℝ = 0 :=
    (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).inner_sub_l2Proj_eq_zero_of_mem f
      ((ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj_mem_piecewiseConstSpace _)
  have hinner : E.energyForm w w =
      ⟪f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f,
        W1p.value w - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj (W1p.value w)⟫_ℝ := by
    calc E.energyForm w w
        = ⟪f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f, W1p.value w⟫_ℝ := hvar
      _ = ⟪f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f, W1p.value w⟫_ℝ - 0 :=
          (sub_zero _).symm
      _ = ⟪f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f, W1p.value w⟫_ℝ -
            ⟪f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f,
              (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj (W1p.value w)⟫_ℝ :=
          congrArg (⟪f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f, W1p.value w⟫_ℝ - ·)
            horth.symm
      _ = ⟪f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f,
            W1p.value w - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj (W1p.value w)⟫_ℝ :=
          (inner_sub_right _ _ _).symm
  have hpf : ‖W1p.value w - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj (W1p.value w)‖ ≤
      (ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / π) * ‖W1p.gradient w‖ := by
    rw [ℋ.meshSize_def]
    exact (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).norm_sub_l2Proj_le w
  have hval : ‖W1p.value w - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj (W1p.value w)‖ ≤
      (ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / (π * Real.sqrt E.alpha)) * E.energyNorm w := by
    have hgrad : ‖W1p.gradient w‖ ≤ (1 / Real.sqrt E.alpha) * E.energyNorm w := by
      have hsq_pos : 0 < Real.sqrt E.alpha := Real.sqrt_pos.mpr E.alpha_pos
      have h0 := (le_div_iff₀' hsq_pos).mpr (E.sqrt_alpha_mul_norm_gradient_le_energyNorm w)
      simpa [div_eq_mul_inv, one_div, mul_comm] using h0
    refine hpf.trans (le_trans (mul_le_mul_of_nonneg_left hgrad
      (div_nonneg (ℋ.meshSize_pos _).le Real.pi_pos.le)) ?_)
    exact le_of_eq (by ring)
  have hsq : E.energyNorm w ^ 2 ≤
      ((ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / (π * Real.sqrt E.alpha)) *
        ‖f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f‖) * E.energyNorm w := by
    refine (E.energyNorm_sq w).trans_le ?_
    rw [hinner]
    calc ⟪f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f,
            W1p.value w - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj (W1p.value w)⟫_ℝ
        ≤ ‖f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f‖ *
            ‖W1p.value w - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj (W1p.value w)‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f‖ *
            ((ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / (π * Real.sqrt E.alpha)) *
              E.energyNorm w) :=
          mul_le_mul_of_nonneg_left hval (norm_nonneg _)
      _ = ((ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / (π * Real.sqrt E.alpha)) *
            ‖f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f‖) * E.energyNorm w := by ring
  by_cases h0 : E.energyNorm w = 0
  · rw [h0]
    exact mul_nonneg (div_nonneg (ℋ.meshSize_pos _).le (mul_nonneg Real.pi_pos.le
      (Real.sqrt_nonneg _))) (norm_nonneg _)
  · exact le_of_mul_le_mul_right ((sq (E.energyNorm w)).symm ▸ hsq)
      (lt_of_le_of_ne (E.energyNorm_nonneg _) (Ne.symm h0))

private lemma energyNorm_fineSolOp_sub_l2Proj_le {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    E.energyNorm ((E.galerkinSolOp Vh hVh hVh_cl f).1 -
        (E.galerkinSolOp Vh hVh hVh_cl ((ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f)).1) ≤
      (ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / (π * Real.sqrt E.alpha)) *
        ‖f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f‖ :=
  energyNorm_fineSolOp_sub_l2Proj_aux E ℋ Vh hVh_cl hVh f _
    (Vh.sub_mem (E.galerkinSolOp Vh hVh hVh_cl f).2
      (E.galerkinSolOp Vh hVh hVh_cl ((ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f)).2) rfl

private lemma sum_norm_restrictL_sq_le {n : ℕ}
    (E : EllipticCoefficient n) {I : Type*} [Fintype I]
    (Ω_i : I → Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hΩ : ∀ i : I, Ω_i i ≤ E.domain)
    {M_ov : ℝ}
    (hoverlap : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ i : I,
        (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    (d : W1p volume E.domain 2) :
    ∑ i : I, ‖W1p.restrictL (hΩ i) d‖ ^ 2 ≤ M_ov * ‖d‖ ^ 2 := by
  let q : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun x ↦ (W1p.value d x) ^ 2 + ‖W1p.gradient d x‖ ^ 2
  have hint_val : Integrable (fun x ↦ (W1p.value d x) ^ 2) (volume.restrict E.domSet) :=
    (Lp.memLp (W1p.value d)).integrable_sq
  have hint_grad : Integrable (fun x ↦ ‖W1p.gradient d x‖ ^ 2) (volume.restrict E.domSet) :=
    (Lp.memLp (W1p.gradient d)).norm.integrable_sq
  have hint_q : Integrable q (volume.restrict E.domSet) := hint_val.add hint_grad
  have hint_i : ∀ i : I, Integrable
      ((Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator q)
      (volume.restrict E.domSet) :=
    fun i ↦ hint_q.indicator (Ω_i i).isOpen.measurableSet
  have hterm_eq : ∀ i : I,
      ‖W1p.restrictL (hΩ i) d‖ ^ 2 =
        ∫ x in E.domSet, (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator q x := by
    intro i
    let di := W1p.restrictL (hΩ i) d
    have hval_int :
        ‖W1p.value di‖ ^ 2 =
          ∫ x in (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))), (W1p.value d x) ^ 2 := by
      rw [← W1p.integral_value_sq_eq_norm_value_sq]
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_restrictL_ae (hΩ i) d] with x hx
      rw [hx]
    have hgrad_int :
        ‖W1p.gradient di‖ ^ 2 =
          ∫ x in (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖W1p.gradient d x‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_restrictL_ae (hΩ i) d] with x hx
      rw [hx]
    have hi_val : Integrable (fun x ↦ (W1p.value d x) ^ 2)
        (volume.restrict (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      hint_val.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (hΩ i)) le_rfl)
    have hi_grad : Integrable (fun x ↦ ‖W1p.gradient d x‖ ^ 2)
        (volume.restrict (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      hint_grad.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (hΩ i)) le_rfl)
    have hrhs_i :
        ∫ x in E.domSet, (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator q x =
          ∫ x in (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))), q x := by
      rw [integral_indicator (Ω_i i).isOpen.measurableSet,
        Measure.restrict_restrict (Ω_i i).isOpen.measurableSet,
        Set.inter_eq_left.mpr (SetLike.coe_subset_coe.mpr (hΩ i))]
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, hval_int, hgrad_int,
      ← integral_add hi_val hi_grad, ← hrhs_i]
  have hsum_int :
      ∑ i : I, ‖W1p.restrictL (hΩ i) d‖ ^ 2 =
        ∫ x in E.domSet, ∑ i : I,
          (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator q x := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_i i)]
    exact Finset.sum_congr rfl fun i _ ↦ hterm_eq i
  have hrhs_int : M_ov * ‖d‖ ^ 2 = ∫ x in E.domSet, M_ov * q x := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← W1p.integral_value_sq_eq_norm_value_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← integral_add hint_val hint_grad, integral_const_mul]
  rw [hsum_int, hrhs_int]
  refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
    (hint_q.const_mul M_ov) ?_
  filter_upwards [hoverlap] with x hx_ov
  have hnn : 0 ≤ q x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hind_eq :
      (∑ i : I, (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator q x) =
        (∑ i : I, (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator
          (fun _ ↦ (1 : ℝ)) x) * q x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hxi : x ∈ (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))) <;> simp [hxi]
  rw [hind_eq]
  exact mul_le_mul_of_nonneg_right hx_ov hnn

private lemma energyNorm_ideal_sub_counterpart_aux {n : ℕ}
    (E : EllipticCoefficient n) {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    (g : I → Lp ℝ 2 (volume.restrict E.domSet))
    (φhat : I → W1p0 volume E.domain 2)
    (Ω_i : I → Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hΩ : ∀ i : I, Ω_i i ≤ E.domain)
    {N_E : ℕ} {M_ov : ℝ} (hM_ov : 0 ≤ M_ov)
    (hoverlap : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ i : I,
        (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    {ζ σ : ℝ} (hζ : 0 ≤ ζ) (hσ : 0 ≤ σ)
    (hconorm : ∀ i : I, ∀ w : W1p volume E.domain 2, w ∈ Vh →
      |E.energyForm ((E.galerkinSolOp Vh hVh hVh_cl (g i)).1 -
          (φhat i : W1p volume E.domain 2)) w| ≤
        (Real.sqrt (N_E : ℝ) * ζ * σ) * ‖W1p.restrictL (hΩ i) w‖)
    {c : I → ℝ} {f : Lp ℝ 2 (volume.restrict E.domSet)}
    (hc_norm : ‖WithLp.toLp 2 c‖ ≤
      ‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue)
    (d : W1p volume E.domain 2) (hd_mem : d ∈ Vh)
    (hd_sum : d = ∑ i : I, c i •
      ((E.galerkinSolOp Vh hVh hVh_cl (g i)).1 - (φhat i : W1p volume E.domain 2))) :
    E.energyNorm d ≤
      ((Real.sqrt (N_E : ℝ) * Real.sqrt M_ov * (1 + Metric.diam E.domSet / π)) /
        Real.sqrt E.alpha) * ζ * σ *
        (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) := by
  have hform : E.energyNorm d ^ 2 = ∑ i : I, c i *
      E.energyForm ((E.galerkinSolOp Vh hVh hVh_cl (g i)).1 -
        (φhat i : W1p volume E.domain 2)) d := by
    refine (E.energyNorm_sq d).trans ?_
    refine (congrArg (fun u ↦ E.energyForm u d) hd_sum).trans ?_
    refine (E.energyForm_sum_left Finset.univ _ d).trans ?_
    exact Finset.sum_congr rfl fun i _ ↦ E.energyForm_smul_left _ _ _
  let cLoc := Real.sqrt (N_E : ℝ) * ζ * σ
  have hcLoc : 0 ≤ cLoc := by positivity
  have hsum_le : E.energyNorm d ^ 2 ≤
      cLoc * (‖WithLp.toLp 2 c‖ *
        Real.sqrt (∑ i : I, ‖W1p.restrictL (hΩ i) d‖ ^ 2)) := by
    rw [hform]
    calc ∑ i : I, c i *
            E.energyForm ((E.galerkinSolOp Vh hVh hVh_cl (g i)).1 -
              (φhat i : W1p volume E.domain 2)) d
        ≤ ∑ i : I, |c i| * (cLoc * ‖W1p.restrictL (hΩ i) d‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact (le_abs_self _).trans ((abs_mul _ _).trans_le
            (mul_le_mul_of_nonneg_left (hconorm i d hd_mem) (abs_nonneg _)))
      _ = cLoc * ∑ i : I, |c i| * ‖W1p.restrictL (hΩ i) d‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ cLoc * (‖WithLp.toLp 2 c‖ *
            Real.sqrt (∑ i : I, ‖W1p.restrictL (hΩ i) d‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hcLoc
          have hcs2 : (∑ i : I, |c i| * ‖W1p.restrictL (hΩ i) d‖) ^ 2 ≤
              (∑ i : I, |c i| ^ 2) * (∑ i : I, ‖W1p.restrictL (hΩ i) d‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
          have hc_sq : ∑ i : I, |c i| ^ 2 = ‖WithLp.toLp 2 c‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
          rw [hc_sq] at hcs2
          exact (sq_le_sq₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _)
            (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
            (hcs2.trans_eq (by rw [mul_pow,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]))
  have hov_sum := sum_norm_restrictL_sq_le E Ω_i hΩ hoverlap d
  have hsqrt_ov :
      Real.sqrt (∑ i : I, ‖W1p.restrictL (hΩ i) d‖ ^ 2) ≤ Real.sqrt M_ov * ‖d‖ := by
    calc Real.sqrt (∑ i : I, ‖W1p.restrictL (hΩ i) d‖ ^ 2)
        ≤ Real.sqrt (M_ov * ‖d‖ ^ 2) := Real.sqrt_le_sqrt hov_sum
      _ = Real.sqrt M_ov * Real.sqrt (‖d‖ ^ 2) := Real.sqrt_mul hM_ov _
      _ = Real.sqrt M_ov * ‖d‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  have hpf : ‖d‖ ≤ ((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) * E.energyNorm d :=
    E.norm_w1p_le_one_add_diam_div_pi_sqrt_alpha_mul_energyNorm ⟨d, hVh hd_mem⟩
  let cPF := (1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha
  have hcPF : 0 ≤ cPF := by have := Real.pi_pos; positivity
  have hsq_fin : E.energyNorm d ^ 2 ≤
      (cLoc * Real.sqrt M_ov * cPF * ‖WithLp.toLp 2 c‖) * E.energyNorm d := by
    refine hsum_le.trans ?_
    calc cLoc * (‖WithLp.toLp 2 c‖ * Real.sqrt (∑ i : I, ‖W1p.restrictL (hΩ i) d‖ ^ 2))
        ≤ cLoc * (‖WithLp.toLp 2 c‖ * (Real.sqrt M_ov * ‖d‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsqrt_ov (norm_nonneg _)) hcLoc
      _ ≤ cLoc * (‖WithLp.toLp 2 c‖ * (Real.sqrt M_ov * (cPF * E.energyNorm d))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpf (Real.sqrt_nonneg _)) (norm_nonneg _)) hcLoc
      _ = (cLoc * Real.sqrt M_ov * cPF * ‖WithLp.toLp 2 c‖) * E.energyNorm d := by ring
  have hbound : E.energyNorm d ≤ cLoc * Real.sqrt M_ov * cPF * ‖WithLp.toLp 2 c‖ := by
    by_cases hd0 : E.energyNorm d = 0
    · rw [hd0]
      exact mul_nonneg (mul_nonneg (mul_nonneg hcLoc (Real.sqrt_nonneg _)) hcPF) (norm_nonneg _)
    · exact le_of_mul_le_mul_right ((sq (E.energyNorm d)).symm ▸ hsq_fin)
        (lt_of_le_of_ne (E.energyNorm_nonneg _) (Ne.symm hd0))
  refine hbound.trans ?_
  calc cLoc * Real.sqrt M_ov * cPF * ‖WithLp.toLp 2 c‖
      ≤ cLoc * Real.sqrt M_ov * cPF *
          (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) :=
        mul_le_mul_of_nonneg_left hc_norm
          (mul_nonneg (mul_nonneg hcLoc (Real.sqrt_nonneg _)) hcPF)
    _ = ((Real.sqrt (N_E : ℝ) * Real.sqrt M_ov * (1 + Metric.diam E.domSet / π)) /
          Real.sqrt E.alpha) * ζ * σ *
          (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) := by
        dsimp [cLoc, cPF]; ring

private lemma energyNorm_ideal_sub_counterpart_le {n : ℕ}
    (E : EllipticCoefficient n) {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    (g : I → Lp ℝ 2 (volume.restrict E.domSet))
    (φhat : I → W1p0 volume E.domain 2) (hφhat : ∀ i : I, (φhat i : W1p volume E.domain 2) ∈ Vh)
    (Ω_i : I → Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hΩ : ∀ i : I, Ω_i i ≤ E.domain)
    {N_E : ℕ} {M_ov : ℝ} (hM_ov : 0 ≤ M_ov)
    (hoverlap : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ i : I,
        (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    {ζ σ : ℝ} (hζ : 0 ≤ ζ) (hσ : 0 ≤ σ)
    (hconorm : ∀ i : I, ∀ w : W1p volume E.domain 2, w ∈ Vh →
      |E.energyForm ((E.galerkinSolOp Vh hVh hVh_cl (g i)).1 -
          (φhat i : W1p volume E.domain 2)) w| ≤
        (Real.sqrt (N_E : ℝ) * ζ * σ) * ‖W1p.restrictL (hΩ i) w‖)
    {c : I → ℝ} {f : Lp ℝ 2 (volume.restrict E.domSet)}
    (hc_norm : ‖WithLp.toLp 2 c‖ ≤
      ‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) :
    let utilde : W1p volume E.domain 2 := (E.galerkinSolOp Vh hVh hVh_cl (∑ i : I, c i • g i)).1
    let what : W1p volume E.domain 2 := ∑ i : I, c i • (φhat i : W1p volume E.domain 2)
    E.energyNorm (utilde - what) ≤
      ((Real.sqrt (N_E : ℝ) * Real.sqrt M_ov * (1 + Metric.diam E.domSet / π)) /
        Real.sqrt E.alpha) * ζ * σ *
        (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) := by
  intro utilde what
  have hd_mem : utilde - what ∈ Vh := Vh.sub_mem (E.galerkinSolOp Vh hVh hVh_cl _).2
    (Vh.sum_mem fun i _ ↦ Vh.smul_mem (c i) (hφhat i))
  have hutilde_eq : utilde = ∑ i : I, c i • (E.galerkinSolOp Vh hVh hVh_cl (g i)).1 := by
    have hgal_sum : E.galerkinSolOp Vh hVh hVh_cl (∑ i : I, c i • g i) =
        ∑ i : I, c i • E.galerkinSolOp Vh hVh hVh_cl (g i) := by
      refine (E.galerkinSolOp_sum Vh hVh hVh_cl Finset.univ (fun i ↦ c i • g i)).trans ?_
      exact Finset.sum_congr rfl fun i _ ↦ E.galerkinSolOp_smul Vh hVh hVh_cl (c i) (g i)
    exact (congrArg Subtype.val hgal_sum).trans
      (Submodule.coe_sum Vh (fun i ↦ c i • E.galerkinSolOp Vh hVh hVh_cl (g i)) Finset.univ)
  have hd_sum : utilde - what = ∑ i : I, c i •
      ((E.galerkinSolOp Vh hVh hVh_cl (g i)).1 - (φhat i : W1p volume E.domain 2)) := by
    calc utilde - what
        = (∑ i : I, c i • (E.galerkinSolOp Vh hVh hVh_cl (g i)).1) -
            (∑ i : I, c i • (φhat i : W1p volume E.domain 2)) :=
          congrArg (· - what) hutilde_eq
      _ = ∑ i : I, (c i • (E.galerkinSolOp Vh hVh hVh_cl (g i)).1 -
            c i • (φhat i : W1p volume E.domain 2)) :=
          (Finset.sum_sub_distrib (s := Finset.univ)
            (fun i : I ↦ c i • (E.galerkinSolOp Vh hVh hVh_cl (g i)).1)
            (fun i : I ↦ c i • (φhat i : W1p volume E.domain 2))).symm
      _ = ∑ i : I, c i • ((E.galerkinSolOp Vh hVh hVh_cl (g i)).1 -
            (φhat i : W1p volume E.domain 2)) :=
          Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  exact energyNorm_ideal_sub_counterpart_aux E Vh hVh hVh_cl g φhat Ω_i hΩ hM_ov hoverlap hζ hσ
    hconorm hc_norm (utilde - what) hd_mem hd_sum

private lemma gram_coeff_norm_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {g : I → V} (hg : LinearIndependent ℝ g) (c : I → ℝ) (f : V)
    (horth : ⟪f - ∑ i : I, c i • g i, ∑ i : I, c i • g i⟫_ℝ = 0) :
    ‖WithLp.toLp 2 c‖ ≤ ‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue := by
  have hpd : (gramMatrix g).PosDef := gramMatrix_posDef_of_linearIndependent hg
  have hpos : 0 < (gramMatrix_isHermitian g).minEigenvalue := hpd.minEigenvalue_pos
  have hriesz : (gramMatrix_isHermitian g).minEigenvalue * ‖WithLp.toLp 2 c‖ ^ 2 ≤
      ‖∑ i : I, c i • g i‖ ^ 2 := by
    have h1 := (riesz_basis_inequality g).2.2.1 c
    have h2 : ∑ i : I, c i ^ 2 = ‖WithLp.toLp 2 c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    rw [h2] at h1
    exact h1.1
  have hproj_norm : ‖∑ i : I, c i • g i‖ ≤ ‖f‖ := by
    have heq : f = (f - ∑ i : I, c i • g i) + ∑ i : I, c i • g i := by abel
    have hpyth : ‖f‖ ^ 2 = ‖f - ∑ i : I, c i • g i‖ ^ 2 + ‖∑ i : I, c i • g i‖ ^ 2 := by
      have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (f - ∑ i : I, c i • g i) (∑ i : I, c i • g i) horth
      rw [← heq] at h1
      simpa [sq] using h1
    have hsq : ‖∑ i : I, c i • g i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      linarith [sq_nonneg ‖f - ∑ i : I, c i • g i‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hsq_le : ‖WithLp.toLp 2 c‖ ^ 2 ≤
      (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hpos.le, le_div_iff₀' hpos]
    exact hriesz.trans (pow_le_pow_left₀ (norm_nonneg _) hproj_norm 2)
  exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp hsq_le

/-- **Theorem 4.3 (`S-hat-Error-Estimate`, Eq. `4.3`, repairing `Eq. 4.6`, `.tex:729–730`)**:
energy-norm error of the Stage-1 compressed solution operator $\hat{\mathcal{S}} f$:
$$\|\mathcal{A}^{-1} f - \hat{\mathcal{S}} f\|_a \le
  \|\mathcal{A}^{-1} f - \mathcal{A}_h^{-1} f\|_a +
  \frac{H_L}{\pi \sqrt{\alpha}} \|f - \Pi_{H_L} f\|_{L^2(\Omega)} +
  \frac{\sqrt{N_E M_{\mathrm{ov}}}(1 + \mathrm{diam}(\Omega)/\pi)}{\sqrt{\alpha}} \zeta \sigma
  \frac{\|f\|_{L^2(\Omega)}}{\sqrt{\lambda_{\min}(\mathbf{G})}},$$
using the pre-Poincaré $H^1(\Omega_i)$ conormal bound `hconorm`, multi-level patch overlap
multiplicity $M_{\mathrm{ov}}$, and a single global $H^1_0(\Omega)$ Poincaré–Friedrichs estimate on
$\tilde u - \hat w \in V_h$ (repairing the invalid interior-patch Poincaré and single-level
overlap steps in `Eq. 4.6` at `.tex:729–730`). -/
theorem stage1Op_error_le {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (g : I → Lp ℝ 2 (volume.restrict E.domSet)) (hg_lin : LinearIndependent ℝ g)
    (hg_span : (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).piecewiseConstSpace ≤
      Submodule.span ℝ (Set.range g))
    (φhat : I → W1p0 volume E.domain 2) (hφhat : LinearIndependent ℝ φhat)
    (hφhat_mem : ∀ i : I, (φhat i : W1p volume E.domain 2) ∈ Vh)
    (Ω_i : I → Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hΩ : ∀ i : I, Ω_i i ≤ E.domain)
    {N_E : ℕ} {M_ov : ℝ} (hM_ov : 0 ≤ M_ov)
    (hoverlap : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ i : I,
        (Ω_i i : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    {ζ σ : ℝ} (hζ : 0 ≤ ζ) (hσ : 0 ≤ σ)
    (hconorm : ∀ i : I, ∀ w : W1p volume E.domain 2, w ∈ Vh →
      |E.energyForm ((E.galerkinSolOp Vh hVh hVh_cl (g i)).1 -
          (φhat i : W1p volume E.domain 2)) w| ≤
        (Real.sqrt (N_E : ℝ) * ζ * σ) * ‖W1p.restrictL (hΩ i) w‖)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (stage1Op E φhat f : W1p volume E.domain 2)) ≤
      E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (E.galerkinSolOp Vh hVh hVh_cl f).1) +
      (ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / (π * Real.sqrt E.alpha)) *
        ‖f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f‖ +
      ((Real.sqrt (N_E : ℝ) * Real.sqrt M_ov * (1 + Metric.diam E.domSet / π)) /
        Real.sqrt E.alpha) * ζ * σ *
        (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) := by
  let ML := ℋ.mesh ⟨L, Nat.lt_succ_self L⟩
  let Vhat := Submodule.span ℝ (Set.range fun i : I ↦ (φhat i).1)
  have hVhat_le_w1p0 : Vhat ≤ W1p0 volume E.domain 2 := span_basis_le_w1p0 φhat
  have hVhat_cl : IsClosed (Vhat : Set (W1p volume E.domain 2)) := isClosed_span_basis φhat
  have hmem_span : ML.l2Proj f ∈ Submodule.span ℝ (Set.range g) :=
    hg_span (ML.l2Proj_mem_piecewiseConstSpace f)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem_span
  have hML_eq : ∑ i : I, c i • g i = ML.l2Proj f := hc
  let what : W1p0 volume E.domain 2 := reconstruct φhat c
  have hwhat_Vhat : (what : W1p volume E.domain 2) ∈ Vhat := by
    rw [reconstruct_coe]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hstage1_eq : (stage1Op E φhat f : W1p volume E.domain 2) =
      (E.galerkinSolOp Vhat hVhat_le_w1p0 hVhat_cl f).1 :=
    stage1Op_eq_galerkinSolOp E hφhat hVhat_le_w1p0 hVhat_cl f
  have hcea_gal :
      E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
          (E.galerkinSolOp Vhat hVhat_le_w1p0 hVhat_cl f).1) ≤
        E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
          (what : W1p volume E.domain 2)) :=
    E.cea_energyNorm_le Vhat hVhat_le_w1p0 hVhat_cl f (w := (what : W1p volume E.domain 2))
      hwhat_Vhat
  have hcea :
      E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
          (stage1Op E φhat f : W1p volume E.domain 2)) ≤
        E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
          (what : W1p volume E.domain 2)) :=
    le_of_eq_of_le
      (congrArg (fun x ↦ E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) :
        W1p volume E.domain 2) - x)) hstage1_eq)
      hcea_gal
  let uh : W1p volume E.domain 2 := (E.galerkinSolOp Vh hVh hVh_cl f).1
  let utilde : W1p volume E.domain 2 := (E.galerkinSolOp Vh hVh hVh_cl (ML.l2Proj f)).1
  have htri :
      E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
          (what : W1p volume E.domain 2)) ≤
        E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) - uh) +
        E.energyNorm (uh - utilde) +
        E.energyNorm (utilde - (what : W1p volume E.domain 2)) := by
    have hsplit : ((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
          (what : W1p volume E.domain 2) =
        ((((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) - uh) + (uh - utilde)) +
          (utilde - (what : W1p volume E.domain 2)) := by abel
    exact le_of_eq_of_le (congrArg E.energyNorm hsplit)
      ((E.energyNorm_add_le _ _).trans (add_le_add (E.energyNorm_add_le _ _) le_rfl))
  have h2 : E.energyNorm (uh - utilde) ≤
      (ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / (π * Real.sqrt E.alpha)) *
        ‖f - ML.l2Proj f‖ :=
    energyNorm_fineSolOp_sub_l2Proj_le E ℋ Vh hVh hVh_cl f
  have horth_f : ⟪f - ∑ i : I, c i • g i, ∑ i : I, c i • g i⟫_ℝ = 0 := by
    exact (congrArg (fun x ↦ ⟪f - x, x⟫_ℝ) hML_eq).trans
      (ML.inner_sub_l2Proj_eq_zero_of_mem f (ML.l2Proj_mem_piecewiseConstSpace f))
  have hc_norm : ‖WithLp.toLp 2 c‖ ≤
      ‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue :=
    gram_coeff_norm_le hg_lin c f horth_f
  have h3_aux := energyNorm_ideal_sub_counterpart_le E Vh hVh hVh_cl g φhat hφhat_mem Ω_i hΩ
    hM_ov hoverlap hζ hσ hconorm hc_norm
  have h3 : E.energyNorm (utilde - (what : W1p volume E.domain 2)) ≤
      ((Real.sqrt (N_E : ℝ) * Real.sqrt M_ov * (1 + Metric.diam E.domSet / π)) /
        Real.sqrt E.alpha) * ζ * σ *
        (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) := by
    have hutilde_rw : utilde = (E.galerkinSolOp Vh hVh hVh_cl (∑ i : I, c i • g i)).1 :=
      congrArg (fun x ↦ (E.galerkinSolOp Vh hVh hVh_cl x).1) hML_eq.symm
    have hwhat_rw : (what : W1p volume E.domain 2) =
        ∑ i : I, c i • (φhat i : W1p volume E.domain 2) :=
      reconstruct_coe φhat c
    exact (congrArg₂ (fun a b ↦ E.energyNorm (a - b)) hutilde_rw hwhat_rw).trans_le h3_aux
  exact hcea.trans (htri.trans (add_le_add (add_le_add le_rfl h2) h3))

/-- Global $L^2(\Omega)$ companion $g_{\ell,i} = \sum_{T \in S_{\mathrm{eff}}}
\hat{d}_T^{(\ell,i)} g^{\mathrm{glob}}_{\ell,T}$ paired with an HSLOD basis function
$\hat{\varphi}_{\ell,i}$. -/
noncomputable def hslodCompanion {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin (L + 1))
    (θ : ℋ.Idx ℓ → W1p0 volume E.domain 2) (T₀ : ℋ.Idx ℓ) (S : Finset (ℋ.Idx ℓ))
    (d : ℋ.Idx ℓ → ℝ) (g_slod : ℋ.Idx ℓ → Lp ℝ 2 (volume.restrict E.domSet)) :
    Lp ℝ 2 (volume.restrict E.domSet) :=
  ∑ T ∈ hslodSupport ℋ ℓ T₀ S, hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • g_slod T

theorem hslodCompanion_def {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin (L + 1))
    (θ : ℋ.Idx ℓ → W1p0 volume E.domain 2) (T₀ : ℋ.Idx ℓ) (S : Finset (ℋ.Idx ℓ))
    (d : ℋ.Idx ℓ → ℝ) (g_slod : ℋ.Idx ℓ → Lp ℝ 2 (volume.restrict E.domSet)) :
    hslodCompanion E ℋ ℓ θ T₀ S d g_slod =
      ∑ T ∈ hslodSupport ℋ ℓ T₀ S, hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • g_slod T := by rfl

/-- Linearity identity equating `hslodGlobalCounterpart` (`HSLODBasis.lean`) to the fine Galerkin
solution $\mathcal{A}_h^{-1} g_{\ell,i}$ of `hslodCompanion`. -/
theorem hslodGlobalCounterpart_eq_galerkinSolOp {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin (L + 1))
    (θ : ℋ.Idx ℓ → W1p0 volume E.domain 2) (T₀ : ℋ.Idx ℓ) (S : Finset (ℋ.Idx ℓ))
    (d : ℋ.Idx ℓ → ℝ)
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    (θ_glob : ℋ.Idx ℓ → W1p0 volume E.domain 2)
    (g_slod : ℋ.Idx ℓ → Lp ℝ 2 (volume.restrict E.domSet))
    (hglob : ∀ T ∈ hslodSupport ℋ ℓ T₀ S,
      (θ_glob T : W1p volume E.domain 2) = (E.galerkinSolOp Vh hVh hVh_cl (g_slod T)).1) :
    (hslodGlobalCounterpart E ℋ ℓ θ T₀ S d θ_glob : W1p volume E.domain 2) =
      (E.galerkinSolOp Vh hVh hVh_cl (hslodCompanion E ℋ ℓ θ T₀ S d g_slod)).1 := by
  have hgal :
      E.galerkinSolOp Vh hVh hVh_cl (hslodCompanion E ℋ ℓ θ T₀ S d g_slod) =
        ∑ T ∈ hslodSupport ℋ ℓ T₀ S,
          hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • E.galerkinSolOp Vh hVh hVh_cl (g_slod T) :=
    (congrArg (E.galerkinSolOp Vh hVh hVh_cl) (hslodCompanion_def E ℋ ℓ θ T₀ S d g_slod)).trans
      ((E.galerkinSolOp_sum Vh hVh hVh_cl (hslodSupport ℋ ℓ T₀ S)
        (fun T ↦ hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • g_slod T)).trans
        (Finset.sum_congr rfl fun T _ ↦
          E.galerkinSolOp_smul Vh hVh hVh_cl
            (hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T) (g_slod T)))
  exact (hslodGlobalCounterpart_coe E ℋ ℓ θ T₀ S d θ_glob).trans <|
    (Finset.sum_congr rfl fun T hT ↦ congrArg
      (hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • ·) (hglob T hT)).trans <|
    (Finset.sum_congr rfl fun T _ ↦
      (SetLike.val_smul Vh (hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T)
        (E.galerkinSolOp Vh hVh hVh_cl (g_slod T))).symm).trans <|
    ((Submodule.coe_sum Vh (fun T ↦
        hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • E.galerkinSolOp Vh hVh hVh_cl (g_slod T))
      (hslodSupport ℋ ℓ T₀ S)).symm.trans (congrArg Subtype.val hgal.symm))

private lemma slodNormalized_mem_of_hext {n : ℕ} {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : EllipticCoefficient n) (M : CartesianMesh E.domain H ι) (S : Finset ι)
    (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))
    (Vh : Submodule ℝ (W1p volume E.domain 2))
    (hext : ∀ u (hu : u ∈ localZeroSpace Vtilde),
      ((E.extendW1p0 (M.patchDomain_le_dom S)
        ⟨u, localZeroSpace_le_right Vtilde hu⟩ :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) ∈ Vh)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2) ∈ Vh := by
  let hST := M.patchDomain_le_dom S
  let compT := slodCompanion E M S Vtilde hclosed T c
  have hθ_eq : (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2) =
      ((E.extendW1p0 hST (E.localSolW1p0 hST Vtilde hclosed compT) :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) :=
    congrArg Subtype.val (extendW1p0_localSolW1p0_slodCompanion E M S Vtilde hclosed T c).symm
  have hloc_eq : E.localSolW1p0 hST Vtilde hclosed compT =
      ⟨(E.localSolOp hST Vtilde hclosed compT).1,
        localZeroSpace_le_right Vtilde (E.localSolOp hST Vtilde hclosed compT).2⟩ :=
    Subtype.ext (E.coe_localSolW1p0 hST Vtilde hclosed compT)
  have hext_eq :
      ((E.extendW1p0 hST (E.localSolW1p0 hST Vtilde hclosed compT) :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) =
      ((E.extendW1p0 hST ⟨(E.localSolOp hST Vtilde hclosed compT).1,
        localZeroSpace_le_right Vtilde (E.localSolOp hST Vtilde hclosed compT).2⟩ :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) :=
    congrArg (fun u : W1p0 volume (M.patchDomain S) 2 ↦
      ((E.extendW1p0 hST u : W1p0 volume E.domain 2) : W1p volume E.domain 2)) hloc_eq
  exact (hθ_eq.trans hext_eq).symm ▸
    hext (E.localSolOp hST Vtilde hclosed compT).1
      (E.localSolOp hST Vtilde hclosed compT).2

private lemma abs_energyForm_slodGlobalCounterpart_sub_le {n : ℕ} {H : ℝ} {ι : Type}
    [Fintype ι] [DecidableEq ι] (E : EllipticCoefficient n) (M : CartesianMesh E.domain H ι)
    (S : Finset ι) (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    (hrest : ∀ v ∈ Vh, W1p.restrictL (M.patchDomain_le_dom S) v ∈ Vtilde)
    (Ω₀ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hΩ₀ : Ω₀ ≤ E.domain)
    (hsub : M.patchDomain S ≤ Ω₀)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ)
    {w : W1p volume E.domain 2} (hw : w ∈ Vh) :
    |E.energyForm
        ((slodGlobalCounterpart E M S Vtilde hclosed Vh hVh hVh_cl T c :
            W1p volume E.domain 2) -
          (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2)) w| ≤
      ‖E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed
          (slodCompanion E M S Vtilde hclosed T c)‖ *
        ‖W1p.restrictL hΩ₀ w‖ := by
  let hST := M.patchDomain_le_dom S
  let compT := slodCompanion E M S Vtilde hclosed T c
  have hθ_eq : (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2) =
      ((E.extendW1p0 hST (E.localSolW1p0 hST Vtilde hclosed compT) :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) :=
    congrArg Subtype.val (extendW1p0_localSolW1p0_slodCompanion E M S Vtilde hclosed T c).symm
  have hglob_eq : (slodGlobalCounterpart E M S Vtilde hclosed Vh hVh hVh_cl T c :
      W1p volume E.domain 2) = (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hST compT)).1 :=
    slodGlobalCounterpart_coe E M S Vtilde hclosed Vh hVh hVh_cl T c
  have hdiff :
      (slodGlobalCounterpart E M S Vtilde hclosed Vh hVh hVh_cl T c : W1p volume E.domain 2) -
        (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2) =
      -(((E.extendW1p0 hST (E.localSolW1p0 hST Vtilde hclosed compT) :
          W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hST compT)).1) :=
    (congrArg₂ (· - ·) hglob_eq hθ_eq).trans (neg_sub _ _).symm
  have habs_eq :
      |E.energyForm
          ((slodGlobalCounterpart E M S Vtilde hclosed Vh hVh hVh_cl T c :
              W1p volume E.domain 2) -
            (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2)) w| =
        |E.energyForm
          (((E.extendW1p0 hST (E.localSolW1p0 hST Vtilde hclosed compT) :
              W1p0 volume E.domain 2) : W1p volume E.domain 2) -
            (E.galerkinSolOp Vh hVh hVh_cl (E.extendL2 hST compT)).1) w| :=
    (congrArg (fun u ↦ |E.energyForm u w|) hdiff).trans
      ((congrArg abs (E.energyForm_neg_left _ w)).trans (abs_neg _))
  have hloc := abs_energyForm_localization_error_le E hST Vh hVh hVh_cl Vtilde hclosed hrest
    compT hw
  have hres_le : ‖W1p.restrictL hST w‖ ≤ ‖W1p.restrictL hΩ₀ w‖ :=
    (congrArg norm (W1p.restrictL_restrictL hΩ₀ hsub w).symm).le.trans
      (W1p.norm_restrictL_le hsub (W1p.restrictL hΩ₀ w))
  exact habs_eq.le.trans (hloc.trans (mul_le_mul_of_nonneg_left hres_le
    (ContinuousLinearMap.opNorm_nonneg _)))

private lemma sum_abs_hslodNormalizedCoeff_le {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin (L + 1))
    (θ : ℋ.Idx ℓ → W1p0 volume E.domain 2) (T₀ : ℋ.Idx ℓ) (S : Finset (ℋ.Idx ℓ))
    (d : ℋ.Idx ℓ → ℝ) :
    ∑ T ∈ hslodSupport ℋ ℓ T₀ S, |hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T| ≤
      Real.sqrt ((hslodSupport ℋ ℓ T₀ S).card : ℝ) *
        ‖WithLp.toLp 2 (fun T : hslodSupport ℋ ℓ T₀ S ↦
          hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T.1)‖ := by
  let S_eff := hslodSupport ℋ ℓ T₀ S
  let dhat := hslodNormalizedCoeff E ℋ ℓ θ T₀ S d
  have hcs : (∑ T ∈ S_eff, |dhat T|) ^ 2 ≤ (S_eff.card : ℝ) * ∑ T ∈ S_eff, |dhat T| ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S_eff (fun _ ↦ (1 : ℝ)) (fun T ↦ |dhat T|)
  have hnorm_sq : ‖WithLp.toLp 2 (fun T : S_eff ↦ dhat T.1)‖ ^ 2 = ∑ T ∈ S_eff, |dhat T| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs]
    exact Finset.sum_coe_sort S_eff (fun T ↦ |dhat T| ^ 2)
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    (hcs.trans_eq (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hnorm_sq]))

private lemma hslod_energyForm_diff_le_of_local {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin (L + 1))
    (θ θ_glob : ℋ.Idx ℓ → W1p0 volume E.domain 2)
    (T₀ : ℋ.Idx ℓ) (S : Finset (ℋ.Idx ℓ)) (d : ℋ.Idx ℓ → ℝ)
    (Ω₀ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hΩ₀ : Ω₀ ≤ E.domain)
    {N_E : ℕ} {ζ σ : ℝ} (hσ : 0 ≤ σ)
    (hcard : (hslodSupport ℋ ℓ T₀ S).card ≤ N_E)
    (hcoeff : ‖WithLp.toLp 2 (fun T : hslodSupport ℋ ℓ T₀ S ↦
      hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T.1)‖ ≤ ζ)
    {w : W1p volume E.domain 2}
    (hloc : ∀ T ∈ hslodSupport ℋ ℓ T₀ S,
      |E.energyForm ((θ_glob T : W1p volume E.domain 2) - (θ T : W1p volume E.domain 2)) w| ≤
        σ * ‖W1p.restrictL hΩ₀ w‖) :
    |E.energyForm ((hslodGlobalCounterpart E ℋ ℓ θ T₀ S d θ_glob : W1p volume E.domain 2) -
        (hslodNormalized E ℋ ℓ θ T₀ S d : W1p volume E.domain 2)) w| ≤
      (Real.sqrt (N_E : ℝ) * ζ * σ) * ‖W1p.restrictL hΩ₀ w‖ := by
  let S_eff := hslodSupport ℋ ℓ T₀ S
  let dhat := hslodNormalizedCoeff E ℋ ℓ θ T₀ S d
  have hform_eq :
      E.energyForm ((hslodGlobalCounterpart E ℋ ℓ θ T₀ S d θ_glob : W1p volume E.domain 2) -
          (hslodNormalized E ℋ ℓ θ T₀ S d : W1p volume E.domain 2)) w =
        ∑ T ∈ S_eff, dhat T *
          E.energyForm ((θ_glob T : W1p volume E.domain 2) - (θ T : W1p volume E.domain 2)) w := by
    rw [hslodGlobalCounterpart_coe_sub_hslodNormalized_coe, E.energyForm_sum_left]
    exact Finset.sum_congr rfl fun T _ ↦ E.energyForm_smul_left _ _ _
  have hcs_coeff : ∑ T ∈ S_eff, |dhat T| ≤ Real.sqrt (N_E : ℝ) * ζ :=
    (sum_abs_hslodNormalizedCoeff_le E ℋ ℓ θ T₀ S d).trans
      (mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr hcard)) hcoeff
        (norm_nonneg _) (Real.sqrt_nonneg _))
  calc |E.energyForm ((hslodGlobalCounterpart E ℋ ℓ θ T₀ S d θ_glob : W1p volume E.domain 2) -
          (hslodNormalized E ℋ ℓ θ T₀ S d : W1p volume E.domain 2)) w|
      = |∑ T ∈ S_eff, dhat T *
          E.energyForm ((θ_glob T : W1p volume E.domain 2) -
            (θ T : W1p volume E.domain 2)) w| := congrArg abs hform_eq
    _ ≤ ∑ T ∈ S_eff, |dhat T| *
          |E.energyForm ((θ_glob T : W1p volume E.domain 2) -
            (θ T : W1p volume E.domain 2)) w| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun T _ ↦ abs_mul _ _)
    _ ≤ ∑ T ∈ S_eff, |dhat T| * (σ * ‖W1p.restrictL hΩ₀ w‖) :=
        Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_left (hloc T hT) (abs_nonneg _)
    _ = (∑ T ∈ S_eff, |dhat T|) * (σ * ‖W1p.restrictL hΩ₀ w‖) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.sqrt (N_E : ℝ) * ζ) * (σ * ‖W1p.restrictL hΩ₀ w‖) :=
        mul_le_mul_of_nonneg_right hcs_coeff (mul_nonneg hσ (norm_nonneg _))
    _ = (Real.sqrt (N_E : ℝ) * ζ * σ) * ‖W1p.restrictL hΩ₀ w‖ := by ring

/-- **Pre-Poincaré HSLOD localization pairing bound (bridging Lemma 2.2
`abs_energyForm_localization_error_le` and Lemma 3.5 `hslod_localization_error_le`)**: for any
HSLOD basis function $\hat{\varphi}_{\ell,i}$ with companion $g_{\ell,i} = \mathrm{hslodCompanion}$
and supporting patch $\Omega_{\ell,i}$ containing the constituent SLOD patches
$\widetilde{\omega}_T$, every $w \in V_h$ satisfies
$$|a(\mathcal{A}_h^{-1} g_{\ell,i} - \hat{\varphi}_{\ell,i}, w)| \le
  \sqrt{N_E}\,\zeta \sigma \,\|w|_{\Omega_{\ell,i}}\|_{H^1(\Omega_{\ell,i})}.$$ -/
theorem hslod_energyForm_localization_error_le {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    (slodPatch : ∀ ℓ : Fin (L + 1), ℋ.Idx ℓ → Finset (ℋ.Idx ℓ)) (hmem : ∀ ℓ T, T ∈ slodPatch ℓ T)
    (Vtilde : ∀ ℓ (T : ℋ.Idx ℓ),
      Submodule ℝ (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2))
    (hclosed : ∀ ℓ (T : ℋ.Idx ℓ),
      IsClosed (Vtilde ℓ T : Set (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2)))
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    (c : ∀ ℓ (T : ℋ.Idx ℓ),
      {K : {K : ℋ.Idx ℓ // K ∈ slodPatch ℓ T} // K ≠ ⟨T, hmem ℓ T⟩} → ℝ)
    (T₀ : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ)
    (S : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → Finset (ℋ.Idx ℓ))
    (d : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ → ℝ)
    (Ω_i : (Σ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ)) →
      Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : ∀ p, Ω_i p ≤ E.domain)
    (hpatch_sub : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        (ℋ.mesh ℓ).patchDomain (slodPatch ℓ T) ≤ Ω_i ⟨ℓ, i⟩)
    (hrest : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        ∀ v ∈ Vh, W1p.restrictL ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T)) v ∈ Vtilde ℓ T)
    {N_E : ℕ} {ζ σ : ℝ} (hσ : 0 ≤ σ)
    (hcard : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      (hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i)).card ≤ N_E)
    (hcoeff : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ‖WithLp.toLp 2 (fun T : hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i) ↦
        hslodNormalizedCoeff E ℋ ℓ (fun T ↦ slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T)
          (Vtilde ℓ T) (hclosed ℓ T) ⟨T, hmem ℓ T⟩ (c ℓ T)) (T₀ ℓ i) (S ℓ i) (d ℓ i) T.1)‖ ≤
        ζ)
    (hconorm : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        let _instS : SeminormedAddCommGroup
            (TraceSpace ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) (Vtilde ℓ T)) :=
          inferInstance
        let _instN : NormedSpace ℝ
            (TraceSpace ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) (Vtilde ℓ T)) :=
          inferInstance
        ‖E.conormalFunctional ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T))
          (Vtilde ℓ T) (hclosed ℓ T)
          (slodCompanion E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
            ⟨T, hmem ℓ T⟩ (c ℓ T))‖ ≤ σ)
    (ℓ : Fin (L + 1)) (i : Fin (ℋ.levelBasisCount ℓ))
    {w : W1p volume E.domain 2} (hw : w ∈ Vh) :
    let θ : ℋ.Idx ℓ → W1p0 volume E.domain 2 := fun T ↦
      slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
        ⟨T, hmem ℓ T⟩ (c ℓ T)
    let g_slod : ℋ.Idx ℓ → Lp ℝ 2 (volume.restrict E.domSet) := fun T ↦
      E.extendL2 ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T))
        (slodCompanion E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
          ⟨T, hmem ℓ T⟩ (c ℓ T))
    |E.energyForm
        ((E.galerkinSolOp Vh hVh hVh_cl
            (hslodCompanion E ℋ ℓ θ (T₀ ℓ i) (S ℓ i) (d ℓ i) g_slod)).1 -
          (hslodNormalized E ℋ ℓ θ (T₀ ℓ i) (S ℓ i) (d ℓ i) : W1p volume E.domain 2)) w| ≤
      (Real.sqrt (N_E : ℝ) * ζ * σ) * ‖W1p.restrictL (hΩ ⟨ℓ, i⟩) w‖ := by
  intro θ g_slod
  let θ_glob : ℋ.Idx ℓ → W1p0 volume E.domain 2 := fun T ↦
    slodGlobalCounterpart E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
      Vh hVh hVh_cl ⟨T, hmem ℓ T⟩ (c ℓ T)
  have hgal_eq := (hslodGlobalCounterpart_eq_galerkinSolOp E ℋ ℓ θ (T₀ ℓ i) (S ℓ i) (d ℓ i)
    Vh hVh hVh_cl θ_glob g_slod fun T _ ↦ slodGlobalCounterpart_coe E (ℋ.mesh ℓ) (slodPatch ℓ T)
      (Vtilde ℓ T) (hclosed ℓ T) Vh hVh hVh_cl ⟨T, hmem ℓ T⟩ (c ℓ T)).symm
  refine le_of_eq_of_le (congrArg (fun x ↦ |E.energyForm (x - _) w|) hgal_eq) ?_
  refine hslod_energyForm_diff_le_of_local E ℋ ℓ θ θ_glob (T₀ ℓ i) (S ℓ i) (d ℓ i)
    (Ω_i ⟨ℓ, i⟩) (hΩ ⟨ℓ, i⟩) hσ (hcard ℓ i) (hcoeff ℓ i) fun T hT ↦ ?_
  exact (abs_energyForm_slodGlobalCounterpart_sub_le E (ℋ.mesh ℓ) (slodPatch ℓ T)
    (Vtilde ℓ T) (hclosed ℓ T) Vh hVh hVh_cl (hrest ℓ i T hT) (Ω_i ⟨ℓ, i⟩) (hΩ ⟨ℓ, i⟩)
    (hpatch_sub ℓ i T hT) ⟨T, hmem ℓ T⟩ (c ℓ T) hw).trans
    (mul_le_mul_of_nonneg_right (hconorm ℓ i T hT) (norm_nonneg _))

/-- **Theorem 4.3 (`S-hat-Error-Estimate`, Eq. `4.3`) specialized to the concrete HSLOD basis**:
wires `hslodNormalized`, `hslodCompanion`, `hslodGlobalCounterpart_eq_galerkinSolOp`, and
`hslod_energyForm_localization_error_le` (`HSLODBasis.lean` + `Localization.lean`) directly into
`stage1Op_error_le`. -/
theorem hslod_stage1Op_error_le {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    [Nonempty (ℋ.Idx 0)]
    (slodPatch : ∀ ℓ : Fin (L + 1), ℋ.Idx ℓ → Finset (ℋ.Idx ℓ)) (hmem : ∀ ℓ T, T ∈ slodPatch ℓ T)
    (Vtilde : ∀ ℓ (T : ℋ.Idx ℓ),
      Submodule ℝ (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2))
    (hclosed : ∀ ℓ (T : ℋ.Idx ℓ),
      IsClosed (Vtilde ℓ T : Set (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2)))
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    (c : ∀ ℓ (T : ℋ.Idx ℓ),
      {K : {K : ℋ.Idx ℓ // K ∈ slodPatch ℓ T} // K ≠ ⟨T, hmem ℓ T⟩} → ℝ)
    (T₀ : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ)
    (S : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → Finset (ℋ.Idx ℓ))
    (d : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ → ℝ)
    (Ω_i : (Σ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ)) →
      Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : ∀ p, Ω_i p ≤ E.domain)
    (hpatch_sub : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        (ℋ.mesh ℓ).patchDomain (slodPatch ℓ T) ≤ Ω_i ⟨ℓ, i⟩)
    (hrest : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        ∀ v ∈ Vh, W1p.restrictL ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T)) v ∈ Vtilde ℓ T)
    (hext : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        ∀ u (hu : u ∈ localZeroSpace (Vtilde ℓ T)),
          ((E.extendW1p0 ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T))
            ⟨u, localZeroSpace_le_right (Vtilde ℓ T) hu⟩ :
            W1p0 volume E.domain 2) : W1p volume E.domain 2) ∈ Vh)
    {N_E : ℕ} {M_ov : ℝ} (hM_ov : 0 ≤ M_ov)
    (hoverlap : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ p : Σ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ),
        (Ω_i p : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    {ζ σ : ℝ} (hζ : 0 ≤ ζ) (hσ : 0 ≤ σ)
    (hcard : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      (hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i)).card ≤ N_E)
    (hcoeff : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ‖WithLp.toLp 2 (fun T : hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i) ↦
        hslodNormalizedCoeff E ℋ ℓ (fun T ↦ slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T)
          (Vtilde ℓ T) (hclosed ℓ T) ⟨T, hmem ℓ T⟩ (c ℓ T)) (T₀ ℓ i) (S ℓ i) (d ℓ i) T.1)‖ ≤
        ζ)
    (hconorm : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        let _instS : SeminormedAddCommGroup
            (TraceSpace ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) (Vtilde ℓ T)) :=
          inferInstance
        let _instN : NormedSpace ℝ
            (TraceSpace ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) (Vtilde ℓ T)) :=
          inferInstance
        ‖E.conormalFunctional ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T))
          (Vtilde ℓ T) (hclosed ℓ T)
          (slodCompanion E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
            ⟨T, hmem ℓ T⟩ (c ℓ T))‖ ≤ σ) :
    let _ : Nonempty (Σ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ)) :=
      ⟨⟨0, ⟨0, by rw [DyadicMeshHierarchy.levelBasisCount_zero]; exact Fintype.card_pos⟩⟩⟩
    let θ : ∀ ℓ : Fin (L + 1), ℋ.Idx ℓ → W1p0 volume E.domain 2 := fun ℓ T ↦
      slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
        ⟨T, hmem ℓ T⟩ (c ℓ T)
    let φhat : (Σ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ)) → W1p0 volume E.domain 2 :=
      fun p ↦ hslodNormalized E ℋ p.1 (θ p.1) (T₀ p.1 p.2) (S p.1 p.2) (d p.1 p.2)
    let g : (Σ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ)) →
        Lp ℝ 2 (volume.restrict E.domSet) :=
      fun p ↦ hslodCompanion E ℋ p.1 (θ p.1) (T₀ p.1 p.2) (S p.1 p.2) (d p.1 p.2)
        fun T ↦ E.extendL2 ((ℋ.mesh p.1).patchDomain_le_dom (slodPatch p.1 T))
          (slodCompanion E (ℋ.mesh p.1) (slodPatch p.1 T) (Vtilde p.1 T) (hclosed p.1 T)
            ⟨T, hmem p.1 T⟩ (c p.1 T))
    LinearIndependent ℝ g →
    (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).piecewiseConstSpace ≤ Submodule.span ℝ (Set.range g) →
    LinearIndependent ℝ φhat →
    ∀ f : Lp ℝ 2 (volume.restrict E.domSet),
    E.energyNorm ((E.solOp f : W1p volume E.domain 2) -
        (stage1Op E φhat f : W1p volume E.domain 2)) ≤
      E.energyNorm ((E.solOp f : W1p volume E.domain 2) -
          (E.galerkinSolOp Vh hVh hVh_cl f).1) +
        (ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / (π * Real.sqrt E.alpha)) *
          ‖f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f‖ +
        ((Real.sqrt (N_E : ℝ) * Real.sqrt M_ov * (1 + Metric.diam E.domSet / π)) /
          Real.sqrt E.alpha) *
          ζ * σ * (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) := by
  intro _ θ φhat g hg_lin hg_span hφhat f
  have hφhat_mem : ∀ p : Σ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ),
      (φhat p : W1p volume E.domain 2) ∈ Vh := by
    rintro ⟨ℓ, i⟩
    dsimp [φhat]
    rw [hslodNormalized_coe_eq_sum]
    exact Vh.sum_mem fun T hT ↦ Vh.smul_mem _ (slodNormalized_mem_of_hext E (ℋ.mesh ℓ)
      (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T) Vh (hext ℓ i T hT) ⟨T, hmem ℓ T⟩ (c ℓ T))
  have hconorm_global : ∀ p : Σ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ),
      ∀ w : W1p volume E.domain 2, w ∈ Vh →
      |E.energyForm ((E.galerkinSolOp Vh hVh hVh_cl (g p)).1 -
          (φhat p : W1p volume E.domain 2)) w| ≤
        (Real.sqrt (N_E : ℝ) * ζ * σ) * ‖W1p.restrictL (hΩ p) w‖ := fun ⟨ℓ, i⟩ _ hw ↦
    hslod_energyForm_localization_error_le E ℋ slodPatch hmem Vtilde hclosed Vh hVh hVh_cl c
      T₀ S d Ω_i hΩ hpatch_sub hrest hσ hcard hcoeff hconorm ℓ i hw
  exact stage1Op_error_le E ℋ Vh hVh hVh_cl g hg_lin hg_span φhat hφhat hφhat_mem Ω_i hΩ
    hM_ov hoverlap hζ hσ hconorm_global f

/-- **Theorem 4.11 (`Overall-Error-Estimate`, Eq. `4.19`, repairing `.tex:729–730`)**:
complete four-stage energy-norm error estimate combining repaired Stage 1 (`stage1Op_error_le`, with
pre-Poincaré $H^1(\Omega_p)$ conormal bound and single global $H^1_0(\Omega)$ Poincaré step),
Stage 2 (`energyNorm_stage1Op_sub_stage2Op_le`, Theorem 4.6), Stage 3
(`energyNorm_stage2Op_sub_stage3Op_le`, Theorem 4.9), and repaired Stage 4
(`energyNorm_stage3Op_sub_stage4Op_le`, Theorem 4.10) with sharp multi-level overlap multiplicity
$M_{\mathrm{ov}}$ and discarded-entry factor $N_\epsilon^{\mathrm{disc}}$. -/
theorem overall_compression_error_le {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {κ : B → Type*} [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)] [∀ ℓ, Nonempty (κ ℓ)]
    (g : (Σ ℓ : B, κ ℓ) → Lp ℝ 2 (volume.restrict E.domSet)) (hg_lin : LinearIndependent ℝ g)
    (hg_span : (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).piecewiseConstSpace ≤
      Submodule.span ℝ (Set.range g))
    (φhat : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2) (hφhat : LinearIndependent ℝ φhat)
    (hφhat_mem : ∀ p : Σ ℓ : B, κ ℓ, (φhat p : W1p volume E.domain 2) ∈ Vh)
    (hnorm : ∀ p : Σ ℓ : B, κ ℓ, E.energyNorm (φhat p : W1p volume E.domain 2) = 1)
    (Ω_p : (Σ ℓ : B, κ ℓ) → Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : ∀ p : Σ ℓ : B, κ ℓ, Ω_p p ≤ E.domain)
    (hsupp : ∀ p : Σ ℓ : B, κ ℓ, ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        W1p.value (φhat p : W1p volume E.domain 2) x = 0)
    {N_E : ℕ} {M_ov : ℝ} (hM_ov : 0 ≤ M_ov)
    (hoverlap_multi : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ p : Σ ℓ : B, κ ℓ,
        (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    {ζ σ : ℝ} (hζ : 0 ≤ ζ) (hσ : 0 ≤ σ)
    (hconorm : ∀ p : Σ ℓ : B, κ ℓ, ∀ w : W1p volume E.domain 2, w ∈ Vh →
      |E.energyForm ((E.galerkinSolOp Vh hVh hVh_cl (g p)).1 -
          (φhat p : W1p volume E.domain 2)) w| ≤
        (Real.sqrt (N_E : ℝ) * ζ * σ) * ‖W1p.restrictL (hΩ p) w‖)
    {S_k : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} {δ_CG : ℝ}
    (hSk : ‖(blockDiagMatrix (stiffnessMatrix E φhat))⁻¹ - S_k‖ ≤ δ_CG)
    {ε : ℝ} (hε : 0 ≤ ε)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    let _ : Nonempty (Σ ℓ : B, κ ℓ) :=
      ⟨⟨Classical.arbitrary B, Classical.arbitrary (κ _)⟩⟩
    let hA : (stiffnessMatrix E φhat).PosDef := stiffnessMatrix_posDef_of_linearIndependent E hφhat
    let C_block := Real.sqrt
      (Finset.univ.sup' Finset.univ_nonempty
          (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) +
        ‖offBlockDiag (stiffnessMatrix E φhat)‖)
    let δ_tr := Real.sqrt (∑ ℓ : B,
      ‖offBlockRow (stiffnessMatrix E φhat) ℓ‖ ^ 2 /
        (posDef_diagBlock_of_posDef hA ℓ).isHermitian.minEigenvalue ^ 2)
    E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (stage4Op E φhat S_k ε f : W1p volume E.domain 2)) ≤
      E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (E.galerkinSolOp Vh hVh hVh_cl f).1) +
      (ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / (π * Real.sqrt E.alpha)) *
        ‖f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f‖ +
      ((Real.sqrt (N_E : ℝ) * Real.sqrt M_ov * (1 + Metric.diam E.domSet / π)) /
        Real.sqrt E.alpha) * ζ * σ *
        (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) +
      C_block * δ_tr * (Metric.diam E.domSet * ‖f‖ /
        (π * Real.sqrt (hA.isHermitian.minEigenvalue * E.alpha))) +
      C_block * δ_CG * Real.sqrt M_ov * (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ +
      C_block * ((maxRowColNNZ (discardedMatrix S_k ε) : ℝ) * ε) * Real.sqrt M_ov *
        (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ := by
  intro _ hA C_block δ_tr
  have : Nonempty (Σ ℓ : B, κ ℓ) := ⟨⟨Classical.arbitrary B, Classical.arbitrary (κ _)⟩⟩
  have h1 := stage1Op_error_le E ℋ Vh hVh hVh_cl g hg_lin hg_span φhat hφhat hφhat_mem
    Ω_p hΩ hM_ov hoverlap_multi hζ hσ hconorm f
  have h2_raw := energyNorm_stage1Op_sub_stage2Op_le E hφhat f
  have h2 : E.energyNorm
      ((stage1Op E φhat f : W1p volume E.domain 2) -
        (stage2Op E φhat f : W1p volume E.domain 2)) ≤
      C_block * δ_tr * (Metric.diam E.domSet * ‖f‖ /
        (π * Real.sqrt (hA.isHermitian.minEigenvalue * E.alpha))) := by
    have hnonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) +
        ‖offBlockDiag (stiffnessMatrix E φhat)‖ := by
      have hb0 : Classical.arbitrary B ∈ Finset.univ := Finset.mem_univ _
      let hB0 := posDef_diagBlock_of_posDef hA (Classical.arbitrary B)
      have hpos0 : 0 ≤ hB0.isHermitian.maxEigenvalue :=
        le_trans hB0.minEigenvalue_pos.le hB0.isHermitian.minEigenvalue_le_maxEigenvalue
      exact add_nonneg (hpos0.trans (Finset.le_sup'
        (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) hb0))
        (norm_nonneg _)
    have h2_step : E.energyNorm
        ((stage1Op E φhat f : W1p volume E.domain 2) -
          (stage2Op E φhat f : W1p volume E.domain 2)) ≤
        Real.sqrt
          ((Finset.univ.sup' Finset.univ_nonempty
              (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) +
            ‖offBlockDiag (stiffnessMatrix E φhat)‖) *
            ∑ ℓ : B, ‖offBlockRow (stiffnessMatrix E φhat) ℓ‖ ^ 2 /
              (posDef_diagBlock_of_posDef hA ℓ).isHermitian.minEigenvalue ^ 2) *
          (Metric.diam E.domSet * ‖f‖ /
            (π * Real.sqrt (hA.isHermitian.minEigenvalue * E.alpha))) := h2_raw
    rwa [Real.sqrt_mul hnonneg] at h2_step
  have h3 := energyNorm_stage2Op_sub_stage3Op_le E hφhat hnorm Ω_p hΩ hsupp hM_ov hoverlap_multi
    hSk f
  have h4 := energyNorm_stage3Op_sub_stage4Op_le E hφhat hnorm Ω_p hΩ hsupp hM_ov hoverlap_multi
    S_k hε f
  let u := ((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2)
  let s1 := (stage1Op E φhat f : W1p volume E.domain 2)
  let s2 := (stage2Op E φhat f : W1p volume E.domain 2)
  let s3 := (compressedOp E φhat S_k f : W1p volume E.domain 2)
  let s4 := (stage4Op E φhat S_k ε f : W1p volume E.domain 2)
  have htri : E.energyNorm (u - s4) ≤
      E.energyNorm (u - s1) + E.energyNorm (s1 - s2) +
        E.energyNorm (s2 - s3) + E.energyNorm (s3 - s4) := by
    have hsp : u - s4 = ((u - s1) + (s1 - s2)) + ((s2 - s3) + (s3 - s4)) := by abel
    rw [hsp]
    have ha := (E.energyNorm_add_le ((u - s1) + (s1 - s2)) ((s2 - s3) + (s3 - s4))).trans
      (add_le_add (E.energyNorm_add_le (u - s1) (s1 - s2)) (E.energyNorm_add_le (s2 - s3) (s3 -
        s4)))
    linarith
  exact htri.trans (add_le_add (add_le_add (add_le_add h1 h2) h3) h4)

/-- **Theorem 4.11 (`Overall-Error-Estimate`, Eq. `4.19`) specialized to Stage-3 CG**: instantiates
the Stage-3 inverse approximation `S_k` with the concrete $k$-step Conjugate Gradient matrix
`stage3Matrix E φhat k` defining `stage3Op E φhat k`. -/
theorem overall_compression_error_stage3_le {n L : ℕ} {H₀ : ℝ}
    (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L)
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {κ : B → Type*} [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)] [∀ ℓ, Nonempty (κ ℓ)]
    (g : (Σ ℓ : B, κ ℓ) → Lp ℝ 2 (volume.restrict E.domSet)) (hg_lin : LinearIndependent ℝ g)
    (hg_span : (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).piecewiseConstSpace ≤
      Submodule.span ℝ (Set.range g))
    (φhat : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2) (hφhat : LinearIndependent ℝ φhat)
    (hφhat_mem : ∀ p : Σ ℓ : B, κ ℓ, (φhat p : W1p volume E.domain 2) ∈ Vh)
    (hnorm : ∀ p : Σ ℓ : B, κ ℓ, E.energyNorm (φhat p : W1p volume E.domain 2) = 1)
    (Ω_p : (Σ ℓ : B, κ ℓ) → Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (hΩ : ∀ p : Σ ℓ : B, κ ℓ, Ω_p p ≤ E.domain)
    (hsupp : ∀ p : Σ ℓ : B, κ ℓ, ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        W1p.value (φhat p : W1p volume E.domain 2) x = 0)
    {N_E : ℕ} {M_ov : ℝ} (hM_ov : 0 ≤ M_ov)
    (hoverlap_multi : ∀ᵐ x ∂volume.restrict E.domSet,
      (∑ p : Σ ℓ : B, κ ℓ,
        (Ω_p p : Set (EuclideanSpace ℝ (Fin (n + 1)))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M_ov)
    {ζ σ : ℝ} (hζ : 0 ≤ ζ) (hσ : 0 ≤ σ)
    (hconorm : ∀ p : Σ ℓ : B, κ ℓ, ∀ w : W1p volume E.domain 2, w ∈ Vh →
      |E.energyForm ((E.galerkinSolOp Vh hVh hVh_cl (g p)).1 -
          (φhat p : W1p volume E.domain 2)) w| ≤
        (Real.sqrt (N_E : ℝ) * ζ * σ) * ‖W1p.restrictL (hΩ p) w‖)
    (k : ℕ) {δ_CG : ℝ}
    (hSk : ‖(blockDiagMatrix (stiffnessMatrix E φhat))⁻¹ - stage3Matrix E φhat k‖ ≤ δ_CG)
    {ε : ℝ} (hε : 0 ≤ ε)
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    let _ : Nonempty (Σ ℓ : B, κ ℓ) :=
      ⟨⟨Classical.arbitrary B, Classical.arbitrary (κ _)⟩⟩
    let hA : (stiffnessMatrix E φhat).PosDef := stiffnessMatrix_posDef_of_linearIndependent E hφhat
    let C_block := Real.sqrt
      (Finset.univ.sup' Finset.univ_nonempty
          (fun ℓ ↦ (posDef_diagBlock_of_posDef hA ℓ).isHermitian.maxEigenvalue) +
        ‖offBlockDiag (stiffnessMatrix E φhat)‖)
    let δ_tr := Real.sqrt (∑ ℓ : B,
      ‖offBlockRow (stiffnessMatrix E φhat) ℓ‖ ^ 2 /
        (posDef_diagBlock_of_posDef hA ℓ).isHermitian.minEigenvalue ^ 2)
    E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (stage4Op E φhat (stage3Matrix E φhat k) ε f : W1p volume E.domain 2)) ≤
      E.energyNorm (((E.solOp f : W1p0 volume E.domain 2) : W1p volume E.domain 2) -
        (E.galerkinSolOp Vh hVh hVh_cl f).1) +
      (ℋ.meshSize ⟨L, Nat.lt_succ_self L⟩ / (π * Real.sqrt E.alpha)) *
        ‖f - (ℋ.mesh ⟨L, Nat.lt_succ_self L⟩).l2Proj f‖ +
      ((Real.sqrt (N_E : ℝ) * Real.sqrt M_ov * (1 + Metric.diam E.domSet / π)) /
        Real.sqrt E.alpha) * ζ * σ *
        (‖f‖ / Real.sqrt (gramMatrix_isHermitian g).minEigenvalue) +
      C_block * δ_tr * (Metric.diam E.domSet * ‖f‖ /
        (π * Real.sqrt (hA.isHermitian.minEigenvalue * E.alpha))) +
      C_block * δ_CG * Real.sqrt M_ov * (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ +
      C_block * ((maxRowColNNZ (discardedMatrix (stage3Matrix E φhat k) ε) : ℝ) * ε) *
        Real.sqrt M_ov * (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ :=
  overall_compression_error_le E ℋ Vh hVh hVh_cl g hg_lin hg_span φhat hφhat hφhat_mem hnorm Ω_p hΩ
    hsupp hM_ov hoverlap_multi hζ hσ hconorm hSk hε f

end Stage1AndOverallError

/-! ### Section 4.5 Remark 4.12 (`rem:blockwise solution`) -/

section BlockwiseRemark

variable {n : ℕ} {B : Type*} {κ : B → Type*}

/-- The level-$\ell$ subspace $\mathrm{span}\,\hat{\mathcal{B}}_\ell \subseteq H^1_0(\Omega)$. -/
noncomputable def levelSubspace {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume Ω 2) (ℓ : B) : Submodule ℝ (W1p volume Ω 2) :=
  Submodule.span ℝ (Set.range fun i : κ ℓ ↦ (φ ⟨ℓ, i⟩).1)

theorem levelSubspace_def {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume Ω 2) (ℓ : B) :
    levelSubspace φ ℓ = Submodule.span ℝ (Set.range fun i : κ ℓ ↦ (φ ⟨ℓ, i⟩).1) := by rfl

theorem levelSubspace_le_w1p0 {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume Ω 2) (ℓ : B) :
    levelSubspace φ ℓ ≤ W1p0 volume Ω 2 :=
  span_basis_le_w1p0 fun i : κ ℓ ↦ φ ⟨ℓ, i⟩

theorem isClosed_levelSubspace {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume Ω 2) (ℓ : B) [Finite (κ ℓ)] :
    IsClosed (levelSubspace φ ℓ : Set (W1p volume Ω 2)) :=
  isClosed_span_basis fun i : κ ℓ ↦ φ ⟨ℓ, i⟩

/-- The level-wise Galerkin solution $u_\ell^m \in \mathrm{span}\,\hat{\mathcal{B}}_\ell$ solving
$a(u_\ell^m, v) = (f, v)_{L^2(\Omega)}$ for all $v \in \mathrm{span}\,\hat{\mathcal{B}}_\ell$. -/
noncomputable def levelGalerkinSol (E : EllipticCoefficient n)
    (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2) (ℓ : B) [Finite (κ ℓ)]
    (f : Lp ℝ 2 (volume.restrict E.domSet)) : levelSubspace φ ℓ :=
  E.galerkinSolOp (levelSubspace φ ℓ) (levelSubspace_le_w1p0 φ ℓ) (isClosed_levelSubspace φ ℓ) f

theorem levelGalerkinSol_def (E : EllipticCoefficient n)
    (φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2) (ℓ : B) [Finite (κ ℓ)]
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    levelGalerkinSol E φ ℓ f =
      E.galerkinSolOp (levelSubspace φ ℓ) (levelSubspace_le_w1p0 φ ℓ)
        (isClosed_levelSubspace φ ℓ) f := by rfl

private lemma blockDiagMatrix_inv_mulVec_apply [Fintype B] [DecidableEq B]
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    {A : Matrix (Σ ℓ : B, κ ℓ) (Σ ℓ : B, κ ℓ) ℝ} (hA : A.PosDef)
    (b : (Σ ℓ : B, κ ℓ) → ℝ) (ℓ : B) (i : κ ℓ) :
    ((diagBlock A ℓ)⁻¹ *ᵥ fun j ↦ b ⟨ℓ, j⟩) i = ((blockDiagMatrix A)⁻¹ *ᵥ b) ⟨ℓ, i⟩ := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
    Finset.sum_eq_single ℓ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [blockDiagMatrix_inv_apply hA ℓ i ℓ j]; simp
  · intro ℓ' _ hne
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [blockDiagMatrix_inv_apply hA ℓ i ℓ' j]; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

private lemma levelGalerkinSol_eq_sum_blockDiag_inv [Fintype B] [DecidableEq B]
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) {φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2}
    (hφ : LinearIndependent ℝ φ) (f : Lp ℝ 2 (volume.restrict E.domSet)) (ℓ : B) :
    (levelGalerkinSol E φ ℓ f).1 = ∑ i : κ ℓ,
      (((blockDiagMatrix (stiffnessMatrix E φ))⁻¹ *ᵥ loadVec E φ f) ⟨ℓ, i⟩) • (φ ⟨ℓ, i⟩).1 := by
  have hA : (stiffnessMatrix E φ).PosDef := stiffnessMatrix_posDef_of_linearIndependent E hφ
  have hφℓ : LinearIndependent ℝ (fun i : κ ℓ ↦ φ ⟨ℓ, i⟩) :=
    hφ.comp (Sigma.mk ℓ) fun _ _ h ↦ by cases h; rfl
  have hgal : (levelGalerkinSol E φ ℓ f).1 =
      (stage1Op E (fun i : κ ℓ ↦ φ ⟨ℓ, i⟩) f : W1p volume E.domain 2) := by
    have h1 : (levelGalerkinSol E φ ℓ f).1 =
        (E.galerkinSolOp (levelSubspace φ ℓ) (levelSubspace_le_w1p0 φ ℓ)
          (isClosed_levelSubspace φ ℓ) f).1 :=
      congrArg Subtype.val (levelGalerkinSol_def E φ ℓ f)
    have h2 : (stage1Op E (fun i : κ ℓ ↦ φ ⟨ℓ, i⟩) f : W1p volume E.domain 2) =
        (E.galerkinSolOp (levelSubspace φ ℓ) (levelSubspace_le_w1p0 φ ℓ)
          (isClosed_levelSubspace φ ℓ) f).1 :=
      stage1Op_eq_galerkinSolOp E hφℓ (levelSubspace_le_w1p0 φ ℓ)
        (isClosed_levelSubspace φ ℓ) f
    exact h1.trans h2.symm
  have hstiff : stiffnessMatrix E (fun i : κ ℓ ↦ φ ⟨ℓ, i⟩) =
      diagBlock (stiffnessMatrix E φ) ℓ := by
    ext a b; simp only [stiffnessMatrix_apply, diagBlock_apply]
  have hload : loadVec E (fun i : κ ℓ ↦ φ ⟨ℓ, i⟩) f = fun j ↦ loadVec E φ f ⟨ℓ, j⟩ := by
    ext j; simp only [loadVec_apply]
  have hstage1 : (stage1Op E (fun i : κ ℓ ↦ φ ⟨ℓ, i⟩) f : W1p volume E.domain 2) =
      ∑ i : κ ℓ,
        (((stiffnessMatrix E (fun i : κ ℓ ↦ φ ⟨ℓ, i⟩))⁻¹ *ᵥ
          loadVec E (fun i : κ ℓ ↦ φ ⟨ℓ, i⟩) f) i) • (φ ⟨ℓ, i⟩).1 := by
    rw [stage1Op_def, compressedOp_coe]
  refine hgal.trans (hstage1.trans (Finset.sum_congr rfl fun i _ ↦ ?_))
  have hcoeff :
      ((stiffnessMatrix E (fun i : κ ℓ ↦ φ ⟨ℓ, i⟩))⁻¹ *ᵥ
          loadVec E (fun i : κ ℓ ↦ φ ⟨ℓ, i⟩) f) i =
        ((blockDiagMatrix (stiffnessMatrix E φ))⁻¹ *ᵥ loadVec E φ f) ⟨ℓ, i⟩ := by
    rw [hstiff, hload, blockDiagMatrix_inv_mulVec_apply hA (loadVec E φ f) ℓ i]
  exact congrArg (· • (φ ⟨ℓ, i⟩).1) hcoeff

/-- **Remark 4.12 (`rem:blockwise solution`)**: summing the independent level-wise Galerkin
solutions $u_\ell^m$ recovers the Stage-2 block-diagonal solution $\check{\mathcal{S}} f$. -/
theorem sum_levelGalerkinSol_eq_stage2Op [Fintype B] [DecidableEq B]
    [∀ ℓ, Fintype (κ ℓ)] [∀ ℓ, DecidableEq (κ ℓ)]
    (E : EllipticCoefficient n) {φ : (Σ ℓ : B, κ ℓ) → W1p0 volume E.domain 2}
    (hφ : LinearIndependent ℝ φ) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    ∑ ℓ : B, (levelGalerkinSol E φ ℓ f).1 = (stage2Op E φ f : W1p volume E.domain 2) := by
  rw [stage2Op_def, compressedOp_coe, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun ℓ _ ↦ levelGalerkinSol_eq_sum_blockDiag_inv E hφ f ℓ

end BlockwiseRemark

end Papers.arxiv_2407_18671
