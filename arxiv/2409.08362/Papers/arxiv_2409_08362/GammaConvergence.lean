module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Grekas, Charalambos G. Makridakis,
   "Deep Ritz-Finite Element methods: Neural Network Methods trained with Finite Elements",
   arXiv:2409.08362 (v1), https://arxiv.org/abs/2409.08362, DOI:
   https://doi.org/10.1016/j.cma.2025.117798. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08362.ClementAndRecovery
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# `\Gamma`-Convergence and Convergence of Discrete Finite Element Deep Ritz Minimizers

Formalization of Theorem 2.1 (`\label{Thrm:Gamma_funct}`), the `\liminf` inequality
`\eqref{liminf_Th}`, `L^2(\Omega)` equicoercivity and `\Gamma`-convergence (`TauCeti.Equicoercive`
and `TauCeti.TendstoGamma`), convergence of discrete minimizers `\eqref{ConvOfDiscrMinE}` in both
strong `L^2(\Omega)` and weak `H^1(\Omega)` together with minimum energies, and the adaptive
single-solution recovery refinement of Remark `\label{Rmk:NNapproximation}` and Remark
`\label{adapt_conv}` (Section 2.2, lines 988–998, 1039–1338) from
`DeepRitz_FE.tex` (`arXiv:2409.08362v1`):

- `\liminf` inequality `feDeepRitz_liminf_ineq` (`\eqref{liminf_Th}`, `L1053–L1130`) and
  divergence `feDeepRitz_liminf_eq_top_of_not_mem_range_valueL` outside `H^1_0(\Omega)`.
- Extended `L^2(\Omega)` functionals `feDeepRitzExtendedL2` and `dirichletExtendedL2`, with
  `equicoercive_feDeepRitzExtendedL2` (`TauCeti.Equicoercive`) and
  `tendstoGamma_feDeepRitzExtendedL2` (`TauCeti.TendstoGamma`).
- Single-recovery minimizer convergence `tendsto_feDeepRitz_minimizers_of_single_recovery`
  (Remarks `\label{Rmk:NNapproximation}` & `\label{adapt_conv}`), global-recovery corollary
  `tendsto_feDeepRitz_minimizers_of_all_recovery`, and Theorem 2.1 for `H^2` neural networks
  (`theorem_convergence_of_discrete_minimizers_case1`) and Lipschitz / ReLU neural networks
  (`theorem_convergence_of_discrete_minimizers_case2`).

## Main declarations

- `\liminf` inequality (`\eqref{liminf_Th}`): `feDeepRitz_liminf_ineq`,
  `feDeepRitz_liminf_eq_top_of_not_mem_range_valueL`.
- `L^2(\Omega)` `\Gamma`-convergence: `feDeepRitzExtendedL2`, `dirichletExtendedL2`,
  `dirichletExtendedL2_valueL`, `equicoercive_feDeepRitzExtendedL2`,
  `tendstoGamma_feDeepRitzExtendedL2`.
- Convergence of discrete minimizers (`\eqref{ConvOfDiscrMinE}`, `\label{Thrm:Gamma_funct}`,
  `\label{Rmk:NNapproximation}`, `\label{adapt_conv}`):
  `tendsto_feDeepRitz_minimizers_of_single_recovery`,
  `tendsto_feDeepRitz_minimizers_of_all_recovery`,
  `theorem_convergence_of_discrete_minimizers_case1`,
  `theorem_convergence_of_discrete_minimizers_case2`.

## Source correspondence

- Theorem 2.1 (`\label{Thrm:Gamma_funct}`, `\eqref{liminf_Th}`, `\eqref{ConvOfDiscrMinE}`):
  `feDeepRitz_liminf_ineq`, `tendstoGamma_feDeepRitzExtendedL2`,
  `theorem_convergence_of_discrete_minimizers_case1`,
  `theorem_convergence_of_discrete_minimizers_case2`.
- Remarks `\label{Rmk:NNapproximation}` and `\label{adapt_conv}` (`L988–L998`, `L1329–L1338`):
  `tendsto_feDeepRitz_minimizers_of_single_recovery`.

## Formalization notes

See `Papers/arxiv-2409.08362/Errata.lean` for the nodal constant `C_{\mathrm{nodal}}` in
Proposition 2.1 (`L1028`) and the retained gradient error term in Case 2 (`L1238–L1240`).
-/

public section

namespace Papers.arxiv_2409_08362

open MeasureTheory Set Filter TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. The `\liminf` Inequality on `H^1_0(\Omega)` and Extended `L^2(\Omega)` (L1053–L1130) -/

section LiminfInequality

private lemma exists_nonneg_bound_of_continuousOn_closure {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ M_f : ℝ, 0 ≤ M_f ∧
      ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin d))), |f x| ≤ M_f := by
  obtain ⟨M₀, hM₀⟩ :=
    (hOmega.isCompact_closure.image_of_continuousOn (continuous_abs.comp_continuousOn hf)).bddAbove
  refine ⟨max M₀ 0, le_max_right _ _, fun x hx ↦ ?_⟩
  exact (hM₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)

private lemma tendsto_toWeakSpace_map {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {u : ℕ → E} {x : E}
    (hWeak : Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    Tendsto (fun k ↦ toWeakSpace ℝ F (T (u k))) atTop (𝓝 (toWeakSpace ℝ F (T x))) :=
  TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun ℓ ↦
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hWeak (ℓ.comp T)

private lemma value_eq_of_tendsto_toWeakSpace_and_value {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {u : ℕ → TauCeti.W1p volume Omega 2} {x : TauCeti.W1p volume Omega 2}
    {h : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hWeak : Tendsto (fun k ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) x)))
    (hStrong : Tendsto (fun k ↦ TauCeti.W1p.value (u k)) atTop (𝓝 h)) :
    TauCeti.W1p.value x = h := by
  let z := TauCeti.W1p.value x - h
  let Λ : StrongDual ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :=
    InnerProductSpace.toDual ℝ _ z
  have h1 : Tendsto (fun k ↦ Λ (TauCeti.W1p.value (u k))) atTop
      (𝓝 (Λ (TauCeti.W1p.value x))) := by
    have hValWeak := tendsto_toWeakSpace_map
      (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)) hWeak
    simpa only [TauCeti.W1p.valueL_apply] using
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hValWeak Λ
  have h2 : Tendsto (fun k ↦ Λ (TauCeti.W1p.value (u k))) atTop (𝓝 (Λ h)) :=
    (Λ.continuous.tendsto h).comp hStrong
  have hEq : Λ (TauCeti.W1p.value x) = Λ h := tendsto_nhds_unique h1 h2
  have hInner0 : ⟪z, z⟫_ℝ = 0 := by
    have hSub : Λ z = 0 := by simp [z, map_sub, hEq]
    simpa only [Λ, InnerProductSpace.toDual_apply_apply] using hSub
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hInner0)

private lemma coe_real_le_ereal_of_forall_lt {a : ℝ} {L : EReal}
    (h : ∀ t : ℝ, L < (t : EReal) → a ≤ t) : (a : EReal) ≤ L := by
  induction L using EReal.rec with
  | bot =>
    have := h (a - 1) (EReal.bot_lt_coe _)
    linarith
  | top => exact le_top
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦
      h (r + ε) (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r hε))

private lemma ereal_eq_top_of_forall_not_lt {L : EReal}
    (h : ∀ t : ℝ, ¬ L < (t : EReal)) : L = ⊤ := by
  induction L using EReal.rec with
  | bot => exact absurd (EReal.bot_lt_coe 0) (h 0)
  | top => rfl
  | coe r => exact absurd (EReal.coe_lt_coe_iff.mpr (lt_add_one r)) (h (r + 1))

private lemma extract_subseq_energy_le {E : ℕ → ℝ} {t : ℝ}
    (hlt : liminf (fun ℓ ↦ (E ℓ : EReal)) atTop < (t : EReal)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, E (φ k) ≤ t := by
  have hfreq : ∃ᶠ ℓ in atTop, E ℓ ≤ t :=
    (Filter.frequently_lt_of_liminf_lt (hu := ⟨⊤, Filter.eventually_top.mpr fun _ _ ↦ le_top⟩)
      hlt).mono fun ℓ hℓ ↦ (EReal.coe_lt_coe_iff.mp hℓ).le
  exact Filter.extraction_of_frequently_atTop hfreq

private lemma extract_subseq_ereal_lt {E : ℕ → EReal} {t : ℝ}
    (hlt : liminf E atTop < (t : EReal)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, E (φ k) < (t : EReal) := by
  have hfreq : ∃ᶠ ℓ in atTop, E ℓ < (t : EReal) :=
    Filter.frequently_lt_of_liminf_lt (hu := ⟨⊤, Filter.eventually_top.mpr fun _ _ ↦ le_top⟩) hlt
  exact Filter.extraction_of_frequently_atTop hfreq

/-- The `\liminf` inequality `\eqref{liminf_Th}` (`L1053–L1130`): for every `v \in H^1_0(\Omega)`
and every sequence `(v_\ell)` whose FE interpolants converge to `v` in `L^2(\Omega)`,
`\mathcal{E}(v) \le \liminf_{\ell \to \infty} \mathcal{E}_\ell(v_\ell)`. -/
theorem feDeepRitz_liminf_ineq {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Tendsto diamBound atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    (v : TauCeti.W1p0 volume Omega 2)
    {vSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hValTend : Tendsto
      (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (vSeq ℓ))) atTop
      (𝓝 (TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2)))) :
    (dirichletEnergy fLp (v : TauCeti.W1p volume Omega 2) : EReal) ≤
      liminf (fun ℓ ↦ (feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (vSeq ℓ) : EReal)) atTop := by
  let vW : TauCeti.W1p volume Omega 2 := v
  obtain ⟨M_f, hM_f, hfBound⟩ := exists_nonneg_bound_of_continuousOn_closure hOmega hf
  have hdof : ∀ ℓ i,
      (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    fun ℓ i ↦ (hSupp ℓ).supp_subset i ((hSupp ℓ).dof_mem i)
  have hForcAll := tendsto_setIntegral_interp_mul_of_tendsto_value hOmega hNodal hSupp hDiam
    hDiamTend hf hfLp hValTend
  refine coe_real_le_ereal_of_forall_lt fun t hlt ↦ ?_
  obtain ⟨φ, hφ, hEφ⟩ := extract_subseq_energy_le hlt
  obtain ⟨C₁, _, hNormφ⟩ := prop_equicoercivity_of_fe_energy hOmega
    (fun k ↦ hzero (φ k)) (fun k ↦ hNodal (φ k)) (fun k ↦ hdof (φ k)) hM_f hfBound hEφ
  let u1 (k : ℕ) : TauCeti.W1p volume Omega 2 :=
    (S (φ k)).interpW1p hOmega (hLip (φ k)) (vSeq (φ k))
  have hbdd : Bornology.IsBounded (Set.range u1) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C₁, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hNormφ k
  obtain ⟨x, ψ, hψ, hWeak⟩ :=
    TauCeti.W1p.exists_subseq_tendsto_toWeakSpace (p := 2) (by norm_num) (by norm_num) hbdd
  have hθTend : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hValSub : Tendsto (fun j ↦ TauCeti.W1p.value (u1 (ψ j))) atTop
      (𝓝 (TauCeti.W1p.value vW)) := hValTend.comp hθTend
  have hxEq : x = vW :=
    TauCeti.W1p.ext_value (value_eq_of_tendsto_toWeakSpace_and_value hWeak hValSub)
  rw [hxEq] at hWeak
  have hGradWeak := tendsto_toWeakSpace_map
    (TauCeti.W1p.gradientL (mu := volume) (Omega := Omega) (p := 2)) hWeak
  simp only [TauCeti.W1p.gradientL_apply] at hGradWeak
  have hGradLiminf : ‖TauCeti.W1p.gradient vW‖ ^ 2 ≤
      liminf (fun j ↦ ‖TauCeti.W1p.gradient (u1 (ψ j))‖ ^ 2) atTop := by
    simpa only [Real.rpow_two] using
      TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (p := 2) (by norm_num) hGradWeak
  have hForcSub := hForcAll.comp hθTend
  have hSqLe : ‖TauCeti.W1p.gradient vW‖ ^ 2 ≤
      2 * (t + ⟪fLp, TauCeti.W1p.value vW⟫_ℝ) := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hEvForc : ∀ᶠ j in atTop,
        (∫ y in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          (S (φ (ψ j))).interp (fun z ↦ f z * vSeq (φ (ψ j)) z) y) <
        ⟪fLp, TauCeti.W1p.value vW⟫_ℝ + δ / 2 :=
      hForcSub.eventually (Iio_mem_nhds (by linarith))
    have hEvGrad : ∀ᶠ j in atTop,
        ‖TauCeti.W1p.gradient (u1 (ψ j))‖ ^ 2 ≤
          2 * (t + ⟪fLp, TauCeti.W1p.value vW⟫_ℝ) + δ := by
      filter_upwards [hEvForc] with j hj
      have hEj := hEφ (ψ j)
      rw [feDeepRitzEnergy_def] at hEj
      dsimp only [u1]
      linarith [hEj, hj]
    have hBddUnder : IsBoundedUnder (· ≥ ·) atTop
        (fun j ↦ ‖TauCeti.W1p.gradient (u1 (ψ j))‖ ^ 2) :=
      ⟨(0 : ℝ), Filter.eventually_map.mpr <|
        Filter.Eventually.of_forall fun m ↦ sq_nonneg ‖TauCeti.W1p.gradient (u1 (ψ m))‖⟩
    exact hGradLiminf.trans (Filter.liminf_le_of_le hBddUnder fun _ hb ↦
      le_of_tendsto tendsto_const_nhds ((hb.and hEvGrad).mono fun _ h ↦ h.1.trans h.2))
  rw [dirichletEnergy_def]
  linarith [hSqLe]

/-- Extended-`L^2(\Omega)` lower limit outside `H^1_0(\Omega)`: if `h \in L^2(\Omega)` does not
belong to `W1p0.valueL '' H^1_0(\Omega)` and `I_{\S_{h(\ell)}} v_\ell \to h` in `L^2(\Omega)`,
then `\liminf_{\ell \to \infty} \mathcal{E}_\ell(v_\ell) = +\infty`. -/
theorem feDeepRitz_liminf_eq_top_of_not_mem_range_valueL {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hdof : ∀ ℓ i, (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {h : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hh : h ∉ Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)))
    {vSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hValTend : Tendsto
      (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (vSeq ℓ))) atTop (𝓝 h)) :
    liminf (fun ℓ ↦ (feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (vSeq ℓ) : EReal)) atTop = ⊤ := by
  obtain ⟨M_f, hM_f, hfBound⟩ := exists_nonneg_bound_of_continuousOn_closure hOmega hf
  refine ereal_eq_top_of_forall_not_lt fun t hlt ↦ ?_
  obtain ⟨φ, hφ, hEφ⟩ := extract_subseq_energy_le hlt
  obtain ⟨C₁, _, hNormφ⟩ := prop_equicoercivity_of_fe_energy hOmega
    (fun k ↦ hzero (φ k)) (fun k ↦ hNodal (φ k)) (fun k ↦ hdof (φ k)) hM_f hfBound hEφ
  let u1 (k : ℕ) : TauCeti.W1p volume Omega 2 :=
    (S (φ k)).interpW1p hOmega (hLip (φ k)) (vSeq (φ k))
  have hbdd : Bornology.IsBounded (Set.range u1) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C₁, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hNormφ k
  obtain ⟨x, ψ, hψ, hWeak⟩ :=
    TauCeti.W1p.exists_subseq_tendsto_toWeakSpace (p := 2) (by norm_num) (by norm_num) hbdd
  have huMem : ∀ j, u1 (ψ j) ∈ (TauCeti.w1p0Submodule volume Omega 2 : Set _) := fun j ↦
    (S (φ (ψ j))).interpW1p_mem_w1p0Submodule hOmega (hLip (φ (ψ j))) (hzero (φ (ψ j)))
      (vSeq (φ (ψ j)))
  have hwsc : TauCeti.IsWeakSeqClosed
      (TauCeti.w1p0Submodule volume Omega 2 : Set (TauCeti.W1p volume Omega 2)) :=
    (TauCeti.w1p0Submodule volume Omega 2).isClosed.isWeakSeqClosed_of_convex
      (TauCeti.w1p0Submodule volume Omega 2).convex
  have hxMem : x ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    (TauCeti.isWeakSeqClosed_iff.mp hwsc) huMem hWeak
  have hxVal : TauCeti.W1p.value x = h :=
    value_eq_of_tendsto_toWeakSpace_and_value hWeak (hValTend.comp (hφ.comp hψ).tendsto_atTop)
  exact hh ⟨⟨x, hxMem⟩, (TauCeti.W1p0.valueL_apply ⟨x, hxMem⟩).trans hxVal⟩

end LiminfInequality

/-! ### 2. Canonical `TauCeti.Equicoercive` and `TauCeti.TendstoGamma` on `L^2(\Omega)` -/

section ExtendedGammaConvergence

/-- Extended discrete FE-Deep-Ritz functional on `L^2(\Omega)`: infimum of `\mathcal{E}_\ell(v)`
over `v \in V_\ell` whose FE interpolant equals `h` in `L^2(\Omega)` (`+\infty` outside the
image). -/
noncomputable def feDeepRitzExtendedL2 {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ℓ : ℕ)
    (h : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) : EReal :=
  ⨅ v ∈ {v ∈ V_NN ℓ | TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) v) = h},
    (feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f v : EReal)

/-- Definitional expansion of `feDeepRitzExtendedL2`. -/
lemma feDeepRitzExtendedL2_def {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ℓ : ℕ)
    (h : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    feDeepRitzExtendedL2 hOmega S hLip V_NN f ℓ h =
      ⨅ v ∈ {v ∈ V_NN ℓ | TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) v) = h},
        (feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f v : EReal) := by
  rfl

private lemma feDeepRitzExtendedL2_lt_iff {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))}
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ)}
    {hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {ℓ : ℕ} {h : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))} {t : ℝ}
    (hlt : feDeepRitzExtendedL2 hOmega S hLip V_NN f ℓ h < (t : EReal)) :
    ∃ v ∈ V_NN ℓ,
      TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) v) = h ∧
        feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f v < t := by
  rw [feDeepRitzExtendedL2_def] at hlt
  obtain ⟨v, hv⟩ := iInf_lt_iff.mp hlt
  rcases eq_or_ne (⨅ (_ : v ∈ {v ∈ V_NN ℓ |
      TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) v) = h}),
      (feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f v : EReal)) ⊤ with htop | hntop
  · rw [htop] at hv; exact absurd hv (not_lt_of_ge le_top)
  · have hmem : v ∈ {v ∈ V_NN ℓ |
        TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) v) = h} := by
      by_contra hnot; apply hntop; simp [hnot]
    simp only [iInf_pos hmem] at hv
    exact ⟨v, hmem.1, hmem.2, EReal.coe_lt_coe_iff.mp hv⟩

/-- Upper bound on `feDeepRitzExtendedL2` at the `L^2(\Omega)` image of any `v \in V_\ell`. -/
theorem feDeepRitzExtendedL2_le {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace d (numDof ℓ))
    (hLip : ∀ ℓ, (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ℓ : ℕ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ V_NN ℓ) :
    feDeepRitzExtendedL2 hOmega S hLip V_NN f ℓ
        (TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) v)) ≤
      (feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f v : EReal) :=
  biInf_le _ ⟨hv, rfl⟩

/-- Extended continuous Poisson–Dirichlet functional on `L^2(\Omega)`: equals `\mathcal{E}(v)`
when `h = W1p0.valueL v` for `v \in H^1_0(\Omega)` and `+\infty` otherwise. -/
noncomputable def dirichletExtendedL2 {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (h : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) : EReal :=
  @dite EReal (∃ v : TauCeti.W1p0 volume Omega 2, TauCeti.W1p0.valueL v = h)
    (Classical.propDecidable _)
    (fun hh ↦ (dirichletEnergy fLp (hh.choose : TauCeti.W1p volume Omega 2) : EReal))
    (fun _ ↦ ⊤)

/-- Definitional expansion of `dirichletExtendedL2`. -/
lemma dirichletExtendedL2_def {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (h : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    dirichletExtendedL2 fLp h =
      @dite EReal (∃ v : TauCeti.W1p0 volume Omega 2, TauCeti.W1p0.valueL v = h)
        (Classical.propDecidable _)
        (fun hh ↦ (dirichletEnergy fLp (hh.choose : TauCeti.W1p volume Omega 2) : EReal))
        (fun _ ↦ ⊤) := by
  rfl

private lemma w1p0_coe_eq_of_valueL_eq {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : TauCeti.W1p0 volume Omega 2}
    (h : TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2) u =
      TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2) v) :
    (u : TauCeti.W1p volume Omega 2) = (v : TauCeti.W1p volume Omega 2) := by
  apply TauCeti.W1p.ext_value
  rwa [← TauCeti.W1p0.valueL_apply, ← TauCeti.W1p0.valueL_apply]

/-- Evaluation of `dirichletExtendedL2` on `W1p0.valueL v` recovers `dirichletEnergy fLp v`. -/
theorem dirichletExtendedL2_valueL {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Omega 2) :
    dirichletExtendedL2 fLp (TauCeti.W1p0.valueL v) =
      (dirichletEnergy fLp (v : TauCeti.W1p volume Omega 2) : EReal) := by
  rw [dirichletExtendedL2_def]
  split_ifs with hh
  · rw [w1p0_coe_eq_of_valueL_eq hh.choose_spec]
  · exact absurd ⟨v, rfl⟩ hh

/-- Evaluation of `dirichletExtendedL2` on `W1p.value (v : W1p)` recovers `dirichletEnergy fLp v`.
-/
@[simp]
theorem dirichletExtendedL2_value {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Omega 2) :
    dirichletExtendedL2 fLp (TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2)) =
      (dirichletEnergy fLp (v : TauCeti.W1p volume Omega 2) : EReal) := by
  rw [← TauCeti.W1p0.valueL_apply v, dirichletExtendedL2_valueL]

/-- Outside the range of `W1p0.valueL`, `dirichletExtendedL2` evaluates to `⊤`. -/
theorem dirichletExtendedL2_of_not_mem_range {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))))
    {h : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))}
    (hh : h ∉ Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))) :
    dirichletExtendedL2 fLp h = ⊤ := by
  rw [dirichletExtendedL2_def]
  split_ifs with hex
  · exact absurd hex hh
  · rfl

/-- Equicoercivity (`TauCeti.Equicoercive`) of `feDeepRitzExtendedL2` on `L^2(\Omega)` via
Proposition 2.1 (`norm_interpW1p_le_of_feDeepRitzEnergy_le`) and Rellich–Kondrachov compactness. -/
theorem equicoercive_feDeepRitzExtendedL2 {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ))
    (hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hdof : ∀ ℓ i, (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    TauCeti.Equicoercive (feDeepRitzExtendedL2 hOmega S hLip V_NN f) := by
  rw [TauCeti.equicoercive_def]
  intro t
  obtain ⟨R, _, hball⟩ := hOmega.subset_ball_lt 0 0
  obtain ⟨M_f, hM_f, hfBound⟩ := exists_nonneg_bound_of_continuousOn_closure hOmega hf
  let C₁ : ℝ := Real.sqrt (((2 * max R 0) ^ 2 + 1) *
    (4 * (max (t + 1) 0 + (2 * max R 0 * C_nodal * M_f *
      (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ)) ^ 2)))
  have hComp : IsCompactOperator
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)) :=
    TauCeti.W1p0.isCompactOperator_valueL (by norm_num) hOmega
  obtain ⟨K, hK, hSub⟩ := hComp.image_subset_compact_of_bounded
    (Metric.isBounded_closedBall (x := (0 : TauCeti.W1p0 volume Omega 2)) (r := C₁))
  refine ⟨K, hK, fun ℓ h hle ↦ ?_⟩
  have hlt : feDeepRitzExtendedL2 hOmega S hLip V_NN f ℓ h < ((t + 1 : ℝ) : EReal) :=
    hle.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_one t))
  obtain ⟨v, _, hvVal, hvE⟩ :=
    feDeepRitzExtendedL2_lt_iff (hOmega := hOmega) (S := S) (hLip := hLip) (V_NN := V_NN) (f := f)
      hlt
  have hNorm := norm_interpW1p_le_of_feDeepRitzEnergy_le hball hOmega (hzero ℓ) (hNodal ℓ)
    (hdof ℓ) hM_f hfBound (C := t + 1) hvE.le
  let u0 : TauCeti.W1p0 volume Omega 2 :=
    ⟨(S ℓ).interpW1p hOmega (hLip ℓ) v,
      (S ℓ).interpW1p_mem_w1p0Submodule hOmega (hLip ℓ) (hzero ℓ) v⟩
  have hu0Ball : u0 ∈ Metric.closedBall (0 : TauCeti.W1p0 volume Omega 2) C₁ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hNorm
  exact hSub ⟨u0, hu0Ball, (TauCeti.W1p0.valueL_apply u0).trans hvVal⟩

private lemma tendstoGamma_le_liminf_feDeepRitzExtendedL2 {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Tendsto diamBound atTop (𝓝 0))
    (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {h : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {hSeq : ℕ → Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hhTend : Tendsto hSeq atTop (𝓝 h)) :
    dirichletExtendedL2 fLp h ≤
      liminf (fun ℓ ↦ feDeepRitzExtendedL2 hOmega S hLip V_NN f ℓ (hSeq ℓ)) atTop := by
  have hdof : ∀ ℓ i,
      (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    fun ℓ i ↦ (hSupp ℓ).supp_subset i ((hSupp ℓ).dof_mem i)
  by_cases hmem : h ∈ Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))
  · obtain ⟨v, rfl⟩ := hmem
    rw [dirichletExtendedL2_valueL]
    refine coe_real_le_ereal_of_forall_lt fun t hlt ↦ ?_
    obtain ⟨φ, hφ, hltφ⟩ := extract_subseq_ereal_lt hlt
    have hvEx : ∀ k, ∃ w ∈ V_NN (φ k),
        TauCeti.W1p.value ((S (φ k)).interpW1p hOmega (hLip (φ k)) w) = hSeq (φ k) ∧
          feDeepRitzEnergy hOmega (S (φ k)) (hLip (φ k)) f w < t := fun k ↦
      feDeepRitzExtendedL2_lt_iff (hOmega := hOmega) (S := S) (hLip := hLip) (V_NN := V_NN) (f := f)
        (hltφ k)
    choose vSub _ hvSubVal hvSubE using hvEx
    have hValSub : Tendsto
        (fun k ↦ TauCeti.W1p.value ((S (φ k)).interpW1p hOmega (hLip (φ k)) (vSub k))) atTop
        (𝓝 (TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2))) := by
      simp_rw [hvSubVal, ← TauCeti.W1p0.valueL_apply v]
      exact hhTend.comp hφ.tendsto_atTop
    have hLiminfSub := feDeepRitz_liminf_ineq hOmega (fun k ↦ hzero (φ k))
      (fun k ↦ hNodal (φ k)) (fun k ↦ hSupp (φ k)) (fun k i ↦ hDiam (φ k) i)
      (hDiamTend.comp hφ.tendsto_atTop) hf hfLp v hValSub
    have hUpper : liminf
        (fun k ↦ (feDeepRitzEnergy hOmega (S (φ k)) (hLip (φ k)) f (vSub k) : EReal)) atTop ≤
        (t : EReal) :=
      Filter.liminf_le_of_frequently_le
        (Filter.Frequently.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hvSubE k).le)
        ⟨(⊥ : EReal), Filter.eventually_map.mpr <| Filter.Eventually.of_forall fun _ ↦ bot_le⟩
    exact EReal.coe_le_coe_iff.mp (hLiminfSub.trans hUpper)
  · rw [dirichletExtendedL2_of_not_mem_range fLp hmem, top_le_iff]
    refine ereal_eq_top_of_forall_not_lt fun t hlt ↦ ?_
    obtain ⟨φ, hφ, hltφ⟩ := extract_subseq_ereal_lt hlt
    have hvEx : ∀ k, ∃ w ∈ V_NN (φ k),
        TauCeti.W1p.value ((S (φ k)).interpW1p hOmega (hLip (φ k)) w) = hSeq (φ k) ∧
          feDeepRitzEnergy hOmega (S (φ k)) (hLip (φ k)) f w < t := fun k ↦
      feDeepRitzExtendedL2_lt_iff (hOmega := hOmega) (S := S) (hLip := hLip) (V_NN := V_NN) (f := f)
        (hltφ k)
    choose vSub _ hvSubVal hvSubE using hvEx
    have hValSub : Tendsto
        (fun k ↦ TauCeti.W1p.value ((S (φ k)).interpW1p hOmega (hLip (φ k)) (vSub k))) atTop
        (𝓝 h) := by
      simp_rw [hvSubVal]
      exact hhTend.comp hφ.tendsto_atTop
    have hTop := feDeepRitz_liminf_eq_top_of_not_mem_range_valueL hOmega
      (fun k ↦ hzero (φ k)) (fun k ↦ hNodal (φ k)) (fun k ↦ hdof (φ k)) hf hmem hValSub
    have hUpper : liminf
        (fun k ↦ (feDeepRitzEnergy hOmega (S (φ k)) (hLip (φ k)) f (vSub k) : EReal)) atTop ≤
        (t : EReal) :=
      Filter.liminf_le_of_frequently_le
        (Filter.Frequently.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hvSubE k).le)
        ⟨(⊥ : EReal), Filter.eventually_map.mpr <| Filter.Eventually.of_forall fun _ ↦ bot_le⟩
    rw [hTop] at hUpper
    exact EReal.coe_ne_top t (top_le_iff.mp hUpper)

private lemma exists_tendsto_limsup_le_feDeepRitzExtendedL2 {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ))
    (hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hRecAll : HasDiscreteRecoveryAll hOmega S hLip V_NN f fLp)
    (h : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    ∃ hSeq : ℕ → Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      Tendsto hSeq atTop (𝓝 h) ∧
        limsup (fun ℓ ↦ feDeepRitzExtendedL2 hOmega S hLip V_NN f ℓ (hSeq ℓ)) atTop ≤
          dirichletExtendedL2 fLp h := by
  by_cases hmem : h ∈ Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2))
  · obtain ⟨v, rfl⟩ := hmem
    rw [dirichletExtendedL2_valueL]
    have hrec := (hasDiscreteRecoveryAll_iff hOmega S hLip V_NN f fLp).mp hRecAll v
    rw [hasDiscreteRecoveryAt_iff] at hrec
    rcases hrec with ⟨wSeq, hwMem, hwInterp, hwEnergy⟩
    let hSeq (ℓ : ℕ) := TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (wSeq ℓ))
    have hhTend : Tendsto hSeq atTop (𝓝 (TauCeti.W1p0.valueL v)) := by
      rw [TauCeti.W1p0.valueL_apply,
        ← TauCeti.W1p.valueL_apply (v : TauCeti.W1p volume Omega 2)]
      exact ((TauCeti.W1p.valueL.continuous.tendsto _).comp hwInterp).congr fun ℓ ↦
        TauCeti.W1p.valueL_apply _
    have hETend : Tendsto
        (fun ℓ ↦ (feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (wSeq ℓ) : EReal)) atTop
        (𝓝 (dirichletEnergy fLp (v : TauCeti.W1p volume Omega 2) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hwEnergy
    refine ⟨hSeq, hhTend, ?_⟩
    exact (limsup_le_limsup (Filter.Eventually.of_forall fun ℓ ↦
      feDeepRitzExtendedL2_le hOmega S hLip V_NN f ℓ (hwMem ℓ))).trans_eq hETend.limsup_eq
  · rw [dirichletExtendedL2_of_not_mem_range fLp hmem]
    exact ⟨fun _ ↦ h, tendsto_const_nhds, le_top⟩

/-- Canonical `\Gamma`-convergence (`TauCeti.TendstoGamma`) of `feDeepRitzExtendedL2` to
`dirichletExtendedL2` on `L^2(\Omega)` under `HasDiscreteRecoveryAll`. -/
theorem tendstoGamma_feDeepRitzExtendedL2 {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} (S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ))
    (hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Tendsto diamBound atTop (𝓝 0))
    (V_NN : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    (hRecAll : HasDiscreteRecoveryAll hOmega S hLip V_NN f fLp) :
    TauCeti.TendstoGamma (feDeepRitzExtendedL2 hOmega S hLip V_NN f)
      (dirichletExtendedL2 fLp) :=
  ⟨fun _ _ hhTend ↦ tendstoGamma_le_liminf_feDeepRitzExtendedL2 hOmega hzero hNodal hSupp
      hDiam hDiamTend V_NN hf hfLp hhTend,
    exists_tendsto_limsup_le_feDeepRitzExtendedL2 hOmega S hLip V_NN f fLp hRecAll⟩

end ExtendedGammaConvergence

/-! ### 3. Convergence of Discrete Minimizers (`\eqref{ConvOfDiscrMinE}`, Remarks 2.1 & 2.2) -/

section MinimizerConvergence

private lemma exists_lower_bound_feDeepRitzEnergy {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hdof : ∀ ℓ i, (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M_f : ℝ} (hM_f : 0 ≤ M_f)
    (hfBound : ∀ x ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))), |f x| ≤ M_f)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {C₁ : ℝ}
    (hNormBound : ∀ ℓ, ‖(S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)‖ ≤ C₁) :
    ∃ M_low : ℝ, ∀ ℓ, -M_low ≤ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ) := by
  let M_low : ℝ := C_nodal * M_f *
    (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ) * C₁
  refine ⟨M_low, fun ℓ ↦ ?_⟩
  have hProd := abs_setIntegral_interp_mul_le hOmega (hNodal ℓ) (hdof ℓ) hfBound (uSeq ℓ)
  have hValLe : ‖TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))‖ ≤ C₁ := by
    have hsq : ‖TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))‖ ^ 2 ≤
        ‖(S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)‖ ^ 2 := by
      rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
      linarith [sq_nonneg ‖TauCeti.W1p.gradient ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))‖]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hrt
    exact hrt.trans (hNormBound ℓ)
  have hC_pos := ((hasNodalL1ToL2Bound_iff hOmega (S 0) (hLip 0) C_nodal).mp (hNodal 0)).1
  have hCoeff : 0 ≤ C_nodal * M_f *
      (volume (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))).toReal ^ (1 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg hC_pos.le hM_f) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hIntLe : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      (S ℓ).interp (fun y ↦ f y * uSeq ℓ y) x ≤ M_low :=
    (le_abs_self _).trans (hProd.trans (mul_le_mul_of_nonneg_left hValLe hCoeff))
  rw [feDeepRitzEnergy_def]
  have hGradNN : 0 ≤ (1 / 2 : ℝ) *
      ‖TauCeti.W1p.gradient ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  linarith [hIntLe, hGradNN]

private lemma w1p0_coe_eq_of_gradient_sub_sq_zero {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {R : ℝ} (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 R)
    {uTilde u : TauCeti.W1p0 volume Omega 2}
    (hGradSq0 : ‖TauCeti.W1p.gradient ((uTilde : TauCeti.W1p volume Omega 2) -
      (u : TauCeti.W1p volume Omega 2))‖ ^ 2 = 0) :
    (uTilde : TauCeti.W1p volume Omega 2) = (u : TauCeti.W1p volume Omega 2) := by
  let uTW : TauCeti.W1p volume Omega 2 := uTilde
  let uW : TauCeti.W1p volume Omega 2 := u
  have hGrad0 : ‖TauCeti.W1p.gradient (uTW - uW)‖ = 0 := sq_eq_zero_iff.mp hGradSq0
  have hd0 : uTW - uW ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.sub_mem uTilde.2 u.2
  have hPoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball hd0
  rw [hGrad0, mul_zero] at hPoinc
  have hVal0 : TauCeti.W1p.value (uTW - uW) = 0 := norm_le_zero_iff.mp hPoinc
  rw [← TauCeti.W1p.valueL_apply, map_sub, sub_eq_zero, TauCeti.W1p.valueL_apply,
    TauCeti.W1p.valueL_apply] at hVal0
  exact TauCeti.W1p.ext_value hVal0

private lemma extract_subseq_w1p0_weak_l2 {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {C₁ : ℝ}
    (hNormBound : ∀ ℓ, ‖(S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)‖ ≤ C₁)
    (φ : ℕ → ℕ) :
    ∃ (ψ : ℕ → ℕ) (x : TauCeti.W1p0 volume Omega 2),
      StrictMono ψ ∧
      Tendsto (fun j ↦ TauCeti.W1p.value ((S (φ (ψ j))).interpW1p hOmega (hLip (φ (ψ j)))
          (uSeq (φ (ψ j))))) atTop
        (𝓝 (TauCeti.W1p.value (x : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          ((S (φ (ψ j))).interpW1p hOmega (hLip (φ (ψ j))) (uSeq (φ (ψ j))))) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (x : TauCeti.W1p volume Omega 2))) := by
  let u1 (k : ℕ) : TauCeti.W1p volume Omega 2 :=
    (S (φ k)).interpW1p hOmega (hLip (φ k)) (uSeq (φ k))
  have hbdd1 : Bornology.IsBounded (Set.range u1) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C₁, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hNormBound (φ k)
  have hWeakEx : ∃ (x : TauCeti.W1p volume Omega 2) (ψ₁ : ℕ → ℕ), StrictMono ψ₁ ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (u1 (ψ₁ j))) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) x)) :=
    TauCeti.W1p.exists_subseq_tendsto_toWeakSpace (p := 2) (by norm_num) (by norm_num) hbdd1
  rcases hWeakEx with ⟨x, ψ₁, hψ₁, hWeak₁⟩
  have huMem : ∀ j, u1 (ψ₁ j) ∈ TauCeti.w1p0Submodule volume Omega 2 := fun j ↦
    (S (φ (ψ₁ j))).interpW1p_mem_w1p0Submodule hOmega (hLip (φ (ψ₁ j)))
      (hzero (φ (ψ₁ j))) (uSeq (φ (ψ₁ j)))
  have hwsc : TauCeti.IsWeakSeqClosed
      (TauCeti.w1p0Submodule volume Omega 2 : Set (TauCeti.W1p volume Omega 2)) :=
    (TauCeti.w1p0Submodule volume Omega 2).isClosed.isWeakSeqClosed_of_convex
      (TauCeti.w1p0Submodule volume Omega 2).convex
  have hxMem : x ∈ TauCeti.w1p0Submodule volume Omega 2 :=
    (TauCeti.isWeakSeqClosed_iff.mp hwsc) huMem hWeak₁
  let u0 (j : ℕ) : TauCeti.W1p0 volume Omega 2 := ⟨u1 (ψ₁ j), huMem j⟩
  have hbdd0 : Bornology.IsBounded (Set.range u0) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C₁, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hNormBound (φ (ψ₁ j))
  have hComp : IsCompactOperator
      (TauCeti.W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)) :=
    TauCeti.W1p0.isCompactOperator_valueL (by norm_num) hOmega
  have hSubKEx := hComp.image_subset_compact_of_bounded hbdd0
  rcases hSubKEx with ⟨K, hK, hSubK⟩
  have hTendEx := hK.tendsto_subseq fun j ↦ hSubK ⟨u0 j, mem_range_self j, rfl⟩
  rcases hTendEx with ⟨hLim, -, ψ₂, hψ₂, hStrong₂⟩
  have hStrong₂' : Tendsto (fun m ↦ TauCeti.W1p.value (u1 (ψ₁ (ψ₂ m)))) atTop (𝓝 hLim) := by
    have heq : (fun m ↦ TauCeti.W1p.value (u1 (ψ₁ (ψ₂ m)))) =
        fun m ↦ TauCeti.W1p0.valueL (u0 (ψ₂ m)) :=
      funext fun m ↦ (TauCeti.W1p0.valueL_apply (u0 (ψ₂ m))).symm
    rwa [heq]
  have hhLimEq : TauCeti.W1p.value x = hLim :=
    value_eq_of_tendsto_toWeakSpace_and_value (hWeak₁.comp hψ₂.tendsto_atTop) hStrong₂'
  refine ⟨fun m ↦ ψ₁ (ψ₂ m), ⟨x, hxMem⟩, hψ₁.comp hψ₂, ?_, hWeak₁.comp hψ₂.tendsto_atTop⟩
  rw [hhLimEq]
  exact hStrong₂'

private lemma extract_subseq_single_recovery_core {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {R : ℝ} (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 R)
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Tendsto diamBound atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : TauCeti.W1p0 volume Omega 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 fLp u)
    {wSeq uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hwEnergy : Tendsto (fun ℓ ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (wSeq ℓ)) atTop
      (𝓝 (dirichletEnergy fLp (u : TauCeti.W1p volume Omega 2))))
    (hMinLe : ∀ ℓ, feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ) ≤
      feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (wSeq ℓ))
    {θ : ℕ → ℕ} (hθ : StrictMono θ)
    {uTilde : TauCeti.W1p0 volume Omega 2} {eLim : ℝ}
    (hValθ : Tendsto
      (fun r ↦ TauCeti.W1p.value ((S (θ r)).interpW1p hOmega (hLip (θ r)) (uSeq (θ r))))
      atTop (𝓝 (TauCeti.W1p.value (uTilde : TauCeti.W1p volume Omega 2))))
    (hETend : Tendsto
      (fun r ↦ feDeepRitzEnergy hOmega (S (θ r)) (hLip (θ r)) f (uSeq (θ r)))
      atTop (𝓝 eLim)) :
    (uTilde : TauCeti.W1p volume Omega 2) = (u : TauCeti.W1p volume Omega 2) ∧
      eLim = dirichletEnergy fLp (u : TauCeti.W1p volume Omega 2) := by
  let uW : TauCeti.W1p volume Omega 2 := u
  have heLimLe : eLim ≤ dirichletEnergy fLp uW :=
    le_of_tendsto_of_tendsto hETend (hwEnergy.comp hθ.tendsto_atTop)
      (Filter.Eventually.of_forall fun r ↦ hMinLe (θ r))
  have hLiminfθ : (dirichletEnergy fLp (uTilde : TauCeti.W1p volume Omega 2) : EReal) ≤
      liminf (fun r ↦ (feDeepRitzEnergy hOmega (S (θ r)) (hLip (θ r)) f (uSeq (θ r)) : EReal))
        atTop :=
    feDeepRitz_liminf_ineq hOmega (fun r ↦ hzero (θ r)) (fun r ↦ hNodal (θ r))
      (fun r ↦ hSupp (θ r)) (fun r i ↦ hDiam (θ r) i) (hDiamTend.comp hθ.tendsto_atTop) hf hfLp
      uTilde hValθ
  have hELiminfEq : liminf
      (fun r ↦ (feDeepRitzEnergy hOmega (S (θ r)) (hLip (θ r)) f (uSeq (θ r)) : EReal))
      atTop = (eLim : EReal) :=
    ((continuous_coe_real_ereal.tendsto eLim).comp hETend).liminf_eq
  rw [hELiminfEq] at hLiminfθ
  have hDirLe : dirichletEnergy fLp (uTilde : TauCeti.W1p volume Omega 2) ≤ eLim :=
    EReal.coe_le_coe_iff.mp hLiminfθ
  have hGap := dirichletEnergy_sub_eq_of_isWeakSolutionDirichlet hu uTilde.2
  have hGradSq0 : ‖TauCeti.W1p.gradient ((uTilde : TauCeti.W1p volume Omega 2) - uW)‖ ^ 2 = 0 := by
    have hnn := sq_nonneg ‖TauCeti.W1p.gradient ((uTilde : TauCeti.W1p volume Omega 2) - uW)‖
    linarith [hDirLe, heLimLe, hGap, hnn]
  have heLimEq : eLim = dirichletEnergy fLp uW := by
    linarith [hDirLe, heLimLe, hGap, hGradSq0]
  have huTildeEq : (uTilde : TauCeti.W1p volume Omega 2) = uW :=
    w1p0_coe_eq_of_gradient_sub_sq_zero hball hGradSq0
  exact ⟨huTildeEq, heLimEq⟩

private lemma extract_subseq_single_recovery {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {R : ℝ} (hball : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball 0 R)
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Tendsto diamBound atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : TauCeti.W1p0 volume Omega 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 fLp u)
    {wSeq uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hwEnergy : Tendsto (fun ℓ ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (wSeq ℓ)) atTop
      (𝓝 (dirichletEnergy fLp (u : TauCeti.W1p volume Omega 2))))
    (hMinLe : ∀ ℓ, feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ) ≤
      feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (wSeq ℓ))
    {C₁ M_low C_E : ℝ}
    (hNormBound : ∀ ℓ, ‖(S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)‖ ≤ C₁)
    (hELower : ∀ ℓ, -M_low ≤ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ))
    (hEUpper : ∀ ℓ, feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ) ≤ C_E)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun r ↦ TauCeti.W1p.value ((S (φ (ψ r))).interpW1p hOmega (hLip (φ (ψ r)))
          (uSeq (φ (ψ r))))) atTop
        (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun r ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          ((S (φ (ψ r))).interpW1p hOmega (hLip (φ (ψ r))) (uSeq (φ (ψ r))))) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun r ↦ feDeepRitzEnergy hOmega (S (φ (ψ r))) (hLip (φ (ψ r))) f (uSeq (φ (ψ r))))
        atTop (𝓝 (dirichletEnergy fLp (u : TauCeti.W1p volume Omega 2))) := by
  have hW1 := extract_subseq_w1p0_weak_l2 hOmega hzero hNormBound φ
  rcases hW1 with ⟨ψ₀, uTilde, hψ₀, hVal₀, hWeak₀⟩
  have hE1 := isCompact_Icc.tendsto_subseq
    (x := fun m ↦ feDeepRitzEnergy hOmega (S (φ (ψ₀ m))) (hLip (φ (ψ₀ m))) f
      (uSeq (φ (ψ₀ m))))
    fun m ↦ ⟨hELower _, hEUpper _⟩
  rcases hE1 with ⟨eLim, -, ψ₃, hψ₃, hETend₃⟩
  let ψ : ℕ → ℕ := fun r ↦ ψ₀ (ψ₃ r)
  have hψ : StrictMono ψ := hψ₀.comp hψ₃
  have hθ : StrictMono (fun r ↦ φ (ψ r)) := hφ.comp hψ
  have hValθ : Tendsto
      (fun r ↦ TauCeti.W1p.value ((S (φ (ψ r))).interpW1p hOmega (hLip (φ (ψ r))) (uSeq (φ (ψ r)))))
      atTop (𝓝 (TauCeti.W1p.value (uTilde : TauCeti.W1p volume Omega 2))) :=
    hVal₀.comp hψ₃.tendsto_atTop
  have hWeakθ : Tendsto
      (fun r ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
        ((S (φ (ψ r))).interpW1p hOmega (hLip (φ (ψ r))) (uSeq (φ (ψ r)))))
      atTop
      (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (uTilde : TauCeti.W1p volume Omega 2))) :=
    hWeak₀.comp hψ₃.tendsto_atTop
  have hCore := extract_subseq_single_recovery_core hOmega hball hzero hNodal hSupp hDiam hDiamTend
    hf hfLp hu hwEnergy hMinLe hθ hValθ hETend₃
  rcases hCore with ⟨h1, h2⟩
  refine ⟨ψ, hψ, ?_, ?_, ?_⟩
  · exact (congrArg (fun z : TauCeti.W1p volume Omega 2 ↦
      Tendsto (fun r ↦ TauCeti.W1p.value ((S (φ (ψ r))).interpW1p hOmega (hLip (φ (ψ r)))
        (uSeq (φ (ψ r))))) atTop (𝓝 (TauCeti.W1p.value z))) h1).mp hValθ
  · exact (congrArg (fun z : TauCeti.W1p volume Omega 2 ↦
      Tendsto (fun r ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
        ((S (φ (ψ r))).interpW1p hOmega (hLip (φ (ψ r))) (uSeq (φ (ψ r))))) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) z))) h1).mp hWeakθ
  · exact (congrArg (fun e : ℝ ↦
      Tendsto (fun r ↦ feDeepRitzEnergy hOmega (S (φ (ψ r))) (hLip (φ (ψ r))) f (uSeq (φ (ψ r))))
        atTop (𝓝 e)) h2).mp hETend₃

private lemma tendsto_of_subseq_subseq_gamma {X : Type*} [TopologicalSpace X] {x : ℕ → X} {a : X}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun j ↦ x (φ (ψ j))) atTop (𝓝 a)) :
    Tendsto x atTop (𝓝 a) := by
  by_contra hnot
  rw [Filter.Tendsto, Filter.le_def] at hnot
  push Not at hnot
  obtain ⟨U, hU, hnotEv⟩ := hnot
  have hfreq : ∃ᶠ n in atTop, x n ∉ U :=
    fun hEv ↦ hnotEv (hEv.mono fun _ hn ↦ Classical.not_not.mp hn)
  obtain ⟨φ, hφ, hφOut⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, _, hTend⟩ := h φ hφ
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hTend.eventually hU)
  exact hφOut (ψ J) (hJ J le_rfl)

/-- Adaptive / single-target convergence of discrete FE-Deep-Ritz minimizers
(Remark `\label{Rmk:NNapproximation}`, `L988–L998`, and Remark `\label{adapt_conv}`,
`L1329–L1338`): assuming `HasDiscreteRecoveryAt` **only** at the exact weak solution `u`,
any sequence `u_\ell \in V_\ell` of discrete minimizers satisfies `I_{\S_{h(\ell)}} u_\ell \to u`
strongly in `L^2(\Omega)`, `I_{\S_{h(\ell)}} u_\ell \rightharpoonup u` weakly in `H^1(\Omega)`,
and `\mathcal{E}_\ell(u_\ell) \to \mathcal{E}(u)`. -/
theorem tendsto_feDeepRitz_minimizers_of_single_recovery {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Tendsto diamBound atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : TauCeti.W1p0 volume Omega 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 fLp u)
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ)}
    (hRec : HasDiscreteRecoveryAt hOmega S hLip V_NN f fLp u)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hMin : ∀ ℓ, IsFEDeepRitzMinimizer hOmega (S ℓ) (hLip ℓ) f (V_NN ℓ) (uSeq ℓ)) :
    Tendsto (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))) atTop
        (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun ℓ ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun ℓ ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ)) atTop
        (𝓝 (dirichletEnergy fLp (u : TauCeti.W1p volume Omega 2))) := by
  have hBallEx := hOmega.subset_ball_lt 0 0
  rcases hBallEx with ⟨R, _, hball⟩
  have hfB := exists_nonneg_bound_of_continuousOn_closure hOmega hf
  rcases hfB with ⟨M_f, hM_f, hfBound⟩
  have hdof : ∀ ℓ i,
      (S ℓ).dofNode i ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    fun ℓ i ↦ (hSupp ℓ).supp_subset i ((hSupp ℓ).dof_mem i)
  have hRec' := (hasDiscreteRecoveryAt_iff hOmega S hLip V_NN f fLp u).mp hRec
  rcases hRec' with ⟨wSeq, hwMem, _, hwEnergy⟩
  have hMinLe : ∀ ℓ, feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ) ≤
      feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (wSeq ℓ) := fun ℓ ↦
    ((isFEDeepRitzMinimizer_iff hOmega (S ℓ) (hLip ℓ) f (V_NN ℓ) (uSeq ℓ)).mp (hMin ℓ)).2
      (hwMem ℓ)
  have hCEEx := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hwEnergy)
  rcases hCEEx with ⟨C_E, hCE⟩
  have hEUpper : ∀ ℓ, feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ) ≤ C_E := fun ℓ ↦
    (hMinLe ℓ).trans ((le_abs_self _).trans (hCE _ (mem_range_self ℓ)))
  have hCoerEx := prop_equicoercivity_of_fe_energy hOmega hzero hNodal hdof hM_f hfBound hEUpper
  rcases hCoerEx with ⟨C₁, _, hNormBound⟩
  have hLowEx := exists_lower_bound_feDeepRitzEnergy hOmega hNodal hdof hM_f hfBound hNormBound
  rcases hLowEx with ⟨M_low, hELower⟩
  have hSub : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun r ↦ TauCeti.W1p.value ((S (φ (ψ r))).interpW1p hOmega (hLip (φ (ψ r)))
          (uSeq (φ (ψ r))))) atTop
        (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun r ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          ((S (φ (ψ r))).interpW1p hOmega (hLip (φ (ψ r))) (uSeq (φ (ψ r))))) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun r ↦ feDeepRitzEnergy hOmega (S (φ (ψ r))) (hLip (φ (ψ r))) f (uSeq (φ (ψ r))))
        atTop (𝓝 (dirichletEnergy fLp (u : TauCeti.W1p volume Omega 2))) :=
    fun φ hφ ↦ extract_subseq_single_recovery hOmega hball hzero hNodal hSupp hDiam hDiamTend hf
      hfLp hu hwEnergy hMinLe hNormBound hELower hEUpper φ hφ
  refine ⟨tendsto_of_subseq_subseq_gamma
      (x := fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)))
      (a := TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)) fun φ hφ ↦ ?_,
    tendsto_of_subseq_subseq_gamma
      (x := fun ℓ ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
        ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ)))
      (a := toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (u : TauCeti.W1p volume Omega 2))
      fun φ hφ ↦ ?_,
    tendsto_of_subseq_subseq_gamma
      (x := fun ℓ ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ))
      (a := dirichletEnergy fLp (u : TauCeti.W1p volume Omega 2)) fun φ hφ ↦ ?_⟩
  · have hP := hSub φ hφ
    exact ⟨hP.choose, hP.choose_spec.1, hP.choose_spec.2.1⟩
  · have hP := hSub φ hφ
    exact ⟨hP.choose, hP.choose_spec.1, hP.choose_spec.2.2.1⟩
  · have hP := hSub φ hφ
    exact ⟨hP.choose, hP.choose_spec.1, hP.choose_spec.2.2.2⟩

/-- Global-recovery minimizer convergence corollary (`\eqref{ConvOfDiscrMinE}`, `L1296–L1324`). -/
theorem tendsto_feDeepRitz_minimizers_of_all_recovery {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDof : ℕ → ℕ} {S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ)}
    {hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Tendsto diamBound atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : TauCeti.W1p0 volume Omega 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 fLp u)
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ)}
    (hRecAll : HasDiscreteRecoveryAll hOmega S hLip V_NN f fLp)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hMin : ∀ ℓ, IsFEDeepRitzMinimizer hOmega (S ℓ) (hLip ℓ) f (V_NN ℓ) (uSeq ℓ)) :
    Tendsto (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))) atTop
        (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun ℓ ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun ℓ ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ)) atTop
        (𝓝 (dirichletEnergy fLp (u : TauCeti.W1p volume Omega 2))) :=
  tendsto_feDeepRitz_minimizers_of_single_recovery hOmega hzero hNodal hSupp hDiam hDiamTend hf
    hfLp hu ((hasDiscreteRecoveryAll_iff hOmega S hLip V_NN f fLp).mp hRecAll u) hMin

/-- Theorem 2.1 (`\label{Thrm:Gamma_funct}`) Case 1 (`V_\ell \subset H^2(\Omega)`):
under `\underline{h}_{E,\ell}^{-1/2} (\tilde{\beta}_\ell^{[2,0,\infty]})^{1 - 2\varepsilon} \le C`,
discrete FE-Deep-Ritz minimizers converge strongly in `L^2(\Omega)`, weakly in `H^1(\Omega)`,
and in energy to the exact Poisson–Dirichlet solution `u`. -/
theorem theorem_convergence_of_discrete_minimizers_case1 {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDofTilde numDof : ℕ → ℕ}
    (S_tilde : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDofTilde ℓ))
    (hLipTilde : ∀ ℓ,
      (S_tilde ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ))
    (hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Tendsto diamBound atTop (𝓝 0))
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ)}
    {hMin hMax βTilde βInf : ℕ → ℝ}
    (hhMin : ∀ ℓ, 0 < hMin ℓ) (hhMax0 : Tendsto hMax atTop (𝓝 0))
    (hβInf_nn : ∀ ℓ, 0 ≤ βInf ℓ)
    {ε C_mesh : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hMeshNN : ∀ ℓ, (hMin ℓ) ^ (-(1 / 2 : ℝ)) * (βInf ℓ) ^ (1 - 2 * ε) ≤ C_mesh)
    (hNN : HasCoherentH2NNTestApprox Omega V_NN βTilde βInf)
    {C_FE : ℝ} (hFE : ∀ ℓ (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      (u2 : TauCeti.Wkp volume Omega 2 2),
      HasSobolevRep Omega 2 2 g u2 →
      ‖TauCeti.Wkp.firstOrder 1 u2 - (S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) g‖ ≤
        C_FE * hMax ℓ * wkpSeminorm 1 u2)
    {C_bdry : ℝ} (hBdry : ∀ ℓ, HasBoundaryCutoffBound hOmega (S_tilde ℓ) (hLipTilde ℓ)
      (S ℓ) (hLip ℓ) (hMin ℓ) C_bdry)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : TauCeti.W1p0 volume Omega 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 fLp u)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hMin : ∀ ℓ, IsFEDeepRitzMinimizer hOmega (S ℓ) (hLip ℓ) f (V_NN ℓ) (uSeq ℓ)) :
    Tendsto (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))) atTop
        (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun ℓ ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun ℓ ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ)) atTop
        (𝓝 (dirichletEnergy fLp (u : TauCeti.W1p volume Omega 2))) :=
  tendsto_feDeepRitz_minimizers_of_all_recovery hOmega hzero hNodal hSupp hDiam hDiamTend hf hfLp
    hu (hasDiscreteRecoveryAll_case1 hOmega S_tilde hLipTilde S hLip hNodal hSupp hDiam hDiamTend
      hhMin hhMax0 hβInf_nn hε0 hε1 hMeshNN hNN hFE hBdry hf hfLp) hMin

/-- Theorem 2.1 (`\label{Thrm:Gamma_funct}`) Case 2 (Lipschitz / ReLU neural networks via Clément
quasi-interpolation): under `ClementCellCover` and
`\underline{h}_{E,\ell}^{-1/2} (\tilde{\beta}_\ell^{[2,0,\infty]})^{1 - 2\varepsilon} \le C`,
discrete FE-Deep-Ritz minimizers converge strongly in `L^2(\Omega)`, weakly in `H^1(\Omega)`,
and in energy to the exact Poisson–Dirichlet solution `u`. -/
theorem theorem_convergence_of_discrete_minimizers_case2 {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {numDofTilde numDof : ℕ → ℕ}
    (S_tilde : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDofTilde ℓ))
    (hLipTilde : ∀ ℓ,
      (S_tilde ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (suppTilde : ∀ ℓ, NodalSupportFamily (S_tilde ℓ) Omega)
    {numCells : ℕ → ℕ} {maxOverlap : ℕ} {C_inv : ℝ}
    (M : ∀ ℓ, ClementCellCover hOmega (S_tilde ℓ) (hLipTilde ℓ) (suppTilde ℓ)
      (numCells ℓ) maxOverlap C_inv)
    {C_Clem : ℝ} (hClem : ∀ (ℓ : ℕ) {K : ℝ≥0} {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      (hh : LipschitzOnWith K h (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))),
      ‖clementInterpW1p hOmega (S_tilde ℓ) (hLipTilde ℓ) (suppTilde ℓ) h‖ ≤
        C_Clem * ‖w1pOfLipschitzOn hOmega hh‖)
    (S : (ℓ : ℕ) → LagrangeFESpace (n + 1) (numDof ℓ))
    (hLip : ∀ ℓ,
      (S ℓ).HasLipschitzBasisOn (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hzero : ∀ ℓ, (S ℓ).VanishesOnFrontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {C_nodal : ℝ} (hNodal : ∀ ℓ, HasNodalL1ToL2Bound hOmega (S ℓ) (hLip ℓ) C_nodal)
    (hSupp : ∀ ℓ, NodalSupportFamily (S ℓ) Omega)
    {diamBound : ℕ → ℝ} (hDiam : ∀ ℓ i, Metric.diam ((hSupp ℓ).supp i) ≤ diamBound ℓ)
    (hDiamTend : Tendsto diamBound atTop (𝓝 0))
    {V_NN : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)) → ℝ)}
    {hMin hMax βLip βInf : ℕ → ℝ}
    (hhMin : ∀ ℓ, 0 < hMin ℓ) (hhMax0 : Tendsto hMax atTop (𝓝 0))
    (hβInf_nn : ∀ ℓ, 0 ≤ βInf ℓ)
    {ε C_mesh : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hMeshNN : ∀ ℓ, (hMin ℓ) ^ (-(1 / 2 : ℝ)) * (βInf ℓ) ^ (1 - 2 * ε) ≤ C_mesh)
    (hNN : HasCoherentLipNNTestApprox Omega V_NN βLip βInf)
    {C_FE : ℝ} (hFE : ∀ ℓ (φ : 𝓓(Omega, ℝ)),
      ‖TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ -
        (S_tilde ℓ).interpW1p hOmega (hLipTilde ℓ) φ‖ ≤
        C_FE * hMax ℓ * wkpSeminorm 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ))
    {C_bdry : ℝ} (hBdry : ∀ ℓ, HasBoundaryCutoffBound hOmega (S_tilde ℓ) (hLipTilde ℓ)
      (S ℓ) (hLip ℓ) (hMin ℓ) C_bdry)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {fLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hfLp : (fLp : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] f)
    {u : TauCeti.W1p0 volume Omega 2}
    (hu : TauCeti.PDE.IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 fLp u)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hMin : ∀ ℓ, IsFEDeepRitzMinimizer hOmega (S ℓ) (hLip ℓ) f (V_NN ℓ) (uSeq ℓ)) :
    Tendsto (fun ℓ ↦ TauCeti.W1p.value ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))) atTop
        (𝓝 (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun ℓ ↦ toWeakSpace ℝ (TauCeti.W1p volume Omega 2)
          ((S ℓ).interpW1p hOmega (hLip ℓ) (uSeq ℓ))) atTop
        (𝓝 (toWeakSpace ℝ (TauCeti.W1p volume Omega 2) (u : TauCeti.W1p volume Omega 2))) ∧
      Tendsto (fun ℓ ↦ feDeepRitzEnergy hOmega (S ℓ) (hLip ℓ) f (uSeq ℓ)) atTop
        (𝓝 (dirichletEnergy fLp (u : TauCeti.W1p volume Omega 2))) :=
  tendsto_feDeepRitz_minimizers_of_all_recovery hOmega hzero hNodal hSupp hDiam hDiamTend hf hfLp
    hu (hasDiscreteRecoveryAll_case2 hOmega S_tilde hLipTilde suppTilde M hClem S hLip hzero
      hNodal hSupp hDiam hDiamTend hhMin hhMax0 hβInf_nn hε0 hε1 hMeshNN hNN hFE hBdry hf hfLp)
    hMin

end MinimizerConvergence

end Papers.arxiv_2409_08362
