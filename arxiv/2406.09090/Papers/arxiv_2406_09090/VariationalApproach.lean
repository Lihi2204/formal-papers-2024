module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petru Jebelean, "Potential systems with
   singular $\Phi$-Laplacian", arXiv:2406.09090, https://arxiv.org/abs/2406.09090, DOI:
   https://doi.org/10.1142/s0219199725500415. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09090.AuxiliaryProblem
public import Papers.arxiv_2406_09090.VariationalFunctional

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Variational Inequality, Auxiliary Minimization, and Critical Points

Auxiliary quadratic energy functional $E$, variational inequality and unique global minimization
characterization of $[\mathcal{P}_{\partial j}(h)]$ (Proposition 3.1), and proof that every Szulkin
critical point of $\mathcal{E} = \Psi + J + \mathcal{F}$ solves problem (1.1)–(1.2)
(Theorem 3.2) from Section 3 of Petru Jebelean, *Potential systems with singular $\phi$-Laplacian*,
`arXiv:2406.09090v1` (`main.tex`, lines 517–600). All
declarations are proved under standard Lean axioms.

## Main declarations

- **Auxiliary energy functional**: `auxEnergyFunctional`, `auxEnergyFunctional_def`,
  `auxEnergyFunctional_apply`, `auxEnergyFunctional_ne_bot`, `effectiveDomain_auxEnergyFunctional`.
- **Proposition 3.1 (`\label{minim}`, `\label{varinequality}`, `\label{estimA}`)**:
  `prop_3_1_estimA`, `prop_3_1_varinequality_toReal`, `prop_3_1_varinequality`,
  `prop_3_1_varinequality_le`, `isAuxSolution_iff_varinequality`,
  `isAuxSolution_iff_varinequality_le`, `prop_3_1_unique_varinequality`,
  `prop_3_1_unique_minimizer`, `isAuxSolution_iff_isMinOn_auxEnergyFunctional`.
- **Theorem 3.2 (`\label{critpoint}`)**: `thm_3_2_critpoint`.

## Source correspondence

- Auxiliary functional $E$ and Proposition 3.1 `\label{minim}`, `\label{varinequality}`,
  `\label{estimA}` (`main.tex` lines 517–563): `auxEnergyFunctional`, `prop_3_1_estimA`,
  `prop_3_1_varinequality_toReal`, `prop_3_1_varinequality`, `prop_3_1_unique_varinequality`,
  `prop_3_1_unique_minimizer`, `isAuxSolution_iff_isMinOn_auxEnergyFunctional`.
- Theorem 3.2 `\label{critpoint}` (`main.tex` lines 592–600): `thm_3_2_critpoint`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_09090

open Filter MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Auxiliary Quadratic Energy Functional $E$ -/

/-- Auxiliary variational functional
$E(v) = \Psi(v) + J(v) + \frac{1}{2} \|v\|_{L^2}^2 - \int_0^T \langle h \mid v \rangle$
associated with $[\mathcal{P}_{\partial j}(h)]$ (`\label{minim}`, `main.tex` line 524). -/
noncomputable def auxEnergyFunctional {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (h v : PathSpace T N) : EReal :=
  psiFunctional T a Φ v + jFunctional hT j v +
    (((1 / 2 : ℝ) * l2NormSq T v -
      ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T v t⟫_ℝ : ℝ) : EReal)

theorem auxEnergyFunctional_def {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (h v : PathSpace T N) :
    auxEnergyFunctional hT a Φ j h v = psiFunctional T a Φ v + jFunctional hT j v +
      (((1 / 2 : ℝ) * l2NormSq T v -
        ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T v t⟫_ℝ : ℝ) : EReal) := by
  unfold auxEnergyFunctional; rfl

@[simp, grind =] theorem auxEnergyFunctional_apply {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ)
    (Φ : VecN N → ℝ) (j : EndpointSpace N → EReal) (h v : PathSpace T N) :
    auxEnergyFunctional hT a Φ j h v = psiFunctional T a Φ v + jFunctional hT j v +
      (((1 / 2 : ℝ) * l2NormSq T v -
        ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T v t⟫_ℝ : ℝ) : EReal) :=
  auxEnergyFunctional_def hT a Φ j h v

theorem auxEnergyFunctional_ne_bot {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (h v : PathSpace T N) :
    auxEnergyFunctional hT a Φ j h v ≠ ⊥ := by
  rw [auxEnergyFunctional_def, jFunctional_apply]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.add_ne_bot_iff.mpr
    ⟨psiFunctional_ne_bot T a Φ v, (TauCeti.isProper_iff.mp hj.1).1 (endpointTrace hT v)⟩,
    EReal.coe_ne_bot _⟩

theorem effectiveDomain_auxEnergyFunctional {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (a : ℝ) (Φ : VecN N → ℝ)
    (j : EndpointSpace N → EReal) (h : PathSpace T N) :
    {v : PathSpace T N | auxEnergyFunctional hT a Φ j h v ≠ ⊤} =
      {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT j v ≠ ⊤} := by
  ext v; simp only [Set.mem_ofPred_eq, auxEnergyFunctional_apply]
  cases hv : psiFunctional T a Φ v + jFunctional hT j v with
  | bot => simp
  | coe r => rw [← EReal.coe_add]; exact iff_of_true (EReal.coe_ne_top _) (EReal.coe_ne_top r)
  | top => rw [EReal.top_add_coe]

/-! ### 2. Integration by Parts and Variational Inequality (Proposition 3.1) -/

private lemma intervalIntegrable_potential_sub_of_pos {N : ℕ} {T a : ℝ} (hT : 0 ≤ T)
    (ha : 0 < a) {Φ : VecN N → ℝ} (hΦ_cont : ContinuousOn Φ (Metric.closedBall 0 a))
    {dv : ℝ → VecN N} (hdv_int : IntervalIntegrable dv volume 0 T)
    (hdv_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)), ‖dv t‖ ≤ a) :
    IntervalIntegrable (fun t ↦ Φ (dv t) - Φ 0) volume 0 T := by
  let ρ : VecN N → VecN N := fun y ↦ (a / max a ‖y‖) • y
  have hρ_cont : Continuous ρ := (continuous_const.div (continuous_const.max continuous_norm)
    fun y ↦ (lt_of_lt_of_le ha (le_max_left _ _)).ne').smul continuous_id
  have hρ_mem : ∀ y : VecN N, ρ y ∈ Metric.closedBall 0 a := fun y ↦ by
    have hm : 0 < max a ‖y‖ := lt_of_lt_of_le ha (le_max_left _ _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (div_nonneg ha.le hm.le)]
    calc (a / max a ‖y‖) * ‖y‖ ≤ (a / max a ‖y‖) * max a ‖y‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg ha.le hm.le)
      _ = a := div_mul_cancel₀ _ hm.ne'
  have hρ_id : ∀ y : VecN N, ‖y‖ ≤ a → ρ y = y := fun y hy ↦ by
    dsimp [ρ]; rw [max_eq_left hy, div_self ha.ne', one_smul]
  let g : VecN N → ℝ := fun y ↦ Φ (ρ y) - Φ 0
  have hg_cont : Continuous g := (hΦ_cont.comp_continuous hρ_cont hρ_mem).sub continuous_const
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : VecN N) a).exists_bound_of_continuousOn
    hg_cont.continuousOn
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hae_eq : (fun t ↦ Φ (dv t) - Φ 0) =ᵐ[volume.restrict (Set.Ioc 0 T)] (g ∘ dv) := by
    filter_upwards [hdv_ae] with t ht; dsimp [g]; rw [hρ_id (dv t) ht]
  refine (Integrable.mono' (g := fun _ ↦ M) (integrableOn_const (by simp))
    (hg_cont.comp_aestronglyMeasurable hdv_int.1.aestronglyMeasurable) ?_).congr hae_eq.symm
  filter_upwards [hdv_ae] with t ht
  exact hM (dv t) (by rwa [Metric.mem_closedBall, dist_zero_right])

private lemma intervalIntegrable_inner_continuousOn {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → VecN N} (hf : IntervalIntegrable f volume 0 T)
    {g : ℝ → VecN N} (hg : ContinuousOn g (Set.Icc 0 T)) :
    IntervalIntegrable (fun t ↦ ⟪g t, f t⟫_ℝ) volume 0 T := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at hf ⊢
  have hmeas : AEStronglyMeasurable (fun t ↦ ⟪g t, f t⟫_ℝ) (volume.restrict (Set.Ioc 0 T)) :=
    continuous_inner.comp_aestronglyMeasurable₂
      ((hg.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)) hf.aestronglyMeasurable
  refine (hf.norm.const_mul (max M 0)).mono' hmeas
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((hM t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _)) (norm_nonneg _))

private lemma integral_inner_eq_sum {N : ℕ} {T : ℝ} {f g : ℝ → VecN N} (hint : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ (f t).ofLp i * (g t).ofLp i) volume 0 T) :
    (∫ t in (0 : ℝ)..T, ⟪f t, g t⟫_ℝ) =
      ∑ i : Fin N, ∫ t in (0 : ℝ)..T, (f t).ofLp i * (g t).ofLp i := by
  classical
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    mul_comm ((g _).ofLp _)]
  suffices h : ∀ s : Finset (Fin N), (∫ t in (0 : ℝ)..T, ∑ i ∈ s, (f t).ofLp i * (g t).ofLp i) =
      ∑ i ∈ s, ∫ t in (0 : ℝ)..T, (f t).ofLp i * (g t).ofLp i from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert c t hc ih =>
    have hsum : IntervalIntegrable (fun x ↦ ∑ i ∈ t, (f x).ofLp i * (g x).ofLp i) volume 0 T := by
      clear ih hc; induction t using Finset.induction_on with
      | empty => simp
      | @insert d u hd ih2 =>
        simp only [Finset.sum_insert hd]; exact (hint d).add ih2
    simp only [Finset.sum_insert hc]; rw [intervalIntegral.integral_add (hint c) hsum, ih]

private lemma ac_of_eq_add_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {u du : ℝ → E} (hdu : IntervalIntegrable du volume 0 T)
    (hprim : ∀ t ∈ Set.Icc 0 T, u t = u 0 + ∫ s in (0 : ℝ)..t, du s) :
    AbsolutelyContinuousOnInterval u 0 T := by
  refine ((hdu.absolutelyContinuousOnInterval_intervalIntegral'
    (Set.uIcc_of_le hT ▸ Set.left_mem_Icc.mpr hT)).add
    (((LipschitzWith.const (u 0)).lipschitzOnWith
      (s := Set.uIcc 0 T)).absolutelyContinuousOnInterval)).congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT] at ht; simp [hprim t ht, add_comm]

private lemma ae_hasDerivAt_integral_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E} (hf : IntervalIntegrable f volume 0 T) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
      t ∈ Set.Ioo 0 T ∧ HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f t) t := by
  rcases eq_or_lt_of_le hT with rfl | _
  · simp
  · rw [ae_restrict_iff' measurableSet_Ioc]
    have hnotT : ∀ᵐ t ∂volume, t ∉ ({T} : Set ℝ) :=
      compl_mem_ae_iff.mpr (by simp [measure_singleton T])
    filter_upwards [hf.ae_hasDerivAt_integral, hnotT] with t hft ht_ne ht_mem
    exact ⟨⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 (by simpa using ht_ne)⟩,
      hft (Set.uIcc_of_le hT ▸ ⟨ht_mem.1.le, ht_mem.2⟩) 0
        (Set.uIcc_of_le hT ▸ Set.left_mem_Icc.mpr hT)⟩

/-- Integration by parts for a solution $u$ of $[\mathcal{P}_\gamma(h)]$ paired against any
admissible path $v \in \mathcal{K}$:
$\int_0^T \langle \phi(u'), v' - u' \rangle + \langle \phi(u'(0)), v(0) - u(0) \rangle -
\langle \phi(u'(T)), v(T) - u(T) \rangle = \int_0^T \langle h - u, v - u \rangle$. -/
private lemma auxSolution_ibp {N : ℕ} {T a : ℝ} (hT : 0 < T) {ϕ : VecN N → VecN N}
    {h u : PathSpace T N} {γ : EndpointSpace N → Set (EndpointSpace N)}
    (hu : IsAuxSolution T a ϕ h γ u) {v : PathSpace T N} (hv : v ∈ admissibleSet T a) :
    (∫ t in (0 : ℝ)..T, ⟪ϕ (pathDeriv T u t), pathWeakDeriv T a v t - pathDeriv T u t⟫_ℝ) +
      ⟪ϕ (pathDeriv T u 0), endLeft hT.le v - endLeft hT.le u⟫_ℝ -
      ⟪ϕ (pathDeriv T u T), endRight hT.le v - endRight hT.le u⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪extIcc T h t - extIcc T u t, extIcc T v t - extIcc T u t⟫_ℝ := by
  obtain ⟨hc1, _, hd, hcd, heq, _⟩ := (isAuxSolution_iff_of_pos hT).mp hu
  let f : ℝ → VecN N := ϕ ∘ pathDeriv T u
  let df : ℝ → VecN N := fun t ↦ extIcc T u t - extIcc T h t
  have hdf_eq : ∀ t ∈ Set.Icc 0 T, derivWithin f (Set.Icc 0 T) t = df t := fun t ht ↦ by
    have h1 := heq t ht; dsimp [df]; rw [← h1]; abel
  have hdf_cont : Continuous df := (continuous_extIcc hT.le u).sub (continuous_extIcc hT.le h)
  have hac_f : AbsolutelyContinuousOnInterval f 0 T :=
    ac_of_eq_add_integral hT.le (hdf_cont.intervalIntegrable 0 T) fun t ht ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        (hd.continuousOn.mono (Set.Icc_subset_Icc_right ht.2))
        (fun s hs ↦ (hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2)))
        ((hcd.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      have hcongr : (∫ s in (0 : ℝ)..t, derivWithin f (Set.Icc 0 T) s) =
          ∫ s in (0 : ℝ)..t, df s := intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht.1] at hs; exact hdf_eq s ⟨hs.1, hs.2.trans ht.2⟩
      rw [hcongr] at hftc; rw [hftc]; abel
  have hae_f : ∀ᵐ t, t ∈ Set.uIoc 0 T → HasDerivAt f (df t) t := by
    have hnotT : ∀ᵐ t ∂volume, t ∉ ({T} : Set ℝ) :=
      compl_mem_ae_iff.mpr (by simp [measure_singleton T])
    filter_upwards [hnotT] with t ht_ne ht_mem
    rw [Set.uIoc_of_le hT.le] at ht_mem
    have ht_ioo : t ∈ Set.Ioo 0 T := ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 (by simpa using ht_ne)⟩
    have h1 := (hd t ⟨ht_ioo.1.le, ht_ioo.2.le⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht_ioo.1 ht_ioo.2)
    rwa [hdf_eq t ⟨ht_ioo.1.le, ht_ioo.2.le⟩] at h1
  let g : ℝ → VecN N := fun t ↦ extIcc T v t - extIcc T u t
  let dg : ℝ → VecN N := fun t ↦ pathWeakDeriv T a v t - pathDeriv T u t
  have hdg_int : IntervalIntegrable dg volume 0 T :=
    (intervalIntegrable_pathWeakDeriv T a v).sub (hc1.2.intervalIntegrable_of_Icc hT.le)
  have hg_prim : ∀ t ∈ Set.Icc 0 T, g t = g 0 + ∫ s in (0 : ℝ)..t, dg s := fun t ht ↦ by
    have hv_ftc := extIcc_sub_eq_integral_pathWeakDeriv hv ht
    have hu_ftc := isC1Path_integral_pathDeriv_eq hT hc1 (Set.left_mem_Icc.mpr hT.le) ht ht.1
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2
    have hsplit : (∫ s in (0 : ℝ)..t, dg s) =
        (∫ s in (0 : ℝ)..t, pathWeakDeriv T a v s) - ∫ s in (0 : ℝ)..t, pathDeriv T u s :=
      intervalIntegral.integral_sub ((intervalIntegrable_pathWeakDeriv T a v).mono_set hsub)
        ((hc1.2.intervalIntegrable_of_Icc hT.le).mono_set hsub)
    dsimp [g]; rw [hsplit, ← hv_ftc, ← hu_ftc]; abel
  have hac_g : AbsolutelyContinuousOnInterval g 0 T :=
    ac_of_eq_add_integral hT.le hdg_int hg_prim
  have hae_g : ∀ᵐ t, t ∈ Set.uIoc 0 T → HasDerivAt g (dg t) t := by
    rw [← ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hT.le]
    filter_upwards [ae_hasDerivAt_integral_Ioo hT.le hdg_int] with t ⟨ht_ioo, hft⟩
    exact (hft.const_add (g 0)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht_ioo.1 ht_ioo.2) fun x hx ↦ by
        simp [hg_prim x hx]).symm
  have hcoord : ∀ i : Fin N, (∫ t in (0 : ℝ)..T, (f t).ofLp i * (dg t).ofLp i) =
      (f T).ofLp i * (g T).ofLp i - (f 0).ofLp i * (g 0).ofLp i -
        ∫ t in (0 : ℝ)..T, (df t).ofLp i * (g t).ofLp i := fun i ↦ by
    let proj : VecN N →L[ℝ] ℝ := EuclideanSpace.proj i
    have hf_ac := proj.lipschitzWith.comp_absolutelyContinuousOnInterval hac_f
    have hg_ac := proj.lipschitzWith.comp_absolutelyContinuousOnInterval hac_g
    exact hf_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hg_ac
      (hae_f.mono fun t ht hmem ↦ by
        simpa [proj] using (proj.hasFDerivAt.comp_hasDerivAt t (ht hmem)))
      (hae_g.mono fun t ht hmem ↦ by
        simpa [proj] using (proj.hasFDerivAt.comp_hasDerivAt t (ht hmem)))
  have hi_cont : ∀ i : Fin N, Continuous (fun y : VecN N ↦ y.ofLp i) :=
    fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i
  have hint_lhs : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ (f t).ofLp i * (dg t).ofLp i) volume 0 T := fun i ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hi_cont i).comp_continuousOn hd.continuousOn)
    have hdg_i := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hdg_int
    refine (hdg_i.norm.const_mul (max Mf 0)).mono'
      ((((hi_cont i).comp_continuousOn hd.continuousOn).aestronglyMeasurable
        measurableSet_Icc).mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
        |>.mul ((hi_cont i).comp_aestronglyMeasurable hdg_i.aestronglyMeasurable))
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hMf t ⟨ht.1.le, ht.2⟩).trans (le_max_left _ _))
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p := 2) (dg t) i) (abs_nonneg _) (le_max_right _ _)
  have hint_rhs : ∀ i : Fin N,
      IntervalIntegrable (fun t ↦ (df t).ofLp i * (g t).ofLp i) volume 0 T := fun i ↦
    (((hi_cont i).comp hdf_cont).mul
      ((hi_cont i).comp ((continuous_extIcc hT.le v).sub
        (continuous_extIcc hT.le u)))).intervalIntegrable 0 T
  have hibp : (∫ t in (0 : ℝ)..T, ⟪f t, dg t⟫_ℝ) = ⟪f T, g T⟫_ℝ - ⟪f 0, g 0⟫_ℝ -
      ∫ t in (0 : ℝ)..T, ⟪df t, g t⟫_ℝ := by
    rw [integral_inner_eq_sum hint_lhs, integral_inner_eq_sum hint_rhs]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linarith [hcoord i]
  have hneg : (-∫ t in (0 : ℝ)..T, ⟪df t, g t⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ⟪extIcc T h t - extIcc T u t, g t⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      dsimp only [df]; rw [← inner_neg_left, neg_sub]
  have hg0 : g 0 = endLeft hT.le v - endLeft hT.le u := by
    dsimp [g]; rw [extIcc_of_mem hT.le _ (Set.left_mem_Icc.mpr hT.le),
      extIcc_of_mem hT.le _ (Set.left_mem_Icc.mpr hT.le)]
  have hgT : g T = endRight hT.le v - endRight hT.le u := by
    dsimp [g]; rw [extIcc_of_mem hT.le _ (Set.right_mem_Icc.mpr hT.le),
      extIcc_of_mem hT.le _ (Set.right_mem_Icc.mpr hT.le)]
  dsimp only [f, dg] at hibp; simp only [Function.comp_apply] at hibp
  dsimp only [g] at hneg; rw [hg0, hgT] at hibp; linarith

private lemma auxSolution_mem_effectiveDomain {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j)
    (hT : 0 < T) {h u : PathSpace T N}
    (hu : IsAuxSolution T a ϕ h (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) u) :
    u ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤} := by
  obtain ⟨hc1, hbd, _, _, _, hbc⟩ := (isAuxSolution_iff_of_pos hT).mp hu
  rw [domain_psi_add_j_eq hT.le Φ hj]
  exact ⟨hc1.mem_admissibleSet hT.le fun t ht ↦ (hbd t ht).le,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ (EndpointSpace N)) hbc⟩

private lemma psiFunctional_eq_integral_pathDeriv {N : ℕ} {T a : ℝ} (hT : 0 < T)
    (Φ : VecN N → ℝ) {u : PathSpace T N} (hc1 : IsC1Path T u)
    (hbd : ∀ t ∈ Set.Icc 0 T, ‖pathDeriv T u t‖ < a) :
    psiFunctional T a Φ u = ((∫ t in (0 : ℝ)..T, (Φ (pathDeriv T u t) - Φ 0) : ℝ) : EReal) :=
  psiFunctional_eq_of_mem hT.le (hc1.2.intervalIntegrable_of_Icc hT.le)
    ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht ↦ (hbd t ⟨ht.1.le, ht.2⟩).le))
    (fun _ ht ↦ isC1Path_integral_pathDeriv_eq hT hc1 (Set.left_mem_Icc.mpr hT.le) ht ht.1)

/-- Estimate `\label{estimA}` (`main.tex` line 550) in the proof of Proposition 3.1:
$\int_0^T [\Phi(v') - \Phi(u')] + J(v) - J(u) \ge \int_0^T \langle h - u \mid v - u \rangle$
for any admissible $v \in \mathcal{K}$ with $(v(0), v(T)) \in D(j)$. -/
theorem prop_3_1_estimA {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {j : EndpointSpace N → EReal} (hT : 0 < T)
    {h u : PathSpace T N}
    (hu : IsAuxSolution T a ϕ h (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) u)
    {v : PathSpace T N} (hv : v ∈ admissibleSet T a)
    (hjv : endpointTrace hT.le v ∈ {z : EndpointSpace N | j z ≠ ⊤}) :
    (∫ t in (0 : ℝ)..T, ⟪extIcc T h t - extIcc T u t, extIcc T v t - extIcc T u t⟫_ℝ) ≤
      (∫ t in (0 : ℝ)..T, (Φ (pathWeakDeriv T a v t) - Φ (pathDeriv T u t))) +
        (j (endpointTrace hT.le v)).toReal - (j (endpointTrace hT.le u)).toReal := by
  obtain ⟨hc1, hbd, hd, _, _, hbc⟩ := (isAuxSolution_iff_of_pos hT).mp hu
  have hj_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (EndpointSpace N))
    hbc hjv
  rw [innerₗ_apply_apply, ← endpointTrace_sub, endpointTrace_def hT.le (v - u),
    inner_endpointPair, real_inner_comm (ϕ (pathDeriv T u 0)) (endLeft hT.le (v - u)),
    inner_neg_right, real_inner_comm (ϕ (pathDeriv T u T)) (endRight hT.le (v - u)),
    endLeft_sub, endRight_sub] at hj_le
  have hdv_int := intervalIntegrable_pathWeakDeriv T a v
  have hdu_int : IntervalIntegrable (pathDeriv T u) volume 0 T :=
    hc1.2.intervalIntegrable_of_Icc hT.le
  have hint_lhs := intervalIntegrable_inner_continuousOn hT.le (hdv_int.sub hdu_int)
    hd.continuousOn
  have hv_int := intervalIntegrable_potential_sub_of_pos hT.le hΦ.1 hΦ.2.2.2.2.1 hdv_int
    (norm_pathWeakDeriv_ae_le hΦ.1.le v)
  have hu_int : IntervalIntegrable (fun t ↦ Φ (pathDeriv T u t) - Φ 0) volume 0 T :=
    ((hΦ.2.2.2.2.1.comp hc1.2 fun t ht ↦
      by simpa [Metric.mem_closedBall, dist_zero_right] using (hbd t ht).le).sub
      continuousOn_const).intervalIntegrable_of_Icc hT.le
  have hpsi_le : (∫ t in (0 : ℝ)..T,
      ⟪ϕ (pathDeriv T u t), pathWeakDeriv T a v t - pathDeriv T u t⟫_ℝ) ≤
      ∫ t in (0 : ℝ)..T, (Φ (pathWeakDeriv T a v t) - Φ (pathDeriv T u t)) := by
    have hsub : (fun t ↦ Φ (pathWeakDeriv T a v t) - Φ (pathDeriv T u t)) =
        fun t ↦ (Φ (pathWeakDeriv T a v t) - Φ 0) - (Φ (pathDeriv T u t) - Φ 0) :=
      funext fun _ ↦ by ring
    rw [hsub, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
    refine MeasureTheory.integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      hint_lhs) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (hv_int.sub hu_int)) ?_
    filter_upwards [norm_pathWeakDeriv_ae_le hΦ.1.le v, ae_restrict_mem measurableSet_Ioc] with
      t ht htm
    have hineq := phi_sub_ge_inner hΦ
      (by simpa [Metric.mem_ball, dist_zero_right] using hbd t ⟨htm.1.le, htm.2⟩)
      (by simpa [Metric.mem_closedBall, dist_zero_right] using ht)
    linarith
  have hibp := auxSolution_ibp hT hu hv
  linarith

/-- Real-valued form of the variational inequality `\label{varinequality}` in Proposition 3.1
(`main.tex` line 520). -/
theorem prop_3_1_varinequality_toReal {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) {h u : PathSpace T N}
    (hu : IsAuxSolution T a ϕ h (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) u) :
    u ∈ admissibleSet T a ∧ endpointTrace hT.le u ∈ {z : EndpointSpace N | j z ≠ ⊤} ∧
      ∀ v ∈ admissibleSet T a, endpointTrace hT.le v ∈ {z : EndpointSpace N | j z ≠ ⊤} →
        0 ≤ (psiFunctional T a Φ v).toReal - (psiFunctional T a Φ u).toReal +
          (j (endpointTrace hT.le v)).toReal - (j (endpointTrace hT.le u)).toReal +
          ∫ t in (0 : ℝ)..T, ⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ := by
  have hdom : u ∈ admissibleSet T a ∧ endpointTrace hT.le u ∈ {z : EndpointSpace N | j z ≠ ⊤} :=
    Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) u |>.mp
      (auxSolution_mem_effectiveDomain (Φ := Φ) hj hT hu)
  refine ⟨hdom.1, hdom.2, fun v hv hjv ↦ ?_⟩
  obtain ⟨hc1, hbd, _, _, _, _⟩ := (isAuxSolution_iff_of_pos hT).mp hu
  have hest := prop_3_1_estimA hΦ hT hu hv hjv
  have hv_int := intervalIntegrable_potential_sub_of_pos hT.le hΦ.1 hΦ.2.2.2.2.1
    (intervalIntegrable_pathWeakDeriv T a v) (norm_pathWeakDeriv_ae_le hΦ.1.le v)
  have hu_int : IntervalIntegrable (fun t ↦ Φ (pathDeriv T u t) - Φ 0) volume 0 T :=
    ((hΦ.2.2.2.2.1.comp hc1.2 fun t ht ↦
      by simpa [Metric.mem_closedBall, dist_zero_right] using (hbd t ht).le).sub
      continuousOn_const).intervalIntegrable_of_Icc hT.le
  have hpsi_diff : (psiFunctional T a Φ v).toReal - (psiFunctional T a Φ u).toReal =
      ∫ t in (0 : ℝ)..T, (Φ (pathWeakDeriv T a v t) - Φ (pathDeriv T u t)) := by
    rw [psiFunctional_of_mem hv, psiFunctional_eq_integral_pathDeriv hT Φ hc1 hbd,
      EReal.toReal_coe, EReal.toReal_coe, ← intervalIntegral.integral_sub hv_int hu_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hinner_neg : (∫ t in (0 : ℝ)..T,
      ⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ) =
      -∫ t in (0 : ℝ)..T, ⟪extIcc T h t - extIcc T u t, extIcc T v t - extIcc T u t⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [← inner_neg_left, neg_sub]
  linarith

private lemma mem_dom_parts {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) {x : PathSpace T N}
    (hx : x ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤}) :
    psiFunctional T a Φ x = ((psiFunctional T a Φ x).toReal : EReal) ∧
      jFunctional hT.le j x = (((j (endpointTrace hT.le x)).toReal : ℝ) : EReal) := by
  have hx_dom := (Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) x).mp hx
  have hp_top : psiFunctional T a Φ x ≠ ⊤ := by
    rw [psiFunctional_of_mem hx_dom.1]; exact EReal.coe_ne_top _
  have hj_top : jFunctional hT.le j x ≠ ⊤ := by rw [jFunctional_apply]; exact hx_dom.2
  have hj_bot : jFunctional hT.le j x ≠ ⊥ := by
    rw [jFunctional_apply]; exact (TauCeti.isProper_iff.mp hj.1).1 _
  refine ⟨(EReal.coe_toReal hp_top (psiFunctional_ne_bot T a Φ x)).symm, ?_⟩
  rw [← jFunctional_apply hT.le j x]
  exact (EReal.coe_toReal hj_top hj_bot).symm

private lemma varinequality_ereal_iff_toReal {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (hT : 0 < T)
    {u v : PathSpace T N}
    (hu : u ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤})
    (hv : v ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤})
    (r : ℝ) :
    ((0 : EReal) ≤ psiFunctional T a Φ v - psiFunctional T a Φ u +
        jFunctional hT.le j v - jFunctional hT.le j u + (r : EReal)) ↔
      (0 ≤ (psiFunctional T a Φ v).toReal - (psiFunctional T a Φ u).toReal +
        (j (endpointTrace hT.le v)).toReal - (j (endpointTrace hT.le u)).toReal + r) := by
  obtain ⟨hpu, hju⟩ := mem_dom_parts hj hT hu
  obtain ⟨hpv, hjv⟩ := mem_dom_parts hj hT hv
  conv_lhs =>
    rw [hpv, hpu, hjv, hju]
    simp only [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff]

private lemma varinequality_le_iff_toReal {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (hT : 0 < T)
    {u v : PathSpace T N}
    (hu : u ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤})
    (hv : v ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤})
    (r : ℝ) :
    (psiFunctional T a Φ u + jFunctional hT.le j u ≤
        psiFunctional T a Φ v + jFunctional hT.le j v + (r : EReal)) ↔
      (0 ≤ (psiFunctional T a Φ v).toReal - (psiFunctional T a Φ u).toReal +
        (j (endpointTrace hT.le v)).toReal - (j (endpointTrace hT.le u)).toReal + r) := by
  obtain ⟨hpu, hju⟩ := mem_dom_parts hj hT hu
  obtain ⟨hpv, hjv⟩ := mem_dom_parts hj hT hv
  conv_lhs =>
    rw [hpu, hpv, hju, hjv]
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
  constructor <;> intro h <;> linarith

private lemma varinequality_le_iff_sub {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (hT : 0 < T)
    {u v : PathSpace T N}
    (hu : u ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤})
    (hv : v ∈ {w : PathSpace T N | psiFunctional T a Φ w + jFunctional hT.le j w ≠ ⊤})
    (r : ℝ) :
    (psiFunctional T a Φ u + jFunctional hT.le j u ≤
        psiFunctional T a Φ v + jFunctional hT.le j v + (r : EReal)) ↔
      ((0 : EReal) ≤ psiFunctional T a Φ v - psiFunctional T a Φ u +
        jFunctional hT.le j v - jFunctional hT.le j u + (r : EReal)) := by
  rw [varinequality_le_iff_toReal hj hT hu hv r, varinequality_ereal_iff_toReal hj hT hu hv r]

/-- **Proposition 3.1** (`\label{minim}`, `\label{varinequality}`): the solution $u_h$ of
$[\mathcal{P}_{\partial j}(h)]$ belongs to $D(\Psi + J)$ and satisfies the variational
inequality `\label{varinequality}`. -/
theorem prop_3_1_varinequality {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) {h u : PathSpace T N}
    (hu : IsAuxSolution T a ϕ h (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) u) :
    u ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤} ∧
      ∀ v ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤},
        (0 : EReal) ≤ psiFunctional T a Φ v - psiFunctional T a Φ u +
          jFunctional hT.le j v - jFunctional hT.le j u +
          ((∫ t in (0 : ℝ)..T,
              ⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ : ℝ) : EReal) := by
  have hu_dom : u ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤} :=
    auxSolution_mem_effectiveDomain hj hT hu
  refine ⟨hu_dom, fun v hv ↦ ?_⟩
  rw [varinequality_ereal_iff_toReal hj hT hu_dom hv]
  have hv_dom := (Set.ext_iff.mp (domain_psi_add_j_eq hT.le Φ hj) v).mp hv
  exact (prop_3_1_varinequality_toReal hΦ hj hT hu).2.2 v hv_dom.1 hv_dom.2

/-- Additive-form variational inequality `\label{varinequality}` in Proposition 3.1, matching the
Szulkin critical-point convention. -/
theorem prop_3_1_varinequality_le {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) {h u : PathSpace T N}
    (hu : IsAuxSolution T a ϕ h (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) u) :
    u ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤} ∧
      ∀ v ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤},
        psiFunctional T a Φ u + jFunctional hT.le j u ≤
          psiFunctional T a Φ v + jFunctional hT.le j v +
          ((∫ t in (0 : ℝ)..T,
              ⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ : ℝ) : EReal) := by
  obtain ⟨hu_dom, hineq⟩ := prop_3_1_varinequality hΦ hj hT hu
  exact ⟨hu_dom, fun v hv ↦ (varinequality_le_iff_sub hj hT hu_dom hv _).mpr (hineq v hv)⟩

private lemma quad_sub_eq_inner_add_half_l2NormSq {N : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (h u v : PathSpace T N) :
    ((1 / 2 : ℝ) * l2NormSq T v - ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T v t⟫_ℝ) -
      ((1 / 2 : ℝ) * l2NormSq T u - ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T u t⟫_ℝ) =
      (∫ t in (0 : ℝ)..T, ⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ) +
        (1 / 2 : ℝ) * l2NormSq T (v - u) := by
  have hc_v := continuous_extIcc hT v
  have hc_u := continuous_extIcc hT u
  have hc_h := continuous_extIcc hT h
  have hi_v2 : IntervalIntegrable (fun t ↦ ‖extIcc T v t‖ ^ 2) volume 0 T :=
    (hc_v.norm.pow 2).intervalIntegrable 0 T
  have hi_u2 : IntervalIntegrable (fun t ↦ ‖extIcc T u t‖ ^ 2) volume 0 T :=
    (hc_u.norm.pow 2).intervalIntegrable 0 T
  have hi_vu2 : IntervalIntegrable (fun t ↦ ‖extIcc T (v - u) t‖ ^ 2) volume 0 T :=
    ((continuous_extIcc hT (v - u)).norm.pow 2).intervalIntegrable 0 T
  have hi_hv : IntervalIntegrable (fun t ↦ ⟪extIcc T h t, extIcc T v t⟫_ℝ) volume 0 T :=
    (hc_h.inner hc_v).intervalIntegrable 0 T
  have hi_hu : IntervalIntegrable (fun t ↦ ⟪extIcc T h t, extIcc T u t⟫_ℝ) volume 0 T :=
    (hc_h.inner hc_u).intervalIntegrable 0 T
  have hi_uhvu : IntervalIntegrable
      (fun t ↦ ⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ) volume 0 T :=
    ((hc_u.sub hc_h).inner (hc_v.sub hc_u)).intervalIntegrable 0 T
  have h1 : (1 / 2 : ℝ) * l2NormSq T v - (1 / 2 : ℝ) * l2NormSq T u =
      ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖extIcc T v t‖ ^ 2 - (1 / 2 : ℝ) * ‖extIcc T u t‖ ^ 2) := by
    rw [l2NormSq_def, l2NormSq_def, ← mul_sub, ← intervalIntegral.integral_sub hi_v2 hi_u2,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have h2 : (∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T v t⟫_ℝ) -
      ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T u t⟫_ℝ =
      ∫ t in (0 : ℝ)..T, (⟪extIcc T h t, extIcc T v t⟫_ℝ - ⟪extIcc T h t, extIcc T u t⟫_ℝ) :=
    (intervalIntegral.integral_sub hi_hv hi_hu).symm
  have h3 : (∫ t in (0 : ℝ)..T, ⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ) +
      (1 / 2 : ℝ) * l2NormSq T (v - u) =
      ∫ t in (0 : ℝ)..T, (⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ +
        (1 / 2 : ℝ) * ‖extIcc T (v - u) t‖ ^ 2) := by
    rw [l2NormSq_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi_uhvu (hi_vu2.const_mul (1 / 2 : ℝ))]
  rw [show ((1 / 2 : ℝ) * l2NormSq T v - ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T v t⟫_ℝ) -
      ((1 / 2 : ℝ) * l2NormSq T u - ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T u t⟫_ℝ) =
      ((1 / 2 : ℝ) * l2NormSq T v - (1 / 2 : ℝ) * l2NormSq T u) -
        ((∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T v t⟫_ℝ) -
          ∫ t in (0 : ℝ)..T, ⟪extIcc T h t, extIcc T u t⟫_ℝ) by ring,
    h1, h2, h3, ← intervalIntegral.integral_sub ((hi_v2.const_mul _).sub (hi_u2.const_mul _))
      (hi_hv.sub hi_hu)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [extIcc_sub, norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm (extIcc T v t) (extIcc T u t)]
  ring

private lemma auxEnergy_sub_gap_of_varinequality {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (hT : 0 < T)
    {h w v : PathSpace T N}
    (hw : w ∈ {x : PathSpace T N | psiFunctional T a Φ x + jFunctional hT.le j x ≠ ⊤})
    (hv : v ∈ {x : PathSpace T N | psiFunctional T a Φ x + jFunctional hT.le j x ≠ ⊤})
    (hineq : (0 : EReal) ≤ psiFunctional T a Φ v - psiFunctional T a Φ w +
      jFunctional hT.le j v - jFunctional hT.le j w +
      ((∫ t in (0 : ℝ)..T,
          ⟪extIcc T w t - extIcc T h t, extIcc T v t - extIcc T w t⟫_ℝ : ℝ) : EReal)) :
    auxEnergyFunctional hT.le a Φ j h w + (((1 / 2 : ℝ) * l2NormSq T (v - w) : ℝ) : EReal) ≤
      auxEnergyFunctional hT.le a Φ j h v := by
  have hr := (varinequality_ereal_iff_toReal hj hT hw hv _).mp hineq
  have hq := quad_sub_eq_inner_add_half_l2NormSq hT.le h w v
  obtain ⟨hpw, hjw⟩ := mem_dom_parts hj hT hw
  obtain ⟨hpv, hjv⟩ := mem_dom_parts hj hT hv
  rw [auxEnergyFunctional_apply, auxEnergyFunctional_apply, hpw, hpv, hjw, hjv]
  simp only [← EReal.coe_add, EReal.coe_le_coe_iff] at hr ⊢
  linarith

private lemma isMinOn_auxEnergyFunctional_of_varinequality {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {j : EndpointSpace N → EReal} (hj : IsBoundaryPotential j) (hT : 0 < T)
    {h w : PathSpace T N}
    (hw : w ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤} ∧
      ∀ v ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤},
        (0 : EReal) ≤ psiFunctional T a Φ v - psiFunctional T a Φ w +
          jFunctional hT.le j v - jFunctional hT.le j w +
          ((∫ t in (0 : ℝ)..T,
              ⟪extIcc T w t - extIcc T h t, extIcc T v t - extIcc T w t⟫_ℝ : ℝ) : EReal)) :
    IsMinOn (auxEnergyFunctional hT.le a Φ j h) Set.univ w := by
  rw [isMinOn_iff]; intro v _
  by_cases hv : v ∈ {x : PathSpace T N | psiFunctional T a Φ x + jFunctional hT.le j x ≠ ⊤}
  · have hgap := auxEnergy_sub_gap_of_varinequality hj hT hw.1 hv (hw.2 v hv)
    have hnn : (0 : EReal) ≤ (((1 / 2 : ℝ) * l2NormSq T (v - w) : ℝ) : EReal) :=
      EReal.coe_nonneg.mpr (mul_nonneg (by norm_num) (l2NormSq_nonneg hT.le _))
    exact (le_add_of_nonneg_right hnn).trans hgap
  · simp only [Set.mem_ofPred_eq, not_not] at hv
    rw [auxEnergyFunctional_apply (hT := hT.le) (v := v), hv, EReal.top_add_coe]; exact le_top

/-- **Proposition 3.1** (Strict global minimality, `\label{minim}`): the solution $u_h$ of
$[\mathcal{P}_{\partial j}(h)]$ is the strict global minimizer of $E$ on
$C([0, T]; \mathbb{R}^N)$. -/
theorem prop_3_1_unique_minimizer {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) {h u : PathSpace T N}
    (hu : IsAuxSolution T a ϕ h (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) u) :
    ∀ v : PathSpace T N, v ≠ u →
      auxEnergyFunctional hT.le a Φ j h u < auxEnergyFunctional hT.le a Φ j h v := by
  intro v hne
  obtain ⟨hu_dom, hineq⟩ := prop_3_1_varinequality hΦ hj hT hu
  have hu_ntop : auxEnergyFunctional hT.le a Φ j h u ≠ ⊤ := by
    have hmem : u ∈ {x : PathSpace T N | auxEnergyFunctional hT.le a Φ j h x ≠ ⊤} := by
      rw [effectiveDomain_auxEnergyFunctional]; exact hu_dom
    exact hmem
  by_cases hv : v ∈ {x : PathSpace T N | psiFunctional T a Φ x + jFunctional hT.le j x ≠ ⊤}
  · have hgap := auxEnergy_sub_gap_of_varinequality hj hT hu_dom hv (hineq v hv)
    have hpos : 0 < (1 / 2 : ℝ) * l2NormSq T (v - u) := by
      have hne0 : l2NormSq T (v - u) ≠ 0 :=
        mt (l2NormSq_eq_zero_iff hT).mp (sub_ne_zero.mpr hne)
      exact mul_pos (by norm_num) (lt_of_le_of_ne (l2NormSq_nonneg hT.le _) hne0.symm)
    have hu_nbot : auxEnergyFunctional hT.le a Φ j h u ≠ ⊥ :=
      auxEnergyFunctional_ne_bot hT.le a Φ hj h u
    have hlt : auxEnergyFunctional hT.le a Φ j h u <
        auxEnergyFunctional hT.le a Φ j h u + (((1 / 2 : ℝ) * l2NormSq T (v - u) : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hu_ntop hu_nbot, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    exact lt_of_lt_of_le hlt hgap
  · simp only [Set.mem_ofPred_eq, not_not] at hv
    rw [auxEnergyFunctional_apply (hT := hT.le) (v := v), hv, EReal.top_add_coe]
    exact lt_top_iff_ne_top.mpr hu_ntop

/-- Equivalence between solving $[\mathcal{P}_{\partial j}(h)]$ and solving the variational
inequality `\label{varinequality}` in $D(\Psi + J)$ (Proposition 3.1). -/
theorem isAuxSolution_iff_varinequality {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) (h u : PathSpace T N) :
    IsAuxSolution T a ϕ h (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) u ↔
      u ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤} ∧
        ∀ v ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤},
          (0 : EReal) ≤ psiFunctional T a Φ v - psiFunctional T a Φ u +
            jFunctional hT.le j v - jFunctional hT.le j u +
            ((∫ t in (0 : ℝ)..T,
                ⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ : ℝ) : EReal) := by
  refine ⟨prop_3_1_varinequality hΦ hj hT, fun hu ↦ ?_⟩
  obtain ⟨u₀, hu₀, _⟩ := thm_2_8_existsUnique_auxSolution hΦ hT h
    hj.isMaximalMonotone_subdifferential hj.2.2.2.2
  have heq : u = u₀ := by
    by_contra hne
    have hlt := prop_3_1_unique_minimizer hΦ hj hT hu₀ u hne
    have hmin := isMinOn_auxEnergyFunctional_of_varinequality hj hT hu (Set.mem_univ u₀)
    exact not_le_of_gt hlt hmin
  rwa [heq]

/-- Additive-form equivalence between solving $[\mathcal{P}_{\partial j}(h)]$ and solving the
variational inequality `\label{varinequality}` in $D(\Psi + J)$. -/
theorem isAuxSolution_iff_varinequality_le {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) (h u : PathSpace T N) :
    IsAuxSolution T a ϕ h (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) u ↔
      u ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤} ∧
        ∀ v ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤},
          psiFunctional T a Φ u + jFunctional hT.le j u ≤
            psiFunctional T a Φ v + jFunctional hT.le j v +
            ((∫ t in (0 : ℝ)..T,
                ⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ : ℝ) : EReal) := by
  rw [isAuxSolution_iff_varinequality hΦ hj hT h u]
  exact ⟨fun ⟨hu, hi⟩ ↦ ⟨hu, fun v hv ↦ (varinequality_le_iff_sub hj hT hu hv _).mpr (hi v hv)⟩,
    fun ⟨hu, hi⟩ ↦ ⟨hu, fun v hv ↦ (varinequality_le_iff_sub hj hT hu hv _).mp (hi v hv)⟩⟩

/-- **Proposition 3.1** (Uniqueness for `\label{varinequality}`): there is a unique solution in
$D(\Psi + J)$ to the variational inequality `\label{varinequality}`. -/
theorem prop_3_1_unique_varinequality {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) (h : PathSpace T N) :
    ∃! u : PathSpace T N,
      u ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤} ∧
        ∀ v ∈ {v : PathSpace T N | psiFunctional T a Φ v + jFunctional hT.le j v ≠ ⊤},
          (0 : EReal) ≤ psiFunctional T a Φ v - psiFunctional T a Φ u +
            jFunctional hT.le j v - jFunctional hT.le j u +
            ((∫ t in (0 : ℝ)..T,
                ⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ : ℝ) : EReal) := by
  simp only [← isAuxSolution_iff_varinequality hΦ hj hT h]
  exact thm_2_8_existsUnique_auxSolution hΦ hT h hj.isMaximalMonotone_subdifferential hj.2.2.2.2

/-- Equivalence between solving $[\mathcal{P}_{\partial j}(h)]$ and minimizing $E$ globally on
$C([0, T]; \mathbb{R}^N)$ (Proposition 3.1). -/
theorem isAuxSolution_iff_isMinOn_auxEnergyFunctional {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ}
    {ϕ : VecN N → VecN N} (hΦ : IsSingularPhiPotential a Φ ϕ) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) (h u : PathSpace T N) :
    IsAuxSolution T a ϕ h (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) u ↔
      IsMinOn (auxEnergyFunctional hT.le a Φ j h) Set.univ u := by
  rw [isMinOn_iff]
  refine ⟨fun hu v _ ↦ ?_, fun hu ↦ ?_⟩
  · rcases eq_or_ne v u with rfl | hne
    · exact le_rfl
    · exact (prop_3_1_unique_minimizer hΦ hj hT hu v hne).le
  · obtain ⟨u₀, hu₀, _⟩ := thm_2_8_existsUnique_auxSolution hΦ hT h
      hj.isMaximalMonotone_subdifferential hj.2.2.2.2
    have heq : u = u₀ := by
      by_contra hne
      exact not_le_of_gt (prop_3_1_unique_minimizer hΦ hj hT hu₀ u hne) (hu u₀ (Set.mem_univ u₀))
    rwa [heq]

/-! ### 3. Critical Points of $\mathcal{E}$ Solve Problem (1.1)–(1.2) (Theorem 3.2) -/

/-- **Theorem 3.2** (`\label{critpoint}`, `main.tex` lines 592–600): any critical point of
$\mathcal{E} = \Psi + J + \mathcal{F}$ is a classical solution of problem (1.1)–(1.2). -/
theorem thm_3_2_critpoint {N : ℕ} {T a : ℝ} {Φ : VecN N → ℝ} {ϕ : VecN N → VecN N}
    (hΦ : IsSingularPhiPotential a Φ ϕ) {F : ℝ → VecN N → ℝ}
    (hF : IsPotentialNonlinearity T F) {j : EndpointSpace N → EReal}
    (hj : IsBoundaryPotential j) (hT : 0 < T) {u : PathSpace T N}
    (hu : IsEnergyCriticalPoint hT.le a Φ j F u) : IsProblemSolution T a ϕ F j u := by
  let h : PathSpace T N :=
    ⟨fun t ↦ u t + gradient (F (t : ℝ)) (u t),
      u.continuous.add (hF.2.2.1.comp_continuous (continuous_subtype_val.prodMk u.continuous)
        fun t ↦ ⟨t.2, Set.mem_univ _⟩)⟩
  have hh_ext : ∀ t ∈ Set.Icc 0 T,
      extIcc T u t - extIcc T h t = -gradient (F t) (extIcc T u t) := fun t ht ↦ by
    have heq : extIcc T h t = extIcc T u t + gradient (F t) (extIcc T u t) := by
      rw [extIcc_of_mem hT.le h ht, extIcc_of_mem hT.le u ht]; rfl
    rw [heq]; abel
  have hu_aux : IsAuxSolution T a ϕ h (TauCeti.subdifferential (innerₗ (EndpointSpace N)) j) u := by
    rw [isAuxSolution_iff_varinequality_le hΦ hj hT h u]
    rw [isEnergyCriticalPoint_iff] at hu
    refine ⟨hu.1, fun v hv ↦ ?_⟩
    have hgrad_eq : (∫ t in (0 : ℝ)..T,
        ⟪extIcc T u t - extIcc T h t, extIcc T v t - extIcc T u t⟫_ℝ) =
        potentialFunctionalGradPairing T F u (v - u) := by
      rw [potentialFunctionalGradPairing_apply, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      rw [hh_ext t ht, extIcc_sub, inner_neg_left]
    rw [hgrad_eq]
    exact hu.2 v hv
  obtain ⟨hc1, hbd, hd, hcd, heq, hbc⟩ := (isAuxSolution_iff_of_pos hT).mp hu_aux
  rw [isProblemSolution_iff_of_pos hT]
  refine ⟨hc1, hbd, hd, hcd, fun t ht ↦ ?_, hbc⟩
  have h1 := heq t ht
  rw [extIcc_of_mem hT.le h ht, show h ⟨t, ht⟩ = u ⟨t, ht⟩ + gradient (F t) (u ⟨t, ht⟩) from rfl,
    ← extIcc_of_mem hT.le u ht, add_comm (extIcc T u t)] at h1
  exact add_right_cancel h1

end Papers.arxiv_2406_09090
