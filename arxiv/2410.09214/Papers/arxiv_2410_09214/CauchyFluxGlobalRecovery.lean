module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxConstruction
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Global Recovery of the Balance Law for the Constructed Field

This module formalizes Section 8.1, Theorem 8.2 (`\label{thm:flux_globalrecovery}`,
`\label{eq:global_recovery}`, lines 3565–3650) of Gui-Qiang G. Chen, Christopher Irving, and
Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Theorem 8.2 (`\label{thm:flux_globalrecovery}`, `\label{eq:global_recovery}`,
  lines 3565–3650)**:
  `isExtendedDivMeasure_and_divMeasure_constructedFluxField`,
  `isExtendedDivMeasure_constructedFluxField`,
  `divMeasure_constructedFluxField`,
  `neg_divMeasure_constructedFluxField`,
  `cauchyFlux_frontier_eq_normalTrace_constructedFluxField`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric
  ProbabilityTheory Set TopologicalSpace
open scoped ContDiff ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 4. Theorem 8.2: Global recovery of the balance law -/

section GlobalBalanceRecovery

variable {n : ℕ}

private lemma setIntegral_openCube_fderiv_sub {m : ℕ} {η : Euc (Fin (m + 1)) → ℝ}
    (hη : ContDiff ℝ 1 η) {a b : Fin (m + 1) → ℝ} (hab : ∀ i, a i < b i) (j : Fin (m + 1))
    (y : Euc (Fin (m + 1))) :
    let Q' : Set (Fin m → ℝ) := univ.pi fun i ↦ Ioo (a (j.succAbove i)) (b (j.succAbove i))
    ∫ x in openCube a b, fderiv ℝ η (y - x) (EuclideanSpace.single j 1) ∂volume =
      ∫ z' : Fin m → ℝ,
        (η (coordSplitHomeomorph j (y.ofLp j - a j, z')) -
          η (coordSplitHomeomorph j (y.ofLp j - b j, z'))) *
        Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z') ∂volume := by
  intro Q'
  let ψ := coordSplitHomeomorph j
  have hψ_mp := measurePreserving_coordSplitHomeomorph j
  let g : Euc (Fin (m + 1)) → ℝ := fun x ↦ fderiv ℝ η (y - x) (EuclideanSpace.single j 1)
  have hg_cont : Continuous g :=
    ((hη.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const
  have hQ_pre : ψ ⁻¹' openCube a b = Ioo (a j) (b j) ×ˢ Q' := by
    ext ⟨t, x'⟩
    simp only [ψ, Q', coordSplitHomeomorph_apply, mem_preimage, mem_openCube, mem_prod, mem_Ioo,
      Set.mem_pi, mem_univ, forall_true_left]
    exact ⟨fun h ↦ ⟨by simpa using h j, fun i ↦ by simpa using h (j.succAbove i)⟩,
      fun ⟨hj, hi⟩ k ↦ Fin.succAboveCases j (by simpa using hj) (fun i ↦ by simpa using hi i) k⟩
  have hg_int : IntegrableOn g (openCube a b) volume :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_closedCube a b)).mono_set
      (openCube_subset_closedCube a b)
  have hprod_int : IntegrableOn (g ∘ ψ) (Ioo (a j) (b j) ×ˢ Q') (volume.prod volume) := by
    rw [← hQ_pre]; exact (hψ_mp.integrableOn_comp_preimage ψ.measurableEmbedding).mpr hg_int
  have h1 : ∫ x in openCube a b, g x ∂volume =
      ∫ x' in Q', ∫ s in Ioo (a j) (b j), g (ψ (s, x')) ∂volume ∂volume := by
    have hpre := (hψ_mp.setIntegral_preimage_emb ψ.measurableEmbedding g (openCube a b)).symm
    rw [hQ_pre] at hpre
    have hsw : (∫ p in Ioo (a j) (b j) ×ˢ Q', g (ψ p) ∂volume.prod volume) =
        ∫ z in Q' ×ˢ Ioo (a j) (b j), ((g ∘ ψ) ∘ Prod.swap) z ∂volume.prod volume := by
      simpa [Function.comp_def] using
        (setIntegral_prod_swap (Ioo (a j) (b j)) Q' (fun p ↦ g (ψ p))).symm
    rw [hpre]
    change (∫ p in Ioo (a j) (b j) ×ˢ Q', g (ψ p) ∂volume.prod volume) = _
    rw [hsw, setIntegral_prod ((g ∘ ψ) ∘ Prod.swap) hprod_int.swap]
    rfl
  rw [h1]
  have hftc (x' : Fin m → ℝ) :
      (∫ s in Ioo (a j) (b j), g (ψ (s, x')) ∂volume) =
        η (ψ (y.ofLp j - a j, (fun i ↦ y.ofLp (j.succAbove i)) - x')) -
          η (ψ (y.ofLp j - b j, (fun i ↦ y.ofLp (j.succAbove i)) - x')) := by
    let γ : ℝ → Euc (Fin (m + 1)) := fun s ↦ y - ψ (s, x')
    have hγ_eq (s : ℝ) : γ s =
        y - ψ (0, x') - s • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp only [γ, ψ, coordSplitHomeomorph_apply, PiLp.sub_apply, PiLp.smul_apply,
        EuclideanSpace.single, smul_eq_mul]
      refine Fin.succAboveCases j ?_ (fun i ↦ ?_) k
      · simp
      · simp [Fin.succAbove_ne]
    have hγ_deriv (s : ℝ) : HasDerivAt (fun r ↦ -η (γ r)) (g (ψ (s, x'))) s := by
      let L_j : ℝ →L[ℝ] Euc (Fin (m + 1)) :=
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))
      have hγ_aff (r : ℝ) : γ r = (y - ψ (0, x')) + (-L_j) r := by
        rw [hγ_eq, sub_eq_add_neg, _root_.neg_apply]; rfl
      have hd_γ : HasFDerivAt γ (-L_j) s :=
        ((-L_j).hasFDerivAt.const_add (y - ψ (0, x'))).congr_of_eventuallyEq
          (Eventually.of_forall hγ_aff)
      have hd_η := ((hη.differentiable one_ne_zero (γ s)).hasFDerivAt.comp s hd_γ).neg.hasDerivAt
      have hval : -((fderiv ℝ η (γ s)).comp (-L_j) 1) = g (ψ (s, x')) := by
        simp [L_j, g, γ]
      exact hval ▸ hd_η
    have hint_iv : IntervalIntegrable (fun s ↦ g (ψ (s, x'))) volume (a j) (b j) :=
      (hg_cont.comp (ψ.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable
        _ _
    have h_end (c : ℝ) : γ c = ψ (y.ofLp j - c, (fun i ↦ y.ofLp (j.succAbove i)) - x') := by
      ext k
      simp only [γ, ψ, coordSplitHomeomorph_apply, PiLp.sub_apply]
      exact Fin.succAboveCases j (by simp) (fun i ↦ by simp) k
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (hab j).le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hγ_deriv s) hint_iv,
      h_end (b j), h_end (a j)]
    ring
  have hQ'_m : MeasurableSet Q' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [setIntegral_congr_fun hQ'_m fun x' _ ↦ hftc x', ← integral_indicator hQ'_m]
  let y' : Fin m → ℝ := fun i ↦ y.ofLp (j.succAbove i)
  rw [← integral_sub_left_volume y']
  refine integral_congr_ae (ae_of_all _ fun z' ↦ ?_)
  dsimp only [y']
  have hsub : (fun i ↦ y.ofLp (j.succAbove i)) -
      ((fun i ↦ y.ofLp (j.succAbove i)) - z') = z' := sub_sub_cancel _ _
  by_cases hz : (fun i ↦ y.ofLp (j.succAbove i)) - z' ∈ Q'
  · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, mul_one, hsub]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]

private lemma openFace_eq_frontier_sdiff_twoSkeleton {m : ℕ} {a b : Fin (m + 1) → ℝ}
    (hab : ∀ i, a i < b i) (j : Fin (m + 1)) (z : Euc (Fin (m + 1))) {c : ℝ}
    (hc : c = a j ∨ c = b j) :
    let az := fun i : Fin (m + 1) ↦ z.ofLp i + a i
    let bz := fun i : Fin (m + 1) ↦ z.ofLp i + b i
    {y : Euc (Fin (m + 1)) | y.ofLp j = z.ofLp j + c ∧
      ∀ i : Fin m, az (j.succAbove i) < y.ofLp (j.succAbove i) ∧
        y.ofLp (j.succAbove i) < bz (j.succAbove i)} =
      (frontier (openCube az bz) ∩ coordHyperplane j (z.ofLp j + c)) \
        cubeTwoSkeleton az bz := by
  intro az bz
  have habz : ∀ i, az i < bz i := fun i ↦ by dsimp [az, bz]; linarith [hab i]
  ext y
  rw [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, frontier_openCube habz, Set.mem_sdiff,
    mem_closedCube, mem_openCube, mem_coordHyperplane, mem_cubeTwoSkeleton]
  constructor
  · rintro ⟨hyj, hyi⟩
    have hyj_cc : y.ofLp j ∈ Icc (az j) (bz j) := by
      rcases hc with rfl | rfl
      · exact ⟨hyj.symm.le, (habz j).le.trans' hyj.le⟩
      · exact ⟨(habz j).le.trans hyj.symm.le, hyj.le⟩
    have hy_cl : ∀ k, y.ofLp k ∈ Icc (az k) (bz k) := fun k ↦
      Fin.succAboveCases j hyj_cc (fun i ↦ ⟨(hyi i).1.le, (hyi i).2.le⟩) k
    refine ⟨⟨⟨hy_cl, ?_⟩, hyj⟩, ?_⟩
    · intro hall
      have hjj := hall j
      rcases hc with rfl | rfl <;> linarith [hjj.1, hjj.2]
    · rintro ⟨_, i₁, i₂, hne, hi₁, hi₂⟩
      have hnot_end (i : Fin m) : ¬ (y.ofLp (j.succAbove i) = az (j.succAbove i) ∨
          y.ofLp (j.succAbove i) = bz (j.succAbove i)) := by
        rintro (h1 | h2)
        · exact (hyi i).1.ne' h1
        · exact (hyi i).2.ne h2
      have hk_eq (k : Fin (m + 1)) (hk : y.ofLp k = az k ∨ y.ofLp k = bz k) : k = j := by
        by_contra hkj
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
        exact hnot_end i hk
      exact hne ((hk_eq i₁ hi₁).trans (hk_eq i₂ hi₂).symm)
  · rintro ⟨⟨⟨hy_cl, _⟩, hyj⟩, hnot_sk⟩
    have hy_cl_mem : y ∈ closedCube az bz := mem_closedCube.mpr hy_cl
    refine ⟨hyj, fun i ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hy_cl (j.succAbove i)
    refine ⟨lt_of_le_of_ne h1 fun heq ↦ hnot_sk ⟨hy_cl_mem, j, j.succAbove i,
      (Fin.succAbove_ne j i).symm, ?_, Or.inl heq.symm⟩,
      lt_of_le_of_ne h2 fun heq ↦ hnot_sk ⟨hy_cl_mem, j, j.succAbove i,
        (Fin.succAbove_ne j i).symm, ?_, Or.inr heq⟩⟩ <;>
    · rcases hc with rfl | rfl
      · exact Or.inl hyj
      · exact Or.inr hyj

private lemma aestronglyMeasurable_slice_box_eval {m : ℕ} {Ω : Set (Euc (Fin (m + 1)))}
    {σ : SignedMeasure (Euc (Fin (m + 1)))} {μ : Measure (Euc (Fin (m + 1)))}
    {ℱ : Set (Euc (Fin (m + 1))) → Set (Euc (Fin (m + 1))) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {η : Euc (Fin (m + 1)) → ℝ} (hη_cont : Continuous η)
    (hcη : HasCompactSupport η) {a' b' : Fin m → ℝ} (hab' : ∀ i, a' i < b' i)
    (j : Fin (m + 1)) (c : ℝ) :
    let Q' : Set (Fin m → ℝ) := univ.pi fun i ↦ Ioo (a' i) (b' i)
    AEStronglyMeasurable (fun p : ℝ × (Fin m → ℝ) ↦ η (coordSplitHomeomorph j p) *
      hyperplaneFluxSliceMeasure Ω σ μ ℱ j (p.1 + c)
        {y | y.ofLp j = p.1 + c ∧ (fun i ↦ y.ofLp (j.succAbove i)) - p.2 ∈ Q'})
      (volume.prod volume) := by
  intro Q'
  let ψ := coordSplitHomeomorph j
  let τ : ℝ → SignedMeasure (Euc (Fin (m + 1))) := hyperplaneFluxSliceMeasure Ω σ μ ℱ j
  have hQ'_m : MeasurableSet Q' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  obtain ⟨R, hR⟩ := hcη.isCompact.isBounded.subset_closedBall 0
  let RNat : ℕ := Nat.ceil (max R 0) + 1
  have hη_zero {z_j : ℝ} {z' : Fin m → ℝ} (hz : ¬ ∀ i : Fin m, |z' i| ≤ (RNat : ℝ)) :
      η (ψ (z_j, z')) = 0 := by
    push Not at hz; obtain ⟨i₀, hi₀⟩ := hz
    by_contra hne
    have hn := mem_closedBall_zero_iff.mp (hR (subset_tsupport η hne))
    have hle := (PiLp.norm_apply_le (ψ (z_j, z')) (j.succAbove i₀)).trans hn
    have h1 : |z' i₀| ≤ R := by simpa [ψ, coordSplitHomeomorph_apply] using hle
    have h2 : R < (RNat : ℝ) := (le_max_left R 0).trans_lt
      ((Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _))
    linarith
  let yProj : Euc (Fin (m + 1)) → (Fin m → ℝ) := fun y i ↦ y.ofLp (j.succAbove i)
  have hyProj_m : Measurable yProj :=
    Measurable.of_eval fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (j.succAbove i)).continuous.measurable
  let Fk : ℕ → ℝ × (Fin m → ℝ) → ℝ := fun k p ↦ η (ψ p) *
    ∫ᵛ y, boxTent a' b' k (yProj y - p.2) ∂[mulRR; τ (p.1 + c)]
  have hFk_aesm (k : ℕ) : AEStronglyMeasurable (Fk k) (volume.prod volume) := by
    obtain ⟨hbt_cont, hbt_01, hbt_lip, -⟩ := boxTent_props hab' k
    let Bnd : ℕ → ℤ := fun N ↦ ((N : ℤ) + 1) * (RNat : ℤ) + 1
    let grid : ℕ → (Fin m → ℤ) → (Fin m → ℝ) := fun N q i ↦ (q i : ℝ) / ((N : ℝ) + 1)
    let cell : ℕ → (Fin m → ℤ) → Set (Fin m → ℝ) := fun N q ↦
      {z' | (∀ i, |z' i| ≤ (RNat : ℝ)) ∧ ∀ i, ⌊((N : ℝ) + 1) * z' i⌋ = q i}
    have hcell_m (N : ℕ) (q : Fin m → ℤ) : MeasurableSet (cell N q) := by
      have h1 : MeasurableSet {z' : Fin m → ℝ | ∀ i, |z' i| ≤ (RNat : ℝ)} := by
        have : {z' : Fin m → ℝ | ∀ i, |z' i| ≤ (RNat : ℝ)} =
            ⋂ i : Fin m, {z' : Fin m → ℝ | |z' i| ≤ (RNat : ℝ)} := by ext; simp
        rw [this]
        exact MeasurableSet.iInter fun i ↦
          (isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const).measurableSet
      have h2 : MeasurableSet {z' : Fin m → ℝ | ∀ i, ⌊((N : ℝ) + 1) * z' i⌋ = q i} := by
        have : {z' : Fin m → ℝ | ∀ i, ⌊((N : ℝ) + 1) * z' i⌋ = q i} =
            ⋂ i : Fin m, {z' : Fin m → ℝ | ⌊((N : ℝ) + 1) * z' i⌋ = q i} := by ext; simp
        rw [this]
        exact MeasurableSet.iInter fun i ↦ by
          change MeasurableSet ((fun z' : Fin m → ℝ ↦ ⌊((N : ℝ) + 1) * z' i⌋) ⁻¹' {q i})
          have hm_i : Measurable (fun z' : Fin m → ℝ ↦ z' i) := (continuous_apply i).measurable
          exact (hm_i.const_mul ((N : ℝ) + 1)).floor (measurableSet_singleton (q i))
      exact h1.inter h2
    let FkN : ℕ → ℝ × (Fin m → ℝ) → ℝ := fun N p ↦ η (ψ p) *
      ∑ q ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-Bnd N) (Bnd N)),
        (cell N q).indicator (fun _ ↦
          ∫ᵛ y, boxTent a' b' k (yProj y - grid N q) ∂[mulRR; τ (p.1 + c)]) p.2
    have hFkN_aesm (N : ℕ) : AEStronglyMeasurable (FkN N) (volume.prod volume) := by
      refine (hη_cont.measurable.comp ψ.continuous.measurable).aestronglyMeasurable.mul ?_
      have hsum_aesm : ∀ s : Finset (Fin m → ℤ), AEStronglyMeasurable
          (fun p : ℝ × (Fin m → ℝ) ↦ ∑ q ∈ s, (cell N q).indicator
            (fun _ ↦ ∫ᵛ y, boxTent a' b' k (yProj y - grid N q) ∂[mulRR; τ (p.1 + c)]) p.2)
          (volume.prod volume) := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => exact aestronglyMeasurable_const
        | insert q s hqs ih =>
          simp_rw [Finset.sum_insert hqs]
          refine AEStronglyMeasurable.add ?_ ih
          have hg_m : Measurable (fun y ↦ boxTent a' b' k (yProj y - grid N q)) :=
            hbt_cont.measurable.comp (hyProj_m.sub measurable_const)
          have ht_int := (integral_constructedFluxCoordMeasure_eq hℱ j hg_m (C := 1) fun y ↦ by
            rw [abs_of_nonneg (hbt_01 _).1]; exact (hbt_01 _).2).1
          have ht_shift : AEStronglyMeasurable
              (fun s : ℝ ↦ ∫ᵛ y, boxTent a' b' k (yProj y - grid N q) ∂[mulRR; τ (s + c)]) volume :=
            ht_int.aestronglyMeasurable.comp_quasiMeasurePreserving
              (measurePreserving_add_right volume c).quasiMeasurePreserving
          have hprod : AEStronglyMeasurable
              (fun p : ℝ × (Fin m → ℝ) ↦
                (∫ᵛ y, boxTent a' b' k (yProj y - grid N q) ∂[mulRR; τ (p.1 + c)]) *
                  (cell N q).indicator 1 p.2) (volume.prod volume) :=
            (ht_shift.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
              ((measurable_const.indicator (hcell_m N q)).comp measurable_snd).aestronglyMeasurable
          refine hprod.congr (ae_of_all _ fun p ↦ ?_)
          by_cases hp : p.2 ∈ cell N q <;> simp [hp]
      exact hsum_aesm _
    refine aestronglyMeasurable_of_tendsto_ae atTop hFkN_aesm (ae_of_all _ fun ⟨z_j, z'⟩ ↦ ?_)
    by_cases hz : ∀ i : Fin m, |z' i| ≤ (RNat : ℝ)
    · refine tendsto_const_nhds.mul ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (by
          simpa only [mul_zero] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
              ((m : ℝ) * ((k : ℝ) + 1) * (τ (z_j + c)).variation.real univ))
      let q₀ : Fin m → ℤ := fun i ↦ ⌊((N : ℝ) + 1) * z' i⌋
      have hq₀_mem : q₀ ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-Bnd N) (Bnd N)) := by
        rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
        have hzi := abs_le.mp (hz i)
        have hlo : ((-Bnd N : ℤ) : ℝ) ≤ ((N : ℝ) + 1) * z' i - 1 := by
          push_cast [Bnd]; nlinarith [hzi.1]
        have hhi : ((N : ℝ) + 1) * z' i ≤ (Bnd N : ℝ) := by
          push_cast [Bnd]; nlinarith [hzi.2]
        exact ⟨Int.le_floor.mpr (by linarith [Int.sub_one_lt_floor (((N : ℝ) + 1) * z' i)]),
          Int.floor_le_iff.mpr (by linarith)⟩
      have hsum_eq : (∑ q ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-Bnd N) (Bnd N)),
          (cell N q).indicator (fun _ ↦
            ∫ᵛ y, boxTent a' b' k (yProj y - grid N q) ∂[mulRR; τ (z_j + c)]) z') =
          ∫ᵛ y, boxTent a' b' k (yProj y - grid N q₀) ∂[mulRR; τ (z_j + c)] := by
        rw [Finset.sum_eq_single q₀]
        · have hq₀_cell : z' ∈ cell N q₀ := ⟨hz, fun _ ↦ rfl⟩
          exact indicator_of_mem hq₀_cell _
        · intro q _ hq
          exact indicator_of_notMem (fun hmem ↦ hq (funext fun i ↦ (hmem.2 i).symm)) _
        · exact fun h ↦ absurd hq₀_mem h
      rw [hsum_eq]
      have hint1 : (τ (z_j + c)).Integrable (fun y ↦ boxTent a' b' k (yProj y - grid N q₀)) :=
        Integrable.of_bound (hbt_cont.measurable.comp (hyProj_m.sub measurable_const)
          |>.aestronglyMeasurable) 1 (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hbt_01 _).1]; exact (hbt_01 _).2)
      have hint2 : (τ (z_j + c)).Integrable (fun y ↦ boxTent a' b' k (yProj y - z')) :=
        Integrable.of_bound (hbt_cont.measurable.comp (hyProj_m.sub measurable_const)
          |>.aestronglyMeasurable) 1 (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hbt_01 _).1]; exact (hbt_01 _).2)
      rw [← VectorMeasure.integral_fun_sub hint1 hint2]
      have hgrid_dist : ‖z' - grid N q₀‖ ≤ 1 / ((N : ℝ) + 1) := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i; rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hf1 := Int.floor_le (((N : ℝ) + 1) * z' i)
        have hf2 := Int.lt_floor_add_one (((N : ℝ) + 1) * z' i)
        dsimp [grid, q₀]
        have hlo : (⌊((N : ℝ) + 1) * z' i⌋ : ℝ) / ((N : ℝ) + 1) ≤ z' i :=
          (div_le_iff₀ hN_pos).mpr (by linarith)
        have hhi : z' i ≤ (⌊((N : ℝ) + 1) * z' i⌋ : ℝ) / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by
          rw [← add_div, le_div_iff₀ hN_pos]; linarith
        exact ⟨by linarith, by linarith⟩
      have hop : ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by simp
      calc ‖∫ᵛ y, (boxTent a' b' k (yProj y - grid N q₀) - boxTent a' b' k (yProj y - z'))
            ∂[mulRR; τ (z_j + c)]‖
          ≤ ((m : ℝ) * ((k : ℝ) + 1) * (1 / ((N : ℝ) + 1))) *
              ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * (τ (z_j + c)).variation.real univ := by
            refine VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ ?_)
            rw [Real.norm_eq_abs]
            refine (hbt_lip _ _).trans ?_
            rw [show (yProj y - grid N q₀) - (yProj y - z') = z' - grid N q₀ by abel]
            exact mul_le_mul_of_nonneg_left hgrid_dist (by positivity)
        _ ≤ ((m : ℝ) * ((k : ℝ) + 1) * (1 / ((N : ℝ) + 1))) * 1 *
              (τ (z_j + c)).variation.real univ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hop (by positivity)) measureReal_nonneg
        _ = ((m : ℝ) * ((k : ℝ) + 1) * (τ (z_j + c)).variation.real univ) *
              (1 / ((N : ℝ) + 1)) := by ring
    · simp [FkN, Fk, hη_zero hz]
  refine aestronglyMeasurable_of_tendsto_ae atTop hFk_aesm (ae_of_all _ fun ⟨z_j, z'⟩ ↦ ?_)
  refine tendsto_const_nhds.mul ?_
  let S_z : Set (Euc (Fin (m + 1))) := {y | yProj y - z' ∈ Q'}
  have hSz_m : MeasurableSet S_z := hQ'_m.preimage (hyProj_m.sub measurable_const)
  have htend_ind : Tendsto (fun k ↦ ∫ᵛ y, boxTent a' b' k (yProj y - z') ∂[mulRR; τ (z_j + c)])
      atTop (𝓝 (∫ᵛ y, S_z.indicator 1 y ∂[mulRR; τ (z_j + c)])) := by
    refine VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((boxTent_props hab' k).1.measurable.comp
        (hyProj_m.sub measurable_const)).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ ae_of_all _ fun y ↦ ?_) (ae_of_all _ fun y ↦ ?_)
    · obtain ⟨-, h01, -⟩ := boxTent_props hab' k
      rw [Real.norm_eq_abs, abs_of_nonneg (h01 _).1]; exact (h01 _).2
    · have hind_eq : (univ.pi fun i ↦ Ioo (a' i) (b' i)).indicator (1 : (Fin m → ℝ) → ℝ)
          (yProj y - z') = S_z.indicator (1 : Euc (Fin (m + 1)) → ℝ) y := by
        by_cases h : yProj y - z' ∈ Q'
        · have hyS : y ∈ S_z := h
          rw [indicator_of_mem h, indicator_of_mem hyS]; rfl
        · have hyS : y ∉ S_z := h
          rw [indicator_of_notMem h, indicator_of_notMem hyS]
      rw [← hind_eq]
      exact (boxTent_props hab' 0).2.2.2 (yProj y - z')
  have heq_apply : ∫ᵛ y, S_z.indicator (1 : Euc (Fin (m + 1)) → ℝ) y ∂[mulRR; τ (z_j + c)] =
      τ (z_j + c) {y | y.ofLp j = z_j + c ∧ yProj y - z' ∈ Q'} := by
    change ∫ᵛ y, S_z.indicator (fun _ ↦ (1 : ℝ)) y ∂[mulRR; τ (z_j + c)] = _
    rw [VectorMeasure.integral_indicator_const 1 hSz_m, mul_apply', one_mul]
    have hH := measurableSet_coordHyperplane j (z_j + c)
    have hconc := (isConcentratedOn_hyperplaneFluxSliceMeasure Ω σ μ ℱ j (z_j + c)).mono
      inter_subset_right
    have h0 : τ (z_j + c) (S_z \ coordHyperplane j (z_j + c)) = 0 :=
      (VectorMeasure.variation_apply_eq_zero hH.compl).mp (isConcentratedOn_iff.mp hconc) _
        (fun _ hx ↦ hx.2) (hSz_m.diff hH)
    conv_lhs => rw [← Set.inter_union_sdiff S_z (coordHyperplane j (z_j + c))]
    rw [(τ (z_j + c)).of_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hSz_m.inter hH) (hSz_m.diff hH), h0, add_zero]
    congr 1; ext y; simp [S_z, mem_coordHyperplane, and_comm]
  rwa [heq_apply] at htend_ind

private lemma face_integral_eq_flux_face {m : ℕ} {Ω : Set (Euc (Fin (m + 1)))}
    {σ : SignedMeasure (Euc (Fin (m + 1)))} {μ : Measure (Euc (Fin (m + 1)))}
    {ℱ : Set (Euc (Fin (m + 1))) → Set (Euc (Fin (m + 1))) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {η : Euc (Fin (m + 1)) → ℝ} (hη : ContDiff ℝ 1 η)
    (hcη : HasCompactSupport η) {a b : Fin (m + 1) → ℝ} (hab : ∀ i, a i < b i) (j : Fin (m + 1))
    {c : ℝ} (hc : c = a j ∨ c = b j) :
    let Q' : Set (Fin m → ℝ) := univ.pi fun i ↦ Ioo (a (j.succAbove i)) (b (j.succAbove i))
    Integrable (fun z : Euc (Fin (m + 1)) ↦ η z *
      hyperplaneFluxMap Ω σ μ ℱ j
        (frontier (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)))
        (z.ofLp j + c)) volume ∧
      ∫ t : ℝ, (∫ᵛ y, (∫ z' : Fin m → ℝ,
          η (coordSplitHomeomorph j (y.ofLp j - c, z')) *
            Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z') ∂volume)
        ∂[mulRR; hyperplaneFluxSliceMeasure Ω σ μ ℱ j t]) ∂volume =
      ∫ z : Euc (Fin (m + 1)), η z *
        hyperplaneFluxMap Ω σ μ ℱ j
          (frontier (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)))
          (z.ofLp j + c) ∂volume := by
  intro Q'
  let _ := hℱ.isFiniteMeasure_mu
  let τ : ℝ → SignedMeasure (Euc (Fin (m + 1))) := hyperplaneFluxSliceMeasure Ω σ μ ℱ j
  let ψ := coordSplitHomeomorph j
  have hψ_mp := measurePreserving_coordSplitHomeomorph j
  have hQ'_m : MeasurableSet Q' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  obtain ⟨R, hR⟩ := hcη.isCompact.isBounded.subset_closedBall 0
  let R' : ℝ := max R 0 + 1
  have hη_supp {z : Euc (Fin (m + 1))} (hz : η z ≠ 0) : ‖z‖ ≤ R' :=
    (mem_closedBall_zero_iff.mp (hR (subset_tsupport η hz))).trans
      ((le_max_left R 0).trans (by linarith))
  obtain ⟨Mη, hMη⟩ := hη.continuous.norm.bddAbove_range_of_hasCompactSupport hcη.norm
  let M' : ℝ := max Mη 0
  have hη_le (z : Euc (Fin (m + 1))) : |η z| ≤ M' :=
    (Real.norm_eq_abs _).symm.trans_le ((hMη ⟨z, rfl⟩).trans (le_max_left _ _))
  let Bz : Set (Fin m → ℝ) := Metric.closedBall 0 R'
  have hη_Bz {s : ℝ} {z' : Fin m → ℝ} (hz' : z' ∉ Bz) : η (ψ (s, z')) = 0 := by
    by_contra hne
    have hn := hη_supp hne
    refine hz' (mem_closedBall_zero_iff.mpr ?_)
    rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ R')]
    intro i
    simpa [ψ, coordSplitHomeomorph_apply] using
      (PiLp.norm_apply_le (ψ (s, z')) (j.succAbove i)).trans hn
  have hslice_eq (t : ℝ) :
      (∫ᵛ y, (∫ z' : Fin m → ℝ, η (ψ (y.ofLp j - c, z')) *
          Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z') ∂volume) ∂[mulRR; τ t]) =
        ∫ z' : Fin m → ℝ, η (ψ (t - c, z')) *
          τ t {y | y.ofLp j = t ∧ (fun i ↦ y.ofLp (j.succAbove i)) - z' ∈ Q'} ∂volume := by
    have hcongr_y : (fun y : Euc (Fin (m + 1)) ↦ ∫ z' : Fin m → ℝ, η (ψ (y.ofLp j - c, z')) *
          Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z') ∂volume) =ᵐ[(τ t).variation]
        fun y : Euc (Fin (m + 1)) ↦ ∫ z' : Fin m → ℝ, η (ψ (t - c, z')) *
          Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z') ∂volume := by
      have hconc := (isConcentratedOn_hyperplaneFluxSliceMeasure Ω σ μ ℱ j t).mono
        inter_subset_right
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc)] with y hy
      have hyj : y.ofLp j = t := by simpa [mem_coordHyperplane] using hy
      simp_rw [hyj]
    rw [VectorMeasure.integral_congr_ae hcongr_y]
    let K : (Fin m → ℝ) → Euc (Fin (m + 1)) → ℝ := fun z' y ↦
      η (ψ (t - c, z')) * Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z')
    have hK_meas : Measurable (uncurry K) :=
      (hη.continuous.measurable.comp
        (ψ.continuous.measurable.comp (measurable_const.prodMk measurable_fst))).mul
        ((measurable_const.indicator hQ'_m).comp
          ((Measurable.of_eval fun i ↦
            (EuclideanSpace.proj (𝕜 := ℝ) (j.succAbove i)).continuous.measurable.comp
              measurable_snd).sub measurable_fst))
    have hK_int : Integrable (uncurry K) ((volume : Measure (Fin m → ℝ)).prod (τ t).variation) := by
      have hBz_fin : (volume : Measure (Fin m → ℝ)) Bz ≠ ⊤ :=
        (isCompact_closedBall (0 : Fin m → ℝ) R').measure_lt_top.ne
      have hdom : Integrable (fun p : (Fin m → ℝ) × Euc (Fin (m + 1)) ↦
          Bz.indicator (fun _ ↦ M') p.1) ((volume : Measure (Fin m → ℝ)).prod (τ t).variation) :=
        ((integrableOn_const (hs := hBz_fin)).integrable_indicator
          isClosed_closedBall.measurableSet).comp_fst (τ t).variation
      refine hdom.mono' hK_meas.aestronglyMeasurable (ae_of_all _ fun ⟨z', y⟩ ↦ ?_)
      dsimp only [uncurry, K]
      by_cases hz' : z' ∈ Bz
      · rw [indicator_of_mem hz', Real.norm_eq_abs, abs_mul]
        have hi_le : |Q'.indicator (1 : (Fin m → ℝ) → ℝ)
            ((fun i ↦ y.ofLp (j.succAbove i)) - z')| ≤ 1 := by
          by_cases hq : (fun i ↦ y.ofLp (j.succAbove i)) - z' ∈ Q' <;> simp [hq]
        exact (mul_le_of_le_one_right (abs_nonneg _) hi_le).trans (hη_le _)
      · simp [hz', hη_Bz hz']
    rw [← integral_integral_mulRR_swap volume (τ t) hK_int]
    refine integral_congr_ae (ae_of_all _ fun z' ↦ ?_)
    let S_z : Set (Euc (Fin (m + 1))) := {y | (fun i ↦ y.ofLp (j.succAbove i)) - z' ∈ Q'}
    have hSz_m : MeasurableSet S_z :=
      hQ'_m.preimage ((Measurable.of_eval fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (j.succAbove i)).continuous.measurable).sub measurable_const)
    have hK_eq (y : Euc (Fin (m + 1))) :
        K z' y = S_z.indicator (fun _ ↦ η (ψ (t - c, z'))) y := by
      by_cases hy : y ∈ S_z
      · rw [indicator_of_mem hy]
        have hyQ : (fun i ↦ y.ofLp (j.succAbove i)) - z' ∈ Q' := hy
        simp [K, hyQ]
      · rw [indicator_of_notMem hy]
        have hyQ : (fun i ↦ y.ofLp (j.succAbove i)) - z' ∉ Q' := hy
        simp [K, hyQ]
    simp_rw [hK_eq]
    rw [VectorMeasure.integral_indicator_const _ hSz_m, mul_apply']
    congr 1
    have hH := measurableSet_coordHyperplane j t
    have hconc := (isConcentratedOn_hyperplaneFluxSliceMeasure Ω σ μ ℱ j t).mono inter_subset_right
    have h0 : τ t (S_z \ coordHyperplane j t) = 0 :=
      (VectorMeasure.variation_apply_eq_zero hH.compl).mp (isConcentratedOn_iff.mp hconc) _
        (fun _ hx ↦ hx.2) (hSz_m.diff hH)
    conv_lhs => rw [← Set.inter_union_sdiff S_z (coordHyperplane j t)]
    rw [(τ t).of_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
      (hSz_m.inter hH) (hSz_m.diff hH), h0, add_zero]
    congr 1; ext y; simp [S_z, mem_coordHyperplane, and_comm]
  let G : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ η (ψ p) *
    τ (p.1 + c) {y | y.ofLp j = p.1 + c ∧ (fun i ↦ y.ofLp (j.succAbove i)) - p.2 ∈ Q'}
  have hG_aesm : AEStronglyMeasurable G (volume.prod volume) :=
    aestronglyMeasurable_slice_box_eval hℱ hη.continuous hcη (fun i ↦ hab (j.succAbove i)) j c
  have hmp_sub := measurePreserving_add_right (volume : Measure ℝ) c
  have hG_int : Integrable G (volume.prod volume) := by
    have hH := integrable_hyperplaneCollarLimit_toReal hℱ.isOpen_domain
      hℱ.isMeasureConcentratedOn_mu j MeasurableSet.univ
    have h1 : Integrable (fun s : ℝ ↦ (hyperplaneCollarLimit Ω μ j (s + c) univ).toReal)
        volume :=
      (hmp_sub.integrable_comp_emb (Homeomorph.addRight c).measurableEmbedding).mpr hH
    have hBz_fin : (volume : Measure (Fin m → ℝ)) Bz ≠ ⊤ :=
      (isCompact_closedBall (0 : Fin m → ℝ) R').measure_lt_top.ne
    have h2 : Integrable (Bz.indicator (fun _ : Fin m → ℝ ↦ M')) volume :=
      (integrableOn_const (hs := hBz_fin)).integrable_indicator isClosed_closedBall.measurableSet
    refine (h1.mul_prod h2).mono' hG_aesm (ae_of_all _ fun ⟨z_j, z'⟩ ↦ ?_)
    by_cases hz' : z' ∈ Bz
    · simp only [G, hz', indicator_of_mem, Real.norm_eq_abs, abs_mul]
      let Ey : Set (Euc (Fin (m + 1))) :=
        {y | y.ofLp j = z_j + c ∧ (fun i ↦ y.ofLp (j.succAbove i)) - z' ∈ Q'}
      have hτ_le : |τ (z_j + c) Ey| ≤ (hyperplaneCollarLimit Ω μ j (z_j + c) univ).toReal := by
        have htr := ENNReal.toReal_mono
          (measure_ne_top (hyperplaneCollarLimit Ω μ j (z_j + c)) univ)
          (((τ (z_j + c)).eNorm_measure_le_variation Ey).trans
            ((variation_hyperplaneFluxSliceMeasure_le hℱ j (z_j + c) Ey).trans
              (measure_mono (subset_univ Ey))))
        rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at htr
      rw [mul_comm ((hyperplaneCollarLimit _ _ _ _ _).toReal)]
      exact mul_le_mul (hη_le _) hτ_le (abs_nonneg _) (by positivity)
    · simp [G, hz', hη_Bz hz']
  let Target : Euc (Fin (m + 1)) → ℝ := fun z ↦ η z *
    hyperplaneFluxMap Ω σ μ ℱ j
      (frontier (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)))
      (z.ofLp j + c)
  have hG_ae_target : G =ᵐ[volume.prod volume] Target ∘ ψ := by
    have hae_z : ∀ᵐ z : Euc (Fin (m + 1)) ∂volume, G (ψ.symm z) = Target z := by
      filter_upwards [ae_translate_cauchyFlux_openCube_eq_sum_pos_faces hℱ hab] with z
        ⟨hzK, hskel, _⟩
      have hψ_z : ψ (ψ.symm z) = z := ψ.apply_symm_apply z
      have hzj : (ψ.symm z).1 = z.ofLp j := by rw [coordSplitHomeomorph_symm_apply]
      have hzi (i : Fin m) : (ψ.symm z).2 i = z.ofLp (j.succAbove i) := by
        rw [coordSplitHomeomorph_symm_apply]
      have hzj_notK : z.ofLp j + c ∉ badHyperplaneSetK Ω σ μ j := by
        rcases hc with rfl | rfl
        · exact (hzK j).1
        · exact (hzK j).2
      have hzj_notMu : z.ofLp j + c ∉ badHyperplaneSetMu Ω μ j := fun hm ↦
        hzj_notK (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ω σ μ j (Or.inl hm))
      dsimp [G, Target, τ]
      rw [hψ_z, hzj, hyperplaneFluxSliceMeasure_def, ite_eq_right hzj_notK,
        hyperplaneFluxMap_of_notMem hzj_notK]
      congr 1
      have hset : {y : Euc (Fin (m + 1)) | y.ofLp j = z.ofLp j + c ∧
          (fun i ↦ y.ofLp (j.succAbove i)) - (ψ.symm z).2 ∈ Q'} =
          (frontier (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)) ∩
              coordHyperplane j (z.ofLp j + c)) \
            cubeTwoSkeleton (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i) := by
        rw [← openFace_eq_frontier_sdiff_twoSkeleton hab j z hc]
        ext y; simp only [Q', Set.mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left,
          Pi.sub_apply, mem_Ioo, hzi]
        exact and_congr_right fun _ ↦ forall_congr' fun i ↦
          ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      rw [hset]
      let τ_z := extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j (z.ofLp j + c))
      let F_set := frontier (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)) ∩
        coordHyperplane j (z.ofLp j + c)
      let Sk := cubeTwoSkeleton (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)
      have hFm : MeasurableSet F_set :=
        isClosed_frontier.measurableSet.inter (measurableSet_coordHyperplane j _)
      have hSkm : MeasurableSet Sk := measurableSet_cubeTwoSkeleton _ _
      have hSk_null : τ_z.variation Sk = 0 := by
        have hvar_le := variation_extendedCauchyFluxMeasure_coordHalfSpacePos_le hℱ hzj_notMu Sk
        have h0 : hyperplaneCollarLimit Ω μ j (z.ofLp j + c) Sk = 0 := by
          rcases hc with rfl | rfl
          · exact (hasNullCubeTwoSkeleton_iff.mp hskel j).1
          · exact (hasNullCubeTwoSkeleton_iff.mp hskel j).2
        exact nonpos_iff_eq_zero.mp (hvar_le.trans_eq h0)
      have h0 : τ_z (F_set ∩ Sk) = 0 :=
        (VectorMeasure.variation_apply_eq_zero hSkm).mp hSk_null _ inter_subset_right
          (hFm.inter hSkm)
      change τ_z (F_set \ Sk) = τ_z F_set
      conv_rhs => rw [← Set.inter_union_sdiff F_set Sk]
      rw [τ_z.of_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hFm.inter hSkm)
        (hFm.diff hSkm), h0, zero_add]
    filter_upwards [hψ_mp.quasiMeasurePreserving.ae hae_z] with p hp
    rwa [ψ.symm_apply_apply] at hp
  have hTarget_int : Integrable Target volume :=
    (hψ_mp.integrable_comp_emb ψ.measurableEmbedding).mp (hG_int.congr hG_ae_target)
  refine ⟨hTarget_int, ?_⟩
  dsimp only [ψ, τ] at hslice_eq
  simp_rw [hslice_eq]
  rw [← hmp_sub.integral_comp (Homeomorph.addRight c).measurableEmbedding]
  have hcongr_s : (∫ x : ℝ, ∫ z' : Fin m → ℝ,
      η ((coordSplitHomeomorph j) (x + c - c, z')) *
        (hyperplaneFluxSliceMeasure Ω σ μ ℱ j (x + c))
          {y | y.ofLp j = x + c ∧ (fun i ↦ y.ofLp (j.succAbove i)) - z' ∈ Q'} ∂volume ∂volume) =
      ∫ z_j : ℝ, ∫ z' : Fin m → ℝ, G (z_j, z') ∂volume ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [G, ψ, τ]
    rw [add_sub_cancel_right]
  rw [hcongr_s, ← integral_prod G hG_int, integral_congr_ae hG_ae_target]
  exact hψ_mp.integral_comp ψ.measurableEmbedding Target

/-- **Theorem 8.2 (`\label{thm:flux_globalrecovery}`)**: the constructed field $\mathbf{F}$ lies in
$\mathcal{DM}^{\mathrm{ext}}(\Omega)$ and satisfies $-\mathrm{div}\,\mathbf{F} = \sigma$ in
$\Omega$. -/
theorem isExtendedDivMeasure_and_divMeasure_constructedFluxField {Ω : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    IsExtendedDivMeasure Ω (constructedFluxField Ω σ μ ℱ) ∧
      divMeasure Ω (constructedFluxField Ω σ μ ℱ) = -σ := by
  let _ := hℱ.isFiniteMeasure_mu
  have hΩ := hℱ.isOpen_domain
  let F := constructedFluxField Ω σ μ ℱ
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hF0 : constructedFluxField Ω σ μ ℱ = 0 := by ext A _ j; exact Fin.elim0 j
    have hσ0 : σ = 0 := by
      rcases Ω.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · ext A hA
        exact (VectorMeasure.variation_apply_eq_zero MeasurableSet.empty.compl).mp
          (isConcentratedOn_iff.mp hℱ.isConcentratedOn_sigma) A (by simp) hA
      · have hΩ_univ : Ω = univ := eq_univ_of_forall fun x ↦ by
          rw [Subsingleton.elim x x₀]; exact hx₀
        subst hΩ_univ
        have hcc : IsCompactlyContained (univ : Set (Euc (Fin 0))) univ :=
          isCompactlyContained_iff.mpr ⟨by simp, fun _ _ ↦ mem_univ _⟩
        have hbal := hℱ.balance isOpen_univ hcc
        have hfr : frontier (univ : Set (Euc (Fin 0))) = ∅ := frontier_univ
        have hu_ad : (univ : Set (Euc (Fin 0))) ∈ adaptedOpenClass univ μ := by
          refine mem_adaptedOpenClass.mpr ⟨isOpen_univ, hcc, ?_⟩
          rw [collarLimInf_eq_liminf_sdiff_parallelSet]; simp [parallelSet_univ]
        rw [hfr, hℱ.apply_empty hu_ad] at hbal
        ext A _
        rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
        · simp
        · have hA_univ : A = univ := eq_univ_of_forall fun x ↦ by
            rw [Subsingleton.elim x a]; exact ha
          rw [hA_univ, ← hbal, _root_.zero_apply]
    rw [hF0, hσ0, neg_zero]
    exact ⟨isExtendedDivMeasure_zero Ω, divMeasure_zero Ω⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    refine isExtendedDivMeasure_and_divMeasure_eq_of_integral_smooth_eq hΩ
      (isConcentratedOn_constructedFluxField Ω σ μ ℱ) hℱ.isConcentratedOn_sigma.neg
      fun φ hφ hcφ hsφ ↦ ?_
    obtain ⟨ρ, hρ⟩ := exists_isStandardMollifier (n := m + 1)
    let e : Fin (m + 1) → Euc (Fin (m + 1)) := fun j ↦ EuclideanSpace.single j 1
    let A_fn : ℝ → Euc (Fin (m + 1)) → ℝ := fun δ x ↦
      ∑ j : Fin (m + 1), ∫ᵛ y, fderiv ℝ (scaledMollifier ρ δ) (y - x) (e j)
        ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j]
    let B_fn : ℝ → Euc (Fin (m + 1)) → ℝ := fun δ x ↦
      ∫ᵛ y, scaledMollifier ρ δ (y - x) ∂[mulRR; σ]
    have hcpt_fderiv {g : Euc (Fin (m + 1)) → ℝ} (hg : HasCompactSupport g) :
        HasCompactSupport (fderiv ℝ g) :=
      hg.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun _ hx ↦ by
          by_contra hx'
          exact hx (by rw [(notMem_tsupport_iff_eventuallyEq.mp hx').fderiv_eq]; simp))
          (isClosed_tsupport _))
    have hcpt_fderiv_apply {g : Euc (Fin (m + 1)) → ℝ} (hg : HasCompactSupport g)
        (v : Euc (Fin (m + 1))) : HasCompactSupport (fun z ↦ fderiv ℝ g z v) :=
      (hcpt_fderiv hg).isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun _ hx ↦ by
          by_contra hx'
          have h0 : fderiv ℝ g _ = 0 := image_eq_zero_of_notMem_tsupport hx'
          exact hx (by simp [h0]))
          (isClosed_tsupport _))
    have hA_each_cont {δ : ℝ} (hδ : 0 < δ) (j : Fin (m + 1)) : Continuous (fun x ↦
        ∫ᵛ y, fderiv ℝ (scaledMollifier ρ δ) (y - x) (e j)
          ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j]) := by
      obtain ⟨hcd_δ, -, -, hcpt_δ, -⟩ := scaledMollifier_props_aux hρ hδ
      have hcd1_δ : ContDiff ℝ 1 (scaledMollifier ρ δ) := hcd_δ.of_le (by simp)
      obtain ⟨Mdρ, hMdρ⟩ := (hcd1_δ.continuous_fderiv one_ne_zero).norm
        |>.bddAbove_range_of_hasCompactSupport (hcpt_fderiv hcpt_δ).norm
      refine VectorMeasure.continuous_of_dominated (bound := fun _ ↦ max Mdρ 0)
        (fun x ↦ (((hcd1_δ.continuous_fderiv one_ne_zero).comp
          (continuous_id.sub continuous_const)).clm_apply continuous_const).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun y ↦ (le_opNorm _ _).trans <|
          (mul_le_mul ((hMdρ ⟨y - x, rfl⟩).trans (le_max_left _ _))
            (by simp [e, EuclideanSpace.single, PiLp.norm_single]) (norm_nonneg _)
            (by positivity)).trans_eq (mul_one _))
        (integrable_const _)
        (ae_of_all _ fun y ↦ ((hcd1_δ.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id)).clm_apply continuous_const)
    have hAB_eq_on {δ : ℝ} (hδ : 0 < δ) : EqOn (A_fn δ) (B_fn δ) (parallelSet Ω δ) := by
      obtain ⟨hcd_δ, hnn_δ, hts_δ, hcpt_δ, -⟩ := scaledMollifier_props_aux hρ hδ
      have hcd1_δ : ContDiff ℝ 1 (scaledMollifier ρ δ) := hcd_δ.of_le (by simp)
      obtain ⟨Mρ, hMρ⟩ := hcd_δ.continuous.norm.bddAbove_range_of_hasCompactSupport hcpt_δ.norm
      obtain ⟨Mdρ, hMdρ⟩ := (hcd1_δ.continuous_fderiv one_ne_zero).norm
        |>.bddAbove_range_of_hasCompactSupport (hcpt_fderiv hcpt_δ).norm
      have hA_cont : Continuous (A_fn δ) := by
        have hs : ∀ s : Finset (Fin (m + 1)), Continuous (fun x ↦ ∑ j ∈ s,
            ∫ᵛ y, fderiv ℝ (scaledMollifier ρ δ) (y - x) (e j)
              ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j]) := fun s ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => exact continuous_const
          | insert j s hjs ih =>
            simp_rw [Finset.sum_insert hjs]
            exact (hA_each_cont hδ j).add ih
        exact hs Finset.univ
      have hB_cont : Continuous (B_fn δ) :=
        VectorMeasure.continuous_of_dominated (bound := fun _ ↦ max Mρ 0)
          (fun x ↦ (hcd_δ.continuous.comp
            (continuous_id.sub continuous_const)).aestronglyMeasurable)
          (fun x ↦ ae_of_all _ fun y ↦ (hMρ ⟨y - x, rfl⟩).trans (le_max_left _ _))
          (integrable_const _)
          (ae_of_all _ fun y ↦ hcd_δ.continuous.comp (continuous_const.sub continuous_id))
      have hcube_eq {a b : Fin (m + 1) → ℝ} (hab : ∀ i, a i < b i)
          (hQ_sub : ∀ z ∈ closedBall (0 : Euc (Fin (m + 1))) δ,
            IsCompactlyContained (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)) Ω) :
          ∫ x in openCube a b, A_fn δ x ∂volume = ∫ x in openCube a b, B_fn δ x ∂volume := by
        let Q := openCube a b
        have hQ_fin : (volume : Measure (Euc (Fin (m + 1)))).restrict Q univ < ⊤ := by
          rw [Measure.restrict_apply_univ]
          exact ((isCompact_closedCube a b).measure_lt_top).trans_le'
            (measure_mono (openCube_subset_closedCube a b))
        let _ : IsFiniteMeasure (volume.restrict Q) := ⟨hQ_fin⟩
        have hlhs : ∫ x in Q, A_fn δ x ∂volume =
            ∑ j : Fin (m + 1), ∫ z : Euc (Fin (m + 1)), scaledMollifier ρ δ z *
              hyperplaneFluxMap Ω σ μ ℱ j
                (frontier (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)))
                (z.ofLp j + a j) ∂volume -
            ∑ j : Fin (m + 1), ∫ z : Euc (Fin (m + 1)), scaledMollifier ρ δ z *
              hyperplaneFluxMap Ω σ μ ℱ j
                (frontier (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)))
                (z.ofLp j + b j) ∂volume := by
          rw [← Finset.sum_sub_distrib]
          have hsum_int : ∫ x in Q, A_fn δ x ∂volume = ∑ j : Fin (m + 1),
              ∫ x in Q, (∫ᵛ y, fderiv ℝ (scaledMollifier ρ δ) (y - x) (e j)
                ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j]) ∂volume := by
            dsimp [A_fn]
            exact integral_finset_sum_real Finset.univ fun j _ ↦
              ((hA_each_cont hδ j).continuousOn.integrableOn_compact
                (isCompact_closedCube a b)).mono_set (openCube_subset_closedCube a b)
          rw [hsum_int]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          let F_j := constructedFluxCoordMeasure Ω σ μ ℱ j
          let K_j : Euc (Fin (m + 1)) → Euc (Fin (m + 1)) → ℝ := fun x y ↦
            fderiv ℝ (scaledMollifier ρ δ) (y - x) (e j)
          have hKj_cont : Continuous (uncurry K_j) :=
            ((hcd1_δ.continuous_fderiv one_ne_zero).comp
              (continuous_snd.sub continuous_fst)).clm_apply continuous_const
          have hKj_int : Integrable (uncurry K_j) ((volume.restrict Q).prod F_j.variation) :=
            Integrable.of_bound hKj_cont.aestronglyMeasurable (max Mdρ 0) (ae_of_all _ fun ⟨x, y⟩ ↦
              (le_opNorm _ _).trans <| (mul_le_mul ((hMdρ ⟨y - x, rfl⟩).trans (le_max_left _ _))
                (by simp [e, EuclideanSpace.single, PiLp.norm_single]) (norm_nonneg _)
                (by positivity)).trans_eq (mul_one _))
          rw [integral_integral_mulRR_swap (volume.restrict Q) F_j hKj_int]
          let ψ := coordSplitHomeomorph j
          let Q' : Set (Fin m → ℝ) := univ.pi fun i ↦ Ioo (a (j.succAbove i)) (b (j.succAbove i))
          let Ia : Euc (Fin (m + 1)) → ℝ := fun y ↦ ∫ z' : Fin m → ℝ,
            scaledMollifier ρ δ (ψ (y.ofLp j - a j, z')) *
              Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z') ∂volume
          let Ib : Euc (Fin (m + 1)) → ℝ := fun y ↦ ∫ z' : Fin m → ℝ,
            scaledMollifier ρ δ (ψ (y.ofLp j - b j, z')) *
              Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z') ∂volume
          have hinner_eq (y : Euc (Fin (m + 1))) :
              (∫ x in Q, K_j x y ∂volume) = Ia y - Ib y := by
            rw [setIntegral_openCube_fderiv_sub hcd1_δ hab j y]
            have hQ'_m : MeasurableSet Q' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
            have hint_c (c : ℝ) : Integrable (fun z' : Fin m → ℝ ↦
                scaledMollifier ρ δ (ψ (y.ofLp j - c, z')) *
                  Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z')) volume := by
              let hmp := volume.measurePreserving_sub_left (fun i ↦ y.ofLp (j.succAbove i))
              refine (hmp.integrable_comp_emb (Homeomorph.subLeft _).measurableEmbedding).mp ?_
              have hcont_x' : Continuous (fun x' : Fin m → ℝ ↦
                  scaledMollifier ρ δ
                    (ψ (y.ofLp j - c, (fun i ↦ y.ofLp (j.succAbove i)) - x'))) :=
                hcd_δ.continuous.comp (ψ.continuous.comp
                  (continuous_const.prodMk (continuous_const.sub continuous_id)))
              have hQ'_cpt : IsCompact
                  (univ.pi fun i ↦ Icc (a (j.succAbove i)) (b (j.succAbove i))) :=
                isCompact_univ_pi fun _ ↦ isCompact_Icc
              have hint_on : IntegrableOn (fun x' : Fin m → ℝ ↦
                  scaledMollifier ρ δ
                    (ψ (y.ofLp j - c, (fun i ↦ y.ofLp (j.succAbove i)) - x'))) Q' volume :=
                (hcont_x'.continuousOn.integrableOn_compact hQ'_cpt).mono_set
                  (pi_mono fun _ _ ↦ Ioo_subset_Icc_self)
              refine hint_on.integrable_indicator hQ'_m |>.congr (ae_of_all _ fun x' ↦ ?_)
              dsimp [Homeomorph.subLeft_apply]
              have hs : (fun i ↦ y.ofLp (j.succAbove i)) -
                  ((fun i ↦ y.ofLp (j.succAbove i)) - x') = x' := sub_sub_cancel _ _
              by_cases hx' : x' ∈ Q' <;> simp [hx', hs]
            simp_rw [sub_mul]
            exact integral_sub (hint_c (a j)) (hint_c (b j))
          have hIc_cont_bdd (c : ℝ) : Continuous (fun y : Euc (Fin (m + 1)) ↦ ∫ z' : Fin m → ℝ,
              scaledMollifier ρ δ (ψ (y.ofLp j - c, z')) *
                Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z') ∂volume) ∧
              ∃ C, ∀ y : Euc (Fin (m + 1)), |∫ z' : Fin m → ℝ,
                scaledMollifier ρ δ (ψ (y.ofLp j - c, z')) *
                  Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z') ∂volume| ≤ C := by
            have hQ'_m : MeasurableSet Q' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
            have hrewrite (y : Euc (Fin (m + 1))) :
                (∫ z' : Fin m → ℝ,
                  scaledMollifier ρ δ (ψ (y.ofLp j - c, z')) *
                    Q'.indicator 1 ((fun i ↦ y.ofLp (j.succAbove i)) - z') ∂volume) =
                ∫ x' in Q', scaledMollifier ρ δ
                  (ψ (y.ofLp j - c, (fun i ↦ y.ofLp (j.succAbove i)) - x')) ∂volume := by
              rw [← integral_indicator hQ'_m,
                ← integral_sub_left_volume (fun i ↦ y.ofLp (j.succAbove i))]
              refine integral_congr_ae (ae_of_all _ fun z' ↦ ?_)
              have hs : (fun i ↦ y.ofLp (j.succAbove i)) -
                  ((fun i ↦ y.ofLp (j.succAbove i)) - z') = z' := sub_sub_cancel _ _
              by_cases hz' : z' ∈ Q' <;> simp [hz', hs]
            simp_rw [hrewrite]
            have hQ'_fin : (volume : Measure (Fin m → ℝ)) Q' < ⊤ :=
              ((isCompact_univ_pi fun i ↦ isCompact_Icc (a := a (j.succAbove i))
                (b := b (j.succAbove i))).measure_lt_top).trans_le'
                (measure_mono (pi_mono fun _ _ ↦ Ioo_subset_Icc_self))
            let _ : IsFiniteMeasure (volume.restrict Q') :=
              ⟨by rwa [Measure.restrict_apply_univ]⟩
            have hcont_fn : Continuous (fun y : Euc (Fin (m + 1)) ↦ ∫ x' in Q',
                scaledMollifier ρ δ
                  (ψ (y.ofLp j - c, (fun i ↦ y.ofLp (j.succAbove i)) - x')) ∂volume) :=
              MeasureTheory.continuous_of_dominated (bound := fun _ ↦ max Mρ 0)
                (fun y ↦ (hcd_δ.continuous.comp (ψ.continuous.comp
                  (continuous_const.prodMk
                    (continuous_const.sub continuous_id)))).aestronglyMeasurable)
                (fun y ↦ ae_of_all _ fun x' ↦ (hMρ ⟨_, rfl⟩).trans (le_max_left Mρ 0))
                (integrable_const _)
                (ae_of_all _ fun x' ↦ hcd_δ.continuous.comp (ψ.continuous.comp
                  (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const).prodMk
                    (continuous_pi fun i ↦
                      (EuclideanSpace.proj (𝕜 := ℝ) (j.succAbove i)).continuous.sub
                        continuous_const))))
            refine ⟨hcont_fn, ⟨max Mρ 0 * (volume.restrict Q').real univ, fun y ↦ ?_⟩⟩
            rw [← Real.norm_eq_abs]
            exact norm_integral_le_of_norm_le_const
              (ae_of_all _ fun x' ↦ (hMρ ⟨_, rfl⟩).trans (le_max_left Mρ 0))
          obtain ⟨hIa_cont, C_a, hIa_bdd⟩ := hIc_cont_bdd (a j)
          obtain ⟨hIb_cont, C_b, hIb_bdd⟩ := hIc_cont_bdd (b j)
          have hIa_int : F_j.Integrable Ia := Integrable.of_bound hIa_cont.aestronglyMeasurable C_a
            (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hIa_bdd y))
          have hIb_int : F_j.Integrable Ib := Integrable.of_bound hIb_cont.aestronglyMeasurable C_b
            (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hIb_bdd y))
          simp_rw [hinner_eq]
          rw [VectorMeasure.integral_fun_sub hIa_int hIb_int,
            (integral_constructedFluxCoordMeasure_eq hℱ j hIa_cont.measurable hIa_bdd).2,
            (integral_constructedFluxCoordMeasure_eq hℱ j hIb_cont.measurable hIb_bdd).2,
            (face_integral_eq_flux_face hℱ hcd1_δ hcpt_δ hab j (Or.inl rfl)).2,
            (face_integral_eq_flux_face hℱ hcd1_δ hcpt_δ hab j (Or.inr rfl)).2]
        have hrhs : ∫ x in Q, B_fn δ x ∂volume =
            ∫ z : Euc (Fin (m + 1)), scaledMollifier ρ δ z *
              σ (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)) ∂volume := by
          let K_σ : Euc (Fin (m + 1)) → Euc (Fin (m + 1)) → ℝ := fun x y ↦
            scaledMollifier ρ δ (y - x)
          have hKσ_cont : Continuous (uncurry K_σ) :=
            hcd_δ.continuous.comp (continuous_snd.sub continuous_fst)
          have hKσ_int : Integrable (uncurry K_σ) ((volume.restrict Q).prod σ.variation) :=
            Integrable.of_bound hKσ_cont.aestronglyMeasurable (max Mρ 0)
              (ae_of_all _ fun ⟨x, y⟩ ↦ (hMρ ⟨y - x, rfl⟩).trans (le_max_left _ _))
          rw [integral_integral_mulRR_swap (volume.restrict Q) σ hKσ_int]
          have hinner_σ (y : Euc (Fin (m + 1))) :
              (∫ x in Q, K_σ x y ∂volume) =
                ∫ z : Euc (Fin (m + 1)), scaledMollifier ρ δ z *
                  (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)).indicator 1 y
                  ∂volume := by
            rw [← integral_indicator (measurableSet_openCube a b), ← integral_sub_left_volume y]
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            have hmem : y - z ∈ Q ↔
                y ∈ openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i) := by
              simp only [Q, mem_openCube, mem_Ioo, PiLp.sub_apply]
              exact forall_congr' fun i ↦
                ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
                  fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
            have hs : y - (y - z) = z := sub_sub_cancel y z
            dsimp only [Q] at hmem ⊢
            by_cases hz : y - z ∈ openCube a b
            · rw [indicator_of_mem hz, indicator_of_mem (hmem.mp hz), Pi.one_apply, mul_one]
              simp [K_σ, hs]
            · rw [indicator_of_notMem hz, indicator_of_notMem (mt hmem.mpr hz), mul_zero]
          simp_rw [hinner_σ]
          let L : Euc (Fin (m + 1)) → Euc (Fin (m + 1)) → ℝ := fun z y ↦
            scaledMollifier ρ δ z *
              (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)).indicator 1 y
          have hL_meas : Measurable (uncurry L) := by
            refine (hcd_δ.continuous.measurable.comp measurable_fst).mul ?_
            have heq : (fun p : Euc (Fin (m + 1)) × Euc (Fin (m + 1)) ↦
                (openCube (fun i ↦ p.1.ofLp i + a i) (fun i ↦ p.1.ofLp i + b i)).indicator
                  (1 : Euc (Fin (m + 1)) → ℝ) p.2) =
                fun p ↦ Q.indicator 1 (p.2 - p.1) := by
              ext ⟨z, y⟩
              have hmem : y - z ∈ Q ↔
                  y ∈ openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i) := by
                simp only [Q, mem_openCube, mem_Ioo, PiLp.sub_apply]
                exact forall_congr' fun i ↦
                  ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
                    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
              by_cases hz : y - z ∈ Q
              · rw [indicator_of_mem (hmem.mp hz), indicator_of_mem hz]; rfl
              · rw [indicator_of_notMem (mt hmem.mpr hz), indicator_of_notMem hz]
            rw [heq]
            exact (measurable_const.indicator (measurableSet_openCube a b)).comp
              (measurable_snd.sub measurable_fst)
          have hL_int : Integrable (uncurry L) (volume.prod σ.variation) := by
            have hρ_int : Integrable (scaledMollifier ρ δ) volume :=
              hcd_δ.continuous.integrable_of_hasCompactSupport hcpt_δ
            refine (hρ_int.comp_fst σ.variation).mono' hL_meas.aestronglyMeasurable
              (ae_of_all _ fun ⟨z, y⟩ ↦ ?_)
            dsimp only [uncurry, L]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn_δ z)]
            refine mul_le_of_le_one_right (hnn_δ z) ?_
            by_cases hy : y ∈ openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i) <;>
              simp [hy]
          rw [← integral_integral_mulRR_swap volume σ hL_int]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          have hQm := measurableSet_openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)
          have hLz (y : Euc (Fin (m + 1))) : L z y =
              (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)).indicator
                (fun _ ↦ scaledMollifier ρ δ z) y := by
            by_cases hy : y ∈ openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i) <;>
              simp [L, hy]
          simp_rw [hLz]
          rw [VectorMeasure.integral_indicator_const _ hQm, mul_apply']
        rw [hlhs, hrhs]
        have hfa (j : Fin (m + 1)) :=
          (face_integral_eq_flux_face hℱ hcd1_δ hcpt_δ hab j (Or.inl rfl)).1
        have hfb (j : Fin (m + 1)) :=
          (face_integral_eq_flux_face hℱ hcd1_δ hcpt_δ hab j (Or.inr rfl)).1
        rw [← integral_finset_sum_real _ fun j _ ↦ hfa j,
          ← integral_finset_sum_real _ fun j _ ↦ hfb j,
          ← integral_sub (integrable_finset_sum_real _ fun j _ ↦ hfa j)
            (integrable_finset_sum_real _ fun j _ ↦ hfb j)]
        refine integral_congr_ae ?_
        filter_upwards [ae_translate_cauchyFlux_openCube_eq_sum_pos_faces hℱ hab] with z
          ⟨hzK, _, hloc⟩
        by_cases hz_supp : z ∈ tsupport (scaledMollifier ρ δ)
        · have hQz_Ω : IsCompactlyContained
              (openCube (fun i ↦ z.ofLp i + a i) (fun i ↦ z.ofLp i + b i)) Ω :=
            hQ_sub z (hts_δ hz_supp)
          obtain ⟨_, _, hfaces⟩ := hloc hQz_Ω
          have hfr_sum := (hfaces _ isClosed_frontier.measurableSet subset_rfl).1
          have hbal := hℱ.balance (isOpen_openCube _ _) hQz_Ω
          simp only [← Finset.sum_sub_distrib, ← mul_sub]
          rw [← Finset.mul_sum]
          congr 1
          rw [← hbal, hfr_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hyperplaneFluxMap_of_notMem (hzK j).1, hyperplaneFluxMap_of_notMem (hzK j).2]
        · have h0 : scaledMollifier ρ δ z = 0 := image_eq_zero_of_notMem_tsupport hz_supp
          simp [h0]
      intro x₀ hx₀
      by_contra hne
      let d_fn : Euc (Fin (m + 1)) → ℝ := fun x ↦ A_fn δ x - B_fn δ x
      have hd_cont : Continuous d_fn := hA_cont.sub hB_cont
      have hd_ne : |d_fn x₀| > 0 := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨r₁, hr₁, hball_p⟩ := Metric.isOpen_iff.mp (isOpen_parallelSet hΩ δ) x₀ hx₀
      obtain ⟨r₂, hr₂, hosc⟩ := Metric.continuousAt_iff.mp (hd_cont.continuousAt (x := x₀))
        (|d_fn x₀| / 2) (half_pos hd_ne)
      let r : ℝ := min (r₁ / (2 * ((m : ℝ) + 1))) (r₂ / (2 * ((m : ℝ) + 1)))
      have hr_pos : 0 < r := lt_min (div_pos hr₁ (by positivity)) (div_pos hr₂ (by positivity))
      let a₀ : Fin (m + 1) → ℝ := fun i ↦ x₀.ofLp i - r
      let b₀ : Fin (m + 1) → ℝ := fun i ↦ x₀.ofLp i + r
      have hab₀ : ∀ i, a₀ i < b₀ i := fun i ↦ by dsimp [a₀, b₀]; linarith
      have hcl_norm {x : Euc (Fin (m + 1))} (hx : x ∈ closedCube a₀ b₀) :
          dist x x₀ ≤ ((m : ℝ) + 1) * r := by
        rw [mem_closedCube] at hx
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        have hsum_le : ∑ i : Fin (m + 1), ‖(x - x₀).ofLp i‖ ^ 2 ≤
            (((m : ℝ) + 1) * r) ^ 2 := by
          calc ∑ i : Fin (m + 1), ‖(x - x₀).ofLp i‖ ^ 2
              ≤ ∑ _ : Fin (m + 1), r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                  obtain ⟨h1, h2⟩ := hx i; dsimp [a₀, b₀] at h1 h2
                  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
                  have habs : |x.ofLp i - x₀.ofLp i| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
                  nlinarith [abs_nonneg (x.ofLp i - x₀.ofLp i)]
            _ = ((m : ℝ) + 1) * r ^ 2 := by simp [Nat.cast_add, Nat.cast_one]
            _ ≤ (((m : ℝ) + 1) * r) ^ 2 := by
                rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)
                nlinarith [Nat.cast_nonneg (α := ℝ) m]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_le⟩
      have hQ₀_sub : ∀ z ∈ closedBall (0 : Euc (Fin (m + 1))) δ,
          IsCompactlyContained (openCube (fun i ↦ z.ofLp i + a₀ i) (fun i ↦ z.ofLp i + b₀ i))
            Ω := fun z hz ↦ by
        have habz : ∀ i, z.ofLp i + a₀ i < z.ofLp i + b₀ i := fun i ↦ by linarith [hab₀ i]
        refine isCompactlyContained_iff.mpr ⟨(closure_openCube habz).symm ▸
          isCompact_closedCube _ _, (closure_openCube habz).symm ▸ fun y hy ↦ ?_⟩
        rw [mem_closedCube] at hy
        have hy_sub : y - z ∈ closedCube a₀ b₀ := mem_closedCube.mpr fun i ↦ by
          obtain ⟨h1, h2⟩ := hy i
          simp only [PiLp.sub_apply, mem_Icc]
          exact ⟨by linarith, by linarith⟩
        have hdist_yz : dist (y - z) x₀ < r₁ := by
          calc dist (y - z) x₀ ≤ ((m : ℝ) + 1) * r := hcl_norm hy_sub
            _ ≤ ((m : ℝ) + 1) * (r₁ / (2 * ((m : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
            _ = r₁ / 2 := by field_simp
            _ < r₁ := half_lt_self hr₁
        have hyz_par : y - z ∈ parallelSet Ω δ := hball_p (mem_ball.mpr hdist_yz)
        by_contra hy_notΩ
        rw [parallelSet_of_pos Ω hδ] at hyz_par
        have hed := (infEDist_frontier_eq_infEDist_compl hΩ hyz_par.1 ▸ hyz_par.2).trans_le
          (Metric.infEDist_le_edist_of_mem (s := Ωᶜ) hy_notΩ)
        rw [edist_dist, dist_eq_norm, show y - z - y = -z by abel, norm_neg] at hed
        exact hed.not_ge (ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.mp hz))
      have hint_zero : ∫ x in openCube a₀ b₀, d_fn x ∂volume = 0 := by
        have hA_int : IntegrableOn (A_fn δ) (openCube a₀ b₀) volume :=
          (hA_cont.continuousOn.integrableOn_compact (isCompact_closedCube a₀ b₀)).mono_set
            (openCube_subset_closedCube a₀ b₀)
        have hB_int : IntegrableOn (B_fn δ) (openCube a₀ b₀) volume :=
          (hB_cont.continuousOn.integrableOn_compact (isCompact_closedCube a₀ b₀)).mono_set
            (openCube_subset_closedCube a₀ b₀)
        rw [integral_sub hA_int hB_int, hcube_eq hab₀ hQ₀_sub, sub_self]
      have hvol_pos : 0 < (volume : Measure (Euc (Fin (m + 1)))).real (openCube a₀ b₀) := by
        have hx₀_mem : x₀ ∈ openCube a₀ b₀ := mem_openCube.mpr fun i ↦ by
          dsimp [a₀, b₀]; exact ⟨by linarith, by linarith⟩
        exact ENNReal.toReal_pos
          ((isOpen_openCube a₀ b₀).measure_ne_zero volume ⟨x₀, hx₀_mem⟩)
          (((isCompact_closedCube a₀ b₀).measure_lt_top).trans_le'
            (measure_mono (openCube_subset_closedCube a₀ b₀))).ne
      have hd_int : IntegrableOn d_fn (openCube a₀ b₀) volume :=
        (hd_cont.continuousOn.integrableOn_compact (isCompact_closedCube a₀ b₀)).mono_set
          (openCube_subset_closedCube a₀ b₀)
      have hclose_r₂ {x : Euc (Fin (m + 1))} (hx : x ∈ openCube a₀ b₀) :
          |d_fn x - d_fn x₀| < |d_fn x₀| / 2 := by
        have hd_lt : dist x x₀ < r₂ := by
          calc dist x x₀ ≤ ((m : ℝ) + 1) * r := hcl_norm (openCube_subset_closedCube a₀ b₀ hx)
            _ ≤ ((m : ℝ) + 1) * (r₂ / (2 * ((m : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = r₂ / 2 := by field_simp
            _ < r₂ := half_lt_self hr₂
        simpa [Real.dist_eq] using hosc hd_lt
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hneg_x₀ | hpos_x₀
      · have hle_neg : ∀ x ∈ openCube a₀ b₀, d_fn x ≤ d_fn x₀ / 2 := fun x hx ↦ by
          have hc := (abs_lt.mp (hclose_r₂ hx)).2
          rw [abs_of_neg hneg_x₀] at hc; linarith
        have hint_le := setIntegral_mono_on hd_int
          (integrableOn_const (hs := (((isCompact_closedCube a₀ b₀).measure_lt_top).trans_le'
            (measure_mono (openCube_subset_closedCube a₀ b₀))).ne))
          (measurableSet_openCube a₀ b₀) hle_neg
        rw [hint_zero, setIntegral_const, smul_eq_mul] at hint_le
        nlinarith
      · have hge_pos : ∀ x ∈ openCube a₀ b₀, d_fn x₀ / 2 ≤ d_fn x := fun x hx ↦ by
          have hc := (abs_lt.mp (hclose_r₂ hx)).1
          rw [abs_of_pos hpos_x₀] at hc; linarith
        have hint_ge := setIntegral_mono_on
          (integrableOn_const (hs := (((isCompact_closedCube a₀ b₀).measure_lt_top).trans_le'
            (measure_mono (openCube_subset_closedCube a₀ b₀))).ne))
          hd_int (measurableSet_openCube a₀ b₀) hge_pos
        rw [hint_zero, setIntegral_const, smul_eq_mul] at hint_ge
        nlinarith
    obtain ⟨δ₀, hδ₀, hts_δ₀⟩ := hcφ.isCompact.exists_thickening_subset_open hΩ hsφ
    have hts_par {δ : ℝ} (hδ : 0 < δ) (hδ_lt : δ < δ₀) : tsupport φ ⊆ parallelSet Ω δ := by
      intro x hx
      have hxΩ : x ∈ Ω := hsφ hx
      rw [parallelSet_of_pos Ω hδ]
      refine ⟨hxΩ, ?_⟩
      rw [infEDist_frontier_eq_infEDist_compl hΩ hxΩ]
      refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hδ₀).mpr hδ_lt) ?_
      refine le_iInf₂ fun y hy ↦ ?_
      rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt; push Not at hlt
      exact hy (hts_δ₀ (Metric.mem_thickening_iff.mpr ⟨x, hx, by rw [dist_comm]; exact hlt⟩))
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hstep_δ {δ : ℝ} (hδ : 0 < δ) (hδ_lt : δ < δ₀) :
        (∑ j : Fin (m + 1), ∫ᵛ y, (∫ z, fderiv ℝ φ (y - z) (e j) * scaledMollifier ρ δ z ∂volume)
          ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j]) =
        ∫ᵛ y, (∫ z, φ (y - z) * scaledMollifier ρ δ z ∂volume) ∂[mulRR; σ] := by
      obtain ⟨hcd_δ, -, -, hcpt_δ, -⟩ := scaledMollifier_props_aux hρ hδ
      have hcd1_δ : ContDiff ℝ 1 (scaledMollifier ρ δ) := hcd_δ.of_le (by simp)
      have heq_int : ∫ x, φ x * A_fn δ x ∂volume = ∫ x, φ x * B_fn δ x ∂volume := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
        by_cases hx : x ∈ tsupport φ
        · rw [hAB_eq_on hδ (hts_par hδ hδ_lt hx)]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have hlhs_δ : ∫ x, φ x * A_fn δ x ∂volume =
          ∑ j : Fin (m + 1), ∫ᵛ y, (∫ z, fderiv ℝ φ (y - z) (e j) * scaledMollifier ρ δ z ∂volume)
            ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j] := by
        have hsum : (fun x ↦ φ x * A_fn δ x) = fun x ↦ ∑ j : Fin (m + 1),
            φ x * ∫ᵛ y, fderiv ℝ (scaledMollifier ρ δ) (y - x) (e j)
              ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j] := by
          ext x; simp [A_fn, Finset.mul_sum]
        obtain ⟨Mdρ, hMdρ⟩ := (hcd1_δ.continuous_fderiv one_ne_zero).norm
          |>.bddAbove_range_of_hasCompactSupport (hcpt_fderiv hcpt_δ).norm
        rw [hsum, integral_finset_sum_real]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          let F_j := constructedFluxCoordMeasure Ω σ μ ℱ j
          let K : Euc (Fin (m + 1)) → Euc (Fin (m + 1)) → ℝ := fun x y ↦
            φ x * fderiv ℝ (scaledMollifier ρ δ) (y - x) (e j)
          have hK_cont : Continuous (uncurry K) :=
            (hφ.continuous.comp continuous_fst).mul
              (((hcd1_δ.continuous_fderiv one_ne_zero).comp
                (continuous_snd.sub continuous_fst)).clm_apply continuous_const)
          have hK_int : Integrable (uncurry K) (volume.prod F_j.variation) := by
            have hφ_int := hφ.continuous.integrable_of_hasCompactSupport hcφ (μ := volume)
            refine ((hφ_int.norm.mul_const (max Mdρ 0)).comp_fst F_j.variation).mono'
              hK_cont.aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
            dsimp only [uncurry, K]
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact (Real.norm_eq_abs _).symm.trans_le <| (le_opNorm _ _).trans <|
              (mul_le_mul ((hMdρ ⟨y - x, rfl⟩).trans (le_max_left _ _))
                (by simp [e, EuclideanSpace.single, PiLp.norm_single]) (norm_nonneg _)
                (by positivity)).trans_eq (mul_one _)
          have hpull (x : Euc (Fin (m + 1))) :
              φ x * (∫ᵛ y, fderiv ℝ (scaledMollifier ρ δ) (y - x) (e j) ∂[mulRR; F_j]) =
                ∫ᵛ y, K x y ∂[mulRR; F_j] := by
            simpa [K, smul_eq_mul] using
              (VectorMeasure.integral_fun_smul F_j mulRR (φ x)
                (fun y ↦ fderiv ℝ (scaledMollifier ρ δ) (y - x) (e j))).symm
          dsimp only [F_j] at hpull
          simp_rw [hpull]
          rw [integral_integral_mulRR_swap volume F_j hK_int]
          refine VectorMeasure.integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          change (∫ x, φ x * fderiv ℝ (scaledMollifier ρ δ) (y - x) (e j) ∂volume) = _
          rw [← integral_sub_left_volume y]
          have hibp := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
            (u := fun z ↦ φ (y - z) * scaledMollifier ρ δ z)
            ((hφ1.comp (contDiff_const.sub contDiff_id)).mul hcd1_δ) hcpt_δ.mul_left (e j)
          have hprod_fd (z : Euc (Fin (m + 1))) :
              fderiv ℝ (fun w ↦ φ (y - w) * scaledMollifier ρ δ w) z (e j) =
                φ (y - z) * fderiv ℝ (scaledMollifier ρ δ) z (e j) -
                  fderiv ℝ φ (y - z) (e j) * scaledMollifier ρ δ z := by
            let L_neg : Euc (Fin (m + 1)) →L[ℝ] Euc (Fin (m + 1)) := -ContinuousLinearMap.id ℝ _
            have hsub : HasFDerivAt (fun w ↦ y + L_neg w) L_neg z := L_neg.hasFDerivAt.const_add y
            have hd1 : HasFDerivAt (fun w ↦ φ (y - w)) ((fderiv ℝ φ (y - z)).comp L_neg) z :=
              ((hφ1.differentiable one_ne_zero (y - z)).hasFDerivAt.comp z hsub)
                |>.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
                  simp [sub_eq_add_neg])
            have happ := congrArg (fun L : Euc (Fin (m + 1)) →L[ℝ] ℝ ↦ L (e j))
              (hd1.mul (hcd1_δ.differentiable one_ne_zero z).hasFDerivAt).fderiv
            simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, L_neg,
              _root_.neg_apply, ContinuousLinearMap.id_apply, map_neg,
              smul_eq_mul] at happ
            change fderiv ℝ (fun w ↦ φ (y - w) * scaledMollifier ρ δ w) z (e j) = _ at happ
            linarith
          simp_rw [hprod_fd] at hibp
          have hint1 : Integrable (fun z ↦ φ (y - z) * fderiv ℝ (scaledMollifier ρ δ) z (e j))
              volume :=
            Continuous.integrable_of_hasCompactSupport
              ((hφ.continuous.comp (continuous_const.sub continuous_id)).mul
                (((hcd1_δ.continuous_fderiv one_ne_zero).clm_apply continuous_const)))
              (hcpt_fderiv_apply hcpt_δ (e j)).mul_left
          have hint2 : Integrable (fun z ↦ fderiv ℝ φ (y - z) (e j) * scaledMollifier ρ δ z)
              volume :=
            Continuous.integrable_of_hasCompactSupport
              ((((hφ1.continuous_fderiv one_ne_zero).comp
                (continuous_const.sub continuous_id)).clm_apply continuous_const).mul
                hcd_δ.continuous)
              hcpt_δ.mul_left
          rw [integral_sub hint1 hint2, sub_eq_zero] at hibp
          refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans hibp
          change φ (y - z) * fderiv ℝ (scaledMollifier ρ δ) (y - (y - z)) (e j) = _
          rw [sub_sub_cancel]
        · exact fun j _ ↦ (hφ.continuous.mul (hA_each_cont hδ j)).integrable_of_hasCompactSupport
            hcφ.mul_right
      have hrhs_δ : ∫ x, φ x * B_fn δ x ∂volume =
          ∫ᵛ y, (∫ z, φ (y - z) * scaledMollifier ρ δ z ∂volume) ∂[mulRR; σ] := by
        obtain ⟨Mρ, hMρ⟩ := hcd_δ.continuous.norm.bddAbove_range_of_hasCompactSupport hcpt_δ.norm
        let K : Euc (Fin (m + 1)) → Euc (Fin (m + 1)) → ℝ := fun x y ↦
          φ x * scaledMollifier ρ δ (y - x)
        have hK_cont : Continuous (uncurry K) :=
          (hφ.continuous.comp continuous_fst).mul
            (hcd_δ.continuous.comp (continuous_snd.sub continuous_fst))
        have hK_int : Integrable (uncurry K) (volume.prod σ.variation) := by
          have hφ_int := hφ.continuous.integrable_of_hasCompactSupport hcφ (μ := volume)
          refine ((hφ_int.norm.mul_const (max Mρ 0)).comp_fst σ.variation).mono'
            hK_cont.aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
          dsimp only [uncurry, K]
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le
            ((hMρ ⟨y - x, rfl⟩).trans (le_max_left _ _))) (abs_nonneg _)
        have hpull (x : Euc (Fin (m + 1))) :
            φ x * B_fn δ x = ∫ᵛ y, K x y ∂[mulRR; σ] := by
          simpa [B_fn, K, smul_eq_mul] using
            (VectorMeasure.integral_fun_smul σ mulRR (φ x)
              (fun y ↦ scaledMollifier ρ δ (y - x))).symm
        simp_rw [hpull]
        rw [integral_integral_mulRR_swap volume σ hK_int]
        refine VectorMeasure.integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        change (∫ x, φ x * scaledMollifier ρ δ (y - x) ∂volume) = _
        rw [← integral_sub_left_volume y]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [sub_sub_cancel]
      rw [← hlhs_δ, ← hrhs_δ, heq_int]
    have hconv_tend {g : Euc (Fin (m + 1)) → ℝ} (hg : Continuous g) (hcg : HasCompactSupport g)
        (v : SignedMeasure (Euc (Fin (m + 1)))) :
        Tendsto (fun δ : ℝ ↦ ∫ᵛ y, (∫ z, g (y - z) * scaledMollifier ρ δ z ∂volume) ∂[mulRR; v])
          (𝓝[>] 0) (𝓝 (∫ᵛ y, g y ∂[mulRR; v])) := by
      have huc := hcg.uniformContinuous_of_continuous hg
      rw [Metric.tendsto_nhds]; intro ε hε
      let C_v : ℝ := v.variation.real univ + 1
      have hCv : 0 < C_v := by linarith [@measureReal_nonneg _ _ v.variation univ]
      obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuous_iff.mp huc (ε / C_v) (div_pos hε hCv)
      filter_upwards [Ioo_mem_nhdsGT hη] with δ ⟨hδ_pos, hδ_lt⟩
      obtain ⟨hcd_δ, hnn_δ, hts_δ, hcpt_δ, hint_δ⟩ := scaledMollifier_props_aux hρ hδ_pos
      obtain ⟨Mg, hMg⟩ := hg.norm.bddAbove_range_of_hasCompactSupport hcg.norm
      have hg_conv_cont : Continuous (fun y ↦ ∫ z, g (y - z) * scaledMollifier ρ δ z ∂volume) :=
        MeasureTheory.continuous_of_dominated
          (bound := fun z ↦ max Mg 0 * scaledMollifier ρ δ z)
          (fun y ↦ ((hg.comp (continuous_const.sub continuous_id)).mul
            hcd_δ.continuous).aestronglyMeasurable)
          (fun y ↦ ae_of_all _ fun z ↦ by
            rw [norm_mul, Real.norm_of_nonneg (hnn_δ z)]
            exact mul_le_mul_of_nonneg_right ((hMg ⟨y - z, rfl⟩).trans (le_max_left _ _)) (hnn_δ z))
          ((hcd_δ.continuous.integrable_of_hasCompactSupport hcpt_δ).const_mul _)
          (ae_of_all _ fun z ↦ (hg.comp (continuous_id.sub continuous_const)).mul continuous_const)
      have hint1 : v.Integrable (fun y ↦ ∫ z, g (y - z) * scaledMollifier ρ δ z ∂volume) := by
        refine Integrable.of_bound hg_conv_cont.aestronglyMeasurable (max Mg 0)
          (ae_of_all _ fun y ↦ ?_)
        calc ‖∫ z, g (y - z) * scaledMollifier ρ δ z ∂volume‖
            ≤ ∫ z, max Mg 0 * scaledMollifier ρ δ z ∂volume :=
              norm_integral_le_of_norm_le
                ((hcd_δ.continuous.integrable_of_hasCompactSupport hcpt_δ).const_mul _)
                (ae_of_all _ fun z ↦ by
                  rw [norm_mul, Real.norm_of_nonneg (hnn_δ z)]
                  exact mul_le_mul_of_nonneg_right ((hMg ⟨y - z, rfl⟩).trans (le_max_left _ _))
                    (hnn_δ z))
          _ = max Mg 0 := by rw [integral_const_mul, hint_δ, mul_one]
      have hint2 : v.Integrable g := hg.integrable_of_hasCompactSupport hcg
      rw [dist_eq_norm, ← VectorMeasure.integral_fun_sub hint1 hint2]
      have hpt_err (y : Euc (Fin (m + 1))) :
          ‖(∫ z, g (y - z) * scaledMollifier ρ δ z ∂volume) - g y‖ ≤ ε / C_v := by
        have hgy : g y = ∫ z, g y * scaledMollifier ρ δ z ∂volume := by
          rw [integral_const_mul, hint_δ, mul_one]
        have hρ_int := hcd_δ.continuous.integrable_of_hasCompactSupport hcpt_δ (μ := volume)
        have hprod_int : Integrable (fun z ↦ g (y - z) * scaledMollifier ρ δ z) volume :=
          Continuous.integrable_of_hasCompactSupport
            ((hg.comp (continuous_const.sub continuous_id)).mul hcd_δ.continuous) hcpt_δ.mul_left
        conv_lhs => rw [hgy, ← integral_sub hprod_int (hρ_int.const_mul (g y))]
        simp_rw [← sub_mul]
        calc ‖∫ z, (g (y - z) - g y) * scaledMollifier ρ δ z ∂volume‖
            ≤ ∫ z, (ε / C_v) * scaledMollifier ρ δ z ∂volume := by
              refine norm_integral_le_of_norm_le (hρ_int.const_mul _) (ae_of_all _ fun z ↦ ?_)
              rw [norm_mul, Real.norm_of_nonneg (hnn_δ z)]
              by_cases hz : z ∈ tsupport (scaledMollifier ρ δ)
              · have hdz : dist (y - z) y < η := by
                  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
                  exact (mem_closedBall_zero_iff.mp (hts_δ hz)).trans_lt hδ_lt
                exact mul_le_mul_of_nonneg_right (hη_dist hdz).le (hnn_δ z)
              · simp [image_eq_zero_of_notMem_tsupport hz]
          _ = ε / C_v := by rw [integral_const_mul, hint_δ, mul_one]
      have hmul_norm : ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by simp
      calc ‖∫ᵛ y, ((∫ z, g (y - z) * scaledMollifier ρ δ z ∂volume) - g y) ∂[mulRR; v]‖
          ≤ (ε / C_v) * ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * v.variation.real univ :=
            VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ hpt_err)
        _ ≤ (ε / C_v) * v.variation.real univ :=
            mul_le_mul_of_nonneg_right
              (mul_le_of_le_one_right (div_nonneg hε.le hCv.le) hmul_norm) measureReal_nonneg
        _ < (ε / C_v) * C_v :=
            mul_lt_mul_of_pos_left (by dsimp [C_v]; linarith) (div_pos hε hCv)
        _ = ε := div_mul_cancel₀ ε hCv.ne'
    have ht_lhs : Tendsto
        (fun δ : ℝ ↦ ∑ j : Fin (m + 1),
          ∫ᵛ y, (∫ z, fderiv ℝ φ (y - z) (e j) * scaledMollifier ρ δ z ∂volume)
            ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j]) (𝓝[>] 0)
        (𝓝 (∑ j : Fin (m + 1),
          ∫ᵛ y, fderiv ℝ φ y (e j) ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j])) := by
      have hs : ∀ s : Finset (Fin (m + 1)), Tendsto
          (fun δ : ℝ ↦ ∑ j ∈ s,
            ∫ᵛ y, (∫ z, fderiv ℝ φ (y - z) (e j) * scaledMollifier ρ δ z ∂volume)
              ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j]) (𝓝[>] 0)
          (𝓝 (∑ j ∈ s,
            ∫ᵛ y, fderiv ℝ φ y (e j) ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j])) := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hjs ih =>
          simp_rw [Finset.sum_insert hjs]
          exact (hconv_tend ((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
            (hcpt_fderiv_apply hcφ (e j)) _).add ih
      exact hs Finset.univ
    have ht_rhs := hconv_tend hφ.continuous hcφ σ
    have hev_eq : (fun δ : ℝ ↦ ∑ j : Fin (m + 1),
          ∫ᵛ y, (∫ z, fderiv ℝ φ (y - z) (e j) * scaledMollifier ρ δ z ∂volume)
            ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j]) =ᶠ[𝓝[>] 0]
        (fun δ : ℝ ↦ ∫ᵛ y, (∫ z, φ (y - z) * scaledMollifier ρ δ z ∂volume) ∂[mulRR; σ]) := by
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ ⟨hδ_pos, hδ_lt⟩
      exact hstep_δ hδ_pos hδ_lt
    have hlim_eq : (∑ j : Fin (m + 1),
          ∫ᵛ y, fderiv ℝ φ y (e j) ∂[mulRR; constructedFluxCoordMeasure Ω σ μ ℱ j]) =
        ∫ᵛ y, φ y ∂[mulRR; σ] :=
      tendsto_nhds_unique (ht_lhs.congr' hev_eq) ht_rhs
    have hgrad_int : F.Integrable (gradient φ) :=
      ((InnerProductSpace.toDual ℝ (Euc (Fin (m + 1)))).symm.continuous.comp
        (hφ1.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
        (hcφ.isCompact.of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal (fun _ hx ↦ by
            by_contra hx'; exact hx (by simp [fderiv_of_notMem_tsupport ℝ hx']))
            (isClosed_tsupport _)))
    have hgrad_coord (j : Fin (m + 1)) (y : Euc (Fin (m + 1))) :
        (gradient φ y).ofLp j = fderiv ℝ φ y (e j) := by
      rw [← inner_gradient_left (f := φ) (x := y) (y := e j), PiLp.inner_apply]
      simp [e, EuclideanSpace.single]
    rw [VectorMeasure.integral_neg_vectorMeasure,
      integral_innerSL_eq_sum_coordSignedMeasure F hgrad_int]
    dsimp only [F]
    simp_rw [coordSignedMeasure_constructedFluxField, hgrad_coord]
    linarith [hlim_eq]

/-- **Theorem 8.2 (membership in $\mathcal{DM}^{\mathrm{ext}}(\Omega)$)**. -/
theorem isExtendedDivMeasure_constructedFluxField {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    IsExtendedDivMeasure Ω (constructedFluxField Ω σ μ ℱ) :=
  (isExtendedDivMeasure_and_divMeasure_constructedFluxField hℱ).1

/-- **Theorem 8.2 (divergence identity $\mathrm{div}\,\mathbf{F} = -\sigma$)**. -/
theorem divMeasure_constructedFluxField {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    divMeasure Ω (constructedFluxField Ω σ μ ℱ) = -σ :=
  (isExtendedDivMeasure_and_divMeasure_constructedFluxField hℱ).2

/-- **Theorem 8.2 (negated divergence identity $-\mathrm{div}\,\mathbf{F} = \sigma$)**. -/
theorem neg_divMeasure_constructedFluxField {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    -divMeasure Ω (constructedFluxField Ω σ μ ℱ) = σ := by
  rw [divMeasure_constructedFluxField hℱ, neg_neg]

/-- **Equation (8.5) (`\label{eq:global_recovery}`)**: for every open $U \Subset \Omega$,
$\mathcal{F}_U(\partial U) = \sigma(U) = \langle \mathbf{F} \cdot \nu, \mathbf{1}_\Omega
\rangle_{\partial U}$. -/
theorem cauchyFlux_frontier_eq_normalTrace_constructedFluxField {Ω U : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : IsOpen U) (hUΩ : IsCompactlyContained U Ω) :
    ℱ U (frontier U) = σ U ∧
      σ U = normalTraceW1Infty ⟨Ω, hℱ.isOpen_domain⟩ (constructedFluxField Ω σ μ ℱ) U
        (w1pTopOne ⟨Ω, hℱ.isOpen_domain⟩) := by
  refine ⟨hℱ.balance hU hUΩ, ?_⟩
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
  change σ U = normalTraceW1Infty Ω₀ (constructedFluxField (Ω₀ : Set (Euc (Fin n))) σ μ ℱ) U
    (w1pTopOne Ω₀)
  rw [normalTraceW1Infty_w1pTopOne Ω₀ (isExtendedDivMeasure_constructedFluxField hℱ) U]
  change σ U = -(divMeasure Ω (constructedFluxField Ω σ μ ℱ)) U
  rw [divMeasure_constructedFluxField hℱ, _root_.neg_apply, neg_neg]

end GlobalBalanceRecovery

end Papers.arxiv_2410_09214
