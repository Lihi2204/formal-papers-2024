module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.Convergence

import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Concrete mFT Convergence and Sobolev $H^{-b}$ Weak* Solutions

Concrete convergence of `mftApprox` via `waveSeqTimeDeriv_variation_le`,
`waveSequence_group_vectorResidual_bound`, and vanishing $Q(\varepsilon), W_H$,
and the Sobolev $H^{-b}$ ($b > 1/2$) convergence corollary from Section 7 of
Manas Bhatnagar and Robin Young, *Weak\* solutions III: A convergent front tracking scheme*
(`arXiv:2411.09086`), formalized under standard Lean axioms.

## Main declarations

* `mft_subsequence_bvWeakStarSolution_of_hasGelfandTimeDeriv`: $BV$-weak* convergence from a
  uniform Gelfand time-derivative bound (`\label{thm:conv}`, `\eqref{VMbd}`).
* `mftApprox_subsequence_bvWeakStarSolution`: concrete `mftApprox` convergence combining
  `Continuation.lean`, `waveSeqTimeDeriv_variation_le`, `waveSequence_group_vectorResidual_bound`,
  $Q(\varepsilon) \to 0$, $W_H \to 0$, and uniform invertible preconditioner bounds.
* `mft_subsequence_sobolevWeakStarSolution`: Sobolev $H^{-b}$ ($b > 1/2$) convergence.
* `mftApprox_subsequence_sobolevWeakStarSolution`: Sobolev $H^{-b}$ ($b > 1/2$) convergence for
  concrete `mftApprox` approximations.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace ZeroAtInfty BesselPotentialSpace

/-! ### 1. Gelfand-Derivative and Concrete `mftApprox` Convergence (`thm:conv`) -/

section MFTApproxConvergence

variable {N : ℕ}

private lemma compact_lipschitz_of_contDiffOn' {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {U K : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {f : EuclideanSpace ℝ (Fin N) → E'} (hf : ContDiffOn ℝ 1 f U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  have hloc : LocallyLipschitzOn K f := fun x hx ↦ by
    obtain ⟨C, t, ht, hlip⟩ :=
      ((hf x (hKU hx)).contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hlip⟩
  obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  exact ⟨C, C.2, fun x hx y hy ↦ by
    simpa only [dist_eq_norm, NNReal.coe_mul] using hC.dist_le_mul x hx y hy⟩

private lemma continuous_sum_fin {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hf : ∀ j, Continuous (f j)) : Continuous (fun s ↦ ∑ j : Fin m, f j s) := by
  induction m with
  | zero => simp [continuous_const]
  | succ m ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hf 0).add (ih fun j ↦ hf j.succ)

private lemma l1Loc_equicontinuity_of_gelfandTimeDeriv {T M_U : ℝ} (hM_U : 0 ≤ M_U)
    {U : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N)}
    {U' : ℝ → ℝ → VectorMeasure ℝ (EuclideanSpace ℝ (Fin N))}
    {V : ℝ≥0} (hV : ∀ eps > 0, ∀ t ∈ Icc 0 T, eVariationOn (U eps t) Set.univ ≤ V)
    (hgelfand : ∀ eps > 0, HasGelfandTimeDeriv (U eps) (Icc 0 T) (U' eps))
    (hU'_bd : ∀ eps > 0, ∀ s ∈ Icc 0 T, (U' eps s).variation.real Set.univ ≤ M_U) :
    ∀ M : ℝ, 0 < M → ∀ η > 0, ∃ δ > 0, ∀ eps > 0,
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |t₁ - t₂| < δ →
        ∫ x in Icc (-M) M, ‖U eps t₁ x - U eps t₂ x‖ < η := fun M hM η hη ↦ by
  refine ⟨η / (M_U + 1), div_pos hη (by positivity), fun eps heps t₁ ht₁ t₂ ht₂ ht12 ↦ ?_⟩
  have hlip := l1Loc_lipschitz_of_hasGelfandTimeDeriv (hgelfand eps heps) (hU'_bd eps heps)
    (fun t ht ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hV eps heps t ht)) ht₂ ht₁ hM
  calc ∫ x in Icc (-M) M, ‖U eps t₁ x - U eps t₂ x‖
      ≤ M_U * |t₁ - t₂| := hlip
    _ ≤ M_U * (η / (M_U + 1)) := mul_le_mul_of_nonneg_left ht12.le hM_U
    _ = η * (M_U / (M_U + 1)) := by ring
    _ < η * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (lt_add_one _)) hη
    _ = η := mul_one η

/-- **Convergence from uniform Gelfand time-derivative bound (`thm:conv`, `\eqref{VMbd}`)**:
derives $L^1_{\mathrm{loc}}$ time equicontinuity via `l1Loc_lipschitz_of_hasGelfandTimeDeriv` and
applies `mft_subsequence_bvWeakStarSolution`. -/
theorem mft_subsequence_bvWeakStarSolution_of_hasGelfandTimeDeriv (L : ConservationLaw N)
    {T : ℝ} (hT : 0 < T) (u₀ : ℝ → EuclideanSpace ℝ (Fin N))
    (U : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N))
    (U' : ℝ → ℝ → VectorMeasure ℝ (EuclideanSpace ℝ (Fin N)))
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKL : K ⊆ L.domain)
    (hmemK : ∀ eps > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, U eps t x ∈ K)
    (hu₀K : ∀ x : ℝ, u₀ x ∈ K)
    {V : ℝ≥0} (hV : ∀ eps > 0, ∀ t ∈ Icc 0 T, eVariationOn (U eps t) Set.univ ≤ V)
    (hu₀V : eVariationOn u₀ Set.univ ≤ V)
    (hinit : ∀ M : ℝ, 0 < M →
      Tendsto (fun eps : ℝ ↦ ∫ x in Icc (-M) M, ‖U eps 0 x - u₀ x‖) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {M_U : ℝ} (hM_U : 0 ≤ M_U)
    (hgelfand : ∀ eps > 0, HasGelfandTimeDeriv (U eps) (Icc 0 T) (U' eps))
    (hU'_bd : ∀ eps > 0, ∀ s ∈ Icc 0 T, (U' eps s).variation.real Set.univ ≤ M_U)
    (hres : ∀ t ∈ Icc 0 T, ∀ φ : ℝ → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      Tendsto (fun eps : ℝ ↦
        (∫ x, ⟪L.conserved (U eps t x) - L.conserved (U eps 0 x), φ x⟫) -
          ∫ s in (0 : ℝ)..t, ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ (epsSeq : ℕ → ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)),
      (∀ k, 0 < epsSeq k) ∧ Tendsto epsSeq atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, Tendsto (fun k ↦ U (epsSeq k) t x) atTop (𝓝 (u t x))) ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K) ∧
      IsBVWeakStarSolution L.conserved L.flux (Icc 0 T) u₀ u :=
  mft_subsequence_bvWeakStarSolution L hT u₀ U hK hKL hmemK hu₀K hV hu₀V hinit
    (l1Loc_equicontinuity_of_gelfandTimeDeriv hM_U hV hgelfand hU'_bd) hres

private def mapWaveSeq (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (Γ : WaveSequence N) : WaveSequence N where
  count := Γ.count
  waves j :=
    { Γ.waves j with
      leftLevel := F (Γ.waves j).leftLevel
      rightLevel := F (Γ.waves j).rightLevel }

private lemma comp_waveSeqRealization_ae_eq_mapWaveSeq
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {uLeft : EuclideanSpace ℝ (Fin N)} {Γ : WaveSequence N}
    (hchain : IsChainedWaveSequence uLeft Γ) {t : ℝ}
    (hmono : Monotone fun j : Fin Γ.count ↦ (Γ.waves j).pos t) :
    (fun x ↦ F (waveSeqRealization uLeft Γ t x)) =ᵐ[volume]
      fun x ↦ waveSeqRealization (F uLeft) (mapWaveSeq F Γ) t x := by
  classical
  let ξ : Fin Γ.count → ℝ := fun j ↦ (Γ.waves j).pos t
  filter_upwards [compl_mem_ae_iff.mpr ((Set.finite_range ξ).measure_zero volume)] with x hx
  let s := Finset.univ.filter fun j : Fin Γ.count ↦ ξ j < x
  let k : Fin (Γ.count + 1) :=
    ⟨s.card, Nat.lt_succ_of_le ((Finset.card_le_univ s).trans (by simp))⟩
  have hcard_lt : ∀ n ≤ Γ.count,
      (Finset.univ.filter fun j : Fin Γ.count ↦ j.val < n).card = n := fun n hn ↦ by
    have heq : (Finset.univ.filter fun j : Fin Γ.count ↦ j.val < n) =
        (Finset.range n).attach.image
          fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hn⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨a, ha, hja⟩ ↦ hja ▸ ha⟩
    rw [heq, Finset.card_image_of_injective _ fun _ _ hsub ↦ Subtype.ext (congrArg Fin.val hsub)]
    simp
  have hlo : ∀ i : Fin Γ.count, i.val < k.val → ξ i < x := fun i hi ↦ by
    by_contra hnot
    have hsub : s ⊆ Finset.univ.filter fun j : Fin Γ.count ↦ j.val < i.val := fun j hj ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩; by_contra hji
      linarith [hmono (Fin.le_def.mpr (not_lt.mp hji)), (Finset.mem_filter.mp hj).2, not_lt.mp hnot]
    have hc := (Finset.card_le_card hsub).trans (hcard_lt i.val i.isLt.le).le
    change i.val < s.card at hi; omega
  have hhi : ∀ i : Fin Γ.count, k.val ≤ i.val → x < ξ i := fun i hi ↦ by
    by_contra hnot
    have hlt : ξ i < x := lt_of_le_of_ne (not_lt.mp hnot) fun hmem ↦ hx ⟨i, hmem⟩
    have hsub : (Finset.univ.filter fun j : Fin Γ.count ↦ j.val < i.val + 1) ⊆ s := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        (hmono (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2))).trans_lt hlt⟩
    have hc := (hcard_lt (i.val + 1) i.isLt) ▸ Finset.card_le_card hsub
    change s.card ≤ i.val at hi; omega
  have hch := (isChainedWaveSequence_def uLeft Γ).mp hchain
  have hchainF : IsChainedWaveSequence (F uLeft) (mapWaveSeq F Γ) :=
    (isChainedWaveSequence_def (F uLeft) (mapWaveSeq F Γ)).mpr
      ⟨fun h0 ↦ congrArg F (hch.1 h0), fun j hj ↦ congrArg F (hch.2 j hj)⟩
  let kF : Fin ((mapWaveSeq F Γ).count + 1) := ⟨k.val, k.isLt⟩
  have hlevF : waveSeqLevels (F uLeft) (mapWaveSeq F Γ) kF = F (waveSeqLevels uLeft Γ k) := by
    by_cases hk0 : k.val = 0
    · have hkF0 : kF = 0 := Fin.ext hk0
      have hk' : k = 0 := Fin.ext hk0
      rw [hkF0, hk', waveSeqLevels_zero, waveSeqLevels_zero]
    · obtain ⟨j, hj⟩ : ∃ j : Fin Γ.count, k = j.succ :=
        ⟨⟨k.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      let jF : Fin (mapWaveSeq F Γ).count := ⟨j.val, j.isLt⟩
      have hjF : kF = jF.succ := Fin.ext (by simp [kF, jF, hj])
      rw [hjF, hj, waveSeqLevels_succ, waveSeqLevels_succ]
      rfl
  have hposF : (fun j : Fin (mapWaveSeq F Γ).count ↦ ((mapWaveSeq F Γ).waves j).pos t) =
      fun j : Fin (mapWaveSeq F Γ).count ↦ ξ ⟨j.val, j.isLt⟩ :=
    funext fun ⟨jv, hjv⟩ ↦ by simp only [ξ, WaveFront.pos_apply, mapWaveSeq]
  have hloF : ∀ i : Fin (mapWaveSeq F Γ).count, i.val < kF.val → ξ ⟨i.val, i.isLt⟩ < x :=
    fun i hi ↦ hlo ⟨i.val, i.isLt⟩ hi
  have hhiF : ∀ i : Fin (mapWaveSeq F Γ).count, kF.val ≤ i.val → x < ξ ⟨i.val, i.isLt⟩ :=
    fun i hi ↦ hhi ⟨i.val, i.isLt⟩ hi
  rw [waveSeqRealization_eq_piecewiseFromLevels hchain t,
    waveSeqRealization_eq_piecewiseFromLevels hchainF t, hposF,
    piecewiseFromLevels_of_btwn (waveSeqLevels uLeft Γ) hlo hhi,
    piecewiseFromLevels_of_btwn (waveSeqLevels (F uLeft) (mapWaveSeq F Γ)) hloF hhiF, hlevF]

private lemma monotone_pos_Icc_of_Ioo (Γ : WaveSequence N) {a b : ℝ} (hab : a < b)
    (hmono : ∀ s ∈ Ioo a b, Monotone fun j : Fin Γ.count ↦ (Γ.waves j).pos s) :
    ∀ s ∈ Icc a b, Monotone fun j : Fin Γ.count ↦ (Γ.waves j).pos s := fun s hs j₁ j₂ hj ↦ by
  have hcont : ∀ j : Fin Γ.count, Continuous (fun t ↦ (Γ.waves j).pos t) := fun j ↦ by
    simp_rw [WaveFront.pos_apply]; fun_prop
  by_cases hsa : s = a
  · rw [hsa]
    have ht1 : Tendsto (fun t ↦ (Γ.waves j₁).pos t) (𝓝[>] a) (𝓝 ((Γ.waves j₁).pos a)) :=
      (hcont j₁).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun t ↦ (Γ.waves j₂).pos t) (𝓝[>] a) (𝓝 ((Γ.waves j₂).pos a)) :=
      (hcont j₂).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto ht1 ht2
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun t ht ↦ hmono t ht hj)
  · by_cases hsb : s = b
    · rw [hsb]
      have ht1 : Tendsto (fun t ↦ (Γ.waves j₁).pos t) (𝓝[<] b) (𝓝 ((Γ.waves j₁).pos b)) :=
        (hcont j₁).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun t ↦ (Γ.waves j₂).pos t) (𝓝[<] b) (𝓝 ((Γ.waves j₂).pos b)) :=
        (hcont j₂).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto ht1 ht2
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun t ht ↦ hmono t ht hj)
    · exact hmono s ⟨lt_of_le_of_ne hs.1 (Ne.symm hsa), lt_of_le_of_ne hs.2 hsb⟩ hj

private lemma pos_eq_Icc_of_Ioo {w₁ w₂ : WaveFront N} {a b : ℝ} (hab : a < b)
    (h : ∀ s ∈ Ioo a b, w₁.pos s = w₂.pos s) :
    ∀ s ∈ Icc a b, w₁.pos s = w₂.pos s := by
  have hc₁ : Continuous (fun s ↦ w₁.pos s) := by simp_rw [WaveFront.pos_apply]; fun_prop
  have hc₂ : Continuous (fun s ↦ w₂.pos s) := by simp_rw [WaveFront.pos_apply]; fun_prop
  have hsub : closure (Ioo a b) ⊆ {s | w₁.pos s = w₂.pos s} :=
    closure_minimal h (isClosed_eq hc₁ hc₂)
  exact fun s hs ↦ hsub (closure_Ioo hab.ne ▸ hs)

private lemma waveSeqRealization_residual_identity (L : ConservationLaw N)
    (uLeft : EuclideanSpace ℝ (Fin N)) (Γ : WaveSequence N)
    (hchain : IsChainedWaveSequence uLeft Γ) {t₁ t₂ : ℝ} (ht12 : t₁ ≤ t₂)
    (hmono : ∀ s ∈ Icc t₁ t₂, Monotone fun j : Fin Γ.count ↦ (Γ.waves j).pos s)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    (∫ x, ⟪L.conserved (waveSeqRealization uLeft Γ t₂ x) -
        L.conserved (waveSeqRealization uLeft Γ t₁ x), φ x⟫) -
      ∫ s in t₁..t₂, ∫ x, ⟪L.flux (waveSeqRealization uLeft Γ s x), deriv φ x⟫ =
      ∫ s in t₁..t₂, ∑ j : Fin Γ.count,
        ⟪φ ((Γ.waves j).pos s),
          jumpResidualVec L.conserved L.flux
            (Γ.waves j).leftLevel (Γ.waves j).rightLevel (Γ.waves j).speed⟫ := by
  let qΓ := mapWaveSeq L.conserved Γ
  let fΓ := mapWaveSeq L.flux Γ
  have hq_ae : ∀ t ∈ Icc t₁ t₂,
      (fun x ↦ L.conserved (waveSeqRealization uLeft Γ t x)) =ᵐ[volume]
        fun x ↦ waveSeqRealization (L.conserved uLeft) qΓ t x := fun t ht ↦
    comp_waveSeqRealization_ae_eq_mapWaveSeq L.conserved hchain (hmono t ht)
  have hf_ae : ∀ s ∈ Icc t₁ t₂,
      (fun x ↦ L.flux (waveSeqRealization uLeft Γ s x)) =ᵐ[volume]
        fun x ↦ waveSeqRealization (L.flux uLeft) fΓ s x := fun s hs ↦
    comp_waveSeqRealization_ae_eq_mapWaveSeq L.flux hchain (hmono s hs)
  have hq_pair : ∫ x, ⟪L.conserved (waveSeqRealization uLeft Γ t₂ x) -
        L.conserved (waveSeqRealization uLeft Γ t₁ x), φ x⟫ =
      ∫ s in t₁..t₂, measurePair (waveSeqTimeDeriv qΓ s) φ := by
    have hae : (fun x ↦ ⟪L.conserved (waveSeqRealization uLeft Γ t₂ x) -
          L.conserved (waveSeqRealization uLeft Γ t₁ x), φ x⟫) =ᵐ[volume]
        fun x ↦ ⟪waveSeqRealization (L.conserved uLeft) qΓ t₂ x -
          waveSeqRealization (L.conserved uLeft) qΓ t₁ x, φ x⟫ := by
      filter_upwards [hq_ae t₂ ⟨ht12, le_rfl⟩, hq_ae t₁ ⟨le_rfl, ht12⟩] with x h2 h1
      rw [h2, h1]
    rw [integral_congr_ae hae]
    exact ((hasGelfandTimeDeriv_waveSeqRealization (t_a := t₁ - 1) (t_b := t₂ + 1)
      (L.conserved uLeft) qΓ).2 φ hφ.continuous hcφ t₁ (by constructor <;> linarith)
      t₂ (by constructor <;> linarith) ht12).2
  have hf_pair : ∀ s ∈ Icc t₁ t₂,
      -(∫ x, ⟪L.flux (waveSeqRealization uLeft Γ s x), deriv φ x⟫) =
        ∑ j : Fin Γ.count,
          ⟪φ ((Γ.waves j).pos s), L.flux (Γ.waves j).rightLevel - L.flux (Γ.waves j).leftLevel⟫ :=
    fun s hs ↦ by
      have hae : (fun x ↦ ⟪L.flux (waveSeqRealization uLeft Γ s x), deriv φ x⟫) =ᵐ[volume]
          fun x ↦ ⟪waveSeqRealization (L.flux uLeft) fΓ s x, deriv φ x⟫ := by
        filter_upwards [hf_ae s hs] with x hx; rw [hx]
      rw [integral_congr_ae hae]
      have hbv := boundedVariationOn_waveSeqRealization (L.flux uLeft) fΓ s
      have hibp := measurePair_vectorMeasure_eq_neg_integral_deriv hbv hφ hcφ
      have hpair_eq : measurePair hbv.vectorMeasure φ =
          ∑ j : Fin Γ.count,
            ⟪φ ((Γ.waves j).pos s),
              L.flux (Γ.waves j).rightLevel - L.flux (Γ.waves j).leftLevel⟫ := by
        rw [vectorMeasure_waveSeqRealization]
        have hint_φ : ∀ j : Fin fΓ.count, (VectorMeasure.dirac ((fΓ.waves j).pos s)
            ((fΓ.waves j).rightLevel - (fΓ.waves j).leftLevel)).Integrable φ := fun j ↦ by
          obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hcφ
          exact MeasureTheory.Integrable.of_bound hφ.continuous.aestronglyMeasurable C
            (Eventually.of_forall hC)
        rw [measurePair_finset_sum_left Finset.univ _ fun j _ ↦ hint_φ j]
        dsimp only [fΓ, mapWaveSeq]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [measurePair_dirac, WaveFront.pos_apply]
      linarith
  have hcont_pos : ∀ j : Fin Γ.count, Continuous (fun s ↦ (Γ.waves j).pos s) := fun j ↦ by
    simp_rw [WaveFront.pos_apply]; fun_prop
  have hq_ii : IntervalIntegrable (fun s ↦ measurePair (waveSeqTimeDeriv qΓ s) φ) volume t₁ t₂ :=
    ((hasGelfandTimeDeriv_waveSeqRealization (t_a := t₁ - 1) (t_b := t₂ + 1)
      (L.conserved uLeft) qΓ).2 φ hφ.continuous hcφ t₁ (by constructor <;> linarith)
      t₂ (by constructor <;> linarith) ht12).1
  have hf_cont : ContinuousOn
      (fun s ↦ -(∫ x, ⟪L.flux (waveSeqRealization uLeft Γ s x), deriv φ x⟫)) (Icc t₁ t₂) :=
    (continuous_sum_fin fun j ↦ (hφ.continuous.comp (hcont_pos j)).inner
      (continuous_const (y :=
        L.flux (Γ.waves j).rightLevel - L.flux (Γ.waves j).leftLevel))).continuousOn.congr
      fun s hs ↦ hf_pair s hs
  have hf_ii : IntervalIntegrable
      (fun s ↦ ∫ x, ⟪L.flux (waveSeqRealization uLeft Γ s x), deriv φ x⟫) volume t₁ t₂ := by
    convert (hf_cont.intervalIntegrable_of_Icc (μ := volume) ht12).neg using 1
    ext s; simp
  rw [hq_pair, ← intervalIntegral.integral_sub hq_ii hf_ii]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht12] at hs
  change measurePair (waveSeqTimeDeriv qΓ s) φ -
      (∫ x, ⟪L.flux (waveSeqRealization uLeft Γ s x), deriv φ x⟫) = _
  rw [sub_eq_add_neg, hf_pair s hs, waveSeqTimeDeriv_def]
  let μq : Fin Γ.count → VectorMeasure ℝ (EuclideanSpace ℝ (Fin N)) := fun j ↦
    VectorMeasure.dirac ((Γ.waves j).pos s) (-((Γ.waves j).speed) •
      (L.conserved (Γ.waves j).rightLevel - L.conserved (Γ.waves j).leftLevel))
  have hsum_eq : (∑ j : Fin qΓ.count,
      VectorMeasure.dirac ((qΓ.waves j).pos s) (-((qΓ.waves j).speed) •
        ((qΓ.waves j).rightLevel - (qΓ.waves j).leftLevel))) = ∑ j : Fin Γ.count, μq j := by
    refine Finset.sum_bij (fun j _ ↦ (⟨j.val, j.isLt⟩ : Fin Γ.count))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.ext_iff.mp h))
      (fun b _ ↦ ⟨⟨b.val, b.isLt⟩, Finset.mem_univ _, rfl⟩) fun j _ ↦ ?_
    rcases j with ⟨jv, hjv⟩
    simp only [qΓ, mapWaveSeq, μq, WaveFront.pos_apply]
  have hint_φ : ∀ j : Fin Γ.count, (μq j).Integrable φ := fun j ↦ by
    obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hcφ
    exact MeasureTheory.Integrable.of_bound hφ.continuous.aestronglyMeasurable C
      (Eventually.of_forall hC)
  rw [hsum_eq, measurePair_finset_sum_left Finset.univ μq fun j _ ↦ hint_φ j,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [μq]
  simp only [measurePair_dirac, WaveFront.pos_apply, jumpResidualVec_def, inner_sub_right,
    inner_smul_right]
  ring

private lemma mftApprox_ae_eq_at_right_endpoint (uLeft : EuclideanSpace ℝ (Fin N))
    {t : ℕ → ℝ} (ht : IsMFTTimeSequence t) (Γ : ℕ → WaveSequence N)
    (hjump : ∀ i : ℕ, (fun x ↦ waveSeqRealization uLeft (Γ i) (t (i + 1)) x) =ᵐ[volume]
      fun x ↦ waveSeqRealization uLeft (Γ (i + 1)) (t (i + 1)) x)
    (i : ℕ) {T : ℝ} (hT : t (i + 1) ≤ T) (hnonaccum : ∃ Imax : ℕ, T < t (Imax + 1)) :
    (fun x ↦ mftApprox uLeft t Γ (t (i + 1)) x) =ᵐ[volume]
      fun x ↦ waveSeqRealization uLeft (Γ i) (t (i + 1)) x := by
  have ht' := (isMFTTimeSequence_def t).mp ht
  obtain ⟨Imax, hImax⟩ := hnonaccum
  have ht_nn : 0 ≤ t (i + 1) := ht'.1 ▸ ht'.2.2 (Nat.zero_le _)
  obtain ⟨k, _, hk1, hk2⟩ := ht.exists_mem_Ico Imax ht_nn (hT.trans_lt hImax)
  have hik : i + 1 ≤ k := by
    by_contra hlt; have hk1' : k + 1 ≤ i + 1 := Nat.lt_of_not_ge hlt
    linarith [ht'.2.2 hk1', hk2]
  have hteq : ∀ m, i + 1 ≤ m → m ≤ k → t m = t (i + 1) := fun m hm1 hm2 ↦
    le_antisymm ((ht'.2.2 hm2).trans hk1) (ht'.2.2 hm1)
  have hchain_ae : ∀ d : ℕ, i + 1 + d ≤ k →
      (fun x ↦ waveSeqRealization uLeft (Γ i) (t (i + 1)) x) =ᵐ[volume]
        fun x ↦ waveSeqRealization uLeft (Γ (i + 1 + d)) (t (i + 1)) x := fun d ↦ by
    induction d with
    | zero => intro _; simpa using hjump i
    | succ d ih =>
      intro hd
      have hd' : (fun x ↦ waveSeqRealization uLeft (Γ i) (t (i + 1)) x) =ᵐ[volume]
          fun x ↦ waveSeqRealization uLeft (Γ (i + 1 + d)) (t (i + 1)) x := ih (by omega)
      have hstep := hjump (i + 1 + d)
      rw [hteq (i + 1 + d + 1) (by omega) hd] at hstep
      exact hd'.trans hstep
  have hfinal := hchain_ae (k - (i + 1)) (by omega)
  rw [Nat.add_sub_cancel' hik] at hfinal
  filter_upwards [hfinal] with x hx
  rw [mftApprox_eq_of_mem_Ico uLeft ht'.2.2 Γ hk1 hk2 x]
  exact hx.symm

private lemma mftApprox_endpoints_ae_eq (uLeft : EuclideanSpace ℝ (Fin N))
    {t : ℕ → ℝ} (ht : IsMFTTimeSequence t) (Γ : ℕ → WaveSequence N)
    (hjump : ∀ i : ℕ, (fun x ↦ waveSeqRealization uLeft (Γ i) (t (i + 1)) x) =ᵐ[volume]
      fun x ↦ waveSeqRealization uLeft (Γ (i + 1)) (t (i + 1)) x)
    {T : ℝ} (hnonaccum : ∃ Imax : ℕ, T < t (Imax + 1))
    {i : ℕ} {a b : ℝ} (ha : t i ≤ a) (hab : a < b) (hb : b ≤ min T (t (i + 1))) :
    (fun x ↦ mftApprox uLeft t Γ a x) =ᵐ[volume] (fun x ↦ waveSeqRealization uLeft (Γ i) a x) ∧
    (fun x ↦ mftApprox uLeft t Γ b x) =ᵐ[volume] (fun x ↦ waveSeqRealization uLeft (Γ i) b x) := by
  have ht' := (isMFTTimeSequence_def t).mp ht
  have ha_lt : a < t (i + 1) := hab.trans_le (hb.trans (min_le_right _ _))
  refine ⟨Eventually.of_forall fun x ↦ mftApprox_eq_of_mem_Ico uLeft ht'.2.2 _ ha ha_lt x, ?_⟩
  rcases (hb.trans (min_le_right _ _)).lt_or_eq with hlt | heq
  · exact Eventually.of_forall fun x ↦
      mftApprox_eq_of_mem_Ico uLeft ht'.2.2 _ (ha.trans hab.le) hlt x
  · rw [heq] at hb ⊢
    exact mftApprox_ae_eq_at_right_endpoint uLeft ht Γ hjump i (hb.trans (min_le_left _ _))
      hnonaccum

private lemma mftApprox_bvWeakStar_hypotheses (L : ConservationLaw N)
    {T : ℝ} (uLeft : EuclideanSpace ℝ (Fin N))
    (tSeq : ℝ → ℕ → ℝ) (htSeq : ∀ eps > 0, IsMFTTimeSequence (tSeq eps))
    (hnonaccum : ∀ eps > 0, ∃ Imax : ℕ, T < tSeq eps (Imax + 1))
    (Γ : ℝ → ℕ → WaveSequence N)
    (hchain : ∀ eps > 0, ∀ i : ℕ, IsChainedWaveSequence uLeft (Γ eps i))
    (hmono : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      Monotone fun j : Fin (Γ eps i).count ↦ ((Γ eps i).waves j).pos s)
    (hjump_ae : ∀ eps > 0, ∀ i : ℕ,
      (fun x ↦ waveSeqRealization uLeft (Γ eps i) (tSeq eps (i + 1)) x) =ᵐ[volume]
        fun x ↦ waveSeqRealization uLeft (Γ eps (i + 1)) (tSeq eps (i + 1)) x)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKL : K ⊆ L.domain)
    (hmemK : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Icc (tSeq eps i) (tSeq eps (i + 1)), ∀ x : ℝ,
      waveSeqRealization uLeft (Γ eps i) s x ∈ K)
    {VΓ Λ Cu CAinv : ℝ} (hVΓ0 : 0 ≤ VΓ) (hΛ0 : 0 ≤ Λ) (hCu0 : 0 ≤ Cu) (hCAinv0 : 0 ≤ CAinv)
    (hΓ_var : ∀ eps > 0, ∀ i : ℕ, (Γ eps i).variation ≤ VΓ)
    (hspd : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count, |((Γ eps i).waves j).speed| ≤ Λ)
    (hstep : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ‖((Γ eps i).waves j).rightLevel - ((Γ eps i).waves j).leftLevel‖ ≤
        Cu * |((Γ eps i).waves j).strength|)
    (hprecond : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ∃ A : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N),
        (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
          ((Γ eps i).waves j).precond ∧
        ‖(A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ CAinv)
    {es Ks Kpass : ℝ} (hes : 0 < es) (hKs0 : 0 ≤ Ks) (hKpass0 : 0 ≤ Kpass)
    (Q WH_bd : ℝ → ℝ) (hQ0 : ∀ eps > 0, 0 ≤ Q eps)
    (hQ_lim : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hWH_lim : Tendsto WH_bd (𝓝[>] (0 : ℝ)) (𝓝 0))
    (carrier : ∀ eps > 0, ∀ i : ℕ, Fin (Γ eps i).count → Fin (Γ eps i).count)
    (sBase : ∀ eps > 0, ∀ i : ℕ, Fin (Γ eps i).count → ℝ)
    (hca : ∀ eps heps i,
      IsCarrierAssignment eps (fun j ↦ ((Γ eps i).waves j).strength) (carrier eps heps i))
    (hfam_inj : ∀ eps heps i, ∀ j₁ j₂ : Fin (Γ eps i).count,
      carrier eps heps i j₁ = carrier eps heps i j₂ →
      ((Γ eps i).waves j₁).family = ((Γ eps i).waves j₂).family → j₁ = j₂)
    (hpos_eq : ∀ eps heps i, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      ∀ j : Fin (Γ eps i).count,
        ((Γ eps i).waves j).pos s = ((Γ eps i).waves (carrier eps heps i j)).pos s)
    (hspd_eq : ∀ eps heps i, ∀ j : Fin (Γ eps i).count,
      ((Γ eps i).waves j).speed = ((Γ eps i).waves (carrier eps heps i j)).speed)
    (hprecond_eq : ∀ eps heps i, ∀ j : Fin (Γ eps i).count,
      ((Γ eps i).waves j).precond = ((Γ eps i).waves (carrier eps heps i j)).precond)
    (hbase_bd : ∀ eps heps i, ∀ b : Fin (Γ eps i).count, carrier eps heps i b = b →
      ‖((Γ eps i).waves b).precond (jumpResidualVec L.conserved L.flux
        ((Γ eps i).waves b).leftLevel ((Γ eps i).waves b).rightLevel (sBase eps heps i b))‖ ≤
        Ks * |((Γ eps i).waves b).strength| * eps ^ (2 * es))
    (hpass_bd : ∀ eps heps i, ∀ j : Fin (Γ eps i).count, carrier eps heps i j ≠ j →
      ‖((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
        ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
        (sBase eps heps i (carrier eps heps i j)))‖ ≤
        Kpass * |((Γ eps i).waves j).strength|)
    (hunbal_spd : ∀ eps heps i, ∀ b : Fin (Γ eps i).count,
      IsUnbalancedComposite (Q eps) (fun r ↦ ((Γ eps i).waves r).strength)
        (carrier eps heps i) b →
        ((Γ eps i).waves b).speed = sBase eps heps i b)
    (hbal_lsq : ∀ eps heps i, ∀ b : Fin (Γ eps i).count,
      IsBalancedComposite (Q eps) (fun r ↦ ((Γ eps i).waves r).strength)
        (carrier eps heps i) b → ∀ s : ℝ,
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
          ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
            ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
            ((Γ eps i).waves b).speed)‖ ≤
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
          ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
            ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel s)‖)
    (hWH_bd : ∀ eps heps i,
      heavyPassengerWeight (Q eps) (fun j ↦ ((Γ eps i).waves j).strength)
        (carrier eps heps i) ≤ WH_bd eps) :
    let U : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N) :=
      fun eps ↦ mftApprox uLeft (tSeq eps) (Γ eps)
    let U' : ℝ → ℝ → VectorMeasure ℝ (EuclideanSpace ℝ (Fin N)) :=
      fun eps s ↦ waveSeqTimeDeriv (Γ eps (mftIntervalIndex (tSeq eps) s)) s
    let V : ℝ≥0 := ⟨Cu * VΓ, mul_nonneg hCu0 hVΓ0⟩
    (∀ eps > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, U eps t x ∈ K) ∧
    (∀ eps > 0, U eps 0 = waveSeqRealization uLeft (Γ eps 0) 0) ∧
    (∀ eps > 0, ∀ t ∈ Icc 0 T, eVariationOn (U eps t) Set.univ ≤ V) ∧
    (∀ eps > 0, HasGelfandTimeDeriv (U eps) (Icc 0 T) (U' eps)) ∧
    (∀ eps > 0, ∀ s ∈ Icc 0 T, (U' eps s).variation.real Set.univ ≤ Λ * (Cu * VΓ)) ∧
    (∀ t ∈ Icc 0 T, ∀ φ : ℝ → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      Tendsto (fun eps : ℝ ↦
        (∫ x, ⟪L.conserved (U eps t x) - L.conserved (U eps 0 x), φ x⟫) -
          ∫ s in (0 : ℝ)..t, ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫)
        (𝓝[>] (0 : ℝ)) (𝓝 0)) := by
  intro U U' V
  let ht' := fun eps heps ↦ (isMFTTimeSequence_def (tSeq eps)).mp (htSeq eps heps)
  have hmemK_U : ∀ eps > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, U eps t x ∈ K := fun eps heps t ht x ↦ by
    obtain ⟨Imax, hImax⟩ := hnonaccum eps heps
    obtain ⟨k, _, hk1, hk2⟩ := (htSeq eps heps).exists_mem_Ico Imax ht.1 (ht.2.trans_lt hImax)
    dsimp only [U]; rw [mftApprox_eq_of_mem_Ico uLeft (ht' eps heps).2.2 _ hk1 hk2]
    exact hmemK eps heps k t ⟨hk1, hk2.le⟩ x
  have hU0_eq : ∀ eps > 0, U eps 0 = waveSeqRealization uLeft (Γ eps 0) 0 :=
    fun eps heps ↦ funext fun x ↦ by
      dsimp only [U]
      exact mftApprox_eq_of_mem_Ico (i := 0) uLeft (ht' eps heps).2.2 _
        (ht' eps heps).1.le ((ht' eps heps).1 ▸ (ht' eps heps).2.1) x
  have hV_U : ∀ eps > 0, ∀ t ∈ Icc 0 T, eVariationOn (U eps t) Set.univ ≤ V :=
    fun eps heps t ht ↦ by
      obtain ⟨Imax, hImax⟩ := hnonaccum eps heps
      obtain ⟨k, _, hk1, hk2⟩ := (htSeq eps heps).exists_mem_Ico Imax ht.1 (ht.2.trans_lt hImax)
      have hmft : U eps t = waveSeqRealization uLeft (Γ eps k) t := funext fun x ↦
        mftApprox_eq_of_mem_Ico uLeft (ht' eps heps).2.2 _ hk1 hk2 x
      rw [hmft]
      have hfin : (∑ j : Fin (Γ eps k).count,
          ‖((Γ eps k).waves j).rightLevel - ((Γ eps k).waves j).leftLevel‖ₑ) ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne
      have hbd := (waveSeq_variation_bound_of_step_bound uLeft (Γ eps k) t
        (hstep eps heps k)).1.trans (mul_le_mul_of_nonneg_left (hΓ_var eps heps k) hCu0)
      refine (eVariationOn_waveSeqRealization_le uLeft (Γ eps k) t).trans ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      refine (ENNReal.ofReal_toReal_eq_iff.mpr hfin).symm ▸ ENNReal.ofReal_le_ofReal ?_
      rw [ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top]
      simp only [toReal_eNorm]
      change (∑ j : Fin (Γ eps k).count,
        ‖((Γ eps k).waves j).rightLevel - ((Γ eps k).waves j).leftLevel‖) ≤ (V : ℝ)
      exact hbd
  have hU'_bd : ∀ eps > 0, ∀ s ∈ Icc 0 T, (U' eps s).variation.real Set.univ ≤ Λ * (Cu * VΓ) :=
    fun eps heps s hs ↦ by
      let i := mftIntervalIndex (tSeq eps) s
      obtain ⟨Imax, hImax⟩ := hnonaccum eps heps
      obtain ⟨k, _, hk1, hk2⟩ := (htSeq eps heps).exists_mem_Ico Imax hs.1 (hs.2.trans_lt hImax)
      have hik : i = k := mftIntervalIndex_eq_of_mem_Ico (ht' eps heps).2.2 hk1 hk2
      by_cases hs_in : s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1))
      · have htd := waveSeqTimeDeriv_variation_le uLeft (Γ eps i) (hmono eps heps i) hΛ0
          (hspd eps heps i) (hstep eps heps i) hs_in
        exact htd.1.trans (htd.2.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hΓ_var eps heps i) hCu0) hΛ0))
      · have hle : (waveSeqTimeDeriv (Γ eps i) s).variation Set.univ ≤
            ∑ j : Fin (Γ eps i).count,
              ‖-(((Γ eps i).waves j).speed) •
                (((Γ eps i).waves j).rightLevel - ((Γ eps i).waves j).leftLevel)‖ₑ := by
          rw [waveSeqTimeDeriv_def]
          exact variation_sum_dirac_le _ _
        have hfin : (∑ j : Fin (Γ eps i).count,
            ‖-(((Γ eps i).waves j).speed) •
              (((Γ eps i).waves j).rightLevel - ((Γ eps i).waves j).leftLevel)‖ₑ) ≠ ⊤ :=
          (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne
        have htoReal : ((waveSeqTimeDeriv (Γ eps i) s).variation Set.univ).toReal ≤
            ∑ j : Fin (Γ eps i).count,
              ‖-(((Γ eps i).waves j).speed) •
                (((Γ eps i).waves j).rightLevel - ((Γ eps i).waves j).leftLevel)‖ := by
          refine (ENNReal.toReal_mono hfin hle).trans_eq ?_
          rw [ENNReal.toReal_sum fun _ _ ↦ eNorm_ne_top]
          simp only [toReal_eNorm]
        rw [Measure.real_def]
        calc ((waveSeqTimeDeriv (Γ eps i) s).variation Set.univ).toReal
            ≤ ∑ j : Fin (Γ eps i).count, ‖-(((Γ eps i).waves j).speed) •
                (((Γ eps i).waves j).rightLevel - ((Γ eps i).waves j).leftLevel)‖ := htoReal
          _ ≤ ∑ j : Fin (Γ eps i).count, Λ * (Cu * |((Γ eps i).waves j).strength|) :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs, abs_neg]
                exact mul_le_mul (hspd eps heps i j) (hstep eps heps i j) (norm_nonneg _) hΛ0
          _ = Λ * (Cu * (Γ eps i).variation) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← WaveSequence.variation_def]
          _ ≤ Λ * (Cu * VΓ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΓ_var eps heps i) hCu0) hΛ0
  have hU_int : ∀ eps > 0, ∀ t ∈ Icc 0 T, ∀ φ : ℝ → EuclideanSpace ℝ (Fin N),
      Continuous φ → HasCompactSupport φ →
      Integrable (fun x ↦ ⟪U eps t x, φ x⟫) volume := fun eps heps t ht φ hφ hcφ ↦ by
    obtain ⟨uK, huK⟩ := hK.isBounded.exists_norm_le
    have hbvU : BoundedVariationOn (U eps t) Set.univ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (hV_U eps heps t ht)
    exact ((hφ.integrable_of_hasCompactSupport hcφ).norm.const_mul (max uK 0)).mono'
      (hbvU.stronglyMeasurable.aestronglyMeasurable.inner hφ.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((huK _ (hmemK_U eps heps t ht x)).trans (le_max_left _ 0)) (norm_nonneg _)))
  have hgelfand : ∀ eps > 0, HasGelfandTimeDeriv (U eps) (Icc 0 T) (U' eps) := fun eps heps ↦ by
    let M : ℝ≥0 := ⟨Λ * (Cu * VΓ), mul_nonneg hΛ0 (mul_nonneg hCu0 hVΓ0)⟩
    refine ⟨⟨M, fun s hs ↦ ?_⟩, ?_⟩
    · have hfin : (U' eps s).variation Set.univ ≠ ⊤ := by
        dsimp only [U']
        rw [waveSeqTimeDeriv_def]
        exact ne_top_of_le_ne_top (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top).ne
          (variation_sum_dirac_le _ _)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal (hU'_bd eps heps s hs)
    · intro φ hφ hcφ t₁ ht₁ t₂ ht₂ ht12
      have hsingle : ∀ i : ℕ, ∀ a b : ℝ,
          max 0 (tSeq eps i) ≤ a → a ≤ b → b ≤ min T (tSeq eps (i + 1)) →
          IntervalIntegrable (fun s ↦ measurePair (U' eps s) φ) volume a b ∧
          ∫ x, ⟪U eps b x - U eps a x, φ x⟫ = ∫ s in a..b, measurePair (U' eps s) φ := by
        intro i a b ha hab hb
        rcases hab.eq_or_lt with rfl | hab_lt
        · exact ⟨IntervalIntegrable.refl, by simp⟩
        · have ha' : tSeq eps i ≤ a := (le_max_right 0 _).trans ha
          obtain ⟨ha_ae, hb_ae⟩ := mftApprox_endpoints_ae_eq uLeft (htSeq eps heps) (Γ eps)
            (hjump_ae eps heps) (hnonaccum eps heps) ha' hab_lt hb
          have hsub_gelf := (hasGelfandTimeDeriv_waveSeqRealization (t_a := a - 1) (t_b := b + 1)
            uLeft (Γ eps i)).2 φ hφ hcφ a (by constructor <;> linarith)
            b (by constructor <;> linarith) hab_lt.le
          have hae_pair : ∀ᵐ s ∂(volume.restrict (uIoc a b)),
              measurePair (waveSeqTimeDeriv (Γ eps i) s) φ = measurePair (U' eps s) φ := by
            rw [uIoc_of_le hab_lt.le]; refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (tSeq eps (i + 1)))]
              with s hs hsIoc
            dsimp only [U']
            rw [mftIntervalIndex_eq_of_mem_Ico (ht' eps heps).2.2 (ha'.trans hsIoc.1.le)
              (lt_of_le_of_ne (hsIoc.2.trans (hb.trans (min_le_right _ _))) hs)]
          refine ⟨intervalIntegrable_iff.mpr
            ((intervalIntegrable_iff.mp hsub_gelf.1).congr hae_pair),
            ?_⟩
          have hae_x : (fun x ↦ ⟪U eps b x - U eps a x, φ x⟫) =ᵐ[volume]
              fun x ↦ ⟪waveSeqRealization uLeft (Γ eps i) b x -
                waveSeqRealization uLeft (Γ eps i) a x, φ x⟫ := by
            filter_upwards [hb_ae, ha_ae] with x hx2 hx1; dsimp only [U]; rw [hx2, hx1]
          rw [integral_congr_ae hae_x, hsub_gelf.2]
          exact intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp
            hae_pair)
      have hglue : ∀ k : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ min T (tSeq eps (k + 1)) →
          IntervalIntegrable (fun s ↦ measurePair (U' eps s) φ) volume a b ∧
          ∫ x, ⟪U eps b x - U eps a x, φ x⟫ = ∫ s in a..b, measurePair (U' eps s) φ := by
        intro k
        induction k with
        | zero =>
          intro a b ha hab hb
          exact hsingle 0 a b (max_le ha ((ht' eps heps).1 ▸ ha)) hab hb
        | succ k ih =>
          intro a b ha hab hb
          let c := min T (tSeq eps (k + 1))
          by_cases hbc : b ≤ c
          · exact ih a b ha hab hbc
          · have hcb : c < b := lt_of_not_ge hbc
            have hc_eq : c = tSeq eps (k + 1) := by
              have hc_lt_T : c < T := hcb.trans_le (hb.trans (min_le_left _ _))
              exact min_eq_right (le_of_not_gt fun hlt ↦
                hc_lt_T.ne (min_eq_left hlt.le))
            by_cases hac : c ≤ a
            · exact hsingle (k + 1) a b
                (max_le ha (hc_eq ▸ hac)) hab hb
            · have hac_lt : a < c := lt_of_not_ge hac
              have h1 := ih a c ha hac_lt.le le_rfl
              have h2 := hsingle (k + 1) c b (max_le (ha.trans hac_lt.le) hc_eq.ge) hcb.le hb
              have hsplit_x : ∫ x, ⟪U eps b x - U eps a x, φ x⟫ =
                  (∫ x, ⟪U eps b x - U eps c x, φ x⟫) + ∫ x, ⟪U eps c x - U eps a x, φ x⟫ := by
                have hc_mem : c ∈ Icc 0 T := ⟨ha.trans hac_lt.le, min_le_left _ _⟩
                have ha_mem : a ∈ Icc 0 T := ⟨ha, (hab.trans hb).trans (min_le_left _ _)⟩
                have hb_mem : b ∈ Icc 0 T := ⟨ha.trans hab, hb.trans (min_le_left _ _)⟩
                simp_rw [inner_sub_left]
                rw [integral_sub (hU_int eps heps b hb_mem φ hφ hcφ)
                    (hU_int eps heps a ha_mem φ hφ hcφ),
                  integral_sub (hU_int eps heps b hb_mem φ hφ hcφ)
                    (hU_int eps heps c hc_mem φ hφ hcφ),
                  integral_sub (hU_int eps heps c hc_mem φ hφ hcφ)
                    (hU_int eps heps a ha_mem φ hφ hcφ)]
                ring
              refine ⟨h1.1.trans h2.1, ?_⟩
              rw [hsplit_x, h1.2, h2.2, add_comm,
                intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1]
      obtain ⟨Imax, hImax⟩ := hnonaccum eps heps
      exact hglue Imax t₁ t₂ ht₁.1 ht12 (le_min ht₂.2 (le_trans ht₂.2 hImax.le))
  have hres : ∀ t ∈ Icc 0 T, ∀ φ : ℝ → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      Tendsto (fun eps : ℝ ↦
        (∫ x, ⟪L.conserved (U eps t x) - L.conserved (U eps 0 x), φ x⟫) -
          ∫ s in (0 : ℝ)..t, ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro t ht φ hφ hcφ
    obtain ⟨Mφ, hMφ⟩ := hφ.continuous.bounded_above_of_compact_support hcφ
    have hMφ0 : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ 0)
    obtain ⟨Cq, hCq⟩ :=
      hK.exists_bound_of_continuousOn (L.contDiffOn_conserved.continuousOn.mono hKL)
    let Kp : ℝ := (N : ℝ) * Kpass
    let Khp : ℝ := Real.sqrt N * Kpass
    have hKp0 : 0 ≤ Kp := by positivity
    have hKhp0 : 0 ≤ Khp := by positivity
    let B : ℝ → ℝ := fun eps ↦ VΓ * (Ks * eps ^ (2 * es) + Kp * Q eps) + Khp * WH_bd eps
    have hq_int : ∀ eps > 0, ∀ s ∈ Icc 0 T,
        Integrable (fun x ↦ ⟪L.conserved (U eps s x), φ x⟫) volume := fun eps heps s hs ↦ by
      obtain ⟨BLq, hBLq0, hBLq⟩ := compact_lipschitz_of_contDiffOn' L.isOpen_domain hK hKL
        (L.contDiffOn_conserved.of_le (by norm_num))
      have hbv : BoundedVariationOn (L.conserved ∘ U eps s) Set.univ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top
          (((LipschitzOnWith.of_dist_le_mul (K := ⟨BLq, hBLq0⟩) fun x hx y hy ↦ by
            rw [dist_eq_norm, dist_eq_norm]; exact hBLq x hx y hy).comp_eVariationOn_le
              (fun x _ ↦ hmemK_U eps heps s hs x)).trans
            (mul_le_mul_of_nonneg_left (hV_U eps heps s hs) bot_le))
      exact ((hφ.continuous.integrable_of_hasCompactSupport hcφ).norm.const_mul
        (max (‖L.conserved (uLeft)‖ + 1) (max (Cq) 0))).mono'
        (hbv.stronglyMeasurable.aestronglyMeasurable.inner hφ.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            ((hCq _ (hmemK_U eps heps s hs x)).trans (le_trans (le_max_left _ 0)
              (le_max_right _ _))) (norm_nonneg _)))
    have hbd_res : ∀ eps > 0,
        |(∫ x, ⟪L.conserved (U eps t x) - L.conserved (U eps 0 x), φ x⟫) -
          ∫ s in (0 : ℝ)..t, ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫| ≤
          t * (Mφ * CAinv * B eps) := fun eps heps ↦ by
      have hsingle_res : ∀ i : ℕ, ∀ a b : ℝ,
          max 0 (tSeq eps i) ≤ a → a ≤ b → b ≤ min T (tSeq eps (i + 1)) →
          IntervalIntegrable (fun s ↦ ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫) volume a b ∧
          |(∫ x, ⟪L.conserved (U eps b x) - L.conserved (U eps a x), φ x⟫) -
            ∫ s in a..b, ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫| ≤
            (b - a) * (Mφ * CAinv * B eps) := by
        intro i a b ha hab hb
        rcases hab.eq_or_lt with rfl | hab_lt
        · exact ⟨IntervalIntegrable.refl, by simp⟩
        · have ha' : tSeq eps i ≤ a := (le_max_right 0 _).trans ha
          have hlt_ti : tSeq eps i < tSeq eps (i + 1) :=
            ha'.trans_lt (hab_lt.trans_le (hb.trans (min_le_right _ _)))
          have hmono_Icc := monotone_pos_Icc_of_Ioo (Γ eps i) hlt_ti (hmono eps heps i)
          have hmono_ab : ∀ s ∈ Icc a b, Monotone fun j : Fin (Γ eps i).count ↦
              ((Γ eps i).waves j).pos s := fun s hs ↦ hmono_Icc s ⟨ha'.trans hs.1,
            hs.2.trans (hb.trans (min_le_right _ _))⟩
          obtain ⟨ha_ae, hb_ae⟩ := mftApprox_endpoints_ae_eq uLeft (htSeq eps heps) (Γ eps)
            (hjump_ae eps heps) (hnonaccum eps heps) ha' hab_lt hb
          have hid := waveSeqRealization_residual_identity L uLeft (Γ eps i) (hchain eps heps i)
            hab_lt.le hmono_ab hφ hcφ
          have hae_flux : ∀ᵐ s ∂(volume.restrict (uIoc a b)),
              (∫ x, ⟪L.flux (waveSeqRealization uLeft (Γ eps i) s x), deriv φ x⟫) =
                ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫ := by
            rw [uIoc_of_le hab_lt.le]; refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (tSeq eps (i + 1)))]
              with s hs hsIoc
            have heq_fun : U eps s = waveSeqRealization uLeft (Γ eps i) s := funext fun x ↦
              mftApprox_eq_of_mem_Ico uLeft (ht' eps heps).2.2 _ (ha'.trans hsIoc.1.le)
                (lt_of_le_of_ne (hsIoc.2.trans (hb.trans (min_le_right _ _))) hs) x
            rw [heq_fun]
          have hcont_pos : ∀ j : Fin (Γ eps i).count,
              Continuous (fun s ↦ ((Γ eps i).waves j).pos s) := fun j ↦ by
            simp_rw [WaveFront.pos_apply]; fun_prop
          have hf_sum : ∀ s ∈ Icc a b,
              (∫ x, ⟪L.flux (waveSeqRealization uLeft (Γ eps i) s x), deriv φ x⟫) =
                -(∑ j : Fin (Γ eps i).count, ⟪φ (((Γ eps i).waves j).pos s),
                  L.flux ((Γ eps i).waves j).rightLevel -
                    L.flux ((Γ eps i).waves j).leftLevel⟫) := fun s hs ↦ by
            have hf_ae : (fun x ↦ L.flux (waveSeqRealization uLeft (Γ eps i) s x)) =ᵐ[volume]
                fun x ↦ waveSeqRealization (L.flux uLeft) (mapWaveSeq L.flux (Γ eps i)) s x :=
              comp_waveSeqRealization_ae_eq_mapWaveSeq L.flux (hchain eps heps i) (hmono_ab s hs)
            have hae_i : (fun x ↦ ⟪L.flux (waveSeqRealization uLeft (Γ eps i) s x),
                  deriv φ x⟫) =ᵐ[volume]
                fun x ↦ ⟪waveSeqRealization (L.flux uLeft) (mapWaveSeq L.flux (Γ eps i)) s x,
                  deriv φ x⟫ := by filter_upwards [hf_ae] with x hx; rw [hx]
            rw [integral_congr_ae hae_i]
            have hbv := boundedVariationOn_waveSeqRealization (L.flux uLeft)
              (mapWaveSeq L.flux (Γ eps i)) s
            have hibp := measurePair_vectorMeasure_eq_neg_integral_deriv hbv hφ hcφ
            have hmp : measurePair hbv.vectorMeasure φ = ∑ j : Fin (Γ eps i).count,
                ⟪φ (((Γ eps i).waves j).pos s), L.flux ((Γ eps i).waves j).rightLevel -
                  L.flux ((Γ eps i).waves j).leftLevel⟫ := by
              rw [vectorMeasure_waveSeqRealization]
              rw [measurePair_finset_sum_left Finset.univ _ fun j _ ↦
                MeasureTheory.Integrable.of_bound hφ.continuous.aestronglyMeasurable Mφ
                  (Eventually.of_forall hMφ)]
              dsimp only [mapWaveSeq]
              exact Finset.sum_congr rfl fun j _ ↦ by
                simp only [measurePair_dirac, WaveFront.pos_apply]
            linarith
          have hii_wave : IntervalIntegrable
              (fun s ↦ ∫ x, ⟪L.flux (waveSeqRealization uLeft (Γ eps i) s x), deriv φ x⟫)
              volume a b := by
            have hcont_neg : ContinuousOn
                (fun s ↦ ∫ x, ⟪L.flux (waveSeqRealization uLeft (Γ eps i) s x), deriv φ x⟫)
                (Icc a b) :=
              (continuous_sum_fin fun j ↦
                (hφ.continuous.comp (hcont_pos j)).inner (continuous_const (y :=
                  L.flux ((Γ eps i).waves j).rightLevel -
                    L.flux ((Γ eps i).waves j).leftLevel))).neg.continuousOn.congr
                fun s hs ↦ hf_sum s hs
            exact hcont_neg.intervalIntegrable_of_Icc hab_lt.le
          have hii_U : IntervalIntegrable (fun s ↦ ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫)
              volume a b :=
            intervalIntegrable_iff.mpr
              ((intervalIntegrable_iff.mp hii_wave).congr hae_flux)
          refine ⟨hii_U, ?_⟩
          have hae_q : (fun x ↦ ⟪L.conserved (U eps b x) - L.conserved (U eps a x), φ x⟫) =ᵐ[volume]
              fun x ↦ ⟪L.conserved (waveSeqRealization uLeft (Γ eps i) b x) -
                L.conserved (waveSeqRealization uLeft (Γ eps i) a x), φ x⟫ := by
            filter_upwards [hb_ae, ha_ae] with x h2 h1; dsimp only [U]; rw [h2, h1]
          rw [integral_congr_ae hae_q, ← intervalIntegral.integral_congr_ae
            ((ae_restrict_iff' measurableSet_uIoc).mp hae_flux), hid]
          let Bcar : Finset (Fin (Γ eps i).count) :=
            Finset.univ.filter fun b : Fin (Γ eps i).count ↦ carrier eps heps i b = b
          have hca_idem : ∀ j : Fin (Γ eps i).count,
              carrier eps heps i (carrier eps heps i j) = carrier eps heps i j :=
            ((isCarrierAssignment_iff _ _ _).mp (hca eps heps i)).2.1
          have hpos_Icc : ∀ j : Fin (Γ eps i).count,
              ∀ s ∈ Icc (tSeq eps i) (tSeq eps (i + 1)),
                ((Γ eps i).waves j).pos s = ((Γ eps i).waves (carrier eps heps i j)).pos s :=
            fun j ↦ pos_eq_Icc_of_Ioo hlt_ti (fun s hs ↦ hpos_eq eps heps i s hs j)
          have hgrp_bd : ∑ b ∈ Bcar,
              ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
                ((Γ eps i).waves j).vectorResidual L‖ ≤ B eps := by
            have hgb := (waveSequence_group_vectorResidual_bound L (Γ eps i) (carrier eps heps i)
              (sBase eps heps i) (hQ0 eps heps) hKs0 hKpass0 (Real.rpow_nonneg heps.le _)
              (hca eps heps i) (hfam_inj eps heps i) (hspd_eq eps heps i) (hbase_bd eps heps i)
              (hpass_bd eps heps i) (hunbal_spd eps heps i) (hbal_lsq eps heps i)).trans
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hWH_bd eps heps i) hKhp0))
            exact hgb.trans (add_le_add (mul_le_mul_of_nonneg_right (hΓ_var eps heps i)
              (add_nonneg (mul_nonneg hKs0 (Real.rpow_nonneg heps.le _))
                (mul_nonneg hKp0 (hQ0 eps heps)))) le_rfl)
          have hpt : ∀ s ∈ uIoc a b, ‖∑ j : Fin (Γ eps i).count,
              ⟪φ (((Γ eps i).waves j).pos s), jumpResidualVec L.conserved L.flux
                ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
                ((Γ eps i).waves j).speed⟫‖ ≤ Mφ * CAinv * B eps := fun s hs ↦ by
            rw [uIoc_of_le hab_lt.le] at hs
            have hs_Icc : s ∈ Icc (tSeq eps i) (tSeq eps (i + 1)) :=
              ⟨ha'.trans hs.1.le, hs.2.trans (hb.trans (min_le_right _ _))⟩
            have hfib : (∑ j : Fin (Γ eps i).count, ⟪φ (((Γ eps i).waves j).pos s),
                  jumpResidualVec L.conserved L.flux ((Γ eps i).waves j).leftLevel
                    ((Γ eps i).waves j).rightLevel ((Γ eps i).waves j).speed⟫) =
                ∑ b ∈ Bcar, ∑ j ∈ Finset.univ.filter
                    (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
                  ⟪φ (((Γ eps i).waves j).pos s), jumpResidualVec L.conserved L.flux
                    ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
                    ((Γ eps i).waves j).speed⟫ :=
              (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Bcar)
                (g := carrier eps heps i)
                (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca_idem j⟩) _).symm
            rw [hfib]
            calc ‖∑ b ∈ Bcar, ∑ j ∈ Finset.univ.filter
                    (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
                    ⟪φ (((Γ eps i).waves j).pos s), jumpResidualVec L.conserved L.flux
                      ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
                      ((Γ eps i).waves j).speed⟫‖
                ≤ ∑ b ∈ Bcar, ‖∑ j ∈ Finset.univ.filter
                    (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
                    ⟪φ (((Γ eps i).waves j).pos s), jumpResidualVec L.conserved L.flux
                      ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
                      ((Γ eps i).waves j).speed⟫‖ := norm_sum_le _ _
              _ ≤ ∑ b ∈ Bcar, Mφ * (CAinv * ‖∑ j ∈ Finset.univ.filter
                    (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
                    ((Γ eps i).waves j).vectorResidual L‖) := Finset.sum_le_sum fun b _ ↦ by
                  obtain ⟨A, hAeq, hAinv⟩ := hprecond eps heps i b
                  have hinner_eq : (∑ j ∈ Finset.univ.filter
                        (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
                        ⟪φ (((Γ eps i).waves j).pos s), jumpResidualVec L.conserved L.flux
                          ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
                          ((Γ eps i).waves j).speed⟫) =
                      ⟪φ (((Γ eps i).waves b).pos s),
                        A.symm (∑ j ∈ Finset.univ.filter
                          (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
                          ((Γ eps i).waves j).vectorResidual L)⟫ := by
                    rw [map_sum, inner_sum]
                    refine Finset.sum_congr rfl fun j hj ↦ ?_
                    have hjb : carrier eps heps i j = b := (Finset.mem_filter.mp hj).2
                    have hpos_jb : ((Γ eps i).waves j).pos s = ((Γ eps i).waves b).pos s := by
                      rw [hpos_Icc j s hs_Icc, hjb]
                    have hpre_jb : ((Γ eps i).waves j).precond =
                        (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) := by
                      rw [hprecond_eq eps heps i j, hjb, ← hAeq]
                    have hvec : jumpResidualVec L.conserved L.flux ((Γ eps i).waves j).leftLevel
                        ((Γ eps i).waves j).rightLevel ((Γ eps i).waves j).speed =
                        A.symm (((Γ eps i).waves j).vectorResidual L) := by
                      rw [WaveFront.vectorResidual_apply, hpre_jb]
                      exact (A.symm_apply_apply _).symm
                    rw [hpos_jb, hvec]
                  rw [Real.norm_eq_abs, hinner_eq]
                  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hMφ _)
                    (((A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ]
                        EuclideanSpace ℝ (Fin N)).le_opNorm _).trans
                      (mul_le_mul_of_nonneg_right hAinv (norm_nonneg _)))
                    (norm_nonneg _) hMφ0)
              _ = Mφ * CAinv * ∑ b ∈ Bcar, ‖∑ j ∈ Finset.univ.filter
                    (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
                    ((Γ eps i).waves j).vectorResidual L‖ := by
                  simp_rw [← Finset.mul_sum]; ring
              _ ≤ Mφ * CAinv * B eps :=
                  mul_le_mul_of_nonneg_left hgrp_bd (mul_nonneg hMφ0 hCAinv0)
          have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab_lt.le)] at hnorm_le
          exact hnorm_le.trans_eq (mul_comm _ _)
      have hglue_res : ∀ k : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ min T (tSeq eps (k + 1)) →
          IntervalIntegrable (fun s ↦ ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫) volume a b ∧
          |(∫ x, ⟪L.conserved (U eps b x) - L.conserved (U eps a x), φ x⟫) -
            ∫ s in a..b, ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫| ≤
            (b - a) * (Mφ * CAinv * B eps) := by
        intro k
        induction k with
        | zero =>
          intro a b ha hab hb
          exact hsingle_res 0 a b (max_le ha ((ht' eps heps).1 ▸ ha)) hab hb
        | succ k ih =>
          intro a b ha hab hb
          let c := min T (tSeq eps (k + 1))
          by_cases hbc : b ≤ c
          · exact ih a b ha hab hbc
          · have hcb : c < b := lt_of_not_ge hbc
            have hc_eq : c = tSeq eps (k + 1) := by
              have hc_lt_T : c < T := hcb.trans_le (hb.trans (min_le_left _ _))
              exact min_eq_right (le_of_not_gt fun hlt ↦
                hc_lt_T.ne (min_eq_left hlt.le))
            by_cases hac : c ≤ a
            · exact hsingle_res (k + 1) a b (max_le ha (hc_eq ▸ hac)) hab hb
            · have hac_lt : a < c := lt_of_not_ge hac
              have h1 := ih a c ha hac_lt.le le_rfl
              have h2 := hsingle_res (k + 1) c b (max_le (ha.trans hac_lt.le) hc_eq.ge) hcb.le hb
              have hsplit_r : (∫ x, ⟪L.conserved (U eps b x) - L.conserved (U eps a x), φ x⟫) -
                    ∫ s in a..b, ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫ =
                  ((∫ x, ⟪L.conserved (U eps c x) - L.conserved (U eps a x), φ x⟫) -
                    ∫ s in a..c, ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫) +
                  ((∫ x, ⟪L.conserved (U eps b x) - L.conserved (U eps c x), φ x⟫) -
                    ∫ s in c..b, ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫) := by
                have hc_mem : c ∈ Icc 0 T := ⟨ha.trans hac_lt.le, min_le_left _ _⟩
                have ha_mem : a ∈ Icc 0 T := ⟨ha, (hab.trans hb).trans (min_le_left _ _)⟩
                have hb_mem : b ∈ Icc 0 T := ⟨ha.trans hab, hb.trans (min_le_left _ _)⟩
                simp_rw [inner_sub_left]
                rw [integral_sub (hq_int eps heps b hb_mem) (hq_int eps heps a ha_mem),
                  integral_sub (hq_int eps heps c hc_mem) (hq_int eps heps a ha_mem),
                  integral_sub (hq_int eps heps b hb_mem) (hq_int eps heps c hc_mem),
                  ← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1]
                ring
              refine ⟨h1.1.trans h2.1, ?_⟩
              rw [hsplit_r]
              calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
                _ ≤ (c - a) * (Mφ * CAinv * B eps) + (b - c) * (Mφ * CAinv * B eps) :=
                    add_le_add h1.2 h2.2
                _ = (b - a) * (Mφ * CAinv * B eps) := by ring
      obtain ⟨Imax, hImax⟩ := hnonaccum eps heps
      have hres_ab :=
        (hglue_res Imax 0 t le_rfl ht.1 (le_min ht.2 (le_trans ht.2 hImax.le))).2
      rw [sub_zero] at hres_ab
      exact hres_ab
    have hpow_lim : Tendsto (fun eps : ℝ ↦ eps ^ (2 * es)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (2 * es) = 0 := Real.zero_rpow (by linarith)
      simpa only [h0] using (Real.continuousAt_rpow_const (0 : ℝ) (2 * es)
        (Or.inr (by positivity))).tendsto.mono_left nhdsWithin_le_nhds
    have hB_lim : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hlim : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 (VΓ * (Ks * 0 + Kp * 0) + Khp * 0)) :=
        (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hpow_lim).add
          (tendsto_const_nhds.mul hQ_lim))).add (tendsto_const_nhds.mul hWH_lim)
      simpa only [mul_zero, add_zero] using hlim
    have hlim_bd : Tendsto (fun eps : ℝ ↦ t * (Mφ * CAinv * B eps)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hB_lim)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.norm_eq_abs] using
        squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun eps heps ↦ hbd_res eps heps) hlim_bd)
  exact ⟨hmemK_U, hU0_eq, hV_U, hgelfand, hU'_bd, hres⟩

/-- **Concrete `mftApprox` convergence (`thm:conv`, `lem:RG`, `\eqref{VMbd}`)**:
under bounded `Γ eps i` variation, bounded speeds and jump steps, finite interaction times on
`[0, T]`, local Riemann jump continuity across interaction times, $L^1_{\mathrm{loc}}$-converging
initial data, uniform invertible preconditioner bounds, and `\eqref{convAss}`
($Q(\varepsilon) \to 0$, $W_H \to 0$), a subsequence of `mftApprox uLeft (tSeq eps) (Γ eps)`
converges pointwise a.e. to a $BV$-weak* solution on `[0, T]`. -/
theorem mftApprox_subsequence_bvWeakStarSolution (L : ConservationLaw N)
    {T : ℝ} (hT : 0 < T) (uLeft : EuclideanSpace ℝ (Fin N))
    (u₀ : ℝ → EuclideanSpace ℝ (Fin N))
    (tSeq : ℝ → ℕ → ℝ) (htSeq : ∀ eps > 0, IsMFTTimeSequence (tSeq eps))
    (hnonaccum : ∀ eps > 0, ∃ Imax : ℕ, T < tSeq eps (Imax + 1))
    (Γ : ℝ → ℕ → WaveSequence N)
    (hchain : ∀ eps > 0, ∀ i : ℕ, IsChainedWaveSequence uLeft (Γ eps i))
    (hmono : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      Monotone fun j : Fin (Γ eps i).count ↦ ((Γ eps i).waves j).pos s)
    (hjump_ae : ∀ eps > 0, ∀ i : ℕ,
      (fun x ↦ waveSeqRealization uLeft (Γ eps i) (tSeq eps (i + 1)) x) =ᵐ[volume]
        fun x ↦ waveSeqRealization uLeft (Γ eps (i + 1)) (tSeq eps (i + 1)) x)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKL : K ⊆ L.domain)
    (hmemK : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Icc (tSeq eps i) (tSeq eps (i + 1)), ∀ x : ℝ,
      waveSeqRealization uLeft (Γ eps i) s x ∈ K)
    (hu₀K : ∀ x : ℝ, u₀ x ∈ K)
    (hu₀BV : BoundedVariationOn u₀ Set.univ)
    (hinit : ∀ M : ℝ, 0 < M →
      Tendsto (fun eps : ℝ ↦
        ∫ x in Icc (-M) M, ‖waveSeqRealization uLeft (Γ eps 0) 0 x - u₀ x‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    {VΓ Λ Cu CAinv : ℝ} (hVΓ0 : 0 ≤ VΓ) (hΛ0 : 0 ≤ Λ) (hCu0 : 0 ≤ Cu) (hCAinv0 : 0 ≤ CAinv)
    (hΓ_var : ∀ eps > 0, ∀ i : ℕ, (Γ eps i).variation ≤ VΓ)
    (hspd : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count, |((Γ eps i).waves j).speed| ≤ Λ)
    (hstep : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ‖((Γ eps i).waves j).rightLevel - ((Γ eps i).waves j).leftLevel‖ ≤
        Cu * |((Γ eps i).waves j).strength|)
    (hprecond : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ∃ A : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N),
        (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
          ((Γ eps i).waves j).precond ∧
        ‖(A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ CAinv)
    {es Ks Kpass : ℝ} (hes : 0 < es) (hKs0 : 0 ≤ Ks) (hKpass0 : 0 ≤ Kpass)
    (Q WH_bd : ℝ → ℝ) (hQ0 : ∀ eps > 0, 0 ≤ Q eps)
    (hQ_lim : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hWH_lim : Tendsto WH_bd (𝓝[>] (0 : ℝ)) (𝓝 0))
    (carrier : ∀ eps > 0, ∀ i : ℕ, Fin (Γ eps i).count → Fin (Γ eps i).count)
    (sBase : ∀ eps > 0, ∀ i : ℕ, Fin (Γ eps i).count → ℝ)
    (hca : ∀ eps heps i,
      IsCarrierAssignment eps (fun j ↦ ((Γ eps i).waves j).strength) (carrier eps heps i))
    (hfam_inj : ∀ eps heps i, ∀ j₁ j₂ : Fin (Γ eps i).count,
      carrier eps heps i j₁ = carrier eps heps i j₂ →
      ((Γ eps i).waves j₁).family = ((Γ eps i).waves j₂).family → j₁ = j₂)
    (hpos_eq : ∀ eps heps i, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      ∀ j : Fin (Γ eps i).count,
        ((Γ eps i).waves j).pos s = ((Γ eps i).waves (carrier eps heps i j)).pos s)
    (hspd_eq : ∀ eps heps i, ∀ j : Fin (Γ eps i).count,
      ((Γ eps i).waves j).speed = ((Γ eps i).waves (carrier eps heps i j)).speed)
    (hprecond_eq : ∀ eps heps i, ∀ j : Fin (Γ eps i).count,
      ((Γ eps i).waves j).precond = ((Γ eps i).waves (carrier eps heps i j)).precond)
    (hbase_bd : ∀ eps heps i, ∀ b : Fin (Γ eps i).count, carrier eps heps i b = b →
      ‖((Γ eps i).waves b).precond (jumpResidualVec L.conserved L.flux
        ((Γ eps i).waves b).leftLevel ((Γ eps i).waves b).rightLevel (sBase eps heps i b))‖ ≤
        Ks * |((Γ eps i).waves b).strength| * eps ^ (2 * es))
    (hpass_bd : ∀ eps heps i, ∀ j : Fin (Γ eps i).count, carrier eps heps i j ≠ j →
      ‖((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
        ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
        (sBase eps heps i (carrier eps heps i j)))‖ ≤
        Kpass * |((Γ eps i).waves j).strength|)
    (hunbal_spd : ∀ eps heps i, ∀ b : Fin (Γ eps i).count,
      IsUnbalancedComposite (Q eps) (fun r ↦ ((Γ eps i).waves r).strength)
        (carrier eps heps i) b →
        ((Γ eps i).waves b).speed = sBase eps heps i b)
    (hbal_lsq : ∀ eps heps i, ∀ b : Fin (Γ eps i).count,
      IsBalancedComposite (Q eps) (fun r ↦ ((Γ eps i).waves r).strength)
        (carrier eps heps i) b → ∀ s : ℝ,
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
          ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
            ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
            ((Γ eps i).waves b).speed)‖ ≤
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
          ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
            ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel s)‖)
    (hWH_bd : ∀ eps heps i,
      heavyPassengerWeight (Q eps) (fun j ↦ ((Γ eps i).waves j).strength)
        (carrier eps heps i) ≤ WH_bd eps) :
    let U : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N) :=
      fun eps ↦ mftApprox uLeft (tSeq eps) (Γ eps)
    ∃ (epsSeq : ℕ → ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)),
      (∀ k, 0 < epsSeq k) ∧ Tendsto epsSeq atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, Tendsto (fun k ↦ U (epsSeq k) t x) atTop (𝓝 (u t x))) ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K) ∧
      IsBVWeakStarSolution L.conserved L.flux (Icc 0 T) u₀ u := by
  obtain ⟨hmemK_U, hU0_eq, hV_U, hgelfand, hU'_bd, hres⟩ :=
    mftApprox_bvWeakStar_hypotheses L uLeft tSeq htSeq hnonaccum Γ hchain hmono hjump_ae hK hKL
      hmemK hVΓ0 hΛ0 hCu0 hCAinv0 hΓ_var hspd hstep hprecond hes hKs0 hKpass0 Q WH_bd hQ0 hQ_lim
      hWH_lim carrier sBase hca hfam_inj hpos_eq hspd_eq hprecond_eq hbase_bd hpass_bd hunbal_spd
      hbal_lsq hWH_bd
  let V₀ : ℝ≥0 := ⟨(eVariationOn u₀ Set.univ).toReal, ENNReal.toReal_nonneg⟩
  let V : ℝ≥0 := max V₀ ⟨Cu * VΓ, mul_nonneg hCu0 hVΓ0⟩
  have hu₀V : eVariationOn u₀ Set.univ ≤ (V : ℝ≥0∞) := by
    calc eVariationOn u₀ Set.univ
        = ENNReal.ofReal (eVariationOn u₀ Set.univ).toReal := (ENNReal.ofReal_toReal hu₀BV).symm
      _ = (V₀ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ (V : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have hV_U' : ∀ eps > 0, ∀ t ∈ Icc 0 T,
      eVariationOn (mftApprox uLeft (tSeq eps) (Γ eps) t) Set.univ ≤ (V : ℝ≥0∞) :=
    fun eps heps t ht ↦ (hV_U eps heps t ht).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _))
  have hinit_U : ∀ M : ℝ, 0 < M →
      Tendsto (fun eps : ℝ ↦
        ∫ x in Icc (-M) M, ‖mftApprox uLeft (tSeq eps) (Γ eps) 0 x - u₀ x‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := fun M hM ↦
    (hinit M hM).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun eps heps ↦ by
      dsimp only; rw [show mftApprox uLeft (tSeq eps) (Γ eps) 0 =
        waveSeqRealization uLeft (Γ eps 0) 0 from hU0_eq eps heps])
  exact mft_subsequence_bvWeakStarSolution_of_hasGelfandTimeDeriv L hT u₀ _ _ hK hKL hmemK_U hu₀K
    hV_U' hu₀V hinit_U (mul_nonneg hΛ0 (mul_nonneg hCu0 hVΓ0)) hgelfand hU'_bd hres

end MFTApproxConvergence

/-! ### 2. Sobolev $H^{-b}$ ($b > 1/2$) Convergence (`cor:main`) -/

section SobolevConvergence

variable {N : ℕ}

/-- **Sobolev $H^{-b}$ ($b > 1/2$) convergence**:
under the hypotheses of `mft_subsequence_bvWeakStarSolution` together with uniform compact-support
deviation $U^\varepsilon(t, x) = U^\varepsilon(0, x)$ for $|x| \ge R_0$, the extracted subsequence
limit $u$ is an $H^{-b}$ weak* solution (`IsSobolevWeakStarSolution`) for every $b > 1/2$. -/
theorem mft_subsequence_sobolevWeakStarSolution (L : ConservationLaw N)
    {T : ℝ} (hT : 0 < T) (u₀ : ℝ → EuclideanSpace ℝ (Fin N))
    (U : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N))
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKL : K ⊆ L.domain)
    (hmemK : ∀ eps > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, U eps t x ∈ K)
    (hu₀K : ∀ x : ℝ, u₀ x ∈ K)
    {V : ℝ≥0} (hV : ∀ eps > 0, ∀ t ∈ Icc 0 T, eVariationOn (U eps t) Set.univ ≤ V)
    (hu₀V : eVariationOn u₀ Set.univ ≤ V)
    (hinit : ∀ M : ℝ, 0 < M →
      Tendsto (fun eps : ℝ ↦ ∫ x in Icc (-M) M, ‖U eps 0 x - u₀ x‖) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcont_U : ∀ M : ℝ, 0 < M → ∀ η > 0, ∃ δ > 0, ∀ eps > 0,
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, |t₁ - t₂| < δ →
        ∫ x in Icc (-M) M, ‖U eps t₁ x - U eps t₂ x‖ < η)
    (hres : ∀ t ∈ Icc 0 T, ∀ φ : ℝ → EuclideanSpace ℝ (Fin N),
      ContDiff ℝ 1 φ → HasCompactSupport φ →
      Tendsto (fun eps : ℝ ↦
        (∫ x, ⟪L.conserved (U eps t x) - L.conserved (U eps 0 x), φ x⟫) -
          ∫ s in (0 : ℝ)..t, ∫ x, ⟪L.flux (U eps s x), deriv φ x⟫)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hcompact_dev : ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ eps > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, R₀ ≤ |x| → U eps t x = U eps 0 x)
    {b : ℝ} (hb : (1 : ℝ) / 2 < b) :
    ∃ (epsSeq : ℕ → ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)),
      (∀ k, 0 < epsSeq k) ∧ Tendsto epsSeq atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, Tendsto (fun k ↦ U (epsSeq k) t x) atTop (𝓝 (u t x))) ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K) ∧
      IsSobolevWeakStarSolution L.conserved L.flux b hb (Icc 0 T) u₀ u := by
  obtain ⟨epsSeq, u, heps_pos, heps_lim, hae_conv, huK, hbv_sol⟩ :=
    mft_subsequence_bvWeakStarSolution L hT u₀ U hK hKL hmemK hu₀K hV hu₀V hinit hcont_U hres
  refine ⟨epsSeq, u, heps_pos, heps_lim, hae_conv, huK, ?_⟩
  obtain ⟨hu0, ⟨Vf, hVf⟩, ⟨Vq, hVq⟩, hweak⟩ := hbv_sol
  obtain ⟨Cq, hCq⟩ := hK.exists_bound_of_continuousOn (L.contDiffOn_conserved.continuousOn.mono hKL)
  obtain ⟨R₀, _, hdev⟩ := hcompact_dev
  have hint : ∀ t ∈ Icc 0 T, Integrable (fun x ↦ L.conserved (u t x) - L.conserved (u₀ x)) volume :=
    fun t ht ↦ by
      have hbv_qt : BoundedVariationOn (L.conserved ∘ u t) Set.univ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (hVq t ht)
      have hbv_q0 : BoundedVariationOn (L.conserved ∘ u 0) Set.univ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (hVq 0 (left_mem_Icc.mpr hT.le))
      have hmeas_diff : AEStronglyMeasurable
          (fun x ↦ L.conserved (u t x) - L.conserved (u₀ x)) volume :=
        (hbv_qt.stronglyMeasurable.sub
          (hu0 ▸ hbv_q0.stronglyMeasurable)).aestronglyMeasurable
      have hbd_ae : (fun x ↦ L.conserved (u t x) - L.conserved (u₀ x)) =ᵐ[volume]
          (Icc (-R₀) R₀).indicator (fun x ↦ L.conserved (u t x) - L.conserved (u₀ x)) := by
        filter_upwards [hae_conv t ht, hae_conv 0 (left_mem_Icc.mpr hT.le)] with x hxt hx0
        by_cases hxR : x ∈ Icc (-R₀) R₀
        · rw [indicator_of_mem hxR]
        · rw [indicator_of_notMem hxR]
          have hR_le : R₀ ≤ |x| := by
            rcases not_and_or.mp hxR with h1 | h2
            · rw [abs_of_neg (by linarith [not_le.mp h1])]; linarith [not_le.mp h1]
            · rw [abs_of_pos (by linarith [not_le.mp h2])]; linarith [not_le.mp h2]
          have hseq_eq : (fun k ↦ U (epsSeq k) t x) = fun k ↦ U (epsSeq k) 0 x :=
            funext fun k ↦ hdev (epsSeq k) (heps_pos k) t ht x hR_le
          rw [hseq_eq] at hxt
          have hu_eq : u t x = u 0 x := tendsto_nhds_unique hxt hx0
          rw [hu_eq, hu0, sub_self]
      have hint_ind : Integrable
          ((Icc (-R₀) R₀).indicator (fun x ↦ L.conserved (u t x) - L.conserved (u₀ x))) volume :=
        ((integrableOn_const measure_Icc_lt_top.ne (C := 2 * max Cq 0)).integrable_indicator
          measurableSet_Icc).mono'
          (hmeas_diff.indicator measurableSet_Icc) (Eventually.of_forall fun x ↦ by
            by_cases hx : x ∈ Icc (-R₀) R₀
            · rw [indicator_of_mem hx, indicator_of_mem hx]
              have h1 : ‖L.conserved (u t x)‖ ≤ max Cq 0 :=
                (hCq _ (huK t ht x)).trans (le_max_left _ 0)
              have h2 : ‖L.conserved (u₀ x)‖ ≤ max Cq 0 :=
                (hCq _ (hu₀K x)).trans (le_max_left _ 0)
              exact (norm_sub_le _ _).trans (by linarith)
            · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero])
      exact hint_ind.congr hbd_ae.symm
  have hmeas : ∀ t ∈ Icc 0 T, 0 ≤ t → ∀ ψ : H^{b}(ℝ, EuclideanSpace ℂ (Fin N)),
      AEStronglyMeasurable (fun s ↦ fluxDerivPair (L.flux ∘ u s) (sobolevToRealC0 b hb ψ))
        (volume.restrict (uIoc 0 t)) := by
    intro t ht ht0 ψ
    let φ : C₀(ℝ, EuclideanSpace ℝ (Fin N)) := sobolevToRealC0 b hb ψ
    let cut : ℕ → ℝ → ℝ := fun n x ↦ max 0 (min 1 ((n + 2 : ℝ) - |x|))
    let φ_n : ℕ → ℝ → EuclideanSpace ℝ (Fin N) := fun n x ↦ cut n x • φ x
    have hcut_cont : ∀ n, Continuous (cut n) := fun n ↦ by dsimp only [cut]; fun_prop
    have hφn_cont : ∀ n, Continuous (φ_n n) := fun n ↦ (hcut_cont n).smul φ.continuous
    have hφn_supp : ∀ n, HasCompactSupport (φ_n n) := fun n ↦
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(n + 2 : ℝ)) (b := n + 2)) fun x hx ↦ by
          by_contra hnot; apply hx
          have hgt : (n + 2 : ℝ) < |x| := by
            rcases not_and_or.mp hnot with h1 | h2
            · rw [abs_of_neg (by linarith [not_le.mp h1])]; linarith [not_le.mp h1]
            · rw [abs_of_pos (by linarith [not_le.mp h2])]; linarith [not_le.mp h2]
          have hcut0 : cut n x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
          simp [φ_n, hcut0]
    have hφn_meas : ∀ n : ℕ, AEStronglyMeasurable
        (fun s ↦ fluxDerivPair (L.flux ∘ u s) (φ_n n)) (volume.restrict (uIoc 0 t)) := fun n ↦
      MeasureTheory.Integrable.aestronglyMeasurable
        (intervalIntegrable_iff.mp (hweak t ht ht0 (φ_n n) (hφn_cont n) (hφn_supp n)).1)
    have hcut_bd : ∀ n x, ‖φ_n n x‖ ≤ ‖φ‖ := fun n x ↦ by
      dsimp only [φ_n]
      rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (max_le zero_le_one (min_le_left _ _))).trans
        (BoundedContinuousFunction.norm_coe_le_norm φ.toBCF x)
    have hcut_lim : ∀ x, Tendsto (fun n ↦ φ_n n x) atTop (𝓝 (φ x)) := fun x ↦ by
      obtain ⟨M, hM⟩ := exists_nat_gt |x|
      refine tendsto_const_nhds.congr' <| (Filter.eventually_ge_atTop M).mono fun n hn ↦ ?_
      have h1 : 1 ≤ (n + 2 : ℝ) - |x| := by
        have : |x| < (n : ℝ) := hM.trans_le (by exact_mod_cast hn); linarith
      simp [φ_n, cut, min_eq_left h1]
    have hlim : ∀ᵐ s ∂(volume.restrict (uIoc 0 t)),
        Tendsto (fun n ↦ fluxDerivPair (L.flux ∘ u s) (φ_n n)) atTop
          (𝓝 (fluxDerivPair (L.flux ∘ u s) φ)) :=
      (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht0] at hs
        have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hbv : BoundedVariationOn (L.flux ∘ u s) Set.univ :=
          ne_top_of_le_ne_top ENNReal.coe_ne_top (hVf s hsI)
        simp only [fluxDerivPair_of_bv hbv, measurePair_def]
        exact VectorMeasure.tendsto_integral_filter_of_norm_le_const
          (Eventually.of_forall fun n ↦ (hφn_cont n).aestronglyMeasurable)
          ⟨‖φ‖, Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ hcut_bd n x⟩
          (Eventually.of_forall hcut_lim))
    exact aestronglyMeasurable_of_tendsto_ae atTop hφn_meas hlim
  exact IsBVWeakStarSolution.isSobolevWeakStarSolution
    ⟨hu0, ⟨Vf, hVf⟩, ⟨Vq, hVq⟩, hweak⟩
    (fun t ht _ ↦ Icc_subset_Icc_right ht.2) hint hb hmeas

/-- **Concrete `mftApprox` Sobolev $H^{-b}$ convergence**:
instantiates `mft_subsequence_sobolevWeakStarSolution` directly for `mftApprox`. -/
theorem mftApprox_subsequence_sobolevWeakStarSolution (L : ConservationLaw N)
    {T : ℝ} (hT : 0 < T) (uLeft : EuclideanSpace ℝ (Fin N))
    (u₀ : ℝ → EuclideanSpace ℝ (Fin N))
    (tSeq : ℝ → ℕ → ℝ) (htSeq : ∀ eps > 0, IsMFTTimeSequence (tSeq eps))
    (hnonaccum : ∀ eps > 0, ∃ Imax : ℕ, T < tSeq eps (Imax + 1))
    (Γ : ℝ → ℕ → WaveSequence N)
    (hchain : ∀ eps > 0, ∀ i : ℕ, IsChainedWaveSequence uLeft (Γ eps i))
    (hmono : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      Monotone fun j : Fin (Γ eps i).count ↦ ((Γ eps i).waves j).pos s)
    (hjump_ae : ∀ eps > 0, ∀ i : ℕ,
      (fun x ↦ waveSeqRealization uLeft (Γ eps i) (tSeq eps (i + 1)) x) =ᵐ[volume]
        fun x ↦ waveSeqRealization uLeft (Γ eps (i + 1)) (tSeq eps (i + 1)) x)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKL : K ⊆ L.domain)
    (hmemK : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Icc (tSeq eps i) (tSeq eps (i + 1)), ∀ x : ℝ,
      waveSeqRealization uLeft (Γ eps i) s x ∈ K)
    (hu₀K : ∀ x : ℝ, u₀ x ∈ K)
    (hu₀BV : BoundedVariationOn u₀ Set.univ)
    (hinit : ∀ M : ℝ, 0 < M →
      Tendsto (fun eps : ℝ ↦
        ∫ x in Icc (-M) M, ‖waveSeqRealization uLeft (Γ eps 0) 0 x - u₀ x‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    {VΓ Λ Cu CAinv : ℝ} (hVΓ0 : 0 ≤ VΓ) (hΛ0 : 0 ≤ Λ) (hCu0 : 0 ≤ Cu) (hCAinv0 : 0 ≤ CAinv)
    (hΓ_var : ∀ eps > 0, ∀ i : ℕ, (Γ eps i).variation ≤ VΓ)
    (hspd : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count, |((Γ eps i).waves j).speed| ≤ Λ)
    (hstep : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ‖((Γ eps i).waves j).rightLevel - ((Γ eps i).waves j).leftLevel‖ ≤
        Cu * |((Γ eps i).waves j).strength|)
    (hprecond : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ∃ A : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N),
        (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
          ((Γ eps i).waves j).precond ∧
        ‖(A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ CAinv)
    {es Ks Kpass : ℝ} (hes : 0 < es) (hKs0 : 0 ≤ Ks) (hKpass0 : 0 ≤ Kpass)
    (Q WH_bd : ℝ → ℝ) (hQ0 : ∀ eps > 0, 0 ≤ Q eps)
    (hQ_lim : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hWH_lim : Tendsto WH_bd (𝓝[>] (0 : ℝ)) (𝓝 0))
    (carrier : ∀ eps > 0, ∀ i : ℕ, Fin (Γ eps i).count → Fin (Γ eps i).count)
    (sBase : ∀ eps > 0, ∀ i : ℕ, Fin (Γ eps i).count → ℝ)
    (hca : ∀ eps heps i,
      IsCarrierAssignment eps (fun j ↦ ((Γ eps i).waves j).strength) (carrier eps heps i))
    (hfam_inj : ∀ eps heps i, ∀ j₁ j₂ : Fin (Γ eps i).count,
      carrier eps heps i j₁ = carrier eps heps i j₂ →
      ((Γ eps i).waves j₁).family = ((Γ eps i).waves j₂).family → j₁ = j₂)
    (hpos_eq : ∀ eps heps i, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      ∀ j : Fin (Γ eps i).count,
        ((Γ eps i).waves j).pos s = ((Γ eps i).waves (carrier eps heps i j)).pos s)
    (hspd_eq : ∀ eps heps i, ∀ j : Fin (Γ eps i).count,
      ((Γ eps i).waves j).speed = ((Γ eps i).waves (carrier eps heps i j)).speed)
    (hprecond_eq : ∀ eps heps i, ∀ j : Fin (Γ eps i).count,
      ((Γ eps i).waves j).precond = ((Γ eps i).waves (carrier eps heps i j)).precond)
    (hbase_bd : ∀ eps heps i, ∀ b : Fin (Γ eps i).count, carrier eps heps i b = b →
      ‖((Γ eps i).waves b).precond (jumpResidualVec L.conserved L.flux
        ((Γ eps i).waves b).leftLevel ((Γ eps i).waves b).rightLevel (sBase eps heps i b))‖ ≤
        Ks * |((Γ eps i).waves b).strength| * eps ^ (2 * es))
    (hpass_bd : ∀ eps heps i, ∀ j : Fin (Γ eps i).count, carrier eps heps i j ≠ j →
      ‖((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
        ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
        (sBase eps heps i (carrier eps heps i j)))‖ ≤
        Kpass * |((Γ eps i).waves j).strength|)
    (hunbal_spd : ∀ eps heps i, ∀ b : Fin (Γ eps i).count,
      IsUnbalancedComposite (Q eps) (fun r ↦ ((Γ eps i).waves r).strength)
        (carrier eps heps i) b →
        ((Γ eps i).waves b).speed = sBase eps heps i b)
    (hbal_lsq : ∀ eps heps i, ∀ b : Fin (Γ eps i).count,
      IsBalancedComposite (Q eps) (fun r ↦ ((Γ eps i).waves r).strength)
        (carrier eps heps i) b → ∀ s : ℝ,
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
          ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
            ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
            ((Γ eps i).waves b).speed)‖ ≤
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
          ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
            ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel s)‖)
    (hWH_bd : ∀ eps heps i,
      heavyPassengerWeight (Q eps) (fun j ↦ ((Γ eps i).waves j).strength)
        (carrier eps heps i) ≤ WH_bd eps)
    (hcompact_dev : ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ eps > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, R₀ ≤ |x| →
        mftApprox uLeft (tSeq eps) (Γ eps) t x = mftApprox uLeft (tSeq eps) (Γ eps) 0 x)
    {b : ℝ} (hb : (1 : ℝ) / 2 < b) :
    let U : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin N) :=
      fun eps ↦ mftApprox uLeft (tSeq eps) (Γ eps)
    ∃ (epsSeq : ℕ → ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin N)),
      (∀ k, 0 < epsSeq k) ∧ Tendsto epsSeq atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume, Tendsto (fun k ↦ U (epsSeq k) t x) atTop (𝓝 (u t x))) ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K) ∧
      IsSobolevWeakStarSolution L.conserved L.flux b hb (Icc 0 T) u₀ u := by
  obtain ⟨hmemK_U, hU0_eq, hV_U, hgelfand, hU'_bd, hres⟩ :=
    mftApprox_bvWeakStar_hypotheses L uLeft tSeq htSeq hnonaccum Γ hchain hmono hjump_ae hK hKL
      hmemK hVΓ0 hΛ0 hCu0 hCAinv0 hΓ_var hspd hstep hprecond hes hKs0 hKpass0 Q WH_bd hQ0 hQ_lim
      hWH_lim carrier sBase hca hfam_inj hpos_eq hspd_eq hprecond_eq hbase_bd hpass_bd hunbal_spd
      hbal_lsq hWH_bd
  let V₀ : ℝ≥0 := ⟨(eVariationOn u₀ Set.univ).toReal, ENNReal.toReal_nonneg⟩
  let V : ℝ≥0 := max V₀ ⟨Cu * VΓ, mul_nonneg hCu0 hVΓ0⟩
  have hu₀V : eVariationOn u₀ Set.univ ≤ (V : ℝ≥0∞) := by
    calc eVariationOn u₀ Set.univ
        = ENNReal.ofReal (eVariationOn u₀ Set.univ).toReal := (ENNReal.ofReal_toReal hu₀BV).symm
      _ = (V₀ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      _ ≤ (V : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_max_left _ _)
  have hV_U' : ∀ eps > 0, ∀ t ∈ Icc 0 T,
      eVariationOn (mftApprox uLeft (tSeq eps) (Γ eps) t) Set.univ ≤ (V : ℝ≥0∞) :=
    fun eps heps t ht ↦ (hV_U eps heps t ht).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _))
  have hinit_U : ∀ M : ℝ, 0 < M →
      Tendsto (fun eps : ℝ ↦
        ∫ x in Icc (-M) M, ‖mftApprox uLeft (tSeq eps) (Γ eps) 0 x - u₀ x‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := fun M hM ↦
    (hinit M hM).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun eps heps ↦ by
      dsimp only; rw [show mftApprox uLeft (tSeq eps) (Γ eps) 0 =
        waveSeqRealization uLeft (Γ eps 0) 0 from hU0_eq eps heps])
  exact mft_subsequence_sobolevWeakStarSolution L hT u₀ _ hK hKL hmemK_U hu₀K hV_U' hu₀V hinit_U
    (l1Loc_equicontinuity_of_gelfandTimeDeriv (mul_nonneg hΛ0 (mul_nonneg hCu0 hVΓ0))
      hV_U hgelfand hU'_bd) hres hcompact_dev hb

end SobolevConvergence

end Papers.arxiv_2411_09086
