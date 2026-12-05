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

public import Papers.arxiv_2411_09086.AlphaRayContinuation
public import Papers.arxiv_2411_09086.SobolevConvergence

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

Unconditional non-degenerate concrete witnesses demonstrating satisfiability of the joint
hypotheses in `mftApprox_subsequence_bvWeakStarSolution`,
`mftApprox_subsequence_sobolevWeakStarSolution`, `AlphaRayConditionAt`,
`mftApprox_memBVWeakStarSpace`, `no_finite_accumulation_of_alphaRayCondition`, and
`no_finite_accumulation_of_interactions` from Manas
Bhatnagar and Robin Young, *Weak\* solutions III: A convergent front tracking scheme*
(`arXiv:2411.09086`), under standard Lean axioms.

## Main declarations

* `twoWaveTraveling_witness_converges`: unconditional non-degenerate two-wave traveling-step
  witness on `diagonalConservationLaw ![-1, 1]`.
* `balancedComposite_mftApprox_witness_converges`: unconditional non-degenerate active balanced
  composite wave witness (`0 < heavyPassengerWeight`, exact least-squares composite speed, and
  genuinely non-exact $L^1_{\mathrm{loc}}$-converging initial data) for
  `mftApprox_subsequence_bvWeakStarSolution`.
* `no_finite_accumulation_twoWave_witness`: unconditional non-degenerate two-wave crossing witness
  for `IsDecreasingGlimmPotentialBefore` and `no_finite_accumulation_of_interactions`.
* `continuation_alphaRay_witness`: unconditional non-degenerate witness for
  `mftApprox_memBVWeakStarSpace` and `no_finite_accumulation_of_alphaRayCondition`.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-- First (leftward, family `0`) traveling discontinuity front in the two-wave witness. -/
noncomputable def twoWaveTravelingFront0 : WaveFront 2 where
  strength := 1
  family := 0
  leftLevel := 0
  rightLevel := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  speed := -1
  width := 0
  widthRefTime := 0
  centerPos := -1
  centerTime := 0
  widthRate := 0
  nextInteractTime := ⊤
  precond := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Second (rightward, family `1`) traveling discontinuity front in the two-wave witness. -/
noncomputable def twoWaveTravelingFront1 : WaveFront 2 where
  strength := 1
  family := 1
  leftLevel := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  rightLevel :=
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  speed := 1
  width := 0
  widthRefTime := 0
  centerPos := 1
  centerTime := 0
  widthRate := 0
  nextInteractTime := ⊤
  precond := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Two-front wave sequence consisting of `twoWaveTravelingFront0` and `twoWaveTravelingFront1`. -/
noncomputable def twoWaveTravelingSeq : WaveSequence 2 where
  count := 2
  waves j := if j = 0 then twoWaveTravelingFront0 else twoWaveTravelingFront1

private lemma abs_heavisideMidpoint_le_one' (y : ℝ) : |heavisideMidpoint y| ≤ 1 := by
  rcases lt_trichotomy y 0 with h | h | h
  · simp [heavisideMidpoint_of_neg h]
  · norm_num [h, heavisideMidpoint_zero]
  · simp [heavisideMidpoint_of_pos h]

private lemma heavisideMidpoint_mul_sub_pos {u d : ℝ} (hd : 0 < d) :
    heavisideMidpoint (u * (-d)) = heavisideMidpoint (-u) := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [heavisideMidpoint_of_pos (mul_pos_of_neg_of_neg hu (neg_lt_zero.mpr hd)),
      heavisideMidpoint_of_pos (neg_pos.mpr hu)]
  · simp [heavisideMidpoint_zero]
  · rw [heavisideMidpoint_of_neg (mul_neg_of_pos_of_neg hu (neg_lt_zero.mpr hd)),
      heavisideMidpoint_of_neg (neg_neg_iff_pos.mpr hu)]

private lemma fin2_sum_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 2) (f : Fin n → M) :
    (∑ j : Fin n, f j) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; rw [Fin.sum_univ_two]; rfl

/-- **Unconditional non-degenerate joint-hypothesis witness** on
`diagonalConservationLaw ![-1, 1]`: simultaneously witnesses `mftApprox`, `MemBVWeakStarSpace`,
`AlphaRayConditionAt` everywhere, `mftApprox_subsequence_bvWeakStarSolution`, and
`mftApprox_subsequence_sobolevWeakStarSolution`. -/
theorem twoWaveTraveling_witness_converges :
    let L := diagonalConservationLaw ![-1, 1]
      (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num)
    let uLeft : EuclideanSpace ℝ (Fin 2) := 0
    let tSeq : ℝ → ℕ → ℝ := fun _ i ↦ (i : ℝ)
    let Γ : ℝ → ℕ → WaveSequence 2 := fun _ _ ↦ twoWaveTravelingSeq
    let U : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun eps ↦ mftApprox uLeft (tSeq eps) (Γ eps)
    let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := waveSeqRealization uLeft twoWaveTravelingSeq 0
    (U 1 0 (-2) = 0 ∧ U 1 0 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∧
      U 1 0 2 =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∧
    MemBVWeakStarSpace L.conserved L.flux (Icc 0 1) (U 1) ∧
    (∀ xStar tStar : ℝ, AlphaRayConditionAt (U 1) xStar tStar) ∧
    (∃ (epsSeq : ℕ → ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ k, 0 < epsSeq k) ∧ Tendsto epsSeq atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ t ∈ Icc 0 1, ∀ᵐ x ∂volume, Tendsto (fun k ↦ U (epsSeq k) t x) atTop (𝓝 (u t x))) ∧
      IsBVWeakStarSolution L.conserved L.flux (Icc 0 1) u₀ u) ∧
    (∀ {b : ℝ} (hb : (1 : ℝ) / 2 < b),
      ∃ (epsSeq : ℕ → ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ k, 0 < epsSeq k) ∧ Tendsto epsSeq atTop (𝓝[>] (0 : ℝ)) ∧
        (∀ t ∈ Icc 0 1, ∀ᵐ x ∂volume, Tendsto (fun k ↦ U (epsSeq k) t x) atTop (𝓝 (u t x))) ∧
        IsSobolevWeakStarSolution L.conserved L.flux b hb (Icc 0 1) u₀ u) := by
  intro L uLeft tSeq Γ U u₀
  have hU_eq : ∀ eps t x, U eps t x = waveSeqRealization uLeft twoWaveTravelingSeq t x :=
    fun eps t x ↦ by dsimp only [U]; rw [mftApprox_def]
  have hreal_formula : ∀ t x, waveSeqRealization uLeft twoWaveTravelingSeq t x =
      heavisideMidpoint (x - (-1 - t)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      heavisideMidpoint (x - (1 + t)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun t x ↦ by
    rw [waveSeqRealization_def, fin2_sum_eq (rfl : twoWaveTravelingSeq.count = 2)]
    simp only [twoWaveTravelingSeq, twoWaveTravelingFront0, twoWaveTravelingFront1,
      WaveFront.pos_apply, uLeft, zero_add]
    norm_num [show (0 : Fin 2) = 0 from rfl, show (1 : Fin 2) ≠ 0 by decide]
    ring_nf
  have hnondeg : U 1 0 (-2) = 0 ∧ U 1 0 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∧
      U 1 0 2 =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hU_eq 1, hreal_formula]
    · rw [heavisideMidpoint_of_neg (by norm_num), heavisideMidpoint_of_neg (by norm_num)]
      simp
    · rw [heavisideMidpoint_of_pos (by norm_num), heavisideMidpoint_of_neg (by norm_num)]
      simp
    · rw [heavisideMidpoint_of_pos (by norm_num), heavisideMidpoint_of_pos (by norm_num)]
      simp
  have hchain0 : IsChainedWaveSequence uLeft twoWaveTravelingSeq :=
    (isChainedWaveSequence_def uLeft twoWaveTravelingSeq).mpr ⟨fun _ ↦ rfl, fun j hj ↦ by
      fin_cases j <;> [rfl; exact absurd hj (by simp [twoWaveTravelingSeq])]⟩
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 3
  have hK : IsCompact K := isCompact_closedBall 0 3
  have hKL : K ⊆ L.domain := fun _ _ ↦ by
    dsimp only [L]; rw [diagonalConservationLaw_domain]; trivial
  have hmemK_all : ∀ s x, waveSeqRealization uLeft twoWaveTravelingSeq s x ∈ K := fun s x ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hreal_formula]
    calc ‖heavisideMidpoint (x - (-1 - s)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            heavisideMidpoint (x - (1 + s)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖
        ≤ ‖heavisideMidpoint (x - (-1 - s)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ +
          ‖heavisideMidpoint (x - (1 + s)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ :=
          norm_add_le _ _
      _ ≤ 1 + 1 := by
          refine add_le_add ?_ ?_ <;>
            rw [norm_smul, Real.norm_eq_abs,
              (EuclideanSpace.orthonormal_single.norm_eq_one _), mul_one] <;>
            exact abs_heavisideMidpoint_le_one' _
      _ ≤ 3 := by norm_num
  have hmono_nn : ∀ s : ℝ, 0 ≤ s →
      Monotone fun j : Fin twoWaveTravelingSeq.count ↦
        (twoWaveTravelingSeq.waves j).pos s := fun s hs j₁ j₂ hj ↦ by
    fin_cases j₁ <;> fin_cases j₂
    · exact le_rfl
    · simp only [twoWaveTravelingSeq, twoWaveTravelingFront0, twoWaveTravelingFront1,
        WaveFront.pos_apply]
      norm_num [show (0 : Fin 2) = 0 from rfl, show (1 : Fin 2) ≠ 0 by decide]
      linarith
    · exact absurd hj (by decide)
    · exact le_rfl
  have hmemBW : MemBVWeakStarSpace L.conserved L.flux (Icc 0 1) (U 1) := by
    obtain ⟨Vf, hVf⟩ := exists_uniform_comp_waveSeqRealization_eVariationOn_le L.flux hK
      (L.contDiffOn_flux.continuousOn.mono hKL) uLeft twoWaveTravelingSeq hchain0
      (fun s _ x ↦ hmemK_all s x)
    obtain ⟨Vq, hVq⟩ := exists_uniform_comp_waveSeqRealization_eVariationOn_le L.conserved hK
      (L.contDiffOn_conserved.continuousOn.mono hKL) uLeft twoWaveTravelingSeq hchain0
      (fun s _ x ↦ hmemK_all s x)
    have hU_fun : ∀ t, U 1 t = waveSeqRealization uLeft twoWaveTravelingSeq t :=
      fun t ↦ funext (hU_eq 1 t)
    have hconserved_id : (fun t x ↦ L.conserved (U 1 t x)) =
        waveSeqRealization uLeft twoWaveTravelingSeq := by
      ext t x i
      have hU_t : U 1 t x = waveSeqRealization uLeft twoWaveTravelingSeq t x := hU_eq 1 t x
      have hcid : L.conserved (U 1 t x) = U 1 t x := by
        dsimp only [L]; rw [diagonalConservationLaw_conserved]; rfl
      rw [hcid, hU_t]
    have hgelf := hasGelfandTimeDeriv_waveSeqRealization (t_a := -1) (t_b := 2)
      uLeft twoWaveTravelingSeq
    refine ⟨⟨Vf, fun t ht ↦ ?_⟩, ⟨Vq, fun t ht ↦ ?_⟩, waveSeqTimeDeriv twoWaveTravelingSeq, ?_⟩
    · rw [hU_fun t]; exact hVf t (mem_univ t) (hmono_nn t ht.1)
    · rw [hU_fun t]; exact hVq t (mem_univ t) (hmono_nn t ht.1)
    · rw [hconserved_id]
      obtain ⟨⟨M, hM⟩, hint⟩ := hgelf
      exact ⟨⟨M, fun t ht ↦ hM t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩,
        fun φ hφ hcφ t₁ ht₁ t₂ ht₂ ht12 ↦
          hint φ hφ hcφ t₁ ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
            t₂ ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ ht12⟩
  have hray_all : ∀ xStar tStar : ℝ, AlphaRayConditionAt (U 1) xStar tStar := by
    intro xStar tStar
    rw [alphaRayConditionAt_def]
    intro a b hab
    let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let v₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let coef : ℝ → ℝ → ℝ → ℝ → ℝ := fun p s α ↦
      fun _ ↦ if xStar < p then 0 else if p < xStar then 1 else heavisideMidpoint (s - α)
    let V : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦
      coef (-1 - tStar) (-1) α 0 • v₀ + coef (1 + tStar) 1 α 0 • v₁
    refine ⟨V, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    let Mα : ℝ := max |a| |b| + 2
    have hMα_pos : 0 < Mα := by positivity
    let gap : ℝ → ℝ := fun p ↦ if p = xStar then 1 else |xStar - p| / Mα
    have hgap_pos : ∀ p, 0 < gap p := fun p ↦ by
      dsimp only [gap]; split_ifs with hp
      · exact zero_lt_one
      · exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hp))) hMα_pos
    let δ : ℝ := min (gap (-1 - tStar)) (gap (1 + tStar))
    have hδ_pos : 0 < δ := lt_min (hgap_pos _) (hgap_pos _)
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self tStar hδ_pos)] with t ⟨ht_lo, ht_hi⟩ α hα
    have hterm : ∀ (p s : ℝ), |s| ≤ 1 →
        ((xStar < p ∨ p < xStar) → tStar - t < |xStar - p| / Mα) →
        heavisideMidpoint ((xStar + α * (t - tStar)) - (p + s * (t - tStar))) =
          if xStar < p then 0 else if p < xStar then 1 else heavisideMidpoint (s - α) := by
      intro p s hs_le hgap_p
      have hrew : (xStar + α * (t - tStar)) - (p + s * (t - tStar)) =
          (xStar - p) + (α - s) * (t - tStar) := by ring
      rw [hrew]
      have hαs : |α - s| < Mα := by
        have ha_le : |α| ≤ max |a| |b| := abs_le.mpr
          ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hα.1],
           by linarith [le_abs_self b, le_max_right |a| |b|, hα.2]⟩
        calc |α - s| ≤ |α| + |s| := abs_sub _ _
          _ ≤ max |a| |b| + 1 := add_le_add ha_le hs_le
          _ < Mα := by dsimp [Mα]; linarith
      have hdt_pos : 0 < tStar - t := sub_pos.mpr ht_hi
      rcases lt_trichotomy xStar p with hlt | heq | hgt
      · have hdt := hgap_p (Or.inl hlt)
        have hdrift : (α - s) * (t - tStar) ≤ |α - s| * (tStar - t) := by
          have := le_abs_self ((α - s) * (t - tStar))
          rw [abs_mul, abs_of_neg (sub_neg.mpr ht_hi), neg_sub] at this
          exact this
        have hlt_abs : |α - s| * (tStar - t) < p - xStar := by
          have h1 : |α - s| * (tStar - t) ≤ Mα * (tStar - t) :=
            mul_le_mul_of_nonneg_right hαs.le hdt_pos.le
          have h2 : Mα * (tStar - t) < |xStar - p| := (lt_div_iff₀' hMα_pos).mp hdt
          rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at h2
          exact h1.trans_lt h2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, heavisideMidpoint_of_neg (by linarith)]
      · subst heq
        rw [sub_self, zero_add, ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl xStar h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (lt_irrefl xStar h),
          show t - tStar = -(tStar - t) by ring,
          heavisideMidpoint_mul_sub_pos hdt_pos, neg_sub]
      · have hdt := hgap_p (Or.inr hgt)
        have hdrift : -(α - s) * (t - tStar) ≤ |α - s| * (tStar - t) := by
          have := neg_le_abs ((α - s) * (t - tStar))
          rw [abs_mul, abs_of_neg (sub_neg.mpr ht_hi), neg_sub] at this
          linarith
        have hlt_abs : |α - s| * (tStar - t) < xStar - p := by
          have h1 : |α - s| * (tStar - t) ≤ Mα * (tStar - t) :=
            mul_le_mul_of_nonneg_right hαs.le hdt_pos.le
          have h2 : Mα * (tStar - t) < |xStar - p| := (lt_div_iff₀' hMα_pos).mp hdt
          rw [abs_of_pos (sub_pos.mpr hgt)] at h2
          exact h1.trans_lt h2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
          ite_eq_left_iff.mpr fun h ↦ absurd hgt h, heavisideMidpoint_of_pos (by linarith)]
    have h0 := hterm (-1 - tStar) (-1) (by norm_num) fun hne ↦ by
      have h1 : gap (-1 - tStar) = |xStar - (-1 - tStar)| / Mα :=
        ite_eq_right_iff.mpr fun heq ↦ by
          rcases hne with h | h <;> linarith
      rw [← h1]
      exact (sub_lt_iff_lt_add.mpr (by linarith)).trans_le (min_le_left _ _)
    have h1 := hterm (1 + tStar) 1 (by norm_num) fun hne ↦ by
      have h1' : gap (1 + tStar) = |xStar - (1 + tStar)| / Mα :=
        ite_eq_right_iff.mpr fun heq ↦ by
          rcases hne with h | h <;> linarith
      rw [← h1']
      exact (sub_lt_iff_lt_add.mpr (by linarith)).trans_le (min_le_right _ _)
    have hray_eq : rayTrace (U 1) xStar tStar α t = V α := by
      rw [rayTrace_def, hU_eq 1, hreal_formula]
      have ha0 : (xStar + α * (t - tStar)) - (-1 - t) =
          (xStar + α * (t - tStar)) - ((-1 - tStar) + (-1) * (t - tStar)) := by ring
      have ha1 : (xStar + α * (t - tStar)) - (1 + t) =
          (xStar + α * (t - tStar)) - ((1 + tStar) + 1 * (t - tStar)) := by ring
      rw [ha0, ha1, h0, h1]
    rw [dist_comm, dist_eq_norm, hray_eq, sub_self, norm_zero]
    exact hε
  have htSeq_ok : ∀ eps > 0, IsMFTTimeSequence (tSeq eps) := fun _ _ ↦
    (isMFTTimeSequence_def (fun i : ℕ ↦ (i : ℝ))).mpr
      ⟨Nat.cast_zero, (by norm_num : (0 : ℝ) < (1 : ℕ)), Nat.mono_cast⟩
  have hnonaccum : ∀ eps > 0, ∃ Imax : ℕ, (1 : ℝ) < tSeq eps (Imax + 1) :=
    fun _ _ ↦ ⟨1, by dsimp [tSeq]; norm_num⟩
  have hchain : ∀ eps > 0, ∀ i : ℕ, IsChainedWaveSequence uLeft (Γ eps i) := fun _ _ _ ↦ hchain0
  have hmono : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      Monotone fun j : Fin (Γ eps i).count ↦ ((Γ eps i).waves j).pos s :=
    fun _ _ i s hs ↦ hmono_nn s ((Nat.cast_nonneg i).trans hs.1.le)
  have hjump_ae : ∀ eps > 0, ∀ i : ℕ,
      (fun x ↦ waveSeqRealization uLeft (Γ eps i) (tSeq eps (i + 1)) x) =ᵐ[volume]
        fun x ↦ waveSeqRealization uLeft (Γ eps (i + 1)) (tSeq eps (i + 1)) x :=
    fun _ _ _ ↦ EventuallyEq.rfl
  have hmemK : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Icc (tSeq eps i) (tSeq eps (i + 1)), ∀ x : ℝ,
      waveSeqRealization uLeft (Γ eps i) s x ∈ K := fun _ _ _ s _ x ↦ hmemK_all s x
  have hu₀K : ∀ x : ℝ, u₀ x ∈ K := fun x ↦ hmemK_all 0 x
  have hu₀BV : BoundedVariationOn u₀ Set.univ := by
    obtain ⟨_, ⟨Vq, hVq⟩, _⟩ := hmemBW
    have hq0 : L.conserved ∘ U 1 0 = u₀ := by
      ext x i
      change (L.conserved (U 1 0 x)) i = u₀ x i
      have hcid : L.conserved (U 1 0 x) = U 1 0 x := by
        dsimp only [L]; rw [diagonalConservationLaw_conserved]; rfl
      rw [hcid, hU_eq 1 0 x]
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top
      (hq0 ▸ hVq 0 ⟨le_rfl, zero_le_one⟩)
  have hinit : ∀ M : ℝ, 0 < M →
      Tendsto (fun eps : ℝ ↦
        ∫ x in Icc (-M) M, ‖waveSeqRealization uLeft (Γ eps 0) 0 x - u₀ x‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := fun _ _ ↦ by
    dsimp only [Γ, u₀]
    simpa only [sub_self, norm_zero, integral_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0))
  have hΓ_var : ∀ eps > 0, ∀ i : ℕ, (Γ eps i).variation ≤ 2 := fun eps _ i ↦ by
    rw [WaveSequence.variation_def]
    have h0 : twoWaveTravelingSeq.waves ⟨0, by decide⟩ = twoWaveTravelingFront0 := rfl
    have h1 : twoWaveTravelingSeq.waves ⟨1, by decide⟩ = twoWaveTravelingFront1 := by
      simp only [twoWaveTravelingSeq]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have hbij : (∑ j : Fin (Γ eps i).count, |((Γ eps i).waves j).strength|) =
        ∑ j : Fin 2, |((Γ eps i).waves ⟨j.val, j.isLt⟩).strength| :=
      Finset.sum_bij (fun j _ ↦ (⟨j.val, j.isLt⟩ : Fin 2))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.val, b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hz0 : (⟨(0 : Fin 2).val, (0 : Fin 2).isLt⟩ : Fin (Γ eps i).count) =
        ⟨0, by decide⟩ := rfl
    have hz1 : (⟨(1 : Fin 2).val, (1 : Fin 2).isLt⟩ : Fin (Γ eps i).count) =
        ⟨1, by decide⟩ := rfl
    have hsum2 : (∑ j : Fin (Γ eps i).count, |((Γ eps i).waves j).strength|) =
        |twoWaveTravelingFront0.strength| + |twoWaveTravelingFront1.strength| := by
      rw [hbij, Fin.sum_univ_two, hz0, hz1]; dsimp only [Γ]; rw [h0, h1]
    rw [hsum2]; norm_num [twoWaveTravelingFront0, twoWaveTravelingFront1]
  have hspd : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      |((Γ eps i).waves j).speed| ≤ 1 := fun _ _ _ j ↦ by
    fin_cases j <;> simp [Γ, twoWaveTravelingSeq, twoWaveTravelingFront0, twoWaveTravelingFront1]
  have hstep : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ‖((Γ eps i).waves j).rightLevel - ((Γ eps i).waves j).leftLevel‖ ≤
        1 * |((Γ eps i).waves j).strength| := fun _ _ _ j ↦ by
    fin_cases j <;>
      simp [Γ, twoWaveTravelingSeq, twoWaveTravelingFront0, twoWaveTravelingFront1,
        EuclideanSpace.orthonormal_single.norm_eq_one]
  have hprecond : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ∃ A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
        (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
          ((Γ eps i).waves j).precond ∧
        ‖(A.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := fun _ _ _ j ↦ by
    refine ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), ?_, ?_⟩
    · fin_cases j <;> rfl
    · exact ContinuousLinearMap.norm_id_le
  have hvec_res_zero : ∀ j : Fin twoWaveTravelingSeq.count,
      (twoWaveTravelingSeq.waves j).vectorResidual L = 0 := fun j ↦ by
    have hdiag_f : ∀ k : Fin 2, L.flux (EuclideanSpace.single k (1 : ℝ)) =
        (![-1, 1] : Fin 2 → ℝ) k • EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
      dsimp only [L]; rw [diagonalConservationLaw_flux]
      change (Matrix.diagonal ![-1, 1]).toEuclideanLin (EuclideanSpace.single k (1 : ℝ)) = _
      ext i; by_cases hik : i = k <;>
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hik]
    have hflux0 : L.flux 0 = 0 := by
      dsimp only [L]; rw [diagonalConservationLaw_flux]; exact map_zero _
    have h0 : twoWaveTravelingSeq.waves ⟨0, by decide⟩ = twoWaveTravelingFront0 := rfl
    have h1 : twoWaveTravelingSeq.waves ⟨1, by decide⟩ = twoWaveTravelingFront1 := by
      simp only [twoWaveTravelingSeq]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have hj : j = ⟨0, by decide⟩ ∨ j = ⟨1, by decide⟩ := by
      have hlt : j.val < 2 := j.isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · left; exact Fin.ext (Nat.lt_one_iff.mp h)
      · right; exact Fin.ext h
    rcases hj with rfl | rfl
    · rw [WaveFront.vectorResidual_apply, jumpResidualVec_def, h0]
      simp only [twoWaveTravelingFront0, ContinuousLinearMap.id_apply]
      have hq : L.conserved (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - L.conserved 0 =
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        dsimp only [L]; rw [diagonalConservationLaw_conserved]; simp
      have hf : L.flux (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - L.flux 0 =
          (-1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        rw [hdiag_f 0, hflux0]; simp
      rw [hq, hf]; simp
    · rw [WaveFront.vectorResidual_apply, jumpResidualVec_def, h1]
      simp only [twoWaveTravelingFront1, ContinuousLinearMap.id_apply]
      have hq : L.conserved
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) -
          L.conserved (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        dsimp only [L]; rw [diagonalConservationLaw_conserved]; simp
      have hf : L.flux
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) -
          L.flux (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
          (1 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        have hlin : L.flux
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
                EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) -
            L.flux (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
            L.flux (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
          dsimp only [L]; rw [diagonalConservationLaw_flux, map_add, add_sub_cancel_left]
        rw [hlin, hdiag_f 1]; simp
      rw [hq, hf]; simp
  let carrier : ∀ eps > 0, ∀ i : ℕ, Fin (Γ eps i).count → Fin (Γ eps i).count :=
    fun _ _ _ j ↦ j
  let sBase : ∀ eps > 0, ∀ i : ℕ, Fin (Γ eps i).count → ℝ :=
    fun eps _ i j ↦ ((Γ eps i).waves j).speed
  have hca : ∀ eps (heps : eps > 0) i,
      IsCarrierAssignment eps (fun j ↦ ((Γ eps i).waves j).strength) (carrier eps heps i) :=
    fun eps _ i ↦ (isCarrierAssignment_iff _ _ _).mpr
      ⟨fun _ ↦ le_rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
        fun j j' h1 h2 ↦ absurd (h1.trans_le h2) (lt_irrefl _),
        fun j j' h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl _)⟩
  have hfam_inj : ∀ eps (heps : eps > 0) i, ∀ j₁ j₂ : Fin (Γ eps i).count,
      carrier eps heps i j₁ = carrier eps heps i j₂ →
      ((Γ eps i).waves j₁).family = ((Γ eps i).waves j₂).family → j₁ = j₂ :=
    fun _ _ _ _ _ h _ ↦ h
  have hpos_eq : ∀ eps (heps : eps > 0) i, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      ∀ j : Fin (Γ eps i).count,
        ((Γ eps i).waves j).pos s = ((Γ eps i).waves (carrier eps heps i j)).pos s :=
    fun _ _ _ _ _ _ ↦ rfl
  have hspd_eq : ∀ eps (heps : eps > 0) i, ∀ j : Fin (Γ eps i).count,
      ((Γ eps i).waves j).speed = ((Γ eps i).waves (carrier eps heps i j)).speed :=
    fun _ _ _ _ ↦ rfl
  have hprecond_eq : ∀ eps (heps : eps > 0) i, ∀ j : Fin (Γ eps i).count,
      ((Γ eps i).waves j).precond = ((Γ eps i).waves (carrier eps heps i j)).precond :=
    fun _ _ _ _ ↦ rfl
  have hbase_bd : ∀ eps (heps : eps > 0) i, ∀ b : Fin (Γ eps i).count,
      carrier eps heps i b = b →
      ‖((Γ eps i).waves b).precond (jumpResidualVec L.conserved L.flux
        ((Γ eps i).waves b).leftLevel ((Γ eps i).waves b).rightLevel (sBase eps heps i b))‖ ≤
        0 * |((Γ eps i).waves b).strength| * eps ^ (2 * (1 : ℝ)) :=
    fun _ _ _ b _ ↦ by
      rw [← WaveFront.vectorResidual_apply, hvec_res_zero b, norm_zero]; simp
  have hpass_bd : ∀ eps (heps : eps > 0) i, ∀ j : Fin (Γ eps i).count,
      carrier eps heps i j ≠ j →
      ‖((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
        ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
        (sBase eps heps i (carrier eps heps i j)))‖ ≤
        0 * |((Γ eps i).waves j).strength| :=
    fun _ _ _ _ hj ↦ absurd rfl hj
  have hunbal_spd : ∀ eps (heps : eps > 0) i, ∀ b : Fin (Γ eps i).count,
      IsUnbalancedComposite 0 (fun r ↦ ((Γ eps i).waves r).strength) (carrier eps heps i) b →
      ((Γ eps i).waves b).speed = sBase eps heps i b :=
    fun _ _ _ _ _ ↦ rfl
  have hbal_lsq : ∀ eps (heps : eps > 0) i, ∀ b : Fin (Γ eps i).count,
      IsBalancedComposite 0 (fun r ↦ ((Γ eps i).waves r).strength) (carrier eps heps i) b →
      ∀ s : ℝ,
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
          ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
            ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
            ((Γ eps i).waves b).speed)‖ ≤
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
          ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
            ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel s)‖ :=
    fun _ _ _ b hb _ ↦ by
      obtain ⟨_, j, _, hj⟩ := (isBalancedComposite_iff _ _ _ _).mp hb
      exact absurd rfl ((isHeavyPassenger_iff _ _ _ _).mp hj).1
  have hWH_bd : ∀ eps (heps : eps > 0) i,
      heavyPassengerWeight 0 (fun j ↦ ((Γ eps i).waves j).strength) (carrier eps heps i) ≤ 0 :=
    fun _ _ _ ↦ by
      rw [heavyPassengerWeight_eq_zero_of_no_composite _ _ fun _ ↦ rfl]
  obtain ⟨epsSeq, u, he1, he2, he3, _, he5⟩ :=
    mftApprox_subsequence_bvWeakStarSolution L zero_lt_one uLeft u₀ tSeq htSeq_ok hnonaccum Γ
      hchain hmono hjump_ae hK hKL hmemK hu₀K hu₀BV hinit zero_le_two zero_le_one zero_le_one
      zero_le_one hΓ_var hspd hstep hprecond zero_lt_one le_rfl le_rfl (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ le_rfl) tendsto_const_nhds tendsto_const_nhds carrier sBase hca hfam_inj hpos_eq
      hspd_eq hprecond_eq hbase_bd hpass_bd hunbal_spd hbal_lsq hWH_bd
  have hcompact_dev : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ eps > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, R₀ ≤ |x| →
      mftApprox uLeft (tSeq eps) (Γ eps) t x = mftApprox uLeft (tSeq eps) (Γ eps) 0 x := by
    refine ⟨3, by norm_num, fun eps _ t ht x hx ↦ ?_⟩
    change U eps t x = U eps 0 x
    rw [hU_eq eps, hU_eq eps, hreal_formula t x, hreal_formula 0 x]
    rcases le_or_gt x 0 with hx0 | hx0
    · have hle : x ≤ -3 := by rw [abs_of_nonpos hx0] at hx; linarith
      rw [heavisideMidpoint_of_neg (by linarith [ht.1, ht.2]),
        heavisideMidpoint_of_neg (by linarith [ht.1, ht.2]),
        heavisideMidpoint_of_neg (by linarith), heavisideMidpoint_of_neg (by linarith)]
    · have hge : 3 ≤ x := by rw [abs_of_pos hx0] at hx; linarith
      rw [heavisideMidpoint_of_pos (by linarith [ht.1, ht.2]),
        heavisideMidpoint_of_pos (by linarith [ht.1, ht.2]),
        heavisideMidpoint_of_pos (by linarith), heavisideMidpoint_of_pos (by linarith)]
  refine ⟨hnondeg, hmemBW, hray_all, ⟨epsSeq, u, he1, he2, he3, he5⟩, fun {b} hb ↦ ?_⟩
  obtain ⟨epsS, uS, hs1, hs2, hs3, _, hs5⟩ :=
    mftApprox_subsequence_sobolevWeakStarSolution L zero_lt_one uLeft u₀ tSeq htSeq_ok hnonaccum Γ
      hchain hmono hjump_ae hK hKL hmemK hu₀K hu₀BV hinit zero_le_two zero_le_one zero_le_one
      zero_le_one hΓ_var hspd hstep hprecond zero_lt_one le_rfl le_rfl (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ le_rfl) tendsto_const_nhds tendsto_const_nhds carrier sBase hca hfam_inj hpos_eq
      hspd_eq hprecond_eq hbase_bd hpass_bd hunbal_spd hbal_lsq hWH_bd hcompact_dev hb
  exact ⟨epsS, uS, hs1, hs2, hs3, hs5⟩

/-- Two-step wave sequence taking `Γ₀` before the first interaction and `Γ₁` thereafter. -/
noncomputable def crossingPairSeq (Γ₀ Γ₁ : WaveSequence 2) : ℕ → WaveSequence 2
  | 0 => Γ₀
  | _ + 1 => Γ₁

/-- Quadratic Glimm interaction potential on `WaveSequence 2` summing $|σ_i||σ_j|$ over
approaching pairs `i < j` with `(Γ.waves j).family < (Γ.waves i).family`. -/
noncomputable def crossingGlimmPotential (Γ : WaveSequence 2) : ℝ :=
  ∑ i : Fin Γ.count, ∑ j : Fin Γ.count,
    if i < j ∧ (Γ.waves j).family < (Γ.waves i).family then
      |(Γ.waves i).strength| * |(Γ.waves j).strength|
    else 0

/-- **Unconditional non-degenerate two-wave crossing witness** for
`IsDecreasingGlimmPotentialBefore` and `no_finite_accumulation_of_interactions`: an incoming
$(1, 0)$ wave pair approaches at speeds $(+1, -1)$ to meet at
$(x_*, t_*) = (0, 1)$, drops the quadratic Glimm potential from $1$ to $0$ across the
two-in-two-out crossing, and extends strictly past $T = 3/2$. -/
theorem no_finite_accumulation_twoWave_witness :
    let γIn0 : WaveFront 2 :=
      { twoWaveTravelingFront1 with centerPos := -1, centerTime := 0 }
    let γIn1 : WaveFront 2 :=
      { twoWaveTravelingFront0 with centerPos := 1, centerTime := 0 }
    let γOut0 : WaveFront 2 :=
      { twoWaveTravelingFront0 with centerPos := 0, centerTime := 1 }
    let γOut1 : WaveFront 2 :=
      { twoWaveTravelingFront1 with centerPos := 0, centerTime := 1 }
    let Γ₀ : WaveSequence 2 := { count := 2, waves := fun j ↦ if j = 0 then γIn0 else γIn1 }
    let Γ₁ : WaveSequence 2 := { count := 2, waves := fun j ↦ if j = 0 then γOut0 else γOut1 }
    let ΓSeq := crossingPairSeq Γ₀ Γ₁
    let tSeq : ℕ → ℝ := fun k ↦ (k : ℝ)
    StrictMono tSeq ∧
    crossingGlimmPotential (ΓSeq 0) = 1 ∧ crossingGlimmPotential (ΓSeq 1) = 0 ∧
    IsDecreasingGlimmPotentialBefore crossingGlimmPotential ΓSeq tSeq (3 / 2 : ℝ) 3 ∧
    IsTwoInTwoOutStep (tSeq 1) (ΓSeq 0) (ΓSeq 1) ∧
    ∃ k : ℕ, (3 / 2 : ℝ) < tSeq k := by
  intro γIn0 γIn1 γOut0 γOut1 Γ₀ Γ₁ ΓSeq tSeq
  have hpot_nn : ∀ Γ : WaveSequence 2, 0 ≤ crossingGlimmPotential Γ := fun Γ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> positivity
  have hpot0 : crossingGlimmPotential (ΓSeq 0) = 1 := by
    dsimp only [crossingGlimmPotential, ΓSeq, crossingPairSeq, Γ₀]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [γIn0, γIn1, twoWaveTravelingFront0, twoWaveTravelingFront1]
  have hpot1 : crossingGlimmPotential (ΓSeq 1) = 0 := by
    dsimp only [crossingGlimmPotential, ΓSeq, crossingPairSeq, Γ₁]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [γOut0, γOut1, twoWaveTravelingFront0, twoWaveTravelingFront1]
  have hpot_eq_succ : ∀ k : ℕ, ΓSeq (k + 1) = Γ₁ := fun _ ↦ rfl
  have hvar0 : (ΓSeq 0).variation = 2 := by
    rw [WaveSequence.variation_def, fin2_sum_eq (rfl : (ΓSeq 0).count = 2)]
    simp [ΓSeq, crossingPairSeq, Γ₀, γIn0, γIn1, twoWaveTravelingFront0, twoWaveTravelingFront1]
    norm_num
  have hvar1 : (ΓSeq 1).variation = 2 := by
    rw [WaveSequence.variation_def, fin2_sum_eq (rfl : (ΓSeq 1).count = 2)]
    simp [ΓSeq, crossingPairSeq, Γ₁, γOut0, γOut1, twoWaveTravelingFront0, twoWaveTravelingFront1]
    norm_num
  have hpot_before :
      IsDecreasingGlimmPotentialBefore crossingGlimmPotential ΓSeq tSeq (3 / 2 : ℝ) 3 := by
    rw [isDecreasingGlimmPotentialBefore_def]
    refine ⟨fun k _ ↦ hpot_nn (ΓSeq k), fun k _ ↦ ?_, fun k _ ↦ ?_, fun _ ↦ by linarith⟩
    · cases k with
      | zero => rw [hpot0, hpot1]; exact zero_le_one
      | succ k => rw [hpot_eq_succ k, hpot_eq_succ (k + 1)]
    · cases k with
      | zero => rw [hvar0, hvar1, hpot0, hpot1]; norm_num
      | succ k => rw [hpot_eq_succ k, hpot_eq_succ (k + 1)]
  have h2in2out : IsTwoInTwoOutStep (tSeq 1) (ΓSeq 0) (ΓSeq 1) := by
    rw [isTwoInTwoOutStep_def]
    refine ⟨rfl, 0, by simp [ΓSeq, crossingPairSeq, Γ₀], 0, fun ℓ hℓ h0 h1 ↦ ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · have : ℓ = 0 ∨ ℓ = 1 := by
        change ℓ < (Γ₀).count at hℓ; dsimp [Γ₀] at hℓ; omega
      rcases this with rfl | rfl <;> [exact absurd rfl h0; exact absurd rfl h1]
    · simp [ΓSeq, crossingPairSeq, Γ₀, γIn0, twoWaveTravelingFront1, WaveFront.pos_apply, tSeq]
    · simp [ΓSeq, crossingPairSeq, Γ₀, γIn1, twoWaveTravelingFront0, WaveFront.pos_apply, tSeq]
    · simp [ΓSeq, crossingPairSeq, Γ₁, γOut0, twoWaveTravelingFront0]
    · simp [ΓSeq, crossingPairSeq, Γ₁, γOut0]
    · simp [ΓSeq, crossingPairSeq, Γ₁, γOut0, tSeq, Nat.cast_one]
    · simp [ΓSeq, crossingPairSeq, Γ₁, γOut1, twoWaveTravelingFront1]
    · simp [ΓSeq, crossingPairSeq, Γ₁, γOut1]
    · simp [ΓSeq, crossingPairSeq, Γ₁, γOut1, tSeq, Nat.cast_one]
  have ht_strict : StrictMono tSeq := Nat.strictMono_cast
  have hk0_of_lt : ∀ k : ℕ, tSeq (k + 1) < (3 / 2 : ℝ) → k = 0 := fun k hk ↦ by
    by_contra hne
    have : (2 : ℝ) ≤ tSeq (k + 1) := by
      dsimp only [tSeq]; exact_mod_cast (by omega : 2 ≤ k + 1)
    linarith
  have hnoacc := no_finite_accumulation_of_interactions ht_strict hpot_before zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one le_rfl
    (fun k hk ↦ by
      have hk0 := hk0_of_lt k hk
      subst hk0; exact IsPSystemMFTStep.of_twoInTwoOut h2in2out)
    (fun K hK ↦ HasRarefactionSplitEpisodes.of_nonSplitting fun k hk ↦ by
      have hk0 := hk0_of_lt k (hK k hk)
      subst hk0; exact Or.inr h2in2out)
    (fun k hk ↦ by
      have hk0 := hk0_of_lt k hk
      subst hk0
      constructor <;> intro j₁ j₂ hj <;> fin_cases j₁ <;> fin_cases j₂ <;>
        first | exact le_rfl | exact absurd hj (by decide) |
          simp [ΓSeq, crossingPairSeq, Γ₀, γIn0, γIn1, twoWaveTravelingFront0,
            twoWaveTravelingFront1, WaveFront.pos_apply, tSeq])
    (fun k _ j ↦ by
      cases k with
      | zero =>
        fin_cases j <;>
          simp [ΓSeq, crossingPairSeq, Γ₀, γIn0, γIn1, twoWaveTravelingFront0,
            twoWaveTravelingFront1]
      | succ k =>
        fin_cases j <;>
          simp [ΓSeq, crossingPairSeq, Γ₁, γOut0, γOut1, twoWaveTravelingFront0,
            twoWaveTravelingFront1])
  exact ⟨ht_strict, hpot0, hpot1, hpot_before, h2in2out, hnoacc⟩

/-- **Unconditional non-degenerate joint-hypothesis witness** for `mftApprox_memBVWeakStarSpace`
and `no_finite_accumulation_of_alphaRayCondition`:
simultaneously inhabits all hypotheses of both theorems on `diagonalConservationLaw ![-1, 1]`
and `twoWaveTravelingSeq`, witnessing both weak* space regularity on `[0, 1)` and global
continuation `¬ BddAbove (Set.range tSeq)`. -/
theorem continuation_alphaRay_witness :
    let L := diagonalConservationLaw ![-1, 1]
      (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num)
    let uLeft : EuclideanSpace ℝ (Fin 2) := 0
    let tSeq : ℕ → ℝ := fun i ↦ (i : ℝ)
    let Γ : ℕ → WaveSequence 2 := fun _ ↦ twoWaveTravelingSeq
    HasGelfandTimeDeriv (mftApprox uLeft tSeq Γ) (Ico 0 (tSeq 1))
      (fun s ↦ waveSeqTimeDeriv (Γ (mftIntervalIndex tSeq s)) s) ∧
    MemBVWeakStarSpace L.conserved L.flux (Ico 0 (tSeq 1)) (mftApprox uLeft tSeq Γ) ∧
    ¬ BddAbove (Set.range tSeq) := by
  intro L uLeft tSeq Γ
  have hchain0 : IsChainedWaveSequence uLeft twoWaveTravelingSeq :=
    (isChainedWaveSequence_def uLeft twoWaveTravelingSeq).mpr ⟨fun _ ↦ rfl, fun j hj ↦ by
      fin_cases j <;> [rfl; exact absurd hj (by simp [twoWaveTravelingSeq])]⟩
  have hmono_nn : ∀ s : ℝ, 0 ≤ s →
      Monotone fun j : Fin twoWaveTravelingSeq.count ↦
        (twoWaveTravelingSeq.waves j).pos s := fun s hs j₁ j₂ hj ↦ by
    fin_cases j₁ <;> fin_cases j₂
    · exact le_rfl
    · simp only [twoWaveTravelingSeq, twoWaveTravelingFront0, twoWaveTravelingFront1,
        WaveFront.pos_apply]
      norm_num [show (0 : Fin 2) = 0 from rfl, show (1 : Fin 2) ≠ 0 by decide]
      linarith
    · exact absurd hj (by decide)
    · exact le_rfl
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 3
  have hK : IsCompact K := isCompact_closedBall 0 3
  have hKL : K ⊆ L.domain := fun _ _ ↦ by
    dsimp only [L]; rw [diagonalConservationLaw_domain]; trivial
  have hmemK_all : ∀ s x, waveSeqRealization uLeft twoWaveTravelingSeq s x ∈ K := fun s x ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, waveSeqRealization_def,
      fin2_sum_eq (rfl : twoWaveTravelingSeq.count = 2)]
    dsimp only [uLeft]; rw [zero_add]
    calc ‖heavisideMidpoint (x - twoWaveTravelingFront0.pos s) •
            (twoWaveTravelingFront0.rightLevel - twoWaveTravelingFront0.leftLevel) +
          heavisideMidpoint (x - twoWaveTravelingFront1.pos s) •
            (twoWaveTravelingFront1.rightLevel - twoWaveTravelingFront1.leftLevel)‖
        ≤ ‖heavisideMidpoint (x - twoWaveTravelingFront0.pos s) •
            (twoWaveTravelingFront0.rightLevel - twoWaveTravelingFront0.leftLevel)‖ +
          ‖heavisideMidpoint (x - twoWaveTravelingFront1.pos s) •
            (twoWaveTravelingFront1.rightLevel - twoWaveTravelingFront1.leftLevel)‖ :=
          norm_add_le _ _
      _ ≤ 1 + 1 := by
          refine add_le_add ?_ ?_ <;>
          · simp only [twoWaveTravelingFront0, twoWaveTravelingFront1, sub_zero,
              add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
              (EuclideanSpace.orthonormal_single.norm_eq_one _), mul_one]
            exact abs_heavisideMidpoint_le_one' _
      _ ≤ 3 := by norm_num
  have htSeq_ok : IsMFTTimeSequence tSeq :=
    (isMFTTimeSequence_def tSeq).mpr ⟨Nat.cast_zero, (by norm_num : (0 : ℝ) < (1 : ℕ)),
      Nat.mono_cast⟩
  have hspd : ∀ k ≤ 0, ∀ j : Fin (Γ k).count, |((Γ k).waves j).speed| ≤ 1 := fun _ _ j ↦ by
    fin_cases j <;> simp [Γ, twoWaveTravelingSeq, twoWaveTravelingFront0, twoWaveTravelingFront1]
  have hstep : ∀ k ≤ 0, ∀ j : Fin (Γ k).count,
      ‖((Γ k).waves j).rightLevel - ((Γ k).waves j).leftLevel‖ ≤
        1 * |((Γ k).waves j).strength| := fun _ _ j ↦ by
    fin_cases j <;>
      simp [Γ, twoWaveTravelingSeq, twoWaveTravelingFront0, twoWaveTravelingFront1,
        EuclideanSpace.orthonormal_single.norm_eq_one]
  have hhatU := mftApprox_memBVWeakStarSpace L uLeft htSeq_ok Γ 0
    (fun _ _ ↦ hchain0)
    (fun k _ s hs ↦ hmono_nn s ((Nat.cast_nonneg k).trans hs.1))
    (fun _ hlt ↦ False.elim (Nat.not_lt_zero _ hlt))
    hK hKL
    (fun _ _ _ _ x ↦ hmemK_all _ x)
    zero_le_one hspd hstep
  have hray_all := twoWaveTraveling_witness_converges.2.2.1
  have hnoaccum := no_finite_accumulation_of_alphaRayCondition uLeft htSeq_ok Nat.strictMono_cast Γ
    (by norm_num : (-1 : ℝ) ≤ 1) zero_lt_one zero_lt_one
    (fun _ j ↦ by
      fin_cases j <;>
        simp [Γ, twoWaveTravelingSeq, twoWaveTravelingFront0, twoWaveTravelingFront1,
          EuclideanSpace.orthonormal_single.norm_eq_one])
    (fun k s hs j₁ j₂ hpos ↦ by
      have hs0 : (0 : ℝ) ≤ s := (Nat.cast_nonneg k).trans hs.1.le
      fin_cases j₁ <;> fin_cases j₂
      · rfl
      · exfalso
        simp only [Γ, twoWaveTravelingSeq, twoWaveTravelingFront0, twoWaveTravelingFront1,
          WaveFront.pos_apply] at hpos
        norm_num [show (0 : Fin 2) = 0 from rfl, show (1 : Fin 2) ≠ 0 by decide] at hpos
        linarith
      · exfalso
        simp only [Γ, twoWaveTravelingSeq, twoWaveTravelingFront0, twoWaveTravelingFront1,
          WaveFront.pos_apply] at hpos
        norm_num [show (0 : Fin 2) = 0 from rfl, show (1 : Fin 2) ≠ 0 by decide] at hpos
        linarith
      · rfl)
    (fun xStar tStar _ ↦ hray_all xStar tStar)
    ((isAccumulatingConeTrajectory_def tSeq Γ (-1) 1 1).mpr fun tInf hlub ↦
      False.elim (not_lt_of_ge (hlub.1 ⟨Nat.floor (max tInf 0) + 1, rfl⟩) (by
        dsimp only [tSeq]
        by_cases ht0 : 0 ≤ tInf
        · have h1 : tInf < (Nat.floor tInf : ℝ) + 1 := Nat.lt_floor_add_one tInf
          have h2 : Nat.floor tInf ≤ Nat.floor (max tInf 0) := Nat.floor_mono (le_max_left tInf 0)
          have h3 : ((Nat.floor tInf : ℕ) : ℝ) + 1 ≤ ((Nat.floor (max tInf 0) + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.succ_le_succ h2
          linarith
        · have hlt : tInf < 0 := not_le.mp ht0
          have hnn : (0 : ℝ) ≤ (Nat.floor (max tInf 0) : ℝ) := Nat.cast_nonneg _
          push_cast
          linarith)))
  exact ⟨hhatU.1, hhatU.2.1, hnoaccum⟩

/-- First (family `0`, base) front of the co-located balanced composite wave witness at amplitude
`ζ = min (eps / 2) (1 / 2)`, traveling at the exact least-squares composite speed `0`. -/
noncomputable def balancedCompositeFront0 (eps : ℝ) : WaveFront 2 where
  strength := min (eps / 2) (1 / 2)
  family := 0
  leftLevel := 0
  rightLevel := min (eps / 2) (1 / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  speed := 0
  width := 0
  widthRefTime := 0
  centerPos := 0
  centerTime := 0
  widthRate := 0
  nextInteractTime := ⊤
  precond := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Second (family `1`, heavy passenger) front of the co-located balanced composite wave witness
at amplitude `ζ = min (eps / 2) (1 / 2)`, carried by `balancedCompositeFront0` at speed `0`. -/
noncomputable def balancedCompositeFront1 (eps : ℝ) : WaveFront 2 where
  strength := min (eps / 2) (1 / 2)
  family := 1
  leftLevel := min (eps / 2) (1 / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  rightLevel := min (eps / 2) (1 / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    min (eps / 2) (1 / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  speed := 0
  width := 0
  widthRefTime := 0
  centerPos := 0
  centerTime := 0
  widthRate := 0
  nextInteractTime := ⊤
  precond := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

/-- Two-front co-located wave sequence forming an active balanced composite wave for every
`eps > 0`. -/
noncomputable def balancedCompositeSeq (eps : ℝ) : WaveSequence 2 where
  count := 2
  waves j := if j = 0 then balancedCompositeFront0 eps else balancedCompositeFront1 eps

/-- The wave count of `balancedCompositeSeq eps` is `2`. -/
@[simp]
theorem balancedCompositeSeq_count (eps : ℝ) : (balancedCompositeSeq eps).count = 2 := by rfl

/-- **Unconditional non-degenerate active balanced-composite witness** on
`diagonalConservationLaw ![-1, 1]`: for every `eps > 0`, the two co-located fronts
`balancedCompositeSeq eps` form an active balanced composite wave (`IsBalancedComposite`,
`0 < heavyPassengerWeight`) traveling at its exact least-squares speed `0` with genuinely
non-exact $L^1_{\mathrm{loc}}$-converging initial data (`waveSeqRealization ... 0 ≠ u₀`), and
`mftApprox_subsequence_bvWeakStarSolution` extracts a convergent subsequence to a $BV$-weak*
solution. -/
theorem balancedComposite_mftApprox_witness_converges :
    let L := diagonalConservationLaw ![-1, 1]
      (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num)
    let uLeft : EuclideanSpace ℝ (Fin 2) := 0
    let tSeq : ℝ → ℕ → ℝ := fun _ i ↦ (i : ℝ)
    let Γ : ℝ → ℕ → WaveSequence 2 := fun eps _ ↦ balancedCompositeSeq eps
    let U : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun eps ↦ mftApprox uLeft (tSeq eps) (Γ eps)
    let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let Q : ℝ → ℝ := fun eps ↦ min (eps / 2) (1 / 2)
    let carrier : ∀ eps > 0, ∀ i : ℕ, Fin (Γ eps i).count → Fin (Γ eps i).count :=
      fun eps _ _ _ ↦ ⟨0, (balancedCompositeSeq_count eps).symm ▸ Nat.zero_lt_two⟩
    (∀ eps (heps : 0 < eps),
      IsBalancedComposite (Q eps) (fun j ↦ ((Γ eps 0).waves j).strength)
        (carrier eps heps 0) ⟨0, (balancedCompositeSeq_count eps).symm ▸ Nat.zero_lt_two⟩ ∧
      0 < heavyPassengerWeight (Q eps) (fun j ↦ ((Γ eps 0).waves j).strength)
        (carrier eps heps 0)) ∧
    (∀ eps > 0, waveSeqRealization uLeft (Γ eps 0) 0 ≠ u₀) ∧
    (∃ (epsSeq : ℕ → ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ k, 0 < epsSeq k) ∧ Tendsto epsSeq atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ t ∈ Icc 0 1, ∀ᵐ x ∂volume, Tendsto (fun k ↦ U (epsSeq k) t x) atTop (𝓝 (u t x))) ∧
      IsBVWeakStarSolution L.conserved L.flux (Icc 0 1) u₀ u) := by
  intro L uLeft tSeq Γ U u₀ Q carrier
  have hQ_pos : ∀ eps > 0, 0 < Q eps := fun eps heps ↦ lt_min (half_pos heps) (by norm_num)
  have hQ_lt : ∀ eps > 0, Q eps < eps := fun eps heps ↦
    (min_le_left _ _).trans_lt (half_lt_self heps)
  have hQ_le : ∀ eps : ℝ, Q eps ≤ 1 / 2 := fun _ ↦ min_le_right _ _
  have hQ_lim : Tendsto Q (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous Q := by dsimp only [Q]; fun_prop
    have h0 : Q 0 = 0 := by dsimp only [Q]; norm_num
    simpa only [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcoord : ∀ (a b : ℝ) (i : Fin 2),
      (a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp i =
      if i = 0 then a else b := fun a b i ↦ by
    fin_cases i <;> simp [EuclideanSpace.single]
  have hreal_formula : ∀ eps t x, waveSeqRealization uLeft (balancedCompositeSeq eps) t x =
      heavisideMidpoint x • (Q eps • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      heavisideMidpoint x • (Q eps • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    fun eps t x ↦ by
      rw [waveSeqRealization_def, fin2_sum_eq (rfl : (balancedCompositeSeq eps).count = 2)]
      simp only [balancedCompositeSeq, balancedCompositeFront0, balancedCompositeFront1,
        WaveFront.pos_apply, uLeft, zero_add, Q]
      norm_num [show (0 : Fin 2) = 0 from rfl, show (1 : Fin 2) ≠ 0 by decide]
  have hreal_norm : ∀ eps > 0, ∀ t x,
      ‖waveSeqRealization uLeft (balancedCompositeSeq eps) t x‖ ≤ 2 * Q eps :=
    fun eps heps t x ↦ by
      rw [hreal_formula]
      have hqp : 0 ≤ Q eps := (hQ_pos eps heps).le
      have hterm : ∀ k : Fin 2,
          ‖heavisideMidpoint x • (Q eps • EuclideanSpace.single k (1 : ℝ))‖ ≤ Q eps := fun k ↦ by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hqp,
          EuclideanSpace.orthonormal_single.norm_eq_one, mul_one]
        exact mul_le_of_le_one_left hqp (abs_heavisideMidpoint_le_one' x)
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ Q eps + Q eps := add_le_add (hterm 0) (hterm 1)
        _ = 2 * Q eps := by ring
  have hinit_ne : ∀ eps > 0, waveSeqRealization uLeft (Γ eps 0) 0 ≠ u₀ := fun eps heps hEq ↦ by
    have h1 := congrArg (fun f ↦ (f 1 : EuclideanSpace ℝ (Fin 2)).ofLp 0) hEq
    dsimp only [Γ, u₀] at h1
    rw [hreal_formula eps 0 1, heavisideMidpoint_of_pos zero_lt_one, one_smul, one_smul,
      hcoord (Q eps) (Q eps) 0] at h1
    have h00 : (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 = 0 := rfl
    rw [ite_self, h00] at h1
    linarith [hQ_pos eps heps]
  have hstr : ∀ eps i (j : Fin (Γ eps i).count), ((Γ eps i).waves j).strength = Q eps :=
    fun _ _ j ↦ by fin_cases j <;> rfl
  have hheavy : ∀ eps (heps : 0 < eps) i,
      IsHeavyPassenger (Q eps) (fun j ↦ ((Γ eps i).waves j).strength)
        (carrier eps heps i) ⟨1, Nat.one_lt_two⟩ := fun eps heps i ↦ by
    rw [isHeavyPassenger_iff]
    refine ⟨fun h ↦ Nat.zero_ne_one (congrArg Fin.val h), ?_, ?_⟩
    · rw [hstr eps i, hstr eps i, abs_of_pos (hQ_pos eps heps)]
      have hp := hQ_pos eps heps
      have hl := hQ_le eps
      nlinarith
    · rw [hstr eps i, hstr eps i]
  have hnot_heavy0 : ∀ eps (heps : 0 < eps) i,
      ¬ IsHeavyPassenger (Q eps) (fun j ↦ ((Γ eps i).waves j).strength)
          (carrier eps heps i) ⟨0, Nat.zero_lt_two⟩ := fun eps heps i h ↦
    ((isHeavyPassenger_iff _ _ _ _).mp h).1 rfl
  have hbal0 : ∀ eps (heps : 0 < eps) i,
      IsBalancedComposite (Q eps) (fun j ↦ ((Γ eps i).waves j).strength)
        (carrier eps heps i) ⟨0, Nat.zero_lt_two⟩ := fun eps heps i ↦
    (isBalancedComposite_iff _ _ _ _).mpr ⟨rfl, ⟨1, Nat.one_lt_two⟩, rfl, hheavy eps heps i⟩
  have hWH_eq : ∀ eps (heps : 0 < eps) i,
      heavyPassengerWeight (Q eps) (fun j ↦ ((Γ eps i).waves j).strength)
        (carrier eps heps i) = Q eps := fun eps heps i ↦ by
    classical
    rw [heavyPassengerWeight_def]
    have houter : (Finset.univ.filter fun b : Fin (Γ eps i).count ↦
        ∃ h : Fin (Γ eps i).count, carrier eps heps i h = b ∧
          IsHeavyPassenger (Q eps) (fun j ↦ ((Γ eps i).waves j).strength)
            (carrier eps heps i) h) = {⟨0, Nat.zero_lt_two⟩} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, rfl, _⟩; rfl
      · rintro rfl; exact ⟨⟨1, Nat.one_lt_two⟩, rfl, hheavy eps heps i⟩
    have hinner : (Finset.univ.filter fun h : Fin (Γ eps i).count ↦
        carrier eps heps i h = ⟨0, Nat.zero_lt_two⟩ ∧
          IsHeavyPassenger (Q eps) (fun j ↦ ((Γ eps i).waves j).strength)
            (carrier eps heps i) h) = {⟨1, Nat.one_lt_two⟩} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hh_cases : h = ⟨0, Nat.zero_lt_two⟩ ∨ h = ⟨1, Nat.one_lt_two⟩ := by
        have hlt : h.val < 2 := h.isLt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
        · left; exact Fin.ext (Nat.lt_one_iff.mp h0)
        · right; exact Fin.ext h1
      rcases hh_cases with rfl | rfl
      · exact ⟨fun hh ↦ absurd hh.2 (hnot_heavy0 eps heps i),
          fun hc ↦ absurd (congrArg Fin.val hc) Nat.zero_ne_one⟩
      · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, hheavy eps heps i⟩⟩
    rw [houter, Finset.sum_singleton, hinner, Finset.sum_singleton, hstr eps i,
      Real.sqrt_sq (hQ_pos eps heps).le]
  have htSeq_ok : ∀ eps > 0, IsMFTTimeSequence (tSeq eps) := fun _ _ ↦
    (isMFTTimeSequence_def (fun i : ℕ ↦ (i : ℝ))).mpr
      ⟨Nat.cast_zero, (by norm_num : (0 : ℝ) < (1 : ℕ)), Nat.mono_cast⟩
  have hnonaccum : ∀ eps > 0, ∃ Imax : ℕ, (1 : ℝ) < tSeq eps (Imax + 1) :=
    fun _ _ ↦ ⟨1, by dsimp [tSeq]; norm_num⟩
  have hchain : ∀ eps > 0, ∀ i : ℕ, IsChainedWaveSequence uLeft (Γ eps i) := fun eps _ _ ↦
    (isChainedWaveSequence_def uLeft (balancedCompositeSeq eps)).mpr
      ⟨fun _ ↦ rfl, fun j hj ↦ by
        fin_cases j <;> [rfl; exact absurd hj (by simp [balancedCompositeSeq])]⟩
  have hmono : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      Monotone fun j : Fin (Γ eps i).count ↦ ((Γ eps i).waves j).pos s :=
    fun _ _ _ _ _ j₁ j₂ _ ↦ by
      fin_cases j₁ <;> fin_cases j₂ <;>
        simp [Γ, balancedCompositeSeq, balancedCompositeFront0, balancedCompositeFront1,
          WaveFront.pos_apply]
  have hjump_ae : ∀ eps > 0, ∀ i : ℕ,
      (fun x ↦ waveSeqRealization uLeft (Γ eps i) (tSeq eps (i + 1)) x) =ᵐ[volume]
        fun x ↦ waveSeqRealization uLeft (Γ eps (i + 1)) (tSeq eps (i + 1)) x :=
    fun _ _ _ ↦ EventuallyEq.rfl
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 3
  have hK : IsCompact K := isCompact_closedBall 0 3
  have hKL : K ⊆ L.domain := fun _ _ ↦ by
    dsimp only [L]; rw [diagonalConservationLaw_domain]; trivial
  have hmemK : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Icc (tSeq eps i) (tSeq eps (i + 1)), ∀ x : ℝ,
      waveSeqRealization uLeft (Γ eps i) s x ∈ K := fun eps heps _ s _ x ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hreal_norm eps heps s x).trans (by linarith [hQ_le eps])
  have hu₀K : ∀ x : ℝ, u₀ x ∈ K := fun _ ↦ by
    rw [Metric.mem_closedBall, dist_self]; norm_num
  have hu₀BV : BoundedVariationOn u₀ Set.univ := by
    rw [BoundedVariationOn, eVariationOn.constant_on (fun _ ⟨_, _, hy⟩ _ ⟨_, _, hz⟩ ↦ by
      dsimp only [u₀] at hy hz; exact hy.symm.trans hz)]
    exact ENNReal.zero_ne_top
  have hinit : ∀ M : ℝ, 0 < M →
      Tendsto (fun eps : ℝ ↦
        ∫ x in Icc (-M) M, ‖waveSeqRealization uLeft (Γ eps 0) 0 x - u₀ x‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := fun M _ ↦ by
    have hbd : ∀ eps > 0,
        ∫ x in Icc (-M) M, ‖waveSeqRealization uLeft (Γ eps 0) 0 x - u₀ x‖ ≤
          (volume.real (Icc (-M) M) * 2) * Q eps := fun eps heps ↦ by
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ 2 * Q eps) (Icc (-M) M) volume :=
        MeasureTheory.integrableOn_const (C := 2 * Q eps) (hs := measure_Icc_lt_top.ne)
          (hC := eNorm_ne_top)
      have hmono_int :
          (∫ x in Icc (-M) M, ‖waveSeqRealization uLeft (Γ eps 0) 0 x - u₀ x‖) ≤
            ∫ _ in Icc (-M) M, (2 * Q eps) :=
        MeasureTheory.integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hconst_int
          (Eventually.of_forall fun x ↦ by
            dsimp only [Γ, u₀]; rw [sub_zero]; exact hreal_norm eps heps 0 x)
      rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hmono_int
      linarith
    have hlim_rhs :
        Tendsto (fun eps : ℝ ↦ (volume.real (Icc (-M) M) * 2) * Q eps)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hQ_lim
    exact squeeze_zero'
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun eps heps ↦ hbd eps heps)
      hlim_rhs
  have hΓ_var : ∀ eps > 0, ∀ i : ℕ, (Γ eps i).variation ≤ 1 := fun eps heps i ↦ by
    rw [WaveSequence.variation_def, fin2_sum_eq (rfl : (Γ eps i).count = 2), hstr eps i,
      hstr eps i, abs_of_pos (hQ_pos eps heps)]
    linarith [hQ_le eps]
  have hspd : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      |((Γ eps i).waves j).speed| ≤ 1 := fun _ _ _ j ↦ by
    fin_cases j <;>
      simp [Γ, balancedCompositeSeq, balancedCompositeFront0, balancedCompositeFront1]
  have hstep : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ‖((Γ eps i).waves j).rightLevel - ((Γ eps i).waves j).leftLevel‖ ≤
        1 * |((Γ eps i).waves j).strength| := fun _ _ _ j ↦ by
    fin_cases j <;>
      simp [Γ, balancedCompositeSeq, balancedCompositeFront0, balancedCompositeFront1,
        norm_smul, EuclideanSpace.orthonormal_single.norm_eq_one]
  have hprecond : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ∃ A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
        (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
          ((Γ eps i).waves j).precond ∧
        ‖(A.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := fun _ _ _ j ↦ by
    refine ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), ?_, ?_⟩
    · fin_cases j <;> rfl
    · exact ContinuousLinearMap.norm_id_le
  have hdiag_f : ∀ k : Fin 2, L.flux (EuclideanSpace.single k (1 : ℝ)) =
      (![-1, 1] : Fin 2 → ℝ) k • EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
    dsimp only [L]; rw [diagonalConservationLaw_flux]
    change (Matrix.diagonal ![-1, 1]).toEuclideanLin (EuclideanSpace.single k (1 : ℝ)) = _
    ext i; by_cases hik : i = k <;>
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hik]
  have hflux_smul : ∀ (c : ℝ) (k : Fin 2),
      L.flux (c • EuclideanSpace.single k (1 : ℝ)) =
        (c * (![-1, 1] : Fin 2 → ℝ) k) • EuclideanSpace.single k (1 : ℝ) := fun c k ↦ by
    have hsm : L.flux (c • EuclideanSpace.single k (1 : ℝ)) =
        c • L.flux (EuclideanSpace.single k (1 : ℝ)) := by
      dsimp only [L]; rw [diagonalConservationLaw_flux, map_smul]
    rw [hsm, hdiag_f k, smul_smul]
  have hres_formula : ∀ eps i (j : Fin (Γ eps i).count) (s : ℝ),
      ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
        ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel s) =
      if j.val = 0 then ((-1 - s) * Q eps) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      else ((1 - s) * Q eps) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun eps i j s ↦ by
    have hflux0 : L.flux 0 = 0 := by
      dsimp only [L]; rw [diagonalConservationLaw_flux]; exact map_zero _
    have hq_id : ∀ v : EuclideanSpace ℝ (Fin 2), L.conserved v = v := fun v ↦ by
      dsimp only [L]; rw [diagonalConservationLaw_conserved]; rfl
    have h0 : (Γ eps i).waves ⟨0, Nat.zero_lt_two⟩ = balancedCompositeFront0 eps := rfl
    have h1 : (Γ eps i).waves ⟨1, Nat.one_lt_two⟩ = balancedCompositeFront1 eps := by
      simp only [Γ, balancedCompositeSeq]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have hj : j = ⟨0, Nat.zero_lt_two⟩ ∨ j = ⟨1, Nat.one_lt_two⟩ := by
      have hlt : j.val < 2 := j.isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0' | h1'
      · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
      · right; exact Fin.ext h1'
    rcases hj with rfl | rfl
    · rw [h0, jumpResidualVec_def]
      simp only [balancedCompositeFront0, ContinuousLinearMap.id_apply, hq_id, hflux0, sub_zero,
        ite_true]
      rw [hflux_smul (min (eps / 2) (1 / 2)) 0]
      simp only [Matrix.cons_val_zero, smul_smul, Q]
      rw [← sub_smul]
      congr 1; ring
    · rw [h1, jumpResidualVec_def]
      simp only [balancedCompositeFront1, ContinuousLinearMap.id_apply, hq_id, add_sub_cancel_left,
        Nat.one_ne_zero, ite_false]
      have hlin : L.flux
            (min (eps / 2) (1 / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              min (eps / 2) (1 / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) -
          L.flux (min (eps / 2) (1 / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
          L.flux (min (eps / 2) (1 / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
        dsimp only [L]; rw [diagonalConservationLaw_flux, map_add, add_sub_cancel_left]
      rw [hlin, hflux_smul (min (eps / 2) (1 / 2)) 1]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, smul_smul, Q]
      rw [← sub_smul]
      congr 1; ring
  let sBase : ∀ eps > 0, ∀ i : ℕ, Fin (Γ eps i).count → ℝ :=
    fun _ _ _ j ↦ if j.val = 0 then -1 else 1
  have hca : ∀ eps (heps : eps > 0) i,
      IsCarrierAssignment eps (fun j ↦ ((Γ eps i).waves j).strength) (carrier eps heps i) :=
    fun eps heps i ↦ (isCarrierAssignment_iff _ _ _).mpr
      ⟨fun j ↦ by rw [hstr eps i, hstr eps i], fun _ ↦ rfl,
        fun j hj ↦ by
          rw [hstr eps i, abs_of_pos (hQ_pos eps heps)] at hj
          exact absurd (hQ_lt eps heps) (not_lt.mpr hj),
        fun _ j' _ _ ↦
          ⟨by rw [hstr eps i, abs_of_pos (hQ_pos eps heps)]; exact hQ_lt eps heps, rfl⟩,
        fun _ j' _ hlt ↦ absurd (Fin.lt_def.mp hlt) (Nat.not_lt_zero j'.val)⟩
  have hfam_inj : ∀ eps (heps : eps > 0) i, ∀ j₁ j₂ : Fin (Γ eps i).count,
      carrier eps heps i j₁ = carrier eps heps i j₂ →
      ((Γ eps i).waves j₁).family = ((Γ eps i).waves j₂).family → j₁ = j₂ :=
    fun _ _ _ j₁ j₂ _ hfam ↦ by
      fin_cases j₁ <;> fin_cases j₂
      · rfl
      · exact absurd hfam (by
          simp [Γ, balancedCompositeSeq, balancedCompositeFront0, balancedCompositeFront1])
      · exact absurd hfam (by
          simp [Γ, balancedCompositeSeq, balancedCompositeFront0, balancedCompositeFront1])
      · rfl
  have hpos_eq : ∀ eps (heps : eps > 0) i, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      ∀ j : Fin (Γ eps i).count,
        ((Γ eps i).waves j).pos s = ((Γ eps i).waves (carrier eps heps i j)).pos s :=
    fun _ _ _ _ _ j ↦ by
      fin_cases j <;>
        simp [Γ, carrier, balancedCompositeSeq, balancedCompositeFront0, balancedCompositeFront1,
          WaveFront.pos_apply]
  have hspd_eq : ∀ eps (heps : eps > 0) i, ∀ j : Fin (Γ eps i).count,
      ((Γ eps i).waves j).speed = ((Γ eps i).waves (carrier eps heps i j)).speed :=
    fun _ _ _ j ↦ by
      fin_cases j <;>
        simp [Γ, carrier, balancedCompositeSeq, balancedCompositeFront0, balancedCompositeFront1]
  have hprecond_eq : ∀ eps (heps : eps > 0) i, ∀ j : Fin (Γ eps i).count,
      ((Γ eps i).waves j).precond = ((Γ eps i).waves (carrier eps heps i j)).precond :=
    fun _ _ _ j ↦ by
      fin_cases j <;>
        simp [Γ, carrier, balancedCompositeSeq, balancedCompositeFront0, balancedCompositeFront1]
  have hbase_bd : ∀ eps (heps : eps > 0) i, ∀ b : Fin (Γ eps i).count,
      carrier eps heps i b = b →
      ‖((Γ eps i).waves b).precond (jumpResidualVec L.conserved L.flux
        ((Γ eps i).waves b).leftLevel ((Γ eps i).waves b).rightLevel (sBase eps heps i b))‖ ≤
        0 * |((Γ eps i).waves b).strength| * eps ^ (2 * (1 : ℝ)) := fun eps heps i b hb ↦ by
    have hb0 : b = ⟨0, Nat.zero_lt_two⟩ := hb.symm
    subst hb0
    rw [hres_formula eps i ⟨0, Nat.zero_lt_two⟩ (sBase eps heps i ⟨0, Nat.zero_lt_two⟩)]
    simp [sBase]
  have hpass_bd : ∀ eps (heps : eps > 0) i, ∀ j : Fin (Γ eps i).count,
      carrier eps heps i j ≠ j →
      ‖((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
        ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
        (sBase eps heps i (carrier eps heps i j)))‖ ≤
        2 * |((Γ eps i).waves j).strength| := fun eps heps i j hj ↦ by
    have hj_cases : j = ⟨0, Nat.zero_lt_two⟩ ∨ j = ⟨1, Nat.one_lt_two⟩ := by
      have hlt : j.val < 2 := j.isLt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0' | h1'
      · left; exact Fin.ext (Nat.lt_one_iff.mp h0')
      · right; exact Fin.ext h1'
    rcases hj_cases with rfl | rfl
    · exact absurd rfl hj
    · rw [hres_formula eps i ⟨1, Nat.one_lt_two⟩
        (sBase eps heps i (carrier eps heps i ⟨1, Nat.one_lt_two⟩))]
      simp only [carrier, sBase, ite_true, Nat.one_ne_zero, ite_false, sub_neg_eq_add, norm_smul,
        Real.norm_eq_abs, EuclideanSpace.orthonormal_single.norm_eq_one, mul_one, hstr eps i]
      rw [show (1 + 1 : ℝ) * Q eps = 2 * Q eps by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hunbal_spd : ∀ eps (heps : eps > 0) i, ∀ b : Fin (Γ eps i).count,
      IsUnbalancedComposite (Q eps) (fun r ↦ ((Γ eps i).waves r).strength)
        (carrier eps heps i) b →
      ((Γ eps i).waves b).speed = sBase eps heps i b := fun eps heps i b hub ↦ by
    have hb0 : b = ⟨0, Nat.zero_lt_two⟩ := ((isUnbalancedComposite_iff _ _ _ _).mp hub).1.symm
    subst hb0
    have hl := ((isUnbalancedComposite_iff _ _ _ _).mp hub).2 ⟨1, Nat.one_lt_two⟩ rfl
      (fun h ↦ Nat.one_ne_zero (congrArg Fin.val h))
    exact absurd ⟨hl, hheavy eps heps i⟩ (not_isLightPassenger_and_isHeavyPassenger _ _ _ _)
  have hbal_lsq : ∀ eps (heps : eps > 0) i, ∀ b : Fin (Γ eps i).count,
      IsBalancedComposite (Q eps) (fun r ↦ ((Γ eps i).waves r).strength)
        (carrier eps heps i) b →
      ∀ s : ℝ,
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
          ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
            ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel
            ((Γ eps i).waves b).speed)‖ ≤
        ‖∑ j ∈ Finset.univ.filter (fun j : Fin (Γ eps i).count ↦ carrier eps heps i j = b),
          ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
            ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel s)‖ :=
    fun eps heps i b hb s ↦ by
      have hb0 : b = ⟨0, Nat.zero_lt_two⟩ := ((isBalancedComposite_iff _ _ _ _).mp hb).1.symm
      subst hb0
      have hfilt : Finset.univ.filter (fun j : Fin (Γ eps i).count ↦
          carrier eps heps i j = ⟨0, Nat.zero_lt_two⟩) = Finset.univ := by
        ext j; simp [carrier]
      have hsum_eq : ∀ r : ℝ,
          (∑ j : Fin (Γ eps i).count,
            ((Γ eps i).waves j).precond (jumpResidualVec L.conserved L.flux
              ((Γ eps i).waves j).leftLevel ((Γ eps i).waves j).rightLevel r)) =
          ((-1 - r) * Q eps) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            ((1 - r) * Q eps) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun r ↦ by
        rw [fin2_sum_eq (rfl : (Γ eps i).count = 2), hres_formula eps i, hres_formula eps i]
        simp
      have hnorm_sq : ∀ r : ℝ,
          ‖((-1 - r) * Q eps) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            ((1 - r) * Q eps) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 =
          ((-1 - r) * Q eps) ^ 2 + ((1 - r) * Q eps) ^ 2 := fun r ↦ by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hcoord, hcoord]
        simp only [ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Real.norm_eq_abs, sq_abs]
      have hspd0 : ((Γ eps i).waves ⟨0, Nat.zero_lt_two⟩).speed = 0 := rfl
      rw [hfilt, hspd0, hsum_eq 0, hsum_eq s]
      have hsq :
          ‖((-1 - 0) * Q eps) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            ((1 - 0) * Q eps) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 ≤
          ‖((-1 - s) * Q eps) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            ((1 - s) * Q eps) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 := by
        rw [hnorm_sq 0, hnorm_sq s]
        nlinarith [sq_nonneg (s * Q eps)]
      nlinarith [norm_nonneg
          (((-1 - 0) * Q eps) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            ((1 - 0) * Q eps) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
        norm_nonneg
          (((-1 - s) * Q eps) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            ((1 - s) * Q eps) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))]
  have hWH_bd : ∀ eps (heps : eps > 0) i,
      heavyPassengerWeight (Q eps) (fun j ↦ ((Γ eps i).waves j).strength)
        (carrier eps heps i) ≤ Q eps := fun eps heps i ↦ (hWH_eq eps heps i).le
  obtain ⟨epsSeq, u, he1, he2, he3, _, he5⟩ :=
    mftApprox_subsequence_bvWeakStarSolution L zero_lt_one uLeft u₀ tSeq htSeq_ok hnonaccum Γ
      hchain hmono hjump_ae hK hKL hmemK hu₀K hu₀BV hinit zero_le_one zero_le_one zero_le_one
      zero_le_one hΓ_var hspd hstep hprecond zero_lt_one le_rfl (by norm_num : (0 : ℝ) ≤ 2)
      Q Q (fun eps heps ↦ (hQ_pos eps heps).le) hQ_lim hQ_lim carrier sBase hca hfam_inj hpos_eq
      hspd_eq hprecond_eq hbase_bd hpass_bd hunbal_spd hbal_lsq hWH_bd
  exact ⟨fun eps heps ↦ ⟨hbal0 eps heps 0, (hWH_eq eps heps 0).symm ▸ hQ_pos eps heps⟩,
    hinit_ne, ⟨epsSeq, u, he1, he2, he3, he5⟩⟩

end Papers.arxiv_2411_09086
