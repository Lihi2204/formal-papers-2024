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

public import Papers.arxiv_2411_09086.GlimmPotential
public import Papers.arxiv_2411_09086.SobolevConvergence

import all Papers.arxiv_2411_09086.GlimmPotential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# End-to-End Convergence Rate for the $p$-System mFT Scheme (`cor:rate`)

End-to-end formalization of Corollary 9.7 from Section 9.2 of Manas Bhatnagar
and Robin Young, *Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`),
for the $2 \times 2$ Lagrangian $p$-system `isentropicConservationLaw P` on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

* `residual_uniform_convergence_rate`: under a decreasing Glimm potential,
  the $p$-system mFT step classification without composite waves, and the single-wave residual
  bound $O(\varepsilon^{2 e_s})$, proves simultaneously:
  1. continuation past time $T$,
  2. the uniform $O(\varepsilon^{2 e_s})$ residual-measure bound (`\label{lem:RG}` with
     $Q = W_H = 0$),
  3. vanishing of the convergence rate $G_0 K_s \varepsilon^{2 e_s} \to 0$ as $\varepsilon \to 0^+$,
  4. subsequential convergence of `mftApprox` to a $BV$-weak* solution of the $p$-system.
* `psystem_mft_convergence_rate_witness`: unconditional non-degenerate joint-hypothesis witness
  instantiating `residual_uniform_convergence_rate` on `isothermalPressureLaw` with two exact
  opposite-family Lax shocks crossing at $(x, t) = (0, 1)$ inside $[0, 3/2]$ and a strictly
  decreasing quadratic Glimm interaction potential.

## Source correspondence

* Convergence rate and weak* solution limit for the $p$-system:
  `residual_uniform_convergence_rate`, `psystem_mft_convergence_rate_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal

/-! ### 1. End-to-End $p$-System Convergence and Uniform Rate (`cor:rate`) -/

section PSystemConvergenceRate

private lemma isCarrierAssignment_id {m : ℕ} (eps : ℝ) (ζ : Fin m → ℝ) :
    IsCarrierAssignment eps ζ id :=
  (isCarrierAssignment_iff eps ζ id).mpr
    ⟨fun _ ↦ le_rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ h1 h2 ↦ absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _),
      fun _ _ h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)⟩

private lemma not_isBalancedComposite_id {m : ℕ} (Q : ℝ) (ζ : Fin m → ℝ) (b : Fin m) :
    ¬ IsBalancedComposite Q ζ id b := fun h ↦ by
  obtain ⟨_, j, _, hj⟩ := (isBalancedComposite_iff Q ζ id b).mp h
  exact ((isHeavyPassenger_iff Q ζ id j).mp hj).1 rfl

private lemma monotone_pos_endpoints_of_Ioo {N : ℕ} (Γ : WaveSequence N) {a b : ℝ} (hab : a < b)
    (hmono : ∀ s ∈ Ioo a b, Monotone fun j : Fin Γ.count ↦ (Γ.waves j).pos s) :
    Monotone (fun j : Fin Γ.count ↦ (Γ.waves j).pos a) ∧
    Monotone (fun j : Fin Γ.count ↦ (Γ.waves j).pos b) := by
  have hcont : ∀ j : Fin Γ.count, Continuous (fun t ↦ (Γ.waves j).pos t) := fun j ↦ by
    simp_rw [WaveFront.pos_apply]; fun_prop
  refine ⟨fun j₁ j₂ hj ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
  · exact le_of_tendsto_of_tendsto
      ((hcont j₁).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont j₂).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun t ht ↦ hmono t ht hj)
  · exact le_of_tendsto_of_tendsto
      ((hcont j₁).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont j₂).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun t ht ↦ hmono t ht hj)

/-- **Uniform convergence rate and $BV$-weak* convergence for the $p$-system**:
for any barotropic pressure law `P : IsentropicPressureLaw`, under a decreasing Glimm potential
(`IsDecreasingGlimmPotential`) with uniform bound `G₀`, the $p$-system mFT step and episode
hypotheses before time `T`, uniform characteristic speed bounds `0 < c_min ≤ Λ`, compact state
confinement `K ⊆ (isentropicConservationLaw P).domain`, $L^1_{\mathrm{loc}}$-convergent initial
data `u₀`, uniform jump/preconditioner bounds `Cu, CAinv`, and the single-wave residual bound
$\lVert R_j \rVert \le K_s |\zeta_j| \varepsilon^{2 e_s}$ (with no composite waves, so
$Q(\varepsilon) = W_H = 0$):
1. each approximation continues past time `T` (`no_finite_accumulation_of_interactions`);
2. the residual total-variation measure satisfies the uniform $O(\varepsilon^{2 e_s})$ bound
   $\lVert \mathcal{R}(\Gamma^i)(t) \rVert_M \le G_0 K_s \varepsilon^{2 e_s}$
   (`waveSequence_residual_bound`);
3. $G_0 K_s \varepsilon^{2 e_s} \to 0$ as $\varepsilon \to 0^+$;
4. a subsequence of `mftApprox uLeft (tSeq eps) (Γ eps)` converges pointwise a.e. on $[0, T]$ to a
   $BV$-weak* solution of `isentropicConservationLaw P`
   (`mftApprox_subsequence_bvWeakStarSolution`). -/
theorem residual_uniform_convergence_rate (P : IsentropicPressureLaw)
    {T : ℝ} (hT : 0 < T) (uLeft : EuclideanSpace ℝ (Fin 2))
    (u₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (tSeq : ℝ → ℕ → ℝ) (htSeq_mft : ∀ eps > 0, IsMFTTimeSequence (tSeq eps))
    (htSeq_strict : ∀ eps > 0, StrictMono (tSeq eps))
    (Γ : ℝ → ℕ → WaveSequence 2)
    (GlimmPot : ℝ → WaveSequence 2 → ℝ) {G₀ : ℝ}
    (hpot : ∀ eps > 0, IsDecreasingGlimmPotential (GlimmPot eps) (Γ eps) G₀)
    (μ_w εr κ : ℝ → ℝ) (hμ : ∀ eps > 0, 0 < μ_w eps) (hεr : ∀ eps > 0, 0 < εr eps)
    (hκ : ∀ eps > 0, 0 < κ eps)
    {c_min Λ : ℝ} (hc_min : 0 < c_min) (hΛ : c_min ≤ Λ)
    (hstep_before : ∀ eps > 0, ∀ k : ℕ, tSeq eps (k + 1) < T →
      IsPSystemMFTStep (μ_w eps) (εr eps) (κ eps) (tSeq eps (k + 1)) (Γ eps k) (Γ eps (k + 1)))
    (hepisodes_before : ∀ eps > 0, ∀ K : ℕ, (∀ k < K, tSeq eps (k + 1) < T) →
      HasRarefactionSplitEpisodes (Γ eps) (tSeq eps) (μ_w eps) (εr eps) (κ eps) K)
    (hspd_psys : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      |((Γ eps i).waves j).speed| ≤ Λ ∧
      (((Γ eps i).waves j).family = 0 → ((Γ eps i).waves j).speed ≤ -c_min) ∧
      (((Γ eps i).waves j).family = 1 → c_min ≤ ((Γ eps i).waves j).speed))
    (hchain : ∀ eps > 0, ∀ i : ℕ, IsChainedWaveSequence uLeft (Γ eps i))
    (hmono : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      Monotone fun j : Fin (Γ eps i).count ↦ ((Γ eps i).waves j).pos s)
    (hjump_ae : ∀ eps > 0, ∀ i : ℕ,
      (fun x ↦ waveSeqRealization uLeft (Γ eps i) (tSeq eps (i + 1)) x) =ᵐ[volume]
        fun x ↦ waveSeqRealization uLeft (Γ eps (i + 1)) (tSeq eps (i + 1)) x)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKL : K ⊆ (isentropicConservationLaw P).domain)
    (hmemK : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Icc (tSeq eps i) (tSeq eps (i + 1)), ∀ x : ℝ,
      waveSeqRealization uLeft (Γ eps i) s x ∈ K)
    (hu₀K : ∀ x : ℝ, u₀ x ∈ K)
    (hu₀BV : BoundedVariationOn u₀ Set.univ)
    (hinit : ∀ M : ℝ, 0 < M →
      Tendsto (fun eps : ℝ ↦
        ∫ x in Icc (-M) M, ‖waveSeqRealization uLeft (Γ eps 0) 0 x - u₀ x‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0))
    {Cu CAinv : ℝ} (hCu0 : 0 ≤ Cu) (hCAinv0 : 0 ≤ CAinv)
    (hstep_lvl : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ‖((Γ eps i).waves j).rightLevel - ((Γ eps i).waves j).leftLevel‖ ≤
        Cu * |((Γ eps i).waves j).strength|)
    (hprecond : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ∃ A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
        (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =
          ((Γ eps i).waves j).precond ∧
        ‖(A.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ CAinv)
    {es Ks : ℝ} (hes : 0 < es) (hKs0 : 0 ≤ Ks)
    (hwave_res : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (Γ eps i).count,
      ‖((Γ eps i).waves j).vectorResidual (isentropicConservationLaw P)‖ ≤
        Ks * |((Γ eps i).waves j).strength| * eps ^ (2 * es)) :
    (∀ eps > 0, ∃ Imax : ℕ, T < tSeq eps (Imax + 1)) ∧
    (∀ eps > 0, ∀ i : ℕ, ∀ t : ℝ,
      ((Γ eps i).residual (isentropicConservationLaw P) t).variation.real Set.univ ≤
        G₀ * Ks * eps ^ (2 * es)) ∧
    Tendsto (fun eps : ℝ ↦ G₀ * Ks * eps ^ (2 * es)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∃ (epsSeq : ℕ → ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ k, 0 < epsSeq k) ∧ Tendsto epsSeq atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume,
        Tendsto (fun k ↦ mftApprox uLeft (tSeq (epsSeq k)) (Γ (epsSeq k)) t x)
          atTop (𝓝 (u t x))) ∧
      (∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ K) ∧
      IsBVWeakStarSolution (isentropicConservationLaw P).conserved
        (isentropicConservationLaw P).flux (Icc 0 T) u₀ u) := by
  have hG₀ : 0 ≤ G₀ := (Γ 1 0).variation_nonneg.trans ((hpot 1 zero_lt_one).variation_le 0)
  have hnonaccum : ∀ eps > 0, ∃ Imax : ℕ, T < tSeq eps (Imax + 1) := fun eps heps ↦ by
    have hpot_before : IsDecreasingGlimmPotentialBefore (GlimmPot eps) (Γ eps) (tSeq eps) T G₀ :=
      (isDecreasingGlimmPotentialBefore_def _ _ _ _ _).mpr
        ⟨fun k _ ↦ (hpot eps heps).1 k, fun k _ ↦ (hpot eps heps).2.1 k,
          fun k _ ↦ (hpot eps heps).2.2.1 k, fun _ ↦ (hpot eps heps).2.2.2⟩
    have hord_before : ∀ k : ℕ, tSeq eps (k + 1) < T →
        Monotone (fun j : Fin (Γ eps k).count ↦ ((Γ eps k).waves j).pos (tSeq eps k)) ∧
        Monotone (fun j : Fin (Γ eps k).count ↦ ((Γ eps k).waves j).pos (tSeq eps (k + 1))) :=
      fun k _ ↦ monotone_pos_endpoints_of_Ioo (Γ eps k)
        (htSeq_strict eps heps (Nat.lt_succ_self k)) (hmono eps heps k)
    obtain ⟨k, hk⟩ := no_finite_accumulation_of_interactions (htSeq_strict eps heps) hpot_before
      (hμ eps heps) (hεr eps heps) (hκ eps heps) hc_min hΛ (hstep_before eps heps)
      (hepisodes_before eps heps) hord_before (fun k _ j ↦ hspd_psys eps heps k j)
    exact ⟨k, hk.trans (htSeq_strict eps heps (Nat.lt_succ_self k))⟩
  have hres_bd : ∀ eps > 0, ∀ i : ℕ, ∀ t : ℝ,
      ((Γ eps i).residual (isentropicConservationLaw P) t).variation.real Set.univ ≤
        G₀ * Ks * eps ^ (2 * es) := fun eps heps i t ↦ by
    have hbase := waveSequence_residual_bound (isentropicConservationLaw P) (Γ eps i) id
      (fun j ↦ ((Γ eps i).waves j).speed) (eps := eps) (es := es) (Q := 0) (Ks := Ks)
      (Kpass := 0) (t := t) le_rfl hKs0 le_rfl (Real.rpow_nonneg heps.le _)
      (isCarrierAssignment_id eps _) (fun _ _ h _ ↦ h) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun b _ ↦ by simpa only [WaveFront.vectorResidual_apply] using hwave_res eps heps i b)
      (fun j hj ↦ absurd rfl hj) (fun _ _ ↦ rfl)
      (fun b hb ↦ absurd hb (not_isBalancedComposite_id 0 _ b))
    dsimp only at hbase
    rw [heavyPassengerWeight_eq_zero_of_no_composite 0
      (fun j ↦ ((Γ eps i).waves j).strength) (carrier := id) (fun _ ↦ rfl)] at hbase
    have hvar_init : (Γ eps i).variation ≤ (Γ eps 0).variation + GlimmPot eps (Γ eps 0) :=
      (hpot eps heps).variation_le_init i
    have hvar_G₀ : (Γ eps i).variation ≤ G₀ := hvar_init.trans (hpot eps heps).2.2.2
    have hcoeff : 0 ≤ Ks * eps ^ (2 * es) := mul_nonneg hKs0 (Real.rpow_nonneg heps.le _)
    calc ((Γ eps i).residual (isentropicConservationLaw P) t).variation.real Set.univ
        ≤ (Γ eps i).variation * (Ks * eps ^ (2 * es)) := by linarith
      _ ≤ G₀ * (Ks * eps ^ (2 * es)) := mul_le_mul_of_nonneg_right hvar_G₀ hcoeff
      _ = G₀ * Ks * eps ^ (2 * es) := by ring
  have hrate_lim : Tendsto (fun eps : ℝ ↦ G₀ * Ks * eps ^ (2 * es)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow : Tendsto (fun eps : ℝ ↦ eps ^ (2 * es)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (2 * es) = 0 := Real.zero_rpow (by linarith)
      simpa only [h0] using (Real.continuousAt_rpow_const (0 : ℝ) (2 * es)
        (Or.inr (by positivity))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  have hconv := mftApprox_subsequence_bvWeakStarSolution (isentropicConservationLaw P) hT uLeft u₀
    tSeq htSeq_mft hnonaccum Γ hchain hmono hjump_ae hK hKL hmemK hu₀K hu₀BV hinit hG₀
    (hc_min.le.trans hΛ) hCu0 hCAinv0 (fun eps heps i ↦ (hpot eps heps).variation_le i)
    (fun eps heps i j ↦ (hspd_psys eps heps i j).1) hstep_lvl hprecond hes hKs0 le_rfl
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ le_rfl) tendsto_const_nhds tendsto_const_nhds
    (fun _ _ _ j ↦ j) (fun eps _ i j ↦ ((Γ eps i).waves j).speed)
    (fun eps _ i ↦ isCarrierAssignment_id eps _) (fun _ _ _ _ _ h _ ↦ h)
    (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun eps heps i b _ ↦ by
      simpa only [WaveFront.vectorResidual_apply] using hwave_res eps heps i b)
    (fun _ _ _ j hj ↦ absurd rfl hj) (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ _ b hb ↦ absurd hb (not_isBalancedComposite_id 0 _ b))
    (fun _ _ _ ↦ by rw [heavyPassengerWeight_eq_zero_of_no_composite 0 _ (fun _ ↦ rfl)])
  exact ⟨hnonaccum, hres_bd, hrate_lim, hconv⟩

end PSystemConvergenceRate

/-! ### 2. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

section PSystemWitness

private noncomputable def isoWL : EuclideanSpace ℝ (Fin 2) := pairVec 4 (3 / 2)
private noncomputable def isoWM : EuclideanSpace ℝ (Fin 2) := pairVec 1 0
private noncomputable def isoWR : EuclideanSpace ℝ (Fin 2) := pairVec 4 (-3 / 2)
private noncomputable def isoWMN : EuclideanSpace ℝ (Fin 2) := pairVec 16 0

private noncomputable def isoShockStrength : ℝ := -(3 / 4 + Real.log 2)

private lemma isoShockStrength_abs : |isoShockStrength| = 3 / 4 + Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [isoShockStrength, abs_neg, abs_of_pos (by linarith)]

private noncomputable def isoFront (fam : Fin 2) (wL wR : EuclideanSpace ℝ (Fin 2))
    (spd : ℝ) : WaveFront 2 where
  strength := isoShockStrength
  family := fam
  leftLevel := wL
  rightLevel := wR
  speed := spd
  width := 0
  widthRefTime := 1
  centerPos := 0
  centerTime := 1
  widthRate := 0
  nextInteractTime := ⊤
  precond := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private noncomputable def isoBeforeSeq : WaveSequence 2 where
  count := 2
  waves := ![isoFront 1 isoWL isoWM 2, isoFront 0 isoWM isoWR (-2)]

private noncomputable def isoAfterSeq : WaveSequence 2 where
  count := 2
  waves := ![isoFront 0 isoWL isoWMN (-8), isoFront 1 isoWMN isoWR 8]

private noncomputable def isoWaveSeqFamily : ℝ → ℕ → WaveSequence 2 :=
  fun _ i ↦ if i = 0 then isoBeforeSeq else isoAfterSeq

private noncomputable def isoQuadPotential (Γ : WaveSequence 2) : ℝ :=
  ∑ i : Fin Γ.count, ∑ j : Fin Γ.count,
    if i.val < j.val ∧ (Γ.waves i).family = 1 ∧ (Γ.waves j).family = 0 then
      |(Γ.waves i).strength| * |(Γ.waves j).strength|
    else 0

private lemma isoQuadPotential_nonneg (Γ : WaveSequence 2) : 0 ≤ isoQuadPotential Γ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity

private lemma isoQuadPotential_before :
    isoQuadPotential isoBeforeSeq = (3 / 4 + Real.log 2) ^ 2 := by
  change ∑ i : Fin 2, ∑ j : Fin 2,
      (if i.val < j.val ∧ (isoBeforeSeq.waves i).family = 1 ∧ (isoBeforeSeq.waves j).family = 0
        then |(isoBeforeSeq.waves i).strength| * |(isoBeforeSeq.waves j).strength| else 0) = _
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, isoBeforeSeq, Matrix.cons_val_zero,
    Matrix.cons_val_one, isoFront, isoShockStrength_abs]
  norm_num; ring

private lemma isoQuadPotential_after : isoQuadPotential isoAfterSeq = 0 := by
  change ∑ i : Fin 2, ∑ j : Fin 2,
      (if i.val < j.val ∧ (isoAfterSeq.waves i).family = 1 ∧ (isoAfterSeq.waves j).family = 0
        then |(isoAfterSeq.waves i).strength| * |(isoAfterSeq.waves j).strength| else 0) = 0
  simp [Fin.sum_univ_two, isoAfterSeq, isoFront]

private lemma isoVariation_before : isoBeforeSeq.variation = 2 * (3 / 4 + Real.log 2) := by
  rw [WaveSequence.variation_def]
  change ∑ j : Fin 2, |(isoBeforeSeq.waves j).strength| = _
  simp only [Fin.sum_univ_two, isoBeforeSeq, Matrix.cons_val_zero, Matrix.cons_val_one, isoFront,
    isoShockStrength_abs]
  ring

private lemma isoVariation_after : isoAfterSeq.variation = 2 * (3 / 4 + Real.log 2) := by
  rw [WaveSequence.variation_def]
  change ∑ j : Fin 2, |(isoAfterSeq.waves j).strength| = _
  simp only [Fin.sum_univ_two, isoAfterSeq, Matrix.cons_val_zero, Matrix.cons_val_one, isoFront,
    isoShockStrength_abs]
  ring

private lemma isoShock_vectorResidual_zero {fam : Fin 2} {wL wR : EuclideanSpace ℝ (Fin 2)}
    {spd : ℝ}
    (h0 : wR 1 - wL 1 - spd * (-(wR 0)⁻¹ - -(wL 0)⁻¹) = 0)
    (h1 : wR 0 - wL 0 - spd * (wR 1 - wL 1) = 0) :
    (isoFront fam wL wR spd).vectorResidual (isentropicConservationLaw isothermalPressureLaw) =
      0 := by
  rw [WaveFront.vectorResidual_apply, jumpResidualVec_def]
  change (isentropicConservationLaw isothermalPressureLaw).flux wR -
      (isentropicConservationLaw isothermalPressureLaw).flux wL -
      spd • ((isentropicConservationLaw isothermalPressureLaw).conserved wR -
        (isentropicConservationLaw isothermalPressureLaw).conserved wL) = 0
  ext i; fin_cases i
  · simpa [flux_isentropicConservationLaw, conserved_isentropicConservationLaw,
      specVol_isothermalPressureLaw] using h0
  · simpa [flux_isentropicConservationLaw, conserved_isentropicConservationLaw,
      specVol_isothermalPressureLaw] using h1

private lemma isoBox_compact :
    IsCompact {w : EuclideanSpace ℝ (Fin 2) |
      w 0 ∈ Icc (1 : ℝ) 16 ∧ w 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2)} := by
  have hcl : IsClosed {w : EuclideanSpace ℝ (Fin 2) |
      w 0 ∈ Icc (1 : ℝ) 16 ∧ w 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2)} :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hbd : Bornology.IsBounded {w : EuclideanSpace ℝ (Fin 2) |
      w 0 ∈ Icc (1 : ℝ) 16 ∧ w 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2)} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨18, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h0 : w 0 ^ 2 ≤ 16 ^ 2 := by nlinarith [hw.1.1, hw.1.2]
    have h1 : w 1 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by nlinarith [hw.2.1, hw.2.2]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

private lemma isoTwoWave_mem_box {w₀ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {ξ₀ ξ₁ x : ℝ}
    (hξ : ξ₀ ≤ ξ₁)
    (hw₀ : w₀ 0 ∈ Icc (1 : ℝ) 16 ∧ w₀ 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2))
    (hw₁ : w₁ 0 ∈ Icc (1 : ℝ) 16 ∧ w₁ 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2))
    (hw₂ : w₂ 0 ∈ Icc (1 : ℝ) 16 ∧ w₂ 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2)) :
    let v := w₀ + heavisideMidpoint (x - ξ₀) • (w₁ - w₀) +
      heavisideMidpoint (x - ξ₁) • (w₂ - w₁)
    v 0 ∈ Icc (1 : ℝ) 16 ∧ v 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2) := by
  intro v
  set h₀ := heavisideMidpoint (x - ξ₀)
  set h₁ := heavisideMidpoint (x - ξ₁)
  have hh_le : h₁ ≤ h₀ := monotone_heavisideMidpoint (by linarith)
  have hh₁_nn : 0 ≤ h₁ := by
    rcases lt_trichotomy (x - ξ₁) 0 with h | h | h
    · simp [h₁, heavisideMidpoint_of_neg h]
    · norm_num [h₁, h, heavisideMidpoint_zero]
    · simp [h₁, heavisideMidpoint_of_pos h]
  have hh₀_le : h₀ ≤ 1 := by
    rcases lt_trichotomy (x - ξ₀) 0 with h | h | h
    · simp [h₀, heavisideMidpoint_of_neg h]
    · norm_num [h₀, h, heavisideMidpoint_zero]
    · simp [h₀, heavisideMidpoint_of_pos h]
  have hv0 : v 0 = (1 - h₀) * w₀ 0 + (h₀ - h₁) * w₁ 0 + h₁ * w₂ 0 := by
    simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hv1 : v 1 = (1 - h₀) * w₀ 1 + (h₀ - h₁) * w₁ 1 + h₁ * w₂ 1 := by
    simp only [v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  rw [hv0, hv1]
  exact ⟨⟨by nlinarith [hw₀.1.1, hw₁.1.1, hw₂.1.1], by nlinarith [hw₀.1.2, hw₁.1.2, hw₂.1.2]⟩,
    ⟨by nlinarith [hw₀.2.1, hw₁.2.1, hw₂.2.1], by nlinarith [hw₀.2.2, hw₁.2.2, hw₂.2.2]⟩⟩

private lemma nat_eq_zero_of_succ_cast_lt {k : ℕ} (hk : ((k + 1 : ℕ) : ℝ) < (3 / 2 : ℝ)) :
    k = 0 := by
  by_contra hne
  have h2 : (2 : ℕ) ≤ k + 1 := by omega
  have h2r : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

private lemma isoBefore_spd (j : Fin isoBeforeSeq.count) :
    |(isoBeforeSeq.waves j).speed| ≤ 8 ∧
    ((isoBeforeSeq.waves j).family = 0 → (isoBeforeSeq.waves j).speed ≤ -2) ∧
    ((isoBeforeSeq.waves j).family = 1 → 2 ≤ (isoBeforeSeq.waves j).speed) := by
  rcases j with ⟨jv, hjv⟩; change jv < 2 at hjv
  interval_cases jv <;> simp [isoBeforeSeq, isoFront] <;> norm_num

private lemma isoAfter_spd (j : Fin isoAfterSeq.count) :
    |(isoAfterSeq.waves j).speed| ≤ 8 ∧
    ((isoAfterSeq.waves j).family = 0 → (isoAfterSeq.waves j).speed ≤ -2) ∧
    ((isoAfterSeq.waves j).family = 1 → 2 ≤ (isoAfterSeq.waves j).speed) := by
  rcases j with ⟨jv, hjv⟩; change jv < 2 at hjv
  interval_cases jv <;> simp [isoAfterSeq, isoFront] <;> norm_num

private lemma isoBefore_mono {s : ℝ} (hs : s ≤ 1) :
    Monotone fun j : Fin isoBeforeSeq.count ↦ (isoBeforeSeq.waves j).pos s := by
  intro j₁ j₂ hj
  rcases j₁ with ⟨a, ha⟩; rcases j₂ with ⟨b, hb⟩
  change a < 2 at ha; change b < 2 at hb; change a ≤ b at hj
  interval_cases a <;> interval_cases b <;>
    simp [isoBeforeSeq, isoFront, WaveFront.pos_apply] at hj ⊢
  linarith

private lemma isoAfter_mono {s : ℝ} (hs : 1 ≤ s) :
    Monotone fun j : Fin isoAfterSeq.count ↦ (isoAfterSeq.waves j).pos s := by
  intro j₁ j₂ hj
  rcases j₁ with ⟨a, ha⟩; rcases j₂ with ⟨b, hb⟩
  change a < 2 at ha; change b < 2 at hb; change a ≤ b at hj
  interval_cases a <;> interval_cases b <;>
    simp [isoAfterSeq, isoFront, WaveFront.pos_apply] at hj ⊢
  linarith

private lemma norm_pairVec_sub (a b c d : ℝ) :
    ‖pairVec a b - pairVec c d‖ = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  have heq : pairVec a b - pairVec c d = pairVec (a - c) (b - d) := by
    ext r; fin_cases r <;> simp
  rw [heq, norm_pairVec]

private lemma isoBefore_step_lvl (j : Fin isoBeforeSeq.count) :
    ‖(isoBeforeSeq.waves j).rightLevel - (isoBeforeSeq.waves j).leftLevel‖ ≤
      20 * |(isoBeforeSeq.waves j).strength| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases j with ⟨jv, hjv⟩; change jv < 2 at hjv
  interval_cases jv
  · change ‖isoWM - isoWL‖ ≤ 20 * |isoShockStrength|
    rw [isoWM, isoWL, norm_pairVec_sub, isoShockStrength_abs]
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans (by linarith : (4 : ℝ) ≤ _)
  · change ‖isoWR - isoWM‖ ≤ 20 * |isoShockStrength|
    rw [isoWR, isoWM, norm_pairVec_sub, isoShockStrength_abs]
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans (by linarith : (4 : ℝ) ≤ _)

private lemma isoAfter_step_lvl (j : Fin isoAfterSeq.count) :
    ‖(isoAfterSeq.waves j).rightLevel - (isoAfterSeq.waves j).leftLevel‖ ≤
      20 * |(isoAfterSeq.waves j).strength| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases j with ⟨jv, hjv⟩; change jv < 2 at hjv
  interval_cases jv
  · change ‖isoWMN - isoWL‖ ≤ 20 * |isoShockStrength|
    rw [isoWMN, isoWL, norm_pairVec_sub, isoShockStrength_abs]
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans (by linarith : (13 : ℝ) ≤ _)
  · change ‖isoWR - isoWMN‖ ≤ 20 * |isoShockStrength|
    rw [isoWR, isoWMN, norm_pairVec_sub, isoShockStrength_abs]
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans (by linarith : (13 : ℝ) ≤ _)

/-- **Unconditional non-degenerate joint-hypothesis witness** for
`residual_uniform_convergence_rate`: on the isothermal gas pressure law `isothermalPressureLaw`
($v(p) = 1/p$, $c(p) = p$), two exact opposite-family Lax shocks connecting
$(4, 3/2) \to (1, 0) \to (4, -3/2)$ at speeds $\pm 2$ cross at $(x, t) = (0, 1)$ inside $[0, 3/2]$
into outgoing Lax shocks $(4, 3/2) \to (16, 0) \to (4, -3/2)$ at speeds $\pm 8$, with non-constant
initial data `u₀`, strictly decreasing quadratic Glimm potential, exact zero Rankine–Hugoniot jump
residuals, and all four conclusions of `residual_uniform_convergence_rate` holding unconditionally
under standard Lean axioms. -/
theorem psystem_mft_convergence_rate_witness :
    let P := isothermalPressureLaw
    ∃ (uLeft : EuclideanSpace ℝ (Fin 2)) (u₀ : ℝ → EuclideanSpace ℝ (Fin 2))
      (tSeq : ℝ → ℕ → ℝ) (Γ : ℝ → ℕ → WaveSequence 2)
      (GlimmPot : ℝ → WaveSequence 2 → ℝ) (K : Set (EuclideanSpace ℝ (Fin 2))) (G₀ : ℝ),
      0 < G₀ ∧ IsCompact K ∧ K ⊆ (isentropicConservationLaw P).domain ∧
      u₀ (-3) ≠ u₀ 0 ∧
      IsTwoInTwoOutStep 1 (Γ 1 0) (Γ 1 1) ∧
      0 < GlimmPot 1 (Γ 1 0) ∧ GlimmPot 1 (Γ 1 1) = 0 ∧
      (∀ eps > 0, ∃ Imax : ℕ, (3 / 2 : ℝ) < tSeq eps (Imax + 1)) ∧
      (∀ eps > 0, ∀ i : ℕ, ∀ t : ℝ,
        ((Γ eps i).residual (isentropicConservationLaw P) t).variation.real Set.univ ≤
          G₀ * 1 * eps ^ (2 * (1 : ℝ))) ∧
      Tendsto (fun eps : ℝ ↦ G₀ * 1 * eps ^ (2 * (1 : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∃ (epsSeq : ℕ → ℝ) (u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)),
        (∀ k, 0 < epsSeq k) ∧ Tendsto epsSeq atTop (𝓝[>] (0 : ℝ)) ∧
        (∀ t ∈ Icc (0 : ℝ) (3 / 2), ∀ᵐ x ∂volume,
          Tendsto (fun k ↦ mftApprox uLeft (tSeq (epsSeq k)) (Γ (epsSeq k)) t x)
            atTop (𝓝 (u t x))) ∧
        (∀ t ∈ Icc (0 : ℝ) (3 / 2), ∀ x : ℝ, u t x ∈ K) ∧
        IsBVWeakStarSolution (isentropicConservationLaw P).conserved
          (isentropicConservationLaw P).flux (Icc (0 : ℝ) (3 / 2)) u₀ u) := by
  dsimp only
  let P := isothermalPressureLaw
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {w | w 0 ∈ Icc (1 : ℝ) 16 ∧ w 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2)}
  let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) := waveSeqRealization isoWL isoBeforeSeq 0
  let tSeq : ℝ → ℕ → ℝ := fun _ k ↦ (k : ℝ)
  let G₀ : ℝ := 2 * (3 / 4 + Real.log 2) + (3 / 4 + Real.log 2) ^ 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2in2 : IsTwoInTwoOutStep 1 isoBeforeSeq isoAfterSeq :=
    (isTwoInTwoOutStep_def 1 isoBeforeSeq isoAfterSeq).mpr
      ⟨rfl, 0, by change 0 + 1 < 2; omega, 0,
        fun ℓ hℓ h0 h1 ↦ by change ℓ < 2 at hℓ; omega,
        by simp [isoBeforeSeq, isoFront, WaveFront.pos_apply],
        by simp [isoBeforeSeq, isoFront, WaveFront.pos_apply],
        rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpot : ∀ eps > 0,
      IsDecreasingGlimmPotential isoQuadPotential (isoWaveSeqFamily eps) G₀ := fun _ _ ↦ by
    refine ⟨fun k ↦ isoQuadPotential_nonneg _, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
    · cases k with
      | zero =>
        simp only [isoWaveSeqFamily, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          isoQuadPotential_after, isoQuadPotential_before]
        positivity
      | succ k => simp [isoWaveSeqFamily]
    · cases k with
      | zero =>
        simp only [isoWaveSeqFamily, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          isoVariation_after, isoVariation_before, isoQuadPotential_after, isoQuadPotential_before]
        nlinarith
      | succ k => simp [isoWaveSeqFamily]
    · simp only [isoWaveSeqFamily, ↓reduceIte, isoVariation_before, isoQuadPotential_before]
      exact le_rfl
  have hstep_before : ∀ eps > 0, ∀ k : ℕ, tSeq eps (k + 1) < (3 / 2 : ℝ) →
      IsPSystemMFTStep 1 1 1 (tSeq eps (k + 1)) (isoWaveSeqFamily eps k)
        (isoWaveSeqFamily eps (k + 1)) := fun _ _ k hk ↦ by
    have hk0 : k = 0 := nat_eq_zero_of_succ_cast_lt hk
    subst hk0
    simpa [isoWaveSeqFamily, tSeq] using IsPSystemMFTStep.of_twoInTwoOut (μ_w := 1) (εr := 1)
      (κ := 1) h2in2
  have hepisodes_before : ∀ eps > 0, ∀ K_n : ℕ, (∀ k < K_n, tSeq eps (k + 1) < (3 / 2 : ℝ)) →
      HasRarefactionSplitEpisodes (isoWaveSeqFamily eps) (tSeq eps) 1 1 1 K_n :=
    fun _ _ K_n hK_n ↦ HasRarefactionSplitEpisodes.of_nonSplitting fun k hk ↦ by
      have hk0 : k = 0 := nat_eq_zero_of_succ_cast_lt (hK_n k hk)
      subst hk0
      exact Or.inr (by simpa [isoWaveSeqFamily, tSeq] using h2in2)
  have hspd_psys : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (isoWaveSeqFamily eps i).count,
      |((isoWaveSeqFamily eps i).waves j).speed| ≤ 8 ∧
      (((isoWaveSeqFamily eps i).waves j).family = 0 →
        ((isoWaveSeqFamily eps i).waves j).speed ≤ -2) ∧
      (((isoWaveSeqFamily eps i).waves j).family = 1 →
        2 ≤ ((isoWaveSeqFamily eps i).waves j).speed) := fun _ _ i j ↦ by
    cases i with
    | zero => exact isoBefore_spd j
    | succ i => exact isoAfter_spd j
  have hchain : ∀ eps > 0, ∀ i : ℕ, IsChainedWaveSequence isoWL (isoWaveSeqFamily eps i) := by
    intro _ _ i; cases i with
    | zero =>
      refine (isChainedWaveSequence_def isoWL isoBeforeSeq).mpr ⟨fun _ ↦ rfl, fun j hj ↦ ?_⟩
      rcases j with ⟨jv, hjv⟩; change jv + 1 < 2 at hj
      have hj0 : jv = 0 := by omega
      subst hj0; rfl
    | succ i =>
      refine (isChainedWaveSequence_def isoWL isoAfterSeq).mpr ⟨fun _ ↦ rfl, fun j hj ↦ ?_⟩
      rcases j with ⟨jv, hjv⟩; change jv + 1 < 2 at hj
      have hj0 : jv = 0 := by omega
      subst hj0; rfl
  have hmono : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Ioo (tSeq eps i) (tSeq eps (i + 1)),
      Monotone fun j : Fin (isoWaveSeqFamily eps i).count ↦
        ((isoWaveSeqFamily eps i).waves j).pos s := fun _ _ i s hs ↦ by
    cases i with
    | zero => exact isoBefore_mono (by simpa [tSeq] using hs.2.le)
    | succ i =>
      have hs1 : (1 : ℝ) ≤ s := by
        have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
        linarith [hs.1]
      exact isoAfter_mono hs1
  have hjump_ae : ∀ eps > 0, ∀ i : ℕ,
      (fun x ↦ waveSeqRealization isoWL (isoWaveSeqFamily eps i) (tSeq eps (i + 1)) x) =ᵐ[volume]
        fun x ↦ waveSeqRealization isoWL (isoWaveSeqFamily eps (i + 1)) (tSeq eps (i + 1)) x := by
    intro eps heps i; cases i with
    | zero =>
      simp only [isoWaveSeqFamily, ↓reduceIte, zero_add, one_ne_zero, tSeq, Nat.cast_one]
      have hlast_eq : waveSeqLevels isoWL isoBeforeSeq (Fin.last isoBeforeSeq.count) =
          waveSeqLevels isoWL isoAfterSeq (Fin.last isoAfterSeq.count) := by
        have h1 : Fin.last isoBeforeSeq.count = (⟨1, by decide⟩ : Fin isoBeforeSeq.count).succ :=
          rfl
        have h2 : Fin.last isoAfterSeq.count = (⟨1, by decide⟩ : Fin isoAfterSeq.count).succ := rfl
        rw [h1, h2, waveSeqLevels_succ, waveSeqLevels_succ]; rfl
      refine waveSeqRealization_ae_eq_of_point_riemann_step isoWL isoBeforeSeq isoAfterSeq
        (hchain eps heps 0) (hchain eps heps 1) hlast_eq 1 0 ?_ ?_
      · intro j; rcases j with ⟨jv, hjv⟩; change jv < 2 at hjv
        interval_cases jv <;> simp [isoBeforeSeq, isoFront, WaveFront.pos_apply]
      · intro j; rcases j with ⟨jv, hjv⟩; change jv < 2 at hjv
        interval_cases jv <;> simp [isoAfterSeq, isoFront, WaveFront.pos_apply]
    | succ i =>
      simp only [isoWaveSeqFamily, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact EventuallyEq.rfl
  have hmemK_states : (isoWL 0 ∈ Icc (1 : ℝ) 16 ∧ isoWL 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2)) ∧
      (isoWM 0 ∈ Icc (1 : ℝ) 16 ∧ isoWM 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2)) ∧
      (isoWR 0 ∈ Icc (1 : ℝ) 16 ∧ isoWR 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2)) ∧
      (isoWMN 0 ∈ Icc (1 : ℝ) 16 ∧ isoWMN 1 ∈ Icc (-3 / 2 : ℝ) (3 / 2)) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [isoWL, isoWM, isoWR, isoWMN] <;> norm_num
  have hmemK : ∀ eps > 0, ∀ i : ℕ, ∀ s ∈ Icc (tSeq eps i) (tSeq eps (i + 1)), ∀ x : ℝ,
      waveSeqRealization isoWL (isoWaveSeqFamily eps i) s x ∈ K := fun _ _ i s hs x ↦ by
    cases i with
    | zero =>
      simp only [isoWaveSeqFamily, ↓reduceIte]
      rw [waveSeqRealization_def]
      change isoWL + ∑ j : Fin 2,
          heavisideMidpoint (x - (isoBeforeSeq.waves j).pos s) •
            ((isoBeforeSeq.waves j).rightLevel - (isoBeforeSeq.waves j).leftLevel) ∈ K
      simp only [Fin.sum_univ_two, isoBeforeSeq, Matrix.cons_val_zero, Matrix.cons_val_one,
        isoFront, WaveFront.pos_apply, ← add_assoc]
      have hs1 : s ≤ 1 := by simpa [tSeq] using hs.2
      exact isoTwoWave_mem_box (by linarith) hmemK_states.1 hmemK_states.2.1 hmemK_states.2.2.1
    | succ i =>
      simp only [isoWaveSeqFamily, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [waveSeqRealization_def]
      change isoWL + ∑ j : Fin 2,
          heavisideMidpoint (x - (isoAfterSeq.waves j).pos s) •
            ((isoAfterSeq.waves j).rightLevel - (isoAfterSeq.waves j).leftLevel) ∈ K
      simp only [Fin.sum_univ_two, isoAfterSeq, Matrix.cons_val_zero, Matrix.cons_val_one,
        isoFront, WaveFront.pos_apply, ← add_assoc]
      have hs1 : (1 : ℝ) ≤ s := by
        have : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
        linarith [hs.1]
      exact isoTwoWave_mem_box (by linarith) hmemK_states.1 hmemK_states.2.2.2 hmemK_states.2.2.1
  have hstep_lvl : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (isoWaveSeqFamily eps i).count,
      ‖((isoWaveSeqFamily eps i).waves j).rightLevel -
        ((isoWaveSeqFamily eps i).waves j).leftLevel‖ ≤
        20 * |((isoWaveSeqFamily eps i).waves j).strength| := fun _ _ i j ↦ by
    cases i with
    | zero => exact isoBefore_step_lvl j
    | succ i => exact isoAfter_step_lvl j
  have hwave_res : ∀ eps > 0, ∀ i : ℕ, ∀ j : Fin (isoWaveSeqFamily eps i).count,
      ‖((isoWaveSeqFamily eps i).waves j).vectorResidual (isentropicConservationLaw P)‖ ≤
        1 * |((isoWaveSeqFamily eps i).waves j).strength| * eps ^ (2 * (1 : ℝ)) :=
    fun eps heps i j ↦ by
      have hzero :
          ((isoWaveSeqFamily eps i).waves j).vectorResidual (isentropicConservationLaw P) = 0 := by
        cases i with
        | zero =>
          rcases j with ⟨jv, hjv⟩; change jv < 2 at hjv
          interval_cases jv
          · exact isoShock_vectorResidual_zero (by simp [isoWL, isoWM]; norm_num)
              (by simp [isoWL, isoWM]; norm_num)
          · exact isoShock_vectorResidual_zero (by simp [isoWM, isoWR]; norm_num)
              (by simp [isoWM, isoWR]; norm_num)
        | succ i =>
          rcases j with ⟨jv, hjv⟩; change jv < 2 at hjv
          interval_cases jv
          · exact isoShock_vectorResidual_zero (by simp [isoWL, isoWMN]; norm_num)
              (by simp [isoWL, isoWMN]; norm_num)
          · exact isoShock_vectorResidual_zero (by simp [isoWMN, isoWR]; norm_num)
              (by simp [isoWMN, isoWR]; norm_num)
      rw [hzero, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (abs_nonneg _)) (Real.rpow_nonneg heps.le _)
  have hKL : K ⊆ (isentropicConservationLaw P).domain := fun w hw ↦ by
    rw [domain_isentropicConservationLaw]; exact lt_of_lt_of_le zero_lt_one hw.1.1
  have hmain := residual_uniform_convergence_rate P (T := 3 / 2) (by norm_num) isoWL u₀ tSeq
    (fun _ _ ↦ (isMFTTimeSequence_def _).mpr
      ⟨by simp [tSeq], by simp [tSeq], fun _ _ h ↦ Nat.cast_le.mpr h⟩)
    (fun _ _ ↦ Nat.strictMono_cast) isoWaveSeqFamily (fun _ ↦ isoQuadPotential) hpot
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    (fun _ _ ↦ zero_lt_one) (c_min := 2) (Λ := 8) (by norm_num) (by norm_num) hstep_before
    hepisodes_before hspd_psys hchain hmono hjump_ae isoBox_compact hKL hmemK
    (fun x ↦ hmemK 1 zero_lt_one 0 0 ⟨by simp [tSeq], by simp [tSeq]⟩ x)
    (boundedVariationOn_waveSeqRealization isoWL isoBeforeSeq 0)
    (fun _ _ ↦ by
      simpa only [isoWaveSeqFamily, ↓reduceIte, u₀, sub_self, norm_zero, integral_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0)))
    (Cu := 20) (CAinv := 1) (by norm_num) zero_le_one hstep_lvl
    (fun _ _ i j ↦ ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), by
      cases i with
      | zero =>
        rcases j with ⟨jv, hjv⟩; change jv < 2 at hjv; interval_cases jv <;> rfl
      | succ i =>
        rcases j with ⟨jv, hjv⟩; change jv < 2 at hjv; interval_cases jv <;> rfl,
      ContinuousLinearMap.norm_id_le⟩)
    (es := 1) (Ks := 1) zero_lt_one zero_le_one hwave_res
  have hnonconst : u₀ (-3) ≠ u₀ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hneg : u₀ (-3) 0 = 4 := by
      simp only [u₀, waveSeqRealization_def]
      change (isoWL + ∑ j : Fin 2,
        heavisideMidpoint ((-3 : ℝ) - (isoBeforeSeq.waves j).pos 0) •
          ((isoBeforeSeq.waves j).rightLevel - (isoBeforeSeq.waves j).leftLevel)) 0 = 4
      simp only [Fin.sum_univ_two, isoBeforeSeq, Matrix.cons_val_zero, Matrix.cons_val_one,
        isoFront, WaveFront.pos_apply]
      rw [heavisideMidpoint_of_neg (by norm_num), heavisideMidpoint_of_neg (by norm_num)]
      simp [isoWL]
    have hzero : u₀ 0 0 = 1 := by
      simp only [u₀, waveSeqRealization_def]
      change (isoWL + ∑ j : Fin 2,
        heavisideMidpoint ((0 : ℝ) - (isoBeforeSeq.waves j).pos 0) •
          ((isoBeforeSeq.waves j).rightLevel - (isoBeforeSeq.waves j).leftLevel)) 0 = 1
      simp only [Fin.sum_univ_two, isoBeforeSeq, Matrix.cons_val_zero, Matrix.cons_val_one,
        isoFront, WaveFront.pos_apply]
      rw [heavisideMidpoint_of_pos (by norm_num), heavisideMidpoint_of_neg (by norm_num)]
      simp [isoWL, isoWM]
    linarith
  exact ⟨isoWL, u₀, tSeq, isoWaveSeqFamily, fun _ ↦ isoQuadPotential, K, G₀, by positivity,
    isoBox_compact, hKL, hnonconst, by simpa [isoWaveSeqFamily] using h2in2,
    by simpa [isoWaveSeqFamily, isoQuadPotential_before] using sq_pos_of_pos (by linarith),
    by simp [isoWaveSeqFamily, isoQuadPotential_after], hmain⟩

end PSystemWitness

end Papers.arxiv_2411_09086
