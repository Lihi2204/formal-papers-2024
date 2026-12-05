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

public import Papers.arxiv_2411_09086.Initialization
public import Papers.arxiv_2411_09086.BVPartition
public import Papers.arxiv_2411_09086.WaveBookkeeping
public import Papers.arxiv_2411_09086.WaveSpeed
public import Papers.arxiv_2411_09086.JumpResidual

import all Papers.arxiv_2411_09086.DiscretizedRiemann
import all Papers.arxiv_2411_09086.Initialization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Initialization Consistency, Compact Eigenframe Bounds, and Interaction Horizon

Compact eigenvector/wave-chord/least-squares speed bounds, wave-sequence consistency at $t = 0$,
and positive first-interaction horizon for the front-tracking initial discretization from Manas
Bhatnagar and Robin Young, *Weak\* solutions III: A convergent front tracking scheme*
(`arXiv:2411.09086`), formalized on `EuclideanSpace ℝ (Fin N)` under standard Lean axioms.

## Main declarations

* Compact eigenframe and least-squares speed bounds: `compact_eigenvec_bounds`,
  `norm_simpleCurve_sub_le`, `norm_simpleCurve_sub_ge`, `initLsqSpeeds_mem_Ioo`.
* Consistency and interaction-free horizon: `initWaveSeq_consistent`,
  `exists_firstInteractTime_pos`, `initWaveSeq_firstInteractTime_pos`.

## Source correspondence

* Initial wave-sequence consistency and positive first-interaction time (`\eqref{u0h}`):
  `compact_eigenvec_bounds`, `norm_simpleCurve_sub_le`,
  `norm_simpleCurve_sub_ge`, `initLsqSpeeds_mem_Ioo`, `initWaveSeq_consistent`,
  `exists_firstInteractTime_pos`, `initWaveSeq_firstInteractTime_pos`.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Compact Eigenframe, Wave-Chord, and Least-Squares Speed Bounds -/

section CompactBounds

private lemma compact_lipschitz_of_contDiffOn {N : ℕ} {E' : Type*} [NormedAddCommGroup E']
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

/-- Uniform lower/upper eigenvector norms, uniform linear-independence coercivity, and Lipschitz
constants for the right eigenvector fields on any compact subset of `L.domain`. -/
theorem compact_eigenvec_bounds {N : ℕ} (L : ConservationLaw N)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hKU : K ⊆ L.domain) :
    ∃ (cr Mr cEig Lr : ℝ), 0 < cr ∧ 0 ≤ Mr ∧ 0 < cEig ∧ 0 ≤ Lr ∧
      (∀ k : Fin N, ∀ u ∈ K, cr ≤ ‖L.eigenvec k u‖ ∧ ‖L.eigenvec k u‖ ≤ Mr) ∧
      (∀ u ∈ K, ∀ c : Fin N → ℝ,
        cEig * ∑ k : Fin N, |c k| ≤ ‖∑ k : Fin N, c k • L.eigenvec k u‖) ∧
      (∀ k : Fin N, ∀ u ∈ K, ∀ v ∈ K, ‖L.eigenvec k u - L.eigenvec k v‖ ≤ Lr * ‖u - v‖) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, 0, 1, 0, zero_lt_one, le_rfl, zero_lt_one, le_rfl,
      fun k ↦ Fin.elim0 k, fun _ _ _ ↦ by simp, fun k ↦ Fin.elim0 k⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, 0, 1, 0, zero_lt_one, le_rfl, zero_lt_one, le_rfl,
      fun _ _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun _ _ h ↦ False.elim h⟩
  let S1 : Set (Fin N → ℝ) := {c : Fin N → ℝ | ∑ k : Fin N, |c k| = 1}
  have hS1_cpt : IsCompact S1 :=
    (isCompact_closedBall (0 : Fin N → ℝ) 1).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun c hc ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        exact fun k ↦ (Real.norm_eq_abs _).trans_le
          ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans_eq hc)
  let k0 : Fin N := ⟨0, hN⟩
  have hS1_ne : S1.Nonempty := ⟨Pi.single k0 1, by
    simp only [S1, mem_ofPred_eq]
    rw [Finset.sum_eq_single k0 (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ k0) h)]
    simp⟩
  let Φ : EuclideanSpace ℝ (Fin N) × (Fin N → ℝ) → ℝ :=
    fun p ↦ ‖∑ k : Fin N, p.2 k • L.eigenvec k p.1‖
  have hΦ_cont : ContinuousOn Φ (K ×ˢ S1) := by
    refine ContinuousOn.norm ?_
    induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
    | empty => simp [continuousOn_const]
    | cons a s _ ih =>
      simp_rw [Finset.sum_cons]
      exact (((continuous_apply a).continuousOn.comp continuousOn_snd
        (fun _ _ ↦ mem_univ _)).smul ((L.contDiffOn_eigenvec a).continuousOn.comp
          (continuousOn_fst (s := K ×ˢ S1)) (fun _ hp ↦ hKU hp.1))).add ih
  obtain ⟨⟨u0, c0⟩, huc0, hmin⟩ := (hK.prod hS1_cpt).exists_isMinOn (hKne.prod hS1_ne) hΦ_cont
  let cEig := Φ (u0, c0)
  have hcEig_pos : 0 < cEig := by
    refine norm_pos_iff.mpr fun hzero ↦ ?_
    have hc_zero := (linearIndependent_iff.mp (L.linearIndependent_eigenvec (hKU huc0.1)))
      (Finsupp.equivFunOnFinite.symm c0)
      (by simpa [Φ, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hzero)
    have hsum0 : ∑ k : Fin N, |c0 k| = 0 := Finset.sum_eq_zero fun k _ ↦ by
      have hk := DFunLike.congr_fun hc_zero k
      rw [Finsupp.equivFunOnFinite_symm_apply_apply] at hk; simp [hk]
    linarith [show ∑ k : Fin N, |c0 k| = 1 from huc0.2]
  have hcoerc : ∀ u ∈ K, ∀ c : Fin N → ℝ,
      cEig * ∑ k : Fin N, |c k| ≤ ‖∑ k : Fin N, c k • L.eigenvec k u‖ := by
    intro u hu c
    by_cases hsum : ∑ k : Fin N, |c k| = 0
    · simp [hsum]
    · have hsum_pos : 0 < ∑ k : Fin N, |c k| :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm hsum)
      let s := ∑ k : Fin N, |c k|
      have hc'_mem : (fun k ↦ c k / s) ∈ S1 := by
        simp only [S1, mem_ofPred_eq, abs_div, abs_of_pos (show 0 < s from hsum_pos),
          ← Finset.sum_div]
        exact div_self hsum_pos.ne'
      have hΦ_eq : Φ (u, fun k ↦ c k / s) = ‖∑ k : Fin N, c k • L.eigenvec k u‖ / s := by
        dsimp only [Φ]; simp_rw [div_eq_inv_mul, mul_smul]
        rw [← Finset.smul_sum, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsum_pos,
          inv_mul_eq_div]
      exact (le_div_iff₀ hsum_pos).mp (hΦ_eq ▸ hmin ⟨hu, hc'_mem⟩)
  have hMr_ex : ∀ k : Fin N, ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ K, ‖L.eigenvec k u‖ ≤ M := fun k ↦ by
    obtain ⟨uM, _, hmax⟩ :=
      hK.exists_isMaxOn hKne (((L.contDiffOn_eigenvec k).continuousOn.mono hKU).norm)
    exact ⟨‖L.eigenvec k uM‖, norm_nonneg _, fun u hu ↦ hmax hu⟩
  choose Mr_k hMr_k0 hMr_k using hMr_ex
  choose Lr_k hLr_k0 hLr_k using fun k : Fin N ↦
    compact_lipschitz_of_contDiffOn L.isOpen_domain hK hKU (L.contDiffOn_eigenvec k)
  let Mr := Finset.univ.sup' ⟨k0, Finset.mem_univ k0⟩ Mr_k
  let Lr := Finset.univ.sup' ⟨k0, Finset.mem_univ k0⟩ Lr_k
  refine ⟨cEig, Mr, cEig, Lr, hcEig_pos,
    (hMr_k0 k0).trans (Finset.le_sup' Mr_k (Finset.mem_univ k0)),
    hcEig_pos, (hLr_k0 k0).trans (Finset.le_sup' Lr_k (Finset.mem_univ k0)),
    fun k u hu ↦ ⟨?_, (hMr_k k u hu).trans (Finset.le_sup' Mr_k (Finset.mem_univ k))⟩,
    hcoerc, fun k u hu v hv ↦ (hLr_k k u hu v hv).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' Lr_k (Finset.mem_univ k)) (norm_nonneg _))⟩
  have h1 := hcoerc u hu (Pi.single k (1 : ℝ))
  have hsum1 : ∑ j : Fin N, |Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) j| = 1 := by
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp
  have hvec1 : ∑ j : Fin N, Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) j • L.eigenvec j u =
      L.eigenvec k u := by
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp
  rwa [hsum1, mul_one, hvec1] at h1

/-- Upper chord bound `‖W_k(u_L, ζ) - u_L‖ ≤ Mr * |ζ|` along a simple wave in a compact set. -/
theorem norm_simpleCurve_sub_le {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζ : ℝ}
    (hζ : ζ ∈ W.simpleDomain k uL) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ s ∈ uIcc 0 ζ, W.simpleCurve k uL s ∈ S) {Mr : ℝ}
    (hMr : ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr) :
    ‖W.simpleCurve k uL ζ - uL‖ ≤ Mr * |ζ| := by
  have hsub : uIcc 0 ζ ⊆ W.simpleDomain k uL :=
    (W.ordConnected_simpleDomain k uL huL).uIcc_subset (W.zero_mem_simpleDomain k uL huL) hζ
  have hcont : ContinuousOn (fun s ↦ L.eigenvec k (W.simpleCurve k uL s)) (uIcc 0 ζ) :=
    (L.contDiffOn_eigenvec k).continuousOn.comp
      (fun s hs ↦ (W.hasDerivAt_simpleCurve k uL huL s (hsub hs)).continuousAt.continuousWithinAt)
      fun s hs ↦ W.simpleCurve_mem_domain k uL huL s (hsub hs)
  rw [W.simpleCurve_eq_add_integral k huL hζ, add_sub_cancel_left]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    fun s hs ↦ hMr _ (hS s (uIoc_subset_uIcc hs))).trans_eq (by rw [sub_zero])

/-- Lower chord bound `(cr / 2) * |ζ| ≤ ‖W_k(u_L, ζ) - u_L‖` for small simple waves. -/
theorem norm_simpleCurve_sub_ge {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζ : ℝ}
    (hζ : ζ ∈ W.simpleDomain k uL) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ s ∈ uIcc 0 ζ, W.simpleCurve k uL s ∈ S) {cr Mr Lr : ℝ}
    (hMr0 : 0 ≤ Mr) (hLr0 : 0 ≤ Lr) (hcr : cr ≤ ‖L.eigenvec k uL‖)
    (hMr : ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr)
    (hLr : ∀ u ∈ S, ∀ v ∈ S, ‖L.eigenvec k u - L.eigenvec k v‖ ≤ Lr * ‖u - v‖)
    (hsmall : 2 * Lr * Mr * |ζ| ≤ cr) :
    (cr / 2) * |ζ| ≤ ‖W.simpleCurve k uL ζ - uL‖ := by
  have hsub : uIcc 0 ζ ⊆ W.simpleDomain k uL :=
    (W.ordConnected_simpleDomain k uL huL).uIcc_subset (W.zero_mem_simpleDomain k uL huL) hζ
  have hrem_bd : ‖(W.simpleCurve k uL ζ - uL) - ζ • L.eigenvec k uL‖ ≤ Lr * Mr * |ζ| * |ζ| := by
    have hcont : ContinuousOn (fun s ↦ L.eigenvec k (W.simpleCurve k uL s)) (uIcc 0 ζ) :=
      (L.contDiffOn_eigenvec k).continuousOn.comp
        (fun s hs ↦ (W.hasDerivAt_simpleCurve k uL huL s (hsub hs)).continuousAt.continuousWithinAt)
        fun s hs ↦ W.simpleCurve_mem_domain k uL huL s (hsub hs)
    have hconst : ζ • L.eigenvec k uL = ∫ _ : ℝ in 0..ζ, L.eigenvec k uL := by
      simp only [intervalIntegral.integral_const, sub_zero]
    rw [W.simpleCurve_eq_add_integral k huL hζ, add_sub_cancel_left, hconst,
      ← intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := Lr * Mr * |ζ|)
      fun s hs ↦ ?_).trans_eq (by rw [sub_zero])
    have hs_mem := uIoc_subset_uIcc hs
    have hdiff := norm_simpleCurve_sub_le W huL (hsub hs_mem)
      (fun t ht ↦ hS t (ordConnected_uIcc.uIcc_subset left_mem_uIcc hs_mem ht)) hMr
    have hs_abs : |s| ≤ |ζ| := by
      rcases le_total 0 ζ with h0 | h0
      · rw [uIcc_of_le h0] at hs_mem; rw [abs_of_nonneg hs_mem.1, abs_of_nonneg h0]; exact hs_mem.2
      · rw [uIcc_of_ge h0] at hs_mem; rw [abs_of_nonpos hs_mem.2,
        abs_of_nonpos h0]; linarith [hs_mem.1]
    calc ‖L.eigenvec k (W.simpleCurve k uL s) - L.eigenvec k uL‖
        ≤ Lr * ‖W.simpleCurve k uL s - uL‖ :=
          hLr _ (hS s hs_mem) _ (by simpa [W.simpleCurve_zero k uL huL] using hS 0 left_mem_uIcc)
      _ ≤ Lr * (Mr * |s|) := mul_le_mul_of_nonneg_left hdiff hLr0
      _ ≤ Lr * (Mr * |ζ|) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_abs hMr0) hLr0
      _ = Lr * Mr * |ζ| := (mul_assoc _ _ _).symm
  have hlin : cr * |ζ| ≤ ‖ζ • L.eigenvec k uL‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      mul_comm cr]; exact mul_le_mul_of_nonneg_left hcr (abs_nonneg ζ)
  have htri : ‖ζ • L.eigenvec k uL‖ ≤ ‖W.simpleCurve k uL ζ - uL‖ +
      ‖(W.simpleCurve k uL ζ - uL) - ζ • L.eigenvec k uL‖ := by
    simpa [sub_sub_cancel] using norm_sub_le (W.simpleCurve k uL ζ - uL)
      ((W.simpleCurve k uL ζ - uL) - ζ • L.eigenvec k uL)
  have herr : Lr * Mr * |ζ| * |ζ| ≤ (cr / 2) * |ζ| := by
    calc Lr * Mr * |ζ| * |ζ| = (2 * Lr * Mr * |ζ|) / 2 * |ζ| := by ring
      _ ≤ (cr / 2) * |ζ| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

private lemma dgRSSubLevel_apply_local {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (w : Fin N → ℝ) (uL : EuclideanSpace ℝ (Fin N)) (ζ : Fin N → ℝ)
    (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (k : Fin N)
    (i : Fin (M k + 1)) :
    dgRSSubLevel W w uL ζ M subStrength k i =
      if i.val = 0 then grpChain W w uL ζ k.castSucc
      else if i.val = M k then grpChain W w uL ζ k.succ
      else W.simpleCurve k (grpChain W w uL ζ k.castSucc)
        (∑ j : Fin (M k), if j.val < i.val then subStrength k j else 0) := rfl

private lemma dgRSSubLevel_step_aux {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {w ζ : Fin N → ℝ}
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    {M : Fin N → ℕ} {subStrength : ∀ k : Fin N, Fin (M k) → ℝ} {k : Fin N}
    (hgnl : L.IsGenuinelyNonlinear k) (hpos : 0 < ζ k) (hM : 0 < M k)
    (hsum : ∑ r : Fin (M k), subStrength k r =
      ζ k) (hsub_pos : ∀ r : Fin (M k), 0 < subStrength k r)
    (hdom : ζ k ∈ W.simpleDomain k (grpChain W w uL ζ k.castSucc)) :
    let subL := dgRSSubLevel W w uL ζ M subStrength k
    (∀ r : Fin (M k + 1), subL r ∈ L.domain) ∧
    (∀ r : Fin (M k), subStrength k r ∈ W.simpleDomain k (subL r.castSucc) →
      subL r.succ = W.simpleCurve k (subL r.castSucc) (subStrength k r)) ∧
    subL 0 = grpChain W w uL ζ k.castSucc ∧
    subL (Fin.last (M k)) = grpChain W w uL ζ k.succ ∧
    StrictMono fun r : Fin (M k + 1) ↦ L.eigenval k (subL r) := by
  classical
  let u₁ := grpChain W w uL ζ k.castSucc
  have hu₁ : u₁ ∈ L.domain := grpChain_mem_domain W w huL hζ k.castSucc
  let M' : Fin N → ℕ := fun j ↦ if j = k then M k else 1
  have hMk : M' k = M k := by simp [M']
  let sub' : ∀ j : Fin N, Fin (M' j) → ℝ := fun j r ↦
    if hj : j = k then subStrength k (finCongr (hj ▸ hMk) r) else ζ j
  have hM' : ∀ j, 0 < M' j := fun j ↦ by by_cases hj : j = k <;> simp [M', hj, hM]
  have hsum' : ∀ j, ∑ r : Fin (M' j), sub' j r = ζ j := fun j ↦ by
    by_cases hj : j = k
    · subst hj
      exact (Fintype.sum_equiv (finCongr hMk) _ _ fun r ↦ by
        simp only [sub', ↓reduceDIte]).trans hsum
    · have hM'j : M' j = 1 := ite_eq_right hj
      calc ∑ r : Fin (M' j), sub' j r
          = ∑ r : Fin (M' j), ζ j := Finset.sum_congr rfl fun r _ ↦ dite_eq_right hj
        _ = ∑ _ : Fin 1, ζ j := Fintype.sum_equiv (finCongr hM'j) _ _ fun _ ↦ rfl
        _ = ζ j := Fin.sum_univ_one _
  have hsub'_cancel : ∀ r : Fin (M k), sub' k (finCongr hMk.symm r) = subStrength k r := fun r ↦ by
    simp only [sub', ↓reduceDIte]
    exact congrArg (subStrength k) (Fin.ext rfl)
  have hsubL_eq : ∀ r : Fin (M k + 1),
      dgRSSubLevel W w uL ζ M' sub' k (finCongr (congrArg (· + 1) hMk.symm) r) =
        dgRSSubLevel W w uL ζ M subStrength k r := fun r ↦ by
    rw [dgRSSubLevel_apply_local, dgRSSubLevel_apply_local]
    simp only [finCongr_apply, Fin.val_cast, hMk]
    split_ifs with h1 h2
    · rfl
    · rfl
    · congr 1
      exact Fintype.sum_equiv (finCongr hMk)
        (fun t : Fin (M' k) ↦ if t.val < r.val then sub' k t else 0)
        (fun t : Fin (M k) ↦ if t.val < r.val then subStrength k t else 0)
        fun t ↦ by simp only [sub', ↓reduceDIte, finCongr_apply, Fin.val_cast]
  refine ⟨fun r ↦ ?_, fun r hr ↦ ?_, dgRSSubLevel_zero W w uL ζ M subStrength k, ?_,
    fun a b hab ↦ ?_⟩
  · rw [← hsubL_eq r, dgRSSubLevel_eq_simpleCurve_sum W huL hζ hsum' hgnl hpos hdom]
    exact W.simpleCurve_mem_domain k _ hu₁ _
      ((W.ordConnected_simpleDomain k _ hu₁).out (W.zero_mem_simpleDomain k _ hu₁) hdom
        ⟨Finset.sum_nonneg fun j _ ↦ by
           split_ifs with hlt
           · simp only [sub', ↓reduceDIte]; exact (hsub_pos _).le
           · exact le_rfl,
         (Finset.sum_le_sum fun j _ ↦ by
           split_ifs with hlt
           · exact le_rfl
           · simp only [sub', ↓reduceDIte]; exact (hsub_pos _).le).trans_eq (hsum' k)⟩)
  · have hs0 := dgRSSubLevel_succ_eq_simpleCurve W huL hζ hsum' hgnl hpos hdom
      (fun j ↦ by simp only [sub', ↓reduceDIte]; exact (hsub_pos _).le)
      (finCongr hMk.symm r) (by
        have hcast : (finCongr hMk.symm r).castSucc =
            finCongr (congrArg (· + 1) hMk.symm) r.castSucc := Fin.ext rfl
        rw [hcast, hsubL_eq, hsub'_cancel]; exact hr)
    have hsucc : (finCongr hMk.symm r).succ =
        finCongr (congrArg (· + 1) hMk.symm) r.succ := Fin.ext rfl
    have hcast : (finCongr hMk.symm r).castSucc =
        finCongr (congrArg (· + 1) hMk.symm) r.castSucc := Fin.ext rfl
    rw [hsucc, hcast, hsubL_eq, hsubL_eq, hsub'_cancel] at hs0
    exact hs0
  · rw [← hsubL_eq, show finCongr (congrArg (· + 1) hMk.symm) (Fin.last (M k)) =
      Fin.last (M' k) from Fin.ext (by simp [hMk]), dgRSSubLevel_last W w uL ζ hM']
  · have hsm := strictMono_eigenval_dgRSSubLevel W huL hζ hsum' hgnl hpos hdom
      (fun j ↦ by simp only [sub', ↓reduceDIte]; exact hsub_pos _)
      (show finCongr (congrArg (· + 1) hMk.symm) a <
        finCongr (congrArg (· + 1) hMk.symm) b from hab)
    simpa only [hsubL_eq] using hsm

private lemma lsqWaveSpeed_simpleCurve_mem_Ioo {N : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) {k : Fin N} (a₁ : EuclideanSpace ℝ (Fin N)) (ha₁ : a₁ ∈ L.domain)
    {z : ℝ} (hz : z ∈ W.simpleDomain k a₁) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-z / 2) (z / 2), W.simpleCurve k a₁ (z / 2 + τ) ∈ S)
    {Mr Mq Mnl Lnl Lq cq cnl : ℝ} (hMr0 : 0 ≤ Mr) (hMq0 : 0 ≤ Mq) (hMnl0 : 0 ≤ Mnl)
    (hLnl0 : 0 ≤ Lnl) (hLq0 : 0 ≤ Lq) (hcq0 : 0 < cq) (_hcnl0 : 0 < cnl) (hz_ne : z ≠ 0)
    (hMr : ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr)
    (hMq : ∀ u ∈ S, ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ Mq)
    (hMnl : ∀ u ∈ S, |L.charNonlinearity k u| ≤ Mnl)
    (hLnl : ∀ u ∈ S, ∀ v ∈ S, |L.charNonlinearity k u - L.charNonlinearity k v| ≤ Lnl * ‖u - v‖)
    (hLq : ∀ u ∈ S, ∀ v ∈ S,
      ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
        Lq * ‖u - v‖)
    (hcnl : ∀ u ∈ S, cnl ≤ L.charNonlinearity k u)
    (hcq : cq ≤ ‖fderiv ℝ L.conserved (W.simpleCurve k a₁ (z / 2))
      (L.eigenvec k (W.simpleCurve k a₁ (z / 2)))‖)
    (hsmall : Lq * Mr * |z| ≤ cq) (hgap : (Mr * (Lnl * Mq + Mnl * Lq) / cq) * |z| < cnl) :
    lsqWaveSpeed L a₁ (W.simpleCurve k a₁ z)
      ((L.eigenval k a₁ + L.eigenval k (W.simpleCurve k a₁ z)) / 2) ∈
      Ioo (min (L.eigenval k a₁) (L.eigenval k (W.simpleCurve k a₁ z)))
        (max (L.eigenval k a₁) (L.eigenval k (W.simpleCurve k a₁ z))) ∧
    (z < 0 → lsqWaveSpeed L a₁ (W.simpleCurve k a₁ z) (L.eigenval k a₁) ∈
      Ioo (L.eigenval k (W.simpleCurve k a₁ z)) (L.eigenval k a₁)) := by
  let idCLM := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))
  have hb := simpleWave_leastSquares_bounds W ha₁ hz hS hMr0 hMq0 hMnl0 hLnl0 hLq0
    hcq0 zero_lt_one zero_lt_one hMr hMq hMnl hLnl hLq hcq hsmall
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N)))
    ContinuousLinearMap.norm_id_le ContinuousLinearMap.norm_id_le
  have hq_ne : L.conserved (W.simpleCurve k a₁ z) - L.conserved a₁ ≠ 0 := fun hq0 ↦ by
    have hge := hb.2.1
    change (cq / (2 * 1)) * |z| ≤ ‖L.conserved (W.simpleCurve k a₁ z) - L.conserved a₁‖ at hge
    rw [hq0, norm_zero] at hge; linarith [show 0 < (cq / (2 * 1)) * |z| by positivity]
  have hspd := hb.2.2.1 hz_ne
  change |leastSquaresSpeedVec (L.conserved (W.simpleCurve k a₁ z) - L.conserved a₁)
      (L.flux (W.simpleCurve k a₁ z) - L.flux a₁) -
      L.eigenval k (W.simpleCurve k a₁ (z / 2))| ≤
    (2 * 1 * 1 * (Mr * (Lnl * Mq + Mnl * Lq) / 4) / cq) * z ^ 2 at hspd
  have hsub0 : uIcc 0 z ⊆ W.simpleDomain k a₁ :=
    (W.ordConnected_simpleDomain k a₁ ha₁).uIcc_subset (W.zero_mem_simpleDomain k a₁ ha₁) hz
  have hcont : ContinuousOn (fun t ↦ L.charNonlinearity k (W.simpleCurve k a₁ t)) (uIcc 0 z) := by
    have hcγ : ContinuousOn (W.simpleCurve k a₁) (uIcc 0 z) := fun s hs ↦
      (W.hasDerivAt_simpleCurve k a₁ ha₁ s (hsub0 hs)).continuousAt.continuousWithinAt
    exact (((L.contDiffOn_eigenval k).continuousOn_fderiv_of_isOpen L.isOpen_domain le_rfl).comp
      hcγ fun s hs ↦ W.simpleCurve_mem_domain k a₁ ha₁ s (hsub0 hs)).clm_apply
      ((L.contDiffOn_eigenvec k).continuousOn.comp hcγ
        fun s hs ↦ W.simpleCurve_mem_domain k a₁ ha₁ s (hsub0 hs))
  have hseg_bd : ∀ s₁ s₂, s₁ ∈ uIcc 0 z → s₂ ∈ uIcc 0 z → s₁ < s₂ →
      cnl * (s₂ - s₁) ≤
        L.eigenval k (W.simpleCurve k a₁ s₂) - L.eigenval k (W.simpleCurve k a₁ s₁) := by
    intro s₁ s₂ hs₁ hs₂ hs12
    have hsub12 := ordConnected_uIcc.uIcc_subset hs₁ hs₂
    have heq : (∫ s in s₁..s₂, L.charNonlinearity k (W.simpleCurve k a₁ s)) =
        L.eigenval k (W.simpleCurve k a₁ s₂) - L.eigenval k (W.simpleCurve k a₁ s₁) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ W.hasDerivAt_eigenval_simpleCurve k ha₁ (hsub0 (hsub12 hs)))
        (hcont.mono hsub12).intervalIntegrable
    have hi : (∫ _ in s₁..s₂, cnl) ≤
        ∫ s in s₁..s₂, L.charNonlinearity k (W.simpleCurve k a₁ s) :=
      intervalIntegral.integral_mono_on hs12.le intervalIntegrable_const
        (hcont.mono hsub12).intervalIntegrable fun s hs ↦ hcnl _ <| by
          have hm := hsub12 (Icc_subset_uIcc hs)
          have hτ : s - z / 2 ∈ uIcc (-z / 2) (z / 2) := by
            rcases le_total 0 z with h0 | h0
            · rw [uIcc_of_le h0] at hm; rw [uIcc_of_le (by linarith)]
              exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
            · rw [uIcc_of_ge h0] at hm; rw [uIcc_of_ge (by linarith)]
              exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
          simpa [add_sub_cancel] using hS (s - z / 2) hτ
    rw [intervalIntegral.integral_const, smul_eq_mul, heq, mul_comm] at hi
    exact hi
  have herr_lt : (2 * 1 * 1 * (Mr * (Lnl * Mq + Mnl * Lq) / 4) / cq) * z ^ 2 <
      cnl * (|z| / 2) := by
    have heq : (2 * 1 * 1 * (Mr * (Lnl * Mq + Mnl * Lq) / 4) / cq) * z ^ 2 =
        ((Mr * (Lnl * Mq + Mnl * Lq) / cq) * |z|) * (|z| / 2) := by rw [← sq_abs z]; ring
    rw [heq]; exact mul_lt_mul_of_pos_right hgap (by positivity)
  have hdev := hspd.trans_lt herr_lt
  have hlsq_eq : ∀ fb : ℝ, lsqWaveSpeed L a₁ (W.simpleCurve k a₁ z) fb =
      leastSquaresSpeedVec (L.conserved (W.simpleCurve k a₁ z) - L.conserved a₁)
        (L.flux (W.simpleCurve k a₁ z) - L.flux a₁) := fun fb ↦ by
    rw [lsqWaveSpeed_def, ite_eq_right_iff]; exact fun h ↦ absurd h hq_ne
  have hz2_mem : z / 2 ∈ uIcc 0 z := by
    rcases le_total 0 z with h0 | h0 <;> [rw [uIcc_of_le h0]; rw [uIcc_of_ge h0]] <;>
      constructor <;> linarith
  rcases abs_lt.mp hdev with ⟨hd1, hd2⟩
  refine ⟨?_, fun hneg ↦ ?_⟩
  · rw [hlsq_eq]
    rcases lt_or_gt_of_ne hz_ne with hneg | hpos
    · have h1 := hseg_bd z (z / 2) right_mem_uIcc hz2_mem (by linarith)
      have h2 := hseg_bd (z / 2) 0 hz2_mem left_mem_uIcc (by linarith)
      rw [W.simpleCurve_zero k a₁ ha₁] at h2; rw [abs_of_nonpos hneg.le] at hd1 hd2
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]; exact ⟨by linarith, by linarith⟩
    · have h1 := hseg_bd 0 (z / 2) left_mem_uIcc hz2_mem (by linarith)
      have h2 := hseg_bd (z / 2) z hz2_mem right_mem_uIcc (by linarith)
      rw [W.simpleCurve_zero k a₁ ha₁] at h1; rw [abs_of_nonneg hpos.le] at hd1 hd2
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [hlsq_eq]
    have h1 := hseg_bd z (z / 2) right_mem_uIcc hz2_mem (by linarith)
    have h2 := hseg_bd (z / 2) 0 hz2_mem left_mem_uIcc (by linarith)
    rw [W.simpleCurve_zero k a₁ ha₁] at h2; rw [abs_of_nonpos hneg.le] at hd1 hd2
    exact ⟨by linarith, by linarith⟩

private lemma initLsqSpeeds_of_gnl_pos {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (uL : EuclideanSpace ℝ (Fin N)) (w ζ : Fin N → ℝ) (M : Fin N → ℕ)
    (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) {k : Fin N} (i : Fin (M k))
    (h : L.IsGenuinelyNonlinear k ∧ 0 < ζ k) :
    initLsqSpeeds W uL w ζ M subStrength k i =
      let u₁ := dgRSSubLevel W w uL ζ M subStrength k i.castSucc
      let u₂ := dgRSSubLevel W w uL ζ M subStrength k i.succ
      lsqWaveSpeed L u₁ u₂ ((L.eigenval k u₁ + L.eigenval k u₂) / 2) := by
  classical
  change (if L.IsGenuinelyNonlinear k ∧ 0 < ζ k then _ else _) = _
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma initLsqSpeeds_of_not_gnl_pos {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (uL : EuclideanSpace ℝ (Fin N)) (w ζ : Fin N → ℝ) (M : Fin N → ℕ)
    (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) {k : Fin N} (i : Fin (M k))
    (h : ¬(L.IsGenuinelyNonlinear k ∧ 0 < ζ k)) :
    initLsqSpeeds W uL w ζ M subStrength k i =
      let u₁ := grpChain W w uL ζ k.castSucc
      let u₂ := grpChain W w uL ζ k.succ
      lsqWaveSpeed L u₁ u₂ (grpWaveLeftSpeed W w k u₁ (ζ k)) := by
  classical
  change (if L.IsGenuinelyNonlinear k ∧ 0 < ζ k then _ else _) = _
  exact ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-- Characterization of `initLsqSpeeds`: exact Rankine–Hugoniot/contact speed for `w k = 0`
shocks/contacts, and strictly characteristic-bracketed speed for small simple waves and
rarefaction sub-steps. -/
theorem initLsqSpeeds_mem_Ioo {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (hpure : L.HasPureFieldTypes) {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain)
    {w ζ : Fin N → ℝ} (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    {M : Fin N → ℕ} {subStrength : ∀ k : Fin N, Fin (M k) → ℝ} (k : Fin N) (i : Fin (M k)) :
    (w k = 0 → ¬(L.IsGenuinelyNonlinear k ∧ 0 < ζ k) →
      initLsqSpeeds W uL w ζ M subStrength k i =
        grpWaveLeftSpeed W w k (grpChain W w uL ζ k.castSucc) (ζ k)) ∧
    (L.IsGenuinelyNonlinear k → 0 < ζ k →
      (∑ j : Fin (M k), subStrength k j = ζ k) →
      ζ k ∈ W.simpleDomain k (grpChain W w uL ζ k.castSucc) →
      (∀ r : Fin (M k), 0 < subStrength k r) →
      (subStrength k i ∈ W.simpleDomain k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc)) →
      ∀ {S : Set (EuclideanSpace ℝ (Fin N))} {Mr Mq Mnl Lnl Lq cq cnl : ℝ},
        (∀ τ ∈ uIcc (-subStrength k i / 2) (subStrength k i / 2),
          W.simpleCurve k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc)
            (subStrength k i / 2 + τ) ∈ S) →
        0 ≤ Mr → 0 ≤ Mq → 0 ≤ Mnl → 0 ≤ Lnl → 0 ≤ Lq → 0 < cq → 0 < cnl →
        (∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr) →
        (∀ u ∈ S, ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ Mq) →
        (∀ u ∈ S, |L.charNonlinearity k u| ≤ Mnl) →
        (∀ u ∈ S, ∀ v ∈ S, |L.charNonlinearity k u - L.charNonlinearity k v| ≤ Lnl * ‖u - v‖) →
        (∀ u ∈ S, ∀ v ∈ S,
          ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
            Lq * ‖u - v‖) →
        (∀ u ∈ S, cnl ≤ L.charNonlinearity k u) →
        cq ≤ ‖fderiv ℝ L.conserved
          (W.simpleCurve k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc)
            (subStrength k i / 2))
          (L.eigenvec k (W.simpleCurve k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc)
            (subStrength k i / 2)))‖ →
        Lq * Mr * subStrength k i ≤ cq →
        (Mr * (Lnl * Mq + Mnl * Lq) / cq) * subStrength k i < cnl →
        initLsqSpeeds W uL w ζ M subStrength k i ∈
          Ioo (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i.castSucc))
            (L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k i.succ))) ∧
    (w k ≠ 0 → L.IsGenuinelyNonlinear k → ζ k < 0 →
      ∀ {S : Set (EuclideanSpace ℝ (Fin N))} {Mr Mq Mnl Lnl Lq cq cnl : ℝ},
        (∀ τ ∈ uIcc (-ζ k / 2) (ζ k / 2),
          W.simpleCurve k (grpChain W w uL ζ k.castSucc) (ζ k / 2 + τ) ∈ S) →
        0 ≤ Mr → 0 ≤ Mq → 0 ≤ Mnl → 0 ≤ Lnl → 0 ≤ Lq → 0 < cq → 0 < cnl →
        (∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr) →
        (∀ u ∈ S, ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ Mq) →
        (∀ u ∈ S, |L.charNonlinearity k u| ≤ Mnl) →
        (∀ u ∈ S, ∀ v ∈ S, |L.charNonlinearity k u - L.charNonlinearity k v| ≤ Lnl * ‖u - v‖) →
        (∀ u ∈ S, ∀ v ∈ S,
          ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
            Lq * ‖u - v‖) →
        (∀ u ∈ S, cnl ≤ L.charNonlinearity k u) →
        cq ≤ ‖fderiv ℝ L.conserved
          (W.simpleCurve k (grpChain W w uL ζ k.castSucc) (ζ k / 2))
          (L.eigenvec k (W.simpleCurve k (grpChain W w uL ζ k.castSucc) (ζ k / 2)))‖ →
        Lq * Mr * |ζ k| ≤ cq →
        (Mr * (Lnl * Mq + Mnl * Lq) / cq) * |ζ k| < cnl →
        initLsqSpeeds W uL w ζ M subStrength k i ∈
          Ioo (L.eigenval k (grpChain W w uL ζ k.succ))
            (L.eigenval k (grpChain W w uL ζ k.castSucc))) := by
  classical
  refine ⟨fun hw0 hnot ↦ ?_, fun hgnl hpos hsum hdom hsub_pos hstep S Mr Mq Mnl Lnl Lq cq cnl
      hS hMr0 hMq0 hMnl0 hLnl0 hLq0 hcq0 hcnl0 hMr hMq hMnl hLnl hLq hcnl hcq hsmall hgap ↦ ?_,
    fun hwne hgnl hneg S Mr Mq Mnl Lnl Lq cq cnl hS hMr0 hMq0 hMnl0 hLnl0 hLq0 hcq0 hcnl0
      hMr hMq hMnl hLnl hLq hcnl hcq hsmall hgap ↦ ?_⟩
  · rw [initLsqSpeeds_of_not_gnl_pos W uL w ζ M subStrength i hnot]
    let u₁ := grpChain W w uL ζ k.castSucc
    let u₂ := grpChain W w uL ζ k.succ
    have hu₁ : u₁ ∈ L.domain := grpChain_mem_domain W w huL hζ k.castSucc
    have hrh : L.HasRankineHugoniot u₁ u₂ (grpWaveLeftSpeed W w k u₁ (ζ k)) := by
      rcases hpure k with hgnl | hld
      · have hle0 : ζ k ≤ 0 := not_lt.mp fun hp ↦ hnot ⟨hgnl, hp⟩
        rcases hle0.eq_or_lt with hz0 | hzneg
        · have hu2_eq : u₂ = u₁ := by
            dsimp only [u₂, u₁]; rw [grpChain_succ, hz0, grpBranch_zero W w k hu₁]
          rw [hu2_eq]; exact ⟨hu₁, hu₁, by simp⟩
        · have hel : ζ k ∈ W.elemDomain k u₁ := by
            simpa [grpBranchMem_def, grpBranchDomain_def, hw0] using hζ k
          have hlax := W.isLaxShock_elemCurve_of_neg k hgnl u₁ hu₁ (ζ k) hel hzneg
          simpa [u₂, grpChain_succ, grpBranch_def, grpWaveLeftSpeed_def, hw0, hzneg] using hlax.1
      · obtain ⟨hd, hce⟩ := W.elemCurve_eq_simpleCurve_of_linearlyDegenerate k hld u₁ hu₁
        have hsm : ζ k ∈ W.simpleDomain k u₁ := by
          rw [← hd]; simpa [grpBranchMem_def, grpBranchDomain_def, hw0] using hζ k
        have hrh0 := W.hasRankineHugoniot_simpleCurve_of_isLinearlyDegenerate hld hu₁ hsm
        simpa [u₁, u₂, grpChain_succ, grpBranch_def, grpWaveLeftSpeed_def, hw0, (hce _ hsm).1,
          (hce _ hsm).2] using hrh0
    rw [lsqWaveSpeed_def]
    split_ifs with hq
    · rfl
    · exact (leastSquares_rankineHugoniot_exact hrh (ContinuousLinearMap.id ℝ _)
        (by simpa [u₁, u₂] using hq)).1
  · rw [initLsqSpeeds_of_gnl_pos W uL w ζ M subStrength i ⟨hgnl, hpos⟩]
    let a₁ := dgRSSubLevel W w uL ζ M subStrength k i.castSucc
    have hMpos : 0 < M k := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i)
    obtain ⟨hsub_dom, hsucc, _, _, heig_sm⟩ :=
      dgRSSubLevel_step_aux W huL hζ hgnl hpos hMpos hsum hsub_pos hdom
    have ha₂ : dgRSSubLevel W w uL ζ M subStrength k i.succ =
        W.simpleCurve k a₁ (subStrength k i) := hsucc i hstep
    have hres := (lsqWaveSpeed_simpleCurve_mem_Ioo W a₁ (hsub_dom i.castSucc) hstep hS
      hMr0 hMq0 hMnl0 hLnl0 hLq0 hcq0 hcnl0 (hsub_pos i).ne' hMr hMq hMnl hLnl hLq hcnl hcq
      (by rwa [abs_of_pos (hsub_pos i)]) (by rwa [abs_of_pos (hsub_pos i)])).1
    have hlt : L.eigenval k a₁ < L.eigenval k (W.simpleCurve k a₁ (subStrength k i)) := by
      simpa [a₁, ha₂] using heig_sm i.castSucc_lt_succ
    rwa [min_eq_left hlt.le, max_eq_right hlt.le, ← ha₂] at hres
  · rw [initLsqSpeeds_of_not_gnl_pos W uL w ζ M subStrength i
      fun h : L.IsGenuinelyNonlinear k ∧ 0 < ζ k ↦ absurd h.2 (not_lt.mpr hneg.le)]
    let u₁ := grpChain W w uL ζ k.castSucc
    have hu₁ : u₁ ∈ L.domain := grpChain_mem_domain W w huL hζ k.castSucc
    have hdom : ζ k ∈ W.simpleDomain k u₁ := by
      simpa [grpBranchMem_def, grpBranchDomain_def, hwne] using hζ k
    have hu₂ : grpChain W w uL ζ k.succ = W.simpleCurve k u₁ (ζ k) := by
      simp [u₁, grpChain_succ, grpBranch_def, hwne]
    have hfb : grpWaveLeftSpeed W w k u₁ (ζ k) = L.eigenval k u₁ := by
      simp [grpWaveLeftSpeed_def, hwne]
    dsimp only; rw [hu₂, hfb]
    exact (lsqWaveSpeed_simpleCurve_mem_Ioo W u₁ hu₁ hdom hS hMr0 hMq0 hMnl0 hLnl0 hLq0
      hcq0 hcnl0 hneg.ne hMr hMq hMnl hLnl hLq hcnl hcq hsmall hgap).2 hneg

end CompactBounds

/-! ### 2. Wave-Sequence Consistency and Positive First-Interaction Time -/

section WaveSequenceConsistency

private def WaveFrontInitOk {N : ℕ} (L : ConservationLaw N) (W : WaveCurveFamily L)
    (a b : ℝ) (γ : WaveFront N) : Prop :=
  (γ.leftLevel ∈ L.domain ∧ γ.rightLevel ∈ L.domain) ∧ 0 ≤ γ.widthAt 0 ∧
  γ.widthRate = L.eigenval γ.family γ.rightLevel - L.eigenval γ.family γ.leftLevel ∧
  ((γ.width = 0 ∧ γ.strength ∈ W.elemDomain γ.family γ.leftLevel ∧
      γ.rightLevel = W.elemCurve γ.family γ.leftLevel γ.strength) ∨
    (0 < γ.width ∧ L.IsGenuinelyNonlinear γ.family ∧
      γ.strength ∈ W.simpleDomain γ.family γ.leftLevel ∧
      γ.rightLevel = W.simpleCurve γ.family γ.leftLevel γ.strength)) ∧
  IsUnit γ.precond ∧ γ.pos 0 ∈ Icc a b ∧
  (γ.leftEdge L 0 ∈ Icc a b ∧ γ.rightEdge L 0 ∈ Icc a b) ∧
  (0 < γ.width ↔ 0 < γ.widthAt 0) ∧ γ.leftEdge L 0 ≤ γ.rightEdge L 0

private def FrontListOk {N : ℕ} (L : ConservationLaw N) (W : WaveCurveFamily L)
    (uL uR : EuclideanSpace ℝ (Fin N)) (a b : ℝ) (l : List (WaveFront N)) : Prop :=
  (∀ (i : ℕ) (hi : i + 1 < l.length), l[i].rightLevel = l[i + 1].leftLevel) ∧
  (l = [] → uL = uR) ∧ (∀ h : l ≠ [], (l.head h).leftLevel = uL) ∧
  (∀ h : l ≠ [], (l.getLast h).rightLevel = uR) ∧ (∀ γ ∈ l, WaveFrontInitOk L W a b γ) ∧
  (∀ (i : ℕ) (hi : i + 1 < l.length), l[i].pos 0 ≤ l[i + 1].pos 0) ∧
  (∀ (i : ℕ) (hi : i + 1 < l.length), l[i].rightEdge L 0 ≤ l[i + 1].leftEdge L 0)

private lemma frontListOk_singleton {N : ℕ} {L : ConservationLaw N} {W : WaveCurveFamily L}
    {a b : ℝ} (γ : WaveFront N) (h : WaveFrontInitOk L W a b γ) :
    FrontListOk L W γ.leftLevel γ.rightLevel a b [γ] :=
  ⟨fun _ hi ↦ by simp at hi, fun hn ↦ by simp at hn, fun _ ↦ rfl, fun _ ↦ rfl,
    fun x hx ↦ by rw [List.mem_singleton] at hx; subst hx; exact h,
    fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi⟩

private lemma frontListOk_append {N : ℕ} {L : ConservationLaw N} {W : WaveCurveFamily L}
    {uL uM uR : EuclideanSpace ℝ (Fin N)} {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    {l₁ l₂ : List (WaveFront N)} (h₁ : FrontListOk L W uL uM a b l₁)
    (h₂ : FrontListOk L W uM uR c d l₂) : FrontListOk L W uL uR a d (l₁ ++ l₂) := by
  obtain ⟨ha1, hn1, hh1, hl1, hw1, hmp1, hme1⟩ := h₁
  obtain ⟨ha2, hn2, hh2, hl2, hw2, hmp2, hme2⟩ := h₂
  have hadj : ∀ {P : WaveFront N → WaveFront N → Prop},
      (∀ (i : ℕ) (hi : i + 1 < l₁.length), P l₁[i] l₁[i + 1]) →
      (∀ (i : ℕ) (hi : i + 1 < l₂.length), P l₂[i] l₂[i + 1]) →
      (∀ (hne1 : l₁ ≠ []) (hne2 : l₂ ≠ []), P (l₁.getLast hne1) (l₂.head hne2)) →
      ∀ (i : ℕ) (hi : i + 1 < (l₁ ++ l₂).length), P (l₁ ++ l₂)[i] (l₁ ++ l₂)[i + 1] := by
    intro P p1 p2 pbr i hi; simp only [List.length_append] at hi
    by_cases hi1 : i + 1 < l₁.length
    · rw [List.getElem_append_left (Nat.lt_of_succ_lt hi1),
        List.getElem_append_left hi1]; exact p1 i hi1
    · by_cases heq : i + 1 = l₁.length
      · have hne1 : l₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hne2 : l₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
          show l₁[i] = l₁.getLast hne1 by rw [List.getLast_eq_getElem]; congr 1; omega,
          show l₂[i + 1 - l₁.length] = l₂.head hne2 by rw [List.head_eq_getElem]; congr 1; omega]
        exact pbr hne1 hne2
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hl_eq : l₂[i + 1 - l₁.length] = l₂[i - l₁.length + 1] := by congr 1; omega
        rw [hl_eq]; exact p2 (i - l₁.length) (by omega)
  have hsub1 : Icc a b ⊆ Icc a d := Icc_subset_Icc le_rfl (hbc.trans hcd)
  have hsub2 : Icc c d ⊆ Icc a d := Icc_subset_Icc (hab.trans hbc) le_rfl
  have hsub_wf : ∀ {x y : ℝ}, Icc x y ⊆ Icc a d → ∀ γ, WaveFrontInitOk L W x y γ →
      WaveFrontInitOk L W a d γ := fun hsub γ ⟨hd, hw0, hwr, hbr, hpr, hp, he, hwp, hle⟩ ↦
    ⟨hd, hw0, hwr, hbr, hpr, hsub hp, ⟨hsub he.1, hsub he.2⟩, hwp, hle⟩
  refine ⟨hadj (P := fun γ₁ γ₂ ↦ γ₁.rightLevel = γ₂.leftLevel) ha1 ha2
      fun n1 n2 ↦ (hl1 n1).trans (hh2 n2).symm,
    fun h ↦ let ⟨ha, hb⟩ := List.append_eq_nil_iff.mp h; (hn1 ha).trans (hn2 hb),
    fun h ↦ by rcases l₁ with _ | ⟨x, t⟩
               · exact (hh2 (by simpa using h)).trans (hn1 rfl).symm
               · exact hh1 (List.cons_ne_nil x t),
    fun h ↦ by rcases l₂ with _ | ⟨x, t⟩
               · simp only [List.append_nil] at h ⊢; exact (hl1 h).trans (hn2 rfl)
               · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x t)]
                 exact hl2 (List.cons_ne_nil x t),
    fun γ hγ ↦ by
      rcases List.mem_append.mp hγ with h | h
      · exact hsub_wf hsub1 γ (hw1 γ h)
      · exact hsub_wf hsub2 γ (hw2 γ h),
    hadj (P := fun γ₁ γ₂ ↦ γ₁.pos 0 ≤ γ₂.pos 0) hmp1 hmp2 fun n1 n2 ↦
      ((hw1 _ (List.getLast_mem n1)).2.2.2.2.2.1.2.trans hbc).trans
        (hw2 _ (List.head_mem n2)).2.2.2.2.2.1.1,
    hadj (P := fun γ₁ γ₂ ↦ γ₁.rightEdge L 0 ≤ γ₂.leftEdge L 0) hme1 hme2 fun n1 n2 ↦
      ((hw1 _ (List.getLast_mem n1)).2.2.2.2.2.2.1.2.2.trans hbc).trans
        (hw2 _ (List.head_mem n2)).2.2.2.2.2.2.1.1.1⟩

private lemma frontListOk_ofFn {N : ℕ} {L : ConservationLaw N} {W : WaveCurveFamily L} :
    ∀ {n : ℕ} (u : Fin (n + 1) → EuclideanSpace ℝ (Fin N)) (pt : Fin (n + 1) → ℝ)
      (_hpt : Monotone pt) (f : Fin n → List (WaveFront N)),
      (∀ i : Fin n, FrontListOk L W (u i.castSucc) (u i.succ) (pt i.castSucc) (pt i.succ) (f i)) →
      FrontListOk L W (u 0) (u (Fin.last n)) (pt 0) (pt (Fin.last n)) (List.ofFn f).flatten
  | 0, _, _, _, _, _ =>
    ⟨fun _ hi ↦ by simp at hi, fun _ ↦ rfl, fun h ↦ by simp at h, fun h ↦ by simp at h,
     fun _ h ↦ by simp at h, fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi⟩
  | n + 1, u, pt, hpt, f, hf => by
    rw [List.ofFn_succ, List.flatten_cons]
    exact frontListOk_append (hpt (Fin.zero_le 1)) le_rfl (hpt (Fin.le_last 1)) (hf 0)
      (frontListOk_ofFn (fun i ↦ u i.succ) (fun i ↦ pt i.succ)
        (fun a b hab ↦ hpt (Fin.succ_le_succ_iff.mpr hab))
        (fun i ↦ f i.succ) (fun i ↦ hf i.succ))

private lemma grpCumWidth_monotone {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k, 0 ≤ w k) (x₀ : ℝ) :
    Monotone (fun i : Fin (N + 1) ↦
      if h : i.val < N then x₀ + grpCumWidth w ⟨i.val, h⟩ else x₀ + ∑ k : Fin N, w k) := by
  let P : Fin (N + 1) → ℝ := fun i ↦
    if h : i.val < N then x₀ + grpCumWidth w ⟨i.val, h⟩ else x₀ + ∑ k : Fin N, w k
  have hstep : ∀ k : Fin N, P k.castSucc ≤ P k.succ := fun k ↦ by
    dsimp only [P]; simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]; split_ifs with hlt
    · rw [add_le_add_iff_left, grpCumWidth_def, grpCumWidth_def]
      exact Finset.sum_le_sum fun j _ ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1.trans (Fin.lt_def.mpr (by dsimp; omega))) h2
        · exact hw j
        · exact le_rfl
    · rw [add_le_add_iff_left, grpCumWidth_def]
      exact Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact hw j]
  intro a b hab
  have hind : ∀ j i : ℕ, (hj : j ≤ N) → (hij : i ≤ j) →
      P ⟨i, Nat.lt_succ_of_le (hij.trans hj)⟩ ≤ P ⟨j, Nat.lt_succ_of_le hj⟩ := by
    intro j; induction j with
    | zero =>
      intro i hj hij
      rw [show (⟨i, Nat.lt_succ_of_le (hij.trans hj)⟩ : Fin (N + 1)) = ⟨0, Nat.lt_succ_of_le hj⟩
        from Fin.ext (by dsimp; omega)]
    | succ j ih =>
      intro i hj hij; rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · exact (ih i (Nat.le_of_succ_le hj) (by omega)).trans (hstep ⟨j, hj⟩)
  exact hind b.val a.val (Nat.le_of_lt_succ b.isLt) hab

private lemma frontListOk_rarSubFronts {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {w ζ : Fin N → ℝ}
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    {M : Fin N → ℕ} {subStrength : ∀ k : Fin N, Fin (M k) → ℝ} (s : ∀ k : Fin N, Fin (M k) → ℝ)
    {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k) (hpos : 0 < ζ k) (hM : 0 < M k)
    (hsum : ∑ r : Fin (M k), subStrength k r = ζ k)
    (hsub_pos : ∀ r : Fin (M k), 0 < subStrength k r)
    (hdom : ζ k ∈ W.simpleDomain k (grpChain W w uL ζ k.castSucc))
    (hstep : ∀ r : Fin (M k), subStrength k r ∈ W.simpleDomain k
      (dgRSSubLevel W w uL ζ M subStrength k r.castSucc))
    {a b xc tc : ℝ} (htc : tc ≤ 0) (hbranch_tc : tc = 0 ∨ 0 < -tc)
    (hs_mono : tc < 0 → Monotone (s k))
    (hp_rng : ∀ i : Fin (M k), xc + s k i * (-tc) ∈ Icc a b)
    (he_rng : ∀ r : Fin (M k + 1),
      xc + L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k r) * (-tc) ∈ Icc a b) :
    let subL := dgRSSubLevel W w uL ζ M subStrength k
    let fronts := List.ofFn fun i : Fin (M k) ↦
      ({ strength := subStrength k i, family := k,
         leftLevel := subL i.castSucc, rightLevel := subL i.succ, speed := s k i,
         width := (L.eigenval k (subL i.succ) - L.eigenval k (subL i.castSucc)) * (-tc),
         widthRefTime := 0, centerPos := xc, centerTime := tc,
         widthRate := L.eigenval k (subL i.succ) - L.eigenval k (subL i.castSucc),
         nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ } : WaveFront N)
    FrontListOk L W (grpChain W w uL ζ k.castSucc) (grpChain W w uL ζ k.succ) a b fronts ∧
    (fronts.map fun γ ↦ |γ.strength|).sum = |ζ k| := by
  obtain ⟨hsub_dom, hsucc, hzero, hlast, heig_sm⟩ :=
    dgRSSubLevel_step_aux W huL hζ hgnl hpos hM hsum hsub_pos hdom
  let subL := dgRSSubLevel W w uL ζ M subStrength k
  have hm_tc : 0 ≤ -tc := neg_nonneg.mpr htc
  have hlast_idx :
      (⟨M k - 1 + 1, Nat.succ_lt_succ (Nat.sub_lt hM zero_lt_one)⟩ : Fin (M k + 1)) =
        Fin.last (M k) := Fin.ext (by simp [Fin.last]; omega)
  refine ⟨⟨fun i _ ↦ by
      simp only [List.getElem_ofFn]; exact congrArg subL (Fin.ext rfl),
    fun hnil ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun γ hγ ↦ ?_,
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
  · exact absurd (List.ofFn_eq_nil_iff.mp hnil) hM.ne'
  · rw [List.head_ofFn]; exact hzero
  · simp [List.getLast_ofFn, hlast_idx, hlast]
  · rcases List.mem_ofFn.mp hγ with ⟨i, rfl⟩
    refine ⟨⟨hsub_dom i.castSucc, hsub_dom i.succ⟩, ?_, rfl, ?_, isUnit_one,
      by simpa [WaveFront.pos_apply, zero_sub] using hp_rng i,
      by simp only [WaveFront.leftEdge_apply, WaveFront.rightEdge_apply, zero_sub]
         exact ⟨he_rng i.castSucc, he_rng i.succ⟩,
      by simp [WaveFront.widthAt_apply, sub_self, mul_zero, add_zero], ?_⟩
    · simp only [WaveFront.widthAt_apply, sub_zero, mul_zero, add_zero]
      exact mul_nonneg (sub_nonneg.mpr (heig_sm i.castSucc_lt_succ).le) hm_tc
    · rcases hbranch_tc with rfl | hpos_tc
      · left; exact ⟨by simp, W.nonneg_simpleDomain_subset_elemDomain k _ (hsub_dom _)
          ⟨hstep i, (hsub_pos i).le⟩,
            (hsucc i (hstep i)).trans (W.elemCurve_eq_simpleCurve_of_nonneg
            k hgnl _ (hsub_dom _) _ (hstep i) (hsub_pos i).le).symm⟩
      · right; exact ⟨mul_pos (sub_pos.mpr (heig_sm i.castSucc_lt_succ)) hpos_tc,
          hgnl, hstep i, hsucc i (hstep i)⟩
    · simp only [WaveFront.leftEdge_apply, WaveFront.rightEdge_apply, zero_sub]
      linarith [mul_le_mul_of_nonneg_right (heig_sm i.castSucc_lt_succ).le hm_tc]
  · simp only [List.getElem_ofFn, WaveFront.pos_apply, zero_sub]
    rcases htc.eq_or_lt with rfl | hlt_tc
    · simp
    · exact add_le_add_right (mul_le_mul_of_nonneg_right
        (hs_mono hlt_tc (Fin.le_def.mpr (Nat.le_succ i))) hm_tc) _
  · simp only [List.getElem_ofFn, WaveFront.rightEdge_apply, WaveFront.leftEdge_apply,
    zero_sub]; rfl
  · simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def]
    rw [Finset.sum_congr rfl fun i _ ↦ abs_of_pos (hsub_pos i), hsum, abs_of_pos hpos]

private lemma initFamilyFronts_ok {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (hpure : L.HasPureFieldTypes) (uL : EuclideanSpace ℝ (Fin N)) (huL : uL ∈ L.domain)
    (x₀ : ℝ) {w ζ : Fin N → ℝ} (hw_adm : IsAdmissibleGRPWidths L w)
    (hζ : ∀ j : Fin N, grpBranchMem W w j (grpChain W w uL ζ j.castSucc) (ζ j))
    (M : Fin N → ℕ) (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (s : ∀ k : Fin N, Fin (M k) → ℝ)
    (hsplit : ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ k →
      0 < M k ∧ (∑ r : Fin (M k), subStrength k r = ζ k) ∧
      (∀ r : Fin (M k), 0 < subStrength k r) ∧
      ζ k ∈ W.simpleDomain k (grpChain W w uL ζ k.castSucc) ∧
      ∀ r : Fin (M k), subStrength k r ∈ W.simpleDomain k
        (dgRSSubLevel W w uL ζ M subStrength k r.castSucc))
    (hs_rar : ∀ k : Fin N, 0 < w k → 0 < ζ k → Monotone (s k) ∧ ∀ r : Fin (M k),
      s k r ∈ Icc (L.eigenval k (grpChain W w uL ζ k.castSucc))
        (L.eigenval k (grpChain W w uL ζ k.succ)))
    (hs_comp : ∀ k : Fin N, 0 < w k → ζ k < 0 →
      (if h0 : 0 < M k then s k ⟨0, h0⟩ else 0) ∈
        Icc (L.eigenval k (grpChain W w uL ζ k.succ))
          (L.eigenval k (grpChain W w uL ζ k.castSucc)))
    (k : Fin N) :
    let Xk := x₀ + grpCumWidth w k
    FrontListOk L W (grpChain W w uL ζ k.castSucc) (grpChain W w uL ζ k.succ)
      Xk (Xk + w k) (initFamilyFronts W uL x₀ w ζ M subStrength s k) ∧
    (initFamilyFronts W uL x₀ w ζ M subStrength s k |>.map
      (fun γ ↦ |γ.strength|)).sum = |ζ k| := by
  classical
  let u₁ := grpChain W w uL ζ k.castSucc
  let u₂ := grpChain W w uL ζ k.succ
  have hu₁ : u₁ ∈ L.domain := grpChain_mem_domain W w huL hζ k.castSucc
  have hu₂ : u₂ ∈ L.domain := grpChain_mem_domain W w huL hζ k.succ
  have hwk_nn : 0 ≤ w k := hw_adm.1 k
  dsimp only [initFamilyFronts]
  by_cases hζ0 : ζ k = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hζ0 h]
    simp only [hζ0, List.map_nil, List.sum_nil, abs_zero]
    have heq : u₁ = u₂ := by simp [u₁, u₂, grpChain_succ, hζ0, grpBranch_zero W w k hu₁]
    exact ⟨⟨fun _ hi ↦ by simp at hi, fun _ ↦ heq, fun h ↦ by simp at h, fun h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi⟩, trivial⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hζ0]
    by_cases hwk : w k = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hwk h]
      by_cases hrar : L.IsGenuinelyNonlinear k ∧ 0 < ζ k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrar h]
        obtain ⟨hM, hsum, hsub_pos, hdom, hstep⟩ := hsplit k hrar.1 hrar.2
        simpa [hwk] using frontListOk_rarSubFronts W huL hζ s hrar.1 hrar.2 hM hsum hsub_pos
          hdom hstep (a := x₀ + grpCumWidth w k) (b := x₀ + grpCumWidth w k)
          (xc := x₀ + grpCumWidth w k) le_rfl (Or.inl rfl) (fun h ↦ absurd h (lt_irrefl 0))
          (fun _ ↦ ⟨by simp, by simp⟩) (fun _ ↦ ⟨by simp, by simp⟩)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrar]
        refine ⟨frontListOk_singleton _ ⟨⟨hu₁, hu₂⟩, by simp [WaveFront.widthAt_apply], rfl,
          Or.inl ⟨rfl, by simpa [grpBranchMem_def, grpBranchDomain_def, hwk] using hζ k,
            by simp [grpChain_succ, grpBranch_def, hwk]⟩, isUnit_one,
          by simp [WaveFront.pos_apply, hwk_nn],
          by simp [WaveFront.leftEdge_apply, WaveFront.rightEdge_apply, hwk_nn],
          by simp [WaveFront.widthAt_apply, sub_self, mul_zero, add_zero],
          by simp [WaveFront.leftEdge_apply, WaveFront.rightEdge_apply]⟩, by simp⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwk]
      have hwk_pos : 0 < w k := lt_of_le_of_ne hwk_nn (Ne.symm hwk)
      have hgnl : L.IsGenuinelyNonlinear k := by
        rcases hpure k with h | hld
        · exact h
        · exact absurd (hw_adm.2 k hld) hwk
      have hdom_s : ζ k ∈ W.simpleDomain k u₁ := by
        simpa [grpBranchMem_def, grpBranchDomain_def, hwk] using hζ k
      have hu₂_s : u₂ = W.simpleCurve k u₁ (ζ k) := by
        simp [u₂, grpChain_succ, grpBranch_def, hwk, u₁]
      let tc := simpleWaveCenterTime L k u₁ u₂ (w k)
      let xc := x₀ + grpCumWidth w k + simpleWaveCenterPos L k u₁ u₂ (w k)
      have hxc_L : xc + L.eigenval k u₁ * (-tc) = x₀ + grpCumWidth w k := by
        dsimp only [xc, tc]; rw [simpleWaveCenterPos_def]; ring
      have hxc_R : xc + L.eigenval k u₂ * (-tc) = x₀ + grpCumWidth w k + w k := by
        dsimp only [xc, tc]
        have hne : L.eigenval k u₁ ≠ L.eigenval k u₂ := by
          rw [hu₂_s]; exact fun h ↦ hζ0 ((W.eq_zero_iff_eigenval_simpleCurve_eq_eigenval
            hgnl hu₁ hdom_s).mpr h.symm)
        rw [simpleWaveCenterPos_eq_add_mul hne (w k)]; ring
      by_cases hpos : 0 < ζ k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
        have htc_neg : tc < 0 := by
          dsimp only [tc]; rw [hu₂_s]
          have hiff := rarefaction_iff_centerTime_neg W hgnl hu₁ hdom_s hwk_pos
          exact hiff.2.mp (hiff.1.mp hpos)
        have hm_tc : 0 < -tc := neg_pos.mpr htc_neg
        obtain ⟨hM, hsum, hsub_pos, hdom, hstep⟩ := hsplit k hgnl hpos
        obtain ⟨_, _, hzero, hlast, heig_sm⟩ :=
          dgRSSubLevel_step_aux W huL hζ hgnl hpos hM hsum hsub_pos hdom
        obtain ⟨hs_mono, hs_rng⟩ := hs_rar k hwk_pos hpos
        refine frontListOk_rarSubFronts W huL hζ s hgnl hpos hM hsum hsub_pos hdom hstep
          htc_neg.le (Or.inr hm_tc) (fun _ ↦ hs_mono)
          (fun i ↦ ⟨?_, ?_⟩) (fun r ↦ ⟨?_, ?_⟩)
        · have h1 := mul_le_mul_of_nonneg_right (hs_rng i).1 hm_tc.le; linarith
        · have h2 := mul_le_mul_of_nonneg_right (hs_rng i).2 hm_tc.le; linarith
        · have h0 : L.eigenval k u₁ ≤ L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k r) := by
            dsimp only [u₁]; rw [← hzero]; exact heig_sm.monotone (Fin.zero_le r)
          have h1 := mul_le_mul_of_nonneg_right h0 hm_tc.le; linarith
        · have hL : L.eigenval k (dgRSSubLevel W w uL ζ M subStrength k r) ≤ L.eigenval k u₂ := by
            dsimp only [u₂]; rw [← hlast]; exact heig_sm.monotone (Fin.le_last r)
          have h2 := mul_le_mul_of_nonneg_right hL hm_tc.le; linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
        have hζ_neg : ζ k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hζ0
        have htc_pos : 0 < tc := by
          dsimp only [tc]; rw [hu₂_s]
          have hiff := compression_iff_centerTime_pos W hgnl hu₁ hdom_s hwk_pos
          exact hiff.2.mp (hiff.1.mp hζ_neg)
        have hsr : (if h0 : 0 < M k then s k ⟨0, h0⟩ else 0) ∈
            Icc (L.eigenval k u₂) (L.eigenval k u₁) := hs_comp k hwk_pos hζ_neg
        have hle_eq : xc + L.eigenval k u₁ * (0 - tc) = x₀ + grpCumWidth w k := by
          rw [show xc + L.eigenval k u₁ * (0 - tc) = xc + L.eigenval k u₁ * (-tc) by ring, hxc_L]
        have hre_eq : xc + L.eigenval k u₂ * (0 - tc) = x₀ + grpCumWidth w k + w k := by
          rw [show xc + L.eigenval k u₂ * (0 - tc) = xc + L.eigenval k u₂ * (-tc) by ring, hxc_R]
        refine ⟨frontListOk_singleton _ ⟨⟨hu₁, hu₂⟩, by simp [WaveFront.widthAt_apply, hwk_nn], rfl,
          Or.inr ⟨hwk_pos, hgnl, hdom_s, hu₂_s⟩, isUnit_one, ?_, ?_,
          by simp [WaveFront.widthAt_apply], ?_⟩, by simp⟩
        · simp only [WaveFront.pos_apply]
          rw [show xc + (if h0 : 0 < M k then s k ⟨0, h0⟩ else 0) * (0 - tc) =
            xc + (if h0 : 0 < M k then s k ⟨0, h0⟩ else 0) * (-tc) by ring]
          have hm1 := mul_le_mul_of_nonpos_right hsr.2 (by linarith : -tc ≤ 0)
          have hm2 := mul_le_mul_of_nonpos_right hsr.1 (by linarith : -tc ≤ 0)
          exact ⟨by linarith, by linarith⟩
        · simp only [WaveFront.leftEdge_apply, WaveFront.rightEdge_apply]
          rw [hle_eq, hre_eq]; exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
        · simp only [WaveFront.leftEdge_apply, WaveFront.rightEdge_apply]
          rw [hle_eq, hre_eq]; linarith

/-- **Wave-sequence consistency of `initWaveSeq`**: under gRP solvability at each interior interval
and partition node, positive rarefaction sub-splittings, and characteristic-bracketed speeds on
positive-width waves, `initWaveSeq` is a consistent wave sequence at $t = 0$ with non-overlapping
virtual edges at $t = 0$ and exact strength variation. -/
theorem initWaveSeq_consistent {N m : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (hpure : L.HasPureFieldTypes) (u₀ : ℝ → EuclideanSpace ℝ (Fin N))
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    {w : Fin m → Fin N → ℝ} (hw_adm : ∀ j : Fin m, IsAdmissibleGRPWidths L (w j))
    {shift : Fin m → ℝ}
    (hshift : ∀ j : Fin m, shift j ∈ Icc (x j.castSucc) (x j.succ - ∑ k : Fin N, w j k))
    {ζ : Fin m → Fin N → ℝ}
    {MInt : Fin m → Fin N → ℕ} {subInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ}
    {sInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ}
    {ζPt : Fin (m + 1) → Fin N → ℝ}
    {MPt : Fin (m + 1) → Fin N → ℕ} {subPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ}
    (sPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ)
    (hsolInt : ∀ j : Fin m,
      IsGRPSolution W (Function.rightLim u₀ (x j.castSucc))
        (Function.leftLim u₀ (x j.succ)) (w j) (ζ j))
    (hsolPt : ∀ i : Fin (m + 1),
      IsGRPSolution W
        (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i))
        (if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i))
        0 (ζPt i))
    (hsplitInt : ∀ j : Fin m, ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ j k →
      0 < MInt j k ∧ (∑ r : Fin (MInt j k), subInt j k r = ζ j k) ∧
      (∀ r : Fin (MInt j k), 0 < subInt j k r) ∧
      ζ j k ∈ W.simpleDomain k
        (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc) ∧
      ∀ r : Fin (MInt j k),
        subInt j k r ∈ W.simpleDomain k (dgRSSubLevel W (w j) (Function.rightLim u₀ (x j.castSucc))
          (ζ j) (MInt j) (subInt j) k r.castSucc))
    (hsplitPt : ∀ i : Fin (m + 1), ∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζPt i k →
      0 < MPt i k ∧ (∑ r : Fin (MPt i k), subPt i k r = ζPt i k) ∧
      (∀ r : Fin (MPt i k), 0 < subPt i k r) ∧
      ζPt i k ∈ W.simpleDomain k (grpChain W 0
        (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i)) (ζPt i) k.castSucc) ∧
      ∀ r : Fin (MPt i k),
        subPt i k r ∈ W.simpleDomain k (dgRSSubLevel W 0
          (if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i))
          (ζPt i) (MPt i) (subPt i) k r.castSucc))
    (hsInt_rar : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → 0 < ζ j k →
      Monotone (sInt j k) ∧ ∀ r : Fin (MInt j k),
        sInt j k r ∈ Icc
          (L.eigenval k (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc))
          (L.eigenval k (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.succ)))
    (hsInt_comp : ∀ j : Fin m, ∀ k : Fin N, 0 < w j k → ζ j k < 0 →
      (if h0 : 0 < MInt j k then sInt j k ⟨0, h0⟩ else 0) ∈ Icc
        (L.eigenval k (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.succ))
        (L.eigenval k (grpChain W (w j) (Function.rightLim u₀ (x j.castSucc)) (ζ j) k.castSucc))) :
    let Γ := initWaveSeq W u₀ x w shift ζ MInt subInt sInt ζPt MPt subPt sPt
    IsConsistentWaveSequence L W Γ 0 ∧
    (∀ r₁ r₂ : Fin Γ.count, r₁ < r₂ → (Γ.waves r₁).rightEdge L 0 ≤ (Γ.waves r₂).leftEdge L 0) ∧
    (∀ r : Fin Γ.count, 0 < (Γ.waves r).width ↔ 0 < (Γ.waves r).widthAt 0) ∧
    Γ.variation = (∑ k : Fin N, |ζPt 0 k|) +
      ∑ j : Fin m, ((∑ k : Fin N, |ζ j k|) + ∑ k : Fin N, |ζPt j.succ k|) := by
  have hblock : ∀ (uL uR : EuclideanSpace ℝ (Fin N)) (x₀ : ℝ) (w0 ζ0 : Fin N → ℝ),
      IsAdmissibleGRPWidths L w0 → IsGRPSolution W uL uR w0 ζ0 →
      ∀ (M0 : Fin N → ℕ) (sub0 : ∀ k : Fin N, Fin (M0 k) → ℝ)
        (s0 : ∀ k : Fin N, Fin (M0 k) → ℝ),
      (∀ k : Fin N, L.IsGenuinelyNonlinear k → 0 < ζ0 k →
        0 < M0 k ∧ (∑ r : Fin (M0 k), sub0 k r = ζ0 k) ∧
        (∀ r : Fin (M0 k), 0 < sub0 k r) ∧
        ζ0 k ∈ W.simpleDomain k (grpChain W w0 uL ζ0 k.castSucc) ∧
        ∀ r : Fin (M0 k), sub0 k r ∈ W.simpleDomain k
          (dgRSSubLevel W w0 uL ζ0 M0 sub0 k r.castSucc)) →
      (∀ k : Fin N, 0 < w0 k → 0 < ζ0 k → Monotone (s0 k) ∧ ∀ r : Fin (M0 k),
        s0 k r ∈ Icc (L.eigenval k (grpChain W w0 uL ζ0 k.castSucc))
          (L.eigenval k (grpChain W w0 uL ζ0 k.succ))) →
      (∀ k : Fin N, 0 < w0 k → ζ0 k < 0 →
        (if h0 : 0 < M0 k then s0 k ⟨0, h0⟩ else 0) ∈
          Icc (L.eigenval k (grpChain W w0 uL ζ0 k.succ))
            (L.eigenval k (grpChain W w0 uL ζ0 k.castSucc))) →
      FrontListOk L W uL uR x₀ (x₀ + ∑ k : Fin N, w0 k)
        (List.ofFn (initFamilyFronts W uL x₀ w0 ζ0 M0 sub0 s0)).flatten ∧
      (((List.ofFn (initFamilyFronts W uL x₀ w0 ζ0 M0 sub0 s0)).flatten).map
        fun γ ↦ |γ.strength|).sum = ∑ k : Fin N, |ζ0 k| := by
    intro uL uR x₀ w0 ζ0 hw0 hsol0 M0 sub0 s0 hsp0 hsr0 hsc0
    let pt : Fin (N + 1) → ℝ := fun i ↦
      if h : i.val < N then x₀ + grpCumWidth w0 ⟨i.val, h⟩ else x₀ + ∑ k : Fin N, w0 k
    have hpt : Monotone pt := grpCumWidth_monotone hw0.1 x₀
    have hf := fun k : Fin N ↦
      initFamilyFronts_ok W hpure uL hsol0.1 x₀ hw0 hsol0.2.1 M0 sub0 s0 hsp0 hsr0 hsc0 k
    have hchain := frontListOk_ofFn (grpChain W w0 uL ζ0) pt hpt
      (initFamilyFronts W uL x₀ w0 ζ0 M0 sub0 s0) fun k ↦ by
        have h0 : pt k.castSucc = x₀ + grpCumWidth w0 k := by simp [pt, k.isLt]
        have h1 : pt k.succ = x₀ + grpCumWidth w0 k + w0 k := by
          dsimp only [pt]; split_ifs with hlt
          · rw [add_assoc]; congr 1
            rw [grpCumWidth_def, grpCumWidth_def,
              show w0 k = ∑ j : Fin N, if j = k then w0 j else 0 by simp, ← Finset.sum_add_distrib]
            refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
            rcases lt_trichotomy j k with hj | hj_eq | hj
            · simp [hj, hj.ne, show j < ⟨k.val + 1, hlt⟩ from Fin.lt_def.mpr (by dsimp; omega)]
            · subst hj_eq
              have hk_lt : j < ⟨j.val + 1, hlt⟩ := Fin.lt_def.mpr (by dsimp; omega)
              simp [not_le.mpr hk_lt]
            · have hnot : ¬ j < ⟨k.val + 1, hlt⟩ := by
                change ¬ j.val < k.val + 1; have := Fin.lt_def.mp hj; omega
              simp [not_lt.mpr hj.le, hj.ne', hnot]
          · rw [add_assoc]; congr 1
            have hge : N ≤ k.val + 1 := not_lt.mp hlt
            rw [grpCumWidth_def, show w0 k = ∑ j : Fin N, if j = k then w0 j else 0 by simp,
              ← Finset.sum_add_distrib]
            refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
            have hle : j.val ≤ k.val := by have := j.isLt; omega
            rcases eq_or_lt_of_le hle with heq | hlt
            · obtain rfl := Fin.ext heq; simp
            · simp [Fin.lt_def.mpr hlt, Fin.ne_of_lt (Fin.lt_def.mpr hlt)]
        rw [h0, h1]; exact (hf k).1
    have hpt0 : pt 0 = x₀ := by
      dsimp only [pt]; split_ifs with hN
      · rw [grpCumWidth_def, add_eq_left]
        exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hj ↦ by
          change j.val < 0 at hj; omega
      · have hN0 : N = 0 := by change ¬ (0 < N) at hN; omega
        subst hN0; simp
    have hptL : pt (Fin.last N) = x₀ + ∑ k : Fin N, w0 k := by simp [pt]
    rw [grpChain_zero, hsol0.2.2, hpt0, hptL] at hchain
    refine ⟨hchain, ?_⟩
    simp only [List.map_flatten, List.sum_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    exact Finset.sum_congr rfl fun k _ ↦ (hf k).2
  let ptL : Fin (m + 1) → EuclideanSpace ℝ (Fin N) := fun i ↦
    if i.val = 0 then u₀ (x 0) else Function.leftLim u₀ (x i)
  let ptR : Fin (m + 1) → EuclideanSpace ℝ (Fin N) := fun i ↦
    if i.val = m then u₀ (x (Fin.last m)) else Function.rightLim u₀ (x i)
  let rp0 := (List.ofFn (initFamilyFronts W (ptL 0) (x 0) 0 (ζPt 0) (MPt 0) (subPt 0)
    (sPt 0))).flatten
  let mid := (List.ofFn fun j : Fin m ↦
    (List.ofFn (initFamilyFronts W (ptR j.castSucc) (shift j) (w j) (ζ j)
      (MInt j) (subInt j) (sInt j))).flatten ++
    (List.ofFn (initFamilyFronts W (ptL j.succ) (x j.succ) 0 (ζPt j.succ)
      (MPt j.succ) (subPt j.succ) (sPt j.succ))).flatten).flatten
  have hrp0 := hblock (ptL 0) (ptR 0) (x 0) 0 (ζPt 0) (isAdmissibleGRPWidths_zero L)
    (hsolPt 0) (MPt 0) (subPt 0) (sPt 0) (hsplitPt 0)
    (fun k hk ↦ by simp at hk) (fun k hk ↦ by simp at hk)
  simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero] at hrp0
  have hmid_each : ∀ j : Fin m,
      FrontListOk L W (ptR j.castSucc) (ptR j.succ) (x j.castSucc) (x j.succ)
        ((List.ofFn (initFamilyFronts W (ptR j.castSucc) (shift j) (w j) (ζ j)
          (MInt j) (subInt j) (sInt j))).flatten ++
         (List.ofFn (initFamilyFronts W (ptL j.succ) (x j.succ) 0 (ζPt j.succ)
          (MPt j.succ) (subPt j.succ) (sPt j.succ))).flatten) ∧
      ((((List.ofFn (initFamilyFronts W (ptR j.castSucc) (shift j) (w j) (ζ j)
          (MInt j) (subInt j) (sInt j))).flatten ++
         (List.ofFn (initFamilyFronts W (ptL j.succ) (x j.succ) 0 (ζPt j.succ)
          (MPt j.succ) (subPt j.succ) (sPt j.succ))).flatten).map fun γ ↦ |γ.strength|).sum =
        (∑ k : Fin N, |ζ j k|) + ∑ k : Fin N, |ζPt j.succ k|) := fun j ↦ by
    have hptR_j : ptR j.castSucc = Function.rightLim u₀ (x j.castSucc) := by simp [ptR, j.isLt.ne]
    have hptL_j : ptL j.succ = Function.leftLim u₀ (x j.succ) := by simp [ptL]
    have hint := hblock (ptR j.castSucc) (ptL j.succ) (shift j) (w j) (ζ j) (hw_adm j)
      (by simpa [hptR_j, hptL_j] using hsolInt j) (MInt j) (subInt j) (sInt j)
      (by simpa [hptR_j] using hsplitInt j) (by simpa [hptR_j] using hsInt_rar j)
      (by simpa [hptR_j] using hsInt_comp j)
    have hptj := hblock (ptL j.succ) (ptR j.succ) (x j.succ) 0 (ζPt j.succ)
      (isAdmissibleGRPWidths_zero L) (hsolPt j.succ) (MPt j.succ) (subPt j.succ) (sPt j.succ)
      (hsplitPt j.succ) (fun k hk ↦ by simp at hk) (fun k hk ↦ by simp at hk)
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero] at hptj
    have happ := frontListOk_append
      (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ (hw_adm j).1 k))
      (show shift j + ∑ k : Fin N, w j k ≤ x j.succ by have h2 := (hshift j).2; linarith)
      le_rfl hint.1 hptj.1
    have hsub_j : Icc (shift j) (x j.succ) ⊆ Icc (x j.castSucc) (x j.succ) :=
      Icc_subset_Icc (hshift j).1 le_rfl
    refine ⟨⟨happ.1, happ.2.1, happ.2.2.1, happ.2.2.2.1, fun γ hγ ↦ ?_,
        happ.2.2.2.2.2.1, happ.2.2.2.2.2.2⟩, ?_⟩
    · obtain ⟨hd, hw0, hwr, hbr, hpr, hp, he, hwp, hle⟩ := happ.2.2.2.2.1 γ hγ
      exact ⟨hd, hw0, hwr, hbr, hpr, hsub_j hp, ⟨hsub_j he.1, hsub_j he.2⟩, hwp, hle⟩
    · rw [List.map_append, List.sum_append, hint.2, hptj.2]
  have hmid := frontListOk_ofFn ptR x hx.monotone _ fun j ↦ (hmid_each j).1
  have hok := frontListOk_append le_rfl le_rfl (hx.monotone (Fin.zero_le _)) hrp0.1 hmid
  have hvar : ((rp0 ++ mid).map fun γ ↦ |γ.strength|).sum =
      (∑ k : Fin N, |ζPt 0 k|) +
        ∑ j : Fin m, ((∑ k : Fin N, |ζ j k|) + ∑ k : Fin N, |ζPt j.succ k|) := by
    rw [List.map_append, List.sum_append, hrp0.2]; congr 1
    dsimp only [mid]
    simp only [List.map_flatten, List.sum_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    exact Finset.sum_congr rfl fun j _ ↦ (hmid_each j).2
  obtain ⟨ha, _, _, _, hwf, hmp, hme⟩ := hok
  intro Γ
  have hcons_pos : Monotone (fun j : Fin Γ.count ↦ (Γ.waves j).pos 0) := by
    intro a b hab
    have hind : ∀ j i : ℕ, (hj : j < Γ.count) → (hij : i ≤ j) →
        (Γ.waves ⟨i, Nat.lt_of_le_of_lt hij hj⟩).pos 0 ≤ (Γ.waves ⟨j, hj⟩).pos 0 := by
      intro j; induction j with
      | zero =>
        intro i hj hij
        rw [show (⟨i, Nat.lt_of_le_of_lt hij hj⟩ : Fin Γ.count) = ⟨0, hj⟩ from
          Fin.ext (by dsimp; omega)]
      | succ j ih =>
        intro i hj hij; rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact (ih i (Nat.lt_of_succ_lt hj) (by omega)).trans (hmp j hj)
    exact hind b.val a.val b.isLt hab
  have hcons_edge : ∀ r₁ r₂ : Fin Γ.count, r₁ < r₂ →
      (Γ.waves r₁).rightEdge L 0 ≤ (Γ.waves r₂).leftEdge L 0 := by
    intro r₁ r₂ hr
    have hind : ∀ j i : ℕ, (hj : j < Γ.count) → (hij : i < j) →
        (Γ.waves ⟨i, Nat.lt_trans hij hj⟩).rightEdge L 0 ≤ (Γ.waves ⟨j, hj⟩).leftEdge L 0 := by
      intro j; induction j with
      | zero => intro _ _ hij; omega
      | succ j ih =>
        intro i hj hij
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
        · exact hme i hj
        · exact (ih i (Nat.lt_of_succ_lt hj) hlt).trans
            ((hwf _ (List.getElem_mem (Nat.lt_of_succ_lt hj))).2.2.2.2.2.2.2.2.trans (hme j hj))
    exact hind r₂.val r₁.val r₂.isLt hr
  refine ⟨(isConsistentWaveSequence_def L W Γ 0).mpr ⟨fun j hj ↦ ha j.val hj,
    fun j ↦ (hwf _ (List.getElem_mem j.isLt)).1,
    fun j ↦ (hwf _ (List.getElem_mem j.isLt)).2.1,
    fun j ↦ (hwf _ (List.getElem_mem j.isLt)).2.2.1,
    fun j ↦ (hwf _ (List.getElem_mem j.isLt)).2.2.2.1,
    fun j ↦ (hwf _ (List.getElem_mem j.isLt)).2.2.2.2.1, hcons_pos⟩,
    hcons_edge, fun r ↦ (hwf _ (List.getElem_mem r.isLt)).2.2.2.2.2.2.2.1, ?_⟩
  have hlist_sum : ∀ l : List (WaveFront N),
      (∑ i : Fin l.length, |l[i].strength|) = (l.map fun γ ↦ |γ.strength|).sum := by
    intro l; induction l with
    | nil => simp
    | cons γ tl ih =>
      change (∑ i : Fin (tl.length + 1), |(γ :: tl)[i].strength|) = _
      rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]; rfl
  rw [WaveSequence.variation_def]
  exact (hlist_sum (rp0 ++ mid)).trans hvar

/-- **Positive first-interaction time** for any consistent wave sequence at $t_0$ whose approaching
adjacent pairs are strictly separated and whose positive-width compressions have positive initial
width: there exists $t_* > t_0$ before which no adjacent pair collides and no compression
self-collapses. -/
theorem exists_firstInteractTime_pos {N : ℕ} (Γ : WaveSequence N) (t₀ : ℝ)
    (hpair : ∀ j : Fin Γ.count, ∀ hj : j.val + 1 < Γ.count,
      (Γ.waves ⟨j.val + 1, hj⟩).speed < (Γ.waves j).speed →
        (Γ.waves j).pos t₀ < (Γ.waves ⟨j.val + 1, hj⟩).pos t₀)
    (hcomp : ∀ j : Fin Γ.count, 0 < (Γ.waves j).widthAt t₀ → (Γ.waves j).widthRate < 0 →
      (Γ.waves j).widthRefTime = t₀) :
    ∃ tStar : ℝ, t₀ < tStar ∧
      (∀ t ∈ Ico t₀ tStar, ∀ j : Fin Γ.count, ∀ hj : j.val + 1 < Γ.count,
        (Γ.waves ⟨j.val + 1, hj⟩).speed < (Γ.waves j).speed →
          (Γ.waves j).pos t < (Γ.waves ⟨j.val + 1, hj⟩).pos t) ∧
      (∀ t ∈ Ico t₀ tStar, ∀ j : Fin Γ.count,
        0 < (Γ.waves j).widthAt t₀ → (Γ.waves j).widthRate < 0 →
          0 < (Γ.waves j).widthAt t) := by
  classical
  let P : Finset (Fin Γ.count) := Finset.univ.filter fun j : Fin Γ.count ↦
    ∃ hj : j.val + 1 < Γ.count, (Γ.waves ⟨j.val + 1, hj⟩).speed < (Γ.waves j).speed
  let C : Finset (Fin Γ.count) := Finset.univ.filter fun j : Fin Γ.count ↦
    0 < (Γ.waves j).widthAt t₀ ∧ (Γ.waves j).widthRate < 0
  let pTime : Fin Γ.count → ℝ := fun j ↦
    if hj : j.val + 1 < Γ.count then
      interactTime (Γ.waves j) (Γ.waves ⟨j.val + 1, hj⟩) - t₀
    else 1
  let cTime : Fin Γ.count → ℝ := fun j ↦ selfCollapseTime (Γ.waves j) - t₀
  let times : Finset ℝ := (P.image pTime) ∪ (C.image cTime) ∪ {1}
  have htimes_ne : times.Nonempty := ⟨1, Finset.mem_union_right _ (Finset.mem_singleton_self 1)⟩
  have htimes_pos : ∀ τ ∈ times, 0 < τ := fun τ hτ ↦ by
    simp only [times, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hτ
    rcases hτ with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | rfl
    · obtain ⟨hj', hspd⟩ := (Finset.mem_filter.mp hj).2
      simp only [pTime, hj', ↓reduceDIte, sub_pos]
      exact (pos_lt_iff_lt_interactTime _ _ hspd t₀).mp (hpair j hj' hspd)
    · obtain ⟨hw, hwr⟩ := (Finset.mem_filter.mp hj).2
      have href := hcomp j hw hwr
      dsimp only [cTime]; rw [sub_pos, ← href]
      exact selfCollapseTime_gt (Γ.waves j)
        (by simpa [WaveFront.widthAt_apply, href] using hw) hwr
    · exact zero_lt_one
  let dt := times.min' htimes_ne
  have hdt_pos : 0 < dt := htimes_pos dt (Finset.min'_mem times htimes_ne)
  refine ⟨t₀ + dt, by linarith, fun t ht j hj hspd ↦ ?_, fun t ht j hw hwr ↦ ?_⟩
  · have hjP : j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hspd⟩
    have hle : dt ≤ pTime j := Finset.min'_le times _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem pTime hjP)))
    simp only [pTime, hj, ↓reduceDIte] at hle
    exact (pos_lt_iff_lt_interactTime _ _ hspd t).mpr (by linarith [ht.2])
  · have hjC : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hw, hwr⟩
    have hle : dt ≤ cTime j := Finset.min'_le times _
      (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem cTime hjC)))
    have href := hcomp j hw hwr
    have hcol : (Γ.waves j).widthAt (selfCollapseTime (Γ.waves j)) = 0 :=
      widthAt_selfCollapseTime_eq_zero _ hwr.ne
    have hlin : (Γ.waves j).widthAt t =
        (Γ.waves j).widthAt (selfCollapseTime (Γ.waves j)) +
          (Γ.waves j).widthRate * (t - selfCollapseTime (Γ.waves j)) := by
      simp only [WaveFront.widthAt_apply]; ring
    rw [hlin, hcol, zero_add]
    exact mul_pos_of_neg_of_neg hwr (by dsimp only [cTime] at hle; linarith [ht.2])

private lemma initFamilyFronts_widthRefTime {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (uL : EuclideanSpace ℝ (Fin N)) (x₀ : ℝ) (w ζ : Fin N → ℝ) (M : Fin N → ℕ)
    (subStrength : ∀ k : Fin N, Fin (M k) → ℝ) (s : ∀ k : Fin N, Fin (M k) → ℝ) (k : Fin N) :
    ∀ γ ∈ initFamilyFronts W uL x₀ w ζ M subStrength s k, γ.widthRefTime = 0 := by
  intro γ hγ; dsimp only [initFamilyFronts] at hγ
  by_cases h1 : ζ k = 0
  · simp [h1] at hγ
  · simp only [h1, ↓reduceIte] at hγ
    by_cases h2 : w k = 0
    · simp only [h2, ↓reduceIte] at hγ
      by_cases h3 : L.IsGenuinelyNonlinear k ∧ 0 < ζ k
      · simp only [h3, and_self, ↓reduceIte] at hγ
        rcases List.mem_ofFn.mp hγ with ⟨_, rfl⟩; rfl
      · simp only [h3, ↓reduceIte] at hγ
        rw [List.mem_singleton] at hγ; subst hγ; rfl
    · simp only [h2, ↓reduceIte] at hγ
      by_cases h4 : 0 < ζ k
      · simp only [h4, ↓reduceIte] at hγ
        rcases List.mem_ofFn.mp hγ with ⟨_, rfl⟩; rfl
      · simp only [h4, ↓reduceIte] at hγ
        rw [List.mem_singleton] at hγ; subst hγ; rfl

/-- Positive first-interaction time specialized to `initWaveSeq` at $t_0 = 0$. -/
theorem initWaveSeq_firstInteractTime_pos {N m : ℕ} {L : ConservationLaw N}
    (W : WaveCurveFamily L) (u₀ : ℝ → EuclideanSpace ℝ (Fin N)) (x : Fin (m + 1) → ℝ)
    (w : Fin m → Fin N → ℝ) (shift : Fin m → ℝ) (ζ : Fin m → Fin N → ℝ)
    (MInt : Fin m → Fin N → ℕ) (subInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ)
    (sInt : ∀ j : Fin m, ∀ k : Fin N, Fin (MInt j k) → ℝ)
    (ζPt : Fin (m + 1) → Fin N → ℝ)
    (MPt : Fin (m + 1) → Fin N → ℕ) (subPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ)
    (sPt : ∀ i : Fin (m + 1), ∀ k : Fin N, Fin (MPt i k) → ℝ)
    (hsep : let Γ := initWaveSeq W u₀ x w shift ζ MInt subInt sInt ζPt MPt subPt sPt
      ∀ j : Fin Γ.count, ∀ hj : j.val + 1 < Γ.count,
        (Γ.waves ⟨j.val + 1, hj⟩).speed < (Γ.waves j).speed →
          (Γ.waves j).pos 0 < (Γ.waves ⟨j.val + 1, hj⟩).pos 0) :
    let Γ := initWaveSeq W u₀ x w shift ζ MInt subInt sInt ζPt MPt subPt sPt
    ∃ tStar : ℝ, 0 < tStar ∧
      (∀ t ∈ Ico 0 tStar, ∀ j : Fin Γ.count, ∀ hj : j.val + 1 < Γ.count,
        (Γ.waves ⟨j.val + 1, hj⟩).speed < (Γ.waves j).speed →
          (Γ.waves j).pos t < (Γ.waves ⟨j.val + 1, hj⟩).pos t) ∧
      (∀ t ∈ Ico 0 tStar, ∀ j : Fin Γ.count,
        0 < (Γ.waves j).widthAt 0 → (Γ.waves j).widthRate < 0 →
          0 < (Γ.waves j).widthAt t) := by
  intro Γ
  have hcomp : ∀ j : Fin Γ.count, 0 < (Γ.waves j).widthAt 0 → (Γ.waves j).widthRate < 0 →
      (Γ.waves j).widthRefTime = 0 := fun j _ _ ↦ by
    have hmem : Γ.waves j ∈ _ := List.getElem_mem j.isLt
    rcases List.mem_append.mp hmem with h1 | h2
    · obtain ⟨l, hl, hγ⟩ := List.mem_flatten.mp h1
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
      exact initFamilyFronts_widthRefTime W _ _ _ _ _ _ _ k _ hγ
    · obtain ⟨l, hl, hγ⟩ := List.mem_flatten.mp h2
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hl
      rcases List.mem_append.mp hγ with h2a | h2b
      · obtain ⟨l', hl', hγ'⟩ := List.mem_flatten.mp h2a
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl'
        exact initFamilyFronts_widthRefTime W _ _ _ _ _ _ _ k _ hγ'
      · obtain ⟨l', hl', hγ'⟩ := List.mem_flatten.mp h2b
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl'
        exact initFamilyFronts_widthRefTime W _ _ _ _ _ _ _ k _ hγ'
  exact exists_firstInteractTime_pos Γ 0 hsep hcomp

end WaveSequenceConsistency

end Papers.arxiv_2411_09086
