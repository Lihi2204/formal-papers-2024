module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import Papers.arxiv_2402_06412.LowerBoundProtocol
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Communication Lower Bounds for Distributed Nonconvex Smooth Optimization

This module formalizes the generic Chernoff coordinate-progress communication lower bound and the
unbiased and biased Bernoulli coordinate-sparsifier lower bounds of Gruntkowska, Tyurin, and
Richtárik (`arXiv:2402.06412`, Section 3 and Appendix G) on `EuclideanSpace ℝ (Fin d)` under
standard Lean axioms, building on `Papers.arxiv_2402_06412.LowerBoundProtocol`.

## Main declarations

* `Papers.arxiv_2402_06412.lowerBoundCBar`, `Papers.arxiv_2402_06412.lowerBoundCHat`,
  `Papers.arxiv_2402_06412.prob_coordProgress_ge_le`,
  `Papers.arxiv_2402_06412.theorem_lower_bound_generic_embed`,
  `Papers.arxiv_2402_06412.theorem_lower_bound_generic` — Chernoff progress bound and generic
  lower bound under across-iteration independent coordinate retention `≤ p`.
* `Papers.arxiv_2402_06412.bernoulliCoordCompressor`,
  `Papers.arxiv_2402_06412.bernoulliComprMeasure`,
  `Papers.arxiv_2402_06412.bernoulliCoordCompressor_properties`,
  `Papers.arxiv_2402_06412.theorem_lower_bound_embed`,
  `Papers.arxiv_2402_06412.theorem_lower_bound`,
  `Papers.arxiv_2402_06412.theorem_simple_lower_bound`,
  `Papers.arxiv_2402_06412.unbiased_smul_isBiasedCompressor`,
  `Papers.arxiv_2402_06412.remark_lower_bound_biased` — independent i.i.d. Bernoulli
  coordinate sparsifiers in `𝕌(ω)` and `𝔹(α)` and resulting lower bounds.

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{sec:lower_bound_main}`,
  `\label{theorem:lower_bound}`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory BigOperators
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2402_06412

/-! ### 3. Generic lower bound under across-iteration independent coordinate retention -/
private lemma measurable_protocolG {Ω : Type*} {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {A : ProtocolAlg n d} (hA : IsZeroRespecting A)
    (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) :
    Measurable[TauCeti.Probability.blockSigma η (Set.Iio k)] (protocolG f A η k) := by
  rcases isZeroRespecting_iff.mp hA with ⟨_, hB2_m, hL_m, _, _, _⟩
  induction k with
  | zero =>
    rw [protocolG_zero]
    exact @measurable_const _ _ _ (TauCeti.Probability.blockSigma η (Set.Iio 0)) _
  | succ m ih =>
    let mNext := TauCeti.Probability.blockSigma η (Set.Iio (m + 1))
    have hgm : Measurable[mNext] (protocolG f A η m) :=
      ih.mono (TauCeti.Probability.blockSigma_mono fun j hj ↦ Nat.lt_succ_of_lt hj) le_rfl
    let _ : MeasurableSpace Ω := mNext
    refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun i ↦ Fin.lastCases ?_ ?_ t
    · rw [funext fun ω ↦ protocolG_last f A η m ω i]
      refine (hL_m m i (gradient (f i)) (TauCeti.measurable_gradient (f i))).comp
        (measurable_pi_iff.mpr fun r ↦ ?_)
      have hgr : Measurable (protocolG f A η r.val) := by
        rw [show protocolG f A η r.val =
            fun ω ↦ histPrefix (protocolG f A η m ω) r.val (Nat.le_of_lt_succ r.isLt) from
          funext fun ω ↦ (histPrefix_protocolG f A η (Nat.le_of_lt_succ r.isLt) ω).symm]
        exact measurable_pi_iff.mpr fun v ↦ by
          simp only [histPrefix_apply]
          exact (measurable_pi_apply (Fin.castLE (Nat.le_of_lt_succ r.isLt) v)).comp hgm
      have hηr : Measurable (fun ω ↦ η r.val ω i) := (measurable_pi_apply i).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := η) r.isLt)
      rw [funext fun ω ↦ protocolSparsifiedMsg_eq f A η r.val i ω]
      exact measurable_maskVec ((hB2_m r.val i).comp hgr) hηr
    · intro u; rw [funext fun ω ↦ protocolG_castSucc f A η m ω u i]
      exact (measurable_pi_apply i).comp ((measurable_pi_apply u).comp hgm)
private lemma measurable_protocolRun {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {A : ProtocolAlg n d} (hA : IsZeroRespecting A)
    {η : ℕ → Ω → Fin n → Fin d → ℝ} (hη_meas : ∀ j, Measurable (η j)) (k : ℕ) :
    Measurable (protocolRun f A η k) := by
  rw [funext (protocolRun_eq f A η k)]; exact ((isZeroRespecting_iff.mp hA).1 k).comp
    ((measurable_protocolG f hA η k).mono
      (TauCeti.Probability.blockSigma_le _ fun j _ ↦ hη_meas j) le_rfl)
private lemma worker_output_coordProgress_le {n d k : ℕ} {A : ProtocolAlg n d}
    (hA : IsZeroRespecting A) (i : Fin n) (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (sBar : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) (u : ℕ)
    (hsBar : ∀ r : Fin (k + 1), Optimization.progressIndex 0 (sBar r) ≤ u)
    (hG : ∀ y, Optimization.progressIndex 0 y ≤ u → Optimization.progressIndex 0 (G y) ≤ u) :
    Optimization.progressIndex 0 (A.L k i G sBar) ≤ u := by
  obtain ⟨gHat, hchain, hout⟩ := (isZeroRespecting_iff.mp hA).2.2.2.2.2 k i G sBar
  have hgHat : ∀ m : ℕ, vecSupp (gHat m) ⊆ {j : Fin d | j.val < u} := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
      exact (hchain m).trans (Set.union_subset
        (Set.iUnion_subset fun r ↦ coordProgress_le_iff_vecSupp_subset.mp (hsBar r))
        (Set.iUnion₂_subset fun r hrm ↦ coordProgress_le_iff_vecSupp_subset.mp
          (hG (gHat r) (coordProgress_le_iff_vecSupp_subset.mpr (ih r hrm)))))
  exact coordProgress_le_iff_vecSupp_subset.mpr (hout.trans (Set.iUnion_subset hgHat))
private lemma scaledWorker_grad_coordProgress_le_T {T d n : ℕ} (hTd : T ≤ d) {L lam : ℝ}
    (hlam : lam ≠ 0) (i : Fin n) (y : EuclideanSpace ℝ (Fin d)) :
    Optimization.progressIndex 0 (gradient (scaledZeroChainWorkerEmbed hTd n L lam i) y) ≤ T := by
  rw [gradient_scaledZeroChainWorkerEmbed hTd hlam i y]
  exact (Optimization.progressIndex_zero_smul_le _ _).trans
    ((progressIndex_padVec hTd _).le.trans (Optimization.progressIndex_le_dim 0 _))
private lemma scaledWorker_grad_coordProgress_le_of_mod_ne {T d n : ℕ} (hTd : T ≤ d) {L lam : ℝ}
    (hlam : lam ≠ 0) (i : Fin n) {y : EuclideanSpace ℝ (Fin d)} {u : ℕ}
    (hy : Optimization.progressIndex 0 y ≤ u) (hi : u % n ≠ i.val) :
    Optimization.progressIndex 0 (gradient (scaledZeroChainWorkerEmbed hTd n L lam i) y) ≤ u := by
  rw [gradient_scaledZeroChainWorkerEmbed hTd hlam i y]
  refine (Optimization.progressIndex_zero_smul_le _ _).trans ?_; rw [progressIndex_padVec hTd]
  exact Optimization.progressIndex_gradient_arjevaniHardChainWorker_le_of_mod_ne n T i
    ((Optimization.progressIndex_zero_smul_le lam⁻¹ _).trans
      ((progressIndex_truncVec_le hTd y).trans hy))
    hi
private lemma scaledWorker_grad_coordProgress_pred {T d n : ℕ} (hTd : T ≤ d) (hn : 2 ≤ n)
    {L lam : ℝ} (hlam : lam ≠ 0) (i : Fin n) {y : EuclideanSpace ℝ (Fin d)} {q : ℕ} (hq : 1 ≤ q)
    (hi : q % n = i.val) (hy : Optimization.progressIndex 0 y ≤ q - 1) :
    Optimization.progressIndex 0 (gradient (scaledZeroChainWorkerEmbed hTd n L lam i) y) ≤
      q - 1 := by
  rw [gradient_scaledZeroChainWorkerEmbed hTd hlam i y]
  refine (Optimization.progressIndex_zero_smul_le _ _).trans ?_; rw [progressIndex_padVec hTd]
  exact Optimization.mapsTo_gradient_arjevaniHardChainWorker_pred_of_two_le hn T i hq hi
    ((Optimization.progressIndex_zero_smul_le lam⁻¹ _).trans
      ((progressIndex_truncVec_le hTd y).trans hy))
private lemma add_one_mod_ne_mod {n : ℕ} (hn : 2 ≤ n) (q : ℕ) : (q + 1) % n ≠ q % n := by
  intro h; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)] at h
  have hlt : q % n < n := Nat.mod_lt q (by omega); set r := q % n; by_cases hr : r + 1 < n
  · rw [Nat.mod_eq_of_lt hr] at h; omega
  · rw [show r + 1 = n by omega, Nat.mod_self] at h; omega
private noncomputable def frontierStep {n d : ℕ} (T : ℕ) (hTd : T ≤ d) (hn : 2 ≤ n)
    (η_k : Fin n → Fin d → ℝ) (q : ℕ) : ℕ :=
  if hq : 1 ≤ q ∧ q < T then
    if η_k ⟨q % n, Nat.mod_lt q (by omega)⟩ ⟨q - 1, by omega⟩ ≠ 0 then 1 else 0 else 0
private noncomputable def frontierProg {Ω : Type*} {n d : ℕ} (T : ℕ) (hTd : T ≤ d) (hn : 2 ≤ n)
    (η : ℕ → Ω → Fin n → Fin d → ℝ) : ℕ → Ω → ℕ
  | 0 => fun _ ↦ 0
  | 1 => fun _ ↦ min 1 T
  | m + 2 => fun ω ↦ let q := frontierProg T hTd hn η (m + 1) ω
      q + frontierStep T hTd hn (η (m + 1) ω) q
private lemma frontierStep_le_one {n d : ℕ} (T : ℕ) (hTd : T ≤ d) (hn : 2 ≤ n)
    (η_k : Fin n → Fin d → ℝ) (q : ℕ) : frontierStep T hTd hn η_k q ≤ 1 := by
  unfold frontierStep; split_ifs <;> omega
private lemma frontierProg_le_T {Ω : Type*} {n d : ℕ} (T : ℕ) (hTd : T ≤ d) (hn : 2 ≤ n)
    (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (ω : Ω) : frontierProg T hTd hn η k ω ≤ T := by
  induction k with | zero => exact Nat.zero_le T | succ r ih => cases r with
    | zero => exact Nat.min_le_right 1 T
    | succ m => simp only [frontierProg, frontierStep]; have := ih; split_ifs <;> omega
private lemma sum_ite_frontierProg_eq {Ω α : Type*} [AddCommMonoid α] {n d : ℕ} (T : ℕ)
    (hTd : T ≤ d) (hn : 2 ≤ n) (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (ω : Ω) (g : ℕ → α) :
    (∑ q ∈ Finset.range (T + 1), if frontierProg T hTd hn η k ω = q then g q else 0) =
      g (frontierProg T hTd hn η k ω) := by
  rw [Finset.sum_eq_single (frontierProg T hTd hn η k ω)]
  · simp
  · exact fun _ _ hne ↦ by simp [Ne.symm hne]
  · exact fun h ↦
      absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (frontierProg_le_T T hTd hn η k ω))) h
private lemma one_le_frontierProg {Ω : Type*} {n d : ℕ} {T : ℕ} (hT : 1 ≤ T) (hTd : T ≤ d)
    (hn : 2 ≤ n) (η : ℕ → Ω → Fin n → Fin d → ℝ) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    1 ≤ frontierProg T hTd hn η k ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; induction m with
  | zero => simp [frontierProg, Nat.min_eq_left hT]
  | succ r ih => exact (ih (Nat.succ_pos r)).trans (Nat.le_add_right _ _)
private lemma protocol_coordProgress_le_frontierProg {Ω : Type*} {T d n : ℕ} (hT : 1 ≤ T)
    (hTd : T ≤ d) (hn : 2 ≤ n) {L lam : ℝ} (hlam : lam ≠ 0) {A : ProtocolAlg n d}
    (hA : IsZeroRespecting A) (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (ω : Ω) :
    let f := scaledZeroChainWorkerEmbed hTd n L lam; let q := frontierProg T hTd hn η k ω
    (∀ (r : Fin k) (i : Fin n), Optimization.progressIndex 0 (protocolG f A η k ω r i) ≤ q) ∧
      (1 ≤ k → q < T → ∀ r : Fin k, Optimization.progressIndex 0
        (protocolSparsifiedMsg f A η r.val ⟨q % n, Nat.mod_lt q (by omega)⟩ ω) ≤ q - 1) := by
  dsimp only; set f := scaledZeroChainWorkerEmbed hTd n L lam
  rcases isZeroRespecting_iff.mp hA with ⟨_, _, _, _, hB2_supp, _⟩
  have hs_le : ∀ (m u : ℕ),
      (∀ (r : Fin m) (j : Fin n), Optimization.progressIndex 0 (protocolG f A η m ω r j) ≤ u) →
      ∀ i : Fin n, Optimization.progressIndex 0 (protocolSparsifiedMsg f A η m i ω) ≤ u :=
    fun m u hgu i ↦ by
      rw [protocolSparsifiedMsg_eq]; exact coordProgress_le_iff_vecSupp_subset.mpr
        ((vecSupp_maskVec_subset _ _).trans ((hB2_supp m i _).trans
          (Set.iUnion₂_subset fun r j ↦ coordProgress_le_iff_vecSupp_subset.mp (hgu r j))))
  induction k with
  | zero => exact ⟨fun r ↦ Fin.elim0 r, fun hk ↦ absurd hk (by omega)⟩
  | succ m ih =>
    rcases m with _ | m
    · have hs0 : ∀ i, Optimization.progressIndex 0 (protocolSparsifiedMsg f A η 0 i ω) = 0 :=
        fun i ↦ Nat.eq_zero_of_le_zero (hs_le 0 0 (fun r ↦ Fin.elim0 r) i)
      rw [show frontierProg T hTd hn η 1 ω = 1 by simp [frontierProg, Nat.min_eq_left hT]]
      refine ⟨fun r i ↦ ?_, fun _ _ r ↦ by rw [show r.val = 0 by omega]; simp [hs0]⟩
      rw [show r = Fin.last 0 from Fin.ext (by omega), protocolG_last]; by_cases hi0 : i.val = 0
      · exact worker_output_coordProgress_le hA i (gradient (f i)) _ 1 (fun _ ↦ by simp [hs0 i])
          fun y hy ↦ scaledWorker_grad_coordProgress_le_of_mod_ne hTd hlam i hy
            (by rw [Nat.mod_eq_of_lt hn, hi0]; exact one_ne_zero)
      · exact (worker_output_coordProgress_le hA i (gradient (f i)) _ 0 (fun _ ↦ by simp [hs0 i])
          fun y hy ↦ scaledWorker_grad_coordProgress_le_of_mod_ne hTd hlam i hy
            (by simpa using Ne.symm hi0)).trans (Nat.zero_le 1)
    · rcases ih with ⟨hg_ih, hsBar_ih⟩; let q := frontierProg T hTd hn η (m + 1) ω
      have hq_pos : 1 ≤ q := one_le_frontierProg hT hTd hn η (Nat.succ_pos m) ω
      have hq_le_T : q ≤ T := frontierProg_le_T T hTd hn η (m + 1) ω
      have hs_all_q : ∀ (r : Fin (m + 2)) (i : Fin n),
          Optimization.progressIndex 0 (protocolSparsifiedMsg f A η r.val i ω) ≤ q := fun r i ↦
        hs_le r.val q (fun t j ↦ by
          rw [← congrFun (congrFun (histPrefix_protocolG f A η (Nat.le_of_lt_succ r.isLt) ω) t) j,
            histPrefix_apply]
          exact hg_ih _ j) i
      have hg_old : ∀ (u : Fin (m + 1)) i,
          Optimization.progressIndex 0 (protocolG f A η (m + 2) ω u.castSucc i) ≤ q :=
        fun u i ↦ by rw [protocolG_castSucc]; exact hg_ih u i
      have hfp2 : frontierProg T hTd hn η (m + 2) ω =
          q + frontierStep T hTd hn (η (m + 1) ω) q := rfl
      rcases eq_or_lt_of_le hq_le_T with hq_eq | hq_lt
      · have hfp_eq : frontierProg T hTd hn η (m + 2) ω = q := by
          rw [hfp2, show frontierStep T hTd hn (η (m + 1) ω) q = 0 by simp [frontierStep, hq_eq]]
          ring
        rw [hfp_eq]; refine ⟨fun r i ↦ Fin.lastCases ?_ (fun u ↦ hg_old u i) r,
          fun _ hlt ↦ absurd hlt (by omega)⟩
        rw [protocolG_last]
        exact worker_output_coordProgress_le hA i (gradient (f i)) _ q (fun u ↦ hs_all_q u i)
          (fun y _ ↦ hq_eq ▸ scaledWorker_grad_coordProgress_le_T hTd hlam i y)
      · let i0 : Fin n := ⟨q % n, Nat.mod_lt q (by omega)⟩; let c0 : Fin d := ⟨q - 1, by omega⟩
        by_cases hη0 : η (m + 1) ω i0 c0 ≠ 0
        · have hfp_eq : frontierProg T hTd hn η (m + 2) ω = q + 1 := by
            rw [hfp2, show frontierStep T hTd hn (η (m + 1) ω) q = 1 by
              simp [frontierStep, hq_pos, hq_lt, i0, c0, hη0]]
          rw [hfp_eq]; refine ⟨fun r i ↦ Fin.lastCases ?_
            (fun u ↦ (hg_old u i).trans (Nat.le_succ q)) r,
            fun _ _ r ↦ (Nat.add_sub_cancel q 1).symm ▸ hs_all_q r _⟩
          rw [protocolG_last]; by_cases hi : i = i0
          · subst hi; exact worker_output_coordProgress_le hA i0 (gradient (f i0)) _ (q + 1)
              (fun u ↦ (hs_all_q u i0).trans (Nat.le_succ q)) fun y hy ↦
                scaledWorker_grad_coordProgress_le_of_mod_ne hTd hlam i0 hy
                  (add_one_mod_ne_mod hn q)
          · exact (worker_output_coordProgress_le hA i (gradient (f i)) _ q (fun u ↦ hs_all_q u i)
              fun y hy ↦ scaledWorker_grad_coordProgress_le_of_mod_ne hTd hlam i hy
                (fun h ↦ hi (Fin.ext h.symm))).trans (Nat.le_succ q)
        · push Not at hη0
          have hfp_eq : frontierProg T hTd hn η (m + 2) ω = q := by
            rw [hfp2, show frontierStep T hTd hn (η (m + 1) ω) q = 0 by
              simp [frontierStep, hq_pos, hq_lt, i0, c0, hη0]]; ring
          have hsBar_i0 : ∀ r : Fin (m + 2),
              Optimization.progressIndex 0 (protocolSparsifiedMsg f A η r.val i0 ω) ≤ q - 1 := by
            intro r; refine Fin.lastCases ?_ (fun u ↦ hsBar_ih (Nat.succ_pos m) hq_lt u) r
            simp only [Fin.val_last]
            refine Optimization.progressIndex_zero_le_iff.mpr fun c hc ↦ ?_
            rcases eq_or_lt_of_le hc with hceq | hclt
            · rw [show c = c0 from Fin.ext hceq.symm, protocolSparsifiedMsg_apply, hη0, mul_zero]
            · exact Optimization.apply_eq_zero_of_progressIndex_zero_le
                ((hs_all_q (Fin.last (m + 1)) i0).trans (by omega))
          rw [hfp_eq]; refine ⟨fun r i ↦ Fin.lastCases ?_ (fun u ↦ hg_old u i) r,
            fun _ _ ↦ hsBar_i0⟩
          rw [protocolG_last]; by_cases hi : i = i0
          · subst hi; exact (worker_output_coordProgress_le hA i0 (gradient (f i0)) _ (q - 1)
              hsBar_i0 fun y hy ↦ scaledWorker_grad_coordProgress_pred hTd hn hlam i0 hq_pos rfl
                hy).trans (Nat.sub_le q 1)
          · exact worker_output_coordProgress_le hA i (gradient (f i)) _ q (fun u ↦ hs_all_q u i)
              fun y hy ↦ scaledWorker_grad_coordProgress_le_of_mod_ne hTd hlam i hy
                (fun h ↦ hi (Fin.ext h.symm))
private lemma protocolRun_coordProgress_le_frontierProg {Ω : Type*} {T d n : ℕ} (hT : 1 ≤ T)
    (hTd : T ≤ d) (hn : 2 ≤ n) {L lam : ℝ} (hlam : lam ≠ 0) {A : ProtocolAlg n d}
    (hA : IsZeroRespecting A) (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) (ω : Ω) :
    Optimization.progressIndex 0 (protocolRun (scaledZeroChainWorkerEmbed hTd n L lam) A η k ω) ≤
      frontierProg T hTd hn η k ω := by
  have hg := (protocol_coordProgress_le_frontierProg (L := L) hT hTd hn hlam hA η k ω).1
  rw [protocolRun_eq, coordProgress_le_iff_vecSupp_subset]
  exact ((isZeroRespecting_iff.mp hA).2.2.2.1 k _).trans
    (Set.iUnion₂_subset fun r i ↦ coordProgress_le_iff_vecSupp_subset.mp (hg r i))
private lemma measurable_frontierStep_apply {α : Type*} [MeasurableSpace α] {n d : ℕ} (T : ℕ)
    (hTd : T ≤ d) (hn : 2 ≤ n) {η_m : α → Fin n → Fin d → ℝ} (hη : Measurable η_m) (q : ℕ) :
    Measurable (fun a ↦ frontierStep T hTd hn (η_m a) q) := by
  by_cases hq : 1 ≤ q ∧ q < T
  · simp only [frontierStep, hq]
    exact Measurable.ite (((measurable_pi_apply _).comp ((measurable_pi_apply _).comp hη))
      (measurableSet_singleton (0 : ℝ))).compl measurable_const measurable_const
  · simp only [frontierStep, hq, ↓reduceDIte]; exact measurable_const
private lemma measurable_frontierProg {Ω : Type*} {n d : ℕ} (T : ℕ) (hTd : T ≤ d) (hn : 2 ≤ n)
    (η : ℕ → Ω → Fin n → Fin d → ℝ) (k : ℕ) :
    Measurable[TauCeti.Probability.blockSigma η (Set.Iio k)] (frontierProg T hTd hn η k) := by
  induction k with
  | zero => exact @measurable_const _ _ _ (TauCeti.Probability.blockSigma η (Set.Iio 0)) _
  | succ r ih => cases r with
    | zero => exact @measurable_const _ _ _ (TauCeti.Probability.blockSigma η (Set.Iio 1)) _
    | succ m =>
      let mNext := TauCeti.Probability.blockSigma η (Set.Iio (m + 2))
      have hqm : Measurable[mNext] (frontierProg T hTd hn η (m + 1)) :=
        ih.mono (TauCeti.Probability.blockSigma_mono fun j hj ↦ Nat.lt_succ_of_lt hj) le_rfl
      have hηm : Measurable[mNext] (η (m + 1)) :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := η) (Nat.lt_succ_self (m + 1))
      let _ : MeasurableSpace Ω := mNext; refine hqm.add ?_; rw [← funext fun ω ↦
        sum_ite_frontierProg_eq T hTd hn η (m + 1) ω (frontierStep T hTd hn (η (m + 1) ω))]
      exact Finset.measurable_sum (Finset.range (T + 1)) fun q _ ↦
        Measurable.ite (hqm (measurableSet_singleton q))
          (measurable_frontierStep_apply T hTd hn hηm q) measurable_const
private lemma mgf_frontierProg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T d n : ℕ} (hT : 1 ≤ T) (hTd : T ≤ d) (hn : 2 ≤ n) {p : ℝ}
    (hp : 0 < p) {η : ℕ → Ω → Fin n → Fin d → ℝ} (hη_indep : ProbabilityTheory.iIndepFun η P)
    (hη_meas : ∀ j, Measurable (η j)) (hη_prob : ∀ j i c, P.real {ω | η j ω i c ≠ 0} ≤ p)
    {k : ℕ} (hk : 1 ≤ k) : Integrable (fun ω ↦ Real.exp ((frontierProg T hTd hn η k ω : ℝ) - 1)) P ∧
      ∫ ω, Real.exp ((frontierProg T hTd hn η k ω : ℝ) - 1) ∂P ≤ Real.exp (2 * p * (k : ℝ)) := by
  let F : ℕ → Ω → ℝ := fun r ω ↦ Real.exp ((frontierProg T hTd hn η r ω : ℝ) - 1)
  have hF_blk : ∀ r, Measurable[TauCeti.Probability.blockSigma η (Set.Iio r)] (F r) := fun r ↦ by
    let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma η (Set.Iio r)
    exact Real.continuous_exp.measurable.comp
      ((measurable_from_nat.comp (measurable_frontierProg T hTd hn η r)).sub measurable_const)
  have hF_int : ∀ r, Integrable (F r) P := fun r ↦
    (integrable_const (Real.exp T)).mono'
      ((hF_blk r).mono (TauCeti.Probability.blockSigma_le _ fun j _ ↦ hη_meas j)
        le_rfl).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        have hle : (frontierProg T hTd hn η r ω : ℝ) ≤ T :=
          by exact_mod_cast frontierProg_le_T T hTd hn η r ω
        exact Real.exp_le_exp.mpr (by linarith))
  refine ⟨hF_int k, ?_⟩; obtain ⟨m0, rfl⟩ := Nat.exists_eq_add_of_le' hk; induction m0 with
  | zero =>
    change ∫ ω, Real.exp ((frontierProg T hTd hn η 1 ω : ℝ) - 1) ∂P ≤
      Real.exp (2 * p * ((1 : ℕ) : ℝ))
    simp only [frontierProg, Nat.min_eq_left hT, Nat.cast_one, sub_self, Real.exp_zero,
      integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact Real.one_le_exp (by positivity)
  | succ m ih =>
    let k' := m + 1
    let X : ℕ → Ω → ℝ := fun q ↦ {ω' | frontierProg T hTd hn η k' ω' = q}.indicator (F k')
    let Y : ℕ → Ω → ℝ := fun q ω ↦ Real.exp (frontierStep T hTd hn (η k' ω) q : ℝ)
    have hstep_sum : ∀ ω, F (k' + 1) ω = ∑ q ∈ Finset.range (T + 1), X q ω * Y q ω := fun ω ↦ by
      have hfp : (frontierProg T hTd hn η (k' + 1) ω : ℝ) - 1 =
          ((frontierProg T hTd hn η k' ω : ℝ) - 1) +
            (frontierStep T hTd hn (η k' ω) (frontierProg T hTd hn η k' ω) : ℝ) := by
        dsimp [k', frontierProg]; push_cast; ring
      change Real.exp ((frontierProg T hTd hn η (k' + 1) ω : ℝ) - 1) = _
      rw [hfp, Real.exp_add, ← sum_ite_frontierProg_eq T hTd hn η k' ω fun q ↦ F k' ω * Y q ω]
      exact Finset.sum_congr rfl fun q _ ↦ by
        by_cases h : frontierProg T hTd hn η k' ω = q <;> simp [X, F, h]
    have hm_le := TauCeti.Probability.blockSigma_le (Set.Iio k') fun j _ ↦ hη_meas j
    have hX_blk : ∀ q, Measurable[TauCeti.Probability.blockSigma η (Set.Iio k')] (X q) := fun q ↦
      (hF_blk k').indicator (measurable_frontierProg T hTd hn η k' (measurableSet_singleton q))
    have hY_blk : ∀ q, Measurable[TauCeti.Probability.blockSigma η {k'}] (Y q) := fun q ↦ by
      have hηk : Measurable[TauCeti.Probability.blockSigma η {k'}] (η k') :=
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := η) (Set.mem_singleton k')
      let _ : MeasurableSpace Ω := TauCeti.Probability.blockSigma η {k'}
      exact Real.continuous_exp.measurable.comp
        (measurable_from_nat.comp (measurable_frontierStep_apply T hTd hn hηk q))
    have hX_int : ∀ q, Integrable (X q) P := fun q ↦
      (hF_int k').indicator
        (hm_le _ (measurable_frontierProg T hTd hn η k' (measurableSet_singleton q)))
    have hY_int : ∀ q, Integrable (Y q) P := fun q ↦
      (integrable_const (Real.exp 1)).mono'
        ((hY_blk q).mono (TauCeti.Probability.blockSigma_le _ fun j _ ↦ hη_meas j)
          le_rfl).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (by exact_mod_cast frontierStep_le_one T hTd hn (η k' ω) q))
    have hind_XY : ∀ q, IndepFun (X q) (Y q) P := fun q ↦
      TauCeti.Probability.indepFun_of_measurable_blockSigma
        (hη_indep.precomp Subtype.val_injective) (fun j _ ↦ hη_meas j)
        (Set.disjoint_singleton_right.mpr (Nat.lt_irrefl k')) (hX_blk q) (hY_blk q)
    have hY_le : ∀ q, ∫ ω, Y q ω ∂P ≤ Real.exp (2 * p) := fun q ↦ by
      by_cases hq : 1 ≤ q ∧ q < T
      · let i0 : Fin n := ⟨q % n, Nat.mod_lt q (by omega)⟩
        let c0 : Fin d := ⟨q - 1, by omega⟩; let Eq := {ω : Ω | η k' ω i0 c0 ≠ 0}
        have hmEq : MeasurableSet Eq :=
          (((measurable_pi_apply c0).comp ((measurable_pi_apply i0).comp (hη_meas k')))
            (measurableSet_singleton (0 : ℝ))).compl
        have hY_eq : ∀ ω, Y q ω = 1 + (Real.exp 1 - 1) * Eq.indicator (fun _ ↦ (1 : ℝ)) ω :=
          fun ω ↦ by
            simp only [Y, frontierStep, hq, Eq]; by_cases h : η k' ω i0 c0 ≠ 0 <;> simp [i0, c0, h]
        simp_rw [hY_eq]; rw [integral_add (integrable_const 1)
            (((integrable_const (1 : ℝ)).indicator hmEq).const_mul (Real.exp 1 - 1)),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
          integral_indicator_const (1 : ℝ) hmEq, smul_eq_mul, mul_one]
        have h1 := mul_le_mul (by linarith [Real.exp_one_lt_three] : Real.exp 1 - 1 ≤ 2)
          (hη_prob k' i0 c0) measureReal_nonneg (by norm_num)
        linarith [Real.add_one_le_exp (2 * p)]
      · simp_rw [show ∀ ω, Y q ω = 1 from fun _ ↦ by simp [Y, frontierStep, hq]]
        rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
        exact Real.one_le_exp (by positivity)
    change ∫ ω, F (k' + 1) ω ∂P ≤ Real.exp (2 * p * ((k' + 1 : ℕ) : ℝ))
    rw [integral_congr_ae (Filter.Eventually.of_forall hstep_sum),
      integral_sum_finset (Finset.range (T + 1)) (f := fun q ω ↦ X q ω * Y q ω) fun q _ ↦
        (hind_XY q).integrable_mul (hX_int q) (hY_int q)]
    have hterm_le : ∀ q ∈ Finset.range (T + 1),
        ∫ ω, X q ω * Y q ω ∂P ≤ Real.exp (2 * p) * ∫ ω, X q ω ∂P := fun q _ ↦ by
      rw [(hind_XY q).integral_fun_mul_eq_mul_integral
        (hX_int q).aestronglyMeasurable (hY_int q).aestronglyMeasurable, mul_comm]
      exact mul_le_mul_of_nonneg_right (hY_le q)
        (integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω)
    have hsum_X : (∑ q ∈ Finset.range (T + 1), ∫ ω, X q ω ∂P) = ∫ ω, F k' ω ∂P := by
      rw [← integral_sum_finset (Finset.range (T + 1)) (f := X) fun q _ ↦ hX_int q]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simpa [X, Set.indicator_apply] using sum_ite_frontierProg_eq T hTd hn η k' ω (fun _ ↦ F k' ω)
    calc (∑ q ∈ Finset.range (T + 1), ∫ ω, X q ω * Y q ω ∂P)
        ≤ ∑ q ∈ Finset.range (T + 1), Real.exp (2 * p) * ∫ ω, X q ω ∂P := Finset.sum_le_sum hterm_le
      _ = Real.exp (2 * p) * ∫ ω, F k' ω ∂P := by rw [← Finset.mul_sum, hsum_X]
      _ ≤ Real.exp (2 * p) * Real.exp (2 * p * (k' : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih (Nat.succ_pos m)) (Real.exp_pos _).le
      _ = Real.exp (2 * p * ((k' + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Chernoff tail bound on coordinate discovery along `protocolRun` on the scaled zero-chain
worker objectives: for any `ρ ∈ (0, 1]` and `k ≤ (T - 1 - log(1 / ρ)) / (2 * p)`,
`P(progressIndex 0 (x^k) ≥ T) ≤ ρ`. -/
theorem prob_coordProgress_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T d n : ℕ} (hTd : T ≤ d) (hn : 2 ≤ n) {L lam p ρ : ℝ}
    (hlam : lam ≠ 0) (hp : 0 < p) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {A : ProtocolAlg n d}
    (hA : IsZeroRespecting A) {η : ℕ → Ω → Fin n → Fin d → ℝ}
    (hη_indep : ProbabilityTheory.iIndepFun η P) (hη_meas : ∀ j, Measurable (η j))
    (hη_prob : ∀ j i c, P.real {ω | η j ω i c ≠ 0} ≤ p) {k : ℕ}
    (hk : (k : ℝ) ≤ ((T : ℝ) - 1 - Real.log (1 / ρ)) / (2 * p)) :
    P.real {ω | T ≤ Optimization.progressIndex 0
      (protocolRun (scaledZeroChainWorkerEmbed hTd n L lam) A η k ω)} ≤ ρ := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hlog_nn : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ0).mpr hρ1)
    have hneg : ((0 : ℕ) : ℝ) - 1 - Real.log (1 / ρ) < 0 := by push_cast; linarith
    exact absurd (lt_of_le_of_lt hk (div_neg_of_neg_of_pos hneg (by positivity)))
      (not_lt_of_ge (Nat.cast_nonneg k))
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [show {ω | T ≤ Optimization.progressIndex 0
          (protocolRun (scaledZeroChainWorkerEmbed hTd n L lam) A η 0 ω)} = ∅ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hle0 := protocolRun_coordProgress_le_frontierProg (L := L) hT hTd hn hlam hA η 0 ω
        simp only [frontierProg] at hle0; omega, measureReal_empty]
      exact hρ0.le
    · obtain ⟨hF_int, hmgf⟩ := mgf_frontierProg_le hT hTd hn hp hη_indep hη_meas hη_prob hk_pos
      have hsub : {ω | T ≤ Optimization.progressIndex 0
          (protocolRun (scaledZeroChainWorkerEmbed hTd n L lam) A η k ω)} ⊆
          {ω | Real.exp ((T : ℝ) - 1) ≤ Real.exp ((frontierProg T hTd hn η k ω : ℝ) - 1)} :=
        fun ω hω ↦ Real.exp_le_exp.mpr (by
          have h1 : (T : ℝ) ≤ frontierProg T hTd hn η k ω := by
            exact_mod_cast hω.trans
              (protocolRun_coordProgress_le_frontierProg (L := L) hT hTd hn hlam hA η k ω)
          linarith)
      have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hF_int (Real.exp ((T : ℝ) - 1))
      have htail : P.real {ω | Real.exp ((T : ℝ) - 1) ≤
          Real.exp ((frontierProg T hTd hn η k ω : ℝ) - 1)} ≤
          Real.exp (2 * p * (k : ℝ) - ((T : ℝ) - 1)) := by
        rw [Real.exp_sub (2 * p * (k : ℝ)) ((T : ℝ) - 1), le_div_iff₀' (Real.exp_pos _)]
        exact hmarkov.trans hmgf
      have hexp_le : 2 * p * (k : ℝ) - ((T : ℝ) - 1) ≤ Real.log ρ := by
        have h2p := (le_div_iff₀' (by positivity : 0 < 2 * p)).mp hk
        rw [one_div, Real.log_inv] at h2p; linarith
      exact (measureReal_mono hsub).trans
        (htail.trans ((Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log hρ0)))

/-- Universal threshold constant `\bar{c} = 29184` in the communication lower bounds. -/
def lowerBoundCBar : ℝ := 29184
theorem lowerBoundCBar_def : lowerBoundCBar = 29184 := by unfold lowerBoundCBar; rfl
theorem lowerBoundCBar_pos : 0 < lowerBoundCBar := by rw [lowerBoundCBar_def]; norm_num
/-- Universal rate constant `\hat{c} = 1 / 14592` in the communication lower bounds. -/
noncomputable def lowerBoundCHat : ℝ := 1 / 14592
theorem lowerBoundCHat_def : lowerBoundCHat = 1 / 14592 := by unfold lowerBoundCHat; rfl
theorem lowerBoundCHat_pos : 0 < lowerBoundCHat := by rw [lowerBoundCHat_def]; norm_num
private lemma floor_pos_of_gap {L δ0 ε : ℝ} (hε : 0 < ε) (hgap : lowerBoundCBar * ε < L * δ0) :
    0 < ⌊L * δ0 / (3648 * ε)⌋₊ := by
  rw [lowerBoundCBar_def] at hgap
  have h8 : (8 : ℝ) < L * δ0 / (3648 * ε) := by rw [lt_div_iff₀ (by positivity)]; linarith
  exact Nat.floor_pos.mpr (by linarith)
private lemma measurable_progressIndex_zero (d : ℕ) :
    Measurable (Optimization.progressIndex (d := d) 0) := by
  have heq : Optimization.progressIndex (d := d) 0 = fun x ↦
      Finset.univ.sup fun j : Fin d ↦ if x j = 0 then (0 : ℕ) else j.val + 1 := funext fun x ↦
    le_antisymm (Optimization.progressIndex_zero_le_iff.mpr fun j hj ↦ by
      by_contra hne
      have hle := Finset.le_sup (f := fun k : Fin d ↦ if x k = 0 then (0 : ℕ) else k.val + 1)
        (Finset.mem_univ j)
      simp only [hne, ↓reduceIte] at hle; omega)
      (Finset.sup_le fun j _ ↦ by
        split_ifs with h0
        · exact Nat.zero_le _
        · exact Optimization.le_progressIndex_of_abs_lt (abs_pos.mpr h0))
  rw [heq]; refine Finset.induction_on (s := (Finset.univ : Finset (Fin d))) measurable_const ?_
  intro a s _ ih
  rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
      (insert a s).sup fun j ↦ if x j = 0 then (0 : ℕ) else j.val + 1) = fun x ↦
        max (if x a = 0 then 0 else a.val + 1) (s.sup fun j ↦ if x j = 0 then 0 else j.val + 1)
      from funext fun _ ↦ Finset.sup_insert]
  exact (Measurable.ite (((measurable_pi_apply a).comp
    (PiLp.continuous_ofLp 2 _).measurable) (measurableSet_singleton 0))
    measurable_const measurable_const).max ih

/-- Ambient-dimension (`d ≥ ⌊L * δ^0 / (3648 * ε)⌋₊`) explicit-constant lower bound for any
zero-respecting algorithm `A ∈ 𝒜_{zr}` under across-iteration independent coordinate retention
probabilities at most `p`. -/
theorem theorem_lower_bound_generic_embed {n d : ℕ} (hn : 2 ≤ n) {p L δ0 ε : ℝ} (hp : 0 < p)
    (hL : 0 < L) (hδ0 : 0 < δ0) (hε : 0 < ε) (hgap : lowerBoundCBar * ε < L * δ0)
    (hd : ⌊L * δ0 / (3648 * ε)⌋₊ ≤ d) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (f_worker : Fin n → EuclideanSpace ℝ (Fin d) → ℝ),
      InFuncClass δ0 L f ∧ f = avgObj f_worker ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (A : ProtocolAlg n d), IsZeroRespecting A → ∀ (η : ℕ → Ω → Fin n → Fin d → ℝ),
          ProbabilityTheory.iIndepFun η P → (∀ j, Measurable (η j)) →
          (∀ j i c, P.real {ω | η j ω i c ≠ 0} ≤ p) →
          ∀ k : ℕ, (k : ℝ) ≤ lowerBoundCHat * (L * δ0 / (p * ε)) →
            Integrable (fun ω ↦ ‖gradient f (protocolRun f_worker A η k ω)‖ ^ 2) P ∧
              ε < ∫ ω, ‖gradient f (protocolRun f_worker A η k ω)‖ ^ 2 ∂P := by
  set x := L * δ0 / (3648 * ε)
  have hx_gt8 : 8 < x := by
    rw [lowerBoundCBar_def] at hgap; rw [lt_div_iff₀ (by positivity : 0 < 3648 * ε)]; linarith
  set T := ⌊x⌋₊; have hTd : T ≤ d := hd
  set lam := Real.sqrt (2 * ε) * 152 / L; have hlam : 0 < lam := by positivity
  have hlam_sq : lam ^ 2 = 2 * ε * 152 ^ 2 / L ^ 2 := by
    dsimp [lam]; rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hT_le : (T : ℝ) ≤ δ0 * 152 / (L * lam ^ 2 * 12) := by
    rw [show δ0 * 152 / (L * lam ^ 2 * 12) = x by dsimp [x]; rw [hlam_sq]; field_simp; ring]
    exact Nat.floor_le (by positivity)
  obtain ⟨hfc, hgrad_ub, hgrad_lb⟩ := scaledZeroChainEmbed_inFuncClass_and_bounds hTd hL hlam hT_le
  refine ⟨scaledZeroChainEmbed hTd L lam, scaledZeroChainWorkerEmbed hTd n L lam,
    hfc, (avgObj_scaledZeroChainWorkerEmbed hTd (by omega) L lam).symm, ?_⟩
  intro Ω _ P _ A hA η hη_indep hη_meas hη_prob k hk
  set f := scaledZeroChainEmbed hTd L lam; set fw := scaledZeroChainWorkerEmbed hTd n L lam
  have hx_meas : Measurable (protocolRun fw A η k) := measurable_protocolRun fw hA hη_meas k
  have hint : Integrable (fun ω ↦ ‖gradient f (protocolRun fw A η k ω)‖ ^ 2) P :=
    (integrable_const ((L * lam / 152) ^ 2 * ((T : ℝ) * 23 ^ 2))).mono'
      ((((TauCeti.measurable_gradient f).comp hx_meas).norm).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hgrad_ub _)
  refine ⟨hint, ?_⟩
  have hlog3_lt2 : Real.log (1 / (1 / 3 : ℝ)) < 2 := by
    norm_num; rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h2 : (2 : ℝ) < Real.exp 1 := by
      simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hk_chernoff : (k : ℝ) ≤ ((T : ℝ) - 1 - Real.log (1 / (1 / 3 : ℝ))) / (2 * p) := by
    rw [lowerBoundCHat_def] at hk
    have h1 : (k : ℝ) ≤ (x / 2) / (2 * p) :=
      hk.trans (le_of_eq (by dsimp [x]; field_simp [hp.ne', hε.ne']; ring))
    have hT_gt := Nat.lt_floor_add_one x
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hprob_ge := prob_coordProgress_ge_le (L := L) hTd hn hlam.ne' hp (by norm_num)
    (by norm_num) hA hη_indep hη_meas hη_prob hk_chernoff
  let E : Set Ω := {ω | Optimization.progressIndex 0 (protocolRun fw A η k ω) < T}
  have hmE : MeasurableSet E := by
    change MeasurableSet ((Optimization.progressIndex 0 ∘ protocolRun fw A η k) ⁻¹'
      {u : ℕ | u < T})
    exact ((measurable_progressIndex_zero d).comp hx_meas)
      (trivial : MeasurableSet {u : ℕ | u < T})
  have hprob_E : 2 / 3 ≤ P.real E := by
    have hc : P.real Eᶜ ≤ 1 / 3 :=
      (show Eᶜ = {ω | T ≤ Optimization.progressIndex 0 (protocolRun fw A η k ω)} by
        ext ω; simp [E]) ▸ hprob_ge
    have hsum : P.real E + P.real Eᶜ = 1 := by rw [measureReal_compl hmE, probReal_univ]; ring
    linarith
  have h2eps : L ^ 2 * lam ^ 2 / 152 ^ 2 = 2 * ε := by rw [hlam_sq]; field_simp [hL.ne']
  calc ε < (2 / 3) * (2 * ε) := by linarith
    _ ≤ P.real E * (2 * ε) := mul_le_mul_of_nonneg_right hprob_E (by positivity)
    _ = ∫ _ω in E, (2 * ε) ∂P := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ω in E, ‖gradient f (protocolRun fw A η k ω)‖ ^ 2 ∂P :=
        setIntegral_mono_on (integrable_const (2 * ε)).integrableOn hint.integrableOn hmE
          fun ω hω ↦ (h2eps ▸ hgrad_lb _ ((progressIndex_truncVec_le hTd _).trans_lt hω)).le
    _ ≤ ∫ ω, ‖gradient f (protocolRun fw A η k ω)‖ ^ 2 ∂P :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- Existential universal-constant formulation of the generic communication lower bound under
across-iteration independent coordinate retention probabilities at most `p`. -/
theorem theorem_lower_bound_generic :
    ∃ cBar > (0 : ℝ), ∃ cHat > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n → ∀ {p L δ0 ε : ℝ},
      0 < p → 0 < L → 0 < δ0 → 0 < ε → cBar * ε < L * δ0 → ∃ (T : ℕ), 0 < T ∧
        ∀ (A : ProtocolAlg n T), IsZeroRespecting A →
          ∃ (f : EuclideanSpace ℝ (Fin T) → ℝ) (f_worker : Fin n → EuclideanSpace ℝ (Fin T) → ℝ),
            InFuncClass δ0 L f ∧ f = avgObj f_worker ∧
            ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (η : ℕ → Ω → Fin n → Fin T → ℝ),
              ProbabilityTheory.iIndepFun η P → (∀ j, Measurable (η j)) →
              (∀ j i c, P.real {ω | η j ω i c ≠ 0} ≤ p) →
              ∀ k : ℕ, (k : ℝ) ≤ cHat * (L * δ0 / (p * ε)) →
                Integrable (fun ω ↦ ‖gradient f (protocolRun f_worker A η k ω)‖ ^ 2) P ∧
                  ε < ∫ ω, ‖gradient f (protocolRun f_worker A η k ω)‖ ^ 2 ∂P := by
  refine ⟨lowerBoundCBar, lowerBoundCBar_pos, lowerBoundCHat, lowerBoundCHat_pos, ?_⟩
  intro n hn p L δ0 ε hp hL hδ0 hε hgap
  obtain ⟨f, fw, hfc, havg, hlb⟩ := theorem_lower_bound_generic_embed hn hp hL hδ0 hε hgap le_rfl
  exact ⟨_, floor_pos_of_gap hε hgap, fun A hA ↦ ⟨f, fw, hfc, havg,
    fun {Ω} _ P _ η h1 h2 h3 k hk ↦ hlb P A hA η h1 h2 h3 k hk⟩⟩

/-! ### 4. Bernoulli coordinate sparsifier and lower bounds for `𝕌(ω)` and `𝔹(α)` -/

/-- Sample space `ℕ → Fin n → Fin d → Bool` of independent coordinate-retention coins across rounds
`k : ℕ`, workers `i : Fin n`, and coordinates `c : Fin d`. -/
abbrev BernoulliComprSpace (n d : ℕ) : Type := ℕ → Fin n → Fin d → Bool

/-- Multiplicative coordinate mask `p⁻¹ * 1_{ω k i c = true}` of the unbiased `Bernoulli(p)`
coordinate sparsifier. -/
noncomputable def bernoulliCoordMask {n d : ℕ} (p : ℝ) (ω : BernoulliComprSpace n d) (k : ℕ)
    (i : Fin n) (c : Fin d) : ℝ := if ω k i c then p⁻¹ else 0
@[simp] theorem bernoulliCoordMask_apply {n d : ℕ} (p : ℝ) (ω : BernoulliComprSpace n d) (k : ℕ)
    (i : Fin n) (c : Fin d) : bernoulliCoordMask p ω k i c = if ω k i c then p⁻¹ else 0 := by
  unfold bernoulliCoordMask; rfl

/-- Unbiased `Bernoulli(p)` coordinate-sparsification compressor `[C_i^k(x)]_c = x_c * η_{i,c}^k`
for round `k` and worker `i`. -/
noncomputable def bernoulliCoordCompressor {n d : ℕ} (p : ℝ) (k : ℕ) (i : Fin n) :
    Compressor (BernoulliComprSpace n d) d := fun ω x ↦ maskVec x (bernoulliCoordMask p ω k i)
theorem bernoulliCoordCompressor_eq_maskVec {n d : ℕ} (p : ℝ) (k : ℕ) (i : Fin n)
    (ω : BernoulliComprSpace n d) (x : EuclideanSpace ℝ (Fin d)) :
    bernoulliCoordCompressor p k i ω x = maskVec x (bernoulliCoordMask p ω k i) := by
  unfold bernoulliCoordCompressor; rfl
@[simp] theorem bernoulliCoordCompressor_apply {n d : ℕ} (p : ℝ) (k : ℕ) (i : Fin n)
    (ω : BernoulliComprSpace n d) (x : EuclideanSpace ℝ (Fin d)) (c : Fin d) :
    bernoulliCoordCompressor p k i ω x c = x c * (if ω k i c then p⁻¹ else 0) := by
  rw [bernoulliCoordCompressor_eq_maskVec, maskVec_apply, bernoulliCoordMask_apply]
private noncomputable abbrev bernoulliSingleMeasure (d : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    Measure (Fin d → Bool) :=
  Measure.infinitePi fun _ : Fin d ↦ ProbabilityTheory.bernoulliMeasure true false p
private noncomputable abbrev bernoulliRoundMeasure (n d : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    Measure (Fin n → Fin d → Bool) := Measure.infinitePi fun _ : Fin n ↦ bernoulliSingleMeasure d p

/-- Infinite-product probability measure of i.i.d. `Bernoulli(p)` coordinate-retention indicators
across rounds `k : ℕ`, workers `i : Fin n`, and coordinates `c : Fin d`. -/
noncomputable def bernoulliComprMeasure (n d : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    Measure (BernoulliComprSpace n d) := Measure.infinitePi fun _ : ℕ ↦ bernoulliRoundMeasure n d p
instance instIsProbabilityMeasureBernoulliCompr (n d : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliComprMeasure n d p) := by
  unfold bernoulliComprMeasure; infer_instance
private lemma measurableSet_bool_true {α : Type*} [MeasurableSpace α] {g : α → Bool}
    (hg : Measurable g) : MeasurableSet {a | g a = true} := hg (measurableSet_singleton true)
private lemma bernoulliSingleMeasure_real_true (d : ℕ) (pUnit : Set.Icc (0 : ℝ) 1) (c : Fin d) :
    (bernoulliSingleMeasure d pUnit).real {b : Fin d → Bool | b c = true} = (pUnit : ℝ) := by
  have hmap := Measure.infinitePi_map_eval
    (fun _ : Fin d ↦ ProbabilityTheory.bernoulliMeasure true false pUnit) c
  have hpi : Measurable (fun b : Fin d → Bool ↦ b c) := measurable_pi_apply c
  have h1 : (bernoulliSingleMeasure d pUnit).real ((fun b : Fin d → Bool ↦ b c) ⁻¹' {true}) =
      (Measure.map (fun b : Fin d → Bool ↦ b c) (bernoulliSingleMeasure d pUnit)).real {true} := by
    simp only [Measure.real, Measure.map_apply hpi (measurableSet_singleton true)]
  change (bernoulliSingleMeasure d pUnit).real ((fun b : Fin d → Bool ↦ b c) ⁻¹' {true}) = _
  rw [h1, hmap]; simp

/-- Unbiasedness in `𝕌(ω_param)`, within-round and across-call mutual independence, identical
single-point and finite-tuple distributions across `(k, i)`, and coordinate retention probability
`p = (ω_param + 1)⁻¹` for `bernoulliCoordCompressor`. -/
theorem bernoulliCoordCompressor_properties (n d : ℕ) {ω_param : ℝ} (hω : 0 ≤ ω_param) :
    let p := (ω_param + 1)⁻¹
    let pUnit : Set.Icc (0 : ℝ) 1 := ⟨p, by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
    let P := bernoulliComprMeasure n d pUnit
    (∀ k i, IsUnbiasedCompressor P ω_param (bernoulliCoordCompressor p k i)) ∧
      (∀ k, AreIndependentCompressors P (bernoulliCoordCompressor p k)) ∧
      (∀ x : ℕ × Fin n → EuclideanSpace ℝ (Fin d), ProbabilityTheory.iIndepFun
        (fun (ki : ℕ × Fin n) ω ↦ bernoulliCoordCompressor p ki.1 ki.2 ω (x ki)) P) ∧
      ProbabilityTheory.iIndepFun (fun k (ω : BernoulliComprSpace n d) ↦ bernoulliCoordMask p ω k)
        P ∧ (∀ k, Measurable (fun ω : BernoulliComprSpace n d ↦ bernoulliCoordMask p ω k)) ∧
      (∀ k i c, P.real {ω | bernoulliCoordMask p ω k i c ≠ 0} = p) ∧
      (∀ k₁ k₂ i₁ i₂ x, ProbabilityTheory.IdentDistrib
        (fun ω ↦ bernoulliCoordCompressor p k₁ i₁ ω x)
        (fun ω ↦ bernoulliCoordCompressor p k₂ i₂ ω x) P P) ∧
      (∀ k₁ k₂ i₁ i₂ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin d)),
        ProbabilityTheory.IdentDistrib
          (fun ω r ↦ bernoulliCoordCompressor p k₁ i₁ ω (u r))
          (fun ω r ↦ bernoulliCoordCompressor p k₂ i₂ ω (u r)) P P) := by
  intro p pUnit P; have hp0 : 0 < p := by positivity
  have heval_meas : ∀ (k : ℕ) (i : Fin n), Measurable (fun ω : BernoulliComprSpace n d ↦ ω k i) :=
    fun k i ↦ (measurable_pi_apply i).comp (measurable_pi_apply k)
  have hmap_ki : ∀ (k : ℕ) (i : Fin n),
      Measure.map (fun ω : BernoulliComprSpace n d ↦ ω k i) P = bernoulliSingleMeasure d pUnit := by
    intro k i
    have h1 : Measure.map (fun ω : BernoulliComprSpace n d ↦ ω k) P =
        bernoulliRoundMeasure n d pUnit := by
      unfold P bernoulliComprMeasure; exact Measure.infinitePi_map_eval _ k
    change Measure.map ((fun w ↦ w i) ∘ (fun ω ↦ ω k)) P = _
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply k), h1]
    exact Measure.infinitePi_map_eval _ i
  have hm_true : ∀ k i c, MeasurableSet {ω : BernoulliComprSpace n d | ω k i c = true} :=
    fun k i c ↦ measurableSet_bool_true ((measurable_pi_apply c).comp (heval_meas k i))
  have hprob_true : ∀ k i c, P.real {ω : BernoulliComprSpace n d | ω k i c = true} = p :=
    fun k i c ↦ by
      have hmc : MeasurableSet {b : Fin d → Bool | b c = true} :=
        measurableSet_bool_true (measurable_pi_apply c)
      change P.real ((fun ω ↦ ω k i) ⁻¹' {b : Fin d → Bool | b c = true}) = (pUnit : ℝ)
      rw [← bernoulliSingleMeasure_real_true d pUnit c, ← hmap_ki k i]
      simp only [Measure.real, Measure.map_apply (heval_meas k i) hmc]
  have hstep_meas : ∀ x : EuclideanSpace ℝ (Fin d),
      Measurable (fun b : Fin d → Bool ↦ maskVec x fun c ↦ if b c then p⁻¹ else 0) := fun x ↦
    measurable_maskVec measurable_const (measurable_pi_iff.mpr fun c ↦
      Measurable.ite (measurableSet_bool_true (measurable_pi_apply c))
        measurable_const measurable_const)
  have hident_ki : ∀ k₁ k₂ i₁ i₂, ProbabilityTheory.IdentDistrib
      (fun ω : BernoulliComprSpace n d ↦ ω k₁ i₁)
      (fun ω : BernoulliComprSpace n d ↦ ω k₂ i₂) P P := fun k₁ k₂ i₁ i₂ ↦
    ⟨(heval_meas k₁ i₁).aemeasurable, (heval_meas k₂ i₂).aemeasurable,
      by rw [hmap_ki k₁ i₁, hmap_ki k₂ i₂]⟩
  have hident_single : ∀ k₁ k₂ i₁ i₂ x, ProbabilityTheory.IdentDistrib
      (fun ω ↦ bernoulliCoordCompressor p k₁ i₁ ω x)
      (fun ω ↦ bernoulliCoordCompressor p k₂ i₂ ω x) P P := fun k₁ k₂ i₁ i₂ x ↦
    (hident_ki k₁ k₂ i₁ i₂).comp (hstep_meas x)
  have hident_fin : ∀ k₁ k₂ i₁ i₂ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin d)),
      ProbabilityTheory.IdentDistrib
        (fun ω r ↦ bernoulliCoordCompressor p k₁ i₁ ω (u r))
        (fun ω r ↦ bernoulliCoordCompressor p k₂ i₂ ω (u r)) P P := fun k₁ k₂ i₁ i₂ m u ↦
    (hident_ki k₁ k₂ i₁ i₂).comp (measurable_pi_iff.mpr fun r ↦ hstep_meas (u r))
  have hunb : ∀ k i, IsUnbiasedCompressor P ω_param (bernoulliCoordCompressor p k i) := fun k i ↦
    isUnbiasedCompressor_iff.mpr ⟨hω, fun x ↦ by
      let E : Fin d → Set (BernoulliComprSpace n d) := fun c ↦ {ω | ω k i c = true}
      have hC_meas : Measurable (fun ω ↦ bernoulliCoordCompressor p k i ω x) := by
        rw [show (fun ω ↦ bernoulliCoordCompressor p k i ω x) =
          (fun b : Fin d → Bool ↦ maskVec x fun c ↦ if b c then p⁻¹ else 0) ∘ fun ω ↦ ω k i by
            ext ω c; simp]
        exact (hstep_meas x).comp (heval_meas k i)
      have hsq : ∀ ω, ‖bernoulliCoordCompressor p k i ω x‖ ^ 2 =
          ∑ c : Fin d, (E c).indicator (fun _ ↦ (p⁻¹) ^ 2 * ‖x c‖ ^ 2) ω := fun ω ↦ by
        rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        cases h : ω k i c <;> simp [E, h, mul_pow, mul_comm]
      have hint_sq : Integrable (fun ω ↦ ‖bernoulliCoordCompressor p k i ω x‖ ^ 2) P := by
        simp_rw [hsq]; exact integrable_sum_finset Finset.univ fun c _ ↦
          (integrable_const _).indicator (hm_true k i c)
      have hL2 : MemLp (fun ω ↦ bernoulliCoordCompressor p k i ω x) 2 P :=
        (memLp_two_iff_integrable_sq_norm hC_meas.aestronglyMeasurable).mpr hint_sq
      have hmean : ∫ ω, bernoulliCoordCompressor p k i ω x ∂P = x := by
        ext j
        let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single j 1)
        have hproj : ∀ z, proj z = z j := fun z ↦ by simp [proj, EuclideanSpace.inner_single_left]
        rw [← hproj (∫ ω, bernoulliCoordCompressor p k i ω x ∂P),
          ← proj.integral_comp_comm (hL2.integrable one_le_two)]
        have hcoord : ∀ ω, proj (bernoulliCoordCompressor p k i ω x) =
            (E j).indicator (fun _ ↦ x j * p⁻¹) ω := fun ω ↦ by
          rw [hproj, bernoulliCoordCompressor_apply]; cases h : ω k i j <;> simp [E, h]
        simp_rw [hcoord]; rw [integral_indicator_const _ (hm_true k i j),
          show P.real (E j) = p from hprob_true k i j, smul_eq_mul]; field_simp [hp0.ne']
      have hsq_int : ∫ ω, ‖bernoulliCoordCompressor p k i ω x‖ ^ 2 ∂P =
          (ω_param + 1) * ‖x‖ ^ 2 := by
        simp_rw [hsq]; rw [integral_sum_finset Finset.univ
          (f := fun c ω ↦ (E c).indicator (fun _ ↦ (p⁻¹) ^ 2 * ‖x c‖ ^ 2) ω)
          fun c _ ↦ (integrable_const _).indicator (hm_true k i c)]
        have hterm_int : ∀ c : Fin d,
            ∫ ω, (E c).indicator (fun _ ↦ (p⁻¹) ^ 2 * ‖x c‖ ^ 2) ω ∂P =
              (ω_param + 1) * ‖x c‖ ^ 2 := fun c ↦ by
          rw [integral_indicator_const _ (hm_true k i c),
            show P.real (E c) = p from hprob_true k i c,
            smul_eq_mul]; dsimp [p]; field_simp
        simp_rw [hterm_int, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
      have hvd := variance_decomp hL2 0; rw [hmean] at hvd; simp only [sub_zero] at hvd
      exact ⟨hL2, hmean, by linarith⟩⟩
  have hind_all : ∀ x : ℕ × Fin n → EuclideanSpace ℝ (Fin d), ProbabilityTheory.iIndepFun
      (fun (ki : ℕ × Fin n) ω ↦ bernoulliCoordCompressor p ki.1 ki.2 ω (x ki)) P := fun x ↦ by
    unfold P bernoulliComprMeasure
    exact ProbabilityTheory.iIndepFun_uncurry_infinitePi'
      (fun (_ : ℕ) (_ : Fin n) ↦ bernoulliSingleMeasure d pUnit)
      (X := fun k i b ↦ maskVec (x (k, i)) fun c ↦ if b c then p⁻¹ else 0) fun k i ↦
        hstep_meas (x (k, i))
  have hind_round : ∀ k, AreIndependentCompressors P (bernoulliCoordCompressor p k) := fun k ↦
    areIndependentCompressors_iff.mpr fun x ↦
      (hind_all fun ki ↦ x ki.2).precomp (fun _ _ h ↦ (Prod.mk.inj h).2)
  have hmask_step_meas : Measurable
      (fun w : Fin n → Fin d → Bool ↦ fun i c ↦ if w i c then p⁻¹ else (0 : ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun c ↦
      Measurable.ite
        (measurableSet_bool_true ((measurable_pi_apply c).comp (measurable_pi_apply i)))
        measurable_const measurable_const
  have hη_indep : ProbabilityTheory.iIndepFun
      (fun k (ω : BernoulliComprSpace n d) ↦ bernoulliCoordMask p ω k) P := by
    unfold P bernoulliComprMeasure
    exact ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ hmask_step_meas)
  exact ⟨hunb, hind_round, hind_all, hη_indep, fun k ↦ hmask_step_meas.comp (measurable_pi_apply k),
    fun k i c ↦ by
      rw [show {ω : BernoulliComprSpace n d | bernoulliCoordMask p ω k i c ≠ 0} =
        {ω | ω k i c = true} by ext ω; cases h : ω k i c <;> simp [h, hp0.ne']]
      exact hprob_true k i c,
    hident_single, hident_fin⟩

/-- Ambient-dimension (`d ≥ ⌊L * δ^0 / (3648 * ε)⌋₊`) explicit-constant iteration lower bound for
zero-respecting algorithms communicating via mutually independent identically distributed unbiased
compressors in `𝕌(ω_param)`. -/
theorem theorem_lower_bound_embed {n d : ℕ} (hn : 2 ≤ n) {ω_param L δ0 ε : ℝ} (hω : 0 ≤ ω_param)
    (hL : 0 < L) (hδ0 : 0 < δ0) (hε : 0 < ε) (hgap : lowerBoundCBar * ε < L * δ0)
    (hd : ⌊L * δ0 / (3648 * ε)⌋₊ ≤ d) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (f_worker : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C : ℕ → Fin n → Compressor Ω d), InFuncClass δ0 L f ∧ f = avgObj f_worker ∧
      (∀ k i, IsUnbiasedCompressor P ω_param (C k i)) ∧ (∀ k, AreIndependentCompressors P (C k)) ∧
      (∀ x : ℕ × Fin n → EuclideanSpace ℝ (Fin d),
        ProbabilityTheory.iIndepFun (fun (ki : ℕ × Fin n) ω ↦ C ki.1 ki.2 ω (x ki)) P) ∧
      (∀ k₁ k₂ i₁ i₂ x, ProbabilityTheory.IdentDistrib
        (fun ω ↦ C k₁ i₁ ω x) (fun ω ↦ C k₂ i₂ ω x) P P) ∧
      (∀ k₁ k₂ i₁ i₂ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin d)),
        ProbabilityTheory.IdentDistrib
          (fun ω r ↦ C k₁ i₁ ω (u r)) (fun ω r ↦ C k₂ i₂ ω (u r)) P P) ∧
      ∀ (A : ProtocolAlg n d), IsZeroRespecting A →
        ∀ k : ℕ, (k : ℝ) ≤ lowerBoundCHat * ((ω_param + 1) * L * δ0 / ε) →
          Integrable (fun ω ↦ ‖gradient f (protocolComprRun f_worker A C k ω)‖ ^ 2) P ∧
            ε < ∫ ω, ‖gradient f (protocolComprRun f_worker A C k ω)‖ ^ 2 ∂P := by
  let p := (ω_param + 1)⁻¹; have hp : 0 < p := by positivity
  obtain ⟨f, fw, hfc, havg, hgen⟩ := theorem_lower_bound_generic_embed hn hp hL hδ0 hε hgap hd
  let pUnit : Set.Icc (0 : ℝ) 1 := ⟨p, hp.le, inv_le_one_of_one_le₀ (by linarith)⟩
  let P := bernoulliComprMeasure n d pUnit
  obtain ⟨hunb, hind_r, hind_all, hη_indep, hη_meas, hη_prob, hident1, hidentm⟩ :=
    bernoulliCoordCompressor_properties n d hω
  refine ⟨f, fw, BernoulliComprSpace n d, inferInstance, P, inferInstance,
    bernoulliCoordCompressor p, hfc, havg, hunb, hind_r, hind_all, hident1, hidentm,
    fun A hA k hk ↦ ?_⟩
  have hk' : (k : ℝ) ≤ lowerBoundCHat * (L * δ0 / (p * ε)) :=
    hk.trans_eq (by dsimp [p]; field_simp [hε.ne'])
  have hres := hgen P A hA (fun j ω ↦ bernoulliCoordMask p ω j) hη_indep hη_meas
    (fun j i c ↦ (hη_prob j i c).le) k hk'
  rwa [funext (protocolComprRun_eq_protocolRun fw A _ _
    (fun j i ω s ↦ bernoulliCoordCompressor_eq_maskVec p j i ω s) k)]

/-- Existential universal-constant formulation of the distributed communication lower bound for
independent identically distributed unbiased compressors in `𝕌(ω_param)`. -/
theorem theorem_lower_bound :
    ∃ cBar > (0 : ℝ), ∃ cHat > (0 : ℝ), ∀ {n : ℕ}, 2 ≤ n → ∀ {ω_param L δ0 ε : ℝ},
      0 ≤ ω_param → 0 < L → 0 < δ0 → 0 < ε → cBar * ε < L * δ0 → ∃ (T : ℕ), 0 < T ∧
        ∀ (A : ProtocolAlg n T), IsZeroRespecting A →
          ∃ (f : EuclideanSpace ℝ (Fin T) → ℝ) (f_worker : Fin n → EuclideanSpace ℝ (Fin T) → ℝ)
            (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
            (C : ℕ → Fin n → Compressor Ω T),
            InFuncClass δ0 L f ∧ f = avgObj f_worker ∧
            (∀ k i, IsUnbiasedCompressor P ω_param (C k i)) ∧
            (∀ k, AreIndependentCompressors P (C k)) ∧
            (∀ x : ℕ × Fin n → EuclideanSpace ℝ (Fin T),
              ProbabilityTheory.iIndepFun (fun (ki : ℕ × Fin n) ω ↦ C ki.1 ki.2 ω (x ki)) P) ∧
            (∀ k₁ k₂ i₁ i₂ x, ProbabilityTheory.IdentDistrib
              (fun ω ↦ C k₁ i₁ ω x) (fun ω ↦ C k₂ i₂ ω x) P P) ∧
            (∀ k₁ k₂ i₁ i₂ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin T)),
              ProbabilityTheory.IdentDistrib
                (fun ω r ↦ C k₁ i₁ ω (u r)) (fun ω r ↦ C k₂ i₂ ω (u r)) P P) ∧
            ∀ k : ℕ, (k : ℝ) ≤ cHat * ((ω_param + 1) * L * δ0 / ε) →
              Integrable (fun ω ↦ ‖gradient f (protocolComprRun f_worker A C k ω)‖ ^ 2) P ∧
                ε < ∫ ω, ‖gradient f (protocolComprRun f_worker A C k ω)‖ ^ 2 ∂P := by
  refine ⟨lowerBoundCBar, lowerBoundCBar_pos, lowerBoundCHat, lowerBoundCHat_pos, ?_⟩
  intro n hn ω_param L δ0 ε hω hL hδ0 hε hgap
  obtain ⟨f, fw, Ω, mΩ, P, hP, C, hfc, havg, hunb, hind_r, hind_all, hid1, hidm, hlb⟩ :=
    theorem_lower_bound_embed hn hω hL hδ0 hε hgap le_rfl
  exact ⟨_, floor_pos_of_gap hε hgap, fun A hA ↦ ⟨f, fw, Ω, mΩ, P, hP, C, hfc, havg, hunb,
    hind_r, hind_all, hid1, hidm, hlb A hA⟩⟩

/-- Main-text lower bound under `L`-smoothness, lower-boundedness (`initGap ≤ δ^0`), and mutually
independent identically distributed unbiased compressors in `𝕌(ω_param)`: no zero-respecting
downlink-compressed algorithm reaches an `ε`-stationary point before
`lowerBoundCHat * ((ω_param +
  1) * L * δ0 / ε)` iterations. -/
theorem theorem_simple_lower_bound {n d : ℕ} (hn : 2 ≤ n) {ω_param L δ0 ε : ℝ} (hω : 0 ≤ ω_param)
    (hL : 0 < L) (hδ0 : 0 < δ0) (hε : 0 < ε) (hgap : lowerBoundCBar * ε < L * δ0)
    (hd : ⌊L * δ0 / (3648 * ε)⌋₊ ≤ d) : ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar : ℝ)
      (f_worker : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C : ℕ → Fin n → Compressor Ω d),
      IsSmooth L f ∧ IsBoundedBelowBy fStar f ∧ initGap f fStar 0 ≤ δ0 ∧ f = avgObj f_worker ∧
      (∀ k i, IsUnbiasedCompressor P ω_param (C k i)) ∧ (∀ k, AreIndependentCompressors P (C k)) ∧
      (∀ x : ℕ × Fin n → EuclideanSpace ℝ (Fin d),
        ProbabilityTheory.iIndepFun (fun (ki : ℕ × Fin n) ω ↦ C ki.1 ki.2 ω (x ki)) P) ∧
      (∀ k₁ k₂ i₁ i₂ x, ProbabilityTheory.IdentDistrib
        (fun ω ↦ C k₁ i₁ ω x) (fun ω ↦ C k₂ i₂ ω x) P P) ∧
      (∀ k₁ k₂ i₁ i₂ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin d)),
        ProbabilityTheory.IdentDistrib
          (fun ω r ↦ C k₁ i₁ ω (u r)) (fun ω r ↦ C k₂ i₂ ω (u r)) P P) ∧
      ∀ (A : ProtocolAlg n d), IsZeroRespecting A →
        ∀ k : ℕ, (k : ℝ) ≤ lowerBoundCHat * ((ω_param + 1) * L * δ0 / ε) →
          ¬ IsEpsStationary P f ε (protocolComprRun f_worker A C k) := by
  obtain ⟨f, fw, Ω, mΩ, P, hP, C, hfc, havg, hunb, hind_r, hind_all, hid1, hidm, hlb⟩ :=
    theorem_lower_bound_embed hn hω hL hδ0 hε hgap hd
  obtain ⟨hbdd, hinit⟩ := hfc.isBoundedBelowBy_sInf
  exact ⟨f, sInf (Set.range f), fw, Ω, mΩ, P, hP, C, hfc.isSmooth, hbdd, hinit, havg, hunb,
    hind_r, hind_all, hid1, hidm, fun A hA k hk hstat ↦
      not_lt_of_ge (isEpsStationary_iff.mp hstat).2 (hlb A hA k hk).2⟩

/-- Rescaling any unbiased compressor `C ∈ 𝕌(ω_param)` by `(ω_param + 1)⁻¹` yields a biased
contractive compressor in `𝔹((ω_param + 1)⁻¹)`. -/
theorem unbiased_smul_isBiasedCompressor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ω_param : ℝ} {C : Compressor Ω d}
    (hC : IsUnbiasedCompressor P ω_param C) :
    IsBiasedCompressor P (ω_param + 1)⁻¹ (fun s x ↦ (ω_param + 1)⁻¹ • C s x) := by
  have hω : 0 ≤ ω_param := hC.nonneg
  set α := (ω_param + 1)⁻¹; have hα0 : 0 < α := by positivity
  refine isBiasedCompressor_iff.mpr ⟨hα0, inv_le_one_of_one_le₀ (by linarith), fun x ↦ ?_⟩
  have hL2 : MemLp (fun s ↦ α • C s x) 2 P := (hC.memLp x).const_smul α
  refine ⟨hL2, ?_⟩
  have hvd := variance_decomp hL2 x; rw [integral_smul, hC.integral_eq x] at hvd
  have hvar1 : ∫ s, ‖α • C s x - α • x‖ ^ 2 ∂P ≤ α ^ 2 * (ω_param * ‖x‖ ^ 2) := by
    simp_rw [show ∀ s, ‖α • C s x - α • x‖ ^ 2 = α ^ 2 * ‖C s x - x‖ ^ 2 from fun s ↦ by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hα0.le, mul_pow]]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC.integral_norm_sub_sq_le x) (sq_nonneg α)
  have hbias : ‖α • x - x‖ ^ 2 = (α - 1) ^ 2 * ‖x‖ ^ 2 := by
    rw [show α • x - x = (α - 1) • x by rw [sub_smul, one_smul], norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have halg : α ^ 2 * (ω_param * ‖x‖ ^ 2) + (α - 1) ^ 2 * ‖x‖ ^ 2 = (1 - α) * ‖x‖ ^ 2 := by
    dsimp [α]; field_simp; ring
  linarith

/-- Iteration lower bound `Ω(L * δ^0 / (α * ε))` for zero-respecting algorithms communicating via
mutually independent identically distributed biased compressors in `𝔹(α)`. -/
theorem remark_lower_bound_biased {n d : ℕ} (hn : 2 ≤ n) {α L δ0 ε : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hL : 0 < L) (hδ0 : 0 < δ0) (hε : 0 < ε) (hgap : lowerBoundCBar * ε < L * δ0)
    (hd : ⌊L * δ0 / (3648 * ε)⌋₊ ≤ d) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (f_worker : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (C : ℕ → Fin n → Compressor Ω d), InFuncClass δ0 L f ∧ f = avgObj f_worker ∧
      (∀ k i, IsBiasedCompressor P α (C k i)) ∧ (∀ k, AreIndependentCompressors P (C k)) ∧
      (∀ x : ℕ × Fin n → EuclideanSpace ℝ (Fin d),
        ProbabilityTheory.iIndepFun (fun (ki : ℕ × Fin n) ω ↦ C ki.1 ki.2 ω (x ki)) P) ∧
      (∀ k₁ k₂ i₁ i₂ x, ProbabilityTheory.IdentDistrib
        (fun ω ↦ C k₁ i₁ ω x) (fun ω ↦ C k₂ i₂ ω x) P P) ∧
      (∀ k₁ k₂ i₁ i₂ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin d)),
        ProbabilityTheory.IdentDistrib
          (fun ω r ↦ C k₁ i₁ ω (u r)) (fun ω r ↦ C k₂ i₂ ω (u r)) P P) ∧
      ∀ (A : ProtocolAlg n d), IsZeroRespecting A →
        ∀ k : ℕ, (k : ℝ) ≤ lowerBoundCHat * (L * δ0 / (α * ε)) →
          Integrable (fun ω ↦ ‖gradient f (protocolComprRun f_worker A C k ω)‖ ^ 2) P ∧
            ε < ∫ ω, ‖gradient f (protocolComprRun f_worker A C k ω)‖ ^ 2 ∂P ∧
            ¬ IsEpsStationary P f ε (protocolComprRun f_worker A C k) := by
  let ω_param := α⁻¹ - 1
  have hω : 0 ≤ ω_param := sub_nonneg.mpr (one_le_inv₀ hα0 |>.mpr hα1)
  have hα_eq : (ω_param + 1)⁻¹ = α := by dsimp [ω_param]; rw [sub_add_cancel, inv_inv]
  obtain ⟨f, fw, hfc, havg, hgen⟩ := theorem_lower_bound_generic_embed hn hα0 hL hδ0 hε hgap hd
  obtain ⟨hunb, _, hind_all, hη_indep, hη_meas, hη_prob, hident1, hidentm⟩ :=
    bernoulliCoordCompressor_properties n d hω
  let pUnit : Set.Icc (0 : ℝ) 1 := ⟨(ω_param + 1)⁻¹, by positivity, hα_eq.le.trans hα1⟩
  let P := bernoulliComprMeasure n d pUnit
  let C : ℕ → Fin n → Compressor (BernoulliComprSpace n d) d :=
    fun k i ω x ↦ (ω_param + 1)⁻¹ • bernoulliCoordCompressor (ω_param + 1)⁻¹ k i ω x
  have hsmul_meas : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ (ω_param + 1)⁻¹ • v) :=
    measurable_id.const_smul (ω_param + 1)⁻¹
  have hC_ind_all : ∀ x : ℕ × Fin n → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.iIndepFun (fun (ki : ℕ × Fin n) ω ↦ C ki.1 ki.2 ω (x ki)) P := fun x ↦
    (hind_all x).comp (fun _ v ↦ (ω_param + 1)⁻¹ • v) (fun _ ↦ hsmul_meas)
  have hC_ident1 : ∀ k₁ k₂ i₁ i₂ x, ProbabilityTheory.IdentDistrib
      (fun ω ↦ C k₁ i₁ ω x) (fun ω ↦ C k₂ i₂ ω x) P P := fun k₁ k₂ i₁ i₂ x ↦
    (hident1 k₁ k₂ i₁ i₂ x).comp hsmul_meas
  have hC_identm : ∀ k₁ k₂ i₁ i₂ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin d)),
      ProbabilityTheory.IdentDistrib
        (fun ω r ↦ C k₁ i₁ ω (u r)) (fun ω r ↦ C k₂ i₂ ω (u r)) P P := fun k₁ k₂ i₁ i₂ m u ↦
    (hidentm k₁ k₂ i₁ i₂ m u).comp (measurable_pi_iff.mpr fun r ↦
      hsmul_meas.comp (measurable_pi_apply r))
  refine ⟨f, fw, BernoulliComprSpace n d, inferInstance, P, inferInstance, C, hfc, havg,
    fun k i ↦ hα_eq ▸ unbiased_smul_isBiasedCompressor (hunb k i),
    fun k ↦ areIndependentCompressors_iff.mpr fun x ↦
      (hC_ind_all fun ki ↦ x ki.2).precomp (fun _ _ h ↦ (Prod.mk.inj h).2),
    hC_ind_all, hC_ident1, hC_identm, fun A hA k hk ↦ ?_⟩
  let η' : ℕ → BernoulliComprSpace n d → Fin n → Fin d → ℝ :=
    fun j ω i c ↦ (ω_param + 1)⁻¹ * bernoulliCoordMask (ω_param + 1)⁻¹ ω j i c
  have hmul_meas : Measurable (fun m : Fin n → Fin d → ℝ ↦ fun i c ↦ (ω_param + 1)⁻¹ * m i c) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun c ↦
      measurable_const.mul ((measurable_pi_apply c).comp (measurable_pi_apply i))
  have hη'_prob : ∀ j i c, P.real {ω | η' j ω i c ≠ 0} ≤ α := fun j i c ↦ by
    rw [show {ω | η' j ω i c ≠ 0} = {ω | bernoulliCoordMask (ω_param + 1)⁻¹ ω j i c ≠ 0} by
      ext ω; simp [η', (hα_eq ▸ hα0 : 0 < (ω_param + 1)⁻¹).ne'], hη_prob j i c, hα_eq]
  have hrun : protocolComprRun fw A C k = protocolRun fw A η' k :=
    funext (protocolComprRun_eq_protocolRun fw A C η'
      (fun j i ω s ↦ by ext c; simp [C, η', mul_left_comm]) k)
  obtain ⟨hint, hgt⟩ := hgen P A hA η' (hη_indep.comp _ (fun _ ↦ hmul_meas))
    (fun j ↦ hmul_meas.comp (hη_meas j)) hη'_prob k hk
  rw [hrun]; exact ⟨hint, hgt, fun hstat ↦ not_lt_of_ge (isEpsStationary_iff.mp hstat).2 hgt⟩

end Papers.arxiv_2402_06412
