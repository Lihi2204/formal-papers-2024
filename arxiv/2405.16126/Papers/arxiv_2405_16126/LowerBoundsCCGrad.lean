module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.LowerBoundsCCRounds
public import Papers.arxiv_2405_16126.DFOBatchTrace

/-!
# Convex-Concave Batch-DFO Local-Gradient Lower Bounds (Lemma 3, Appendix E.3)

Formalization of the randomized batch-DFO memory invariants, the coordinate-linear
$n / 2$-gradient lower bound (`coordLin_batchDFO_grad_lowerbound`), and Lemma 3
(`\label{lem:lowerboundG2cc}`, `lem_lowerboundG2cc_batch`) for distributed convex-concave minimax
optimization under componentwise $\delta$-second-order similarity (`IsSecondOrderSimilar f δ`,
Assumption 6): $\Omega(n + L D^2 / \varepsilon)$ expected local gradient calls, together with the
communication-bounded span invariant (`batchDFO_coordLin_comm_mem`) on the coordinate-linear
instance `coordLinObj`.
-/

public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Randomized Batch-DFO Invariants and Lemma 3 -/
section BatchDFOGradLowerBounds

private lemma batchDFOExecution_mem_invariant {n d R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ)
    {gradX gradY : Fin n → Vec d → Vec d → Vec d} (exec : BatchDFOExecution hn bs gradX gradY)
    (P : ℕ → DFOMemory n d → Prop) (hinit0 : P 0 (DFOMemory.init n d))
    (hclos : ∀ {m c : ℕ} {M₁ M₂ : DFOMemory n d},
      P m M₁ → LocalGradClosure gradX gradY M₁ M₂ c → P (m + c) M₂)
    (hround : ∀ {m cnt : ℕ} {S : Finset (Fin n)} {M₁ M₂ : DFOMemory n d},
      P m M₁ → BatchDFORoundStep hn gradX gradY S M₁ M₂ cnt → P (m + cnt) M₂)
    (ω : BatchDFOOutcome hn bs) : P (exec.totalGrads ω) (exec.mem R le_rfl ω) := by
  have hind : ∀ r (hr : r ≤ R), P (exec.initGrads ω +
      ∑ s ∈ Finset.univ.filter (fun s : Fin R ↦ s.val < r), exec.roundGrads s ω)
      (exec.mem r hr ω) := by
    intro r; induction r with
    | zero =>
      intro _
      have hfilt : (Finset.univ.filter (fun s : Fin R ↦ s.val < 0)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun s _ ↦ Nat.not_lt_zero s.val
      rw [hfilt, Finset.sum_empty, add_zero]
      simpa only [zero_add] using hclos hinit0 (exec.hinit ω)
    | succ r ih =>
      intro hr
      have hfilt : Finset.univ.filter (fun s : Fin R ↦ s.val < r + 1) =
          insert ⟨r, hr⟩ (Finset.univ.filter (fun s : Fin R ↦ s.val < r)) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun hs ↦ if h : s.val = r then Or.inl (Fin.ext h) else Or.inr (by omega),
          fun h ↦ h.elim (fun h ↦ h ▸ Nat.lt_succ_self r) (fun hs ↦ by omega)⟩
      have hnot : (⟨r, hr⟩ : Fin R) ∉ Finset.univ.filter (fun s : Fin R ↦ s.val < r) := by simp
      rw [hfilt, Finset.sum_insert hnot]
      have heq : exec.initGrads ω + (exec.roundGrads ⟨r, hr⟩ ω +
          ∑ s ∈ Finset.univ.filter (fun s : Fin R ↦ s.val < r), exec.roundGrads s ω) =
          (exec.initGrads ω +
            ∑ s ∈ Finset.univ.filter (fun s : Fin R ↦ s.val < r), exec.roundGrads s ω) +
          exec.roundGrads ⟨r, hr⟩ ω := by omega
      rw [heq]; exact hround (ih (by omega)) (exec.hstep ⟨r, hr⟩ ω)
  have hfilt : Finset.univ.filter (fun s : Fin R ↦ s.val < R) = Finset.univ :=
    Finset.filter_eq_self.mpr fun s _ ↦ s.isLt
  simpa only [BatchDFOExecution.totalGrads_def, hfilt] using hind R le_rfl

private lemma roundStep_of_localGradClosure {n d : ℕ} (hn : 0 < n)
    {gradX gradY : Fin n → Vec d → Vec d → Vec d} (P : ℕ → DFOMemory n d → Prop)
    (hcomm : ∀ {m : ℕ} {M : DFOMemory n d} (S : Finset (Fin n)),
      P m M → P m (M.commClientToServer hn S) ∧ P m (M.commServerToClient hn S))
    (hclos : ∀ {m c : ℕ} {M₁ M₂ : DFOMemory n d},
      P m M₁ → LocalGradClosure gradX gradY M₁ M₂ c → P (m + c) M₂)
    {m cnt : ℕ} {S : Finset (Fin n)} {M₁ M₂ : DFOMemory n d}
    (hm : P m M₁) (hstep : BatchDFORoundStep hn gradX gradY S M₁ M₂ cnt) : P (m + cnt) M₂ := by
  cases hstep with
  | clientToServer hc => exact hclos (hcomm S hm).1 hc
  | serverToClient hc => exact hclos (hcomm S hm).2 hc
  | bidirectional h1 h2 =>
    simpa [add_assoc] using hclos (hcomm S (hclos (hcomm S hm).2 h1)).1 h2

/-- In any randomized batch DFO execution on `ccIdenticalLocalObj`, every node's final memory lies
in $\mathcal{F}_{\mathrm{totalGrads}(\omega)} \times \mathcal{F}_{\mathrm{totalGrads}(\omega)}$. -/
theorem ccIdentical_batchDFOExecution_mem {n d R : ℕ} (hn : 0 < n) (L Ry : ℝ) (bs : Fin R → ℕ)
    (exec : BatchDFOExecution hn bs (ccIdenticalGradX n d L Ry) (ccIdenticalGradY n d L))
    (ω : BatchDFOOutcome hn bs) (i : Fin n) :
    (exec.mem R le_rfl ω).memX i ≤ zeroChainSubspace d (exec.totalGrads ω) ∧
    (exec.mem R le_rfl ω).memY i ≤ zeroChainSubspace d (exec.totalGrads ω) := by
  let P : ℕ → DFOMemory n d → Prop :=
    fun m M ↦ ∀ j, M.memX j ≤ zeroChainSubspace d m ∧ M.memY j ≤ zeroChainSubspace d m
  have hcomm : ∀ {m : ℕ} {M : DFOMemory n d} (S : Finset (Fin n)),
      P m M → P m (M.commClientToServer hn S) ∧ P m (M.commServerToClient hn S) :=
    fun S hM ↦ ⟨fun j ↦ by
        simp only [DFOMemory.commClientToServer_memX, DFOMemory.commClientToServer_memY]; split_ifs
        · exact ⟨sup_le (hM _).1 (Finset.sup_le fun l _ ↦ (hM l).1),
            sup_le (hM _).2 (Finset.sup_le fun l _ ↦ (hM l).2)⟩
        · exact hM j,
      fun j ↦ by
        simp only [DFOMemory.commServerToClient_memX, DFOMemory.commServerToClient_memY]; split_ifs
        · exact ⟨sup_le (hM j).1 (hM _).1, sup_le (hM j).2 (hM _).2⟩
        · exact hM j⟩
  have hclos : ∀ {m c : ℕ} {M₁ M₂ : DFOMemory n d},
      P m M₁ → LocalGradClosure (ccIdenticalGradX n d L Ry) (ccIdenticalGradY n d L) M₁ M₂ c →
      P (m + c) M₂ := fun {m c M₁ M₂} hM hc ↦ by
    induction hc with
    | refl => simpa using hM
    | @step M₂' c' idx x' y' hx hy _ ih =>
      intro j
      have hm : zeroChainSubspace d (m + c') ≤ zeroChainSubspace d (m + (c' + 1)) :=
        fun _ hv ↦ inZeroChain_mono (by omega) hv
      simp only [DFOMemory.localGradCall_memX, DFOMemory.localGradCall_memY]; split_ifs with hji
      · subst hji
        have hzc := lem_zero_chain2 (k := m + c') L Ry j ((ih j).1 hx) ((ih j).2 hy)
        rw [show m + c' + 1 = m + (c' + 1) by omega] at hzc
        exact ⟨sup_le (le_trans (ih j).1 hm)
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzc.1)),
          sup_le (le_trans (ih j).2 hm)
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzc.2))⟩
      · exact ⟨le_trans (ih j).1 hm, le_trans (ih j).2 hm⟩
  exact batchDFOExecution_mem_invariant hn bs exec P (fun _ ↦ ⟨bot_le, bot_le⟩)
    hclos (roundStep_of_localGradClosure hn P hcomm hclos) ω i

private lemma batchDFO_coordLin_mem {n d R : ℕ} (hn : 0 < n) (hd : n ≤ d) (M : ℝ) (bs : Fin R → ℕ)
    (exec : BatchDFOExecution hn bs
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).snd))
    (ω : BatchDFOOutcome hn bs) :
    ∃ S : Finset (Fin n), S.card ≤ exec.totalGrads ω ∧
      ∀ j : Fin n, (exec.mem R le_rfl ω).memX j ≤
        Submodule.span ℝ (S.image (coordLinBasis d hd)) := by
  let P : ℕ → DFOMemory n d → Prop := fun m Mem ↦ ∃ S : Finset (Fin n), S.card ≤ m ∧
    ∀ j : Fin n, Mem.memX j ≤ Submodule.span ℝ (S.image (coordLinBasis d hd))
  have hcomm : ∀ {m : ℕ} {Mem : DFOMemory n d} (S_c : Finset (Fin n)),
      P m Mem → P m (Mem.commClientToServer hn S_c) ∧ P m (Mem.commServerToClient hn S_c) :=
    fun _ ⟨S, hcard, hmem⟩ ↦ ⟨⟨S, hcard, fun j ↦ by
        simp only [DFOMemory.commClientToServer_memX]; split_ifs
        · exact sup_le (hmem _) (Finset.sup_le fun l _ ↦ hmem l)
        · exact hmem j⟩,
      ⟨S, hcard, fun j ↦ by
        simp only [DFOMemory.commServerToClient_memX]; split_ifs
        · exact sup_le (hmem j) (hmem _)
        · exact hmem j⟩⟩
  have hclos : ∀ {m c : ℕ} {M₁ M₂ : DFOMemory n d}, P m M₁ →
      LocalGradClosure (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).snd) M₁ M₂ c → P (m + c) M₂ :=
    fun hM hc ↦ by
      induction hc with
      | refl => simpa using hM
      | @step M₂' c' i x' y' _ _ _ ih =>
        obtain ⟨S, hcard, hmem⟩ := ih
        refine ⟨insert i S, le_trans (Finset.card_insert_le i S) (by omega), fun j ↦ ?_⟩
        have hmono : Submodule.span ℝ (S.image (coordLinBasis d hd) : Set (Vec d)) ≤
            Submodule.span ℝ ((insert i S).image (coordLinBasis d hd) : Set (Vec d)) := by
          refine Submodule.span_le.mpr fun v hv ↦ Submodule.subset_span ?_
          rw [Finset.mem_coe] at hv ⊢
          exact Finset.image_subset_image (Finset.subset_insert i S) hv
        simp only [DFOMemory.localGradCall_memX]; split_ifs with hji
        · subst hji; refine sup_le (le_trans (hmem j) hmono)
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
          rw [gradient_coordLinObj, mkZ_fst]
          exact Submodule.smul_mem _ M
            (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_insert_self j S)))
        · exact le_trans (hmem j) hmono
  exact batchDFOExecution_mem_invariant hn bs exec P ⟨∅, by simp, fun _ ↦ bot_le⟩
    hclos (roundStep_of_localGradClosure hn P hcomm hclos) ω

/-- Coordinate-linear batch-DFO local-gradient lower bound: for any $n \ge 1$, $L \ge 0$,
$\delta \ge 0$, $D > 0$, and $\varepsilon > 0$, any randomized batch DFO execution making at most
$n / 2$ expected local gradient calls incurs expected duality gap at least $\varepsilon$. -/
theorem coordLin_batchDFO_grad_lowerbound {n : ℕ} (hn : 0 < n) {L δ D ε : ℝ}
    (hL : 0 ≤ L) (hδ : 0 ≤ δ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ (d : ℕ) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (Xset Yset : Set (Vec d)),
      3 ≤ d ∧
      Xset.Nonempty ∧ IsClosed Xset ∧ Convex ℝ Xset ∧
      Yset.Nonempty ∧ IsClosed Yset ∧ Convex ℝ Yset ∧
      HasDiameterBound (prodConstraint Xset Yset) D ∧
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsSecondOrderSimilar f δ ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ)
        (exec : BatchDFOExecution hn bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd))
        (out : BatchDFOOutcome hn bs → SaddleSpace (Vec d) (Vec d)),
        (∀ ω, out ω ∈ prodConstraint Xset Yset) →
        (∀ ω, (out ω).fst ∈ (exec.mem R le_rfl ω).memX ⟨0, hn⟩) →
        (∀ ω, (out ω).snd ∈ (exec.mem R le_rfl ω).memY ⟨0, hn⟩) →
        batchDFOExp hn bs (fun ω ↦ (exec.totalGrads ω : ℝ)) ≤ (n : ℝ) / 2 →
        ε ≤ batchDFOExp hn bs
          (fun ω ↦ dualityGap Xset Yset (avgObjective f) (out ω))) := by
  set d : ℕ := max n 3
  have hd_n : n ≤ d := le_max_left n 3
  set Rrad : ℝ := D / (2 * Real.sqrt 2)
  have hR : 0 < Rrad := by positivity
  set M : ℝ := 4 * (n : ℝ) * Real.sqrt n * ε / Rrad
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hsmooth, hcc, hss⟩ := coordLinObj_assumptions d hd_n (M := M) hL hδ
  refine ⟨d, coordLinObj d hd_n M, Metric.closedBall 0 Rrad, Metric.closedBall 0 Rrad,
    le_max_right n 3, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
    convex_closedBall 0 Rrad, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
    convex_closedBall 0 Rrad, closedBall_prod_hasDiameterBound hD, hsmooth, hcc, hss,
    fun {R} bs exec out hout houtX _ hC ↦ ?_⟩
  let loss : BatchDFOOutcome hn bs → ℝ := fun ω ↦
    dualityGap (Metric.closedBall 0 Rrad) (Metric.closedBall 0 Rrad)
      (avgObjective (coordLinObj d hd_n M)) (out ω)
  have hpt : ∀ ω : BatchDFOOutcome hn bs,
      2 * ε ≤ loss ω + (2 * ε / (n : ℝ)) * (exec.totalGrads ω : ℝ) := fun ω ↦ by
    have hnn : 0 ≤ loss ω := by
      simpa only [loss, mkZ_eta] using coordLin_dualityGap_nonneg d hd_n M Rrad (hout ω)
    by_cases hlt : exec.totalGrads ω < n
    · obtain ⟨S, hcard, hmem⟩ := batchDFO_coordLin_mem hn hd_n M bs exec ω
      have hgap := coordLin_dualityGap_ge hn d hd_n (by positivity : 0 < M) hR
        (hout ω).1 (hout ω).2 (lt_of_le_of_lt hcard hlt) (hmem ⟨0, hn⟩ (houtX ω))
      have h2ε : 2 * ε ≤ loss ω := by
        have heq : M * Rrad / (2 * (n : ℝ) * Real.sqrt n) = 2 * ε := by
          dsimp only [M]; field_simp [hR.ne', hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; ring
        simpa only [loss, mkZ_eta] using le_trans heq.symm.le hgap
      have hpos : 0 ≤ (2 * ε / (n : ℝ)) * (exec.totalGrads ω : ℝ) := by positivity
      linarith
    · push Not at hlt
      have hle_n : (n : ℝ) ≤ (exec.totalGrads ω : ℝ) := by exact_mod_cast hlt
      have h2ε : 2 * ε ≤ (2 * ε / (n : ℝ)) * (exec.totalGrads ω : ℝ) := by
        rw [← mul_div_right_comm]
        exact (le_div_iff₀ hn_pos).mpr (mul_le_mul_of_nonneg_left hle_n (by positivity))
      linarith
  have hexp_le : 2 * ε ≤ batchDFOExp hn bs
      (fun ω ↦ loss ω + (2 * ε / (n : ℝ)) * (exec.totalGrads ω : ℝ)) :=
    le_trans (batchDFOExp_const_le hn bs hpt) le_rfl
  have hR_exp : batchDFOExp hn bs (fun ω ↦ loss ω + (2 * ε / (n : ℝ)) * (exec.totalGrads ω : ℝ)) =
      batchDFOExp hn bs loss +
        (2 * ε / (n : ℝ)) * batchDFOExp hn bs (fun ω ↦ (exec.totalGrads ω : ℝ)) := by
    simp only [batchDFOExp_def, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hbound : (2 * ε / (n : ℝ)) * batchDFOExp hn bs (fun ω ↦ (exec.totalGrads ω : ℝ)) ≤ ε := by
    calc (2 * ε / (n : ℝ)) * batchDFOExp hn bs (fun ω ↦ (exec.totalGrads ω : ℝ))
        ≤ (2 * ε / (n : ℝ)) * ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hC (by positivity)
      _ = ε := by field_simp [hn_pos.ne']
  rw [hR_exp] at hexp_le; linarith

/-- Randomized batch DFO version of Lemma 3: any batch DFO execution
with expected total local gradient calls at most
$n / 4 + L D^2 / (384\sqrt{2}\varepsilon) = \Omega(n + L D^2 / \varepsilon)$ incurs expected duality
gap at least $\varepsilon$. -/
theorem lem_lowerboundG2cc_batch {n : ℕ} (hn : 0 < n) {L δ D ε : ℝ}
    (hL : 0 < L) (hδ : 0 ≤ δ) (hD : 0 < D) (hε : 0 < ε)
    (hε_le : ε ≤ L * D ^ 2 / (64 * Real.sqrt 2)) :
    ∃ (d : ℕ) (f : Fin n → SaddleSpace (Vec d) (Vec d) → ℝ)
      (Xset Yset : Set (Vec d)),
      3 ≤ d ∧
      Xset.Nonempty ∧ IsClosed Xset ∧ Convex ℝ Xset ∧
      Yset.Nonempty ∧ IsClosed Yset ∧ Convex ℝ Yset ∧
      HasDiameterBound (prodConstraint Xset Yset) D ∧
      (∀ i, IsSmoothOp (canonicalSaddleOp (f i)) L) ∧
      (∀ i, IsConvexConcave (f i) (canonicalSaddleOp (f i))) ∧
      IsSecondOrderSimilar f δ ∧
      (∀ {R : ℕ} (bs : Fin R → ℕ)
        (exec : BatchDFOExecution hn bs
          (fun i x y ↦ (gradient (f i) (mkZ x y)).fst)
          (fun i x y ↦ (gradient (f i) (mkZ x y)).snd))
        (out : BatchDFOOutcome hn bs → SaddleSpace (Vec d) (Vec d)),
        (∀ ω, out ω ∈ prodConstraint Xset Yset) →
        (∀ ω, (out ω).fst ∈ (exec.mem R le_rfl ω).memX ⟨0, hn⟩) →
        (∀ ω, (out ω).snd ∈ (exec.mem R le_rfl ω).memY ⟨0, hn⟩) →
        batchDFOExp hn bs (fun ω ↦ (exec.totalGrads ω : ℝ)) ≤
            (n : ℝ) / 4 + L * D ^ 2 / (384 * Real.sqrt 2 * ε) →
        ε ≤ batchDFOExp hn bs
          (fun ω ↦ dualityGap Xset Yset (avgObjective f) (out ω))) := by
  by_cases hcase : (n : ℝ) / 4 ≤ L * D ^ 2 / (384 * Real.sqrt 2 * ε)
  · have h2ε_le : 2 * ε ≤ L * D ^ 2 / (32 * Real.sqrt 2) := by
      have : L * D ^ 2 / (32 * Real.sqrt 2) = 2 * (L * D ^ 2 / (64 * Real.sqrt 2)) := by ring
      linarith
    obtain ⟨hd3, hM1, _, hM_ge, hgap_M⟩ := lem_coordinatebound2 hn hL hD (by positivity) h2ε_le
    set d : ℕ := Nat.floor (L * D ^ 2 / (8 * Real.sqrt 2 * (2 * ε))) - 1
    set M₀ : ℕ := (d - 1) / 2
    set Rrad : ℝ := D / (2 * Real.sqrt 2)
    have hR : 0 < Rrad := by positivity
    obtain ⟨hsmooth, hcc, hss, _⟩ := prop_lowerccrounds3 hn (by omega : 0 < d) hL hδ hR hR
    refine ⟨d, ccIdenticalLocalObj n d L Rrad, Metric.closedBall 0 Rrad, Metric.closedBall 0 Rrad,
      hd3, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
      convex_closedBall 0 Rrad, Metric.nonempty_closedBall.mpr hR.le, Metric.isClosed_closedBall,
      convex_closedBall 0 Rrad, closedBall_prod_hasDiameterBound hD, hsmooth, hcc, hss,
      fun {R} bs exec out hout _ houtY hC ↦ ?_⟩
    have hgradX : (fun i x y ↦ (gradient (ccIdenticalLocalObj n d L Rrad i) (mkZ x y)).fst) =
        ccIdenticalGradX n d L Rrad := by
      funext i x y
      rw [ccIdenticalLocalObj_def, gradient_bilinearObj _ _ _ (inner_ccIdenticalOp d L)]; rfl
    have hgradY : (fun i x y ↦ (gradient (ccIdenticalLocalObj n d L Rrad i) (mkZ x y)).snd) =
        ccIdenticalGradY n d L := by
      funext i x y
      rw [ccIdenticalLocalObj_def, gradient_bilinearObj _ _ _ (inner_ccIdenticalOp d L)]; rfl
    let exec' := exec.congr hgradX hgradY
    have havg_bi : avgObjective (ccIdenticalLocalObj n d L Rrad) =
        bilinearObj ((L / 2) • lowerBidiagCLM d)
          (((L * Rrad / (2 * Real.sqrt d)) • stdBasis0 d)) := by
      ext w
      rw [avgObjective_ccIdenticalLocalObj hn L Rrad w, bilinearObj_def, smul_apply,
        lowerBidiagCLM_apply, inner_smul_right, inner_smul_left, conj_trivial]; ring
    have hloss_nn : ∀ ω, 0 ≤ dualityGap (Metric.closedBall 0 Rrad) (Metric.closedBall 0 Rrad)
        (avgObjective (ccIdenticalLocalObj n d L Rrad)) (out ω) := fun ω ↦ by
      rw [havg_bi]; exact dualityGap_bilinearObj_nonneg _ _ (hout ω)
    have hloss_ge : ∀ ω, exec.totalGrads ω ≤ M₀ →
        2 * ε ≤ dualityGap (Metric.closedBall 0 Rrad) (Metric.closedBall 0 Rrad)
          (avgObjective (ccIdenticalLocalObj n d L Rrad)) (out ω) := fun ω hle ↦ by
      have hy_chain := (ccIdentical_batchDFOExecution_mem hn L Rrad bs exec' ω ⟨0, hn⟩).2 (houtY ω)
      simpa only [mkZ_eta] using hgap_M hle (hout ω).1 (hout ω).2 hy_chain
    have hC_le : batchDFOExp hn bs (fun ω ↦ (exec.totalGrads ω : ℝ)) ≤ (M₀ : ℝ) / 2 := by
      have heq : L * D ^ 2 / (384 * Real.sqrt 2 * ε) + L * D ^ 2 / (384 * Real.sqrt 2 * ε) =
          L * D ^ 2 / (48 * Real.sqrt 2 * (2 * ε)) / 2 := by ring
      linarith
    have hmarkov := batchDFOExp_markov_lower hn bs (by omega : 0 < M₀) (by positivity : 0 ≤ 2 * ε)
      (fun ω ↦ exec.totalGrads ω)
      (fun ω ↦ dualityGap (Metric.closedBall 0 Rrad) (Metric.closedBall 0 Rrad)
        (avgObjective (ccIdenticalLocalObj n d L Rrad)) (out ω))
      hloss_nn hloss_ge hC_le
    linarith
  · push Not at hcase
    obtain ⟨d, f, Xset, Yset, hd3, hXne, hXcl, hXcv, hYne, hYcl, hYcv, hdiam,
      hsmooth, hcc, hss, hlower⟩ := coordLin_batchDFO_grad_lowerbound hn hL.le hδ hD hε
    exact ⟨d, f, Xset, Yset, hd3, hXne, hXcl, hXcv, hYne, hYcl, hYcv, hdiam,
      hsmooth, hcc, hss, fun {R} bs exec out hout houtX houtY hC ↦
        hlower bs exec out hout houtX houtY (by linarith)⟩

private lemma coordLin_span_mono {n d : ℕ} (hd : n ≤ d) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    Submodule.span ℝ (A.image (coordLinBasis d hd) : Set (Vec d)) ≤
      Submodule.span ℝ (B.image (coordLinBasis d hd) : Set (Vec d)) := by
  refine Submodule.span_le.mpr fun v hv ↦ Submodule.subset_span ?_
  rw [Finset.mem_coe] at hv ⊢
  exact Finset.image_subset_image hAB hv

private lemma coordLin_localGradClosure_mem {n d : ℕ} (hn : 0 < n) (hd : n ≤ d) (M : ℝ)
    {T : Finset (Fin n)} (h0 : ⟨0, hn⟩ ∈ T) {M₁ M₂ : DFOMemory n d} {c : ℕ}
    (h1 : M₁.memX ⟨0, hn⟩ ≤ Submodule.span ℝ (T.image (coordLinBasis d hd)))
    (h2 : ∀ j : Fin n, M₁.memX j ≤ Submodule.span ℝ ((insert j T).image (coordLinBasis d hd)))
    (hc : LocalGradClosure
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).snd) M₁ M₂ c) :
    M₂.memX ⟨0, hn⟩ ≤ Submodule.span ℝ (T.image (coordLinBasis d hd)) ∧
      ∀ j : Fin n, M₂.memX j ≤ Submodule.span ℝ ((insert j T).image (coordLinBasis d hd)) := by
  induction hc with
  | refl => exact ⟨h1, h2⟩
  | @step M₂' c' i x' y' _ _ _ ih =>
    refine ⟨?_, fun j ↦ ?_⟩
    · simp only [DFOMemory.localGradCall_memX]; split_ifs with hi
      · rw [← hi]
        refine sup_le ih.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        rw [gradient_coordLinObj, mkZ_fst]
        exact Submodule.smul_mem _ M (Submodule.subset_span (Finset.mem_image_of_mem _ h0))
      · exact ih.1
    · simp only [DFOMemory.localGradCall_memX]; split_ifs with hji
      · subst hji
        refine sup_le (ih.2 j) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        rw [gradient_coordLinObj, mkZ_fst]
        exact Submodule.smul_mem _ M
          (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_insert_self j T)))
      · exact ih.2 j

private lemma coordLin_commServerToClient_mem {n d : ℕ} (hn : 0 < n) (hd : n ≤ d)
    {T : Finset (Fin n)} {Mem : DFOMemory n d} (S : Finset (Fin n))
    (h1 : Mem.memX ⟨0, hn⟩ ≤ Submodule.span ℝ (T.image (coordLinBasis d hd)))
    (h2 : ∀ j : Fin n, Mem.memX j ≤ Submodule.span ℝ ((insert j T).image (coordLinBasis d hd))) :
    (Mem.commServerToClient hn S).memX ⟨0, hn⟩ ≤
      Submodule.span ℝ (T.image (coordLinBasis d hd)) ∧
    ∀ j : Fin n, (Mem.commServerToClient hn S).memX j ≤
      Submodule.span ℝ ((insert j T).image (coordLinBasis d hd)) := by
  refine ⟨?_, fun j ↦ ?_⟩
  · simp only [DFOMemory.commServerToClient_memX]; split_ifs
    · exact sup_le h1 h1
    · exact h1
  · simp only [DFOMemory.commServerToClient_memX]; split_ifs
    · exact sup_le (h2 j) (le_trans h1 (coordLin_span_mono hd (Finset.subset_insert j T)))
    · exact h2 j

private lemma coordLin_commClientToServer_mem {n d : ℕ} (hn : 0 < n) (hd : n ≤ d)
    {T : Finset (Fin n)} {Mem : DFOMemory n d} (S : Finset (Fin n))
    (h1 : Mem.memX ⟨0, hn⟩ ≤ Submodule.span ℝ (T.image (coordLinBasis d hd)))
    (h2 : ∀ j : Fin n, Mem.memX j ≤ Submodule.span ℝ ((insert j T).image (coordLinBasis d hd))) :
    (Mem.commClientToServer hn S).memX ⟨0, hn⟩ ≤
      Submodule.span ℝ ((T ∪ S).image (coordLinBasis d hd)) ∧
    ∀ j : Fin n, (Mem.commClientToServer hn S).memX j ≤
      Submodule.span ℝ ((insert j (T ∪ S)).image (coordLinBasis d hd)) := by
  have hsup : Mem.memX ⟨0, hn⟩ ⊔ S.sup Mem.memX ≤
      Submodule.span ℝ ((T ∪ S).image (coordLinBasis d hd)) := by
    refine sup_le (le_trans h1 (coordLin_span_mono hd Finset.subset_union_left))
      (Finset.sup_le fun l hl ↦ le_trans (h2 l) (coordLin_span_mono hd ?_))
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxT
    · exact Finset.mem_union_right T hl
    · exact Finset.mem_union_left S hxT
  refine ⟨by simpa only [DFOMemory.commClientToServer_memX, ↓reduceIte] using hsup, fun j ↦ ?_⟩
  simp only [DFOMemory.commClientToServer_memX]; split_ifs
  · exact le_trans hsup (coordLin_span_mono hd (Finset.subset_insert j (T ∪ S)))
  · exact le_trans (h2 j)
      (coordLin_span_mono hd (Finset.insert_subset_insert j Finset.subset_union_left))

private lemma coordLin_roundStep_comm_mem {n d : ℕ} (hn : 0 < n) (hd : n ≤ d) (M : ℝ)
    {T S : Finset (Fin n)} {M₁ M₂ : DFOMemory n d} {cnt : ℕ}
    (h0 : ⟨0, hn⟩ ∈ T)
    (h1 : M₁.memX ⟨0, hn⟩ ≤ Submodule.span ℝ (T.image (coordLinBasis d hd)))
    (h2 : ∀ j : Fin n, M₁.memX j ≤ Submodule.span ℝ ((insert j T).image (coordLinBasis d hd)))
    (hstep : BatchDFORoundStep hn
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).snd) S M₁ M₂ cnt) :
    ∃ T' : Finset (Fin n), ⟨0, hn⟩ ∈ T' ∧ T'.card ≤ T.card + S.card ∧
      M₂.memX ⟨0, hn⟩ ≤ Submodule.span ℝ (T'.image (coordLinBasis d hd)) ∧
      ∀ j : Fin n, M₂.memX j ≤ Submodule.span ℝ ((insert j T').image (coordLinBasis d hd)) := by
  cases hstep with
  | clientToServer hc =>
    have hcomm := coordLin_commClientToServer_mem hn hd S h1 h2
    have h0' : ⟨0, hn⟩ ∈ T ∪ S := Finset.mem_union_left S h0
    have hcl := coordLin_localGradClosure_mem hn hd M h0' hcomm.1 hcomm.2 hc
    exact ⟨T ∪ S, h0', Finset.card_union_le T S, hcl.1, hcl.2⟩
  | serverToClient hc =>
    have hcomm := coordLin_commServerToClient_mem hn hd S h1 h2
    have hcl := coordLin_localGradClosure_mem hn hd M h0 hcomm.1 hcomm.2 hc
    exact ⟨T, h0, Nat.le_add_right T.card S.card, hcl.1, hcl.2⟩
  | bidirectional hcl1 hcl2 =>
    have hcomm1 := coordLin_commServerToClient_mem hn hd S h1 h2
    have hmid := coordLin_localGradClosure_mem hn hd M h0 hcomm1.1 hcomm1.2 hcl1
    have hcomm2 := coordLin_commClientToServer_mem hn hd S hmid.1 hmid.2
    have h0' : ⟨0, hn⟩ ∈ T ∪ S := Finset.mem_union_left S h0
    have hcl := coordLin_localGradClosure_mem hn hd M h0' hcomm2.1 hcomm2.2 hcl2
    exact ⟨T ∪ S, h0', Finset.card_union_le T S, hcl.1, hcl.2⟩

private lemma batchDFOExecution_comm_invariant {n d R : ℕ} (hn : 0 < n) (bs : Fin R → ℕ)
    (hbsn : ∀ r, bs r ≤ n) {gradX gradY : Fin n → Vec d → Vec d → Vec d}
    (exec : BatchDFOExecution hn bs gradX gradY)
    (P : ℕ → DFOMemory n d → Prop) (hinit0 : P 1 (DFOMemory.init n d))
    (hclos : ∀ {m c : ℕ} {M₁ M₂ : DFOMemory n d},
      P m M₁ → LocalGradClosure gradX gradY M₁ M₂ c → P m M₂)
    (hround : ∀ {m cnt : ℕ} {S : Finset (Fin n)} {M₁ M₂ : DFOMemory n d},
      P m M₁ → BatchDFORoundStep hn gradX gradY S M₁ M₂ cnt → P (m + S.card) M₂)
    (ω : BatchDFOOutcome hn bs) : P (1 + ∑ r : Fin R, bs r) (exec.mem R le_rfl ω) := by
  have hcard : ∀ r : Fin R, (ω r).val.card = bs r := fun r ↦ by
    have hmem : (ω r).val ∈ if bs r < n then
        (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powersetCard (bs r) else {Finset.univ} := (ω r).2
    split_ifs at hmem with hlt
    · exact (Finset.mem_powersetCard.mp hmem).2
    · rw [Finset.mem_singleton.mp hmem, Finset.card_univ, Fintype.card_fin]
      have := hbsn r; omega
  have hind : ∀ r (hr : r ≤ R), P (1 +
      ∑ k ∈ Finset.univ.filter (fun k : Fin R ↦ k.val < r), bs k)
      (exec.mem r hr ω) := by
    intro r; induction r with
    | zero =>
      intro _
      have hfilt : (Finset.univ.filter (fun k : Fin R ↦ k.val < 0)) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun k _ ↦ Nat.not_lt_zero k.val
      rw [hfilt, Finset.sum_empty, add_zero]
      exact hclos hinit0 (exec.hinit ω)
    | succ r ih =>
      intro hr
      have hfilt : Finset.univ.filter (fun k : Fin R ↦ k.val < r + 1) =
          insert ⟨r, hr⟩ (Finset.univ.filter (fun k : Fin R ↦ k.val < r)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun hk ↦ if h : k.val = r then Or.inl (Fin.ext h) else Or.inr (by omega),
          fun h ↦ h.elim (fun h ↦ h ▸ Nat.lt_succ_self r) (fun hk ↦ by omega)⟩
      have hnot : (⟨r, hr⟩ : Fin R) ∉ Finset.univ.filter (fun k : Fin R ↦ k.val < r) := by simp
      rw [hfilt, Finset.sum_insert hnot]
      have heq : 1 + (bs ⟨r, hr⟩ +
          ∑ k ∈ Finset.univ.filter (fun k : Fin R ↦ k.val < r), bs k) =
          (1 + ∑ k ∈ Finset.univ.filter (fun k : Fin R ↦ k.val < r), bs k) +
          (ω ⟨r, hr⟩).val.card := by
        rw [hcard ⟨r, hr⟩]; omega
      rw [heq]; exact hround (ih (by omega)) (exec.hstep ⟨r, hr⟩ ω)
  have hfilt : Finset.univ.filter (fun k : Fin R ↦ k.val < R) = Finset.univ :=
    Finset.filter_eq_self.mpr fun k _ ↦ k.isLt
  simpa only [hfilt] using hind R le_rfl

/-- In any randomized batch DFO execution on `coordLinObj` with batch sizes `bs r ≤ n`, the
server's final primal memory lies in the span of at most $1 + \sum_r b_r$ coordinate basis
vectors. -/
theorem batchDFO_coordLin_comm_mem {n d R : ℕ} (hn : 0 < n) (hd : n ≤ d) (M : ℝ)
    (bs : Fin R → ℕ) (hbsn : ∀ r, bs r ≤ n)
    (exec : BatchDFOExecution hn bs
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).fst)
      (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).snd))
    (ω : BatchDFOOutcome hn bs) :
    ∃ T : Finset (Fin n), T.card ≤ 1 + ∑ r : Fin R, bs r ∧
      (exec.mem R le_rfl ω).memX ⟨0, hn⟩ ≤
        Submodule.span ℝ (T.image (coordLinBasis d hd)) := by
  let P : ℕ → DFOMemory n d → Prop := fun m Mem ↦ ∃ T : Finset (Fin n),
    ⟨0, hn⟩ ∈ T ∧ T.card ≤ m ∧
    Mem.memX ⟨0, hn⟩ ≤ Submodule.span ℝ (T.image (coordLinBasis d hd)) ∧
    ∀ j : Fin n, Mem.memX j ≤ Submodule.span ℝ ((insert j T).image (coordLinBasis d hd))
  have hinit0 : P 1 (DFOMemory.init n d) :=
    ⟨{⟨0, hn⟩}, Finset.mem_singleton_self _, by simp, bot_le, fun _ ↦ bot_le⟩
  have hclos : ∀ {m c : ℕ} {M₁ M₂ : DFOMemory n d}, P m M₁ →
      LocalGradClosure (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).snd) M₁ M₂ c → P m M₂ :=
    fun ⟨T, h0, hcard, h1, h2⟩ hc ↦
      have hcl := coordLin_localGradClosure_mem hn hd M h0 h1 h2 hc
      ⟨T, h0, hcard, hcl.1, hcl.2⟩
  have hround : ∀ {m cnt : ℕ} {S : Finset (Fin n)} {M₁ M₂ : DFOMemory n d}, P m M₁ →
      BatchDFORoundStep hn
        (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).fst)
        (fun i x y ↦ (gradient (coordLinObj d hd M i) (mkZ x y)).snd) S M₁ M₂ cnt →
      P (m + S.card) M₂ :=
    fun ⟨T, h0, hcard, h1, h2⟩ hstep ↦
      let ⟨T', h0', hT'card, h1', h2'⟩ := coordLin_roundStep_comm_mem hn hd M h0 h1 h2 hstep
      ⟨T', h0', by omega, h1', h2'⟩
  obtain ⟨T, _, hcard, hmem, _⟩ :=
    batchDFOExecution_comm_invariant hn bs hbsn exec P hinit0 hclos hround ω
  exact ⟨T, hcard, hmem⟩

end BatchDFOGradLowerBounds

end Papers.arxiv_2405_16126
