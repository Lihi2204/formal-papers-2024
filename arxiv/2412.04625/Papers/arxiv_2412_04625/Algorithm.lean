module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
   "Global minimization of a minimum of a finite collection of functions", arXiv:2412.04625,
   https://arxiv.org/abs/2412.04625v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04625.AlgorithmPhases

/-!
# The Upper-Lower Optimization (`ULO`) Algorithm: Convergence and Complexity

This module formalizes the outer loop of the Upper-Lower Optimization (`ULO`) algorithm (in both
universal sample-path relational form and monadic uniform-random `PMF` form), its global
optimality-gap, local-optimality, iteration, and oracle-call guarantees, early-exit certification
immediately after Phase (a), compact-domain convergence via Weierstrass compactness, and the sharp
$m = 0$ unconstrained iteration-bound witness from Sections 3.2 and 3.4 of Guillaume Van Dessel and
François Glineur, *"Global minimization of a minimum of a finite collection of functions"*
(`arXiv:2412.04625v1`), proved under standard Lean axioms.

## Main declarations

- **Outer `ULO` execution & `PMF` semantics**: `ULOOut`, `ULOLoopRun`, `IsULORun`, `uloLoopPMF`,
  `uloPMF`, `support_uloPMF_subset`.
- **Convergence, complexity, early-exit & compact-domain corollaries**:
  `IsULORun.optimality_and_iter_bound`, `IsULORun.optimality_and_iter_bound_of_convexPieces`,
  `uloPMF_support_optimality_and_iter_bound`, `uloPMF_toOuterMeasure_eq_one`,
  `IsPhaseARun.localMin_and_optGap_of_not_uloContinue`,
  `exists_ulo_localMin_and_optGap_of_isCompact`.
- **Sharpness witness at $m = 0$**: `unconstrainedTwoPieceProblem`,
  `unconstrainedTwoPieceFullOracle`, `exists_ulo_m_zero_iters_eq_two`.

## Source correspondence

- Section 3.2: `ULOOut`,
  `ULOLoopRun`, `IsULORun`, `uloPMF`, `support_uloPMF_subset`,
  `IsULORun.optimality_and_iter_bound`, `IsULORun.optimality_and_iter_bound_of_convexPieces`,
  `uloPMF_support_optimality_and_iter_bound`, `uloPMF_toOuterMeasure_eq_one`,
  `exists_ulo_localMin_and_optGap_of_isCompact`, `exists_ulo_m_zero_iters_eq_two`.
- Section 3.4 (`Practical considerations`, line 812):
  `IsPhaseARun.localMin_and_optGap_of_not_uloContinue`.

## Formalization Notes

- **Unconstrained $m = 0$ iteration bound (Theorem 3.2, `interacttfssample.tex:654–660`)**: because
  Section 1.1 casts unconstrained problems as $m = 0$ instances of `(MS)`, $m = 0$ is in scope;
  $K \le \min\{n, m + 1\}$ holds for all $m \ge 1$, whereas $m = 0, n \ge 2$ has sharp bound
  $\min\{n, 2\}$ (`exists_ulo_m_zero_iters_eq_two`).
-/

public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2412_04625

/-- Output record of a complete execution of `ULO`. -/
structure ULOOut (d n m : ℕ) where
  /-- Returned feasible local-minimum iterate $x_K \in \mathcal{X} \cap \mathcal{D}^{([m])}$. -/
  x : EuclideanSpace ℝ (Fin d)
  /-- Terminal upper bound $\hat{F}_K = F(x_K)$. -/
  fHat : EReal
  /-- Terminal lower bound $\check{F}_K \le F^*$. -/
  fCheck : EReal
  /-- Terminal set of visited pieces $H_K \subseteq [n]$. -/
  visitedPieces : Finset (Fin n)
  /-- Terminal active-constraint surrogate set $S_K \subseteq [m]$. -/
  activeSurrogate : Finset (Fin m)
  /-- Total number of outer iterations $K \ge 1$ executed before termination. -/
  iters : ℕ
  /-- Total number of subproblem oracle calls across all $K$ outer iterations. -/
  oracleCalls : ℕ

private lemma uloExit_bounds {k calls n m : ℕ} {H HPlus : Finset (Fin n)}
    (hsub : H ⊂ HPlus) (hk_H : k ≤ H.card) (hk_bound : (0 < m → k ≤ m) ∧ (m = 0 → k ≤ 1))
    (hcalls : calls ≤ k * n) {callsA callsB : ℕ}
    (hcallsA : callsA = (HPlus \ H).card) (hcallsB : callsB = (Finset.univ \ HPlus).card) :
    k + 1 ≤ min n (max 2 (m + 1)) ∧ (0 < m → k + 1 ≤ min n (m + 1)) ∧
      (m = 0 → k + 1 ≤ min n 2) ∧ calls + callsA + callsB ≤ (k + 1) * n := by
  have hcard_HP : HPlus.card ≤ n := by simpa using Finset.card_le_univ HPlus
  have hcard_lt : H.card < HPlus.card := Finset.card_lt_card hsub
  have hsdiff_A := Finset.card_sdiff_of_subset hsub.subset
  have hsdiff_B : (Finset.univ \ HPlus).card = n - HPlus.card := by
    simpa using Finset.card_sdiff_of_subset (Finset.subset_univ HPlus)
  have hcalls_step : callsA + callsB ≤ n := by rw [hcallsA, hcallsB, hsdiff_A, hsdiff_B]; omega
  have hcalls_tot : calls + callsA + callsB ≤ (k + 1) * n := by
    calc calls + callsA + callsB = calls + (callsA + callsB) := Nat.add_assoc _ _ _
      _ ≤ k * n + n := Nat.add_le_add hcalls hcalls_step
      _ = (k + 1) * n := (Nat.succ_mul k n).symm
  refine ⟨?_, fun hm_pos ↦ ?_, fun hm0 ↦ ?_, hcalls_tot⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hk1 := hk_bound.2 rfl; omega
    · have hkm := hk_bound.1 hm_pos; omega
  · have hkm := hk_bound.1 hm_pos; omega
  · have hk1 := hk_bound.2 hm0; omega

section ULOOuter

variable {d n m : ℕ} [NeZero n] {P : MSProblem d n m}

private def phaseAPriorInv (O : SubproblemOracle P) (H : Finset (Fin n)) (fHat : EReal)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  (H = ∅ ∧ fHat = ⊤) ∨
    ∃ hH : H.Nonempty, P.IsLocalMin x ∧ fHat = (P.minPiece x : EReal) ∧
      P.minPiece x = H.inf' hH O.pieceOpt

/-- Universal sample-path outer loop of `ULO` from iteration index `k`. -/
inductive ULOLoopRun (O : SubproblemOracle P) (ρ ε εTilde : ℝ) :
    ℕ → ℕ → Fin n → Finset (Fin n) → Finset (Fin m) → EReal → EReal →
      EuclideanSpace ℝ (Fin d) → ULOOut d n m → Prop
  /-- Exit with exact global optimality when $\check{F}_{k+1} = \hat{F}_{k+1}$. -/
  | exitExact {k calls : ℕ} {iHat : Fin n} {H : Finset (Fin n)} {S : Finset (Fin m)}
      {fHat fCheck : EReal} {x : EuclideanSpace ℝ (Fin d)}
      {outA : PhaseAOut d n} {outB : PhaseBOut n m}
      (hA : IsPhaseARun O ρ iHat H fHat x outA)
      (hB : IsPhaseBRun O outA.iStar S fCheck outA.HPlus outB)
      (heq : outB.fCheckNext = outA.fHatNext) :
      ULOLoopRun O ρ ε εTilde k calls iHat H S fHat fCheck x
        ⟨outA.xNext, outA.fHatNext, outB.fCheckNext, outA.HPlus, outB.SPlus, k + 1,
          calls + outA.oracleCalls + outB.oracleCalls⟩
  /-- Exit at the outer `while` test when $\hat{F}_{k+1} - \check{F}_{k+1}$ meets tolerance. -/
  | exitTol {k calls : ℕ} {iHat : Fin n} {H : Finset (Fin n)} {S : Finset (Fin m)}
      {fHat fCheck : EReal} {x : EuclideanSpace ℝ (Fin d)}
      {outA : PhaseAOut d n} {outB : PhaseBOut n m}
      (hA : IsPhaseARun O ρ iHat H fHat x outA)
      (hB : IsPhaseBRun O outA.iStar S fCheck outA.HPlus outB)
      (hne : outB.fCheckNext ≠ outA.fHatNext)
      (hstop : ¬ uloContinue ε εTilde outA.fHatNext outB.fCheckNext) :
      ULOLoopRun O ρ ε εTilde k calls iHat H S fHat fCheck x
        ⟨outA.xNext, outA.fHatNext, outB.fCheckNext, outA.HPlus, outB.SPlus, k + 1,
          calls + outA.oracleCalls + outB.oracleCalls⟩
  /-- Advance to outer iteration `k + 1` when the optimality gap exceeds tolerance. -/
  | step {k calls : ℕ} {iHat : Fin n} {H : Finset (Fin n)} {S : Finset (Fin m)}
      {fHat fCheck : EReal} {x : EuclideanSpace ℝ (Fin d)}
      {outA : PhaseAOut d n} {outB : PhaseBOut n m} {res : ULOOut d n m}
      (hA : IsPhaseARun O ρ iHat H fHat x outA)
      (hB : IsPhaseBRun O outA.iStar S fCheck outA.HPlus outB)
      (hne : outB.fCheckNext ≠ outA.fHatNext)
      (hcont_loop : uloContinue ε εTilde outA.fHatNext outB.fCheckNext)
      (hnext : ULOLoopRun O ρ ε εTilde (k + 1) (calls + outA.oracleCalls + outB.oracleCalls)
        outB.iHatNext outA.HPlus outB.SPlus outA.fHatNext outB.fCheckNext outA.xNext res) :
      ULOLoopRun O ρ ε εTilde k calls iHat H S fHat fCheck x res

/-- Universal sample-path execution predicate for `ULO(iHat₀, εTilde, ε)`. -/
@[expose]
def IsULORun (O : SubproblemOracle P) (ρ ε εTilde : ℝ) (iHat₀ : Fin n) (res : ULOOut d n m) :
    Prop := ULOLoopRun O ρ ε εTilde 0 0 iHat₀ ∅ ∅ ⊤ ⊥ 0 res

/-- Definitional unfolding of `IsULORun`. -/
theorem isULORun_def (O : SubproblemOracle P) (ρ ε εTilde : ℝ) (iHat₀ : Fin n)
    (res : ULOOut d n m) :
    IsULORun O ρ ε εTilde iHat₀ res =
      ULOLoopRun O ρ ε εTilde 0 0 iHat₀ ∅ ∅ ⊤ ⊥ 0 res := by rfl

/-- Characterization of `IsULORun` in terms of `ULOLoopRun`. -/
theorem isULORun_iff (O : SubproblemOracle P) (ρ ε εTilde : ℝ) (iHat₀ : Fin n)
    (res : ULOOut d n m) :
    IsULORun O ρ ε εTilde iHat₀ res ↔
      ULOLoopRun O ρ ε εTilde 0 0 iHat₀ ∅ ∅ ⊤ ⊥ 0 res := by rfl

private lemma uloLoopRun_le_iters {O : SubproblemOracle P} {ρ ε εTilde : ℝ}
    {k calls : ℕ} {iHat : Fin n} {H : Finset (Fin n)} {S : Finset (Fin m)}
    {fHat fCheck : EReal} {x : EuclideanSpace ℝ (Fin d)} {res : ULOOut d n m}
    (hrun : ULOLoopRun O ρ ε εTilde k calls iHat H S fHat fCheck x res) : k + 1 ≤ res.iters := by
  induction hrun with
  | exitExact => exact le_rfl
  | exitTol => exact le_rfl
  | step _ _ _ _ _ ih => omega

/-- Monadic uniform-random `PMF` for the outer `ULO` loop. -/
@[expose]
noncomputable def uloLoopPMF (O : SubproblemOracle P) (ρ ε εTilde : ℝ) :
    ℕ → ℕ → ℕ → Fin n → Finset (Fin n) → Finset (Fin m) → EReal → EReal →
      EuclideanSpace ℝ (Fin d) → PMF (ULOOut d n m)
  | 0, k, calls, _, H, S, fHat, fCheck, x => PMF.pure ⟨x, fHat, fCheck, H, S, k, calls⟩
  | fuel + 1, k, calls, iHat, H, S, fHat, fCheck, x =>
    (phaseAPMF O ρ iHat H fHat x).bind fun outA ↦
      (phaseBPMF O outA.iStar S fCheck outA.HPlus).bind fun outB ↦
        let calls' := calls + outA.oracleCalls + outB.oracleCalls
        let decEq := Classical.propDecidable (outB.fCheckNext = outA.fHatNext)
        @ite _ (outB.fCheckNext = outA.fHatNext) decEq
          (PMF.pure ⟨outA.xNext, outA.fHatNext, outB.fCheckNext, outA.HPlus, outB.SPlus,
            k + 1, calls'⟩)
          (let decCont := Classical.propDecidable
             (uloContinue ε εTilde outA.fHatNext outB.fCheckNext)
           @ite _ (uloContinue ε εTilde outA.fHatNext outB.fCheckNext) decCont
             (uloLoopPMF O ρ ε εTilde fuel (k + 1) calls' outB.iHatNext outA.HPlus outB.SPlus
               outA.fHatNext outB.fCheckNext outA.xNext)
             (PMF.pure ⟨outA.xNext, outA.fHatNext, outB.fCheckNext, outA.HPlus, outB.SPlus,
               k + 1, calls'⟩))

/-- Zero-fuel unfolding of `uloLoopPMF`. -/
theorem uloLoopPMF_zero (O : SubproblemOracle P) (ρ ε εTilde : ℝ) (k calls : ℕ) (iHat : Fin n)
    (H : Finset (Fin n)) (S : Finset (Fin m)) (fHat fCheck : EReal)
    (x : EuclideanSpace ℝ (Fin d)) :
    uloLoopPMF O ρ ε εTilde 0 k calls iHat H S fHat fCheck x =
      PMF.pure ⟨x, fHat, fCheck, H, S, k, calls⟩ := by rfl

/-- Step unfolding of `uloLoopPMF`. -/
theorem uloLoopPMF_succ (O : SubproblemOracle P) (ρ ε εTilde : ℝ) (fuel k calls : ℕ)
    (iHat : Fin n) (H : Finset (Fin n)) (S : Finset (Fin m)) (fHat fCheck : EReal)
    (x : EuclideanSpace ℝ (Fin d)) :
    uloLoopPMF O ρ ε εTilde (fuel + 1) k calls iHat H S fHat fCheck x =
      (phaseAPMF O ρ iHat H fHat x).bind fun outA ↦
        (phaseBPMF O outA.iStar S fCheck outA.HPlus).bind fun outB ↦
          let calls' := calls + outA.oracleCalls + outB.oracleCalls
          let decEq := Classical.propDecidable (outB.fCheckNext = outA.fHatNext)
          @ite _ (outB.fCheckNext = outA.fHatNext) decEq
            (PMF.pure ⟨outA.xNext, outA.fHatNext, outB.fCheckNext, outA.HPlus, outB.SPlus,
              k + 1, calls'⟩)
            (let decCont := Classical.propDecidable
               (uloContinue ε εTilde outA.fHatNext outB.fCheckNext)
             @ite _ (uloContinue ε εTilde outA.fHatNext outB.fCheckNext) decCont
               (uloLoopPMF O ρ ε εTilde fuel (k + 1) calls' outB.iHatNext outA.HPlus outB.SPlus
                 outA.fHatNext outB.fCheckNext outA.xNext)
               (PMF.pure ⟨outA.xNext, outA.fHatNext, outB.fCheckNext, outA.HPlus, outB.SPlus,
                 k + 1, calls'⟩)) := by rfl

/-- Monadic uniform-random `PMF` for `ULO(iHat₀, εTilde, ε)` with fuel `n`. -/
@[expose]
noncomputable def uloPMF (O : SubproblemOracle P) (ρ ε εTilde : ℝ) (iHat₀ : Fin n) :
    PMF (ULOOut d n m) := uloLoopPMF O ρ ε εTilde n 0 0 iHat₀ ∅ ∅ ⊤ ⊥ 0

/-- Definitional unfolding of `uloPMF`. -/
theorem uloPMF_def (O : SubproblemOracle P) (ρ ε εTilde : ℝ) (iHat₀ : Fin n) :
    uloPMF O ρ ε εTilde iHat₀ = uloLoopPMF O ρ ε εTilde n 0 0 iHat₀ ∅ ∅ ⊤ ⊥ 0 := by rfl

private lemma support_uloLoopPMF_subset (O : SubproblemOracle P)
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet) {ρ : ℝ} (hρ : 0 ≤ ρ) (ε εTilde : ℝ) :
    ∀ {fuel k calls : ℕ} {iHat : Fin n} {H : Finset (Fin n)} {S : Finset (Fin m)}
      {fHat fCheck : EReal} {x : EuclideanSpace ℝ (Fin d)},
      iHat ∉ H → (Finset.univ \ H).card ≤ fuel → fCheck ≤ (O.optReal : EReal) →
      phaseAPriorInv O H fHat x →
      (uloLoopPMF O ρ ε εTilde fuel k calls iHat H S fHat fCheck x).support ⊆
        {res | ULOLoopRun O ρ ε εTilde k calls iHat H S fHat fCheck x res}
  | 0, _, _, iHat, H, _, _, _, _, hiHat, hfuel, _, _ => by
    exfalso
    have hpos : 0 < (Finset.univ \ H).card :=
      Finset.card_pos.mpr ⟨iHat, Finset.mem_sdiff.mpr ⟨Finset.mem_univ iHat, hiHat⟩⟩
    omega
  | fuel + 1, k, calls, iHat, H, S, fHat, fCheck, x, hiHat, hfuel, hfCheck_le, hprior => by
    intro res hres; dsimp [uloLoopPMF] at hres
    obtain ⟨outA, houtA_mem, hresB⟩ := PMF.mem_support_bind_iff _ _ _ |>.mp hres
    rw [support_phaseAPMF_eq] at houtA_mem
    obtain ⟨outB, houtB_mem, hbranch⟩ := PMF.mem_support_bind_iff _ _ _ |>.mp hresB
    have hB := support_phaseBPMF_subset O outA.iStar S fCheck outA.HPlus houtB_mem
    obtain ⟨hsub, _, hHP_ne, _, hloc_next, hfHat_min, hfHat_inf_fn, _⟩ :=
      houtA_mem.master_invariants hcont hρ hiHat hprior
    have hfHat_inf := hfHat_inf_fn hHP_ne
    split_ifs at hbranch with heq hcont_loop
    · rw [PMF.mem_support_pure_iff] at hbranch; subst hbranch
      exact ULOLoopRun.exitExact houtA_mem hB heq
    · have hiHatNext_not : outB.iHatNext ∉ outA.HPlus :=
        hB.notMem_of_fCheckNext_ne hHP_ne hfHat_min hfHat_inf hfCheck_le heq
      have hfuel_next : (Finset.univ \ outA.HPlus).card ≤ fuel := by
        have hsdiff_ss : Finset.univ \ outA.HPlus ⊂ Finset.univ \ H := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub.subset, fun heq_sd ↦ ?_⟩
          have hi_sd : iHat ∈ Finset.univ \ H :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ iHat, hiHat⟩
          rw [← heq_sd] at hi_sd
          exact (Finset.mem_sdiff.mp hi_sd).2
            (houtA_mem.mem_and_activeSet_subset_and_oracleCalls hiHat).2.1
        have hlt_card := Finset.card_lt_card hsdiff_ss; omega
      obtain ⟨c, hc_eq, hc_le, _⟩ := hB.fCheckNext_bounds hfCheck_le
        (ne_top_of_le_ne_top (EReal.coe_ne_top O.optReal) hfCheck_le)
      have hfCheckNext_le : outB.fCheckNext ≤ (O.optReal : EReal) :=
        hc_eq ▸ EReal.coe_le_coe_iff.mpr hc_le
      have hprior_next : phaseAPriorInv O outA.HPlus outA.fHatNext outA.xNext :=
        Or.inr ⟨hHP_ne, hloc_next, hfHat_min, EReal.coe_injective (hfHat_min.symm.trans hfHat_inf)⟩
      exact ULOLoopRun.step houtA_mem hB heq hcont_loop
        (support_uloLoopPMF_subset O hcont hρ ε εTilde hiHatNext_not hfuel_next
          hfCheckNext_le hprior_next hbranch)
    · rw [PMF.mem_support_pure_iff] at hbranch; subst hbranch
      exact ULOLoopRun.exitTol houtA_mem hB heq hcont_loop

/-- Every outcome in the support of `uloPMF` satisfies `IsULORun`. -/
theorem support_uloPMF_subset (O : SubproblemOracle P)
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ε εTilde : ℝ) (iHat₀ : Fin n) :
    (uloPMF O ρ ε εTilde iHat₀).support ⊆ {res | IsULORun O ρ ε εTilde iHat₀ res} :=
  support_uloLoopPMF_subset O hcont hρ ε εTilde (Finset.notMem_empty iHat₀) (by simp)
    bot_le (Or.inl ⟨rfl, rfl⟩)

private lemma uloLoopRun_optimality_and_bounds {O : SubproblemOracle P}
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet) {ρ ε εTilde : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    {k calls : ℕ} {iHat : Fin n} {H : Finset (Fin n)} {S : Finset (Fin m)}
    {fHat fCheck : EReal} {x : EuclideanSpace ℝ (Fin d)} {res : ULOOut d n m}
    (hrun : ULOLoopRun O ρ ε εTilde k calls iHat H S fHat fCheck x res)
    (hiHat : iHat ∉ H) (hk_H : k ≤ H.card) (hk_S : min m k ≤ S.card)
    (hk_bound : (0 < m → k ≤ m) ∧ (m = 0 → k ≤ 1)) (hcalls : calls ≤ k * n)
    (hfCheck_le : fCheck ≤ (O.optReal : EReal)) (hprior : phaseAPriorInv O H fHat x)
    (hm_opt : (0 < m → m ≤ k → O.pieceOpt iHat = O.optReal ∧ fCheck = (O.optReal : EReal)) ∧
      (m = 0 → 1 ≤ k → O.pieceOpt iHat = O.optReal ∧ fCheck = (O.optReal : EReal))) :
    res.x ∈ P.fullFeasible ∧ P.IsLocalMin res.x ∧
      P.minPiece res.x - O.optReal ≤ uloTol ε εTilde (P.minPiece res.x) ∧
      k + 1 ≤ res.iters ∧ res.iters ≤ min n (max 2 (m + 1)) ∧
      (0 < m → res.iters ≤ min n (m + 1)) ∧ (m = 0 → res.iters ≤ min n 2) ∧
      res.oracleCalls ≤ res.iters * n := by
  induction hrun with
  | @exitExact k' calls' iHat' H' S' fHat' fCheck' x' outA outB hA hB heq =>
    obtain ⟨hsub, _, _, _, hloc_next, hfHat_min, _, hcallsA⟩ :=
      hA.master_invariants hcont hρ hiHat hprior
    obtain ⟨c, hc_eq, hc_le, _⟩ := hB.fCheckNext_bounds hfCheck_le
      (ne_top_of_le_ne_top (EReal.coe_ne_top O.optReal) hfCheck_le)
    have hc_eq_min := EReal.coe_injective (hc_eq.symm.trans (heq.trans hfHat_min))
    have hgap : P.minPiece outA.xNext - O.optReal ≤ uloTol ε εTilde (P.minPiece outA.xNext) :=
      (by linarith : P.minPiece outA.xNext - O.optReal ≤ 0).trans
        (uloTol_nonneg εTilde hε (P.minPiece outA.xNext))
    obtain ⟨hi1, hi2, hi3, hct⟩ := uloExit_bounds hsub hk_H hk_bound hcalls hcallsA hB.2.2.2
    exact ⟨(P.isLocalMin_iff.mp hloc_next).1, hloc_next, hgap, le_rfl, hi1, hi2, hi3, hct⟩
  | @exitTol k' calls' iHat' H' S' fHat' fCheck' x' outA outB hA hB _ hstop =>
    obtain ⟨hsub, _, _, _, hloc_next, hfHat_min, _, hcallsA⟩ :=
      hA.master_invariants hcont hρ hiHat hprior
    obtain ⟨c, hc_eq, hc_le, _⟩ := hB.fCheckNext_bounds hfCheck_le
      (ne_top_of_le_ne_top (EReal.coe_ne_top O.optReal) hfCheck_le)
    have hstop_real : P.minPiece outA.xNext - c ≤ uloTol ε εTilde (P.minPiece outA.xNext) := by
      rw [hfHat_min, hc_eq, uloContinue_coe_iff] at hstop; linarith
    obtain ⟨hi1, hi2, hi3, hct⟩ := uloExit_bounds hsub hk_H hk_bound hcalls hcallsA hB.2.2.2
    exact ⟨(P.isLocalMin_iff.mp hloc_next).1, hloc_next, by linarith, le_rfl, hi1, hi2, hi3, hct⟩
  | @step k' calls' iHat' H' S' fHat' fCheck' x' outA outB res' hA hB hne _ _ ih =>
    obtain ⟨hsub, _, hHP_ne, _, hloc_next, hfHat_min, hfHat_inf_fn, hcallsA⟩ :=
      hA.master_invariants hcont hρ hiHat hprior
    have hfHat_inf := hfHat_inf_fn hHP_ne
    have hnot_already_opt :
        ¬ (O.pieceOpt iHat' = O.optReal ∧ fCheck' = (O.optReal : EReal)) := by
      rintro ⟨hiHat_opt, hfCheck_opt⟩
      have hiHat_HP := (hA.mem_and_activeSet_subset_and_oracleCalls hiHat).2.1
      have hinf_eq : outA.HPlus.inf' hHP_ne O.pieceOpt = O.optReal :=
        le_antisymm (hiHat_opt ▸ Finset.inf'_le O.pieceOpt hiHat_HP)
          (Finset.le_inf' hHP_ne O.pieceOpt fun i _ ↦ O.optReal_le_pieceOpt i)
      have hfHat_opt : outA.fHatNext = (O.optReal : EReal) := by rw [hfHat_inf, hinf_eq]
      obtain ⟨c, hc_eq, hc_le, hc_ge⟩ := hB.fCheckNext_bounds hfCheck_le
        (hfCheck_opt ▸ EReal.coe_ne_top O.optReal)
      have hc_ge_real : O.optReal ≤ c := EReal.coe_le_coe_iff.mp (hfCheck_opt ▸ hc_eq ▸ hc_ge)
      exact hne (hc_eq.trans (le_antisymm hc_le hc_ge_real ▸ hfHat_opt.symm))
    have hk_bound_next : (0 < m → k' + 1 ≤ m) ∧ (m = 0 → k' + 1 ≤ 1) :=
      ⟨fun hm_pos ↦ by
        have := hk_bound.1 hm_pos; by_contra hgt
        exact hnot_already_opt (hm_opt.1 hm_pos (by omega)),
       fun hm0 ↦ by
        have := hk_bound.2 hm0; by_contra hgt
        exact hnot_already_opt (hm_opt.2 hm0 (by omega))⟩
    have hiHatNext_not := hB.notMem_of_fCheckNext_ne hHP_ne hfHat_min hfHat_inf hfCheck_le hne
    have hk_H_next : k' + 1 ≤ outA.HPlus.card := by have := Finset.card_lt_card hsub; omega
    have hk_S_next : min m (k' + 1) ≤ outB.SPlus.card := by have := hB.splus_cond.2; omega
    have hcalls_next := (uloExit_bounds hsub hk_H hk_bound hcalls hcallsA hB.2.2.2).2.2.2
    obtain ⟨c, hc_eq, hc_le, _⟩ := hB.fCheckNext_bounds hfCheck_le
      (ne_top_of_le_ne_top (EReal.coe_ne_top O.optReal) hfCheck_le)
    have hfCheckNext_le : outB.fCheckNext ≤ (O.optReal : EReal) :=
      hc_eq ▸ EReal.coe_le_coe_iff.mpr hc_le
    have hprior_next : phaseAPriorInv O outA.HPlus outA.fHatNext outA.xNext :=
      Or.inr ⟨hHP_ne, hloc_next, hfHat_min, EReal.coe_injective (hfHat_min.symm.trans hfHat_inf)⟩
    have hSPlus_univ_opt : outB.SPlus = Finset.univ →
        O.pieceOpt outB.iHatNext = O.optReal ∧ outB.fCheckNext = (O.optReal : EReal) := by
      intro hSP_univ
      have hnu_all : ∀ i, O.checkNu outA.HPlus outB.SPlus i = O.pieceOpt i := fun i ↦ by
        rw [hSP_univ]; exact O.checkNu_univ_eq_pieceOpt outA.HPlus i
      obtain ⟨i₀, hi₀_opt⟩ := O.exists_pieceOpt_eq_optReal
      have hinf_eq_opt : Finset.univ.inf' Finset.univ_nonempty
          (O.checkNu outA.HPlus outB.SPlus) = O.optReal := by
        rw [funext hnu_all]
        exact le_antisymm (hi₀_opt ▸ Finset.inf'_le O.pieceOpt (Finset.mem_univ i₀))
          (Finset.le_inf' Finset.univ_nonempty O.pieceOpt fun j _ ↦ O.optReal_le_pieceOpt j)
      have hiHat_opt : O.pieceOpt outB.iHatNext = O.optReal := by
        rw [← hnu_all outB.iHatNext, hB.2.1, hinf_eq_opt]
      exact ⟨hiHat_opt,
        by rw [hB.2.2.1, hnu_all outB.iHatNext, hiHat_opt, max_eq_right hfCheck_le]⟩
    have hm_opt_next :
        (0 < m → m ≤ k' + 1 →
          O.pieceOpt outB.iHatNext = O.optReal ∧ outB.fCheckNext = (O.optReal : EReal)) ∧
        (m = 0 → 1 ≤ k' + 1 →
          O.pieceOpt outB.iHatNext = O.optReal ∧ outB.fCheckNext = (O.optReal : EReal)) := by
      refine ⟨fun hm_pos hmk ↦ hSPlus_univ_opt ?_, fun hm0 _ ↦ hSPlus_univ_opt ?_⟩
      · have hcard_SP_ge : m ≤ outB.SPlus.card := by omega
        exact Finset.eq_univ_of_card outB.SPlus
          (le_antisymm (by simpa using Finset.card_le_univ outB.SPlus) (by simpa using hcard_SP_ge))
      · subst hm0; exact Subsingleton.elim _ _
    obtain ⟨hx_res, hloc_res, hgap_res, hiters_lo, hiters_hi, hiters_pos, hiters_zero,
      hcalls_res⟩ := ih hiHatNext_not hk_H_next hk_S_next hk_bound_next hcalls_next hfCheckNext_le
        hprior_next hm_opt_next
    exact ⟨hx_res, hloc_res, hgap_res,
      Nat.le_trans (Nat.succ_le_succ (Nat.le_succ k')) hiters_lo,
      hiters_hi, hiters_pos, hiters_zero, hcalls_res⟩

/-- **Convergence, local optimality, and complexity theorem for `ULO` (sample-path form)**. -/
theorem IsULORun.optimality_and_iter_bound {O : SubproblemOracle P}
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet)
    {ρ ε εTilde : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hεTilde : 0 ≤ εTilde)
    {iHat₀ : Fin n} {res : ULOOut d n m} (hrun : IsULORun O ρ ε εTilde iHat₀ res) :
    res.x ∈ P.fullFeasible ∧ P.IsLocalMin res.x ∧
      P.minPiece res.x - O.optReal ≤ max ε (max 1 |P.minPiece res.x| * εTilde) ∧
      (εTilde = 0 → P.minPiece res.x - O.optReal ≤ ε) ∧
      (ε = 0 → P.minPiece res.x - O.optReal ≤ max 1 |P.minPiece res.x| * εTilde) ∧
      (ε = 0 ∧ εTilde = 0 →
        P.minPiece res.x = O.optReal ∧ IsMinOn P.minPiece P.fullFeasible res.x) ∧
      1 ≤ res.iters ∧ res.iters ≤ min n (max 2 (m + 1)) ∧
      (0 < m → res.iters ≤ min n (m + 1)) ∧ (m = 0 → res.iters ≤ min n 2) ∧
      res.oracleCalls ≤ res.iters * n ∧ res.oracleCalls ≤ n + res.iters * n := by
  obtain ⟨hx_feas, hloc, hgap, hiters_lo, hiters_hi, hiters_pos, hiters_zero, hcalls⟩ :=
    uloLoopRun_optimality_and_bounds hcont hρ hε hrun (Finset.notMem_empty iHat₀)
      (Nat.zero_le _) (by simp) ⟨fun _ ↦ Nat.zero_le m, fun _ ↦ Nat.zero_le 1⟩
      (by simp) bot_le (Or.inl ⟨rfl, rfl⟩) ⟨by omega, by omega⟩
  have habs : εTilde = 0 → P.minPiece res.x - O.optReal ≤ ε := fun h0 ↦ by
    have htol : uloTol ε εTilde (P.minPiece res.x) = ε := by
      rw [uloTol_def, h0, mul_zero, max_eq_left hε]
    exact htol ▸ hgap
  have hrel : ε = 0 → P.minPiece res.x - O.optReal ≤ max 1 |P.minPiece res.x| * εTilde :=
    fun h0 ↦ by
      have hnn := mul_nonneg (zero_le_one.trans (le_max_left 1 |P.minPiece res.x|)) hεTilde
      have htol : uloTol ε εTilde (P.minPiece res.x) = max 1 |P.minPiece res.x| * εTilde := by
        rw [uloTol_def, h0, max_eq_right hnn]
      exact htol ▸ hgap
  refine ⟨hx_feas, hloc, hgap, habs, hrel, ?_, hiters_lo, hiters_hi, hiters_pos, hiters_zero,
    hcalls, le_add_of_le_right hcalls⟩
  rintro ⟨hε0, hεT0⟩
  have hle : P.minPiece res.x ≤ O.optReal := by have h0 := habs hεT0; rw [hε0] at h0; linarith
  have heq_opt : P.minPiece res.x = O.optReal := le_antisymm hle (O.optReal_le_minPiece hx_feas)
  exact ⟨heq_opt, fun y hy ↦ by
    change P.minPiece res.x ≤ P.minPiece y; rw [heq_opt]; exact O.optReal_le_minPiece hy⟩

/-- Specialization of `IsULORun.optimality_and_iter_bound` under `HasConvexContinuousPieces P`. -/
theorem IsULORun.optimality_and_iter_bound_of_convexPieces {O : SubproblemOracle P}
    (hP : HasConvexContinuousPieces P) {ρ ε εTilde : ℝ}
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hεTilde : 0 ≤ εTilde)
    {iHat₀ : Fin n} {res : ULOOut d n m} (hrun : IsULORun O ρ ε εTilde iHat₀ res) :
    res.x ∈ P.fullFeasible ∧ P.IsLocalMin res.x ∧
      P.minPiece res.x - O.optReal ≤ max ε (max 1 |P.minPiece res.x| * εTilde) ∧
      1 ≤ res.iters ∧ (0 < m → res.iters ≤ min n (m + 1)) ∧ (m = 0 → res.iters ≤ min n 2) ∧
      res.oracleCalls ≤ res.iters * n := by
  obtain ⟨hx, hloc, hgap, _, _, _, hlo, _, hpos, hzero, hcalls, _⟩ :=
    hrun.optimality_and_iter_bound hP.continuousOn_baseSet hρ hε hεTilde
  exact ⟨hx, hloc, hgap, hlo, hpos, hzero, hcalls⟩

/-- **Probabilistic convergence of `uloPMF` (support form)**. -/
theorem uloPMF_support_optimality_and_iter_bound (O : SubproblemOracle P)
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet)
    {ρ ε εTilde : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hεTilde : 0 ≤ εTilde) (iHat₀ : Fin n) :
    (uloPMF O ρ ε εTilde iHat₀).support.Nonempty ∧
      ∀ res ∈ (uloPMF O ρ ε εTilde iHat₀).support,
        res.x ∈ P.fullFeasible ∧ P.IsLocalMin res.x ∧
          P.minPiece res.x - O.optReal ≤ max ε (max 1 |P.minPiece res.x| * εTilde) ∧
          (ε = 0 ∧ εTilde = 0 →
            P.minPiece res.x = O.optReal ∧ IsMinOn P.minPiece P.fullFeasible res.x) ∧
          1 ≤ res.iters ∧ res.iters ≤ min n (max 2 (m + 1)) ∧
          (0 < m → res.iters ≤ min n (m + 1)) ∧ (m = 0 → res.iters ≤ min n 2) ∧
          res.oracleCalls ≤ res.iters * n := by
  refine ⟨PMF.support_nonempty _, fun res hres ↦ ?_⟩
  have hrun := support_uloPMF_subset O hcont hρ ε εTilde iHat₀ hres
  obtain ⟨hx, hloc, hgap, _, _, hexact, hlo, hhi, hpos, hzero, hcalls, _⟩ :=
    hrun.optimality_and_iter_bound hcont hρ hε hεTilde
  exact ⟨hx, hloc, hgap, hexact, hlo, hhi, hpos, hzero, hcalls⟩

/-- **Probability-$1$ convergence of `uloPMF` (`OuterMeasure` form)**. -/
theorem uloPMF_toOuterMeasure_eq_one (O : SubproblemOracle P)
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet)
    {ρ ε εTilde : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hεTilde : 0 ≤ εTilde) (iHat₀ : Fin n) :
    (uloPMF O ρ ε εTilde iHat₀).toOuterMeasure
      {res | res.x ∈ P.fullFeasible ∧ P.IsLocalMin res.x ∧
        P.minPiece res.x - O.optReal ≤ max ε (max 1 |P.minPiece res.x| * εTilde) ∧
        1 ≤ res.iters ∧ res.iters ≤ min n (max 2 (m + 1)) ∧
        (0 < m → res.iters ≤ min n (m + 1)) ∧ res.oracleCalls ≤ res.iters * n} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]; intro res hres
  obtain ⟨hx, hloc, hgap, _, hlo, hhi, hpos, _, hcalls⟩ :=
    (uloPMF_support_optimality_and_iter_bound O hcont hρ hε hεTilde iHat₀).2 res hres
  exact ⟨hx, hloc, hgap, hlo, hhi, hpos, hcalls⟩

/-- **Practical early-exit certification right after Phase (a)** without executing Phase (b). -/
theorem IsPhaseARun.localMin_and_optGap_of_not_uloContinue {O : SubproblemOracle P}
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet) {ρ ε εTilde : ℝ} (hρ : 0 ≤ ρ)
    {iHat : Fin n} {H : Finset (Fin n)} {fHat fCheck : EReal} {xPrev : EuclideanSpace ℝ (Fin d)}
    {outA : PhaseAOut d n} (hiHat : iHat ∉ H) (hfCheck_le : fCheck ≤ (O.optReal : EReal))
    (hprior : (H = ∅ ∧ fHat = ⊤) ∨
      ∃ hH : H.Nonempty, P.IsLocalMin xPrev ∧ fHat = (P.minPiece xPrev : EReal) ∧
        P.minPiece xPrev = H.inf' hH O.pieceOpt)
    (hA : IsPhaseARun O ρ iHat H fHat xPrev outA)
    (hstop : ¬ uloContinue ε εTilde outA.fHatNext fCheck) :
    outA.xNext ∈ P.fullFeasible ∧ P.IsLocalMin outA.xNext ∧
      P.minPiece outA.xNext - O.optReal ≤ max ε (max 1 |P.minPiece outA.xNext| * εTilde) := by
  obtain ⟨_, _, _, _, hloc_next, hfHat_min, _, _⟩ := hA.master_invariants hcont hρ hiHat hprior
  have hx_feas : outA.xNext ∈ P.fullFeasible := (P.isLocalMin_iff.mp hloc_next).1
  cases fCheck with
  | bot =>
    exfalso; apply hstop; rw [uloContinue_def, hfHat_min, EReal.coe_sub_bot]
    exact EReal.coe_lt_top _
  | top => exact absurd (top_unique hfCheck_le) (EReal.coe_ne_top O.optReal)
  | coe c =>
    have hc_le : c ≤ O.optReal := EReal.coe_le_coe_iff.mp hfCheck_le
    rw [hfHat_min, uloContinue_coe_iff, uloTol_def] at hstop
    exact ⟨hx_feas, hloc_next, by linarith⟩

/-- **Unconditional compact-`(MS)` convergence theorem** via Weierstrass compactness. -/
theorem exists_ulo_localMin_and_optGap_of_isCompact (P : MSProblem d n m)
    (hK : IsCompact P.baseSet) (hfeas : P.fullFeasible.Nonempty)
    (hf : ∀ i, ContinuousOn (P.piece i) P.baseSet)
    (hc : ∀ j, ContinuousOn (P.constraint j) P.baseSet)
    {ρ ε εTilde : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hεTilde : 0 ≤ εTilde) (iHat₀ : Fin n) :
    ∃ (O : SubproblemOracle P) (res : ULOOut d n m),
      res ∈ (uloPMF O ρ ε εTilde iHat₀).support ∧ IsULORun O ρ ε εTilde iHat₀ res ∧
      res.x ∈ P.fullFeasible ∧ P.IsLocalMin res.x ∧
      P.minPiece res.x - P.optVal.toReal ≤ max ε (max 1 |P.minPiece res.x| * εTilde) ∧
      (ε = 0 ∧ εTilde = 0 → IsMinOn P.minPiece P.fullFeasible res.x) ∧
      1 ≤ res.iters ∧ res.iters ≤ min n (max 2 (m + 1)) ∧
      (0 < m → res.iters ≤ min n (m + 1)) ∧ res.oracleCalls ≤ res.iters * n := by
  obtain ⟨Ofull⟩ := P.nonempty_fullSubproblemOracle_of_isCompact hK hfeas hf hc
  let O := Ofull.toSubproblemOracle
  obtain ⟨⟨res, hres_mem⟩, hprop⟩ :=
    uloPMF_support_optimality_and_iter_bound O hf hρ hε hεTilde iHat₀
  have hrun := support_uloPMF_subset O hf hρ ε εTilde iHat₀ hres_mem
  obtain ⟨hx, hloc, hgap, hexact, hlo, hhi, hpos, _, hcalls⟩ := hprop res hres_mem
  have hopt_toReal : P.optVal.toReal = O.optReal := by rw [← O.coe_optReal, EReal.toReal_coe]
  exact ⟨O, res, hres_mem, hrun, hx, hloc, hopt_toReal.symm ▸ hgap,
    fun hz ↦ (hexact hz).2, hlo, hhi, hpos, hcalls⟩

end ULOOuter

private lemma vec1_mem_closedBall_two (c : ℝ) (hc : -2 ≤ c ∧ c ≤ 2) :
    vec1 c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖vec1 c‖ = |c| := by
    have hsq : ‖vec1 c‖ ^ 2 = |c| ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg (vec1 c), abs_nonneg c]
  rw [hnorm, abs_le]; exact hc

/-- Unconstrained two-piece `MSProblem 1 2 0` on $\mathcal{X} = [-2, 2]$ witnessing $K = 2$. -/
@[expose]
noncomputable def unconstrainedTwoPieceProblem : MSProblem 1 2 0 where
  baseSet := Metric.closedBall 0 2
  piece i x := if i = 0 then (x 0 - 1) ^ 2 + 1 else (x 0 + 1) ^ 2
  constraint := Fin.elim0

/-- Base set of `unconstrainedTwoPieceProblem`. -/
theorem unconstrainedTwoPieceProblem_baseSet :
    unconstrainedTwoPieceProblem.baseSet = Metric.closedBall 0 2 := by rfl

/-- Piece evaluation of `unconstrainedTwoPieceProblem`. -/
theorem unconstrainedTwoPieceProblem_piece (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    unconstrainedTwoPieceProblem.piece i x =
      if i = 0 then (x 0 - 1) ^ 2 + 1 else (x 0 + 1) ^ 2 := by rfl

/-- Constraint evaluation of `unconstrainedTwoPieceProblem`. -/
theorem unconstrainedTwoPieceProblem_constraint (j : Fin 0) (x : EuclideanSpace ℝ (Fin 1)) :
    unconstrainedTwoPieceProblem.constraint j x = Fin.elim0 j := Fin.elim0 j

/-- Explicit deterministic `FullSubproblemOracle` for `unconstrainedTwoPieceProblem`. -/
noncomputable def unconstrainedTwoPieceFullOracle :
    FullSubproblemOracle unconstrainedTwoPieceProblem where
  minimizer H _ := if (1 : Fin 2) ∈ H then vec1 (-1) else vec1 1
  minimizer_mem := by
    intro _ _ _; rw [MSProblem.mem_feasibleSet_iff]
    split_ifs <;> exact ⟨vec1_mem_closedBall_two _ (by norm_num), fun j _ ↦ Fin.elim0 j⟩
  minimizer_le := by
    intro H hH _ x _; split_ifs with h1
    · have hle0 : (H.inf' hH fun i ↦ unconstrainedTwoPieceProblem.piece i (vec1 (-1))) ≤ 0 :=
        (Finset.inf'_le _ h1).trans_eq (by simp [unconstrainedTwoPieceProblem])
      refine hle0.trans (Finset.le_inf' hH _ fun i _ ↦ ?_)
      fin_cases i
      · dsimp [unconstrainedTwoPieceProblem]; positivity
      · dsimp [unconstrainedTwoPieceProblem]; positivity
    · obtain ⟨i₀, hi₀⟩ := hH
      have hi₀_eq : i₀ = 0 := by fin_cases i₀ <;> simp_all
      have hH_eq : H = {0} := by
        ext i; fin_cases i
        · simp [hi₀_eq ▸ hi₀]
        · simp [h1]
      subst hH_eq
      simp only [Finset.inf'_singleton, unconstrainedTwoPieceProblem, ↓reduceIte, vec1_apply]
      nlinarith [sq_nonneg (x 0 - 1)]

/-- Sharpness witness for $m = 0$: every sample path on `unconstrainedTwoPieceProblem` starting at
$\hat{i}_0 = 0$ with $\rho = \epsilon = \tilde{\epsilon} = 0$ takes `res.iters = 2 > min 2 1`. -/
theorem exists_ulo_m_zero_iters_eq_two :
    HasConvexContinuousPieces unconstrainedTwoPieceProblem ∧
      (∃ res, IsULORun unconstrainedTwoPieceFullOracle.toSubproblemOracle 0 0 0 0 res) ∧
      ∀ res, IsULORun unconstrainedTwoPieceFullOracle.toSubproblemOracle 0 0 0 0 res →
        res.iters = 2 ∧ ¬ res.iters ≤ min 2 (0 + 1) := by
  let P := unconstrainedTwoPieceProblem; let O := unconstrainedTwoPieceFullOracle.toSubproblemOracle
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hsq_cvx : ∀ c d₀ : ℝ,
      ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 + c) ^ 2 + d₀) := fun c d₀ ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hid : a * x 0 + b * y 0 + c = a * (x 0 + c) + b * (y 0 + c) := by
      calc a * x 0 + b * y 0 + c = a * x 0 + b * y 0 + (a + b) * c := by rw [hab, one_mul]
        _ = a * (x 0 + c) + b * (y 0 + c) := by ring
    have hdiff := mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((x 0 + c) - (y 0 + c)))
    have h1 : (a * (x 0 + c) + b * (y 0 + c)) ^ 2 = (a + b) * (a * (x 0 + c) ^ 2 +
        b * (y 0 + c) ^ 2) - a * b * ((x 0 + c) - (y 0 + c)) ^ 2 := by ring
    have hd : a * d₀ + b * d₀ = (a + b) * d₀ := by ring
    rw [hid]; rw [hab, one_mul] at h1 hd; linarith
  have hP_cvx : HasConvexContinuousPieces P :=
    hasConvexContinuousPieces_iff.mpr fun i ↦ ⟨Set.univ, Set.subset_univ _, convex_univ,
      by fin_cases i
         · exact (((proj0.continuous.sub continuous_const).pow 2).add continuous_const).continuousOn
         · exact ((proj0.continuous.add continuous_const).pow 2).continuousOn,
      by fin_cases i
         · dsimp [P, unconstrainedTwoPieceProblem]; simpa [sub_eq_add_neg] using hsq_cvx (-1) 1
         · dsimp [P, unconstrainedTwoPieceProblem]; simpa using hsq_cvx 1 0⟩
  have hx0 : O.pieceMin 0 = vec1 1 := by
    rw [SubproblemOracle.pieceMin_def]
    change unconstrainedTwoPieceFullOracle.minimizer {0} Finset.univ = vec1 1
    simp [unconstrainedTwoPieceFullOracle]
  have hopt0 : O.pieceOpt 0 = 1 := by
    rw [O.pieceOpt_def, hx0]; simp [unconstrainedTwoPieceProblem]
  have hx1 : O.pieceMin 1 = vec1 (-1) := by
    rw [SubproblemOracle.pieceMin_def]
    change unconstrainedTwoPieceFullOracle.minimizer {1} Finset.univ = vec1 (-1)
    simp [unconstrainedTwoPieceFullOracle]
  have hopt1 : O.pieceOpt 1 = 0 := by
    rw [O.pieceOpt_def, hx1]; simp [unconstrainedTwoPieceProblem]
  have hmin0 : P.minPiece (O.pieceMin 0) = 1 := by
    refine le_antisymm ((O.pieceOpt_def 0 ▸ P.minPiece_le_piece 0 _).trans_eq hopt0) ?_
    rw [P.le_minPiece_iff]; intro i; fin_cases i <;> rw [hx0] <;>
      norm_num [P, unconstrainedTwoPieceProblem]
  have hact0 : P.activeSet 0 (O.pieceMin 0) = {0} := by
    ext i; rw [P.mem_activeSet_iff, hmin0, add_zero]
    fin_cases i <;> rw [hx0] <;> norm_num [P, unconstrainedTwoPieceProblem]
  have hex : ∃ res, IsULORun O 0 0 0 0 res := by
    obtain ⟨res, hres⟩ := PMF.support_nonempty (uloPMF O 0 0 0 0)
    exact ⟨res, support_uloPMF_subset O hP_cvx.continuousOn_baseSet le_rfl 0 0 0 hres⟩
  refine ⟨hP_cvx, hex, fun res hrun ↦ ?_⟩
  have hhi := (hrun.optimality_and_iter_bound hP_cvx.continuousOn_baseSet
    le_rfl le_rfl le_rfl).2.2.2.2.2.2.2.2.2.1 rfl
  have hout1 : ∀ (outA : PhaseAOut 1 2) (outB : PhaseBOut 2 0),
      IsPhaseARun O 0 0 ∅ ⊤ 0 outA → IsPhaseBRun O outA.iStar ∅ ⊥ outA.HPlus outB →
      outA.fHatNext = ((1 : ℝ) : EReal) ∧ outB.fCheckNext = ((0 : ℝ) : EReal) := by
    intro outA outB hA hB
    obtain ⟨iS, xB, HP, c, hinner, hout⟩ := hA
    have hV0 : P.activeSet 0 (O.pieceMin 0) \ insert (0 : Fin 2) ∅ = ∅ := by simp [hact0]
    change PhaseAInnerRun O 0 1 0 (O.pieceMin 0) (P.minPiece (O.pieceMin 0)) {0}
      (P.activeSet 0 (O.pieceMin 0) \ insert 0 ∅) iS xB HP c at hinner
    rw [hV0] at hinner
    have hxB : xB = O.pieceMin 0 := by
      cases hinner with
      | done => rfl
      | reject hi => simp at hi
      | accept hi => simp at hi
    have hfHatA : outA.fHatNext = ((1 : ℝ) : EReal) := by
      rw [hout, mkPhaseAOut_fHatNext_top, hxB, hmin0]
    have hinfB : Finset.univ.inf' Finset.univ_nonempty
        (O.checkNu outA.HPlus outB.SPlus) = 0 := by
      rw [Subsingleton.elim outB.SPlus Finset.univ]
      refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 1)).trans_eq
          (by rw [O.checkNu_univ_eq_pieceOpt, hopt1]))
        (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
      rw [O.checkNu_univ_eq_pieceOpt]; fin_cases i
      · exact hopt0.ge.trans' zero_le_one
      · exact hopt1.ge
    exact ⟨hfHatA, by rw [hB.2.2.1, hB.2.1, hinfB, max_eq_right bot_le]⟩
  have hge2 : 2 ≤ res.iters := by
    cases hrun with
    | exitExact hA hB heq =>
      obtain ⟨hfH, hfC⟩ := hout1 _ _ hA hB
      rw [hfH, hfC] at heq; exact absurd (EReal.coe_injective heq) zero_ne_one
    | exitTol hA hB _ hstop =>
      obtain ⟨hfH, hfC⟩ := hout1 _ _ hA hB; exfalso; apply hstop
      rw [hfH, hfC, uloContinue_coe_iff, uloTol_def]; norm_num
    | step _ _ _ _ hnext => exact uloLoopRun_le_iters hnext
  exact ⟨by omega, by omega⟩

end Papers.arxiv_2412_04625
