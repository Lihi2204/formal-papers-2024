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

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2412_04625.PassiveNeutrality

/-!
# Phase (a) Local Search and Phase (b) Lower-Model Suggestion for `ULO`

This module formalizes Phase (a) (upper-model local search, both sample-path relational and monadic
uniform-random `PMF` semantics, and its local-optimality and oracle-call invariants) and Phase (b)
(lower-model piece suggestion, global certification when a visited piece is selected, and a
concrete counterexample showing why Phase (b) must receive the updated visited set $H_+ = H_{k+1}$)
from Section 3.2 of Guillaume Van Dessel and François Glineur, *"Global minimization of a minimum of
a finite collection of functions"* (`arXiv:2412.04625v1`), proved under standard Lean axioms.

## Main declarations

- **Phase (a) local search**: `PhaseAOut`, `PhaseAInnerRun`, `mkPhaseAOut`, `IsPhaseARun`,
  `phaseAInnerPMF`, `phaseAPMF`, `support_phaseAPMF_eq`,
  `IsPhaseARun.mem_and_activeSet_subset_and_oracleCalls`, `IsPhaseARun.isLocalMin_xBar_of_lt`,
  `IsPhaseARun.master_invariants`, `exists_phaseA_lt_fHat_pieceOpt_ne_minPiece`.
- **Phase (b) lower-model suggestion**: `SubproblemOracle.checkNu`,
  `SubproblemOracle.checkNu_le_pieceOpt`, `SubproblemOracle.inf'_checkNu_le_optReal`, `PhaseBOut`,
  `IsPhaseBRun`, `canonicalCheckNuArgmin`, `phaseBPMF`, `support_phaseBPMF_subset`,
  `IsPhaseBRun.splus_cond`, `IsPhaseBRun.fCheckNext_bounds`, `IsPhaseBRun.global_cert_of_mem`,
  `IsPhaseBRun.notMem_of_fCheckNext_ne`, `phaseBStaleHProblem`, `phaseBStaleHFullOracle`,
  `exists_alg1_stale_H_repeats_visited_piece`.

## Source correspondence

- Section 3.2:
  `PhaseAInnerRun`, `IsPhaseARun`, `phaseAPMF`, `support_phaseAPMF_eq`,
  `IsPhaseARun.master_invariants`, `SubproblemOracle.checkNu`, `IsPhaseBRun`, `phaseBPMF`,
  `IsPhaseBRun.global_cert_of_mem`, `exists_alg1_stale_H_repeats_visited_piece`.

## Formalization Notes

- **Algorithm 1 Phase-(b) visited-set argument (`interacttfssample.tex:534`)**: line 534 writes
  `phase-(b)(i^*_k, S_k, \check{F}_k, H_k)` with stale $H_k$ instead of $H_+ = H_{k+1}$ (specified
  in Algorithm 3, `interacttfssample.tex:598–604`, and line 609). Passing $H_k$ can fail to
  certify global optimality and return an already-visited piece $\hat{i}_{k+1} \in H_{k+1}$
  (`exists_alg1_stale_H_repeats_visited_piece`).
- **Algorithm 3 empty-set sampling guard (`interacttfssample.tex:602`)**: Algorithm 3 line 1 writes
  $\bar{j} \sim \mathrm{Uni}([m] \setminus S)$, which is undefined whenever $S = [m]$ (reached at
  $k = 0$ on unconstrained $m = 0$ instances and on the $(m+1)$-th outer iteration of constrained
  $m \ge 1$ instances attaining $K = m + 1$). Both `IsPhaseBRun` and `phaseBPMF` guard this state
  via an explicit `S = Finset.univ` no-op branch (`out.SPlus = Finset.univ`).
- **Phase (a) exit claim $\nu^{(i^*)} = F(\bar{x})$ (`interacttfssample.tex:585`)**: the first
  bullet analyzing Phase (a) claims $\nu^{(i^*)} = F(\bar{x})$ whenever $F(\bar{x}) < \hat{F}$,
  citing Remark 2. However, Phase (a) only rejects pieces with $\nu^{(i)} \ge F(\bar{x})$ (rather
  than $\nu^{(i)} \ge \nu^{(i^*)}$), so on $f^{(0)} \equiv 1, f^{(1)} \equiv 0$ starting from
  $\hat{i} = 0$, Phase (a) exits with $i^* = 0$ and $F(\bar{x}) = 0 < \hat{F} = \infty$ while
  $\nu^{(i^*)} = 1 \neq 0 = F(\bar{x})$ (`exists_phaseA_lt_fHat_pieceOpt_ne_minPiece`).
  `IsPhaseARun.isLocalMin_xBar_of_lt` avoids this slip by proving local optimality directly from
  $\nu^{(i)} \ge F(\bar{x})$.
-/

public section

open Filter Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2412_04625

private lemma coe_max_ereal (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

private lemma disjoint_sdiff_self {α : Type*} [DecidableEq α] (s t : Finset α) :
    Disjoint (s \ t) t := Finset.disjoint_left.mpr fun _ h ↦ (Finset.mem_sdiff.mp h).2

private lemma card_insert_sdiff_eq {n : ℕ} {H HP : Finset (Fin n)} {iBar : Fin n}
    (hsub : H ⊂ HP) (hi_notHP : iBar ∉ HP) {calls : ℕ} (hcalls : calls = (HP \ H).card) :
    calls + 1 = (insert iBar HP \ H).card := by
  rw [Finset.insert_sdiff_of_notMem HP (fun hH ↦ hi_notHP (hsub.subset hH)),
    Finset.card_insert_of_notMem (fun hm ↦ hi_notHP (Finset.mem_sdiff.mp hm).1), ← hcalls]

/-! ### 1. Phase (a): Local-Search Upper-Model Minimization and Master Invariants -/

/-- Output record of a single execution of Phase (a). -/
structure PhaseAOut (d n : ℕ) where
  /-- Last accepted piece index $i^* \in H_+ \setminus H$. -/
  iStar : Fin n
  /-- Terminal inner-loop iterate $\bar{x} = x^*(i^*)$. -/
  xBar : EuclideanSpace ℝ (Fin d)
  /-- Updated set of visited pieces $H_+ \subseteq [n]$. -/
  HPlus : Finset (Fin n)
  /-- Updated best upper bound $\hat{F}_{k+1}$. -/
  fHatNext : EReal
  /-- Updated best local-minimum iterate $x_{k+1}$. -/
  xNext : EuclideanSpace ℝ (Fin d)
  /-- Number of full-constraint subproblem oracle calls $x^*(\bar{i})$ made in Phase (a). -/
  oracleCalls : ℕ

section PhaseA

variable {d n m : ℕ} [NeZero n] {P : MSProblem d n m}

/-- Universal sample-path relation for the inner `while V ≠ ∅` loop of Phase (a). -/
inductive PhaseAInnerRun (O : SubproblemOracle P) (ρ : ℝ) :
    ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ → Finset (Fin n) → Finset (Fin n) →
      Fin n → EuclideanSpace ℝ (Fin d) → Finset (Fin n) → ℕ → Prop
  /-- Exit the inner loop when no untested $\rho$-active pieces remain (`V = ∅`). -/
  | done (calls : ℕ) (iStar : Fin n) (xBar : EuclideanSpace ℝ (Fin d)) (R : ℝ)
      (HPlus : Finset (Fin n)) :
      PhaseAInnerRun O ρ calls iStar xBar R HPlus ∅ iStar xBar HPlus calls
  /-- Reject candidate `iBar ∈ V` when `R ≤ O.pieceOpt iBar`, removing `iBar` from `V`. -/
  | reject {calls : ℕ} {iStar : Fin n} {xBar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
      {HPlus V : Finset (Fin n)} {iBar iStarOut : Fin n}
      {xBarOut : EuclideanSpace ℝ (Fin d)} {HPlusOut : Finset (Fin n)} {callsOut : ℕ}
      (hiBar : iBar ∈ V) (hge : R ≤ O.pieceOpt iBar)
      (hnext : PhaseAInnerRun O ρ (calls + 1) iStar xBar R (insert iBar HPlus) (V.erase iBar)
        iStarOut xBarOut HPlusOut callsOut) :
      PhaseAInnerRun O ρ calls iStar xBar R HPlus V iStarOut xBarOut HPlusOut callsOut
  /-- Accept candidate `iBar ∈ V` when `O.pieceOpt iBar < R`, moving to `O.pieceMin iBar`. -/
  | accept {calls : ℕ} {iStar : Fin n} {xBar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
      {HPlus V : Finset (Fin n)} {iBar iStarOut : Fin n}
      {xBarOut : EuclideanSpace ℝ (Fin d)} {HPlusOut : Finset (Fin n)} {callsOut : ℕ}
      (hiBar : iBar ∈ V) (hlt : O.pieceOpt iBar < R)
      (hnext : PhaseAInnerRun O ρ (calls + 1) iBar (O.pieceMin iBar)
        (P.minPiece (O.pieceMin iBar)) (insert iBar HPlus)
        (P.activeSet ρ (O.pieceMin iBar) \ insert iBar HPlus)
        iStarOut xBarOut HPlusOut callsOut) :
      PhaseAInnerRun O ρ calls iStar xBar R HPlus V iStarOut xBarOut HPlusOut callsOut

/-- Final upper-bound update `(fHatNext, xNext)` at the end of Phase (a). -/
@[expose]
noncomputable def mkPhaseAOut (P : MSProblem d n m) (fHat : EReal)
    (xPrev : EuclideanSpace ℝ (Fin d)) (iStar : Fin n) (xBar : EuclideanSpace ℝ (Fin d))
    (HPlus : Finset (Fin n)) (calls : ℕ) : PhaseAOut d n :=
  let dec := Classical.propDecidable ((P.minPiece xBar : EReal) < fHat)
  @ite _ ((P.minPiece xBar : EReal) < fHat) dec
    ⟨iStar, xBar, HPlus, (P.minPiece xBar : EReal), xBar, calls⟩
    ⟨iStar, xBar, HPlus, fHat, xPrev, calls⟩

private lemma mkPhaseAOut_proj (fHat : EReal) (xPrev : EuclideanSpace ℝ (Fin d))
    (iStar : Fin n) (xBar : EuclideanSpace ℝ (Fin d)) (HPlus : Finset (Fin n)) (calls : ℕ) :
    (mkPhaseAOut P fHat xPrev iStar xBar HPlus calls).iStar = iStar ∧
      (mkPhaseAOut P fHat xPrev iStar xBar HPlus calls).xBar = xBar ∧
      (mkPhaseAOut P fHat xPrev iStar xBar HPlus calls).HPlus = HPlus := by
  dsimp [mkPhaseAOut]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- Terminal upper bound `fHatNext` of `mkPhaseAOut` when `fHat = ⊤`. -/
@[simp]
theorem mkPhaseAOut_fHatNext_top (xPrev : EuclideanSpace ℝ (Fin d)) (iStar : Fin n)
    (xBar : EuclideanSpace ℝ (Fin d)) (HPlus : Finset (Fin n)) (calls : ℕ) :
    (mkPhaseAOut P ⊤ xPrev iStar xBar HPlus calls).fHatNext = (P.minPiece xBar : EReal) := by
  dsimp [mkPhaseAOut]; rw [ite_eq_left (EReal.coe_lt_top _)]

/-- Universal sample-path semantics for Phase (a) starting from `iHat` and visited set `H`. -/
@[expose]
def IsPhaseARun (O : SubproblemOracle P) (ρ : ℝ) (iHat : Fin n) (H : Finset (Fin n))
    (fHat : EReal) (xPrev : EuclideanSpace ℝ (Fin d)) (out : PhaseAOut d n) : Prop :=
  let xBar₀ := O.pieceMin iHat; let H₁ := insert iHat H
  ∃ iStar xBar HPlus calls,
    PhaseAInnerRun O ρ 1 iHat xBar₀ (P.minPiece xBar₀) H₁ (P.activeSet ρ xBar₀ \ H₁)
      iStar xBar HPlus calls ∧ out = mkPhaseAOut P fHat xPrev iStar xBar HPlus calls

/-- Monadic uniform-random `PMF` for the inner `while V ≠ ∅` loop of Phase (a). -/
noncomputable def phaseAInnerPMF (O : SubproblemOracle P) (ρ : ℝ) :
    ℕ → ℕ → Fin n → EuclideanSpace ℝ (Fin d) → ℝ → Finset (Fin n) → Finset (Fin n) →
      PMF (Fin n × EuclideanSpace ℝ (Fin d) × Finset (Fin n) × ℕ)
  | 0, calls, iStar, xBar, _, HPlus, _ => PMF.pure (iStar, xBar, HPlus, calls)
  | fuel + 1, calls, iStar, xBar, R, HPlus, V =>
    if hV : V.Nonempty then
      (uniformFinsetPMF V hV).bind fun iBar ↦
        let HNext := insert iBar HPlus
        let dec := Classical.propDecidable (R ≤ O.pieceOpt iBar)
        @ite _ (R ≤ O.pieceOpt iBar) dec
          (phaseAInnerPMF O ρ fuel (calls + 1) iStar xBar R HNext (V.erase iBar))
          (let xTilde := O.pieceMin iBar
           phaseAInnerPMF O ρ fuel (calls + 1) iBar xTilde (P.minPiece xTilde) HNext
             (P.activeSet ρ xTilde \ HNext))
    else PMF.pure (iStar, xBar, HPlus, calls)

/-- Monadic uniform-random `PMF` for Phase (a). -/
noncomputable def phaseAPMF (O : SubproblemOracle P) (ρ : ℝ) (iHat : Fin n) (H : Finset (Fin n))
    (fHat : EReal) (xPrev : EuclideanSpace ℝ (Fin d)) : PMF (PhaseAOut d n) :=
  let xBar₀ := O.pieceMin iHat; let H₁ := insert iHat H
  (phaseAInnerPMF O ρ (Finset.univ \ H₁).card 1 iHat xBar₀ (P.minPiece xBar₀) H₁
    (P.activeSet ρ xBar₀ \ H₁)).bind fun q ↦
      PMF.pure (mkPhaseAOut P fHat xPrev q.1 q.2.1 q.2.2.1 q.2.2.2)

private lemma phaseAInnerRun_empty_iff (O : SubproblemOracle P) (ρ : ℝ) (calls c : ℕ)
    (iStar iS : Fin n) (xBar xB : EuclideanSpace ℝ (Fin d)) (R : ℝ) (HPlus HP : Finset (Fin n)) :
    (iS = iStar ∧ xB = xBar ∧ HP = HPlus ∧ c = calls) ↔
      PhaseAInnerRun O ρ calls iStar xBar R HPlus ∅ iS xB HP c := by
  refine ⟨fun ⟨rfl, rfl, rfl, rfl⟩ ↦ PhaseAInnerRun.done _ _ _ _ _, fun hrun ↦ ?_⟩
  cases hrun with
  | done => exact ⟨rfl, rfl, rfl, rfl⟩
  | reject hiBar => simp at hiBar
  | accept hiBar => simp at hiBar

private lemma mem_support_phaseAInnerPMF_iff (O : SubproblemOracle P) (ρ : ℝ) :
    ∀ {fuel calls : ℕ} {iStar : Fin n} {xBar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
      {HPlus V : Finset (Fin n)} {q : Fin n × EuclideanSpace ℝ (Fin d) × Finset (Fin n) × ℕ},
      Disjoint V HPlus → (Finset.univ \ HPlus).card ≤ fuel →
      (q ∈ (phaseAInnerPMF O ρ fuel calls iStar xBar R HPlus V).support ↔
        PhaseAInnerRun O ρ calls iStar xBar R HPlus V q.1 q.2.1 q.2.2.1 q.2.2.2)
  | 0, calls, iStar, xBar, R, HPlus, V, ⟨iS, xB, HP, c⟩, hdisj, hfuel => by
    have hV_empty : V = ∅ := by
      have hcompl : Finset.univ \ HPlus = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
      refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_
      have hj_mem : j ∈ Finset.univ \ HPlus :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, Finset.disjoint_left.mp hdisj hj⟩
      simp [hcompl] at hj_mem
    subst hV_empty
    simp only [phaseAInnerPMF, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq]
    exact phaseAInnerRun_empty_iff O ρ calls c iStar iS xBar xB R HPlus HP
  | fuel + 1, calls, iStar, xBar, R, HPlus, V, ⟨iS, xB, HP, c⟩, hdisj, hfuel => by
    dsimp [phaseAInnerPMF]; split_ifs with hV
    · rw [PMF.mem_support_bind_iff]; simp only [mem_support_uniformFinsetPMF]
      have hstep : ∀ iBar ∈ V, (Finset.univ \ insert iBar HPlus).card ≤ fuel := fun iBar hiBar ↦ by
        have hi_sdiff : iBar ∈ Finset.univ \ HPlus :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ iBar, Finset.disjoint_left.mp hdisj hiBar⟩
        have hsdiff_eq : Finset.univ \ insert iBar HPlus = (Finset.univ \ HPlus).erase iBar := by
          ext j; by_cases hj : j = iBar <;> simp [hj]
        have hcard := Finset.card_erase_add_one hi_sdiff; rw [hsdiff_eq]; omega
      have hdisj_erase : ∀ iBar, Disjoint (V.erase iBar) (insert iBar HPlus) := fun iBar ↦
        Finset.disjoint_left.mpr fun j hj ↦ by
          obtain ⟨hji, hjV⟩ := Finset.mem_erase.mp hj
          simp [hji, Finset.disjoint_left.mp hdisj hjV]
      constructor
      · rintro ⟨iBar, hiBar, hmem⟩; split_ifs at hmem with hge
        · exact PhaseAInnerRun.reject hiBar hge
            ((mem_support_phaseAInnerPMF_iff O ρ (hdisj_erase iBar) (hstep iBar hiBar)).mp hmem)
        · push Not at hge
          exact PhaseAInnerRun.accept hiBar hge ((mem_support_phaseAInnerPMF_iff O ρ
            (disjoint_sdiff_self _ _) (hstep iBar hiBar)).mp hmem)
      · intro hrun; cases hrun with
        | done => exact absurd rfl hV.ne_empty
        | reject hiBar hge hnext =>
          refine ⟨_, hiBar, ?_⟩; simp only [hge, ↓reduceIte]
          exact (mem_support_phaseAInnerPMF_iff O ρ (hdisj_erase _) (hstep _ hiBar)).mpr hnext
        | accept hiBar hlt hnext =>
          refine ⟨_, hiBar, ?_⟩; have hnge : ¬ R ≤ O.pieceOpt _ := not_le.mpr hlt
          simp only [hnge, ↓reduceIte]
          exact (mem_support_phaseAInnerPMF_iff O ρ
            (disjoint_sdiff_self _ _) (hstep _ hiBar)).mpr hnext
    · have hVe : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hV
      subst hVe
      simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq]
      exact phaseAInnerRun_empty_iff O ρ calls c iStar iS xBar xB R HPlus HP

/-- The support of `phaseAPMF` coincides **exactly** with `IsPhaseARun` outcomes. -/
theorem support_phaseAPMF_eq (O : SubproblemOracle P) (ρ : ℝ) (iHat : Fin n) (H : Finset (Fin n))
    (fHat : EReal) (xPrev : EuclideanSpace ℝ (Fin d)) :
    (phaseAPMF O ρ iHat H fHat xPrev).support = {out | IsPhaseARun O ρ iHat H fHat xPrev out} := by
  ext out
  simp only [phaseAPMF, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Set.mem_ofPred_eq]
  have hiff : ∀ q, q ∈ (phaseAInnerPMF O ρ (Finset.univ \ insert iHat H).card 1 iHat
      (O.pieceMin iHat) (P.minPiece (O.pieceMin iHat)) (insert iHat H)
      (P.activeSet ρ (O.pieceMin iHat) \ insert iHat H)).support ↔
      PhaseAInnerRun O ρ 1 iHat (O.pieceMin iHat) (P.minPiece (O.pieceMin iHat))
        (insert iHat H) (P.activeSet ρ (O.pieceMin iHat) \ insert iHat H)
        q.1 q.2.1 q.2.2.1 q.2.2.2 := fun _ ↦
    mem_support_phaseAInnerPMF_iff O ρ (disjoint_sdiff_self _ _) le_rfl
  exact ⟨by rintro ⟨⟨iS, xB, HP, c⟩, hq, rfl⟩; exact ⟨iS, xB, HP, c, (hiff _).mp hq, rfl⟩,
    by rintro ⟨iS, xB, HP, c, hrun, rfl⟩; exact ⟨(iS, xB, HP, c), (hiff _).mpr hrun, rfl⟩⟩

private lemma phaseAInnerRun_subset {O : SubproblemOracle P} {ρ : ℝ}
    {calls : ℕ} {iStar : Fin n} {xBar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {HPlus V : Finset (Fin n)} {iStarOut : Fin n} {xBarOut : EuclideanSpace ℝ (Fin d)}
    {HPlusOut : Finset (Fin n)} {callsOut : ℕ}
    (hrun : PhaseAInnerRun O ρ calls iStar xBar R HPlus V iStarOut xBarOut HPlusOut callsOut) :
    HPlus ⊆ HPlusOut := by
  induction hrun with
  | done => exact Finset.Subset.rfl
  | reject _ _ _ ih => exact (Finset.subset_insert _ _).trans ih
  | accept _ _ _ ih => exact (Finset.subset_insert _ _).trans ih

private lemma phaseAInnerRun_invariants {O : SubproblemOracle P} {ρ : ℝ} {H : Finset (Fin n)}
    {calls : ℕ} {iStar : Fin n} {xBar : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    {HPlus V : Finset (Fin n)} {iStarOut : Fin n} {xBarOut : EuclideanSpace ℝ (Fin d)}
    {HPlusOut : Finset (Fin n)} {callsOut : ℕ}
    (hrun : PhaseAInnerRun O ρ calls iStar xBar R HPlus V iStarOut xBarOut HPlusOut callsOut)
    (hsub : H ⊂ HPlus) (hiStar : iStar ∈ HPlus \ H)
    (hxBar : xBar = O.pieceMin iStar) (hR : R = P.minPiece xBar)
    (hdisj : Disjoint V HPlus) (hact : P.activeSet ρ xBar ⊆ V ∪ HPlus)
    (hscan : ∀ j ∈ HPlus \ H, R ≤ O.pieceOpt j) (hcalls : calls = (HPlus \ H).card) :
    H ⊂ HPlusOut ∧ iStarOut ∈ HPlusOut \ H ∧ xBarOut = O.pieceMin iStarOut ∧
      P.activeSet ρ xBarOut ⊆ HPlusOut ∧
      (∀ j ∈ HPlusOut \ H, P.minPiece xBarOut ≤ O.pieceOpt j) ∧
      callsOut = (HPlusOut \ H).card := by
  induction hrun with
  | done => subst hR; exact ⟨hsub, hiStar, hxBar, by simpa using hact, hscan, hcalls⟩
  | @reject calls' iS xB R' HP V' iBar iSO xBO HPO cO hiBar hge _ ih =>
    have hi_notHP : iBar ∉ HP := Finset.disjoint_left.mp hdisj hiBar
    have hdisj' : Disjoint (V'.erase iBar) (insert iBar HP) :=
      Finset.disjoint_left.mpr fun j hj ↦ by
        obtain ⟨hji, hjV⟩ := Finset.mem_erase.mp hj
        simp [hji, Finset.disjoint_left.mp hdisj hjV]
    have hact' : P.activeSet ρ xB ⊆ V'.erase iBar ∪ insert iBar HP := fun j hj ↦ by
      by_cases hji : j = iBar
      · exact hji ▸ Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · rcases Finset.mem_union.mp (hact hj) with hjV | hjHP
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hji, hjV⟩)
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hjHP)
    have hscan' : ∀ j ∈ insert iBar HP \ H, R' ≤ O.pieceOpt j := fun j hj ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1 with rfl | hjHP
      · exact hge
      · exact hscan j (Finset.mem_sdiff.mpr ⟨hjHP, (Finset.mem_sdiff.mp hj).2⟩)
    exact ih (hsub.trans_subset (Finset.subset_insert iBar HP))
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hiStar).1,
        (Finset.mem_sdiff.mp hiStar).2⟩) hxBar hR hdisj' hact' hscan'
      (card_insert_sdiff_eq hsub hi_notHP hcalls)
  | @accept calls' iS xB R' HP V' iBar iSO xBO HPO cO hiBar hlt _ ih =>
    have hi_notHP : iBar ∉ HP := Finset.disjoint_left.mp hdisj hiBar
    have hact' : P.activeSet ρ (O.pieceMin iBar) ⊆
        (P.activeSet ρ (O.pieceMin iBar) \ insert iBar HP) ∪ insert iBar HP := fun j hj ↦ by
      by_cases hjins : j ∈ insert iBar HP
      · exact Finset.mem_union_right _ hjins
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hjins⟩)
    have hR_le_opt : P.minPiece (O.pieceMin iBar) ≤ O.pieceOpt iBar :=
      (O.pieceOpt_def iBar).symm ▸ P.minPiece_le_piece iBar (O.pieceMin iBar)
    have hscan' : ∀ j ∈ insert iBar HP \ H,
        P.minPiece (O.pieceMin iBar) ≤ O.pieceOpt j := fun j hj ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1 with rfl | hjHP
      · exact hR_le_opt
      · exact (hR_le_opt.trans_lt hlt).le.trans
          (hscan j (Finset.mem_sdiff.mpr ⟨hjHP, (Finset.mem_sdiff.mp hj).2⟩))
    exact ih (hsub.trans_subset (Finset.subset_insert iBar HP))
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun hH ↦ hi_notHP (hsub.subset hH)⟩)
      rfl rfl (disjoint_sdiff_self _ _) hact' hscan' (card_insert_sdiff_eq hsub hi_notHP hcalls)

/-- **Structural invariants of Phase (a)** for every sample path starting from `iHat ∉ H`. -/
theorem IsPhaseARun.mem_and_activeSet_subset_and_oracleCalls {O : SubproblemOracle P} {ρ : ℝ}
    {iHat : Fin n} {H : Finset (Fin n)} {fHat : EReal} {xPrev : EuclideanSpace ℝ (Fin d)}
    {out : PhaseAOut d n} (hiHat : iHat ∉ H) (hrun : IsPhaseARun O ρ iHat H fHat xPrev out) :
    H ⊂ out.HPlus ∧ iHat ∈ out.HPlus ∧ out.iStar ∈ out.HPlus \ H ∧
      out.xBar = O.pieceMin out.iStar ∧ P.activeSet ρ out.xBar ⊆ out.HPlus ∧
      (∀ j ∈ out.HPlus \ H, P.minPiece out.xBar ≤ O.pieceOpt j) ∧
      out.oracleCalls = (out.HPlus \ H).card := by
  obtain ⟨iStar, xBar, HPlus, calls, hinner, hout⟩ := hrun
  let H₁ := insert iHat H
  have hact₀ : P.activeSet ρ (O.pieceMin iHat) ⊆
      (P.activeSet ρ (O.pieceMin iHat) \ H₁) ∪ H₁ := fun j hj ↦ by
    by_cases hj₁ : j ∈ H₁
    · exact Finset.mem_union_right _ hj₁
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hj₁⟩)
  have hscan₀ : ∀ j ∈ H₁ \ H, P.minPiece (O.pieceMin iHat) ≤ O.pieceOpt j := fun j hj ↦ by
    have hj_eq : j = iHat :=
      (Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1).resolve_right (Finset.mem_sdiff.mp hj).2
    rw [hj_eq, O.pieceOpt_def]; exact P.minPiece_le_piece iHat (O.pieceMin iHat)
  have hcalls₀ : 1 = (H₁ \ H).card := by
    have hs : H₁ \ H = {iHat} := by
      ext j; simp only [H₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun h ↦ ⟨Or.inl h, h ▸ hiHat⟩⟩
    rw [hs, Finset.card_singleton]
  obtain ⟨hsub, hiStar, hxBar, hact, hscan, hcalls⟩ :=
    phaseAInnerRun_invariants hinner (Finset.ssubset_insert hiHat)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self iHat H, hiHat⟩) rfl rfl
      (disjoint_sdiff_self _ _) hact₀ hscan₀ hcalls₀
  have hiHat_mem : iHat ∈ HPlus := phaseAInnerRun_subset hinner (Finset.mem_insert_self iHat H)
  subst hout
  dsimp [mkPhaseAOut]
  split_ifs <;> exact ⟨hsub, hiHat_mem, hiStar, hxBar, hact, hscan, hcalls⟩

/-- **Local-minimum certification for accepted Phase (a) iterate** when `minPiece out.xBar < fHat`.
-/
theorem IsPhaseARun.isLocalMin_xBar_of_lt {O : SubproblemOracle P}
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {iHat : Fin n} {H : Finset (Fin n)} {fHat : EReal} {xPrev : EuclideanSpace ℝ (Fin d)}
    {out : PhaseAOut d n} (hiHat : iHat ∉ H) (hH_bound : ∀ i ∈ H, fHat ≤ (O.pieceOpt i : EReal))
    (hrun : IsPhaseARun O ρ iHat H fHat xPrev out) (hlt : (P.minPiece out.xBar : EReal) < fHat) :
    P.IsLocalMin out.xBar := by
  obtain ⟨_, _, _, hxBar_eq, hact_sub, hscan, _⟩ :=
    hrun.mem_and_activeSet_subset_and_oracleCalls hiHat
  have hxBar_feas : out.xBar ∈ P.fullFeasible := hxBar_eq ▸ O.pieceMin_mem out.iStar
  obtain ⟨α, hα, hball_act⟩ := P.exists_ball_exactActiveSet_subset_activeSet hcont
    (P.mem_fullFeasible_iff.mp hxBar_feas).1
  refine P.isLocalMin_iff.mpr ⟨hxBar_feas, α, hα, fun x ⟨hxFeas, hxBall⟩ ↦ ?_⟩
  obtain ⟨i₀, hi₀_exact⟩ := P.exactActiveSet_nonempty x
  have hi₀_HP : i₀ ∈ out.HPlus :=
    hact_sub (hball_act x ⟨(P.mem_fullFeasible_iff.mp hxFeas).1, hxBall⟩ ρ hρ hi₀_exact)
  have hmin_le_opt : P.minPiece out.xBar ≤ O.pieceOpt i₀ := by
    by_cases hi₀_H : i₀ ∈ H
    · exact EReal.coe_le_coe_iff.mp (hlt.le.trans (hH_bound i₀ hi₀_H))
    · exact hscan i₀ (Finset.mem_sdiff.mpr ⟨hi₀_HP, hi₀_H⟩)
  exact (hmin_le_opt.trans (O.pieceOpt_le i₀ hxFeas)).trans_eq
    (P.mem_exactActiveSet_iff.mp hi₀_exact)

/-- **Phase (a) master invariants**: every Phase (a) run preserves local optimality of `out.xNext`,
`out.fHatNext = (P.minPiece out.xNext : EReal)`, and
`out.fHatNext = ((out.HPlus.inf' hHP O.pieceOpt : ℝ) : EReal)`. -/
theorem IsPhaseARun.master_invariants {O : SubproblemOracle P}
    (hcont : ∀ i, ContinuousOn (P.piece i) P.baseSet) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {iHat : Fin n} {H : Finset (Fin n)} {fHat : EReal} {xPrev : EuclideanSpace ℝ (Fin d)}
    {out : PhaseAOut d n} (hiHat : iHat ∉ H) (hrun : IsPhaseARun O ρ iHat H fHat xPrev out)
    (hprior : (H = ∅ ∧ fHat = ⊤) ∨
      ∃ hH : H.Nonempty, P.IsLocalMin xPrev ∧ fHat = (P.minPiece xPrev : EReal) ∧
        P.minPiece xPrev = H.inf' hH O.pieceOpt) :
    H ⊂ out.HPlus ∧ out.HPlus.card ≥ H.card + 1 ∧ out.HPlus.Nonempty ∧
      out.iStar ∈ out.HPlus \ H ∧ P.IsLocalMin out.xNext ∧
      out.fHatNext = (P.minPiece out.xNext : EReal) ∧
      (∀ hHP : out.HPlus.Nonempty,
        out.fHatNext = ((out.HPlus.inf' hHP O.pieceOpt : ℝ) : EReal)) ∧
      out.oracleCalls = (out.HPlus \ H).card := by
  obtain ⟨hsub, hiHat_HP, hiStar, hxBar_eq, hact_sub, hscan, hcalls⟩ :=
    hrun.mem_and_activeSet_subset_and_oracleCalls hiHat
  have hcard : out.HPlus.card ≥ H.card + 1 := Finset.card_lt_card hsub
  have hHP_ne : out.HPlus.Nonempty := ⟨iHat, hiHat_HP⟩
  have hxBar_feas : out.xBar ∈ P.fullFeasible := hxBar_eq ▸ O.pieceMin_mem out.iStar
  have hinf_le_xBar : out.HPlus.inf' hHP_ne O.pieceOpt ≤ P.minPiece out.xBar := by
    obtain ⟨i₀, hi₀⟩ := P.exactActiveSet_nonempty out.xBar
    have hi₀_HP : i₀ ∈ out.HPlus := hact_sub (P.exactActiveSet_subset_activeSet hρ out.xBar hi₀)
    exact ((Finset.inf'_le O.pieceOpt hi₀_HP).trans (O.pieceOpt_le i₀ hxBar_feas)).trans_eq
      (P.mem_exactActiveSet_iff.mp hi₀)
  have hH_bound : ∀ i ∈ H, fHat ≤ (O.pieceOpt i : EReal) := fun i hi ↦ by
    rcases hprior with ⟨rfl, _⟩ | ⟨hH, _, hfHat, hinfH⟩
    · simp at hi
    · rw [hfHat, hinfH, EReal.coe_le_coe_iff]; exact Finset.inf'_le O.pieceOpt hi
  have hrun_copy := hrun; obtain ⟨iS, xB, HP, c, _, hout⟩ := hrun_copy
  have hxB_eq : xB = out.xBar := by rw [hout, (mkPhaseAOut_proj fHat xPrev iS xB HP c).2.1]
  by_cases hlt : (P.minPiece out.xBar : EReal) < fHat
  · have hloc : P.IsLocalMin out.xBar := hrun.isLocalMin_xBar_of_lt hcont hρ hiHat hH_bound hlt
    have hout_fields : out.xNext = out.xBar ∧ out.fHatNext = (P.minPiece out.xBar : EReal) := by
      subst hout; dsimp [mkPhaseAOut]; rw [hxB_eq]; simp [hlt]
    have hval_eq : P.minPiece out.xBar = out.HPlus.inf' hHP_ne O.pieceOpt := by
      refine le_antisymm (Finset.le_inf' hHP_ne O.pieceOpt fun j hj ↦ ?_) hinf_le_xBar
      by_cases hjH : j ∈ H
      · exact EReal.coe_le_coe_iff.mp (hlt.le.trans (hH_bound j hjH))
      · exact hscan j (Finset.mem_sdiff.mpr ⟨hj, hjH⟩)
    refine ⟨hsub, hcard, hHP_ne, hiStar, hout_fields.1 ▸ hloc, ?_, fun _ ↦ ?_, hcalls⟩
    · rw [hout_fields.1, hout_fields.2]
    · rw [hout_fields.2, hval_eq]
  · rcases hprior with ⟨_, hfHat_top⟩ | ⟨hH, hloc_prev, hfHat, hinfH⟩
    · exact absurd (hfHat_top ▸ EReal.coe_lt_top _) hlt
    · have hout_fields : out.xNext = xPrev ∧ out.fHatNext = fHat := by
        subst hout; dsimp [mkPhaseAOut]; rw [hxB_eq]; simp [hlt]
      have hprev_le_xBar : P.minPiece xPrev ≤ P.minPiece out.xBar :=
        EReal.coe_le_coe_iff.mp (hfHat ▸ not_lt.mp hlt)
      have hval_eq : P.minPiece xPrev = out.HPlus.inf' hHP_ne O.pieceOpt := by
        refine le_antisymm (Finset.le_inf' hHP_ne O.pieceOpt fun j hj ↦ ?_) ?_
        · by_cases hjH : j ∈ H
          · rw [hinfH]; exact Finset.inf'_le O.pieceOpt hjH
          · exact hprev_le_xBar.trans (hscan j (Finset.mem_sdiff.mpr ⟨hj, hjH⟩))
        · obtain ⟨j₀, hj₀H, hj₀eq⟩ := Finset.exists_mem_eq_inf' hH O.pieceOpt
          rw [hinfH, hj₀eq]; exact Finset.inf'_le O.pieceOpt (hsub.subset hj₀H)
      refine ⟨hsub, hcard, hHP_ne, hiStar, hout_fields.1 ▸ hloc_prev, ?_, fun _ ↦ ?_, hcalls⟩
      · rw [hout_fields.1, hout_fields.2, hfHat]
      · rw [hout_fields.2, hfHat, hval_eq]

end PhaseA

/-! ### 2. Phase (b): Lower-Model Suggestion, Global Certification, and `H_+` Witness -/

namespace SubproblemOracle

variable {d n m : ℕ} {P : MSProblem d n m} (O : SubproblemOracle P)

/-- Phase (b) piece lower-bound vector $\check{\nu}^{(i)}$: equals $\nu^{(i)}$ on $i \in H_+$ and
$\nu(\{i\}, S_+)$ on $i \notin H_+$. -/
@[expose]
def checkNu (HPlus : Finset (Fin n)) (SPlus : Finset (Fin m)) (i : Fin n) : ℝ :=
  if i ∈ HPlus then O.pieceOpt i else O.singleSubOpt i SPlus

/-- Definitional unfolding of `SubproblemOracle.checkNu`. -/
theorem checkNu_def (HPlus : Finset (Fin n)) (SPlus : Finset (Fin m)) (i : Fin n) :
    O.checkNu HPlus SPlus i = if i ∈ HPlus then O.pieceOpt i else O.singleSubOpt i SPlus := by
  rfl

/-- Evaluation of `O.checkNu` on a visited piece `i ∈ HPlus`. -/
@[simp]
theorem checkNu_of_mem {HPlus : Finset (Fin n)} (SPlus : Finset (Fin m)) {i : Fin n}
    (hi : i ∈ HPlus) : O.checkNu HPlus SPlus i = O.pieceOpt i := by simp [checkNu, hi]

/-- Evaluation of `O.checkNu` on an unvisited piece `i ∉ HPlus`. -/
@[simp]
theorem checkNu_of_notMem {HPlus : Finset (Fin n)} (SPlus : Finset (Fin m)) {i : Fin n}
    (hi : i ∉ HPlus) : O.checkNu HPlus SPlus i = O.singleSubOpt i SPlus := by simp [checkNu, hi]

/-- Lower-bound property $\check{\nu}^{(i)} \le \nu^{(i)}$ when `m = 0 ∨ SPlus.Nonempty`. -/
theorem checkNu_le_pieceOpt (HPlus : Finset (Fin n)) {SPlus : Finset (Fin m)}
    (hS : m = 0 ∨ SPlus.Nonempty) (i : Fin n) : O.checkNu HPlus SPlus i ≤ O.pieceOpt i := by
  by_cases hi : i ∈ HPlus
  · simp [hi]
  · simp only [checkNu_of_notMem _ SPlus hi]; exact O.singleSubOpt_le_pieceOpt i hS

/-- When `SPlus = Finset.univ`, `O.checkNu HPlus Finset.univ i = O.pieceOpt i` for every `i`. -/
@[simp]
theorem checkNu_univ_eq_pieceOpt (HPlus : Finset (Fin n)) (i : Fin n) :
    O.checkNu HPlus Finset.univ i = O.pieceOpt i := by
  by_cases hi : i ∈ HPlus <;> simp [hi, singleSubOpt_def, pieceOpt_def, pieceMin_def]

/-- Lower-bound validity $\min_{i \in [n]} \check{\nu}^{(i)} \le F^*$ when
`m = 0 ∨ SPlus.Nonempty`. -/
theorem inf'_checkNu_le_optReal [NeZero n] (HPlus : Finset (Fin n)) {SPlus : Finset (Fin m)}
    (hS : m = 0 ∨ SPlus.Nonempty) :
    Finset.univ.inf' Finset.univ_nonempty (O.checkNu HPlus SPlus) ≤ O.optReal :=
  O.le_optReal_iff.mpr fun i ↦
    (Finset.inf'_le (O.checkNu HPlus SPlus) (Finset.mem_univ i)).trans
      (O.checkNu_le_pieceOpt HPlus hS i)

end SubproblemOracle

/-- Output record of a single execution of Phase (b). -/
structure PhaseBOut (n m : ℕ) where
  /-- Suggested piece $\hat{i}_{k+1} \in [n]$ attaining $\min_{i \in [n]} \check{\nu}^{(i)}$. -/
  iHatNext : Fin n
  /-- Enriched active-constraint surrogate set $S_+ \subseteq [m]$. -/
  SPlus : Finset (Fin m)
  /-- Updated lower bound $\check{F}_{k+1} = \max\{\check{F}_k, \check{\nu}^{(\hat{i}_{k+1})}\}$. -/
  fCheckNext : EReal
  /-- Number of relaxed-constraint oracle calls $\nu(\{i\}, S_+)$ ($i \notin H_+$) in Phase (b). -/
  oracleCalls : ℕ

section PhaseB

variable {d n m : ℕ} [NeZero n] {P : MSProblem d n m}

/-- Universal sample-path semantics for Phase (b). -/
@[expose]
def IsPhaseBRun (O : SubproblemOracle P) (iStar : Fin n) (S : Finset (Fin m)) (fCheck : EReal)
    (HPlus : Finset (Fin n)) (out : PhaseBOut n m) : Prop :=
  ((S = Finset.univ ∧ out.SPlus = Finset.univ) ∨
    ∃ jBar ∈ Finset.univ \ S, out.SPlus = S ∪ O.activeConstraints iStar ∪ {jBar}) ∧
  O.checkNu HPlus out.SPlus out.iHatNext =
    Finset.univ.inf' Finset.univ_nonempty (O.checkNu HPlus out.SPlus) ∧
  out.fCheckNext = max fCheck (O.checkNu HPlus out.SPlus out.iHatNext : EReal) ∧
  out.oracleCalls = (Finset.univ \ HPlus).card

/-- Canonical smallest-index minimizer of `O.checkNu HPlus SPlus` on `Fin n`. -/
noncomputable def canonicalCheckNuArgmin (O : SubproblemOracle P) (HPlus : Finset (Fin n))
    (SPlus : Finset (Fin m)) : Fin n :=
  let vMin := Finset.univ.inf' Finset.univ_nonempty (O.checkNu HPlus SPlus)
  let argmins : Finset (Fin n) :=
    @Finset.filter (Fin n) (fun i ↦ O.checkNu HPlus SPlus i = vMin)
      (Classical.decPred _) Finset.univ
  argmins.min' (by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (O.checkNu HPlus SPlus)
    exact ⟨i, @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mpr ⟨hi, heq.symm⟩⟩)

private lemma checkNu_canonicalCheckNuArgmin (O : SubproblemOracle P) (HPlus : Finset (Fin n))
    (SPlus : Finset (Fin m)) :
    O.checkNu HPlus SPlus (canonicalCheckNuArgmin O HPlus SPlus) =
      Finset.univ.inf' Finset.univ_nonempty (O.checkNu HPlus SPlus) := by
  let vMin := Finset.univ.inf' Finset.univ_nonempty (O.checkNu HPlus SPlus)
  let argmins : Finset (Fin n) :=
    @Finset.filter (Fin n) (fun i ↦ O.checkNu HPlus SPlus i = vMin)
      (Classical.decPred _) Finset.univ
  have hne : argmins.Nonempty := by
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (O.checkNu HPlus SPlus)
    exact ⟨i, @Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.mpr ⟨hi, heq.symm⟩⟩
  exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (argmins.min'_mem hne)).2

/-- Monadic uniform-random `PMF` for Phase (b). -/
noncomputable def phaseBPMF (O : SubproblemOracle P) (iStar : Fin n) (S : Finset (Fin m))
    (fCheck : EReal) (HPlus : Finset (Fin n)) : PMF (PhaseBOut n m) :=
  if hcompl : (Finset.univ \ S).Nonempty then
    (uniformFinsetPMF (Finset.univ \ S) hcompl).bind fun jBar ↦
      let SPlus := S ∪ O.activeConstraints iStar ∪ {jBar}
      let iHatNext := canonicalCheckNuArgmin O HPlus SPlus
      PMF.pure ⟨iHatNext, SPlus, max fCheck (O.checkNu HPlus SPlus iHatNext : EReal),
        (Finset.univ \ HPlus).card⟩
  else
    let iHatNext := canonicalCheckNuArgmin O HPlus Finset.univ
    PMF.pure ⟨iHatNext, Finset.univ, max fCheck (O.checkNu HPlus Finset.univ iHatNext : EReal),
      (Finset.univ \ HPlus).card⟩

/-- Every outcome in the support of `phaseBPMF` satisfies `IsPhaseBRun`. -/
theorem support_phaseBPMF_subset (O : SubproblemOracle P) (iStar : Fin n) (S : Finset (Fin m))
    (fCheck : EReal) (HPlus : Finset (Fin n)) :
    (phaseBPMF O iStar S fCheck HPlus).support ⊆
      {out | IsPhaseBRun O iStar S fCheck HPlus out} := by
  intro out hout; dsimp [phaseBPMF] at hout; split_ifs at hout with hcompl
  · obtain ⟨jBar, hjBar_mem, hpure⟩ := PMF.mem_support_bind_iff _ _ _ |>.mp hout
    rw [mem_support_uniformFinsetPMF] at hjBar_mem; rw [PMF.mem_support_pure_iff] at hpure
    subst hpure
    exact ⟨Or.inr ⟨jBar, hjBar_mem, rfl⟩, checkNu_canonicalCheckNuArgmin O HPlus _, rfl, rfl⟩
  · rw [PMF.mem_support_pure_iff] at hout; subst hout
    have hS_univ : S = Finset.univ := by
      have hempty : Finset.univ \ S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcompl
      ext j; refine ⟨fun _ ↦ Finset.mem_univ j, fun hj ↦ by_contra fun hns ↦ ?_⟩
      have hmem : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨hj, hns⟩; simp [hempty] at hmem
    exact ⟨Or.inl ⟨hS_univ, rfl⟩, checkNu_canonicalCheckNuArgmin O HPlus Finset.univ, rfl, rfl⟩

/-- Nonemptiness and strict cardinality growth of `out.SPlus` across Phase (b). -/
theorem IsPhaseBRun.splus_cond {O : SubproblemOracle P} {iStar : Fin n}
    {S : Finset (Fin m)} {fCheck : EReal} {HPlus : Finset (Fin n)} {out : PhaseBOut n m}
    (hB : IsPhaseBRun O iStar S fCheck HPlus out) :
    (m = 0 ∨ out.SPlus.Nonempty) ∧ min m (S.card + 1) ≤ out.SPlus.card := by
  rcases hB.1 with ⟨_, hSP⟩ | ⟨jBar, hjBar, hSP⟩
  · rw [hSP]; refine ⟨?_, by simp⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  · rw [hSP]
    have hj_mem : jBar ∈ S ∪ O.activeConstraints iStar ∪ {jBar} :=
      Finset.mem_union_right _ (Finset.mem_singleton_self jBar)
    have hss : insert jBar S ⊆ S ∪ O.activeConstraints iStar ∪ {jBar} := fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact hj_mem
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hjS)
    have hcard_ins : S.card + 1 ≤ (S ∪ O.activeConstraints iStar ∪ {jBar}).card := by
      rw [← Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hjBar).2]
      exact Finset.card_le_card hss
    exact ⟨Or.inr ⟨jBar, hj_mem⟩, (min_le_right m (S.card + 1)).trans hcard_ins⟩

/-- Finiteness, lower-bound validity, and monotonicity of `out.fCheckNext` across Phase (b). -/
theorem IsPhaseBRun.fCheckNext_bounds {O : SubproblemOracle P} {iStar : Fin n}
    {S : Finset (Fin m)} {fCheck : EReal} {HPlus : Finset (Fin n)} {out : PhaseBOut n m}
    (hB : IsPhaseBRun O iStar S fCheck HPlus out)
    (hfCheck_le : fCheck ≤ (O.optReal : EReal)) (hfCheck_ne_top : fCheck ≠ ⊤) :
    ∃ c : ℝ, out.fCheckNext = (c : EReal) ∧ c ≤ O.optReal ∧ fCheck ≤ out.fCheckNext := by
  have hnu_le : O.checkNu HPlus out.SPlus out.iHatNext ≤ O.optReal :=
    hB.2.1 ▸ O.inf'_checkNu_le_optReal HPlus hB.splus_cond.1
  cases fCheck with
  | bot => exact ⟨O.checkNu HPlus out.SPlus out.iHatNext,
      by rw [hB.2.2.1, max_eq_right bot_le], hnu_le, bot_le⟩
  | top => exact absurd rfl hfCheck_ne_top
  | coe b => exact ⟨max b (O.checkNu HPlus out.SPlus out.iHatNext),
      by rw [hB.2.2.1, ← coe_max_ereal], max_le (EReal.coe_le_coe_iff.mp hfCheck_le) hnu_le,
      by rw [hB.2.2.1]; exact le_max_left _ _⟩

/-- **Phase (b) global certification lemma**: if Phase (b) returns a visited piece
`outB.iHatNext ∈ HPlus`, then `outB.fCheckNext = fHatNext = (O.optReal : EReal)` and `xNext` is an
exact global minimizer of `P.minPiece` on `P.fullFeasible`. -/
theorem IsPhaseBRun.global_cert_of_mem {O : SubproblemOracle P} {iStar : Fin n}
    {S : Finset (Fin m)} {fCheck fHatNext : EReal} {HPlus : Finset (Fin n)}
    (hHPlus : HPlus.Nonempty) {xNext : EuclideanSpace ℝ (Fin d)}
    (hfHat_min : fHatNext = (P.minPiece xNext : EReal))
    (hfHat_inf : fHatNext = ((HPlus.inf' hHPlus O.pieceOpt : ℝ) : EReal))
    (hfCheck_le : fCheck ≤ (O.optReal : EReal))
    {outB : PhaseBOut n m} (hB : IsPhaseBRun O iStar S fCheck HPlus outB)
    (hi_mem : outB.iHatNext ∈ HPlus) :
    outB.fCheckNext = fHatNext ∧ fHatNext = (O.optReal : EReal) ∧
      IsMinOn P.minPiece P.fullFeasible xNext := by
  have hnu_eq : O.checkNu HPlus outB.SPlus outB.iHatNext = O.pieceOpt outB.iHatNext :=
    O.checkNu_of_mem outB.SPlus hi_mem
  have hnu_le_opt : O.pieceOpt outB.iHatNext ≤ O.optReal := by
    rw [← hnu_eq, hB.2.1]; exact O.inf'_checkNu_le_optReal HPlus hB.splus_cond.1
  have hinf_eq_opt : HPlus.inf' hHPlus O.pieceOpt = O.optReal :=
    le_antisymm ((Finset.inf'_le O.pieceOpt hi_mem).trans hnu_le_opt)
      (Finset.le_inf' hHPlus O.pieceOpt fun i _ ↦ O.optReal_le_pieceOpt i)
  have hfHat_opt : fHatNext = (O.optReal : EReal) := by rw [hfHat_inf, hinf_eq_opt]
  have hnu_opt : O.checkNu HPlus outB.SPlus outB.iHatNext = O.optReal := by
    have := Finset.inf'_le O.pieceOpt hi_mem; linarith
  have hfCheckNext_opt : outB.fCheckNext = (O.optReal : EReal) := by
    rw [hB.2.2.1, hnu_opt, max_eq_right hfCheck_le]
  have hmin_xNext : P.minPiece xNext = O.optReal :=
    EReal.coe_injective (hfHat_min.symm.trans hfHat_opt)
  refine ⟨hfCheckNext_opt.trans hfHat_opt.symm, hfHat_opt, fun y hy ↦ ?_⟩
  change P.minPiece xNext ≤ P.minPiece y; rw [hmin_xNext]; exact O.optReal_le_minPiece hy

/-- Contrapositive of `IsPhaseBRun.global_cert_of_mem`: whenever `outB.fCheckNext ≠ fHatNext`, the
suggested piece `outB.iHatNext` lies outside `HPlus`. -/
theorem IsPhaseBRun.notMem_of_fCheckNext_ne {O : SubproblemOracle P} {iStar : Fin n}
    {S : Finset (Fin m)} {fCheck fHatNext : EReal} {HPlus : Finset (Fin n)}
    (hHPlus : HPlus.Nonempty) {xNext : EuclideanSpace ℝ (Fin d)}
    (hfHat_min : fHatNext = (P.minPiece xNext : EReal))
    (hfHat_inf : fHatNext = ((HPlus.inf' hHPlus O.pieceOpt : ℝ) : EReal))
    (hfCheck_le : fCheck ≤ (O.optReal : EReal))
    {outB : PhaseBOut n m} (hB : IsPhaseBRun O iStar S fCheck HPlus outB)
    (hne : outB.fCheckNext ≠ fHatNext) : outB.iHatNext ∉ HPlus := fun hi_mem ↦
  hne (hB.global_cert_of_mem hHPlus hfHat_min hfHat_inf hfCheck_le hi_mem).1

end PhaseB

private lemma mem_closedBall_zero_fin1_iff {x : EuclideanSpace ℝ (Fin 1)} {R : ℝ} :
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R ↔ -R ≤ x 0 ∧ x 0 ≤ R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖x‖ = |x 0| := by
    have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg x, abs_nonneg (x 0)]
  rw [hnorm, abs_le]

private lemma vec1_mem_closedBall_fin1 (c R : ℝ) (hc : -R ≤ c ∧ c ≤ R) :
    vec1 c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R :=
  mem_closedBall_zero_fin1_iff.mpr hc

private lemma inf'_univ_fin_one (f : Fin 1 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = f 0 :=
  le_antisymm (Finset.inf'_le f (Finset.mem_univ 0))
    (Finset.le_inf' Finset.univ_nonempty f fun i _ ↦ by fin_cases i; exact le_rfl)

/-- Three-constraint `MSProblem 1 1 3` variant on $\mathcal{X} = [-3, 3]$, witnessing why Phase (b)
must receive $H_{k+1}$ rather than $H_k$. -/
@[expose]
noncomputable def phaseBStaleHProblem : MSProblem 1 1 3 where
  baseSet := Metric.closedBall 0 3
  piece _ x := x 0
  constraint j x := if j = 0 then 1 - (x 0) ^ 2 else if j = 1 then -(x 0) else x 0 - 2

/-- Base set of `phaseBStaleHProblem`. -/
theorem phaseBStaleHProblem_baseSet :
    phaseBStaleHProblem.baseSet = Metric.closedBall 0 3 := by rfl

/-- Piece evaluation of `phaseBStaleHProblem`. -/
theorem phaseBStaleHProblem_piece (i : Fin 1) (x : EuclideanSpace ℝ (Fin 1)) :
    phaseBStaleHProblem.piece i x = x 0 := by rfl

/-- Constraint evaluation of `phaseBStaleHProblem`. -/
theorem phaseBStaleHProblem_constraint (j : Fin 3) (x : EuclideanSpace ℝ (Fin 1)) :
    phaseBStaleHProblem.constraint j x =
      if j = 0 then 1 - (x 0) ^ 2 else if j = 1 then -(x 0) else x 0 - 2 := by rfl

/-- Explicit deterministic `FullSubproblemOracle` for `phaseBStaleHProblem`. -/
noncomputable def phaseBStaleHFullOracle : FullSubproblemOracle phaseBStaleHProblem where
  minimizer _ S :=
    if (1 : Fin 3) ∈ S then (if (0 : Fin 3) ∈ S then vec1 1 else vec1 0) else vec1 (-3)
  minimizer_mem := by
    intro _ _ S; by_cases h1 : (1 : Fin 3) ∈ S
    · by_cases h0 : (0 : Fin 3) ∈ S
      · simp only [h1, h0, ↓reduceIte, MSProblem.mem_feasibleSet_iff]
        refine ⟨vec1_mem_closedBall_fin1 1 3 (by norm_num), fun j _ ↦ ?_⟩
        fin_cases j <;> norm_num [phaseBStaleHProblem]
      · simp only [h1, h0, ↓reduceIte, MSProblem.mem_feasibleSet_iff]
        refine ⟨vec1_mem_closedBall_fin1 0 3 (by norm_num), fun j hj ↦ ?_⟩
        fin_cases j
        · exact absurd hj h0
        · norm_num [phaseBStaleHProblem]
        · norm_num [phaseBStaleHProblem]
    · simp only [h1, ↓reduceIte, MSProblem.mem_feasibleSet_iff]
      refine ⟨vec1_mem_closedBall_fin1 (-3) 3 (by norm_num), fun j hj ↦ ?_⟩
      fin_cases j
      · norm_num [phaseBStaleHProblem]
      · exact absurd hj h1
      · norm_num [phaseBStaleHProblem]
  minimizer_le := by
    intro H hH S x hx
    rw [MSProblem.mem_feasibleSet_iff] at hx; rcases hx with ⟨hxB, hxS⟩
    have hxb := mem_closedBall_zero_fin1_iff.mp hxB
    by_cases h1 : (1 : Fin 3) ∈ S
    · have hc1 : -(x 0) ≤ 0 := by simpa [phaseBStaleHProblem] using hxS 1 h1
      by_cases h0 : (0 : Fin 3) ∈ S
      · have hc0 : 1 - (x 0) ^ 2 ≤ 0 := by simpa [phaseBStaleHProblem] using hxS 0 h0
        simp only [h1, h0, ↓reduceIte, phaseBStaleHProblem, Finset.inf'_const hH, vec1_apply]
        nlinarith
      · simp only [h1, h0, ↓reduceIte, phaseBStaleHProblem, Finset.inf'_const hH, vec1_apply]
        linarith
    · simp only [h1, ↓reduceIte, phaseBStaleHProblem, Finset.inf'_const hH, vec1_apply]
      exact hxb.1

/-- Witness showing why Phase (b) takes $H_+ = H_{k+1}$ rather than $H_k$: on `phaseBStaleHProblem`
($n = 1, m = 3$), passing $H_1 = \{0\}$ certifies $\check{F}_1 = \hat{F}_1 = 1$ at $K = 1$, whereas
passing $H_0 = \emptyset$ yields $\check{F}_1 = -3 < \hat{F}_1$ and returns $\hat{i}_1 = 0 \in H_1$.
-/
theorem exists_alg1_stale_H_repeats_visited_piece :
    ∃ (outA : PhaseAOut 1 1) (outB_intended outB_stale : PhaseBOut 1 3),
      let O := phaseBStaleHFullOracle.toSubproblemOracle
      IsPhaseARun O 0 0 ∅ ⊤ 0 outA ∧ outA.HPlus = {0} ∧ outA.fHatNext = ((1 : ℝ) : EReal) ∧
      IsPhaseBRun O outA.iStar ∅ ⊥ outA.HPlus outB_intended ∧
      outB_intended.fCheckNext = outA.fHatNext ∧
      IsPhaseBRun O outA.iStar ∅ ⊥ ∅ outB_stale ∧ outB_stale.fCheckNext = ((-3 : ℝ) : EReal) ∧
      uloContinue 0 0 outA.fHatNext outB_stale.fCheckNext ∧ outB_stale.iHatNext ∈ outA.HPlus := by
  let P := phaseBStaleHProblem; let O := phaseBStaleHFullOracle.toSubproblemOracle
  have hxStar : O.pieceMin 0 = vec1 1 := by
    rw [SubproblemOracle.pieceMin_def]
    change phaseBStaleHFullOracle.minimizer {0} Finset.univ = vec1 1
    simp [phaseBStaleHFullOracle]
  have hactC : O.activeConstraints 0 = {0} := by
    ext j; rw [SubproblemOracle.mem_activeConstraints_iff, hxStar]
    fin_cases j <;> norm_num [P, phaseBStaleHProblem]
  have hmin_xStar : P.minPiece (O.pieceMin 0) = 1 := by
    rw [P.minPiece_def, inf'_univ_fin_one, hxStar]; simp [P, phaseBStaleHProblem]
  have hV_empty : P.activeSet 0 (O.pieceMin 0) \ ({0} : Finset (Fin 1)) = ∅ := by
    ext i; fin_cases i; simp
  let outA : PhaseAOut 1 1 := mkPhaseAOut P ⊤ 0 0 (O.pieceMin 0) {0} 1
  have houtA_run : IsPhaseARun O 0 0 ∅ ⊤ 0 outA := ⟨0, O.pieceMin 0, {0}, 1, by
    change PhaseAInnerRun O 0 1 0 (O.pieceMin 0) (P.minPiece (O.pieceMin 0)) {0}
      (P.activeSet 0 (O.pieceMin 0) \ {0}) 0 (O.pieceMin 0) {0} 1
    rw [hV_empty]; exact PhaseAInnerRun.done _ _ _ _ _, rfl⟩
  have hproj := mkPhaseAOut_proj (P := P) ⊤ 0 0 (O.pieceMin 0) {0} 1
  have houtA_HP : outA.HPlus = {0} := hproj.2.2
  have houtA_fHat : outA.fHatNext = ((1 : ℝ) : EReal) := by
    dsimp [outA, mkPhaseAOut]; rw [hmin_xStar]; split_ifs with hlt
    · rfl
    · exact absurd (EReal.coe_lt_top 1) hlt
  have hpieceOpt : O.pieceOpt 0 = 1 := by
    rw [O.pieceOpt_def, hxStar]; simp [phaseBStaleHProblem]
  let S₁ : Finset (Fin 3) := {0, 2}
  have hS₁_eq : (∅ : Finset (Fin 3)) ∪ O.activeConstraints outA.iStar ∪ {2} = S₁ := by
    rw [hproj.1, hactC]; ext j; fin_cases j <;> simp [S₁]
  have hsingle_S₁ : O.singleSubOpt 0 S₁ = -3 := by
    rw [O.singleSubOpt_def]
    change P.piece 0 (phaseBStaleHFullOracle.minimizer {0} S₁) = -3
    have h1_not : (1 : Fin 3) ∉ S₁ := by decide
    simp [P, phaseBStaleHProblem, phaseBStaleHFullOracle, h1_not]
  refine ⟨outA, ⟨0, S₁, ((1 : ℝ) : EReal), 0⟩, ⟨0, S₁, ((-3 : ℝ) : EReal), 1⟩,
    houtA_run, houtA_HP, houtA_fHat, ?_, houtA_fHat.symm, ?_, rfl, ?_, ?_⟩
  · refine ⟨Or.inr ⟨2, by simp, hS₁_eq.symm⟩, (inf'_univ_fin_one _).symm, ?_, ?_⟩
    · rw [houtA_HP, O.checkNu_of_mem S₁ (by simp), hpieceOpt, max_eq_right bot_le]
    · rw [houtA_HP]; decide
  · refine ⟨Or.inr ⟨2, by simp, hS₁_eq.symm⟩, (inf'_univ_fin_one _).symm, ?_, by decide⟩
    rw [O.checkNu_of_notMem S₁ (Finset.notMem_empty 0), hsingle_S₁, max_eq_right bot_le]
  · rw [houtA_fHat, uloContinue_coe_iff, uloTol_def]; norm_num
  · rw [houtA_HP]; simp

/-- Witness for the Phase (a) exit slip (`interacttfssample.tex:585`): on the two-piece constant
convex problem $f^{(0)} \equiv 1$, $f^{(1)} \equiv 0$ on $[-1, 1]$ ($m = 0$) starting from
$\hat{i} = 0$, Phase (a) exits with $i^* = 0$ and $F(\bar{x}) = 0 < \hat{F} = \infty$, yet
$\nu^{(i^*)} = 1 \neq 0 = F(\bar{x})$ and $i^* \notin \mathcal{A}_0(\bar{x})$. -/
theorem exists_phaseA_lt_fHat_pieceOpt_ne_minPiece :
    ∃ (P : MSProblem 1 2 0) (O : FullSubproblemOracle P) (outA : PhaseAOut 1 2),
      HasConvexContinuousPieces P ∧ IsCompact P.baseSet ∧
      IsPhaseARun O.toSubproblemOracle 0 0 ∅ ⊤ 0 outA ∧
      (P.minPiece outA.xBar : EReal) < ⊤ ∧ outA.HPlus = {0, 1} ∧
      O.toSubproblemOracle.pieceOpt outA.iStar ≠ P.minPiece outA.xBar ∧
      outA.iStar ∉ P.exactActiveSet outA.xBar := by
  let P : MSProblem 1 2 0 :=
    ⟨Metric.closedBall 0 1, fun i _ ↦ if i = 0 then (1 : ℝ) else 0, Fin.elim0⟩
  let O : FullSubproblemOracle P :=
    ⟨fun _ _ ↦ 0,
     by intro _ _ _; exact ⟨Metric.mem_closedBall_self zero_le_one, fun j _ ↦ Fin.elim0 j⟩,
     by intro _ _ _ _ _; exact le_rfl⟩
  let Os := O.toSubproblemOracle
  have hP_cvx : HasConvexContinuousPieces P :=
    hasConvexContinuousPieces_iff.mpr fun _ ↦
      ⟨Set.univ, Set.subset_univ _, convex_univ, continuousOn_const, convexOn_const _ convex_univ⟩
  have hmin0 : P.minPiece 0 = 0 := by
    refine le_antisymm (P.minPiece_le_piece 1 0) (P.le_minPiece_iff.mpr fun i ↦ ?_)
    fin_cases i <;> simp [P]
  have hact0 : P.activeSet 0 0 = {1} := by
    ext i; rw [P.mem_activeSet_iff, hmin0, add_zero]
    fin_cases i <;> norm_num [P]
  have hx0 : Os.pieceMin 0 = 0 := by rw [SubproblemOracle.pieceMin_def]; rfl
  have hopt0 : Os.pieceOpt 0 = 1 := by
    rw [Os.pieceOpt_def, hx0]; simp [P]
  have hopt1 : Os.pieceOpt 1 = 0 := by
    rw [Os.pieceOpt_def]; change P.piece 1 (O.minimizer {1} Finset.univ) = 0; simp [P]
  let outA : PhaseAOut 1 2 := mkPhaseAOut P ⊤ 0 0 0 {0, 1} 2
  have hinner : PhaseAInnerRun Os 0 1 0 0 0 {0} {1} 0 0 {0, 1} 2 := by
    have hge : (0 : ℝ) ≤ Os.pieceOpt 1 := hopt1.ge
    have hH : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = {0, 1} := by decide
    have hV : ({1} : Finset (Fin 2)).erase 1 = ∅ := by decide
    refine PhaseAInnerRun.reject (iBar := 1) (by simp) hge ?_
    rw [hH, hV]
    exact PhaseAInnerRun.done 2 0 0 0 {0, 1}
  have houtA_run : IsPhaseARun Os 0 0 ∅ ⊤ 0 outA := by
    refine ⟨0, 0, {0, 1}, 2, ?_, rfl⟩
    rw [hx0, hmin0, hact0]
    simpa [show ({1} : Finset (Fin 2)) \ {0} = {1} by decide] using hinner
  have hproj := mkPhaseAOut_proj (P := P) ⊤ 0 0 0 {0, 1} 2
  refine ⟨P, O, outA, hP_cvx, isCompact_closedBall 0 1, houtA_run, ?_, hproj.2.2, ?_, ?_⟩
  · rw [hproj.2.1, hmin0]; exact EReal.coe_lt_top 0
  · rw [hproj.1, hproj.2.1, hopt0, hmin0]; norm_num
  · rw [hproj.1, hproj.2.1, P.exactActiveSet_def, hact0]; decide

end Papers.arxiv_2412_04625
