module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuan Liu, Ruichen Zhang, Ruihong Jiang, Yongdong Zhu, Huimin Hu, Qiang Ni, Zesong Fei, and
Dusit Niyato, "STAR-RIS Enabled ISAC Systems: Joint Rate Splitting and Beamforming
Optimization", arXiv:2411.09154 (v1), https://arxiv.org/abs/2411.09154v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_09154.InnerActiveAlgorithm
public import Papers.arxiv_2411_09154.PassiveMmAlgorithm
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Two-Stage Alternating Beamforming Algorithm (`Algorithm 3`) and Global Monotone Convergence

Formalization of the outer two-stage alternating optimization algorithm composed from the active
and passive SROCR procedures (`InnerActiveAlgorithm` and `PassiveMmAlgorithm`), global monotone
non-decreasing convergence of the sensing SINR sequence to its supremum, rank-one RSMA precoder
reconstruction along trajectories, and finite-step relative-tolerance stopping termination from
Section III-B and Section III-D of `arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.TwoStageState`,
  `Papers.arxiv_2411_09154.TwoStageState.omega`,
  `Papers.arxiv_2411_09154.TwoStageStep`,
  `Papers.arxiv_2411_09154.twoStageStep_of_single_step`,
  `Papers.arxiv_2411_09154.twoStageConverged`: outer two-stage alternating optimization state,
  transition relation composed from active/passive inner chains, single-step constructor, and
  relative-tolerance stopping criterion.
- `Papers.arxiv_2411_09154.TwoStageStep.sensingSinr_mono`,
  `Papers.arxiv_2411_09154.twoStage_monotone`,
  `Papers.arxiv_2411_09154.twoStage_bddAbove`,
  `Papers.arxiv_2411_09154.twoStage_tendsto_ciSup`,
  `Papers.arxiv_2411_09154.twoStage_rankOne_tendsto_ciSup`,
  `Papers.arxiv_2411_09154.exists_nat_twoStageConverged`: global monotone non-decreasing
  convergence of sensing SINR to its supremum $\sup_n \omega^{(n)}$, rank-one precoder lifting to
  `FeasiblePA`, and finite-step $\varepsilon$-termination.

## Source correspondence

- Algorithm 3 (`\label{alg:two-stage}`, `TCCN-double_column.tex:1369-1386`) and Section III-D
  convergence analysis `(38)`–`(39)` (`TCCN-double_column.tex:1444-1483`): `TwoStageState`,
  `TwoStageStep`, `twoStageConverged`, `TwoStageStep.sensingSinr_mono`, `twoStage_monotone`,
  `twoStage_bddAbove`, `twoStage_tendsto_ciSup`, `twoStage_rankOne_tendsto_ciSup`,
  `exists_nat_twoStageConverged`.

## Source notes

- Section III-D displays `(38)`–`(39)` (`TCCN-double_column.tex:1454-1481`) write
  $\gamma(\cdot) \ge \gamma(\cdot)$ ("non-increasing, bounded below") while maximizing
  $\gamma_{\mathrm{bs}}$; `TwoStageStep.sensingSinr_mono` and `twoStage_tendsto_ciSup` formalize
  the monotone non-decreasing convergence $\omega^{(n)} \le \omega^{(n+1)}$ bounded above by
  `sensingSinrCov_le_upperBound`, and `Alg1Step`/`Alg2Step`/`TwoStageStep` model SROCR
  backtracking and self-feasibility explicitly. See `README.md` (`## Formalization Notes`) and
  `PassiveErrata.lean`.
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder Topology

section TwoStageConvergence

variable {N M K I : ℕ}

/-- Outer iterate state of the two-stage alternating beamforming optimization procedure at outer
iteration `n`. -/
structure TwoStageState (net : IsacNetwork N M K I) where
  /-- Current energy-conserving STAR-RIS configuration $\mathbf{\Phi}^{(n)}$. -/
  Φ : StarRisElements M
  /-- Current active SDR precoders and rate split
  $\{\mathbf{W}_c^{(n)}, \mathbf{W}_{\mathrm{p},k}^{(n)}, \mathbf{W}_0^{(n)}, c_k^{(n)}\}$. -/
  sdr : SdrPrecoders N K
  /-- Energy conservation of $\mathbf{\Phi}^{(n)}$. -/
  energyConserving : Φ.EnergyConserving
  /-- SDR feasibility of `sdr` for `Φ`. -/
  feasibleSdr : FeasiblePB1Sdr net Φ sdr
  /-- Elimination of dedicated sensing covariance ($\mathbf{W}_0^{(n)} = 0$). -/
  w0_eq_zero : sdr.w0 = 0

lemma TwoStageState.feasibleSdr_isPsd {net : IsacNetwork N M K I} (st : TwoStageState net) :
    st.sdr.IsPsd :=
  (feasiblePB1Sdr_iff.mp st.feasibleSdr).2.1

/-- Dinkelbach auxiliary parameter $\omega^{(n)} =
\gamma_{\mathrm{bs}}(\mathbf{\Phi}^{(n)}, \mathbf{Q}^{(n)})$ at outer iteration `n`. -/
noncomputable def TwoStageState.omega {net : IsacNetwork N M K I} (st : TwoStageState net) : ℝ :=
  sensingSinrCov net st.Φ st.sdr.transmitCov

@[simp] theorem TwoStageState.omega_apply {net : IsacNetwork N M K I} (st : TwoStageState net) :
    st.omega = sensingSinrCov net st.Φ st.sdr.transmitCov := by
  rfl

/-- Outer iteration step `stPrev → stNext` of the two-stage alternating beamforming procedure
(Algorithm 3):
1. Intermediate active feasibility `FeasiblePB1Sdr net stPrev.Φ stNext.sdr` holds at fixed
   `stPrev.Φ`.
2. Stage 1 updates `stPrev.sdr → stNext.sdr` at fixed `stPrev.Φ` via a finite chain of
   self-feasible `Alg1Step` transitions starting at `Alg1State.init ... stPrev.sdr`.
3. Stage 2 updates `stPrev.Φ → stNext.Φ` at fixed `stNext.sdr` via a finite chain of
   self-feasible `Alg2Step` transitions starting at `Alg2State.init stPrev.Φ` and ending at
   the rank-one matrices `(starRisTransMat stNext.Φ, starRisReflMat stNext.Φ)`. -/
def TwoStageStep [NeZero N] (net : IsacNetwork N M K I) (stPrev stNext : TwoStageState net) :
    Prop :=
  FeasiblePB1Sdr net stPrev.Φ stNext.sdr ∧
  (∃ (m1 : ℕ) (seq1 : Fin (m1 + 2) → Alg1State net stPrev.Φ),
    seq1 0 = Alg1State.init net stPrev.Φ stPrev.sdr stPrev.w0_eq_zero stPrev.feasibleSdr_isPsd ∧
    (∀ i : Fin (m1 + 1), Alg1Step net stPrev.Φ (seq1 i.castSucc) (seq1 i.succ)) ∧
    (∀ i : Fin (m1 + 1),
      (seq1 i.castSucc).sdr ∈ pb1SubproblemSet net stPrev.Φ (seq1 i.castSucc)) ∧
    (seq1 (Fin.last (m1 + 1))).sdr = stNext.sdr) ∧
  (∃ (m2 : ℕ) (seq2 : Fin (m2 + 2) → Alg2State net stNext.sdr),
    let ωMid := sensingSinrCov net stPrev.Φ stNext.sdr.transmitCov
    seq2 0 = Alg2State.init stPrev.Φ ∧
    (∀ j : Fin (m2 + 1), Alg2Step net stNext.sdr ωMid (seq2 j.castSucc) (seq2 j.succ)) ∧
    (∀ j : Fin (m2 + 1),
      ((seq2 j.castSucc).Vt, (seq2 j.castSucc).Vr) ∈
        pb2SubproblemSet net stNext.sdr (seq2 j.castSucc)) ∧
    (seq2 (Fin.last (m2 + 1))).Vt = starRisTransMat stNext.Φ ∧
    (seq2 (Fin.last (m2 + 1))).Vr = starRisReflMat stNext.Φ)

@[simp] theorem twoStageStep_iff [NeZero N] (net : IsacNetwork N M K I)
    (stPrev stNext : TwoStageState net) :
    TwoStageStep net stPrev stNext ↔
      FeasiblePB1Sdr net stPrev.Φ stNext.sdr ∧
      (∃ (m1 : ℕ) (seq1 : Fin (m1 + 2) → Alg1State net stPrev.Φ),
        seq1 0 = Alg1State.init net stPrev.Φ stPrev.sdr stPrev.w0_eq_zero
          stPrev.feasibleSdr_isPsd ∧
        (∀ i : Fin (m1 + 1), Alg1Step net stPrev.Φ (seq1 i.castSucc) (seq1 i.succ)) ∧
        (∀ i : Fin (m1 + 1),
          (seq1 i.castSucc).sdr ∈ pb1SubproblemSet net stPrev.Φ (seq1 i.castSucc)) ∧
        (seq1 (Fin.last (m1 + 1))).sdr = stNext.sdr) ∧
      (∃ (m2 : ℕ) (seq2 : Fin (m2 + 2) → Alg2State net stNext.sdr),
        let ωMid := sensingSinrCov net stPrev.Φ stNext.sdr.transmitCov
        seq2 0 = Alg2State.init stPrev.Φ ∧
        (∀ j : Fin (m2 + 1), Alg2Step net stNext.sdr ωMid (seq2 j.castSucc) (seq2 j.succ)) ∧
        (∀ j : Fin (m2 + 1),
          ((seq2 j.castSucc).Vt, (seq2 j.castSucc).Vr) ∈
            pb2SubproblemSet net stNext.sdr (seq2 j.castSucc)) ∧
        (seq2 (Fin.last (m2 + 1))).Vt = starRisTransMat stNext.Φ ∧
        (seq2 (Fin.last (m2 + 1))).Vr = starRisReflMat stNext.Φ) := by
  rfl

/-- Single-step constructor for `TwoStageStep`: given one `Alg1Step` from `Alg1State.init`
producing `st1` with `st1.sdr = stNext.sdr` and one `Alg2Step` from `Alg2State.init stPrev.Φ`
producing `st2` at `(starRisTransMat stNext.Φ, starRisReflMat stNext.Φ)`, together with
`∀ k, 0 < net.sigmaSq k`, `TwoStageStep net stPrev stNext` holds. -/
theorem twoStageStep_of_single_step [NeZero N] {net : IsacNetwork N M K I}
    (hσk : ∀ k : Fin K, 0 < net.sigmaSq k) {stPrev stNext : TwoStageState net}
    {st1 : Alg1State net stPrev.Φ}
    (halg1 : Alg1Step net stPrev.Φ
      (Alg1State.init net stPrev.Φ stPrev.sdr stPrev.w0_eq_zero stPrev.feasibleSdr_isPsd) st1)
    (hsdr1 : st1.sdr = stNext.sdr)
    {st2 : Alg2State net stNext.sdr}
    (halg2 : Alg2Step net stNext.sdr (sensingSinrCov net stPrev.Φ stNext.sdr.transmitCov)
      (Alg2State.init stPrev.Φ) st2)
    (hVt2 : st2.Vt = starRisTransMat stNext.Φ) (hVr2 : st2.Vr = starRisReflMat stNext.Φ) :
    TwoStageStep net stPrev stNext := by
  set st1_0 := Alg1State.init net stPrev.Φ stPrev.sdr stPrev.w0_eq_zero stPrev.feasibleSdr_isPsd
  have hself1 : st1_0.sdr ∈ pb1SubproblemSet net stPrev.Φ st1_0 :=
    Alg1State.init_mem_pb1SubproblemSet net stPrev.Φ hσk stPrev.feasibleSdr stPrev.w0_eq_zero
  have hmid : FeasiblePB1Sdr net stPrev.Φ stNext.sdr := by
    rw [← hsdr1]
    have hprev0 : FeasiblePB1Sdr net stPrev.Φ st1_0.sdr := by
      simpa [st1_0] using stPrev.feasibleSdr
    exact halg1.feasiblePB1Sdr_next hσk hprev0
  have hself2 : ((Alg2State.init stPrev.Φ : Alg2State net stNext.sdr).Vt,
      (Alg2State.init stPrev.Φ : Alg2State net stNext.sdr).Vr) ∈
      pb2SubproblemSet net stNext.sdr (Alg2State.init stPrev.Φ) :=
    Alg2State.init_mem_pb2SubproblemSet net hσk stPrev.energyConserving hmid stNext.w0_eq_zero
  rw [twoStageStep_iff]
  refine ⟨hmid, ⟨0, ![st1_0, st1], rfl, fun i ↦ ?_, fun i ↦ ?_, ?_⟩,
      ⟨0, ![Alg2State.init stPrev.Φ, st2], rfl, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩⟩
  · fin_cases i; exact halg1
  · fin_cases i; exact hself1
  · simp [Fin.last, hsdr1]
  · fin_cases j; exact halg2
  · fin_cases j; exact hself2
  · simp [Fin.last, hVt2]
  · simp [Fin.last, hVr2]

/-- Relative stopping criterion of the two-stage alternating optimization procedure:
$\frac{|\omega^{(n+1)} - \omega^{(n)}|}{\omega^{(n)}} \le \varepsilon$. -/
def twoStageConverged {net : IsacNetwork N M K I} (ε : ℝ)
    (stPrev stNext : TwoStageState net) : Prop :=
  |stNext.omega - stPrev.omega| / stPrev.omega ≤ ε

@[simp] theorem twoStageConverged_iff {net : IsacNetwork N M K I} (ε : ℝ)
    (stPrev stNext : TwoStageState net) :
    twoStageConverged ε stPrev stNext ↔
      |stNext.omega - stPrev.omega| / stPrev.omega ≤ ε := by
  rfl

/-- Every outer iteration of the two-stage alternating beamforming procedure produces a
non-decreasing sensing SINR $\omega^{(n)} \le \omega^{(n+1)}$. -/
theorem TwoStageStep.sensingSinr_mono [NeZero N] {net : IsacNetwork N M K I}
    (hσ : 0 < net.sigmaSqr) {stPrev stNext : TwoStageState net}
    (hstep : TwoStageStep net stPrev stNext) :
    stPrev.omega ≤ stNext.omega := by
  have hN : 0 < N := NeZero.pos N
  rw [twoStageStep_iff] at hstep
  rcases hstep with ⟨_, ⟨m1, seq1, hinit1, hstep1, hself1, hlast1⟩,
    ⟨m2, seq2, hinit2, hstep2, hself2, hVt2, _⟩⟩
  have h1 : stPrev.omega ≤ sensingSinrCov net stPrev.Φ stNext.sdr.transmitCov := by
    have hch1 := Alg1Step.chain_sensingSinr_mono hσ seq1 hstep1 hself1
    have hs0 : (seq1 0).sdr = stPrev.sdr := by rw [hinit1, Alg1State.init_sdr]
    rwa [TwoStageState.omega_apply, ← hs0, ← hlast1]
  have h2 : sensingSinrCov net stPrev.Φ stNext.sdr.transmitCov ≤ stNext.omega := by
    set ωMid := sensingSinrCov net stPrev.Φ stNext.sdr.transmitCov
    have hch2 := Alg2Step.chain_kroneckerQuad_mono stNext.feasibleSdr_isPsd hσ seq2 hstep2 hself2
    have hVt0 : (seq2 0).Vt = starRisTransMat stPrev.Φ := by rw [hinit2, Alg2State.init_Vt]
    rw [hVt0, hVt2] at hch2
    have hdink : dinkelbachObj net stNext.Φ ωMid stNext.sdr.transmitCov ≤
        dinkelbachObj net stPrev.Φ ωMid stNext.sdr.transmitCov := by
      rw [dinkelbachObj_eq_kroneckerQuad, dinkelbachObj_eq_kroneckerQuad]
      linarith
    have hself0 :=
      dinkelbachObj_self net stPrev.Φ stNext.feasibleSdr_isPsd.posSemidef_transmitCov hN hσ
    rw [hself0] at hdink
    rw [TwoStageState.omega_apply]
    exact sensingSinrCov_ge_of_dinkelbachObj_nonpos net stNext.Φ
      stNext.feasibleSdr_isPsd.posSemidef_transmitCov hN hσ hdink
  exact h1.trans h2

/-- Any sequence of outer iterates satisfying `TwoStageStep` has monotone non-decreasing sensing
SINR $\omega^{(n)}$. -/
theorem twoStage_monotone [NeZero N] {net : IsacNetwork N M K I} (hσ : 0 < net.sigmaSqr)
    (seq : ℕ → TwoStageState net) (hseq : ∀ n : ℕ, TwoStageStep net (seq n) (seq (n + 1))) :
    Monotone (fun n ↦ (seq n).omega) :=
  monotone_nat_of_le_succ fun n ↦ (hseq n).sensingSinr_mono hσ

/-- Any sequence of valid outer iterates `seq : ℕ → TwoStageState net` has sensing SINR bounded
above by the network channel-gain power bound. -/
theorem twoStage_bddAbove {net : IsacNetwork N M K I} (hN : 0 < N) (hσ : 0 < net.sigmaSqr)
    (seq : ℕ → TwoStageState net) :
    BddAbove (Set.range (fun n ↦ (seq n).omega)) := by
  refine ⟨(2 * ((∑ n : Fin N, Complex.normSq (net.hBt n)) +
      (∑ n : Fin N, ∑ m : Fin M, Complex.normSq (net.Hbr n m)) *
        (∑ m : Fin M, Complex.normSq (net.hRt m)))) ^ 2 *
    (Complex.normSq net.beta0 * (N : ℝ) ^ 2 * net.pMax) /
    ((N : ℝ) * net.sigmaSqr), ?_⟩
  rintro y ⟨n, rfl⟩
  dsimp only
  have hsdr := feasiblePB1Sdr_iff.mp (seq n).feasibleSdr
  have hp : ((seq n).sdr.transmitCov.trace).re ≤ net.pMax := by
    simpa [SdrPrecoders.totalPower_def] using hsdr.1
  rw [TwoStageState.omega_apply]
  exact sensingSinrCov_le_upperBound hsdr.2.1.posSemidef_transmitCov net
    (seq n).Φ (seq n).energyConserving hp hN hσ

/-- Global monotone convergence: every sequence of outer iterates satisfying `TwoStageStep` has
monotone non-decreasing, bounded-above sensing SINR $\omega^{(n)}$ that converges in `ℝ` to its
supremum $\sup_n \omega^{(n)}$. -/
theorem twoStage_tendsto_ciSup [NeZero N] {net : IsacNetwork N M K I} (hσ : 0 < net.sigmaSqr)
    (seq : ℕ → TwoStageState net) (hseq : ∀ n : ℕ, TwoStageStep net (seq n) (seq (n + 1))) :
    Monotone (fun n ↦ (seq n).omega) ∧
      BddAbove (Set.range (fun n ↦ (seq n).omega)) ∧
      Filter.Tendsto (fun n ↦ (seq n).omega) Filter.atTop
        (nhds (⨆ n : ℕ, (seq n).omega)) := by
  have hmono := twoStage_monotone hσ seq hseq
  have hbdd := twoStage_bddAbove (NeZero.pos N) hσ seq
  exact ⟨hmono, hbdd, tendsto_atTop_ciSup hmono hbdd⟩

/-- When the SDR precoders produced along a `TwoStageStep` sequence satisfy rank-at-most-one
(`IsRankLeOne`), each iterate reconstructs feasible rank-one RSMA precoders `prec n` for the
original non-convex joint optimization problem whose achieved sensing SINR converges monotonically
to its supremum. -/
theorem twoStage_rankOne_tendsto_ciSup [NeZero N] [NeZero K] {net : IsacNetwork N M K I}
    (hσ : 0 < net.sigmaSqr) (seq : ℕ → TwoStageState net)
    (hseq : ∀ n : ℕ, TwoStageStep net (seq n) (seq (n + 1)))
    (hrank : ∀ n : ℕ, (seq n).sdr.IsRankLeOne) :
    ∃ prec : ℕ → RsmaPrecoders N K,
      (∀ n : ℕ, FeasiblePA net (seq n).Φ (prec n)) ∧
      (∀ n : ℕ, sensingSinr net (seq n).Φ (prec n) = (seq n).omega) ∧
      Monotone (fun n ↦ sensingSinr net (seq n).Φ (prec n)) ∧
      BddAbove (Set.range (fun n ↦ sensingSinr net (seq n).Φ (prec n))) ∧
      Filter.Tendsto (fun n ↦ sensingSinr net (seq n).Φ (prec n)) Filter.atTop
        (nhds (⨆ n : ℕ, sensingSinr net (seq n).Φ (prec n))) := by
  have hpb1 : ∀ n : ℕ, FeasiblePB1RankLeOne net (seq n).Φ (seq n).sdr := fun n ↦
    feasiblePB1RankLeOne_iff.mpr ⟨(seq n).feasibleSdr, hrank n⟩
  choose prec hpa _ hsinr using fun n : ℕ ↦
    exists_rsmaPrecoders_of_feasiblePB1RankLeOne net (seq n).energyConserving (hpb1 n)
  have hconv := twoStage_tendsto_ciSup hσ seq hseq
  have hsinr_eq : (fun n ↦ sensingSinr net (seq n).Φ (prec n)) = (fun n ↦ (seq n).omega) :=
    funext fun n ↦ (hsinr n).trans (TwoStageState.omega_apply (seq n)).symm
  refine ⟨prec, hpa, fun n ↦ (hsinr n).trans (TwoStageState.omega_apply (seq n)).symm, ?_, ?_, ?_⟩
  · simpa [hsinr_eq] using hconv.1
  · simpa [hsinr_eq] using hconv.2.1
  · simpa [hsinr_eq] using hconv.2.2

/-- Finite-step stopping-criterion termination: for any `TwoStageStep` sequence with positive
initial sensing SINR `0 < (seq 0).omega` and any tolerance `0 < ε`, `twoStageConverged ε (seq n)
(seq (n + 1))` holds after finitely many iterations. -/
theorem exists_nat_twoStageConverged [NeZero N] {net : IsacNetwork N M K I}
    (hσ : 0 < net.sigmaSqr) (seq : ℕ → TwoStageState net)
    (hseq : ∀ n : ℕ, TwoStageStep net (seq n) (seq (n + 1)))
    (hpos0 : 0 < (seq 0).omega) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, twoStageConverged ε (seq n) (seq (n + 1)) := by
  obtain ⟨hmono, _, htend⟩ := twoStage_tendsto_ciSup hσ seq hseq
  set L := ⨆ n : ℕ, (seq n).omega
  have hδ : 0 < ε * (seq 0).omega / 2 := by positivity
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend (ε * (seq 0).omega / 2) hδ
  refine ⟨N0, ?_⟩
  rw [twoStageConverged_iff]
  have hposN : 0 < (seq N0).omega := lt_of_lt_of_le hpos0 (hmono (Nat.zero_le N0))
  rw [div_le_iff₀ hposN]
  have h1 : |(seq (N0 + 1)).omega - L| < ε * (seq 0).omega / 2 :=
    Real.dist_eq _ _ ▸ hN0 (N0 + 1) (Nat.le_succ N0)
  have h2 : |L - (seq N0).omega| < ε * (seq 0).omega / 2 := by
    rw [abs_sub_comm]
    exact Real.dist_eq _ _ ▸ hN0 N0 le_rfl
  have htri : |(seq (N0 + 1)).omega - (seq N0).omega| ≤
      |(seq (N0 + 1)).omega - L| + |L - (seq N0).omega| := by
    simpa [sub_add_sub_cancel] using abs_add_le ((seq (N0 + 1)).omega - L) (L - (seq N0).omega)
  have hmul : ε * (seq 0).omega ≤ ε * (seq N0).omega :=
    mul_le_mul_of_nonneg_left (hmono (Nat.zero_le N0)) hε.le
  linarith

end TwoStageConvergence

end Papers.arxiv_2411_09154
