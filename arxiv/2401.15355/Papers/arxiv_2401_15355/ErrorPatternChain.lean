module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mudit Aggarwal, Manuj Mukherjee, "Improved
   bounds on the interactive capacity via error pattern analysis", arXiv:2401.15355 (v2),
   https://arxiv.org/abs/2401.15355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.BinaryErasure
public import PaperLib.Probability.MarkovChain.EdgeHoeffding
public import Papers.arxiv_2401_15355.SimulationProtocol

/-!
# Error-Pattern Markov Chain with Rewards and Two-Use Erasure Coupling (arXiv:2401.15355)

Formalization of the protocol state classification (states I–VI and collapsed Markov states
$S = \{s_1, s_2, s_3\}$), the three-state Markov reward-on-edges process $(Z_i, R_i)$,
irreducibility and finiteness of the transition-chain hitting time $\mathrm{Hit}_{\mathrm{tr}}$, and
the exact distributional coupling between $2N$ memoryless $\mathrm{BEC}(\varepsilon)$ uses and $N$
steps of the error-pattern Markov chain in Aggarwal and Mukherjee (`arXiv:2401.15355v2`,
Section 4.2).

## Main declarations

- **Protocol states and Markov state classes**: `Papers.«arxiv-2401.15355».ProtocolState`,
  `Papers.«arxiv-2401.15355».StateClass`, `Papers.«arxiv-2401.15355».ProtocolState.toStateClass`,
  `Papers.«arxiv-2401.15355».protocolStateOfRound`,
  `Papers.«arxiv-2401.15355».roundStateClass`, `Papers.«arxiv-2401.15355».sumTranscriptLengths`.
- **Error-pattern Markov chain and edge rewards**: `Papers.«arxiv-2401.15355».twoUseErasureProb`,
  `Papers.«arxiv-2401.15355».errorPatternMatrix`, `Papers.«arxiv-2401.15355».errorPatternKernel`,
  `Papers.«arxiv-2401.15355».edgeReward`, `Papers.«arxiv-2401.15355».errorPatternHittingTime`,
  `Papers.«arxiv-2401.15355».two_le_errorPatternHittingTime`.
- **Two-use erasure coupling**: `Papers.«arxiv-2401.15355».roundErased`,
  `Papers.«arxiv-2401.15355».extendRoundMask`,
  `Papers.«arxiv-2401.15355».sumTranscriptLengths_eq_sum_edgeReward`,
  `Papers.«arxiv-2401.15355».map_simStateClassSeq_becNoisePMF`,
  `Papers.«arxiv-2401.15355».becNoisePMF_real_sumTranscriptLengths_lt_eq`.

## Source correspondence

Corresponds to the first half of Section `\label{sec:errorpattern}` of Mudit Aggarwal and Manuj
Mukherjee, *Improved bounds on the interactive capacity via error pattern analysis*
(`arXiv:2401.15355v2`):

- Protocol states `(I)`–`(VI)` and Equation `\label{eq:states}`: `ProtocolState`, `StateClass`,
  `ProtocolState.toStateClass`, `protocolStateOfRound`, `roundStateClass`.
- Figure `\label{fig:markov}`: `twoUseErasureProb`, `errorPatternMatrix`, `errorPatternKernel`,
  `edgeReward`.
- Lemma `\label{lem:finite}`: `isIrreducible_errorPatternKernel`,
  `errorPatternHittingTime`, `two_le_errorPatternHittingTime`, `errorPatternHittingTime_pos`.
-/

public section

open Finset InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open Kernel (IsIrreducible)
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2401_15355

/-! ### Protocol States (I–VI) and Collapsed Markov States (`s1, s2, s3`) -/

section ProtocolStates

/-- The six exhaustive round-beginning protocol states `(I)`–`(VI)` of the simulation protocol
classified by the relationship between $|\tilde{m}_A^{(i)}|$ and $|\tilde{m}_B^{(i)}|$ and the
parity of the $1$-indexed round number $i$. -/
inductive ProtocolState : Type
  | stateI
  | stateII
  | stateIII
  | stateIV
  | stateV
  | stateVI
  deriving DecidableEq, Repr

instance instFintypeProtocolState : Fintype ProtocolState :=
  Fintype.ofList [.stateI, .stateII, .stateIII, .stateIV, .stateV, .stateVI] fun x ↦ by
    cases x <;> simp

/-- The three collapsed states $S = \{s_1, s_2, s_3\}$ of the error-pattern Markov chain. -/
inductive StateClass : Type
  | s1
  | s2
  | s3
  deriving DecidableEq, Repr

instance instFintypeStateClass : Fintype StateClass :=
  Fintype.ofList [.s1, .s2, .s3] fun x ↦ by
    cases x <;> simp

instance instMeasurableSpaceStateClass : MeasurableSpace StateClass := ⊤

instance instMeasurableSingletonClassStateClass : MeasurableSingletonClass StateClass :=
  ⟨fun _ ↦ trivial⟩

instance instNonemptyStateClass : Nonempty StateClass := ⟨.s1⟩

/-- Collapses each of the six protocol states `(I)`–`(VI)` into $S = \{s_1, s_2, s_3\}$. -/
def ProtocolState.toStateClass : ProtocolState → StateClass
  | .stateI | .stateII => .s1
  | .stateIV | .stateV => .s2
  | .stateIII | .stateVI => .s3

@[simp] lemma ProtocolState.toStateClass_stateI :
    ProtocolState.stateI.toStateClass = .s1 := by
  unfold ProtocolState.toStateClass; rfl

@[simp] lemma ProtocolState.toStateClass_stateII :
    ProtocolState.stateII.toStateClass = .s1 := by
  unfold ProtocolState.toStateClass; rfl

@[simp] lemma ProtocolState.toStateClass_stateIII :
    ProtocolState.stateIII.toStateClass = .s3 := by
  unfold ProtocolState.toStateClass; rfl

@[simp] lemma ProtocolState.toStateClass_stateIV :
    ProtocolState.stateIV.toStateClass = .s2 := by
  unfold ProtocolState.toStateClass; rfl

@[simp] lemma ProtocolState.toStateClass_stateV :
    ProtocolState.stateV.toStateClass = .s2 := by
  unfold ProtocolState.toStateClass; rfl

@[simp] lemma ProtocolState.toStateClass_stateVI :
    ProtocolState.stateVI.toStateClass = .s3 := by
  unfold ProtocolState.toStateClass; rfl

/-- Protocol state `(I)`–`(VI)` at the beginning of $1$-indexed round $i$. -/
def protocolStateOfRound {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ) :
    ProtocolState :=
  let st := roundState π xA xB e i
  if st.tmA.length = st.tmB.length then
    if Even i then .stateI else .stateII
  else if st.tmA.length = st.tmB.length + 1 then
    if Odd i then .stateIII else .stateIV
  else
    if Odd i then .stateV else .stateVI

/-- Collapsed Markov state $Z_i \in \{s_1, s_2, s_3\}$ at the beginning of $1$-indexed round $i$. -/
def roundStateClass {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ) :
    StateClass :=
  (protocolStateOfRound π xA xB e i).toStateClass

/-- Combined estimated transcript length $T_i = |\tilde{m}_A^{(i)}| + |\tilde{m}_B^{(i)}|$ at the
beginning of $1$-indexed round $i$. -/
def sumTranscriptLengths {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ) : ℕ :=
  (roundState π xA xB e i).tmA.length + (roundState π xA xB e i).tmB.length

/-- At the beginning of round $i = 1$, the protocol starts in state `(II)` with $Z_1 = s_1$ and
$T_1 = 0$. -/
@[simp] theorem protocolStateOfRound_one {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) :
    protocolStateOfRound π xA xB e 1 = .stateII := by
  simp [protocolStateOfRound]

/-- At the beginning of round $i = 1$, $Z_1 = s_1$. -/
@[simp] theorem roundStateClass_one {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) :
    roundStateClass π xA xB e 1 = .s1 := by
  simp [roundStateClass]

/-- At the beginning of round $i = 1$, $T_1 = 0$. -/
@[simp] theorem sumTranscriptLengths_one {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) :
    sumTranscriptLengths π xA xB e 1 = 0 := by
  simp [sumTranscriptLengths]

private lemma roundStateClass_eq_s1_iff {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ) :
    roundStateClass π xA xB e i = .s1 ↔
      (roundState π xA xB e i).tmA.length = (roundState π xA xB e i).tmB.length := by
  unfold roundStateClass protocolStateOfRound
  dsimp only
  split_ifs <;> simp_all

private lemma roundStateClass_eq_s2_iff {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ) :
    roundStateClass π xA xB e i = .s2 ↔
      ((roundState π xA xB e i).tmA.length = (roundState π xA xB e i).tmB.length + 1 ∧ Even i) ∨
      ((roundState π xA xB e i).tmB.length = (roundState π xA xB e i).tmA.length + 1 ∧ Odd i) := by
  have hgap := abs_le.mp (tm_length_gap_le_one π xA xB e i)
  unfold roundStateClass protocolStateOfRound
  dsimp only
  split_ifs <;> simp_all <;> omega

private lemma roundStateClass_eq_s3_iff {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (i : ℕ) :
    roundStateClass π xA xB e i = .s3 ↔
      ((roundState π xA xB e i).tmA.length = (roundState π xA xB e i).tmB.length + 1 ∧ Odd i) ∨
      ((roundState π xA xB e i).tmB.length = (roundState π xA xB e i).tmA.length + 1 ∧ Even i) := by
  have hgap := abs_le.mp (tm_length_gap_le_one π xA xB e i)
  unfold roundStateClass protocolStateOfRound
  dsimp only
  split_ifs <;> simp_all <;> omega

/-- Deterministic one-round transition of `roundStateClass` from $Z_i \in \{s_1, s_2, s_3\}$ and
round-erasure indicator `e (i - 1)`. -/
theorem roundStateClass_succ {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    {i : ℕ} (hi : 1 ≤ i) :
    roundStateClass π xA xB e (i + 1) =
      match roundStateClass π xA xB e i, e (i - 1) with
      | .s1, false => .s1
      | .s1, true => .s2
      | .s2, _ => .s3
      | .s3, false => .s1
      | .s3, true => .s2 := by
  cases hz : roundStateClass π xA xB e i
  · rw [roundStateClass_eq_s1_iff] at hz
    cases her : e (i - 1)
    · obtain ⟨hA, hB⟩ := roundState_succ_of_eq_noErase π xA xB e hi hz her
      rw [roundStateClass_eq_s1_iff]
      omega
    · rcases Nat.even_or_odd i with heven | hodd
      · obtain ⟨hB, hA⟩ := roundState_succ_of_eq_even_erase π xA xB e hi hz heven her
        rw [roundStateClass_eq_s2_iff]
        right
        refine ⟨by omega, ?_⟩
        rw [Nat.odd_iff]
        have := Nat.even_iff.mp heven
        omega
      · obtain ⟨hA, hB⟩ := roundState_succ_of_eq_odd_erase π xA xB e hi hz hodd her
        rw [roundStateClass_eq_s2_iff]
        left
        refine ⟨by omega, ?_⟩
        rw [Nat.even_iff]
        have := Nat.odd_iff.mp hodd
        omega
  · rw [roundStateClass_eq_s2_iff] at hz
    rcases hz with ⟨hgap, heven⟩ | ⟨hgap, hodd⟩
    · obtain ⟨hA, hB⟩ := roundState_succ_of_tmA_eq_tmB_add_one_even π xA xB e hi hgap heven
      rw [roundStateClass_eq_s3_iff]
      left
      refine ⟨by rw [hA, hB]; exact hgap, ?_⟩
      rw [Nat.odd_iff]
      have := Nat.even_iff.mp heven
      omega
    · obtain ⟨hA, hB⟩ := roundState_succ_of_tmB_eq_tmA_add_one_odd π xA xB e hi hgap hodd
      rw [roundStateClass_eq_s3_iff]
      right
      refine ⟨by rw [hA, hB]; exact hgap, ?_⟩
      rw [Nat.even_iff]
      have := Nat.odd_iff.mp hodd
      omega
  · rw [roundStateClass_eq_s3_iff] at hz
    rcases hz with ⟨hgap, hodd⟩ | ⟨hgap, heven⟩
    · cases her : e (i - 1)
      · obtain ⟨hA, hB⟩ := (roundState_succ_of_tmA_eq_tmB_add_one_odd π xA xB e hi hgap hodd).1 her
        rw [roundStateClass_eq_s1_iff]
        omega
      · obtain ⟨hA, hB⟩ := (roundState_succ_of_tmA_eq_tmB_add_one_odd π xA xB e hi hgap hodd).2 her
        rw [roundStateClass_eq_s2_iff]
        left
        refine ⟨by omega, ?_⟩
        rw [Nat.even_iff]
        have := Nat.odd_iff.mp hodd
        omega
    · cases her : e (i - 1)
      · obtain ⟨hB, hA⟩ :=
          (roundState_succ_of_tmB_eq_tmA_add_one_even π xA xB e hi hgap heven).1 her
        rw [roundStateClass_eq_s1_iff]
        omega
      · obtain ⟨hB, hA⟩ :=
          (roundState_succ_of_tmB_eq_tmA_add_one_even π xA xB e hi hgap heven).2 her
        rw [roundStateClass_eq_s2_iff]
        right
        refine ⟨by omega, ?_⟩
        rw [Nat.odd_iff]
        have := Nat.even_iff.mp heven
        omega

/-- Edge reward function $g : S \times S \to \mathbb{R}$ assigning reward $g(s', s)$ to a
transition from $s$ to $s'$ on the three-state error-pattern Markov chain. -/
def edgeReward : StateClass × StateClass → ℝ
  | (.s1, .s1) => 2
  | (.s2, .s1) => 1
  | (.s1, .s3) => 1
  | _ => 0

@[simp] lemma edgeReward_s1_s1 : edgeReward (.s1, .s1) = 2 := by unfold edgeReward; rfl
@[simp] lemma edgeReward_s2_s1 : edgeReward (.s2, .s1) = 1 := by unfold edgeReward; rfl
@[simp] lemma edgeReward_s3_s1 : edgeReward (.s3, .s1) = 0 := by unfold edgeReward; rfl
@[simp] lemma edgeReward_s1_s2 : edgeReward (.s1, .s2) = 0 := by unfold edgeReward; rfl
@[simp] lemma edgeReward_s2_s2 : edgeReward (.s2, .s2) = 0 := by unfold edgeReward; rfl
@[simp] lemma edgeReward_s3_s2 : edgeReward (.s3, .s2) = 0 := by unfold edgeReward; rfl
@[simp] lemma edgeReward_s1_s3 : edgeReward (.s1, .s3) = 1 := by unfold edgeReward; rfl
@[simp] lemma edgeReward_s2_s3 : edgeReward (.s2, .s3) = 0 := by unfold edgeReward; rfl
@[simp] lemma edgeReward_s3_s3 : edgeReward (.s3, .s3) = 0 := by unfold edgeReward; rfl

/-- Every edge reward lies in $[0, 2]$. -/
theorem edgeReward_mem_Icc (u v : StateClass) : edgeReward (u, v) ∈ Set.Icc (0 : ℝ) 2 := by
  cases u <;> cases v <;> simp

/-- Single-round transcript growth $T_{i+1} - T_i$ equals the edge reward
$g(Z_{i+1}, Z_i)$. -/
theorem sumTranscriptLengths_succ_sub_eq_edgeReward {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool)
    {i : ℕ} (hi : 1 ≤ i) :
    (sumTranscriptLengths π xA xB e (i + 1) : ℝ) - (sumTranscriptLengths π xA xB e i : ℝ) =
      edgeReward (roundStateClass π xA xB e (i + 1), roundStateClass π xA xB e i) := by
  have hnext := roundStateClass_succ π xA xB e hi
  cases hz : roundStateClass π xA xB e i
  · rw [hz] at hnext
    rw [roundStateClass_eq_s1_iff] at hz
    cases her : e (i - 1)
    · rw [her] at hnext
      obtain ⟨hA, hB⟩ := roundState_succ_of_eq_noErase π xA xB e hi hz her
      simp [sumTranscriptLengths, hnext, hA, hB, hz]
      ring
    · rw [her] at hnext
      rcases Nat.even_or_odd i with heven | hodd
      · obtain ⟨hB, hA⟩ := roundState_succ_of_eq_even_erase π xA xB e hi hz heven her
        simp [sumTranscriptLengths, hnext, hA, hB, hz]
      · obtain ⟨hA, hB⟩ := roundState_succ_of_eq_odd_erase π xA xB e hi hz hodd her
        simp [sumTranscriptLengths, hnext, hA, hB, hz]
  · rw [hz] at hnext
    rw [roundStateClass_eq_s2_iff] at hz
    rcases hz with ⟨hgap, heven⟩ | ⟨hgap, hodd⟩
    · obtain ⟨hA, hB⟩ := roundState_succ_of_tmA_eq_tmB_add_one_even π xA xB e hi hgap heven
      simp [sumTranscriptLengths, hnext, hA, hB]
    · obtain ⟨hA, hB⟩ := roundState_succ_of_tmB_eq_tmA_add_one_odd π xA xB e hi hgap hodd
      simp [sumTranscriptLengths, hnext, hA, hB]
  · rw [hz] at hnext
    rw [roundStateClass_eq_s3_iff] at hz
    rcases hz with ⟨hgap, hodd⟩ | ⟨hgap, heven⟩
    · cases her : e (i - 1)
      · rw [her] at hnext
        obtain ⟨hA, hB⟩ := (roundState_succ_of_tmA_eq_tmB_add_one_odd π xA xB e hi hgap hodd).1 her
        simp only [sumTranscriptLengths, hnext, hA, hB, edgeReward_s1_s3]
        push_cast [hgap]
        ring
      · rw [her] at hnext
        obtain ⟨hA, hB⟩ := (roundState_succ_of_tmA_eq_tmB_add_one_odd π xA xB e hi hgap hodd).2 her
        have hlenB : (roundState π xA xB e (i + 1)).tmB.length =
            (roundState π xA xB e i).tmB.length := by omega
        simp [sumTranscriptLengths, hnext, hA, hlenB]
    · cases her : e (i - 1)
      · rw [her] at hnext
        obtain ⟨hB, hA⟩ :=
          (roundState_succ_of_tmB_eq_tmA_add_one_even π xA xB e hi hgap heven).1 her
        simp only [sumTranscriptLengths, hnext, hA, hB, edgeReward_s1_s3]
        push_cast [hgap]
        ring
      · rw [her] at hnext
        obtain ⟨hB, hA⟩ :=
          (roundState_succ_of_tmB_eq_tmA_add_one_even π xA xB e hi hgap heven).2 her
        have hlenA : (roundState π xA xB e (i + 1)).tmA.length =
            (roundState π xA xB e i).tmA.length := by omega
        simp [sumTranscriptLengths, hnext, hlenA, hB]

/-- Telescoping sum identity: after $N$ rounds, $T_{N+1}$ equals the sum of the first $N$
edge rewards $\sum_{r=0}^{N-1} g(Z_{r+2}, Z_{r+1})$. -/
theorem sumTranscriptLengths_eq_sum_edgeReward {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (e : ℕ → Bool) (N : ℕ) :
    (sumTranscriptLengths π xA xB e (N + 1) : ℝ) =
      ∑ r ∈ Finset.range N,
        edgeReward (roundStateClass π xA xB e (r + 2), roundStateClass π xA xB e (r + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih,
      ← sumTranscriptLengths_succ_sub_eq_edgeReward π xA xB e (by omega : 1 ≤ N + 1)]
    ring

end ProtocolStates

/-! ### Error-Pattern Markov Kernel, Irreducibility, and Hitting Time -/

section ErrorPatternKernel

/-- Probability $p = 1 - (1 - \varepsilon)^2$ that at least one of the two transmissions in a
simulation round over $\mathrm{BEC}(\varepsilon)$ is erased. -/
def twoUseErasureProb (ε : ℝ) : ℝ := 1 - (1 - ε) ^ 2

/-- Definitional unfolding of `twoUseErasureProb`. -/
lemma twoUseErasureProb_def (ε : ℝ) : twoUseErasureProb ε = 1 - (1 - ε) ^ 2 := by
  unfold twoUseErasureProb; rfl

lemma twoUseErasureProb_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 ≤ twoUseErasureProb ε := by
  rw [twoUseErasureProb_def]
  have h1 : 0 ≤ ε * (2 - ε) := mul_nonneg hε0 (by linarith)
  linarith [show 1 - (1 - ε) ^ 2 = ε * (2 - ε) by ring]

lemma twoUseErasureProb_le_one (ε : ℝ) :
    twoUseErasureProb ε ≤ 1 := by
  rw [twoUseErasureProb_def]
  linarith [sq_nonneg (1 - ε)]

lemma twoUseErasureProb_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < twoUseErasureProb ε := by
  rw [twoUseErasureProb_def]
  have h1 : 0 < ε * (2 - ε) := mul_pos hε0 (by linarith)
  linarith [show 1 - (1 - ε) ^ 2 = ε * (2 - ε) by ring]

lemma twoUseErasureProb_lt_one {ε : ℝ} (hε1 : ε < 1) :
    twoUseErasureProb ε < 1 := by
  rw [twoUseErasureProb_def]
  linarith [sq_pos_of_pos (sub_pos.mpr hε1)]

/-- Row-stochastic transition matrix of the three-state error-pattern Markov chain on
`StateClass` with round-erasure probability $p \in [0, 1]$. -/
noncomputable def errorPatternMatrix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Matrix.rowStochastic ℝ≥0 StateClass :=
  ⟨Matrix.of fun s s' ↦
    match s, s' with
    | .s1, .s1 => ⟨1 - p, sub_nonneg.mpr hp1⟩
    | .s1, .s2 => ⟨p, hp0⟩
    | .s2, .s3 => 1
    | .s3, .s1 => ⟨1 - p, sub_nonneg.mpr hp1⟩
    | .s3, .s2 => ⟨p, hp0⟩
    | _, _ => 0, by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ zero_le, fun s ↦ ?_⟩
    have huniv : (Finset.univ : Finset StateClass) = {.s1, .s2, .s3} := by
      ext x; cases x <;> simp
    rw [huniv]
    cases s <;>
      · simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Matrix.of_apply]
        ext
        first
        | (change (1 - p) + (p + 0) = 1; ring)
        | ring⟩

/-- Markov transition kernel of the three-state error-pattern Markov chain on
`StateClass` (`{s1, s2, s3}`). -/
noncomputable def errorPatternKernel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Kernel StateClass StateClass :=
  Matrix.rowStochastic.toKernel (errorPatternMatrix p hp0 hp1)

instance instIsMarkovKernelErrorPatternKernel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMarkovKernel (errorPatternKernel p hp0 hp1) :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel _))

@[simp] theorem errorPatternKernel_s1_s1 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    errorPatternKernel p hp0 hp1 .s1 {.s1} = ENNReal.ofReal (1 - p) := by
  rw [errorPatternKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)]
  rfl

@[simp] theorem errorPatternKernel_s1_s2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    errorPatternKernel p hp0 hp1 .s1 {.s2} = ENNReal.ofReal p := by
  rw [errorPatternKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal hp0]
  rfl

@[simp] theorem errorPatternKernel_s1_s3 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    errorPatternKernel p hp0 hp1 .s1 {.s3} = 0 := by
  rw [errorPatternKernel, Matrix.rowStochastic.toKernel_apply_singleton]
  rfl

@[simp] theorem errorPatternKernel_s2_s1 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    errorPatternKernel p hp0 hp1 .s2 {.s1} = 0 := by
  rw [errorPatternKernel, Matrix.rowStochastic.toKernel_apply_singleton]
  rfl

@[simp] theorem errorPatternKernel_s2_s2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    errorPatternKernel p hp0 hp1 .s2 {.s2} = 0 := by
  rw [errorPatternKernel, Matrix.rowStochastic.toKernel_apply_singleton]
  rfl

@[simp] theorem errorPatternKernel_s2_s3 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    errorPatternKernel p hp0 hp1 .s2 {.s3} = 1 := by
  rw [errorPatternKernel, Matrix.rowStochastic.toKernel_apply_singleton]
  rfl

@[simp] theorem errorPatternKernel_s3_s1 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    errorPatternKernel p hp0 hp1 .s3 {.s1} = ENNReal.ofReal (1 - p) := by
  rw [errorPatternKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)]
  rfl

@[simp] theorem errorPatternKernel_s3_s2 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    errorPatternKernel p hp0 hp1 .s3 {.s2} = ENNReal.ofReal p := by
  rw [errorPatternKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    ENNReal.ofReal_eq_coe_nnreal hp0]
  rfl

@[simp] theorem errorPatternKernel_s3_s3 (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    errorPatternKernel p hp0 hp1 .s3 {.s3} = 0 := by
  rw [errorPatternKernel, Matrix.rowStochastic.toKernel_apply_singleton]
  rfl

/-- For every $p \in (0, 1)$, the three-state error-pattern kernel `errorPatternKernel p` is
irreducible. -/
theorem isIrreducible_errorPatternKernel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsIrreducible Measure.count (errorPatternKernel p hp0.le hp1.le) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have h12 : (errorPatternKernel p hp0.le hp1.le).Reaches StateClass.s1 StateClass.s2 :=
    Kernel.reaches_of_pos (x := StateClass.s1) (y := StateClass.s2) (by simp [hp0])
  have h23 : (errorPatternKernel p hp0.le hp1.le).Reaches StateClass.s2 StateClass.s3 :=
    Kernel.reaches_of_pos (x := StateClass.s2) (y := StateClass.s3) (by simp)
  have h31 : (errorPatternKernel p hp0.le hp1.le).Reaches StateClass.s3 StateClass.s1 :=
    Kernel.reaches_of_pos (x := StateClass.s3) (y := StateClass.s1) (by simp [sub_pos.mpr hp1])
  intro u v
  cases u <;> cases v
  · exact Kernel.Reaches.refl StateClass.s1
  · exact h12
  · exact h12.trans h23
  · exact h23.trans h31
  · exact Kernel.Reaches.refl StateClass.s2
  · exact h23
  · exact h31
  · exact h31.trans h12
  · exact Kernel.Reaches.refl StateClass.s3

/-- Worst-case expected hitting time $\mathrm{Hit}_{\mathrm{tr}}$ of the transition chain of
`errorPatternKernel p`. -/
@[expose] noncomputable def errorPatternHittingTime (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  transitionHittingTime (errorPatternKernel p hp0 hp1)

/-- For every $p \in (0, 1)$, the transition-chain hitting time $\mathrm{Hit}_{\mathrm{tr}}$ is
finite and satisfies $2 \le \mathrm{Hit}_{\mathrm{tr}}$. -/
theorem two_le_errorPatternHittingTime {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 ≤ errorPatternHittingTime p hp0.le hp1.le := by
  have : IsIrreducible Measure.count (errorPatternKernel p hp0.le hp1.le) :=
    isIrreducible_errorPatternKernel hp0 hp1
  exact two_le_transitionHittingTime (errorPatternKernel p hp0.le hp1.le)

/-- For every $p \in (0, 1)$, $0 < \mathrm{Hit}_{\mathrm{tr}}$. -/
theorem errorPatternHittingTime_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < errorPatternHittingTime p hp0.le hp1.le :=
  lt_of_lt_of_le zero_lt_two (two_le_errorPatternHittingTime hp0 hp1)

end ErrorPatternKernel

/-! ### Coupling $2N$ Uses of $\mathrm{BEC}(\varepsilon)$ to the Error-Pattern Markov Chain -/

section ErasureCoupling

/-- Round-level erasure indicator `roundErased N u r`: round $r < N$ experiences an erasure iff
at least one of its two channel uses $2r$ or $2r+1$ is erased under
$u : \mathrm{Fin}(2N) \to \mathrm{Bool}$. -/
def roundErased (N : ℕ) (u : Fin (2 * N) → Bool) : Fin N → Bool :=
  fun r ↦ u ⟨2 * r.1, by omega⟩ || u ⟨2 * r.1 + 1, by omega⟩

/-- Extends a finite $N$-round erasure mask `b : Fin N → Bool` to `ℕ → Bool` by padding with
`false` beyond round $N$. -/
def extendRoundMask (N : ℕ) (b : Fin N → Bool) : ℕ → Bool :=
  fun r ↦ if h : r < N then b ⟨r, h⟩ else false

/-- Explicit formula for `extendRoundMask N (roundErased N u)`. -/
lemma extendRoundMask_roundErased_eq (N : ℕ) (u : Fin (2 * N) → Bool) :
    extendRoundMask N (roundErased N u) =
      fun r ↦ if h : r < N then u ⟨2 * r, by omega⟩ || u ⟨2 * r + 1, by omega⟩ else false := by
  unfold extendRoundMask roundErased; rfl

/-- Bernoulli($p$) `PMF` on `Bool` assigning mass $p$ to `true` and $1 - p$ to `false`. -/
noncomputable def bernoulliBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p)) (by
    rw [Fintype.sum_bool]
    simp [← ENNReal.ofReal_add, hp0, sub_nonneg.mpr hp1])

@[simp] lemma bernoulliBoolPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliBoolPMF p hp0 hp1 b = ENNReal.ofReal (if b then p else 1 - p) := by
  unfold bernoulliBoolPMF; rfl

private def roundErasedEquivProd (N : ℕ) :
    (Fin (2 * N) → Bool) ≃ (Fin N → Bool × Bool) where
  toFun u r := (u ⟨2 * r.1, by omega⟩, u ⟨2 * r.1 + 1, by omega⟩)
  invFun v i := if i.1 % 2 = 0 then (v ⟨i.1 / 2, by omega⟩).1 else (v ⟨i.1 / 2, by omega⟩).2
  left_inv u := by
    ext i
    dsimp only
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceIte]
      exact congrArg u (Fin.ext (by dsimp only; omega))
    · simp only [h, ↓reduceIte]
      exact congrArg u (Fin.ext (by dsimp only; omega))
  right_inv v := by
    ext r
    · simp only [Nat.mul_mod_right, ↓reduceIte]
      exact congrArg (fun k ↦ (v k).1) (Fin.ext (by dsimp only; omega))
    · have hmod : (2 * r.1 + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      exact congrArg (fun k ↦ (v k).2) (Fin.ext (by dsimp only; omega))

/-- Pushing forward $2N$ i.i.d.\ $\mathrm{Bernoulli}(\varepsilon)$ channel erasures along
`roundErased N` yields $N$ i.i.d.\ $\mathrm{Bernoulli}(1 - (1 - \varepsilon)^2)$ round erasures. -/
theorem map_roundErased_becNoisePMF (N : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (becNoisePMF (2 * N) ε hε0 hε1).map (roundErased N) =
      PMF.pi fun _ : Fin N ↦
        bernoulliBoolPMF (twoUseErasureProb ε)
          (twoUseErasureProb_nonneg hε0 hε1) (twoUseErasureProb_le_one ε) := by
  let eqv := roundErasedEquivProd N
  ext b
  rw [PMF.map_apply, tsum_eq_sum (fun x hx ↦ absurd (Finset.mem_univ x) hx),
    ← eqv.symm.sum_comp, PMF.pi_apply]
  have hprod_pair : ∀ (k : ℕ) (g : Fin (2 * k) → ℝ≥0∞),
      ∏ i : Fin (2 * k), g i =
        ∏ r : Fin k, g ⟨2 * r.1, by omega⟩ * g ⟨2 * r.1 + 1, by omega⟩ := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      let g' : Fin ((2 * k + 1) + 1) → ℝ≥0∞ := fun i ↦ g ⟨i.1, by omega⟩
      have hgg' : ∏ i : Fin (2 * (k + 1)), g i = ∏ i : Fin ((2 * k + 1) + 1), g' i :=
        Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
      have hih : ∏ i : Fin (2 * k), g' i.castSucc.castSucc =
          ∏ r : Fin k, g ⟨2 * r.1, by omega⟩ * g ⟨2 * r.1 + 1, by omega⟩ :=
        ih (fun i ↦ g' i.castSucc.castSucc)
      rw [hgg', Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
        hih, mul_assoc]
      rfl
  have hterm : ∀ v : Fin N → Bool × Bool,
      (if b = roundErased N (eqv.symm v) then becNoisePMF (2 * N) ε hε0 hε1 (eqv.symm v) else 0) =
        ∏ r : Fin N,
          if b r = ((v r).1 || (v r).2) then
            ENNReal.ofReal (if (v r).1 then ε else 1 - ε) *
              ENNReal.ofReal (if (v r).2 then ε else 1 - ε)
          else 0 := fun v ↦ by
    have hre : roundErased N (eqv.symm v) = fun r ↦ (v r).1 || (v r).2 := by
      ext r
      have h1 : eqv (eqv.symm v) r = v r := congr_fun (eqv.apply_symm_apply v) r
      exact congrArg (fun p : Bool × Bool ↦ p.1 || p.2) h1
    rw [hre]
    by_cases hb : b = fun r ↦ (v r).1 || (v r).2
    · rw [ite_eq_left hb, becNoisePMF_apply, hprod_pair]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hbr : b r = ((v r).1 || (v r).2) := congr_fun hb r
      rw [ite_eq_left hbr]
      have h1 : eqv.symm v ⟨2 * r.1, by omega⟩ = (v r).1 :=
        congrArg Prod.fst (congr_fun (eqv.apply_symm_apply v) r)
      have h2 : eqv.symm v ⟨2 * r.1 + 1, by omega⟩ = (v r).2 :=
        congrArg Prod.snd (congr_fun (eqv.apply_symm_apply v) r)
      change ENNReal.ofReal (if eqv.symm v ⟨2 * r.1, by omega⟩ then ε else 1 - ε) *
          ENNReal.ofReal (if eqv.symm v ⟨2 * r.1 + 1, by omega⟩ then ε else 1 - ε) = _
      rw [h1, h2]
    · rw [ite_eq_right hb]
      have hex : ∃ r : Fin N, b r ≠ ((v r).1 || (v r).2) := by
        by_contra hall
        push Not at hall
        exact hb (funext hall)
      obtain ⟨r₀, hr₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right hr₀)).symm
  have hsum_eq1 :
      (∑ i : Fin N → Bool × Bool,
        @ite _ (b = roundErased N (eqv.symm i)) (Classical.propDecidable _)
          (becNoisePMF (2 * N) ε hε0 hε1 (eqv.symm i)) 0) =
      ∑ v : Fin N → Bool × Bool,
        ∏ r : Fin N,
          if b r = ((v r).1 || (v r).2) then
            ENNReal.ofReal (if (v r).1 then ε else 1 - ε) *
              ENNReal.ofReal (if (v r).2 then ε else 1 - ε)
          else 0 :=
    Finset.sum_congr rfl fun v _ ↦ by
      refine Eq.trans ?_ (hterm v)
      congr 1
  refine hsum_eq1.trans ((Fintype.prod_sum fun (r : Fin N) (ab : Bool × Bool) ↦
    if b r = (ab.1 || ab.2) then
      ENNReal.ofReal (if ab.1 then ε else 1 - ε) *
        ENNReal.ofReal (if ab.2 then ε else 1 - ε)
    else 0).symm.trans ?_)
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    bernoulliBoolPMF_apply]
  cases b r
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true,
      add_zero, zero_add, twoUseErasureProb_def]
    rw [← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_true, reduceCtorEq,
      add_zero, twoUseErasureProb_def]
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-- Finite-horizon trajectory of collapsed Markov states $Z_1, \dots, Z_{N+1}$ generated by
running the four-symbol erasure-channel simulation protocol under round-erasure mask
`b : Fin N → Bool`. -/
def simStateClassSeq {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (N : ℕ) (b : Fin N → Bool) :
    Fin (N + 1) → StateClass :=
  fun i ↦ roundStateClass π xA xB (extendRoundMask N b) (i.1 + 1)

private lemma roundStateClass_extendRoundMask_castSucc {X_A X_B : Type*} {n₀ : ℕ}
    (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) (N : ℕ) (b : Fin N → Bool)
    (b_last : Bool) (i : Fin (N + 1)) :
    roundStateClass π xA xB (extendRoundMask (N + 1) (Fin.snoc b b_last)) (i.1 + 1) =
      roundStateClass π xA xB (extendRoundMask N b) (i.1 + 1) := by
  induction hk : i.1 generalizing i with
  | zero => simp
  | succ k ih =>
    have hkN : k < N := by omega
    have hprev := ih ⟨k, by omega⟩ rfl
    rw [roundStateClass_succ π xA xB (extendRoundMask (N + 1) (Fin.snoc b b_last)) (by omega),
      roundStateClass_succ π xA xB (extendRoundMask N b) (by omega), hprev]
    have hmask : extendRoundMask (N + 1) (Fin.snoc b b_last) ((k + 1) - 1) =
        extendRoundMask N b ((k + 1) - 1) := by
      simp [extendRoundMask, hkN, show k < N + 1 by omega, Fin.snoc]
    rw [hmask]

private def stepStateClass : StateClass → Bool → StateClass
  | .s1, false => .s1
  | .s1, true => .s2
  | .s2, _ => .s3
  | .s3, false => .s1
  | .s3, true => .s2

private lemma map_simStateClassSeq_pi (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {X_A X_B : Type*} {n₀ : ℕ} (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B)
    (N : ℕ) (w : Fin (N + 1) → StateClass) :
    ((PMF.pi fun _ : Fin N ↦ bernoulliBoolPMF p hp0 hp1).map
        (simStateClassSeq π xA xB N)) w =
      (if w 0 = .s1 then 1 else 0) *
        ∏ r : Fin N, errorPatternKernel p hp0 hp1 (w r.castSucc) {w r.succ} := by
  induction N with
  | zero =>
    rw [PMF.map_apply, tsum_eq_sum (fun x hx ↦ absurd (Finset.mem_univ x) hx),
      Fin.prod_univ_zero, mul_one]
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim f Fin.elim0
    rw [huniv, Finset.sum_singleton]
    have hpi0 : PMF.pi (fun _ : Fin 0 ↦ bernoulliBoolPMF p hp0 hp1) Fin.elim0 = 1 := by
      simp [PMF.pi_apply]
    rw [hpi0]
    have hw0 : simStateClassSeq π xA xB 0 Fin.elim0 = fun _ ↦ .s1 := by
      ext i; fin_cases i; simp [simStateClassSeq]
    rw [hw0]
    by_cases h : w 0 = .s1
    · have hw : w = fun _ ↦ .s1 := by
        ext i; fin_cases i; exact h
      simp [hw]
    · have hw : w ≠ fun _ ↦ .s1 := fun heq ↦ h (congr_fun heq 0)
      simp [h, hw]
  | succ N ih =>
    set q := bernoulliBoolPMF p hp0 hp1
    let eqv : (Fin N → Bool) × Bool ≃ (Fin (N + 1) → Bool) :=
      { toFun := fun xb ↦ Fin.snoc xb.1 xb.2
        invFun := fun f ↦ (Fin.init f, f (Fin.last N))
        left_inv := fun ⟨b, bl⟩ ↦ by
          ext i
          · simp [Fin.init, Fin.snoc]
          · simp [Fin.snoc]
        right_inv := fun f ↦ Fin.snoc_init_self f }
    rw [PMF.map_apply, tsum_eq_sum (fun x hx ↦ absurd (Finset.mem_univ x) hx),
      ← eqv.sum_comp, Fintype.sum_prod_type]
    have hsplit_pi : ∀ (b : Fin N → Bool) (bl : Bool),
        PMF.pi (fun _ : Fin (N + 1) ↦ q) (eqv (b, bl)) =
          PMF.pi (fun _ : Fin N ↦ q) b * q bl := fun b bl ↦ by
      simp [PMF.pi_apply, eqv, Fin.prod_univ_castSucc, Fin.snoc]
    have hsplit_seq : ∀ (b : Fin N → Bool) (bl : Bool),
        (w = simStateClassSeq π xA xB (N + 1) (eqv (b, bl))) ↔
          (Fin.init w = simStateClassSeq π xA xB N b ∧
            w (Fin.last (N + 1)) =
              stepStateClass ((simStateClassSeq π xA xB N b) (Fin.last N)) bl) :=
      fun b bl ↦ by
        have hinit_eq : Fin.init (simStateClassSeq π xA xB (N + 1) (eqv (b, bl))) =
            simStateClassSeq π xA xB N b := by
          ext i
          exact roundStateClass_extendRoundMask_castSucc π xA xB N b bl i
        have hlast_eq : simStateClassSeq π xA xB (N + 1) (eqv (b, bl)) (Fin.last (N + 1)) =
            stepStateClass ((simStateClassSeq π xA xB N b) (Fin.last N)) bl := by
          change roundStateClass π xA xB (extendRoundMask (N + 1) (Fin.snoc b bl)) ((N + 1) + 1) = _
          rw [roundStateClass_succ π xA xB (extendRoundMask (N + 1) (Fin.snoc b bl)) (by omega)]
          have hprev :
              roundStateClass π xA xB (extendRoundMask (N + 1) (Fin.snoc b bl)) (N + 1) =
                (simStateClassSeq π xA xB N b) (Fin.last N) :=
            roundStateClass_extendRoundMask_castSucc π xA xB N b bl (Fin.last N)
          have hmask : extendRoundMask (N + 1) (Fin.snoc b bl) ((N + 1) - 1) = bl := by
            simp [extendRoundMask, Fin.snoc]
          rw [hprev, hmask]
          rfl
        constructor
        · intro hw
          exact ⟨hw ▸ hinit_eq, hw ▸ hlast_eq⟩
        · rintro ⟨h1, h2⟩
          ext i
          refine Fin.lastCases ?_ ?_ i
          · exact h2.trans hlast_eq.symm
          · intro j
            exact (congr_fun h1 j).trans (congr_fun hinit_eq j).symm
    have hkernel_sum : ∀ s : StateClass,
        (∑ bl : Bool, if w (Fin.last (N + 1)) = stepStateClass s bl then q bl else 0) =
          errorPatternKernel p hp0 hp1 s {w (Fin.last (N + 1))} := fun s ↦ by
      rw [Fintype.sum_bool]
      cases s <;> cases w (Fin.last (N + 1)) <;>
        simp [stepStateClass, q, bernoulliBoolPMF_apply, ← ENNReal.ofReal_add, hp0,
          sub_nonneg.mpr hp1]
    have hinner : ∀ b : Fin N → Bool,
        (∑ bl : Bool,
          if w = simStateClassSeq π xA xB (N + 1) (eqv (b, bl)) then
            PMF.pi (fun _ : Fin (N + 1) ↦ q) (eqv (b, bl))
          else 0) =
          (if Fin.init w = simStateClassSeq π xA xB N b then
            PMF.pi (fun _ : Fin N ↦ q) b else 0) *
            errorPatternKernel p hp0 hp1 (w (Fin.last N).castSucc) {w (Fin.last (N + 1))} :=
      fun b ↦ by
        by_cases hinit : Fin.init w = simStateClassSeq π xA xB N b
        · have hlast_w : w (Fin.last N).castSucc = (simStateClassSeq π xA xB N b) (Fin.last N) :=
            congr_fun hinit (Fin.last N)
          rw [ite_eq_left hinit, hlast_w, ← hkernel_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun bl _ ↦ ?_
          rw [hsplit_pi]
          by_cases h2 : w (Fin.last (N + 1)) =
              stepStateClass ((simStateClassSeq π xA xB N b) (Fin.last N)) bl
          · have h12 : w = simStateClassSeq π xA xB (N + 1) (eqv (b, bl)) :=
              (hsplit_seq b bl).mpr ⟨hinit, h2⟩
            rw [ite_eq_left h12, ite_eq_left h2]
          · have h12 : w ≠ simStateClassSeq π xA xB (N + 1) (eqv (b, bl)) :=
              fun hw ↦ h2 ((hsplit_seq b bl).mp hw).2
            rw [ite_eq_right h12, ite_eq_right h2, mul_zero]
        · rw [ite_eq_right hinit, zero_mul]
          refine Finset.sum_eq_zero fun bl _ ↦ ?_
          have h12 : w ≠ simStateClassSeq π xA xB (N + 1) (eqv (b, bl)) :=
            fun hw ↦ hinit ((hsplit_seq b bl).mp hw).1
          rw [ite_eq_right h12]
    have hsum_eq :
        (∑ b : Fin N → Bool, ∑ bl : Bool,
          if w = simStateClassSeq π xA xB (N + 1) (eqv (b, bl)) then
            PMF.pi (fun _ : Fin (N + 1) ↦ q) (eqv (b, bl))
          else 0) =
          ((PMF.pi fun _ : Fin N ↦ q).map (simStateClassSeq π xA xB N)) (Fin.init w) *
            errorPatternKernel p hp0 hp1 (w (Fin.last N).castSucc) {w (Fin.last (N + 1))} := by
      simp_rw [hinner, ← Finset.sum_mul, PMF.map_apply,
        tsum_eq_sum (fun x hx ↦ absurd (Finset.mem_univ x) hx)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> rfl
    refine (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_).trans
      (hsum_eq.trans ?_)
    · congr 1
    · rw [Fin.prod_univ_castSucc, ← mul_assoc, ih (Fin.init w)]
      rfl

/-- Exact finite-dimensional law equivalence: pushing forward `becNoisePMF (2 * N) ε` along
`simStateClassSeq π xA xB N ∘ roundErased N` produces the exact same `PMF` on
`Fin (N + 1) → StateClass` as the first $N + 1$ steps of the Markov chain
`markovChainLaw (Measure.dirac .s1) (errorPatternKernel (twoUseErasureProb ε))`. -/
theorem map_simStateClassSeq_becNoisePMF (N : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {X_A X_B : Type*} {n₀ : ℕ} (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B)
    (w : Fin (N + 1) → StateClass) :
    ((becNoisePMF (2 * N) ε hε0 hε1).map
        (fun u ↦ simStateClassSeq π xA xB N (roundErased N u))) w =
      ((markovChainLaw (Measure.dirac StateClass.s1)
          (errorPatternKernel (twoUseErasureProb ε)
            (twoUseErasureProb_nonneg hε0 hε1) (twoUseErasureProb_le_one ε))).map
        (fun ω (i : Fin (N + 1)) ↦ ω i.1)) {w} := by
  have hcomp :
      ((becNoisePMF (2 * N) ε hε0 hε1).map
          (fun u ↦ simStateClassSeq π xA xB N (roundErased N u))) =
        ((becNoisePMF (2 * N) ε hε0 hε1).map (roundErased N)).map
          (simStateClassSeq π xA xB N) := by
    rw [PMF.map_comp]
    rfl
  rw [hcomp, map_roundErased_becNoisePMF, map_simStateClassSeq_pi,
    TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  congr 1
  by_cases hw0 : w 0 = .s1
  · simp [hw0]
  · simp [hw0, Ne.symm hw0]

/-- Exact probability coupling for simulation transcript progress: the probability under $2N$
uses of $\mathrm{BEC}(\varepsilon)$ that $T_{N+1} < 2n_0$ equals the probability under the
error-pattern Markov chain starting at $s_1$ that $\sum_{r=0}^{N-1} g(Z_{r+1}, Z_r) < 2n_0$. -/
theorem becNoisePMF_real_sumTranscriptLengths_lt_eq (N n₀ : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {X_A X_B : Type*} (π : AlternatingProtocol X_A X_B n₀) (xA : X_A) (xB : X_B) :
    (becNoisePMF (2 * N) ε hε0 hε1).toMeasure.real
        {u : Fin (2 * N) → Bool |
          sumTranscriptLengths π xA xB (extendRoundMask N (roundErased N u)) (N + 1) < 2 * n₀} =
      (markovChainLaw (Measure.dirac StateClass.s1)
          (errorPatternKernel (twoUseErasureProb ε)
            (twoUseErasureProb_nonneg hε0 hε1) (twoUseErasureProb_le_one ε))).real
        {ω : ℕ → StateClass |
          (∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) < 2 * (n₀ : ℝ)} := by
  let p := twoUseErasureProb ε
  let hp0 := twoUseErasureProb_nonneg hε0 hε1
  let hp1 := twoUseErasureProb_le_one ε
  let κ := errorPatternKernel p hp0 hp1
  let P := markovChainLaw (Measure.dirac StateClass.s1) κ
  let proj : (ℕ → StateClass) → (Fin (N + 1) → StateClass) := fun ω i ↦ ω i.1
  let A : Set (Fin (N + 1) → StateClass) :=
    {w | (Finset.range N).attach.sum (fun r ↦
      edgeReward (w ⟨r.1 + 1, by have := Finset.mem_range.mp r.2; omega⟩,
        w ⟨r.1, by have := Finset.mem_range.mp r.2; omega⟩)) < 2 * (n₀ : ℝ)}
  have hA_meas : MeasurableSet A := (Set.to_countable A).measurableSet
  have hproj_meas : Measurable proj :=
    Measurable.of_eval fun (i : Fin (N + 1)) ↦ measurable_pi_apply i.1
  have hpre_u :
      {u : Fin (2 * N) → Bool |
        sumTranscriptLengths π xA xB (extendRoundMask N (roundErased N u)) (N + 1) < 2 * n₀} =
        (fun u ↦ simStateClassSeq π xA xB N (roundErased N u)) ⁻¹' A := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A]
    have hattach :
        (Finset.range N).attach.sum (fun r ↦
          edgeReward (simStateClassSeq π xA xB N (roundErased N u)
              ⟨r.1 + 1, by have := Finset.mem_range.mp r.2; omega⟩,
            simStateClassSeq π xA xB N (roundErased N u)
              ⟨r.1, by have := Finset.mem_range.mp r.2; omega⟩)) =
          ∑ r ∈ Finset.range N,
            edgeReward (roundStateClass π xA xB (extendRoundMask N (roundErased N u)) (r + 2),
              roundStateClass π xA xB (extendRoundMask N (roundErased N u)) (r + 1)) :=
      Finset.sum_attach (Finset.range N) (fun r ↦
        edgeReward (roundStateClass π xA xB (extendRoundMask N (roundErased N u)) (r + 2),
          roundStateClass π xA xB (extendRoundMask N (roundErased N u)) (r + 1)))
    have hlen :
        ((sumTranscriptLengths π xA xB (extendRoundMask N (roundErased N u)) (N + 1) : ℕ) : ℝ) =
          ∑ r ∈ Finset.range N,
            edgeReward (roundStateClass π xA xB (extendRoundMask N (roundErased N u)) (r + 2),
              roundStateClass π xA xB (extendRoundMask N (roundErased N u)) (r + 1)) :=
      sumTranscriptLengths_eq_sum_edgeReward π xA xB (extendRoundMask N (roundErased N u)) N
    rw [hattach, ← hlen]
    exact_mod_cast Iff.rfl
  have hpre_ω :
      {ω : ℕ → StateClass |
        (∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r)) < 2 * (n₀ : ℝ)} =
        proj ⁻¹' A := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A]
    have hattach :
        (Finset.range N).attach.sum (fun r ↦
          edgeReward (proj ω ⟨r.1 + 1, by have := Finset.mem_range.mp r.2; omega⟩,
            proj ω ⟨r.1, by have := Finset.mem_range.mp r.2; omega⟩)) =
          ∑ r ∈ Finset.range N, edgeReward (ω (r + 1), ω r) :=
      Finset.sum_attach (Finset.range N) (fun r ↦ edgeReward (ω (r + 1), ω r))
    rw [hattach]
  have hmap_eq :
      (becNoisePMF (2 * N) ε hε0 hε1).toMeasure.map
          (fun u ↦ simStateClassSeq π xA xB N (roundErased N u)) =
        P.map proj := by
    rw [PMF.toMeasure_map (fun u ↦ simStateClassSeq π xA xB N (roundErased N u))
      (becNoisePMF (2 * N) ε hε0 hε1) (measurable_of_countable _)]
    refine Measure.ext_of_singleton fun w ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton w)]
    exact map_simStateClassSeq_becNoisePMF N ε hε0 hε1 π xA xB w
  rw [hpre_u, hpre_ω, Measure.real, Measure.real,
    ← Measure.map_apply (measurable_of_countable _) hA_meas,
    ← Measure.map_apply hproj_meas hA_meas, hmap_eq]

end ErasureCoupling

end Papers.arxiv_2401_15355

end
