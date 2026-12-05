module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ath. Kehagias, G. Gkyzis, A. Karakoulakis,
   A. Kyprianidis, "A Game Theoretic Analysis of the Three-Gambler Ruin Game", arXiv:2406.07878
   (v1), https://arxiv.org/abs/2406.07878v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07878.Game
public import Papers.arxiv_2406_07878.DiscountedGame

/-!
# Penalty Variant $\Gamma_3'(\mathbf{p}, K, \gamma)$ and Trigger Strategies

Formalization of Section 4.4 ("Nonstationary Equilibria") of
*A Game Theoretic Analysis of the Three-Gambler Ruin Game* under standard Lean axioms:

1. **Ruin-penalty discounted variant $\Gamma_3'(\mathbf{p}, K, \gamma)$**:
   `eliminationTime`, `winTime`, `penaltyStepPayoff`, and `penaltyHistoryPayoff`, matching the
   discounted game $\widetilde{\Gamma}_3(\mathbf{p}, K, \gamma)$ with winning payoff $+\gamma^{t^*}$
   together with a one-time elimination cost $-1$ giving payoff $-\gamma^{t'}$ when player $n$'s
   capital first reaches $0$ at step $t'$.
2. **History-dependent trigger strategy profile**:
   `isDefectionStep`, `hasAlliedDefected`, and `triggerStrategyProfile`, formalizing the alliance
   between $P_1$ and $P_2$ against $P_3$ together with permanent retaliation ($P_1$ selects $P_2$
   in all subsequent rounds once a $(P_1, P_2)$ match occurs from an interior state, regardless of
   which player wins that round), its admissibility (`StrategyProfile`), zero false triggers along
   the allied path, permanent post-defection retaliation, and determinism for pure $P_3$ strategies.

## References
* Ath. Kehagias, G. Gkyzis, A. Karakoulakis, A. Kyprianidis,
  *A Game Theoretic Analysis of the Three-Gambler Ruin Game* (`arXiv:2406.07878v1`),
  Section 4.4.
-/

public section

namespace Papers.arxiv_2406_07878

/-! ### Ruin-Penalty Discounted Game $\Gamma_3'(\mathbf{p}, K, \gamma)$ -/

/-- Full sequence of visited states $[\mathbf{s}(0), \mathbf{s}(1), \dots, \mathbf{s}(t)]$
along a history $\mathbf{h}$. -/
@[expose] def History.stateSeq {K : ℕ} (h : History K) : List (State K) :=
  h.init :: h.steps

lemma History.stateSeq_def {K : ℕ} (h : History K) :
    h.stateSeq = h.init :: h.steps :=
  rfl

/-- First round $t'$ along history $\mathbf{h}$ at which player $n$'s capital reaches $0$, or
`none` if player $n$ has not been eliminated along $\mathbf{h}$. -/
@[expose] def eliminationTime {K : ℕ} (n : Fin 3) (h : History K) : Option ℕ :=
  h.stateSeq.findIdx? fun s ↦ cap s n == 0

lemma eliminationTime_def {K : ℕ} (n : Fin 3) (h : History K) :
    eliminationTime n h = h.stateSeq.findIdx? fun s ↦ cap s n == 0 :=
  rfl

/-- First round $t^*$ along history $\mathbf{h}$ at which player $n$ wins the game
($\mathbf{s}(t^*) = \mathrm{terminalState}_n$), or `none` if player $n$ has not won along
$\mathbf{h}$. -/
@[expose] def winTime {K : ℕ} (n : Fin 3) (h : History K) : Option ℕ :=
  h.stateSeq.findIdx? fun s ↦ decide (s = terminalState K n)

lemma winTime_def {K : ℕ} (n : Fin 3) (h : History K) :
    winTime n h = h.stateSeq.findIdx? fun s ↦ decide (s = terminalState K n) :=
  rfl

/-- Discounted total history payoff in $\Gamma_3'(\mathbf{p}, K, \gamma)$: $+\gamma^{t^*}$ if
player $n$ first wins at step $t^*$, $-\gamma^{t'}$ if player $n$ first loses all capital at
step $t'$ (before winning), and $0$ if neither event has occurred along $\mathbf{h}$. -/
@[expose] def penaltyHistoryPayoff {K : ℕ} (γ : ℝ) (n : Fin 3) (h : History K) : ℝ :=
  match eliminationTime n h, winTime n h with
  | some t', none => -(γ ^ t')
  | none, some t => γ ^ t
  | some t', some t => if t' ≤ t then -(γ ^ t') else γ ^ t
  | none, none => 0

lemma penaltyHistoryPayoff_def {K : ℕ} (γ : ℝ) (n : Fin 3) (h : History K) :
    penaltyHistoryPayoff γ n h =
      match eliminationTime n h, winTime n h with
      | some t', none => -(γ ^ t')
      | none, some t => γ ^ t
      | some t', some t => if t' ≤ t then -(γ ^ t') else γ ^ t
      | none, none => 0 :=
  rfl

@[simp]
lemma penaltyHistoryPayoff_of_none {K : ℕ} (γ : ℝ) (n : Fin 3) {h : History K}
    (he : eliminationTime n h = none) (hw : winTime n h = none) :
    penaltyHistoryPayoff γ n h = 0 := by
  rw [penaltyHistoryPayoff_def, he, hw]

@[simp]
lemma penaltyHistoryPayoff_of_eliminated {K : ℕ} (γ : ℝ) (n : Fin 3) {h : History K} {t' : ℕ}
    (he : eliminationTime n h = some t') (hw : winTime n h = none) :
    penaltyHistoryPayoff γ n h = -(γ ^ t') := by
  rw [penaltyHistoryPayoff_def, he, hw]

@[simp]
lemma penaltyHistoryPayoff_of_won {K : ℕ} (γ : ℝ) (n : Fin 3) {h : History K} {t : ℕ}
    (he : eliminationTime n h = none) (hw : winTime n h = some t) :
    penaltyHistoryPayoff γ n h = γ ^ t := by
  rw [penaltyHistoryPayoff_def, he, hw]

/-- For $\gamma \in [0, 1]$, the history payoff in $\Gamma_3'(\mathbf{p}, K, \gamma)$ lies in
$[-1, 1]$. -/
theorem penaltyHistoryPayoff_mem_Icc {K : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (n : Fin 3) (h : History K) :
    penaltyHistoryPayoff γ n h ∈ Set.Icc (-1) 1 := by
  rw [penaltyHistoryPayoff_def]
  cases eliminationTime n h with
  | none =>
    cases winTime n h with
    | none => constructor <;> norm_num
    | some t =>
      exact ⟨by linarith [pow_nonneg hγ₀ t], pow_le_one₀ hγ₀ hγ₁⟩
  | some t' =>
    cases winTime n h with
    | none =>
      exact ⟨neg_le_neg (pow_le_one₀ hγ₀ hγ₁), by linarith [pow_nonneg hγ₀ t']⟩
    | some t =>
      dsimp only
      split_ifs
      · exact ⟨neg_le_neg (pow_le_one₀ hγ₀ hγ₁), by linarith [pow_nonneg hγ₀ t']⟩
      · exact ⟨by linarith [pow_nonneg hγ₀ t], pow_le_one₀ hγ₀ hγ₁⟩

/-- For $\gamma \in (0, 1)$, losing all capital at a later round $t_2 > t_1$ strictly improves the
elimination payoff ($-\gamma^{t_1} < -\gamma^{t_2}$). -/
theorem later_elimination_payoff_gt {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {t₁ t₂ : ℕ}
    (ht : t₁ < t₂) :
    -(γ ^ t₁) < -(γ ^ t₂) :=
  neg_lt_neg (pow_lt_pow_right_of_lt_one₀ hγ₀ hγ₁ ht)

/-- One-time step payoff in $\Gamma_3'(\mathbf{p}, K, \gamma)$ on a state transition
$(\mathbf{s}, \mathbf{s}')$: $+1$ upon first reaching $\mathrm{terminalState}_n$, $-1$ upon first
losing all capital ($s_n > 0$ and $s'_n = 0$), and $0$ otherwise. -/
@[expose] def penaltyStepPayoff {K : ℕ} (n : Fin 3) (s s' : State K) : ℝ :=
  if s ≠ terminalState K n ∧ s' = terminalState K n then 1
  else if 0 < cap s n ∧ cap s' n = 0 then -1
  else 0

lemma penaltyStepPayoff_def {K : ℕ} (n : Fin 3) (s s' : State K) :
    penaltyStepPayoff n s s' =
      if s ≠ terminalState K n ∧ s' = terminalState K n then 1
      else if 0 < cap s n ∧ cap s' n = 0 then -1
      else 0 :=
  rfl

/-! ### Nonstationary Trigger Strategy Profile (Section 4.4) -/

/-- Decidable check whether a consecutive transition $(\mathbf{s}, \mathbf{s}')$ from an interior
state is a $(P_1, P_2)$ match (either $(+1, -1, 0)$ or $(-1, +1, 0)$), which detects defection by
$P_2$ against $P_1$ on the allied path regardless of which player wins the match. -/
@[expose] def isDefectionStep {K : ℕ} (s s' : State K) : Bool :=
  decide (IsInterior s ∧
    ((cap s' 0 = cap s 0 + 1 ∧ cap s' 1 + 1 = cap s 1) ∨
     (cap s' 0 + 1 = cap s 0 ∧ cap s' 1 = cap s 1 + 1)))

lemma isDefectionStep_eq_true_iff {K : ℕ} (s s' : State K) :
    isDefectionStep s s' = true ↔
      IsInterior s ∧
        ((cap s' 0 = cap s 0 + 1 ∧ cap s' 1 + 1 = cap s 1) ∨
         (cap s' 0 + 1 = cap s 0 ∧ cap s' 1 = cap s 1 + 1)) := by
  simp [isDefectionStep]

/-- Auxiliary recursive scan checking whether any consecutive transition in a state sequence is a
defection step (a $(P_1, P_2)$ match from an interior state). -/
@[expose] def hasDefectionInSeq {K : ℕ} : List (State K) → Bool
  | [] => false
  | [_] => false
  | s :: s' :: rest => isDefectionStep s s' || hasDefectionInSeq (s' :: rest)

/-- Predicate indicating whether a defection step has occurred along history $\mathbf{h}$. -/
@[expose] def hasAlliedDefected {K : ℕ} (h : History K) : Bool :=
  hasDefectionInSeq h.stateSeq

lemma hasAlliedDefected_def {K : ℕ} (h : History K) :
    hasAlliedDefected h = hasDefectionInSeq h.stateSeq :=
  rfl

@[simp]
lemma hasAlliedDefected_nil {K : ℕ} (s₀ : State K) :
    hasAlliedDefected (⟨s₀, []⟩ : History K) = false :=
  rfl

/-- Action probability assigned by the trigger strategy on interior states. -/
noncomputable def triggerInteriorProb {K : ℕ}
    (x₃ : {s : State K // IsInterior s} → ℝ) (si : {s : State K // IsInterior s})
    (trig : Bool) (n m : Fin 3) : ℝ :=
  if n.1 = 0 then
    if m.1 = 1 then (if trig then 1 else 0)
    else if m.1 = 2 then (if trig then 0 else 1)
    else 0
  else if n.1 = 1 then
    if m.1 = 0 then (if trig then 1 else 0)
    else if m.1 = 2 then (if trig then 0 else 1)
    else 0
  else if m.1 = 0 then x₃ si
  else if m.1 = 1 then 1 - x₃ si
  else 0

private lemma triggerInteriorProb_zero_zero {K : ℕ} (x₃ : {s : State K // IsInterior s} → ℝ)
    (si : {s : State K // IsInterior s}) (trig : Bool) :
    triggerInteriorProb x₃ si trig 0 0 = 0 := rfl

private lemma triggerInteriorProb_zero_one {K : ℕ} (x₃ : {s : State K // IsInterior s} → ℝ)
    (si : {s : State K // IsInterior s}) (trig : Bool) :
    triggerInteriorProb x₃ si trig 0 1 = if trig then 1 else 0 := rfl

private lemma triggerInteriorProb_zero_two {K : ℕ} (x₃ : {s : State K // IsInterior s} → ℝ)
    (si : {s : State K // IsInterior s}) (trig : Bool) :
    triggerInteriorProb x₃ si trig 0 2 = if trig then 0 else 1 := rfl

private lemma triggerInteriorProb_one_zero {K : ℕ} (x₃ : {s : State K // IsInterior s} → ℝ)
    (si : {s : State K // IsInterior s}) (trig : Bool) :
    triggerInteriorProb x₃ si trig 1 0 = if trig then 1 else 0 := rfl

private lemma triggerInteriorProb_one_one {K : ℕ} (x₃ : {s : State K // IsInterior s} → ℝ)
    (si : {s : State K // IsInterior s}) (trig : Bool) :
    triggerInteriorProb x₃ si trig 1 1 = 0 := rfl

private lemma triggerInteriorProb_one_two {K : ℕ} (x₃ : {s : State K // IsInterior s} → ℝ)
    (si : {s : State K // IsInterior s}) (trig : Bool) :
    triggerInteriorProb x₃ si trig 1 2 = if trig then 0 else 1 := rfl

private lemma triggerInteriorProb_two_zero {K : ℕ} (x₃ : {s : State K // IsInterior s} → ℝ)
    (si : {s : State K // IsInterior s}) (trig : Bool) :
    triggerInteriorProb x₃ si trig 2 0 = x₃ si := rfl

private lemma triggerInteriorProb_two_one {K : ℕ} (x₃ : {s : State K // IsInterior s} → ℝ)
    (si : {s : State K // IsInterior s}) (trig : Bool) :
    triggerInteriorProb x₃ si trig 2 1 = 1 - x₃ si := rfl

private lemma triggerInteriorProb_two_two {K : ℕ} (x₃ : {s : State K // IsInterior s} → ℝ)
    (si : {s : State K // IsInterior s}) (trig : Bool) :
    triggerInteriorProb x₃ si trig 2 2 = 0 := rfl

/-- History-dependent trigger strategy profile in Section 4.4: at interior states, $P_1$ selects
$P_3$ ($x_1 = 0$) as long as `hasAlliedDefected h = false` and permanently retaliates by
selecting $P_2$ ($x_1 = 1$) once `hasAlliedDefected h = true`; $P_2$ selects $P_3$ ($x_2 = 1$)
on the allied path and $P_1$ ($x_2 = 0$) after defection; $P_3$ follows $x_3$; and on two-player
boundary states each active player selects the sole surviving opponent with probability $1$. -/
@[expose] noncomputable def triggerStrategyProfile (K : ℕ) (x₃ : {s : State K // IsInterior s} → ℝ)
    (hx₃ : ∀ s, x₃ s ∈ Set.Icc 0 1) : StrategyProfile K :=
  { prob := fun n h m ↦
      if h.lastState ∈ terminalSet K ∨ cap h.lastState n = 0 then 0
      else if hs : IsInterior h.lastState then
        triggerInteriorProb x₃ ⟨h.lastState, hs⟩ (hasAlliedDefected h) n m
      else
        if m ≠ n ∧ 0 < cap h.lastState m then 1 else 0
    nonneg := by
      intro n h m
      by_cases h1 : h.lastState ∈ terminalSet K ∨ cap h.lastState n = 0
      · simp only [h1, ↓reduceIte, le_rfl]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : IsInterior h.lastState
        · simp only [h2, ↓reduceDIte]
          have h0 := (hx₃ ⟨h.lastState, h2⟩).1
          have h1' := (hx₃ ⟨h.lastState, h2⟩).2
          fin_cases n <;> fin_cases m <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              triggerInteriorProb_zero_zero, triggerInteriorProb_zero_one,
              triggerInteriorProb_zero_two, triggerInteriorProb_one_zero,
              triggerInteriorProb_one_one, triggerInteriorProb_one_two,
              triggerInteriorProb_two_zero, triggerInteriorProb_two_one,
              triggerInteriorProb_two_two] <;>
            (try split_ifs) <;> first | (norm_num; done) | exact h0 | exact sub_nonneg.mpr h1'
        · simp only [h2, ↓reduceDIte]
          by_cases h3 : m ≠ n ∧ 0 < cap h.lastState m
          · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h3 hn)]; exact zero_le_one
          · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h3)]
    self_zero := by
      intro n h
      by_cases h1 : h.lastState ∈ terminalSet K ∨ cap h.lastState n = 0
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : IsInterior h.lastState
        · simp only [h2, ↓reduceDIte]
          fin_cases n <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              triggerInteriorProb_zero_zero, triggerInteriorProb_one_one,
              triggerInteriorProb_two_two]
        · simp only [h2, ↓reduceDIte, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    zero_cap_zero := by
      intro n h m hm
      by_cases h1 : h.lastState ∈ terminalSet K ∨ cap h.lastState n = 0
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : IsInterior h.lastState
        · simp only [h2, ↓reduceDIte]
          rw [isInterior_iff_forall_cap_pos] at h2
          have := h2 m
          omega
        · simp only [h2, ↓reduceDIte, hm, lt_self_iff_false, and_false, ↓reduceIte]
    sum_or_zero := by
      intro n h
      by_cases hact : h.lastState ∉ terminalSet K ∧ 0 < cap h.lastState n
      · have h1 : ¬ (h.lastState ∈ terminalSet K ∨ cap h.lastState n = 0) := by
          rintro (ht | hz)
          · exact hact.1 ht
          · omega
        have hsum1 : (∑ m : Fin 3, (if h.lastState ∈ terminalSet K ∨ cap h.lastState n = 0 then 0
            else if hs : IsInterior h.lastState then
              triggerInteriorProb x₃ ⟨h.lastState, hs⟩ (hasAlliedDefected h) n m
            else if m ≠ n ∧ 0 < cap h.lastState m then 1 else 0)) = 1 := by
          simp only [h1, ↓reduceIte]
          by_cases h2 : IsInterior h.lastState
          · simp only [h2, ↓reduceDIte]
            fin_cases n <;>
              simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
                triggerInteriorProb_zero_zero, triggerInteriorProb_zero_one,
                triggerInteriorProb_zero_two, triggerInteriorProb_one_zero,
                triggerInteriorProb_one_one, triggerInteriorProb_one_two,
                triggerInteriorProb_two_zero, triggerInteriorProb_two_one,
                triggerInteriorProb_two_two] <;>
              (try split_ifs) <;> simp
          · simp only [h2, ↓reduceDIte]
            have hsum : h.lastState.1.1 + h.lastState.1.2.1 + h.lastState.1.2.2 = K := h.lastState.2
            rw [isInterior_def] at h2
            push Not at h2
            have ht : h.lastState ∉ terminalSet K := hact.1
            have hn : 0 < cap h.lastState n := hact.2
            fin_cases n <;> simp only [Fin.sum_univ_three, Fin.isValue, ne_eq, not_true_eq_false,
              false_and, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
              Fin.reduceEq, not_false_eq_true, true_and] at hn ⊢
            · rw [cap_zero] at hn
              by_cases h1' : h.lastState.1.2.1 = 0
              · have h2pos : 0 < h.lastState.1.2.2 := by
                  by_contra h2z
                  exact ht ((mem_terminalSet_iff_cap_eq h.lastState).mpr
                    ⟨0, by rw [cap_zero]; omega⟩)
                simp [cap_one, cap_two, h1', h2pos]
              · have h2z : h.lastState.1.2.2 = 0 := by
                  have h1p := Nat.pos_of_ne_zero h1'
                  omega
                simp [cap_one, cap_two, Nat.pos_of_ne_zero h1', h2z]
            · rw [cap_one] at hn
              by_cases h0 : h.lastState.1.1 = 0
              · have h2pos : 0 < h.lastState.1.2.2 := by
                  by_contra h2z
                  exact ht ((mem_terminalSet_iff_cap_eq h.lastState).mpr
                    ⟨1, by rw [cap_one]; omega⟩)
                simp [cap_zero, cap_two, h0, h2pos]
              · have h2z : h.lastState.1.2.2 = 0 := by
                  have h0p := Nat.pos_of_ne_zero h0
                  omega
                simp [cap_zero, cap_two, Nat.pos_of_ne_zero h0, h2z]
            · rw [cap_two] at hn
              by_cases h0 : h.lastState.1.1 = 0
              · have h1pos : 0 < h.lastState.1.2.1 := by
                  by_contra h1z
                  exact ht ((mem_terminalSet_iff_cap_eq h.lastState).mpr
                    ⟨2, by rw [cap_two]; omega⟩)
                simp [cap_zero, cap_one, h0, h1pos]
              · have h1z : h.lastState.1.2.1 = 0 := by
                  have h0p := Nat.pos_of_ne_zero h0
                  omega
                simp [cap_zero, cap_one, Nat.pos_of_ne_zero h0, h1z]
        rw [ite_eq_left_iff.mpr fun h' ↦ absurd hact h']
        exact hsum1
      · have h1 : h.lastState ∈ terminalSet K ∨ cap h.lastState n = 0 := by
          by_cases ht' : h.lastState ∈ terminalSet K
          · exact Or.inl ht'
          · exact Or.inr (by by_contra hpos; exact hact ⟨ht', Nat.pos_of_ne_zero hpos⟩)
        rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hact]
        intro m
        simp only [h1, ↓reduceIte] }

/-- On the allied path (`hasAlliedDefected h = false`) at any interior state, both $P_1$ and
$P_2$ select $P_3$ with probability $1$. -/
theorem triggerStrategyProfile_allied_targets_three {K : ℕ} (hK : 3 ≤ K)
    (x₃ : {s : State K // IsInterior s} → ℝ) (hx₃ : ∀ s, x₃ s ∈ Set.Icc 0 1)
    {h : History K} (hs : IsInterior h.lastState) (hdef : hasAlliedDefected h = false) :
    (triggerStrategyProfile K x₃ hx₃).prob 0 h 2 = 1 ∧
    (triggerStrategyProfile K x₃ hx₃).prob 1 h 2 = 1 := by
  have hnt : h.lastState ∉ terminalSet K := not_mem_terminalSet_of_isInterior hK hs
  have h0 : 0 < cap h.lastState 0 := (isInterior_iff_forall_cap_pos h.lastState).mp hs 0
  have h1 : 0 < cap h.lastState 1 := (isInterior_iff_forall_cap_pos h.lastState).mp hs 1
  have hg0 : ¬ (h.lastState ∈ terminalSet K ∨ cap h.lastState 0 = 0) := by
    rintro (ht | hz)
    · exact hnt ht
    · omega
  have hg1 : ¬ (h.lastState ∈ terminalSet K ∨ cap h.lastState 1 = 0) := by
    rintro (ht | hz)
    · exact hnt ht
    · omega
  dsimp only [triggerStrategyProfile]
  simp only [hg0, hg1, ↓reduceIte, hs, ↓reduceDIte, triggerInteriorProb_zero_two,
    triggerInteriorProb_one_two, hdef, Bool.false_eq_true]
  trivial

/-- Once defection has occurred (`hasAlliedDefected h = true`), $P_1$ permanently retaliates by
selecting $P_2$ with probability $1$ at every interior state. -/
theorem triggerStrategyProfile_retaliates {K : ℕ} (hK : 3 ≤ K)
    (x₃ : {s : State K // IsInterior s} → ℝ) (hx₃ : ∀ s, x₃ s ∈ Set.Icc 0 1)
    {h : History K} (hs : IsInterior h.lastState) (hdef : hasAlliedDefected h = true) :
    (triggerStrategyProfile K x₃ hx₃).prob 0 h 1 = 1 := by
  have hnt : h.lastState ∉ terminalSet K := not_mem_terminalSet_of_isInterior hK hs
  have h0 : 0 < cap h.lastState 0 := (isInterior_iff_forall_cap_pos h.lastState).mp hs 0
  have hg0 : ¬ (h.lastState ∈ terminalSet K ∨ cap h.lastState 0 = 0) := by
    rintro (ht | hz)
    · exact hnt ht
    · omega
  dsimp only [triggerStrategyProfile]
  simp only [hg0, ↓reduceIte, hs, ↓reduceDIte, triggerInteriorProb_zero_one, hdef]

/-- Whenever $P_3$'s action probabilities $x_3(\mathbf{s})$ lie in $\{0, 1\}$, the trigger
strategy profile is deterministic. -/
theorem isDeterministicStrategy_triggerStrategyProfile {K : ℕ}
    (x₃ : {s : State K // IsInterior s} → ℝ) (hx₃ : ∀ s, x₃ s ∈ Set.Icc 0 1)
    (hpure : ∀ s, x₃ s = 0 ∨ x₃ s = 1) :
    IsDeterministicStrategy (triggerStrategyProfile K x₃ hx₃) := by
  rw [isDeterministicStrategy_def]
  intro n h m
  dsimp only [triggerStrategyProfile]
  by_cases h1 : h.lastState ∈ terminalSet K ∨ cap h.lastState n = 0
  · simp only [h1, ↓reduceIte, true_or]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : IsInterior h.lastState
    · simp only [h2, ↓reduceDIte]
      fin_cases n <;> fin_cases m <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          triggerInteriorProb_zero_zero, triggerInteriorProb_zero_one,
          triggerInteriorProb_zero_two, triggerInteriorProb_one_zero,
          triggerInteriorProb_one_one, triggerInteriorProb_one_two,
          triggerInteriorProb_two_zero, triggerInteriorProb_two_one,
          triggerInteriorProb_two_two]
      · trivial
      · split_ifs <;> simp
      · split_ifs <;> simp
      · split_ifs <;> simp
      · trivial
      · split_ifs <;> simp
      · exact hpure ⟨h.lastState, h2⟩
      · rcases hpure ⟨h.lastState, h2⟩ with h0 | h1' <;> simp [*]
      · trivial
    · simp only [h2, ↓reduceDIte]
      split_ifs
      · right; rfl
      · left; rfl

private lemma hasDefectionInSeq_cons_append_singleton {K : ℕ} (a : State K)
    (l : List (State K)) (s' : State K) :
    hasDefectionInSeq (a :: (l ++ [s'])) =
      (hasDefectionInSeq (a :: l) || isDefectionStep (l.getLastD a) s') := by
  induction l generalizing a with
  | nil => simp [hasDefectionInSeq]
  | cons b rest ih =>
    simp only [List.cons_append, hasDefectionInSeq, List.getLastD_cons]
    rw [ih b, Bool.or_assoc]

/-- Appending one transition $\mathbf{s}'$ to a history $\mathbf{h}$ updates `hasAlliedDefected`
by logical OR with `isDefectionStep h.lastState s'`. -/
theorem hasAlliedDefected_append_singleton {K : ℕ} (h : History K) (s' : State K) :
    hasAlliedDefected ⟨h.init, h.steps ++ [s']⟩ =
      (hasAlliedDefected h || isDefectionStep h.lastState s') := by
  rw [hasAlliedDefected_def, hasAlliedDefected_def, History.stateSeq_def, History.stateSeq_def,
    History.lastState_def]
  exact hasDefectionInSeq_cons_append_singleton h.init h.steps s'

/-- Once defection has been recorded (`hasAlliedDefected h = true`), it remains recorded along
every future extension of the history. -/
theorem hasAlliedDefected_append_of_true {K : ℕ} (h : History K) (tail : List (State K))
    (hdef : hasAlliedDefected h = true) :
    hasAlliedDefected ⟨h.init, h.steps ++ tail⟩ = true := by
  induction tail generalizing h with
  | nil => simpa using hdef
  | cons s' rest ih =>
    have h1 : hasAlliedDefected ⟨h.init, h.steps ++ [s']⟩ = true := by
      rw [hasAlliedDefected_append_singleton, hdef, Bool.true_or]
    have h2 := ih ⟨h.init, h.steps ++ [s']⟩ h1
    simpa [List.append_assoc] using h2

/-- Along the allied path (`hasAlliedDefected h = false`) at an interior state, every positive-
probability single-step transition under `triggerStrategyProfile` has `isDefectionStep = false`
(no false defection triggers occur while $P_1$ and $P_2$ both target $P_3$). -/
theorem isDefectionStep_false_of_allied_stepTransition_pos (G : GameParams)
    (x₃ : {s : State G.K // IsInterior s} → ℝ) (hx₃ : ∀ s, x₃ s ∈ Set.Icc 0 1)
    {h : History G.K} (hs : IsInterior h.lastState) (hdef : hasAlliedDefected h = false)
    {s' : State G.K}
    (hpos : 0 < stepTransition G (triggerStrategyProfile G.K x₃ hx₃) h s') :
    isDefectionStep h.lastState s' = false := by
  by_contra hne
  have htrue : isDefectionStep h.lastState s' = true := Bool.eq_true_of_not_eq_false hne
  rw [isDefectionStep_eq_true_iff] at htrue
  have hnt : h.lastState ∉ terminalSet G.K := not_mem_terminalSet_of_isInterior G.hK hs
  let xAllied : StationaryProfile G.K :=
    ⟨fun _ ↦ 0, fun _ ↦ 1, x₃,
      fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨zero_le_one, le_rfl⟩, hx₃⟩
  have hprob : ∀ (i m : Fin 3),
      (triggerStrategyProfile G.K x₃ hx₃).prob i h m =
        xAllied.toStrategyProfile.prob i ⟨h.lastState, []⟩ m := by
    intro i m
    have hi_pos : 0 < cap h.lastState i := (isInterior_iff_forall_cap_pos h.lastState).mp hs i
    have hgi : ¬ (h.lastState ∈ terminalSet G.K ∨ cap h.lastState i = 0) := by
      rintro (ht | hz)
      · exact hnt ht
      · omega
    have hs' : IsInterior (⟨h.lastState, []⟩ : History G.K).lastState := by simpa using hs
    rw [xAllied.toStrategyProfile_prob_interior G.hK i ⟨h.lastState, []⟩ hs' m]
    dsimp only [triggerStrategyProfile]
    simp only [hgi, ↓reduceIte, hs, ↓reduceDIte, hdef]
    have hsub :
        (⟨h.lastState, hs⟩ : {s : State G.K // IsInterior s}) =
          ⟨(⟨h.lastState, []⟩ : History G.K).lastState, hs'⟩ :=
      Subtype.ext (History.lastState_nil h.lastState).symm
    fin_cases i <;> fin_cases m <;>
      simp [triggerInteriorProb_zero_zero, triggerInteriorProb_zero_one,
        triggerInteriorProb_zero_two, triggerInteriorProb_one_zero,
        triggerInteriorProb_one_one, triggerInteriorProb_one_two,
        triggerInteriorProb_two_zero, triggerInteriorProb_two_one,
        triggerInteriorProb_two_two, xAllied, hsub]
  have htrans :
      stepTransition G (triggerStrategyProfile G.K x₃ hx₃) h s' =
        transitionMatrix G xAllied h.lastState s' := by
    rw [transitionMatrix_apply, stepTransition_def, stepTransition_def]
    simp only [History.lastState_nil, hprob]
  rw [htrans, transitionMatrix_interior_eq G xAllied hs s'] at hpos
  have hcap3 : s'.1.2.2 = h.lastState.1.2.2 := by
    have hs1 := sum_cap_eq h.lastState
    have hs2 := sum_cap_eq s'
    have hcase := htrue.2
    rw [Fin.sum_univ_three] at hs1 hs2
    simp only [cap_zero, cap_one, cap_two] at hs1 hs2 hcase
    omega
  have h3 : 0 < h.lastState.1.2.2 := (isInterior_def h.lastState ▸ hs).2.2
  have hne3 : ∀ (a b c : ℕ) (hc : a + b + c = G.K), c ≠ h.lastState.1.2.2 →
      s' ≠ ⟨(a, b, c), hc⟩ := by
    intro a b c hc hcn heq
    have : s'.1.2.2 = c := congrArg (fun u : State G.K ↦ u.1.2.2) heq
    omega
  have hzero :
      (if s' = ⟨(h.lastState.1.1 + 1, h.lastState.1.2.1 - 1, h.lastState.1.2.2),
            by dsimp only; have := h.lastState.2; have := (isInterior_def _ ▸ hs).2.1; omega⟩ then
          (xAllied.x₁ ⟨h.lastState, hs⟩ + (1 - xAllied.x₂ ⟨h.lastState, hs⟩)) / 3 * G.p₁
        else 0) +
      (if s' = ⟨(h.lastState.1.1 - 1, h.lastState.1.2.1 + 1, h.lastState.1.2.2),
            by dsimp only; have := h.lastState.2; have := (isInterior_def _ ▸ hs).1; omega⟩ then
          (xAllied.x₁ ⟨h.lastState, hs⟩ + (1 - xAllied.x₂ ⟨h.lastState, hs⟩)) / 3 * (1 - G.p₁)
        else 0) +
      (if s' = ⟨(h.lastState.1.1, h.lastState.1.2.1 + 1, h.lastState.1.2.2 - 1),
            by dsimp only; have := h.lastState.2; omega⟩ then
          (xAllied.x₂ ⟨h.lastState, hs⟩ + (1 - xAllied.x₃ ⟨h.lastState, hs⟩)) / 3 * G.p₂
        else 0) +
      (if s' = ⟨(h.lastState.1.1, h.lastState.1.2.1 - 1, h.lastState.1.2.2 + 1),
            by dsimp only; have := h.lastState.2; have := (isInterior_def _ ▸ hs).2.1; omega⟩ then
          (xAllied.x₂ ⟨h.lastState, hs⟩ + (1 - xAllied.x₃ ⟨h.lastState, hs⟩)) / 3 * (1 - G.p₂)
        else 0) +
      (if s' = ⟨(h.lastState.1.1 - 1, h.lastState.1.2.1, h.lastState.1.2.2 + 1),
            by dsimp only; have := h.lastState.2; have := (isInterior_def _ ▸ hs).1; omega⟩ then
          (xAllied.x₃ ⟨h.lastState, hs⟩ + (1 - xAllied.x₁ ⟨h.lastState, hs⟩)) / 3 * G.p₃
        else 0) +
      (if s' = ⟨(h.lastState.1.1 + 1, h.lastState.1.2.1, h.lastState.1.2.2 - 1),
            by dsimp only; have := h.lastState.2; omega⟩ then
          (xAllied.x₃ ⟨h.lastState, hs⟩ + (1 - xAllied.x₁ ⟨h.lastState, hs⟩)) / 3 * (1 - G.p₃)
        else 0) = 0 := by
    simp only [xAllied, sub_self, add_zero, zero_div, zero_mul, ite_self,
      hne3 _ _ _ _ (by omega : h.lastState.1.2.2 - 1 ≠ h.lastState.1.2.2),
      hne3 _ _ _ _ (by omega : h.lastState.1.2.2 + 1 ≠ h.lastState.1.2.2), ↓reduceIte]
  linarith

end Papers.arxiv_2406_07878
