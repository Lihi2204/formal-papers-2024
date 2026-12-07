module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burle Sharma, Rakesh Mohanty, Sucheta
   Panda, "A Note On Lookahead In Real Life And Computing", arXiv:2403.17942,
   https://arxiv.org/abs/2403.17942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17942.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith

/-!
# Lookahead Hierarchy and Weak vs. Strong Lookahead (`arXiv:2403.17942`)

Structural theorems for the offline/online/semi-online framework (§1.2–§1.4, Table 1) and the
weak/strong/static lookahead taxonomy (§4.1–§4.3) of Burle Sharma, Rakesh Mohanty, and Sucheta
Panda, *"A Note On Lookahead In Real Life And Computing"* (`arXiv:2403.17942`).

## Main results

- `ofDetStrategy_isCompetitive_iff` and `toDetStrategy_isCompetitive_iff`: exact equivalence
  between pure online `Cslib.DataStructure.Online.DetStrategy` and zero-lookahead strategies.
- `LookaheadStrategy.optCost_le_cost`, `LookaheadStrategy.isCompetitiveFrom_iff_optCost`,
  `LookaheadStrategy.isRealCompetitiveFrom_iff_optCost`: equivalence with the `OPT(σ)` inequality
  `ALG(σ) ≤ c · OPT(σ) + b` (`main.tex:130-135`) and offline optimality bound (Table 1).
- `LookaheadModel.RecoverableOn.exists_strategy_cost_eq` and
  `LookaheadModel.Recoverable.exists_strategy_cost_eq`: simulation / strategy-lifting along
  recoverable lookahead models (`zero ≤ weak l₁ ≤ weak l₂ ≤ full`, `weak l ≤ strong l`,
  `strong l₁ ≤ strong l₂`).
- `strongLookaheadIndices_nonempty_iff`, `strongLookaheadLen_spec`, `min_le_strongLookaheadLen`,
  `weakLookaheadWindow_prefix_strongLookaheadWindow`, `strongLookaheadLen_mono`, and
  `strongLookahead_strictly_longer_witness`: exact characterization and strict separation of
  strong versus weak lookahead (§4.1–§4.2, `main.tex:294-298`).
-/

public section

namespace Papers.arxiv_2403_17942

open Cslib.DataStructure.Online

/-! ### Strategy execution, validity, and offline optimality (§1.2–§1.4) -/

namespace LookaheadStrategy

variable {P : Problem} {L : LookaheadModel P} (A : LookaheadStrategy P L)

/-- Running `A` preserves the internal memory invariant `ValidMem`. -/
theorem validMem_runMem {m : A.Mem} (hm : m ∈ A.ValidMem) (reqs : List P.Req) :
    A.runMem m reqs ∈ A.ValidMem := by
  induction reqs generalizing m with
  | nil =>
      rw [runMem_nil]
      exact hm
  | cons r fut ih =>
      rw [runMem_cons]
      exact ih (A.valid_step r _ hm).1

/-- Any run from a valid memory state generates a valid schedule of `P`. -/
theorem validSchedule_statesFrom {m : A.Mem} (hm : m ∈ A.ValidMem) (reqs : List P.Req) :
    P.ValidSchedule (A.project m) reqs (A.statesFrom m reqs) := by
  induction reqs generalizing m with
  | nil =>
      rw [statesFrom_nil]
      exact P.validSchedule_nil _
  | cons r fut ih =>
      rw [statesFrom_cons, P.validSchedule_cons]
      have hstep := A.valid_step r (L.visible (A.project m) r fut) hm
      exact ⟨hstep.2, ih hstep.1⟩

/-- Starting from any admissible initial state `s₀`, `A.states s₀ reqs` is a valid schedule. -/
theorem validSchedule_states {s₀ : P.State} (hs₀ : P.ValidInit s₀) (reqs : List P.Req) :
    P.ValidSchedule s₀ reqs (A.states s₀ reqs) := by
  obtain ⟨hmem, hproj⟩ := A.valid_init hs₀
  rw [states_eq_statesFrom]
  have hv := A.validSchedule_statesFrom hmem reqs
  rwa [hproj] at hv

/-- `A.costFrom` matches `P.scheduleCost` of `A.statesFrom`. -/
theorem scheduleCost_statesFrom (m : A.Mem) (reqs : List P.Req) :
    P.scheduleCost (A.project m) reqs (A.statesFrom m reqs) = A.costFrom m reqs := by
  induction reqs generalizing m with
  | nil =>
      rw [statesFrom_nil, costFrom_nil, P.scheduleCost_nil]
  | cons r fut ih =>
      rw [statesFrom_cons, costFrom_cons, P.scheduleCost_cons, ih]

/-- From an admissible initial state `s₀`, `A.cost` equals `A.costFrom (A.init s₀)`. -/
theorem cost_eq_costFrom {s₀ : P.State} (hs₀ : P.ValidInit s₀) (reqs : List P.Req) :
    A.cost s₀ reqs = A.costFrom (A.init s₀) reqs := by
  obtain ⟨-, hproj⟩ := A.valid_init hs₀
  rw [cost_eq_scheduleCost, states_eq_statesFrom]
  have hc := A.scheduleCost_statesFrom (A.init s₀) reqs
  rwa [hproj] at hc

/-- The generated trajectory has length equal to the number of requests. -/
theorem length_statesFrom (m : A.Mem) (reqs : List P.Req) :
    (A.statesFrom m reqs).length = reqs.length := by
  induction reqs generalizing m with
  | nil => simp
  | cons r fut ih => simp [ih]

/-- The trajectory from `s₀` has length equal to `reqs.length`. -/
theorem length_states (s₀ : P.State) (reqs : List P.Req) :
    (A.states s₀ reqs).length = reqs.length := by
  rw [states_eq_statesFrom]
  exact A.length_statesFrom (A.init s₀) reqs

/-- Optimal offline cost never exceeds the cost of any online or semi-online strategy
(Table 1, `main.tex:88`). -/
theorem optCost_le_cost {s₀ : P.State} (hs₀ : P.ValidInit s₀) (reqs : List P.Req) :
    optCost P s₀ reqs ≤ A.cost s₀ reqs := by
  rw [cost_eq_scheduleCost]
  exact optCost_le_scheduleCost (A.validSchedule_states hs₀ reqs)

/-- Equivalence between `IsCompetitiveFrom` and the `OPT(σ)` inequality
`ALG(σ) ≤ c · OPT(σ) + b` (§1.4, `main.tex:130-135`). -/
theorem isCompetitiveFrom_iff_optCost {s₀ : P.State} {c b : ℕ} :
    A.IsCompetitiveFrom s₀ c b ↔
      ∀ reqs, HasValidSchedule P s₀ reqs → A.cost s₀ reqs ≤ c * optCost P s₀ reqs + b := by
  rw [isCompetitiveFrom_iff]
  constructor
  · intro h reqs hvalid
    obtain ⟨optStates, hopt, hcost⟩ := exists_isOfflineOptimal hvalid
    rw [← hcost]
    exact h reqs optStates (isOfflineOptimal_iff.mp hopt).1
  · intro h reqs offStates hv
    have hopt := h reqs (hasValidSchedule_iff.mpr ⟨offStates, hv⟩)
    have hle := optCost_le_scheduleCost hv
    exact le_trans hopt (Nat.add_le_add_right (Nat.mul_le_mul_left c hle) b)

/-- Equivalence between real-valued `IsRealCompetitiveFrom` and the real `OPT(σ)` inequality
`ALG(σ) ≤ c · OPT(σ) + b` for nonnegative `c` (§1.4, `main.tex:130-135`). -/
theorem isRealCompetitiveFrom_iff_optCost {s₀ : P.State} {c b : ℝ} (hc : 0 ≤ c) :
    A.IsRealCompetitiveFrom s₀ c b ↔
      ∀ reqs, HasValidSchedule P s₀ reqs →
        (A.cost s₀ reqs : ℝ) ≤ c * (optCost P s₀ reqs : ℝ) + b := by
  rw [isRealCompetitiveFrom_iff]
  constructor
  · intro h reqs hvalid
    obtain ⟨optStates, hopt, hcost⟩ := exists_isOfflineOptimal hvalid
    rw [← hcost]
    exact h reqs optStates (isOfflineOptimal_iff.mp hopt).1
  · intro h reqs offStates hv
    have hopt := h reqs (hasValidSchedule_iff.mpr ⟨offStates, hv⟩)
    have hle : (optCost P s₀ reqs : ℝ) ≤ (P.scheduleCost s₀ reqs offStates : ℝ) := by
      exact_mod_cast optCost_le_scheduleCost hv
    have hmul : c * (optCost P s₀ reqs : ℝ) ≤ c * (P.scheduleCost s₀ reqs offStates : ℝ) :=
      mul_le_mul_of_nonneg_left hle hc
    linarith

/-- Integer `(c, b)`-competitiveness implies real-valued `(c, b)`-competitiveness. -/
theorem IsCompetitive.toReal {A : LookaheadStrategy P L} {c b : ℕ} (h : A.IsCompetitive c b) :
    A.IsRealCompetitive (c : ℝ) (b : ℝ) := by
  rw [isRealCompetitive_iff]
  intro s₀ hs₀
  rw [isRealCompetitiveFrom_iff]
  intro reqs offStates hv
  have hnat := (A.isCompetitiveFrom_iff.mp (A.isCompetitive_iff.mp h s₀ hs₀)) reqs offStates hv
  exact_mod_cast hnat

/-- Monotonicity of integer competitiveness in both `c` and `b`. -/
theorem IsCompetitive.mono {A : LookaheadStrategy P L} {c₁ c₂ b₁ b₂ : ℕ}
    (hc : c₁ ≤ c₂) (hb : b₁ ≤ b₂) (h : A.IsCompetitive c₁ b₁) :
    A.IsCompetitive c₂ b₂ := by
  rw [isCompetitive_iff] at h ⊢
  intro s₀ hs₀
  rw [isCompetitiveFrom_iff]
  intro reqs offStates hv
  have h1 := (A.isCompetitiveFrom_iff.mp (h s₀ hs₀)) reqs offStates hv
  exact le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_right _ hc) hb)

/-- Monotonicity of real-valued competitiveness in both `c` and `b`. -/
theorem IsRealCompetitive.mono {A : LookaheadStrategy P L} {c₁ c₂ b₁ b₂ : ℝ}
    (hc : c₁ ≤ c₂) (hb : b₁ ≤ b₂) (h : A.IsRealCompetitive c₁ b₁) :
    A.IsRealCompetitive c₂ b₂ := by
  rw [isRealCompetitive_iff] at h ⊢
  intro s₀ hs₀
  rw [isRealCompetitiveFrom_iff]
  intro reqs offStates hv
  have h1 := (A.isRealCompetitiveFrom_iff.mp (h s₀ hs₀)) reqs offStates hv
  have hnonneg : (0 : ℝ) ≤ (P.scheduleCost s₀ reqs offStates : ℝ) := Nat.cast_nonneg _
  have hmul : c₁ * (P.scheduleCost s₀ reqs offStates : ℝ) ≤
      c₂ * (P.scheduleCost s₀ reqs offStates : ℝ) :=
    mul_le_mul_of_nonneg_right hc hnonneg
  linarith

end LookaheadStrategy

/-! ### Exact correspondence between `DetStrategy` and zero lookahead (§1.2–§1.3) -/

section OnlineEquiv

variable {P : Problem}

/-- Embedding a `DetStrategy` as a zero-lookahead strategy preserves state trajectories. -/
theorem ofDetStrategy_statesFrom (A : DetStrategy P) (m : A.Mem) (reqs : List P.Req) :
    (ofDetStrategy A).statesFrom m reqs = A.statesFrom m reqs := by
  induction reqs generalizing m with
  | nil =>
      rw [LookaheadStrategy.statesFrom_nil (ofDetStrategy A) m, DetStrategy.statesFrom_nil]
  | cons r fut ih =>
      rw [LookaheadStrategy.statesFrom_cons (ofDetStrategy A) m r fut, DetStrategy.statesFrom_cons,
        ofDetStrategy_step, ofDetStrategy_project, ih]

/-- Embedding a `DetStrategy` as a zero-lookahead strategy preserves trajectories from `s₀`. -/
theorem ofDetStrategy_states (A : DetStrategy P) (s₀ : P.State) (reqs : List P.Req) :
    (ofDetStrategy A).states s₀ reqs = A.states s₀ reqs := by
  rw [LookaheadStrategy.states_eq_statesFrom, ofDetStrategy_init, ofDetStrategy_statesFrom]
  rfl

/-- Embedding a `DetStrategy` as a zero-lookahead strategy preserves total cost. -/
theorem ofDetStrategy_cost (A : DetStrategy P) (s₀ : P.State) (reqs : List P.Req) :
    (ofDetStrategy A).cost s₀ reqs = A.cost s₀ reqs := by
  rw [LookaheadStrategy.cost_eq_scheduleCost, ofDetStrategy_states]
  rfl

/-- A pure online `DetStrategy` is `(c, b)`-competitive iff its zero-lookahead embedding is. -/
theorem ofDetStrategy_isCompetitive_iff (A : DetStrategy P) (c b : ℕ) :
    (ofDetStrategy A).IsCompetitive c b ↔ A.IsCompetitive c b := by
  rw [LookaheadStrategy.isCompetitive_iff]
  constructor
  · intro h s₀ hs₀ reqs offStates hv
    have h1 := ((ofDetStrategy A).isCompetitiveFrom_iff.mp (h s₀ hs₀)) reqs offStates hv
    rwa [ofDetStrategy_cost] at h1
  · intro h s₀ hs₀
    rw [LookaheadStrategy.isCompetitiveFrom_iff]
    intro reqs offStates hv
    rw [ofDetStrategy_cost]
    exact h s₀ hs₀ reqs offStates hv

/-- Converting a zero-lookahead strategy back to `DetStrategy` preserves state trajectories. -/
theorem toDetStrategy_statesFrom (A : LookaheadStrategy P (zeroLookahead P)) (m : A.Mem)
    (reqs : List P.Req) :
    (toDetStrategy A).statesFrom m reqs = A.statesFrom m reqs := by
  induction reqs generalizing m with
  | nil =>
      rw [DetStrategy.statesFrom_nil (toDetStrategy A) m, LookaheadStrategy.statesFrom_nil]
  | cons r fut ih =>
      rw [DetStrategy.statesFrom_cons (toDetStrategy A) m r fut, LookaheadStrategy.statesFrom_cons,
        zeroLookahead_visible, toDetStrategy_step, toDetStrategy_project, ih]

/-- Converting a zero-lookahead strategy to `DetStrategy` preserves trajectories from `s₀`. -/
theorem toDetStrategy_states (A : LookaheadStrategy P (zeroLookahead P)) (s₀ : P.State)
    (reqs : List P.Req) :
    (toDetStrategy A).states s₀ reqs = A.states s₀ reqs := by
  rw [LookaheadStrategy.states_eq_statesFrom]
  exact toDetStrategy_statesFrom A (A.init s₀) reqs

/-- Converting a zero-lookahead strategy to `DetStrategy` preserves total cost. -/
theorem toDetStrategy_cost (A : LookaheadStrategy P (zeroLookahead P)) (s₀ : P.State)
    (reqs : List P.Req) :
    (toDetStrategy A).cost s₀ reqs = A.cost s₀ reqs := by
  rw [LookaheadStrategy.cost_eq_scheduleCost, ← toDetStrategy_states A s₀ reqs]
  rfl

/-- A zero-lookahead strategy is `(c, b)`-competitive iff its underlying `DetStrategy` is. -/
theorem toDetStrategy_isCompetitive_iff (A : LookaheadStrategy P (zeroLookahead P)) (c b : ℕ) :
    (toDetStrategy A).IsCompetitive c b ↔ A.IsCompetitive c b := by
  rw [LookaheadStrategy.isCompetitive_iff]
  constructor
  · intro h s₀ hs₀
    rw [LookaheadStrategy.isCompetitiveFrom_iff]
    intro reqs offStates hv
    rw [← toDetStrategy_cost]
    exact h s₀ hs₀ reqs offStates hv
  · intro h s₀ hs₀ reqs offStates hv
    rw [toDetStrategy_cost]
    exact (A.isCompetitiveFrom_iff.mp (h s₀ hs₀)) reqs offStates hv

end OnlineEquiv

/-! ### Strategy lifting along recoverable lookahead models (§1.2–§1.3, §4) -/

section Lifting

variable {P : Problem}

/-- Lift a strategy `A` under lookahead `L₁` to a strategy under `L₂` via an extraction function
`f : P.State → P.Req → List P.Req → List P.Req`. -/
@[expose]
def LookaheadStrategy.lift {L₁ L₂ : LookaheadModel P} (A : LookaheadStrategy P L₁)
    (f : P.State → P.Req → List P.Req → List P.Req) : LookaheadStrategy P L₂ where
  Mem := A.Mem
  ValidMem := A.ValidMem
  project := A.project
  init := A.init
  step m r win := A.step m r (f (A.project m) r win)
  valid_init := A.valid_init
  valid_step r win hm := A.valid_step r (f (A.project _) r win) hm

/-- When `f` extracts `L₁`'s window from `L₂`'s window on all states satisfying a step-invariant
`Inv`, `A.lift f` reproduces `A`'s exact state trajectory from any valid memory satisfying `Inv`. -/
theorem LookaheadStrategy.lift_statesFrom_eq {L₁ L₂ : LookaheadModel P}
    (A : LookaheadStrategy P L₁) (Inv : P.State → Prop)
    (hstep : ∀ {s r s'}, Inv s → P.ValidStep s r s' → Inv s')
    {f : P.State → P.Req → List P.Req → List P.Req}
    (hf : ∀ s r fut, Inv s → f s r (L₂.visible s r fut) = L₁.visible s r fut)
    {m : A.Mem} (hm : m ∈ A.ValidMem) (hinv : Inv (A.project m)) (reqs : List P.Req) :
    (A.lift (L₂ := L₂) f).statesFrom m reqs = A.statesFrom m reqs := by
  induction reqs generalizing m with
  | nil =>
      rw [LookaheadStrategy.statesFrom_nil (A.lift (L₂ := L₂) f) m,
        LookaheadStrategy.statesFrom_nil]
  | cons r fut ih =>
      rw [LookaheadStrategy.statesFrom_cons (A.lift (L₂ := L₂) f) m r fut,
        LookaheadStrategy.statesFrom_cons A m r fut]
      have hwin : f (A.project m) r (L₂.visible (A.project m) r fut) =
          L₁.visible (A.project m) r fut := hf (A.project m) r fut hinv
      have hvalid := A.valid_step r (L₁.visible (A.project m) r fut) hm
      have hinv' : Inv (A.project (A.step m r (L₁.visible (A.project m) r fut))) :=
        hstep hinv hvalid.2
      change A.project (A.step m r (f (A.project m) r (L₂.visible (A.project m) r fut))) ::
          (A.lift (L₂ := L₂) f).statesFrom
            (A.step m r (f (A.project m) r (L₂.visible (A.project m) r fut))) fut =
        A.project (A.step m r (L₁.visible (A.project m) r fut)) ::
          A.statesFrom (A.step m r (L₁.visible (A.project m) r fut)) fut
      rw [hwin, ih hvalid.1 hinv']

/-- State-restricted simulation theorem: if `L₁` is recoverable from `L₂` on a step-invariant
`Inv` containing `P.ValidInit`, then every `L₁`-strategy is simulated with identical trajectories
and costs by an `L₂`-strategy. -/
theorem LookaheadModel.RecoverableOn.exists_strategy_cost_eq {Inv : P.State → Prop}
    {L₁ L₂ : LookaheadModel P}
    (hinit : ∀ {s₀}, P.ValidInit s₀ → Inv s₀)
    (hstep : ∀ {s r s'}, Inv s → P.ValidStep s r s' → Inv s')
    (hrec : L₁.RecoverableOn Inv L₂) (A : LookaheadStrategy P L₁) :
    ∃ B : LookaheadStrategy P L₂,
      (∀ s₀ reqs, P.ValidInit s₀ → B.states s₀ reqs = A.states s₀ reqs) ∧
      (∀ s₀ reqs, P.ValidInit s₀ → B.cost s₀ reqs = A.cost s₀ reqs) ∧
      (∀ c b, A.IsCompetitive c b → B.IsCompetitive c b) ∧
      (∀ c b, A.IsRealCompetitive c b → B.IsRealCompetitive c b) := by
  obtain ⟨f, hf⟩ := LookaheadModel.recoverableOn_iff.mp hrec
  let B : LookaheadStrategy P L₂ := A.lift (L₂ := L₂) f
  have hstates : ∀ s₀ reqs, P.ValidInit s₀ → B.states s₀ reqs = A.states s₀ reqs := by
    intro s₀ reqs hs₀
    obtain ⟨hm, hproj⟩ := A.valid_init hs₀
    have hinv : Inv (A.project (A.init s₀)) := by
      rw [hproj]
      exact hinit hs₀
    rw [LookaheadStrategy.states_eq_statesFrom B, LookaheadStrategy.states_eq_statesFrom A]
    exact A.lift_statesFrom_eq (L₂ := L₂) Inv hstep hf hm hinv reqs
  have hcost : ∀ s₀ reqs, P.ValidInit s₀ → B.cost s₀ reqs = A.cost s₀ reqs := by
    intro s₀ reqs hs₀
    rw [LookaheadStrategy.cost_eq_scheduleCost B, LookaheadStrategy.cost_eq_scheduleCost A,
      hstates s₀ reqs hs₀]
  refine ⟨B, hstates, hcost, ?_, ?_⟩
  · intro c b hcomp
    rw [LookaheadStrategy.isCompetitive_iff] at hcomp ⊢
    intro s₀ hs₀
    rw [LookaheadStrategy.isCompetitiveFrom_iff]
    intro reqs offStates hv
    rw [hcost s₀ reqs hs₀]
    exact (A.isCompetitiveFrom_iff.mp (hcomp s₀ hs₀)) reqs offStates hv
  · intro c b hcomp
    rw [LookaheadStrategy.isRealCompetitive_iff] at hcomp ⊢
    intro s₀ hs₀
    rw [LookaheadStrategy.isRealCompetitiveFrom_iff]
    intro reqs offStates hv
    rw [hcost s₀ reqs hs₀]
    exact (A.isRealCompetitiveFrom_iff.mp (hcomp s₀ hs₀)) reqs offStates hv

/-- Unconditional simulation theorem: if `L₁.Recoverable L₂`, every `L₁`-strategy is simulated
with identical trajectories, costs, and competitive ratios by an `L₂`-strategy. -/
theorem LookaheadModel.Recoverable.exists_strategy_cost_eq {L₁ L₂ : LookaheadModel P}
    (hrec : L₁.Recoverable L₂) (A : LookaheadStrategy P L₁) :
    ∃ B : LookaheadStrategy P L₂,
      (∀ s₀ reqs, P.ValidInit s₀ → B.states s₀ reqs = A.states s₀ reqs) ∧
      (∀ s₀ reqs, P.ValidInit s₀ → B.cost s₀ reqs = A.cost s₀ reqs) ∧
      (∀ c b, A.IsCompetitive c b → B.IsCompetitive c b) ∧
      (∀ c b, A.IsRealCompetitive c b → B.IsRealCompetitive c b) := by
  have hrecOn : L₁.RecoverableOn (fun _ ↦ True) L₂ := by
    obtain ⟨f, hf⟩ := LookaheadModel.recoverable_iff.mp hrec
    exact LookaheadModel.recoverableOn_iff.mpr ⟨f, fun s r fut _ ↦ hf s r fut⟩
  exact LookaheadModel.RecoverableOn.exists_strategy_cost_eq (fun _ ↦ trivial)
    (fun _ _ ↦ trivial) hrecOn A

/-- Recoverability is reflexive. -/
theorem LookaheadModel.Recoverable.refl (L : LookaheadModel P) : L.Recoverable L :=
  LookaheadModel.recoverable_iff.mpr ⟨fun _ _ w ↦ w, fun _ _ _ ↦ rfl⟩

/-- Recoverability is transitive. -/
theorem LookaheadModel.Recoverable.trans {L₁ L₂ L₃ : LookaheadModel P}
    (h₁₂ : L₁.Recoverable L₂) (h₂₃ : L₂.Recoverable L₃) : L₁.Recoverable L₃ := by
  obtain ⟨f, hf⟩ := LookaheadModel.recoverable_iff.mp h₁₂
  obtain ⟨g, hg⟩ := LookaheadModel.recoverable_iff.mp h₂₃
  refine LookaheadModel.recoverable_iff.mpr ⟨fun s r w ↦ f s r (g s r w), fun s r fut ↦ ?_⟩
  dsimp only
  rw [hg s r fut, hf s r fut]

/-- Zero lookahead (pure online) is recoverable from every lookahead model `L`. -/
theorem zeroLookahead_recoverable (L : LookaheadModel P) :
    (zeroLookahead P).Recoverable L :=
  LookaheadModel.recoverable_iff.mpr ⟨fun _ _ _ ↦ [], fun s r fut ↦ by rw [zeroLookahead_visible]⟩

/-- Every lookahead model `L` is recoverable from full lookahead (offline). -/
theorem recoverable_fullLookahead (L : LookaheadModel P) :
    L.Recoverable (fullLookahead P) :=
  LookaheadModel.recoverable_iff.mpr
    ⟨L.visible, fun s r fut ↦ by rw [fullLookahead_visible]⟩

/-- Weak lookahead is monotone in lookahead size: `l₁ ≤ l₂` implies `weak l₁` is recoverable
from `weak l₂`. -/
theorem weakLookahead_recoverable_of_le {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    (weakLookahead P l₁).Recoverable (weakLookahead P l₂) :=
  LookaheadModel.recoverable_iff.mpr
    ⟨fun _ _ w ↦ w.take l₁, fun _ _ fut ↦ by
      simp only [weakLookahead_visible]
      exact weakLookaheadWindow_take_of_le fut h⟩

end Lifting

/-! ### Exact discrete characterization of weak vs. strong lookahead (§4.1–§4.2) -/

section WeakStrong

variable {α : Type*} [DecidableEq α]

/-- Helper: extending a prefix by one element increases distinct-element count by at most `1`. -/
private theorem card_toFinset_take_succ_le (r : α) (fut : List α) (k : ℕ) :
    (r :: fut.take (k + 1)).toFinset.card ≤ (r :: fut.take k).toFinset.card + 1 := by
  by_cases hk : k < fut.length
  · rw [List.take_succ_eq_append_getElem hk]
    have hsub : (r :: (fut.take k ++ [fut[k]])).toFinset ⊆
        insert fut[k] (r :: fut.take k).toFinset := by
      intro x hx
      simp only [List.toFinset_cons, List.toFinset_append, List.toFinset_nil, Finset.mem_insert,
        Finset.mem_union, Finset.notMem_empty, or_false] at hx ⊢
      rcases hx with rfl | hx | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hx)
      · exact Or.inl rfl
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  · have hge : fut.length ≤ k := Nat.le_of_not_lt hk
    rw [List.take_of_length_le hge, List.take_of_length_le (Nat.le_succ_of_le hge)]
    exact Nat.le_succ _

/-- Helper: discrete intermediate value property for functions on `ℕ` increasing by at most `1`. -/
private theorem exists_eq_of_step_le_one (f : ℕ → ℕ)
    (hstep : ∀ k, f (k + 1) ≤ f k + 1) :
    ∀ n target, f 0 ≤ target → target ≤ f n → ∃ k ≤ n, f k = target := by
  intro n
  induction n with
  | zero =>
      intro target h0 h1
      exact ⟨0, le_rfl, le_antisymm h0 h1⟩
  | succ n ih =>
      intro target h0 h1
      by_cases hle : target ≤ f n
      · obtain ⟨k, hkn, hk⟩ := ih target h0 hle
        exact ⟨k, Nat.le_succ_of_le hkn, hk⟩
      · exact ⟨n + 1, le_rfl, le_antisymm (le_trans (hstep n) (Nat.lt_of_not_ge hle)) h1⟩

/-- Helper: distinct-element cardinality is monotone in prefix length. -/
private theorem card_toFinset_take_mono (r : α) (fut : List α) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (r :: fut.take k₁).toFinset.card ≤ (r :: fut.take k₂).toFinset.card := by
  apply Finset.card_le_card
  intro x hx
  simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx ⊢
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · exact Or.inr ((List.take_prefix_take_left h).subset hx)

/-- Helper: a prefix of length `k` together with `r` has at most `k + 1` distinct items. -/
private theorem card_toFinset_take_le (r : α) (fut : List α) (k : ℕ) :
    (r :: fut.take k).toFinset.card ≤ k + 1 := by
  calc
    (r :: fut.take k).toFinset.card ≤ (r :: fut.take k).length := List.toFinset_card_le _
    _ = (fut.take k).length + 1 := rfl
    _ = min k fut.length + 1 := by rw [List.length_take]
    _ ≤ k + 1 := Nat.add_le_add_right (Nat.min_le_left _ _) 1

/-- For `l ≥ 1`, the index set defining strong lookahead of size `l` (`main.tex:298`) is nonempty
if and only if `{r} ∪ fut` contains at least `l + 1` distinct items. -/
theorem strongLookaheadIndices_nonempty_iff (r : α) (fut : List α) {l : ℕ} (hl : 1 ≤ l) :
    (strongLookaheadIndices r fut l).Nonempty ↔ l + 1 ≤ (r :: fut).toFinset.card := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨-, hkle, hcard⟩ := mem_strongLookaheadIndices.mp hk
    rw [← hcard]
    have hmono := card_toFinset_take_mono r fut hkle
    rwa [List.take_length] at hmono
  · intro hcard
    have hf0 : (r :: fut.take 0).toFinset.card = 1 := by simp
    have hfn : l + 1 ≤ (r :: fut.take fut.length).toFinset.card := by
      rwa [List.take_length]
    obtain ⟨k, hkle, hk⟩ := exists_eq_of_step_le_one
      (fun j ↦ (r :: fut.take j).toFinset.card)
      (card_toFinset_take_succ_le r fut)
      fut.length (l + 1) (by omega) hfn
    have hk1 : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      omega
    exact ⟨k, mem_strongLookaheadIndices.mpr ⟨hk1, hkle, hk⟩⟩

/-- Exact specification of `strongLookaheadLen` (`main.tex:298`): when `l ≥ 1` and at least `l`
distinct items different from `r` appear in `fut`, `k = strongLookaheadLen r fut l` is the unique
minimal `k ≥ 1` such that `card({r, fut[0], ..., fut[k-1]}) = l + 1`. -/
theorem strongLookaheadLen_spec (r : α) (fut : List α) {l : ℕ} (hl : 1 ≤ l)
    (hcard : l + 1 ≤ (r :: fut).toFinset.card) :
    1 ≤ strongLookaheadLen r fut l ∧
    strongLookaheadLen r fut l ≤ fut.length ∧
    (r :: strongLookaheadWindow r fut l).toFinset.card = l + 1 ∧
    ∀ j < strongLookaheadLen r fut l, (r :: fut.take j).toFinset.card < l + 1 := by
  have hne : (strongLookaheadIndices r fut l).Nonempty :=
    (strongLookaheadIndices_nonempty_iff r fut hl).mpr hcard
  have hmin_eq := strongLookaheadLen_eq_min' hl hne
  have hmem := mem_strongLookaheadIndices.mp (Finset.min'_mem _ hne)
  rw [← hmin_eq] at hmem
  refine ⟨hmem.1, hmem.2.1, ?_, ?_⟩
  · rw [toFinset_cons_strongLookaheadWindow]
    exact hmem.2.2
  · intro j hj
    by_contra hge
    have hge' : l + 1 ≤ (r :: fut.take j).toFinset.card := Nat.le_of_not_lt hge
    have hmono : (r :: fut.take j).toFinset.card ≤
        (r :: fut.take (strongLookaheadLen r fut l)).toFinset.card :=
      card_toFinset_take_mono r fut (Nat.le_of_lt hj)
    have heq : (r :: fut.take j).toFinset.card = l + 1 := by omega
    have hj1 : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      simp at heq
      omega
    have hjmem : j ∈ strongLookaheadIndices r fut l :=
      mem_strongLookaheadIndices.mpr ⟨hj1, le_trans (Nat.le_of_lt hj) hmem.2.1, heq⟩
    have hmin_le : strongLookaheadLen r fut l ≤ j := by
      rw [hmin_eq]
      exact Finset.min'_le _ j hjmem
    omega

/-- When fewer than `l` distinct items different from `r` appear in `fut`, strong lookahead reveals
the entire remaining suffix (`strongLookaheadLen r fut l = fut.length`). -/
theorem strongLookaheadLen_eq_length_of_card_lt (r : α) (fut : List α) {l : ℕ}
    (hlt : (r :: fut).toFinset.card < l + 1) :
    strongLookaheadLen r fut l = fut.length := by
  have hpos : 1 ≤ (r :: fut).toFinset.card :=
    Finset.card_pos.mpr ⟨r, List.mem_toFinset.mpr List.mem_cons_self⟩
  have hl : 1 ≤ l := by omega
  apply strongLookaheadLen_eq_length_of_not_nonempty hl
  rintro ⟨k, hk⟩
  obtain ⟨-, hkle, hcard⟩ := mem_strongLookaheadIndices.mp hk
  have hmono := card_toFinset_take_mono r fut hkle
  rw [List.take_length] at hmono
  omega

/-- Strong lookahead of size `l` always sees at least as many future requests as weak lookahead
of size `l`: `min l fut.length ≤ strongLookaheadLen r fut l`. -/
theorem min_le_strongLookaheadLen (r : α) (fut : List α) (l : ℕ) :
    min l fut.length ≤ strongLookaheadLen r fut l := by
  by_cases hl0 : l = 0
  · subst hl0
    simp only [Nat.zero_min, strongLookaheadLen_zero, le_rfl]
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
  by_cases hne : (strongLookaheadIndices r fut l).Nonempty
  · have hmem := mem_strongLookaheadIndices.mp (Finset.min'_mem _ hne)
    rw [← strongLookaheadLen_eq_min' hl hne] at hmem
    have hle := card_toFinset_take_le r fut (strongLookaheadLen r fut l)
    have : l ≤ strongLookaheadLen r fut l := by omega
    exact le_trans (Nat.min_le_left _ _) this
  · rw [strongLookaheadLen_eq_length_of_not_nonempty hl hne]
    exact Nat.min_le_right _ _

/-- The weak lookahead window of size `l` is always recovered by taking the first `l` items of
the strong lookahead window of size `l`. -/
theorem take_strongLookaheadWindow_eq_weak (r : α) (fut : List α) (l : ℕ) :
    (strongLookaheadWindow r fut l).take l = weakLookaheadWindow fut l := by
  apply take_eq_weakLookaheadWindow (strongLookaheadWindow_prefix r fut l)
  rw [strongLookaheadWindow_length]
  exact min_le_strongLookaheadLen r fut l

/-- The weak lookahead window of size `l` is always a prefix of the strong lookahead window of
size `l`. -/
theorem weakLookaheadWindow_prefix_strongLookaheadWindow (r : α) (fut : List α) (l : ℕ) :
    weakLookaheadWindow fut l <+: strongLookaheadWindow r fut l := by
  rw [← take_strongLookaheadWindow_eq_weak r fut l]
  exact List.take_prefix l _

/-- Strong lookahead length is monotone in `l` for `1 ≤ l₁ ≤ l₂`. -/
theorem strongLookaheadLen_mono (r : α) (fut : List α) {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁)
    (h : l₁ ≤ l₂) :
    strongLookaheadLen r fut l₁ ≤ strongLookaheadLen r fut l₂ := by
  by_cases hcard₂ : l₂ + 1 ≤ (r :: fut).toFinset.card
  · have hcard₁ : l₁ + 1 ≤ (r :: fut).toFinset.card := by omega
    obtain ⟨-, -, hEq₂, -⟩ := strongLookaheadLen_spec r fut (le_trans hl₁ h) hcard₂
    obtain ⟨-, -, -, hMin₁⟩ := strongLookaheadLen_spec r fut hl₁ hcard₁
    rw [toFinset_cons_strongLookaheadWindow] at hEq₂
    by_contra hlt
    have hlt' : strongLookaheadLen r fut l₂ < strongLookaheadLen r fut l₁ := Nat.lt_of_not_ge hlt
    have hltCard := hMin₁ (strongLookaheadLen r fut l₂) hlt'
    omega
  · rw [strongLookaheadLen_eq_length_of_card_lt r fut (Nat.lt_of_not_ge hcard₂)]
    exact strongLookaheadLen_le_length r fut l₁

/-- Strong lookahead windows are prefix-monotone in `l` for `1 ≤ l₁ ≤ l₂`. -/
theorem strongLookaheadWindow_prefix_of_le (r : α) (fut : List α) {l₁ l₂ : ℕ}
    (hl₁ : 1 ≤ l₁) (h : l₁ ≤ l₂) :
    strongLookaheadWindow r fut l₁ <+: strongLookaheadWindow r fut l₂ := by
  have hmono := strongLookaheadLen_mono r fut hl₁ h
  rw [← strongLookaheadWindow_of_prefix (strongLookaheadWindow_prefix r fut l₂)
    (by rw [strongLookaheadWindow_length]; exact hmono)]
  exact strongLookaheadWindow_prefix r _ l₁

/-- Weak lookahead of size `l` is unconditionally recoverable from strong lookahead of size `l`
(§4.1–§4.2, `main.tex:294-298`). -/
theorem weakLookahead_recoverable_strongLookahead (P : Problem) [DecidableEq P.Req] (l : ℕ) :
    (weakLookahead P l).Recoverable (strongLookahead P l) :=
  LookaheadModel.recoverable_iff.mpr
    ⟨fun _ _ w ↦ w.take l, fun _ r fut ↦ by
      simp only [strongLookahead_visible, weakLookahead_visible]
      exact take_strongLookaheadWindow_eq_weak r fut l⟩

/-- Strong lookahead of size `l₁` is unconditionally recoverable from strong lookahead of size
`l₂` whenever `1 ≤ l₁ ≤ l₂` (§4.2, `main.tex:297-298`). -/
theorem strongLookahead_recoverable_of_le (P : Problem) [DecidableEq P.Req] {l₁ l₂ : ℕ}
    (hl₁ : 1 ≤ l₁) (h : l₁ ≤ l₂) :
    (strongLookahead P l₁).Recoverable (strongLookahead P l₂) := by
  refine LookaheadModel.recoverable_iff.mpr ⟨fun _ r w ↦ strongLookaheadWindow r w l₁, ?_⟩
  intro _ r fut
  simp only [strongLookahead_visible]
  apply strongLookaheadWindow_of_prefix (strongLookaheadWindow_prefix r fut l₂)
  rw [strongLookaheadWindow_length]
  exact strongLookaheadLen_mono r fut hl₁ h

/-- Non-degenerate concrete separation witness: when the current request `0` repeats immediately
in `[0, 1, 2]`, strong lookahead of size `2` sees all `3` future requests `[0, 1, 2]` while weak
lookahead of size `2` sees only `[0, 1]`. -/
theorem strongLookahead_strictly_longer_witness :
    weakLookaheadWindow ([0, 1, 2] : List ℕ) 2 = [0, 1] ∧
    strongLookaheadWindow (0 : ℕ) [0, 1, 2] 2 = [0, 1, 2] ∧
    (weakLookaheadWindow ([0, 1, 2] : List ℕ) 2).length <
      (strongLookaheadWindow (0 : ℕ) [0, 1, 2] 2).length := by
  have hcard : 2 + 1 ≤ ((0 : ℕ) :: [0, 1, 2]).toFinset.card := by decide
  have hspec := strongLookaheadLen_spec (0 : ℕ) [0, 1, 2] (by omega) hcard
  have hEq : ((0 : ℕ) :: ([0, 1, 2] : List ℕ).take
      (strongLookaheadLen (0 : ℕ) [0, 1, 2] 2)).toFinset.card = 3 := by
    have h3 := hspec.2.2.1
    rwa [toFinset_cons_strongLookaheadWindow] at h3
  have hlen3 : strongLookaheadLen (0 : ℕ) [0, 1, 2] 2 = 3 := by
    have hle : strongLookaheadLen (0 : ℕ) [0, 1, 2] 2 ≤ 3 := hspec.2.1
    have hge : 3 ≤ strongLookaheadLen (0 : ℕ) [0, 1, 2] 2 := by
      by_contra hlt
      have hne3 : strongLookaheadLen (0 : ℕ) [0, 1, 2] 2 ≤ 2 := by omega
      have hcard_le : ((0 : ℕ) :: ([0, 1, 2] : List ℕ).take
          (strongLookaheadLen (0 : ℕ) [0, 1, 2] 2)).toFinset.card ≤
          ((0 : ℕ) :: ([0, 1, 2] : List ℕ).take 2).toFinset.card :=
        card_toFinset_take_mono (0 : ℕ) [0, 1, 2] hne3
      have h2 : ((0 : ℕ) :: ([0, 1, 2] : List ℕ).take 2).toFinset.card = 2 := by decide
      omega
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [weakLookaheadWindow_cons_succ, weakLookaheadWindow_zero]
  · rw [strongLookaheadWindow_eq_take_of_len_eq hlen3]
    rfl
  · rw [weakLookaheadWindow_length, strongLookaheadWindow_length, hlen3]
    decide

end WeakStrong

end Papers.arxiv_2403_17942

end
