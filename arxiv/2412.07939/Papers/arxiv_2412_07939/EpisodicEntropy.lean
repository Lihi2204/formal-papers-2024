module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sotirios Henning, "A Monadic Calculus with
   Episodic Flows", arXiv:2412.07939, https://arxiv.org/abs/2412.07939. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07939.TypingInvariance

/-!
# Episodic Entropy, States, References, and Reference Lifetimes

Formalization of Section 3 (Episodic Entropy) of Sotirios Henning,
*A Monadic Calculus with Episodic Flows* (`arXiv:2412.07939`, `main.tex:501-576`).

## Main definitions

- `TypedAction`, `TypedAction.SameType`, and `TypedAction.Precedes`: actions carrying their
  identity, typing, and structural invariant (`main.tex:505`).
- `EntropicLoss` and `HasEntropicLoss`: the five degrees of entropic loss
  ($\alpha \leadsto \alpha'$, $\dot{\gamma}$, $\ddot{\gamma}$, $\dddot{\gamma}$, $\gamma$)
  (`def:DegreesOfLoss`, `main.tex:507-535`).
- `IsStateCell`, `IsState`, `stateLattice`, `allFreedState`, `ElementFreedThrough`,
  `StateFreedThrough`, `Reference`, and `applyRefRow` (Definitions 3.2–3.5, `main.tex:539-559`).

## Main results

- `existsUnique_hasEntropicLoss`: the five loss cases of `main.tex:507` form a unique partition
  of all action pairs.
- `literal_degreesOfLoss_overlap_witness`: compiling witness showing that the literal equations
  at `main.tex:522-523` overlap unless the prose condition "neither precede another"
  (`main.tex:507`) is retained.
- `stateFreedThrough_iff_forall_elementFreedThrough`: equivalence between freeing a non-empty
  state as a whole and freeing each of its elements.
- `prop_3_1_eval_all_omegaStar`, `prop_3_1_references_suffer_three_degrees_loss`,
  `prop_3_1_canonical`, and `prop_3_1_nonvacuity`: Proposition 3.1 (`main.tex:566-575`) and its
  unconditional non-degenerate non-vacuity witness.
-/

public section

namespace Papers.arxiv_2412_07939

/-! ### Actions with Identity, Meaning (Type), and Content (Structural Invariant) -/

/-- An action equipped with its typing (when it is a flow) and its structural invariant
(`main.tex:505`). -/
inductive TypedAction (M X : Type*) : Type _
  | episodic (e : Episodic) (inv : StructuralInvariant X) : TypedAction M X
  | flow (f : TypedFlow M) (inv : StructuralInvariant X) : TypedAction M X

/-- Underlying untyped `Action` of a `TypedAction`. -/
def TypedAction.toAction {M X : Type*} : TypedAction M X → Action
  | .episodic e _ => .episodic e
  | .flow f _ => f.lattice.toAction

/-- Structural invariant $\chi_\alpha$ of a `TypedAction`. -/
def TypedAction.invariant {M X : Type*} : TypedAction M X → StructuralInvariant X
  | .episodic _ inv => inv
  | .flow _ inv => inv

/-- Same-type relation $\alpha \sim \alpha'$ extended to `TypedAction`
(Definition 2.16 applies to flows; episodics are not flows). -/
def TypedAction.SameType {M X : Type*} : TypedAction M X → TypedAction M X → Prop
  | .flow f₁ _, .flow f₂ _ => f₁.SameType f₂
  | _, _ => False

/-- Precedence relation $\alpha \vdash \alpha'$ extended to `TypedAction`
(Definition 2.17 applies to flows; episodics are not flows). -/
def TypedAction.Precedes {M X : Type*} : TypedAction M X → TypedAction M X → Prop
  | .flow f₁ _, .flow f₂ _ => f₁.Precedes f₂
  | _, _ => False

/-- Same type implies precedence on `TypedAction`. -/
theorem TypedAction.SameType.precedes {M X : Type*} {α β : TypedAction M X}
    (h : α.SameType β) : α.Precedes β := by
  cases α <;> cases β
  · exact False.elim h
  · exact False.elim h
  · exact False.elim h
  · exact TypedFlow.SameType.precedes h

/-- A flow and an episodic are never of the same type. -/
theorem TypedAction.not_sameType_flow_episodic {M X : Type*}
    (f : TypedFlow M) (e : Episodic) (inv₁ inv₂ : StructuralInvariant X) :
    ¬(TypedAction.flow f inv₁).SameType (.episodic e inv₂) :=
  id

/-- A flow never precedes an episodic, nor vice versa. -/
theorem TypedAction.not_precedes_flow_episodic {M X : Type*}
    (f : TypedFlow M) (e : Episodic) (inv₁ inv₂ : StructuralInvariant X) :
    ¬(TypedAction.flow f inv₁).Precedes (.episodic e inv₂) ∧
    ¬(TypedAction.episodic e inv₂).Precedes (.flow f inv₁) :=
  ⟨id, id⟩

/-! ### Definition 3.1: Degrees of Entropic Loss (`def:DegreesOfLoss`, `main.tex:507-535`) -/

/-- The five episodic entropy outcomes (Definition 3.1, `def:DegreesOfLoss`,
`main.tex:507-535`). -/
inductive EntropicLoss : Type
  | zero : EntropicLoss
  | one : EntropicLoss
  | twoType : EntropicLoss
  | twoInv : EntropicLoss
  | three : EntropicLoss
  deriving DecidableEq

/-- Numerical degree of entropic loss (`0, 1, 2, 2, 3`, `main.tex:527-532`). -/
def EntropicLoss.degrees : EntropicLoss → ℕ
  | .zero => 0
  | .one => 1
  | .twoType => 2
  | .twoInv => 2
  | .three => 3

/-- The relation $\alpha \leadsto \beta$ between an initial action $\alpha$ and a resulting action
$\alpha'$ for each of the five entropic-loss outcomes (`main.tex:507` and `def:DegreesOfLoss`,
`main.tex:518-532`). -/
def HasEntropicLoss {M X : Type*} (α α' : TypedAction M X) : EntropicLoss → Prop
  | .zero => α = α'
  | .one => α ≠ α' ∧ α.SameType α' ∧ α.invariant = α'.invariant
  | .twoType => α ≠ α' ∧ ¬α.SameType α' ∧ α.invariant = α'.invariant
  | .twoInv => α ≠ α' ∧ α.invariant ≠ α'.invariant ∧ (α.Precedes α' ∨ α'.Precedes α)
  | .three => α ≠ α' ∧ α.invariant ≠ α'.invariant ∧ ¬(α.Precedes α' ∨ α'.Precedes α)

/-- Any action experiences zero degrees of entropic loss when unchanged. -/
theorem hasEntropicLoss_self {M X : Type*} (α : TypedAction M X) :
    HasEntropicLoss α α .zero := by rfl

/-- The five entropic-loss cases form a unique partition of all pairs `(α, α')`
(`main.tex:507-509`). -/
theorem existsUnique_hasEntropicLoss {M X : Type*} (α α' : TypedAction M X) :
    ∃! loss : EntropicLoss, HasEntropicLoss α α' loss := by
  classical
  by_cases heq : α = α'
  · refine ⟨.zero, heq, ?_⟩
    intro loss hloss
    cases loss with
    | zero => rfl
    | one => exact absurd heq hloss.1
    | twoType => exact absurd heq hloss.1
    | twoInv => exact absurd heq hloss.1
    | three => exact absurd heq hloss.1
  · by_cases hinv : α.invariant = α'.invariant
    · by_cases htype : α.SameType α'
      · refine ⟨.one, ⟨heq, htype, hinv⟩, ?_⟩
        intro loss hloss
        cases loss with
        | zero => exact absurd hloss heq
        | one => rfl
        | twoType => exact absurd htype hloss.2.1
        | twoInv => exact absurd hinv hloss.2.1
        | three => exact absurd hinv hloss.2.1
      · refine ⟨.twoType, ⟨heq, htype, hinv⟩, ?_⟩
        intro loss hloss
        cases loss with
        | zero => exact absurd hloss heq
        | one => exact absurd hloss.2.1 htype
        | twoType => rfl
        | twoInv => exact absurd hinv hloss.2.1
        | three => exact absurd hinv hloss.2.1
    · by_cases hprec : α.Precedes α' ∨ α'.Precedes α
      · refine ⟨.twoInv, ⟨heq, hinv, hprec⟩, ?_⟩
        intro loss hloss
        cases loss with
        | zero => exact absurd hloss heq
        | one => exact absurd hloss.2.2 hinv
        | twoType => exact absurd hloss.2.2 hinv
        | twoInv => rfl
        | three => exact absurd hprec hloss.2.2
      · refine ⟨.three, ⟨heq, hinv, hprec⟩, ?_⟩
        intro loss hloss
        cases loss with
        | zero => exact absurd hloss heq
        | one => exact absurd hloss.2.2 hinv
        | twoType => exact absurd hloss.2.2 hinv
        | twoInv => exact absurd hloss.2.2 hprec
        | three => rfl

/-- Three degrees of entropic loss automatically implies $\alpha \nsim \alpha'$, so
`HasEntropicLoss α α' .three` also satisfies the literal condition of `main.tex:523`. -/
theorem HasEntropicLoss.not_sameType_of_three {M X : Type*} {α α' : TypedAction M X}
    (h : HasEntropicLoss α α' .three) : ¬α.SameType α' :=
  fun hs => h.2.2 (Or.inl hs.precedes)

/-- Witness showing that the literal display conditions at `main.tex:522-523` overlap when
"neither precede another" (`main.tex:507`) is omitted: there exist flows `α, α'` with
`α ≠ α'`, `α ≁ α'`, `χ_α ≠ χ_{α'}`, and `α ⊢ α'`. -/
theorem literal_degreesOfLoss_overlap_witness :
    ∃ α α' : TypedAction ℕ ℕ,
      α ≠ α' ∧ ¬α.SameType α' ∧ α.invariant ≠ α'.invariant ∧ α.Precedes α' := by
  let f₁ : TypedFlow ℕ :=
    ⟨singletonLattice (.episodic .omegaStar), Matrix.of (fun _ _ => 0), Matrix.of (fun _ _ => 0)⟩
  let f₂ : TypedFlow ℕ :=
    ⟨pairLattice (.episodic .omegaStar), Matrix.of (fun _ _ => 0), Matrix.of (fun _ _ => 0)⟩
  let α : TypedAction ℕ ℕ := .flow f₁ ⟨.primitive, 2⟩
  let α' : TypedAction ℕ ℕ := .flow f₂ ⟨.primitive, 3⟩
  refine ⟨α, α', ?_, ?_, ?_, ?_⟩
  · intro h
    injection h with _ hinv
    injection hinv with _ hval
    omega
  · intro h
    rw [TypedAction.SameType, TypedFlow.sameType_iff] at h
    rcases h with ⟨_, hcols, _⟩
    change (1 : ℕ) = 2 at hcols
    omega
  · intro h
    injection h with _ hval
    omega
  · rw [TypedAction.Precedes, TypedFlow.precedes_iff]
    refine ⟨0, 0, by decide, by decide, fun _ c => ?_⟩
    exact Fin.elim0 c

/-! ### States, Freeing, References, and Proposition 3.1 (`main.tex:539-575`) -/

/-- A valid cell of a state process lattice: either freed (`ω*`) or allocated (`(ω*  α)`)
(Definition 3.2, `main.tex:539-541`). -/
def IsStateCell (x : Action) : Prop :=
  x = .episodic .omegaStar ∨ ∃ α : Action, x = (pairLattice α).toAction

/-- A **state** is a $1 \times n$ process lattice whose entries are state cells
(Definition 3.2, `main.tex:539-541`). -/
structure IsState (η : ProcessLattice) : Prop where
  /-- A state has a single row. -/
  rows_eq_one : η.rows = 1
  /-- Every entry is either freed (`ω*`) or an allocated cell `(ω*  α)`. -/
  cell_valid : ∀ j : Fin η.cols,
    IsStateCell (η.entries ⟨0, by rw [rows_eq_one]; exact Nat.one_pos⟩ j)

/-- Construct a $1 \times n$ state from optional cell contents (`none ↦ ω*`,
`some α ↦ (ω*  α)`). -/
abbrev stateLattice {n : ℕ} (cells : Fin n → Option Action) : ProcessLattice :=
  ProcessLattice.row n (fun j =>
    match cells j with
    | none => .episodic .omegaStar
    | some α => (pairLattice α).toAction)

/-- Every `stateLattice` satisfies `IsState`. -/
theorem isState_stateLattice {n : ℕ} (cells : Fin n → Option Action) :
    IsState (stateLattice cells) := by
  refine ⟨rfl, fun j => ?_⟩
  cases h : cells j with
  | none => exact Or.inl (by simp [h])
  | some α => exact Or.inr ⟨α, by simp [h]⟩

/-- The completely freed $1 \times n$ state $\begin{pmatrix} \omega^* & \cdots & \omega^*
\end{pmatrix}$. -/
abbrev allFreedState (n : ℕ) : ProcessLattice :=
  ProcessLattice.row n (fun _ => .episodic .omegaStar)

/-- `allFreedState n` satisfies `IsState`. -/
theorem isState_allFreedState (n : ℕ) : IsState (allFreedState n) :=
  ⟨rfl, fun _ => Or.inl rfl⟩

/-- Element `i` of a state $\eta$ is **freed through** $\Lambda$ when
$\widehat{\langle \eta \setminus \Lambda \rangle} = \eta'$ has $i$-th entry $\omega^*$
(Definition 3.3, `main.tex:547-551`). -/
def ElementFreedThrough (η : ProcessLattice) (Λ : ProcessLattice → ProcessLattice)
    (i : Fin η.cols) : Prop :=
  ∃ (η' : ProcessLattice) (hr : η'.rows = 1) (hc : η'.cols = η.cols),
    (η.compose Λ).inspect = .succeed η'.toAction ∧
    η'.entries ⟨0, by omega⟩ ⟨i.val, by omega⟩ = .episodic .omegaStar

/-- A state $\eta$ is **freed through** $\Lambda$ when $\widehat{\langle \eta \setminus \Lambda
\rangle} = (\omega^*\;\cdots\;\omega^*)$ (Definition 3.4, `main.tex:553-555`). -/
def StateFreedThrough (η : ProcessLattice) (Λ : ProcessLattice → ProcessLattice) : Prop :=
  ∃ η' : ProcessLattice,
    (η.compose Λ).inspect = .succeed η'.toAction ∧
    η' = allFreedState η.cols

/-- For any non-empty state (`0 < η.cols`), `StateFreedThrough η Λ` is equivalent to every
element `i` being freed through `Λ` (Definition 3.4, `main.tex:553-555`). -/
theorem stateFreedThrough_iff_forall_elementFreedThrough (η : ProcessLattice)
    (Λ : ProcessLattice → ProcessLattice) (hcols : 0 < η.cols) :
    StateFreedThrough η Λ ↔ ∀ i : Fin η.cols, ElementFreedThrough η Λ i := by
  constructor
  · rintro ⟨η', hinsp, rfl⟩ i
    exact ⟨allFreedState η.cols, rfl, rfl, hinsp, rfl⟩
  · intro hall
    rcases hall ⟨0, hcols⟩ with ⟨η', hrows', hcols', hinsp, _⟩
    refine ⟨η', hinsp, ?_⟩
    refine ProcessLattice.ext hrows' hcols' ?_
    intro r c
    rcases hall ⟨c.val, by omega⟩ with ⟨η₂, _, _, hinsp₂, hfree₂⟩
    have hact : η'.toAction = η₂.toAction := Episode.succeed.inj (hinsp.symm.trans hinsp₂)
    have hEq : η' = η₂ := ProcessLattice.toAction_injective hact
    subst hEq
    have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hcEq : c = ⟨c.val, by omega⟩ := rfl
    rw [hr0, hcEq]
    exact hfree₂

/-- A **reference** $P_\eta[i] = \eta_i$ indexing a slot of an $n$-cell state
(Definition 3.5, `main.tex:557-559`). -/
@[ext]
structure Reference (n : ℕ) : Type where
  /-- Slot index $i \in \{0, \dots, n - 1\}$ read by the reference. -/
  slot : Fin n
  deriving DecidableEq

/-- Evaluate a reference $P$ against a $1 \times n$ state $\eta$, returning
$\eta_{P.\mathrm{slot}}$ (Definition 3.5, `main.tex:558`). -/
def Reference.eval {n : ℕ} (P : Reference n) (η : ProcessLattice)
    (hrows : η.rows = 1) (hcols : η.cols = n) : Action :=
  η.entries ⟨0, by omega⟩ ⟨P.slot.val, by omega⟩

/-- Apply a row of references $(P_1\;\cdots\;P_m)$ to a state lattice $\eta$, yielding
$\eta \setminus (P_1\;\cdots\;P_m) = (P_1(\eta)\;\cdots\;P_m(\eta))$ (`main.tex:567, 574`). -/
def applyRefRow {n m : ℕ} (refs : Fin m → Reference n) (η : ProcessLattice) : ProcessLattice :=
  if h : η.rows = 1 ∧ η.cols = n then
    ProcessLattice.row m (fun k => (refs k).eval η h.1 h.2)
  else
    ProcessLattice.empty

/-- Applying any row of $n$ references to `allFreedState n` yields `allFreedState n`. -/
theorem applyRefRow_allFreedState {n : ℕ} (refs : Fin n → Reference n) :
    (allFreedState n).compose (applyRefRow refs) = allFreedState n := by
  rw [ProcessLattice.compose_eq]
  unfold applyRefRow
  have h : (allFreedState n).rows = 1 ∧ (allFreedState n).cols = n := ⟨rfl, rfl⟩
  split_ifs
  refine ProcessLattice.ext rfl rfl ?_
  intro r c
  rfl

/-- Inspecting the $1 \times 1$ wrapped all-freed state returns $(\omega^*, (\omega^*\;\cdots\;
\omega^*))$ (`main.tex:574`). -/
theorem inspect_singleton_allFreedState (n : ℕ) :
    (singletonLattice (allFreedState n).toAction).inspect =
      .succeed (allFreedState n).toAction := by
  rw [inspect_singletonLattice]
  have hred : reduction (allFreedState n).toAction.inspect = .omegaStar := by
    rw [ProcessLattice.inspect_toAction, reduction_inspect_row_eq_omegaStar_iff]
    intro _
    simp
  simp [hred]

/-- First half of **Proposition 3.1** (`main.tex:566-575`):
if a $1 \times n$ state $\eta$ is freed through $\Lambda$ with $\eta' =
\widehat{\langle \eta \setminus \Lambda \rangle}$, then
$\eta'' = \widehat{\langle (\eta' \setminus (P_1 \cdots P_n)) \rangle} =
(\omega^*\;\cdots\;\omega^*)$. -/
theorem prop_3_1_eval_all_omegaStar {n : ℕ} (η : ProcessLattice)
    (Λ : ProcessLattice → ProcessLattice) (refs : Fin n → Reference n)
    (hcols : η.cols = n) (hfreed : StateFreedThrough η Λ) :
    ∃ η' : ProcessLattice,
      (η.compose Λ).inspect = .succeed η'.toAction ∧
      (singletonLattice (η'.compose (applyRefRow refs)).toAction).inspect =
        .succeed (allFreedState n).toAction := by
  rcases hfreed with ⟨η', hinsp, rfl⟩
  subst hcols
  refine ⟨allFreedState η.cols, hinsp, ?_⟩
  rw [applyRefRow_allFreedState]
  exact inspect_singleton_allFreedState η.cols

/-- Canonical typing and structural-invariant assignment distinguishing compound flows from
primitive episodics (`main.tex:478, 564`). -/
def canonicalTypedAction : Action → TypedAction PUnit PUnit
  | .episodic e => .episodic e ⟨.primitive, PUnit.unit⟩
  | .flow m n E =>
    .flow ⟨⟨m, n, E⟩, Matrix.of (fun _ _ => PUnit.unit), Matrix.of (fun _ _ => PUnit.unit)⟩
      ⟨.intersection, PUnit.unit⟩

/-- **Proposition 3.1** (`main.tex:566-575`), parametric in any typing and structural-invariant
assignment that maps live cell flows `(ω*  α)` to flows, maps `ω*` to an episodic, and assigns
distinct structural invariants to live cells versus the freed sentinel `ω*`. -/
theorem prop_3_1_references_suffer_three_degrees_loss
    {M X : Type*} {n : ℕ}
    (η : ProcessLattice) (Λ : ProcessLattice → ProcessLattice) (refs : Fin n → Reference n)
    (hstate : IsState η) (hcols : η.cols = n)
    (hlive : ∀ i : Fin η.cols,
      η.entries ⟨0, by rw [hstate.rows_eq_one]; exact Nat.one_pos⟩ i ≠ .episodic .omegaStar)
    (hfreed : StateFreedThrough η Λ)
    (toTyped : Action → TypedAction M X)
    (htyped_pair : ∀ α : Action, ∃ (f : TypedFlow M) (inv : StructuralInvariant X),
      toTyped (pairLattice α).toAction = .flow f inv)
    (htyped_omegaStar : ∃ inv₀ : StructuralInvariant X,
      toTyped (.episodic .omegaStar) = .episodic .omegaStar inv₀)
    (hinv_sep : ∀ α : Action,
      (toTyped (pairLattice α).toAction).invariant ≠ (toTyped (.episodic .omegaStar)).invariant) :
    ∃ η' η'' : ProcessLattice,
      (η.compose Λ).inspect = .succeed η'.toAction ∧
      (singletonLattice (η'.compose (applyRefRow refs)).toAction).inspect =
        .succeed η''.toAction ∧
      η'' = allFreedState n ∧
      ∀ k : Fin n,
        HasEntropicLoss
          (toTyped ((refs k).eval η hstate.rows_eq_one hcols))
          (toTyped ((allFreedState n).entries ⟨0, Nat.one_pos⟩ k))
          .three := by
  rcases prop_3_1_eval_all_omegaStar η Λ refs hcols hfreed with ⟨η', hinsp₁, hinsp₂⟩
  refine ⟨η', allFreedState n, hinsp₁, hinsp₂, rfl, fun k => ?_⟩
  let idx : Fin η.cols := ⟨(refs k).slot.val, by omega⟩
  have hcell := hstate.cell_valid idx
  have hnot_star :
      η.entries ⟨0, by rw [hstate.rows_eq_one]; exact Nat.one_pos⟩ idx ≠ .episodic .omegaStar :=
    hlive idx
  have hpair :
      ∃ α : Action, (refs k).eval η hstate.rows_eq_one hcols = (pairLattice α).toAction := by
    rcases hcell with hstar | ⟨α, hα⟩
    · exact absurd hstar hnot_star
    · exact ⟨α, hα⟩
  rcases hpair with ⟨α, heval⟩
  rcases htyped_pair α with ⟨f, inv, hf⟩
  rcases htyped_omegaStar with ⟨inv₀, hstar⟩
  have hpost : (allFreedState n).entries ⟨0, Nat.one_pos⟩ k = .episodic .omegaStar := rfl
  rw [heval, hpost, hf, hstar]
  have hinv_ne : (TypedAction.flow f inv).invariant ≠
      (TypedAction.episodic (M := M) Episodic.omegaStar inv₀).invariant := by
    rw [← hf, ← hstar]
    exact hinv_sep α
  have hne : TypedAction.flow f inv ≠ TypedAction.episodic Episodic.omegaStar inv₀ := by
    intro h
    cases h
  have hnoprec := TypedAction.not_precedes_flow_episodic f Episodic.omegaStar inv inv₀
  unfold HasEntropicLoss
  refine ⟨hne, hinv_ne, ?_⟩
  rintro (hp | hp)
  · exact hnoprec.1 hp
  · exact hnoprec.2 hp

/-- **Proposition 3.1 (canonical specialization)** (`main.tex:566-575`):
instantiating `prop_3_1_references_suffer_three_degrees_loss` with `canonicalTypedAction` yields
$P_k \leadsto \gamma$ (3 degrees of entropic loss) with zero extra typing parameters. -/
theorem prop_3_1_canonical {n : ℕ}
    (η : ProcessLattice) (Λ : ProcessLattice → ProcessLattice) (refs : Fin n → Reference n)
    (hstate : IsState η) (hcols : η.cols = n)
    (hlive : ∀ i : Fin η.cols,
      η.entries ⟨0, by rw [hstate.rows_eq_one]; exact Nat.one_pos⟩ i ≠ .episodic .omegaStar)
    (hfreed : StateFreedThrough η Λ) :
    ∃ η' η'' : ProcessLattice,
      (η.compose Λ).inspect = .succeed η'.toAction ∧
      (singletonLattice (η'.compose (applyRefRow refs)).toAction).inspect =
        .succeed η''.toAction ∧
      η'' = allFreedState n ∧
      ∀ k : Fin n,
        HasEntropicLoss
          (canonicalTypedAction ((refs k).eval η hstate.rows_eq_one hcols))
          (canonicalTypedAction ((allFreedState n).entries ⟨0, Nat.one_pos⟩ k))
          .three := by
  refine prop_3_1_references_suffer_three_degrees_loss η Λ refs hstate hcols hlive hfreed
    canonicalTypedAction ?_ ?_ ?_
  · intro α
    exact ⟨⟨pairLattice α, Matrix.of (fun _ _ => PUnit.unit), Matrix.of (fun _ _ => PUnit.unit)⟩,
      ⟨.intersection, PUnit.unit⟩, rfl⟩
  · exact ⟨⟨.primitive, PUnit.unit⟩, rfl⟩
  · intro α h
    change StructuralInvariant.mk StructureSymbol.intersection PUnit.unit =
      StructuralInvariant.mk StructureSymbol.primitive PUnit.unit at h
    injection h with hsym _
    cases hsym

/-- Unconditional non-degenerate non-vacuity witness for **Proposition 3.1**:
on a concrete 2-cell live state $\eta = ((\omega^*\;\mathbf{2})\;(\omega^*\;\mathbf{3}))$
with distinct references $P_0, P_1$ and a concrete freeing program $\Lambda$, all hypotheses of
Proposition 3.1 hold simultaneously and both references suffer 3 degrees of entropic loss. -/
theorem prop_3_1_nonvacuity :
    ∃ (η : ProcessLattice) (Λ : ProcessLattice → ProcessLattice) (refs : Fin 2 → Reference 2)
      (hstate : IsState η) (hcols : η.cols = 2),
      (∀ i : Fin η.cols,
        η.entries ⟨0, by rw [hstate.rows_eq_one]; exact Nat.one_pos⟩ i ≠ .episodic .omegaStar) ∧
      StateFreedThrough η Λ ∧
      ∀ k : Fin 2,
        HasEntropicLoss
          (canonicalTypedAction ((refs k).eval η hstate.rows_eq_one hcols))
          (canonicalTypedAction ((allFreedState 2).entries ⟨0, Nat.one_pos⟩ k))
          .three := by
  let cells : Fin 2 → Option Action := fun j =>
    if j.val = 0 then some (intLift 2) else some (intLift 3)
  let η : ProcessLattice := stateLattice cells
  let Λ : ProcessLattice → ProcessLattice := fun _ => singletonLattice (allFreedState 2).toAction
  let refs : Fin 2 → Reference 2 := fun k => ⟨k⟩
  have hstate : IsState η := isState_stateLattice cells
  have hcols : η.cols = 2 := rfl
  have hlive : ∀ i : Fin η.cols,
      η.entries ⟨0, by rw [hstate.rows_eq_one]; exact Nat.one_pos⟩ i ≠ .episodic .omegaStar := by
    intro i hi
    dsimp only [η, stateLattice, cells] at hi
    split_ifs at hi <;> cases hi
  have hfreed : StateFreedThrough η Λ := by
    refine ⟨allFreedState 2, ?_, rfl⟩
    rw [ProcessLattice.compose_eq]
    exact inspect_singleton_allFreedState 2
  rcases prop_3_1_canonical η Λ refs hstate hcols hlive hfreed with ⟨_, _, _, _, _, hloss⟩
  exact ⟨η, Λ, refs, hstate, hcols, hlive, hfreed, hloss⟩

end Papers.arxiv_2412_07939

end
