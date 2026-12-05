module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Wolfgang Thomas, "On the
   Boolean Closure of Deterministic Top-Down Tree Automata", arXiv:2401.06596,
   https://arxiv.org/abs/2401.06596, DOI: https://doi.org/10.1142/S0129054123480015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06596.WordDeterminization
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Nondeterministic Parity Tree Automata and Closure Operations

Defines nondeterministic parity tree automata (`NPTA`) over full infinite `Γ`-branching trees
`InfTree Γ A := List Γ → A` together with fully computable closure operations:

- `NPTA.empty`, `NPTA.union`, `NPTA.project`: emptiness, union, and alphabet projection.
- `NPTA.complement`: Rabin's Complementation Theorem via infinite membership parity games,
  `TotalParityGame.positional_determinacy`, and `npwComplementToDPW`.

## Main definitions

- `InfTree`, `branchPrefix`, `NPTA`, `NPTA.IsRun`, `NPTA.Accepts`, `runFrom`.
- `NPTA.empty`, `NPTA.union`, `NPTA.project`, `branchNPW`, `NPTA.complement`.

## Main results

- `NPTA.empty_not_accepts`, `NPTA.union_accepts_iff`, `NPTA.project_accepts_iff`.
- `NPTA.complement_accepts_iff`: Rabin's Complementation Theorem for parity tree automata.
-/

namespace Papers.arxiv_2401_06596

public section

/-! ### Infinite `Γ`-branching trees and nondeterministic parity tree automata -/

/-- A full infinite `Γ`-branching tree labeled by `A` is a map `List Γ → A`. -/
abbrev InfTree (Γ A : Type*) := List Γ → A

/-- The length-`k` prefix of an infinite branch `π : ℕ → Γ`. -/
@[expose] def branchPrefix {Γ : Type*} (π : ℕ → Γ) : ℕ → List Γ
  | 0 => []
  | k + 1 => branchPrefix π k ++ [π k]

/-- Zero-step equation for `branchPrefix`. -/
@[simp] theorem branchPrefix_zero {Γ : Type*} (π : ℕ → Γ) : branchPrefix π 0 = [] :=
  rfl

/-- Successor-step equation for `branchPrefix`. -/
@[simp] theorem branchPrefix_succ {Γ : Type*} (π : ℕ → Γ) (k : ℕ) :
    branchPrefix π (k + 1) = branchPrefix π k ++ [π k] :=
  rfl

/-- A nondeterministic parity tree automaton over infinite `Γ`-branching `A`-labeled trees with
`n` states `Fin n` and `d` priorities `Fin d` (accepting iff along every branch the maximum
infinitely-often priority is even). -/
structure NPTA (Γ A : Type*) (n d : ℕ) where
  /-- Set of initial states at the root `[]`. -/
  init : Finset (Fin n)
  /-- Transition relation: `trans q a δ = true` means state `q` on label `a` may send state `δ γ`
  to child direction `γ`. -/
  trans : Fin n → A → (Γ → Fin n) → Bool
  /-- Priority assignment into `Fin d`. -/
  prio : Fin n → Fin d

/-- A run `ρ : List Γ → Fin n` of `M` on infinite tree `t`. -/
@[expose] def NPTA.IsRun {Γ A : Type*} {n d : ℕ} (M : NPTA Γ A n d)
    (t : InfTree Γ A) (ρ : List Γ → Fin n) : Prop :=
  ρ [] ∈ M.init ∧ ∀ u : List Γ, M.trans (ρ u) (t u) (fun γ => ρ (u ++ [γ])) = true

/-- `M` accepts infinite tree `t` iff it admits a run whose maximum infinitely-often priority along
every infinite branch `π : ℕ → Γ` is even. -/
@[expose] def NPTA.Accepts {Γ A : Type*} {n d : ℕ} (M : NPTA Γ A n d)
    (t : InfTree Γ A) : Prop :=
  ∃ ρ : List Γ → Fin n, M.IsRun t ρ ∧
    ∀ π : ℕ → Γ, ∃ c : Fin d, MaxInfPrio M.prio (fun k => ρ (branchPrefix π k)) c ∧ c.val % 2 = 0

/-- Deterministic top-down run builder from a state-step function `nextDir`. -/
def runFrom {Γ Q : Type*} (nextDir : List Γ → Q → Γ → Q) : List Γ → Q → List Γ → Q
  | _, q, [] => q
  | pref, q, γ :: rest => runFrom nextDir (pref ++ [γ]) (nextDir pref q γ) rest

private theorem runFrom_append {Γ Q : Type*} (nextDir : List Γ → Q → Γ → Q)
    (pref : List Γ) (q : Q) (u v : List Γ) :
    runFrom nextDir pref q (u ++ v) = runFrom nextDir (pref ++ u) (runFrom nextDir pref q u) v := by
  induction u generalizing pref q with
  | nil => simp [runFrom]
  | cons γ rest ih =>
    simp only [List.cons_append, runFrom]
    rw [ih (pref ++ [γ]) (nextDir pref q γ), List.append_assoc]
    rfl

private theorem runFrom_snoc {Γ Q : Type*} (nextDir : List Γ → Q → Γ → Q)
    (q₀ : Q) (u : List Γ) (γ : Γ) :
    runFrom nextDir [] q₀ (u ++ [γ]) = nextDir u (runFrom nextDir [] q₀ u) γ := by
  rw [runFrom_append]; simp [runFrom]

/-- Alternating-play priority correspondence: interleaving `0`-priority Adam moves between
`f k`-priority Eve moves preserves the maximum infinitely-often priority. -/
theorem maxInfPrio_alternating {V : Type*} {d : ℕ}
    (prio : V → Fin (max d 2)) (π : ℕ → V) (f : ℕ → Fin d)
    (hodd : ∀ k, (prio (π (2 * k + 1))).val = (f k).val)
    (heven : ∀ k, (prio (π (2 * k + 2))).val = 0)
    (c : Fin d) :
    MaxInfPrio (fun x : Fin d => x) f c ↔
      MaxInfPrio prio π ⟨c.val, by have := c.isLt; omega⟩ := by
  constructor
  · rintro ⟨hinf, N, hN⟩
    refine ⟨fun K => ?_, 2 * N + 1, fun m hm => ?_⟩
    · rcases hinf K with ⟨k, hk, hfk⟩
      dsimp only at hfk
      refine ⟨2 * k + 1, by omega, Fin.ext ?_⟩
      dsimp only; rw [hodd k, hfk]
    · rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hr_pos : 1 ≤ r := by omega
        have hm_eq : m = 2 * (r - 1) + 2 := by omega
        rw [hm_eq]; simp only [Fin.le_def, heven]; exact Nat.zero_le _
      · have hr_ge : N ≤ r := by omega
        rw [hr]; simp only [Fin.le_def, hodd]
        exact hN r hr_ge
  · rintro ⟨hinf, M, hM⟩
    have hbound : ∀ k ≥ M, f k ≤ c := by
      intro k hk
      have h1 := hM (2 * k + 1) (by omega)
      simp only [Fin.le_def, hodd] at h1
      exact h1
    refine ⟨fun K => ?_, M, hbound⟩
    by_cases hc0 : c.val = 0
    · refine ⟨max K M, le_max_left _ _, Fin.ext ?_⟩
      have hle := hbound (max K M) (le_max_right _ _)
      simp only [Fin.le_def] at hle; dsimp only; omega
    · rcases hinf (2 * K + 1) with ⟨m, hm, hpm⟩
      rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hr_pos : 1 ≤ r := by omega
        have hm_eq : m = 2 * (r - 1) + 2 := by omega
        have h0 := congrArg Fin.val hpm
        dsimp only at h0; rw [hm_eq, heven] at h0
        exact absurd h0.symm hc0
      · refine ⟨r, by omega, Fin.ext ?_⟩
        have h1 := congrArg Fin.val hpm
        dsimp only at h1; rw [hr, hodd] at h1
        exact h1

/-! ### Closure under emptiness, union, and projection -/

/-- The empty `NPTA` recognizing no infinite trees. -/
def NPTA.empty (Γ A : Type*) : NPTA Γ A 0 1 where
  init := ∅
  trans q := q.elim0
  prio q := q.elim0

/-- `NPTA.empty` rejects every infinite tree. -/
theorem NPTA.empty_not_accepts {Γ A : Type*} (t : InfTree Γ A) :
    ¬ (NPTA.empty Γ A).Accepts t := by
  rintro ⟨ρ, _, _⟩
  exact (ρ []).elim0

/-- Computable union of two parity tree automata. -/
def NPTA.union {Γ A : Type*} [Fintype Γ] [DecidableEq Γ] {n₁ d₁ n₂ d₂ : ℕ}
    (M₁ : NPTA Γ A n₁ d₁) (M₂ : NPTA Γ A n₂ d₂) : NPTA Γ A (n₁ + n₂) (max d₁ d₂) where
  init :=
    M₁.init.image (fun q => finSumFinEquiv (Sum.inl q)) ∪
    M₂.init.image (fun q => finSumFinEquiv (Sum.inr q))
  trans s a δ :=
    match finSumFinEquiv.symm s with
    | Sum.inl q₁ =>
        decide (∃ δ₁ : Γ → Fin n₁,
          (∀ γ, δ γ = finSumFinEquiv (Sum.inl (δ₁ γ))) ∧ M₁.trans q₁ a δ₁ = true)
    | Sum.inr q₂ =>
        decide (∃ δ₂ : Γ → Fin n₂,
          (∀ γ, δ γ = finSumFinEquiv (Sum.inr (δ₂ γ))) ∧ M₂.trans q₂ a δ₂ = true)
  prio s :=
    match finSumFinEquiv.symm s with
    | Sum.inl q₁ => Fin.castLE (le_max_left d₁ d₂) (M₁.prio q₁)
    | Sum.inr q₂ => Fin.castLE (le_max_right d₁ d₂) (M₂.prio q₂)

/-- Correctness of `NPTA.union`: `(M₁.union M₂).Accepts t ↔ M₁.Accepts t ∨ M₂.Accepts t`. -/
theorem NPTA.union_accepts_iff {Γ A : Type*} [Fintype Γ] [DecidableEq Γ] {n₁ d₁ n₂ d₂ : ℕ}
    (M₁ : NPTA Γ A n₁ d₁) (M₂ : NPTA Γ A n₂ d₂) (t : InfTree Γ A) :
    (M₁.union M₂).Accepts t ↔ M₁.Accepts t ∨ M₂.Accepts t := by
  constructor
  · rintro ⟨ρ, ⟨hρ0, hρstep⟩, hρacc⟩
    dsimp only [NPTA.union] at hρ0
    rcases Finset.mem_union.mp hρ0 with hL | hR
    · rcases Finset.mem_image.mp hL with ⟨q₀, hq₀, hEq0⟩
      have hallL : ∀ u : List Γ, ∃ q₁ : Fin n₁, ρ u = finSumFinEquiv (Sum.inl q₁) := by
        intro u
        induction u using List.reverseRecOn with
        | nil => exact ⟨q₀, hEq0.symm⟩
        | append_singleton u γ ih =>
          rcases ih with ⟨q₁, hqu⟩
          have hst := hρstep u
          dsimp only [NPTA.union] at hst
          rw [hqu, Equiv.symm_apply_apply, decide_eq_true_eq] at hst
          rcases hst with ⟨δ₁, hδ, _⟩
          exact ⟨δ₁ γ, hδ γ⟩
      choose ρ₁ hρ₁ using hallL
      refine Or.inl ⟨ρ₁, ⟨?_, fun u => ?_⟩, fun π => ?_⟩
      · have h0 : finSumFinEquiv (Sum.inl (ρ₁ [])) = finSumFinEquiv (Sum.inl q₀) :=
          (hρ₁ []).symm.trans hEq0.symm
        have := Sum.inl.inj (finSumFinEquiv.injective h0)
        rwa [this]
      · have hst := hρstep u
        dsimp only [NPTA.union] at hst
        rw [hρ₁ u, Equiv.symm_apply_apply, decide_eq_true_eq] at hst
        rcases hst with ⟨δ₁, hδ, htr⟩
        have hδ_eq : δ₁ = fun γ => ρ₁ (u ++ [γ]) := by
          funext γ
          have h1 := (hδ γ).symm.trans (hρ₁ (u ++ [γ]))
          exact Sum.inl.inj (finSumFinEquiv.injective h1)
        rwa [← hδ_eq]
      · rcases hρacc π with ⟨c, ⟨hcinf, N, hcN⟩, hcev⟩
        have hpr : ∀ k, (M₁.union M₂).prio (ρ (branchPrefix π k)) =
            Fin.castLE (le_max_left d₁ d₂) (M₁.prio (ρ₁ (branchPrefix π k))) := by
          intro k; dsimp only [NPTA.union]; rw [hρ₁, Equiv.symm_apply_apply]
        rcases hcinf 0 with ⟨k₀, _, hk₀⟩
        have hc_lt : c.val < d₁ := by
          have h1 := congrArg Fin.val hk₀
          dsimp only at h1; rw [hpr k₀] at h1
          have := (M₁.prio (ρ₁ (branchPrefix π k₀))).isLt
          dsimp only [Fin.castLE] at h1; omega
        refine ⟨⟨c.val, hc_lt⟩, ⟨fun K => ?_, N, fun k hk => ?_⟩, hcev⟩
        · rcases hcinf K with ⟨k, hk, heq⟩
          refine ⟨k, hk, Fin.ext ?_⟩
          have h1 := congrArg Fin.val heq
          dsimp only at h1; rw [hpr k] at h1; exact h1
        · have h1 := hcN k hk
          rw [hpr k] at h1; exact h1
    · rcases Finset.mem_image.mp hR with ⟨q₀, hq₀, hEq0⟩
      have hallR : ∀ u : List Γ, ∃ q₂ : Fin n₂, ρ u = finSumFinEquiv (Sum.inr q₂) := by
        intro u
        induction u using List.reverseRecOn with
        | nil => exact ⟨q₀, hEq0.symm⟩
        | append_singleton u γ ih =>
          rcases ih with ⟨q₂, hqu⟩
          have hst := hρstep u
          dsimp only [NPTA.union] at hst
          rw [hqu, Equiv.symm_apply_apply, decide_eq_true_eq] at hst
          rcases hst with ⟨δ₂, hδ, _⟩
          exact ⟨δ₂ γ, hδ γ⟩
      choose ρ₂ hρ₂ using hallR
      refine Or.inr ⟨ρ₂, ⟨?_, fun u => ?_⟩, fun π => ?_⟩
      · have h0 : finSumFinEquiv (Sum.inr (ρ₂ [])) = finSumFinEquiv (Sum.inr q₀) :=
          (hρ₂ []).symm.trans hEq0.symm
        have := Sum.inr.inj (finSumFinEquiv.injective h0)
        rwa [this]
      · have hst := hρstep u
        dsimp only [NPTA.union] at hst
        rw [hρ₂ u, Equiv.symm_apply_apply, decide_eq_true_eq] at hst
        rcases hst with ⟨δ₂, hδ, htr⟩
        have hδ_eq : δ₂ = fun γ => ρ₂ (u ++ [γ]) := by
          funext γ
          have h1 := (hδ γ).symm.trans (hρ₂ (u ++ [γ]))
          exact Sum.inr.inj (finSumFinEquiv.injective h1)
        rwa [← hδ_eq]
      · rcases hρacc π with ⟨c, ⟨hcinf, N, hcN⟩, hcev⟩
        have hpr : ∀ k, (M₁.union M₂).prio (ρ (branchPrefix π k)) =
            Fin.castLE (le_max_right d₁ d₂) (M₂.prio (ρ₂ (branchPrefix π k))) := by
          intro k; dsimp only [NPTA.union]; rw [hρ₂, Equiv.symm_apply_apply]
        rcases hcinf 0 with ⟨k₀, _, hk₀⟩
        have hc_lt : c.val < d₂ := by
          have h1 := congrArg Fin.val hk₀
          dsimp only at h1; rw [hpr k₀] at h1
          have := (M₂.prio (ρ₂ (branchPrefix π k₀))).isLt
          dsimp only [Fin.castLE] at h1; omega
        refine ⟨⟨c.val, hc_lt⟩, ⟨fun K => ?_, N, fun k hk => ?_⟩, hcev⟩
        · rcases hcinf K with ⟨k, hk, heq⟩
          refine ⟨k, hk, Fin.ext ?_⟩
          have h1 := congrArg Fin.val heq
          dsimp only at h1; rw [hpr k] at h1; exact h1
        · have h1 := hcN k hk
          rw [hpr k] at h1; exact h1
  · rintro (⟨ρ₁, ⟨h0, hstep⟩, hacc⟩ | ⟨ρ₂, ⟨h0, hstep⟩, hacc⟩)
    · refine ⟨fun u => finSumFinEquiv (Sum.inl (ρ₁ u)), ⟨?_, fun u => ?_⟩, fun π => ?_⟩
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨ρ₁ [], h0, rfl⟩))
      · dsimp only [NPTA.union]
        rw [Equiv.symm_apply_apply, decide_eq_true_eq]
        exact ⟨fun γ => ρ₁ (u ++ [γ]), fun _ => rfl, hstep u⟩
      · rcases hacc π with ⟨c, ⟨hcinf, N, hcN⟩, hcev⟩
        refine ⟨Fin.castLE (le_max_left d₁ d₂) c, ⟨fun K => ?_, N, fun k hk => ?_⟩, hcev⟩
        · rcases hcinf K with ⟨k, hk, heq⟩
          refine ⟨k, hk, ?_⟩
          dsimp only [NPTA.union]; rw [Equiv.symm_apply_apply]
          exact congrArg (Fin.castLE (le_max_left d₁ d₂)) heq
        · dsimp only [NPTA.union]; rw [Equiv.symm_apply_apply]; exact hcN k hk
    · refine ⟨fun u => finSumFinEquiv (Sum.inr (ρ₂ u)), ⟨?_, fun u => ?_⟩, fun π => ?_⟩
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨ρ₂ [], h0, rfl⟩))
      · dsimp only [NPTA.union]
        rw [Equiv.symm_apply_apply, decide_eq_true_eq]
        exact ⟨fun γ => ρ₂ (u ++ [γ]), fun _ => rfl, hstep u⟩
      · rcases hacc π with ⟨c, ⟨hcinf, N, hcN⟩, hcev⟩
        refine ⟨Fin.castLE (le_max_right d₁ d₂) c, ⟨fun K => ?_, N, fun k hk => ?_⟩, hcev⟩
        · rcases hcinf K with ⟨k, hk, heq⟩
          refine ⟨k, hk, ?_⟩
          dsimp only [NPTA.union]; rw [Equiv.symm_apply_apply]
          exact congrArg (Fin.castLE (le_max_right d₁ d₂)) heq
        · dsimp only [NPTA.union]; rw [Equiv.symm_apply_apply]; exact hcN k hk

/-- Computable projection of an `NPTA` over `A × B` onto the first component `A`. -/
def NPTA.project {Γ A B : Type*} [Fintype B] {n d : ℕ} (M : NPTA Γ (A × B) n d) :
    NPTA Γ A n d where
  init := M.init
  trans q a δ := decide (∃ b : B, M.trans q (a, b) δ = true)
  prio := M.prio

/-- Correctness of `NPTA.project`: `M.project` accepts `t` iff `t` extends to a tree accepted by
`M`. -/
theorem NPTA.project_accepts_iff {Γ A B : Type*} [Fintype B] {n d : ℕ}
    (M : NPTA Γ (A × B) n d) (t : InfTree Γ A) :
    M.project.Accepts t ↔ ∃ tB : InfTree Γ B, M.Accepts (fun u => (t u, tB u)) := by
  constructor
  · rintro ⟨ρ, ⟨h0, hstep⟩, hacc⟩
    have hex : ∀ u : List Γ, ∃ b : B, M.trans (ρ u) (t u, b) (fun γ => ρ (u ++ [γ])) = true := by
      intro u
      have := hstep u
      dsimp only [NPTA.project] at this
      exact decide_eq_true_eq.mp this
    choose tB htB using hex
    exact ⟨tB, ρ, ⟨h0, htB⟩, hacc⟩
  · rintro ⟨tB, ρ, ⟨h0, hstep⟩, hacc⟩
    refine ⟨ρ, ⟨h0, fun u => ?_⟩, hacc⟩
    dsimp only [NPTA.project]
    exact decide_eq_true_eq.mpr ⟨tB u, hstep u⟩

/-! ### Complementation of parity tree automata (Rabin's Complementation Theorem) -/

/-- Branch-checking `NPW` over alphabet `A × ((Γ → Fin n) → Γ) × Γ`: accepts an infinite branch
word `k ↦ (a_k, f_k, γ_k)` iff there is an accepting run of `M` consistent with Adam's direction
selector `f_k` along direction `γ_k`. -/
def branchNPW {Γ A : Type*} [Fintype Γ] [DecidableEq Γ] {n d : ℕ} (M : NPTA Γ A n d) :
    NPW (A × ((Γ → Fin n) → Γ) × Γ) n d where
  init := M.init
  step q x :=
    Finset.univ.filter fun q' : Fin n =>
      ∃ δ : Γ → Fin n, M.trans q x.1 δ = true ∧ x.2.1 δ = x.2.2 ∧ δ x.2.2 = q'
  prio := M.prio

/-- Vertices of the infinite membership parity game for `M : NPTA Γ A n d` on tree `t`. -/
private abbrev MemVertex (Γ : Type*) (n : ℕ) :=
  Option ((List Γ × Fin n) ⊕ (List Γ × (Γ → Fin n)) ⊕ Unit)

private noncomputable def memGame {Γ A : Type*} {n d : ℕ} (hΓ : Nonempty Γ) (M : NPTA Γ A n d)
    (t : InfTree Γ A) : TotalParityGame (MemVertex Γ n) (max d 2) where
  owner
    | none => false
    | some (Sum.inl _) => false
    | some (Sum.inr (Sum.inl _)) => true
    | some (Sum.inr (Sum.inr ())) => true
  edge v w :=
    match v with
    | none =>
        if M.init.Nonempty then ∃ q₀ ∈ M.init, w = some (Sum.inl ([], q₀))
        else w = some (Sum.inr (Sum.inr ()))
    | some (Sum.inl (u, q)) =>
        @ite Prop (∃ δ : Γ → Fin n, M.trans q (t u) δ = true) (Classical.propDecidable _)
          (∃ δ : Γ → Fin n, M.trans q (t u) δ = true ∧ w = some (Sum.inr (Sum.inl (u, δ))))
          (w = some (Sum.inr (Sum.inr ())))
    | some (Sum.inr (Sum.inl (u, δ))) =>
        ∃ γ : Γ, w = some (Sum.inl (u ++ [γ], δ γ))
    | some (Sum.inr (Sum.inr ())) =>
        w = some (Sum.inr (Sum.inr ()))
  prio
    | none => ⟨0, by omega⟩
    | some (Sum.inl (_, q)) => Fin.castLE (le_max_left d 2) (M.prio q)
    | some (Sum.inr (Sum.inl _)) => ⟨0, by omega⟩
    | some (Sum.inr (Sum.inr ())) => ⟨1, by omega⟩
  total v := by
    classical
    cases v with
      | none =>
        by_cases hne : M.init.Nonempty
        · rcases hne with ⟨q₀, hq₀⟩
          have hne' : M.init.Nonempty := ⟨q₀, hq₀⟩
          exact ⟨some (Sum.inl ([], q₀)), by simp only [hne', ↓reduceIte]; exact ⟨q₀, hq₀, rfl⟩⟩
        · exact ⟨some (Sum.inr (Sum.inr ())), by simp only [hne, ↓reduceIte]⟩
      | some s =>
        rcases s with ⟨u, q⟩ | (⟨u, δ⟩ | ⟨⟩)
        · by_cases hex : ∃ δ : Γ → Fin n, M.trans q (t u) δ = true
          · rcases hex with ⟨δ, hδ⟩
            have hex' : ∃ δ : Γ → Fin n, M.trans q (t u) δ = true := ⟨δ, hδ⟩
            exact ⟨some (Sum.inr (Sum.inl (u, δ))),
              by simp only [hex', ↓reduceIte]; exact ⟨δ, hδ, rfl⟩⟩
          · exact ⟨some (Sum.inr (Sum.inr ())), by simp only [hex, ↓reduceIte]⟩
        · rcases hΓ with ⟨γ₀⟩
          exact ⟨some (Sum.inl (u ++ [γ₀], δ γ₀)), ⟨γ₀, rfl⟩⟩
        · exact ⟨some (Sum.inr (Sum.inr ())), rfl⟩

private theorem memGame_sink_loses {Γ A : Type*} {n d : ℕ} (hΓ : Nonempty Γ)
    (M : NPTA Γ A n d) (t : InfTree Γ A) {π : ℕ → MemVertex Γ n}
    (hplay : (memGame hΓ M t).IsPlay π) {k : ℕ} (hsink : π k = some (Sum.inr (Sum.inr ()))) :
    (memGame hΓ M t).ParityWins true π := by
  have hstay : ∀ m ≥ k, π m = some (Sum.inr (Sum.inr ())) := by
    intro m hm
    rcases Nat.exists_eq_add_of_le hm with ⟨r, rfl⟩
    clear hm
    induction r with
    | zero => exact hsink
    | succ r ih =>
      have he := hplay (k + r)
      rw [ih] at he
      exact he
  refine ⟨⟨1, by omega⟩, ⟨fun N => ⟨max N k, le_max_left _ _, ?_⟩, k, fun m hm => ?_⟩, by simp⟩
  · dsimp only; rw [hstay (max N k) (le_max_right _ _)]; rfl
  · rw [hstay m hm]; exact le_rfl

private theorem memGame_eveWins_iff {Γ A : Type*} {n d : ℕ} (hΓ : Nonempty Γ)
    (M : NPTA Γ A n d) (t : InfTree Γ A) :
    (memGame hΓ M t).PlayerWins false none ↔ M.Accepts t := by
  classical
  let G := memGame hΓ M t
  constructor
  · rintro ⟨σ, hstrat, hwin⟩
    let Reach (v : MemVertex Γ n) : Prop :=
      ∃ (m : ℕ) (p : ℕ → MemVertex Γ n), p 0 = none ∧ p m = v ∧
        (∀ i < m, G.edge (p i) (p (i + 1)) ∧ (G.owner (p i) = false → p (i + 1) = σ (p i)))
    have hreach_step : ∀ {v w}, Reach v → G.edge v w → (G.owner v = false → w = σ v) → Reach w := by
      rintro v w ⟨m, p, hp0, hpm, hpstep⟩ hvw hown
      refine ⟨m + 1, fun i => if i ≤ m then p i else w, by simp [hp0],
        by simp, fun i hi => ?_⟩
      by_cases heq : i = m
      · subst heq; simp only [le_refl, Nat.not_succ_le_self, ↓reduceIte, hpm]; exact ⟨hvw, hown⟩
      · have hlt : i < m := by omega
        simp only [le_of_lt hlt, show i + 1 ≤ m by omega, ↓reduceIte]
        exact hpstep i hlt
    have hnot_sink : ∀ {v}, Reach v → v ≠ some (Sum.inr (Sum.inr ())) := by
      rintro v ⟨m, p, hp0, hpm, hpstep⟩ hvsink
      subst hvsink
      let play : ℕ → MemVertex Γ n := fun i => if i ≤ m then p i else some (Sum.inr (Sum.inr ()))
      have hplay_fol : G.FollowsStrategy false σ play := by
        refine ⟨fun i => ?_, fun i hown => ?_⟩
        · by_cases hi : i < m
          · dsimp only [play]; simp only [le_of_lt hi, show i + 1 ≤ m by omega, ↓reduceIte]
            exact (hpstep i hi).1
          · by_cases hi' : i = m
            · subst hi'; dsimp only [play]
              simp only [le_refl, Nat.not_succ_le_self, ↓reduceIte, hpm]; rfl
            · have hgt : ¬ i ≤ m := by omega
              have hgt1 : ¬ i + 1 ≤ m := by omega
              dsimp only [play]; simp only [hgt, hgt1, ↓reduceIte]; rfl
        · by_cases hi : i < m
          · dsimp only [play] at hown ⊢
            simp only [le_of_lt hi, show i + 1 ≤ m by omega, ↓reduceIte] at hown ⊢
            exact (hpstep i hi).2 hown
          · by_cases hi' : i = m
            · subst hi'; dsimp only [play] at hown
              simp only [le_refl, ↓reduceIte, hpm] at hown
              cases hown
            · have hgt : ¬ i ≤ m := by omega
              dsimp only [play] at hown
              simp only [hgt, ↓reduceIte] at hown
              cases hown
      have hEve : G.ParityWins false play := hwin play (by simp [play, hp0]) hplay_fol
      have hAdam : G.ParityWins true play :=
        memGame_sink_loses hΓ M t hplay_fol.1 (k := m) (by simp [play, hpm])
      exact (G.parityWins_not_iff false play).mp hAdam hEve
    have hreach0 : Reach none :=
      ⟨0, fun _ => none, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    have hσ0_edge : G.edge none (σ none) := hstrat none rfl
    have hσ0_reach : Reach (σ none) := hreach_step hreach0 hσ0_edge (fun _ => rfl)
    have hinit_ne : M.init.Nonempty := by
      by_contra hemp
      have h1 : σ none = some (Sum.inr (Sum.inr ())) := by
        dsimp only [G, memGame] at hσ0_edge
        simp only [hemp, ↓reduceIte] at hσ0_edge; exact hσ0_edge
      exact hnot_sink hσ0_reach h1
    have hσ0_spec : ∃ q₀ ∈ M.init, σ none = some (Sum.inl ([], q₀)) := by
      dsimp only [G, memGame] at hσ0_edge; simp only [hinit_ne, ↓reduceIte] at hσ0_edge
      exact hσ0_edge
    rcases hσ0_spec with ⟨q₀, hq₀_init, hσ0_eq⟩
    have heve_move : ∀ u q, Reach (some (Sum.inl (u, q))) →
        ∃ δ : Γ → Fin n, M.trans q (t u) δ = true ∧
          σ (some (Sum.inl (u, q))) = some (Sum.inr (Sum.inl (u, δ))) := by
      intro u q hr
      have he := hstrat (some (Sum.inl (u, q))) rfl
      have hr' := hreach_step hr he (fun _ => rfl)
      by_cases hex : ∃ δ : Γ → Fin n, M.trans q (t u) δ = true
      · dsimp only [G, memGame] at he; simp only [hex, ↓reduceIte] at he; exact he
      · dsimp only [G, memGame] at he; simp only [hex, ↓reduceIte] at he
        exact (hnot_sink hr' he).elim
    let nextDir (u : List Γ) (q : Fin n) (γ : Γ) : Fin n :=
      if hr : Reach (some (Sum.inl (u, q))) then (heve_move u q hr).choose γ else q₀
    let ρ : List Γ → Fin n := runFrom nextDir [] q₀
    have hρ_snoc : ∀ u γ, ρ (u ++ [γ]) = nextDir u (ρ u) γ := fun u γ => runFrom_snoc nextDir q₀ u γ
    have hρ_reach : ∀ u : List Γ, Reach (some (Sum.inl (u, ρ u))) := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        have : ρ [] = q₀ := rfl
        rw [this, ← hσ0_eq]; exact hσ0_reach
      | append_singleton u γ ih =>
        have hstep_eq : ρ (u ++ [γ]) = (heve_move u (ρ u) ih).choose γ := by
          rw [hρ_snoc]; dsimp only [nextDir]; simp only [ih, ↓reduceDIte]
        have hspec := (heve_move u (ρ u) ih).choose_spec
        have h1 : Reach (some (Sum.inr (Sum.inl (u, (heve_move u (ρ u) ih).choose)))) := by
          rw [← hspec.2]
          exact hreach_step ih (hstrat _ rfl) (fun _ => rfl)
        rw [hstep_eq]
        exact hreach_step h1 ⟨γ, rfl⟩ (fun h => by cases h)
    refine ⟨ρ, ⟨hq₀_init, fun u => ?_⟩, fun π => ?_⟩
    · have hspec := (heve_move u (ρ u) (hρ_reach u)).choose_spec
      have hfn : (fun γ => ρ (u ++ [γ])) = (heve_move u (ρ u) (hρ_reach u)).choose := by
        funext γ; rw [hρ_snoc]; dsimp only [nextDir]; simp only [hρ_reach u, ↓reduceDIte]
      rw [hfn]; exact hspec.1
    · let δAt (k : ℕ) : Γ → Fin n :=
        (heve_move (branchPrefix π k) (ρ (branchPrefix π k)) (hρ_reach _)).choose
      let play : ℕ → MemVertex Γ n := fun m =>
        match m with
        | 0 => none
        | m' + 1 =>
            if m' % 2 = 0 then
              some (Sum.inl (branchPrefix π (m' / 2), ρ (branchPrefix π (m' / 2))))
            else some (Sum.inr (Sum.inl (branchPrefix π (m' / 2), δAt (m' / 2))))
      have hplay_odd : ∀ k, play (2 * k + 1) =
          some (Sum.inl (branchPrefix π k, ρ (branchPrefix π k))) := by
        intro k; dsimp only [play]
        have h1 : (2 * k) % 2 = 0 := by omega
        have h2 : (2 * k) / 2 = k := by omega
        simp only [h1, h2, ↓reduceIte]
      have hplay_even : ∀ k, play (2 * k + 2) =
          some (Sum.inr (Sum.inl (branchPrefix π k, δAt k))) := by
        intro k; dsimp only [play]
        have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
        have h2 : (2 * k + 1) / 2 = k := by omega
        simp only [h1, h2, ↓reduceIte]
      have hfol : G.FollowsStrategy false σ play := by
        refine ⟨fun m => ?_, fun m hown => ?_⟩
        · cases m with
          | zero =>
            rw [show play 0 = none from rfl, hplay_odd 0, branchPrefix, show ρ [] = q₀ from rfl,
              ← hσ0_eq]
            exact hσ0_edge
          | succ m' =>
            rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · rw [show k + k + 1 = 2 * k + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
                hplay_odd k, hplay_even k]
              have hspec := (heve_move (branchPrefix π k) (ρ (branchPrefix π k))
                (hρ_reach _)).choose_spec
              rw [← hspec.2]; exact hstrat _ rfl
            · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
                show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, hplay_even k, hplay_odd (k + 1)]
              refine ⟨π k, ?_⟩
              have hρ_next : ρ (branchPrefix π (k + 1)) = δAt k (π k) := by
                dsimp only [branchPrefix, δAt]; rw [hρ_snoc]; dsimp only [nextDir]
                simp only [hρ_reach _, ↓reduceDIte]
              rw [hρ_next]; rfl
        · cases m with
          | zero =>
            rw [show play 0 = none from rfl, hplay_odd 0, branchPrefix, show ρ [] = q₀ from rfl,
              hσ0_eq]
          | succ m' =>
            rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · rw [show k + k + 1 = 2 * k + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
                hplay_odd k, hplay_even k]
              exact (heve_move (branchPrefix π k) (ρ (branchPrefix π k))
                (hρ_reach _)).choose_spec.2.symm
            · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, hplay_even k] at hown
              cases hown
      rcases hwin play rfl hfol with ⟨cG, hcG_max, hcG_par⟩
      have hodd_pr : ∀ k, (G.prio (play (2 * k + 1))).val =
          (M.prio (ρ (branchPrefix π k))).val := fun k => by rw [hplay_odd k]; rfl
      have heven_pr : ∀ k, (G.prio (play (2 * k + 2))).val = 0 := fun k => by
        rw [hplay_even k]; rfl
      rcases exists_unique_maxInfPrio M.prio (fun k => ρ (branchPrefix π k)) with ⟨c, hc_max, _⟩
      have hc_alt := (maxInfPrio_alternating G.prio play (fun k => M.prio (ρ (branchPrefix π k)))
        hodd_pr heven_pr c).mp hc_max
      have hcG_eq : cG = ⟨c.val, by have := c.isLt; omega⟩ :=
        (exists_unique_maxInfPrio G.prio play).unique hcG_max hc_alt
      subst hcG_eq
      have hnot_odd : ¬ c.val % 2 = 1 := fun h => by have := hcG_par.mp h; cases this
      exact ⟨c, hc_max, by omega⟩
  · rintro ⟨ρ, ⟨hρ0, hρstep⟩, hρacc⟩
    let σ : MemVertex Γ n → MemVertex Γ n := fun v =>
      match v with
      | none => some (Sum.inl ([], ρ []))
      | some (Sum.inl (u, q)) =>
          if q = ρ u then some (Sum.inr (Sum.inl (u, fun γ => ρ (u ++ [γ]))))
          else (G.total (some (Sum.inl (u, q)))).choose
      | v' => (G.total v').choose
    refine ⟨σ, fun v hown => ?_, fun play hplay0 hfol => ?_⟩
    · cases v with
      | none =>
        dsimp only [σ, G, memGame]
        have hne : M.init.Nonempty := ⟨ρ [], hρ0⟩
        simp only [hne, ↓reduceIte]
        exact ⟨ρ [], hρ0, rfl⟩
      | some s =>
        rcases s with ⟨u, q⟩ | (⟨u, δ⟩ | ⟨⟩)
        · dsimp only [σ]
          by_cases hq : q = ρ u
          · subst hq; simp only [↓reduceIte]; dsimp only [G, memGame]
            have hex : ∃ δ : Γ → Fin n, M.trans (ρ u) (t u) δ = true :=
              ⟨fun γ => ρ (u ++ [γ]), hρstep u⟩
            simp only [hex, ↓reduceIte]
            exact ⟨fun γ => ρ (u ++ [γ]), hρstep u, rfl⟩
          · simp only [hq, ↓reduceIte]; exact (G.total _).choose_spec
        · cases hown
        · cases hown
    · have hstep_play : ∀ k, ∃ u : List Γ,
          play (2 * k + 1) = some (Sum.inl (u, ρ u)) ∧
          play (2 * k + 2) = some (Sum.inr (Sum.inl (u, fun γ => ρ (u ++ [γ])))) ∧
          ∃ γ : Γ, play (2 * (k + 1) + 1) = some (Sum.inl (u ++ [γ], ρ (u ++ [γ]))) := by
        intro k
        have h1 : ∃ u : List Γ, play (2 * k + 1) = some (Sum.inl (u, ρ u)) := by
          induction k with
          | zero =>
            have h0 := hfol.2 0 (by rw [hplay0]; rfl)
            rw [hplay0] at h0; exact ⟨[], h0⟩
          | succ k ih =>
            rcases ih with ⟨u, hu⟩
            have h2 := hfol.2 (2 * k + 1) (by rw [hu]; rfl)
            rw [hu] at h2; dsimp only [σ] at h2; simp only [↓reduceIte] at h2
            have h3 := hfol.1 (2 * k + 2)
            rw [h2] at h3
            rcases h3 with ⟨γ, hγ⟩
            exact ⟨u ++ [γ], hγ⟩
        rcases h1 with ⟨u, hu⟩
        have h2 := hfol.2 (2 * k + 1) (by rw [hu]; rfl)
        rw [hu] at h2; dsimp only [σ] at h2; simp only [↓reduceIte] at h2
        have h3 := hfol.1 (2 * k + 2)
        rw [h2] at h3
        rcases h3 with ⟨γ, hγ⟩
        exact ⟨u, hu, h2, γ, hγ⟩
      let uSeq (k : ℕ) : List Γ := (hstep_play k).choose
      let π (k : ℕ) : Γ := (hstep_play k).choose_spec.2.2.choose
      have hu_eq : ∀ k, uSeq k = branchPrefix π k := by
        intro k
        induction k with
        | zero =>
          have h0 := hfol.2 0 (by rw [hplay0]; rfl)
          rw [hplay0] at h0
          have h1 := (hstep_play 0).choose_spec.1
          have hEq := h0.symm.trans h1
          exact (Prod.mk.inj (Sum.inl.inj (Option.some.inj hEq))).1.symm
        | succ k ih =>
          have hprev := (hstep_play k).choose_spec.2.2.choose_spec
          have hcur := (hstep_play (k + 1)).choose_spec.1
          have hEq := hprev.symm.trans hcur
          have hu' : uSeq (k + 1) = uSeq k ++ [π k] :=
            (Prod.mk.inj (Sum.inl.inj (Option.some.inj hEq))).1.symm
          rw [hu', ih]; rfl
      have hodd_pr : ∀ k, (G.prio (play (2 * k + 1))).val =
          (M.prio (ρ (branchPrefix π k))).val := by
        intro k
        have h1 := (hstep_play k).choose_spec.1
        change play (2 * k + 1) = some (Sum.inl (uSeq k, ρ (uSeq k))) at h1
        rw [h1, hu_eq k]; rfl
      have heven_pr : ∀ k, (G.prio (play (2 * k + 2))).val = 0 := by
        intro k; rw [(hstep_play k).choose_spec.2.1]; rfl
      rcases hρacc π with ⟨c, hc_max, hc_ev⟩
      have hc_alt := (maxInfPrio_alternating G.prio play (fun k => M.prio (ρ (branchPrefix π k)))
        hodd_pr heven_pr c).mp hc_max
      refine ⟨⟨c.val, by have := c.isLt; omega⟩, hc_alt, ?_⟩
      simp only [Bool.false_eq_true, iff_false]; omega

private theorem memGame_adamWins_iff {Γ A : Type*} [Fintype Γ] [DecidableEq Γ] {n d : ℕ}
    (hΓ : Nonempty Γ) (M : NPTA Γ A n d) (t : InfTree Γ A) :
    (memGame hΓ M t).PlayerWins true none ↔
      ∃ τ : InfTree Γ ((Γ → Fin n) → Γ),
        ∀ π : ℕ → Γ, ¬ (branchNPW M).Accepts
          (fun k => (t (branchPrefix π k), τ (branchPrefix π k), π k)) := by
  classical
  let G := memGame hΓ M t
  constructor
  · rintro ⟨σA, hstrat, hwin⟩
    have hadam_dir : ∀ (u : List Γ) (δ : Γ → Fin n),
        ∃ γ : Γ, σA (some (Sum.inr (Sum.inl (u, δ)))) = some (Sum.inl (u ++ [γ], δ γ)) :=
      fun u δ => hstrat (some (Sum.inr (Sum.inl (u, δ)))) rfl
    let τ : InfTree Γ ((Γ → Fin n) → Γ) := fun u δ => (hadam_dir u δ).choose
    refine ⟨τ, fun π hacc => ?_⟩
    rcases hacc with ⟨ρ, ⟨hρ0, hρstep⟩, c, hc_max, hc_ev⟩
    have hδ_ex : ∀ k, ∃ δ : Γ → Fin n,
        M.trans (ρ k) (t (branchPrefix π k)) δ = true ∧
        τ (branchPrefix π k) δ = π k ∧ δ (π k) = ρ (k + 1) := by
      intro k
      have hk := hρstep k
      dsimp only [branchNPW] at hk
      exact (Finset.mem_filter.mp hk).2
    choose δAt hδ_tr hδ_τ hδ_next using hδ_ex
    let play : ℕ → MemVertex Γ n := fun m =>
      match m with
      | 0 => none
      | m' + 1 =>
          if m' % 2 = 0 then some (Sum.inl (branchPrefix π (m' / 2), ρ (m' / 2)))
          else some (Sum.inr (Sum.inl (branchPrefix π (m' / 2), δAt (m' / 2))))
    have hplay_odd : ∀ k, play (2 * k + 1) = some (Sum.inl (branchPrefix π k, ρ k)) := by
      intro k; dsimp only [play]
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : (2 * k) / 2 = k := by omega
      simp only [h1, h2, ↓reduceIte]
    have hplay_even : ∀ k, play (2 * k + 2) =
        some (Sum.inr (Sum.inl (branchPrefix π k, δAt k))) := by
      intro k; dsimp only [play]
      have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [h1, h2, ↓reduceIte]
    have hfol : G.FollowsStrategy true σA play := by
      refine ⟨fun m => ?_, fun m hown => ?_⟩
      · cases m with
        | zero =>
          rw [show play 0 = none from rfl, hplay_odd 0, branchPrefix]
          dsimp only [G, memGame]
          have hne : M.init.Nonempty := ⟨ρ 0, hρ0⟩
          simp only [hne, ↓reduceIte]; exact ⟨ρ 0, hρ0, rfl⟩
        | succ m' =>
          rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [show k + k + 1 = 2 * k + 1 by omega, show 2 * k + 1 + 1 = 2 * k + 2 by omega,
              hplay_odd k, hplay_even k]
            dsimp only [G, memGame]
            have hex : ∃ δ : Γ → Fin n, M.trans (ρ k) (t (branchPrefix π k)) δ = true :=
              ⟨δAt k, hδ_tr k⟩
            simp only [hex, ↓reduceIte]; exact ⟨δAt k, hδ_tr k, rfl⟩
          · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
              show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, hplay_even k, hplay_odd (k + 1)]
            exact ⟨π k, by rw [hδ_next k]; rfl⟩
      · cases m with
        | zero => rw [show play 0 = none from rfl] at hown; cases hown
        | succ m' =>
          rcases Nat.even_or_odd m' with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [show k + k + 1 = 2 * k + 1 by omega, hplay_odd k] at hown; cases hown
          · rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
              show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, hplay_even k, hplay_odd (k + 1)]
            have hspec := (hadam_dir (branchPrefix π k) (δAt k)).choose_spec
            change some (Sum.inl (branchPrefix π (k + 1), ρ (k + 1))) =
              σA (some (Sum.inr (Sum.inl (branchPrefix π k, δAt k))))
            rw [hspec]
            have hτ : (hadam_dir (branchPrefix π k) (δAt k)).choose = π k := hδ_τ k
            rw [hτ, hδ_next k]; rfl
    have hAdam := hwin play rfl hfol
    have hodd_pr : ∀ k, (G.prio (play (2 * k + 1))).val = (M.prio (ρ k)).val := fun k => by
      rw [hplay_odd k]; rfl
    have heven_pr : ∀ k, (G.prio (play (2 * k + 2))).val = 0 := fun k => by
      rw [hplay_even k]; rfl
    have hc_alt := (maxInfPrio_alternating G.prio play (fun k => M.prio (ρ k))
      hodd_pr heven_pr c).mp hc_max
    have hEve : G.ParityWins false play :=
      ⟨⟨c.val, by have := c.isLt; omega⟩, hc_alt,
        by simp only [Bool.false_eq_true, iff_false]; omega⟩
    exact (G.parityWins_not_iff false play).mp hAdam hEve
  · rintro ⟨τ, hτ⟩
    let σA : MemVertex Γ n → MemVertex Γ n := fun v =>
      match v with
      | some (Sum.inr (Sum.inl (u, δ))) => some (Sum.inl (u ++ [τ u δ], δ (τ u δ)))
      | some (Sum.inr (Sum.inr ())) => some (Sum.inr (Sum.inr ()))
      | v' => (G.total v').choose
    refine ⟨σA, fun v hown => ?_, fun play hplay0 hfol => ?_⟩
    · cases v with
      | none => cases hown
      | some s =>
        rcases s with ⟨u, q⟩ | (⟨u, δ⟩ | ⟨⟩)
        · cases hown
        · exact ⟨τ u δ, rfl⟩
        · rfl
    · by_cases hsink : ∃ m, play m = some (Sum.inr (Sum.inr ()))
      · rcases hsink with ⟨m, hm⟩
        exact memGame_sink_loses hΓ M t hfol.1 hm
      · push Not at hsink
        have hstep_play : ∀ k, ∃ (u : List Γ) (q : Fin n) (δ : Γ → Fin n),
            play (2 * k + 1) = some (Sum.inl (u, q)) ∧
            play (2 * k + 2) = some (Sum.inr (Sum.inl (u, δ))) ∧
            M.trans q (t u) δ = true ∧
            play (2 * (k + 1) + 1) = some (Sum.inl (u ++ [τ u δ], δ (τ u δ))) := by
          intro k
          have h1 : ∃ u q, play (2 * k + 1) = some (Sum.inl (u, q)) := by
            induction k with
            | zero =>
              have he := hfol.1 0; rw [hplay0] at he; dsimp only [G, memGame] at he
              by_cases hne : M.init.Nonempty
              · simp only [hne, ↓reduceIte] at he
                rcases he with ⟨q₀, _, hEq⟩; exact ⟨[], q₀, hEq⟩
              · simp only [hne, ↓reduceIte] at he; exact (hsink 1 he).elim
            | succ k ih =>
              rcases ih with ⟨u, q, hu⟩
              have he := hfol.1 (2 * k + 1); rw [hu] at he; dsimp only [G, memGame] at he
              by_cases hex : ∃ δ : Γ → Fin n, M.trans q (t u) δ = true
              · simp only [hex, ↓reduceIte] at he
                rcases he with ⟨δ, _, hEq⟩
                have hA := hfol.2 (2 * k + 2) (by rw [hEq]; rfl)
                rw [hEq] at hA; exact ⟨u ++ [τ u δ], δ (τ u δ), hA⟩
              · simp only [hex, ↓reduceIte] at he; exact (hsink (2 * k + 2) he).elim
          rcases h1 with ⟨u, q, hu⟩
          have he := hfol.1 (2 * k + 1); rw [hu] at he; dsimp only [G, memGame] at he
          by_cases hex : ∃ δ : Γ → Fin n, M.trans q (t u) δ = true
          · simp only [hex, ↓reduceIte] at he
            rcases he with ⟨δ, hδ_tr, hEq⟩
            have hA := hfol.2 (2 * k + 2) (by rw [hEq]; rfl)
            rw [hEq] at hA
            exact ⟨u, q, δ, hu, hEq, hδ_tr, hA⟩
          · simp only [hex, ↓reduceIte] at he; exact (hsink (2 * k + 2) he).elim
        let uSeq (k : ℕ) : List Γ := (hstep_play k).choose
        let qSeq (k : ℕ) : Fin n := (hstep_play k).choose_spec.choose
        let δSeq (k : ℕ) : Γ → Fin n := (hstep_play k).choose_spec.choose_spec.choose
        let π (k : ℕ) : Γ := τ (uSeq k) (δSeq k)
        have hu_eq : ∀ k, uSeq k = branchPrefix π k := by
          intro k
          induction k with
          | zero =>
            have he := hfol.1 0; rw [hplay0] at he; dsimp only [G, memGame] at he
            by_cases hne : M.init.Nonempty
            · simp only [hne, ↓reduceIte] at he
              rcases he with ⟨q₀, _, hEq⟩
              have h1 := (hstep_play 0).choose_spec.choose_spec.choose_spec.1
              have hEq' := hEq.symm.trans h1
              exact (Prod.mk.inj (Sum.inl.inj (Option.some.inj hEq'))).1.symm
            · simp only [hne, ↓reduceIte] at he; exact (hsink 1 he).elim
          | succ k ih =>
            have hprev := (hstep_play k).choose_spec.choose_spec.choose_spec.2.2.2
            have hcur := (hstep_play (k + 1)).choose_spec.choose_spec.choose_spec.1
            have hEq := hprev.symm.trans hcur
            have hu' : uSeq (k + 1) = uSeq k ++ [π k] :=
              (Prod.mk.inj (Sum.inl.inj (Option.some.inj hEq))).1.symm
            rw [hu', ih]; rfl
        have hq0 : qSeq 0 ∈ M.init := by
          have he := hfol.1 0; rw [hplay0] at he; dsimp only [G, memGame] at he
          by_cases hne : M.init.Nonempty
          · simp only [hne, ↓reduceIte] at he
            rcases he with ⟨q₀, hq₀, hEq⟩
            have h1 := (hstep_play 0).choose_spec.choose_spec.choose_spec.1
            have hEq' := hEq.symm.trans h1
            have hq0_eq : qSeq 0 = q₀ :=
              (Prod.mk.inj (Sum.inl.inj (Option.some.inj hEq'))).2.symm
            rwa [hq0_eq]
          · simp only [hne, ↓reduceIte] at he; exact (hsink 1 he).elim
        have hq_run : (branchNPW M).IsRun
            (fun k => (t (branchPrefix π k), τ (branchPrefix π k), π k)) qSeq := by
          refine ⟨hq0, fun k => ?_⟩
          have hsp := (hstep_play k).choose_spec.choose_spec.choose_spec
          have hcur := (hstep_play (k + 1)).choose_spec.choose_spec.choose_spec.1
          have hEq := hsp.2.2.2.symm.trans hcur
          have hq_next : qSeq (k + 1) = δSeq k (π k) := by
            have := Option.some.inj hEq
            have := Sum.inl.inj this
            exact (Prod.mk.inj this).2.symm
          dsimp only [branchNPW]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, δSeq k, ?_, ?_, hq_next.symm⟩
          · rw [← hu_eq k]; exact hsp.2.2.1
          · rw [← hu_eq k]
        rcases exists_unique_maxInfPrio M.prio qSeq with ⟨c, hc_max, _⟩
        have hc_odd : c.val % 2 = 1 := by
          by_contra hne
          exact hτ π ⟨qSeq, hq_run, c, hc_max, by omega⟩
        have hodd_pr : ∀ k, (G.prio (play (2 * k + 1))).val = (M.prio (qSeq k)).val := by
          intro k; rw [(hstep_play k).choose_spec.choose_spec.choose_spec.1]; rfl
        have heven_pr : ∀ k, (G.prio (play (2 * k + 2))).val = 0 := by
          intro k; rw [(hstep_play k).choose_spec.choose_spec.choose_spec.2.1]; rfl
        have hc_alt := (maxInfPrio_alternating G.prio play (fun k => M.prio (qSeq k))
          hodd_pr heven_pr c).mp hc_max
        exact ⟨⟨c.val, by have := c.isLt; omega⟩, hc_alt, by simp [hc_odd]⟩

/-- Helper for `NPTA.complement` when `Γ` is nonempty. -/
private def complementNonempty {Γ A : Type*} [Fintype Γ] [DecidableEq Γ] {n d : ℕ}
    (M : NPTA Γ A n d) : Σ (M' D' : ℕ), NPTA Γ A M' D' :=
  let res := npwComplementToDPW (branchNPW M)
  let D := res.2.2
  ⟨res.1, res.2.1,
    { init := {D.init}
      trans := fun s a δ =>
        decide (∃ f : (Γ → Fin n) → Γ, ∀ γ : Γ, δ γ = D.step s (a, f, γ))
      prio := D.prio }⟩

/-- Helper for `NPTA.complement` when `Γ` is empty. -/
private def complementEmpty {Γ A : Type*} [Fintype Γ] {n d : ℕ}
    (hΓ : ¬ (Finset.univ : Finset Γ).Nonempty) (M : NPTA Γ A n d) : NPTA Γ A 1 1 where
  init := {⟨0, by decide⟩}
  trans _ a _ :=
    !decide (∃ q ∈ M.init, M.trans q a (fun γ => (hΓ ⟨γ, Finset.mem_univ γ⟩).elim) = true)
  prio _ := ⟨0, by decide⟩

/-- **Rabin's Complementation Construction**: given any `M : NPTA Γ A n d`, computably produces
an `NPTA` recognizing the exact complement of `M.Accepts`. -/
def NPTA.complement {Γ A : Type*} [Fintype Γ] [DecidableEq Γ] {n d : ℕ} (M : NPTA Γ A n d) :
    Σ (M' D' : ℕ), NPTA Γ A M' D' :=
  if hΓ : (Finset.univ : Finset Γ).Nonempty then
    complementNonempty M
  else
    ⟨1, 1, complementEmpty hΓ M⟩

private theorem of_decide_eq_true' {p : Prop} {inst : Decidable p}
    (h : @decide p inst = true) : p := @of_decide_eq_true p inst h

private theorem decide_eq_true' {p : Prop} {inst : Decidable p}
    (h : p) : @decide p inst = true := @decide_eq_true p inst h

/-- **Rabin's Complementation Theorem**: `(M.complement).2.2.Accepts t ↔ ¬ M.Accepts t`. -/
theorem NPTA.complement_accepts_iff {Γ A : Type*} [Fintype Γ] [DecidableEq Γ] {n d : ℕ}
    (M : NPTA Γ A n d) (t : InfTree Γ A) :
    M.complement.2.2.Accepts t ↔ ¬ M.Accepts t := by
  by_cases hΓ : (Finset.univ : Finset Γ).Nonempty
  · have hcomp : M.complement = complementNonempty M := by
      dsimp only [NPTA.complement]; simp only [hΓ, ↓reduceDIte]
    rw [hcomp]
    rcases hΓ with ⟨γ₀, _⟩
    have hneΓ : Nonempty Γ := ⟨γ₀⟩
    let res := npwComplementToDPW (branchNPW M)
    let D := res.2.2
    have hdet : ¬ M.Accepts t ↔ (memGame hneΓ M t).PlayerWins true none := by
      rw [← memGame_eveWins_iff hneΓ M t]
      constructor
      · intro hnotEve
        rcases TotalParityGame.positional_determinacy (max d 2) (memGame hneΓ M t) with
          ⟨W₀, σ₀, σ₁, h0, h1⟩
        by_cases hmem : none ∈ W₀
        · exact (hnotEve ⟨σ₀, h0 none hmem⟩).elim
        · exact ⟨σ₁, h1 none hmem⟩
      · intro hAdam hEve
        exact (memGame hneΓ M t).not_both_playerWins false none ⟨hEve, hAdam⟩
    rw [hdet, memGame_adamWins_iff hneΓ M t]
    constructor
    · rintro ⟨ρ, ⟨hρ0, hρstep⟩, hρacc⟩
      dsimp only [complementNonempty] at hρ0 hρstep
      have hρ0_eq : ρ [] = D.init := Finset.mem_singleton.mp hρ0
      have hex : ∀ u : List Γ, ∃ f : (Γ → Fin n) → Γ,
          ∀ γ : Γ, ρ (u ++ [γ]) = D.step (ρ u) (t u, f, γ) :=
        fun u => of_decide_eq_true' (hρstep u)
      choose τ hτ using hex
      refine ⟨τ, fun π => ?_⟩
      rw [← npwComplementToDPW_accepts_iff (branchNPW M)]
      have hrun_eq : ∀ k, ρ (branchPrefix π k) =
          D.run (fun i => (t (branchPrefix π i), τ (branchPrefix π i), π i)) k := by
        intro k
        induction k with
        | zero => exact hρ0_eq
        | succ k ih =>
          rw [branchPrefix_succ, DPW.run_succ, hτ (branchPrefix π k) (π k), ih]
      rcases hρacc π with ⟨c, hc_max, hc_ev⟩
      refine ⟨c, ?_, hc_ev⟩
      have hfn : (fun k => ρ (branchPrefix π k)) =
          D.run (fun i => (t (branchPrefix π i), τ (branchPrefix π i), π i)) := funext hrun_eq
      rwa [← hfn]
    · rintro ⟨τ, hτ⟩
      let ρ : List Γ → Fin res.1 :=
        runFrom (fun u s γ => D.step s (t u, τ u, γ)) [] D.init
      have hrun_eq : ∀ (π : ℕ → Γ) (k : ℕ), ρ (branchPrefix π k) =
          D.run (fun i => (t (branchPrefix π i), τ (branchPrefix π i), π i)) k := by
        intro π k
        induction k with
        | zero => rfl
        | succ k ih =>
          dsimp only [ρ]
          rw [branchPrefix_succ, DPW.run_succ, runFrom_snoc]
          exact congrArg (fun s => D.step s _) ih
      refine ⟨ρ, ⟨Finset.mem_singleton_self D.init, fun u => ?_⟩, fun π => ?_⟩
      · dsimp only [complementNonempty]
        exact decide_eq_true' ⟨τ u, fun γ => runFrom_snoc _ D.init u γ⟩
      · have hDacc : D.Accepts (fun i => (t (branchPrefix π i), τ (branchPrefix π i), π i)) :=
          (npwComplementToDPW_accepts_iff (branchNPW M) _).mpr (hτ π)
        rcases hDacc with ⟨c, hc_max, hc_ev⟩
        refine ⟨c, ?_, hc_ev⟩
        have hfn : (fun k => ρ (branchPrefix π k)) =
            D.run (fun i => (t (branchPrefix π i), τ (branchPrefix π i), π i)) :=
          funext (hrun_eq π)
        rwa [hfn]
  · have hcomp : M.complement = ⟨1, 1, complementEmpty hΓ M⟩ := by
      dsimp only [NPTA.complement]; simp only [hΓ, ↓reduceDIte]
    rw [hcomp]
    have hM_iff : M.Accepts t ↔
        ∃ q ∈ M.init, M.trans q (t []) (fun γ => (hΓ ⟨γ, Finset.mem_univ γ⟩).elim) = true := by
      constructor
      · rintro ⟨ρ, ⟨h0, hstep⟩, _⟩
        refine ⟨ρ [], h0, ?_⟩
        have hfun : (fun γ => ρ ([] ++ [γ])) = (fun γ => (hΓ ⟨γ, Finset.mem_univ γ⟩).elim) :=
          funext fun γ => (hΓ ⟨γ, Finset.mem_univ γ⟩).elim
        rw [← hfun]; exact hstep []
      · rintro ⟨q, hq, htr⟩
        refine ⟨fun _ => q, ⟨hq, fun u => ?_⟩, fun π => (hΓ ⟨π 0, Finset.mem_univ _⟩).elim⟩
        cases u with
        | nil =>
          have hfun : (fun _ : Γ => q) = (fun γ => (hΓ ⟨γ, Finset.mem_univ γ⟩).elim) :=
            funext fun γ => (hΓ ⟨γ, Finset.mem_univ γ⟩).elim
          rw [hfun]; exact htr
        | cons γ _ => exact (hΓ ⟨γ, Finset.mem_univ γ⟩).elim
    rw [hM_iff]
    constructor
    · rintro ⟨ρ, ⟨_, hstep⟩, _⟩
      have h0 := hstep []
      dsimp only [complementEmpty] at h0
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h0
      exact h0
    · intro hnot
      refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, ⟨Finset.mem_singleton_self _, fun u => ?_⟩,
        fun π => (hΓ ⟨π 0, Finset.mem_univ _⟩).elim⟩
      cases u with
      | nil =>
        dsimp only [complementEmpty]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hnot
      | cons γ _ => exact (hΓ ⟨γ, Finset.mem_univ γ⟩).elim

/-- Pull back a parity tree automaton along a label map `f : B → A`. -/
def NPTA.comap {Γ A B : Type*} {n d : ℕ} (f : B → A) (M : NPTA Γ A n d) : NPTA Γ B n d where
  init := M.init
  trans q b δ := M.trans q (f b) δ
  prio := M.prio

/-- Correctness of `NPTA.comap`: `(M.comap f).Accepts t ↔ M.Accepts (f ∘ t)`. -/
theorem NPTA.comap_accepts_iff {Γ A B : Type*} {n d : ℕ} (f : B → A) (M : NPTA Γ A n d)
    (t : InfTree Γ B) : (M.comap f).Accepts t ↔ M.Accepts (fun u => f (t u)) :=
  Iff.rfl

/-- Computable intersection of two parity tree automata via De Morgan's law. -/
def NPTA.inter {Γ A : Type*} [Fintype Γ] [DecidableEq Γ] {n₁ d₁ n₂ d₂ : ℕ}
    (M₁ : NPTA Γ A n₁ d₁) (M₂ : NPTA Γ A n₂ d₂) : Σ (M' D' : ℕ), NPTA Γ A M' D' :=
  (M₁.complement.2.2.union M₂.complement.2.2).complement

/-- Correctness of `NPTA.inter`: `(M₁.inter M₂).2.2.Accepts t ↔ M₁.Accepts t ∧ M₂.Accepts t`. -/
theorem NPTA.inter_accepts_iff {Γ A : Type*} [Fintype Γ] [DecidableEq Γ] {n₁ d₁ n₂ d₂ : ℕ}
    (M₁ : NPTA Γ A n₁ d₁) (M₂ : NPTA Γ A n₂ d₂) (t : InfTree Γ A) :
    (M₁.inter M₂).2.2.Accepts t ↔ M₁.Accepts t ∧ M₂.Accepts t := by
  dsimp only [NPTA.inter]
  rw [NPTA.complement_accepts_iff, NPTA.union_accepts_iff,
    NPTA.complement_accepts_iff, NPTA.complement_accepts_iff]
  tauto

end

end Papers.arxiv_2401_06596
