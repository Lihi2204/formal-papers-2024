module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schmid, Stephan Felber, Hugo
   Rincon-Galeana, "Topological Characterization of Stabilizing Consensus", arXiv:2411.07106
   (v1), https://arxiv.org/abs/2411.07106. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Distributed System Model and Consensus Specifications

Generic full-information distributed system model (`SystemModel`) and terminating/stabilizing
consensus specifications with global decision functions (under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Set

/-- Generic full-information distributed system model over processes `P`, configurations `C`, and
input/decision values `V`. -/
@[ext]
structure SystemModel (P C V : Type*) where
  /-- Process-$p$ indistinguishability relation `~_p` on configurations. -/
  indist : P → C → C → Prop
  /-- Each `indist p` is an equivalence relation on `C`. -/
  indist_equiv : ∀ p, Equivalence (indist p)
  /-- Obedient processes in a configuration. -/
  ob : C → Set P
  /-- Set of admissible infinite executions. -/
  admissible : Set (ℕ → C)
  /-- Obedience cannot be recovered along an admissible execution. -/
  ob_anti : ∀ γ ∈ admissible, ∀ ⦃t₁ t₂⦄, t₁ ≤ t₂ → ob (γ t₂) ⊆ ob (γ t₁)
  /-- Every admissible execution has at least one permanently obedient process. -/
  obExec_nonempty : ∀ γ ∈ admissible, (⋂ t, ob (γ t)).Nonempty
  /-- Weak clock function `χ_p` bounding the earliest round a view can occur. -/
  weakClock : P → C → ℕ
  /-- If `C'` is `p`-indistinguishable from `γ t`, then `weakClock p C' ≤ t`. -/
  weakClock_le : ∀ γ ∈ admissible, ∀ p C' t, indist p C' (γ t) → weakClock p C' ≤ t
  /-- Along an admissible execution, the weak clock of any obedient process diverges to `∞`. -/
  tendsto_weakClock : ∀ γ ∈ admissible, ∀ p ∈ (⋂ t, ob (γ t)),
    Filter.Tendsto (fun t ↦ weakClock p (γ t)) Filter.atTop Filter.atTop
  /-- Full-information view recall up to `weakClock p (γ t)`. -/
  fullInfoRecall : ∀ γ ∈ admissible, ∀ δ ∈ admissible, ∀ p t s,
    indist p (γ t) (δ s) → ∀ r ≤ weakClock p (γ t), indist p (γ r) (δ r)
  /-- Full-information history monotonicity: earlier views of `γ` match earlier rounds of `δ`. -/
  historyRecall : ∀ γ ∈ admissible, ∀ δ ∈ admissible, ∀ p ⦃t₁ t₂⦄ s,
    t₁ ≤ t₂ → indist p (γ t₂) (δ s) → ∃ s' ≤ s, indist p (γ t₁) (δ s')
  /-- Local input value `I_p(C)` of process `p` in configuration `C`. -/
  initVal : C → P → V
  /-- Local input values depend only on the process's local view. -/
  initVal_eq_of_indist : ∀ C₁ C₂ p, indist p C₁ C₂ → initVal C₁ p = initVal C₂ p

namespace SystemModel

section Basic

variable {P C V : Type*} (M : SystemModel P C V)

/-- Reflexivity of `M.indist p`. -/
theorem indist_refl (p : P) (c : C) : M.indist p c c := (M.indist_equiv p).refl c
/-- Symmetry of `M.indist p`. -/
theorem indist_symm {p : P} {c₁ c₂ : C} (h : M.indist p c₁ c₂) : M.indist p c₂ c₁ :=
  (M.indist_equiv p).symm h
/-- Transitivity of `M.indist p`. -/
theorem indist_trans {p : P} {c₁ c₂ c₃ : C} (h₁ : M.indist p c₁ c₂) (h₂ : M.indist p c₂ c₃) :
    M.indist p c₁ c₃ := (M.indist_equiv p).trans h₁ h₂

/-- Along an admissible execution, `t ↦ M.ob (γ t)` is antitone. -/
theorem ob_antitone {γ : ℕ → C} (hγ : γ ∈ M.admissible) : Antitone (fun t ↦ M.ob (γ t)) :=
  fun _ _ h ↦ M.ob_anti γ hγ h

/-- The set of processes that are obedient throughout an execution `γ`. -/
def obExec (γ : ℕ → C) : Set P := ⋂ t, M.ob (γ t)
/-- Definitional unfolding of `obExec`. -/
theorem obExec_def (γ : ℕ → C) : M.obExec γ = ⋂ t, M.ob (γ t) := by rfl
/-- A process belongs to `M.obExec γ` iff it is obedient at every round `t`. -/
@[simp, grind =]
theorem mem_obExec_iff {γ : ℕ → C} {p : P} : p ∈ M.obExec γ ↔ ∀ t, p ∈ M.ob (γ t) := by
  simp [obExec_def]
/-- Every permanently obedient process in `γ` is obedient at round `t`. -/
theorem obExec_subset_ob (γ : ℕ → C) (t : ℕ) : M.obExec γ ⊆ M.ob (γ t) :=
  fun _ hp ↦ (mem_obExec_iff M).mp hp t
/-- Every admissible execution has at least one permanently obedient process. -/
theorem nonempty_obExec {γ : ℕ → C} (hγ : γ ∈ M.admissible) : (M.obExec γ).Nonempty := by
  rw [obExec_def]; exact M.obExec_nonempty γ hγ

/-- For obedient `p` in `γ ∈ M.admissible`, `weakClock` is eventually at least `l`. -/
theorem exists_weakClock_ge {γ : ℕ → C} (hγ : γ ∈ M.admissible) {p : P}
    (hp : p ∈ M.obExec γ) (l : ℕ) : ∃ L : ℕ, ∀ t ≥ L, l ≤ M.weakClock p (γ t) :=
  (Filter.tendsto_atTop_atTop.mp (M.tendsto_weakClock γ hγ p hp)) l

/-- The initial value `I_p(γ)` of process `p` in execution `γ`, read from `γ 0`. -/
def execInitVal (γ : ℕ → C) (p : P) : V := M.initVal (γ 0) p
/-- Definitional unfolding of `execInitVal`. -/
theorem execInitVal_def (γ : ℕ → C) : M.execInitVal γ = fun p ↦ M.initVal (γ 0) p := by rfl
/-- Pointwise evaluation of `execInitVal`. -/
@[simp, grind =]
theorem execInitVal_apply (γ : ℕ → C) (p : P) : M.execInitVal γ p = M.initVal (γ 0) p := by rfl

/-- If `γ t ~_p δ s` for admissible `γ` and `δ`, then `p` has the same initial value. -/
theorem execInitVal_eq_of_indist {γ δ : ℕ → C} (hγ : γ ∈ M.admissible) (hδ : δ ∈ M.admissible)
    {p : P} {t s : ℕ} (h : M.indist p (γ t) (δ s)) :
    M.execInitVal γ p = M.execInitVal δ p := by
  simp only [execInitVal_apply]
  exact M.initVal_eq_of_indist (γ 0) (δ 0) p
    (M.fullInfoRecall γ hγ δ hδ p t s h 0 (Nat.zero_le _))

/-- An execution `γ` is `v`-valent if it is admissible and every process starts with input `v`. -/
def IsValent (v : V) (γ : ℕ → C) : Prop := γ ∈ M.admissible ∧ ∀ p, M.execInitVal γ p = v
/-- Definitional unfolding of `IsValent`. -/
theorem isValent_def (v : V) (γ : ℕ → C) :
    M.IsValent v γ = (γ ∈ M.admissible ∧ ∀ p, M.execInitVal γ p = v) := by rfl
/-- Characterization of `v`-valent executions. -/
theorem isValent_iff {v : V} {γ : ℕ → C} :
    M.IsValent v γ ↔ γ ∈ M.admissible ∧ ∀ p, M.execInitVal γ p = v := by rfl
/-- A `v`-valent execution is admissible. -/
theorem IsValent.admissible {M : SystemModel P C V} {v : V} {γ : ℕ → C} (h : M.IsValent v γ) :
    γ ∈ M.admissible := ((isValent_iff M).mp h).1
/-- Every process in a `v`-valent execution has initial value `v`. -/
theorem IsValent.execInitVal_eq {M : SystemModel P C V} {v : V} {γ : ℕ → C} (h : M.IsValent v γ)
    (p : P) : M.execInitVal γ p = v := ((isValent_iff M).mp h).2 p
/-- An execution cannot be both `v`-valent and `w`-valent for distinct `v` and `w`. -/
theorem IsValent.eq_of_isValent {M : SystemModel P C V} {v w : V} {γ : ℕ → C}
    (hv : M.IsValent v γ) (hw : M.IsValent w γ) : v = w := by
  obtain ⟨p, _⟩ := M.nonempty_obExec hv.admissible
  rw [← hv.execInitVal_eq p, hw.execInitVal_eq p]

end Basic

section Terminating

variable {P C V : Type*} (M : SystemModel P C V)

/-- A local decision function `Δ : P → C → Option V` is a terminating consensus algorithm if it
respects `indist` and its `some` decisions are irrevocable along admissible executions. -/
structure IsTerminatingAlg (Δ : P → C → Option V) : Prop where
  /-- Local decisions depend only on `p`-indistinguishable configurations. -/
  indist_eq : ∀ p C₁ C₂, M.indist p C₁ C₂ → Δ p C₁ = Δ p C₂
  /-- Non-`none` decisions are irrevocable along admissible executions. -/
  irrevocable : ∀ γ ∈ M.admissible, ∀ p ⦃t₁ t₂⦄, t₁ ≤ t₂ → ∀ v : V,
    Δ p (γ t₁) = some v → Δ p (γ t₂) = some v
/-- Characterization of terminating consensus algorithms. -/
@[simp, grind =]
theorem isTerminatingAlg_iff (Δ : P → C → Option V) :
    M.IsTerminatingAlg Δ ↔ (∀ p C₁ C₂, M.indist p C₁ C₂ → Δ p C₁ = Δ p C₂) ∧
      ∀ γ ∈ M.admissible, ∀ p ⦃t₁ t₂⦄, t₁ ≤ t₂ → ∀ v : V,
        Δ p (γ t₁) = some v → Δ p (γ t₂) = some v := ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨a, b⟩ ↦ ⟨a, b⟩⟩

/-- Implicit-argument helper for `IsTerminatingAlg.indist_eq`. -/
theorem IsTerminatingAlg.eq_of_indist {M : SystemModel P C V} {Δ : P → C → Option V}
    (hΔ : M.IsTerminatingAlg Δ) {p : P} {C₁ C₂ : C} (h : M.indist p C₁ C₂) :
    Δ p C₁ = Δ p C₂ := hΔ.indist_eq p C₁ C₂ h

/-- A process makes at most one decision value along an admissible execution. -/
theorem IsTerminatingAlg.eq_of_eq_some {M : SystemModel P C V} {Δ : P → C → Option V}
    (hΔ : M.IsTerminatingAlg Δ) {γ : ℕ → C} (hγ : γ ∈ M.admissible) {p : P} {t₁ t₂ : ℕ}
    {v₁ v₂ : V} (h₁ : Δ p (γ t₁) = some v₁) (h₂ : Δ p (γ t₂) = some v₂) : v₁ = v₂ := by
  have h₁' := hΔ.irrevocable γ hγ p (le_max_left t₁ t₂) v₁ h₁
  have h₂' := hΔ.irrevocable γ hγ p (le_max_right t₁ t₂) v₂ h₂
  rw [h₁'] at h₂'; exact Option.some.inj h₂'

/-- `Δ` solves non-uniform terminating consensus with weak validity (`(T)`, `(A)`, `(V)`). -/
structure SolvesNonUnifTerminating (Δ : P → C → Option V) : Prop where
  /-- Underlying terminating algorithm property. -/
  isAlg : M.IsTerminatingAlg Δ
  /-- Termination `(T)`: every obedient process eventually decides. -/
  termination : ∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∃ t : ℕ, ∃ v : V, Δ p (γ t) = some v
  /-- Agreement `(A)`: obedient processes never decide distinct values. -/
  agreement : ∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∀ q ∈ M.obExec γ,
    ∀ t₁ t₂ v₁ v₂, Δ p (γ t₁) = some v₁ → Δ q (γ t₂) = some v₂ → v₁ = v₂
  /-- Weak validity `(V)`: in a `v`-valent execution, obedient processes can only decide `v`. -/
  validity : ∀ γ v, M.IsValent v γ → ∀ p ∈ M.obExec γ, ∀ t w, Δ p (γ t) = some w → w = v
/-- Characterization of non-uniform terminating consensus with weak validity. -/
theorem solvesNonUnifTerminating_iff (Δ : P → C → Option V) :
    M.SolvesNonUnifTerminating Δ ↔ M.IsTerminatingAlg Δ ∧
      (∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∃ t : ℕ, ∃ v : V, Δ p (γ t) = some v) ∧
      (∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∀ q ∈ M.obExec γ,
        ∀ t₁ t₂ v₁ v₂, Δ p (γ t₁) = some v₁ → Δ q (γ t₂) = some v₂ → v₁ = v₂) ∧
      (∀ γ v, M.IsValent v γ → ∀ p ∈ M.obExec γ, ∀ t w, Δ p (γ t) = some w → w = v) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩

/-- `Δ` solves strong non-uniform terminating consensus (`(T)`, `(A)`, `(SV)`). -/
structure SolvesStrongNonUnifTerminating (Δ : P → C → Option V) : Prop where
  /-- Underlying terminating algorithm property. -/
  isAlg : M.IsTerminatingAlg Δ
  /-- Termination `(T)`: every obedient process eventually decides. -/
  termination : ∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∃ t : ℕ, ∃ v : V, Δ p (γ t) = some v
  /-- Agreement `(A)`: obedient processes never decide distinct values. -/
  agreement : ∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∀ q ∈ M.obExec γ,
    ∀ t₁ t₂ v₁ v₂, Δ p (γ t₁) = some v₁ → Δ q (γ t₂) = some v₂ → v₁ = v₂
  /-- Strong validity `(SV)`: any obedient decision is some process's initial value. -/
  strongValidity : ∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∀ t v,
    Δ p (γ t) = some v → ∃ q, M.execInitVal γ q = v
/-- Characterization of strong non-uniform terminating consensus. -/
theorem solvesStrongNonUnifTerminating_iff (Δ : P → C → Option V) :
    M.SolvesStrongNonUnifTerminating Δ ↔ M.IsTerminatingAlg Δ ∧
      (∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∃ t : ℕ, ∃ v : V, Δ p (γ t) = some v) ∧
      (∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∀ q ∈ M.obExec γ,
        ∀ t₁ t₂ v₁ v₂, Δ p (γ t₁) = some v₁ → Δ q (γ t₂) = some v₂ → v₁ = v₂) ∧
      (∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∀ t v,
        Δ p (γ t) = some v → ∃ q, M.execInitVal γ q = v) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩

/-- Strong non-uniform terminating consensus implies weak non-uniform terminating consensus. -/
theorem SolvesStrongNonUnifTerminating.solvesNonUnifTerminating {M : SystemModel P C V}
    {Δ : P → C → Option V} (h : M.SolvesStrongNonUnifTerminating Δ) :
    M.SolvesNonUnifTerminating Δ := by
  refine ⟨h.isAlg, h.termination, h.agreement, fun γ v hv p hp t w hw ↦ ?_⟩
  obtain ⟨q, hq⟩ := h.strongValidity γ hv.admissible p hp t w hw
  rw [← hq, hv.execInitVal_eq q]

/-- `Δ` solves uniform terminating consensus with weak validity (`(T)`, `(UA)`, `(V)`). -/
structure SolvesUnifTerminating (Δ : P → C → Option V) : Prop where
  /-- Underlying terminating algorithm property. -/
  isAlg : M.IsTerminatingAlg Δ
  /-- Termination `(T)`: every obedient process eventually decides. -/
  termination : ∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∃ t : ℕ, ∃ v : V, Δ p (γ t) = some v
  /-- Uniform agreement `(UA)`: no two processes ever decide distinct values. -/
  unifAgreement : ∀ γ ∈ M.admissible, ∀ p q t₁ t₂ v₁ v₂,
    Δ p (γ t₁) = some v₁ → Δ q (γ t₂) = some v₂ → v₁ = v₂
  /-- Weak validity `(V)`: in a `v`-valent execution, obedient processes can only decide `v`. -/
  validity : ∀ γ v, M.IsValent v γ → ∀ p ∈ M.obExec γ, ∀ t w, Δ p (γ t) = some w → w = v
/-- Characterization of uniform terminating consensus with weak validity. -/
theorem solvesUnifTerminating_iff (Δ : P → C → Option V) :
    M.SolvesUnifTerminating Δ ↔ M.IsTerminatingAlg Δ ∧
      (∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∃ t : ℕ, ∃ v : V, Δ p (γ t) = some v) ∧
      (∀ γ ∈ M.admissible, ∀ p q t₁ t₂ v₁ v₂,
        Δ p (γ t₁) = some v₁ → Δ q (γ t₂) = some v₂ → v₁ = v₂) ∧
      (∀ γ v, M.IsValent v γ → ∀ p ∈ M.obExec γ, ∀ t w, Δ p (γ t) = some w → w = v) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩

/-- Every uniform terminating consensus algorithm solves non-uniform terminating consensus. -/
theorem SolvesUnifTerminating.solvesNonUnifTerminating {M : SystemModel P C V}
    {Δ : P → C → Option V} (h : M.SolvesUnifTerminating Δ) : M.SolvesNonUnifTerminating Δ :=
  ⟨h.isAlg, h.termination, fun γ hγ p _ q _ ↦ h.unifAgreement γ hγ p q, h.validity⟩

/-- In a uniform terminating algorithm, any decision in a `v`-valent execution equals `v`. -/
theorem SolvesUnifTerminating.eq_of_isValent_of_eq_some {M : SystemModel P C V}
    {Δ : P → C → Option V} (h : M.SolvesUnifTerminating Δ) {γ : ℕ → C} {v : V}
    (hv : M.IsValent v γ) (p : P) {t : ℕ} {w : V} (hw : Δ p (γ t) = some w) : w = v := by
  obtain ⟨q, hq⟩ := M.nonempty_obExec hv.admissible
  obtain ⟨t', u, hu⟩ := h.termination γ hv.admissible q hq
  rw [h.unifAgreement γ hv.admissible p q t t' w u hw hu]
  exact h.validity γ v hv q hq t' u hu

/-- `Δ` solves strong uniform terminating consensus (`(T)`, `(UA)`, `(SV)`). -/
structure SolvesStrongUnifTerminating (Δ : P → C → Option V) : Prop where
  /-- Underlying terminating algorithm property. -/
  isAlg : M.IsTerminatingAlg Δ
  /-- Termination `(T)`: every obedient process eventually decides. -/
  termination : ∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∃ t : ℕ, ∃ v : V, Δ p (γ t) = some v
  /-- Uniform agreement `(UA)`: no two processes ever decide distinct values. -/
  unifAgreement : ∀ γ ∈ M.admissible, ∀ p q t₁ t₂ v₁ v₂,
    Δ p (γ t₁) = some v₁ → Δ q (γ t₂) = some v₂ → v₁ = v₂
  /-- Strong validity `(SV)`: any obedient decision is some process's initial value. -/
  strongValidity : ∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∀ t v,
    Δ p (γ t) = some v → ∃ q, M.execInitVal γ q = v
/-- Characterization of strong uniform terminating consensus. -/
theorem solvesStrongUnifTerminating_iff (Δ : P → C → Option V) :
    M.SolvesStrongUnifTerminating Δ ↔ M.IsTerminatingAlg Δ ∧
      (∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∃ t : ℕ, ∃ v : V, Δ p (γ t) = some v) ∧
      (∀ γ ∈ M.admissible, ∀ p q t₁ t₂ v₁ v₂,
        Δ p (γ t₁) = some v₁ → Δ q (γ t₂) = some v₂ → v₁ = v₂) ∧
      (∀ γ ∈ M.admissible, ∀ p ∈ M.obExec γ, ∀ t v,
        Δ p (γ t) = some v → ∃ q, M.execInitVal γ q = v) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩

/-- Strong uniform terminating consensus implies weak uniform terminating consensus. -/
theorem SolvesStrongUnifTerminating.solvesUnifTerminating {M : SystemModel P C V}
    {Δ : P → C → Option V} (h : M.SolvesStrongUnifTerminating Δ) : M.SolvesUnifTerminating Δ := by
  refine ⟨h.isAlg, h.termination, h.unifAgreement, fun γ v hv p hp t w hw ↦ ?_⟩
  obtain ⟨q, hq⟩ := h.strongValidity γ hv.admissible p hp t w hw
  rw [← hq, hv.execInitVal_eq q]

/-- Strong uniform terminating consensus implies strong non-uniform terminating consensus. -/
theorem SolvesStrongUnifTerminating.solvesStrongNonUnifTerminating {M : SystemModel P C V}
    {Δ : P → C → Option V} (h : M.SolvesStrongUnifTerminating Δ) :
    M.SolvesStrongNonUnifTerminating Δ :=
  ⟨h.isAlg, h.termination, fun γ hγ p _ q _ ↦ h.unifAgreement γ hγ p q, h.strongValidity⟩

private theorem exists_termGlobalDecision {M : SystemModel P C V} {Δ : P → C → Option V}
    (hΔ : M.SolvesNonUnifTerminating Δ) (γ : M.admissible) :
    ∃ v : V, ∀ p ∈ M.obExec γ.1, ∃ t : ℕ, Δ p (γ.1 t) = some v := by
  obtain ⟨p₀, hp₀⟩ := M.nonempty_obExec γ.2
  obtain ⟨t₀, v₀, hv₀⟩ := hΔ.termination γ.1 γ.2 p₀ hp₀
  refine ⟨v₀, fun p hp ↦ ?_⟩
  obtain ⟨t, v, hv⟩ := hΔ.termination γ.1 γ.2 p hp
  rw [hΔ.agreement γ.1 γ.2 p hp p₀ hp₀ t t₀ v v₀ hv hv₀] at hv; exact ⟨t, hv⟩

/-- Canonical global decision function `Δ : Σ → V` of a terminating consensus algorithm. -/
noncomputable def termGlobalDecision (Δ : P → C → Option V)
    (hΔ : M.SolvesNonUnifTerminating Δ) (γ : M.admissible) : V :=
  Classical.choose (exists_termGlobalDecision hΔ γ)
/-- Every obedient process in `γ` eventually decides `M.termGlobalDecision Δ hΔ γ`. -/
theorem termGlobalDecision_spec (Δ : P → C → Option V) (hΔ : M.SolvesNonUnifTerminating Δ)
    (γ : M.admissible) :
    ∀ p ∈ M.obExec γ.1, ∃ t : ℕ, Δ p (γ.1 t) = some (M.termGlobalDecision Δ hΔ γ) :=
  Classical.choose_spec (exists_termGlobalDecision hΔ γ)
/-- Any decision made by an obedient process in `γ` equals `M.termGlobalDecision Δ hΔ γ`. -/
theorem termGlobalDecision_eq_of_eq_some {Δ : P → C → Option V}
    (hΔ : M.SolvesNonUnifTerminating Δ) {γ : M.admissible} {p : P} (hp : p ∈ M.obExec γ.1)
    {t : ℕ} {v : V} (hv : Δ p (γ.1 t) = some v) : M.termGlobalDecision Δ hΔ γ = v := by
  obtain ⟨t', ht'⟩ := M.termGlobalDecision_spec Δ hΔ γ p hp
  exact hΔ.agreement γ.1 γ.2 p hp p hp t' t _ v ht' hv
/-- Every obedient process in `γ` decides `termGlobalDecision` from some round onward. -/
theorem termGlobalDecision_eventually_eq (Δ : P → C → Option V)
    (hΔ : M.SolvesNonUnifTerminating Δ) {γ : M.admissible} {p : P} (hp : p ∈ M.obExec γ.1) :
    ∃ T : ℕ, ∀ t ≥ T, Δ p (γ.1 t) = some (M.termGlobalDecision Δ hΔ γ) := by
  obtain ⟨T, hT⟩ := M.termGlobalDecision_spec Δ hΔ γ p hp
  exact ⟨T, fun t ht ↦ hΔ.isAlg.irrevocable γ.1 γ.2 p ht _ hT⟩
/-- On a `v`-valent execution, `termGlobalDecision` equals `v`. -/
theorem termGlobalDecision_eq_of_isValent {Δ : P → C → Option V}
    (hΔ : M.SolvesNonUnifTerminating Δ) {γ : M.admissible} {v : V} (hv : M.IsValent v γ.1) :
    M.termGlobalDecision Δ hΔ γ = v := by
  obtain ⟨p, hp⟩ := M.nonempty_obExec γ.2
  obtain ⟨t, ht⟩ := M.termGlobalDecision_spec Δ hΔ γ p hp
  exact hΔ.validity γ.1 v hv p hp t _ ht
/-- If obedient `p` decided at `γ.1 t` and `γ.1 t ~_p δ.1 s` with `p` obedient in `δ`, then `γ`
and `δ` share the same global decision. -/
theorem termGlobalDecision_eq_of_indist {Δ : P → C → Option V}
    (hΔ : M.SolvesNonUnifTerminating Δ) {γ δ : M.admissible} {p : P} (hpγ : p ∈ M.obExec γ.1)
    (hpδ : p ∈ M.obExec δ.1) {t s : ℕ} {v : V} (hv : Δ p (γ.1 t) = some v)
    (hind : M.indist p (γ.1 t) (δ.1 s)) :
    M.termGlobalDecision Δ hΔ γ = M.termGlobalDecision Δ hΔ δ := by
  rw [M.termGlobalDecision_eq_of_eq_some hΔ hpγ hv]
  have hvδ : Δ p (δ.1 s) = some v := by rw [← hΔ.isAlg.eq_of_indist hind, hv]
  exact (M.termGlobalDecision_eq_of_eq_some hΔ hpδ hvδ).symm
/-- For uniform terminating consensus, any decision by any process equals `termGlobalDecision`. -/
theorem SolvesUnifTerminating.termGlobalDecision_eq_of_eq_some {M : SystemModel P C V}
    {Δ : P → C → Option V} (hU : M.SolvesUnifTerminating Δ) {γ : M.admissible} (p : P)
    {t : ℕ} {v : V} (hv : Δ p (γ.1 t) = some v) :
    M.termGlobalDecision Δ hU.solvesNonUnifTerminating γ = v := by
  obtain ⟨q, hq⟩ := M.nonempty_obExec γ.2
  obtain ⟨t', ht'⟩ := M.termGlobalDecision_spec Δ hU.solvesNonUnifTerminating γ q hq
  exact hU.unifAgreement γ.1 γ.2 q p t' t _ v ht' hv

end Terminating

section Stabilizing

variable {P C V : Type*} (M : SystemModel P C V)

/-- A local decision function `Δ : P → C → V` is a stabilizing consensus algorithm if it
depends only on local views (`indist`). -/
def IsStabilizingAlg (Δ : P → C → V) : Prop := ∀ p C₁ C₂, M.indist p C₁ C₂ → Δ p C₁ = Δ p C₂
/-- Definitional unfolding of `IsStabilizingAlg`. -/
theorem isStabilizingAlg_def (Δ : P → C → V) :
    M.IsStabilizingAlg Δ = (∀ p C₁ C₂, M.indist p C₁ C₂ → Δ p C₁ = Δ p C₂) := by rfl
/-- Characterization of stabilizing consensus algorithms. -/
@[simp, grind =]
theorem isStabilizingAlg_iff (Δ : P → C → V) :
    M.IsStabilizingAlg Δ ↔ ∀ p C₁ C₂, M.indist p C₁ C₂ → Δ p C₁ = Δ p C₂ := by rfl
/-- A stabilizing algorithm gives equal outputs on `p`-indistinguishable configurations. -/
theorem IsStabilizingAlg.eq_of_indist {M : SystemModel P C V} {Δ : P → C → V}
    (hΔ : M.IsStabilizingAlg Δ) {p : P} {C₁ C₂ : C} (h : M.indist p C₁ C₂) :
    Δ p C₁ = Δ p C₂ := ((isStabilizingAlg_iff M Δ).mp hΔ) p C₁ C₂ h

/-- `Δ` solves stabilizing consensus with weak validity (`(SA)`, `(V)`). -/
structure SolvesStabilizing (Δ : P → C → V) : Prop where
  /-- Underlying stabilizing algorithm property. -/
  isAlg : M.IsStabilizingAlg Δ
  /-- Stabilizing agreement `(SA)`: all obedient processes stabilize to one common value. -/
  agreement : ∀ γ ∈ M.admissible, ∃ v : V, ∀ p ∈ M.obExec γ, ∃ T, ∀ t ≥ T, Δ p (γ t) = v
  /-- Weak validity `(V)`: in a `v`-valent execution, obedient processes stabilize to `v`. -/
  validity : ∀ γ v, M.IsValent v γ → ∀ p ∈ M.obExec γ, ∃ T, ∀ t ≥ T, Δ p (γ t) = v
/-- Characterization of stabilizing consensus with weak validity. -/
theorem solvesStabilizing_iff (Δ : P → C → V) :
    M.SolvesStabilizing Δ ↔ M.IsStabilizingAlg Δ ∧
      (∀ γ ∈ M.admissible, ∃ v : V, ∀ p ∈ M.obExec γ, ∃ T, ∀ t ≥ T, Δ p (γ t) = v) ∧
      (∀ γ v, M.IsValent v γ → ∀ p ∈ M.obExec γ, ∃ T, ∀ t ≥ T, Δ p (γ t) = v) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩

/-- `Δ` solves strong stabilizing consensus (`(SA)`, `(SV)`). -/
structure SolvesStrongStabilizing (Δ : P → C → V) : Prop where
  /-- Underlying stabilizing algorithm property. -/
  isAlg : M.IsStabilizingAlg Δ
  /-- Strong validity and stabilizing agreement `(SA)` + `(SV)`. -/
  strongValidity : ∀ γ ∈ M.admissible,
    ∃ v : V, (∃ q, M.execInitVal γ q = v) ∧ ∀ p ∈ M.obExec γ, ∃ T, ∀ t ≥ T, Δ p (γ t) = v
/-- Characterization of strong stabilizing consensus. -/
theorem solvesStrongStabilizing_iff (Δ : P → C → V) :
    M.SolvesStrongStabilizing Δ ↔ M.IsStabilizingAlg Δ ∧
      (∀ γ ∈ M.admissible, ∃ v : V, (∃ q, M.execInitVal γ q = v) ∧
        ∀ p ∈ M.obExec γ, ∃ T, ∀ t ≥ T, Δ p (γ t) = v) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨a, b⟩ ↦ ⟨a, b⟩⟩

/-- Stabilizing agreement `(SA)` extracted from `SolvesStrongStabilizing`. -/
theorem SolvesStrongStabilizing.agreement {M : SystemModel P C V} {Δ : P → C → V}
    (h : M.SolvesStrongStabilizing Δ) {γ : ℕ → C} (hγ : γ ∈ M.admissible) :
    ∃ v : V, ∀ p ∈ M.obExec γ, ∃ T, ∀ t ≥ T, Δ p (γ t) = v :=
  let ⟨v, _, hv⟩ := h.strongValidity γ hγ; ⟨v, hv⟩

/-- Every strong stabilizing consensus algorithm solves weak stabilizing consensus. -/
theorem SolvesStrongStabilizing.solvesStabilizing {M : SystemModel P C V} {Δ : P → C → V}
    (h : M.SolvesStrongStabilizing Δ) : M.SolvesStabilizing Δ := by
  refine ⟨h.isAlg, fun _ hγ ↦ h.agreement hγ, fun γ v hv p hp ↦ ?_⟩
  obtain ⟨w, ⟨q, hq⟩, hw⟩ := h.strongValidity γ hv.admissible
  rw [← hq, hv.execInitVal_eq q] at hw; exact hw p hp

/-- Canonical global decision function `Δ : Σ → V` of a stabilizing consensus algorithm. -/
noncomputable def stabGlobalDecision (Δ : P → C → V) (hΔ : M.SolvesStabilizing Δ)
    (γ : M.admissible) : V := Classical.choose (hΔ.agreement γ.1 γ.2)
/-- Every obedient process in `γ` eventually stabilizes to `M.stabGlobalDecision Δ hΔ γ`. -/
theorem stabGlobalDecision_spec (Δ : P → C → V) (hΔ : M.SolvesStabilizing Δ) (γ : M.admissible) :
    ∀ p ∈ M.obExec γ.1, ∃ T : ℕ, ∀ t ≥ T, Δ p (γ.1 t) = M.stabGlobalDecision Δ hΔ γ :=
  Classical.choose_spec (hΔ.agreement γ.1 γ.2)
/-- An obedient stabilizing value in `γ` equals `M.stabGlobalDecision Δ hΔ γ`. -/
theorem stabGlobalDecision_eq_of_eventually_eq {Δ : P → C → V} (hΔ : M.SolvesStabilizing Δ)
    {γ : M.admissible} {p : P} (hp : p ∈ M.obExec γ.1) {v : V}
    (hv : ∃ T : ℕ, ∀ t ≥ T, Δ p (γ.1 t) = v) : M.stabGlobalDecision Δ hΔ γ = v := by
  obtain ⟨T₁, hT₁⟩ := M.stabGlobalDecision_spec Δ hΔ γ p hp
  obtain ⟨T₂, hT₂⟩ := hv
  rw [← hT₁ (max T₁ T₂) (le_max_left T₁ T₂), hT₂ (max T₁ T₂) (le_max_right T₁ T₂)]
/-- On a `v`-valent execution, `stabGlobalDecision` equals `v`. -/
theorem stabGlobalDecision_eq_of_isValent {Δ : P → C → V} (hΔ : M.SolvesStabilizing Δ)
    {γ : M.admissible} {v : V} (hv : M.IsValent v γ.1) : M.stabGlobalDecision Δ hΔ γ = v := by
  obtain ⟨p, hp⟩ := M.nonempty_obExec γ.2
  exact M.stabGlobalDecision_eq_of_eventually_eq hΔ hp (hΔ.validity γ.1 v hv p hp)
/-- If obedient `p` has `p`-indistinguishable configurations in `γ` and `δ` at all rounds,
then `γ` and `δ` have the same stabilizing global decision. -/
theorem stabGlobalDecision_eq_of_forall_indist {Δ : P → C → V} (hΔ : M.SolvesStabilizing Δ)
    {γ δ : M.admissible} {p : P} (hpγ : p ∈ M.obExec γ.1) (hpδ : p ∈ M.obExec δ.1)
    (hind : ∀ t, M.indist p (γ.1 t) (δ.1 t)) :
    M.stabGlobalDecision Δ hΔ γ = M.stabGlobalDecision Δ hΔ δ := by
  obtain ⟨T₁, hT₁⟩ := M.stabGlobalDecision_spec Δ hΔ γ p hpγ
  obtain ⟨T₂, hT₂⟩ := M.stabGlobalDecision_spec Δ hΔ δ p hpδ
  let T := max T₁ T₂
  rw [← hT₁ T (le_max_left T₁ T₂), ← hT₂ T (le_max_right T₁ T₂)]
  exact hΔ.isAlg.eq_of_indist (hind T)
/-- For strong stabilizing consensus, `stabGlobalDecision` is some process's initial value. -/
theorem SolvesStrongStabilizing.exists_initVal_eq_stabGlobalDecision {M : SystemModel P C V}
    {Δ : P → C → V} (h : M.SolvesStrongStabilizing Δ) (γ : M.admissible) :
    ∃ q, M.execInitVal γ.1 q = M.stabGlobalDecision Δ h.solvesStabilizing γ := by
  obtain ⟨p, hp⟩ := M.nonempty_obExec γ.2; obtain ⟨v, ⟨q, hq⟩, hv⟩ := h.strongValidity γ.1 γ.2
  exact ⟨q, by rw [hq, M.stabGlobalDecision_eq_of_eventually_eq h.solvesStabilizing hp (hv p hp)]⟩

end Stabilizing

end SystemModel

end Papers.arxiv_2411_07106
