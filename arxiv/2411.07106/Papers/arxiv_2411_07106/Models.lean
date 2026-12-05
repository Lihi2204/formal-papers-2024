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

public import Papers.arxiv_2411_07106.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max

/-!
# Heard-Of Systems, Independent Input Assignments, and Synchronous Message Adversaries

Heard-of sets (`HOSystem`, `def:HO`), the independent arbitrary input assignment condition
(`IsIIASystem`, `def:independentinputassumption`), full-information synchronous views, and the
synchronous message-adversary model (`maSystemModel`, `maHOSystem`, `maIsIIASystem`)
(under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Set

/-! ## Heard-Of Sets and Independent Arbitrary Input Assignments -/

/-- A `SystemModel` equipped with transitive heard-of sets `ho_p(C)` (`def:HO`). -/
structure HOSystem (P C V : Type*) extends SystemModel P C V where
  /-- Processes `p` has (transitively) heard of in configuration `C`. -/
  ho : P → C → Set P
  /-- Every process always hears of itself. -/
  ho_self : ∀ p C', p ∈ ho p C'
  /-- `p`-indistinguishable configurations have identical `p`-heard-of sets. -/
  ho_indist : ∀ p C₁ C₂, indist p C₁ C₂ → ho p C₁ = ho p C₂
  /-- Heard-of sets grow monotonically along admissible executions. -/
  ho_mono : ∀ γ ∈ admissible, ∀ p ⦃t₁ t₂⦄, t₁ ≤ t₂ → ho p (γ t₁) ⊆ ho p (γ t₂)
  /-- If `x` is heard by `q` at round `t` in `q`-indistinguishable executions, initial values of
  `x` match. -/
  ho_initVal : ∀ γ ∈ admissible, ∀ δ ∈ admissible, ∀ q t x,
    x ∈ ho q (γ t) → x ∈ ho q (δ t) → indist q (γ t) (δ t) →
    toSystemModel.execInitVal γ x = toSystemModel.execInitVal δ x

namespace HOSystem

section Basic

variable {P C V : Type*} (H : HOSystem P C V)

/-- Execution-level heard-of set `HO_p(γ) = ⋃ t, ho_p(γ t)`. -/
def hoExec (γ : ℕ → C) (p : P) : Set P := ⋃ t, H.ho p (γ t)

/-- Definitional unfolding of `hoExec`. -/
theorem hoExec_def (γ : ℕ → C) (p : P) : H.hoExec γ p = ⋃ t, H.ho p (γ t) := by rfl

/-- Membership characterization for `hoExec`. -/
@[simp, grind =]
theorem mem_hoExec_iff {γ : ℕ → C} {p x : P} : x ∈ H.hoExec γ p ↔ ∃ t, x ∈ H.ho p (γ t) := by
  simp [hoExec_def]

/-- Round-`t` heard-of set is a subset of `hoExec`. -/
theorem ho_subset_hoExec (γ : ℕ → C) (p : P) (t : ℕ) : H.ho p (γ t) ⊆ H.hoExec γ p :=
  fun _ hx ↦ (mem_hoExec_iff H).mpr ⟨t, hx⟩

/-- Every process hears of itself in every execution. -/
theorem self_mem_hoExec (γ : ℕ → C) (p : P) : p ∈ H.hoExec γ p :=
  H.ho_subset_hoExec γ p 0 (H.ho_self p (γ 0))

/-- Pointwise `p`-indistinguishable executions share `hoExec`. -/
theorem hoExec_eq_of_indist {γ δ : ℕ → C} {p : P} (h : ∀ t, H.indist p (γ t) (δ t)) :
    H.hoExec γ p = H.hoExec δ p := by
  ext x; simp only [mem_hoExec_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, H.ho_indist p (γ t) (δ t) (h t) ▸ ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, (H.ho_indist p (γ t) (δ t) (h t)).symm ▸ ht⟩⟩

/-- Initial value equality from membership in `ho q (γ t)` and `indist q (γ t) (δ t)`. -/
theorem execInitVal_eq_of_mem_ho {γ δ : ℕ → C} (hγ : γ ∈ H.admissible) (hδ : δ ∈ H.admissible)
    {q x : P} {t : ℕ} (hx : x ∈ H.ho q (γ t)) (hind : H.indist q (γ t) (δ t)) :
    H.toSystemModel.execInitVal γ x = H.toSystemModel.execInitVal δ x :=
  H.ho_initVal γ hγ δ hδ q t x hx (H.ho_indist q (γ t) (δ t) hind ▸ hx) hind

/-- Broadcasters `bc(γ)`: processes heard by every permanently obedient process in `γ`. -/
def broadcasters (γ : ℕ → C) : Set P :=
  { p : P | ∀ q ∈ H.toSystemModel.obExec γ, p ∈ H.hoExec γ q }

/-- Definitional unfolding of `broadcasters`. -/
theorem broadcasters_def (γ : ℕ → C) :
    H.broadcasters γ = { p : P | ∀ q ∈ H.toSystemModel.obExec γ, p ∈ H.hoExec γ q } := by rfl

/-- Membership characterization for `broadcasters`. -/
@[simp, grind =]
theorem mem_broadcasters_iff {γ : ℕ → C} {p : P} :
    p ∈ H.broadcasters γ ↔ ∀ q ∈ H.toSystemModel.obExec γ, p ∈ H.hoExec γ q := by
  simp [broadcasters_def]

/-- Admissible executions `Σ^(I)` with initial value assignment `I : P → V`. -/
def admissibleWith (I : P → V) : Set (ℕ → C) :=
  { γ ∈ H.admissible | H.toSystemModel.execInitVal γ = I }

/-- Definitional unfolding of `admissibleWith`. -/
theorem admissibleWith_def (I : P → V) :
    H.admissibleWith I = { γ ∈ H.admissible | H.toSystemModel.execInitVal γ = I } := by rfl

/-- Membership characterization for `admissibleWith`. -/
@[simp, grind =]
theorem mem_admissibleWith_iff {I : P → V} {γ : ℕ → C} :
    γ ∈ H.admissibleWith I ↔ γ ∈ H.admissible ∧ H.toSystemModel.execInitVal γ = I := by
  simp [admissibleWith_def]

/-- An execution is `v`-valent iff it belongs to `admissibleWith (fun _ ↦ v)`. -/
theorem isValent_iff_mem_admissibleWith_const {v : V} {γ : ℕ → C} :
    H.toSystemModel.IsValent v γ ↔ γ ∈ H.admissibleWith (fun _ ↦ v) := by
  simp [SystemModel.isValent_iff, mem_admissibleWith_iff, funext_iff]

end Basic

section IIA

variable {P C V : Type*}

/-- Structure-preserving isomorphism `f_{I,J} : Σ^(I) ≃ Σ^(J)` (`def:independentinputassumption`).
-/
structure IsIIAEquiv (H : HOSystem P C V) {I J : P → V}
    (e : H.admissibleWith I ≃ H.admissibleWith J) : Prop where
  /-- Preserves obedience at every round. -/
  ob_eq : ∀ γ : H.admissibleWith I, ∀ t, H.ob ((e γ).1 t) = H.ob (γ.1 t)
  /-- Preserves pairwise `p`-indistinguishability at every round. -/
  indist_iff : ∀ γ δ : H.admissibleWith I, ∀ p t,
    H.indist p ((e γ).1 t) ((e δ).1 t) ↔ H.indist p (γ.1 t) (δ.1 t)
  /-- Preserves `p`-heard-of sets at every round. -/
  ho_eq : ∀ γ : H.admissibleWith I, ∀ p t, H.ho p ((e γ).1 t) = H.ho p (γ.1 t)
  /-- Preserves local view whenever `I` and `J` agree on `ho_p(γ t)`. -/
  indist_self_of_eq_on_ho : ∀ γ : H.admissibleWith I, ∀ p t,
    (∀ q ∈ H.ho p (γ.1 t), I q = J q) → H.indist p (γ.1 t) ((e γ).1 t)

/-- Characterization of `IsIIAEquiv`. -/
theorem isIIAEquiv_iff (H : HOSystem P C V) {I J : P → V}
    (e : H.admissibleWith I ≃ H.admissibleWith J) :
    IsIIAEquiv H e ↔
      (∀ γ : H.admissibleWith I, ∀ t, H.ob ((e γ).1 t) = H.ob (γ.1 t)) ∧
      (∀ γ δ : H.admissibleWith I, ∀ p t,
        H.indist p ((e γ).1 t) ((e δ).1 t) ↔ H.indist p (γ.1 t) (δ.1 t)) ∧
      (∀ γ : H.admissibleWith I, ∀ p t, H.ho p ((e γ).1 t) = H.ho p (γ.1 t)) ∧
      (∀ γ : H.admissibleWith I, ∀ p t,
        (∀ q ∈ H.ho p (γ.1 t), I q = J q) → H.indist p (γ.1 t) ((e γ).1 t)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨a, b, c, d⟩ ↦ ⟨a, b, c, d⟩⟩

/-- An IIA isomorphism preserves execution-level obedience. -/
theorem IsIIAEquiv.obExec_eq {H : HOSystem P C V} {I J : P → V}
    {e : H.admissibleWith I ≃ H.admissibleWith J} (he : IsIIAEquiv H e)
    (γ : H.admissibleWith I) : H.toSystemModel.obExec (e γ).1 = H.toSystemModel.obExec γ.1 := by
  ext p; simp [SystemModel.mem_obExec_iff, he.ob_eq γ]

/-- An IIA isomorphism preserves execution-level heard-of sets. -/
theorem IsIIAEquiv.hoExec_eq {H : HOSystem P C V} {I J : P → V}
    {e : H.admissibleWith I ≃ H.admissibleWith J} (he : IsIIAEquiv H e)
    (γ : H.admissibleWith I) (p : P) : H.hoExec (e γ).1 p = H.hoExec γ.1 p := by
  ext q; simp [mem_hoExec_iff, he.ho_eq γ]

/-- An IIA isomorphism preserves the broadcaster set `bc(γ)`. -/
theorem IsIIAEquiv.broadcasters_eq {H : HOSystem P C V} {I J : P → V}
    {e : H.admissibleWith I ≃ H.admissibleWith J} (he : IsIIAEquiv H e)
    (γ : H.admissibleWith I) : H.broadcasters (e γ).1 = H.broadcasters γ.1 := by
  ext p; simp [mem_broadcasters_iff, he.obExec_eq γ, he.hoExec_eq γ]

/-- Independent arbitrary input assignment condition (`def:independentinputassumption`). -/
structure IsIIASystem (H : HOSystem P C V) : Prop where
  /-- Every initial input assignment has at least one admissible execution. -/
  nonempty_admissibleWith : ∀ I : P → V, (H.admissibleWith I).Nonempty
  /-- Any two input-assignment fibers admit an IIA isomorphism. -/
  exists_equiv : ∀ I J : P → V, ∃ e : H.admissibleWith I ≃ H.admissibleWith J, IsIIAEquiv H e

/-- Characterization of `IsIIASystem`. -/
theorem isIIASystem_iff (H : HOSystem P C V) :
    H.IsIIASystem ↔ (∀ I : P → V, (H.admissibleWith I).Nonempty) ∧
      ∀ I J : P → V, ∃ e : H.admissibleWith I ≃ H.admissibleWith J, IsIIAEquiv H e :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨a, b⟩ ↦ ⟨a, b⟩⟩

/-- In an IIA system, a `v`-valent admissible execution exists for every `v : V`. -/
theorem IsIIASystem.exists_isValent {H : HOSystem P C V} (hIIA : H.IsIIASystem) (v : V) :
    ∃ γ, H.toSystemModel.IsValent v γ := by
  obtain ⟨γ, hγ⟩ := hIIA.nonempty_admissibleWith (fun _ ↦ v)
  exact ⟨γ, (isValent_iff_mem_admissibleWith_const H).mpr hγ⟩

end IIA

end HOSystem

/-- Restricting admissible executions preserves strong stabilizing consensus solvability. -/
theorem SystemModel.SolvesStrongStabilizing.mono_admissible {P C V : Type*}
    {M₁ M₂ : SystemModel P C V} {Δ : P → C → V} (hind : M₁.indist = M₂.indist)
    (hob : M₁.ob = M₂.ob) (hinit : M₁.initVal = M₂.initVal)
    (hadm : M₁.admissible ⊆ M₂.admissible) (hΔ : M₂.SolvesStrongStabilizing Δ) :
    M₁.SolvesStrongStabilizing Δ := by
  refine ⟨(M₁.isStabilizingAlg_iff Δ).mpr fun p C₁ C₂ h ↦
      (M₂.isStabilizingAlg_iff Δ).mp hΔ.isAlg p C₁ C₂ (hind ▸ h), fun γ hγ ↦ ?_⟩
  obtain ⟨v, ⟨q, hq⟩, hv⟩ := hΔ.strongValidity γ (hadm hγ)
  exact ⟨v, ⟨q, by simpa [SystemModel.execInitVal_apply, hinit] using hq⟩,
    fun p hp ↦ hv p (by simpa [SystemModel.mem_obExec_iff, hob] using hp)⟩

/-! ## Synchronous Full-Information Views and Message Adversary System -/

/-- Synchronous communication pattern: `G t q p` indicates a directed edge `q → p` in round
`t + 1`. -/
abbrev CommPattern (P : Type*) := ℕ → P → P → Prop

/-- Recursive full-information local view tree in a synchronous network. -/
inductive SyncLocalView (P V : Type*) where
  | init : V → SyncLocalView P V
  | step : (P → Option (SyncLocalView P V)) → SyncLocalView P V

/-- Round-`t` full-information local view of process `p` under input `I` and pattern `G` (with
implicit self-loops). -/
noncomputable def syncLocalView {P V : Type*} (I : P → V) (G : CommPattern P) :
    ℕ → P → SyncLocalView P V
  | 0, p => .init (I p)
  | t + 1, p => .step fun q ↦ by
      classical
      exact if q = p ∨ G t q p then some (syncLocalView I G t q) else none

@[simp]
theorem syncLocalView_zero {P V : Type*} (I : P → V) (G : CommPattern P) (p : P) :
    syncLocalView I G 0 p = .init (I p) := by rfl

@[simp]
theorem syncLocalView_succ {P V : Type*} (I : P → V) (G : CommPattern P) (t : ℕ) (p : P) :
    syncLocalView I G (t + 1) p = .step fun q ↦ by
      classical exact if q = p ∨ G t q p then some (syncLocalView I G t q) else none := by rfl

/-- Depth of a `SyncLocalView` along `p`'s self-loop branch. -/
noncomputable def viewDepth {P V : Type*} (p : P) (w : SyncLocalView P V) : ℕ :=
  @SyncLocalView.rec P V (fun _ ↦ ℕ) (fun _ ↦ ℕ)
    (fun _ ↦ 0) (fun _ ih ↦ ih p + 1) 0 (fun _ d ↦ d) w

@[simp] theorem viewDepth_init {P V : Type*} (p : P) (v : V) :
    viewDepth p (.init v : SyncLocalView P V) = 0 := by rfl

@[simp] theorem viewDepth_step {P V : Type*} (p : P) (f : P → Option (SyncLocalView P V)) :
    viewDepth p (.step f) = match f p with | some w => viewDepth p w + 1 | none => 1 := by
  unfold viewDepth
  dsimp only
  cases h : f p <;> simp

@[simp] theorem viewDepth_syncLocalView {P V : Type*} (I : P → V) (G : CommPattern P) (t : ℕ)
    (p : P) : viewDepth p (syncLocalView I G t p) = t := by
  induction t with | zero => simp | succ t ih => simp [ih]

/-- Self initial value extracted along `p`'s self-loop branch. -/
noncomputable def selfInit {P V : Type*} (p : P) (w : SyncLocalView P V) : Option V :=
  @SyncLocalView.rec P V (fun _ ↦ Option V) (fun _ ↦ Option V)
    (fun v ↦ some v) (fun _ ih ↦ ih p) none (fun _ r ↦ r) w

@[simp] theorem selfInit_init {P V : Type*} (p : P) (v : V) :
    selfInit p (.init v : SyncLocalView P V) = some v := by rfl

@[simp] theorem selfInit_step {P V : Type*} (p : P) (f : P → Option (SyncLocalView P V)) :
    selfInit p (.step f) = (f p).bind (selfInit p) := by
  unfold selfInit
  dsimp only
  cases h : f p <;> simp

@[simp] theorem selfInit_syncLocalView {P V : Type*} (I : P → V) (G : CommPattern P) (t : ℕ)
    (p : P) : selfInit p (syncLocalView I G t p) = some (I p) := by
  induction t with | zero => simp | succ t ih => simp [ih]

/-- Equality of `syncLocalView` at round `t + 1` implies equality at round `t`. -/
theorem syncLocalView_eq_pred {P V : Type*} {I₁ I₂ : P → V} {G₁ G₂ : CommPattern P} {t : ℕ}
    {p : P} (h : syncLocalView I₁ G₁ (t + 1) p = syncLocalView I₂ G₂ (t + 1) p) :
    syncLocalView I₁ G₁ t p = syncLocalView I₂ G₂ t p := by
  simpa using congrFun (SyncLocalView.step.inj h) p

/-- Full-information view recall: equality of `syncLocalView` at `t` implies equality for `r ≤ t`.
-/
theorem syncLocalView_eq_of_le {P V : Type*} {I₁ I₂ : P → V} {G₁ G₂ : CommPattern P} {t r : ℕ}
    {p : P} (h : syncLocalView I₁ G₁ t p = syncLocalView I₂ G₂ t p) (hr : r ≤ t) :
    syncLocalView I₁ G₁ r p = syncLocalView I₂ G₂ r p := by
  induction t generalizing r with
  | zero => cases Nat.le_zero.mp hr; exact h
  | succ t ih =>
      rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · exact h
      · exact ih (syncLocalView_eq_pred h) (Nat.lt_succ_iff.mp hlt)

/-- `syncLocalView` at round `t` depends only on `I` and the first `t` graphs of `G`. -/
theorem syncLocalView_eq_of_prefix {P V : Type*} {I₁ I₂ : P → V} {G₁ G₂ : CommPattern P} {t : ℕ}
    (hI : I₁ = I₂) (hG : ∀ r < t, ∀ q p, G₁ r q p ↔ G₂ r q p) (p : P) :
    syncLocalView I₁ G₁ t p = syncLocalView I₂ G₂ t p := by
  induction t generalizing p with
  | zero => subst hI; rfl
  | succ t ih =>
      simp only [syncLocalView_succ, SyncLocalView.step.injEq]
      funext q
      have hq : ∀ r < t, ∀ q' p', G₁ r q' p' ↔ G₂ r q' p' :=
        fun r hr ↦ hG r (Nat.lt_succ_of_lt hr)
      by_cases h1 : q = p ∨ G₁ t q p
      · have h2 : q = p ∨ G₂ t q p := h1.imp id (fun h ↦ (hG t (Nat.lt_succ_self t) q p).mp h)
        simp [h1, h2, ih hq q]
      · have h2 : ¬ (q = p ∨ G₂ t q p) := fun h ↦
          h1 (h.imp id (fun h' ↦ (hG t (Nat.lt_succ_self t) q p).mpr h'))
        simp [h1, h2]

/-- Equality of `p`'s views for two patterns under `I` is equivalent to equality under `J`. -/
theorem syncLocalView_eq_iff_change_init {P V : Type*} (I J : P → V) (G₁ G₂ : CommPattern P)
    (t : ℕ) (p : P) :
    syncLocalView I G₁ t p = syncLocalView I G₂ t p ↔
      syncLocalView J G₁ t p = syncLocalView J G₂ t p := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
      simp only [syncLocalView_succ, SyncLocalView.step.injEq, funext_iff]
      refine forall_congr' fun q ↦ ?_
      by_cases h1 : q = p ∨ G₁ t q p <;> by_cases h2 : q = p ∨ G₂ t q p <;>
        simp [h1, h2, ih q]

/-- Causal heard-of set at round `t` for pattern `G` (with implicit self-loops). -/
def syncHeard {P : Type*} (G : CommPattern P) : ℕ → P → Set P
  | 0, p => {p}
  | t + 1, p => ⋃ q ∈ {q | q = p ∨ G t q p}, syncHeard G t q

@[simp] theorem syncHeard_zero {P : Type*} (G : CommPattern P) (p : P) :
    syncHeard G 0 p = {p} := by rfl
@[simp] theorem syncHeard_succ {P : Type*} (G : CommPattern P) (t : ℕ) (p : P) :
    syncHeard G (t + 1) p = ⋃ q ∈ {q | q = p ∨ G t q p}, syncHeard G t q := by rfl

theorem mem_syncHeard_succ_iff {P : Type*} (G : CommPattern P) (t : ℕ) (p x : P) :
    x ∈ syncHeard G (t + 1) p ↔ ∃ q, (q = p ∨ G t q p) ∧ x ∈ syncHeard G t q := by simp

theorem self_mem_syncHeard {P : Type*} (G : CommPattern P) (t : ℕ) (p : P) :
    p ∈ syncHeard G t p := by
  induction t with
  | zero => simp
  | succ t ih => exact (mem_syncHeard_succ_iff G t p p).mpr ⟨p, Or.inl rfl, ih⟩

theorem syncHeard_step {P : Type*} (G : CommPattern P) (t : ℕ) (p : P) :
    syncHeard G t p ⊆ syncHeard G (t + 1) p :=
  fun _ hx ↦ (mem_syncHeard_succ_iff G t p _).mpr ⟨p, Or.inl rfl, hx⟩

theorem syncHeard_mono {P : Type*} (G : CommPattern P) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (p : P) :
    syncHeard G t₁ p ⊆ syncHeard G t₂ p := by
  induction t₂ with
  | zero => cases Nat.le_zero.mp h; exact Subset.rfl
  | succ t₂ ih =>
      rcases Nat.eq_or_lt_of_le h with rfl | hlt
      · exact Subset.rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (syncHeard_step G t₂ p)

private noncomputable def viewHeardAux {P V : Type*} : SyncLocalView P V → P → Set P :=
  @SyncLocalView.rec P V (fun _ ↦ P → Set P) (fun _ ↦ P → Set P)
    (fun _ q ↦ {q}) (fun _ ih _ ↦ ⋃ r, ih r r) (fun _ ↦ ∅) (fun _ s ↦ s)

/-- Heard-of set extracted from a `SyncLocalView`. -/
noncomputable def viewHeard {P V : Type*} (p : P) (w : SyncLocalView P V) : Set P :=
  viewHeardAux w p

@[simp] theorem viewHeard_init {P V : Type*} (p : P) (v : V) :
    viewHeard p (.init v : SyncLocalView P V) = {p} := by rfl

@[simp] theorem viewHeard_step {P V : Type*} (p : P) (f : P → Option (SyncLocalView P V)) :
    viewHeard p (.step f) = ⋃ q, match f q with | some w => viewHeard q w | none => ∅ := by
  unfold viewHeard viewHeardAux
  dsimp only
  congr 1; funext q; cases h : f q <;> simp

@[simp]
theorem viewHeard_syncLocalView {P V : Type*} (I : P → V) (G : CommPattern P) (t : ℕ) (p : P) :
    viewHeard p (syncLocalView I G t p) = syncHeard G t p := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
      ext x; simp only [syncLocalView_succ, viewHeard_step, mem_iUnion, mem_syncHeard_succ_iff]
      refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨q, h, hq⟩ ↦ ⟨q, by simpa [h, ih] using hq⟩⟩
      by_cases h : q = p ∨ G t q p
      · exact ⟨q, h, by simpa [h, ih] using hq⟩
      · simp [h] at hq

theorem mem_syncHeard_imp_init_eq {P V : Type*} {I₁ I₂ : P → V} {G₁ G₂ : CommPattern P} {t : ℕ}
    {q x : P} (hx : x ∈ syncHeard G₁ t q)
    (h : syncLocalView I₁ G₁ t q = syncLocalView I₂ G₂ t q) : I₁ x = I₂ x := by
  induction t generalizing q with
  | zero =>
      simp only [syncHeard_zero, mem_singleton_iff] at hx
      subst hx; exact SyncLocalView.init.inj h
  | succ t ih =>
      obtain ⟨s, hs, hxs⟩ := (mem_syncHeard_succ_iff G₁ t q x).mp hx
      have hfn := congrFun (SyncLocalView.step.inj h) s
      simp only [hs, ↓reduceIte] at hfn
      by_cases hs₂ : s = q ∨ G₂ t s q
      · exact ih hxs (by simpa [hs₂] using hfn)
      · simp [hs₂] at hfn

theorem syncLocalView_eq_of_eq_on_syncHeard {P V : Type*} {I J : P → V} {G : CommPattern P}
    {t : ℕ} {p : P} (h : ∀ q ∈ syncHeard G t p, I q = J q) :
    syncLocalView I G t p = syncLocalView J G t p := by
  induction t generalizing p with
  | zero => simp [h p (by simp)]
  | succ t ih =>
      simp only [syncLocalView_succ, SyncLocalView.step.injEq]
      funext q
      by_cases hq : q = p ∨ G t q p
      · simp only [hq, ↓reduceIte, Option.some.injEq]
        exact ih fun x hx ↦ h x ((mem_syncHeard_succ_iff G t p x).mpr ⟨q, hq, hx⟩)
      · simp [hq]

/-- Causal reachability in `k` steps starting at round `r` under `G`. -/
def causalReachSteps {P : Type*} (G : CommPattern P) (r : ℕ) : ℕ → P → P → Prop
  | 0, q, p => q = p
  | k + 1, q, p => ∃ s, causalReachSteps G r k q s ∧ (s = p ∨ G (r + k) s p)

@[simp] theorem causalReachSteps_zero {P : Type*} (G : CommPattern P) (r : ℕ) (q p : P) :
    causalReachSteps G r 0 q p ↔ q = p := by rfl
@[simp] theorem causalReachSteps_succ {P : Type*} (G : CommPattern P) (r k : ℕ) (q p : P) :
    causalReachSteps G r (k + 1) q p ↔
      ∃ s, causalReachSteps G r k q s ∧ (s = p ∨ G (r + k) s p) := by rfl

theorem causalReachSteps_refl {P : Type*} (G : CommPattern P) (r k : ℕ) (p : P) :
    causalReachSteps G r k p p := by
  induction k with | zero => simp | succ k ih => exact ⟨p, ih, Or.inl rfl⟩

theorem causalReachSteps_trans {P : Type*} (G : CommPattern P) {r k₁ k₂ : ℕ} {q s p : P}
    (h₁ : causalReachSteps G r k₁ q s) (h₂ : causalReachSteps G (r + k₁) k₂ s p) :
    causalReachSteps G r (k₁ + k₂) q p := by
  induction k₂ generalizing p with
  | zero => simp only [causalReachSteps_zero] at h₂; subst h₂; exact h₁
  | succ k₂ ih =>
      obtain ⟨m, hm, hmp⟩ := h₂
      rw [← Nat.add_assoc]
      exact ⟨m, ih hm, by rwa [Nat.add_assoc] at hmp⟩

theorem causalReachSteps_mono {P : Type*} (G : CommPattern P) {r k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    {q p : P} (hr : causalReachSteps G r k₁ q p) : causalReachSteps G r k₂ q p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact causalReachSteps_trans G hr (causalReachSteps_refl G (r + k₁) d p)

theorem causalReachSteps_syncHeard_subset {P : Type*} (G : CommPattern P) {r k : ℕ} {q p : P}
    (h : causalReachSteps G r k q p) : syncHeard G r q ⊆ syncHeard G (r + k) p := by
  induction k generalizing p with
  | zero => simp only [causalReachSteps_zero] at h; subst h; exact Subset.rfl
  | succ k ih =>
      obtain ⟨s, hs, hsp⟩ := h
      intro x hx; rw [← Nat.add_assoc]
      exact (mem_syncHeard_succ_iff G (r + k) p x).mpr ⟨s, hsp, ih hs hx⟩

theorem mem_syncHeard_iff_causalReachSteps {P : Type*} (G : CommPattern P) (t : ℕ) (q p : P) :
    q ∈ syncHeard G t p ↔ causalReachSteps G 0 t q p := by
  induction t generalizing p with
  | zero => simp
  | succ t ih =>
      simp only [mem_syncHeard_succ_iff, causalReachSteps_succ, zero_add]
      exact exists_congr fun s ↦
        ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(ih s).mp h₂, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, (ih s).mpr h₁⟩⟩

private noncomputable def subViewsAtDepthAux {P V : Type*} [Fintype P] :
    SyncLocalView P V → ℕ → P → List (P × SyncLocalView P V) :=
  @SyncLocalView.rec P V
    (fun _ ↦ ℕ → P → List (P × SyncLocalView P V))
    (fun _ ↦ ℕ → P → List (P × SyncLocalView P V))
    (fun v k p ↦ if k = 0 then [(p, .init v)] else [])
    (fun f ih k p ↦ match k with
      | 0 => [(p, .step f)]
      | k + 1 => by
          classical
          exact Finset.univ.toList.flatMap fun s ↦ ih s k s)
    (fun _ _ ↦ [])
    (fun _ res k p ↦ res k p)

/-- Subviews at depth `k` inside a `SyncLocalView`, pairing sender `q` with `q`'s view. -/
noncomputable def subViewsAtDepth {P V : Type*} [Fintype P]
    (k : ℕ) (p : P) (w : SyncLocalView P V) : List (P × SyncLocalView P V) :=
  subViewsAtDepthAux w k p

@[simp] theorem subViewsAtDepth_zero {P V : Type*} [Fintype P] (p : P) (w : SyncLocalView P V) :
    subViewsAtDepth 0 p w = [(p, w)] := by
  unfold subViewsAtDepth subViewsAtDepthAux
  cases w <;> rfl

@[simp] theorem subViewsAtDepth_succ_init {P V : Type*} [Fintype P] (k : ℕ) (p : P) (v : V) :
    subViewsAtDepth (k + 1) p (.init v : SyncLocalView P V) = [] := by
  unfold subViewsAtDepth subViewsAtDepthAux; rfl

@[simp] theorem subViewsAtDepth_succ_step {P V : Type*} [Fintype P] (k : ℕ) (p : P)
    (f : P → Option (SyncLocalView P V)) :
    subViewsAtDepth (k + 1) p (.step f) = by
      classical
      exact Finset.univ.toList.flatMap fun s ↦
        match f s with
        | some w => subViewsAtDepth k s w
        | none => [] := by
  unfold subViewsAtDepth subViewsAtDepthAux
  dsimp only
  congr 1; funext s; cases h : f s <;> simp

theorem mem_subViewsAtDepth_syncLocalView_iff {P V : Type*} [Fintype P] (I : P → V)
    (G : CommPattern P) (r k : ℕ) (p q : P) (w : SyncLocalView P V) :
    (q, w) ∈ subViewsAtDepth k p (syncLocalView I G (r + k) p) ↔
      causalReachSteps G r k q p ∧ w = syncLocalView I G r q := by
  induction k generalizing p with
  | zero =>
      simp only [Nat.add_zero, subViewsAtDepth_zero, List.mem_singleton, Prod.mk.injEq,
        causalReachSteps_zero]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | succ k ih =>
      rw [← Nat.add_assoc, syncLocalView_succ]
      simp only [subViewsAtDepth_succ_step, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
        true_and, causalReachSteps_succ]
      constructor
      · rintro ⟨s, hs⟩
        by_cases hsp : s = p ∨ G (r + k) s p
        · obtain ⟨hreach, hw⟩ := (ih s).mp (by simpa [hsp] using hs)
          exact ⟨⟨s, hreach, hsp⟩, hw⟩
        · simp [hsp] at hs
      · rintro ⟨⟨s, hreach, hsp⟩, hw⟩
        exact ⟨s, by simpa [hsp, ih s] using ⟨hreach, hw⟩⟩

/-- Initial values recorded in a `SyncLocalView` as a `Finset`. -/
noncomputable def viewInitFinset {P V : Type*} [Fintype P] (w : SyncLocalView P V) : Finset V :=
  @SyncLocalView.rec P V (fun _ ↦ Finset V) (fun _ ↦ Finset V)
    (fun v ↦ by classical exact {v})
    (fun _ ih ↦ by classical exact Finset.univ.biUnion ih)
    ∅
    (fun _ s ↦ s)
    w

@[simp] theorem viewInitFinset_init {P V : Type*} [Fintype P] (v : V) :
    viewInitFinset (.init v : SyncLocalView P V) = {v} := by
  unfold viewInitFinset; rfl

@[simp] theorem viewInitFinset_step {P V : Type*} [Fintype P]
    (f : P → Option (SyncLocalView P V)) :
    viewInitFinset (.step f) = by
      classical
      exact Finset.univ.biUnion fun s ↦
        match f s with
        | some w => viewInitFinset w
        | none => ∅ := by
  unfold viewInitFinset
  classical
  dsimp only
  refine Finset.biUnion_congr rfl fun s _ ↦ ?_
  cases h : f s <;> simp

theorem mem_viewInitFinset_syncLocalView_iff {P V : Type*} [Fintype P] (I : P → V)
    (G : CommPattern P) (t : ℕ) (q : P) (v : V) :
    v ∈ viewInitFinset (syncLocalView I G t q) ↔ ∃ s ∈ syncHeard G t q, I s = v := by
  induction t generalizing q with
  | zero => simp [eq_comm]
  | succ t ih =>
      classical
      simp only [syncLocalView_succ, viewInitFinset_step, Finset.mem_biUnion, Finset.mem_univ,
        true_and, mem_syncHeard_succ_iff]
      constructor
      · rintro ⟨r, hr⟩
        by_cases hrq : r = q ∨ G t r q
        · obtain ⟨s, hs, rfl⟩ := (ih r).mp (by simpa [hrq] using hr)
          exact ⟨s, ⟨r, hrq, hs⟩, rfl⟩
        · simp [hrq] at hr
      · rintro ⟨s, ⟨r, hrq, hs⟩, rfl⟩
        exact ⟨r, by simpa [hrq, ih] using ⟨s, hs, rfl⟩⟩

theorem viewInitFinset_syncLocalView_nonempty {P V : Type*} [Fintype P] (I : P → V)
    (G : CommPattern P) (t : ℕ) (q : P) :
    (viewInitFinset (syncLocalView I G t q)).Nonempty :=
  ⟨I q, (mem_viewInitFinset_syncLocalView_iff I G t q (I q)).mpr
    ⟨q, self_mem_syncHeard G t q, rfl⟩⟩

/-- Minimum initial value recorded in a `SyncLocalView`, using fallback `d` if empty. -/
noncomputable def viewMinInit {P V : Type*} [Fintype P] [LinearOrder V] (d : V)
    (w : SyncLocalView P V) : V := by
  classical
  exact if h : (viewInitFinset w).Nonempty then (viewInitFinset w).min' h else d

theorem viewMinInit_syncLocalView_le {P V : Type*} [Fintype P] [LinearOrder V] (d : V)
    (I : P → V) (G : CommPattern P) (t : ℕ) {q s : P} (hs : s ∈ syncHeard G t q) :
    viewMinInit d (syncLocalView I G t q) ≤ I s := by
  classical
  have hne := viewInitFinset_syncLocalView_nonempty I G t q
  unfold viewMinInit
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.min'_le _ _ ((mem_viewInitFinset_syncLocalView_iff I G t q (I s)).mpr ⟨s, hs, rfl⟩)

theorem exists_mem_syncHeard_eq_viewMinInit {P V : Type*} [Fintype P] [LinearOrder V] (d : V)
    (I : P → V) (G : CommPattern P) (t : ℕ) (q : P) :
    ∃ s ∈ syncHeard G t q, I s = viewMinInit d (syncLocalView I G t q) := by
  classical
  have hne := viewInitFinset_syncLocalView_nonempty I G t q
  have hmem := Finset.min'_mem (viewInitFinset (syncLocalView I G t q)) hne
  unfold viewMinInit
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact (mem_viewInitFinset_syncLocalView_iff I G t q _).mp hmem

/-- Global configuration of a synchronous message-adversary execution. -/
structure SyncConfig (P V : Type*) where
  /-- Current round number. -/
  round : ℕ
  /-- Initial input assignment. -/
  init : P → V
  /-- Prefix of communication graphs (active for rounds `< round`). -/
  history : CommPattern P

namespace SyncConfig

/-- Full-information local view of process `p` in configuration `C`. -/
noncomputable def localView {P V : Type*} (C : SyncConfig P V) (p : P) : SyncLocalView P V :=
  syncLocalView C.init C.history C.round p

theorem localView_def {P V : Type*} (C : SyncConfig P V) (p : P) :
    C.localView p = syncLocalView C.init C.history C.round p := by rfl

theorem round_eq_of_localView_eq {P V : Type*} {C₁ C₂ : SyncConfig P V} {p : P}
    (h : C₁.localView p = C₂.localView p) : C₁.round = C₂.round := by
  simpa [localView_def] using congrArg (viewDepth p) h

theorem init_eq_of_localView_eq {P V : Type*} {C₁ C₂ : SyncConfig P V} {p : P}
    (h : C₁.localView p = C₂.localView p) : C₁.init p = C₂.init p := by
  simpa [localView_def] using congrArg (selfInit p) h

end SyncConfig

/-- Canonical synchronous execution induced by input assignment `I` and pattern `G`. -/
def syncExec {P V : Type*} (I : P → V) (G : CommPattern P) (t : ℕ) : SyncConfig P V :=
  ⟨t, I, fun r q p ↦ r < t ∧ G r q p⟩

theorem syncExec_def {P V : Type*} (I : P → V) (G : CommPattern P) (t : ℕ) :
    syncExec I G t = ⟨t, I, fun r q p ↦ r < t ∧ G r q p⟩ := by rfl

@[simp] theorem syncExec_round {P V : Type*} (I : P → V) (G : CommPattern P) (t : ℕ) :
    (syncExec I G t).round = t := by rfl
@[simp] theorem syncExec_init {P V : Type*} (I : P → V) (G : CommPattern P) (t : ℕ) :
    (syncExec I G t).init = I := by rfl
@[simp] theorem syncExec_history {P V : Type*} (I : P → V) (G : CommPattern P) (t : ℕ) :
    (syncExec I G t).history = fun r q p ↦ r < t ∧ G r q p := by rfl

@[simp]
theorem localView_syncExec {P V : Type*} (I : P → V) (G : CommPattern P) (t : ℕ) (p : P) :
    (syncExec I G t).localView p = syncLocalView I G t p := by
  rw [SyncConfig.localView_def, syncExec_init, syncExec_history, syncExec_round]
  exact syncLocalView_eq_of_prefix rfl (fun r hr q p' ↦ by simp [hr]) p

theorem syncExec_injective {P V : Type*} {I₁ I₂ : P → V} {G₁ G₂ : CommPattern P}
    (h : syncExec I₁ G₁ = syncExec I₂ G₂) : I₁ = I₂ ∧ G₁ = G₂ := by
  refine ⟨congrArg SyncConfig.init (congrFun h 0), ?_⟩
  funext r q p
  have hr := congrFun (congrFun (congrFun (congrArg SyncConfig.history (congrFun h (r + 1))) r) q) p
  simpa [Nat.lt_succ_self] using hr

/-- Synchronous message-adversary `SystemModel` for adversary `MA : Set (CommPattern P)`. -/
noncomputable def maSystemModel (P V : Type*) [Nonempty P] (MA : Set (CommPattern P)) :
    SystemModel P (SyncConfig P V) V where
  indist p C₁ C₂ := C₁.localView p = C₂.localView p
  indist_equiv _ := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  ob _ := Set.univ
  admissible := { γ | ∃ I : P → V, ∃ G ∈ MA, γ = syncExec I G }
  ob_anti _ _ _ _ _ := Subset.rfl
  obExec_nonempty _ _ := ⟨Classical.arbitrary P, mem_iInter.mpr fun _ ↦ mem_univ _⟩
  weakClock p C := viewDepth p (C.localView p)
  weakClock_le := by
    rintro γ ⟨I, G, _, rfl⟩ p C' t h
    simp [SyncConfig.localView_def, SyncConfig.round_eq_of_localView_eq h]
  tendsto_weakClock := by
    rintro γ ⟨I, G, _, rfl⟩ p _
    exact (Filter.tendsto_id : Filter.Tendsto id atTop atTop).congr fun t ↦
      (by simp [SyncConfig.localView_def])
  fullInfoRecall := by
    rintro γ ⟨I₁, G₁, _, rfl⟩ δ ⟨I₂, G₂, _, rfl⟩ p t s h r hr
    simp only [localView_syncExec] at h ⊢
    have hts : t = s := by simpa using congrArg (viewDepth p) h
    subst hts
    exact syncLocalView_eq_of_le h (by simpa [SyncConfig.localView_def] using hr)
  historyRecall := by
    rintro γ ⟨I₁, G₁, _, rfl⟩ δ ⟨I₂, G₂, _, rfl⟩ p t₁ t₂ s ht₁₂ h
    simp only [localView_syncExec] at h ⊢
    have hts : t₂ = s := by simpa using congrArg (viewDepth p) h
    subst hts
    exact ⟨t₁, ht₁₂, syncLocalView_eq_of_le h ht₁₂⟩
  initVal C p := C.init p
  initVal_eq_of_indist _ _ _ h := SyncConfig.init_eq_of_localView_eq h

/-- Synchronous message-adversary `HOSystem` for adversary `MA : Set (CommPattern P)`. -/
noncomputable def maHOSystem (P V : Type*) [Nonempty P] (MA : Set (CommPattern P)) :
    HOSystem P (SyncConfig P V) V where
  toSystemModel := maSystemModel P V MA
  ho p C := viewHeard p (C.localView p)
  ho_self p C' := by
    rw [SyncConfig.localView_def]; simpa using self_mem_syncHeard C'.history C'.round p
  ho_indist _ _ _ h := by rw [h]
  ho_mono := by
    rintro γ ⟨I, G, _, rfl⟩ p t₁ t₂ h
    simp only [localView_syncExec, viewHeard_syncLocalView]; exact syncHeard_mono G h p
  ho_initVal := by
    rintro γ ⟨I₁, G₁, _, rfl⟩ δ ⟨I₂, G₂, _, rfl⟩ q t x hx _ hind
    change x ∈ viewHeard q ((syncExec I₁ G₁ t).localView q) at hx
    change (syncExec I₁ G₁ t).localView q = (syncExec I₂ G₂ t).localView q at hind
    simp only [localView_syncExec, viewHeard_syncLocalView] at hx hind
    rw [SystemModel.execInitVal_apply, SystemModel.execInitVal_apply]
    exact mem_syncHeard_imp_init_eq hx hind

@[simp] theorem maHOSystem_toSystemModel (P V : Type*) [Nonempty P] (MA : Set (CommPattern P)) :
    (maHOSystem P V MA).toSystemModel = maSystemModel P V MA := by rfl
@[simp] theorem maSystemModel_indist_iff {P V : Type*} [Nonempty P] {MA : Set (CommPattern P)}
    {p : P} {C₁ C₂ : SyncConfig P V} :
    (maSystemModel P V MA).indist p C₁ C₂ ↔ C₁.localView p = C₂.localView p := by rfl
@[simp] theorem maSystemModel_ob {P V : Type*} [Nonempty P] {MA : Set (CommPattern P)}
    (C : SyncConfig P V) : (maSystemModel P V MA).ob C = Set.univ := by rfl
theorem maSystemModel_admissible_iff {P V : Type*} [Nonempty P] {MA : Set (CommPattern P)}
    {γ : ℕ → SyncConfig P V} :
    γ ∈ (maSystemModel P V MA).admissible ↔ ∃ I : P → V, ∃ G ∈ MA, γ = syncExec I G := by rfl
@[simp] theorem maSystemModel_obExec {P V : Type*} [Nonempty P] {MA : Set (CommPattern P)}
    (γ : ℕ → SyncConfig P V) : (maSystemModel P V MA).obExec γ = Set.univ := by
  ext p; simp [SystemModel.mem_obExec_iff]
@[simp] theorem maSystemModel_execInitVal {P V : Type*} [Nonempty P] {MA : Set (CommPattern P)}
    (I : P → V) (G : CommPattern P) :
    (maSystemModel P V MA).execInitVal (syncExec I G) = I := by
  rw [SystemModel.execInitVal_def]; rfl
@[simp] theorem maSystemModel_initVal {P V : Type*} [Nonempty P] {MA : Set (CommPattern P)}
    (C : SyncConfig P V) : (maSystemModel P V MA).initVal C = C.init := by rfl
@[simp] theorem maHOSystem_ho {P V : Type*} [Nonempty P] {MA : Set (CommPattern P)}
    (p : P) (C : SyncConfig P V) :
    (maHOSystem P V MA).ho p C = viewHeard p (C.localView p) := by rfl
@[simp] theorem maHOSystem_hoExec {P V : Type*} [Nonempty P] {MA : Set (CommPattern P)}
    (I : P → V) (G : CommPattern P) (p : P) :
    (maHOSystem P V MA).hoExec (syncExec I G) p = ⋃ t, syncHeard G t p := by
  ext x; simp [HOSystem.mem_hoExec_iff]
theorem maHOSystem_broadcasters_iff {P V : Type*} [Nonempty P] {MA : Set (CommPattern P)}
    {I : P → V} {G : CommPattern P} {p : P} :
    p ∈ (maHOSystem P V MA).broadcasters (syncExec I G) ↔ ∀ q, ∃ t, p ∈ syncHeard G t q := by
  simp [HOSystem.mem_broadcasters_iff]

private def maRecoverPattern {P V : Type*} (γ : ℕ → SyncConfig P V) : CommPattern P :=
  fun r q p ↦ (γ (r + 1)).history r q p

private theorem maRecoverPattern_syncExec {P V : Type*} (I : P → V) (G : CommPattern P) :
    maRecoverPattern (syncExec I G) = G := by
  funext r q p; simp [maRecoverPattern]

/-- Every nonempty synchronous message adversary satisfies the IIA condition. -/
theorem maIsIIASystem (P V : Type*) [Nonempty P] {MA : Set (CommPattern P)} (hMA : MA.Nonempty) :
    (maHOSystem P V MA).IsIIASystem := by
  refine ⟨fun I ↦ ?_, fun I J ↦ ?_⟩
  · obtain ⟨G, hG⟩ := hMA
    exact ⟨syncExec I G, (HOSystem.mem_admissibleWith_iff _).mpr ⟨⟨I, G, hG, rfl⟩, by simp⟩⟩
  · have map_mem : ∀ {A B : P → V} (γ : (maHOSystem P V MA).admissibleWith A),
        syncExec B (maRecoverPattern γ.1) ∈ (maHOSystem P V MA).admissibleWith B := by
      rintro A B ⟨γ, hγ⟩
      obtain ⟨⟨I', G, hG, rfl⟩, _⟩ := (HOSystem.mem_admissibleWith_iff _).mp hγ
      rw [maRecoverPattern_syncExec]
      exact (HOSystem.mem_admissibleWith_iff _).mpr ⟨⟨B, G, hG, rfl⟩, by simp⟩
    let e : (maHOSystem P V MA).admissibleWith I ≃ (maHOSystem P V MA).admissibleWith J :=
      { toFun := fun γ ↦ ⟨syncExec J (maRecoverPattern γ.1), map_mem γ⟩
        invFun := fun δ ↦ ⟨syncExec I (maRecoverPattern δ.1), map_mem δ⟩
        left_inv := by
          rintro ⟨γ, hγ⟩
          obtain ⟨⟨I', G, _, rfl⟩, hi⟩ := (HOSystem.mem_admissibleWith_iff _).mp hγ
          have hI : I' = I := by simpa using hi
          subst hI; ext1; simp [maRecoverPattern_syncExec]
        right_inv := by
          rintro ⟨δ, hδ⟩
          obtain ⟨⟨J', G, _, rfl⟩, hi⟩ := (HOSystem.mem_admissibleWith_iff _).mp hδ
          have hJ : J' = J := by simpa using hi
          subst hJ; ext1; simp [maRecoverPattern_syncExec] }
    refine ⟨e, fun _ _ ↦ rfl, fun γ δ p t ↦ ?_, fun γ p t ↦ ?_, fun γ p t heq ↦ ?_⟩
    · obtain ⟨⟨I₁, G₁, _, hγ⟩, hi₁⟩ := (HOSystem.mem_admissibleWith_iff _).mp γ.2
      obtain ⟨⟨I₂, G₂, _, hδ⟩, hi₂⟩ := (HOSystem.mem_admissibleWith_iff _).mp δ.2
      have hI₁ : I₁ = I := by simpa [hγ] using hi₁
      have hI₂ : I₂ = I := by simpa [hδ] using hi₂
      change (syncExec J (maRecoverPattern γ.1) t).localView p =
          (syncExec J (maRecoverPattern δ.1) t).localView p ↔
        (γ.1 t).localView p = (δ.1 t).localView p
      rw [hγ, hδ, hI₁, hI₂, maRecoverPattern_syncExec, maRecoverPattern_syncExec]
      simp [syncLocalView_eq_iff_change_init J I G₁ G₂ t p]
    · obtain ⟨⟨I₁, G₁, _, hγ⟩, _⟩ := (HOSystem.mem_admissibleWith_iff _).mp γ.2
      change viewHeard p ((syncExec J (maRecoverPattern γ.1) t).localView p) =
        viewHeard p ((γ.1 t).localView p)
      rw [hγ, maRecoverPattern_syncExec]; simp
    · obtain ⟨⟨I₁, G₁, _, hγ⟩, hi₁⟩ := (HOSystem.mem_admissibleWith_iff _).mp γ.2
      have hI₁ : I₁ = I := by simpa [hγ] using hi₁
      change (γ.1 t).localView p = (syncExec J (maRecoverPattern γ.1) t).localView p
      rw [hγ, hI₁, maRecoverPattern_syncExec]
      simp only [localView_syncExec]
      exact syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ heq q (by rw [hγ]; simpa using hq)

end Papers.arxiv_2411_07106
