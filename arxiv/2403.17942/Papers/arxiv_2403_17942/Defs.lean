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

public import CslibFrontier.DataStructure.Online.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat

/-!
# Core Lookahead and Competitive Analysis Definitions (`arXiv:2403.17942`)

Core mathematical definitions from Sections 1.2–1.4 and 4.1–4.3 of Burle Sharma, Rakesh Mohanty,
and Sucheta Panda, *"A Note On Lookahead In Real Life And Computing"* (`arXiv:2403.17942`),
built directly over `Cslib.DataStructure.Online.Problem` and
`Cslib.DataStructure.Online.DetStrategy` from `CslibFrontier.DataStructure.Online.Basic`.

## Main definitions

- `weakLookaheadWindow` (§4.1, `main.tex:294-296`): fixed-length prefix of `l` upcoming requests.
- `strongLookaheadIndices`, `strongLookaheadLen`, `strongLookaheadWindow` (§4.2,
  `main.tex:297-298`): minimal future prefix reaching `l + 1` distinct requests including the
  current request (falling back to the full remaining suffix when fewer than `l` distinct new
  requests remain).
- `LookaheadModel`, `zeroLookahead`, `fullLookahead`, `weakLookahead`, `strongLookahead`
  (§1.2–§1.3, §4.1–§4.3, `main.tex:65-128, 294-303`): unified lookahead window models over
  `Cslib.DataStructure.Online.Problem`.
- `LookaheadStrategy`, `ofDetStrategy`, `toDetStrategy`: deterministic semi-online algorithms
  operating with a given lookahead model, with exact embedding of pure online algorithms
  (`Cslib.DataStructure.Online.DetStrategy`).
- `IsOfflineOptimal`, `optCost`, `LookaheadStrategy.IsCompetitive`,
  `LookaheadStrategy.IsRealCompetitive` (§1.4, `main.tex:129-135`): offline optimum and
  competitive analysis inequality `ALG(σ) ≤ c · OPT(σ) + b`.
-/

public section

namespace Papers.arxiv_2403_17942

open Cslib.DataStructure.Online

/-! ### Lookahead windows on request sequences (§4.1–§4.2) -/

section Windows

variable {α : Type*}

/-- Weak lookahead window of size `l` (§4.1, `main.tex:294-296`): given the remaining future
request suffix `fut = [σ(t+1), ..., σ(m)]`, the algorithm sees the next `l` requests
`σ(t+1), ..., σ(t+l)` and no requests at positions `s ≥ t + l + 1`. -/
def weakLookaheadWindow (fut : List α) (l : ℕ) : List α :=
  fut.take l

/-- The weak lookahead window is always a prefix of the remaining future suffix. -/
theorem weakLookaheadWindow_prefix (fut : List α) (l : ℕ) :
    weakLookaheadWindow fut l <+: fut :=
  List.take_prefix l fut

/-- The length of the weak lookahead window of size `l` is `min l fut.length`. -/
@[simp]
theorem weakLookaheadWindow_length (fut : List α) (l : ℕ) :
    (weakLookaheadWindow fut l).length = min l fut.length :=
  List.length_take

/-- Zero weak lookahead reveals no future requests. -/
@[simp]
theorem weakLookaheadWindow_zero (fut : List α) :
    weakLookaheadWindow fut 0 = [] :=
  List.take_zero

/-- Weak lookahead on an empty future suffix is empty. -/
@[simp]
theorem weakLookaheadWindow_nil (l : ℕ) :
    weakLookaheadWindow ([] : List α) l = [] :=
  List.take_nil

/-- Weak lookahead on a cons list takes the head and `l` items from the tail. -/
@[simp]
theorem weakLookaheadWindow_cons_succ (a : α) (fut : List α) (l : ℕ) :
    weakLookaheadWindow (a :: fut) (l + 1) = a :: weakLookaheadWindow fut l := by
  rfl

/-- Taking the first `l₁` items of a weak lookahead window of size `l₂ ≥ l₁` recovers the
weak lookahead window of size `l₁`. -/
theorem weakLookaheadWindow_take_of_le (fut : List α) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) :
    (weakLookaheadWindow fut l₂).take l₁ = weakLookaheadWindow fut l₁ := by
  simp only [weakLookaheadWindow, List.take_take, Nat.min_eq_left h]

/-- If `fut.length ≤ l`, weak lookahead reveals the entire remaining suffix. -/
theorem weakLookaheadWindow_eq_self_of_le {fut : List α} {l : ℕ} (h : fut.length ≤ l) :
    weakLookaheadWindow fut l = fut :=
  List.take_of_length_le h

/-- Taking the first `l` items of any prefix `w <+: fut` of length at least `min l fut.length`
recovers `weakLookaheadWindow fut l`. -/
theorem take_eq_weakLookaheadWindow {w fut : List α} {l : ℕ} (hpre : w <+: fut)
    (hlen : min l fut.length ≤ w.length) :
    w.take l = weakLookaheadWindow fut l := by
  obtain ⟨t, rfl⟩ := hpre
  unfold weakLookaheadWindow
  rw [List.take_append]
  by_cases hlw : l ≤ w.length
  · have hsub : l - w.length = 0 := Nat.sub_eq_zero_of_le hlw
    rw [hsub, List.take_zero, List.append_nil]
  · rw [List.length_append] at hlen
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ht
    simp only [List.append_nil, List.take_nil]

/-- Candidate offsets `k ∈ [1, fut.length]` at which the set `{r, fut[0], ..., fut[k-1]}`
attains cardinality `l + 1` (§4.2, `main.tex:298`, corresponding to `s = t + k > t`). -/
def strongLookaheadIndices [DecidableEq α] (r : α) (fut : List α) (l : ℕ) : Finset ℕ :=
  (Finset.Icc 1 fut.length).filter fun k ↦ (r :: fut.take k).toFinset.card = l + 1

/-- Membership characterization for `strongLookaheadIndices`. -/
theorem mem_strongLookaheadIndices [DecidableEq α] {r : α} {fut : List α} {l k : ℕ} :
    k ∈ strongLookaheadIndices r fut l ↔
      1 ≤ k ∧ k ≤ fut.length ∧ (r :: fut.take k).toFinset.card = l + 1 := by
  simp only [strongLookaheadIndices, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Length `t' - t` of the strong lookahead window of size `l` (§4.2, `main.tex:294, 298`,
where `l ≥ 1`): the minimal `k ≥ 1` with `card({r, fut[0], ..., fut[k-1]}) = l + 1`, or
`fut.length` when the remaining suffix contains fewer than `l` distinct items different from `r`.
For the degenerate case `l = 0`, it evaluates to `0` (zero lookahead). -/
def strongLookaheadLen [DecidableEq α] (r : α) (fut : List α) (l : ℕ) : ℕ :=
  if l = 0 then 0
  else if h : (strongLookaheadIndices r fut l).Nonempty then
    (strongLookaheadIndices r fut l).min' h
  else
    fut.length

/-- Strong lookahead length of size `0` is `0`. -/
@[simp]
theorem strongLookaheadLen_zero [DecidableEq α] (r : α) (fut : List α) :
    strongLookaheadLen r fut 0 = 0 := by
  simp only [strongLookaheadLen, ite_true]

/-- Strong lookahead length never exceeds the length of the remaining suffix. -/
theorem strongLookaheadLen_le_length [DecidableEq α] (r : α) (fut : List α) (l : ℕ) :
    strongLookaheadLen r fut l ≤ fut.length := by
  unfold strongLookaheadLen
  split_ifs with hl h
  · exact Nat.zero_le _
  · exact (mem_strongLookaheadIndices.mp (Finset.min'_mem _ h)).2.1
  · exact le_rfl

/-- When `1 ≤ l` and `strongLookaheadIndices r fut l` is nonempty, `strongLookaheadLen` equals its
minimum. -/
theorem strongLookaheadLen_eq_min' [DecidableEq α] {r : α} {fut : List α} {l : ℕ}
    (hl : 1 ≤ l) (h : (strongLookaheadIndices r fut l).Nonempty) :
    strongLookaheadLen r fut l = (strongLookaheadIndices r fut l).min' h := by
  have hl0 : l ≠ 0 := by omega
  simp only [strongLookaheadLen, hl0, ite_false, h, dite_true]

/-- When `1 ≤ l` and `strongLookaheadIndices r fut l` is empty, `strongLookaheadLen` equals
`fut.length`. -/
theorem strongLookaheadLen_eq_length_of_not_nonempty [DecidableEq α] {r : α} {fut : List α}
    {l : ℕ} (hl : 1 ≤ l) (h : ¬ (strongLookaheadIndices r fut l).Nonempty) :
    strongLookaheadLen r fut l = fut.length := by
  have hl0 : l ≠ 0 := by omega
  simp only [strongLookaheadLen, hl0, ite_false, h, dite_false]

/-- Strong lookahead window of size `l` (§4.2, `main.tex:297-298`): the visible future requests
`σ(t+1), ..., σ(t')` when serving `r = σ(t)` with remaining suffix `fut`. -/
def strongLookaheadWindow [DecidableEq α] (r : α) (fut : List α) (l : ℕ) : List α :=
  fut.take (strongLookaheadLen r fut l)

/-- Strong lookahead window of size `0` is empty. -/
@[simp]
theorem strongLookaheadWindow_zero [DecidableEq α] (r : α) (fut : List α) :
    strongLookaheadWindow r fut 0 = [] := by
  simp only [strongLookaheadWindow, strongLookaheadLen_zero, List.take_zero]

/-- The strong lookahead window is always a prefix of the remaining future suffix. -/
theorem strongLookaheadWindow_prefix [DecidableEq α] (r : α) (fut : List α) (l : ℕ) :
    strongLookaheadWindow r fut l <+: fut :=
  List.take_prefix (strongLookaheadLen r fut l) fut

/-- The length of the strong lookahead window equals `strongLookaheadLen`. -/
@[simp]
theorem strongLookaheadWindow_length [DecidableEq α] (r : α) (fut : List α) (l : ℕ) :
    (strongLookaheadWindow r fut l).length = strongLookaheadLen r fut l := by
  simp only [strongLookaheadWindow, List.length_take,
    Nat.min_eq_left (strongLookaheadLen_le_length r fut l)]

/-- On an empty future suffix, the strong lookahead length is `0`. -/
@[simp]
theorem strongLookaheadLen_nil [DecidableEq α] (r : α) (l : ℕ) :
    strongLookaheadLen r [] l = 0 := by
  have hle := strongLookaheadLen_le_length r [] l
  simpa using hle

/-- On an empty future suffix, the strong lookahead window is empty. -/
@[simp]
theorem strongLookaheadWindow_nil [DecidableEq α] (r : α) (l : ℕ) :
    strongLookaheadWindow r [] l = [] := by
  simp only [strongLookaheadWindow, strongLookaheadLen_nil, List.take_zero]

/-- If `strongLookaheadLen r fut l = k`, then `strongLookaheadWindow r fut l = fut.take k`. -/
theorem strongLookaheadWindow_eq_take_of_len_eq [DecidableEq α] {r : α} {fut : List α} {l k : ℕ}
    (hk : strongLookaheadLen r fut l = k) :
    strongLookaheadWindow r fut l = fut.take k := by
  unfold strongLookaheadWindow
  rw [hk]

/-- The set of distinct elements visible under strong lookahead agrees with taking
`strongLookaheadLen r fut l` future elements. -/
theorem toFinset_cons_strongLookaheadWindow [DecidableEq α] (r : α) (fut : List α) (l : ℕ) :
    (r :: strongLookaheadWindow r fut l).toFinset =
      (r :: fut.take (strongLookaheadLen r fut l)).toFinset := by
  rfl

/-- Prefix stability of `strongLookaheadWindow`: any prefix `w <+: fut` at least as long as
`strongLookaheadLen r fut l` yields the exact same strong lookahead window of size `l`. -/
theorem strongLookaheadWindow_of_prefix [DecidableEq α] {r : α} {w fut : List α} {l : ℕ}
    (hpre : w <+: fut) (hlen : strongLookaheadLen r fut l ≤ w.length) :
    strongLookaheadWindow r w l = strongLookaheadWindow r fut l := by
  by_cases hl0 : l = 0
  · subst hl0
    simp only [strongLookaheadWindow_zero]
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
  obtain ⟨t, rfl⟩ := hpre
  have htake : ∀ k ≤ w.length, (w ++ t).take k = w.take k := fun k hk ↦ by
    rw [List.take_append, Nat.sub_eq_zero_of_le hk, List.take_zero, List.append_nil]
  by_cases hne : (strongLookaheadIndices r (w ++ t) l).Nonempty
  · set k := strongLookaheadLen r (w ++ t) l with hk_def
    have hk_eq : k = (strongLookaheadIndices r (w ++ t) l).min' hne :=
      strongLookaheadLen_eq_min' hl hne
    have hk_mem : k ∈ strongLookaheadIndices r (w ++ t) l := by
      rw [hk_eq]
      exact Finset.min'_mem _ hne
    obtain ⟨hk1, -, hkcard⟩ := mem_strongLookaheadIndices.mp hk_mem
    have hkw_mem : k ∈ strongLookaheadIndices r w l := by
      rw [mem_strongLookaheadIndices]
      refine ⟨hk1, hlen, ?_⟩
      rwa [← htake k hlen]
    have hne_w : (strongLookaheadIndices r w l).Nonempty := ⟨k, hkw_mem⟩
    have hlen_w : strongLookaheadLen r w l = k := by
      rw [strongLookaheadLen_eq_min' hl hne_w]
      apply le_antisymm
      · exact Finset.min'_le _ k hkw_mem
      · rw [hk_eq]
        apply Finset.min'_le
        have hm := mem_strongLookaheadIndices.mp (Finset.min'_mem _ hne_w)
        rw [mem_strongLookaheadIndices]
        refine ⟨hm.1, le_trans hm.2.1 (by simp), ?_⟩
        rw [htake _ hm.2.1]
        exact hm.2.2
    unfold strongLookaheadWindow
    rw [hlen_w, ← hk_def, htake k hlen]
  · have hk_eq : strongLookaheadLen r (w ++ t) l = (w ++ t).length :=
      strongLookaheadLen_eq_length_of_not_nonempty hl hne
    rw [hk_eq, List.length_append] at hlen
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ht
    simp only [List.append_nil]

/-- Suffix of future requests strictly after 0-based index `t` in `σ` (`main.tex:292`). -/
def futureSuffix (σ : List α) (t : ℕ) : List α :=
  σ.drop (t + 1)

/-- Weak lookahead window of size `l` visible at 0-based step `t` in request sequence `σ`
(§4.1, `main.tex:294-296`). -/
def weakVisibleAt (σ : List α) (t l : ℕ) : List α :=
  weakLookaheadWindow (futureSuffix σ t) l

/-- Terminal 0-based index `t'` reached by strong lookahead of size `l` at step `t` in `σ`
(§4.2, `main.tex:298`). -/
def strongEndAt [DecidableEq α] (σ : List α) (t l : ℕ) (ht : t < σ.length) : ℕ :=
  t + strongLookaheadLen σ[t] (futureSuffix σ t) l

/-- The weak lookahead window at step `t` has length at most `l`. -/
theorem weakVisibleAt_length_le (σ : List α) (t l : ℕ) :
    (weakVisibleAt σ t l).length ≤ l := by
  simp only [weakVisibleAt, weakLookaheadWindow_length]
  exact Nat.min_le_left _ _

/-- The strong lookahead terminal index `t'` stays within the sequence length bound. -/
theorem strongEndAt_lt_length [DecidableEq α] (σ : List α) (t l : ℕ) (ht : t < σ.length) :
    strongEndAt σ t l ht < σ.length := by
  unfold strongEndAt futureSuffix
  have hle := strongLookaheadLen_le_length σ[t] (σ.drop (t + 1)) l
  rw [List.length_drop] at hle
  omega

end Windows

/-! ### Unified lookahead models and semi-online strategies (§1.2–§1.4, §4.1–§4.3) -/

/-- A lookahead model for an online request-serving problem `P` specifies, at each state `s`,
current request `r`, and remaining future sequence `fut`, a visible prefix `visible s r fut`
of `fut` (§1.2–§1.3, §4, `main.tex:65-128, 289-306`). -/
@[ext]
structure LookaheadModel (P : Problem) where
  /-- Visible prefix of future requests revealed when serving `r` from state `s`. -/
  visible : P.State → P.Req → List P.Req → List P.Req
  /-- Lookahead only reveals a prefix of the actual future request sequence. -/
  visible_prefix : ∀ s r fut, visible s r fut <+: fut

/-- Pure online model: lookahead of zero (`main.tex:71, 124`). -/
def zeroLookahead (P : Problem) : LookaheadModel P where
  visible _ _ _ := []
  visible_prefix _ _ _ := List.nil_prefix

/-- Zero lookahead reveals the empty future window. -/
@[simp]
theorem zeroLookahead_visible (P : Problem) (s : P.State) (r : P.Req) (fut : List P.Req) :
    (zeroLookahead P).visible s r fut = [] := by
  rfl

/-- Full-lookahead (offline) model: the entire remaining input sequence is visible at every step
(`main.tex:71, 124`). -/
def fullLookahead (P : Problem) : LookaheadModel P where
  visible _ _ fut := fut
  visible_prefix _ _ fut := List.prefix_refl fut

/-- Full lookahead reveals the entire remaining future suffix. -/
@[simp]
theorem fullLookahead_visible (P : Problem) (s : P.State) (r : P.Req) (fut : List P.Req) :
    (fullLookahead P).visible s r fut = fut := by
  rfl

/-- Static weak lookahead of constant size `l` (§4.1 & §4.3, `main.tex:294-296, 299-303`). -/
def weakLookahead (P : Problem) (l : ℕ) : LookaheadModel P where
  visible _ _ fut := weakLookaheadWindow fut l
  visible_prefix _ _ fut := weakLookaheadWindow_prefix fut l

/-- Weak lookahead reveals `weakLookaheadWindow fut l`. -/
@[simp]
theorem weakLookahead_visible (P : Problem) (l : ℕ) (s : P.State) (r : P.Req)
    (fut : List P.Req) :
    (weakLookahead P l).visible s r fut = weakLookaheadWindow fut l := by
  rfl

/-- Strong lookahead of size `l` (§4.2, `main.tex:297-298`). -/
def strongLookahead (P : Problem) [DecidableEq P.Req] (l : ℕ) : LookaheadModel P where
  visible _ r fut := strongLookaheadWindow r fut l
  visible_prefix _ r fut := strongLookaheadWindow_prefix r fut l

/-- Strong lookahead reveals `strongLookaheadWindow r fut l`. -/
@[simp]
theorem strongLookahead_visible (P : Problem) [DecidableEq P.Req] (l : ℕ) (s : P.State)
    (r : P.Req) (fut : List P.Req) :
    (strongLookahead P l).visible s r fut = strongLookaheadWindow r fut l := by
  rfl

/-- Lookahead model `L₁` is recoverable from `L₂` on states satisfying `Inv` when an algorithm
given `(s, r, L₂.visible s r fut)` can compute `L₁.visible s r fut` without seeing the hidden
suffix. -/
def LookaheadModel.RecoverableOn {P : Problem} (Inv : P.State → Prop)
    (L₁ L₂ : LookaheadModel P) : Prop :=
  ∃ f : P.State → P.Req → List P.Req → List P.Req,
    ∀ s r fut, Inv s → f s r (L₂.visible s r fut) = L₁.visible s r fut

/-- Unconditional recoverability of `L₁` from `L₂` across all states of `P`. -/
def LookaheadModel.Recoverable {P : Problem} (L₁ L₂ : LookaheadModel P) : Prop :=
  LookaheadModel.RecoverableOn (fun _ ↦ True) L₁ L₂

/-- Characterization of state-restricted lookahead recoverability. -/
theorem LookaheadModel.recoverableOn_iff {P : Problem} {Inv : P.State → Prop}
    {L₁ L₂ : LookaheadModel P} :
    L₁.RecoverableOn Inv L₂ ↔
      ∃ f : P.State → P.Req → List P.Req → List P.Req,
        ∀ s r fut, Inv s → f s r (L₂.visible s r fut) = L₁.visible s r fut :=
  Iff.rfl

/-- Characterization of unconditional lookahead recoverability. -/
theorem LookaheadModel.recoverable_iff {P : Problem} {L₁ L₂ : LookaheadModel P} :
    L₁.Recoverable L₂ ↔
      ∃ f : P.State → P.Req → List P.Req → List P.Req,
        ∀ s r fut, f s r (L₂.visible s r fut) = L₁.visible s r fut := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, fun s r fut ↦ hf s r fut trivial⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, fun s r fut _ ↦ hf s r fut⟩

/-- A deterministic semi-online algorithm for `P` operating under lookahead model `L`,
generalizing `Cslib.DataStructure.Online.DetStrategy P` by passing the visible future window
`L.visible (project m) r fut` to `step`. -/
structure LookaheadStrategy (P : Problem) (L : LookaheadModel P) where
  /-- Internal algorithm memory state. -/
  Mem : Type
  /-- Invariant maintained on internal memory across steps. -/
  ValidMem : Set Mem
  /-- Observable configuration of `P` represented by memory `m`. -/
  project : Mem → P.State
  /-- Initialization from an admissible initial state `s₀`. -/
  init : P.State → Mem
  /-- Transition given current memory, present request `r`, and visible lookahead window `win`. -/
  step : Mem → P.Req → List P.Req → Mem
  /-- Initialization establishes `ValidMem` and projects back to `s₀`. -/
  valid_init : ∀ {s₀}, P.ValidInit s₀ → init s₀ ∈ ValidMem ∧ project (init s₀) = s₀
  /-- Every step preserves `ValidMem` and induces a valid transition of `P`. -/
  valid_step : ∀ {m} (r : P.Req) (win : List P.Req), m ∈ ValidMem →
    step m r win ∈ ValidMem ∧ P.ValidStep (project m) r (project (step m r win))

namespace LookaheadStrategy

variable {P : Problem} {L : LookaheadModel P} (A : LookaheadStrategy P L)

/-- Final internal memory after serving `reqs` from memory `m` with lookahead `L`. -/
def runMem (m : A.Mem) : List P.Req → A.Mem
  | [] => m
  | r :: fut =>
      let m' := A.step m r (L.visible (A.project m) r fut)
      runMem m' fut

/-- Sequence of observable states produced from memory `m` while serving `reqs`. -/
def statesFrom (m : A.Mem) : List P.Req → List P.State
  | [] => []
  | r :: fut =>
      let m' := A.step m r (L.visible (A.project m) r fut)
      A.project m' :: statesFrom m' fut

/-- State trajectory produced by `A` from initial configuration `s₀` on request sequence `reqs`. -/
def states (s₀ : P.State) (reqs : List P.Req) : List P.State :=
  A.statesFrom (A.init s₀) reqs

/-- Total cost incurred by `A` from memory `m` while serving `reqs`. -/
def costFrom (m : A.Mem) : List P.Req → ℕ
  | [] => 0
  | r :: fut =>
      let m' := A.step m r (L.visible (A.project m) r fut)
      P.stepCost (A.project m) r (A.project m') + costFrom m' fut

/-- Total cost incurred by `A` from initial configuration `s₀` on request sequence `reqs`. -/
def cost (s₀ : P.State) (reqs : List P.Req) : ℕ :=
  P.scheduleCost s₀ reqs (A.states s₀ reqs)

@[simp]
theorem runMem_nil (m : A.Mem) : A.runMem m [] = m := by
  rfl

@[simp]
theorem runMem_cons (m : A.Mem) (r : P.Req) (fut : List P.Req) :
    A.runMem m (r :: fut) = A.runMem (A.step m r (L.visible (A.project m) r fut)) fut := by
  rfl

@[simp]
theorem statesFrom_nil (m : A.Mem) : A.statesFrom m [] = [] := by
  rfl

@[simp]
theorem statesFrom_cons (m : A.Mem) (r : P.Req) (fut : List P.Req) :
    A.statesFrom m (r :: fut) =
      A.project (A.step m r (L.visible (A.project m) r fut)) ::
        A.statesFrom (A.step m r (L.visible (A.project m) r fut)) fut := by
  rfl

@[simp]
theorem costFrom_nil (m : A.Mem) : A.costFrom m [] = 0 := by
  rfl

@[simp]
theorem costFrom_cons (m : A.Mem) (r : P.Req) (fut : List P.Req) :
    A.costFrom m (r :: fut) =
      P.stepCost (A.project m) r (A.project (A.step m r (L.visible (A.project m) r fut))) +
        A.costFrom (A.step m r (L.visible (A.project m) r fut)) fut := by
  rfl

/-- `A` produces the exact trajectory `A.statesFrom (A.init s₀) reqs`. -/
theorem states_eq_statesFrom (s₀ : P.State) (reqs : List P.Req) :
    A.states s₀ reqs = A.statesFrom (A.init s₀) reqs := by
  rfl

/-- `A.cost s₀ reqs` equals `P.scheduleCost s₀ reqs (A.states s₀ reqs)`. -/
theorem cost_eq_scheduleCost (s₀ : P.State) (reqs : List P.Req) :
    A.cost s₀ reqs = P.scheduleCost s₀ reqs (A.states s₀ reqs) := by
  rfl

/-- `A` is `(c, b)`-competitive from initial state `s₀` (integer ratio `c` and additive constant
`b`), mirroring `Cslib.DataStructure.Online.DetStrategy.IsCompetitiveFrom` (§1.4,
`main.tex:129-135`). -/
def IsCompetitiveFrom (s₀ : P.State) (c b : ℕ) : Prop :=
  ∀ reqs offStates, P.ValidSchedule s₀ reqs offStates →
    A.cost s₀ reqs ≤ c * P.scheduleCost s₀ reqs offStates + b

/-- `A` is `(c, b)`-competitive across all admissible initial states `s₀` (§1.4,
`main.tex:129-135`). -/
def IsCompetitive (c b : ℕ) : Prop :=
  ∀ s₀, P.ValidInit s₀ → A.IsCompetitiveFrom s₀ c b

/-- Real-valued `(c, b)`-competitiveness from initial state `s₀`:
`ALG(σ) ≤ c · OPT(σ) + b` for real `c, b` (§1.4, `main.tex:130-135`). -/
def IsRealCompetitiveFrom (s₀ : P.State) (c b : ℝ) : Prop :=
  ∀ reqs offStates, P.ValidSchedule s₀ reqs offStates →
    (A.cost s₀ reqs : ℝ) ≤ c * (P.scheduleCost s₀ reqs offStates : ℝ) + b

/-- Real-valued `(c, b)`-competitiveness across all admissible initial states `s₀` (§1.4,
`main.tex:130-135`). -/
def IsRealCompetitive (c b : ℝ) : Prop :=
  ∀ s₀, P.ValidInit s₀ → A.IsRealCompetitiveFrom s₀ c b

/-- Characterization of `IsCompetitiveFrom`. -/
theorem isCompetitiveFrom_iff {s₀ : P.State} {c b : ℕ} :
    A.IsCompetitiveFrom s₀ c b ↔
      ∀ reqs offStates, P.ValidSchedule s₀ reqs offStates →
        A.cost s₀ reqs ≤ c * P.scheduleCost s₀ reqs offStates + b :=
  Iff.rfl

/-- Characterization of `IsCompetitive`. -/
theorem isCompetitive_iff {c b : ℕ} :
    A.IsCompetitive c b ↔ ∀ s₀, P.ValidInit s₀ → A.IsCompetitiveFrom s₀ c b :=
  Iff.rfl

/-- Characterization of `IsRealCompetitiveFrom`. -/
theorem isRealCompetitiveFrom_iff {s₀ : P.State} {c b : ℝ} :
    A.IsRealCompetitiveFrom s₀ c b ↔
      ∀ reqs offStates, P.ValidSchedule s₀ reqs offStates →
        (A.cost s₀ reqs : ℝ) ≤ c * (P.scheduleCost s₀ reqs offStates : ℝ) + b :=
  Iff.rfl

/-- Characterization of `IsRealCompetitive`. -/
theorem isRealCompetitive_iff {c b : ℝ} :
    A.IsRealCompetitive c b ↔ ∀ s₀, P.ValidInit s₀ → A.IsRealCompetitiveFrom s₀ c b :=
  Iff.rfl

end LookaheadStrategy

/-- Embed a pure online `Cslib.DataStructure.Online.DetStrategy P` as a zero-lookahead
`LookaheadStrategy` (`main.tex:71`). -/
@[expose]
def ofDetStrategy {P : Problem} (A : DetStrategy P) :
    LookaheadStrategy P (zeroLookahead P) where
  Mem := A.Mem
  ValidMem := { m | A.ValidMem m }
  project := A.project
  init := A.init
  step m r _ := A.step m r
  valid_init := A.valid_init
  valid_step r _ hm := A.valid_step r hm

/-- Forget the always-empty lookahead window to recover a `Cslib.DataStructure.Online.DetStrategy`
from a zero-lookahead `LookaheadStrategy` (`main.tex:71`). -/
@[expose]
def toDetStrategy {P : Problem} (A : LookaheadStrategy P (zeroLookahead P)) :
    DetStrategy P where
  Mem := A.Mem
  ValidMem m := m ∈ A.ValidMem
  project := A.project
  init := A.init
  step m r := A.step m r []
  valid_init := A.valid_init
  valid_step r hm := A.valid_step r [] hm

@[simp]
theorem ofDetStrategy_project {P : Problem} (A : DetStrategy P) (m : A.Mem) :
    (ofDetStrategy A).project m = A.project m := by
  rfl

@[simp]
theorem ofDetStrategy_init {P : Problem} (A : DetStrategy P) (s₀ : P.State) :
    (ofDetStrategy A).init s₀ = A.init s₀ := by
  rfl

@[simp]
theorem ofDetStrategy_step {P : Problem} (A : DetStrategy P) (m : A.Mem) (r : P.Req)
    (win : List P.Req) :
    (ofDetStrategy A).step m r win = A.step m r := by
  rfl

@[simp]
theorem toDetStrategy_project {P : Problem} (A : LookaheadStrategy P (zeroLookahead P))
    (m : A.Mem) :
    (toDetStrategy A).project m = A.project m :=
  rfl

@[simp]
theorem toDetStrategy_init {P : Problem} (A : LookaheadStrategy P (zeroLookahead P))
    (s₀ : P.State) :
    (toDetStrategy A).init s₀ = A.init s₀ :=
  rfl

@[simp]
theorem toDetStrategy_step {P : Problem} (A : LookaheadStrategy P (zeroLookahead P))
    (m : A.Mem) (r : P.Req) :
    (toDetStrategy A).step m r = A.step m r [] :=
  rfl

/-! ### Offline optimum `OPT(σ)` (§1.4, `main.tex:130`) -/

/-- Existence of at least one valid offline schedule for `reqs` from `s₀`. -/
def HasValidSchedule (P : Problem) (s₀ : P.State) (reqs : List P.Req) : Prop :=
  ∃ offStates, P.ValidSchedule s₀ reqs offStates

/-- An offline schedule `optStates` is optimal for `reqs` from `s₀` when it is valid and
minimizes `P.scheduleCost` among all valid offline schedules (`main.tex:130`). -/
def IsOfflineOptimal (P : Problem) (s₀ : P.State) (reqs : List P.Req)
    (optStates : List P.State) : Prop :=
  P.ValidSchedule s₀ reqs optStates ∧
    ∀ offStates, P.ValidSchedule s₀ reqs offStates →
      P.scheduleCost s₀ reqs optStates ≤ P.scheduleCost s₀ reqs offStates

/-- Optimal offline cost `OPT(σ)` for request sequence `reqs` starting from `s₀` (§1.4,
`main.tex:130`), well-defined whenever `HasValidSchedule P s₀ reqs` holds. -/
noncomputable def optCost (P : Problem) (s₀ : P.State) (reqs : List P.Req) : ℕ :=
  sInf { c : ℕ | ∃ offStates, P.ValidSchedule s₀ reqs offStates ∧
    P.scheduleCost s₀ reqs offStates = c }

/-- Characterization of `HasValidSchedule`. -/
theorem hasValidSchedule_iff {P : Problem} {s₀ : P.State} {reqs : List P.Req} :
    HasValidSchedule P s₀ reqs ↔ ∃ offStates, P.ValidSchedule s₀ reqs offStates :=
  Iff.rfl

/-- Characterization of `IsOfflineOptimal`. -/
theorem isOfflineOptimal_iff {P : Problem} {s₀ : P.State} {reqs : List P.Req}
    {optStates : List P.State} :
    IsOfflineOptimal P s₀ reqs optStates ↔
      P.ValidSchedule s₀ reqs optStates ∧
        ∀ offStates, P.ValidSchedule s₀ reqs offStates →
          P.scheduleCost s₀ reqs optStates ≤ P.scheduleCost s₀ reqs offStates :=
  Iff.rfl

/-- The optimal offline cost `OPT(σ)` is at most the cost of every valid offline schedule. -/
theorem optCost_le_scheduleCost {P : Problem} {s₀ : P.State} {reqs : List P.Req}
    {offStates : List P.State} (hv : P.ValidSchedule s₀ reqs offStates) :
    optCost P s₀ reqs ≤ P.scheduleCost s₀ reqs offStates :=
  Nat.sInf_le ⟨offStates, hv, rfl⟩

/-- Whenever at least one valid offline schedule exists, an optimal offline schedule exists and
attains `optCost P s₀ reqs` (§1.4, `main.tex:130`). -/
theorem exists_isOfflineOptimal {P : Problem} {s₀ : P.State} {reqs : List P.Req}
    (h : HasValidSchedule P s₀ reqs) :
    ∃ optStates, IsOfflineOptimal P s₀ reqs optStates ∧
      P.scheduleCost s₀ reqs optStates = optCost P s₀ reqs := by
  obtain ⟨s, hs⟩ := h
  have hne : { c : ℕ | ∃ offStates, P.ValidSchedule s₀ reqs offStates ∧
      P.scheduleCost s₀ reqs offStates = c }.Nonempty :=
    ⟨P.scheduleCost s₀ reqs s, s, hs, rfl⟩
  obtain ⟨optStates, hv, hcost⟩ := Nat.sInf_mem hne
  refine ⟨optStates, ⟨hv, fun offStates hoff ↦ ?_⟩, hcost⟩
  rw [hcost]
  exact optCost_le_scheduleCost hoff

/-- Every optimal offline schedule has cost equal to `optCost P s₀ reqs`. -/
theorem IsOfflineOptimal.cost_eq_optCost {P : Problem} {s₀ : P.State} {reqs : List P.Req}
    {optStates : List P.State} (h : IsOfflineOptimal P s₀ reqs optStates) :
    P.scheduleCost s₀ reqs optStates = optCost P s₀ reqs := by
  obtain ⟨s, hs, hsc⟩ := exists_isOfflineOptimal ⟨optStates, h.1⟩
  exact le_antisymm (h.2 s hs.1 |>.trans_eq hsc) (optCost_le_scheduleCost h.1)

end Papers.arxiv_2403_17942

end
