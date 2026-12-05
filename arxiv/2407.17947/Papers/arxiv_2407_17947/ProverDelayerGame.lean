module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Resolution.ProverDelayer
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2407_17947.NarrowResolution

/-!
# The `k`-Narrow Prover–Delayer Game and Tree-Like Lower Bounds (Lemma 1)

This module formalizes the `k`-narrow Prover–Delayer game and **Lemma 1 (`lem: game`)** from
Section 3 and Appendix A of `arXiv:2407.17947`:

- Partial assignments `PartialAssign`, `assignDom`, `SubAssign`, `emptyAssign`.
- Prover winning predicate `ProverWins` and Delayer strategy predicate `DelayerHasStrategy`.
- **Lemma 1 (`lem: game`)**: every `k`-narrow tree-like resolution refutation `π` of `ISO(G, H)`
  yields a `⌊log₂ |π|⌋`-point (hence `⌈log₂ |π|⌉`-point) Prover strategy in the `(k + 1)`-narrow
  Prover–Delayer game on `G, H`.
- Exponential tree-like size lower bound `pow_le_size_of_delayerHasStrategy`: an `r`-point Delayer
  strategy yields `2 ^ r ≤ π.size`.

## Main definitions

- `Papers.arxiv_2407_17947.PartialAssign`, `Papers.arxiv_2407_17947.ProverWins`,
  `Papers.arxiv_2407_17947.DelayerHasStrategy`

## Main results

- `Papers.arxiv_2407_17947.proverWins_log_of_narrowDerivation`
- `Papers.arxiv_2407_17947.proverWins_of_narrowDerivation` (Lemma `lem: game`)
- `Papers.arxiv_2407_17947.pow_le_size_of_delayerHasStrategy`
-/

public section

namespace Papers.arxiv_2407_17947

open Cslib.Logic.PL

/-! ### The `k`-narrow Prover–Delayer game and Lemma 1 (`lem: game`) -/

section ProverDelayer

variable {V W : Type*}

/-- A partial assignment `σ : (V × W) → Option Bool` to variables of `ISO(G, H)`. -/
abbrev PartialAssign (V W : Type*) := (V × W) → Option Bool

/-- The domain `dom(σ)` of assigned variables in a partial assignment. -/
def assignDom [Fintype V] [Fintype W] (σ : PartialAssign V W) : Finset (V × W) :=
  Finset.univ.filter fun x ↦ (σ x).isSome

/-- Membership characterization for `assignDom`. -/
theorem mem_assignDom [Fintype V] [Fintype W] {σ : PartialAssign V W} {x : V × W} :
    x ∈ assignDom σ ↔ (σ x).isSome := by
  simp [assignDom]

/-- Sub-assignment relation `σ' ⊆ σ`. -/
def SubAssign (σ' σ : PartialAssign V W) : Prop :=
  ∀ x b, σ' x = some b → σ x = some b

/-- Characterization of `SubAssign`. -/
theorem subAssign_iff {σ' σ : PartialAssign V W} :
    SubAssign σ' σ ↔ ∀ x b, σ' x = some b → σ x = some b :=
  Iff.rfl

/-- Applying `SubAssign` at a single assigned variable. -/
theorem SubAssign.apply {σ' σ : PartialAssign V W} (h : SubAssign σ' σ) {x : V × W} {b : Bool}
    (hx : σ' x = some b) : σ x = some b :=
  h x b hx

/-- The empty partial assignment `∅`. -/
@[expose] def emptyAssign : PartialAssign V W :=
  fun _ ↦ none

/-- Evaluation of the empty partial assignment at any variable pair. -/
theorem emptyAssign_apply (x : V × W) : emptyAssign (V := V) (W := W) x = none :=
  rfl

section Game
variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Prover's winning predicate in the `k`-narrow Prover–Delayer game on `G, H`:
`ProverWins G H k r σ` means Prover can force a violated clause of `ISO(G, H)` from position `σ`
while limiting Delayer to at most `r` points. -/
inductive ProverWins (G : ColoredGraph V) (H : ColoredGraph W) (k : ℕ) :
    ℕ → PartialAssign V W → Prop
  /-- Prover wins immediately if `σ` violates some clause of `ISO(G, H)`. -/
  | win {r : ℕ} {σ : PartialAssign V W} (c : Clause (V × W)) (hc : c ∈ isoCNF G H)
      (hf : Clause.FalsifiedBy σ c) : ProverWins G H k r σ
  /-- Resolution move: Prover restricts to `σ' ⊆ σ` with `|dom σ'| ≤ k - 1` and queries an
  unassigned variable `x ∉ dom σ'`. -/
  | resMove {r : ℕ} {σ σ' : PartialAssign V W} (hsub : SubAssign σ' σ)
      (hcard : (assignDom σ').card ≤ k - 1) (x : V × W) (hx : σ' x = none)
      (hcomm : ∀ b : Bool, ProverWins G H k (r + 1) (Function.update σ' x (some b)))
      (bPt : Bool) (hpt : ProverWins G H k r (Function.update σ' x (some bPt))) :
      ProverWins G H k (r + 1) σ
  /-- Narrow move: Prover restricts to `σ' ⊆ σ` with `|dom σ'| ≤ k - 1` and queries a color
  clause `C` of `ISO(G, H)`. -/
  | narrowMove {r : ℕ} {σ σ' : PartialAssign V W} (hsub : SubAssign σ' σ)
      (hcard : (assignDom σ').card ≤ k - 1) (C : Clause (V × W)) (hC : IsColorClause G H C)
      (hcomm : ∀ x : V × W, (x, true) ∈ C → σ' x ≠ some false →
        ProverWins G H k r (Function.update σ' x (some true)))
      (choice : (V × W) → (V × W) → Bool)
      (hpt_pos : ∀ x y : V × W, (x, true) ∈ C → (y, true) ∈ C → x ≠ y →
        σ' x ≠ some false → σ' y ≠ some false → 1 ≤ r)
      (hpt : ∀ x y : V × W, (x, true) ∈ C → (y, true) ∈ C → x ≠ y →
        σ' x ≠ some false → σ' y ≠ some false →
        ProverWins G H k (r - 1)
          (Function.update σ' (if choice x y then x else y) (some true))) :
      ProverWins G H k r σ

/-- Convenience constructor for `ProverWins.resMove` from an existential point-branch witness. -/
theorem ProverWins.resMove_of_exists {G : ColoredGraph V} {H : ColoredGraph W} {k r : ℕ}
    {σ σ' : PartialAssign V W} (hsub : SubAssign σ' σ)
    (hcard : (assignDom σ').card ≤ k - 1) (x : V × W) (hx : σ' x = none)
    (hcomm : ∀ b : Bool, ProverWins G H k r (Function.update σ' x (some b)))
    (hpt : ∃ r', r' + 1 = r ∧
      ∃ b : Bool, ProverWins G H k r' (Function.update σ' x (some b))) :
    ProverWins G H k r σ := by
  obtain ⟨r', rfl, b, hb⟩ := hpt
  exact .resMove hsub hcard x hx hcomm b hb

/-- Convenience constructor for `ProverWins.narrowMove` from a disjunctive point-branch witness. -/
theorem ProverWins.narrowMove_of_or {G : ColoredGraph V} {H : ColoredGraph W} {k r : ℕ}
    {σ σ' : PartialAssign V W} (hsub : SubAssign σ' σ)
    (hcard : (assignDom σ').card ≤ k - 1) (C : Clause (V × W)) (hC : IsColorClause G H C)
    (hcomm : ∀ x : V × W, (x, true) ∈ C → σ' x ≠ some false →
      ProverWins G H k r (Function.update σ' x (some true)))
    (hpt : ∀ x y : V × W, (x, true) ∈ C → (y, true) ∈ C → x ≠ y →
      σ' x ≠ some false → σ' y ≠ some false →
      ∃ r', r' + 1 = r ∧
        (ProverWins G H k r' (Function.update σ' x (some true)) ∨
         ProverWins G H k r' (Function.update σ' y (some true)))) :
    ProverWins G H k r σ := by
  classical
  let choice : (V × W) → (V × W) → Bool := fun x _ ↦
    decide (ProverWins G H k (r - 1) (Function.update σ' x (some true)))
  refine .narrowMove hsub hcard C hC hcomm choice
    (fun x y hx hy hne hnx hny ↦ by obtain ⟨r', hr', _⟩ := hpt x y hx hy hne hnx hny; omega)
    (fun x y hx hy hne hnx hny ↦ ?_)
  obtain ⟨r', hr', hbr⟩ := hpt x y hx hy hne hnx hny
  have hrEq : r' = r - 1 := by omega
  subst hrEq
  by_cases h1 : ProverWins G H k (r - 1) (Function.update σ' x (some true))
  · simp [choice, h1]
  · simpa [choice, h1] using hbr.resolve_left h1

/-- Delayer has an `r`-point strategy from `σ` if Prover has no `p`-point strategy for any
`p < r` (equivalently for `r = r₀ + 1`, Prover does not have an `r₀`-point strategy). -/
def DelayerHasStrategy (G : ColoredGraph V) (H : ColoredGraph W) (k r : ℕ)
    (σ : PartialAssign V W) : Prop :=
  ∀ p < r, ¬ ProverWins G H k p σ

/-- Characterization of `DelayerHasStrategy`. -/
theorem delayerHasStrategy_iff {G : ColoredGraph V} {H : ColoredGraph W} {k r : ℕ}
    {σ : PartialAssign V W} :
    DelayerHasStrategy G H k r σ ↔ ∀ p < r, ¬ ProverWins G H k p σ :=
  Iff.rfl

/-- Monotonicity of `ProverWins` in the allowed point budget `r`. -/
theorem ProverWins.mono_points {G : ColoredGraph V} {H : ColoredGraph W} {k : ℕ}
    {r₁ r₂ : ℕ} {σ : PartialAssign V W} (h : ProverWins G H k r₁ σ) (hle : r₁ ≤ r₂) :
    ProverWins G H k r₂ σ := by
  induction h generalizing r₂ with
  | win c hc hf => exact .win c hc hf
  | resMove hsub hcard x hx _ bPt _ ihComm ihPt =>
    obtain ⟨r₂', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ r₂)
    exact .resMove hsub hcard x hx (fun b ↦ ihComm b hle) bPt (ihPt (by omega))
  | narrowMove hsub hcard C hC _ choice hpt_pos _ ihComm ihPt =>
    exact .narrowMove hsub hcard C hC (fun x hx hne ↦ ihComm x hx hne hle) choice
      (fun x y hx hy hxy hnx hny ↦ le_trans (hpt_pos x y hx hy hxy hnx hny) hle)
      (fun x y hx hy hxy hnx hny ↦ ihPt x y hx hy hxy hnx hny (by omega))

/-- A partial assignment `σ` **contradicts** a clause `c` (`arXiv:2407.17947`, Appendix A) if:
(1) every negative literal `(x, false) ∈ c` satisfies `σ x = some true`, and
(2) every positive literal `(x, true) ∈ c` satisfies either `σ x = some false` or there exists
`y` with `σ y = some true` and `PairIncompatible G H x y`. -/
def Contradicts (G : ColoredGraph V) (H : ColoredGraph W) (σ : PartialAssign V W)
    (c : Clause (V × W)) : Prop :=
  (∀ x, (x, false) ∈ c → σ x = some true) ∧
  (∀ x, (x, true) ∈ c → σ x = some false ∨ ∃ y, σ y = some true ∧ PairIncompatible G H x y)

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- `Contradicts` is preserved under extending `σ` (if `σ ⊆ τ`). -/
private theorem Contradicts.mono {G : ColoredGraph V} {H : ColoredGraph W}
    {σ τ : PartialAssign V W} {c : Clause (V × W)} (hsub : SubAssign σ τ)
    (hc : Contradicts G H σ c) : Contradicts G H τ c :=
  ⟨fun x hx ↦ hsub x true (hc.1 x hx),
   fun x hx ↦ (hc.2 x hx).imp (fun h0 ↦ hsub x false h0)
     (fun ⟨y, hy, hinc⟩ ↦ ⟨y, hsub y true hy, hinc⟩)⟩

/-- From `Contradicts G H σ c`, we can extract a sub-assignment `σ' ⊆ σ` of domain size at most
`c.width` that still contradicts `c`. -/
private theorem Contradicts.exists_small_subAssign {G : ColoredGraph V} {H : ColoredGraph W}
    {σ : PartialAssign V W} {c : Clause (V × W)} (hc : Contradicts G H σ c) :
    ∃ σ' : PartialAssign V W, SubAssign σ' σ ∧ (assignDom σ').card ≤ c.width ∧
      Contradicts G H σ' c := by
  classical
  -- Pick one witness variable in `dom σ` for each literal of `c`
  let witness : Literal (V × W) → V × W := fun l ↦
    if hmem : l ∈ c then
      match l with
      | (x, false) => x
      | (x, true) =>
          if h0 : σ x = some false then x
          else ((hc.2 x hmem).resolve_left h0).choose
    else l.1
  let S : Finset (V × W) := c.toFinset.image witness
  let σ' : PartialAssign V W := fun z ↦ if z ∈ S then σ z else none
  have hsub : SubAssign σ' σ := by
    intro z b hz
    dsimp [σ'] at hz
    split_ifs at hz
    exact hz
  have hdom : assignDom σ' ⊆ S := by
    intro z hz
    rw [mem_assignDom] at hz
    dsimp [σ'] at hz
    split_ifs at hz with h
    · exact h
    · simp at hz
  have hcard : (assignDom σ').card ≤ c.width :=
    (Finset.card_le_card hdom).trans Finset.card_image_le
  refine ⟨σ', hsub, hcard, ?_, ?_⟩
  · intro x hx
    have hxS : x ∈ S :=
      Finset.mem_image.2 ⟨(x, false), List.mem_toFinset.2 hx, by simp [witness, hx]⟩
    simpa [σ', hxS] using hc.1 x hx
  · intro x hx
    by_cases h0 : σ x = some false
    · left
      have hxS : x ∈ S :=
        Finset.mem_image.2 ⟨(x, true), List.mem_toFinset.2 hx, by simp [witness, hx, h0]⟩
      simpa [σ', hxS] using h0
    · right
      let y := ((hc.2 x hx).resolve_left h0).choose
      have hy := ((hc.2 x hx).resolve_left h0).choose_spec
      have hyS : y ∈ S :=
        Finset.mem_image.2 ⟨(x, true), List.mem_toFinset.2 hx, by simp [witness, hx, h0, y]⟩
      exact ⟨y, by simpa [σ', hyS] using hy.1, hy.2⟩

/-- If `σ` contradicts a color clause `C` and `|dom σ| ≤ k`, then Prover wins in `0` extra points
if `|C \ σ⁻¹(0)| ≤ 1`, or in `1` extra point unconditionally. -/
private theorem proverWins_of_contradicts_colorClause {G : ColoredGraph V} {H : ColoredGraph W}
    {k r : ℕ} {σ : PartialAssign V W} {C : Clause (V × W)}
    (hC : IsColorClause G H C) (hc : Contradicts G H σ C)
    (hdom : (assignDom σ).card ≤ k) (hr : 1 ≤ r) :
    ProverWins G H (k + 1) r σ := by
  have hviol : ∀ x, (x, true) ∈ C → σ x ≠ some false →
      ProverWins G H (k + 1) (r - 1) (Function.update σ x (some true)) := by
    intro x hx hne
    obtain ⟨y, hy, hinc⟩ := (hc.2 x hx).resolve_left hne
    have hyx : y ≠ x := fun heq ↦ PairIncompatible.irrefl G H x (heq ▸ hinc)
    refine ProverWins.win [(x, false), (y, false)]
      ((mem_isoCNF_iff G H).2 (Or.inr ⟨x, y, hinc, rfl⟩)) ?_
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · simp
    · simp [Function.update_of_ne hyx, hy]
  refine ProverWins.narrowMove_of_or (fun _ _ h ↦ h) (by omega) C hC
    (fun x hx hne ↦ (hviol x hx hne).mono_points (by omega)) ?_
  intro x y hx hy _ hnx _
  exact ⟨r - 1, by omega, Or.inl (hviol x hx hnx)⟩

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
/-- Helper: if `σ` contradicts a binary non-color clause `[(p, false), (q, false)] ∈ isoCNF G H`,
then `σ` directly falsifies it. -/
private theorem falsifiedBy_of_contradicts_binary {G : ColoredGraph V} {H : ColoredGraph W}
    {σ : PartialAssign V W} {p q : V × W}
    (hc : Contradicts G H σ [(p, false), (q, false)]) :
    Clause.FalsifiedBy σ [(p, false), (q, false)] := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · simpa using hc.1 p (by simp)
  · simpa using hc.1 q (by simp)

/-- Helper: if `σ` contradicts a non-color input clause `C` of `isoCNF`, then `ProverWins` holds
with `0` points. -/
private theorem proverWins_of_contradicts_nonColor_axiom {G : ColoredGraph V} {H : ColoredGraph W}
    {k r : ℕ} {σ : PartialAssign V W} {c : Clause (V × W)}
    (hc_mem : c ∈ isoCNF G H) (hnotcol : ¬ IsColorClause G H c)
    (hcon : Contradicts G H σ c) : ProverWins G H (k + 1) r σ := by
  rcases (mem_isoCNF_iff G H).1 hc_mem with hcol | ⟨p, q, hinc, rfl⟩
  · exact absurd hcol hnotcol
  · exact ProverWins.win _ hc_mem (falsifiedBy_of_contradicts_binary hcon)

/-- Arithmetic helper: if `a + b < s` and `s < 2 ^ (r + 1)` with `a ≥ 1`, `b ≥ 1`, then
`r ≥ 1` and `min a b < 2 ^ r`. -/
private theorem exists_pred_and_lt_pow {a b s r : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < s) (hs : s < 2 ^ (r + 1)) :
    ∃ r', r' + 1 = r ∧ (a < 2 ^ (r' + 1) ∨ b < 2 ^ (r' + 1)) := by
  have hs3 : 3 ≤ s := by omega
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    simp at hs
    omega
  refine ⟨r - 1, by omega, ?_⟩
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ ((r - 1) + 1) := by
    have : r + 1 = (r - 1 + 1) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  rw [hpow] at hs
  by_cases hle : a ≤ b
  · left; omega
  · right; omega

/-- Helper: sum of a list of natural numbers is at least the sum of two entries at distinct
positions in a `Nodup` list. -/
private theorem add_le_sum_map_of_mem_ne {α : Type*} (f : α → ℕ) :
    ∀ {l : List α}, l.Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y →
      f x + f y ≤ (l.map f).sum
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | a :: t, hnd, x, y, hx, hy, hxy => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · rcases List.mem_cons.1 hy with rfl | hy'
      · exact absurd rfl hxy
      · have hle : f y ≤ (t.map f).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hy')
        omega
    · rcases List.mem_cons.1 hy with rfl | hy'
      · have hle : f x ≤ (t.map f).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hx')
        omega
      · have := add_le_sum_map_of_mem_ne f hnd.2 hx' hy' hxy
        omega

/-- Helper: a single entry of a mapped list is at most the sum. -/
private theorem le_sum_map_attach {α : Type*} {l : List α} (f : ∀ a ∈ l, ℕ)
    {x : α} (hx : x ∈ l) : f x hx ≤ (l.attach.map fun ⟨l, hl⟩ ↦ f l hl).sum :=
  List.le_sum_of_mem (List.mem_map.2 ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩)

/-- Helper: sum of two entries at distinct elements of a `Nodup` list with dependent function. -/
private theorem add_le_sum_map_attach {α : Type*} {l : List α} (hnd : l.Nodup)
    (f : ∀ a ∈ l, ℕ) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) :
    f x hx + f y hy ≤ (l.attach.map fun ⟨l, hl⟩ ↦ f l hl).sum := by
  have hndA : l.attach.Nodup := List.nodup_attach.2 hnd
  have hne : (⟨x, hx⟩ : {a // a ∈ l}) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
  exact add_le_sum_map_of_mem_ne (fun p : {a // a ∈ l} ↦ f p.1 p.2) hndA
    (List.mem_attach _ _) (List.mem_attach _ _) hne

omit [Fintype V] [Fintype W] in
/-- Helper: extending `σ` with `x ↦ b` preserves contradiction on a resolvent's premises. -/
private theorem contradicts_left_of_res {G : ColoredGraph V} {H : ColoredGraph W}
    {σ : PartialAssign V W} {c₁ c₂ : Clause (V × W)} {x : V × W}
    (hcon : Contradicts G H σ (c₁.resolvent c₂ x)) (hx : σ x = none) :
    Contradicts G H (Function.update σ x (some false)) c₁ := by
  have hsub : SubAssign σ (Function.update σ x (some false)) := by
    intro y b hy
    have hyx : y ≠ x := fun heq ↦ by rw [heq, hx] at hy; simp at hy
    rw [Function.update_of_ne hyx]; exact hy
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hmem : (y, false) ∈ c₁.resolvent c₂ x :=
      Clause.mem_resolvent.2 (Or.inl ⟨hy, by simp⟩)
    exact hsub y true (hcon.1 y hmem)
  · by_cases hyx : y = x
    · subst hyx; left; simp
    · have hmem : (y, true) ∈ c₁.resolvent c₂ x :=
        Clause.mem_resolvent.2 (Or.inl ⟨hy, fun h ↦ hyx (congrArg Prod.fst h)⟩)
      exact (hcon.2 y hmem).imp (fun h0 ↦ hsub y false h0)
        (fun ⟨z, hz, hinc⟩ ↦ ⟨z, hsub z true hz, hinc⟩)

omit [Fintype V] [Fintype W] in
/-- Helper: extending `σ` with `x ↦ true` preserves contradiction on the right premise `c₂`. -/
private theorem contradicts_right_of_res {G : ColoredGraph V} {H : ColoredGraph W}
    {σ : PartialAssign V W} {c₁ c₂ : Clause (V × W)} {x : V × W}
    (hcon : Contradicts G H σ (c₁.resolvent c₂ x)) (hx : σ x = none) :
    Contradicts G H (Function.update σ x (some true)) c₂ := by
  have hsub : SubAssign σ (Function.update σ x (some true)) := by
    intro y b hy
    have hyx : y ≠ x := fun heq ↦ by rw [heq, hx] at hy; simp at hy
    rw [Function.update_of_ne hyx]; exact hy
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hyx : y = x
    · subst hyx; simp
    · have hmem : (y, false) ∈ c₁.resolvent c₂ x :=
        Clause.mem_resolvent.2 (Or.inr ⟨hy, fun h ↦ hyx (congrArg Prod.fst h)⟩)
      exact hsub y true (hcon.1 y hmem)
  · have hmem : (y, true) ∈ c₁.resolvent c₂ x :=
      Clause.mem_resolvent.2 (Or.inr ⟨hy, by simp⟩)
    exact (hcon.2 y hmem).imp (fun h0 ↦ hsub y false h0)
      (fun ⟨z, hz, hinc⟩ ↦ ⟨z, hsub z true hz, hinc⟩)

/-- Main inductive engine for **Lemma 1 (`lem: game`)**:
if `d` is a `k`-narrow tree-like derivation of a non-color clause `c` from `isoCNF G H`,
`σ` contradicts `c`, and `d.size < 2 ^ (r + 1)`, then Prover has an `r`-point strategy from `σ`
in the `(k + 1)`-narrow Prover–Delayer game. -/
private theorem proverWins_of_contradicts_derivation {G : ColoredGraph V} {H : ColoredGraph W}
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ {c : Clause (V × W)} (d : NarrowDerivation (isoCNF G H) c),
      d.narrowWidth ≤ k → ¬ IsColorClause G H c →
      ∀ {σ : PartialAssign V W} {r : ℕ},
        Contradicts G H σ c → d.size < 2 ^ (r + 1) → ProverWins G H (k + 1) r σ := by
  intro c d
  induction d with
  | axiom_ hc =>
    intro _ hnotcol σ r hcon _
    exact proverWins_of_contradicts_nonColor_axiom hc hnotcol hcon
  | @res c₁ c₂ x d₁ d₂ hv₁ hv₂ ih₁ ih₂ =>
    intro hnw hnotcol σ r hcon hsz
    rw [NarrowDerivation.narrowWidth_res, max_le_iff, max_le_iff] at hnw
    obtain ⟨hcw, hnw₁, hnw₂⟩ := hnw
    rw [NarrowDerivation.size_res] at hsz
    have hnotcol₂ : ¬ IsColorClause G H c₂ := not_isColorClause_of_neg_mem hv₂
    -- First shrink `σ` to `σ'` of size `≤ c.width ≤ k`
    obtain ⟨σ', hsub', hcard', hcon'⟩ := hcon.exists_small_subAssign
    have hcard_le_k : (assignDom σ').card ≤ k := hcard'.trans hcw
    -- Case split on whether `c₁` is a color clause
    by_cases hcol₁ : IsColorClause G H c₁
    · -- Treat `c₁` as a narrow resolution step with color clause `c₁` and child `d₂`
      have hcomm : ∀ y : V × W, (y, true) ∈ c₁ → σ' y ≠ some false →
          ProverWins G H (k + 1) r (Function.update σ' y (some true)) := by
        intro y hy hny
        by_cases hyx : y = x
        · subst hyx
          have hsubU : SubAssign σ' (Function.update σ' y (some true)) := by
            intro z b hz
            by_cases hzy : z = y
            · subst hzy
              -- If `σ' y = some true`, update is identity; `σ' y = some false` excluded by `hny`
              cases b with
              | false => exact absurd hz hny
              | true => simp
            · rw [Function.update_of_ne hzy]; exact hz
          have hcon₂ : Contradicts G H (Function.update σ' y (some true)) c₂ := by
            refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
            · by_cases hzy : z = y
              · subst hzy; simp
              · exact hsubU z true (hcon'.1 z (Clause.mem_resolvent.2 (Or.inr ⟨hz, by simp [hzy]⟩)))
            · exact (hcon'.2 z (Clause.mem_resolvent.2 (Or.inr ⟨hz, by simp⟩))).imp
                (fun h0 ↦ hsubU z false h0) (fun ⟨w, hw, hi⟩ ↦ ⟨w, hsubU w true hw, hi⟩)
          exact ih₂ hnw₂ hnotcol₂ hcon₂ (by omega)
        · have hyRes : (y, true) ∈ c₁.resolvent c₂ x :=
            Clause.mem_resolvent.2 (Or.inl ⟨hy, fun h ↦ hyx (congrArg Prod.fst h)⟩)
          obtain ⟨z, hz, hinc⟩ := (hcon'.2 y hyRes).resolve_left hny
          have hzy : z ≠ y := fun heq ↦ PairIncompatible.irrefl G H y (heq ▸ hinc)
          refine ProverWins.win [(y, false), (z, false)]
            ((mem_isoCNF_iff G H).2 (Or.inr ⟨y, z, hinc, rfl⟩)) ?_
          intro l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · simp
          · simp [Function.update_of_ne hzy, hz]
      refine ProverWins.narrowMove_of_or hsub' (by omega) c₁ hcol₁ hcomm ?_
      intro y₁ y₂ hy₁ hy₂ hne hny₁ hny₂
      have hd₁p := d₁.size_pos
      have hd₂p := d₂.size_pos
      have hr1 : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        subst hr0; simp at hsz; omega
      -- At least one of `y₁, y₂` is `≠ x`, so setting it to `true` immediately violates a clause!
      have hwin_ne : ∀ y, (y, true) ∈ c₁ → y ≠ x → σ' y ≠ some false →
          ProverWins G H (k + 1) (r - 1) (Function.update σ' y (some true)) := by
        intro y hy hyx hny
        have hyRes : (y, true) ∈ c₁.resolvent c₂ x :=
          Clause.mem_resolvent.2 (Or.inl ⟨hy, fun h ↦ hyx (congrArg Prod.fst h)⟩)
        obtain ⟨z, hz, hinc⟩ := (hcon'.2 y hyRes).resolve_left hny
        have hzy : z ≠ y := fun heq ↦ PairIncompatible.irrefl G H y (heq ▸ hinc)
        refine ProverWins.win [(y, false), (z, false)]
          ((mem_isoCNF_iff G H).2 (Or.inr ⟨y, z, hinc, rfl⟩)) ?_
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · simp
        · simp [Function.update_of_ne hzy, hz]
      by_cases hy₁x : y₁ = x
      · exact ⟨r - 1, by omega, Or.inr (hwin_ne y₂ hy₂ (fun h ↦ hne (hy₁x.trans h.symm)) hny₂)⟩
      · exact ⟨r - 1, by omega, Or.inl (hwin_ne y₁ hy₁ hy₁x hny₁)⟩
    · -- Neither `c₁` nor `c₂` is a color clause
      cases hx : σ' x with
      | some b =>
        cases b with
        | false =>
          have hcon₁ : Contradicts G H σ c₁ := by
            have hcon₁' : Contradicts G H σ' c₁ := by
              refine ⟨fun y hy ↦ hcon'.1 y (Clause.mem_resolvent.2 (Or.inl ⟨hy, by simp⟩)),
                      fun y hy ↦ ?_⟩
              by_cases hyx : y = x
              · subst hyx; exact Or.inl hx
              · exact hcon'.2 y (Clause.mem_resolvent.2 (Or.inl ⟨hy, by simp [hyx]⟩))
            exact hcon₁'.mono hsub'
          exact ih₁ hnw₁ hcol₁ hcon₁ (by omega)
        | true =>
          have hcon₂ : Contradicts G H σ c₂ := by
            have hcon₂' : Contradicts G H σ' c₂ := by
              refine ⟨fun y hy ↦ ?_,
                      fun y hy ↦ hcon'.2 y (Clause.mem_resolvent.2 (Or.inr ⟨hy, by simp⟩))⟩
              by_cases hyx : y = x
              · subst hyx; exact hx
              · exact hcon'.1 y (Clause.mem_resolvent.2 (Or.inr ⟨hy, by simp [hyx]⟩))
            exact hcon₂'.mono hsub'
          exact ih₂ hnw₂ hnotcol₂ hcon₂ (by omega)
      | none =>
        have hcon₁ := contradicts_left_of_res hcon' hx
        have hcon₂ := contradicts_right_of_res hcon' hx
        have hcomm : ∀ b : Bool, ProverWins G H (k + 1) r (Function.update σ' x (some b)) := by
          intro b
          cases b with
          | false => exact ih₁ hnw₁ hcol₁ hcon₁ (by omega)
          | true => exact ih₂ hnw₂ hnotcol₂ hcon₂ (by omega)
        obtain ⟨r', hr', hbranch⟩ :=
          exists_pred_and_lt_pow d₁.size_pos d₂.size_pos (by omega : d₁.size + d₂.size < 1 +
            d₁.size + d₂.size) hsz
        refine ProverWins.resMove_of_exists hsub' (by omega) x hx hcomm ⟨r', hr', ?_⟩
        rcases hbranch with h1 | h2
        · exact ⟨false, ih₁ hnw₁ hcol₁ hcon₁ h1⟩
        · exact ⟨true, ih₂ hnw₂ hnotcol₂ hcon₂ h2⟩
  | @narrow ax hax ls hne hnodup hsub prems dprems hneg ih =>
    intro hnw hnotcol σ r hcon hsz
    rw [NarrowDerivation.narrowWidth_narrow, max_le_iff] at hnw
    obtain ⟨hcw, hnw_fold⟩ := hnw
    have hnw_child : ∀ l (hl : l ∈ ls), (dprems l hl).narrowWidth ≤ k := by
      intro l hl
      have hmem : (dprems l hl).narrowWidth ∈
          ls.attach.map (fun ⟨l', hl'⟩ ↦ (dprems l' hl').narrowWidth) :=
        List.mem_map.2 ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩
      clear hsz hcon hnotcol hcw hne hnodup hsub hneg ih
      generalize ls.attach.map (fun ⟨l', hl'⟩ ↦ (dprems l' hl').narrowWidth) = ms at hnw_fold hmem
      induction ms with
      | nil => cases hmem
      | cons a t ihm =>
        simp only [List.foldr_cons, max_le_iff] at hnw_fold
        rcases List.mem_cons.1 hmem with rfl | ht
        · exact hnw_fold.1
        · exact ihm hnw_fold.2 ht
    rw [NarrowDerivation.size_narrow] at hsz
    have hsize_le : ∀ l (hl : l ∈ ls), (dprems l hl).size + 2 < 2 ^ (r + 1) := fun l hl ↦
      Nat.lt_of_le_of_lt
        (Nat.add_le_add_right (le_sum_map_attach (fun l hl ↦ (dprems l hl).size) hl) 2)
        (by simpa [Nat.add_comm] using hsz)
    have hsize_add_lt : ∀ l₁ l₂ (h₁ : l₁ ∈ ls) (h₂ : l₂ ∈ ls), l₁ ≠ l₂ →
        (dprems l₁ h₁).size + (dprems l₂ h₂).size + 2 < 2 ^ (r + 1) := fun l₁ l₂ h₁ h₂ hne' ↦
      Nat.lt_of_le_of_lt
        (Nat.add_le_add_right
          (add_le_sum_map_attach hnodup (fun l hl ↦ (dprems l hl).size) h₁ h₂ hne') 2)
        (by simpa [Nat.add_comm] using hsz)
    obtain ⟨σ', hsub', hcard', hcon'⟩ := hcon.exists_small_subAssign
    have hcard_le_k : (assignDom σ').card ≤ k := hcard'.trans hcw
    -- Split on whether `ax` is a color clause or a binary negative clause!
    rcases (mem_isoCNF_iff G H).1 hax with hcolAx | ⟨p, q, hincPQ, hax_eq⟩
    · -- Case 2a: `ax` is a color clause!
      -- Every `l ∈ ls` is positive `(x, true)`, so `prems l hl` contains `(x, false)` (not a color
      -- clause).
      have hchild_con : ∀ (x : V × W) (hl : (x, true) ∈ ls),
          σ' x ≠ some false →
          Contradicts G H (Function.update σ' x (some true)) (prems (x, true) hl) := by
        intro x hl hnx
        have hsubU : SubAssign σ' (Function.update σ' x (some true)) := by
          intro z b hz
          by_cases hzx : z = x
          · subst hzx
            cases b with
            | false => exact absurd hz hnx
            | true => simp
          · rw [Function.update_of_ne hzx]; exact hz
        refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · by_cases hyx : y = x
          · subst hyx; simp
          · have hmem : (y, false) ∈ narrowResolvent ax ls prems :=
              mem_narrowResolvent.2 (Or.inr ⟨(x, true), hl, hy, by
                simp [Std.Sat.Literal.negate, hyx]⟩)
            exact hsubU y true (hcon'.1 y hmem)
        · have hmem : (y, true) ∈ narrowResolvent ax ls prems :=
            mem_narrowResolvent.2 (Or.inr ⟨(x, true), hl, hy, by simp [Std.Sat.Literal.negate]⟩)
          exact (hcon'.2 y hmem).imp (fun h0 ↦ hsubU y false h0)
            (fun ⟨z, hz, hinc⟩ ↦ ⟨z, hsubU z true hz, hinc⟩)
      have hviol_notMem : ∀ (x : V × W), (x, true) ∈ ax → (x, true) ∉ ls →
          σ' x ≠ some false → ∀ r',
          ProverWins G H (k + 1) r' (Function.update σ' x (some true)) := by
        intro x hx hnotls hnx r'
        have hxRes : (x, true) ∈ narrowResolvent ax ls prems :=
          mem_narrowResolvent.2 (Or.inl ⟨hx, hnotls⟩)
        obtain ⟨z, hz, hinc⟩ := (hcon'.2 x hxRes).resolve_left hnx
        have hzx : z ≠ x := fun heq ↦ PairIncompatible.irrefl G H x (heq ▸ hinc)
        refine ProverWins.win [(x, false), (z, false)]
          ((mem_isoCNF_iff G H).2 (Or.inr ⟨x, z, hinc, rfl⟩)) ?_
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · simp
        · simp [Function.update_of_ne hzx, hz]
      refine ProverWins.narrowMove_of_or hsub' (by omega) ax hcolAx ?_ ?_
      · intro x hx hnx
        by_cases hxls : (x, true) ∈ ls
        · have hnotcolC : ¬ IsColorClause G H (prems (x, true) hxls) :=
            not_isColorClause_of_neg_mem
              (by simpa [Std.Sat.Literal.negate] using hneg (x, true) hxls)
          have hszC : (dprems (x, true) hxls).size < 2 ^ (r + 1) := by
            have := hsize_le (x, true) hxls; omega
          exact ih (x, true) hxls (hnw_child _ hxls) hnotcolC (hchild_con x hxls hnx) hszC
        · exact hviol_notMem x hx hxls hnx r
      · intro x y hx hy hxy hnx hny
        have hr1 : 1 ≤ r := by
          obtain ⟨l₀, hl₀⟩ := List.exists_mem_of_ne_nil ls hne
          have h1 := (dprems l₀ hl₀).size_pos
          have h2 := hsize_le l₀ hl₀
          by_contra h0
          have hr0 : r = 0 := by omega
          subst hr0; rw [zero_add, pow_one] at h2; omega
        by_cases hxls : (x, true) ∈ ls
        · by_cases hyls : (y, true) ∈ ls
          · have hsum_lt := hsize_add_lt (x, true) (y, true) hxls hyls
              (fun h ↦ hxy (congrArg Prod.fst h))
            obtain ⟨r', hr', hbr⟩ := exists_pred_and_lt_pow
              (dprems (x, true) hxls).size_pos (dprems (y, true) hyls).size_pos
              (by omega : (dprems (x, true) hxls).size + (dprems (y, true) hyls).size <
                (dprems (x, true) hxls).size + (dprems (y, true) hyls).size + 2) hsum_lt
            refine ⟨r', hr', ?_⟩
            rcases hbr with h1 | h2
            · left
              exact ih (x, true) hxls (hnw_child _ hxls)
                (not_isColorClause_of_neg_mem (by simpa [Std.Sat.Literal.negate] using hneg _ hxls))
                (hchild_con x hxls hnx) h1
            · right
              exact ih (y, true) hyls (hnw_child _ hyls)
                (not_isColorClause_of_neg_mem (by simpa [Std.Sat.Literal.negate] using hneg _ hyls))
                (hchild_con y hyls hny) h2
          · exact ⟨r - 1, by omega, Or.inr (hviol_notMem y hy hyls hny (r - 1))⟩
        · exact ⟨r - 1, by omega, Or.inl (hviol_notMem x hx hxls hnx (r - 1))⟩
    · -- Case 2b: `ax = [(p, false), (q, false)]` is a binary bijection/edge clause!
      -- Every element of `ls` is `(p, false)` or `(q, false)`.
      have hls_sub : ∀ l ∈ ls, l = (p, false) ∨ l = (q, false) := fun l hl ↦ by
        have := hsub l hl
        rw [hax_eq] at this
        simpa using this
      -- Subcase A: `ls` has length 1 (single literal `l₁` in `{(p, false), (q, false)}`)
      -- Subcase B: `ls` has length 2 (`(p, false)` and `(q, false)`)
      have hlen : ls.length = 1 ∨ ls.length = 2 := by
        have hle2 : ls.length ≤ 2 := by
          have : ls.toFinset ⊆ ({(p, false), (q, false)} : Finset (Literal (V × W))) := by
            intro l hl
            rcases hls_sub l (List.mem_toFinset.1 hl) with rfl | rfl <;> simp
          calc ls.length = ls.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
            _ ≤ ({(p, false), (q, false)} : Finset (Literal (V × W))).card :=
              Finset.card_le_card this
            _ ≤ 2 := Finset.card_le_two
        have hpos : 0 < ls.length := List.length_pos_iff.2 hne
        omega
      rcases hlen with hlen1 | hlen2
      · -- `ls = [l₁]`, say `l₁ = (x, false)` and `(y, false)` stays in `narrowResolvent`
        obtain ⟨l₁, rfl⟩ := List.length_eq_one_iff.1 hlen1
        have hl₁_mem : l₁ ∈ [l₁] := List.mem_cons_self
        -- Determine `(x, y)` with `PairIncompatible G H x y` and `l₁ = (x, false)`
        have hxy_ex : ∃ x y : V × W, l₁ = (x, false) ∧ PairIncompatible G H x y ∧
            (y, false) ∈ narrowResolvent ax [l₁] prems := by
          have hpq : p ≠ q := fun heq ↦ PairIncompatible.irrefl G H p (heq ▸ hincPQ)
          rcases hls_sub l₁ hl₁_mem with rfl | rfl
          · refine ⟨p, q, rfl, hincPQ, mem_narrowResolvent.2 (Or.inl ⟨by rw [hax_eq]; simp, ?_⟩)⟩
            simp [hpq.symm]
          · refine ⟨q, p, rfl, hincPQ.symm, mem_narrowResolvent.2 (Or.inl ⟨by rw [hax_eq]; simp,
            ?_⟩)⟩
            simp [hpq]
        obtain ⟨x, y, hl₁_eq, hincXY, hyRes⟩ := hxy_ex
        -- Since `(y, false) ∈ narrowResolvent`, `σ' y = some true`, so `σ'` ALREADY contradicts
        -- `prems l₁`!
        have hσy : σ' y = some true := hcon'.1 y hyRes
        have hcon1 : Contradicts G H σ' (prems l₁ hl₁_mem) := by
          refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
          · exact hcon'.1 z (mem_narrowResolvent.2 (Or.inr ⟨l₁, hl₁_mem, hz, by
              rw [hl₁_eq]; simp [Std.Sat.Literal.negate]⟩))
          · by_cases hzx : z = x
            · subst hzx; exact Or.inr ⟨y, hσy, hincXY⟩
            · exact hcon'.2 z (mem_narrowResolvent.2 (Or.inr ⟨l₁, hl₁_mem, hz, by
                rw [hl₁_eq]; simp [Std.Sat.Literal.negate, hzx]⟩))
        by_cases hcol1 : IsColorClause G H (prems l₁ hl₁_mem)
        · have hr1 : 1 ≤ r := by
            have h1 := (dprems l₁ hl₁_mem).size_pos
            have h2 := le_sum_map_attach (fun l hl ↦ (dprems l hl).size) hl₁_mem
            by_contra h0
            have hr0 : r = 0 := by omega
            subst hr0; rw [zero_add, pow_one] at hsz; omega
          have hviol : ∀ z, (z, true) ∈ prems l₁ hl₁_mem → σ' z ≠ some false →
              ProverWins G H (k + 1) (r - 1) (Function.update σ' z (some true)) := by
            intro z hz hnz
            obtain ⟨w, hw, hinc⟩ := (hcon1.2 z hz).resolve_left hnz
            have hwz : w ≠ z := fun heq ↦ PairIncompatible.irrefl G H z (heq ▸ hinc)
            refine ProverWins.win [(z, false), (w, false)]
              ((mem_isoCNF_iff G H).2 (Or.inr ⟨z, w, hinc, rfl⟩)) ?_
            intro l hl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · simp
            · simp [Function.update_of_ne hwz, hw]
          exact ProverWins.narrowMove_of_or hsub' (by omega) (prems l₁ hl₁_mem) hcol1
            (fun z hz hnz ↦ (hviol z hz hnz).mono_points (by omega))
            (fun z₁ z₂ hz₁ _ _ hnz₁ _ ↦ ⟨r - 1, by omega, Or.inl (hviol z₁ hz₁ hnz₁)⟩)
        · have hsz1 : (dprems l₁ hl₁_mem).size < 2 ^ (r + 1) := by
            have := hsize_le l₁ hl₁_mem; omega
          exact ih l₁ hl₁_mem (hnw_child l₁ hl₁_mem) hcol1 (hcon1.mono hsub') hsz1
      · -- `ls` has length 2: contains BOTH `(p, false)` and `(q, false)`!
        have hpq : p ≠ q := fun heq ↦ PairIncompatible.irrefl G H p (heq ▸ hincPQ)
        have hp_ls : (p, false) ∈ ls := by
          by_contra hno
          have hsubq : ls.toFinset ⊆ {(q, false)} := by
            intro l hl
            rcases hls_sub l (List.mem_toFinset.1 hl) with rfl | rfl
            · exact absurd (List.mem_toFinset.1 hl) hno
            · simp
          have : ls.length ≤ 1 := by
            rw [← List.toFinset_card_of_nodup hnodup]
            exact (Finset.card_le_card hsubq).trans (by simp)
          omega
        have hq_ls : (q, false) ∈ ls := by
          by_contra hno
          have hsubp : ls.toFinset ⊆ {(p, false)} := by
            intro l hl
            rcases hls_sub l (List.mem_toFinset.1 hl) with rfl | rfl
            · simp
            · exact absurd (List.mem_toFinset.1 hl) hno
          have : ls.length ≤ 1 := by
            rw [← List.toFinset_card_of_nodup hnodup]
            exact (Finset.card_le_card hsubp).trans (by simp)
          omega
        set C₁ := prems (p, false) hp_ls
        set C₂ := prems (q, false) hq_ls
        have hsz_sum : (dprems (p, false) hp_ls).size + (dprems (q, false) hq_ls).size ≤
            (ls.attach.map fun ⟨l, hl⟩ ↦ (dprems l hl).size).sum :=
          add_le_sum_map_attach hnodup (fun l hl ↦ (dprems l hl).size) hp_ls hq_ls
            (fun h ↦ hpq (congrArg Prod.fst h))
        -- Helper: for any `τ` extending `σ'`, if `τ p = some false` then `τ` contradicts `C₁`;
        -- if `τ p = some true` then `τ` contradicts `C₂`.
        have hconC₁ : ∀ τ, SubAssign σ' τ → τ p = some false → Contradicts G H τ C₁ := by
          intro τ hsubτ hτp
          refine ⟨fun z hz ↦ hsubτ z true (hcon'.1 z (mem_narrowResolvent.2
              (Or.inr ⟨(p, false), hp_ls, hz, by simp [Std.Sat.Literal.negate]⟩))), fun z hz ↦ ?_⟩
          by_cases hzp : z = p
          · subst hzp; exact Or.inl hτp
          · exact (hcon'.2 z (mem_narrowResolvent.2
              (Or.inr ⟨(p, false), hp_ls, hz, by simp [Std.Sat.Literal.negate, hzp]⟩))).imp
              (fun h0 ↦ hsubτ z false h0) (fun ⟨w, hw, hi⟩ ↦ ⟨w, hsubτ w true hw, hi⟩)
        have hconC₂ : ∀ τ, SubAssign σ' τ → τ p = some true → Contradicts G H τ C₂ := by
          intro τ hsubτ hτp
          refine ⟨fun z hz ↦ hsubτ z true (hcon'.1 z (mem_narrowResolvent.2
              (Or.inr ⟨(q, false), hq_ls, hz, by simp [Std.Sat.Literal.negate]⟩))), fun z hz ↦ ?_⟩
          by_cases hzq : z = q
          · subst hzq; exact Or.inr ⟨p, hτp, hincPQ.symm⟩
          · exact (hcon'.2 z (mem_narrowResolvent.2
              (Or.inr ⟨(q, false), hq_ls, hz, by simp [Std.Sat.Literal.negate, hzq]⟩))).imp
              (fun h0 ↦ hsubτ z false h0) (fun ⟨w, hw, hi⟩ ↦ ⟨w, hsubτ w true hw, hi⟩)
        -- Symmetric version swapping `(p, C₁)` and `(q, C₂)`:
        have hconC₁_from_q : ∀ τ, SubAssign σ' τ → τ q = some true → Contradicts G H τ C₁ := by
          intro τ hsubτ hτq
          refine ⟨fun z hz ↦ hsubτ z true (hcon'.1 z (mem_narrowResolvent.2
              (Or.inr ⟨(p, false), hp_ls, hz, by simp [Std.Sat.Literal.negate]⟩))), fun z hz ↦ ?_⟩
          by_cases hzp : z = p
          · subst hzp; exact Or.inr ⟨q, hτq, hincPQ⟩
          · exact (hcon'.2 z (mem_narrowResolvent.2
              (Or.inr ⟨(p, false), hp_ls, hz, by simp [Std.Sat.Literal.negate, hzp]⟩))).imp
              (fun h0 ↦ hsubτ z false h0) (fun ⟨w, hw, hi⟩ ↦ ⟨w, hsubτ w true hw, hi⟩)
        -- Helper: if `C` is a color clause containing `(x, true)`, and the other premise `C'` has
        -- `ProverWins` whenever `x ↦ true`, then Prover wins by querying `C` with a Narrow Move!
        have hquery_color : ∀ (x : V × W) (hlx : (x, true) ∈ C₁ → False → False)
            (Col Other : Clause (V × W)) (hCol : IsColorClause G H Col)
            (hCol_sub : ∀ z, (z, true) ∈ Col → z = x ∨ (z, true) ∈ narrowResolvent ax ls prems)
            (hnext : σ' x ≠ some false →
              ProverWins G H (k + 1) r (Function.update σ' x (some true))),
            ProverWins G H (k + 1) r σ := by
          intro x _ Col _ hCol hCol_sub hnext
          have hr1 : 1 ≤ r := by
            have h1 := (dprems (p, false) hp_ls).size_pos
            have h2 := (dprems (q, false) hq_ls).size_pos
            by_contra h0
            have hr0 : r = 0 := by omega
            subst hr0; rw [zero_add, pow_one] at hsz; omega
          have hviol : ∀ z, (z, true) ∈ Col → z ≠ x → σ' z ≠ some false → ∀ r',
              ProverWins G H (k + 1) r' (Function.update σ' z (some true)) := by
            intro z hz hzx hnz r'
            have hzRes := (hCol_sub z hz).resolve_left hzx
            obtain ⟨w, hw, hinc⟩ := (hcon'.2 z hzRes).resolve_left hnz
            have hwz : w ≠ z := fun heq ↦ PairIncompatible.irrefl G H z (heq ▸ hinc)
            refine ProverWins.win [(z, false), (w, false)]
              ((mem_isoCNF_iff G H).2 (Or.inr ⟨z, w, hinc, rfl⟩)) ?_
            intro l hl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · simp
            · simp [Function.update_of_ne hwz, hw]
          refine ProverWins.narrowMove_of_or hsub' (by omega) Col hCol ?_ ?_
          · intro z hz hnz
            by_cases hzx : z = x
            · subst hzx; exact hnext hnz
            · exact hviol z hz hzx hnz r
          · intro z₁ z₂ hz₁ hz₂ hne hnz₁ hnz₂
            by_cases h1 : z₁ = x
            · exact ⟨r - 1, by omega,
                Or.inr (hviol z₂ hz₂ (fun h ↦ hne (h1.trans h.symm)) hnz₂ (r - 1))⟩
            · exact ⟨r - 1, by omega, Or.inl (hviol z₁ hz₁ h1 hnz₁ (r - 1))⟩
        have hC₁_sub : ∀ z, (z, true) ∈ C₁ → z = p ∨ (z, true) ∈ narrowResolvent ax ls prems := by
          intro z hz
          by_cases hzp : z = p
          · exact Or.inl hzp
          · exact Or.inr (mem_narrowResolvent.2 (Or.inr ⟨(p, false), hp_ls, hz, by
              simp [Std.Sat.Literal.negate, hzp]⟩))
        have hC₂_sub : ∀ z, (z, true) ∈ C₂ → z = q ∨ (z, true) ∈ narrowResolvent ax ls prems := by
          intro z hz
          by_cases hzq : z = q
          · exact Or.inl hzq
          · exact Or.inr (mem_narrowResolvent.2 (Or.inr ⟨(q, false), hq_ls, hz, by
              simp [Std.Sat.Literal.negate, hzq]⟩))
        -- Split on whether `C₁` and/or `C₂` are color clauses!
        by_cases hcol1 : IsColorClause G H C₁
        · by_cases hcol2 : IsColorClause G H C₂
          · -- BOTH `C₁` and `C₂` are color clauses!
            have hr1 : 1 ≤ r := by
              have h1 := (dprems (p, false) hp_ls).size_pos
              have h2 := (dprems (q, false) hq_ls).size_pos
              by_contra h0
              have hr0 : r = 0 := by omega
              subst hr0; rw [zero_add, pow_one] at hsz; omega
            let B₂ : Clause (V × W) := C₂.filter (· ≠ (q, true))
            let B₁ : Clause (V × W) := C₁.filter (· ≠ (p, true))
            have hB₂_sub : ∀ l ∈ B₂, l ∈ narrowResolvent ax ls prems := fun l hl ↦ by
              rw [List.mem_filter, decide_eq_true_eq] at hl
              exact mem_narrowResolvent.2 (Or.inr ⟨(q, false), hq_ls, hl.1, by
                simpa [Std.Sat.Literal.negate] using hl.2⟩)
            have hB₁_sub : ∀ l ∈ B₁, l ∈ narrowResolvent ax ls prems := fun l hl ↦ by
              rw [List.mem_filter, decide_eq_true_eq] at hl
              exact mem_narrowResolvent.2 (Or.inr ⟨(p, false), hp_ls, hl.1, by
                simpa [Std.Sat.Literal.negate] using hl.2⟩)
            -- Check if `B₂.width ≤ k - 1`, else `B₁.width ≤ 1` and every `z ∈ B₁` is incompatible
            -- with `q`!
            by_cases hB₂_small : B₂.width ≤ k - 1
            · -- Query `C₁` first; if Delayer sets `p ↦ true`, shrink to `≤ B₂.width + 1 ≤ k`
              -- vars contradicting `C₂`, then query `C₂`!
              refine hquery_color p (fun _ h ↦ h) C₁ C₂ hcol1 hC₁_sub fun hnp ↦ ?_
              have hsubU : SubAssign σ' (Function.update σ' p (some true)) := by
                intro z b hz
                by_cases hzp : z = p
                · subst hzp; cases b with | false => exact absurd hz hnp | true => simp
                · rw [Function.update_of_ne hzp]; exact hz
              -- Shrink `σ'` to contradict `B₂`, then add `p ↦ true`!
              have hconB₂ : Contradicts G H σ' B₂ :=
                ⟨fun z hz ↦ hcon'.1 z (hB₂_sub _ hz), fun z hz ↦ hcon'.2 z (hB₂_sub _ hz)⟩
              obtain ⟨τ, hsubτ, hcardτ, hconτ⟩ := hconB₂.exists_small_subAssign
              let τ' := Function.update τ p (some true)
              have hsubτ' : SubAssign τ' (Function.update σ' p (some true)) := by
                intro z b hz
                by_cases hzp : z = p
                · subst hzp
                  simpa only [τ', Function.update_self, Option.some.injEq, Bool.true_eq] using hz
                · simp only [τ', Function.update_of_ne hzp] at hz ⊢
                  exact hsubτ z b hz
              have hdomτ' : (assignDom τ').card ≤ k := by
                have hsubD : assignDom τ' ⊆ insert p (assignDom τ) := by
                  intro z hz
                  rw [mem_assignDom] at hz
                  by_cases hzp : z = p
                  · exact hzp ▸ Finset.mem_insert_self _ _
                  · simp only [τ', Function.update_of_ne hzp] at hz
                    exact Finset.mem_insert_of_mem (mem_assignDom.2 hz)
                calc (assignDom τ').card
                    ≤ (insert p (assignDom τ)).card := Finset.card_le_card hsubD
                  _ ≤ (assignDom τ).card + 1 := Finset.card_insert_le _ _
                  _ ≤ B₂.width + 1 := Nat.add_le_add_right hcardτ 1
                  _ ≤ k := by omega
              have hconC₂' : Contradicts G H τ' C₂ := by
                refine ⟨fun z hz ↦ absurd (isColorClause_pos hcol2 hz) Bool.false_ne_true,
                  fun z hz ↦ ?_⟩
                by_cases hzq : z = q
                · subst hzq; exact Or.inr ⟨p, by simp [τ'], hincPQ.symm⟩
                · have hzB : (z, true) ∈ B₂ := List.mem_filter.2 ⟨hz, by simp [hzq]⟩
                  by_cases hzp : z = p
                  · subst z
                    have hnot0 : τ p ≠ some false := fun h0 ↦ hnp (hsubτ p false h0)
                    obtain ⟨w, hw, hi⟩ := (hconτ.2 p hzB).resolve_left hnot0
                    have hwp : w ≠ p := fun heq ↦ PairIncompatible.irrefl G H p (heq ▸ hi)
                    exact Or.inr ⟨w, by simpa [τ', Function.update_of_ne hwp] using hw, hi⟩
                  · rcases hconτ.2 z hzB with h0 | ⟨w, hw, hi⟩
                    · exact Or.inl (by simpa [τ', Function.update_of_ne hzp] using h0)
                    · by_cases hwp : w = p
                      · subst w; exact Or.inr ⟨p, by simp [τ'], hi⟩
                      · exact Or.inr ⟨w, by simpa [τ', Function.update_of_ne hwp] using hw, hi⟩
              -- Now query `C₂` from `τ'`!
              have hviol₂ : ∀ z, (z, true) ∈ C₂ → τ' z ≠ some false →
                  ProverWins G H (k + 1) (r - 1) (Function.update τ' z (some true)) := by
                intro z hz hnz
                obtain ⟨w, hw, hi⟩ := (hconC₂'.2 z hz).resolve_left hnz
                have hwz : w ≠ z := fun heq ↦ PairIncompatible.irrefl G H z (heq ▸ hi)
                refine ProverWins.win [(z, false), (w, false)]
                  ((mem_isoCNF_iff G H).2 (Or.inr ⟨z, w, hi, rfl⟩)) ?_
                intro l hl
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl
                · simp
                · simp [Function.update_of_ne hwz, hw]
              exact ProverWins.narrowMove_of_or hsubτ' (by omega) C₂ hcol2
                (fun z hz hnz ↦ (hviol₂ z hz hnz).mono_points (by omega))
                (fun z₁ z₂ hz₁ _ _ hnz₁ _ ↦ ⟨r - 1, by omega, Or.inl (hviol₂ z₁ hz₁ hnz₁)⟩)
            · -- `B₂.width ≥ k`, hence `B₂.width = k` (since `B₂ ⊆ narrowResolvent` of width `≤ k`)!
              -- Thus `B₁.toFinset ⊆ B₂.toFinset`!
              have hB₂_eq_k : B₂.width = k := by
                have hle : B₂.width ≤ k := (Clause.width_le_width hB₂_sub).trans hcw
                omega
              have hB₁_sub_B₂ : B₁.toFinset ⊆ B₂.toFinset := by
                have hle : (B₁.toFinset ∪ B₂.toFinset).card ≤ k := by
                  have hsubU :
                      B₁.toFinset ∪ B₂.toFinset ⊆ (narrowResolvent ax ls prems).toFinset := by
                    intro l hl
                    simp only [Finset.mem_union, List.mem_toFinset] at hl ⊢
                    exact hl.elim (hB₁_sub l) (hB₂_sub l)
                  exact (Finset.card_le_card hsubU).trans hcw
                have hEq : B₂.toFinset = B₁.toFinset ∪ B₂.toFinset :=
                  Finset.eq_of_subset_of_card_le Finset.subset_union_right
                    (by rw [← Clause.width, hB₂_eq_k]; exact hle)
                rw [hEq]; exact Finset.subset_union_left
              -- Case `C₁ = C₂`: then `q ∈ C₁`, `p ∈ C₂`, so `p` and `q` share row or col!
              -- Even better: if `B₁.width ≤ k - 1`, query `C₂` first and then `C₁`!
              by_cases hB₁_small : B₁.width ≤ k - 1
              · refine hquery_color q (fun _ h ↦ h) C₂ C₁ hcol2 hC₂_sub fun hnq ↦ ?_
                have hconB₁ : Contradicts G H σ' B₁ :=
                  ⟨fun z hz ↦ hcon'.1 z (hB₁_sub _ hz), fun z hz ↦ hcon'.2 z (hB₁_sub _ hz)⟩
                obtain ⟨τ, hsubτ, hcardτ, hconτ⟩ := hconB₁.exists_small_subAssign
                let τ' := Function.update τ q (some true)
                have hsubτ' : SubAssign τ' (Function.update σ' q (some true)) := by
                  intro z b hz
                  by_cases hzq : z = q
                  · subst hzq
                    simpa only [τ', Function.update_self, Option.some.injEq, Bool.true_eq] using hz
                  · simp only [τ', Function.update_of_ne hzq] at hz ⊢; exact hsubτ z b hz
                have hdomτ' : (assignDom τ').card ≤ k := by
                  have hsubD : assignDom τ' ⊆ insert q (assignDom τ) := by
                    intro z hz; rw [mem_assignDom] at hz
                    by_cases hzq : z = q
                    · exact hzq ▸ Finset.mem_insert_self _ _
                    · simp only [τ', Function.update_of_ne hzq] at hz
                      exact Finset.mem_insert_of_mem (mem_assignDom.2 hz)
                  calc (assignDom τ').card ≤ (insert q (assignDom τ)).card :=
                    Finset.card_le_card hsubD
                    _ ≤ (assignDom τ).card + 1 := Finset.card_insert_le _ _
                    _ ≤ B₁.width + 1 := Nat.add_le_add_right hcardτ 1
                    _ ≤ k := by omega
                have hconC₁' : Contradicts G H τ' C₁ := by
                  refine ⟨fun z hz ↦ absurd (isColorClause_pos hcol1 hz) Bool.false_ne_true,
                    fun z hz ↦ ?_⟩
                  by_cases hzp : z = p
                  · subst hzp; exact Or.inr ⟨q, by simp [τ'], hincPQ⟩
                  · have hzB : (z, true) ∈ B₁ := List.mem_filter.2 ⟨hz, by simp [hzp]⟩
                    by_cases hzq : z = q
                    · subst z
                      have hnot0 : τ q ≠ some false := fun h0 ↦ hnq (hsubτ q false h0)
                      obtain ⟨w, hw, hi⟩ := (hconτ.2 q hzB).resolve_left hnot0
                      have hwq : w ≠ q := fun heq ↦ PairIncompatible.irrefl G H q (heq ▸ hi)
                      exact Or.inr ⟨w, by simpa [τ', Function.update_of_ne hwq] using hw, hi⟩
                    · rcases hconτ.2 z hzB with h0 | ⟨w, hw, hi⟩
                      · exact Or.inl (by simpa [τ', Function.update_of_ne hzq] using h0)
                      · by_cases hwq : w = q
                        · subst w; exact Or.inr ⟨q, by simp [τ'], hi⟩
                        · exact Or.inr ⟨w, by simpa [τ', Function.update_of_ne hwq] using hw, hi⟩
                have hviol₁ : ∀ z, (z, true) ∈ C₁ → τ' z ≠ some false →
                    ProverWins G H (k + 1) (r - 1) (Function.update τ' z (some true)) := by
                  intro z hz hnz
                  obtain ⟨w, hw, hi⟩ := (hconC₁'.2 z hz).resolve_left hnz
                  have hwz : w ≠ z := fun heq ↦ PairIncompatible.irrefl G H z (heq ▸ hi)
                  refine ProverWins.win [(z, false), (w, false)]
                    ((mem_isoCNF_iff G H).2 (Or.inr ⟨z, w, hi, rfl⟩)) ?_
                  intro l hl
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                  rcases hl with rfl | rfl
                  · simp
                  · simp [Function.update_of_ne hwz, hw]
                exact ProverWins.narrowMove_of_or hsubτ' (by omega) C₁ hcol1
                  (fun z hz hnz ↦ (hviol₁ z hz hnz).mono_points (by omega))
                  (fun z₁ z₂ hz₁ _ _ hnz₁ _ ↦ ⟨r - 1, by omega, Or.inl (hviol₁ z₁ hz₁ hnz₁)⟩)
              · -- BOTH `B₁.width = k` and `B₂.width = k`, and `B₁.toFinset = B₂.toFinset`!
                -- Since `B₁ ⊆ C₁ ∩ C₂`:
                -- If `C₁ ≠ C₂`, `(C₁ ∩ C₂).card ≤ 1`, so `k = B₁.width ≤ 1`, so `k = 1`, `B₂ = {(z,
                -- true)}`!
                -- If `C₁ = C₂`, then `p` and `q` are in the same color clause `C₁ = C₂`, so EVERY
                -- `z ∈ C₁` with `z ≠ p` is incompatible with `p` (bijection clause!), so `{p ↦
                -- true}` ALONE
                -- contradicts ALL of `C₂` (size `1 ≤ k`)!
                -- In fact, in BOTH cases, let's check: does `τ' = {p ↦ true}` (size `1 ≤ k`)
                -- contradict `C₂`?!
                -- Wait: if `C₁ ≠ C₂` and `k = 1`, `B₁ = B₂ = {(z, true)}`, so `z ∈ C₁` and `z ≠ p`!
                -- Since `z, p ∈ C₁` (same color clause!) and `z ≠ p`, `PairIncompatible G H z p`!!
                -- AND `PairIncompatible G H q p`! So `τ' = {p ↦ true}` (size `1 ≤ k`) STILL
                -- contradicts ALL of `C₂`!!
                refine hquery_color p (fun _ h ↦ h) C₁ C₂ hcol1 hC₁_sub fun hnp ↦ ?_
                have hB₁_eq_k : B₁.width = k :=
                  le_antisymm ((Clause.width_le_width hB₁_sub).trans hcw) (by omega)
                have hB₁_eq_B₂ : B₁.toFinset = B₂.toFinset :=
                  Finset.eq_of_subset_of_card_le hB₁_sub_B₂ (by
                    rw [← Clause.width, ← Clause.width, hB₁_eq_k, hB₂_eq_k])
                -- Every `z` with `(z, true) ∈ C₂` is either `q` or in `B₂ = B₁ ⊆ C₁ \ {p}`!
                -- And every `z ≠ p` in the SAME color clause `C₁` as `p` is `PairIncompatible` with
                -- `p`!
                have hp_mem_C₁ : (p, true) ∈ C₁ := by
                  simpa [Std.Sat.Literal.negate] using hneg (p, false) hp_ls
                have hinc_of_C₁ : ∀ z, (z, true) ∈ C₁ → z ≠ p → PairIncompatible G H z p := by
                  intro z hz hzp
                  rcases isColorClause_iff.1 hcol1 with ⟨u, hC₁eq⟩ | ⟨v, hC₁eq⟩
                  · rw [hC₁eq] at hz hp_mem_C₁
                    obtain ⟨w₁, _, hw₁⟩ := (mem_rowColorClause G H u).1 hz
                    obtain ⟨w₂, _, hw₂⟩ := (mem_rowColorClause G H u).1 hp_mem_C₁
                    simp only [Prod.mk.injEq] at hw₁ hw₂
                    have h1 : z.1 = p.1 := by
                      rw [congrArg Prod.fst hw₁.1, congrArg Prod.fst hw₂.1]
                    have h2 : z.2 ≠ p.2 := fun h ↦ hzp (Prod.ext h1 h)
                    exact pairIncompatible_iff.2 (Or.inl ⟨h1, h2⟩)
                  · rw [hC₁eq] at hz hp_mem_C₁
                    obtain ⟨u₁, _, hu₁⟩ := (mem_colColorClause G H v).1 hz
                    obtain ⟨u₂, _, hu₂⟩ := (mem_colColorClause G H v).1 hp_mem_C₁
                    simp only [Prod.mk.injEq] at hu₁ hu₂
                    have h2 : z.2 = p.2 := by
                      rw [congrArg Prod.snd hu₁.1, congrArg Prod.snd hu₂.1]
                    have h1 : z.1 ≠ p.1 := fun h ↦ hzp (Prod.ext h h2)
                    exact pairIncompatible_iff.2 (Or.inr (Or.inl ⟨h1, h2⟩))
                let τ' : PartialAssign V W := Function.update emptyAssign p (some true)
                have hsubτ' : SubAssign τ' (Function.update σ' p (some true)) := by
                  intro z b hz
                  by_cases hzp : z = p
                  · subst hzp
                    simpa only [τ', Function.update_self, Option.some.injEq, Bool.true_eq] using hz
                  · simp [τ', emptyAssign, Function.update_of_ne hzp] at hz
                have hdomτ' : (assignDom τ').card ≤ k := by
                  have hsubD : assignDom τ' ⊆ {p} := by
                    intro z hz; rw [mem_assignDom] at hz
                    by_cases hzp : z = p
                    · simp [hzp]
                    · simp [τ', emptyAssign, Function.update_of_ne hzp] at hz
                  exact (Finset.card_le_card hsubD).trans (by simp [hk])
                have hviol₂ : ∀ z, (z, true) ∈ C₂ → τ' z ≠ some false →
                    ProverWins G H (k + 1) (r - 1) (Function.update τ' z (some true)) := by
                  intro z hz _
                  have hinc : PairIncompatible G H z p := by
                    by_cases hzq : z = q
                    · subst hzq; exact hincPQ.symm
                    · have hzB₂ : (z, true) ∈ B₂.toFinset :=
                        List.mem_toFinset.2 (List.mem_filter.2 ⟨hz, by simp [hzq]⟩)
                      rw [← hB₁_eq_B₂, List.mem_toFinset, List.mem_filter,
                        decide_eq_true_eq] at hzB₂
                      exact hinc_of_C₁ z hzB₂.1 (fun h ↦ hzB₂.2 (by rw [h]))
                  have hzp : p ≠ z := fun heq ↦ PairIncompatible.irrefl G H p (heq ▸ hinc)
                  refine ProverWins.win [(z, false), (p, false)]
                    ((mem_isoCNF_iff G H).2 (Or.inr ⟨z, p, hinc, rfl⟩)) ?_
                  intro l hl
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                  rcases hl with rfl | rfl
                  · simp
                  · simp [Function.update_of_ne hzp, τ']
                exact ProverWins.narrowMove_of_or hsubτ' (by omega) C₂ hcol2
                  (fun z hz hnz ↦ (hviol₂ z hz hnz).mono_points (by omega))
                  (fun z₁ z₂ hz₁ _ _ hnz₁ _ ↦ ⟨r - 1, by omega, Or.inl (hviol₂ z₁ hz₁ hnz₁)⟩)
          · -- `C₁` is a color clause, `C₂` is NOT a color clause: query `C₁`!
            refine hquery_color p (fun _ h ↦ h) C₁ C₂ hcol1 hC₁_sub fun hnp ↦ ?_
            have hsubU : SubAssign σ' (Function.update σ' p (some true)) := by
              intro z b hz
              by_cases hzp : z = p
              · subst hzp; cases b with | false => exact absurd hz hnp | true => simp
              · rw [Function.update_of_ne hzp]; exact hz
            have hsz₂ : (dprems (q, false) hq_ls).size < 2 ^ (r + 1) := by
              have := hsize_le (q, false) hq_ls; omega
            exact ih (q, false) hq_ls (hnw_child _ hq_ls) hcol2
              (hconC₂ _ hsubU (by simp)) hsz₂
        · by_cases hcol2 : IsColorClause G H C₂
          · -- `C₂` is a color clause, `C₁` is NOT a color clause: query `C₂`!
            refine hquery_color q (fun _ h ↦ h) C₂ C₁ hcol2 hC₂_sub fun hnq ↦ ?_
            have hsubU : SubAssign σ' (Function.update σ' q (some true)) := by
              intro z b hz
              by_cases hzq : z = q
              · subst hzq; cases b with | false => exact absurd hz hnq | true => simp
              · rw [Function.update_of_ne hzq]; exact hz
            have hsz₁ : (dprems (p, false) hp_ls).size < 2 ^ (r + 1) := by
              have := hsize_le (p, false) hp_ls; omega
            exact ih (p, false) hp_ls (hnw_child _ hp_ls) hcol1
              (hconC₁_from_q _ hsubU (by simp)) hsz₁
          · -- Neither `C₁` nor `C₂` is a color clause: resolve on `p`!
            cases hp : σ' p with
            | some b =>
              cases b with
              | false =>
                have hsz₁ : (dprems (p, false) hp_ls).size < 2 ^ (r + 1) := by
                  have := hsize_le (p, false) hp_ls; omega
                exact ih (p, false) hp_ls (hnw_child _ hp_ls) hcol1
                  (hconC₁ σ hsub' (hsub' p false hp)) hsz₁
              | true =>
                have hsz₂ : (dprems (q, false) hq_ls).size < 2 ^ (r + 1) := by
                  have := hsize_le (q, false) hq_ls; omega
                exact ih (q, false) hq_ls (hnw_child _ hq_ls) hcol2
                  (hconC₂ σ hsub' (hsub' p true hp)) hsz₂
            | none =>
              have hsubF : SubAssign σ' (Function.update σ' p (some false)) := by
                intro z b hz
                have hzp : z ≠ p := fun heq ↦ by rw [heq, hp] at hz; simp at hz
                rw [Function.update_of_ne hzp]; exact hz
              have hsubT : SubAssign σ' (Function.update σ' p (some true)) := by
                intro z b hz
                have hzp : z ≠ p := fun heq ↦ by rw [heq, hp] at hz; simp at hz
                rw [Function.update_of_ne hzp]; exact hz
              have hcomm : ∀ b : Bool, ProverWins G H (k +
                1) r (Function.update σ' p (some b)) := by
                intro b
                cases b with
                | false =>
                  have hsz₁ : (dprems (p, false) hp_ls).size < 2 ^ (r + 1) := by
                    have := hsize_le (p, false) hp_ls; omega
                  exact ih (p, false) hp_ls (hnw_child _ hp_ls) hcol1
                    (hconC₁ _ hsubF (by simp)) hsz₁
                | true =>
                  have hsz₂ : (dprems (q, false) hq_ls).size < 2 ^ (r + 1) := by
                    have := hsize_le (q, false) hq_ls; omega
                  exact ih (q, false) hq_ls (hnw_child _ hq_ls) hcol2
                    (hconC₂ _ hsubT (by simp)) hsz₂
              have hsum_lt := hsize_add_lt (p, false) (q, false) hp_ls hq_ls
                (fun h ↦ hpq (congrArg Prod.fst h))
              obtain ⟨r', hr', hbr⟩ := exists_pred_and_lt_pow
                (dprems (p, false) hp_ls).size_pos (dprems (q, false) hq_ls).size_pos
                (by omega) hsum_lt
              refine ProverWins.resMove_of_exists hsub' (by omega) p hp hcomm ⟨r', hr', ?_⟩
              rcases hbr with h1 | h2
              · exact ⟨false, ih (p, false) hp_ls (hnw_child _ hp_ls) hcol1
                  (hconC₁ _ hsubF (by simp)) h1⟩
              · exact ⟨true, ih (q, false) hq_ls (hnw_child _ hq_ls) hcol2
                  (hconC₂ _ hsubT (by simp)) h2⟩

/-- **Lemma 1 (`lem: game`, sharpened to `⌊log₂ |π|⌋`)** (`arXiv:2407.17947`, Section 3 &
Appendix A): for `k ≥ 1`, colored graphs `G, H`, and any `k`-narrow tree-like refutation `π` of
`ISO(G, H)`, Prover has a `⌊log₂ |π|⌋`-point strategy in the `(k + 1)`-narrow Prover–Delayer
game on `G, H`. -/
theorem proverWins_log_of_narrowDerivation {G : ColoredGraph V} {H : ColoredGraph W} {k : ℕ}
    (hk : 1 ≤ k) (π : NarrowDerivation (isoCNF G H) []) (hnw : π.narrowWidth ≤ k) :
    ProverWins G H (k + 1) (Nat.log 2 π.size) emptyAssign := by
  by_cases hcol : IsColorClause G H []
  · exact ProverWins.win [] ((mem_isoCNF_iff G H).2 (Or.inl hcol)) (Clause.falsifiedBy_nil _)
  · have hcon : Contradicts G H emptyAssign [] :=
      ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
    have hlt : π.size < 2 ^ (Nat.log 2 π.size + 1) :=
      Nat.lt_pow_succ_log_self (by decide) π.size
    exact proverWins_of_contradicts_derivation hk π hnw hcol hcon hlt

/-- **Lemma 1 (`lem: game`, literal `⌈log₂ |π|⌉` statement)** (`arXiv:2407.17947`, Section 3):
every `k`-narrow tree-like refutation `π` of `ISO(G, H)` yields a `⌈log₂ |π|⌉`-point Prover
strategy in the `(k + 1)`-narrow Prover–Delayer game. -/
theorem proverWins_of_narrowDerivation {G : ColoredGraph V} {H : ColoredGraph W} {k : ℕ}
    (hk : 1 ≤ k) (π : NarrowDerivation (isoCNF G H) []) (hnw : π.narrowWidth ≤ k) :
    ProverWins G H (k + 1) (Nat.clog 2 π.size) emptyAssign :=
  (proverWins_log_of_narrowDerivation hk π hnw).mono_points (Nat.log_le_clog 2 π.size)

/-- Size lower bound from a Delayer strategy in the `(k + 1)`-narrow Prover–Delayer game:
if Delayer has an `r`-point strategy from `∅`, every `k`-narrow tree-like refutation of `ISO(G, H)`
has size at least `2 ^ r`. -/
theorem pow_le_size_of_delayerHasStrategy {G : ColoredGraph V} {H : ColoredGraph W} {k r : ℕ}
    (hk : 1 ≤ k) (hdel : DelayerHasStrategy G H (k + 1) r emptyAssign)
    (π : NarrowDerivation (isoCNF G H) []) (hnw : π.narrowWidth ≤ k) :
    2 ^ r ≤ π.size := by
  have hpw := proverWins_log_of_narrowDerivation hk π hnw
  have hrle : r ≤ Nat.log 2 π.size := by
    by_contra hlt
    exact hdel (Nat.log 2 π.size) (by omega) hpw
  calc 2 ^ r ≤ 2 ^ (Nat.log 2 π.size) := Nat.pow_le_pow_right (by decide) hrle
    _ ≤ π.size := Nat.pow_log_le_self 2 (Nat.ne_of_gt π.size_pos)

end Game

end ProverDelayer

end Papers.arxiv_2407_17947
