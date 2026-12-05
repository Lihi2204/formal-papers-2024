module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuldeep S. Meel, Alexis de Colnet, "An
   FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs",
   arXiv:2406.16515, https://arxiv.org/abs/2406.16515. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16515.DerivationPath
public import Papers.arxiv_2406_16515.PMFUtils
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Random Process Framework (Section 5 and Appendix A.2)

Formalizes Section 5 (`section:random_process`) and Appendix A.2 (`main.tex:431-513, 1070-1178`)
of Kuldeep S. Meel and Alexis de Colnet, *An FPRAS for Model Counting for Non-Deterministic
Read-Once Branching Programs* (`arXiv:2406.16515`).

## Main definitions

* `Papers.arxiv_2406_16515.NormalNFBDD.unionOp`: first-child deduplicating union
  `Union(q, S₁, …, S_k)` (Algorithm 3, `main.tex:306-315`).
* `Papers.arxiv_2406_16515.NormalNFBDD.ValidTableUpTo`, `NormalNFBDD.ValidTable`: rational
  probability-estimate tables `h : Fin B.numNodes → ℚ`.
* `Papers.arxiv_2406_16515.NormalNFBDD.rpLayer`, `NormalNFBDD.rpOrHat`: layer-by-layer random
  process distributions simulating `𝔖_{h,t}(q)` and `𝔖̂_h(q)`.

## Main results

* `Papers.arxiv_2406_16515.NormalNFBDD.prob_mem_rpLayer` and `NormalNFBDD.prob_mem_rpOrHat`:
  **Lemma 5** (`lemma:proba_first_order`, `main.tex:497-501`).
* `Papers.arxiv_2406_16515.NormalNFBDD.prob_mem_both_rpLayer_le`,
  `NormalNFBDD.prob_mem_both_rpOrHat_le`, `NormalNFBDD.prob_mem_cond_rpLayer_le`, and
  `NormalNFBDD.prob_mem_cond_rpOrHat_le`: **Lemma 6** (`lemma:proba_second_order`,
  `main.tex:503-512`, via Appendix A.2 `main.tex:1104-1178`).
-/

public section

namespace Papers.arxiv_2406_16515

open Finset
open scoped unitInterval ENNReal

namespace NormalNFBDD

variable {n : ℕ}

private theorem ite_eq_ite_mul {P : Prop} [Decidable P] (a : ℝ) :
    (if P then a else 0) = (if P then (1 : ℝ) else 0) * a := by
  by_cases h : P <;> simp [h]

private theorem ite_mul_ite_eq {P Q : Prop} [Decidable P] [Decidable Q] (a b : ℝ) :
    (if P then a else 0) * (if Q then b else 0) = if P ∧ Q then a * b else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem ite_mul_ite_and {P Q : Prop} [Decidable P] [Decidable Q] (a b : ℝ) :
    (if P then a else 0) * (if Q then b else 0) =
      (if P ∧ Q then (1 : ℝ) else 0) * (a * b) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-! ### `NormalNFBDD` random process definitions -/

/-- A sample-set assignment mapping every node of `B` to a finite set of partial assignments. -/
abbrev SampleState (B : NormalNFBDD n) : Type :=
  Fin B.numNodes → Finset (PartialAssign n)

/-- First-child deduplicating union `Union(q, S₁, …, S_k)` (Algorithm 3, `main.tex:306-315`):
retains `α ∈ S_i` iff `α ∉ mod(q_j)` for every earlier child `j < i`. -/
@[expose]
def unionOp (B : NormalNFBDD n) (cs : List (Fin B.numNodes))
    (childSets : Fin cs.length → Finset (PartialAssign n)) : Finset (PartialAssign n) :=
  Finset.univ.biUnion fun i : Fin cs.length =>
    (childSets i).filter fun α =>
      ∀ j : Fin cs.length, j.val < i.val → α ∉ B.mods (cs[j.val]'j.isLt)

/-- If every `childSets i ⊆ mod(cs[i])`, then `unionOp cs childSets ⊆ mod(q)`. -/
theorem unionOp_subset_mods (B : NormalNFBDD n) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) (childSets : Fin cs.length → Finset (PartialAssign n))
    (hsub : ∀ i : Fin cs.length, childSets i ⊆ B.mods (cs[i.val]'i.isLt)) :
    B.unionOp cs childSets ⊆ B.mods q := by
  intro α hα
  rw [unionOp, Finset.mem_biUnion] at hα
  obtain ⟨i, -, hi⟩ := hα
  rw [Finset.mem_filter] at hi
  exact B.mods_subset_of_orNode hk (List.getElem_mem i.isLt) (hsub i hi.1)

/-- For `α ∈ mod(q)` at a `∨`-node `q = ⋁ cs`, `α ∈ unionOp cs childSets` iff `α` belongs to the
sample set of its first matching child `cs[firstChildIdx cs α]`. -/
theorem mem_unionOp_iff_firstChild (B : NormalNFBDD n) {q : Fin B.numNodes}
    {cs : List (Fin B.numNodes)} (hk : B.kind q = .orNode cs)
    (childSets : Fin cs.length → Finset (PartialAssign n))
    (hsub : ∀ i : Fin cs.length, childSets i ⊆ B.mods (cs[i.val]'i.isLt))
    {α : PartialAssign n} (hα : α ∈ B.mods q) :
    have hlt : B.firstChildIdx cs α < cs.length :=
      (B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)).choose
    α ∈ B.unionOp cs childSets ↔ α ∈ childSets ⟨B.firstChildIdx cs α, hlt⟩ := by
  have hspec := B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)
  have hlt : B.firstChildIdx cs α < cs.length := hspec.choose
  obtain ⟨hmod_idx, hmin_idx⟩ := hspec.choose_spec
  dsimp only
  rw [unionOp, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, -, hi⟩
    rw [Finset.mem_filter] at hi
    have hmod_i : α ∈ B.mods (cs[i.val]'i.isLt) := hsub i hi.1
    have hi_eq : i.val = B.firstChildIdx cs α := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt' | hgt'
      · exact hmin_idx i.val hlt' hmod_i
      · exact hi.2 ⟨B.firstChildIdx cs α, hlt⟩ hgt' hmod_idx
    have hiFin : i = ⟨B.firstChildIdx cs α, hlt⟩ := Fin.ext hi_eq
    rw [← hiFin]
    exact hi.1
  · intro hmem
    refine ⟨⟨B.firstChildIdx cs α, hlt⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hmem, ?_⟩⟩
    intro j hj
    exact hmin_idx j.val hj

/-- Decision-node rational probability update `(1/h(q₁) + 1/h(q₀))⁻¹` (Algorithm 1,
`main.tex:286`), handling `0`-sink children (`p(0-sink) = ∞`, so `1/∞ = 0`). -/
@[expose]
def decProb (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (q1 q0 : Fin B.numNodes) : ℚ :=
  if q1 = B.zeroSink then h q0
  else if q0 = B.zeroSink then h q1
  else (1 / h q1 + 1 / h q0)⁻¹

/-- `decProb` depends only on `h q1` and `h q0`. -/
theorem decProb_congr (B : NormalNFBDD n) {h₁ h₂ : Fin B.numNodes → ℚ} {q1 q0 : Fin B.numNodes}
    (h1 : h₁ q1 = h₂ q1) (h0 : h₁ q0 = h₂ q0) :
    B.decProb h₁ q1 q0 = B.decProb h₂ q1 q0 := by
  simp [decProb, h1, h0]

/-- `decProb` when the `1`-child is `zeroSink`. -/
theorem decProb_eq_right_of_zeroSink (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    {q1 q0 : Fin B.numNodes} (h1 : q1 = B.zeroSink) :
    B.decProb h q1 q0 = h q0 := by
  simp [decProb, h1]

/-- `decProb` when the `1`-child is not `zeroSink` and the `0`-child is `zeroSink`. -/
theorem decProb_eq_left_of_zeroSink (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    {q1 q0 : Fin B.numNodes} (h1 : q1 ≠ B.zeroSink) (h0 : q0 = B.zeroSink) :
    B.decProb h q1 q0 = h q1 := by
  simp [decProb, h1, h0]

/-- `decProb` when neither child is `zeroSink`. -/
theorem decProb_of_ne_zeroSink (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    {q1 q0 : Fin B.numNodes} (h1 : q1 ≠ B.zeroSink) (h0 : q0 ≠ B.zeroSink) :
    B.decProb h q1 q0 = (1 / h q1 + 1 / h q0)⁻¹ := by
  simp [decProb, h1, h0]

/-- Positivity and child upper bounds for `decProb`. -/
theorem decProb_bounds (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} {q1 q0 : Fin B.numNodes}
    (hne : ¬(q1 = B.zeroSink ∧ q0 = B.zeroSink))
    (h1 : q1 ≠ B.zeroSink → 0 < h q1 ∧ h q1 ≤ 1)
    (h0 : q0 ≠ B.zeroSink → 0 < h q0 ∧ h q0 ≤ 1) :
    0 < B.decProb h q1 q0 ∧ B.decProb h q1 q0 ≤ 1 ∧
    (q1 ≠ B.zeroSink → B.decProb h q1 q0 ≤ h q1) ∧
    (q0 ≠ B.zeroSink → B.decProb h q1 q0 ≤ h q0) := by
  unfold decProb
  split_ifs with hz1 hz0
  · have h0' := h0 (fun h => hne ⟨hz1, h⟩)
    exact ⟨h0'.1, h0'.2, fun h => absurd hz1 h, fun _ => le_rfl⟩
  · have h1' := h1 hz1
    exact ⟨h1'.1, h1'.2, fun _ => le_rfl, fun h => absurd hz0 h⟩
  · obtain ⟨h1p, h1l⟩ := h1 hz1
    obtain ⟨h0p, h0l⟩ := h0 hz0
    have hsum_pos : 0 < 1 / h q1 + 1 / h q0 := by positivity
    have hle1 : (1 / h q1 + 1 / h q0)⁻¹ ≤ h q1 := by
      rw [inv_le_comm₀ hsum_pos h1p]
      have : (h q1)⁻¹ = 1 / h q1 := by rw [one_div]
      rw [this]
      linarith [show (0 : ℚ) < 1 / h q0 by positivity]
    have hle0 : (1 / h q1 + 1 / h q0)⁻¹ ≤ h q0 := by
      rw [inv_le_comm₀ hsum_pos h0p]
      have : (h q0)⁻¹ = 1 / h q0 := by rw [one_div]
      rw [this]
      linarith [show (0 : ℚ) < 1 / h q1 by positivity]
    exact ⟨inv_pos.mpr hsum_pos, hle1.trans h1l, fun _ => hle1, fun _ => hle0⟩

/-- Minimum child probability `ρ = min(h(q₁), …, h(q_k))` for a `∨`-node (Algorithm 4,
`main.tex:319`). -/
@[expose]
def minChildProb (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) : List (Fin B.numNodes) → ℚ
  | [] => 1
  | c :: rest => rest.foldl (fun acc u => min acc (h u)) (h c)

private theorem foldl_min_le_init {α : Type*} (f : α → ℚ) (l : List α) (a : ℚ) :
    l.foldl (fun acc u => min acc (f u)) a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x t ih => exact (ih _).trans (min_le_left _ _)

private theorem foldl_min_le_mem {α : Type*} (f : α → ℚ) (l : List α) (a : ℚ)
    {x : α} (hx : x ∈ l) : l.foldl (fun acc u => min acc (f u)) a ≤ f x := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y t ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (foldl_min_le_init f t _).trans (min_le_right _ _)
    · exact ih _ hx

private theorem le_foldl_min {α : Type*} (f : α → ℚ) (l : List α) {a b : ℚ}
    (ha : b ≤ a) (hl : ∀ x ∈ l, b ≤ f x) :
    b ≤ l.foldl (fun acc u => min acc (f u)) a := by
  induction l generalizing a with
  | nil => exact ha
  | cons y t ih =>
    exact ih (le_min ha (hl y List.mem_cons_self)) fun x hx => hl x (List.mem_cons_of_mem y hx)

/-- `minChildProb h cs ≤ h c` for every child `c ∈ cs`. -/
theorem minChildProb_le (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    {cs : List (Fin B.numNodes)} {c : Fin B.numNodes} (hc : c ∈ cs) :
    B.minChildProb h cs ≤ h c := by
  cases cs with
  | nil => simp at hc
  | cons a rest =>
    rcases List.mem_cons.mp hc with rfl | hc
    · exact foldl_min_le_init h rest (h c)
    · exact foldl_min_le_mem h rest (h a) hc

/-- Lower bound characterization of `minChildProb`. -/
theorem le_minChildProb (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    {cs : List (Fin B.numNodes)} (hne : cs ≠ []) {b : ℚ} (hb : ∀ c ∈ cs, b ≤ h c) :
    b ≤ B.minChildProb h cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    exact le_foldl_min h rest (hb a List.mem_cons_self)
      fun c hc => hb c (List.mem_cons_of_mem a hc)

private theorem exists_mem_foldl_min {α : Type*} (f : α → ℚ) (l : List α) (a : ℚ) :
    l.foldl (fun acc u => min acc (f u)) a = a ∨
      ∃ x ∈ l, l.foldl (fun acc u => min acc (f u)) a = f x := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons y t ih =>
    rcases ih (min a (f y)) with h | ⟨x, hx, h⟩
    · rcases min_choice a (f y) with hm | hm
      · exact Or.inl (h.trans hm)
      · exact Or.inr ⟨y, List.mem_cons_self, h.trans hm⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem y hx, h⟩

/-- Every nonempty child list achieves `minChildProb` at some child. -/
theorem exists_mem_minChildProb (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    {cs : List (Fin B.numNodes)} (hne : cs ≠ []) :
    ∃ c ∈ cs, B.minChildProb h cs = h c := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons a rest =>
    rcases exists_mem_foldl_min h rest (h a) with hEq | ⟨c, hc, hEq⟩
    · exact ⟨a, List.mem_cons_self, hEq⟩
    · exact ⟨c, List.mem_cons_of_mem a hc, hEq⟩

/-- `0 < minChildProb h cs` whenever all children have positive `h`. -/
theorem minChildProb_pos (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    {cs : List (Fin B.numNodes)} (hne : cs ≠ []) (hpos : ∀ c ∈ cs, 0 < h c) :
    0 < B.minChildProb h cs := by
  obtain ⟨c, hc, hEq⟩ := B.exists_mem_minChildProb h hne
  exact hEq ▸ hpos c hc

/-- `minChildProb h cs ≤ 1` whenever `cs` is nonempty and all children have `h c ≤ 1`. -/
theorem minChildProb_le_one (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    {cs : List (Fin B.numNodes)} (hne : cs ≠ []) (hle : ∀ c ∈ cs, h c ≤ 1) :
    B.minChildProb h cs ≤ 1 := by
  obtain ⟨c, hc, hEq⟩ := B.exists_mem_minChildProb h hne
  exact hEq ▸ hle c hc

/-- `minChildProb` depends only on `h` restricted to elements of `cs`. -/
theorem minChildProb_congr (B : NormalNFBDD n) {h₁ h₂ : Fin B.numNodes → ℚ}
    {cs : List (Fin B.numNodes)} (heq : ∀ c ∈ cs, h₁ c = h₂ c) :
    B.minChildProb h₁ cs = B.minChildProb h₂ cs := by
  by_cases hne : cs = []
  · subst hne; rfl
  · exact le_antisymm
      (B.le_minChildProb h₂ hne fun c hc => heq c hc ▸ B.minChildProb_le h₁ hc)
      (B.le_minChildProb h₁ hne fun c hc => (heq c hc).symm ▸ B.minChildProb_le h₂ hc)

/-- A rational probability-estimate table `h` is valid up to layer `L` if:
* `h(1-sink) = 1`;
* `0 < h(q) ≤ 1` for every non-`0`-sink node `q` with `layer(q) ≤ L`;
* `h(q) = decProb h q₁ q₀` on decision nodes in layers `≤ L`;
* `h(q) ≤ minChildProb h cs` on `∨`-nodes in layers `≤ L`. -/
@[expose]
def ValidTableUpTo (B : NormalNFBDD n) (L : ℕ) (h : Fin B.numNodes → ℚ) : Prop :=
  h B.oneSink = 1 ∧
  (∀ q, q ≠ B.zeroSink → B.layer q ≤ L → 0 < h q ∧ h q ≤ 1) ∧
  (∀ q x q1 q0, B.layer q ≤ L → B.kind q = .decision x q1 q0 → h q = B.decProb h q1 q0) ∧
  (∀ q cs, B.layer q ≤ L → B.kind q = .orNode cs → h q ≤ B.minChildProb h cs)

/-- Full validity of a rational table `h` across all nodes of `B`. -/
@[expose]
def ValidTable (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) : Prop :=
  h B.oneSink = 1 ∧
  (∀ q, q ≠ B.zeroSink → 0 < h q ∧ h q ≤ 1) ∧
  (∀ q x q1 q0, B.kind q = .decision x q1 q0 → h q = B.decProb h q1 q0) ∧
  (∀ q cs, B.kind q = .orNode cs → h q ≤ B.minChildProb h cs)

/-- Monotonicity of `ValidTableUpTo` in the layer bound. -/
theorem ValidTableUpTo.mono {B : NormalNFBDD n} {L₁ L₂ : ℕ} {h : Fin B.numNodes → ℚ}
    (hV : B.ValidTableUpTo L₂ h) (hle : L₁ ≤ L₂) : B.ValidTableUpTo L₁ h :=
  ⟨hV.1,
    fun q hq hl => hV.2.1 q hq (hl.trans hle),
    fun q x q1 q0 hl hk => hV.2.2.1 q x q1 q0 (hl.trans hle) hk,
    fun q cs hl hk => hV.2.2.2 q cs (hl.trans hle) hk⟩

/-- `ValidTable B h` implies `ValidTableUpTo B L h` for every `L`. -/
theorem ValidTable.upTo {B : NormalNFBDD n} {h : Fin B.numNodes → ℚ}
    (hV : B.ValidTable h) (L : ℕ) : B.ValidTableUpTo L h :=
  ⟨hV.1, fun q hq _ => hV.2.1 q hq, fun q x q1 q0 _ hk => hV.2.2.1 q x q1 q0 hk,
    fun q cs _ hk => hV.2.2.2 q cs hk⟩

/-- Positivity of `minChildProb h cs` at a `∨`-node under `ValidTableUpTo`. -/
theorem minChildProb_pos_of_valid (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} {L : ℕ}
    {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hV : B.ValidTableUpTo L h) (hk : B.kind q = .orNode cs) (hl : B.layer q ≤ L + 1) :
    0 < B.minChildProb h cs := by
  obtain ⟨hne, hno0⟩ := B.isZeroReduced.2 q cs hk
  exact B.minChildProb_pos h hne fun u hu =>
    (hV.2.1 u (fun h0 => hno0 (h0 ▸ hu)) (by have := B.layer_child_of_orNode hk hu; omega)).1

/-- At a decision node under `ValidTableUpTo`, `h q ≤ h child` for every non-`0`-sink child. -/
private theorem h_le_child_of_decision (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ}
    {q q1 q0 child : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) (hV : B.ValidTableUpTo (B.layer q) h)
    (hmem : child = q1 ∨ child = q0) (hne0 : child ≠ B.zeroSink) :
    h q ≤ h child := by
  rw [hV.2.2.1 q x q1 q0 le_rfl hk]
  have hbnd := B.decProb_bounds (B.isZeroReduced.1 q x q1 q0 hk)
    (fun hz => hV.2.1 q1 hz (by have := B.layer_child_of_decision hk (Or.inl rfl) hz; omega))
    (fun hz => hV.2.1 q0 hz (by have := B.layer_child_of_decision hk (Or.inr rfl) hz; omega))
  rcases hmem with rfl | rfl
  · exact hbnd.2.2.1 hne0
  · exact hbnd.2.2.2 hne0

/-- Initial deterministic sample state at layer `0`: `1-sink ↦ {α_∅}`, all other nodes `↦ ∅`. -/
@[expose]
def rpInit (B : NormalNFBDD n) : SampleState B :=
  fun q => if q = B.oneSink then {emptyAssign n} else ∅

@[simp]
theorem rpInit_oneSink (B : NormalNFBDD n) : B.rpInit B.oneSink = {emptyAssign n} := by
  simp [rpInit]

/-- `rpInit` is empty on every node other than `oneSink`. -/
theorem rpInit_of_ne_oneSink (B : NormalNFBDD n) {q : Fin B.numNodes} (h : q ≠ B.oneSink) :
    B.rpInit q = ∅ := by
  simp [rpInit, h]

/-- Single decision-node transition
`Reduce(S(q₁), h(q)/h(q₁)) ⊗ {x↦1} ∪ Reduce(S(q₀), h(q)/h(q₀)) ⊗ {x↦0}`
(Section 5.2, `main.tex:454`). -/
@[expose] noncomputable def rpDecNode (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    (st : SampleState B) (q : Fin B.numNodes) : PMF (Finset (PartialAssign n)) :=
  match B.kind q with
  | .decision x q1 q0 =>
    let r1 := reducePMF (st q1) (ratUnitInterval (h q) (h q1))
    let r0 := reducePMF (st q0) (ratUnitInterval (h q) (h q0))
    r1.bind fun s1 => r0.map fun s0 => tensorAssign s1 x true ∪ tensorAssign s0 x false
  | _ => PMF.pure (st q)

/-- Evaluation of `rpDecNode` at a decision node `q = ite(x, q₁, q₀)`. -/
theorem rpDecNode_decision (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (st : SampleState B)
    {q q1 q0 : Fin B.numNodes} {x : Fin n} (hk : B.kind q = .decision x q1 q0) :
    B.rpDecNode h st q =
      (reducePMF (st q1) (ratUnitInterval (h q) (h q1))).bind fun s1 =>
        (reducePMF (st q0) (ratUnitInterval (h q) (h q0))).map fun s0 =>
          tensorAssign s1 x true ∪ tensorAssign s0 x false := by
  simp [rpDecNode, hk]

/-- One odd-layer transition updating all decision nodes in layer `2k + 1` independently. -/
@[expose] noncomputable def rpStepOdd (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ)
    (st : SampleState B) : PMF (SampleState B) :=
  Cslib.Probability.PMF.pi fun q =>
    if B.layer q = 2 * k + 1 then B.rpDecNode h st q else PMF.pure (st q)

/-- Single `∨`-node hat-set transition `Union(q, Reduce(S(q₁), ρ/h(q₁)), …)` simulating `𝔖̂_h(q)`
(Section 5.2, `main.tex:458`). -/
@[expose] noncomputable def rpOrHatNode (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    (st : SampleState B) (q : Fin B.numNodes) : PMF (Finset (PartialAssign n)) :=
  match B.kind q with
  | .orNode cs =>
    let ρ := B.minChildProb h cs
    (Cslib.Probability.PMF.pi fun i : Fin cs.length =>
      reducePMF (st (cs[i.val]'i.isLt)) (ratUnitInterval ρ (h (cs[i.val]'i.isLt)))).map
      (B.unionOp cs)
  | _ => PMF.pure (st q)

/-- Evaluation of `rpOrHatNode` at a `∨`-node `q = ⋁ cs`. -/
theorem rpOrHatNode_orNode (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (st : SampleState B)
    {q : Fin B.numNodes} {cs : List (Fin B.numNodes)} (hk : B.kind q = .orNode cs) :
    B.rpOrHatNode h st q =
      (Cslib.Probability.PMF.pi fun i : Fin cs.length =>
        reducePMF (st (cs[i.val]'i.isLt))
          (ratUnitInterval (B.minChildProb h cs) (h (cs[i.val]'i.isLt)))).map (B.unionOp cs) := by
  simp [rpOrHatNode, hk]

/-- Even-layer hat transition updating all `∨`-nodes in layer `2k + 2` independently to
`𝔖̂_h(q)`. -/
@[expose] noncomputable def rpStepEvenHat (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ)
    (st : SampleState B) : PMF (SampleState B) :=
  Cslib.Probability.PMF.pi fun q =>
    if B.layer q = 2 * k + 2 then B.rpOrHatNode h st q else PMF.pure (st q)

/-- Single `∨`-node final reduction `Reduce(𝔖̂_h(q), h(q)/ρ)` simulating `𝔖_{h,t}(q)`
(Section 5.2, `main.tex:462`). -/
@[expose] noncomputable def rpOrFinalNode (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    (st : SampleState B) (q : Fin B.numNodes) : PMF (Finset (PartialAssign n)) :=
  match B.kind q with
  | .orNode cs =>
    let ρ := B.minChildProb h cs
    reducePMF (st q) (ratUnitInterval (h q) ρ)
  | _ => PMF.pure (st q)

/-- Every sample set in the support of `rpOrFinalNode h st q` is a subset of `st q`. -/
theorem rpOrFinalNode_support_subset (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ)
    (st : SampleState B) (q : Fin B.numNodes) {S : Finset (PartialAssign n)}
    (hS : S ∈ (B.rpOrFinalNode h st q).support) : S ⊆ st q := by
  unfold rpOrFinalNode at hS
  cases hk : B.kind q with
  | orNode cs => simp only [hk] at hS; exact mem_support_reducePMF_subset hS
  | sink0 | sink1 | decision _ _ _ =>
    simp only [hk, PMF.mem_support_pure_iff] at hS; rw [hS]

/-- Even-layer final transition reducing all `∨`-nodes in layer `2k + 2` independently from
`𝔖̂_h(q)` to `𝔖_{h,h(q)}(q)`. -/
@[expose] noncomputable def rpStepEvenFinal (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ)
    (st : SampleState B) : PMF (SampleState B) :=
  Cslib.Probability.PMF.pi fun q =>
    if B.layer q = 2 * k + 2 then B.rpOrFinalNode h st q else PMF.pure (st q)

/-- Layer-by-layer random process distribution `rpLayer B h i` after completing layers `0..i`. -/
@[expose] noncomputable def rpLayer (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) :
    ℕ → PMF (SampleState B)
  | 0 => PMF.pure B.rpInit
  | i + 1 =>
    if i % 2 = 0 then
      (rpLayer B h i).bind (B.rpStepOdd h (i / 2))
    else
      ((rpLayer B h i).bind (B.rpStepEvenHat h (i / 2))).bind (B.rpStepEvenFinal h (i / 2))

/-- Random process hat-state distribution `rpOrHat B h k` at `∨`-layer `2k + 2` before final
reduction (simulating `𝔖̂_h(q)` for `q ∈ L_{2k+2}`). -/
@[expose] noncomputable def rpOrHat (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ) :
    PMF (SampleState B) :=
  (B.rpLayer h (2 * k + 1)).bind (B.rpStepEvenHat h k)

/-- Unfolding `rpLayer` at odd layer `2k + 1`. -/
theorem rpLayer_odd (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ) :
    B.rpLayer h (2 * k + 1) = (B.rpLayer h (2 * k)).bind (B.rpStepOdd h k) := by
  simp [rpLayer]

/-- Unfolding `rpLayer` at even layer `2k + 2`. -/
theorem rpLayer_even (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ) :
    B.rpLayer h (2 * k + 2) = (B.rpOrHat h k).bind (B.rpStepEvenFinal h k) := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [rpLayer, rpOrHat, hdiv]

/-! ### Support and congruence invariants -/

/-- Support preservation under `rpStepOdd`. -/
theorem rpStepOdd_support_subset (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ)
    {st st' : SampleState B} (hsub : ∀ q, st q ⊆ B.mods q)
    (hmem : st' ∈ (B.rpStepOdd h k st).support) : ∀ q, st' q ⊆ B.mods q := by
  intro q
  have hq := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hmem q
  split_ifs at hq with hl
  · unfold rpDecNode at hq
    cases hk : B.kind q with
    | decision x q1 q0 =>
      simp only [hk, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
      obtain ⟨s1, hs1, s0, hs0, hEq⟩ := hq
      rw [← hEq, B.mods_decision hk]
      exact Finset.union_subset_union
        (Finset.image_subset_image ((mem_support_reducePMF_subset hs1).trans (hsub q1)))
        (Finset.image_subset_image ((mem_support_reducePMF_subset hs0).trans (hsub q0)))
    | sink0 | sink1 | orNode _ =>
      simp only [hk, PMF.mem_support_pure_iff] at hq; rw [hq]; exact hsub q
  · simp only [PMF.mem_support_pure_iff] at hq; rw [hq]; exact hsub q

/-- Support preservation under `rpStepEvenHat`. -/
theorem rpStepEvenHat_support_subset (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ)
    {st st' : SampleState B} (hsub : ∀ q, st q ⊆ B.mods q)
    (hmem : st' ∈ (B.rpStepEvenHat h k st).support) : ∀ q, st' q ⊆ B.mods q := by
  intro q
  have hq := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hmem q
  split_ifs at hq with hl
  · unfold rpOrHatNode at hq
    cases hk : B.kind q with
    | orNode cs =>
      simp only [hk, PMF.mem_support_map_iff] at hq
      obtain ⟨childSets, hcs, hEq⟩ := hq
      rw [← hEq]
      refine B.unionOp_subset_mods hk childSets fun i => ?_
      exact (mem_support_reducePMF_subset
        ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hcs i)).trans (hsub _)
    | sink0 | sink1 | decision _ _ _ =>
      simp only [hk, PMF.mem_support_pure_iff] at hq; rw [hq]; exact hsub q
  · simp only [PMF.mem_support_pure_iff] at hq; rw [hq]; exact hsub q

/-- Support preservation under `rpStepEvenFinal`. -/
theorem rpStepEvenFinal_support_subset (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ)
    {st st' : SampleState B} (hsub : ∀ q, st q ⊆ B.mods q)
    (hmem : st' ∈ (B.rpStepEvenFinal h k st).support) : ∀ q, st' q ⊆ B.mods q := by
  intro q
  have hq := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hmem q
  split_ifs at hq with hl
  · unfold rpOrFinalNode at hq
    cases hk : B.kind q with
    | orNode cs =>
      simp only [hk] at hq
      exact (mem_support_reducePMF_subset hq).trans (hsub q)
    | sink0 | sink1 | decision _ _ _ =>
      simp only [hk, PMF.mem_support_pure_iff] at hq; rw [hq]; exact hsub q
  · simp only [PMF.mem_support_pure_iff] at hq; rw [hq]; exact hsub q

/-- Every state in the support of `rpLayer B h i` satisfies `st q ⊆ mod(q)` for every node `q`. -/
theorem rpLayer_support_subset (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) :
    ∀ (i : ℕ) {st : SampleState B}, st ∈ (B.rpLayer h i).support → ∀ q, st q ⊆ B.mods q
  | 0, st, hst, q => by
    simp only [rpLayer, PMF.mem_support_pure_iff] at hst
    subst hst
    unfold rpInit
    split_ifs with h1
    · subst h1; simp [B.mods_oneSink]
    · exact Finset.empty_subset _
  | i + 1, st, hst, q => by
    simp only [rpLayer] at hst
    split_ifs at hst with hmod
    · rw [PMF.mem_support_bind_iff] at hst
      obtain ⟨st0, hst0, hstep⟩ := hst
      exact B.rpStepOdd_support_subset h (i / 2)
        (B.rpLayer_support_subset h i hst0) hstep q
    · rw [PMF.mem_support_bind_iff] at hst
      obtain ⟨st1, hst1, hstep2⟩ := hst
      rw [PMF.mem_support_bind_iff] at hst1
      obtain ⟨st0, hst0, hstep1⟩ := hst1
      exact B.rpStepEvenFinal_support_subset h (i / 2)
        (B.rpStepEvenHat_support_subset h (i / 2)
          (B.rpLayer_support_subset h i hst0) hstep1) hstep2 q

/-- Every state in the support of `rpOrHat B h k` satisfies `st q ⊆ mod(q)` for every node `q`. -/
theorem rpOrHat_support_subset (B : NormalNFBDD n) (h : Fin B.numNodes → ℚ) (k : ℕ)
    {st : SampleState B} (hst : st ∈ (B.rpOrHat h k).support) : ∀ q, st q ⊆ B.mods q := by
  rw [rpOrHat, PMF.mem_support_bind_iff] at hst
  obtain ⟨st0, hst0, hstep⟩ := hst
  exact B.rpStepEvenHat_support_subset h k (B.rpLayer_support_subset h (2 * k + 1) hst0) hstep

/-- `rpStepOdd` depends only on `h` at layers `≤ 2k + 1`. -/
theorem rpStepOdd_congr (B : NormalNFBDD n) {h₁ h₂ : Fin B.numNodes → ℚ} (k : ℕ)
    (heq : ∀ q, B.layer q ≤ 2 * k + 1 → h₁ q = h₂ q) (st : SampleState B) :
    B.rpStepOdd h₁ k st = B.rpStepOdd h₂ k st := by
  unfold rpStepOdd
  congr 1; funext q
  split_ifs with hl
  · unfold rpDecNode
    cases hk : B.kind q with
    | decision x q1 q0 =>
      have hq : h₁ q = h₂ q := heq q (le_of_eq hl)
      have hq1 : h₁ q1 = h₂ q1 := by
        by_cases hz : q1 = B.zeroSink
        · subst hz; exact heq B.zeroSink (by rw [B.layer_zeroSink]; omega)
        · exact heq q1 (by have := B.layer_child_of_decision hk (Or.inl rfl) hz; omega)
      have hq0 : h₁ q0 = h₂ q0 := by
        by_cases hz : q0 = B.zeroSink
        · subst hz; exact heq B.zeroSink (by rw [B.layer_zeroSink]; omega)
        · exact heq q0 (by have := B.layer_child_of_decision hk (Or.inr rfl) hz; omega)
      simp only [hq, hq1, hq0]
    | sink0 | sink1 | orNode _ => rfl
  · rfl

/-- `rpStepEvenHat` depends only on `h` at layers `≤ 2k + 1`. -/
theorem rpStepEvenHat_congr (B : NormalNFBDD n) {h₁ h₂ : Fin B.numNodes → ℚ} (k : ℕ)
    (heq : ∀ q, B.layer q ≤ 2 * k + 1 → h₁ q = h₂ q) (st : SampleState B) :
    B.rpStepEvenHat h₁ k st = B.rpStepEvenHat h₂ k st := by
  unfold rpStepEvenHat
  congr 1; funext q
  split_ifs with hl
  · unfold rpOrHatNode
    cases hk : B.kind q with
    | orNode cs =>
      have hcs : ∀ c ∈ cs, h₁ c = h₂ c := fun c hc =>
        heq c (by have := B.layer_child_of_orNode hk hc; omega)
      have hmin : B.minChildProb h₁ cs = B.minChildProb h₂ cs := B.minChildProb_congr hcs
      dsimp only; rw [hmin]
      congr 1; congr 1; funext i
      rw [hcs _ (List.getElem_mem i.isLt)]
    | sink0 | sink1 | decision _ _ _ => rfl
  · rfl

/-- `rpStepEvenFinal` depends only on `h` at layers `≤ 2k + 2`. -/
theorem rpStepEvenFinal_congr (B : NormalNFBDD n) {h₁ h₂ : Fin B.numNodes → ℚ} (k : ℕ)
    (heq : ∀ q, B.layer q ≤ 2 * k + 2 → h₁ q = h₂ q) (st : SampleState B) :
    B.rpStepEvenFinal h₁ k st = B.rpStepEvenFinal h₂ k st := by
  unfold rpStepEvenFinal
  congr 1; funext q
  split_ifs with hl
  · unfold rpOrFinalNode
    cases hk : B.kind q with
    | orNode cs =>
      have hcs : ∀ c ∈ cs, h₁ c = h₂ c := fun c hc =>
        heq c (by have := B.layer_child_of_orNode hk hc; omega)
      dsimp only
      rw [B.minChildProb_congr hcs, heq q (le_of_eq hl)]
    | sink0 | sink1 | decision _ _ _ => rfl
  · rfl

/-- `rpLayer B h i` depends only on `h` at layers `≤ i`. -/
theorem rpLayer_congr (B : NormalNFBDD n) {h₁ h₂ : Fin B.numNodes → ℚ} :
    ∀ (i : ℕ), (∀ q, B.layer q ≤ i → h₁ q = h₂ q) → B.rpLayer h₁ i = B.rpLayer h₂ i
  | 0, _ => rfl
  | i + 1, heq => by
    simp only [rpLayer]
    split_ifs with hmod
    · rw [B.rpLayer_congr i fun q hl => heq q (by omega)]
      congr 1; funext st
      exact B.rpStepOdd_congr (i / 2) (fun q hl => heq q (by omega)) st
    · rw [B.rpLayer_congr i fun q hl => heq q (by omega)]
      have hhat : B.rpStepEvenHat h₁ (i / 2) = B.rpStepEvenHat h₂ (i / 2) :=
        funext fun st => B.rpStepEvenHat_congr (i / 2) (fun q hl => heq q (by omega)) st
      have hfin : B.rpStepEvenFinal h₁ (i / 2) = B.rpStepEvenFinal h₂ (i / 2) :=
        funext fun st => B.rpStepEvenFinal_congr (i / 2) (fun q hl => heq q (by omega)) st
      rw [hhat, hfin]

/-- `rpOrHat B h k` depends only on `h` at layers `≤ 2k + 1`. -/
theorem rpOrHat_congr (B : NormalNFBDD n) {h₁ h₂ : Fin B.numNodes → ℚ} (k : ℕ)
    (heq : ∀ q, B.layer q ≤ 2 * k + 1 → h₁ q = h₂ q) :
    B.rpOrHat h₁ k = B.rpOrHat h₂ k := by
  unfold rpOrHat
  rw [B.rpLayer_congr (2 * k + 1) heq]
  congr 1; funext st
  exact B.rpStepEvenHat_congr k heq st

/-! ### Exact single-step transition probabilities -/

private theorem mem_tensor_union_iff_decision (B : NormalNFBDD n) {q q1 q0 : Fin B.numNodes}
    {x : Fin n} (hk : B.kind q = .decision x q1 q0)
    {s1 s0 : Finset (PartialAssign n)} (h1 : s1 ⊆ B.mods q1) (h0 : s0 ⊆ B.mods q0)
    {α : PartialAssign n} (hα : α ∈ B.mods q) :
    α ∈ tensorAssign s1 x true ∪ tensorAssign s0 x false ↔
      eraseAssign α x ∈ (if toTotalAssign α x then s1 else s0) := by
  have hfree := B.isFree q x q1 q0 hk
  obtain ⟨hαx, _, _⟩ := B.eraseAssign_mem_mods_child hk hα
  rw [Finset.mem_union,
    mem_tensorAssign_iff (fun β hβ => by rw [(B.mem_mods.mp (h1 hβ)).1]; exact hfree.1),
    mem_tensorAssign_iff (fun β hβ => by rw [(B.mem_mods.mp (h0 hβ)).1]; exact hfree.2)]
  cases hb : toTotalAssign α x with
  | true =>
    simp only [hb, ↓reduceIte] at hαx ⊢
    simp [hαx]
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hαx ⊢
    simp [hαx]

private theorem prob_mem_rpDecNode (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ}
    {q q1 q0 : Fin B.numNodes} {x : Fin n} (hk : B.kind q = .decision x q1 q0)
    (hV : B.ValidTableUpTo (B.layer q) h)
    {st : SampleState B} (hsub : ∀ u, st u ⊆ B.mods u)
    {α : PartialAssign n} (hα : α ∈ B.mods q) :
    let b := toTotalAssign α x
    let child := if b then q1 else q0
    ((B.rpDecNode h st q).toOuterMeasure {S | α ∈ S}).toReal =
      if eraseAssign α x ∈ st child then (h q : ℝ) / (h child : ℝ) else 0 := by
  intro b child
  obtain ⟨hαx, hch_ne0, _⟩ := B.eraseAssign_mem_mods_child hk hα
  have hq_ne0 : q ≠ B.zeroSink := fun h0 => by rw [h0, B.kind_zeroSink] at hk; cases hk
  have hch_mem : child = q1 ∨ child = q0 := by dsimp only [child]; cases b <;> simp
  have hch_layer : B.layer child + 1 = B.layer q := B.layer_child_of_decision hk hch_mem hch_ne0
  have hq_pos : 0 < h q := (hV.2.1 q hq_ne0 le_rfl).1
  have hch_pos : 0 < h child := (hV.2.1 child hch_ne0 (by omega)).1
  have hq_le_ch : h q ≤ h child := B.h_le_child_of_decision hk hV hch_mem hch_ne0
  unfold rpDecNode
  simp only [hk]
  set r1 := reducePMF (st q1) (ratUnitInterval (h q) (h q1))
  set r0 := reducePMF (st q0) (ratUnitInterval (h q) (h q0))
  rw [toOuterMeasure_bind_toReal]
  rw [show ∑ s1, (r1 s1).toReal *
      ((r0.map fun s0 => tensorAssign s1 x true ∪ tensorAssign s0 x false).toOuterMeasure
        {S | α ∈ S}).toReal =
      ∑ s1, (r1 s1).toReal *
      (if b = true then (if eraseAssign α x ∈ s1 then (1 : ℝ) else 0)
       else (if eraseAssign α x ∈ st q0 then (ratUnitInterval (h q) (h q0) : ℝ) else 0)) from
    Finset.sum_congr rfl fun s1 _ => by
      by_cases hs1 : s1 ∈ r1.support
      · congr 1
        have hs1_sub : s1 ⊆ B.mods q1 := (mem_support_reducePMF_subset hs1).trans (hsub q1)
        rw [toOuterMeasure_map_toReal,
          toOuterMeasure_congr_support r0 (F := {s0 | eraseAssign α x ∈ if b then s1 else s0})
            fun s0 hs0 => B.mem_tensor_union_iff_decision hk hs1_sub
              ((mem_support_reducePMF_subset hs0).trans (hsub q0)) hα]
        cases b with
        | true =>
          simp only [↓reduceIte]
          by_cases hm : eraseAssign α x ∈ s1
          · rw [show {s0 : Finset (PartialAssign n) | eraseAssign α x ∈ s1} = Set.univ by
              ext; simp [hm], toOuterMeasure_univ_toReal]; simp [hm]
          · rw [show {s0 : Finset (PartialAssign n) | eraseAssign α x ∈ s1} = ∅ by
              ext; simp [hm], toOuterMeasure_empty_toReal]; simp [hm]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact prob_mem_reducePMF (st q0) _ (eraseAssign α x)
      · have hz : r1 s1 = 0 := by simpa [PMF.mem_support_iff] using hs1
        simp [hz]]
  cases hb : b with
  | true =>
    have hch : child = q1 := by simp [child, hb]
    simp only [↓reduceIte, hch] at hch_pos hq_le_ch ⊢
    rw [← toOuterMeasure_pred_toReal r1 (fun s1 => eraseAssign α x ∈ s1),
      prob_mem_reducePMF, ratUnitInterval_coe hq_pos.le hch_pos hq_le_ch]
  | false =>
    have hch : child = q0 := by simp [child, hb]
    simp only [Bool.false_eq_true, ↓reduceIte, hch] at hch_pos hq_le_ch ⊢
    rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul,
      ratUnitInterval_coe hq_pos.le hch_pos hq_le_ch]

private theorem prob_mem_both_rpDecNode (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ}
    {q q1 q0 : Fin B.numNodes} {x : Fin n} (hk : B.kind q = .decision x q1 q0)
    (hV : B.ValidTableUpTo (B.layer q) h)
    {st : SampleState B} (hsub : ∀ u, st u ⊆ B.mods u)
    {α α' : PartialAssign n} (hα : α ∈ B.mods q) (hα' : α' ∈ B.mods q) (hne : α ≠ α') :
    let b := toTotalAssign α x
    let c := toTotalAssign α' x
    let qb := if b then q1 else q0
    let qc := if c then q1 else q0
    ((B.rpDecNode h st q).toOuterMeasure {S | α ∈ S ∧ α' ∈ S}).toReal =
      if eraseAssign α x ∈ st qb ∧ eraseAssign α' x ∈ st qc then
        ((h q : ℝ) / (h qb : ℝ)) * ((h q : ℝ) / (h qc : ℝ))
      else 0 := by
  intro b c qb qc
  obtain ⟨hαx, hqb_ne0, _⟩ := B.eraseAssign_mem_mods_child hk hα
  obtain ⟨hα'x, hqc_ne0, _⟩ := B.eraseAssign_mem_mods_child hk hα'
  have hq_ne0 : q ≠ B.zeroSink := fun h0 => by rw [h0, B.kind_zeroSink] at hk; cases hk
  have hqb_mem : qb = q1 ∨ qb = q0 := by dsimp only [qb]; cases b <;> simp
  have hqc_mem : qc = q1 ∨ qc = q0 := by dsimp only [qc]; cases c <;> simp
  have hq_pos : 0 < h q := (hV.2.1 q hq_ne0 le_rfl).1
  have hqb_pos : 0 < h qb := (hV.2.1 qb hqb_ne0 (by
    have := B.layer_child_of_decision hk hqb_mem hqb_ne0; omega)).1
  have hqc_pos : 0 < h qc := (hV.2.1 qc hqc_ne0 (by
    have := B.layer_child_of_decision hk hqc_mem hqc_ne0; omega)).1
  have hq_le_qb : h q ≤ h qb := B.h_le_child_of_decision hk hV hqb_mem hqb_ne0
  have hq_le_qc : h q ≤ h qc := B.h_le_child_of_decision hk hV hqc_mem hqc_ne0
  unfold rpDecNode
  simp only [hk]
  set r1 := reducePMF (st q1) (ratUnitInterval (h q) (h q1))
  set r0 := reducePMF (st q0) (ratUnitInterval (h q) (h q0))
  have hpair :
      (r1.bind fun s1 => r0.map fun s0 => tensorAssign s1 x true ∪ tensorAssign s0 x false) =
      (r1.bind fun s1 => r0.map (s1, ·)).map
        (fun p => tensorAssign p.1 x true ∪ tensorAssign p.2 x false) := by
    simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hpair, toOuterMeasure_map_toReal]
  have hsupp_iff : ∀ p ∈ (r1.bind fun s1 => r0.map (s1, ·)).support,
      p ∈ (fun p : Finset (PartialAssign n) × Finset (PartialAssign n) =>
        tensorAssign p.1 x true ∪ tensorAssign p.2 x false) ⁻¹' {S | α ∈ S ∧ α' ∈ S} ↔
      (eraseAssign α x ∈ (if b then p.1 else p.2) ∧
        eraseAssign α' x ∈ (if c then p.1 else p.2)) := by
    rintro ⟨s1, s0⟩ hp
    rw [PMF.mem_support_bind_iff] at hp
    obtain ⟨s1', hs1', hs0'⟩ := hp
    rw [PMF.mem_support_map_iff] at hs0'
    obtain ⟨s0', hs0', hEq⟩ := hs0'
    cases hEq
    have h1 := (mem_support_reducePMF_subset hs1').trans (hsub q1)
    have h0 := (mem_support_reducePMF_subset hs0').trans (hsub q0)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact and_congr (B.mem_tensor_union_iff_decision hk h1 h0 hα)
      (B.mem_tensor_union_iff_decision hk h1 h0 hα')
  rw [toOuterMeasure_congr_support _
    (F := {p | eraseAssign α x ∈ (if b then p.1 else p.2) ∧
      eraseAssign α' x ∈ (if c then p.1 else p.2)}) hsupp_iff]
  cases hb : b <;> cases hc : c
  · have hqbeq : qb = q0 := by simp [qb, hb]
    have hqceq : qc = q0 := by simp [qc, hc]
    have herase_ne : eraseAssign α x ≠ eraseAssign α' x := fun hEq => by
      dsimp only [b, c] at hb hc
      exact hne
        (by rw [← extendAssign_eraseAssign hαx, ← extendAssign_eraseAssign hα'x, hEq, hb, hc])
    simp only [Bool.false_eq_true, ↓reduceIte, hqbeq, hqceq] at hqb_pos hq_le_qb ⊢
    rw [show {p : Finset (PartialAssign n) × Finset (PartialAssign n) |
        eraseAssign α x ∈ p.2 ∧ eraseAssign α' x ∈ p.2} =
        {p | True ∧ (eraseAssign α x ∈ p.2 ∧ eraseAssign α' x ∈ p.2)} by ext; simp,
      prob_bind_map_pair r1 r0 (fun _ => True)
        (fun s0 => eraseAssign α x ∈ s0 ∧ eraseAssign α' x ∈ s0),
      show (r1.toOuterMeasure {x | True}).toReal = 1 from toOuterMeasure_univ_toReal r1,
      one_mul, prob_mem_both_reducePMF (st q0) _ herase_ne,
      ratUnitInterval_coe hq_pos.le hqb_pos hq_le_qb]
  · have hqbeq : qb = q0 := by simp [qb, hb]
    have hqceq : qc = q1 := by simp [qc, hc]
    simp only [Bool.false_eq_true, ↓reduceIte, hqbeq, hqceq] at hqb_pos hqc_pos hq_le_qb hq_le_qc ⊢
    rw [show {p : Finset (PartialAssign n) × Finset (PartialAssign n) |
        eraseAssign α x ∈ p.2 ∧ eraseAssign α' x ∈ p.1} =
        {p | eraseAssign α' x ∈ p.1 ∧ eraseAssign α x ∈ p.2} by ext; exact and_comm,
      prob_bind_map_pair r1 r0 (fun s1 => eraseAssign α' x ∈ s1)
        (fun s0 => eraseAssign α x ∈ s0), prob_mem_reducePMF, prob_mem_reducePMF,
      ratUnitInterval_coe hq_pos.le hqc_pos hq_le_qc,
      ratUnitInterval_coe hq_pos.le hqb_pos hq_le_qb]
    by_cases h1 : eraseAssign α x ∈ st q0 <;> by_cases h2 : eraseAssign α' x ∈ st q1 <;>
      simp [h1, h2, mul_comm]
  · have hqbeq : qb = q1 := by simp [qb, hb]
    have hqceq : qc = q0 := by simp [qc, hc]
    simp only [Bool.false_eq_true, ↓reduceIte, hqbeq, hqceq] at hqb_pos hqc_pos hq_le_qb hq_le_qc ⊢
    rw [prob_bind_map_pair r1 r0 (fun s1 => eraseAssign α x ∈ s1)
      (fun s0 => eraseAssign α' x ∈ s0), prob_mem_reducePMF, prob_mem_reducePMF,
      ratUnitInterval_coe hq_pos.le hqb_pos hq_le_qb,
      ratUnitInterval_coe hq_pos.le hqc_pos hq_le_qc]
    exact ite_mul_ite_eq _ _
  · have hqbeq : qb = q1 := by simp [qb, hb]
    have hqceq : qc = q1 := by simp [qc, hc]
    have herase_ne : eraseAssign α x ≠ eraseAssign α' x := fun hEq => by
      dsimp only [b, c] at hb hc
      exact hne
        (by rw [← extendAssign_eraseAssign hαx, ← extendAssign_eraseAssign hα'x, hEq, hb, hc])
    simp only [↓reduceIte, hqbeq, hqceq] at hqb_pos hq_le_qb ⊢
    rw [show {p : Finset (PartialAssign n) × Finset (PartialAssign n) |
        eraseAssign α x ∈ p.1 ∧ eraseAssign α' x ∈ p.1} =
        {p | (eraseAssign α x ∈ p.1 ∧ eraseAssign α' x ∈ p.1) ∧ True} by ext; simp,
      prob_bind_map_pair r1 r0
        (fun s1 => eraseAssign α x ∈ s1 ∧ eraseAssign α' x ∈ s1) (fun _ => True),
      show (r0.toOuterMeasure {y | True}).toReal = 1 from toOuterMeasure_univ_toReal r0,
      mul_one, prob_mem_both_reducePMF (st q1) _ herase_ne,
      ratUnitInterval_coe hq_pos.le hqb_pos hq_le_qb]

private theorem prob_mem_rpOrHatNode (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ}
    {q : Fin B.numNodes} {cs : List (Fin B.numNodes)} (hk : B.kind q = .orNode cs)
    (hV : B.ValidTableUpTo (B.layer q - 1) h)
    {st : SampleState B} (hsub : ∀ u, st u ⊆ B.mods u)
    {α : PartialAssign n} (hα : α ∈ B.mods q) :
    have hlt : B.firstChildIdx cs α < cs.length :=
      (B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)).choose
    let c := cs[B.firstChildIdx cs α]'hlt
    ((B.rpOrHatNode h st q).toOuterMeasure {S | α ∈ S}).toReal =
      if α ∈ st c then (B.minChildProb h cs : ℝ) / (h c : ℝ) else 0 := by
  have hspec := B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)
  have hlt : B.firstChildIdx cs α < cs.length := hspec.choose
  set idx : Fin cs.length := ⟨B.firstChildIdx cs α, hlt⟩
  set c := cs[idx.val]'idx.isLt
  obtain ⟨hne_cs, hno0_cs⟩ := B.isZeroReduced.2 q cs hk
  have hc_mem : c ∈ cs := List.getElem_mem idx.isLt
  have hρ_pos : 0 < B.minChildProb h cs := B.minChildProb_pos_of_valid hV hk (by omega)
  have hc_pos : 0 < h c := (hV.2.1 c (fun h0 => hno0_cs (h0 ▸ hc_mem)) (by
    have := B.layer_child_of_orNode hk hc_mem; omega)).1
  have hρ_le : B.minChildProb h cs ≤ h c := B.minChildProb_le h hc_mem
  unfold rpOrHatNode
  simp only [hk]
  rw [toOuterMeasure_map_toReal]
  set P := Cslib.Probability.PMF.pi fun i : Fin cs.length =>
    reducePMF (st (cs[i.val]'i.isLt)) (ratUnitInterval (B.minChildProb h cs) (h (cs[i.val]'i.isLt)))
  rw [toOuterMeasure_congr_support P (F := {childSets | α ∈ childSets idx}) fun childSets hcs => by
    have hsub_cs : ∀ i : Fin cs.length, childSets i ⊆ B.mods (cs[i.val]'i.isLt) := fun i =>
      (mem_support_reducePMF_subset ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hcs i)).trans
        (hsub _)
    exact B.mem_unionOp_iff_firstChild hk childSets hsub_cs hα]
  rw [prob_pi_coord _ idx (fun S => α ∈ S), prob_mem_reducePMF,
    ratUnitInterval_coe hρ_pos.le hc_pos hρ_le]

private theorem prob_mem_both_rpOrHatNode (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ}
    {q : Fin B.numNodes} {cs : List (Fin B.numNodes)} (hk : B.kind q = .orNode cs)
    (hV : B.ValidTableUpTo (B.layer q - 1) h)
    {st : SampleState B} (hsub : ∀ u, st u ⊆ B.mods u)
    {α α' : PartialAssign n} (hα : α ∈ B.mods q) (hα' : α' ∈ B.mods q) (hne : α ≠ α') :
    have hlt1 : B.firstChildIdx cs α < cs.length :=
      (B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)).choose
    have hlt2 : B.firstChildIdx cs α' < cs.length :=
      (B.firstChildIdx_spec ((B.mem_mods_orNode hk α').mp hα')).choose
    let c1 := cs[B.firstChildIdx cs α]'hlt1
    let c2 := cs[B.firstChildIdx cs α']'hlt2
    ((B.rpOrHatNode h st q).toOuterMeasure {S | α ∈ S ∧ α' ∈ S}).toReal =
      if α ∈ st c1 ∧ α' ∈ st c2 then
        ((B.minChildProb h cs : ℝ) / (h c1 : ℝ)) * ((B.minChildProb h cs : ℝ) / (h c2 : ℝ))
      else 0 := by
  have hlt1 : B.firstChildIdx cs α < cs.length :=
    (B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)).choose
  have hlt2 : B.firstChildIdx cs α' < cs.length :=
    (B.firstChildIdx_spec ((B.mem_mods_orNode hk α').mp hα')).choose
  let i1 : Fin cs.length := ⟨B.firstChildIdx cs α, hlt1⟩
  let i2 : Fin cs.length := ⟨B.firstChildIdx cs α', hlt2⟩
  let c1 := cs[i1.val]'i1.isLt
  let c2 := cs[i2.val]'i2.isLt
  obtain ⟨hne_cs, hno0_cs⟩ := B.isZeroReduced.2 q cs hk
  have hρ_pos : 0 < B.minChildProb h cs := B.minChildProb_pos_of_valid hV hk (by omega)
  have hc1_mem : c1 ∈ cs := List.getElem_mem i1.isLt
  have hc2_mem : c2 ∈ cs := List.getElem_mem i2.isLt
  have hc1_pos : 0 < h c1 := (hV.2.1 c1 (fun h0 => hno0_cs (h0 ▸ hc1_mem)) (by
    have := B.layer_child_of_orNode hk hc1_mem; omega)).1
  have hc2_pos : 0 < h c2 := (hV.2.1 c2 (fun h0 => hno0_cs (h0 ▸ hc2_mem)) (by
    have := B.layer_child_of_orNode hk hc2_mem; omega)).1
  have hρ_le1 : B.minChildProb h cs ≤ h c1 := B.minChildProb_le h hc1_mem
  have hρ_le2 : B.minChildProb h cs ≤ h c2 := B.minChildProb_le h hc2_mem
  unfold rpOrHatNode
  simp only [hk]
  rw [toOuterMeasure_map_toReal]
  set P := Cslib.Probability.PMF.pi fun i : Fin cs.length =>
    reducePMF (st (cs[i.val]'i.isLt)) (ratUnitInterval (B.minChildProb h cs) (h (cs[i.val]'i.isLt)))
  rw [toOuterMeasure_congr_support P
    (F := {childSets | α ∈ childSets i1 ∧ α' ∈ childSets i2}) fun childSets hcs => by
      have hsub_cs : ∀ i : Fin cs.length, childSets i ⊆ B.mods (cs[i.val]'i.isLt) := fun i =>
        (mem_support_reducePMF_subset
          ((Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hcs i)).trans (hsub _)
      exact and_congr (B.mem_unionOp_iff_firstChild hk childSets hsub_cs hα)
        (B.mem_unionOp_iff_firstChild hk childSets hsub_cs hα')]
  by_cases hi : i1 = i2
  · have hc_eq : c1 = c2 := by dsimp only [c1, c2]; rw [hi]
    rw [← hi, prob_pi_coord _ i1 (fun S => α ∈ S ∧ α' ∈ S),
      prob_mem_both_reducePMF (st c1) _ hne,
      ratUnitInterval_coe hρ_pos.le hc1_pos hρ_le1]
    change (if α ∈ st c1 ∧ α' ∈ st c1 then
        ((B.minChildProb h cs : ℝ) / (h c1 : ℝ)) * ((B.minChildProb h cs : ℝ) / (h c1 : ℝ))
      else 0) = if α ∈ st c1 ∧ α' ∈ st c2 then
        ((B.minChildProb h cs : ℝ) / (h c1 : ℝ)) * ((B.minChildProb h cs : ℝ) / (h c2 : ℝ))
      else 0
    rw [hc_eq]
  · rw [prob_pi_two_coords _ hi (fun S => α ∈ S) (fun S => α' ∈ S),
      prob_mem_reducePMF, prob_mem_reducePMF,
      ratUnitInterval_coe hρ_pos.le hc1_pos hρ_le1,
      ratUnitInterval_coe hρ_pos.le hc2_pos hρ_le2]
    exact ite_mul_ite_eq _ _

private theorem prob_mem_rpOrFinalNode (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ}
    {q : Fin B.numNodes} {cs : List (Fin B.numNodes)} (hk : B.kind q = .orNode cs)
    (hV : B.ValidTableUpTo (B.layer q) h) (st : SampleState B) (α : PartialAssign n) :
    ((B.rpOrFinalNode h st q).toOuterMeasure {S | α ∈ S}).toReal =
      if α ∈ st q then (h q : ℝ) / (B.minChildProb h cs : ℝ) else 0 := by
  have hq_ne0 : q ≠ B.zeroSink := fun h0 => by rw [h0, B.kind_zeroSink] at hk; cases hk
  have hq_pos : 0 < h q := (hV.2.1 q hq_ne0 le_rfl).1
  have hρ_pos : 0 < B.minChildProb h cs := B.minChildProb_pos_of_valid hV hk (by omega)
  have hq_le : h q ≤ B.minChildProb h cs := hV.2.2.2 q cs le_rfl hk
  unfold rpOrFinalNode; simp only [hk]
  rw [prob_mem_reducePMF, ratUnitInterval_coe hq_pos.le hρ_pos hq_le]

private theorem prob_mem_both_rpOrFinalNode (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ}
    {q : Fin B.numNodes} {cs : List (Fin B.numNodes)} (hk : B.kind q = .orNode cs)
    (hV : B.ValidTableUpTo (B.layer q) h) (st : SampleState B)
    {α α' : PartialAssign n} (hne : α ≠ α') :
    ((B.rpOrFinalNode h st q).toOuterMeasure {S | α ∈ S ∧ α' ∈ S}).toReal =
      if α ∈ st q ∧ α' ∈ st q then
        ((h q : ℝ) / (B.minChildProb h cs : ℝ)) * ((h q : ℝ) / (B.minChildProb h cs : ℝ))
      else 0 := by
  have hq_ne0 : q ≠ B.zeroSink := fun h0 => by rw [h0, B.kind_zeroSink] at hk; cases hk
  have hq_pos : 0 < h q := (hV.2.1 q hq_ne0 le_rfl).1
  have hρ_pos : 0 < B.minChildProb h cs := B.minChildProb_pos_of_valid hV hk (by omega)
  have hq_le : h q ≤ B.minChildProb h cs := hV.2.2.2 q cs le_rfl hk
  unfold rpOrFinalNode; simp only [hk]
  rw [prob_mem_both_reducePMF _ _ hne, ratUnitInterval_coe hq_pos.le hρ_pos hq_le]

/-! ### Lemma 5 (`lemma:proba_first_order`, `main.tex:497-501`) -/

/-- Odd layers of a `NormalNFBDD` consist exclusively of decision nodes. -/
theorem exists_decision_of_layer_odd (B : NormalNFBDD n) {q : Fin B.numNodes} {k : ℕ}
    (hl : B.layer q = 2 * k + 1) : ∃ x q1 q0, B.kind q = .decision x q1 q0 := by
  cases hk : B.kind q with
  | sink0 => rw [(B.sink0_iff q).mp hk, B.layer_zeroSink] at hl; omega
  | sink1 => rw [(B.sink1_iff q).mp hk, B.layer_oneSink] at hl; omega
  | decision x q1 q0 => exact ⟨x, q1, q0, rfl⟩
  | orNode cs =>
    have heven : B.layer q = 2 * (B.var q).card := B.layer_orNode hk
    omega

/-- Positive even layers of a `NormalNFBDD` consist exclusively of `∨`-nodes. -/
theorem exists_orNode_of_layer_even_pos (B : NormalNFBDD n) {q : Fin B.numNodes} {k : ℕ}
    (hl : B.layer q = 2 * k + 2) : ∃ cs, B.kind q = .orNode cs := by
  cases hk : B.kind q with
  | sink0 => rw [(B.sink0_iff q).mp hk, B.layer_zeroSink] at hl; omega
  | sink1 => rw [(B.sink1_iff q).mp hk, B.layer_oneSink] at hl; omega
  | orNode cs => exact ⟨cs, rfl⟩
  | decision x q1 q0 =>
    have hodd : B.layer q = 2 * (B.var q).card - 1 := B.layer_decision hk
    have hpos : 0 < (B.var q).card := by
      rw [B.var_decision hk]; exact Finset.card_pos.mpr ⟨x, Finset.mem_insert_self _ _⟩
    omega

/-- Factored `∨`-layer hat step of Lemma 5, shared by `prob_mem_rpLayer` and `prob_mem_rpOrHat`. -/
private theorem prob_mem_rpOrHat_step (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} {k : ℕ}
    (hV : B.ValidTableUpTo (2 * k + 1) h)
    (hPrev : ∀ {u : Fin B.numNodes} {β : PartialAssign n}, B.layer u = 2 * k + 1 →
      β ∈ B.mods u → ((B.rpLayer h (2 * k + 1)).toOuterMeasure {st | β ∈ st u}).toReal = (h u : ℝ))
    {q : Fin B.numNodes} {cs : List (Fin B.numNodes)} (hl : B.layer q = 2 * k + 2)
    (hk : B.kind q = .orNode cs) {α : PartialAssign n} (hα : α ∈ B.mods q) :
    ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q}).toReal = (B.minChildProb h cs : ℝ) := by
  obtain ⟨_, hno0_cs⟩ := B.isZeroReduced.2 q cs hk
  have hlt : B.firstChildIdx cs α < cs.length :=
    (B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)).choose
  set c := cs[B.firstChildIdx cs α]'hlt
  have hc_mod : α ∈ B.mods c :=
    (B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)).choose_spec.1
  have hc_mem : c ∈ cs := List.getElem_mem hlt
  have hc_layer : B.layer c = 2 * k + 1 := by
    have := B.layer_child_of_orNode hk hc_mem; omega
  have hc_pos : (h c : ℝ) ≠ 0 := by
    have := (hV.2.1 c (fun h0 => hno0_cs (h0 ▸ hc_mem)) (by omega)).1
    exact_mod_cast this.ne'
  rw [rpOrHat, toOuterMeasure_bind_toReal]
  have hsum : ∑ st, ((B.rpLayer h (2 * k + 1)) st).toReal *
        ((B.rpStepEvenHat h k st).toOuterMeasure {st' | α ∈ st' q}).toReal =
      ((B.rpLayer h (2 * k + 1)).toOuterMeasure {st | α ∈ st c}).toReal *
        ((B.minChildProb h cs : ℝ) / (h c : ℝ)) := by
    rw [toOuterMeasure_pred_toReal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun st _ => ?_
    by_cases hst : st ∈ (B.rpLayer h (2 * k + 1)).support
    · rw [rpStepEvenHat, prob_pi_coord _ q (fun S => α ∈ S)]
      simp only [hl, ↓reduceIte]
      have hVprev : B.ValidTableUpTo (B.layer q - 1) h := by simpa [hl] using hV
      rw [B.prob_mem_rpOrHatNode hk hVprev (B.rpLayer_support_subset h (2 * k + 1) hst) hα,
        ite_eq_ite_mul, mul_assoc]
    · have hz : B.rpLayer h (2 * k + 1) st = 0 := by simpa [PMF.mem_support_iff] using hst
      simp [hz]
  rw [hsum, hPrev hc_layer hc_mod]
  field_simp [hc_pos]

private theorem eq_oneSink_of_layer_zero (B : NormalNFBDD n) {q : Fin B.numNodes}
    {α : PartialAssign n} (hl : B.layer q = 0) (hα : α ∈ B.mods q) :
    q = B.oneSink ∧ α = emptyAssign n := by
  cases hk : B.kind q with
  | sink0 => rw [(B.sink0_iff q).mp hk, B.mods_zeroSink] at hα; simp at hα
  | sink1 =>
    have hq1 := (B.sink1_iff q).mp hk
    subst hq1; rw [B.mods_oneSink, Finset.mem_singleton] at hα; exact ⟨rfl, hα⟩
  | decision x _ _ =>
    have h1 : 1 ≤ (B.var q).card := by
      rw [B.var_decision hk]; exact Finset.card_pos.mpr ⟨x, Finset.mem_insert_self _ _⟩
    have : B.layer q = 2 * (B.var q).card - 1 := B.layer_decision hk
    omega
  | orNode cs =>
    obtain ⟨hne, _⟩ := B.isZeroReduced.2 q cs hk
    obtain ⟨c, _, hcs⟩ := List.exists_cons_of_ne_nil hne
    have := B.layer_child_of_orNode hk (by rw [hcs]; exact List.mem_cons_self)
    omega

/-- **Lemma 5 (`lemma:proba_first_order`, `main.tex:497-501`)** — first-order marginal probability
at layer `i`: for every `q ∈ L_i` and `α ∈ mod(q)`, `Pr[α ∈ 𝔖_{h,h(q)}(q)] = h(q)`. -/
theorem prob_mem_rpLayer (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} :
    ∀ (i : ℕ), B.ValidTableUpTo i h →
    ∀ {q : Fin B.numNodes} {α : PartialAssign n}, B.layer q = i → α ∈ B.mods q →
      ((B.rpLayer h i).toOuterMeasure {st | α ∈ st q}).toReal = (h q : ℝ)
  | 0, hV, q, α, hl, hα => by
    obtain ⟨rfl, rfl⟩ := B.eq_oneSink_of_layer_zero hl hα
    simp only [rpLayer]
    rw [toOuterMeasure_pure_toReal]
    simp [rpInit, hV.1]
  | i + 1, hV, q, α, hl, hα => by
    by_cases hmod : i % 2 = 0
    · obtain ⟨k, hk_eq⟩ : ∃ k, i = 2 * k := ⟨i / 2, by omega⟩
      subst hk_eq
      rw [B.rpLayer_odd]
      obtain ⟨x, q1, q0, hk⟩ := B.exists_decision_of_layer_odd hl
      obtain ⟨_, hch_ne0, hα'_mod⟩ := B.eraseAssign_mem_mods_child hk hα
      set b := toTotalAssign α x
      set child := if b then q1 else q0
      have hch_mem : child = q1 ∨ child = q0 := by dsimp only [child]; cases b <;> simp
      have hch_layer : B.layer child = 2 * k := by
        have := B.layer_child_of_decision hk hch_mem hch_ne0; omega
      have hch_pos : (h child : ℝ) ≠ 0 := by
        have := (hV.2.1 child hch_ne0 (by omega)).1; exact_mod_cast this.ne'
      rw [toOuterMeasure_bind_toReal]
      have hsum : ∑ st, ((B.rpLayer h (2 * k)) st).toReal *
            ((B.rpStepOdd h k st).toOuterMeasure {st' | α ∈ st' q}).toReal =
          ((B.rpLayer h (2 * k)).toOuterMeasure {st | eraseAssign α x ∈ st child}).toReal *
            ((h q : ℝ) / (h child : ℝ)) := by
        rw [toOuterMeasure_pred_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun st _ => ?_
        by_cases hst : st ∈ (B.rpLayer h (2 * k)).support
        · rw [rpStepOdd, prob_pi_coord _ q (fun S => α ∈ S)]
          simp only [hl, ↓reduceIte]
          rw [B.prob_mem_rpDecNode hk (hl ▸ hV) (B.rpLayer_support_subset h (2 * k) hst) hα,
            ite_eq_ite_mul, mul_assoc]
        · have hz : B.rpLayer h (2 * k) st = 0 := by simpa [PMF.mem_support_iff] using hst
          simp [hz]
      rw [hsum, B.prob_mem_rpLayer (2 * k) (hV.mono (by omega)) hch_layer hα'_mod]
      field_simp [hch_pos]
    · obtain ⟨k, hk_eq⟩ : ∃ k, i = 2 * k + 1 := ⟨i / 2, by omega⟩
      subst hk_eq
      rw [B.rpLayer_even]
      obtain ⟨cs, hk⟩ := B.exists_orNode_of_layer_even_pos hl
      have hρ_pos : (B.minChildProb h cs : ℝ) ≠ 0 := by
        exact_mod_cast (B.minChildProb_pos_of_valid hV hk (by omega)).ne'
      have hhat := B.prob_mem_rpOrHat_step (hV.mono (by omega))
        (B.prob_mem_rpLayer (2 * k + 1) (hV.mono (by omega))) hl hk hα
      rw [toOuterMeasure_bind_toReal]
      have hsum : ∑ st, ((B.rpOrHat h k) st).toReal *
            ((B.rpStepEvenFinal h k st).toOuterMeasure {st' | α ∈ st' q}).toReal =
          ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q}).toReal *
            ((h q : ℝ) / (B.minChildProb h cs : ℝ)) := by
        rw [toOuterMeasure_pred_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun st _ => ?_
        rw [rpStepEvenFinal, prob_pi_coord _ q (fun S => α ∈ S)]
        simp only [hl, ↓reduceIte]
        rw [B.prob_mem_rpOrFinalNode hk (hl ▸ hV) st α, ite_eq_ite_mul, mul_assoc]
      rw [hsum, hhat]
      field_simp [hρ_pos]

/-- **Lemma 5 (`lemma:proba_first_order`, `main.tex:500`)** — hat-set marginal probability at
`∨`-layer `2k + 2`: `Pr[α ∈ 𝔖̂_h(q)] = min(h(q₁), …, h(q_k))`. -/
theorem prob_mem_rpOrHat (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} {k : ℕ}
    (hV : B.ValidTableUpTo (2 * k + 1) h) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hl : B.layer q = 2 * k + 2) (hk : B.kind q = .orNode cs)
    {α : PartialAssign n} (hα : α ∈ B.mods q) :
    ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q}).toReal = (B.minChildProb h cs : ℝ) :=
  B.prob_mem_rpOrHat_step hV (B.prob_mem_rpLayer (2 * k + 1) hV) hl hk hα

private theorem expect_card_of_prob_mem (B : NormalNFBDD n) (μ : PMF (SampleState B))
    {q : Fin B.numNodes} {p : ℝ} (hsub : ∀ st ∈ μ.support, st q ⊆ B.mods q)
    (hprob : ∀ α ∈ B.mods q, (μ.toOuterMeasure {st | α ∈ st q}).toReal = p) :
    pmfExpect μ (fun st => ((st q).card : ℝ)) = p * ((B.mods q).card : ℝ) := by
  rw [pmfExpect_card_eq_sum_prob μ (fun st => st q) (B.mods q) hsub]
  calc ∑ α ∈ B.mods q, (μ.toOuterMeasure {st | α ∈ st q}).toReal
      = ∑ _α ∈ B.mods q, p := Finset.sum_congr rfl fun α hα => hprob α hα
    _ = p * ((B.mods q).card : ℝ) := by simp [mul_comm]

/-- Expected sample-set size under `rpLayer` at layer `i`:
`E[|𝔖_{h,h(q)}(q)|] = h(q) * |mod(q)|`. -/
theorem expect_card_rpLayer (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} {i : ℕ}
    (hV : B.ValidTableUpTo i h) {q : Fin B.numNodes} (hl : B.layer q = i) :
    pmfExpect (B.rpLayer h i) (fun st => ((st q).card : ℝ)) =
      (h q : ℝ) * ((B.mods q).card : ℝ) :=
  B.expect_card_of_prob_mem (B.rpLayer h i)
    (fun _ hst => B.rpLayer_support_subset h i hst q)
    (fun _ hα => B.prob_mem_rpLayer i hV hl hα)

/-- Expected hat-set size under `rpOrHat` at `∨`-layer `2k + 2`:
`E[|𝔖̂_h(q)|] = min(h(c)) * |mod(q)|`. -/
theorem expect_card_rpOrHat (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} {k : ℕ}
    (hV : B.ValidTableUpTo (2 * k + 1) h) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hl : B.layer q = 2 * k + 2) (hk : B.kind q = .orNode cs) :
    pmfExpect (B.rpOrHat h k) (fun st => ((st q).card : ℝ)) =
      (B.minChildProb h cs : ℝ) * ((B.mods q).card : ℝ) :=
  B.expect_card_of_prob_mem (B.rpOrHat h k)
    (fun _ hst => B.rpOrHat_support_subset h k hst q)
    (fun _ hα => B.prob_mem_rpOrHat hV hl hk hα)

/-! ### Lemma 6 (`lemma:proba_second_order`, `main.tex:503-512` and Appendix A.2) -/

/-- Factored `∨`-layer hat step of Lemma 6, shared by both `prob_mem_both_rpLayer_le` and
`prob_mem_both_rpOrHat_le`. -/
private theorem prob_mem_both_rpOrHat_step (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} {k : ℕ}
    (hV : B.ValidTableUpTo (2 * k + 1) h)
    (hPrev : ∀ {u u' : Fin B.numNodes} {β β' : PartialAssign n},
      B.layer u = 2 * k + 1 → B.layer u' = 2 * k + 1 → β ∈ B.mods u → β' ∈ B.mods u' →
      ((B.rpLayer h (2 * k + 1)).toOuterMeasure {st | β ∈ st u ∧ β' ∈ st u'}).toReal ≤
        (h u : ℝ) * (h u' : ℝ) /
          (h (DerivPath.lcpn (B.derivationPath u β) (B.derivationPath u' β')) : ℝ))
    {q q' : Fin B.numNodes} {cs cs' : List (Fin B.numNodes)}
    (hl : B.layer q = 2 * k + 2) (hl' : B.layer q' = 2 * k + 2)
    (hk : B.kind q = .orNode cs) (hk' : B.kind q' = .orNode cs')
    {α α' : PartialAssign n} (hα : α ∈ B.mods q) (hα' : α' ∈ B.mods q')
    (hne : ¬(q = q' ∧ α = α')) :
    ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q'}).toReal ≤
      (B.minChildProb h cs : ℝ) * (B.minChildProb h cs' : ℝ) /
        (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q' α')) : ℝ) := by
  obtain ⟨_, hno0_cs⟩ := B.isZeroReduced.2 q cs hk
  obtain ⟨_, hno0_cs'⟩ := B.isZeroReduced.2 q' cs' hk'
  have hlt1 : B.firstChildIdx cs α < cs.length :=
    (B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)).choose
  have hlt2 : B.firstChildIdx cs' α' < cs'.length :=
    (B.firstChildIdx_spec ((B.mem_mods_orNode hk' α').mp hα')).choose
  let c1 := cs[B.firstChildIdx cs α]'hlt1
  let c2 := cs'[B.firstChildIdx cs' α']'hlt2
  have hc1_mod : α ∈ B.mods c1 :=
    (B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)).choose_spec.1
  have hc2_mod : α' ∈ B.mods c2 :=
    (B.firstChildIdx_spec ((B.mem_mods_orNode hk' α').mp hα')).choose_spec.1
  have hc1_mem : c1 ∈ cs := List.getElem_mem hlt1
  have hc2_mem : c2 ∈ cs' := List.getElem_mem hlt2
  have hc1_layer : B.layer c1 = 2 * k + 1 := by
    have := B.layer_child_of_orNode hk hc1_mem; omega
  have hc2_layer : B.layer c2 = 2 * k + 1 := by
    have := B.layer_child_of_orNode hk' hc2_mem; omega
  have hρ1_pos : 0 < (B.minChildProb h cs : ℝ) := by
    exact_mod_cast B.minChildProb_pos_of_valid hV hk (by omega)
  have hρ2_pos : 0 < (B.minChildProb h cs' : ℝ) := by
    exact_mod_cast B.minChildProb_pos_of_valid hV hk' (by omega)
  have hc1_pos : 0 < (h c1 : ℝ) := by
    exact_mod_cast (hV.2.1 c1 (fun h0 => hno0_cs (h0 ▸ hc1_mem)) (by omega)).1
  have hc2_pos : 0 < (h c2 : ℝ) := by
    exact_mod_cast (hV.2.1 c2 (fun h0 => hno0_cs' (h0 ▸ hc2_mem)) (by omega)).1
  have hlcpn : DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q' α') =
      DerivPath.lcpn (B.derivationPath c1 α) (B.derivationPath c2 α') := by
    obtain ⟨_, hP1⟩ := B.derivationPath_orNode hk hα
    obtain ⟨_, hP2⟩ := B.derivationPath_orNode hk' hα'
    rw [hP1, hP2]
    have spec1 := B.derivationPath_spec c1 hc1_mod
    have spec2 := B.derivationPath_spec c2 hc2_mod
    refine DerivPath.lcpn_append_of_ne _ _ (2 * k + 1) (by rw [spec1.1, hc1_layer])
      (by rw [spec1.2.1, hc1_layer]) (by rw [spec2.1, hc2_layer])
      (by rw [spec2.2.1, hc2_layer]) (spec1.2.2.1.trans spec2.2.2.1.symm)
      q q' (.orIdx (B.firstChildIdx cs α)) (.orIdx (B.firstChildIdx cs' α'))
      fun hPeq ⟨hqq', hidx⟩ => ?_
    have hidx' : B.firstChildIdx cs α = B.firstChildIdx cs' α' := EdgeTag.orIdx.inj hidx
    subst hqq'
    rw [hk] at hk'
    cases hk'
    have hc_eq : c1 = c2 := by simp [c1, c2, hidx']
    have hα_eq : α = α' :=
      B.derivationPath_injective hc1_mod (hc_eq ▸ hc2_mod) (hc_eq ▸ hPeq)
    exact hne ⟨rfl, hα_eq⟩
  rw [rpOrHat, toOuterMeasure_bind_toReal]
  have hstep1 : ∀ st ∈ (B.rpLayer h (2 * k + 1)).support,
      ((B.rpStepEvenHat h k st).toOuterMeasure {st' | α ∈ st' q ∧ α' ∈ st' q'}).toReal =
        (if α ∈ st c1 ∧ α' ∈ st c2 then (1 : ℝ) else 0) *
          (((B.minChildProb h cs : ℝ) / (h c1 : ℝ)) *
            ((B.minChildProb h cs' : ℝ) / (h c2 : ℝ))) := by
    intro st hst
    have hsub := B.rpLayer_support_subset h (2 * k + 1) hst
    by_cases hqq' : q = q'
    · subst hqq'
      have hneα : α ≠ α' := fun hEq => hne ⟨rfl, hEq⟩
      rw [hk] at hk'
      cases hk'
      rw [rpStepEvenHat, prob_pi_coord _ q (fun S => α ∈ S ∧ α' ∈ S)]
      simp only [hl, ↓reduceIte]
      have hVprev : B.ValidTableUpTo (B.layer q - 1) h := by simpa [hl] using hV
      rw [B.prob_mem_both_rpOrHatNode hk hVprev hsub hα hα' hneα]
      exact ite_eq_ite_mul _
    · rw [rpStepEvenHat, prob_pi_two_coords _ hqq' (fun S => α ∈ S) (fun S => α' ∈ S)]
      simp only [hl, hl', ↓reduceIte]
      have hV1 : B.ValidTableUpTo (B.layer q - 1) h := by simpa [hl] using hV
      have hV2 : B.ValidTableUpTo (B.layer q' - 1) h := by simpa [hl'] using hV
      rw [B.prob_mem_rpOrHatNode hk hV1 hsub hα, B.prob_mem_rpOrHatNode hk' hV2 hsub hα']
      exact ite_mul_ite_and _ _
  have hsum1 : ∑ st, ((B.rpLayer h (2 * k + 1)) st).toReal *
        ((B.rpStepEvenHat h k st).toOuterMeasure {st' | α ∈ st' q ∧ α' ∈ st' q'}).toReal =
      ((B.rpLayer h (2 * k + 1)).toOuterMeasure {st | α ∈ st c1 ∧ α' ∈ st c2}).toReal *
        (((B.minChildProb h cs : ℝ) / (h c1 : ℝ)) *
          ((B.minChildProb h cs' : ℝ) / (h c2 : ℝ))) := by
    rw [toOuterMeasure_pred_toReal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun st _ => ?_
    by_cases hst : st ∈ (B.rpLayer h (2 * k + 1)).support
    · rw [hstep1 st hst]; ring
    · have hz : B.rpLayer h (2 * k + 1) st = 0 := by simpa [PMF.mem_support_iff] using hst
      simp [hz]
  rw [hsum1, hlcpn]
  have hih := hPrev hc1_layer hc2_layer hc1_mod hc2_mod
  have hfac1 : 0 ≤ ((B.minChildProb h cs : ℝ) / (h c1 : ℝ)) *
      ((B.minChildProb h cs' : ℝ) / (h c2 : ℝ)) := by positivity
  calc ((B.rpLayer h (2 * k + 1)).toOuterMeasure {st | α ∈ st c1 ∧ α' ∈ st c2}).toReal *
        (((B.minChildProb h cs : ℝ) / (h c1 : ℝ)) *
          ((B.minChildProb h cs' : ℝ) / (h c2 : ℝ)))
      ≤ ((h c1 : ℝ) * (h c2 : ℝ) /
          (h (DerivPath.lcpn (B.derivationPath c1 α) (B.derivationPath c2 α')) : ℝ)) *
        (((B.minChildProb h cs : ℝ) / (h c1 : ℝ)) *
          ((B.minChildProb h cs' : ℝ) / (h c2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hih hfac1
    _ = (B.minChildProb h cs : ℝ) * (B.minChildProb h cs' : ℝ) /
        (h (DerivPath.lcpn (B.derivationPath c1 α) (B.derivationPath c2 α')) : ℝ) := by
        field_simp [hc1_pos.ne', hc2_pos.ne']

/-- **Lemma 6 (`lemma:proba_second_order`, Appendix A.2, `main.tex:1104-1178`)** — stronger
same-layer joint probability bound across all pairs `(q, α), (q', α')` in layer `i`. -/
theorem prob_mem_both_rpLayer_le (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} :
    ∀ (i : ℕ), B.ValidTableUpTo i h →
    ∀ {q q' : Fin B.numNodes} {α α' : PartialAssign n},
      B.layer q = i → B.layer q' = i → α ∈ B.mods q → α' ∈ B.mods q' →
      ((B.rpLayer h i).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q'}).toReal ≤
        (h q : ℝ) * (h q' : ℝ) /
          (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q' α')) : ℝ)
  | i, hV, q, q', α, α', hl, hl', hα, hα' => by
    have hq_pos : 0 < (h q : ℝ) := by
      have hne0 : q ≠ B.zeroSink := fun h0 => by rw [h0, B.mods_zeroSink] at hα; simp at hα
      exact_mod_cast (hV.2.1 q hne0 (le_of_eq hl)).1
    have hq'_pos : 0 < (h q' : ℝ) := by
      have hne0 : q' ≠ B.zeroSink := fun h0 => by rw [h0, B.mods_zeroSink] at hα'; simp at hα'
      exact_mod_cast (hV.2.1 q' hne0 (le_of_eq hl')).1
    by_cases hsame : q = q' ∧ α = α'
    · rcases hsame with ⟨rfl, rfl⟩
      rw [B.lcpn_self_derivationPath hα]
      have hset : {st : SampleState B | α ∈ st q ∧ α ∈ st q} = {st | α ∈ st q} := by ext; simp
      rw [hset, B.prob_mem_rpLayer i hV hl hα]
      exact le_of_eq (by field_simp [hq_pos.ne'])
    cases i with
    | zero =>
      exfalso
      obtain ⟨rfl, rfl⟩ := B.eq_oneSink_of_layer_zero hl hα
      obtain ⟨rfl, rfl⟩ := B.eq_oneSink_of_layer_zero hl' hα'
      exact hsame ⟨rfl, rfl⟩
    | succ i' =>
      by_cases hmod : i' % 2 = 0
      · obtain ⟨k, hk_eq⟩ : ∃ k, i' = 2 * k := ⟨i' / 2, by omega⟩
        subst hk_eq
        rw [B.rpLayer_odd]
        obtain ⟨x, q1, q0, hk⟩ := B.exists_decision_of_layer_odd hl
        obtain ⟨y, q1', q0', hk'⟩ := B.exists_decision_of_layer_odd hl'
        obtain ⟨hαx, hqb_ne0, hβ_mod⟩ := B.eraseAssign_mem_mods_child hk hα
        obtain ⟨hα'y, hqc_ne0, hβ'_mod⟩ := B.eraseAssign_mem_mods_child hk' hα'
        set b := toTotalAssign α x
        set c := toTotalAssign α' y
        set qb := if b then q1 else q0
        set qc := if c then q1' else q0'
        set β := eraseAssign α x
        set β' := eraseAssign α' y
        have hqb_mem : qb = q1 ∨ qb = q0 := by dsimp only [qb]; cases b <;> simp
        have hqc_mem : qc = q1' ∨ qc = q0' := by dsimp only [qc]; cases c <;> simp
        have hqb_layer : B.layer qb = 2 * k := by
          have := B.layer_child_of_decision hk hqb_mem hqb_ne0; omega
        have hqc_layer : B.layer qc = 2 * k := by
          have := B.layer_child_of_decision hk' hqc_mem hqc_ne0; omega
        have hqb_pos : 0 < (h qb : ℝ) := by exact_mod_cast (hV.2.1 qb hqb_ne0 (by omega)).1
        have hqc_pos : 0 < (h qc : ℝ) := by exact_mod_cast (hV.2.1 qc hqc_ne0 (by omega)).1
        have hlcpn : DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q' α') =
            DerivPath.lcpn (B.derivationPath qb β) (B.derivationPath qc β') := by
          rw [B.derivationPath_decision hk α, B.derivationPath_decision hk' α']
          have spec1 := B.derivationPath_spec qb hβ_mod
          have spec2 := B.derivationPath_spec qc hβ'_mod
          refine DerivPath.lcpn_append_of_ne _ _ (2 * k) (by rw [spec1.1, hqb_layer])
            (by rw [spec1.2.1, hqb_layer]) (by rw [spec2.1, hqc_layer])
            (by rw [spec2.2.1, hqc_layer]) (spec1.2.2.1.trans spec2.2.2.1.symm)
            q q' (.dec b) (.dec c) fun hPeq ⟨hqq', hbc⟩ => ?_
          have hbc' : b = c := EdgeTag.dec.inj hbc
          subst hqq'
          rw [hk] at hk'
          cases hk'
          have hqb_eq : qb = qc := by simp [qb, qc, hbc']
          have hβ_eq : β = β' :=
            B.derivationPath_injective hβ_mod (hqb_eq ▸ hβ'_mod) (hqb_eq ▸ hPeq)
          have hα_eq : α = α' := by
            rw [← extendAssign_eraseAssign hαx, ← extendAssign_eraseAssign hα'y]
            change extendAssign β x b = extendAssign β' x c
            rw [hβ_eq, hbc']
          exact hsame ⟨rfl, hα_eq⟩
        have hstep : ∀ st ∈ (B.rpLayer h (2 * k)).support,
            ((B.rpStepOdd h k st).toOuterMeasure {st' | α ∈ st' q ∧ α' ∈ st' q'}).toReal =
              (if β ∈ st qb ∧ β' ∈ st qc then (1 : ℝ) else 0) *
                (((h q : ℝ) / (h qb : ℝ)) * ((h q' : ℝ) / (h qc : ℝ))) := by
          intro st hst
          have hsub := B.rpLayer_support_subset h (2 * k) hst
          by_cases hqq' : q = q'
          · subst hqq'
            have hneα : α ≠ α' := fun hEq => hsame ⟨rfl, hEq⟩
            rw [hk] at hk'
            cases hk'
            rw [rpStepOdd, prob_pi_coord _ q (fun S => α ∈ S ∧ α' ∈ S)]
            simp only [hl, ↓reduceIte]
            rw [B.prob_mem_both_rpDecNode hk (hl ▸ hV) hsub hα hα' hneα]
            exact ite_eq_ite_mul _
          · rw [rpStepOdd, prob_pi_two_coords _ hqq' (fun S => α ∈ S) (fun S => α' ∈ S)]
            simp only [hl, hl', ↓reduceIte]
            rw [B.prob_mem_rpDecNode hk (hl ▸ hV) hsub hα,
              B.prob_mem_rpDecNode hk' (hl' ▸ hV) hsub hα']
            exact ite_mul_ite_and _ _
        rw [toOuterMeasure_bind_toReal]
        have hsum : ∑ st, ((B.rpLayer h (2 * k)) st).toReal *
              ((B.rpStepOdd h k st).toOuterMeasure {st' | α ∈ st' q ∧ α' ∈ st' q'}).toReal =
            ((B.rpLayer h (2 * k)).toOuterMeasure {st | β ∈ st qb ∧ β' ∈ st qc}).toReal *
              (((h q : ℝ) / (h qb : ℝ)) * ((h q' : ℝ) / (h qc : ℝ))) := by
          rw [toOuterMeasure_pred_toReal, Finset.sum_mul]
          refine Finset.sum_congr rfl fun st _ => ?_
          by_cases hst : st ∈ (B.rpLayer h (2 * k)).support
          · rw [hstep st hst]; ring
          · have hz : B.rpLayer h (2 * k) st = 0 := by simpa [PMF.mem_support_iff] using hst
            simp [hz]
        rw [hsum, hlcpn]
        have hih := B.prob_mem_both_rpLayer_le (2 * k) (hV.mono (by omega))
          hqb_layer hqc_layer hβ_mod hβ'_mod
        have hfac_nonneg : 0 ≤ ((h q : ℝ) / (h qb : ℝ)) * ((h q' : ℝ) / (h qc : ℝ)) := by
          positivity
        calc ((B.rpLayer h (2 * k)).toOuterMeasure {st | β ∈ st qb ∧ β' ∈ st qc}).toReal *
              (((h q : ℝ) / (h qb : ℝ)) * ((h q' : ℝ) / (h qc : ℝ)))
            ≤ ((h qb : ℝ) * (h qc : ℝ) /
                (h (DerivPath.lcpn (B.derivationPath qb β) (B.derivationPath qc β')) : ℝ)) *
              (((h q : ℝ) / (h qb : ℝ)) * ((h q' : ℝ) / (h qc : ℝ))) :=
              mul_le_mul_of_nonneg_right hih hfac_nonneg
          _ = (h q : ℝ) * (h q' : ℝ) /
              (h (DerivPath.lcpn (B.derivationPath qb β) (B.derivationPath qc β')) : ℝ) := by
              field_simp [hqb_pos.ne', hqc_pos.ne']
      · obtain ⟨k, hk_eq⟩ : ∃ k, i' = 2 * k + 1 := ⟨i' / 2, by omega⟩
        subst hk_eq
        rw [B.rpLayer_even]
        obtain ⟨cs, hk⟩ := B.exists_orNode_of_layer_even_pos hl
        obtain ⟨cs', hk'⟩ := B.exists_orNode_of_layer_even_pos hl'
        have hρ1_pos : 0 < (B.minChildProb h cs : ℝ) := by
          exact_mod_cast B.minChildProb_pos_of_valid hV hk (by omega)
        have hρ2_pos : 0 < (B.minChildProb h cs' : ℝ) := by
          exact_mod_cast B.minChildProb_pos_of_valid hV hk' (by omega)
        have hhat_bound := B.prob_mem_both_rpOrHat_step (hV.mono (by omega))
          (B.prob_mem_both_rpLayer_le (2 * k + 1) (hV.mono (by omega)))
          hl hl' hk hk' hα hα' hsame
        rw [toOuterMeasure_bind_toReal]
        have hstep2 : ∀ st,
            ((B.rpStepEvenFinal h k st).toOuterMeasure {st' | α ∈ st' q ∧ α' ∈ st' q'}).toReal =
              (if α ∈ st q ∧ α' ∈ st q' then (1 : ℝ) else 0) *
                (((h q : ℝ) / (B.minChildProb h cs : ℝ)) *
                  ((h q' : ℝ) / (B.minChildProb h cs' : ℝ))) := by
          intro st
          by_cases hqq' : q = q'
          · subst hqq'
            have hneα : α ≠ α' := fun hEq => hsame ⟨rfl, hEq⟩
            rw [hk] at hk'
            cases hk'
            rw [rpStepEvenFinal, prob_pi_coord _ q (fun S => α ∈ S ∧ α' ∈ S)]
            simp only [hl, ↓reduceIte]
            rw [B.prob_mem_both_rpOrFinalNode hk (hl ▸ hV) st hneα]
            exact ite_eq_ite_mul _
          · rw [rpStepEvenFinal, prob_pi_two_coords _ hqq' (fun S => α ∈ S) (fun S => α' ∈ S)]
            simp only [hl, hl', ↓reduceIte]
            rw [B.prob_mem_rpOrFinalNode hk (hl ▸ hV) st α,
              B.prob_mem_rpOrFinalNode hk' (hl' ▸ hV) st α']
            exact ite_mul_ite_and _ _
        have hsum2 : ∑ st, ((B.rpOrHat h k) st).toReal *
              ((B.rpStepEvenFinal h k st).toOuterMeasure {st' | α ∈ st' q ∧ α' ∈ st' q'}).toReal =
            ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q'}).toReal *
              (((h q : ℝ) / (B.minChildProb h cs : ℝ)) *
                ((h q' : ℝ) / (B.minChildProb h cs' : ℝ))) := by
          rw [toOuterMeasure_pred_toReal, Finset.sum_mul]
          refine Finset.sum_congr rfl fun st _ => ?_
          rw [hstep2 st]; ring
        rw [hsum2]
        have hfac2 : 0 ≤ ((h q : ℝ) / (B.minChildProb h cs : ℝ)) *
            ((h q' : ℝ) / (B.minChildProb h cs' : ℝ)) := by positivity
        calc ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q'}).toReal *
              (((h q : ℝ) / (B.minChildProb h cs : ℝ)) *
                ((h q' : ℝ) / (B.minChildProb h cs' : ℝ)))
            ≤ ((B.minChildProb h cs : ℝ) * (B.minChildProb h cs' : ℝ) /
                (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q' α')) : ℝ)) *
              (((h q : ℝ) / (B.minChildProb h cs : ℝ)) *
                ((h q' : ℝ) / (B.minChildProb h cs' : ℝ))) :=
              mul_le_mul_of_nonneg_right hhat_bound hfac2
          _ = (h q : ℝ) * (h q' : ℝ) /
              (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q' α')) : ℝ) := by
              field_simp [hρ1_pos.ne', hρ2_pos.ne']

/-- **Lemma 6 (`lemma:proba_second_order`, `main.tex:509-511`)** — joint hat-set bound for
distinct pairs `(q, α) ≠ (q', α')` at `∨`-layer `2k + 2` (under `ValidTableUpTo (2k + 1)`). -/
theorem prob_mem_both_rpOrHat_le (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} {k : ℕ}
    (hV : B.ValidTableUpTo (2 * k + 1) h)
    {q q' : Fin B.numNodes} {cs cs' : List (Fin B.numNodes)}
    (hl : B.layer q = 2 * k + 2) (hl' : B.layer q' = 2 * k + 2)
    (hk : B.kind q = .orNode cs) (hk' : B.kind q' = .orNode cs')
    {α α' : PartialAssign n} (hα : α ∈ B.mods q) (hα' : α' ∈ B.mods q')
    (hne : ¬(q = q' ∧ α = α')) :
    ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q'}).toReal ≤
      (B.minChildProb h cs : ℝ) * (B.minChildProb h cs' : ℝ) /
        (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q' α')) : ℝ) :=
  B.prob_mem_both_rpOrHat_step hV (B.prob_mem_both_rpLayer_le (2 * k + 1) hV)
    hl hl' hk hk' hα hα' hne

/-- **Lemma 6 (`lemma:proba_second_order`, `main.tex:506`)** in conditional-probability form:
`Pr[α ∈ 𝔖_{h,t}(q) | α' ∈ 𝔖_{h,t}(q)] ≤ t / t*` where `t* = h(lcpn(path(α, q), path(α', q)))`. -/
theorem prob_mem_cond_rpLayer_le (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} {i : ℕ}
    (hV : B.ValidTableUpTo i h) {q : Fin B.numNodes} (hl : B.layer q = i)
    {α α' : PartialAssign n} (hα : α ∈ B.mods q) (hα' : α' ∈ B.mods q) :
    ((B.rpLayer h i).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q}).toReal /
      ((B.rpLayer h i).toOuterMeasure {st | α' ∈ st q}).toReal ≤
      (h q : ℝ) / (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α')) : ℝ) := by
  have hq_ne0 : q ≠ B.zeroSink := fun h0 => by rw [h0, B.mods_zeroSink] at hα; simp at hα
  have hq_pos : 0 < (h q : ℝ) := by exact_mod_cast (hV.2.1 q hq_ne0 (le_of_eq hl)).1
  rw [B.prob_mem_rpLayer i hV hl hα', div_le_iff₀ hq_pos]
  have hle := B.prob_mem_both_rpLayer_le i hV hl hl hα hα'
  calc ((B.rpLayer h i).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q}).toReal
      ≤ (h q : ℝ) * (h q : ℝ) /
          (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α')) : ℝ) := hle
    _ = (h q : ℝ) /
          (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α')) : ℝ) * (h q : ℝ) := by
          ring

/-- **Lemma 6 (`lemma:proba_second_order`, `main.tex:510`)** in conditional-probability form for
`∨`-node hat sets: `Pr[α ∈ 𝔖̂_h(q) | α' ∈ 𝔖̂_h(q)] ≤ min(h(q_j)) / t*`. -/
theorem prob_mem_cond_rpOrHat_le (B : NormalNFBDD n) {h : Fin B.numNodes → ℚ} {k : ℕ}
    (hV : B.ValidTableUpTo (2 * k + 1) h) {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hl : B.layer q = 2 * k + 2) (hk : B.kind q = .orNode cs)
    {α α' : PartialAssign n} (hα : α ∈ B.mods q) (hα' : α' ∈ B.mods q) (hne : α ≠ α') :
    ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q}).toReal /
      ((B.rpOrHat h k).toOuterMeasure {st | α' ∈ st q}).toReal ≤
      (B.minChildProb h cs : ℝ) /
        (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α')) : ℝ) := by
  have hρ_pos : 0 < (B.minChildProb h cs : ℝ) := by
    exact_mod_cast B.minChildProb_pos_of_valid hV hk (by omega)
  rw [B.prob_mem_rpOrHat hV hl hk hα', div_le_iff₀ hρ_pos]
  have hle := B.prob_mem_both_rpOrHat_le hV hl hl hk hk hα hα' (fun h => hne h.2)
  calc ((B.rpOrHat h k).toOuterMeasure {st | α ∈ st q ∧ α' ∈ st q}).toReal
      ≤ (B.minChildProb h cs : ℝ) * (B.minChildProb h cs : ℝ) /
          (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α')) : ℝ) := hle
    _ = (B.minChildProb h cs : ℝ) /
          (h (DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α')) : ℝ) *
          (B.minChildProb h cs : ℝ) := by ring

end NormalNFBDD

end Papers.arxiv_2406_16515
