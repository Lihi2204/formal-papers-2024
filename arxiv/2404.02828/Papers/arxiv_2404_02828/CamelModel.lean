module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "A camel with a less
   strict diet", arXiv:2404.02828 (v1), https://arxiv.org/abs/2404.02828v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Basic
public import Papers.arxiv_2404_02828.Potential

/-!
# Operational Model and Potential Monotonicity (`arXiv:2404.02828v1`, Section 1)

This module formalizes the operational semantics of the generalized camel-banana problem (back
capacity $B$ and stomach capacity $2$), David Klarner's original camel-banana problem (back
capacity $1$ and stomach capacity $1$), the state potential $P_B$, and Lemma 1.1 of Michiel
de Bondt, *"A camel with a less strict diet"*, `arXiv:2404.02828v1`.

## Main declarations

* `CamelState`, `CamelStep`, `CamelTrace`: Operational semantics of the $(B, 2)$-camel,
  including fractional initial supply $N \ge 0$ (`initialState`), cumulative distance walked
  (`CamelTrace.walkDist`), maximum desert penetration (`CamelTrace.maxPos`), and reachability
  predicates (`CanReach`, `CanRoundTrip`, `CanDeliverRoundTrip`, `CanRoundTripUncounted`).
* `OrigCamelState`, `OrigCamelStep`, `OrigCamelTrace`, `OrigCanReach`: Operational semantics of
  the original camel-banana problem (back capacity $1$, stomach capacity $1$).
* `statePotential`, `first_checkpoint_potential_le`, `statePotential_le_of_mile`: The state
  potential $P_B$ and Lemma 1.1 establishing that $P_B$ cannot increase over any $1$-mile
  interval between unit-stomach states.

## Source correspondence

* Section 1, p. 2–3: Operational rules, potential $P_B$, Lemma 1.1 (`statePotential_le_of_mile`),
  and fractional initial supply bound (`first_checkpoint_potential_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Operational model of the generalized camel-banana problem -/

/-- State of the camel with back capacity $B$ and stomach capacity $2$. -/
@[ext]
structure CamelState where
  /-- Current position in the desert (miles from the desert border $0$). -/
  pos : ℝ
  /-- Current amount of banana fuel in the camel's stomach ($0 \le \text{stomach} \le 2$). -/
  stomach : ℝ
  /-- Number of whole bananas carried on the camel's back ($0 \le \text{back} \le B$). -/
  back : ℕ
  /-- Number of whole bananas stored at each position in the desert. -/
  stocks : ℝ →₀ ℕ

/-- Invariant asserting that a `CamelState` respects capacity and non-negativity bounds. -/
@[expose] def CamelState.Valid (B : ℕ) (s : CamelState) : Prop :=
  0 ≤ s.pos ∧ 0 ≤ s.stomach ∧ s.stomach ≤ 2 ∧ s.back ≤ B ∧
  ∀ x ∈ s.stocks.support, 0 ≤ x

@[simp]
lemma CamelState.valid_iff (B : ℕ) (s : CamelState) :
    s.Valid B ↔ 0 ≤ s.pos ∧ 0 ≤ s.stomach ∧ s.stomach ≤ 2 ∧ s.back ≤ B ∧
      ∀ x ∈ s.stocks.support, 0 ≤ x :=
  Iff.rfl

/-- Total number of whole bananas in stocks across all desert positions. -/
@[expose] noncomputable def CamelState.totalStocks (s : CamelState) : ℕ :=
  s.stocks.sum (fun _ n ↦ n)

@[simp]
lemma CamelState.totalStocks_def (s : CamelState) :
    s.totalStocks = s.stocks.sum (fun _ n ↦ n) :=
  rfl

/-- Total whole bananas (on back plus in desert stocks). -/
@[expose] noncomputable def CamelState.totalBananas (s : CamelState) : ℕ :=
  s.back + s.totalStocks

@[simp]
lemma CamelState.totalBananas_def (s : CamelState) :
    s.totalBananas = s.back + s.totalStocks :=
  rfl

/-- Total remaining fuel in the system (stomach plus back plus desert stocks). -/
@[expose] noncomputable def CamelState.totalFuel (s : CamelState) : ℝ :=
  s.stomach + (s.totalBananas : ℝ)

@[simp]
lemma CamelState.totalFuel_def (s : CamelState) :
    s.totalFuel = s.stomach + (s.totalBananas : ℝ) :=
  rfl

/-- Initial state with supply $N \ge 0$ at the desert border $0$: $\lfloor N \rfloor_+$ whole
bananas at position $0$ and $N - \lfloor N \rfloor_+$ fuel in stomach. -/
@[expose] noncomputable def initialState (N : ℝ) : CamelState where
  pos := 0
  stomach := N - ⌊N⌋₊
  back := 0
  stocks := Finsupp.single 0 ⌊N⌋₊

@[simp] lemma initialState_pos (N : ℝ) : (initialState N).pos = 0 := rfl
@[simp] lemma initialState_stomach (N : ℝ) : (initialState N).stomach = N - ⌊N⌋₊ := rfl
@[simp] lemma initialState_back (N : ℝ) : (initialState N).back = 0 := rfl
@[simp] lemma initialState_stocks (N : ℝ) : (initialState N).stocks = Finsupp.single 0 ⌊N⌋₊ := rfl

lemma initialState_valid (B : ℕ) {N : ℝ} (hN : 0 ≤ N) :
    (initialState N).Valid B := by
  refine ⟨le_rfl, sub_nonneg.mpr (Nat.floor_le hN), ?_, Nat.zero_le B, ?_⟩
  · have hlt : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
    simp only [initialState]
    linarith
  · intro x hx
    have := Finsupp.support_single_subset hx
    simp only [Finset.mem_singleton] at this
    subst this
    exact le_rfl

lemma initialState_totalFuel (N : ℝ) :
    (initialState N).totalFuel = N := by
  unfold CamelState.totalFuel CamelState.totalBananas CamelState.totalStocks initialState
  simp [Finsupp.sum_single_index]

/-- Single elementary transition of the camel with back capacity $B$ and stomach capacity $2$. -/
inductive CamelStep (B : ℕ) : CamelState → CamelState → Type where
  /-- Drop $k$ bananas from the camel's back into the stock at its current position. -/
  | drop (s : CamelState) (k : ℕ) (hk : k ≤ s.back) :
      CamelStep B s { s with back := s.back - k, stocks := s.stocks + Finsupp.single s.pos k }
  /-- Pick up $k$ bananas from the stock at the camel's current position onto its back. -/
  | pickUp (s : CamelState) (k : ℕ) (hk : s.back + k ≤ B) (hs : k ≤ s.stocks s.pos) :
      CamelStep B s { s with back := s.back + k, stocks := s.stocks - Finsupp.single s.pos k }
  /-- Eat $1$ banana from the camel's back when stomach fuel is at most $1$. -/
  | eatFromBack (s : CamelState) (hst : s.stomach ≤ 1) (hb : 1 ≤ s.back) :
      CamelStep B s { s with back := s.back - 1, stomach := s.stomach + 1 }
  /-- Eat $1$ banana from the stock at the camel's current position when stomach fuel is $\le 1$. -/
  | eatFromStock (s : CamelState) (hst : s.stomach ≤ 1) (hs : 1 ≤ s.stocks s.pos) :
      CamelStep B s { s with stocks := s.stocks - Finsupp.single s.pos 1, stomach := s.stomach + 1 }
  /-- Walk in a straight line to $x' \ge 0$, consuming $|x' - \text{pos}|$ stomach fuel. -/
  | walk (s : CamelState) (x' : ℝ) (hx' : 0 ≤ x') (hd : |x' - s.pos| ≤ s.stomach) :
      CamelStep B s { s with pos := x', stomach := s.stomach - |x' - s.pos| }

/-- Distance walked in a single elementary transition. -/
@[expose] def CamelStep.dist {B : ℕ} {s₁ s₂ : CamelState} (h : CamelStep B s₁ s₂) : ℝ :=
  CamelStep.casesOn (motive := fun _ _ ↦ ℝ) h
    (fun _ _ ↦ 0)
    (fun _ _ _ ↦ 0)
    (fun _ _ ↦ 0)
    (fun _ _ ↦ 0)
    (fun x' _ _ ↦ |x' - s₁.pos|)

/-- Number of bananas eaten in a single elementary transition ($0$ or $1$). -/
@[expose] def CamelStep.eaten {B : ℕ} {s₁ s₂ : CamelState} (h : CamelStep B s₁ s₂) : ℕ :=
  CamelStep.casesOn (motive := fun _ _ ↦ ℕ) h
    (fun _ _ ↦ 0)
    (fun _ _ _ ↦ 0)
    (fun _ _ ↦ 1)
    (fun _ _ ↦ 1)
    (fun _ _ _ ↦ 0)

@[simp] lemma CamelStep.dist_drop {B : ℕ} (s : CamelState) (k : ℕ) (hk : k ≤ s.back) :
    (CamelStep.drop (B := B) s k hk).dist = 0 := rfl

@[simp] lemma CamelStep.dist_pickUp {B : ℕ} (s : CamelState) (k : ℕ) (hk : s.back + k ≤ B)
    (hs : k ≤ s.stocks s.pos) :
    (CamelStep.pickUp (B := B) s k hk hs).dist = 0 := rfl

@[simp] lemma CamelStep.dist_eatFromBack {B : ℕ} (s : CamelState) (hst : s.stomach ≤ 1)
    (hb : 1 ≤ s.back) :
    (CamelStep.eatFromBack (B := B) s hst hb).dist = 0 := rfl

@[simp] lemma CamelStep.dist_eatFromStock {B : ℕ} (s : CamelState) (hst : s.stomach ≤ 1)
    (hs : 1 ≤ s.stocks s.pos) :
    (CamelStep.eatFromStock (B := B) s hst hs).dist = 0 := rfl

@[simp] lemma CamelStep.dist_walk {B : ℕ} (s : CamelState) (x' : ℝ) (hx' : 0 ≤ x')
    (hd : |x' - s.pos| ≤ s.stomach) :
    (CamelStep.walk (B := B) s x' hx' hd).dist = |x' - s.pos| := rfl

@[simp] lemma CamelStep.eaten_drop {B : ℕ} (s : CamelState) (k : ℕ) (hk : k ≤ s.back) :
    (CamelStep.drop (B := B) s k hk).eaten = 0 := rfl

@[simp] lemma CamelStep.eaten_pickUp {B : ℕ} (s : CamelState) (k : ℕ) (hk : s.back + k ≤ B)
    (hs : k ≤ s.stocks s.pos) :
    (CamelStep.pickUp (B := B) s k hk hs).eaten = 0 := rfl

@[simp] lemma CamelStep.eaten_eatFromBack {B : ℕ} (s : CamelState) (hst : s.stomach ≤ 1)
    (hb : 1 ≤ s.back) :
    (CamelStep.eatFromBack (B := B) s hst hb).eaten = 1 := rfl

@[simp] lemma CamelStep.eaten_eatFromStock {B : ℕ} (s : CamelState) (hst : s.stomach ≤ 1)
    (hs : 1 ≤ s.stocks s.pos) :
    (CamelStep.eatFromStock (B := B) s hst hs).eaten = 1 := rfl

@[simp] lemma CamelStep.eaten_walk {B : ℕ} (s : CamelState) (x' : ℝ) (hx' : 0 ≤ x')
    (hd : |x' - s.pos| ≤ s.stomach) :
    (CamelStep.walk (B := B) s x' hx' hd).eaten = 0 := rfl

lemma CamelStep.valid {B : ℕ} {s₁ s₂ : CamelState} (hv : s₁.Valid B) (h : CamelStep B s₁ s₂) :
    s₂.Valid B := by
  rcases hv with ⟨hpos, hst0, hst2, hb, hsup⟩
  cases h with
  | drop k hk =>
    refine ⟨hpos, hst0, hst2, Nat.sub_le_of_le_add (by omega), ?_⟩
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx1 | hx2
    · exact hsup x hx1
    · have := Finsupp.support_single_subset hx2
      simp only [Finset.mem_singleton] at this
      rwa [this]
  | pickUp k hk hs =>
    refine ⟨hpos, hst0, hst2, hk, ?_⟩
    intro x hx
    exact hsup x (Finsupp.support_tsub hx)
  | eatFromBack hst hb1 =>
    refine ⟨hpos, by linarith, by linarith, ?_, hsup⟩
    dsimp; omega
  | eatFromStock hst hs1 =>
    refine ⟨hpos, by linarith, by linarith, hb, ?_⟩
    intro x hx
    exact hsup x (Finsupp.support_tsub hx)
  | walk x' hx' hd =>
    exact ⟨hx', sub_nonneg.mpr hd, by linarith [abs_nonneg (x' - s₁.pos)], hb, hsup⟩

lemma CamelStep.totalFuel_eq {B : ℕ} {s₁ s₂ : CamelState} (h : CamelStep B s₁ s₂) :
    s₂.totalFuel + h.dist = s₁.totalFuel := by
  cases h with
  | drop k hk =>
    simp only [CamelStep.dist_drop]
    unfold CamelState.totalFuel CamelState.totalBananas CamelState.totalStocks
    have hsum : (s₁.stocks + Finsupp.single s₁.pos k).sum (fun _ n ↦ n) =
        s₁.stocks.sum (fun _ n ↦ n) + k := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    rw [hsum]
    have : s₁.back - k + (s₁.stocks.sum (fun _ n ↦ n) + k) =
        s₁.back + s₁.stocks.sum (fun _ n ↦ n) := by omega
    rw [this, add_zero]
  | pickUp k hk hs =>
    simp only [CamelStep.dist_pickUp]
    unfold CamelState.totalFuel CamelState.totalBananas CamelState.totalStocks
    have hsplit : s₁.stocks =
        (s₁.stocks - Finsupp.single s₁.pos k) + Finsupp.single s₁.pos k := by
      ext x
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hx : x = s₁.pos
      · subst hx; simp [Nat.sub_add_cancel hs]
      · simp [hx]
    have hsum : s₁.stocks.sum (fun _ n ↦ n) =
        (s₁.stocks - Finsupp.single s₁.pos k).sum (fun _ n ↦ n) + k := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    rw [hsum]
    have : s₁.back + k + (s₁.stocks - Finsupp.single s₁.pos k).sum (fun _ n ↦ n) =
        s₁.back + ((s₁.stocks - Finsupp.single s₁.pos k).sum (fun _ n ↦ n) + k) := by omega
    rw [this, add_zero]
  | eatFromBack hst hb1 =>
    simp only [CamelStep.dist_eatFromBack]
    unfold CamelState.totalFuel CamelState.totalBananas CamelState.totalStocks
    push_cast [Nat.cast_sub hb1]
    ring
  | eatFromStock hst hs1 =>
    simp only [CamelStep.dist_eatFromStock]
    unfold CamelState.totalFuel CamelState.totalBananas CamelState.totalStocks
    have hsplit : s₁.stocks =
        (s₁.stocks - Finsupp.single s₁.pos 1) + Finsupp.single s₁.pos 1 := by
      ext x
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hx : x = s₁.pos
      · subst hx; simp [Nat.sub_add_cancel hs1]
      · simp [hx]
    have hsum : s₁.stocks.sum (fun _ n ↦ n) =
        (s₁.stocks - Finsupp.single s₁.pos 1).sum (fun _ n ↦ n) + 1 := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    rw [hsum]
    push_cast
    ring
  | walk x' hx' hd =>
    simp only [CamelStep.dist_walk]
    unfold CamelState.totalFuel CamelState.totalBananas CamelState.totalStocks
    ring

/-- Multi-step itinerary of the camel from `s₁` to `s₂`. -/
inductive CamelTrace (B : ℕ) : CamelState → CamelState → Type where
  | nil (s : CamelState) : CamelTrace B s s
  | cons {s₁ s₂ s₃ : CamelState} (h : CamelStep B s₁ s₂) (t : CamelTrace B s₂ s₃) :
      CamelTrace B s₁ s₃

/-- Concatenation of two camel itineraries. -/
@[expose] def CamelTrace.append {B : ℕ} {s₁ s₂ s₃ : CamelState} :
    CamelTrace B s₁ s₂ → CamelTrace B s₂ s₃ → CamelTrace B s₁ s₃
  | .nil _, t₂ => t₂
  | .cons h t₁, t₂ => .cons h (t₁.append t₂)

@[simp]
lemma CamelTrace.append_nil {B : ℕ} {s₁ s₂ : CamelState} (t₂ : CamelTrace B s₁ s₂) :
    (CamelTrace.nil s₁).append t₂ = t₂ := rfl

@[simp]
lemma CamelTrace.append_cons {B : ℕ} {s₁ s₂ s₃ s₄ : CamelState}
    (h : CamelStep B s₁ s₂) (t₁ : CamelTrace B s₂ s₃) (t₂ : CamelTrace B s₃ s₄) :
    (CamelTrace.cons h t₁).append t₂ = .cons h (t₁.append t₂) := rfl

/-- Maximum position visited along a camel itinerary. -/
@[expose] noncomputable def CamelTrace.maxPos {B : ℕ} {s₁ s₂ : CamelState} : CamelTrace B s₁ s₂ → ℝ
  | .nil s => s.pos
  | .cons (s₁ := s₁) _ t => max s₁.pos t.maxPos

@[simp]
lemma CamelTrace.maxPos_nil {B : ℕ} (s : CamelState) :
    (CamelTrace.nil (B := B) s).maxPos = s.pos := rfl

@[simp]
lemma CamelTrace.maxPos_cons {B : ℕ} {s₁ s₂ s₃ : CamelState}
    (h : CamelStep B s₁ s₂) (t : CamelTrace B s₂ s₃) :
    (CamelTrace.cons h t).maxPos = max s₁.pos t.maxPos := rfl

/-- Cumulative distance walked along a camel itinerary. -/
@[expose] noncomputable def CamelTrace.walkDist {B : ℕ} {s₁ s₂ : CamelState} :
    CamelTrace B s₁ s₂ → ℝ
  | .nil _ => 0
  | .cons h t => h.dist + t.walkDist

@[simp]
lemma CamelTrace.walkDist_nil {B : ℕ} (s : CamelState) :
    (CamelTrace.nil (B := B) s).walkDist = 0 := rfl

@[simp]
lemma CamelTrace.walkDist_cons {B : ℕ} {s₁ s₂ s₃ : CamelState}
    (h : CamelStep B s₁ s₂) (t : CamelTrace B s₂ s₃) :
    (CamelTrace.cons h t).walkDist = h.dist + t.walkDist := rfl

/-- Total number of bananas eaten along a camel itinerary. -/
@[expose] def CamelTrace.eatenCount {B : ℕ} {s₁ s₂ : CamelState} : CamelTrace B s₁ s₂ → ℕ
  | .nil _ => 0
  | .cons h t => h.eaten + t.eatenCount

@[simp]
lemma CamelTrace.eatenCount_nil {B : ℕ} (s : CamelState) :
    (CamelTrace.nil (B := B) s).eatenCount = 0 := rfl

@[simp]
lemma CamelTrace.eatenCount_cons {B : ℕ} {s₁ s₂ s₃ : CamelState}
    (h : CamelStep B s₁ s₂) (t : CamelTrace B s₂ s₃) :
    (CamelTrace.cons h t).eatenCount = h.eaten + t.eatenCount := rfl

lemma CamelTrace.left_le_maxPos {B : ℕ} {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    s₁.pos ≤ t.maxPos := by
  cases t with
  | nil _ => exact le_rfl
  | cons _ _ => exact le_max_left _ _

lemma CamelTrace.right_le_maxPos {B : ℕ} {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    s₂.pos ≤ t.maxPos := by
  induction t with
  | nil _ => exact le_rfl
  | cons _ t ih => exact le_trans ih (le_max_right _ _)

lemma CamelTrace.maxPos_append {B : ℕ} {s₁ s₂ s₃ : CamelState}
    (t₁ : CamelTrace B s₁ s₂) (t₂ : CamelTrace B s₂ s₃) :
    (t₁.append t₂).maxPos = max t₁.maxPos t₂.maxPos := by
  induction t₁ with
  | nil _ =>
    simp [CamelTrace.append, CamelTrace.maxPos, t₂.left_le_maxPos]
  | cons _ t₁ ih =>
    simp [CamelTrace.append, CamelTrace.maxPos, ih, max_assoc]

lemma CamelTrace.walkDist_nonneg {B : ℕ} {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    0 ≤ t.walkDist := by
  induction t with
  | nil _ => exact le_rfl
  | cons h _ ih =>
    have hd : 0 ≤ h.dist := by
      cases h <;> simp [CamelStep.dist, abs_nonneg]
    exact add_nonneg hd ih

lemma CamelTrace.walkDist_append {B : ℕ} {s₁ s₂ s₃ : CamelState}
    (t₁ : CamelTrace B s₁ s₂) (t₂ : CamelTrace B s₂ s₃) :
    (t₁.append t₂).walkDist = t₁.walkDist + t₂.walkDist := by
  induction t₁ with
  | nil _ => simp [CamelTrace.append, CamelTrace.walkDist]
  | cons h t₁ ih => simp [CamelTrace.append, CamelTrace.walkDist, ih, add_assoc]

lemma CamelTrace.valid {B : ℕ} {s₁ s₂ : CamelState} (hv : s₁.Valid B) (t : CamelTrace B s₁ s₂) :
    s₂.Valid B := by
  induction t with
  | nil _ => exact hv
  | cons h _ ih => exact ih (h.valid hv)

lemma CamelTrace.totalFuel_eq {B : ℕ} {s₁ s₂ : CamelState} (t : CamelTrace B s₁ s₂) :
    s₂.totalFuel + t.walkDist = s₁.totalFuel := by
  induction t with
  | nil _ => simp [CamelTrace.walkDist]
  | cons h t ih =>
    simp only [CamelTrace.walkDist]
    linarith [h.totalFuel_eq]

/-- One-way desert reachability: starting with $N$ bananas at $0$, the camel can reach $c$. -/
@[expose] def CanReach (B : ℕ) (N c : ℝ) : Prop :=
  ∃ (s : CamelState) (t : CamelTrace B (initialState N) s), c ≤ t.maxPos

/-- Round-trip desert reachability: starting with $N$ bananas at $0$, the camel can reach position
$c$ and return to the desert border $0$. -/
@[expose] def CanRoundTrip (B : ℕ) (N c : ℝ) : Prop :=
  ∃ (s : CamelState) (t : CamelTrace B (initialState N) s), s.pos = 0 ∧ c ≤ t.maxPos

/-- Round-trip delivery reachability: starting with $N$ bananas at $0$, the camel can deposit at
least $1$ banana at position $c$ and return to the desert border $0$. -/
@[expose] def CanDeliverRoundTrip (B : ℕ) (N c : ℝ) : Prop :=
  ∃ (s : CamelState) (_t : CamelTrace B (initialState N) s), s.pos = 0 ∧ 1 ≤ s.stocks c

/-- Round-trip reachability when final fuel remaining in the camel's stomach at $0$ is not counted
as used fuel (Section 3, Theorem 3.6). -/
@[expose] def CanRoundTripUncounted (B : ℕ) (N c : ℝ) : Prop :=
  ∃ (N_init : ℝ) (s : CamelState) (t : CamelTrace B (initialState N_init) s),
    0 ≤ N_init ∧ s.pos = 0 ∧ N_init - s.stomach ≤ N ∧ c ≤ t.maxPos

/-! ### Original camel-banana problem ($B_{\mathrm{orig}} = 1$, stomach capacity $1$) -/

/-- State of the camel in David Klarner's original camel-banana problem
(back capacity $1$, stomach capacity $1$). -/
@[ext]
structure OrigCamelState where
  /-- Current position in the desert (miles from $0$). -/
  pos : ℝ
  /-- Current stomach fuel ($0 \le \text{stomach} \le 1$). -/
  stomach : ℝ
  /-- Bananas on back ($0$ or $1$). -/
  back : ℕ
  /-- Whole bananas stored at each desert position. -/
  stocks : ℝ →₀ ℕ

/-- Validity invariant for `OrigCamelState`. -/
@[expose] def OrigCamelState.Valid (s : OrigCamelState) : Prop :=
  0 ≤ s.pos ∧ 0 ≤ s.stomach ∧ s.stomach ≤ 1 ∧ s.back ≤ 1 ∧
  ∀ x ∈ s.stocks.support, 0 ≤ x

@[simp]
lemma OrigCamelState.valid_iff (s : OrigCamelState) :
    s.Valid ↔ 0 ≤ s.pos ∧ 0 ≤ s.stomach ∧ s.stomach ≤ 1 ∧ s.back ≤ 1 ∧
      ∀ x ∈ s.stocks.support, 0 ≤ x :=
  Iff.rfl

/-- Initial state for the original camel-banana problem with supply $N \ge 0$. -/
@[expose] noncomputable def origInitialState (N : ℝ) : OrigCamelState where
  pos := 0
  stomach := N - ⌊N⌋₊
  back := 0
  stocks := Finsupp.single 0 ⌊N⌋₊

@[simp] lemma origInitialState_pos (N : ℝ) : (origInitialState N).pos = 0 := rfl
@[simp] lemma origInitialState_stomach (N : ℝ) : (origInitialState N).stomach = N - ⌊N⌋₊ := rfl
@[simp] lemma origInitialState_back (N : ℝ) : (origInitialState N).back = 0 := rfl
@[simp] lemma origInitialState_stocks (N : ℝ) :
    (origInitialState N).stocks = Finsupp.single 0 ⌊N⌋₊ := rfl

/-- Single step in the original camel-banana problem (eating requires empty stomach so new
stomach level is $1 \le 1$). -/
inductive OrigCamelStep : OrigCamelState → OrigCamelState → Type where
  | drop (s : OrigCamelState) (k : ℕ) (hk : k ≤ s.back) :
      OrigCamelStep s { s with back := s.back - k, stocks := s.stocks + Finsupp.single s.pos k }
  | pickUp (s : OrigCamelState) (k : ℕ) (hk : s.back + k ≤ 1) (hs : k ≤ s.stocks s.pos) :
      OrigCamelStep s { s with back := s.back + k, stocks := s.stocks - Finsupp.single s.pos k }
  | eatFromBack (s : OrigCamelState) (hst : s.stomach = 0) (hb : 1 ≤ s.back) :
      OrigCamelStep s { s with back := s.back - 1, stomach := s.stomach + 1 }
  | eatFromStock (s : OrigCamelState) (hst : s.stomach = 0) (hs : 1 ≤ s.stocks s.pos) :
      OrigCamelStep s
        { s with stocks := s.stocks - Finsupp.single s.pos 1, stomach := s.stomach + 1 }
  | walk (s : OrigCamelState) (x' : ℝ) (hx' : 0 ≤ x') (hd : |x' - s.pos| ≤ s.stomach) :
      OrigCamelStep s { s with pos := x', stomach := s.stomach - |x' - s.pos| }

/-- Multi-step trace in the original camel-banana problem. -/
inductive OrigCamelTrace : OrigCamelState → OrigCamelState → Type where
  | nil (s : OrigCamelState) : OrigCamelTrace s s
  | cons {s₁ s₂ s₃ : OrigCamelState} (h : OrigCamelStep s₁ s₂) (t : OrigCamelTrace s₂ s₃) :
      OrigCamelTrace s₁ s₃

/-- Concatenation of two traces in the original camel-banana problem. -/
@[expose] def OrigCamelTrace.append {s₁ s₂ s₃ : OrigCamelState} :
    OrigCamelTrace s₁ s₂ → OrigCamelTrace s₂ s₃ → OrigCamelTrace s₁ s₃
  | .nil _, t₂ => t₂
  | .cons h t₁, t₂ => .cons h (t₁.append t₂)

@[simp]
lemma OrigCamelTrace.append_nil {s₁ s₂ : OrigCamelState} (t₂ : OrigCamelTrace s₁ s₂) :
    (OrigCamelTrace.nil s₁).append t₂ = t₂ := rfl

@[simp]
lemma OrigCamelTrace.append_cons {s₁ s₂ s₃ s₄ : OrigCamelState}
    (h : OrigCamelStep s₁ s₂) (t₁ : OrigCamelTrace s₂ s₃) (t₂ : OrigCamelTrace s₃ s₄) :
    (OrigCamelTrace.cons h t₁).append t₂ = .cons h (t₁.append t₂) := rfl

/-- Maximum position visited along an `OrigCamelTrace`. -/
@[expose] noncomputable def OrigCamelTrace.maxPos {s₁ s₂ : OrigCamelState} :
    OrigCamelTrace s₁ s₂ → ℝ
  | .nil s => s.pos
  | .cons (s₁ := s₁) _ t => max s₁.pos t.maxPos

@[simp]
lemma OrigCamelTrace.maxPos_nil (s : OrigCamelState) :
    (OrigCamelTrace.nil s).maxPos = s.pos := rfl

@[simp]
lemma OrigCamelTrace.maxPos_cons {s₁ s₂ s₃ : OrigCamelState}
    (h : OrigCamelStep s₁ s₂) (t : OrigCamelTrace s₂ s₃) :
    (OrigCamelTrace.cons h t).maxPos = max s₁.pos t.maxPos := rfl

lemma OrigCamelTrace.left_le_maxPos {s₁ s₂ : OrigCamelState} (t : OrigCamelTrace s₁ s₂) :
    s₁.pos ≤ t.maxPos := by
  cases t with
  | nil _ => exact le_rfl
  | cons _ _ => exact le_max_left _ _

lemma OrigCamelTrace.right_le_maxPos {s₁ s₂ : OrigCamelState} (t : OrigCamelTrace s₁ s₂) :
    s₂.pos ≤ t.maxPos := by
  induction t with
  | nil _ => exact le_rfl
  | cons _ t ih => exact le_trans ih (le_max_right _ _)

lemma OrigCamelTrace.maxPos_append {s₁ s₂ s₃ : OrigCamelState}
    (t₁ : OrigCamelTrace s₁ s₂) (t₂ : OrigCamelTrace s₂ s₃) :
    (t₁.append t₂).maxPos = max t₁.maxPos t₂.maxPos := by
  induction t₁ with
  | nil _ => simp [OrigCamelTrace.append, OrigCamelTrace.maxPos, t₂.left_le_maxPos]
  | cons _ t₁ ih => simp [OrigCamelTrace.append, OrigCamelTrace.maxPos, ih, max_assoc]

/-- One-way desert reachability in the original camel-banana problem. -/
@[expose] def OrigCanReach (N c : ℝ) : Prop :=
  ∃ (s : OrigCamelState) (t : OrigCamelTrace (origInitialState N) s), c ≤ t.maxPos

/-! ### State potential $P_B$ and Lemma 1.1 (`statePotential_le_of_mile`) -/

/-- The state potential
$$P_B(s) = \sum_{b} p_B(\mathrm{pos}(b)) - \frac{B}{2} p_B(\mathrm{pos}(\mathrm{camel})),$$
summing over all bananas in desert stocks and on the camel's back. -/
@[expose] noncomputable def statePotential (B : ℕ) (s : CamelState) : ℝ :=
  s.stocks.sum (fun x n ↦ (n : ℝ) * potential B x) +
    (s.back : ℝ) * potential B s.pos - ((B : ℝ) / 2) * potential B s.pos

@[simp]
lemma statePotential_def (B : ℕ) (s : CamelState) :
    statePotential B s =
      s.stocks.sum (fun x n ↦ (n : ℝ) * potential B x) +
        (s.back : ℝ) * potential B s.pos - ((B : ℝ) / 2) * potential B s.pos :=
  rfl

/-- Drop and pickUp preserve `statePotential` exactly. -/
lemma statePotential_drop {B : ℕ} (s : CamelState) {k : ℕ} (hk : k ≤ s.back) :
    statePotential B { s with back := s.back - k, stocks := s.stocks + Finsupp.single s.pos k } =
      statePotential B s := by
  unfold statePotential
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
    Finsupp.sum_single_index (by simp)]
  push_cast [Nat.cast_sub hk]
  ring

lemma statePotential_pickUp {B : ℕ} (s : CamelState) {k : ℕ} (hs : k ≤ s.stocks s.pos) :
    statePotential B { s with back := s.back + k, stocks := s.stocks - Finsupp.single s.pos k } =
      statePotential B s := by
  have hsplit : s.stocks = (s.stocks - Finsupp.single s.pos k) + Finsupp.single s.pos k := by
    ext x
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hx : x = s.pos
    · subst hx; simp [Nat.sub_add_cancel hs]
    · simp [hx]
  unfold statePotential
  conv_rhs => rw [hsplit]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
    Finsupp.sum_single_index (by simp)]
  push_cast
  ring

/-- Eating a banana at `s.pos` decreases `statePotential` by $p_B(s.\mathrm{pos})$. -/
lemma statePotential_eatFromBack {B : ℕ} (s : CamelState) (hb : 1 ≤ s.back) :
    statePotential B { s with back := s.back - 1, stomach := s.stomach + 1 } =
      statePotential B s - potential B s.pos := by
  unfold statePotential
  push_cast [Nat.cast_sub hb]
  ring

lemma statePotential_eatFromStock {B : ℕ} (s : CamelState) (hs : 1 ≤ s.stocks s.pos) :
    statePotential B
        { s with stocks := s.stocks - Finsupp.single s.pos 1, stomach := s.stomach + 1 } =
      statePotential B s - potential B s.pos := by
  have hsplit : s.stocks = (s.stocks - Finsupp.single s.pos 1) + Finsupp.single s.pos 1 := by
    ext x
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
    by_cases hx : x = s.pos
    · subst hx; simp [Nat.sub_add_cancel hs]
    · simp [hx]
  unfold statePotential
  conv_rhs => rw [hsplit]
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
    Finsupp.sum_single_index (by simp)]
  push_cast
  ring

/-- Walking from `s.pos` to `x'` changes `statePotential` by at most
$\frac{B}{2} |p_B(x') - p_B(s.\mathrm{pos})|$. -/
lemma statePotential_walk_le {B : ℕ} (hB : 0 < B) {s : CamelState} (hv : s.Valid B) (x' : ℝ) :
    statePotential B { s with pos := x', stomach := s.stomach - |x' - s.pos| } -
      statePotential B s ≤ ((B : ℝ) / 2) * |potential B x' - potential B s.pos| := by
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  rcases hv with ⟨_, _, _, hb, _⟩
  have hbR : (s.back : ℝ) ≤ B := Nat.cast_le.mpr hb
  unfold statePotential
  have hdiff :
      (s.stocks.sum (fun x n ↦ (n : ℝ) * potential B x) +
        (s.back : ℝ) * potential B x' - ((B : ℝ) / 2) * potential B x') -
      (s.stocks.sum (fun x n ↦ (n : ℝ) * potential B x) +
        (s.back : ℝ) * potential B s.pos - ((B : ℝ) / 2) * potential B s.pos) =
      ((s.back : ℝ) - (B : ℝ) / 2) * (potential B x' - potential B s.pos) := by ring
  rw [hdiff]
  rcases le_total s.pos x' with hle | hge
  · have hp : 0 ≤ potential B x' - potential B s.pos :=
      sub_nonneg.mpr ((potential_mono hBR) hle)
    rw [abs_of_nonneg hp]
    nlinarith
  · have hp : potential B x' - potential B s.pos ≤ 0 :=
      sub_nonpos.mpr ((potential_mono hBR) hge)
    rw [abs_of_nonpos hp]
    have hb0 : (0 : ℝ) ≤ s.back := Nat.cast_nonneg _
    nlinarith

/-- Linearized position-potential functional
$\Phi(s) = \sum_b \mathrm{pos}(b) - \frac{B}{2} s.\mathrm{pos}$. -/
private noncomputable def linearPosPotential (B : ℕ) (s : CamelState) : ℝ :=
  s.stocks.sum (fun x n ↦ (n : ℝ) * x) + (s.back : ℝ) * s.pos - ((B : ℝ) / 2) * s.pos

private lemma linearPosPotential_step_le {B : ℕ} {s₁ s₂ : CamelState}
    (hv : s₁.Valid B) (h : CamelStep B s₁ s₂) :
    linearPosPotential B s₂ ≤ linearPosPotential B s₁ + ((B : ℝ) / 2) * h.dist := by
  rcases hv with ⟨hpos, _, _, hb, _⟩
  cases h with
  | drop k hk =>
    simp only [CamelStep.dist_drop]
    unfold linearPosPotential
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    push_cast [Nat.cast_sub hk]
    ring_nf
    exact le_rfl
  | pickUp k hk hs =>
    simp only [CamelStep.dist_pickUp]
    have hsplit : s₁.stocks =
        (s₁.stocks - Finsupp.single s₁.pos k) + Finsupp.single s₁.pos k := by
      ext x
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hx : x = s₁.pos
      · subst hx; simp [Nat.sub_add_cancel hs]
      · simp [hx]
    unfold linearPosPotential
    conv_rhs => rw [hsplit]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    push_cast
    ring_nf
    exact le_rfl
  | eatFromBack hst hb1 =>
    simp only [CamelStep.dist_eatFromBack]
    unfold linearPosPotential
    push_cast [Nat.cast_sub hb1]
    linarith
  | eatFromStock hst hs1 =>
    simp only [CamelStep.dist_eatFromStock]
    have hsplit : s₁.stocks =
        (s₁.stocks - Finsupp.single s₁.pos 1) + Finsupp.single s₁.pos 1 := by
      ext x
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hx : x = s₁.pos
      · subst hx; simp [Nat.sub_add_cancel hs1]
      · simp [hx]
    unfold linearPosPotential
    conv_rhs => rw [hsplit]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
      Finsupp.sum_single_index (by simp)]
    push_cast
    linarith
  | walk x' hx' hd =>
    simp only [CamelStep.dist_walk]
    unfold linearPosPotential
    have hbR : (s₁.back : ℝ) ≤ B := Nat.cast_le.mpr hb
    have hb0 : (0 : ℝ) ≤ s₁.back := Nat.cast_nonneg _
    have hdiff :
        (s₁.stocks.sum (fun x n ↦ (n : ℝ) * x) + (s₁.back : ℝ) * x' - ((B : ℝ) / 2) * x') -
        (s₁.stocks.sum (fun x n ↦ (n : ℝ) * x) + (s₁.back : ℝ) * s₁.pos -
          ((B : ℝ) / 2) * s₁.pos) =
        ((s₁.back : ℝ) - (B : ℝ) / 2) * (x' - s₁.pos) := by ring
    rcases le_total s₁.pos x' with hle | hge
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      nlinarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hge)]
      nlinarith

private lemma linearPosPotential_trace_le {B : ℕ} {s₁ s₂ : CamelState}
    (hv : s₁.Valid B) (t : CamelTrace B s₁ s₂) :
    linearPosPotential B s₂ ≤ linearPosPotential B s₁ + ((B : ℝ) / 2) * t.walkDist := by
  induction t with
  | nil _ => simp [CamelTrace.walkDist]
  | cons h tr ih =>
    simp only [CamelTrace.walkDist]
    have h1 := linearPosPotential_step_le hv h
    have h2 := ih (h.valid hv)
    linarith

/-- Initial checkpoint bound (Section 1, eq. on p. 3): at cumulative walk distance
$D_0 = N - \lfloor N \rfloor_+$ ($N \ge 1$), any state $s$ with $s.\mathrm{stomach} = 1$
satisfies $P_B(s) \le N - 1 - B/2$. -/
lemma first_checkpoint_potential_le {B : ℕ} (hB : 0 < B) {N : ℝ} (hN : 1 ≤ N)
    {s : CamelState} (t : CamelTrace B (initialState N) s)
    (hst : s.stomach = 1) (hdist : t.walkDist = N - ⌊N⌋₊) :
    statePotential B s ≤ N - 1 - (B : ℝ) / 2 := by
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hv := t.valid (initialState_valid B (by linarith))
  rcases hv with ⟨hpos, _, _, _, hsup⟩
  have hfuel := t.totalFuel_eq
  rw [initialState_totalFuel, hdist] at hfuel
  have hban : (s.totalBananas : ℝ) = (⌊N⌋₊ : ℝ) - 1 := by
    unfold CamelState.totalFuel at hfuel
    linarith
  have hmax_le : t.maxPos ≤ 1 := by
    have hmax_walk : ∀ {a b : CamelState} (tr : CamelTrace B a b),
        tr.maxPos - a.pos ≤ tr.walkDist := by
      intro a b tr
      induction tr with
      | nil a => simp [CamelTrace.maxPos, CamelTrace.walkDist]
      | @cons s₁' s₂' s₃' h tr ih =>
        simp only [CamelTrace.maxPos, CamelTrace.walkDist]
        have hstep : s₂'.pos - s₁'.pos ≤ h.dist := by
          cases h <;> simp [le_abs_self]
        have : max s₁'.pos tr.maxPos - s₁'.pos = max 0 (tr.maxPos - s₁'.pos) := by
          rw [← max_sub_sub_right, sub_self]
        rw [this]
        apply max_le
        · have hd : 0 ≤ h.dist := by cases h <;> simp
          exact add_nonneg hd tr.walkDist_nonneg
        · linarith
    have hw : t.maxPos ≤ t.walkDist := by
      simpa [initialState] using hmax_walk t
    rw [hdist] at hw
    have hlt1 : N - (⌊N⌋₊ : ℝ) < 1 := by
      have : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
      linarith
    linarith
  have hpos1 : s.pos ≤ 1 := le_trans t.right_le_maxPos hmax_le
  have hstocks_eq :
      s.stocks.sum (fun x n ↦ (n : ℝ) * potential B x) =
        (s.totalStocks : ℝ) + (2 / (B : ℝ)) * s.stocks.sum (fun x n ↦ (n : ℝ) * x) := by
    have hsub : ∀ x ∈ s.stocks.support, x ≤ 1 := by
      have hsub_gen : ∀ {a b : CamelState} (tr : CamelTrace B a b),
          (∀ y ∈ a.stocks.support, y ≤ 1) → tr.maxPos ≤ 1 → ∀ x ∈ b.stocks.support, x ≤ 1 := by
        intro a b tr
        induction tr with
        | nil a =>
          intro ha _ x hx
          exact ha x hx
        | @cons s₁' s₂' s₃' h tr ih =>
          intro ha hM x hx
          simp only [CamelTrace.maxPos, max_le_iff] at hM
          have hs₂' : ∀ y ∈ s₂'.stocks.support, y ≤ 1 := by
            intro y hy
            cases h with
            | drop k hk =>
              rcases Finset.mem_union.mp (Finsupp.support_add hy) with hy1 | hy2
              · exact ha y hy1
              · have := Finsupp.support_single_subset hy2
                simp only [Finset.mem_singleton] at this
                rw [this]; exact hM.1
            | pickUp k hk hs => exact ha y (Finsupp.support_tsub hy)
            | eatFromBack hst hb => exact ha y hy
            | eatFromStock hst hs => exact ha y (Finsupp.support_tsub hy)
            | walk x' hx' hd => exact ha y hy
          exact ih hs₂' hM.2 x hx
      refine hsub_gen t ?_ hmax_le
      intro y hy
      simp only [initialState] at hy
      have := Finsupp.support_single_subset hy
      simp only [Finset.mem_singleton] at this
      rw [this]; exact zero_le_one
    unfold CamelState.totalStocks Finsupp.sum
    rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    dsimp only
    have hx0 : (0 : ℤ) ≤ x := by simpa using hsup x hx
    have hx1 : x ≤ (0 : ℤ) + 1 := by simpa using hsub x hx
    rw [potential_of_mem_Icc hBR hx0 hx1]
    simp only [zpow_zero, Int.cast_zero, sub_zero, one_mul]
    ring
  have hcam_eq : potential B s.pos = 1 + (2 / (B : ℝ)) * s.pos := by
    have hx0 : (0 : ℤ) ≤ s.pos := by simpa using hpos
    have hx1 : s.pos ≤ (0 : ℤ) + 1 := by simpa using hpos1
    rw [potential_of_mem_Icc hBR hx0 hx1]
    simp only [zpow_zero, Int.cast_zero, sub_zero, one_mul]
  have hpot_eq :
      statePotential B s =
        (s.totalBananas : ℝ) - (B : ℝ) / 2 + (2 / (B : ℝ)) * linearPosPotential B s := by
    unfold statePotential linearPosPotential CamelState.totalBananas
    rw [hstocks_eq, hcam_eq]
    push_cast
    field_simp [ne_of_gt hBR]
    ring
  have hlin := linearPosPotential_trace_le (initialState_valid B (by linarith)) t
  have hlin0 : linearPosPotential B (initialState N) = 0 := by
    unfold linearPosPotential initialState
    simp [Finsupp.sum_single_index]
  rw [hlin0, zero_add, hdist] at hlin
  rw [hpot_eq, hban]
  have hmul : (2 / (B : ℝ)) * linearPosPotential B s ≤ N - (⌊N⌋₊ : ℝ) := by
    calc (2 / (B : ℝ)) * linearPosPotential B s
        ≤ (2 / (B : ℝ)) * (((B : ℝ) / 2) * (N - (⌊N⌋₊ : ℝ))) :=
          mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = N - (⌊N⌋₊ : ℝ) := by field_simp [ne_of_gt hBR]
  linarith

/-- Step-wise accounting of left/right path lengths relative to breakpoint $b_1 = k + 1$. -/
private noncomputable def CamelStep.leftLen {B : ℕ} (b1 : ℝ) {s₁ s₂ : CamelState}
    (h : CamelStep B s₁ s₂) : ℝ :=
  CamelStep.casesOn (motive := fun _ _ ↦ ℝ) h
    (fun _ _ ↦ 0)
    (fun _ _ _ ↦ 0)
    (fun _ _ ↦ 0)
    (fun _ _ ↦ 0)
    (fun x' _ _ ↦ max 0 (min (max s₁.pos x') b1 - min s₁.pos x'))

private noncomputable def CamelStep.rightLen {B : ℕ} (b1 : ℝ) {s₁ s₂ : CamelState}
    (h : CamelStep B s₁ s₂) : ℝ :=
  CamelStep.casesOn (motive := fun _ _ ↦ ℝ) h
    (fun _ _ ↦ 0)
    (fun _ _ _ ↦ 0)
    (fun _ _ ↦ 0)
    (fun _ _ ↦ 0)
    (fun x' _ _ ↦ max 0 (max s₁.pos x' - max (min s₁.pos x') b1))

@[simp] private lemma CamelStep.leftLen_drop {B : ℕ} (b1 : ℝ) (s : CamelState) (k : ℕ)
    (hk : k ≤ s.back) :
    (CamelStep.drop (B := B) s k hk).leftLen b1 = 0 := rfl

@[simp] private lemma CamelStep.leftLen_pickUp {B : ℕ} (b1 : ℝ) (s : CamelState) (k : ℕ)
    (hk : s.back + k ≤ B) (hs : k ≤ s.stocks s.pos) :
    (CamelStep.pickUp (B := B) s k hk hs).leftLen b1 = 0 := rfl

@[simp] private lemma CamelStep.leftLen_eatFromBack {B : ℕ} (b1 : ℝ) (s : CamelState)
    (hst : s.stomach ≤ 1) (hb : 1 ≤ s.back) :
    (CamelStep.eatFromBack (B := B) s hst hb).leftLen b1 = 0 := rfl

@[simp] private lemma CamelStep.leftLen_eatFromStock {B : ℕ} (b1 : ℝ) (s : CamelState)
    (hst : s.stomach ≤ 1) (hs : 1 ≤ s.stocks s.pos) :
    (CamelStep.eatFromStock (B := B) s hst hs).leftLen b1 = 0 := rfl

@[simp] private lemma CamelStep.leftLen_walk {B : ℕ} (b1 : ℝ) (s : CamelState) (x' : ℝ)
    (hx' : 0 ≤ x') (hd : |x' - s.pos| ≤ s.stomach) :
    (CamelStep.walk (B := B) s x' hx' hd).leftLen b1 =
      max 0 (min (max s.pos x') b1 - min s.pos x') := rfl

@[simp] private lemma CamelStep.rightLen_drop {B : ℕ} (b1 : ℝ) (s : CamelState) (k : ℕ)
    (hk : k ≤ s.back) :
    (CamelStep.drop (B := B) s k hk).rightLen b1 = 0 := rfl

@[simp] private lemma CamelStep.rightLen_pickUp {B : ℕ} (b1 : ℝ) (s : CamelState) (k : ℕ)
    (hk : s.back + k ≤ B) (hs : k ≤ s.stocks s.pos) :
    (CamelStep.pickUp (B := B) s k hk hs).rightLen b1 = 0 := rfl

@[simp] private lemma CamelStep.rightLen_eatFromBack {B : ℕ} (b1 : ℝ) (s : CamelState)
    (hst : s.stomach ≤ 1) (hb : 1 ≤ s.back) :
    (CamelStep.eatFromBack (B := B) s hst hb).rightLen b1 = 0 := rfl

@[simp] private lemma CamelStep.rightLen_eatFromStock {B : ℕ} (b1 : ℝ) (s : CamelState)
    (hst : s.stomach ≤ 1) (hs : 1 ≤ s.stocks s.pos) :
    (CamelStep.eatFromStock (B := B) s hst hs).rightLen b1 = 0 := rfl

@[simp] private lemma CamelStep.rightLen_walk {B : ℕ} (b1 : ℝ) (s : CamelState) (x' : ℝ)
    (hx' : 0 ≤ x') (hd : |x' - s.pos| ≤ s.stomach) :
    (CamelStep.walk (B := B) s x' hx' hd).rightLen b1 =
      max 0 (max s.pos x' - max (min s.pos x') b1) := rfl

private noncomputable def CamelTrace.leftLen {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ) :
    CamelTrace B s₁ s₂ → ℝ
  | .nil _ => 0
  | .cons h t => h.leftLen b1 + t.leftLen b1

private noncomputable def CamelTrace.rightLen {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ) :
    CamelTrace B s₁ s₂ → ℝ
  | .nil _ => 0
  | .cons h t => h.rightLen b1 + t.rightLen b1

private lemma CamelStep.leftLen_add_rightLen {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ)
    (h : CamelStep B s₁ s₂) :
    h.leftLen b1 + h.rightLen b1 = h.dist := by
  cases h with
  | drop _ _ => simp
  | pickUp _ _ _ => simp
  | eatFromBack _ _ => simp
  | eatFromStock _ _ => simp
  | walk x' _ _ =>
    simp only [CamelStep.leftLen_walk, CamelStep.rightLen_walk, CamelStep.dist_walk]
    have habs : |x' - s₁.pos| = max s₁.pos x' - min s₁.pos x' := by
      rcases le_total s₁.pos x' with hle | hge
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_left hle, max_eq_right hle]
      · rw [abs_of_nonpos (sub_nonpos.mpr hge), min_eq_right hge, max_eq_left hge]; ring
    rw [habs]
    set u := min s₁.pos x'
    set v := max s₁.pos x'
    have huv : u ≤ v := min_le_max
    rcases le_total v b1 with hvb | hbv
    · rw [min_eq_left hvb, max_eq_right (sub_nonneg.mpr huv),
        max_eq_right (le_trans huv hvb), max_eq_left (sub_nonpos.mpr hvb), add_zero]
    · rcases le_total u b1 with hub | hbu
      · rw [min_eq_right hbv, max_eq_right (sub_nonneg.mpr hub),
          max_eq_right hub, max_eq_right (sub_nonneg.mpr hbv)]
        ring
      · rw [min_eq_right hbv, max_eq_left (sub_nonpos.mpr hbu),
          max_eq_left hbu, max_eq_right (sub_nonneg.mpr huv), zero_add]

private lemma CamelTrace.leftLen_add_rightLen {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ)
    (t : CamelTrace B s₁ s₂) :
    t.leftLen b1 + t.rightLen b1 = t.walkDist := by
  induction t with
  | nil _ => simp [CamelTrace.leftLen, CamelTrace.rightLen, CamelTrace.walkDist]
  | cons h tr ih =>
    simp only [CamelTrace.leftLen, CamelTrace.rightLen, CamelTrace.walkDist]
    linarith [h.leftLen_add_rightLen b1]

private lemma CamelTrace.leftLen_nonneg {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ)
    (t : CamelTrace B s₁ s₂) :
    0 ≤ t.leftLen b1 := by
  induction t with
  | nil _ => exact le_rfl
  | cons h _ ih =>
    have h0 : 0 ≤ h.leftLen b1 := by cases h <;> simp
    exact add_nonneg h0 ih

private lemma CamelTrace.rightLen_nonneg {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ)
    (t : CamelTrace B s₁ s₂) :
    0 ≤ t.rightLen b1 := by
  induction t with
  | nil _ => exact le_rfl
  | cons h _ ih =>
    have h0 : 0 ≤ h.rightLen b1 := by cases h <;> simp
    exact add_nonneg h0 ih

private lemma CamelStep.leftLen_cross_bounds {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ)
    (h : CamelStep B s₁ s₂) (ha : s₁.pos ≤ b1) :
    (b1 ≤ s₂.pos → b1 - s₁.pos ≤ h.leftLen b1) ∧
    (s₂.pos ≤ b1 → s₂.pos - s₁.pos ≤ h.leftLen b1) := by
  cases h with
  | drop _ _ => simp
  | pickUp _ _ _ => simp
  | eatFromBack _ _ => simp
  | eatFromStock _ _ => simp
  | walk x' _ _ =>
    simp only [CamelStep.leftLen_walk]
    constructor
    · intro hx'
      have hle : s₁.pos ≤ x' := le_trans ha hx'
      rw [max_eq_right hle, min_eq_left hle, min_eq_right hx']
      exact le_max_right _ _
    · intro hx'
      rcases le_total s₁.pos x' with hle | hge
      · rw [min_eq_left hle, max_eq_right hle, min_eq_left hx']
        exact le_max_right _ _
      · have h0 : 0 ≤ max 0 (min (max s₁.pos x') b1 - min s₁.pos x') := le_max_left _ _
        linarith

private lemma CamelTrace.leftLen_ge_of_cross {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ)
    (t : CamelTrace B s₁ s₂) (hs₁ : s₁.pos ≤ b1) (hcross : b1 < t.maxPos) :
    b1 - s₁.pos ≤ t.leftLen b1 := by
  induction t with
  | nil a =>
    simp only [CamelTrace.maxPos] at hcross
    linarith
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.maxPos] at hcross
    simp only [CamelTrace.leftLen]
    rcases le_total s₂'.pos b1 with hs₂ | hb₂
    · have hcross' : b1 < tr.maxPos := by
        rcases lt_max_iff.mp hcross with h1 | h2
        · linarith
        · exact h2
      have h1 := (h.leftLen_cross_bounds b1 hs₁).2 hs₂
      have h2 := ih hs₂ hcross'
      linarith
    · have h1 := (h.leftLen_cross_bounds b1 hs₁).1 hb₂
      have h2 := tr.leftLen_nonneg b1
      linarith

/-- Any trace starting at $x_0$ with total walk distance $\le D$ stays at positions
$\le x_0 + D$. -/
private lemma CamelTrace.maxPos_le_add_walkDist {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    t.maxPos ≤ s₁.pos + t.walkDist := by
  induction t with
  | nil a => simp [CamelTrace.maxPos, CamelTrace.walkDist]
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.maxPos, CamelTrace.walkDist]
    have hstep : s₂'.pos - s₁'.pos ≤ h.dist := by
      cases h <;> simp [le_abs_self]
    have hd0 : 0 ≤ h.dist := by cases h <;> simp
    apply max_le
    · linarith [tr.walkDist_nonneg]
    · linarith

private lemma CamelStep.dist_nonneg {B : ℕ} {s₁ s₂ : CamelState} (h : CamelStep B s₁ s₂) :
    0 ≤ h.dist := by
  cases h <;> simp

private lemma CamelStep.pos_sub_le_dist {B : ℕ} {s₁ s₂ : CamelState} (h : CamelStep B s₁ s₂) :
    s₁.pos - s₂.pos ≤ h.dist := by
  cases h with
  | walk x' _ _ =>
    simp only [CamelStep.dist_walk]
    have : s₁.pos - x' = -(x' - s₁.pos) := by ring
    rw [this]
    exact neg_le_abs _
  | _ => simp

private lemma CamelStep.leftLen_nonneg {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ)
    (h : CamelStep B s₁ s₂) :
    0 ≤ h.leftLen b1 := by
  cases h <;> simp

private lemma CamelStep.rightLen_eq_zero {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ)
    (h : CamelStep B s₁ s₂) (h1 : s₁.pos ≤ b1) (h2 : s₂.pos ≤ b1) :
    h.rightLen b1 = 0 := by
  cases h with
  | drop _ _ => simp
  | pickUp _ _ _ => simp
  | eatFromBack _ _ => simp
  | eatFromStock _ _ => simp
  | walk x' _ _ =>
    simp only [CamelStep.rightLen_walk]
    have hv_le : max s₁.pos x' ≤ b1 := max_le h1 h2
    rw [max_eq_right (le_trans min_le_max hv_le), max_eq_left (sub_nonpos.mpr hv_le)]

private lemma CamelStep.leftLen_ge_of_cross_right {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ)
    (h : CamelStep B s₁ s₂) (hs₂ : s₂.pos ≤ b1) (hs₁ : b1 < s₁.pos) :
    b1 - s₂.pos ≤ h.leftLen b1 := by
  cases h with
  | drop _ _ => dsimp at hs₂; linarith
  | pickUp _ _ _ => dsimp at hs₂; linarith
  | eatFromBack _ _ => dsimp at hs₂; linarith
  | eatFromStock _ _ => dsimp at hs₂; linarith
  | walk x' _ _ =>
    simp only [CamelStep.leftLen_walk]
    rw [max_eq_left (le_of_lt (lt_of_le_of_lt hs₂ hs₁)),
      min_eq_right (le_of_lt (lt_of_le_of_lt hs₂ hs₁)),
      min_eq_right (le_of_lt hs₁)]
    exact le_max_right _ _

private lemma CamelStep.totalBananas_add_eaten {B : ℕ} {s₁ s₂ : CamelState}
    (h : CamelStep B s₁ s₂) :
    (s₂.totalBananas : ℝ) + (h.eaten : ℝ) = (s₁.totalBananas : ℝ) := by
  cases h with
  | drop k hk =>
    unfold CamelState.totalBananas CamelState.totalStocks
    simp only [CamelStep.eaten_drop]
    have hsum : (s₁.stocks + Finsupp.single s₁.pos k).sum (fun _ n ↦ n) =
        s₁.stocks.sum (fun _ n ↦ n) + k := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl]
    rw [hsum]
    have : s₁.back - k + (s₁.stocks.sum (fun _ n ↦ n) + k) =
        s₁.back + s₁.stocks.sum (fun _ n ↦ n) := by omega
    rw [this]; push_cast; ring
  | pickUp k hk hs =>
    unfold CamelState.totalBananas CamelState.totalStocks
    simp only [CamelStep.eaten_pickUp]
    have hsplit : s₁.stocks =
        (s₁.stocks - Finsupp.single s₁.pos k) + Finsupp.single s₁.pos k := by
      ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hx : x = s₁.pos
      · subst hx; simp [Nat.sub_add_cancel hs]
      · simp [hx]
    have hsum : s₁.stocks.sum (fun _ n ↦ n) =
        (s₁.stocks - Finsupp.single s₁.pos k).sum (fun _ n ↦ n) + k := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl]
    rw [hsum]
    have : s₁.back + k + (s₁.stocks - Finsupp.single s₁.pos k).sum (fun _ n ↦ n) =
        s₁.back + ((s₁.stocks - Finsupp.single s₁.pos k).sum (fun _ n ↦ n) + k) := by
      omega
    rw [this]; push_cast; ring
  | eatFromBack _ hb =>
    unfold CamelState.totalBananas CamelState.totalStocks
    simp only [CamelStep.eaten_eatFromBack]
    push_cast [Nat.cast_sub hb]; ring
  | eatFromStock _ hs =>
    unfold CamelState.totalBananas CamelState.totalStocks
    simp only [CamelStep.eaten_eatFromStock]
    have hsplit : s₁.stocks =
        (s₁.stocks - Finsupp.single s₁.pos 1) + Finsupp.single s₁.pos 1 := by
      ext x; simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
      by_cases hx : x = s₁.pos
      · subst hx; simp [Nat.sub_add_cancel hs]
      · simp [hx]
    have hsum : s₁.stocks.sum (fun _ n ↦ n) =
        (s₁.stocks - Finsupp.single s₁.pos 1).sum (fun _ n ↦ n) + 1 := by
      conv_lhs => rw [hsplit]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl]
    rw [hsum]; push_cast; ring
  | walk _ _ _ =>
    unfold CamelState.totalBananas CamelState.totalStocks
    simp only [CamelStep.eaten_walk]
    ring

private lemma CamelStep.statePotential_eatingFree_le {B : ℕ} (hB : 0 < B) {k : ℤ}
    {s₁ s₂ : CamelState} (hv₁ : s₁.Valid B) (h : CamelStep B s₁ s₂)
    (he : h.eaten = 0) (hm1 : s₁.pos ≤ (k : ℝ) + 2) (hm2 : s₂.pos ≤ (k : ℝ) + 2) :
    statePotential B s₂ - statePotential B s₁ ≤
      (1 + 2 / (B : ℝ)) ^ k * h.leftLen ((k : ℝ) + 1) +
      (1 + 2 / (B : ℝ)) ^ (k + 1) * h.rightLen ((k : ℝ) + 1) := by
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  cases h with
  | drop j hj =>
    rw [statePotential_drop s₁ hj]
    simp
  | pickUp j hj hs =>
    rw [statePotential_pickUp s₁ hs]
    simp
  | eatFromBack _ _ => simp at he
  | eatFromStock _ _ => simp at he
  | walk x' hx' hd =>
    have h1 := statePotential_walk_le hB hv₁ x'
    set u := min s₁.pos x'
    set v := max s₁.pos x'
    have huv : u ≤ v := min_le_max
    have hv2 : v ≤ (k : ℝ) + 2 := max_le hm1 hm2
    have habs : |potential B x' - potential B s₁.pos| = potential B v - potential B u := by
      rcases le_total s₁.pos x' with hle | hge
      · rw [abs_of_nonneg (sub_nonneg.mpr ((potential_mono hBR) hle))]
        simp only [u, v, min_eq_left hle, max_eq_right hle]
      · rw [abs_of_nonpos (sub_nonpos.mpr ((potential_mono hBR) hge))]
        simp only [u, v, min_eq_right hge, max_eq_left hge]
        ring
    rw [habs] at h1
    have h2 := potential_sub_le_split hBR huv hv2
    simp only [CamelStep.leftLen_walk, CamelStep.rightLen_walk]
    calc statePotential B { s₁ with pos := x', stomach := s₁.stomach - |x' - s₁.pos| } -
          statePotential B s₁
        ≤ ((B : ℝ) / 2) * (potential B v - potential B u) := h1
      _ ≤ ((B : ℝ) / 2) * ((2 / (B : ℝ)) * (1 + 2 / (B : ℝ)) ^ k *
            max 0 (min v ((k : ℝ) + 1) - u) +
            (2 / (B : ℝ)) * (1 + 2 / (B : ℝ)) ^ (k + 1) *
            max 0 (v - max u ((k : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (1 + 2 / (B : ℝ)) ^ k * max 0 (min v ((k : ℝ) + 1) - u) +
          (1 + 2 / (B : ℝ)) ^ (k + 1) * max 0 (v - max u ((k : ℝ) + 1)) := by
          field_simp [ne_of_gt hBR]

/-- Potential change over an eating-free trace staying below $(k : \mathbb{R}) + 2$. -/
private lemma statePotential_eatingFree_le {B : ℕ} (hB : 0 < B) {k : ℤ} {s₁ s₂ : CamelState}
    (hv₁ : s₁.Valid B) (t : CamelTrace B s₁ s₂) (heaten : t.eatenCount = 0)
    (hmax : t.maxPos ≤ (k : ℝ) + 2) :
    statePotential B s₂ - statePotential B s₁ ≤
      (1 + 2 / (B : ℝ)) ^ k * t.leftLen ((k : ℝ) + 1) +
      (1 + 2 / (B : ℝ)) ^ (k + 1) * t.rightLen ((k : ℝ) + 1) := by
  induction t with
  | nil _ => simp [CamelTrace.leftLen, CamelTrace.rightLen]
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.eatenCount, Nat.add_eq_zero_iff] at heaten
    rcases heaten with ⟨he1, he2⟩
    simp only [CamelTrace.maxPos, max_le_iff] at hmax
    rcases hmax with ⟨hm1, hm2⟩
    simp only [CamelTrace.leftLen, CamelTrace.rightLen]
    have hstep := h.statePotential_eatingFree_le hB hv₁ he1 hm1
      (le_trans tr.left_le_maxPos hm2)
    have hrest := ih (h.valid hv₁) he2 hm2
    linarith

/-- Decomposition of a trace with `eatenCount = 1` at its unique eating step. -/
private lemma exists_split_eaten_one {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) (he : t.eatenCount = 1) :
    ∃ (sa sb : CamelState) (t₁ : CamelTrace B s₁ sa) (h : CamelStep B sa sb)
      (t₂ : CamelTrace B sb s₂),
      t₁.eatenCount = 0 ∧ h.eaten = 1 ∧ t₂.eatenCount = 0 ∧
      t₁.walkDist + t₂.walkDist = t.walkDist := by
  induction t with
  | nil _ => simp [CamelTrace.eatenCount] at he
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.eatenCount] at he
    cases h with
    | drop k hk =>
      rcases ih (by simpa using he) with ⟨sa, sb, t₁, heStep, t₂, he1, heh, he2, hdist⟩
      exact ⟨sa, sb, .cons (.drop s₁' k hk) t₁, heStep, t₂,
        by simp [CamelTrace.eatenCount, he1], heh, he2,
        by simp [CamelTrace.walkDist, hdist]⟩
    | pickUp k hk hs =>
      rcases ih (by simpa using he) with ⟨sa, sb, t₁, heStep, t₂, he1, heh, he2, hdist⟩
      exact ⟨sa, sb, .cons (.pickUp s₁' k hk hs) t₁, heStep, t₂,
        by simp [CamelTrace.eatenCount, he1], heh, he2,
        by simp [CamelTrace.walkDist, hdist]⟩
    | eatFromBack hst hb =>
      have he2 : tr.eatenCount = 0 := by simpa using he
      exact ⟨s₁', _, .nil s₁', .eatFromBack s₁' hst hb, tr, rfl, rfl, he2,
        by simp [CamelTrace.walkDist]⟩
    | eatFromStock hst hs =>
      have he2 : tr.eatenCount = 0 := by simpa using he
      exact ⟨s₁', _, .nil s₁', .eatFromStock s₁' hst hs, tr, rfl, rfl, he2,
        by simp [CamelTrace.walkDist]⟩
    | walk x' hx' hd =>
      rcases ih (by simpa using he) with ⟨sa, sb, t₁, heStep, t₂, he1, heh, he2, hdist⟩
      refine ⟨sa, sb, .cons (.walk s₁' x' hx' hd) t₁, heStep, t₂,
        by simp [CamelTrace.eatenCount, he1], heh, he2, ?_⟩
      simp only [CamelTrace.walkDist, CamelStep.dist_walk]
      linarith

/-- Bound `t.maxPos` by `s₂.pos + t.walkDist`. -/
private lemma CamelTrace.maxPos_le_right_add_walkDist {B : ℕ} {s₁ s₂ : CamelState}
    (t : CamelTrace B s₁ s₂) :
    t.maxPos ≤ s₂.pos + t.walkDist := by
  induction t with
  | nil a => simp [CamelTrace.maxPos, CamelTrace.walkDist]
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.maxPos, CamelTrace.walkDist]
    apply max_le
    · linarith [h.pos_sub_le_dist, tr.walkDist_nonneg, tr.left_le_maxPos]
    · linarith [h.dist_nonneg]

private lemma CamelTrace.pos_sub_le_walkDist {B : ℕ} {a b : CamelState}
    (t : CamelTrace B a b) :
    a.pos - b.pos ≤ t.walkDist := by
  induction t with
  | nil _ => simp [CamelTrace.walkDist]
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.walkDist]
    linarith [h.pos_sub_le_dist]

private lemma CamelTrace.rightLen_eq_zero_of_maxPos_le {B : ℕ} {a b : CamelState} (b1 : ℝ)
    (t : CamelTrace B a b) (hnc : t.maxPos ≤ b1) :
    t.rightLen b1 = 0 := by
  induction t with
  | nil _ => rfl
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.maxPos, max_le_iff] at hnc
    simp only [CamelTrace.rightLen]
    rw [h.rightLen_eq_zero b1 hnc.1 (le_trans tr.left_le_maxPos hnc.2), ih hnc.2, add_zero]

private lemma CamelTrace.leftLen_ge_of_cross_right {B : ℕ} {s₁ s₂ : CamelState} (b1 : ℝ)
    (t : CamelTrace B s₁ s₂) (hs₂ : s₂.pos ≤ b1) (hcross : b1 < t.maxPos) :
    b1 - s₂.pos ≤ t.leftLen b1 := by
  induction t with
  | nil a =>
    simp only [CamelTrace.maxPos] at hcross
    linarith
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.maxPos] at hcross
    simp only [CamelTrace.leftLen]
    rcases lt_max_iff.mp hcross with hs₁ | htr
    · rcases lt_or_ge b1 s₂'.pos with hb₂' | hs₂'
      · have htr_gt : b1 < tr.maxPos := lt_of_lt_of_le hb₂' tr.left_le_maxPos
        linarith [h.leftLen_nonneg b1, ih hs₂ htr_gt]
      · have h1 := h.leftLen_ge_of_cross_right b1 hs₂' hs₁
        rcases le_or_gt tr.maxPos b1 with htr_le | htr_gt
        · have hzr := tr.rightLen_eq_zero_of_maxPos_le b1 htr_le
          have hsum := tr.leftLen_add_rightLen b1
          have hdist := tr.pos_sub_le_walkDist
          linarith
        · have h2 := ih hs₂ htr_gt
          linarith [sub_nonneg.mpr hs₂']
    · linarith [h.leftLen_nonneg b1, ih hs₂ htr]

private lemma CamelTrace.totalBananas_add_eatenCount {B : ℕ} {a b : CamelState}
    (tr : CamelTrace B a b) :
    (b.totalBananas : ℝ) + (tr.eatenCount : ℝ) = (a.totalBananas : ℝ) := by
  induction tr with
  | nil _ => simp [CamelTrace.eatenCount]
  | @cons s₁' s₂' s₃' h tr ih =>
    simp only [CamelTrace.eatenCount]
    have hs := h.totalBananas_add_eaten
    push_cast at ih ⊢
    linarith

/-- Lemma 1.1 (`main.tex`, Section 1): Between two consecutive states with `stomach = 1`
(walking $1$ mile in total and eating $1$ banana), `statePotential B` cannot increase. -/
theorem statePotential_le_of_mile {B : ℕ} (hB : 0 < B) {s₁ s₂ : CamelState}
    (hv₁ : s₁.Valid B) (t : CamelTrace B s₁ s₂)
    (hst₁ : s₁.stomach = 1) (hst₂ : s₂.stomach = 1) (hdist : t.walkDist = 1) :
    statePotential B s₂ ≤ statePotential B s₁ := by
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hfuel := t.totalFuel_eq
  rw [hdist] at hfuel
  have hban : (s₂.totalBananas : ℝ) + 1 = (s₁.totalBananas : ℝ) := by
    unfold CamelState.totalFuel at hfuel
    linarith
  have he : t.eatenCount = 1 := by
    have h1 := t.totalBananas_add_eatenCount
    have h2 : (t.eatenCount : ℝ) = 1 := by linarith
    exact Nat.cast_injective (by exact_mod_cast h2)
  rcases exists_split_eaten_one t he with ⟨sa, sb, t₁, heat, t₂, he1, _, he2, hdist12⟩
  let x_eat : ℝ := sa.pos
  let k : ℤ := ⌊x_eat⌋
  let b1 : ℝ := (k : ℝ) + 1
  have hkx : (k : ℝ) ≤ x_eat := Int.floor_le x_eat
  have hxb1 : x_eat < b1 := Int.lt_floor_add_one x_eat
  have hmax1 : t₁.maxPos ≤ (k : ℝ) + 2 := by
    have := t₁.maxPos_le_right_add_walkDist
    linarith [t₂.walkDist_nonneg]
  have hmax2 : t₂.maxPos ≤ (k : ℝ) + 2 := by
    have hsb : sb.pos = x_eat := by
      cases heat with
      | eatFromBack _ _ => rfl
      | eatFromStock _ _ => rfl
      | drop _ _ => simp [CamelStep.eaten] at *
      | pickUp _ _ _ => simp [CamelStep.eaten] at *
      | walk _ _ _ => simp [CamelStep.eaten] at *
    have := t₂.maxPos_le_add_walkDist
    linarith [t₁.walkDist_nonneg]
  have hpot1 := statePotential_eatingFree_le hB hv₁ t₁ he1 hmax1
  have hv_sa := t₁.valid hv₁
  have hpot_eat : statePotential B sb = statePotential B sa - potential B x_eat := by
    cases heat with
    | eatFromBack _ hb => exact statePotential_eatFromBack sa hb
    | eatFromStock _ hs => exact statePotential_eatFromStock sa hs
    | drop _ _ => simp [CamelStep.eaten] at *
    | pickUp _ _ _ => simp [CamelStep.eaten] at *
    | walk _ _ _ => simp [CamelStep.eaten] at *
  have hpot2 := statePotential_eatingFree_le hB (heat.valid hv_sa) t₂ he2 hmax2
  set L₁ := t₁.leftLen b1 + t₂.leftLen b1
  set L₂ := t₁.rightLen b1 + t₂.rightLen b1
  have hL_sum : L₁ + L₂ = 1 := by
    have h1 := t₁.leftLen_add_rightLen b1
    have h2 := t₂.leftLen_add_rightLen b1
    linarith
  have hL1_ge : b1 - x_eat ≤ L₁ := by
    by_cases hL2 : L₂ = 0
    · linarith
    · have hL2_pos : 0 < L₂ := lt_of_le_of_ne
        (add_nonneg (t₁.rightLen_nonneg b1) (t₂.rightLen_nonneg b1)) (Ne.symm hL2)
      rcases lt_or_eq_of_le (t₁.rightLen_nonneg b1) with hr1 | hr1
      · have hcross1 : b1 < t₁.maxPos := by
          by_contra hnc
          push Not at hnc
          have hzero := t₁.rightLen_eq_zero_of_maxPos_le b1 hnc
          linarith
        have h1 := t₁.leftLen_ge_of_cross_right b1 (le_of_lt hxb1) hcross1
        linarith [t₂.leftLen_nonneg b1]
      · have hr2 : 0 < t₂.rightLen b1 := by linarith
        have hcross2 : b1 < t₂.maxPos := by
          by_contra hnc
          push Not at hnc
          have hzero := t₂.rightLen_eq_zero_of_maxPos_le b1 hnc
          linarith
        have hsb : sb.pos = x_eat := by
          cases heat with
          | eatFromBack _ _ => rfl
          | eatFromStock _ _ => rfl
          | drop _ _ => simp [CamelStep.eaten] at *
          | pickUp _ _ _ => simp [CamelStep.eaten] at *
          | walk _ _ _ => simp [CamelStep.eaten] at *
        have h1 := t₂.leftLen_ge_of_cross b1 (by linarith) hcross2
        rw [hsb] at h1
        linarith [t₁.leftLen_nonneg b1]
  have hgain_le :
      (1 + 2 / (B : ℝ)) ^ k * L₁ + (1 + 2 / (B : ℝ)) ^ (k + 1) * L₂ ≤ potential B x_eat := by
    have hr_le : (1 + 2 / (B : ℝ)) ^ k ≤ (1 + 2 / (B : ℝ)) ^ (k + 1) := by
      rw [zpow_add_one₀ (by positivity)]
      have : 0 ≤ (1 + 2 / (B : ℝ)) ^ k := zpow_nonneg (by positivity) k
      nlinarith [show (0 : ℝ) < 2 / B by positivity]
    have hL2_eq : L₂ = 1 - L₁ := by linarith
    rw [hL2_eq]
    have h1 :
        (1 + 2 / (B : ℝ)) ^ k * L₁ + (1 + 2 / (B : ℝ)) ^ (k + 1) * (1 - L₁) ≤
          (1 + 2 / (B : ℝ)) ^ k * (b1 - x_eat) +
          (1 + 2 / (B : ℝ)) ^ (k + 1) * (1 - (b1 - x_eat)) := by
      nlinarith
    have h2 :
        (1 + 2 / (B : ℝ)) ^ k * (b1 - x_eat) +
        (1 + 2 / (B : ℝ)) ^ (k + 1) * (1 - (b1 - x_eat)) = potential B x_eat := by
      rw [potential_def]
      change (1 + 2 / (B : ℝ)) ^ k * ((k : ℝ) + 1 - x_eat) +
        (1 + 2 / (B : ℝ)) ^ (k + 1) * (1 - ((k : ℝ) + 1 - x_eat)) =
        (1 + 2 / (B : ℝ)) ^ k * (1 + (2 / (B : ℝ)) * (x_eat - (k : ℝ)))
      rw [zpow_add_one₀ (by positivity)]
      ring
    linarith
  have hgain_split :
      (1 + 2 / (B : ℝ)) ^ k * t₁.leftLen b1 + (1 + 2 / (B : ℝ)) ^ (k + 1) * t₁.rightLen b1 +
      ((1 + 2 / (B : ℝ)) ^ k * t₂.leftLen b1 + (1 + 2 / (B : ℝ)) ^ (k + 1) * t₂.rightLen b1) =
      (1 + 2 / (B : ℝ)) ^ k * L₁ + (1 + 2 / (B : ℝ)) ^ (k + 1) * L₂ := by
    simp only [L₁, L₂]
    ring
  linarith

end Papers.arxiv_2404_02828
