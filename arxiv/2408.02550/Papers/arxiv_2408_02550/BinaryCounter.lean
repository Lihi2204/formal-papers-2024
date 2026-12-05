module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.Defs

import Mathlib.Data.Nat.Log

/-!
# Binary Counter Tiling System $\mathcal{C}(b, k')$

Formalization of the binary countdown counter gadget $\mathcal{C}(b, k')$ (`Section 3`,
`Limiting tiling size`, `Figure fig:counter`) of Michał Makowski's paper
*On the Complexity of the Conditional Independence Implication Problem With Bounded Cardinalities*
(`arXiv:2408.02550v1`).

## Main declarations

- `CounterTile`, `counterTileOfNat`, `counterTileEquiv`, `counterHorizTile`, `counterVertTile`.
- `counterTilingSystem`, `counterStartTile`, `counterEndTile`.
- `counterTiling_exists`, `counterTiling_exact_size`, `chooseCounterParams`,
  `chooseCounterParams_spec`.

## Source correspondence

- `ci-conexptime.tex`, Section 3 (`Limiting tiling size`,
  `Figure fig:counter`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

/-! ### Section 1: Binary Counter Tiling System $\mathcal{C}(b, k')$ -/

/-- Tiles of the shifting binary countdown counter $\mathcal{C}(b, k')$ (`Figure fig:counter`):
upper-left blank filler `blankUL`, bottom-right blank filler `blankBR`, top-right vertical padding
chain `pad j` (`j < b`), memorized initial top row `init j` (`j ≤ b`), general counter body tiles
`body a r inBw bw`, and final underflow tile `star` ($\star$). -/
inductive CounterTile (b : ℕ) where
  /-- Upper-left blank filler tile. -/
  | blankUL
  /-- Bottom-right blank filler tile. -/
  | blankBR
  /-- Final underflow tile $\star$ ($c_1$). -/
  | star
  /-- General counter body tile $a_r^{\text{inBw},\text{bw}}$. -/
  | body (a r : Option Bool) (inBw bw : Bool)
  /-- Top-right vertical padding chain (`pad (b - 1)` is the start tile $c_0$). -/
  | pad (j : Fin b)
  /-- Memorized top row of the initial binary value $k'$. -/
  | init (j : Fin (b + 1))
  deriving DecidableEq

section CounterEncoding

/-- Encode an `Option Bool` as `{0, 1, 2}`. -/
@[expose] def optBoolToIdx : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- Decode `{0, 1, 2}` into an `Option Bool`. -/
@[expose] def optBoolOfIdx : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

/-- Encode a `Bool` as `{0, 1}`. -/
@[expose] def boolToIdx (b : Bool) : ℕ := if b then 1 else 0

/-- Decode parity into a `Bool`. -/
@[expose] def boolOfIdx (n : ℕ) : Bool := decide (n % 2 = 1)

/-- Encode the 4 parameters of `CounterTile.body` into `{0, ..., 35}`. -/
@[expose] def bodyCode (a r : Option Bool) (inBw bw : Bool) : ℕ :=
  12 * optBoolToIdx a + 4 * optBoolToIdx r + 2 * boolToIdx inBw + boolToIdx bw

private lemma bodyCode_lt (a r : Option Bool) (inBw bw : Bool) : bodyCode a r inBw bw < 36 := by
  cases a <;> cases r <;> cases inBw <;> cases bw <;> decide +revert

private lemma bodyCode_decomp (a r : Option Bool) (inBw bw : Bool) :
    let c := bodyCode a r inBw bw
    optBoolOfIdx (c / 12) = a ∧ optBoolOfIdx ((c / 4) % 3) = r ∧
    boolOfIdx (c / 2) = inBw ∧ boolOfIdx c = bw := by
  cases a <;> cases r <;> cases inBw <;> cases bw <;> decide +revert

private lemma bodyCode_recomp :
    ∀ c ∈ List.range 36,
      bodyCode (optBoolOfIdx (c / 12)) (optBoolOfIdx ((c / 4) % 3))
        (boolOfIdx (c / 2)) (boolOfIdx c) = c := by
  decide

/-- Encode a `CounterTile b` into `{0, ..., 2 * b + 39}`. -/
@[expose] def counterTileToNat {b : ℕ} : CounterTile b → ℕ
  | .blankUL => 0
  | .blankBR => 1
  | .star => 2
  | .body a r inBw bw => 3 + bodyCode a r inBw bw
  | .pad j => 39 + j.1
  | .init j => 39 + b + j.1

/-- Upper bound `counterTileToNat t < 2 * b + 40`. -/
theorem counterTileToNat_lt {b : ℕ} (t : CounterTile b) :
    counterTileToNat t < 2 * b + 40 := by
  cases t with
  | blankUL | blankBR | star => simp [counterTileToNat]
  | body a r inBw bw => have := bodyCode_lt a r inBw bw; simp [counterTileToNat]; omega
  | pad j | init j => simp [counterTileToNat]; omega

/-- Decode a natural number `< 2 * b + 40` into a `CounterTile b`. -/
@[expose] def counterTileOfNat (b n : ℕ) : CounterTile b :=
  if n = 0 then .blankUL
  else if n = 1 then .blankBR
  else if n = 2 then .star
  else if h39 : n < 39 then
    let c := n - 3
    .body (optBoolOfIdx (c / 12)) (optBoolOfIdx ((c / 4) % 3)) (boolOfIdx (c / 2)) (boolOfIdx c)
  else if hb : n < 39 + b then
    .pad ⟨n - 39, by omega⟩
  else if hi : n < 39 + b + (b + 1) then
    .init ⟨n - (39 + b), by omega⟩
  else .blankUL

/-- Left inverse `counterTileOfNat b (counterTileToNat t) = t`. -/
theorem counterTileOfNat_toNat {b : ℕ} (t : CounterTile b) :
    counterTileOfNat b (counterTileToNat t) = t := by
  cases t with
  | blankUL | blankBR | star => rfl
  | body a r inBw bw =>
    have hc := bodyCode_lt a r inBw bw
    obtain ⟨h1, h2, h3, h4⟩ := bodyCode_decomp a r inBw bw
    simp only [counterTileOfNat, counterTileToNat, show 3 + bodyCode a r inBw bw ≠ 0 by omega,
      show 3 + bodyCode a r inBw bw ≠ 1 by omega, show 3 + bodyCode a r inBw bw ≠ 2 by omega,
      show 3 + bodyCode a r inBw bw < 39 by omega, ↓reduceIte, ↓reduceDIte,
      Nat.add_sub_cancel_left]
    rw [h1, h2, h3, h4]
  | pad j =>
    simp only [counterTileOfNat, counterTileToNat, show 39 + j.1 ≠ 0 by omega,
      show 39 + j.1 ≠ 1 by omega, show 39 + j.1 ≠ 2 by omega,
      show ¬ (39 + j.1 < 39) by omega, show 39 + j.1 < 39 + b by omega,
      ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  | init j =>
    simp only [counterTileOfNat, counterTileToNat, show 39 + b + j.1 ≠ 0 by omega,
      show 39 + b + j.1 ≠ 1 by omega, show 39 + b + j.1 ≠ 2 by omega,
      show ¬ (39 + b + j.1 < 39) by omega, show ¬ (39 + b + j.1 < 39 + b) by omega,
      show 39 + b + j.1 < 39 + b + (b + 1) by omega,
      ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Right inverse `counterTileToNat (counterTileOfNat b n) = n` for `n < 2 * b + 40`. -/
theorem counterTileToNat_ofNat {b n : ℕ} (hn : n < 2 * b + 40) :
    counterTileToNat (counterTileOfNat b n) = n := by
  unfold counterTileOfNat
  split_ifs with h0 h1 h2 h39 hb hi
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · have hmem : n - 3 ∈ List.range 36 := List.mem_range.mpr (by omega)
    have hrec := bodyCode_recomp (n - 3) hmem
    simp only [counterTileToNat]; omega
  · simp only [counterTileToNat]; omega
  · simp only [counterTileToNat]; omega
  · omega

/-- Explicit equivalence between `CounterTile b` and `Fin (2 * b + 40)`. -/
@[expose] def counterTileEquiv (b : ℕ) : CounterTile b ≃ Fin (2 * b + 40) where
  toFun t := ⟨counterTileToNat t, counterTileToNat_lt t⟩
  invFun i := counterTileOfNat b i.1
  left_inv := counterTileOfNat_toNat
  right_inv i := Fin.ext (counterTileToNat_ofNat i.2)

/-- Horizontal neighbor compatibility relation for `CounterTile b`. -/
@[expose] def counterHorizTile {b : ℕ} : CounterTile b → CounterTile b → Bool
  | .blankUL, .blankUL => true
  | .blankUL, .pad _ => true
  | .blankUL, .init j => decide (j.1 = 0)
  | .blankUL, .body a r inBw bw => decide (a = none ∧ r.isSome ∧ inBw = false ∧ bw = false)
  | .init j₁, .init j₂ => decide (j₁.1 + 1 = j₂.1)
  | .body _ (some r) inBw _, .body (some a₂) _ _ bw₂ => decide (r = a₂ ∧ inBw = bw₂)
  | .body _ none _ _, .blankBR => true
  | .star, .body (some a₂) _ _ bw₂ => decide (a₂ = true ∧ bw₂ = true)
  | .blankBR, .blankBR => true
  | _, _ => false

/-- Vertical neighbor compatibility relation for `CounterTile b` initialized to `k'`. -/
@[expose] def counterVertTile {b : ℕ} (k' : ℕ) : CounterTile b → CounterTile b → Bool
  | .blankUL, .blankUL => true
  | .pad j₁, .pad j₂ => decide (j₁.1 + 1 = j₂.1)
  | .init j, .pad j₀ => decide (j.1 = b ∧ j₀.1 = 0)
  | .init j, .blankUL => decide (j.1 < b)
  | .body a r inBw bw, .blankUL => decide (a = none ∧ r.isSome ∧ inBw = false ∧ bw = false)
  | .star, .blankUL => true
  | .body (some a_bot) r_bot inBw_bot bw_bot, .init j =>
    if j.1 < b then
      let bit := k'.testBit (b - (j.1 + 1))
      decide (a_bot = xor bit inBw_bot ∧ bw_bot = (!bit && inBw_bot) ∧
        (r_bot = none → inBw_bot = true))
    else false
  | .blankBR, .init j => decide (j.1 = b)
  | .body (some a_bot) r_bot inBw_bot bw_bot, .body _ (some bit) _ _ =>
    decide (a_bot = xor bit inBw_bot ∧ bw_bot = (!bit && inBw_bot) ∧
      (r_bot = none → inBw_bot = true))
  | .blankBR, .body _ none _ _ => true
  | .blankBR, .blankBR => true
  | _, _ => false

end CounterEncoding

/-- Definitional unfolding of `optBoolOfIdx`. -/
lemma optBoolOfIdx_def (n : ℕ) :
    optBoolOfIdx n = match n with | 0 => none | 1 => some false | _ => some true := by
  cases n with | zero => rfl | succ m => cases m <;> rfl

/-- Definitional unfolding of `boolOfIdx`. -/
lemma boolOfIdx_def (n : ℕ) : boolOfIdx n = decide (n % 2 = 1) := by
  unfold boolOfIdx; rfl

/-- Definitional unfolding of `counterTileOfNat`. -/
lemma counterTileOfNat_def (b n : ℕ) :
    counterTileOfNat b n =
      if n = 0 then .blankUL
      else if n = 1 then .blankBR
      else if n = 2 then .star
      else if h39 : n < 39 then
        let c := n - 3
        .body (optBoolOfIdx (c / 12)) (optBoolOfIdx ((c / 4) % 3)) (boolOfIdx (c / 2))
          (boolOfIdx c)
      else if hb : n < 39 + b then .pad ⟨n - 39, by omega⟩
      else if hi : n < 39 + b + (b + 1) then .init ⟨n - (39 + b), by omega⟩
      else .blankUL := by
  unfold counterTileOfNat; rfl

/-- Definitional characterization of `counterHorizTile`. -/
lemma counterHorizTile_def {b : ℕ} (t₁ t₂ : CounterTile b) :
    counterHorizTile t₁ t₂ =
      match t₁, t₂ with
      | .blankUL, .blankUL => true
      | .blankUL, .pad _ => true
      | .blankUL, .init j => decide (j.1 = 0)
      | .blankUL, .body a r inBw bw => decide (a = none ∧ r.isSome ∧ inBw = false ∧ bw = false)
      | .init j₁, .init j₂ => decide (j₁.1 + 1 = j₂.1)
      | .body _ (some r) inBw _, .body (some a₂) _ _ bw₂ => decide (r = a₂ ∧ inBw = bw₂)
      | .body _ none _ _, .blankBR => true
      | .star, .body (some a₂) _ _ bw₂ => decide (a₂ = true ∧ bw₂ = true)
      | .blankBR, .blankBR => true
      | _, _ => false := by
  cases t₁ with
  | blankUL | blankBR | star | pad _ | init _ =>
    cases t₂ <;> rfl
  | body a₁ r₁ inBw₁ bw₁ =>
    cases t₂ with
    | blankUL | blankBR | star | pad _ | init _ =>
      cases r₁ <;> rfl
    | body a₂ r₂ inBw₂ bw₂ =>
      cases r₁ <;> cases a₂ <;> rfl

/-- Definitional characterization of `counterVertTile`. -/
lemma counterVertTile_def {b : ℕ} (k' : ℕ) (t₁ t₂ : CounterTile b) :
    counterVertTile k' t₁ t₂ =
      match t₁, t₂ with
      | .blankUL, .blankUL => true
      | .pad j₁, .pad j₂ => decide (j₁.1 + 1 = j₂.1)
      | .init j, .pad j₀ => decide (j.1 = b ∧ j₀.1 = 0)
      | .init j, .blankUL => decide (j.1 < b)
      | .body a r inBw bw, .blankUL =>
        decide (a = none ∧ r.isSome ∧ inBw = false ∧ bw = false)
      | .star, .blankUL => true
      | .body (some a_bot) r_bot inBw_bot bw_bot, .init j =>
        if j.1 < b then
          let bit := k'.testBit (b - (j.1 + 1))
          decide (a_bot = xor bit inBw_bot ∧ bw_bot = (!bit && inBw_bot) ∧
            (r_bot = none → inBw_bot = true))
        else false
      | .blankBR, .init j => decide (j.1 = b)
      | .body (some a_bot) r_bot inBw_bot bw_bot, .body _ (some bit) _ _ =>
        decide (a_bot = xor bit inBw_bot ∧ bw_bot = (!bit && inBw_bot) ∧
          (r_bot = none → inBw_bot = true))
      | .blankBR, .body _ none _ _ => true
      | .blankBR, .blankBR => true
      | _, _ => false := by
  cases t₁ with
  | blankUL | blankBR | star | pad _ | init _ =>
    cases t₂ <;> rfl
  | body a₁ r₁ inBw₁ bw₁ =>
    cases a₁ with
    | none => cases t₂ <;> rfl
    | some _ =>
      cases t₂ with
      | blankUL | blankBR | star | pad _ | init _ => rfl
      | body a₂ r₂ inBw₂ bw₂ => cases r₂ <;> rfl

/-- Binary countdown counter tiling system $\mathcal{C}(b, k')$ (`Figure fig:counter`) of size
`2 * b + 40` tiles, counting down from $k' < 2^b$ in $b$ bits with $b$ top padding rows so that
valid tilings with `counterStartTile` at the top-right and `counterEndTile` at the bottom-left have
exact dimensions `(k' + b + 2) × (k' + b + 2)`. -/
@[expose] def counterTilingSystem (b k' : ℕ) (_hb : 0 < b) (_hk' : k' < 2 ^ b) : TilingSystem where
  numTiles := 2 * b + 40
  horiz i j := counterHorizTile ((counterTileEquiv b).symm i) ((counterTileEquiv b).symm j)
  vert i j := counterVertTile k' ((counterTileEquiv b).symm i) ((counterTileEquiv b).symm j)

/-- Top-right starting tile $c_0$ of `counterTilingSystem b k' hb hk'`. -/
@[expose] def counterStartTile {b k' : ℕ} {hb : 0 < b} {hk' : k' < 2 ^ b} :
    Fin (counterTilingSystem b k' hb hk').numTiles :=
  counterTileEquiv b (.pad ⟨b - 1, Nat.sub_lt hb Nat.one_pos⟩)

/-- Bottom-left final tile $c_1 = \star$ of `counterTilingSystem b k' hb hk'`. -/
@[expose] def counterEndTile {b k' : ℕ} {hb : 0 < b} {hk' : k' < 2 ^ b} :
    Fin (counterTilingSystem b k' hb hk').numTiles :=
  counterTileEquiv b .star

/-- Definitional unfolding of `counterTilingSystem`. -/
lemma counterTilingSystem_def (b k' : ℕ) (hb : 0 < b) (hk' : k' < 2 ^ b) :
    counterTilingSystem b k' hb hk' =
      { numTiles := 2 * b + 40
        horiz := fun i j ↦
          counterHorizTile ((counterTileEquiv b).symm i) ((counterTileEquiv b).symm j)
        vert := fun i j ↦
          counterVertTile k' ((counterTileEquiv b).symm i) ((counterTileEquiv b).symm j) } := by
  unfold counterTilingSystem; rfl

/-- Definitional unfolding of `counterStartTile`. -/
lemma counterStartTile_def {b k' : ℕ} {hb : 0 < b} {hk' : k' < 2 ^ b} :
    (counterStartTile : Fin (counterTilingSystem b k' hb hk').numTiles) =
      counterTileEquiv b (.pad ⟨b - 1, Nat.sub_lt hb Nat.one_pos⟩) := by
  unfold counterStartTile; rfl

/-- Definitional unfolding of `counterEndTile`. -/
lemma counterEndTile_def {b k' : ℕ} {hb : 0 < b} {hk' : k' < 2 ^ b} :
    (counterEndTile : Fin (counterTilingSystem b k' hb hk').numTiles) =
      counterTileEquiv b .star := by
  unfold counterEndTile; rfl

/-- Right-inverse action of `counterTileEquiv b` on `Fin (2 * b + 40)`. -/
@[simp] lemma counterTileEquiv_symm_apply (b : ℕ) (i : Fin (2 * b + 40)) :
    (counterTileEquiv b).symm i = counterTileOfNat b i.1 := by
  unfold counterTileEquiv; rfl

/-- Underlying natural-number index of `counterStartTile`. -/
@[simp] lemma counterStartTile_val {b k' : ℕ} {hb : 0 < b} {hk' : k' < 2 ^ b} :
    (counterStartTile (b := b) (k' := k') (hb := hb) (hk' := hk')).1 = 39 + (b - 1) := by
  unfold counterStartTile counterTileEquiv counterTileToNat; rfl

/-- Underlying natural-number index of `counterEndTile`. -/
@[simp] lemma counterEndTile_val {b k' : ℕ} {hb : 0 < b} {hk' : k' < 2 ^ b} :
    (counterEndTile (b := b) (k' := k') (hb := hb) (hk' := hk')).1 = 2 := by
  unfold counterEndTile counterTileEquiv counterTileToNat; rfl

section CounterProofs

private lemma testBit_lt_two_pow (a p : ℕ) (ha : a < 2 ^ p) : a.testBit p = false := by
  induction p generalizing a with
  | zero => simp only [pow_zero, Nat.lt_one_iff] at ha; subst ha; rfl
  | succ p ih =>
    rw [Nat.testBit_succ]
    exact ih (a / 2) (by rw [pow_succ'] at ha; omega)

private lemma testBit_succ_iff_xor (v p : ℕ) :
    (v + 1).testBit p = xor (v.testBit p) (decide (∀ m < p, v.testBit m = true)) := by
  induction p generalizing v with
  | zero =>
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, Nat.testBit_zero]
    rcases Nat.even_or_odd' v with ⟨k, rfl | rfl⟩ <;> simp; omega
  | succ p ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ]
    rcases Nat.even_or_odd' v with ⟨k, rfl | rfl⟩
    · have h0 : (2 * k).testBit 0 = false := by simp [Nat.testBit_zero]
      have hnot : ¬ (∀ m < p + 1, (2 * k).testBit m = true) := fun hall ↦ by
        have := hall 0 (Nat.zero_lt_succ p); rw [h0] at this; cases this
      rw [show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega,
        decide_eq_false hnot, Bool.xor_false]
    · have hdiv1 : (2 * k + 1) / 2 = k := by omega
      rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, hdiv1, ih k]
      congr 1; apply decide_eq_decide.mpr
      refine ⟨fun hall m hm ↦ ?_, fun hall m hm ↦ ?_⟩
      · cases m with
        | zero => simp [Nat.testBit_zero]
        | succ m => rw [Nat.testBit_succ, hdiv1]; exact hall m (by omega)
      · have h := hall (m + 1) (by omega); rwa [Nat.testBit_succ, hdiv1] at h

private lemma testBit_eq_xor_succ (v p : ℕ) :
    v.testBit p = xor ((v + 1).testBit p) (decide (∀ m < p, v.testBit m = true)) := by
  rw [testBit_succ_iff_xor]
  cases v.testBit p <;> cases decide (∀ m < p, v.testBit m = true) <;> rfl

private lemma testBit_succ_borrow_iff (v p : ℕ) :
    (∀ m ≤ p, v.testBit m = true) ↔
      (!(v + 1).testBit p = true ∧ ∀ m < p, v.testBit m = true) := by
  have h1 := testBit_eq_xor_succ v p
  refine ⟨fun hall ↦ ⟨?_, fun m hm ↦ hall m (by omega)⟩, fun ⟨hb0, hall⟩ m hm ↦ ?_⟩
  · have ht := hall p le_rfl
    rw [h1, decide_eq_true (fun m hm ↦ hall m (by omega)), Bool.xor_true] at ht
    cases hbit : (v + 1).testBit p <;> simp_all
  · rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact hall m hlt
    · rw [h1, decide_eq_true hall, Bool.xor_true]; exact hb0

private lemma testBit_eq_of_lt_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ p < n, a.testBit p = b.testBit p) : a = b := by
  apply Nat.eq_of_testBit_eq fun p ↦ ?_
  by_cases hp : p < n
  · exact h p hp
  · rw [testBit_lt_two_pow a p (ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      testBit_lt_two_pow b p (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

private def bodyCell (b v j : ℕ) : CounterTile b :=
  let a : Option Bool := if j = 0 then none else some (v.testBit (b - j))
  let r : Option Bool := if j = b then none else some (v.testBit (b - (j + 1)))
  let inBw : Bool :=
    if j = 0 then false else if j = b then true else decide (∀ m < b - j, v.testBit m = true)
  let bw : Bool := decide (0 < j ∧ ∀ m ≤ b - j, v.testBit m = true)
  .body a r inBw bw

private def counterGrid (b k' x y : ℕ) : CounterTile b :=
  let y₀ := k' + 1
  if y₀ < y then
    if hx : x = k' + b + 1 ∧ y - (k' + 2) < b then .pad ⟨y - (k' + 2), hx.2⟩
    else .blankUL
  else if y = y₀ then
    if x < y₀ then .blankUL
    else if hx2 : x - y₀ < b + 1 then .init ⟨x - y₀, hx2⟩
    else .blankUL
  else if x < y then .blankUL
  else if y + b < x then .blankBR
  else if y = 0 then
    if x = 0 then .star
    else .body (some true) (if x = b then none else some true) true true
  else
    bodyCell b (y - 1) (x - y)

private lemma counterGrid_of_gt {b k' x y : ℕ} (hy : k' + 1 < y) (hyb : y < k' + b + 2) :
    counterGrid b k' x y =
      if x = k' + b + 1 then .pad ⟨y - (k' + 2), by omega⟩ else .blankUL := by
  unfold counterGrid; dsimp only; split_ifs <;> first | rfl | omega

private lemma counterGrid_of_eq {b k' x y : ℕ} (hy : y = k' + 1) (hxb : x < k' + b + 2) :
    counterGrid b k' x y =
      if x < k' + 1 then .blankUL else .init ⟨x - (k' + 1), by omega⟩ := by
  unfold counterGrid; dsimp only; split_ifs <;> first | rfl | omega

private lemma counterGrid_of_lt_left {b k' x y : ℕ} (hy : y < k' + 1) (hx : x < y) :
    counterGrid b k' x y = .blankUL := by
  unfold counterGrid; dsimp only; split_ifs <;> first | rfl | omega

private lemma counterGrid_of_gt_right {b k' x y : ℕ} (hy : y < k' + 1) (hx : y + b < x) :
    counterGrid b k' x y = .blankBR := by
  unfold counterGrid; dsimp only; split_ifs <;> first | rfl | omega

private lemma counterGrid_of_zero {b k' x y : ℕ} (hy0 : y = 0) (hx : x ≤ b) :
    counterGrid b k' x y =
      if x = 0 then .star
      else .body (some true) (if x = b then none else some true) true true := by
  unfold counterGrid; dsimp only; split_ifs <;> first | rfl | omega

private lemma counterGrid_of_body {b k' x y : ℕ}
    (hy1 : 0 < y) (hy2 : y < k' + 1) (hx1 : y ≤ x) (hx2 : x ≤ y + b) :
    counterGrid b k' x y = bodyCell b (y - 1) (x - y) := by
  unfold counterGrid; dsimp only; split_ifs <;> first | rfl | omega

private lemma bodyCell_horiz {b v j : ℕ} (hb : 0 < b) (hv : v < 2 ^ b - 1) (hj : j < b) :
    counterHorizTile (bodyCell b v j) (bodyCell b v (j + 1)) = true := by
  dsimp only [bodyCell]
  by_cases hj0 : j = 0
  · subst hj0
    have hnotall : ¬ (∀ m ≤ b - 1, v.testBit m = true) := by
      intro hall
      have hlt : v < 2 ^ b := by have := Nat.two_pow_pos b; omega
      have hv_eq : v = 2 ^ b - 1 := testBit_eq_of_lt_two_pow hlt
        (Nat.sub_lt (Nat.two_pow_pos b) Nat.one_pos) fun p hp ↦ by
          rw [hall p (by omega), Nat.testBit_two_pow_sub_one, decide_eq_true hp]
      omega
    have hbw : decide (0 < (1 : ℕ) ∧ ∀ m ≤ b - 1, v.testBit m = true) = false :=
      decide_eq_false fun ⟨_, hall⟩ ↦ hnotall hall
    simp only [↓reduceIte, show (0 : ℕ) ≠ b by omega, show (0 + 1 : ℕ) ≠ 0 by omega,
      show b - (0 + 1) = b - 1 by omega, hbw]
    rw [counterHorizTile_def]
    simp
  · have hiff : decide (∀ m < b - j, v.testBit m = true) =
        decide (0 < j + 1 ∧ ∀ m ≤ b - (j + 1), v.testBit m = true) :=
      decide_eq_decide.mpr ⟨fun hall ↦ ⟨by omega, fun m hm ↦ hall m (by omega)⟩,
        fun ⟨_, hall⟩ m hm ↦ hall m (by omega)⟩
    simp only [hj0, show j ≠ b by omega, show j + 1 ≠ 0 by omega, ↓reduceIte, hiff]
    rw [counterHorizTile_def]
    simp

private lemma counterGrid_horiz {b k' m n : ℕ} (hb : 0 < b) (hk' : k' < 2 ^ b)
    (hm : m + 1 < k' + b + 2) (hn : n < k' + b + 2) :
    counterHorizTile (counterGrid b k' m n) (counterGrid b k' (m + 1) n) = true := by
  by_cases hy : k' + 1 < n
  · rw [counterGrid_of_gt hy hn, counterGrid_of_gt hy hn]
    have hm_ne : m ≠ k' + b + 1 := by omega
    rw [ite_eq_right (fun h ↦ hm_ne h)]
    split_ifs <;> simp [counterHorizTile]
  · by_cases hy0 : n = k' + 1
    · rw [counterGrid_of_eq hy0 (by omega), counterGrid_of_eq hy0 hm]
      by_cases hx1 : m + 1 < k' + 1
      · simp [hx1, show m < k' + 1 by omega, counterHorizTile]
      · by_cases hx0 : m < k' + 1
        · simp [hx1, hx0, show m + 1 - (k' + 1) = 0 by omega, counterHorizTile]
        · simp [hx1, hx0, counterHorizTile]; omega
    · have hyn : n < k' + 1 := by omega
      by_cases hxL : m + 1 < n
      · rw [counterGrid_of_lt_left hyn (by omega), counterGrid_of_lt_left hyn hxL]; rfl
      · by_cases hxR : n + b < m
        · rw [counterGrid_of_gt_right hyn hxR, counterGrid_of_gt_right hyn (by omega)]; rfl
        · by_cases hyZ : n = 0
          · by_cases hm0 : m = 0
            · rw [counterGrid_of_zero hyZ (by omega), counterGrid_of_zero hyZ (by omega)]
              simp [hm0, counterHorizTile]
            · by_cases hmb : m = b
              · rw [counterGrid_of_zero hyZ (by omega), counterGrid_of_gt_right hyn (by omega)]
                simp [show b ≠ 0 by omega, hmb, counterHorizTile]
              · rw [counterGrid_of_zero hyZ (by omega), counterGrid_of_zero hyZ (by omega)]
                simp [hm0, hmb, counterHorizTile]
          · by_cases hmL : m < n
            · rw [counterGrid_of_lt_left hyn hmL,
                counterGrid_of_body (by omega) hyn (by omega) (by omega)]
              simp [bodyCell, show m + 1 - n = 0 by omega, show ¬ (0 : ℕ) = b by omega,
                counterHorizTile]
            · by_cases hmR : m = n + b
              · rw [counterGrid_of_body (by omega) hyn (by omega) (by omega),
                  counterGrid_of_gt_right hyn (by omega)]
                simp [bodyCell, show m - n = b by omega, counterHorizTile]
              · rw [counterGrid_of_body (by omega) hyn (by omega) (by omega),
                  counterGrid_of_body (by omega) hyn (by omega) (by omega),
                  show m + 1 - n = (m - n) + 1 by omega]
                exact bodyCell_horiz hb (by omega) (by omega)

private lemma bodyCell_vert_aux {b v j : ℕ} (hj0 : 0 < j) (_hjb : j ≤ b) :
    let p := b - j
    let bit := (v + 1).testBit p
    let a_bot := v.testBit p
    let r_bot : Option Bool := if j = b then none else some (v.testBit (b - (j + 1)))
    let inBw_bot : Bool :=
      if j = 0 then false else if j = b then true else decide (∀ m < p, v.testBit m = true)
    let bw_bot : Bool := decide (0 < j ∧ ∀ m ≤ p, v.testBit m = true)
    a_bot = xor bit inBw_bot ∧ bw_bot = (!bit && inBw_bot) ∧
      (r_bot = none → inBw_bot = true) := by
  intro p bit a_bot r_bot inBw_bot bw_bot
  have h1 := testBit_eq_xor_succ v p
  have hjne : j ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · by_cases hjb' : j = b
    · have hp0 : p = 0 := by omega
      have hbne : b ≠ 0 := by omega
      dsimp only [a_bot, bit, inBw_bot]
      rw [h1, hp0]
      simp [hjb', hbne]
    · simp [a_bot, bit, inBw_bot, hjne, hjb', p, h1]
  · by_cases hjb' : j = b
    · have hp0 : p = 0 := by omega
      have hbne : b ≠ 0 := by omega
      have hb := testBit_succ_borrow_iff v 0
      dsimp only [bw_bot, bit, inBw_bot]
      simp only [hjb', hbne, ↓reduceIte, hp0, Bool.and_true]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      refine ⟨fun ⟨_, hall⟩ ↦ ?_, fun h ↦ ⟨by omega, fun m hm ↦ ?_⟩⟩
      · have h0 : !(v + 1).testBit 0 = true := (hb.mp (fun _ hm' ↦ hall _ (by omega))).1
        simpa using h0
      · rw [Nat.le_zero.mp hm]
        exact (hb.mpr ⟨by simpa using h, fun _ hlt ↦ False.elim (Nat.not_lt_zero _ hlt)⟩) 0 le_rfl
    · have hb := testBit_succ_borrow_iff v p
      rw [Bool.eq_iff_iff]; dsimp only [bw_bot, bit, inBw_bot]
      simp only [hjne, hjb', ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨fun ⟨_, hall⟩ ↦ ⟨?_, fun m hm ↦ hall m (by omega)⟩,
        fun h ↦ ⟨hj0, hb.mpr ⟨?_, h.2⟩⟩⟩
      · have hbit := (hb.mp hall).1
        cases hv : (v + 1).testBit p <;> simp_all
      · cases hv : (v + 1).testBit p <;> simp_all
  · intro hr; dsimp only [r_bot, inBw_bot] at hr ⊢
    simp only [hjne, ↓reduceIte]
    split_ifs at hr ⊢; rfl

private lemma counterGrid_vert {b k' m n : ℕ} (hb : 0 < b)
    (hm : m < k' + b + 2) (hn : n + 1 < k' + b + 2) :
    counterVertTile k' (counterGrid b k' m n) (counterGrid b k' m (n + 1)) = true := by
  by_cases hy : k' + 1 < n
  · rw [counterGrid_of_gt hy (by omega), counterGrid_of_gt (by omega) hn]
    by_cases hx : m = k' + b + 1 <;> simp [hx, counterVertTile]; omega
  · by_cases hy1 : n = k' + 1
    · rw [counterGrid_of_eq hy1 hm, counterGrid_of_gt (by omega) hn]
      by_cases hx : m < k' + 1
      · simp [hx, show m ≠ k' + b + 1 by omega, counterVertTile]
      · by_cases hxR : m = k' + b + 1 <;> simp [hx, hxR, counterVertTile] <;> omega
    · by_cases hy0 : n + 1 = k' + 1
      · have hnk : n = k' := by omega
        rw [counterGrid_of_eq hy0 hm]
        by_cases hxL : m < k' + 1
        · simp only [hxL, ↓reduceIte]
          by_cases hmk : m < k'
          · rw [counterGrid_of_lt_left (by omega) (show m < n by omega)]; rfl
          · have hmeq : m = k' := by omega
            by_cases hk0 : k' = 0
            · rw [counterGrid_of_zero (by omega) (by omega)]; simp [hk0, hmeq, counterVertTile]
            · rw [counterGrid_of_body (by omega) (by omega) (by omega) (by omega)]
              simp [bodyCell, hmeq, hnk, show (0 : ℕ) ≠ b by omega, counterVertTile]
        · simp only [hxL, ↓reduceIte]
          by_cases hmb : m = k' + b + 1
          · rw [counterGrid_of_gt_right (by omega) (by omega)]; simp [hmb, counterVertTile]
          · by_cases hk0 : k' = 0
            · rw [counterGrid_of_zero (by omega) (by omega)]
              simp only [hk0] at hxL hmb ⊢
              simp only [show m ≠ 0 by omega, ↓reduceIte, counterVertTile,
                show m - 1 < b by omega, decide_eq_true_eq]
              have h0 : ∀ p, (0 : ℕ).testBit p = false := fun p ↦ by simp
              simp [h0]
            · rw [counterGrid_of_body (by omega) (by omega) (by omega) (by omega)]
              have haux := bodyCell_vert_aux (b := b) (v := k' - 1) (j := m - k')
                (by omega) (by omega)
              rw [show k' - 1 + 1 = k' by omega] at haux
              simp only [bodyCell, hnk, show m - k' ≠ 0 by omega, ↓reduceIte, counterVertTile,
                show m - (k' + 1) < b by omega, decide_eq_true_eq,
                show b - (m - (k' + 1) + 1) = b - (m - k') by omega]
              simpa [show m - k' ≠ 0 by omega] using haux
      · have hyn : n + 1 < k' + 1 := by omega
        by_cases hxL : m < n + 1
        · rw [counterGrid_of_lt_left hyn hxL]
          by_cases hxL0 : m < n
          · rw [counterGrid_of_lt_left (by omega) hxL0]; rfl
          · have hmn : m = n := by omega
            by_cases hn0 : n = 0
            · rw [counterGrid_of_zero hn0 (by omega)]; simp [hmn, hn0, counterVertTile]
            · rw [counterGrid_of_body (by omega) (by omega) (by omega) (by omega)]
              simp [bodyCell, hmn, show ¬ (0 : ℕ) = b by omega, counterVertTile]
        · by_cases hxR : n + b < m
          · rw [counterGrid_of_gt_right (by omega) hxR]
            by_cases hxR1 : n + 1 + b < m
            · rw [counterGrid_of_gt_right hyn hxR1]; rfl
            · have hmn : m = n + 1 + b := by omega
              rw [counterGrid_of_body (by omega) hyn (by omega) (by omega)]
              simp [bodyCell, show m - (n + 1) = b by omega, counterVertTile]
          · rw [counterGrid_of_body (by omega) hyn (by omega) (by omega)]
            by_cases hn0 : n = 0
            · rw [counterGrid_of_zero hn0 (by omega)]
              simp only [hn0, Nat.zero_add] at hxL hxR ⊢
              simp only [show m ≠ 0 by omega, ↓reduceIte, bodyCell, counterVertTile,
                show ¬ m - 1 = b by omega]
              by_cases hmb : m = b
              · simp [hmb]
              · simp [hmb]
            · rw [counterGrid_of_body (by omega) (by omega) (by omega) (by omega)]
              have haux := bodyCell_vert_aux (b := b) (v := n - 1) (j := m - n)
                (by omega) (by omega)
              rw [show n - 1 + 1 = n by omega] at haux
              simp only [bodyCell, show m - n ≠ 0 by omega, ↓reduceIte, counterVertTile]
              by_cases htopb : m - (n + 1) = b
              · omega
              · simp only [htopb, ↓reduceIte, decide_eq_true_eq,
                  show b - (m - (n + 1) + 1) = b - (m - n) by omega]
                simpa [show m - n ≠ 0 by omega] using haux

/-- Existence of a valid `(k' + b + 2) × (k' + b + 2)` tiling of `counterTilingSystem b k' hb hk'`
with `counterStartTile` at the top-right corner and `counterEndTile` at the bottom-left corner. -/
theorem counterTiling_exists {b k' : ℕ} (hb : 0 < b) (hk' : k' < 2 ^ b) :
    ∃ f : Fin (k' + b + 2) → Fin (k' + b + 2) →
      Fin (counterTilingSystem b k' hb hk').numTiles,
      IsValidTiling (counterTilingSystem b k' hb hk') f ∧
      f ⟨k' + b + 1, by omega⟩ ⟨k' + b + 1, by omega⟩ = counterStartTile ∧
      f ⟨0, by omega⟩ ⟨0, by omega⟩ = counterEndTile := by
  let f (x y : Fin (k' + b + 2)) : Fin (counterTilingSystem b k' hb hk').numTiles :=
    counterTileEquiv b (counterGrid b k' x.1 y.1)
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [isValidTiling_def]
    refine ⟨fun m hm n ↦ ?_, fun m n hn ↦ ?_⟩
    · simp only [f, counterTilingSystem, Equiv.symm_apply_apply]
      exact counterGrid_horiz hb hk' hm n.2
    · simp only [f, counterTilingSystem, Equiv.symm_apply_apply]
      exact counterGrid_vert hb m.2 hn
  · dsimp only [f, counterTilingSystem, counterStartTile]
    rw [counterGrid_of_gt (by omega) (by omega)]
    simp only [↓reduceIte]
    congr 2; ext; simp; omega
  · dsimp only [f, counterTilingSystem, counterEndTile]
    rw [counterGrid_of_zero rfl (Nat.zero_le b)]
    rfl

private lemma horiz_blankUL_left {b : ℕ} {t : CounterTile b}
    (h : counterHorizTile t .blankUL = true) : t = .blankUL := by
  cases t <;> simp [counterHorizTile] at h ⊢

private lemma vert_init_pos_bot {b k' : ℕ} {bot : CounterTile b} {j : Fin (b + 1)}
    (_hj : 0 < j.1) (h : counterVertTile k' bot (.init j) = true) :
    (∃ a r inBw bw, bot = .body (some a) r inBw bw) ∨ (bot = .blankBR ∧ j.1 = b) := by
  cases bot with
  | blankUL | star | pad _ | init _ => simp [counterVertTile] at h
  | blankBR =>
    simp only [counterVertTile, decide_eq_true_eq] at h; exact Or.inr ⟨rfl, h⟩
  | body a r inBw bw =>
    cases a with
    | none => simp [counterVertTile] at h
    | some a' => exact Or.inl ⟨a', r, inBw, bw, rfl⟩

private lemma vert_body_some_bot {b k' : ℕ} {bot : CounterTile b}
    {a : Bool} {r : Option Bool} {inBw bw : Bool}
    (h : counterVertTile k' bot (.body (some a) r inBw bw) = true) :
    (∃ a' r' inBw' bw', bot = .body (some a') r' inBw' bw') ∨ bot = .blankBR := by
  cases bot with
  | blankUL | star | pad _ | init _ => simp [counterVertTile] at h
  | blankBR => exact Or.inr rfl
  | body a' r' inBw' bw' =>
    cases a' with
    | none => simp [counterVertTile] at h
    | some a'' => exact Or.inl ⟨a'', r', inBw', bw', rfl⟩

private lemma vert_blankBR_bot {b k' : ℕ} {bot : CounterTile b}
    (h : counterVertTile k' bot .blankBR = true) : bot = .blankBR := by
  cases bot <;> simp [counterVertTile] at h ⊢

/-- Exact dimension theorem (`Figure fig:counter`): any valid `W × H` tiling of
`counterTilingSystem b k' hb hk'` with `counterStartTile` at the top-right corner and
`counterEndTile` at the bottom-left corner has `W = k' + b + 2` and `H = k' + b + 2`. -/
theorem counterTiling_exact_size {b k' : ℕ} {hb : 0 < b} {hk' : k' < 2 ^ b}
    {W H : ℕ} (hW : 0 < W) (hH : 0 < H)
    (f : Fin W → Fin H → Fin (counterTilingSystem b k' hb hk').numTiles)
    (hf : IsValidTiling (counterTilingSystem b k' hb hk') f)
    (hStart : f ⟨W - 1, Nat.sub_lt hW Nat.one_pos⟩ ⟨H - 1, Nat.sub_lt hH Nat.one_pos⟩ =
      counterStartTile)
    (hEnd : f ⟨0, hW⟩ ⟨0, hH⟩ = counterEndTile) :
    W = k' + b + 2 ∧ H = k' + b + 2 := by
  let g (x y : ℕ) : CounterTile b :=
    if h : x < W ∧ y < H then (counterTileEquiv b).symm (f ⟨x, h.1⟩ ⟨y, h.2⟩) else .blankUL
  have hg_eq : ∀ {x y : ℕ} (hx : x < W) (hy : y < H),
      g x y = (counterTileEquiv b).symm (f ⟨x, hx⟩ ⟨y, hy⟩) := fun {x y} hx hy ↦ by
    dsimp only [g]
    split_ifs with h
    · rfl
    · exact absurd ⟨hx, hy⟩ h
  have hf' := (isValidTiling_def _ _).mp hf
  have hgH : ∀ {m n : ℕ}, m + 1 < W → n < H →
      counterHorizTile (g m n) (g (m + 1) n) = true := fun {m n} hm hn ↦ by
    rw [hg_eq (by omega) hn, hg_eq hm hn]
    exact hf'.1 m hm ⟨n, hn⟩
  have hgV : ∀ {m n : ℕ}, m < W → n + 1 < H →
      counterVertTile k' (g m n) (g m (n + 1)) = true := fun {m n} hm hn ↦ by
    rw [hg_eq hm (by omega), hg_eq hm hn]
    exact hf'.2 ⟨m, hm⟩ n hn
  have hgStart : g (W - 1) (H - 1) = .pad ⟨b - 1, Nat.sub_lt hb Nat.one_pos⟩ := by
    rw [hg_eq (Nat.sub_lt hW Nat.one_pos) (Nat.sub_lt hH Nat.one_pos),
      hStart, counterStartTile, Equiv.symm_apply_apply]
  have hgEnd : g 0 0 = .star := by
    rw [hg_eq hW hH, hEnd, counterEndTile, Equiv.symm_apply_apply]
  have hLeftBlank : ∀ (y : ℕ), y < H → ∀ (x₀ : ℕ), x₀ < W →
      (∀ t, counterHorizTile t (g x₀ y) = true → t = .blankUL) →
      ∀ x < x₀, g x y = .blankUL := by
    intro y hy x₀ hx₀ hwall x hx
    have hL : ∀ s ≤ x₀, g (x₀ - s) y = if s = 0 then g x₀ y else .blankUL := by
      intro s; induction s with
      | zero => intro _; simp
      | succ s ihs =>
        intro hs
        have hprev := ihs (by omega)
        have hh := hgH (m := x₀ - (s + 1)) (n := y) (by omega) hy
        rw [show x₀ - (s + 1) + 1 = x₀ - s by omega, hprev] at hh
        split_ifs at hh
        · simp [hwall _ hh]
        · simp [horiz_blankUL_left hh]
    have hs := hL (x₀ - x) (by omega)
    rw [show x₀ - (x₀ - x) = x by omega] at hs
    simpa [show x₀ - x ≠ 0 by omega] using hs
  have hColRight : ∀ d ≤ b, d ≤ H - 1 ∧
      (∀ hd : d < b, g (W - 1) (H - 1 - d) = .pad ⟨b - 1 - d, by omega⟩) ∧
      (d = b → g (W - 1) (H - 1 - b) = .init ⟨b, Nat.lt_succ_self b⟩) := by
    intro d; induction d with
    | zero =>
      intro _; refine ⟨Nat.zero_le _, fun _ ↦ by simpa using hgStart, fun hb0 ↦ by omega⟩
    | succ d ih =>
      intro hd1
      obtain ⟨hdH, hpad, _⟩ := ih (by omega)
      have hpd := hpad (by omega)
      have hy0_ne : H - 1 - d ≠ 0 := by
        intro h0
        have hpd0 : g (W - 1) 0 = .pad ⟨b - 1 - d, by omega⟩ := by rwa [← h0]
        by_cases hW1 : W = 1
        · have h00 : g 0 0 = .pad ⟨b - 1 - d, by omega⟩ := by simpa [hW1] using hpd0
          rw [hgEnd] at h00; cases h00
        · have h00 := hLeftBlank 0 hH (W - 1) (by omega) (fun t ht ↦ by
            rw [hpd0] at ht; cases t <;> simp [counterHorizTile] at ht ⊢) 0 (by omega)
          rw [hgEnd] at h00; cases h00
      have hdH1 : d + 1 ≤ H - 1 := by omega
      refine ⟨hdH1, fun hdb ↦ ?_, fun hdb ↦ ?_⟩
      · have hv := hgV (m := W - 1) (n := H - 1 - (d + 1)) (by omega) (by omega)
        rw [show H - 1 - (d + 1) + 1 = H - 1 - d by omega, hpd] at hv
        cases hbot : g (W - 1) (H - 1 - (d + 1)) with
        | blankUL | blankBR | star => simp [hbot, counterVertTile] at hv
        | init _ =>
          simp only [hbot, counterVertTile, decide_eq_true_eq] at hv; omega
        | body a r inBw bw => cases a <;> simp [hbot, counterVertTile] at hv
        | pad j =>
          simp only [hbot, counterVertTile, decide_eq_true_eq] at hv
          congr 1; exact Fin.ext (by dsimp only; omega)
      · have hv := hgV (m := W - 1) (n := H - 1 - (d + 1)) (by omega) (by omega)
        rw [show H - 1 - (d + 1) + 1 = H - 1 - d by omega, hpd] at hv
        cases hbot : g (W - 1) (H - 1 - (d + 1)) with
        | blankUL | blankBR | star => simp [hbot, counterVertTile] at hv
        | body a r inBw bw => cases a <;> simp [hbot, counterVertTile] at hv
        | pad j => simp only [hbot, counterVertTile, decide_eq_true_eq] at hv; omega
        | init j =>
          simp only [hbot, counterVertTile, decide_eq_true_eq] at hv
          have hj_eq : j = ⟨b, Nat.lt_succ_self b⟩ := Fin.ext hv.1
          have hy_eq : H - 1 - b = H - 1 - (d + 1) := by omega
          rw [hy_eq, ← hj_eq, hbot]
  obtain ⟨hbH, _, hInitB⟩ := hColRight b le_rfl
  specialize hInitB rfl
  set y₀ := H - 1 - b
  have hRowInit : ∀ d ≤ b, d ≤ W - 1 ∧
      g (W - 1 - d) y₀ = .init ⟨b - d, by omega⟩ := by
    intro d; induction d with
    | zero => intro _; exact ⟨Nat.zero_le _, by simpa using hInitB⟩
    | succ d ih =>
      intro hd1
      obtain ⟨hdW, hinit⟩ := ih (by omega)
      have hx0_ne : W - 1 - d ≠ 0 := by
        intro h0
        have hcol0 : ∀ y ≤ y₀,
            (∃ a r inBw bw, g 0 (y₀ - y) = .body (some a) r inBw bw) ∨
            g 0 (y₀ - y) = .blankBR ∨
            (y = 0 ∧ g 0 y₀ = .init ⟨b - d, by omega⟩) := by
          intro y; induction y with
          | zero => intro _; exact Or.inr (Or.inr ⟨rfl, by simpa [h0] using hinit⟩)
          | succ y ihy =>
            intro hyy
            have hv := hgV (m := 0) (n := y₀ - (y + 1)) hW (by omega)
            rw [show y₀ - (y + 1) + 1 = y₀ - y by omega] at hv
            rcases ihy (by omega) with ⟨a, r, inBw, bw, hb_eq⟩ | hbr | ⟨hy0', hinit0⟩
            · rw [hb_eq] at hv
              rcases vert_body_some_bot hv with ⟨a', r', inBw', bw', h⟩ | h
              · exact Or.inl ⟨a', r', inBw', bw', h⟩
              · exact Or.inr (Or.inl h)
            · rw [hbr] at hv; exact Or.inr (Or.inl (vert_blankBR_bot hv))
            · subst hy0'; simp only [Nat.sub_zero, hinit0] at hv
              rcases vert_init_pos_bot (by omega : 0 < b - d) hv with
                ⟨a', r', inBw', bw', h⟩ | ⟨h, _⟩
              · exact Or.inl ⟨a', r', inBw', bw', h⟩
              · exact Or.inr (Or.inl h)
        rcases hcol0 y₀ le_rfl with ⟨_, _, _, _, h⟩ | h | ⟨hy0', _⟩
        · simp only [Nat.sub_self, hgEnd] at h; cases h
        · simp only [Nat.sub_self, hgEnd] at h; cases h
        · rw [h0, hy0', hgEnd] at hinit; cases hinit
      refine ⟨by omega, ?_⟩
      have hh := hgH (m := W - 1 - (d + 1)) (n := y₀) (by omega) (by omega)
      rw [show W - 1 - (d + 1) + 1 = W - 1 - d by omega, hinit] at hh
      cases hleft : g (W - 1 - (d + 1)) y₀ with
      | blankUL => simp [hleft, counterHorizTile] at hh; omega
      | blankBR | pad _ => simp [hleft, counterHorizTile] at hh
      | star => simp [hleft, counterHorizTile] at hh
      | body a r inBw bw => cases r <;> simp [hleft, counterHorizTile] at hh
      | init j =>
        simp only [hleft, counterHorizTile, decide_eq_true_eq] at hh
        congr 1; simp only [Fin.ext_iff]; omega
  obtain ⟨hbW, _⟩ := hRowInit b le_rfl
  let hasRightBit (t : CounterTile b) (r : Option Bool) : Prop :=
    match t with
    | .init j => r = if h : j.1 < b then some (k'.testBit (b - (j.1 + 1))) else none
    | .body _ r' _ _ => r = r'
    | _ => False
  have hVertRightBit : ∀ (bot top : CounterTile b) (bit : Bool),
      hasRightBit top (some bit) → counterVertTile k' bot top = true →
      ∃ a_bot r_bot inBw_bot bw_bot, bot = .body (some a_bot) r_bot inBw_bot bw_bot ∧
        a_bot = xor bit inBw_bot ∧ bw_bot = (!bit && inBw_bot) ∧
        (r_bot = none → inBw_bot = true) := by
    intro bot top bit hrb hv
    cases top with
    | blankUL | blankBR | star | pad _ => cases hrb
    | init j =>
      dsimp only [hasRightBit] at hrb; split_ifs at hrb with hjb; cases hrb
      cases bot with
      | blankUL | star | pad _ | init _ => simp [counterVertTile] at hv
      | blankBR => simp only [counterVertTile, decide_eq_true_eq] at hv; omega
      | body a_bot r_bot inBw_bot bw_bot =>
        cases a_bot with
        | none => simp [counterVertTile] at hv
        | some a_bot =>
          simp only [counterVertTile, hjb, ↓reduceIte, decide_eq_true_eq] at hv
          exact ⟨a_bot, r_bot, inBw_bot, bw_bot, rfl, hv⟩
    | body a_top r_top inBw_top bw_top =>
      dsimp only [hasRightBit] at hrb; subst hrb
      cases bot with
      | blankUL | blankBR | star | pad _ | init _ => simp [counterVertTile] at hv
      | body a_bot r_bot inBw_bot bw_bot =>
        cases a_bot with
        | none => simp [counterVertTile] at hv
        | some a_bot =>
          simp only [counterVertTile, decide_eq_true_eq] at hv
          exact ⟨a_bot, r_bot, inBw_bot, bw_bot, rfl, hv⟩
  have hVertNone : ∀ (bot top : CounterTile b),
      hasRightBit top none → counterVertTile k' bot top = true → bot = .blankBR := by
    intro bot top hrb hv
    cases top with
    | blankUL | blankBR | star | pad _ => cases hrb
    | init j =>
      dsimp only [hasRightBit] at hrb; split_ifs at hrb with hjb
      cases bot with
      | blankUL | star | pad _ | init _ => simp [counterVertTile] at hv
      | blankBR => rfl
      | body a_bot r_bot inBw_bot bw_bot => cases a_bot <;> simp [counterVertTile, hjb] at hv
    | body a_top r_top inBw_top bw_top =>
      dsimp only [hasRightBit] at hrb; subst hrb
      cases bot with
      | blankUL | star | pad _ | init _ => simp [counterVertTile] at hv
      | blankBR => rfl
      | body a_bot r_bot inBw_bot bw_bot => cases a_bot <;> simp [counterVertTile] at hv
  have hDown : ∀ d ≤ k', d ≤ y₀ ∧ b + d ≤ W - 1 ∧
      (∀ j : Fin (b + 1), hasRightBit (g (W - 1 - b - d + j.1) (y₀ - d))
        (if j.1 = b then none else some ((k' - d).testBit (b - 1 - j.1)))) ∧
      (∀ x, W - 1 - d < x → x < W → g x (y₀ - d) = .blankBR) ∧
      (∀ x < W - 1 - b - d, g x (y₀ - d) = .blankUL) := by
    intro d; induction d with
    | zero =>
      intro _
      refine ⟨Nat.zero_le _, by omega, fun j ↦ ?_, fun x hx1 hx2 ↦ by omega, fun x hx ↦ ?_⟩
      · have hj := (hRowInit (b - j.1) (by omega)).2
        have hx_eq : W - 1 - (b - j.1) = W - 1 - b - 0 + j.1 := by omega
        have hy_eq : y₀ = y₀ - 0 := by omega
        rw [hx_eq, hy_eq] at hj
        rw [hj]; dsimp only [hasRightBit]
        by_cases hjb : j.1 = b
        · simp [hjb]
        · have hjlt : b - (b - j.1) < b := by omega
          simp [hjb, hjlt, show b - 1 - j.1 = b - (b - (b - j.1) + 1) by omega]
      · have hInit0 := (hRowInit b le_rfl).2
        rw [Nat.sub_zero]
        exact hLeftBlank y₀ (by omega) (W - 1 - b) (by omega) (fun t ht ↦ by
          rw [hInit0] at ht; cases t <;> simp [counterHorizTile] at ht ⊢) x (by omega)
    | succ d ih =>
      intro hdk1
      obtain ⟨hdy, hbdW, hrb, hBR, hUL⟩ := ih (by omega)
      have hb1 : b - 1 + 1 = b := by omega
      have hdy1 : d + 1 ≤ y₀ := by
        by_contra hlt
        have hy0d : y₀ = d := by omega
        have hcolL := hrb ⟨0, Nat.zero_lt_succ b⟩
        simp only [show (0 : ℕ) ≠ b by omega, ↓reduceIte] at hcolL
        have hposX : 0 < W - 1 - b - d := by
          by_contra h0x
          have hx0 : W - 1 - b - d + 0 = 0 := by omega
          have hy0 : y₀ - d = 0 := by omega
          rw [hx0, hy0, hgEnd] at hcolL; cases hcolL
        have hul0 := hUL 0 hposX
        have hy0 : y₀ - d = 0 := by omega
        rw [hy0, hgEnd] at hul0; cases hul0
      have hbdW1 : b + (d + 1) ≤ W - 1 := by
        by_contra hlt
        have hr0 := hrb ⟨0, Nat.zero_lt_succ b⟩
        simp only [show (0 : ℕ) ≠ b by omega, ↓reduceIte,
          show W - 1 - b - d + 0 = 0 by omega] at hr0
        have hv := hgV (m := 0) (n := y₀ - (d + 1)) hW (by omega)
        rw [show y₀ - (d + 1) + 1 = y₀ - d by omega] at hv
        obtain ⟨a_b, r_b, inBw_b, bw_b, h0, _, _, _⟩ := hVertRightBit _ _ _ hr0 hv
        by_cases hyz : y₀ - (d + 1) = 0
        · rw [hyz, hgEnd] at h0; cases h0
        · have hcol : ∀ y, 0 < y → y < H → g 0 y = .blankUL := by
            intro y hy0 hyH
            induction y with
            | zero => omega
            | succ y ihy =>
              by_cases hyz' : y = 0
              · subst hyz'
                have hv0 := hgV (m := 0) (n := 0) hW hyH
                rw [hgEnd] at hv0
                cases htop : g 0 1 <;> simp [htop, counterVertTile] at hv0 ⊢
              · have hv0 := hgV (m := 0) (n := y) hW hyH
                rw [ihy (by omega) (by omega)] at hv0
                cases htop : g 0 (y + 1) <;> simp [htop, counterVertTile] at hv0 ⊢
          rw [hcol (y₀ - (d + 1)) (by omega) (by omega)] at h0; cases h0
      have hBR1 : ∀ x, W - 1 - (d + 1) < x → x < W → g x (y₀ - (d + 1)) = .blankBR := by
        intro x hx1 hx2
        have hv := hgV (m := x) (n := y₀ - (d + 1)) hx2 (by omega)
        rw [show y₀ - (d + 1) + 1 = y₀ - d by omega] at hv
        by_cases hxeq : x = W - 1 - d
        · have hrbb := hrb ⟨b, Nat.lt_succ_self b⟩
          have hx_eq : W - 1 - b - d + b = x := by omega
          simp only [↓reduceIte] at hrbb
          rw [hx_eq] at hrbb
          exact hVertNone _ _ hrbb hv
        · rw [hBR x (by omega) hx2] at hv; exact vert_blankBR_bot hv
      let v := k' - (d + 1)
      have hv_succ : v + 1 = k' - d := by omega
      have hCells : ∀ s < b,
          g (W - 1 - b - (d + 1) + (b - s)) (y₀ - (d + 1)) = bodyCell b v (b - s) := by
        intro s; induction s with
        | zero =>
          intro hs
          rw [Nat.sub_zero]
          have hv := hgV (m := W - 1 - b - (d + 1) + b) (n := y₀ - (d + 1)) (by omega) (by omega)
          rw [show y₀ - (d + 1) + 1 = y₀ - d by omega] at hv
          have hrtop := hrb ⟨b - 1, by omega⟩
          have hx_eq : W - 1 - b - d + (b - 1) = W - 1 - b - (d + 1) + b := by omega
          simp only [show b - 1 ≠ b by omega, ↓reduceIte, ← hv_succ] at hrtop
          rw [hx_eq] at hrtop
          obtain ⟨a_bot, r_bot, inBw_bot, bw_bot, hbot, ha, hbw, hrin⟩ :=
            hVertRightBit _ _ _ hrtop hv
          have hh := hgH (m := W - 1 - b - (d + 1) + b) (n := y₀ - (d + 1)) (by omega) (by omega)
          rw [hbot, hBR1 _ (by omega) (by omega)] at hh
          have hrnone : r_bot = none := by
            cases r_bot with | none => rfl | some _ => simp [counterHorizTile] at hh
          have hinT : inBw_bot = true := hrin hrnone
          rw [hbot]; dsimp only [bodyCell]
          simp only [show b ≠ 0 by omega, ↓reduceIte, hrnone, hinT, Nat.sub_self]
          congr 1
          · rw [ha, hinT, show b - 1 - (b - 1) = 0 by omega, testBit_eq_xor_succ v 0]
            cases (v + 1).testBit 0 <;> rfl
          · rw [hbw, hinT, show b - 1 - (b - 1) = 0 by omega, Bool.and_true, Bool.eq_iff_iff,
              decide_eq_true_eq]
            have htb := testBit_succ_borrow_iff v 0
            refine ⟨fun h ↦ ⟨hs, fun m hm ↦ ?_⟩, fun ⟨_, hall⟩ ↦ ?_⟩
            · rw [Nat.le_zero.mp hm]
              exact (htb.mpr ⟨by simpa using h, fun _ hlt ↦ False.elim (Nat.not_lt_zero _ hlt)⟩)
                0 le_rfl
            · have h0 : !(v + 1).testBit 0 = true := (htb.mp (fun _ hm' ↦ hall _ (by omega))).1
              simpa using h0
        | succ s ihs =>
          intro hs1
          have hprev := ihs (by omega)
          set j := b - (s + 1)
          have hj_prev : b - s = j + 1 := by omega
          rw [hj_prev] at hprev
          have hv := hgV (m := W - 1 - b - (d + 1) + j) (n := y₀ - (d + 1)) (by omega) (by omega)
          rw [show y₀ - (d + 1) + 1 = y₀ - d by omega] at hv
          have hrtop := hrb ⟨j - 1, by omega⟩
          have hx_eq : W - 1 - b - d + (j - 1) = W - 1 - b - (d + 1) + j := by omega
          simp only [show j - 1 ≠ b by omega, ↓reduceIte, ← hv_succ] at hrtop
          rw [hx_eq] at hrtop
          obtain ⟨a_bot, r_bot, inBw_bot, bw_bot, hbot, ha, hbw, _⟩ :=
            hVertRightBit _ _ _ hrtop hv
          have hh := hgH (m := W - 1 - b - (d + 1) + j) (n := y₀ - (d + 1)) (by omega) (by omega)
          rw [show W - 1 - b - (d + 1) + j + 1 = W - 1 - b - (d + 1) + (j + 1) by omega,
            hprev, hbot] at hh
          dsimp only [bodyCell] at hh
          simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, counterHorizTile] at hh
          cases r_bot with
          | none => simp at hh
          | some r_val =>
            simp only [decide_eq_true_eq] at hh
            obtain ⟨rfl, rfl⟩ := hh
            rw [hbot]; dsimp only [bodyCell]
            simp only [show j ≠ 0 by omega, show j ≠ b by omega, ↓reduceIte]
            have hin : decide (0 < j + 1 ∧ ∀ m ≤ b - (j + 1), v.testBit m = true) =
                decide (∀ m < b - j, v.testBit m = true) :=
              decide_eq_decide.mpr ⟨fun ⟨_, hall⟩ m hm ↦ hall m (by omega),
                fun hall ↦ ⟨by omega, fun m hm ↦ hall m (by omega)⟩⟩
            have ha' : a_bot = v.testBit (b - j) := by
              rw [ha, show b - 1 - (j - 1) = b - j by omega, testBit_eq_xor_succ v (b - j), hin]
            have hbw' : bw_bot = decide (0 < j ∧ ∀ m ≤ b - j, v.testBit m = true) := by
              rw [hbw, show b - 1 - (j - 1) = b - j by omega, hin, Bool.eq_iff_iff,
                decide_eq_true_eq, Bool.and_eq_true, decide_eq_true_eq]
              refine (testBit_succ_borrow_iff v (b - j)).symm.trans ?_
              exact ⟨fun h ↦ ⟨by omega, h⟩, fun ⟨_, h⟩ ↦ h⟩
            rw [ha', hbw', hin]
      have hvL := hgV (m := W - 1 - b - (d + 1)) (n := y₀ - (d + 1)) (by omega) (by omega)
      rw [show y₀ - (d + 1) + 1 = y₀ - d by omega,
        hUL (W - 1 - b - (d + 1)) (by omega)] at hvL
      have hhL := hgH (m := W - 1 - b - (d + 1)) (n := y₀ - (d + 1)) (by omega) (by omega)
      have hc1 := hCells (b - 1) (by omega)
      rw [show W - 1 - b - (d + 1) + (b - (b - 1)) = W - 1 - b - (d + 1) + 1 by omega,
        show b - (b - 1) = 1 by omega] at hc1
      rw [hc1] at hhL
      have hLeftCell : g (W - 1 - b - (d + 1)) (y₀ - (d + 1)) = bodyCell b v 0 := by
        cases hbot : g (W - 1 - b - (d + 1)) (y₀ - (d + 1)) with
        | blankUL | init _ =>
          simp [hbot, bodyCell, show (1 : ℕ) ≠ 0 by omega, counterHorizTile] at hhL
        | blankBR | pad _ => simp [hbot, counterVertTile] at hvL
        | star =>
          simp only [hbot, bodyCell, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, counterHorizTile,
            decide_eq_true_eq] at hhL
          have hv_eq : v = 2 ^ b - 1 := testBit_eq_of_lt_two_pow
            (by omega : v < 2 ^ b) (Nat.sub_lt (Nat.two_pow_pos b) Nat.one_pos)
            fun p hp ↦ by
              rw [hhL.2.2 p (by omega), Nat.testBit_two_pow_sub_one, decide_eq_true hp]
          have h2b : 1 ≤ 2 ^ b := Nat.two_pow_pos b
          omega
        | body a_l r_l inBw_l bw_l =>
          simp only [hbot, counterVertTile, decide_eq_true_eq] at hvL
          obtain ⟨rfl, hr_some, rfl, rfl⟩ := hvL
          simp only [hbot, bodyCell, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, counterHorizTile] at hhL
          cases r_l with
          | none => simp at hr_some
          | some r_val =>
            simp only [decide_eq_true_eq] at hhL
            obtain ⟨rfl, _⟩ := hhL
            dsimp only [bodyCell]
            simp [show (0 : ℕ) ≠ b by omega]
      have hUL1 : ∀ x < W - 1 - b - (d + 1), g x (y₀ - (d + 1)) = .blankUL :=
        hLeftBlank (y₀ - (d + 1)) (by omega) (W - 1 - b - (d + 1)) (by omega) fun t ht ↦ by
          rw [hLeftCell] at ht; cases t <;> simp [bodyCell, counterHorizTile] at ht ⊢
      refine ⟨hdy1, hbdW1, fun j ↦ ?_, hBR1, hUL1⟩
      by_cases hj0 : j.1 = 0
      · have hx_eq : W - 1 - b - (d + 1) + j.1 = W - 1 - b - (d + 1) := by omega
        rw [hx_eq, hLeftCell]
        dsimp only [v]
        simp [bodyCell, hj0, show (0 : ℕ) ≠ b by omega, hasRightBit]
      · have hc := hCells (b - j.1) (by omega)
        rw [show b - (b - j.1) = j.1 by omega] at hc
        rw [hc]; simp only [bodyCell, hasRightBit]
        split_ifs <;> first | rfl | (congr 2; omega)
  obtain ⟨hky, hbkW, hrbK, hBRK, hULK⟩ := hDown k' le_rfl
  have hb1 : b - 1 + 1 = b := by omega
  have hky1 : k' + 1 ≤ y₀ := by
    by_contra hlt
    have hy0k : y₀ = k' := by omega
    have hcolL := hrbK ⟨0, Nat.zero_lt_succ b⟩
    simp only [show (0 : ℕ) ≠ b by omega, ↓reduceIte] at hcolL
    have hposX : 0 < W - 1 - b - k' := by
      by_contra h0x
      have hx0 : W - 1 - b - k' + 0 = 0 := by omega
      have hy0 : y₀ - k' = 0 := by omega
      rw [hx0, hy0, hgEnd] at hcolL; cases hcolL
    have hul0 := hULK 0 hposX
    have hy0 : y₀ - k' = 0 := by omega
    rw [hy0, hgEnd] at hul0; cases hul0
  have hBRK1 : ∀ x, W - 1 - k' < x → x < W → g x (y₀ - (k' + 1)) = .blankBR := by
    intro x hx1 hx2
    have hv := hgV (m := x) (n := y₀ - (k' + 1)) hx2 (by omega)
    rw [show y₀ - (k' + 1) + 1 = y₀ - k' by omega, hBRK x hx1 hx2] at hv
    exact vert_blankBR_bot hv
  have hZeroCells : ∀ s < b,
      g (W - 1 - k' - 1 - s) (y₀ - (k' + 1)) =
        .body (some true) (if s = 0 then none else some true) true true := by
    intro s; induction s with
    | zero =>
      intro hs
      have hv := hgV (m := W - 1 - k' - 1) (n := y₀ - (k' + 1)) (by omega) (by omega)
      rw [show y₀ - (k' + 1) + 1 = y₀ - k' by omega] at hv
      have hrtop := hrbK ⟨b - 1, by omega⟩
      have hx_eq : W - 1 - b - k' + (b - 1) = W - 1 - k' - 1 := by omega
      simp only [show b - 1 ≠ b by omega, Nat.sub_self, ↓reduceIte, Nat.zero_testBit] at hrtop
      rw [hx_eq] at hrtop
      obtain ⟨a_bot, r_bot, inBw_bot, bw_bot, hbot, ha, hbw, hrin⟩ :=
        hVertRightBit _ _ _ hrtop hv
      have hh := hgH (m := W - 1 - k' - 1) (n := y₀ - (k' + 1)) (by omega) (by omega)
      have hbr_x : W - 1 - k' - 1 + 1 = W - 1 - k' := by omega
      have hbr_cell : g (W - 1 - k') (y₀ - (k' + 1)) = .blankBR := by
        have hv' := hgV (m := W - 1 - k') (n := y₀ - (k' + 1)) (by omega) (by omega)
        rw [show y₀ - (k' + 1) + 1 = y₀ - k' by omega] at hv'
        have hrbb := hrbK ⟨b, Nat.lt_succ_self b⟩
        have hx_b : W - 1 - b - k' + b = W - 1 - k' := by omega
        simp only [↓reduceIte] at hrbb
        rw [hx_b] at hrbb
        exact hVertNone _ _ hrbb hv'
      rw [hbot, hbr_x, hbr_cell] at hh
      have hrnone : r_bot = none := by
        cases r_bot with | none => rfl | some _ => simp [counterHorizTile] at hh
      have hinT : inBw_bot = true := hrin hrnone
      subst hrnone; subst hinT
      simp only [Bool.false_xor, Bool.not_false, Bool.true_and] at ha hbw
      subst ha; subst hbw
      simpa using hbot
    | succ s ihs =>
      intro hs1
      have hprev := ihs (by omega)
      have hv := hgV (m := W - 1 - k' - 1 - (s + 1)) (n := y₀ - (k' + 1)) (by omega) (by omega)
      rw [show y₀ - (k' + 1) + 1 = y₀ - k' by omega] at hv
      have hrtop := hrbK ⟨b - 1 - (s + 1), by omega⟩
      have hx_eq : W - 1 - b - k' + (b - 1 - (s + 1)) = W - 1 - k' - 1 - (s + 1) := by omega
      simp only [show b - 1 - (s + 1) ≠ b by omega, Nat.sub_self, ↓reduceIte,
        Nat.zero_testBit] at hrtop
      rw [hx_eq] at hrtop
      obtain ⟨a_bot, r_bot, inBw_bot, bw_bot, hbot, ha, hbw, _⟩ :=
        hVertRightBit _ _ _ hrtop hv
      have hh := hgH (m := W - 1 - k' - 1 - (s + 1)) (n := y₀ - (k' + 1)) (by omega) (by omega)
      have hnxt_x : W - 1 - k' - 1 - (s + 1) + 1 = W - 1 - k' - 1 - s := by omega
      rw [hnxt_x, hprev, hbot] at hh
      simp only [counterHorizTile] at hh
      cases r_bot with
      | none => simp at hh
      | some r_val =>
        simp only [decide_eq_true_eq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        simp only [Bool.false_xor, Bool.not_false, Bool.true_and] at ha hbw
        subst ha; subst hbw
        simpa using hbot
  have hCol0UL : ∀ y, 0 < y → y < H → g 0 y = .blankUL := by
    intro y hy0 hyH
    induction y with
    | zero => omega
    | succ y ih =>
      by_cases hyz : y = 0
      · subst hyz
        have hv := hgV (m := 0) (n := 0) hW hyH
        rw [hgEnd] at hv
        cases htop : g 0 1 <;> simp [htop, counterVertTile] at hv ⊢
      · have hv := hgV (m := 0) (n := y) hW hyH
        rw [ih (by omega) (by omega)] at hv
        cases htop : g 0 (y + 1) <;> simp [htop, counterVertTile] at hv ⊢
  have hbkW1 : b + (k' + 1) ≤ W - 1 := by
    by_contra hlt
    have hc := hZeroCells (b - 1) (by omega)
    have hx_eq : W - 1 - k' - 1 - (b - 1) = 0 := by omega
    rw [hx_eq] at hc
    by_cases hyz : y₀ - (k' + 1) = 0
    · rw [hyz, hgEnd] at hc; cases hc
    · have h0 := hCol0UL (y₀ - (k' + 1)) (by omega) (by omega)
      rw [hc] at h0; cases h0
  set x₁ := W - 1 - b - (k' + 1)
  set z₀ := y₀ - (k' + 1)
  have hvStar := hgV (m := x₁) (n := z₀) (by omega) (by omega)
  rw [show z₀ + 1 = y₀ - k' by omega, hULK x₁ (by omega)] at hvStar
  have hhStar := hgH (m := x₁) (n := z₀) (by omega) (by omega)
  have hc0 := hZeroCells (b - 1) (by omega)
  have hx_c0 : W - 1 - k' - 1 - (b - 1) = x₁ + 1 := by omega
  rw [hx_c0] at hc0
  rw [hc0] at hhStar
  have hIsStar : g x₁ z₀ = .star := by
    cases hbot : g x₁ z₀ with
    | star => rfl
    | blankUL | blankBR | pad _ | init _ => simp [hbot, counterHorizTile] at hhStar
    | body a_l r_l inBw_l bw_l =>
      simp only [hbot, counterVertTile, decide_eq_true_eq] at hvStar
      obtain ⟨rfl, _, rfl, rfl⟩ := hvStar
      cases r_l with
      | none => simp [hbot, counterHorizTile] at hhStar
      | some _ => simp [hbot, counterHorizTile] at hhStar
  have hxStar0 : x₁ = 0 := by
    by_contra hne
    have hh := hgH (m := x₁ - 1) (n := z₀) (by omega) (by omega)
    rw [show x₁ - 1 + 1 = x₁ by omega, hIsStar] at hh
    cases hleft : g (x₁ - 1) z₀ <;> simp [hleft, counterHorizTile] at hh
  have hyStar0 : z₀ = 0 := by
    by_contra hne
    have hv := hgV (m := x₁) (n := z₀ - 1) (by omega) (by omega)
    rw [show z₀ - 1 + 1 = z₀ by omega, hIsStar] at hv
    cases hbelow : g x₁ (z₀ - 1) <;> simp [hbelow, counterVertTile] at hv
  exact ⟨by omega, by omega⟩

end CounterProofs

/-- For `k ≥ 6`, `chooseCounterParams k` returns `(b, k')` with `0 < b`, `k' < 2 ^ b`, and
`k' + b + 2 = k`. -/
def chooseCounterParams (k : ℕ) : ℕ × ℕ :=
  let b := Nat.log 2 k + 1
  (b, k - (b + 2))

/-- Specification of `chooseCounterParams` for all `k ≥ 6`. -/
theorem chooseCounterParams_spec {k : ℕ} (hk : 6 ≤ k) :
    0 < (chooseCounterParams k).1 ∧
    (chooseCounterParams k).2 < 2 ^ (chooseCounterParams k).1 ∧
    (chooseCounterParams k).2 + (chooseCounterParams k).1 + 2 = k := by
  dsimp only [chooseCounterParams]
  set m := Nat.log 2 k
  have hm2 : 2 ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have hpow_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have hbm : m + 3 ≤ k := by
    by_cases hm3 : 3 ≤ m
    · have hind : ∀ n, 3 ≤ n → n + 3 ≤ 2 ^ n := fun n ↦ by
        induction n with
        | zero => intro h; omega
        | succ n ih =>
          intro hn
          by_cases hn3 : 3 ≤ n
          · have := ih hn3; rw [pow_succ']; omega
          · have hn2 : n = 2 := by omega
            subst hn2; decide
      exact (hind m hm3).trans hpow_le
    · omega
  exact ⟨by omega, by omega, by omega⟩

/-- Definitional unfolding of `chooseCounterParams`. -/
lemma chooseCounterParams_def (k : ℕ) :
    chooseCounterParams k = (Nat.log 2 k + 1, k - (Nat.log 2 k + 1 + 2)) := by
  unfold chooseCounterParams; rfl

end Papers.arxiv_2408_02550
