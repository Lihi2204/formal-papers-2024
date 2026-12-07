module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Froleyks, Emily Yu, Armin Biere, Keijo
   Heljanko, "Certifying Phase Abstraction", arXiv:2405.04297, https://arxiv.org/abs/2405.04297.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04297.Factoring
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image

/-!
# $n$-Folded Witness Circuit Construction, Stratification, and Simulation

This module defines the $n$-folded witness circuit (`def:unfoldwit`,
`main.tex`, lines 810–889), proves the `n = 1` case of Theorem
`thm:nfolded`, and establishes stratification, restricted simulation, and property decomposition
for the repaired `n ≥ 2` construction of Froleyks, Yu, Biere, and Heljanko,
*Certifying Phase Abstraction* (`arXiv:2405.04297`).

## Main definitions

- `unfoldOneIn`, `unfoldOneLatch`: canonical embedding of `C` into `unfoldedCircuit C 1`
- `FoldIn`, `FoldLatch`: disjoint input and latch sorts for the $n$-folded witness circuit
- `fInAt`, `fLAt`, `fStateAt`, `winLatchForm`, `winMapForm`, `winMapVal`, `loadInForm`,
  `loadInMapForm`, `holdInTargetForm`, `forallInputProp`
- `foldedProp`, `foldedWitnessCircuit`: repaired $n$-folded witness circuit for `n ≥ 2`
- `FoldedPropSat`: structured nine-conjunct (`q^0`–`q^8`) decomposition of `foldedProp`

## Main results

- `foldedWitnessOne_isWitness`: Theorem `thm:nfolded` for `n = 1`
- `foldedWitnessCircuit_stratified`, `foldedWitnessCircuit_restrictedSim`
- `eval_foldedProp_iff`: exact equivalence between `foldedProp` and `FoldedPropSat`
-/

public section

namespace Papers.arxiv_2405_04297

open Cslib.Logic.PL

/-! ### Trivial folding for `n = 1` -/

section FoldOneDefs

variable {ι κ α β : Type*}

/-- Canonical embedding of inputs `ι` into `UnfoldIn ι α 1`. -/
def unfoldOneIn (i : ι) : UnfoldIn ι α 1 := .phase ⟨0, Nat.zero_lt_one⟩ i

/-- Canonical embedding of latches `κ` into `UnfoldLatch ι κ β 1`. -/
def unfoldOneLatch (l : κ) : UnfoldLatch ι κ β 1 := .phase ⟨0, Nat.zero_lt_one⟩ l

/-- `unfoldOneIn` is injective. -/
theorem unfoldOneIn_injective : Function.Injective (unfoldOneIn (ι := ι) (α := α)) := by
  intro a b h
  injection h

/-- `unfoldOneLatch` is injective. -/
theorem unfoldOneLatch_injective :
    Function.Injective (unfoldOneLatch (ι := ι) (κ := κ) (β := β)) := by
  intro a b h
  injection h

end FoldOneDefs

section FoldOne

variable {ι κ α β : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

/-- Theorem `thm:nfolded` for `n = 1`: any witness circuit `W'` of `unfoldedCircuit C 1` is
directly a witness circuit of `C.map unfoldOneIn unfoldOneLatch`. -/
theorem foldedWitnessOne_isWitness {C : Circuit ι κ}
    {W' : Circuit (UnfoldIn ι α 1) (UnfoldLatch ι κ β 1)}
    (hW' : IsWitnessCircuit W' (unfoldedCircuit (α := α) (β := β) C 1 Nat.zero_lt_one)) :
    IsWitnessCircuit W' (C.map (unfoldOneIn (α := α)) (unfoldOneLatch (ι := ι) (β := β))) := by
  let C₁ := unfoldedCircuit (α := α) (β := β) C 1 Nat.zero_lt_one
  let Cm := C.map (unfoldOneIn (α := α)) (unfoldOneLatch (ι := ι) (β := β))
  have hLatchesEq : Cm.latches = C₁.latches := by
    ext l
    simp only [Cm, C₁, Circuit.map_latches, unfoldedCircuit_latches, Finset.mem_union,
      Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      left
      exact ⟨(⟨0, Nat.zero_lt_one⟩, k), hk, rfl⟩
    · rintro (⟨⟨p, k⟩, hk, rfl⟩ | ⟨⟨p, _⟩, _, _⟩)
      · have hp : p = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero p
        subst hp
        exact ⟨k, hk, rfl⟩
      · exact Fin.elim0 p
  have hElim : Sum.elim
      (uPhaseIn (ι := ι) (κ := κ) (α := α) (β := β) 1 Nat.zero_lt_one ⟨0, Nat.zero_lt_one⟩)
      (uLatch (ι := ι) (κ := κ) (α := α) (β := β) 1 ⟨0, Nat.zero_lt_one⟩) =
      fun (v : ι ⊕ κ) =>
        .atom (Sum.map (unfoldOneIn (α := α)) (unfoldOneLatch (ι := ι) (β := β)) v) := by
    funext v
    cases v with
    | inl i =>
      simp only [Sum.elim_inl, uPhaseIn_of_not_lt 1 Nat.zero_lt_one ⟨0, Nat.zero_lt_one⟩ (by omega)]
      exact uIn_eq_atom 1 ⟨0, Nat.zero_lt_one⟩ i
    | inr k =>
      simp only [Sum.elim_inr]
      exact uLatch_eq_atom 1 ⟨0, Nat.zero_lt_one⟩ k
  have hElimIn : Sum.elim (uIn (ι := ι) (κ := κ) (α := α) (β := β) 1 ⟨0, Nat.zero_lt_one⟩)
      (uLatch (ι := ι) (κ := κ) (α := α) (β := β) 1 ⟨0, Nat.zero_lt_one⟩) =
      fun (v : ι ⊕ κ) =>
        .atom (Sum.map (unfoldOneIn (α := α)) (unfoldOneLatch (ι := ι) (β := β)) v) := by
    funext v
    cases v with
    | inl i => exact uIn_eq_atom 1 ⟨0, Nat.zero_lt_one⟩ i
    | inr k => exact uLatch_eq_atom 1 ⟨0, Nat.zero_lt_one⟩ k
  refine ⟨hW'.stratified, ⟨?_, ?_, ?_⟩, hW'.inductiveInv⟩
  · intro l hl
    rw [Finset.mem_inter] at hl
    have hlC₁ : l ∈ C₁.latches ∩ W'.latches := Finset.mem_inter.mpr ⟨hLatchesEq ▸ hl.1, hl.2⟩
    rcases Finset.mem_image.mp (by simpa [Cm] using hl.1) with ⟨k, hk, rfl⟩
    have hEq := hW'.sim.reset_equiv (unfoldOneLatch k) hlC₁
    rw [semEquiv_iff] at hEq ⊢
    intro σ
    rw [← hEq σ]
    have hMap : Cm.reset (unfoldOneLatch k) =
        relabel (Sum.map unfoldOneIn unfoldOneLatch) (C.reset k) :=
      C.map_reset_eq unfoldOneLatch_injective hk
    rw [hMap, eval_relabel, show C₁.reset (unfoldOneLatch k) =
        (C.reset k).subst (Sum.elim (uPhaseIn 1 Nat.zero_lt_one ⟨0, Nat.zero_lt_one⟩)
          (uLatch 1 ⟨0, Nat.zero_lt_one⟩)) from
      unfoldedCircuit_reset_phase_zero C 1 Nat.zero_lt_one k, eval_subst, hElim]
    simp only [eval_atom]
    rfl
  · intro l hl
    rw [Finset.mem_inter] at hl
    have hlC₁ : l ∈ C₁.latches ∩ W'.latches := Finset.mem_inter.mpr ⟨hLatchesEq ▸ hl.1, hl.2⟩
    rcases Finset.mem_image.mp (by simpa [Cm] using hl.1) with ⟨k, hk, rfl⟩
    have hEq := hW'.sim.trans_equiv (unfoldOneLatch k) hlC₁
    rw [semEquiv_iff] at hEq ⊢
    intro σ
    rw [← hEq σ]
    have hMap : Cm.trans (unfoldOneLatch k) =
        relabel (Sum.map unfoldOneIn unfoldOneLatch) (C.trans k) :=
      C.map_trans_eq unfoldOneLatch_injective hk
    rw [hMap, eval_relabel, show C₁.trans (unfoldOneLatch k) =
        (C.trans k).subst (Sum.elim (uIn 1 ⟨0, Nat.zero_lt_one⟩)
          (uLatch 1 ⟨0, Nat.zero_lt_one⟩)) from
      unfoldedCircuit_trans_phase_zero C 1 Nat.zero_lt_one k, eval_subst, hElimIn]
    simp only [eval_atom]
    rfl
  · rw [semImp_iff]
    intro σ hQ
    have hP₁ := hW'.sim.prop_imp.eval_eq_true σ hQ
    have h0 := (eval_unfoldedCircuit_prop_iff C 1 Nat.zero_lt_one σ).mp hP₁ ⟨0, Nat.zero_lt_one⟩
    have hEq : unfoldPhaseState 1 Nat.zero_lt_one ⟨0, Nat.zero_lt_one⟩ σ =
        σ ∘ Sum.map unfoldOneIn unfoldOneLatch := by
      funext v
      cases v with
      | inl i =>
        simp only [unfoldPhaseState_inl,
          uPhaseIn_of_not_lt 1 Nat.zero_lt_one ⟨0, Nat.zero_lt_one⟩ (by omega), eval_uIn,
          Function.comp_apply, Sum.map_inl, unfoldOneIn]
        rfl
      | inr k => simp [unfoldOneLatch]
    rw [hEq] at h0
    simpa [Cm, Circuit.map_prop, eval_relabel] using h0

end FoldOne

/-! ### Disjoint sorts and atomic combinators for `n ≥ 2` (`def:unfoldwit`) -/

/-- Disjoint input sort for the $n$-folded witness circuit: original inputs `I^0` (`orig`) and
witness inputs `J^0` (`extra`). -/
inductive FoldIn (ι α : Type*) (n : ℕ) where
  /-- Original circuit input `I^0_i`. -/
  | orig (i : ι)
  /-- Witness circuit input `J^0_j`. -/
  | extra (j : UnfoldIn ι α n)
  deriving DecidableEq

/-- Disjoint latch sort for the $n$-folded witness circuit (`def:unfoldwit` repaired with shift
length `m = 2 * n - 1`). -/
inductive FoldLatch (ι κ α β : Type*) (n : ℕ) where
  /-- Original circuit latch `L^0_l`. -/
  | origL (l : κ)
  /-- Delayed input copy `I^{k+1}_i` for `k < 2 * n - 1`. -/
  | shiftIn (k : Fin (2 * n - 1)) (i : ι)
  /-- Delayed latch copy `L^{k+1}_l` for `k < 2 * n - 1`. -/
  | shiftL (k : Fin (2 * n - 1)) (l : κ)
  /-- Auxiliary witness latch `l ∈ M' \ L'`. -/
  | auxN (l : UnfoldLatch ι κ β n)
  /-- Latched witness input `J^1_j`. -/
  | holdJ (j : UnfoldIn ι α n)
  /-- Initialization shift register bit `b^k` for `k < 2 * n`. -/
  | initB (k : Fin (2 * n))
  /-- Phase counter bit `e^j` for `j < n - 1`. -/
  | phaseE (j : Fin (n - 1))
  deriving DecidableEq

/-- `FoldIn.orig` is injective. -/
theorem FoldIn.orig_injective {ι α : Type*} {n : ℕ} :
    Function.Injective (FoldIn.orig (ι := ι) (α := α) (n := n)) := by
  intro a b h
  injection h

/-- `FoldLatch.origL` is injective. -/
theorem FoldLatch.origL_injective {ι κ α β : Type*} {n : ℕ} :
    Function.Injective (FoldLatch.origL (ι := ι) (κ := κ) (α := α) (β := β) (n := n)) := by
  intro a b h
  injection h

section FoldAtoms

variable {ι κ α β : Type*}

/-- Formula atom for input copy `I^k_i` (`k ∈ [0, 2 * n - 1]`): `FoldIn.orig i` when `k = 0`,
and `FoldLatch.shiftIn ⟨k - 1, _⟩ i` when `k ≥ 1`. -/
def fInAt (n : ℕ) (k : Fin (2 * n)) (i : ι) :
    Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n) :=
  if hk : k.1 = 0 then
    .atom (.inl (.orig i))
  else
    .atom (.inr (.shiftIn ⟨k.1 - 1, by omega⟩ i))

/-- Formula atom for latch copy `L^k_l` (`k ∈ [0, 2 * n - 1]`): `FoldLatch.origL l` when `k = 0`,
and `FoldLatch.shiftL ⟨k - 1, _⟩ l` when `k ≥ 1`. -/
def fLAt (n : ℕ) (k : Fin (2 * n)) (l : κ) :
    Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n) :=
  if hk : k.1 = 0 then
    .atom (.inr (.origL l))
  else
    .atom (.inr (.shiftL ⟨k.1 - 1, by omega⟩ l))

@[simp] theorem eval_fInAt_zero {n : ℕ} (hn : 0 < 2 * n) (i : ι)
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (fInAt n ⟨0, hn⟩ i) = σ (.inl (.orig i)) := by
  simp [fInAt]

@[simp] theorem eval_fInAt_succ {n : ℕ} (k : Fin (2 * n - 1)) (hk : k.1 + 1 < 2 * n) (i : ι)
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (fInAt n ⟨k.1 + 1, hk⟩ i) = σ (.inr (.shiftIn k i)) := by
  simp [fInAt]

@[simp] theorem eval_fLAt_zero {n : ℕ} (hn : 0 < 2 * n) (l : κ)
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (fLAt n ⟨0, hn⟩ l) = σ (.inr (.origL l)) := by
  simp [fLAt]

@[simp] theorem eval_fLAt_succ {n : ℕ} (k : Fin (2 * n - 1)) (hk : k.1 + 1 < 2 * n) (l : κ)
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (fLAt n ⟨k.1 + 1, hk⟩ l) = σ (.inr (.shiftL k l)) := by
  simp [fLAt]

/-- Extract the original-circuit state `(I^k, L^k)` at shift depth `k < 2 * n`. -/
def fStateAt (n : ℕ) (k : Fin (2 * n))
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) : ι ⊕ κ → Bool
  | .inl i => eval σ (fInAt n k i)
  | .inr l => eval σ (fLAt n k l)

@[simp] theorem fStateAt_inl (n : ℕ) (k : Fin (2 * n))
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) (i : ι) :
    fStateAt n k σ (.inl i) = eval σ (fInAt n k i) := by rfl

@[simp] theorem fStateAt_inr (n : ℕ) (k : Fin (2 * n))
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) (l : κ) :
    fStateAt n k σ (.inr l) = eval σ (fLAt n k l) := by rfl

/-- Helper equating `eval σ ∘ Sum.elim (fInAt n k) (fLAt n k)` to `fStateAt n k σ`. -/
theorem eval_elim_fInAt_fLAt (n : ℕ) (k : Fin (2 * n))
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    (fun v => eval σ (Sum.elim (fInAt n k) (fLAt n k) v)) = fStateAt n k σ := by
  funext v
  cases v <;> rfl

/-- Formula atom for an unfolded latch inside the `n`-element window at offset `w ≤ n`:
- `phase p l` maps to `L^{w + (n - 1 - p)}_l`,
- `histIn p i` maps to `I^{w + (n - 1 - p)}_i`,
- `extra b` maps to `auxN (.extra b)`. -/
def winLatchForm (n : ℕ) (w : ℕ) (hw : w ≤ n) :
    UnfoldLatch ι κ β n → Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n)
  | .phase p l => fLAt n ⟨w + (n - 1 - p.1), by omega⟩ l
  | .histIn p i => fInAt n ⟨w + (n - 1 - p.1), by omega⟩ i
  | .extra b => .atom (.inr (.auxN (.extra b)))

@[simp] theorem eval_winLatchForm_phase (n w : ℕ) (hw : w ≤ n) (p : Fin n) (l : κ)
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (winLatchForm (ι := ι) (α := α) (β := β) n w hw (.phase p l)) =
      eval σ (fLAt n ⟨w + (n - 1 - p.1), by omega⟩ l) := by rfl

@[simp] theorem eval_winLatchForm_histIn (n w : ℕ) (hw : w ≤ n) (p : Fin (n - 1)) (i : ι)
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (winLatchForm (κ := κ) (α := α) (β := β) n w hw (.histIn p i)) =
      eval σ (fInAt n ⟨w + (n - 1 - p.1), by omega⟩ i) := by rfl

/-- Witness latch map dispatched by membership in `C'Latches`: latches in `C'Latches` read from
`winLatchForm n w hw`, while auxiliary latches in `M' \ L'` read from `auxN l`. -/
def winMapForm [DecidableEq ι] [DecidableEq κ] [DecidableEq β] {n : ℕ}
    (C'Latches : Finset (UnfoldLatch ι κ β n)) (w : ℕ) (hw : w ≤ n)
    (l : UnfoldLatch ι κ β n) : Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n) :=
  if l ∈ C'Latches then winLatchForm n w hw l else .atom (.inr (.auxN l))

/-- Valuation corresponding to `winMapForm`. -/
def winMapVal [DecidableEq ι] [DecidableEq κ] [DecidableEq β] {n : ℕ}
    (C'Latches : Finset (UnfoldLatch ι κ β n)) (w : ℕ) (hw : w ≤ n)
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) : UnfoldLatch ι κ β n → Bool :=
  fun l => eval σ (winMapForm C'Latches w hw l)

theorem winMapVal_eq [DecidableEq ι] [DecidableEq κ] [DecidableEq β] {n : ℕ}
    (C'Latches : Finset (UnfoldLatch ι κ β n)) (w : ℕ) (hw : w ≤ n)
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) (l : UnfoldLatch ι κ β n) :
    winMapVal C'Latches w hw σ l = eval σ (winMapForm C'Latches w hw l) := by rfl

theorem winMapVal_of_mem [DecidableEq ι] [DecidableEq κ] [DecidableEq β] {n : ℕ}
    (C'Latches : Finset (UnfoldLatch ι κ β n)) (w : ℕ) (hw : w ≤ n)
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) {l : UnfoldLatch ι κ β n}
    (hl : l ∈ C'Latches) :
    winMapVal C'Latches w hw σ l = eval σ (winLatchForm n w hw l) := by
  simp [winMapVal, winMapForm, hl]

theorem winMapVal_of_notMem [DecidableEq ι] [DecidableEq κ] [DecidableEq β] {n : ℕ}
    (C'Latches : Finset (UnfoldLatch ι κ β n)) (w : ℕ) (hw : w ≤ n)
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) {l : UnfoldLatch ι κ β n}
    (hl : l ∉ C'Latches) :
    winMapVal C'Latches w hw σ l = σ (.inr (.auxN l)) := by
  simp [winMapVal, winMapForm, hl]

/-- Witness input loading formula `loadIn` at the moment before stepping or initializing `N`:
for `p < n - 1`, `phase p i` loads `I^{n - 2 - p}_i`; for `p = n - 1`, `phase (n - 1) i` loads
`I^{n - 1}_i`; for `extra a`, it reads `J^0` (`FoldIn.extra (.extra a)`). -/
def loadInForm (n : ℕ) (hn2 : 2 ≤ n) :
    UnfoldIn ι α n → Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n)
  | .phase p i =>
    if hp : p.1 < n - 1 then
      fInAt n ⟨n - 2 - p.1, by omega⟩ i
    else
      fInAt n ⟨n - 1, by omega⟩ i
  | .extra a => .atom (.inl (.extra (.extra a)))

@[simp] theorem eval_loadInForm_phase_lt (n : ℕ) (hn2 : 2 ≤ n) (p : Fin n) (hp : p.1 < n - 1)
    (i : ι) (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (loadInForm (κ := κ) (α := α) (β := β) n hn2 (.phase p i)) =
      eval σ (fInAt n ⟨n - 2 - p.1, by omega⟩ i) := by
  simp [loadInForm, hp]

@[simp] theorem eval_loadInForm_phase_last (n : ℕ) (hn2 : 2 ≤ n) (p : Fin n)
    (hp : ¬ p.1 < n - 1) (i : ι) (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (loadInForm (κ := κ) (α := α) (β := β) n hn2 (.phase p i)) =
      eval σ (fInAt n ⟨n - 1, by omega⟩ i) := by
  simp [loadInForm, hp]

/-- Formula asserting that `holdJ` agrees with `(I^n, I^{n-1}, ..., I^1)` on `C'.inputs`:
- `phase p i` (`p < n - 1`) equals `I^{n - 1 - p}_i`,
- `phase (n - 1) i` equals `I^n_i`. -/
def holdInTargetForm (n : ℕ) (hn2 : 2 ≤ n) :
    UnfoldIn ι α n → Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n)
  | .phase p i =>
    if hp : p.1 < n - 1 then
      fInAt n ⟨n - 1 - p.1, by omega⟩ i
    else
      fInAt n ⟨n, by omega⟩ i
  | .extra a => .atom (.inr (.holdJ (.extra a)))

@[simp] theorem eval_holdInTargetForm_phase_lt (n : ℕ) (hn2 : 2 ≤ n) (p : Fin n)
    (hp : p.1 < n - 1) (i : ι) (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (holdInTargetForm (κ := κ) (α := α) (β := β) n hn2 (.phase p i)) =
      eval σ (fInAt n ⟨n - 1 - p.1, by omega⟩ i) := by
  simp [holdInTargetForm, hp]

@[simp] theorem eval_holdInTargetForm_phase_last (n : ℕ) (hn2 : 2 ≤ n) (p : Fin n)
    (hp : ¬ p.1 < n - 1) (i : ι) (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (holdInTargetForm (κ := κ) (α := α) (β := β) n hn2 (.phase p i)) =
      eval σ (fInAt n ⟨n, by omega⟩ i) := by
  simp [holdInTargetForm, hp]

end FoldAtoms

/-! ### Repaired $n$-folded witness circuit (`def:unfoldwit`) -/

section FoldCircuit

variable {ι κ α β : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

/-- Universally quantify `W'.prop` over all input assignments to `W'.inputs` while binding latches
via `latchSub`. -/
noncomputable def forallInputProp (n : ℕ)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n))
    (latchSub : UnfoldLatch ι κ β n → Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n)) :
    Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n) :=
  finsetAnd W'.inputs.powerset fun S =>
    W'.prop.subst (Sum.elim (fun j => constForm (decide (j ∈ S))) latchSub)

/-- Semantic characterization of `forallInputProp`. -/
theorem eval_forallInputProp_eq_true_iff (n : ℕ)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n))
    (latchSub : UnfoldLatch ι κ β n → Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n))
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (forallInputProp n W' latchSub) = true ↔
      ∀ αIn : UnfoldIn ι α n → Bool,
        eval (Sum.elim αIn (fun l => eval σ (latchSub l))) W'.prop = true := by
  simp only [forallInputProp, eval_finsetAnd_eq_true_iff, Finset.mem_powerset, eval_subst]
  constructor
  · intro h αIn
    let S : Finset (UnfoldIn ι α n) := W'.inputs.filter (fun j => αIn j = true)
    have hS : S ⊆ W'.inputs := Finset.filter_subset _ _
    have hEval := h S hS
    rw [← hEval]
    apply eval_congr
    intro v hv
    cases v with
    | inl j =>
      have hj : j ∈ W'.inputs := W'.prop_vars (.inl j) hv
      simp only [Sum.elim_inl, eval_constForm]
      by_cases hα : αIn j = true
      · have hmem : j ∈ S := Finset.mem_filter.mpr ⟨hj, hα⟩
        simp [hα, hmem]
      · have hnot : j ∉ S := fun hm => hα (Finset.mem_filter.mp hm).2
        have hfalse : αIn j = false := Bool.eq_false_iff.mpr hα
        simp [hfalse, hnot]
    | inr l => simp
  · intro h S _
    have hα := h (fun j => decide (j ∈ S))
    rw [← hα]
    apply eval_congr
    intro v _
    cases v <;> simp

/-- Variables occurring in `forallInputProp` come solely from `latchSub` applied to `W'.latches`. -/
private theorem vars_forallInputProp (n : ℕ)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n))
    (latchSub : UnfoldLatch ι κ β n → Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n))
    {v : FoldIn ι α n ⊕ FoldLatch ι κ α β n}
    (hv : v ∈ vars (forallInputProp n W' latchSub)) :
    ∃ l ∈ W'.latches, v ∈ vars (latchSub l) := by
  simp only [forallInputProp, mem_vars_finsetAnd, Finset.mem_powerset, mem_vars_subst] at hv
  rcases hv with ⟨S, _, u, hu, hvu⟩
  cases u with
  | inl j => simp at hvu
  | inr l => exact ⟨l, W'.prop_vars (.inr l) hu, hvu⟩

/-- Input set of `foldedWitnessCircuit`. -/
def foldedInputs (C : Circuit ι κ) (n : ℕ)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) : Finset (FoldIn ι α n) :=
  C.inputs.image FoldIn.orig ∪ W'.inputs.image FoldIn.extra

/-- Latch set of `foldedWitnessCircuit`. -/
def foldedLatches (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) : Finset (FoldLatch ι κ α β n) :=
  C.latches.image FoldLatch.origL ∪
  (Finset.univ ×ˢ C.inputs).image (fun p => FoldLatch.shiftIn p.1 p.2) ∪
  (Finset.univ ×ˢ C.latches).image (fun p => FoldLatch.shiftL p.1 p.2) ∪
  (W'.latches \ (unfoldedCircuit (α := α) (β := β) C n hn).latches).image FoldLatch.auxN ∪
  W'.inputs.image FoldLatch.holdJ ∪
  Finset.univ.image FoldLatch.initB ∪
  Finset.univ.image FoldLatch.phaseE

/-- Helper: variables of `fInAt` lie in `foldedInputs` or `foldedLatches`. -/
private theorem vars_fInAt {C : Circuit ι κ} {n : ℕ} {hn : 0 < n}
    {W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)}
    (k : Fin (2 * n)) {i : ι} (hi : i ∈ C.inputs)
    {v : FoldIn ι α n ⊕ FoldLatch ι κ α β n}
    (hv : v ∈ vars (fInAt (κ := κ) (α := α) (β := β) n k i)) :
    Sum.elim (· ∈ foldedInputs C n W') (· ∈ foldedLatches C n hn W') v := by
  dsimp only [fInAt] at hv
  split_ifs at hv with hk
  · simp only [vars_atom, Finset.mem_singleton] at hv
    subst hv
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
  · simp only [vars_atom, Finset.mem_singleton] at hv
    subst hv
    simp only [Sum.elim_inr, foldedLatches, Finset.mem_union]
    left; left; left; left; left; right
    exact Finset.mem_image.mpr ⟨(_, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

/-- Helper: variables of `fLAt` always lie in `foldedLatches`. -/
private theorem vars_fLAt {C : Circuit ι κ} {n : ℕ} {hn : 0 < n}
    {W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)}
    (k : Fin (2 * n)) {l : κ} (hl : l ∈ C.latches)
    {v : FoldIn ι α n ⊕ FoldLatch ι κ α β n}
    (hv : v ∈ vars (fLAt (ι := ι) (α := α) (β := β) n k l)) :
    Sum.elim (· ∈ foldedInputs C n W') (· ∈ foldedLatches C n hn W') v := by
  dsimp only [fLAt] at hv
  split_ifs at hv with hk
  · simp only [vars_atom, Finset.mem_singleton] at hv
    subst hv
    simp only [Sum.elim_inr, foldedLatches, Finset.mem_union]
    left; left; left; left; left; left
    exact Finset.mem_image_of_mem _ hl
  · simp only [vars_atom, Finset.mem_singleton] at hv
    subst hv
    simp only [Sum.elim_inr, foldedLatches, Finset.mem_union]
    left; left; left; left; right
    exact Finset.mem_image.mpr ⟨(_, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩

/-- Helper: for `l ∈ W'.latches`, `winMapForm` only mentions variables in
`foldedInputs ∪ foldedLatches`. -/
private theorem vars_winMapForm {C : Circuit ι κ} {n : ℕ} {hn : 0 < n}
    {W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)}
    (w : ℕ) (hw : w ≤ n) {l : UnfoldLatch ι κ β n} (hl : l ∈ W'.latches)
    {v : FoldIn ι α n ⊕ FoldLatch ι κ α β n}
    (hv : v ∈ vars (winMapForm (α := α)
      (unfoldedCircuit (α := α) (β := β) C n hn).latches w hw l)) :
    Sum.elim (· ∈ foldedInputs C n W') (· ∈ foldedLatches C n hn W') v := by
  dsimp only [winMapForm] at hv
  split_ifs at hv with hlC'
  · cases l with
    | phase p k =>
      have hk : k ∈ C.latches := by
        simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and] at hlC'
        rcases hlC' with ⟨⟨_, k'⟩, hk', heq⟩ | ⟨_, _, hc⟩
        · injection heq with _ h; exact h ▸ hk'
        · cases hc
      exact vars_fLAt ⟨w + (n - 1 - p.1), by omega⟩ hk hv
    | histIn p i =>
      have hi : i ∈ C.inputs := by
        simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and] at hlC'
        rcases hlC' with ⟨_, _, hc⟩ | ⟨⟨_, i'⟩, hi', heq⟩
        · cases hc
        · injection heq with _ h; exact h ▸ hi'
      exact vars_fInAt ⟨w + (n - 1 - p.1), by omega⟩ hi hv
    | extra b =>
      simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image] at hlC'
      rcases hlC' with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
  · simp only [vars_atom, Finset.mem_singleton] at hv
    subst hv
    simp only [Sum.elim_inr, foldedLatches, Finset.mem_union]
    left; left; left; right
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hl, hlC'⟩)

/-- Helper: for `l ∈ C'.latches`, `winMapForm` only mentions variables in
`foldedInputs ∪ foldedLatches`. -/
private theorem vars_winMapForm_of_mem_C' {C : Circuit ι κ} {n : ℕ} {hn : 0 < n}
    {W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)}
    (w : ℕ) (hw : w ≤ n) {l : UnfoldLatch ι κ β n}
    (hlC' : l ∈ (unfoldedCircuit (α := α) (β := β) C n hn).latches)
    {v : FoldIn ι α n ⊕ FoldLatch ι κ α β n}
    (hv : v ∈ vars (winMapForm (α := α)
      (unfoldedCircuit (α := α) (β := β) C n hn).latches w hw l)) :
    Sum.elim (· ∈ foldedInputs C n W') (· ∈ foldedLatches C n hn W') v := by
  simp only [winMapForm, hlC', ↓reduceIte] at hv
  cases l with
  | phase p k =>
    have hk : k ∈ C.latches := by
      simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and] at hlC'
      rcases hlC' with ⟨⟨_, k'⟩, hk', heq⟩ | ⟨_, _, hc⟩
      · injection heq with _ h; exact h ▸ hk'
      · cases hc
    exact vars_fLAt ⟨w + (n - 1 - p.1), by omega⟩ hk hv
  | histIn p i =>
    have hi : i ∈ C.inputs := by
      simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and] at hlC'
      rcases hlC' with ⟨_, _, hc⟩ | ⟨⟨_, i'⟩, hi', heq⟩
      · cases hc
      · injection heq with _ h; exact h ▸ hi'
    exact vars_fInAt ⟨w + (n - 1 - p.1), by omega⟩ hi hv
  | extra b =>
    simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image] at hlC'
    rcases hlC' with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc

/-- Witness input loading map dispatched by membership in `C'.inputs`. -/
def loadInMapForm (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (j : UnfoldIn ι α n) : Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n) :=
  if j ∈ (unfoldedCircuit (α := α) (β := β) C n hn).inputs then
    loadInForm n hn2 j
  else
    .atom (.inl (.extra j))

theorem loadInMapForm_of_mem (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    {j : UnfoldIn ι α n} (hj : j ∈ (unfoldedCircuit (α := α) (β := β) C n hn).inputs) :
    loadInMapForm (κ := κ) (α := α) (β := β) C n hn hn2 j = loadInForm n hn2 j := by
  simp only [loadInMapForm, hj, ↓reduceIte]

theorem loadInMapForm_of_notMem (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    {j : UnfoldIn ι α n} (hj : j ∉ (unfoldedCircuit (α := α) (β := β) C n hn).inputs) :
    loadInMapForm (κ := κ) (α := α) (β := β) C n hn hn2 j = .atom (.inl (.extra j)) := by
  simp only [loadInMapForm, hj, ↓reduceIte]

/-- Variables of `loadInMapForm` for `j ∈ W'.inputs` lie in `foldedInputs ∪ foldedLatches`. -/
private theorem vars_loadInMapForm {C : Circuit ι κ} {n : ℕ} {hn : 0 < n} (hn2 : 2 ≤ n)
    {W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)}
    {j : UnfoldIn ι α n} (hj : j ∈ W'.inputs)
    {v : FoldIn ι α n ⊕ FoldLatch ι κ α β n}
    (hv : v ∈ vars (loadInMapForm (κ := κ) (α := α) (β := β) C n hn hn2 j)) :
    Sum.elim (· ∈ foldedInputs C n W') (· ∈ foldedLatches C n hn W') v := by
  dsimp only [loadInMapForm] at hv
  split_ifs at hv with hjC'
  · cases j with
    | phase p i =>
      have hi : i ∈ C.inputs := by
        simp only [unfoldedCircuit_inputs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
          true_and] at hjC'
        rcases hjC' with ⟨⟨_, i'⟩, hi', heq⟩
        injection heq with _ h; exact h ▸ hi'
      dsimp only [loadInForm] at hv
      split_ifs at hv with hp
      · exact vars_fInAt ⟨n - 2 - p.1, by omega⟩ hi hv
      · exact vars_fInAt ⟨n - 1, by omega⟩ hi hv
    | extra a =>
      simp only [unfoldedCircuit_inputs, Finset.mem_image] at hjC'
      rcases hjC' with ⟨_, _, hc⟩
      cases hc
  · simp only [vars_atom, Finset.mem_singleton] at hv
    subst hv
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)

/-- Conjuncts `q^0` through `q^8` combined into the repaired $n$-folded witness property `Q`
(`def:unfoldwit` (5), `main.tex:861-887`). -/
noncomputable def foldedProp (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) :
    Form (FoldIn ι α n ⊕ FoldLatch ι κ α β n) :=
  let C' := unfoldedCircuit (α := α) (β := β) C n hn
  let q0 : Form _ := relabel (Sum.map FoldIn.orig FoldLatch.origL) C.prop
  let q1 : Form _ := .atom (.inr (.initB ⟨0, by omega⟩))
  let q2 : Form _ := listAnd ((List.finRange (2 * n - 1)).map fun k =>
    .imp (.atom (.inr (.initB ⟨k.1 + 1, by omega⟩)))
      (.atom (.inr (.initB ⟨k.1, by omega⟩))))
  let q3 : Form _ := listAnd ((List.finRange (2 * n - 1)).map fun k =>
    .imp (.atom (.inr (.initB ⟨k.1 + 1, by omega⟩)))
      (finsetAnd C.latches fun l =>
        iffForm (fLAt n ⟨k.1, by omega⟩ l)
          ((C.trans l).subst (Sum.elim (fInAt n ⟨k.1 + 1, by omega⟩)
            (fLAt n ⟨k.1 + 1, by omega⟩)))))
  let q4 : Form _ := listAnd ((List.finRange (2 * n - 1)).map fun k =>
    .imp (.and (.neg (.atom (.inr (.initB ⟨k.1 + 1, by omega⟩))))
      (.atom (.inr (.initB ⟨k.1, by omega⟩))))
      (finsetAnd C.latches fun l =>
        iffForm (fLAt n ⟨k.1, by omega⟩ l)
          ((C.reset l).subst (Sum.elim (fInAt n ⟨k.1, by omega⟩)
            (fLAt n ⟨k.1, by omega⟩)))))
  let phaseMask (i : Fin n) : Form _ :=
    .and
      (listAnd ((List.finRange (n - 1)).map fun j =>
        if i.1 ≤ j.1 then .neg (.atom (.inr (.phaseE j))) else ⊤))
      (listAnd ((List.finRange (n - 1)).map fun j =>
        if j.1 < i.1 then .atom (.inr (.phaseE j)) else ⊤))
  let holdMatch : Form _ :=
    finsetAnd (C'.inputs ∩ W'.inputs) fun j =>
      iffForm (.atom (.inr (.holdJ j))) (holdInTargetForm n hn2 j)
  let q5 : Form _ :=
    .imp (.atom (.inr (.initB ⟨2 * n - 1, by omega⟩)))
      (listOr ((List.finRange n).map fun i =>
        .and (phaseMask i)
          (if hi : i.1 < n - 1 then
            forallInputProp n W' (winMapForm C'.latches (i.1 + 1) (by omega))
          else
            .and holdMatch
              (W'.prop.subst (Sum.elim (fun j => .atom (.inr (.holdJ j)))
                (winMapForm C'.latches n (le_refl n)))))))
  let q6 : Form _ := listAnd ((List.finRange (n - 2)).map fun j =>
    .imp (.atom (.inr (.phaseE ⟨j.1 + 1, by omega⟩)))
      (.atom (.inr (.phaseE ⟨j.1, by omega⟩))))
  let q7 : Form _ := listAnd ((List.finRange (n - 1)).map fun j =>
    .imp (.atom (.inr (.phaseE j)))
      (.atom (.inr (.initB ⟨n + 1 + j.1, by omega⟩))))
  let q8 : Form _ := listAnd ((List.finRange (n - 1)).map fun j =>
    .imp (.and (.neg (.atom (.inr (.initB ⟨2 * n - 1, by omega⟩))))
      (.atom (.inr (.initB ⟨n + 1 + j.1, by omega⟩))))
      (.atom (.inr (.phaseE j))))
  listAnd [q0, q1, q2, q3, q4, q5, q6, q7, q8]

/-- Repaired $n$-folded witness circuit (`def:unfoldwit`, `main.tex:810-889`) for `n ≥ 2`. -/
noncomputable def foldedWitnessCircuit (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n))
    (hStratW' : W'.Stratified) :
    Circuit (FoldIn ι α n) (FoldLatch ι κ α β n) where
  inputs := foldedInputs C n W'
  latches := foldedLatches C n hn W'
  reset
    | .origL l => relabel (Sum.map FoldIn.orig FoldLatch.origL) (C.reset l)
    | .shiftIn k i => .atom (.inr (.shiftIn k i))
    | .shiftL k l => .atom (.inr (.shiftL k l))
    | .auxN l => .atom (.inr (.auxN l))
    | .holdJ j => .atom (.inr (.holdJ j))
    | .initB k => if k.1 = 0 then ⊤ else ⊥
    | .phaseE _ => ⊥
  trans
    | .origL l => relabel (Sum.map FoldIn.orig FoldLatch.origL) (C.trans l)
    | .shiftIn k i => fInAt n ⟨k.1, by omega⟩ i
    | .shiftL k l => fLAt n ⟨k.1, by omega⟩ l
    | .auxN l =>
      let C' := unfoldedCircuit (α := α) (β := β) C n hn
      let rankW' := (Circuit.stratified_iff.mp hStratW').choose
      let resetN := (W'.resetSubst rankW' C'.latches l).subst
        (Sum.elim (loadInMapForm C n hn hn2) (winMapForm C'.latches (n - 1) (by omega)))
      let stepN := (W'.trans l).subst
        (Sum.elim (fun j => .atom (.inr (.holdJ j))) (winMapForm C'.latches n (le_refl n)))
      iteForm (.atom (.inr (.initB ⟨2 * n - 1, by omega⟩)))
        (iteForm (.atom (.inr (.phaseE ⟨n - 2, by omega⟩))) stepN (.atom (.inr (.auxN l))))
        resetN
    | .holdJ j => loadInMapForm C n hn hn2 j
    | .initB k =>
      if hk : k.1 = 0 then ⊤
      else .atom (.inr (.initB ⟨k.1 - 1, by omega⟩))
    | .phaseE j =>
      if hj : j.1 = 0 then
        .and (.atom (.inr (.initB ⟨n, by omega⟩)))
          (.neg (.atom (.inr (.phaseE ⟨n - 2, by omega⟩))))
      else
        .and (.atom (.inr (.phaseE ⟨j.1 - 1, by omega⟩)))
          (.neg (.atom (.inr (.phaseE ⟨n - 2, by omega⟩))))
  prop := foldedProp C n hn hn2 W'
  reset_vars l hl v hv := by
    cases l with
    | origL l =>
      have hlC : l ∈ C.latches := by
        simp only [foldedLatches, Finset.mem_union, Finset.mem_image] at hl
        rcases hl with ((((((⟨l', hl', heq⟩ | ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩) |
          ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩)
        · injection heq with h; exact h ▸ hl'
        · cases hc
        · cases hc
        · cases hc
        · cases hc
        · cases hc
        · cases hc
      rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
      have huC := C.reset_vars l hlC u hu
      cases u with
      | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ huC)
      | inr k =>
        simp only [foldedLatches, Finset.mem_union]
        left; left; left; left; left; left
        exact Finset.mem_image_of_mem _ huC
    | shiftIn k i =>
      simp only [vars_atom, Finset.mem_singleton] at hv
      subst hv; exact hl
    | shiftL k l =>
      simp only [vars_atom, Finset.mem_singleton] at hv
      subst hv; exact hl
    | auxN l =>
      simp only [vars_atom, Finset.mem_singleton] at hv
      subst hv; exact hl
    | holdJ j =>
      simp only [vars_atom, Finset.mem_singleton] at hv
      subst hv; exact hl
    | initB k =>
      dsimp only at hv
      split_ifs at hv <;> simp at hv
    | phaseE j => simp at hv
  trans_vars l hl v hv := by
    cases l with
    | origL l =>
      have hlC : l ∈ C.latches := by
        simp only [foldedLatches, Finset.mem_union, Finset.mem_image] at hl
        rcases hl with ((((((⟨l', hl', heq⟩ | ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩) |
          ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩)
        · injection heq with h; exact h ▸ hl'
        · cases hc
        · cases hc
        · cases hc
        · cases hc
        · cases hc
        · cases hc
      rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
      have huC := C.trans_vars l hlC u hu
      cases u with
      | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ huC)
      | inr k =>
        simp only [foldedLatches, Finset.mem_union]
        left; left; left; left; left; left
        exact Finset.mem_image_of_mem _ huC
    | shiftIn k i =>
      have hiC : i ∈ C.inputs := by
        simp only [foldedLatches, Finset.mem_union, Finset.mem_image] at hl
        rcases hl with ((((((⟨_, _, hc⟩ | ⟨⟨_, i'⟩, hi', heq⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩) |
          ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩)
        · cases hc
        · injection heq with _ h; exact h ▸ (Finset.mem_product.mp hi').2
        · cases hc
        · cases hc
        · cases hc
        · cases hc
        · cases hc
      have h := vars_fInAt (C := C) (W' := W') (hn := hn) ⟨k.1, by omega⟩ hiC hv
      cases v <;> exact h
    | shiftL k l =>
      have hlC : l ∈ C.latches := by
        simp only [foldedLatches, Finset.mem_union, Finset.mem_image] at hl
        rcases hl with ((((((⟨_, _, hc⟩ | ⟨_, _, hc⟩) | ⟨⟨_, l'⟩, hl', heq⟩) | ⟨_, _, hc⟩) |
          ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩)
        · cases hc
        · cases hc
        · injection heq with _ h; exact h ▸ (Finset.mem_product.mp hl').2
        · cases hc
        · cases hc
        · cases hc
        · cases hc
      have h := vars_fLAt (C := C) (W' := W') (hn := hn) ⟨k.1, by omega⟩ hlC hv
      cases v <;> exact h
    | auxN l =>
      have hlW' : l ∈ W'.latches := by
        simp only [foldedLatches, Finset.mem_union, Finset.mem_image] at hl
        rcases hl with ((((((⟨_, _, hc⟩ | ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨l', hl', heq⟩) |
          ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩)
        · cases hc
        · cases hc
        · cases hc
        · injection heq with h; exact h ▸ (Finset.mem_sdiff.mp hl').1
        · cases hc
        · cases hc
        · cases hc
      dsimp only at hv
      rw [vars_iteForm] at hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · rcases Finset.mem_union.mp h1 with hb | hinner
        · simp only [vars_atom, Finset.mem_singleton] at hb
          subst hb
          simp only [foldedLatches, Finset.mem_union]
          left; right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · rw [vars_iteForm] at hinner
          rcases Finset.mem_union.mp hinner with h2a | hhold
          · rcases Finset.mem_union.mp h2a with he | hstep
            · simp only [vars_atom, Finset.mem_singleton] at he
              subst he
              simp only [foldedLatches, Finset.mem_union]
              right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            · rcases mem_vars_subst.mp hstep with ⟨u, hu, hvu⟩
              have huW := W'.trans_vars l hlW' u hu
              cases u with
              | inl j =>
                simp only [Sum.elim_inl, vars_atom, Finset.mem_singleton] at hvu
                subst hvu
                simp only [foldedLatches, Finset.mem_union]
                left; left; right; exact Finset.mem_image_of_mem _ huW
              | inr k =>
                have h := vars_winMapForm (C := C) (W' := W') (hn := hn) n (le_refl n) huW hvu
                cases v <;> exact h
          · simp only [vars_atom, Finset.mem_singleton] at hhold
            subst hhold; exact hl
      · rcases mem_vars_subst.mp h2 with ⟨u, hu, hvu⟩
        have hRankW' := (Circuit.stratified_iff.mp hStratW').choose_spec
        have huR := W'.vars_resetSubst (Circuit.stratified_iff.mp hStratW').choose
          (unfoldedCircuit (α := α) (β := β) C n hn).latches hRankW' hlW' u hu
        cases u with
        | inl j =>
          have h := vars_loadInMapForm (C := C) (W' := W') (hn := hn) hn2 huR hvu
          cases v <;> exact h
        | inr k =>
          have h := vars_winMapForm_of_mem_C' (C := C) (W' := W') (hn := hn) (n - 1) (by omega) huR
            hvu
          cases v <;> exact h
    | holdJ j =>
      have hjW' : j ∈ W'.inputs := by
        simp only [foldedLatches, Finset.mem_union, Finset.mem_image] at hl
        rcases hl with ((((((⟨_, _, hc⟩ | ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩) |
          ⟨j', hj', heq⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩)
        · cases hc
        · cases hc
        · cases hc
        · cases hc
        · injection heq with h; exact h ▸ hj'
        · cases hc
        · cases hc
      have h := vars_loadInMapForm (C := C) (W' := W') (hn := hn) hn2 hjW' hv
      cases v <;> exact h
    | initB k =>
      dsimp only at hv
      split_ifs at hv with hk
      · simp at hv
      · simp only [vars_atom, Finset.mem_singleton] at hv
        subst hv
        simp only [foldedLatches, Finset.mem_union]
        left; right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    | phaseE j =>
      dsimp only at hv
      split_ifs at hv with hj
      · simp only [vars_and, vars_neg, vars_atom, Finset.mem_union, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · simp only [foldedLatches, Finset.mem_union]
          left; right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · simp only [foldedLatches, Finset.mem_union]
          right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · simp only [vars_and, vars_neg, vars_atom, Finset.mem_union, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;>
          (simp only [foldedLatches, Finset.mem_union]; right;
           exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  prop_vars v hv := by
    dsimp only [foldedProp] at hv
    rcases mem_vars_listAnd.mp hv with ⟨φ, hφ, hvf⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases mem_vars_relabel.mp hvf with ⟨u, hu, rfl⟩
      have huC := C.prop_vars u hu
      cases u with
      | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ huC)
      | inr k =>
        simp only [foldedLatches, Finset.mem_union]
        left; left; left; left; left; left
        exact Finset.mem_image_of_mem _ huC
    · simp only [vars_atom, Finset.mem_singleton] at hvf
      subst hvf
      simp only [foldedLatches, Finset.mem_union]
      left; right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rcases mem_vars_listAnd.mp hvf with ⟨ψ, hψ, hvψ⟩
      rcases List.mem_map.mp hψ with ⟨k, _, rfl⟩
      simp only [vars_imp, vars_atom, Finset.mem_union, Finset.mem_singleton] at hvψ
      rcases hvψ with rfl | rfl <;>
        (simp only [foldedLatches, Finset.mem_union]; left; right;
         exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · rcases mem_vars_listAnd.mp hvf with ⟨ψ, hψ, hvψ⟩
      rcases List.mem_map.mp hψ with ⟨k, _, rfl⟩
      simp only [vars_imp, vars_atom, Finset.mem_union, Finset.mem_singleton] at hvψ
      rcases hvψ with rfl | hbody
      · simp only [foldedLatches, Finset.mem_union]
        left; right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rcases mem_vars_finsetAnd.mp hbody with ⟨l, hl, hvl⟩
        simp only [vars_iffForm, Finset.mem_union] at hvl
        rcases hvl with hL | hT
        · have h := vars_fLAt (C := C) (W' := W') (hn := hn) ⟨k.1, by omega⟩ hl hL
          cases v <;> exact h
        · rcases mem_vars_subst.mp hT with ⟨u, hu, hvu⟩
          have huC := C.trans_vars l hl u hu
          cases u with
          | inl i =>
            have h := vars_fInAt (C := C) (W' := W') (hn := hn) ⟨k.1 + 1, by omega⟩ huC hvu
            cases v <;> exact h
          | inr m =>
            have h := vars_fLAt (C := C) (W' := W') (hn := hn) ⟨k.1 + 1, by omega⟩ huC hvu
            cases v <;> exact h
    · rcases mem_vars_listAnd.mp hvf with ⟨ψ, hψ, hvψ⟩
      rcases List.mem_map.mp hψ with ⟨k, _, rfl⟩
      simp only [vars_imp, vars_and, vars_bot, Finset.union_empty, vars_atom, Finset.mem_union,
        Finset.mem_singleton] at hvψ
      rcases hvψ with (rfl | rfl) | hbody
      · simp only [foldedLatches, Finset.mem_union]
        left; right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · simp only [foldedLatches, Finset.mem_union]
        left; right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rcases mem_vars_finsetAnd.mp hbody with ⟨l, hl, hvl⟩
        simp only [vars_iffForm, Finset.mem_union] at hvl
        rcases hvl with hL | hR
        · have h := vars_fLAt (C := C) (W' := W') (hn := hn) ⟨k.1, by omega⟩ hl hL
          cases v <;> exact h
        · rcases mem_vars_subst.mp hR with ⟨u, hu, hvu⟩
          have huC := C.reset_vars l hl u hu
          cases u with
          | inl i =>
            have h := vars_fInAt (C := C) (W' := W') (hn := hn) ⟨k.1, by omega⟩ huC hvu
            cases v <;> exact h
          | inr m =>
            have h := vars_fLAt (C := C) (W' := W') (hn := hn) ⟨k.1, by omega⟩ huC hvu
            cases v <;> exact h
    · simp only [vars_imp, vars_atom, Finset.mem_union, Finset.mem_singleton] at hvf
      rcases hvf with rfl | hdisj
      · simp only [foldedLatches, Finset.mem_union]
        left; right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rcases mem_vars_listOr.mp hdisj with ⟨ψ, hψ, hvψ⟩
        rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩
        simp only [vars_and, Finset.mem_union] at hvψ
        rcases hvψ with hmask | hcase
        · rcases hmask with hm1 | hm2
          · rcases mem_vars_listAnd.mp hm1 with ⟨χ, hχ, hvχ⟩
            rcases List.mem_map.mp hχ with ⟨j, _, rfl⟩
            split_ifs at hvχ
            · simp only [vars_neg, vars_atom, Finset.mem_singleton] at hvχ
              subst hvχ
              simp only [foldedLatches, Finset.mem_union]
              right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            · simp at hvχ
          · rcases mem_vars_listAnd.mp hm2 with ⟨χ, hχ, hvχ⟩
            rcases List.mem_map.mp hχ with ⟨j, _, rfl⟩
            split_ifs at hvχ
            · simp only [vars_atom, Finset.mem_singleton] at hvχ
              subst hvχ
              simp only [foldedLatches, Finset.mem_union]
              right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            · simp at hvχ
        · split_ifs at hcase with hi
          · rcases vars_forallInputProp n W' _ hcase with ⟨l, hl, hvl⟩
            have h := vars_winMapForm (C := C) (W' := W') (hn := hn) (i.1 + 1) (by omega) hl hvl
            cases v <;> exact h
          · simp only [vars_and, Finset.mem_union] at hcase
            rcases hcase with hhm | hwp
            · rcases mem_vars_finsetAnd.mp hhm with ⟨j, hj, hvj⟩
              rcases Finset.mem_inter.mp hj with ⟨hjC', hjW'⟩
              simp only [vars_iffForm, vars_atom, Finset.mem_union, Finset.mem_singleton] at hvj
              rcases hvj with rfl | htgt
              · simp only [foldedLatches, Finset.mem_union]
                left; left; right; exact Finset.mem_image_of_mem _ hjW'
              · cases j with
                | phase p x =>
                  have hx : x ∈ C.inputs := by
                    simp only [unfoldedCircuit_inputs, Finset.mem_image, Finset.mem_product,
                      Finset.mem_univ, true_and] at hjC'
                    rcases hjC' with ⟨⟨_, x'⟩, hx', heq⟩
                    injection heq with _ h; exact h ▸ hx'
                  dsimp only [holdInTargetForm] at htgt
                  split_ifs at htgt with hp
                  · have h := vars_fInAt (C := C) (W' := W') (hn := hn) ⟨n - 1 - p.1, by omega⟩ hx
                      htgt
                    cases v <;> exact h
                  · have h := vars_fInAt (C := C) (W' := W') (hn := hn) ⟨n, by omega⟩ hx htgt
                    cases v <;> exact h
                | extra a =>
                  simp only [unfoldedCircuit_inputs, Finset.mem_image] at hjC'
                  rcases hjC' with ⟨_, _, hc⟩
                  cases hc
            · rcases mem_vars_subst.mp hwp with ⟨u, hu, hvu⟩
              have huW := W'.prop_vars u hu
              cases u with
              | inl j =>
                simp only [Sum.elim_inl, vars_atom, Finset.mem_singleton] at hvu
                subst hvu
                simp only [foldedLatches, Finset.mem_union]
                left; left; right; exact Finset.mem_image_of_mem _ huW
              | inr l =>
                have h := vars_winMapForm (C := C) (W' := W') (hn := hn) n (le_refl n) huW hvu
                cases v <;> exact h
    · rcases mem_vars_listAnd.mp hvf with ⟨ψ, hψ, hvψ⟩
      rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩
      simp only [vars_imp, vars_atom, Finset.mem_union, Finset.mem_singleton] at hvψ
      rcases hvψ with rfl | rfl <;>
        (simp only [foldedLatches, Finset.mem_union]; right;
         exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · rcases mem_vars_listAnd.mp hvf with ⟨ψ, hψ, hvψ⟩
      rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩
      simp only [vars_imp, vars_atom, Finset.mem_union, Finset.mem_singleton] at hvψ
      rcases hvψ with rfl | rfl
      · simp only [foldedLatches, Finset.mem_union]
        right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · simp only [foldedLatches, Finset.mem_union]
        left; right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rcases mem_vars_listAnd.mp hvf with ⟨ψ, hψ, hvψ⟩
      rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩
      simp only [vars_imp, vars_and, vars_bot, Finset.union_empty, vars_atom, Finset.mem_union,
        Finset.mem_singleton] at hvψ
      rcases hvψ with (rfl | rfl) | rfl
      · simp only [foldedLatches, Finset.mem_union]
        left; right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · simp only [foldedLatches, Finset.mem_union]
        left; right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · simp only [foldedLatches, Finset.mem_union]
        right; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-! ### Component accessors for `foldedWitnessCircuit` -/

@[simp] theorem foldedWitnessCircuit_inputs (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').inputs = foldedInputs C n W' := by rfl

@[simp] theorem foldedWitnessCircuit_latches (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').latches = foldedLatches C n hn W' := by rfl

theorem mem_foldedLatches_origL (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) {l : κ} (hl : l ∈ C.latches) :
    FoldLatch.origL l ∈ foldedLatches C n hn W' := by
  simp only [foldedLatches, Finset.mem_union]
  left; left; left; left; left; left
  exact Finset.mem_image.mpr ⟨l, hl, rfl⟩

theorem mem_foldedLatches_shiftIn (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (k : Fin (2 * n - 1))
    {i : ι} (hi : i ∈ C.inputs) :
    FoldLatch.shiftIn k i ∈ foldedLatches C n hn W' := by
  simp only [foldedLatches, Finset.mem_union]
  left; left; left; left; left; right
  exact Finset.mem_image.mpr ⟨(k, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

theorem mem_foldedLatches_shiftL (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (k : Fin (2 * n - 1))
    {l : κ} (hl : l ∈ C.latches) :
    FoldLatch.shiftL k l ∈ foldedLatches C n hn W' := by
  simp only [foldedLatches, Finset.mem_union]
  left; left; left; left; right
  exact Finset.mem_image.mpr ⟨(k, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩

theorem mem_foldedLatches_auxN (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) {l : UnfoldLatch ι κ β n}
    (hl : l ∈ W'.latches) (hnl : l ∉ (unfoldedCircuit (α := α) (β := β) C n hn).latches) :
    FoldLatch.auxN l ∈ foldedLatches C n hn W' := by
  simp only [foldedLatches, Finset.mem_union]
  left; left; left; right; exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hl, hnl⟩)

theorem mem_foldedLatches_holdJ (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) {j : UnfoldIn ι α n}
    (hj : j ∈ W'.inputs) :
    FoldLatch.holdJ j ∈ foldedLatches C n hn W' := by
  simp only [foldedLatches, Finset.mem_union]
  left; left; right
  exact Finset.mem_image.mpr ⟨j, hj, rfl⟩

theorem mem_foldedLatches_initB (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (k : Fin (2 * n)) :
    FoldLatch.initB k ∈ foldedLatches C n hn W' := by
  simp only [foldedLatches, Finset.mem_union]
  left; right
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩

theorem mem_foldedLatches_phaseE (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (j : Fin (n - 1)) :
    FoldLatch.phaseE j ∈ foldedLatches C n hn W' := by
  simp only [foldedLatches, Finset.mem_union]
  right
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

@[simp] theorem foldedWitnessCircuit_prop (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').prop = foldedProp C n hn hn2 W' := by rfl

@[simp] theorem foldedWitnessCircuit_reset_origL (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (hn2 : 2 ≤ n) (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified)
    (l : κ) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').reset (.origL l) =
      relabel (Sum.map FoldIn.orig FoldLatch.origL) (C.reset l) := by rfl

@[simp] theorem foldedWitnessCircuit_reset_initB (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (hn2 : 2 ≤ n) (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified)
    (k : Fin (2 * n)) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').reset (.initB k) =
      if k.1 = 0 then ⊤ else ⊥ := by rfl

@[simp] theorem foldedWitnessCircuit_reset_phaseE (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (hn2 : 2 ≤ n) (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified)
    (j : Fin (n - 1)) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').reset (.phaseE j) = ⊥ := by rfl

@[simp] theorem foldedWitnessCircuit_trans_origL (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (hn2 : 2 ≤ n) (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified)
    (l : κ) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.origL l) =
      relabel (Sum.map FoldIn.orig FoldLatch.origL) (C.trans l) := by rfl

@[simp] theorem foldedWitnessCircuit_trans_shiftIn (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (hn2 : 2 ≤ n) (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified)
    (k : Fin (2 * n - 1)) (i : ι) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.shiftIn k i) =
      fInAt n ⟨k.1, by omega⟩ i := by rfl

@[simp] theorem foldedWitnessCircuit_trans_shiftL (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (hn2 : 2 ≤ n) (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified)
    (k : Fin (2 * n - 1)) (l : κ) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.shiftL k l) =
      fLAt n ⟨k.1, by omega⟩ l := by rfl

@[simp] theorem foldedWitnessCircuit_trans_holdJ (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (hn2 : 2 ≤ n) (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified)
    (j : UnfoldIn ι α n) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.holdJ j) =
      loadInMapForm C n hn hn2 j := by rfl

@[simp] theorem foldedWitnessCircuit_trans_initB_zero (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (hn2 : 2 ≤ n) (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n))
    (hStratW' : W'.Stratified) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.initB ⟨0, by omega⟩) = ⊤ :=
  show (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.initB ⟨0, by omega⟩) = ⊤ from by
    simp [foldedWitnessCircuit]

@[simp] theorem foldedWitnessCircuit_trans_initB_succ (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (hn2 : 2 ≤ n) (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified)
    (k : Fin (2 * n - 1)) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.initB ⟨k.1 + 1, by omega⟩) =
      .atom (.inr (.initB ⟨k.1, by omega⟩)) :=
  show (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.initB ⟨k.1 + 1, by omega⟩) =
      .atom (.inr (.initB ⟨k.1, by omega⟩)) from by
    simp [foldedWitnessCircuit]

@[simp] theorem foldedWitnessCircuit_trans_phaseE_zero (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (hn2 : 2 ≤ n) (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n))
    (hStratW' : W'.Stratified) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.phaseE ⟨0, by omega⟩) =
      .and (.atom (.inr (.initB ⟨n, by omega⟩)))
        (.neg (.atom (.inr (.phaseE ⟨n - 2, by omega⟩)))) :=
  show (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.phaseE ⟨0, by omega⟩) =
      .and (.atom (.inr (.initB ⟨n, by omega⟩)))
        (.neg (.atom (.inr (.phaseE ⟨n - 2, by omega⟩)))) from by
    simp [foldedWitnessCircuit]

@[simp] theorem foldedWitnessCircuit_trans_phaseE_succ (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (hn2 : 2 ≤ n) (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified)
    (j : Fin (n - 2)) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.phaseE ⟨j.1 + 1, by omega⟩) =
      .and (.atom (.inr (.phaseE ⟨j.1, by omega⟩)))
        (.neg (.atom (.inr (.phaseE ⟨n - 2, by omega⟩)))) :=
  show (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.phaseE ⟨j.1 + 1, by omega⟩) =
      .and (.atom (.inr (.phaseE ⟨j.1, by omega⟩)))
        (.neg (.atom (.inr (.phaseE ⟨n - 2, by omega⟩)))) from by
    simp [foldedWitnessCircuit]

theorem foldedWitnessCircuit_trans_auxN (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified)
    (l : UnfoldLatch ι κ β n) :
    let C' := unfoldedCircuit (α := α) (β := β) C n hn
    let rankW' := (Circuit.stratified_iff.mp hStratW').choose
    (foldedWitnessCircuit C n hn hn2 W' hStratW').trans (.auxN l) =
      iteForm (.atom (.inr (.initB ⟨2 * n - 1, by omega⟩)))
        (iteForm (.atom (.inr (.phaseE ⟨n - 2, by omega⟩)))
          ((W'.trans l).subst (Sum.elim (fun j => .atom (.inr (.holdJ j)))
            (winMapForm C'.latches n (le_refl n))))
          (.atom (.inr (.auxN l))))
        ((W'.resetSubst rankW' C'.latches l).subst
          (Sum.elim (loadInMapForm C n hn hn2) (winMapForm C'.latches (n - 1) (by omega)))) := by
  rfl

/-! ### Stratification, restricted simulation, and property decomposition -/

/-- The $n$-folded witness circuit preserves stratification. -/
theorem foldedWitnessCircuit_stratified {C : Circuit ι κ} (hStratC : C.Stratified)
    (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    {W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)} (hStratW' : W'.Stratified) :
    (foldedWitnessCircuit C n hn hn2 W' hStratW').Stratified := by
  rw [Circuit.stratified_iff] at hStratC ⊢
  rcases hStratC with ⟨rankC, hRankC⟩
  refine ⟨fun
    | .origL l => rankC l
    | _ => 0, ?_⟩
  intro l hl
  cases l with
  | origL l =>
    have hlC : l ∈ C.latches := by
      simp only [foldedWitnessCircuit_latches, foldedLatches, Finset.mem_union,
        Finset.mem_image] at hl
      rcases hl with ((((((⟨l', hl', heq⟩ | ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩) |
        ⟨_, _, hc⟩) | ⟨_, _, hc⟩) | ⟨_, _, hc⟩)
      · injection heq with h; exact h ▸ hl'
      · cases hc
      · cases hc
      · cases hc
      · cases hc
      · cases hc
      · cases hc
    rcases hRankC l hlC with hself | hlt
    · left
      simp [foldedWitnessCircuit_reset_origL, hself, relabel_atom]
    · right
      intro k hk
      rw [foldedWitnessCircuit_reset_origL] at hk
      rcases mem_vars_relabel.mp hk with ⟨u, hu, heq⟩
      cases u with
      | inl i => cases heq
      | inr k₁ =>
        simp only [Sum.map_inr, Sum.inr.injEq] at heq
        subst heq
        exact hlt k₁ hu
  | shiftIn k i => left; rfl
  | shiftL k l => left; rfl
  | auxN l => left; rfl
  | holdJ j => left; rfl
  | initB k =>
    right
    intro m hm
    rw [foldedWitnessCircuit_reset_initB] at hm
    split_ifs at hm <;> simp at hm
  | phaseE j =>
    right
    intro m hm
    simp at hm

/-- The $n$-folded witness circuit simulates the embedded original circuit
`C.map FoldIn.orig FoldLatch.origL`. -/
theorem foldedWitnessCircuit_restrictedSim (C : Circuit ι κ)
    (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)) (hStratW' : W'.Stratified) :
    RestrictedSim (foldedWitnessCircuit C n hn hn2 W' hStratW')
      (C.map (FoldIn.orig (α := α) (n := n))
        (FoldLatch.origL (ι := ι) (α := α) (β := β) (n := n))) := by
  let Cm := C.map (FoldIn.orig (α := α) (n := n))
    (FoldLatch.origL (ι := ι) (α := α) (β := β) (n := n))
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rcases Finset.mem_image.mp (by simpa [Cm] using (Finset.mem_inter.mp hl).1) with ⟨k, hk, rfl⟩
    have hMap := C.map_reset_eq (fI := FoldIn.orig (α := α) (n := n))
      (fL := FoldLatch.origL (ι := ι) (α := α) (β := β) (n := n)) FoldLatch.origL_injective hk
    rw [hMap, foldedWitnessCircuit_reset_origL]
    exact SemEquiv.refl _
  · intro l hl
    rcases Finset.mem_image.mp (by simpa [Cm] using (Finset.mem_inter.mp hl).1) with ⟨k, hk, rfl⟩
    have hMap := C.map_trans_eq (fI := FoldIn.orig (α := α) (n := n))
      (fL := FoldLatch.origL (ι := ι) (α := α) (β := β) (n := n)) FoldLatch.origL_injective hk
    rw [hMap, foldedWitnessCircuit_trans_origL]
    exact SemEquiv.refl _
  · rw [semImp_iff]
    intro σ hQ
    simp only [foldedWitnessCircuit_prop, foldedProp, eval_listAnd_eq_true_iff, List.mem_cons,
      forall_eq_or_imp] at hQ
    simpa [Cm, Circuit.map_prop] using hQ.1

/-- Structured decomposition of `eval σ (foldedProp C n hn hn2 W') = true` into the nine
conjuncts `q^0, ..., q^8`. -/
structure FoldedPropSat (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n))
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) : Prop where
  /-- `q^0 = P(I^0, L^0)`. -/
  q0 : eval (fStateAt n ⟨0, by omega⟩ σ) C.prop = true
  /-- `q^1 = b^0`. -/
  q1 : σ (.inr (.initB ⟨0, by omega⟩)) = true
  /-- `q^2`: `b^{k+1} → b^k`. -/
  q2 : ∀ k : Fin (2 * n - 1),
    σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = true →
      σ (.inr (.initB ⟨k.1, by omega⟩)) = true
  /-- `q^3`: `b^{k+1} → (L^k ≃ F(I^{k+1}, L^{k+1}))`. -/
  q3 : ∀ k : Fin (2 * n - 1),
    σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = true →
      C.IsStep (fStateAt n ⟨k.1 + 1, by omega⟩ σ) (fStateAt n ⟨k.1, by omega⟩ σ)
  /-- `q^4`: `(¬b^{k+1} ∧ b^k) → R_C(I^k, L^k)`. -/
  q4 : ∀ k : Fin (2 * n - 1),
    σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = false →
      σ (.inr (.initB ⟨k.1, by omega⟩)) = true →
        C.IsResetState (fStateAt n ⟨k.1, by omega⟩ σ)
  /-- `q^5`: fully initialized phase window satisfies `W'.prop`. -/
  q5 : σ (.inr (.initB ⟨2 * n - 1, by omega⟩)) = true →
    ∃ i : Fin n,
      (∀ j : Fin (n - 1), i.1 ≤ j.1 → σ (.inr (.phaseE j)) = false) ∧
      (∀ j : Fin (n - 1), j.1 < i.1 → σ (.inr (.phaseE j)) = true) ∧
      (if i.1 < n - 1 then
        ∀ αIn : UnfoldIn ι α n → Bool,
          eval (Sum.elim αIn
            (winMapVal (unfoldedCircuit (α := α) (β := β) C n hn).latches (i.1 + 1) (by omega) σ))
            W'.prop = true
      else
        (∀ j ∈ (unfoldedCircuit (α := α) (β := β) C n hn).inputs ∩ W'.inputs,
          σ (.inr (.holdJ j)) = eval σ (holdInTargetForm n hn2 j)) ∧
        eval (Sum.elim (fun j => σ (.inr (.holdJ j)))
          (winMapVal (unfoldedCircuit (α := α) (β := β) C n hn).latches n (le_refl n) σ))
          W'.prop = true)
  /-- `q^6`: `e^{j+1} → e^j`. -/
  q6 : ∀ j : Fin (n - 2),
    σ (.inr (.phaseE ⟨j.1 + 1, by omega⟩)) = true →
      σ (.inr (.phaseE ⟨j.1, by omega⟩)) = true
  /-- `q^7`: `e^j → b^{n + 1 + j}`. -/
  q7 : ∀ j : Fin (n - 1),
    σ (.inr (.phaseE j)) = true →
      σ (.inr (.initB ⟨n + 1 + j.1, by omega⟩)) = true
  /-- `q^8`: `(¬b^m ∧ b^{n + 1 + j}) → e^j`. -/
  q8 : ∀ j : Fin (n - 1),
    σ (.inr (.initB ⟨2 * n - 1, by omega⟩)) = false →
      σ (.inr (.initB ⟨n + 1 + j.1, by omega⟩)) = true →
        σ (.inr (.phaseE j)) = true

private theorem bool_imp_eq_true_iff (a b : Bool) :
    (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

/-- Equivalence between `eval σ (foldedProp ...) = true` and `FoldedPropSat`. -/
theorem eval_foldedProp_iff (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    (W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n))
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) :
    eval σ (foldedProp C n hn hn2 W') = true ↔ FoldedPropSat C n hn hn2 W' σ := by
  have hq0_eq : eval σ (relabel (Sum.map FoldIn.orig FoldLatch.origL) C.prop) =
      eval (fStateAt n ⟨0, by omega⟩ σ) C.prop := by
    rw [eval_relabel]
    apply eval_congr
    intro v _
    cases v <;> simp [fInAt, fLAt]
  unfold foldedProp
  dsimp only
  simp only [eval_listAnd_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, hq0_eq, eval_atom, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, eval_imp, eval_bot, Bool.or_false,
    bool_imp_eq_true_iff, eval_and, Bool.and_eq_true, Bool.not_eq_true', eval_finsetAnd_eq_true_iff,
    eval_iffForm, beq_iff_eq, eval_subst, eval_elim_fInAt_fLAt, eval_listOr_eq_true_iff]
  have hHoldFun : (fun v => eval σ (Sum.elim (fun j => .atom (.inr (.holdJ j)))
      (winMapForm (unfoldedCircuit (α := α) (β := β) C n hn).latches n (le_refl n)) v)) =
      Sum.elim (fun j => σ (.inr (.holdJ j)))
        (winMapVal (unfoldedCircuit (α := α) (β := β) C n hn).latches n (le_refl n) σ) := by
    funext v
    cases v with
    | inl j => simp
    | inr l => rfl
  constructor
  · rintro ⟨hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8⟩
    refine ⟨hq0, hq1, hq2, ?_, ?_, ?_, hq6, hq7, ?_⟩
    · intro k hbk
      rw [Circuit.isStep_iff]
      exact hq3 k hbk
    · intro k hbf hbt
      rw [Circuit.isResetState_iff]
      exact hq4 k ⟨hbf, hbt⟩
    · intro hbm
      rcases hq5 hbm with ⟨ψ, ⟨i, rfl⟩, hBody⟩
      simp only [eval_and, Bool.and_eq_true, eval_listAnd_eq_true_iff, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff] at hBody
      rcases hBody with ⟨⟨hMask1, hMask2⟩, hCase⟩
      refine ⟨i, ?_, ?_, ?_⟩
      · intro j hij
        have := hMask1 j
        simpa [hij] using this
      · intro j hji
        have := hMask2 j
        simpa [hji] using this
      · split_ifs at hCase ⊢ with hi
        · exact (eval_forallInputProp_eq_true_iff n W' _ σ).mp hCase
        · simp only [eval_and, Bool.and_eq_true, eval_finsetAnd_eq_true_iff, eval_iffForm,
            eval_atom, beq_iff_eq, eval_subst] at hCase
          exact ⟨hCase.1, by rw [hHoldFun] at hCase; exact hCase.2⟩
    · intro j hbm hbn
      exact hq8 j ⟨hbm, hbn⟩
  · intro h
    refine ⟨h.q0, h.q1, h.q2, ?_, ?_, ?_, h.q6, h.q7, ?_⟩
    · intro k hbk l hl
      exact (h.q3 k hbk).apply hl
    · intro k hbf l hl
      exact (h.q4 k hbf.1 hbf.2).apply hl
    · intro hbm
      rcases h.q5 hbm with ⟨i, hM1, hM2, hBody⟩
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      simp only [eval_and, Bool.and_eq_true, eval_listAnd_eq_true_iff, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro j
        split_ifs with hij
        · simpa using hM1 j hij
        · simp
      · intro j
        split_ifs with hji
        · simpa using hM2 j hji
        · simp
      · split_ifs at hBody ⊢ with hi
        · exact (eval_forallInputProp_eq_true_iff n W' _ σ).mpr hBody
        · simp only [eval_and, Bool.and_eq_true, eval_finsetAnd_eq_true_iff, eval_iffForm,
            eval_atom, beq_iff_eq, eval_subst]
          exact ⟨hBody.1, by rw [hHoldFun]; exact hBody.2⟩
    · intro j hbn
      exact h.q8 j hbn.1 hbn.2

end FoldCircuit

end Papers.arxiv_2405_04297
