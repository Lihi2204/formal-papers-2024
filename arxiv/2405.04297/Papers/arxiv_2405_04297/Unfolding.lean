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

public import Papers.arxiv_2405_04297.RestrictedSimulation
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Periodic Signals, Circuit Forwarding, and $n$-Step Circuit Unfolding

This module formalizes periodic signals (`def:ps`, `main.tex`,
lines 346–362, repaired with the delay offset `+ d`), `d`-step circuit forwarding
(`main.tex:388-389`, `454`), and the repaired `n`-step unfolded circuit (`def:unfold`,
`main.tex:420-435`) of Froleyks, Yu, Biere, and Heljanko, *Certifying Phase Abstraction*
(`arXiv:2405.04297`).

## Main definitions

- `SignalTarget`, `PeriodicSignal`: periodic signals with delay `d` and phase number `n`
- `ForwardIn`, `ForwardLatch`, `forwardedCircuit`, `forwardedCubeLasso`
- `UnfoldIn`, `UnfoldLatch`, `uIn`, `uLatch`, `uLatchedIn`, `uPhaseIn`, `unfoldPhaseState`
- `unfoldedCircuit`: repaired `n`-step unfolded circuit for arbitrary inputs and all `n ≥ 1`

## Main results

- `forwardedCircuit_stratified`, `forwardedCircuit_reset_unrolling`
- `unfoldedCircuit_stratified`
- `unfoldedCircuit_isResetState_iff`, `unfoldedCircuit_isStep_iff`
- `isSafe_iff_unfoldedCircuit_isSafe`: exact safety equivalence between `C` and its unfolding
-/

public section

namespace Papers.arxiv_2405_04297

open Cslib.Logic.PL

/-! ### Periodic signals (`def:ps`) -/

/-- A periodic signal phase value `v^i`: either a Boolean constant (`⊥`/`⊤`) or a latch literal
(`l` or `¬l`). -/
abbrev SignalTarget (κ : Type*) : Type _ := Bool ⊕ Literal κ

/-- Formula representation of a `SignalTarget` inside a circuit over `(ι, κ)`. -/
def SignalTarget.toForm {ι κ : Type*} : SignalTarget κ → Form (ι ⊕ κ)
  | .inl b => constForm b
  | .inr lit => litForm (.inr lit.1, lit.2)

theorem eval_signalTarget_inl {ι κ : Type*} (σ : ι ⊕ κ → Bool) (b : Bool) :
    eval σ ((SignalTarget.toForm (.inl b)) : Form (ι ⊕ κ)) = b := by
  simp [SignalTarget.toForm]

theorem eval_signalTarget_inr {ι κ : Type*} (σ : ι ⊕ κ → Bool) (lit : Literal κ) :
    eval σ ((SignalTarget.toForm (.inr lit)) : Form (ι ⊕ κ)) =
      Literal.eval (σ ∘ Sum.inr) lit := by
  rcases lit with ⟨k, b⟩
  simp [SignalTarget.toForm]

/-- Evaluate a `SignalTarget` directly on a latch valuation `τ : κ → Bool`. -/
def SignalTarget.evalLatch {κ : Type*} (τ : κ → Bool) : SignalTarget κ → Bool
  | .inl b => b
  | .inr lit => Literal.eval τ lit

@[simp] theorem SignalTarget.evalLatch_inl {κ : Type*} (τ : κ → Bool) (b : Bool) :
    SignalTarget.evalLatch τ (.inl b) = b := by rfl

@[simp] theorem SignalTarget.evalLatch_inr {κ : Type*} (τ : κ → Bool) (lit : Literal κ) :
    SignalTarget.evalLatch τ (.inr lit) = Literal.eval τ lit := by rfl

@[simp] theorem eval_signalTarget_toForm {ι κ : Type*} (σ : ι ⊕ κ → Bool) (t : SignalTarget κ) :
    eval σ (t.toForm) = t.evalLatch (σ ∘ Sum.inr) := by
  cases t with
  | inl b => exact eval_signalTarget_inl σ b
  | inr lit => exact eval_signalTarget_inr σ lit

/-- A periodic signal `λ_l = (d, [v^0, ..., v^{n-1}])` for a latch `l ∈ C.latches` with respect to
a cube lasso `lasso` of `C` (`def:ps`, `main.tex:346-362`, repaired with the delay offset `+ d`
on line 361 and allowing `k0 : ℕ` so `d = δ` is included). -/
structure PeriodicSignal {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {C : Circuit ι κ} {δ ω : ℕ} (lasso : CubeLasso C δ ω) (l : κ)
    (d n : ℕ) where
  /-- Positive phase number `n ∈ ℕ⁺`. -/
  hn : 0 < n
  /-- Delay does not exceed the stem length `d ≤ δ`. -/
  hd : d ≤ δ
  /-- Phase pattern `[v^0, ..., v^{n-1}]`. -/
  phases : Fin n → SignalTarget κ
  /-- Every referenced latch literal belongs to `C.latches`. -/
  phases_latches : ∀ i : Fin n, ∀ k b, phases i = .inr (k, b) → k ∈ C.latches
  /-- Stem quotient `k^0` satisfying `k^0 * n + d = δ`. -/
  k0 : ℕ
  /-- Loop quotient `k^1 ∈ ℕ⁺` satisfying `k^1 * n = ω + 1`. -/
  k1 : ℕ
  /-- Positivity `0 < k^1`. -/
  hk1_pos : 0 < k1
  /-- Stem divisibility `k^0 * n + d = δ`. -/
  hδ : k0 * n + d = δ
  /-- Loop divisibility `k^1 * n = ω + 1`. -/
  hω : k1 * n = ω + 1
  /-- Periodicity across all delayed cubes: `c_{d + i + j * n} ⇒ (l ≃ v^i)`. -/
  periodic : ∀ (i : Fin n) (j : Fin (k0 + k1)) (τ : κ → Bool),
    (lasso.cubes ⟨d + i.1 + j.1 * n, by
      have hi := i.2
      have hj := j.2
      have : j.1 * n + n ≤ (k0 + k1) * n := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right n hj
      rw [Nat.add_mul] at this
      omega⟩).Satisfies τ →
    τ l = (phases i).evalLatch τ

/-! ### Circuit forwarding (`main.tex:388-389`, `454`) -/

/-- Input sort for a `d`-forwarded circuit: original input `main i` plus `d` initial-step
inputs `hist t i`. -/
inductive ForwardIn (ι : Type*) (d : ℕ) where
  /-- Main input variable from the original circuit. -/
  | main (i : ι)
  /-- Initial-step input at forwarding step `t < d`. -/
  | hist (t : Fin d) (i : ι)
  deriving DecidableEq

/-- Latch sort for a `d`-forwarded circuit: original latch `main l` plus `d` initial-history
latches `hist t l`. -/
inductive ForwardLatch (κ : Type*) (d : ℕ) where
  /-- Main latch variable from the original circuit (at time `d`). -/
  | main (l : κ)
  /-- Initial-history latch at forwarding step `t < d`. -/
  | hist (t : Fin d) (l : κ)
  deriving DecidableEq

/-- `ForwardLatch.main` is injective. -/
theorem ForwardLatch.main_injective {κ : Type*} {d : ℕ} :
    Function.Injective (ForwardLatch.main (κ := κ) (d := d)) := by
  intro a b h
  injection h

/-- `d`-step forwarded circuit (`main.tex:388-389`, `454`): its reset states on the main latches
`ForwardLatch.main '' C.latches` are precisely the states reachable in `C` after `d` transition
steps, while its transition relation and property on main inputs/latches coincide with `C`. -/
def forwardedCircuit {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (C : Circuit ι κ) (d : ℕ) : Circuit (ForwardIn ι d) (ForwardLatch κ d) where
  inputs := C.inputs.image ForwardIn.main ∪
    (Finset.univ ×ˢ C.inputs).image (fun p => ForwardIn.hist p.1 p.2)
  latches := C.latches.image ForwardLatch.main ∪
    (Finset.univ ×ˢ C.latches).image (fun p => ForwardLatch.hist p.1 p.2)
  reset
    | .main l =>
      if hd : d = 0 then
        relabel (Sum.map ForwardIn.main ForwardLatch.main) (C.reset l)
      else
        let prev : Fin d := ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero hd) zero_lt_one⟩
        relabel (Sum.map (ForwardIn.hist prev) (ForwardLatch.hist prev)) (C.trans l)
    | .hist t l =>
      if ht : t.1 = 0 then
        relabel (Sum.map (ForwardIn.hist t) (ForwardLatch.hist t)) (C.reset l)
      else
        let prev : Fin d := ⟨t.1 - 1, by omega⟩
        relabel (Sum.map (ForwardIn.hist prev) (ForwardLatch.hist prev)) (C.trans l)
  trans
    | .main l => relabel (Sum.map ForwardIn.main ForwardLatch.main) (C.trans l)
    | .hist t l => .atom (.inr (.hist t l))
  prop := relabel (Sum.map ForwardIn.main ForwardLatch.main) C.prop
  reset_vars l hl v hv := by
    cases l with
    | main l =>
      have hlC : l ∈ C.latches := by
        simp only [Finset.mem_union, Finset.mem_image] at hl
        rcases hl with ⟨l', hl', heq⟩ | ⟨_, _, hc⟩
        · injection heq with h; exact h ▸ hl'
        · cases hc
      dsimp only at hv
      split_ifs at hv with hd
      · rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
        have huC := C.reset_vars l hlC u hu
        cases u with
        | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ huC)
        | inr k => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ huC)
      · rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
        have huC := C.trans_vars l hlC u hu
        cases u with
        | inl i =>
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(_, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
        | inr k =>
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(_, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
    | hist t l =>
      have hlC : l ∈ C.latches := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
          true_and] at hl
        rcases hl with ⟨_, _, hc⟩ | ⟨⟨t', l'⟩, hl', heq⟩
        · cases hc
        · injection heq with _ h; exact h ▸ hl'
      dsimp only at hv
      split_ifs at hv with ht
      · rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
        have huC := C.reset_vars l hlC u hu
        cases u with
        | inl i =>
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(_, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
        | inr k =>
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(_, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
      · rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
        have huC := C.trans_vars l hlC u hu
        cases u with
        | inl i =>
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(_, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
        | inr k =>
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(_, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
  trans_vars l hl v hv := by
    cases l with
    | main l =>
      have hlC : l ∈ C.latches := by
        simp only [Finset.mem_union, Finset.mem_image] at hl
        rcases hl with ⟨l', hl', heq⟩ | ⟨_, _, hc⟩
        · injection heq with h; exact h ▸ hl'
        · cases hc
      rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
      have huC := C.trans_vars l hlC u hu
      cases u with
      | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ huC)
      | inr k => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ huC)
    | hist t l =>
      simp only [vars_atom, Finset.mem_singleton] at hv
      subst hv
      exact hl
  prop_vars v hv := by
    rcases mem_vars_relabel.mp hv with ⟨u, hu, rfl⟩
    have huC := C.prop_vars u hu
    cases u with
    | inl i => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ huC)
    | inr k => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ huC)

/-- Inputs of `forwardedCircuit`. -/
@[simp] theorem forwardedCircuit_inputs {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (C : Circuit ι κ) (d : ℕ) :
    (forwardedCircuit C d).inputs =
      C.inputs.image ForwardIn.main ∪
        (Finset.univ ×ˢ C.inputs).image (fun p => ForwardIn.hist p.1 p.2) := by rfl

/-- Latches of `forwardedCircuit`. -/
@[simp] theorem forwardedCircuit_latches {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (C : Circuit ι κ) (d : ℕ) :
    (forwardedCircuit C d).latches =
      C.latches.image ForwardLatch.main ∪
        (Finset.univ ×ˢ C.latches).image (fun p => ForwardLatch.hist p.1 p.2) := by rfl

/-- Property of `forwardedCircuit`. -/
@[simp] theorem forwardedCircuit_prop {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (C : Circuit ι κ) (d : ℕ) :
    (forwardedCircuit C d).prop =
      relabel (Sum.map ForwardIn.main ForwardLatch.main) C.prop := by rfl

/-- Main-latch transition formula of `forwardedCircuit`. -/
theorem forwardedCircuit_trans_main {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (C : Circuit ι κ) (d : ℕ) (l : κ) :
    (forwardedCircuit C d).trans (.main l) =
      relabel (Sum.map ForwardIn.main ForwardLatch.main) (C.trans l) := by rfl

/-- Main-latch reset formula of `forwardedCircuit` when `d = 0`. -/
theorem forwardedCircuit_reset_main_zero {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (C : Circuit ι κ) (l : κ) :
    (forwardedCircuit C 0).reset (.main l) =
      relabel (Sum.map ForwardIn.main ForwardLatch.main) (C.reset l) :=
  show (forwardedCircuit C 0).reset (.main l) =
      relabel (Sum.map ForwardIn.main ForwardLatch.main) (C.reset l) from by
    simp [forwardedCircuit]

/-- Main-latch reset formula of `forwardedCircuit` when `d ≠ 0`. -/
theorem forwardedCircuit_reset_main_pos {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (C : Circuit ι κ) (d : ℕ) (hd : d ≠ 0) (l : κ) :
    (forwardedCircuit C d).reset (.main l) =
      relabel (Sum.map (ForwardIn.hist ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero hd) zero_lt_one⟩)
        (ForwardLatch.hist ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero hd) zero_lt_one⟩))
        (C.trans l) :=
  show (forwardedCircuit C d).reset (.main l) =
      relabel (Sum.map (ForwardIn.hist ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero hd) zero_lt_one⟩)
        (ForwardLatch.hist ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero hd) zero_lt_one⟩))
        (C.trans l) from by
    simp [forwardedCircuit, hd]

/-- History-latch reset formula of `forwardedCircuit` at `t = 0`. -/
theorem forwardedCircuit_reset_hist_zero {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (C : Circuit ι κ) (d : ℕ) (t : Fin d) (ht : t.1 = 0) (l : κ) :
    (forwardedCircuit C d).reset (.hist t l) =
      relabel (Sum.map (ForwardIn.hist t) (ForwardLatch.hist t)) (C.reset l) :=
  show (forwardedCircuit C d).reset (.hist t l) =
      relabel (Sum.map (ForwardIn.hist t) (ForwardLatch.hist t)) (C.reset l) from by
    simp [forwardedCircuit, ht]

/-- History-latch transition formula of `forwardedCircuit`. -/
theorem forwardedCircuit_trans_hist {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (C : Circuit ι κ) (d : ℕ) (t : Fin d) (l : κ) :
    (forwardedCircuit C d).trans (.hist t l) = .atom (.inr (.hist t l)) := by rfl

/-- Helper arithmetic lemma: `(a - 1) * M + r < a * M` whenever `0 < a` and `r < M`. -/
private theorem sub_one_mul_add_lt {a M r : ℕ} (ha : 0 < a) (hr : r < M) :
    (a - 1) * M + r < a * M := by
  have h1 : (a - 1) * M + M = a * M := by
    calc
      (a - 1) * M + M = (a - 1 + 1) * M := by rw [Nat.add_mul, Nat.one_mul]
      _ = a * M := by rw [Nat.sub_add_cancel ha]
  omega

/-- Forwarding preserves stratification. -/
theorem forwardedCircuit_stratified {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {C : Circuit ι κ} (hStrat : C.Stratified) (d : ℕ) :
    (forwardedCircuit C d).Stratified := by
  rw [Circuit.stratified_iff] at hStrat ⊢
  rcases hStrat with ⟨rank, hRank⟩
  let M : ℕ := C.latches.sup rank + 1
  refine ⟨fun
    | .main l => d * M + rank l
    | .hist t l => t.1 * M + rank l, ?_⟩
  intro l hl
  cases l with
  | main l =>
    have hlC : l ∈ C.latches := by
      simp only [forwardedCircuit, Finset.mem_union, Finset.mem_image] at hl
      rcases hl with ⟨l', hl', heq⟩ | ⟨_, _, hc⟩
      · injection heq with h; exact h ▸ hl'
      · cases hc
    dsimp only [forwardedCircuit]
    split_ifs with hd
    · rcases hRank l hlC with hself | hlt
      · left; rw [hself, relabel_atom]; rfl
      · right
        intro k hk
        rcases mem_vars_relabel.mp hk with ⟨u, hu, heq⟩
        cases u with
        | inl i => cases heq
        | inr k₁ =>
          simp only [Sum.map_inr, Sum.inr.injEq] at heq
          subst heq
          dsimp only
          have := hlt k₁ hu
          omega
    · right
      intro k hk
      rcases mem_vars_relabel.mp hk with ⟨u, hu, heq⟩
      cases u with
      | inl i => cases heq
      | inr k₁ =>
        simp only [Sum.map_inr, Sum.inr.injEq] at heq
        subst heq
        dsimp only
        have hkC : k₁ ∈ C.latches := C.trans_vars l hlC (.inr k₁) hu
        have hle : rank k₁ < M := Nat.lt_succ_of_le (Finset.le_sup (f := rank) hkC)
        have := sub_one_mul_add_lt (Nat.pos_of_ne_zero hd) hle
        omega
  | hist t l =>
    have hlC : l ∈ C.latches := by
      simp only [forwardedCircuit, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and] at hl
      rcases hl with ⟨_, _, hc⟩ | ⟨⟨t', l'⟩, hl', heq⟩
      · cases hc
      · injection heq with _ h; exact h ▸ hl'
    dsimp only [forwardedCircuit]
    split_ifs with ht
    · rcases hRank l hlC with hself | hlt
      · left; rw [hself, relabel_atom]; rfl
      · right
        intro k hk
        rcases mem_vars_relabel.mp hk with ⟨u, hu, heq⟩
        cases u with
        | inl i => cases heq
        | inr k₁ =>
          simp only [Sum.map_inr, Sum.inr.injEq] at heq
          subst heq
          dsimp only
          have := hlt k₁ hu
          omega
    · right
      intro k hk
      rcases mem_vars_relabel.mp hk with ⟨u, hu, heq⟩
      cases u with
      | inl i => cases heq
      | inr k₁ =>
        simp only [Sum.map_inr, Sum.inr.injEq] at heq
        subst heq
        dsimp only
        have hkC : k₁ ∈ C.latches := C.trans_vars l hlC (.inr k₁) hu
        have hle : rank k₁ < M := Nat.lt_succ_of_le (Finset.le_sup (f := rank) hkC)
        have := sub_one_mul_add_lt (Nat.pos_of_ne_zero ht) hle
        omega

/-- Every reset state of `forwardedCircuit C d` yields a `d`-step unrolling of `C` from a reset
state ending at the main latches `ForwardLatch.main`. -/
theorem forwardedCircuit_reset_unrolling {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {C : Circuit ι κ} {d : ℕ} {σ : ForwardIn ι d ⊕ ForwardLatch κ d → Bool}
    (hR : (forwardedCircuit C d).IsResetState σ) :
    ∃ s : Fin (d + 1) → (ι ⊕ κ → Bool),
      C.IsResetState (s 0) ∧
      C.Unrolling d s ∧
      (∀ l ∈ C.latches, s (Fin.last d) (.inr l) = σ (.inr (.main l))) := by
  let s : Fin (d + 1) → (ι ⊕ κ → Bool) := fun j =>
    if hj : j.1 < d then
      σ ∘ Sum.map (ForwardIn.hist ⟨j.1, hj⟩) (ForwardLatch.hist ⟨j.1, hj⟩)
    else
      σ ∘ Sum.map ForwardIn.main ForwardLatch.main
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [Circuit.isResetState_iff]
    intro l hl
    by_cases hd : d = 0
    · subst hd
      have h0 := hR.apply (l := .main l) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
      simpa [s, forwardedCircuit, eval_relabel] using h0
    · have hpos : 0 < d := Nat.pos_of_ne_zero hd
      have h0 := hR.apply (l := .hist ⟨0, hpos⟩ l)
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(⟨0, hpos⟩, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩))
      simpa [s, hpos, forwardedCircuit, eval_relabel] using h0
  · rw [Circuit.unrolling_iff]
    intro j
    rw [Circuit.isStep_iff]
    intro l hl
    have hjlt : j.1 < d := j.2
    by_cases hsucc : j.1 + 1 < d
    · have h1 := hR.apply (l := .hist ⟨j.1 + 1, hsucc⟩ l)
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(⟨j.1 + 1, hsucc⟩, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩))
      simpa [s, hjlt, hsucc, forwardedCircuit, eval_relabel] using h1
    · have hjlast : j.1 = d - 1 := by omega
      have hdne : d ≠ 0 := by omega
      have h1 := hR.apply (l := .main l) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
      have heq : (⟨j.1, hjlt⟩ : Fin d) =
          ⟨d - 1, Nat.sub_lt (Nat.pos_of_ne_zero hdne) zero_lt_one⟩ := Fin.ext hjlast
      simpa [s, hjlt, hsucc, hdne, heq, forwardedCircuit, eval_relabel] using h1
  · intro l _
    simp [s]

/-- Shifting a cube lasso `lasso` of `C` forward by `d ≤ δ` steps yields a cube lasso of
`forwardedCircuit C d` with stem length `δ - d` and loop length `ω`. -/
def forwardedCubeLasso {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {C : Circuit ι κ} {δ ω d : ℕ} (lasso : CubeLasso C δ ω) (hd : d ≤ δ) :
    CubeLasso (forwardedCircuit C d) (δ - d) ω where
  cubes i := (lasso.cubes ⟨d + i.1, by omega⟩).map ForwardLatch.main ForwardLatch.main_injective
  cubes_latches i lit hlit := by
    rw [Cube.lits_map] at hlit
    rcases Finset.mem_image.mp hlit with ⟨lit₀, hlit₀, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (lasso.cubes_latches _ lit₀ hlit₀))
  init σ hR := by
    rw [Cube.satisfies_map_iff]
    obtain ⟨s, hR0, hU, hEnd⟩ := forwardedCircuit_reset_unrolling hR
    have hSat := lasso.satisfies_of_unrolling (k := d) (by omega) hR0 hU
    rw [Cube.satisfies_iff] at hSat ⊢
    intro lit hlit
    have hlC : lit.1 ∈ C.latches := lasso.cubes_latches ⟨d, by omega⟩ lit hlit
    have h1 := hSat lit hlit
    simp only [Literal.eval_eq_true_iff, Function.comp_apply] at h1 ⊢
    rw [← hEnd lit.1 hlC]
    exact h1
  step i σ σ' hSat hStep := by
    rw [Cube.satisfies_map_iff] at hSat ⊢
    have hStepC : C.IsStep (σ ∘ Sum.map ForwardIn.main ForwardLatch.main)
        (σ' ∘ Sum.map ForwardIn.main ForwardLatch.main) := by
      rw [Circuit.isStep_iff]
      intro l hl
      have := hStep.apply (l := .main l) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
      simpa [forwardedCircuit, eval_relabel] using this
    have h := lasso.step ⟨d + i.1, by omega⟩
      (σ ∘ Sum.map ForwardIn.main ForwardLatch.main)
      (σ' ∘ Sum.map ForwardIn.main ForwardLatch.main)
      (by simpa [Function.comp_def] using hSat) hStepC
    simpa [Function.comp_def, Nat.add_assoc] using h
  loopBack σ σ' hSat hStep := by
    rw [Cube.satisfies_map_iff] at hSat ⊢
    have hStepC : C.IsStep (σ ∘ Sum.map ForwardIn.main ForwardLatch.main)
        (σ' ∘ Sum.map ForwardIn.main ForwardLatch.main) := by
      rw [Circuit.isStep_iff]
      intro l hl
      have := hStep.apply (l := .main l) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
      simpa [forwardedCircuit, eval_relabel] using this
    have hSat' : (lasso.cubes (Fin.last (δ + ω))).Satisfies
        ((σ ∘ Sum.map ForwardIn.main ForwardLatch.main) ∘ Sum.inr) := by
      have : (⟨d + (δ - d + ω), by omega⟩ : Fin (δ + ω + 1)) = Fin.last (δ + ω) :=
        Fin.ext (by dsimp only [Fin.val_last]; omega)
      rw [← this]
      simpa [Function.comp_def] using hSat
    have h := lasso.loopBack
      (σ ∘ Sum.map ForwardIn.main ForwardLatch.main)
      (σ' ∘ Sum.map ForwardIn.main ForwardLatch.main) hSat' hStepC
    have hδ : (⟨d + (δ - d), by omega⟩ : Fin (δ + ω + 1)) = ⟨δ, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hδ]
    simpa [Function.comp_def] using h

/-- `forwardedCubeLasso` cube lookup. -/
@[simp] theorem forwardedCubeLasso_cubes {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {C : Circuit ι κ} {δ ω d : ℕ} (lasso : CubeLasso C δ ω) (hd : d ≤ δ)
    (i : Fin (δ - d + ω + 1)) :
    (forwardedCubeLasso lasso hd).cubes i =
      (lasso.cubes ⟨d + i.1, by omega⟩).map ForwardLatch.main ForwardLatch.main_injective := by rfl

/-- Exact safety characterization for `d`-step forwarding: `C` is safe iff `C` satisfies bounded
model checking up to depth `d - 1` and `forwardedCircuit C d` is safe. -/
theorem isSafe_iff_bmc_and_forwardedCircuit_isSafe {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (C : Circuit ι κ) (d : ℕ) :
    C.IsSafe ↔
      (∀ k < d, ∀ s : Fin (k + 1) → (ι ⊕ κ → Bool),
        C.IsResetState (s 0) → C.Unrolling k s → eval (s (Fin.last k)) C.prop = true) ∧
      (forwardedCircuit C d).IsSafe := by
  constructor
  · intro hSafe
    refine ⟨fun k _ s hR hU => hSafe.apply hR hU, ?_⟩
    rw [Circuit.isSafe_iff]
    intro k sf hRf hUf
    obtain ⟨s0, hR0, hU0, hEnd0⟩ := forwardedCircuit_reset_unrolling hRf
    let s : Fin (d + k + 1) → (ι ⊕ κ → Bool) := fun j =>
      if hj : j.1 < d then s0 ⟨j.1, by omega⟩
      else sf ⟨j.1 - d, by omega⟩ ∘ Sum.map ForwardIn.main ForwardLatch.main
    have hRs : C.IsResetState (s 0) := by
      by_cases hd : d = 0
      · subst hd
        rw [Circuit.isResetState_iff]
        intro l hl
        have h0 := hRf.apply (l := .main l)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
        simpa [s, forwardedCircuit, eval_relabel] using h0
      · have hpos : 0 < d := Nat.pos_of_ne_zero hd
        simpa [s, hpos] using hR0
    have hUs : C.Unrolling (d + k) s := by
      rw [Circuit.unrolling_iff]
      intro j
      by_cases hj : j.1 + 1 < d
      · have hjlt : j.1 < d := by omega
        simpa [s, hj, hjlt] using hU0.step ⟨j.1, hjlt⟩
      · by_cases hjlt : j.1 < d
        · have hjlast : j.1 = d - 1 := by omega
          have hstep := hU0.step ⟨j.1, hjlt⟩
          rw [Circuit.isStep_iff]
          intro l hl
          have h1 := hstep.apply hl
          have hlast : (⟨j.1, hjlt⟩ : Fin d).succ = Fin.last d :=
            Fin.ext (by dsimp only [Fin.val_succ, Fin.val_last]; omega)
          have hsub : j.1 + 1 - d = 0 := by omega
          rw [hlast, hEnd0 l hl] at h1
          simpa [s, hjlt, hj, hsub] using h1
        · have hge : d ≤ j.1 := by omega
          have hstep := hUf.step ⟨j.1 - d, by omega⟩
          rw [Circuit.isStep_iff]
          intro l hl
          have h1 := hstep.apply (l := .main l)
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
          have hsub : j.1 + 1 - d = j.1 - d + 1 := by omega
          simpa [s, hjlt, hj, hsub, forwardedCircuit, eval_relabel] using h1
    have hLast := hSafe.apply hRs hUs
    have hNotLt : ¬ (d + k < d) := by omega
    simpa [s, hNotLt, forwardedCircuit, eval_relabel, Fin.last] using hLast
  · rintro ⟨hBmc, hSafeF⟩
    rw [Circuit.isSafe_iff]
    intro k s hR hU
    by_cases hk : k < d
    · exact hBmc k hk s hR hU
    · let sf : Fin (k - d + 1) → (ForwardIn ι d ⊕ ForwardLatch κ d → Bool) := fun j v =>
        match v with
        | .inl (.main i) => s ⟨d + j.1, by omega⟩ (.inl i)
        | .inl (.hist t i) => s ⟨t.1, by omega⟩ (.inl i)
        | .inr (.main l) => s ⟨d + j.1, by omega⟩ (.inr l)
        | .inr (.hist t l) => s ⟨t.1, by omega⟩ (.inr l)
      have hsf_main : ∀ j : Fin (k - d + 1),
          sf j ∘ Sum.map ForwardIn.main ForwardLatch.main = s ⟨d + j.1, by omega⟩ := by
        intro j; funext v; cases v <;> rfl
      have hsf_hist : ∀ (j : Fin (k - d + 1)) (t : Fin d),
          sf j ∘ Sum.map (ForwardIn.hist t) (ForwardLatch.hist t) = s ⟨t.1, by omega⟩ := by
        intro j t; funext v; cases v <;> rfl
      have hRf : (forwardedCircuit C d).IsResetState (sf 0) := by
        rw [Circuit.isResetState_iff]
        intro l hl
        cases l with
        | main l =>
          have hlC : l ∈ C.latches := by
            simp only [forwardedCircuit_latches, Finset.mem_union, Finset.mem_image] at hl
            rcases hl with ⟨l', hl', heq⟩ | ⟨_, _, hc⟩
            · injection heq with h; exact h ▸ hl'
            · cases hc
          dsimp only [forwardedCircuit]
          split_ifs with hd
          · subst hd
            rw [eval_relabel, hsf_main 0]
            simpa [sf] using hR.apply hlC
          · rw [eval_relabel, hsf_hist 0]
            have hst := (hU.step ⟨d - 1, by omega⟩).apply hlC
            have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (Nat.pos_of_ne_zero hd)
            simpa [sf, hd1] using hst
        | hist t l =>
          have hlC : l ∈ C.latches := by
            simp only [forwardedCircuit_latches, Finset.mem_union, Finset.mem_image,
              Finset.mem_product, Finset.mem_univ, true_and] at hl
            rcases hl with ⟨_, _, hc⟩ | ⟨⟨t', l'⟩, hl', heq⟩
            · cases hc
            · injection heq with _ h; exact h ▸ hl'
          dsimp only [forwardedCircuit]
          split_ifs with ht
          · rw [eval_relabel, hsf_hist 0]
            have ht0 : (⟨t.1, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext ht
            simpa [sf, ht0] using hR.apply hlC
          · rw [eval_relabel, hsf_hist 0]
            have hst := (hU.step ⟨t.1 - 1, by omega⟩).apply hlC
            have ht1 : t.1 - 1 + 1 = t.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero ht)
            simpa [sf, ht1] using hst
      have hUf : (forwardedCircuit C d).Unrolling (k - d) sf := by
        rw [Circuit.unrolling_iff]
        intro j
        rw [Circuit.isStep_iff]
        intro l hl
        cases l with
        | main l =>
          have hlC : l ∈ C.latches := by
            simp only [forwardedCircuit_latches, Finset.mem_union, Finset.mem_image] at hl
            rcases hl with ⟨l', hl', heq⟩ | ⟨_, _, hc⟩
            · injection heq with h; exact h ▸ hl'
            · cases hc
          have hst := (hU.step ⟨d + j.1, by omega⟩).apply hlC
          simp only [forwardedCircuit, eval_relabel, hsf_main]
          simpa [sf, Nat.add_assoc] using hst
        | hist t l =>
          simp [sf, forwardedCircuit]
      have hProp := hSafeF.apply hRf hUf
      have hdk : d + (k - d) = k := Nat.add_sub_of_le (by omega)
      have hEq : (⟨d + (Fin.last (k - d)).1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
        Fin.ext (by dsimp only [Fin.val_last]; exact hdk)
      simp only [forwardedCircuit, eval_relabel, hsf_main, hEq] at hProp
      exact hProp

/-! ### Unfolded circuit (`def:unfold`, repaired for all inputs and all `n ≥ 1`) -/

/-- Ambient input sort for an `n`-unfolded circuit, with extra inputs `α` available to witness
circuits. Phase `p < n - 1` supplies next-block input `I_{(k+1)n + p}`, and phase `n - 1`
supplies current-block final input `I_{kn + n - 1}`. -/
inductive UnfoldIn (ι α : Type*) (n : ℕ) where
  /-- Phase-`p` primary input copy. -/
  | phase (p : Fin n) (i : ι)
  /-- Extra input available to witness circuits. -/
  | extra (a : α)
  deriving DecidableEq

/-- Ambient latch sort for an `n`-unfolded circuit: `n` phase copies of `κ`, `n - 1` latched
intermediate inputs `K^0, ..., K^{n-2}`, and extra latches `β` available to witness circuits. -/
inductive UnfoldLatch (ι κ β : Type*) (n : ℕ) where
  /-- Phase-`p` latch copy `L^p_l`. -/
  | phase (p : Fin n) (l : κ)
  /-- Latched intermediate input `K^p_i` (`p < n - 1`). -/
  | histIn (p : Fin (n - 1)) (i : ι)
  /-- Extra latch available to witness circuits. -/
  | extra (b : β)
  deriving DecidableEq

section Unfold

section UnfoldAtoms

variable {ι κ α β : Type*}

/-- Atom for phase-`p` input `I^p_{in, x}` in the unfolded circuit. -/
def uIn (n : ℕ) (p : Fin n) (x : ι) : Form (UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n) :=
  .atom (.inl (.phase p x))

/-- Atom for phase-`p` latch copy `L^p_l` in the unfolded circuit. -/
def uLatch (n : ℕ) (p : Fin n) (l : κ) : Form (UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n) :=
  .atom (.inr (.phase p l))

/-- Atom for phase-`p` latched input `K^p_x` (`p < n - 1`) in the unfolded circuit. -/
def uLatchedIn (n : ℕ) (p : Fin (n - 1)) (x : ι) :
    Form (UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n) :=
  .atom (.inr (.histIn p x))

@[simp] theorem eval_uIn (n : ℕ) (p : Fin n) (x : ι)
    (σ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool) :
    eval σ (uIn n p x) = σ (.inl (.phase p x)) := by
  simp [uIn]

@[simp] theorem eval_uLatch (n : ℕ) (p : Fin n) (l : κ)
    (σ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool) :
    eval σ (uLatch n p l) = σ (.inr (.phase p l)) := by
  simp [uLatch]

@[simp] theorem eval_uLatchedIn (n : ℕ) (p : Fin (n - 1)) (x : ι)
    (σ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool) :
    eval σ (uLatchedIn n p x) = σ (.inr (.histIn p x)) := by
  simp [uLatchedIn]

/-- Current-block phase-`p` input variable in the unfolded circuit: latched input `K^p_x` for
`p < n - 1`, and primary input `I^{n-1}_{in, x}` for `p = n - 1`. -/
def uPhaseIn (n : ℕ) (hn : 0 < n) (p : Fin n) (x : ι) :
    Form (UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n) :=
  if hp : p.1 < n - 1 then
    uLatchedIn n ⟨p.1, hp⟩ x
  else
    uIn n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ x

@[simp] theorem uPhaseIn_of_lt (n : ℕ) (hn : 0 < n) (p : Fin n) (hp : p.1 < n - 1) (x : ι) :
    uPhaseIn (κ := κ) (α := α) (β := β) n hn p x = uLatchedIn n ⟨p.1, hp⟩ x := by
  simp [uPhaseIn, hp]

@[simp] theorem uPhaseIn_of_not_lt (n : ℕ) (hn : 0 < n) (p : Fin n) (hp : ¬ p.1 < n - 1) (x : ι) :
    uPhaseIn (κ := κ) (α := α) (β := β) n hn p x =
      uIn n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ x := by
  simp [uPhaseIn, hp]

theorem uIn_eq_atom (n : ℕ) (p : Fin n) (x : ι) :
    uIn (κ := κ) (α := α) (β := β) n p x = .atom (.inl (.phase p x)) := by rfl

theorem uLatch_eq_atom (n : ℕ) (p : Fin n) (l : κ) :
    uLatch (ι := ι) (α := α) (β := β) n p l = .atom (.inr (.phase p l)) := by rfl

/-- Extract the phase-`p` state of `C` represented by an unfolded state `σ`. -/
def unfoldPhaseState (n : ℕ) (hn : 0 < n) (p : Fin n)
    (σ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool) : ι ⊕ κ → Bool
  | .inl i => eval σ (uPhaseIn n hn p i)
  | .inr l => σ (.inr (.phase p l))

@[simp] theorem unfoldPhaseState_inl (n : ℕ) (hn : 0 < n) (p : Fin n)
    (σ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool) (i : ι) :
    unfoldPhaseState n hn p σ (.inl i) = eval σ (uPhaseIn n hn p i) := by rfl

@[simp] theorem unfoldPhaseState_inr (n : ℕ) (hn : 0 < n) (p : Fin n)
    (σ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool) (l : κ) :
    unfoldPhaseState n hn p σ (.inr l) = σ (.inr (.phase p l)) := by rfl

end UnfoldAtoms

variable {ι κ α β : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

/-- Iterated `p + 1`-step transition formula computing the next-block phase-`p` latch value
`L^p_{next}` from `(I^{n-1}_{in}, L^{n-1})` and `(I^0_{in}, ..., I^{p-1}_{in})`. -/
def unfoldStepForm (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) :
    (p : ℕ) → p < n → κ → Form (UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n)
  | 0, _, l =>
    (C.trans l).subst (Sum.elim (uIn n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
      (uLatch n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
  | p + 1, hp, l =>
    (C.trans l).subst (Sum.elim (uIn n ⟨p, by omega⟩)
      (fun k => unfoldStepForm C n hn p (by omega) k))

/-- Variables of `unfoldStepForm` lie in the unfolded circuit's inputs and latches. -/
private theorem vars_unfoldStepForm (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) :
    ∀ (p : ℕ) (hp : p < n) (l : κ), l ∈ C.latches →
      ∀ v ∈ vars (unfoldStepForm (α := α) (β := β) C n hn p hp l),
        match v with
        | .inl i => i ∈ (Finset.univ ×ˢ C.inputs).image (fun p => UnfoldIn.phase p.1 p.2)
        | .inr k =>
          k ∈ (Finset.univ ×ˢ C.latches).image (fun p => UnfoldLatch.phase p.1 p.2) ∪
            (Finset.univ ×ˢ C.inputs).image (fun p => UnfoldLatch.histIn p.1 p.2)
  | 0, hp, l, hl, v, hv => by
    simp only [unfoldStepForm, mem_vars_subst] at hv
    rcases hv with ⟨u, hu, hvu⟩
    have huC := C.trans_vars l hl u hu
    cases u with
    | inl i =>
      simp only [Sum.elim_inl, uIn, vars_atom, Finset.mem_singleton] at hvu
      subst hvu
      exact Finset.mem_image.mpr
        ⟨(_, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩
    | inr k =>
      simp only [Sum.elim_inr, uLatch, vars_atom, Finset.mem_singleton] at hvu
      subst hvu
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(_, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
  | p + 1, hp, l, hl, v, hv => by
    simp only [unfoldStepForm, mem_vars_subst] at hv
    rcases hv with ⟨u, hu, hvu⟩
    have huC := C.trans_vars l hl u hu
    cases u with
    | inl i =>
      simp only [Sum.elim_inl, uIn, vars_atom, Finset.mem_singleton] at hvu
      subst hvu
      exact Finset.mem_image.mpr
        ⟨(_, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩
    | inr k =>
      simp only [Sum.elim_inr] at hvu
      exact vars_unfoldStepForm C n hn p (by omega) k huC v hvu

/-- Repaired `n`-step unfolded circuit (`def:unfold`, `main.tex:420-435`) over ambient extra
variable sorts `(α, β)`. For `n = 1` it is canonically isomorphic to `C`; for `n ≥ 2` it latches
the `n - 1` intermediate inputs `K^0, ..., K^{n-2}` and composes `C.trans` `n` times so that
every `n`-step trace of `C` corresponds bijectively to a trace of `unfoldedCircuit C n hn`. -/
def unfoldedCircuit (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) :
    Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n) where
  inputs := (Finset.univ ×ˢ C.inputs).image (fun p => UnfoldIn.phase p.1 p.2)
  latches := (Finset.univ ×ˢ C.latches).image (fun p => UnfoldLatch.phase p.1 p.2) ∪
    (Finset.univ ×ˢ C.inputs).image (fun p => UnfoldLatch.histIn p.1 p.2)
  reset
    | .phase p l =>
      if hp : p.1 = 0 then
        (C.reset l).subst (Sum.elim (uPhaseIn n hn ⟨0, hn⟩) (uLatch n ⟨0, hn⟩))
      else
        (C.trans l).subst (Sum.elim (uLatchedIn n ⟨p.1 - 1, by omega⟩)
          (uLatch n ⟨p.1 - 1, by omega⟩))
    | .histIn p x => uLatchedIn n p x
    | .extra _ => ⊥
  trans
    | .phase p l => unfoldStepForm C n hn p.1 p.2 l
    | .histIn p x => uIn n ⟨p.1, by omega⟩ x
    | .extra _ => ⊥
  prop := listAnd ((List.finRange n).map fun p =>
    C.prop.subst (Sum.elim (uPhaseIn n hn p) (uLatch n p)))
  reset_vars l hl v hv := by
    cases l with
    | phase p l =>
      have hlC : l ∈ C.latches := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
          true_and] at hl
        rcases hl with ⟨⟨p', l'⟩, hl', heq⟩ | ⟨_, _, hc⟩
        · injection heq with _ h; exact h ▸ hl'
        · cases hc
      dsimp only at hv
      split_ifs at hv with hp
      · rcases mem_vars_subst.mp hv with ⟨u, hu, hvu⟩
        have huC := C.reset_vars l hlC u hu
        cases u with
        | inl i =>
          simp only [Sum.elim_inl, uPhaseIn] at hvu
          split_ifs at hvu with hlt
          · simp only [uLatchedIn, vars_atom, Finset.mem_singleton] at hvu
            subst hvu
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(_, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
          · simp only [uIn, vars_atom, Finset.mem_singleton] at hvu
            subst hvu
            exact Finset.mem_image.mpr
              ⟨(_, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩
        | inr k =>
          simp only [Sum.elim_inr, uLatch, vars_atom, Finset.mem_singleton] at hvu
          subst hvu
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(_, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
      · rcases mem_vars_subst.mp hv with ⟨u, hu, hvu⟩
        have huC := C.trans_vars l hlC u hu
        cases u with
        | inl i =>
          simp only [Sum.elim_inl, uLatchedIn, vars_atom, Finset.mem_singleton] at hvu
          subst hvu
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(_, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
        | inr k =>
          simp only [Sum.elim_inr, uLatch, vars_atom, Finset.mem_singleton] at hvu
          subst hvu
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨(_, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
    | histIn p x =>
      simp only [uLatchedIn, vars_atom, Finset.mem_singleton] at hv
      subst hv
      exact hl
    | extra b =>
      simp only [Finset.mem_union, Finset.mem_image] at hl
      rcases hl with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
  trans_vars l hl v hv := by
    cases l with
    | phase p l =>
      have hlC : l ∈ C.latches := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
          true_and] at hl
        rcases hl with ⟨⟨p', l'⟩, hl', heq⟩ | ⟨_, _, hc⟩
        · injection heq with _ h; exact h ▸ hl'
        · cases hc
      have hsub := vars_unfoldStepForm (α := α) (β := β) C n hn p.1 p.2 l hlC v hv
      cases v <;> exact hsub
    | histIn p x =>
      have hxC : x ∈ C.inputs := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
          true_and] at hl
        rcases hl with ⟨_, _, hc⟩ | ⟨⟨p', x'⟩, hx', heq⟩
        · cases hc
        · injection heq with _ h; exact h ▸ hx'
      simp only [uIn, vars_atom, Finset.mem_singleton] at hv
      subst hv
      exact Finset.mem_image.mpr
        ⟨(_, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, hxC⟩, rfl⟩
    | extra b =>
      simp only [Finset.mem_union, Finset.mem_image] at hl
      rcases hl with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc
  prop_vars v hv := by
    rcases mem_vars_listAnd.mp hv with ⟨φ, hφ, hvf⟩
    rcases List.mem_map.mp hφ with ⟨p, _, rfl⟩
    rcases mem_vars_subst.mp hvf with ⟨u, hu, hvu⟩
    have huC := C.prop_vars u hu
    cases u with
    | inl i =>
      simp only [Sum.elim_inl, uPhaseIn] at hvu
      split_ifs at hvu with hlt
      · simp only [uLatchedIn, vars_atom, Finset.mem_singleton] at hvu
        subst hvu
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(_, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)
      · simp only [uIn, vars_atom, Finset.mem_singleton] at hvu
        subst hvu
        exact Finset.mem_image.mpr
          ⟨(_, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩
    | inr k =>
      simp only [Sum.elim_inr, uLatch, vars_atom, Finset.mem_singleton] at hvu
      subst hvu
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(_, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, huC⟩, rfl⟩)

/-- Inputs of `unfoldedCircuit`. -/
@[simp] theorem unfoldedCircuit_inputs (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) :
    (unfoldedCircuit (α := α) (β := β) C n hn).inputs =
      (Finset.univ ×ˢ C.inputs).image (fun p => UnfoldIn.phase p.1 p.2) := by rfl

/-- Latches of `unfoldedCircuit`. -/
@[simp] theorem unfoldedCircuit_latches (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) :
    (unfoldedCircuit (α := α) (β := β) C n hn).latches =
      (Finset.univ ×ˢ C.latches).image (fun p => UnfoldLatch.phase p.1 p.2) ∪
        (Finset.univ ×ˢ C.inputs).image (fun p => UnfoldLatch.histIn p.1 p.2) := by rfl

/-- Reset formula at phase `0` of `unfoldedCircuit`. -/
theorem unfoldedCircuit_reset_phase_zero (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (l : κ) :
    (unfoldedCircuit (α := α) (β := β) C n hn).reset (.phase ⟨0, hn⟩ l) =
      (C.reset l).subst (Sum.elim (uPhaseIn n hn ⟨0, hn⟩) (uLatch n ⟨0, hn⟩)) := by
  simp [unfoldedCircuit]

/-- Reset formula at a positive phase `p` (`p.1 ≠ 0`) of `unfoldedCircuit`. -/
theorem unfoldedCircuit_reset_phase_pos (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (p : Fin n) (hp : p.1 ≠ 0) (l : κ) :
    (unfoldedCircuit (α := α) (β := β) C n hn).reset (.phase p l) =
      (C.trans l).subst (Sum.elim (uLatchedIn n ⟨p.1 - 1, by omega⟩)
        (uLatch n ⟨p.1 - 1, by omega⟩)) := by
  simp [unfoldedCircuit, hp]

/-- Transition formula at phase `0` of `unfoldedCircuit`. -/
theorem unfoldedCircuit_trans_phase_zero (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (l : κ) :
    (unfoldedCircuit (α := α) (β := β) C n hn).trans (.phase ⟨0, hn⟩ l) =
      (C.trans l).subst (Sum.elim (uIn n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
        (uLatch n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) := by
  simp [unfoldedCircuit, unfoldStepForm]

/-- Transition formula at any phase `p` of `unfoldedCircuit`. -/
theorem unfoldedCircuit_trans_phase (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (p : Fin n) (l : κ) :
    (unfoldedCircuit (α := α) (β := β) C n hn).trans (.phase p l) =
      unfoldStepForm C n hn p.1 p.2 l := by
  rfl

omit [DecidableEq α] [DecidableEq β] in
/-- Unfolding equation for `unfoldStepForm` at `0`. -/
theorem unfoldStepForm_zero (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) (l : κ) :
    unfoldStepForm (α := α) (β := β) C n hn 0 hn l =
      (C.trans l).subst (Sum.elim (uIn n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
        (uLatch n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) := by
  rfl

omit [DecidableEq α] [DecidableEq β] in
/-- Unfolding equation for `unfoldStepForm` at `p + 1`. -/
theorem unfoldStepForm_succ (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (p : ℕ) (hp : p + 1 < n) (l : κ) :
    unfoldStepForm (α := α) (β := β) C n hn (p + 1) hp l =
      (C.trans l).subst (Sum.elim (uIn n ⟨p, by omega⟩)
        (fun k => unfoldStepForm C n hn p (by omega) k)) := by
  rfl

/-- Syntactic property formula of `unfoldedCircuit`. -/
theorem unfoldedCircuit_prop (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) :
    (unfoldedCircuit (α := α) (β := β) C n hn).prop =
      listAnd ((List.finRange n).map fun p =>
        C.prop.subst (Sum.elim (uPhaseIn n hn p) (uLatch n p))) := by
  rfl

/-- Reset formula for a latched input `histIn p x` of `unfoldedCircuit`. -/
theorem unfoldedCircuit_reset_histIn (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (p : Fin (n - 1)) (x : ι) :
    (unfoldedCircuit (α := α) (β := β) C n hn).reset (.histIn p x) = uLatchedIn n p x := by
  rfl

/-- Transition formula for a latched input `histIn p x` of `unfoldedCircuit`. -/
theorem unfoldedCircuit_trans_histIn (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (p : Fin (n - 1)) (x : ι) :
    (unfoldedCircuit (α := α) (β := β) C n hn).trans (.histIn p x) =
      uIn n ⟨p.1, by omega⟩ x := by
  rfl

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β] in
/-- Atom representation of `uLatchedIn`. -/
theorem uLatchedIn_eq_atom (n : ℕ) (p : Fin (n - 1)) (x : ι) :
    uLatchedIn (κ := κ) (α := α) (β := β) n p x = .atom (.inr (.histIn p x)) := by rfl

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β] in
/-- Helper equating `Sum.elim (uPhaseIn n hn p) (uLatch n p)` under `eval σ` to
`unfoldPhaseState n hn p σ`. -/
private theorem eval_elim_uPhaseIn_uLatch (n : ℕ) (hn : 0 < n) (p : Fin n)
    (σ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool) :
    (fun v => eval σ (Sum.elim (uPhaseIn n hn p) (uLatch n p) v)) =
      unfoldPhaseState n hn p σ := by
  funext v
  cases v with
  | inl i => rfl
  | inr k => simp

/-- Evaluation characterization of the unfolded circuit's safety property. -/
theorem eval_unfoldedCircuit_prop_iff (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (σ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool) :
    eval σ (unfoldedCircuit (α := α) (β := β) C n hn).prop = true ↔
      ∀ p : Fin n, eval (unfoldPhaseState n hn p σ) C.prop = true := by
  simp only [unfoldedCircuit, eval_listAnd_eq_true_iff, List.mem_map, List.mem_finRange,
    true_and]
  constructor
  · intro h p
    have hp := h _ ⟨p, rfl⟩
    rw [eval_subst, eval_elim_uPhaseIn_uLatch] at hp
    exact hp
  · rintro h _ ⟨p, rfl⟩
    rw [eval_subst, eval_elim_uPhaseIn_uLatch]
    exact h p

/-- Helper extracting `l ∈ C.latches` from membership of `UnfoldLatch.phase p l` in
`(unfoldedCircuit C n hn).latches`. -/
private theorem mem_latches_of_phase_mem {C : Circuit ι κ} {n : ℕ} {hn : 0 < n} {p : Fin n}
    {l : κ} (hl : UnfoldLatch.phase p l ∈ (unfoldedCircuit (α := α) (β := β) C n hn).latches) :
    l ∈ C.latches := by
  simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    Finset.mem_univ, true_and] at hl
  rcases hl with ⟨⟨_, l'⟩, hl', heq⟩ | ⟨_, _, hc⟩
  · injection heq with _ h; exact h ▸ hl'
  · cases hc

/-- Unfolding preserves stratification. -/
theorem unfoldedCircuit_stratified {C : Circuit ι κ} (hStrat : C.Stratified)
    (n : ℕ) (hn : 0 < n) :
    (unfoldedCircuit (α := α) (β := β) C n hn).Stratified := by
  rw [Circuit.stratified_iff] at hStrat ⊢
  rcases hStrat with ⟨rank, hRank⟩
  let M : ℕ := C.latches.sup rank + 1
  refine ⟨fun
    | .phase p l => 1 + p.1 * M + rank l
    | .histIn _ _ => 0
    | .extra _ => 0, ?_⟩
  intro l hl
  cases l with
  | phase p l =>
    have hlC : l ∈ C.latches := mem_latches_of_phase_mem hl
    dsimp only [unfoldedCircuit]
    split_ifs with hp
    · rcases hRank l hlC with hself | hlt
      · left
        have hp0 : p = ⟨0, hn⟩ := Fin.ext hp
        subst hp0
        rw [hself]
        rfl
      · right
        intro k hk
        rcases mem_vars_subst.mp hk with ⟨u, hu, hvu⟩
        cases u with
        | inl i =>
          simp only [Sum.elim_inl, uPhaseIn] at hvu
          split_ifs at hvu with hlt'
          · simp only [uLatchedIn, vars_atom, Finset.mem_singleton, Sum.inr.injEq] at hvu
            subst hvu
            dsimp only
            omega
          · simp only [uIn, vars_atom, Finset.mem_singleton] at hvu
            cases hvu
        | inr k₁ =>
          simp only [Sum.elim_inr, uLatch, vars_atom, Finset.mem_singleton, Sum.inr.injEq] at hvu
          subst hvu
          dsimp only
          have := hlt k₁ hu
          omega
    · right
      intro k hk
      rcases mem_vars_subst.mp hk with ⟨u, hu, hvu⟩
      cases u with
      | inl i =>
        simp only [Sum.elim_inl, uLatchedIn, vars_atom, Finset.mem_singleton, Sum.inr.injEq] at hvu
        subst hvu
        dsimp only
        omega
      | inr k₁ =>
        simp only [Sum.elim_inr, uLatch, vars_atom, Finset.mem_singleton, Sum.inr.injEq] at hvu
        subst hvu
        dsimp only
        have hkC : k₁ ∈ C.latches := C.trans_vars l hlC (.inr k₁) hu
        have hle : rank k₁ < M := Nat.lt_succ_of_le (Finset.le_sup (f := rank) hkC)
        have := sub_one_mul_add_lt (Nat.pos_of_ne_zero hp) hle
        omega
  | histIn p x =>
    left
    rfl
  | extra b =>
    simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image] at hl
    rcases hl with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc

/-- Reset states of `unfoldedCircuit C n hn` satisfy `C.IsResetState` at phase `0` and
`C.IsStep` between consecutive phases `p` and `p + 1`. -/
theorem unfoldedCircuit_isResetState_iff (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (σ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool) :
    (unfoldedCircuit (α := α) (β := β) C n hn).IsResetState σ ↔
      C.IsResetState (unfoldPhaseState n hn ⟨0, hn⟩ σ) ∧
      ∀ p : Fin (n - 1),
        C.IsStep (unfoldPhaseState n hn ⟨p.1, by omega⟩ σ)
          (unfoldPhaseState n hn ⟨p.1 + 1, by omega⟩ σ) := by
  constructor
  · intro hR
    refine ⟨?_, ?_⟩
    · rw [Circuit.isResetState_iff]
      intro l hl
      have h0 := hR.apply (l := .phase ⟨0, hn⟩ l)
        (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(⟨0, hn⟩, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩))
      simp only [unfoldedCircuit, ↓reduceDIte, eval_subst, eval_elim_uPhaseIn_uLatch] at h0
      exact h0
    · intro p
      rw [Circuit.isStep_iff]
      intro l hl
      have hp1 : p.1 + 1 ≠ 0 := Nat.succ_ne_zero _
      have hstep := hR.apply (l := .phase ⟨p.1 + 1, by omega⟩ l)
        (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(⟨p.1 + 1, by omega⟩, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩))
      simp only [unfoldedCircuit, hp1, ↓reduceDIte, eval_subst] at hstep
      have hsub : p.1 + 1 - 1 = p.1 := Nat.add_sub_cancel _ _
      have hfun : (fun v => eval σ (Sum.elim (uLatchedIn n ⟨p.1 + 1 - 1, by omega⟩)
          (uLatch n ⟨p.1 + 1 - 1, by omega⟩) v)) = unfoldPhaseState n hn ⟨p.1, by omega⟩ σ := by
        funext v
        cases v with
        | inl i => simp [uPhaseIn, p.2, hsub]
        | inr k => simp [hsub]
      rw [hfun] at hstep
      exact hstep
  · rintro ⟨hR0, hSteps⟩
    rw [Circuit.isResetState_iff]
    intro l hl
    cases l with
    | phase p l =>
      have hlC : l ∈ C.latches := mem_latches_of_phase_mem hl
      dsimp only [unfoldedCircuit]
      split_ifs with hp
      · have hp0 : p = ⟨0, hn⟩ := Fin.ext hp
        subst hp0
        rw [eval_subst, eval_elim_uPhaseIn_uLatch]
        exact hR0.apply hlC
      · rw [eval_subst]
        have hpm : p.1 - 1 < n - 1 := by omega
        have hfun : (fun v => eval σ (Sum.elim (uLatchedIn n ⟨p.1 - 1, hpm⟩)
            (uLatch n ⟨p.1 - 1, by omega⟩) v)) =
            unfoldPhaseState n hn ⟨p.1 - 1, by omega⟩ σ := by
          funext v
          cases v with
          | inl i => simp [uPhaseIn, hpm]
          | inr k => simp
        rw [hfun]
        have hst := (hSteps ⟨p.1 - 1, hpm⟩).apply hlC
        have hpeq : (⟨p.1 - 1 + 1, by omega⟩ : Fin n) = p :=
          Fin.ext (by dsimp only; omega)
        rw [hpeq] at hst
        exact hst
    | histIn p x =>
      simp [unfoldedCircuit]
    | extra b =>
      simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image] at hl
      rcases hl with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc

/-- One-step transition of `unfoldedCircuit C n hn` corresponds exactly to matching the latched
inputs `K^p` of `σ'` with `I^p_{in}` of `σ`, stepping from phase `n - 1` of `σ` to phase `0` of
`σ'`, and stepping from phase `p` to phase `p + 1` inside `σ'`. -/
theorem unfoldedCircuit_isStep_iff (C : Circuit ι κ) (n : ℕ) (hn : 0 < n)
    (σ σ' : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool) :
    (unfoldedCircuit (α := α) (β := β) C n hn).IsStep σ σ' ↔
      (∀ (p : Fin (n - 1)) (x : ι), x ∈ C.inputs →
        σ' (.inr (.histIn p x)) = σ (.inl (.phase ⟨p.1, by omega⟩ x))) ∧
      C.IsStep (unfoldPhaseState n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ σ)
        (unfoldPhaseState n hn ⟨0, hn⟩ σ') ∧
      ∀ p : Fin (n - 1),
        C.IsStep (unfoldPhaseState n hn ⟨p.1, by omega⟩ σ')
          (unfoldPhaseState n hn ⟨p.1 + 1, by omega⟩ σ') := by
  have hEvalStep : ∀ (p : ℕ) (hp : p < n),
      (∀ (q : Fin (n - 1)) (x : ι), x ∈ C.inputs →
        σ' (.inr (.histIn q x)) = σ (.inl (.phase ⟨q.1, by omega⟩ x))) →
      (∀ (q : ℕ) (hq : q < p) (l : κ), l ∈ C.latches →
        σ' (.inr (.phase ⟨q, by omega⟩ l)) =
          eval σ (unfoldStepForm (α := α) (β := β) C n hn q (by omega) l)) →
      ∀ l ∈ C.latches,
        eval σ (unfoldStepForm (α := α) (β := β) C n hn p hp l) =
          if hp0 : p = 0 then
            eval (unfoldPhaseState n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ σ) (C.trans l)
          else
            eval (unfoldPhaseState n hn ⟨p - 1, by omega⟩ σ') (C.trans l) := by
    intro p hp hIn hPrev l hl
    cases p with
    | zero =>
      simp only [↓reduceDIte, unfoldStepForm, eval_subst]
      apply eval_congr
      intro u _
      cases u with
      | inl i => simp [uPhaseIn]
      | inr k => simp
    | succ p =>
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, unfoldStepForm, eval_subst]
      apply eval_congr
      intro u hu
      have huC := C.trans_vars l hl u hu
      cases u with
      | inl i =>
        have hpm : p < n - 1 := by omega
        simp only [Sum.elim_inl, eval_uIn, unfoldPhaseState_inl, uPhaseIn, hpm, ↓reduceDIte,
          eval_uLatchedIn]
        exact (hIn ⟨p, hpm⟩ i huC).symm
      | inr k =>
        simp only [Sum.elim_inr, unfoldPhaseState_inr]
        exact (hPrev p (Nat.lt_succ_self p) k huC).symm
  constructor
  · intro hStep
    have hIn : ∀ (p : Fin (n - 1)) (x : ι), x ∈ C.inputs →
        σ' (.inr (.histIn p x)) = σ (.inl (.phase ⟨p.1, by omega⟩ x)) := by
      intro p x hx
      have h := hStep.apply (l := .histIn p x)
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(p, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩))
      simpa [unfoldedCircuit] using h
    have hL : ∀ (q : ℕ) (hq : q < n) (l : κ), l ∈ C.latches →
        σ' (.inr (.phase ⟨q, hq⟩ l)) =
          eval σ (unfoldStepForm (α := α) (β := β) C n hn q hq l) := by
      intro q hq l hl
      have h := hStep.apply (l := .phase ⟨q, hq⟩ l)
        (Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(⟨q, hq⟩, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩))
      simpa [unfoldedCircuit] using h
    refine ⟨hIn, ?_, ?_⟩
    · rw [Circuit.isStep_iff]
      intro l hl
      have h0 := hEvalStep 0 hn hIn (fun _ hq => absurd hq (Nat.not_lt_zero _)) l hl
      simp only [↓reduceDIte] at h0
      rw [← h0]
      exact hL 0 hn l hl
    · intro p
      rw [Circuit.isStep_iff]
      intro l hl
      have h1 := hEvalStep (p.1 + 1) (by omega) hIn
        (fun q _ k hk => hL q (by omega) k hk) l hl
      simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] at h1
      rw [← h1]
      exact hL (p.1 + 1) (by omega) l hl
  · rintro ⟨hIn, hStep0, hSteps⟩
    have hL : ∀ (q : ℕ) (hq : q < n) (l : κ), l ∈ C.latches →
        σ' (.inr (.phase ⟨q, hq⟩ l)) =
          eval σ (unfoldStepForm (α := α) (β := β) C n hn q hq l) := by
      intro q
      induction q using Nat.strongRecOn with
      | ind q ih =>
        intro hq l hl
        have hq' := hEvalStep q hq hIn (fun r hr k hk => ih r hr (by omega) k hk) l hl
        rw [hq']
        cases q with
        | zero =>
          simp only [↓reduceDIte]
          exact hStep0.apply hl
        | succ q =>
          simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
          exact (hSteps ⟨q, by omega⟩).apply hl
    rw [Circuit.isStep_iff]
    intro l hl
    cases l with
    | phase p l =>
      have hlC : l ∈ C.latches := mem_latches_of_phase_mem hl
      exact hL p.1 p.2 l hlC
    | histIn p x =>
      have hxC : x ∈ C.inputs := by
        simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and] at hl
        rcases hl with ⟨_, _, hc⟩ | ⟨⟨p', x'⟩, hx', heq⟩
        · cases hc
        · injection heq with _ h; exact h ▸ hx'
      simpa [unfoldedCircuit] using hIn p x hxC
    | extra b =>
      simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image] at hl
      rcases hl with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc

/-- Exact safety equivalence between `C` and its `n`-step unfolding `unfoldedCircuit C n hn`. -/
theorem isSafe_iff_unfoldedCircuit_isSafe (C : Circuit ι κ) (n : ℕ) (hn : 0 < n) :
    C.IsSafe ↔ (unfoldedCircuit (α := α) (β := β) C n hn).IsSafe := by
  constructor
  · intro hSafe
    rw [Circuit.isSafe_iff]
    intro k s hR hU
    rw [eval_unfoldedCircuit_prop_iff]
    intro p
    let t : ℕ := k * n + p.1
    let seq : Fin (t + 1) → (ι ⊕ κ → Bool) := fun j =>
      unfoldPhaseState n hn ⟨j.1 % n, Nat.mod_lt _ hn⟩ (s ⟨j.1 / n, by
        have hj : j.1 ≤ k * n + p.1 := Nat.le_of_lt_succ j.2
        have hlt : j.1 < n * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n k]
          omega
        exact Nat.div_lt_of_lt_mul hlt⟩)
    have hSeqReset : C.IsResetState (seq 0) := by
      have := (unfoldedCircuit_isResetState_iff C n hn (s 0)).mp hR
      simpa [seq] using this.1
    have hSeqUnroll : C.Unrolling t seq := by
      rw [Circuit.unrolling_iff]
      intro j
      have hdiv_lt : j.1 / n < k + 1 := by
        have hlt : j.1 < n * (k + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm n k]
          omega
        exact Nat.div_lt_of_lt_mul hlt
      by_cases hmod : j.1 % n < n - 1
      · have hmod' : j.1 % n + 1 < n := by omega
        have hq : (j.1 + 1) / n = j.1 / n := by
          have := Nat.div_add_mod j.1 n
          have h1 : j.1 + 1 = n * (j.1 / n) + (j.1 % n + 1) := by omega
          rw [h1, Nat.mul_add_div hn, Nat.div_eq_of_lt hmod', Nat.add_zero]
        have hr : (j.1 + 1) % n = j.1 % n + 1 := by
          have := Nat.div_add_mod j.1 n
          have h1 : j.1 + 1 = n * (j.1 / n) + (j.1 % n + 1) := by omega
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod']
        have hBlockStepsAll : ∀ (b : Fin (k + 1)),
            C.IsStep (unfoldPhaseState n hn ⟨j.1 % n, by omega⟩ (s b))
              (unfoldPhaseState n hn ⟨j.1 % n + 1, by omega⟩ (s b)) := by
          intro b
          rcases b with ⟨bv, hbv⟩
          cases bv with
          | zero =>
            exact ((unfoldedCircuit_isResetState_iff C n hn (s 0)).mp hR).2 ⟨j.1 % n, hmod⟩
          | succ q =>
            have hqlt : q < k := by omega
            exact ((unfoldedCircuit_isStep_iff C n hn
              (s ⟨q, by omega⟩) (s ⟨q + 1, by omega⟩)).mp (hU.step ⟨q, hqlt⟩)).2.2
              ⟨j.1 % n, hmod⟩
        have hs1 : seq j.castSucc =
            unfoldPhaseState n hn ⟨j.1 % n, by omega⟩ (s ⟨j.1 / n, hdiv_lt⟩) := rfl
        have hs2 : seq j.succ =
            unfoldPhaseState n hn ⟨j.1 % n + 1, by omega⟩ (s ⟨j.1 / n, hdiv_lt⟩) := by
          dsimp only [seq, Fin.val_succ]
          congr 1
          · exact Fin.ext hr
          · exact congrArg s (Fin.ext hq)
        rw [hs1, hs2]
        exact hBlockStepsAll ⟨j.1 / n, hdiv_lt⟩
      · have hrm : j.1 % n = n - 1 := by
          have := Nat.mod_lt j.1 hn
          omega
        have hq : (j.1 + 1) / n = j.1 / n + 1 := by
          have := Nat.div_add_mod j.1 n
          have h1 : j.1 + 1 = (j.1 / n + 1) * n := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (j.1 / n) n]
            omega
          rw [h1, Nat.mul_div_cancel _ hn]
        have hr : (j.1 + 1) % n = 0 := by
          have := Nat.div_add_mod j.1 n
          have h1 : j.1 + 1 = (j.1 / n + 1) * n := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (j.1 / n) n]
            omega
          rw [h1, Nat.mul_mod_left]
        have hqlt : j.1 / n < k := by
          have hdm := Nat.div_add_mod j.1 n
          have hcomm : n * (j.1 / n) = (j.1 / n) * n := Nat.mul_comm _ _
          have hlt : j.1 < k * n + p.1 := j.2
          have : (j.1 / n) * n + n ≤ k * n + p.1 := by omega
          by_contra hge
          have hk : k ≤ j.1 / n := by omega
          have hmul : k * n ≤ (j.1 / n) * n := Nat.mul_le_mul_right n hk
          omega
        have hCross := ((unfoldedCircuit_isStep_iff C n hn
          (s ⟨j.1 / n, by omega⟩) (s ⟨j.1 / n + 1, by omega⟩)).mp
          (hU.step ⟨j.1 / n, hqlt⟩)).2.1
        have hs1 : seq j.castSucc =
            unfoldPhaseState n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
              (s ⟨j.1 / n, by omega⟩) := by
          dsimp only [seq, Fin.val_castSucc]
          congr 1
          exact Fin.ext hrm
        have hs2 : seq j.succ =
            unfoldPhaseState n hn ⟨0, hn⟩ (s ⟨j.1 / n + 1, by omega⟩) := by
          dsimp only [seq, Fin.val_succ]
          congr 1
          · exact Fin.ext hr
          · exact congrArg s (Fin.ext hq)
        rw [hs1, hs2]
        exact hCross
    have hLast := hSafe.apply hSeqReset hSeqUnroll
    have hq_last : t / n = k := by
      dsimp only [t]
      rw [Nat.mul_comm k n, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2, Nat.add_zero]
    have hr_last : t % n = p.1 := by
      dsimp only [t]
      rw [Nat.mul_comm k n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2]
    have hEqLast : seq (Fin.last t) = unfoldPhaseState n hn p (s (Fin.last k)) := by
      dsimp only [seq, Fin.val_last]
      congr 1
      · exact Fin.ext hr_last
      · exact congrArg s (Fin.ext hq_last)
    rwa [hEqLast] at hLast
  · intro hSafeU
    rw [Circuit.isSafe_iff]
    intro k s hR hU
    let blocks : ℕ := k / n
    let ext : ℕ → (ι ⊕ κ → Bool) := fun t =>
      Nat.rec (s 0) (fun m prev =>
        if hm : m + 1 ≤ k then s ⟨m + 1, Nat.lt_succ_of_le hm⟩
        else fun
          | .inl _ => false
          | .inr l => eval prev (C.trans l)) t
    have hExt_le : ∀ t (ht : t ≤ k), ext t = s ⟨t, Nat.lt_succ_of_le ht⟩ := by
      intro t
      cases t with
      | zero => intro _; rfl
      | succ t => intro ht; simp [ext, ht]
    have hExt_step : ∀ t, C.IsStep (ext t) (ext (t + 1)) := by
      intro t
      by_cases ht : t + 1 ≤ k
      · rw [hExt_le t (by omega), hExt_le (t + 1) ht]
        exact hU.step ⟨t, ht⟩
      · rw [Circuit.isStep_iff]
        intro l _
        simp [ext, ht]
    let su : Fin (blocks + 1) → (UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool) := fun b v =>
      match v with
      | .inl (.phase p i) =>
        if p.1 < n - 1 then ext ((b.1 + 1) * n + p.1) (.inl i)
        else ext (b.1 * n + (n - 1)) (.inl i)
      | .inl (.extra _) => false
      | .inr (.phase p l) => ext (b.1 * n + p.1) (.inr l)
      | .inr (.histIn p i) => ext (b.1 * n + p.1) (.inl i)
      | .inr (.extra _) => false
    have hPhase : ∀ (b : Fin (blocks + 1)) (p : Fin n),
        unfoldPhaseState n hn p (su b) = ext (b.1 * n + p.1) := by
      intro b p
      funext v
      cases v with
      | inl i =>
        simp only [unfoldPhaseState_inl, uPhaseIn]
        split_ifs with hlt
        · simp [su]
        · have hp : p.1 = n - 1 := by omega
          simp [su, hp]
      | inr l => rfl
    have hSuR : (unfoldedCircuit (α := α) (β := β) C n hn).IsResetState (su 0) := by
      rw [unfoldedCircuit_isResetState_iff]
      refine ⟨?_, ?_⟩
      · rw [hPhase 0 ⟨0, hn⟩]
        simpa [ext] using hR
      · intro p
        rw [hPhase 0 ⟨p.1, by omega⟩, hPhase 0 ⟨p.1 + 1, by omega⟩]
        simpa using hExt_step p.1
    have hSuU : (unfoldedCircuit (α := α) (β := β) C n hn).Unrolling blocks su := by
      rw [Circuit.unrolling_iff]
      intro b
      rw [unfoldedCircuit_isStep_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro p x _
        simp [su, p.2]
      · rw [hPhase b.castSucc ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, hPhase b.succ ⟨0, hn⟩]
        have hidx : b.1 * n + (n - 1) + 1 = (b.1 + 1) * n := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        simpa [Fin.val_castSucc, Fin.val_succ, ← hidx] using hExt_step (b.1 * n + (n - 1))
      · intro p
        rw [hPhase b.succ ⟨p.1, by omega⟩, hPhase b.succ ⟨p.1 + 1, by omega⟩]
        simpa [Nat.add_assoc] using hExt_step ((b.1 + 1) * n + p.1)
    have hPropU := (eval_unfoldedCircuit_prop_iff C n hn (su (Fin.last blocks))).mp
      (hSafeU.apply hSuR hSuU) ⟨k % n, Nat.mod_lt k hn⟩
    rw [hPhase (Fin.last blocks) ⟨k % n, Nat.mod_lt k hn⟩] at hPropU
    have hdivmod : (Fin.last blocks).1 * n + k % n = k := by
      simp only [Fin.val_last, blocks]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod k n
    rw [hdivmod, hExt_le k (le_refl k)] at hPropU
    exact hPropU

end Unfold

end Papers.arxiv_2405_04297
