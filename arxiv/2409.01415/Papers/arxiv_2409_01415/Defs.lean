module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Mui, "Coalescence Probabilities of
   Cycle Products", arXiv:2409.01415, https://arxiv.org/abs/2409.01415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import Mathlib.Data.Rat.Defs
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Core Definitions for Coalescence Probabilities of Cycle Products

This module defines the combinatorial objects introduced in Sections 1--3 of Holden Mui,
*Coalescence Probabilities of Cycle Products* (`arXiv:2409.01415`):

- `stdCycle`: the canonical decreasing $n$-cycle $\tau = (n \dots 2\, 1)$ on `Fin n`.
- `CoalescenceEvent` and `coalescenceProb`: the event that $1, 2, \dots, k$ lie in the same cycle
  of $\sigma_1 \sigma_2$ and its exact probability over uniform random $n$-cycles
  $(\sigma_1, \sigma_2)$.
- `ColoredCycle`: an $r$-colored $n$-cycle $(\sigma, c)$ in which $\sigma$ is a single cycle,
  every color in `Fin r` appears, and every cycle of $\sigma \tau$ is monochromatic.
- `ColoredCycleSubset`: a $t$-colored $k$-subset of an $r$-colored $n$-cycle.
- `SeqColoredCycle`: an $(s_1, \dots, s_r)$-colored $n$-cycle with prescribed color multiplicities.
- `ColoredStrip` and `ColoredStripSubset`: monotone surjective colorings of `Fin n` by `Fin r`
  and their $k$-element subsets spanning $t$ colors.

## Main declarations

- `Papers.arxiv_2409_01415.stdCycle`, `Papers.arxiv_2409_01415.orbitCount_stdCycle`:
  standard decreasing $n$-cycle $\tau = (n \dots 2\, 1)$ and its single-orbit certificate.
- `Papers.arxiv_2409_01415.CoalescenceEvent`, `Papers.arxiv_2409_01415.coalescenceProb`:
  coalescence predicate and exact probability for products of two random $n$-cycles.
- `Papers.arxiv_2409_01415.ColoredCycle`, `Papers.arxiv_2409_01415.ColoredCycleSubset`,
  `Papers.arxiv_2409_01415.SeqColoredCycle`: colored cycles, colored subsets, and prescribed-count
  colored cycles.
- `Papers.arxiv_2409_01415.ColoredStrip`, `Papers.arxiv_2409_01415.ColoredStripSubset`:
  colored strips and colored subsets of strips.
- `Papers.arxiv_2409_01415.exists_coloredCycleSubset_fig2`: non-vacuity witness from the
  paper's 6-colored 16-cycle and 3-colored 5-subset example.

## Source correspondence

- `main.tex`:
  - `\label{theorem:coalescence}`: `CoalescenceEvent`, `coalescenceProb`.
  - `\label{section:setup}`: `stdCycle`, `ColoredCycle`, `ColoredCycleSubset`.
  - `\label{section:bijection}`: `SeqColoredCycle`, `ColoredStrip`, `ColoredStripSubset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_01415

open Equiv Equiv.Perm Finset

section StandardCycle

/-- Taking the inverse of a permutation preserves its orbit count. -/
theorem orbitCount_inv {α : Type*} (σ : Equiv.Perm α) :
    TauCeti.orbitCount σ⁻¹ = TauCeti.orbitCount σ := by
  simp only [TauCeti.orbitCount_def]
  refine Nat.card_congr (Quotient.congr (Equiv.refl α) fun x y ↦ ?_)
  exact Equiv.Perm.sameCycle_inv

/-- The canonical decreasing $n$-cycle $\tau = (n \dots 2\, 1)$ on `Fin n`, sending `i` to
`i - 1 mod n` for `n ≥ 1` and `1` for `n = 0`. -/
def stdCycle (n : ℕ) : Equiv.Perm (Fin n) :=
  (finRotate n).symm

/-- Definitional expansion of `stdCycle`. -/
theorem stdCycle_def (n : ℕ) : stdCycle n = (finRotate n).symm :=
  rfl

/-- For every `n ≥ 1`, `stdCycle n` is a single cycle (`TauCeti.orbitCount (stdCycle n) = 1`). -/
@[simp, grind =]
theorem orbitCount_stdCycle {n : ℕ} (hn : 1 ≤ n) : TauCeti.orbitCount (stdCycle n) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [stdCycle_def, ← Perm.inv_def, orbitCount_inv, TauCeti.orbitCount_finRotate]
  simp

/-- Forward action of `stdCycle (m + 1)` on `Fin (m + 1)`. -/
theorem stdCycle_succ_apply (m : ℕ) (i : Fin (m + 1)) :
    stdCycle (m + 1) i = i - 1 := by
  rw [stdCycle_def, finRotate_symm_apply]

/-- Inverse action of `stdCycle (m + 1)` on `Fin (m + 1)`. -/
theorem stdCycle_succ_symm_apply (m : ℕ) (i : Fin (m + 1)) :
    (stdCycle (m + 1)).symm i = i + 1 := by
  rw [stdCycle_def, Equiv.symm_symm, finRotate_apply]

end StandardCycle

section CoalescenceEvent

/-- The event that the first `k` elements `{0, ..., k - 1}` of `Fin n` all lie in the same cycle
of the product `σ₁ * σ₂`. -/
def CoalescenceEvent (n k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin n)) : Prop :=
  ∀ x y : Fin n, x.1 < k → y.1 < k → (σ₁ * σ₂).SameCycle x y

/-- Definitional expansion of `CoalescenceEvent`. -/
theorem coalescenceEvent_def (n k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    CoalescenceEvent n k σ₁ σ₂ ↔ ∀ x y : Fin n, x.1 < k → y.1 < k → (σ₁ * σ₂).SameCycle x y :=
  Iff.rfl

/-- Characterization of `CoalescenceEvent`. -/
@[simp, grind =]
theorem coalescenceEvent_iff (n k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    CoalescenceEvent n k σ₁ σ₂ ↔ ∀ x y : Fin n, x.1 < k → y.1 < k → (σ₁ * σ₂).SameCycle x y :=
  Iff.rfl

/-- Decidability of `CoalescenceEvent`. -/
noncomputable instance instDecidableCoalescenceEvent (n k : ℕ) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    Decidable (CoalescenceEvent n k σ₁ σ₂) := by
  classical
  exact inferInstanceAs (Decidable (∀ x y : Fin n, x.1 < k → y.1 < k → (σ₁ * σ₂).SameCycle x y))

/-- The finset of single-cycle permutations (`n`-cycles) on `Fin n`. -/
noncomputable def singleCycles (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun σ ↦ TauCeti.orbitCount σ = 1

/-- Membership characterization for `singleCycles`. -/
@[simp, grind =]
theorem mem_singleCycles {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ singleCycles n ↔ TauCeti.orbitCount σ = 1 := by
  classical
  simp [singleCycles]

/-- The finset of pairs of `n`-cycles `(σ₁, σ₂)` whose product `σ₁ * σ₂` coalesces
`{0, ..., k - 1}` into a single cycle. -/
noncomputable def coalescingCyclePairs (n k : ℕ) :
    Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := by
  classical
  exact (singleCycles n ×ˢ singleCycles n).filter fun p ↦ CoalescenceEvent n k p.1 p.2

/-- Membership characterization for `coalescingCyclePairs`. -/
@[simp, grind =]
theorem mem_coalescingCyclePairs {n k : ℕ} {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)} :
    p ∈ coalescingCyclePairs n k ↔
      TauCeti.orbitCount p.1 = 1 ∧ TauCeti.orbitCount p.2 = 1 ∧ CoalescenceEvent n k p.1 p.2 := by
  classical
  simp [coalescingCyclePairs, and_assoc]

/-- The probability that `1, 2, ..., k` lie in the same cycle of a product of two uniform random
`n`-cycles, defined as the fraction of pairs `(σ₁, σ₂)` of `n`-cycles satisfying
`CoalescenceEvent n k σ₁ σ₂`. -/
noncomputable def coalescenceProb (n k : ℕ) : ℚ :=
  ((coalescingCyclePairs n k).card : ℚ) / (((n - 1).factorial : ℚ) ^ 2)

/-- Definitional expansion of `coalescenceProb`. -/
theorem coalescenceProb_def (n k : ℕ) :
    coalescenceProb n k = ((coalescingCyclePairs n k).card : ℚ) / (((n - 1).factorial : ℚ) ^ 2) :=
  rfl

end CoalescenceEvent

section ColoredCycles

/-- An `r`-colored `n`-cycle consists of a single cycle `perm : Equiv.Perm (Fin n)` and a
surjective coloring `color : Fin n → Fin r` that is constant along every cycle of
`perm * stdCycle n`. -/
@[ext]
structure ColoredCycle (n r : ℕ) where
  /-- Underlying `n`-cycle permutation. -/
  perm : Equiv.Perm (Fin n)
  /-- Color assignment to `{0, ..., n - 1}`. -/
  color : Fin n → Fin r
  /-- Certificate that `perm` consists of a single cycle. -/
  isSingleCycle : TauCeti.orbitCount perm = 1
  /-- Every color in `Fin r` is used at least once. -/
  surjective_color : Function.Surjective color
  /-- Every cycle of `perm * stdCycle n` is monochromatic. -/
  monochromatic_mul : ∀ x : Fin n, color ((perm * stdCycle n) x) = color x

/-- Monochromaticity along `perm * stdCycle n` is equivalent to constancy on all `SameCycle`
classes of `perm * stdCycle n`. -/
theorem ColoredCycle.color_eq_of_sameCycle {n r : ℕ} (C : ColoredCycle n r) {x y : Fin n}
    (h : (C.perm * stdCycle n).SameCycle x y) : C.color x = C.color y := by
  obtain ⟨m, rfl⟩ := h
  induction m using Int.induction_on with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_one_add, mul_apply, C.monochromatic_mul, ih]
  | pred m ih =>
    have hstep := C.monochromatic_mul (((C.perm * stdCycle n) ^ (-(m : ℤ) - 1)) x)
    have hexp : 1 + (-(m : ℤ) - 1) = -(m : ℤ) := by ring
    rw [← mul_apply, ← zpow_one_add, hexp] at hstep
    exact ih.trans hstep

/-- Finite type instance for `ColoredCycle n r`. -/
noncomputable instance instFintypeColoredCycle (n r : ℕ) : Fintype (ColoredCycle n r) := by
  classical
  exact Fintype.ofInjective (fun C ↦ (C.perm, C.color)) fun C₁ C₂ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ColoredCycle.ext h1 h2

/-- A `t`-colored `k`-subset of an `r`-colored `n`-cycle consists of an `r`-colored `n`-cycle
together with a `k`-element subset of `Fin n` whose image under the coloring has size `t`. -/
@[ext]
structure ColoredCycleSubset (n r k t : ℕ) where
  /-- Ambient `r`-colored `n`-cycle. -/
  cycle : ColoredCycle n r
  /-- Selected subset of `{0, ..., n - 1}`. -/
  subset : Finset (Fin n)
  /-- The selected subset has cardinality `k`. -/
  card_subset : subset.card = k
  /-- Exactly `t` distinct colors appear in the selected subset. -/
  card_image_color : (subset.image cycle.color).card = t

/-- Finite type instance for `ColoredCycleSubset n r k t`. -/
noncomputable instance instFintypeColoredCycleSubset (n r k t : ℕ) :
    Fintype (ColoredCycleSubset n r k t) := by
  classical
  exact Fintype.ofInjective (fun S ↦ (S.cycle, S.subset)) fun S₁ S₂ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ColoredCycleSubset.ext h1 h2

/-- An `(s₁, ..., sᵣ)`-colored `n`-cycle is an `r`-colored `n`-cycle in which each color
`i : Fin r` appears exactly `s i` times. -/
@[ext]
structure SeqColoredCycle (n r : ℕ) (s : Fin r → ℕ) where
  /-- Underlying `r`-colored `n`-cycle. -/
  cycle : ColoredCycle n r
  /-- Each color `i` occurs `s i` times. -/
  color_card : ∀ i : Fin r, (Finset.univ.filter fun x ↦ cycle.color x = i).card = s i

/-- Finite type instance for `SeqColoredCycle n r s`. -/
noncomputable instance instFintypeSeqColoredCycle (n r : ℕ) (s : Fin r → ℕ) :
    Fintype (SeqColoredCycle n r s) := by
  classical
  exact Fintype.ofInjective SeqColoredCycle.cycle fun _ _ h ↦ SeqColoredCycle.ext h

end ColoredCycles

section ColoredStrips

/-- An `r`-colored `n`-strip is a nondecreasing surjective coloring `Fin n → Fin r`. -/
@[ext]
structure ColoredStrip (n r : ℕ) where
  /-- Monotone color assignment along the strip. -/
  color : Fin n → Fin r
  /-- Colors appear in nondecreasing order. -/
  monotone_color : Monotone color
  /-- Every color in `Fin r` appears at least once. -/
  surjective_color : Function.Surjective color

/-- Finite type instance for `ColoredStrip n r`. -/
noncomputable instance instFintypeColoredStrip (n r : ℕ) : Fintype (ColoredStrip n r) := by
  classical
  exact Fintype.ofInjective ColoredStrip.color fun _ _ h ↦ ColoredStrip.ext h

/-- The multiplicity vector of colors along an `r`-colored `n`-strip. -/
noncomputable def ColoredStrip.counts {n r : ℕ} (S : ColoredStrip n r) (i : Fin r) : ℕ := by
  classical
  exact (Finset.univ.filter fun x ↦ S.color x = i).card

/-- Every color occurs at least once in an `r`-colored `n`-strip. -/
theorem ColoredStrip.counts_pos {n r : ℕ} (S : ColoredStrip n r) (i : Fin r) : 0 < S.counts i := by
  classical
  obtain ⟨x, hx⟩ := S.surjective_color i
  exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩

/-- The color multiplicities of an `r`-colored `n`-strip sum to `n`. -/
theorem ColoredStrip.sum_counts {n r : ℕ} (S : ColoredStrip n r) :
    ∑ i : Fin r, S.counts i = n := by
  classical
  simp only [ColoredStrip.counts]
  rw [← Finset.card_eq_sum_card_fiberwise
    (f := S.color) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- A `t`-colored `k`-subset of an `r`-colored `n`-strip consists of an `r`-colored `n`-strip
and a `k`-element subset of `Fin n` spanning `t` distinct colors. -/
@[ext]
structure ColoredStripSubset (n r k t : ℕ) where
  /-- Ambient `r`-colored `n`-strip. -/
  strip : ColoredStrip n r
  /-- Selected subset of `{0, ..., n - 1}`. -/
  subset : Finset (Fin n)
  /-- The selected subset has cardinality `k`. -/
  card_subset : subset.card = k
  /-- Exactly `t` distinct colors appear in the selected subset. -/
  card_image_color : (subset.image strip.color).card = t

/-- Finite type instance for `ColoredStripSubset n r k t`. -/
noncomputable instance instFintypeColoredStripSubset (n r k t : ℕ) :
    Fintype (ColoredStripSubset n r k t) := by
  classical
  exact Fintype.ofInjective (fun S ↦ (S.strip, S.subset)) fun S₁ S₂ h ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact ColoredStripSubset.ext h1 h2

end ColoredStrips

section NonVacuity

private def fig2PermList : List (Fin 16) :=
  [0, 13, 11, 12, 5, 6, 9, 10, 14, 8, 7, 15, 3, 4, 1, 2]

private def fig2ColorFn (i : Fin 16) : Fin 6 :=
  [1, 2, 2, 1, 5, 2, 0, 0, 0, 0, 5, 4, 3, 2, 4, 0].getD i.1 0

private def fig2Subset : Finset (Fin 16) :=
  {1, 5, 8, 10, 15}

private lemma fig2_card_subset : fig2Subset.card = 5 := by
  decide

private lemma fig2_card_image : (fig2Subset.image fig2ColorFn).card = 3 := by
  decide

private lemma fig2_mono : ∀ x : Fin 16,
    fig2ColorFn ((fig2PermList.formPerm * stdCycle 16) x) = fig2ColorFn x := by
  decide

/-- Non-vacuity witness instantiating the paper's 6-colored 16-cycle and 3-colored 5-subset
example from Figures 1 and 2 (`n = 16, r = 6, k = 5, t = 3`). -/
theorem exists_coloredCycleSubset_fig2 : Nonempty (ColoredCycleSubset 16 6 5 3) := by
  let σ : Equiv.Perm (Fin 16) := fig2PermList.formPerm
  have hcyc : TauCeti.orbitCount σ = 1 := by
    refine TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
    have h0x : σ.SameCycle 0 x := by
      fin_cases x <;> first
        | exact ⟨0, by decide⟩
        | exact ⟨1, by decide⟩
        | exact ⟨2, by decide⟩
        | exact ⟨3, by decide⟩
        | exact ⟨4, by decide⟩
        | exact ⟨5, by decide⟩
        | exact ⟨6, by decide⟩
        | exact ⟨7, by decide⟩
        | exact ⟨8, by decide⟩
        | exact ⟨9, by decide⟩
        | exact ⟨10, by decide⟩
        | exact ⟨11, by decide⟩
        | exact ⟨12, by decide⟩
        | exact ⟨13, by decide⟩
        | exact ⟨14, by decide⟩
        | exact ⟨15, by decide⟩
    have h0y : σ.SameCycle 0 y := by
      fin_cases y <;> first
        | exact ⟨0, by decide⟩
        | exact ⟨1, by decide⟩
        | exact ⟨2, by decide⟩
        | exact ⟨3, by decide⟩
        | exact ⟨4, by decide⟩
        | exact ⟨5, by decide⟩
        | exact ⟨6, by decide⟩
        | exact ⟨7, by decide⟩
        | exact ⟨8, by decide⟩
        | exact ⟨9, by decide⟩
        | exact ⟨10, by decide⟩
        | exact ⟨11, by decide⟩
        | exact ⟨12, by decide⟩
        | exact ⟨13, by decide⟩
        | exact ⟨14, by decide⟩
        | exact ⟨15, by decide⟩
    exact h0x.symm.trans h0y
  have hsurj : Function.Surjective fig2ColorFn := by
    intro c
    fin_cases c
    · exact ⟨6, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨12, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨4, rfl⟩
  exact ⟨⟨⟨σ, fig2ColorFn, hcyc, hsurj, fig2_mono⟩,
    fig2Subset, fig2_card_subset, fig2_card_image⟩⟩

end NonVacuity

end Papers.arxiv_2409_01415
