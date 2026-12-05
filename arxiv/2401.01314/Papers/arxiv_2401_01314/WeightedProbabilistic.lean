module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Jastrząb, Frédéric Lardeux, Eric
   Monfroy, "Classifying Words with 3-sort Automata", arXiv:2401.01314,
   https://arxiv.org/abs/2401.01314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sigma
public import Papers.arxiv_2401_01314.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted-Frequency and Probabilistic 3-sort Automata (Sections 3.1–3.3)

This module formalizes the physical-path counting functions, the transformation from a `3NFA` to
a `3_NWFFA` (Sections 3.1–3.2, `main.tex:593-722`), the transformation from a `3_NWFFA` to a
`3_NPFA` (Section 3.3, `main.tex:737-885`), Kirchhoff weighted-flow conservation, and the
counterexamples and sharp repairs for Definition 3 (`main.tex:772-776`) and inactive/zero-denom
states (`main.tex:809-884`) in Jastrząb, Lardeux, and Monfroy,
*Classifying Words with 3-sort Automata* (`arXiv:2401.01314`).

## Main definitions

- `finalPathCount`, `freqFinalPosAccept`, `freqFinalPosWhatever`, `freqFinalNegReject`,
  `freqFinalNegWhatever`: state termination counting functions `φ_{(f,±,±/?)}` (`main.tex:694-698`).
- `transPathOccSum`, `freqTransPosAccept`, `freqTransPosWhatever`, `freqTransNegReject`,
  `freqTransNegWhatever`: transition occurrence counting functions `φ_{(δ,±,±/?)}`
  (`main.tex:700-717`).
- `toNWFFA`: transformation of a `3NFA`, sample `S`, and weight configuration `W` into a
  `3_NWFFA` (`main.tex:596-722`).
- `posDenom`, `negDenom`, `toNPFA`: Section 3.3 normalization of a `3_NWFFA` into a `3_NPFA`
  (`main.tex:787-885`).

## Main results

- `card_sigma_pathFinset_eq_finalPathCount`: disjoint-union path cardinality identity
  `|⋃_{w ∈ W} Π_{w, q₀, q}| = ∑_{w ∈ W} |Π_{w, q₀, q}|`.
- `toNWFFA_pos_flow_conservation`: Kirchhoff weighted-flow balance at every non-initial state
  `q ≠ q₀` when state and transition weights match.
- `toNPFA_inUnitInterval`, `toNPFA_pos_sum_eq_one_of_pos`, `toNPFA_neg_sum_eq_one_of_pos`,
  `toNPFA_isSubstochastic`, `toNPFA_isStochastic_iff`, `toNPFA_scale_pos_invariant`: sharp
  normalization, unit-interval, substochasticity, and scale-invariance theorems for Section 3.3.
- `literal_def3_pos_sum_eq`, `literal_def3_violated_by_section33`: algebraic identity and concrete
  counterexample showing the Section 3.3 probabilities violate the literal parenthesization of
  Definition 3 (`main.tex:772-776`).
- `section33_not_stochastic_at_reject_sink`: concrete counterexample proving that a consistent
  `3NFA` with a rejecting sink state produces `posDenom = 0` at that state, so universal
  sum-to-1 fails without the active-state condition `0 < posDenom`.
-/

public section

namespace Papers.arxiv_2401_01314

open scoped NNReal

universe u v

/-! ### Physical-Path Counting Functions (`main.tex:693-717`) -/

section CountingFunctions

variable {α : Type u} {Q : Type v}

/-- Number of physical paths `∑_{w ∈ W} |Π_{w, q₀, q}|` for words in `W` starting at `q₀` and
ending at `q`. -/
def finalPathCount (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (W : Finset (List α)) (q : Q) : ℕ :=
  ∑ w ∈ W, (pathFinset A.toNFA q₀ q w).card

/-- The disjoint union `⋃_{w ∈ W} Π_{w, q₀, q}` (`W.sigma (pathFinset A.toNFA q₀ q)`) has
exact cardinality `finalPathCount A q₀ W q` (`main.tex:694-696`). -/
theorem card_sigma_pathFinset_eq_finalPathCount (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (W : Finset (List α)) (q : Q) :
    (W.sigma (fun w ↦ pathFinset A.toNFA q₀ q w)).card = finalPathCount A q₀ W q := by
  rw [Finset.card_sigma, finalPathCount]

/-- Counting function `φ_{(f,+,+)}(q)` (`main.tex:694`): number of positive-word physical paths
terminating at `q` if `q ∈ F₊`, else `0`. -/
def freqFinalPosAccept (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] [DecidablePred (· ∈ A.accept)]
    (q₀ : Q) (S : Sample α) (q : Q) : ℕ :=
  if q ∈ A.accept then finalPathCount A q₀ S.pos q else 0

/-- Counting function `φ_{(f,+,?)}(q)` (`main.tex:696`): number of positive-word physical paths
terminating at `q` if `q ∈ Q \ (F₊ ∪ F₋)`, else `0`. -/
def freqFinalPosWhatever (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] [DecidablePred (· ∈ A.accept)]
    [DecidablePred (· ∈ A.reject)] (q₀ : Q) (S : Sample α) (q : Q) : ℕ :=
  if q ∉ A.accept ∧ q ∉ A.reject then finalPathCount A q₀ S.pos q else 0

/-- Counting function `φ_{(f,-,-)}(q)` (`main.tex:698`): number of negative-word physical paths
terminating at `q` if `q ∈ F₋`, else `0`. -/
def freqFinalNegReject (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] [DecidablePred (· ∈ A.reject)]
    (q₀ : Q) (S : Sample α) (q : Q) : ℕ :=
  if q ∈ A.reject then finalPathCount A q₀ S.neg q else 0

/-- Counting function `φ_{(f,-,?)}(q)` (`main.tex:698`): number of negative-word physical paths
terminating at `q` if `q ∈ Q \ (F₊ ∪ F₋)`, else `0`. -/
def freqFinalNegWhatever (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] [DecidablePred (· ∈ A.accept)]
    [DecidablePred (· ∈ A.reject)] (q₀ : Q) (S : Sample α) (q : Q) : ℕ :=
  if q ∉ A.accept ∧ q ∉ A.reject then finalPathCount A q₀ S.neg q else 0

/-- Total number of occurrences of transition `(q, s, q')` across all physical paths of words in
`W` starting at `q₀` and ending in a target state set `F` (`main.tex:708-713`). -/
def transPathOccSum [DecidableEq α] (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] (q₀ : Q) (W : Finset (List α))
    (F : Finset Q) (q : Q) (s : α) (q' : Q) : ℕ :=
  ∑ w ∈ W, ∑ qF ∈ F, ∑ p ∈ pathFinset A.toNFA q₀ qF w, pathOcc p q s q'

/-- Counting function `φ_{(δ,+,+)}(q, s, q')` (`main.tex:700-713`). -/
def freqTransPosAccept [DecidableEq α] (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] [DecidablePred (· ∈ A.accept)]
    (q₀ : Q) (S : Sample α) (q : Q) (s : α) (q' : Q) : ℕ :=
  transPathOccSum A q₀ S.pos (Finset.univ.filter (· ∈ A.accept)) q s q'

/-- Counting function `φ_{(δ,+,?)}(q, s, q')` (`main.tex:716`). -/
def freqTransPosWhatever [DecidableEq α] (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] [DecidablePred (· ∈ A.accept)]
    [DecidablePred (· ∈ A.reject)] (q₀ : Q) (S : Sample α) (q : Q) (s : α) (q' : Q) : ℕ :=
  transPathOccSum A q₀ S.pos (Finset.univ.filter (fun x ↦ x ∉ A.accept ∧ x ∉ A.reject)) q s q'

/-- Counting function `φ_{(δ,-,-)}(q, s, q')` (`main.tex:716`). -/
def freqTransNegReject [DecidableEq α] (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] [DecidablePred (· ∈ A.reject)]
    (q₀ : Q) (S : Sample α) (q : Q) (s : α) (q' : Q) : ℕ :=
  transPathOccSum A q₀ S.neg (Finset.univ.filter (· ∈ A.reject)) q s q'

/-- Counting function `φ_{(δ,-,?)}(q, s, q')` (`main.tex:716`). -/
def freqTransNegWhatever [DecidableEq α] (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] [DecidablePred (· ∈ A.accept)]
    [DecidablePred (· ∈ A.reject)] (q₀ : Q) (S : Sample α) (q : Q) (s : α) (q' : Q) : ℕ :=
  transPathOccSum A q₀ S.neg (Finset.univ.filter (fun x ↦ x ∉ A.accept ∧ x ∉ A.reject)) q s q'

theorem transPathOccSum_eq_zero_of_not_step [DecidableEq α] (A : ThreeSortNFA α Q)
    [Fintype Q] [DecidableEq Q] [∀ q s, DecidablePred (· ∈ A.step q s)]
    (q₀ : Q) (W : Finset (List α)) (F : Finset Q) {q q' : Q} {s : α}
    (h : q' ∉ A.step q s) :
    transPathOccSum A q₀ W F q s q' = 0 := by
  unfold transPathOccSum
  refine Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun qF _ ↦
    Finset.sum_eq_zero fun p _ ↦ pathOcc_eq_zero_of_not_step p h

private theorem sum_swap_inner {ι₁ ι₂ ι₃ ι₄ : Type*} {κ : ι₃ → ι₄ → Type*}
    {s₁ : Finset ι₁} {s₂ : Finset ι₂} {s₃ : Finset ι₃} {s₄ : Finset ι₄}
    {s₅ : ∀ a b, Finset (κ a b)} (f : ι₁ → ι₂ → (a : ι₃) → (b : ι₄) → κ a b → ℕ) :
    ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ a ∈ s₃, ∑ b ∈ s₄, ∑ c ∈ s₅ a b, f i j a b c =
      ∑ a ∈ s₃, ∑ b ∈ s₄, ∑ c ∈ s₅ a b, ∑ i ∈ s₁, ∑ j ∈ s₂, f i j a b c := by
  calc
    ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ a ∈ s₃, ∑ b ∈ s₄, ∑ c ∈ s₅ a b, f i j a b c
        = ∑ i ∈ s₁, ∑ a ∈ s₃, ∑ j ∈ s₂, ∑ b ∈ s₄, ∑ c ∈ s₅ a b, f i j a b c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a ∈ s₃, ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ b ∈ s₄, ∑ c ∈ s₅ a b, f i j a b c := Finset.sum_comm
    _ = ∑ a ∈ s₃, ∑ i ∈ s₁, ∑ b ∈ s₄, ∑ j ∈ s₂, ∑ c ∈ s₅ a b, f i j a b c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a ∈ s₃, ∑ b ∈ s₄, ∑ i ∈ s₁, ∑ j ∈ s₂, ∑ c ∈ s₅ a b, f i j a b c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a ∈ s₃, ∑ b ∈ s₄, ∑ i ∈ s₁, ∑ c ∈ s₅ a b, ∑ j ∈ s₂, f i j a b c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a ∈ s₃, ∑ b ∈ s₄, ∑ c ∈ s₅ a b, ∑ i ∈ s₁, ∑ j ∈ s₂, f i j a b c :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- Aggregated Kirchhoff flow balance over all physical paths of `W` ending in `F` at any
non-initial state `q ≠ q₀`. -/
theorem transPathOccSum_flow_balance [Fintype α] [DecidableEq α] (A : ThreeSortNFA α Q)
    [Fintype Q] [DecidableEq Q] [∀ q s, DecidablePred (· ∈ A.step q s)]
    (q₀ : Q) (W : Finset (List α)) (F : Finset Q) {q : Q} (hq : q ≠ q₀) :
    ∑ q' : Q, ∑ s : α, transPathOccSum A q₀ W F q' s q =
      (if q ∈ F then finalPathCount A q₀ W q else 0) +
        ∑ q' : Q, ∑ s : α, transPathOccSum A q₀ W F q s q' := by
  have hswapIn :
      ∑ q' : Q, ∑ s : α, transPathOccSum A q₀ W F q' s q =
        ∑ w ∈ W, ∑ qF ∈ F, ∑ p ∈ pathFinset A.toNFA q₀ qF w,
          ∑ q' : Q, ∑ s : α, pathOcc p q' s q :=
    sum_swap_inner (fun q' s _ _ p ↦ pathOcc p q' s q)
  have hswapOut :
      ∑ q' : Q, ∑ s : α, transPathOccSum A q₀ W F q s q' =
        ∑ w ∈ W, ∑ qF ∈ F, ∑ p ∈ pathFinset A.toNFA q₀ qF w,
          ∑ q' : Q, ∑ s : α, pathOcc p q s q' :=
    sum_swap_inner (fun q' s _ _ p ↦ pathOcc p q s q')
  rw [hswapIn, hswapOut]
  have hpath : ∀ w ∈ W, ∀ qF ∈ F, ∀ p ∈ pathFinset A.toNFA q₀ qF w,
      ∑ q' : Q, ∑ s : α, pathOcc p q' s q =
        (if q = qF then 1 else 0) + ∑ q' : Q, ∑ s : α, pathOcc p q s q' := by
    intro w _ qF _ p _
    simpa [hq] using pathOcc_flow_balance p q
  have hleft :
      ∑ w ∈ W, ∑ qF ∈ F, ∑ p ∈ pathFinset A.toNFA q₀ qF w, ∑ q' : Q, ∑ s : α, pathOcc p q' s q =
        ∑ w ∈ W, ∑ qF ∈ F, ∑ p ∈ pathFinset A.toNFA q₀ qF w,
          ((if q = qF then 1 else 0) + ∑ q' : Q, ∑ s : α, pathOcc p q s q') :=
    Finset.sum_congr rfl fun w hw ↦ Finset.sum_congr rfl fun qF hqF ↦
      Finset.sum_congr rfl fun p hp ↦ hpath w hw qF hqF p hp
  rw [hleft]
  simp only [Finset.sum_add_distrib]
  congr 1
  have hterm : ∀ w ∈ W,
      ∑ qF ∈ F, ∑ _p ∈ pathFinset A.toNFA q₀ qF w, (if q = qF then (1 : ℕ) else 0) =
        if q ∈ F then (pathFinset A.toNFA q₀ q w).card else 0 := by
    intro w _
    simp only [Finset.sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl hterm]
  by_cases hqF : q ∈ F
  · simp [hqF, finalPathCount]
  · simp [hqF]

end CountingFunctions

/-! ### Transformation `3NFA → 3_NWFFA` (Sections 3.1–3.2, `main.tex:596-722`) -/

section ToNWFFA

variable {α : Type u} {Q : Type v}

/-- Transformation from a `3NFA` `A`, initial state `q₀`, sample `S`, and weight configuration `W`
to a `3_NWFFA` (`main.tex:596-722`). -/
def toNWFFA [DecidableEq α] (A : ThreeSortNFA α Q) [Fintype Q] [DecidableEq Q]
    [∀ q s, DecidablePred (· ∈ A.step q s)] [DecidablePred (· ∈ A.accept)]
    [DecidablePred (· ∈ A.reject)] (q₀ : Q) (S : Sample α) (W : WeightConfig) :
    ThreeSortNWFFA α Q where
  toThreeSortNFA := A
  finalPosWeight q :=
    if q ∈ A.accept then
      W.finalPosAccept * (freqFinalPosAccept A q₀ S q : ℝ≥0)
    else if q ∉ A.reject then
      W.finalPosWhatever * (freqFinalPosWhatever A q₀ S q : ℝ≥0)
    else 0
  finalNegWeight q :=
    if q ∈ A.reject then
      W.finalNegReject * (freqFinalNegReject A q₀ S q : ℝ≥0)
    else if q ∉ A.accept then
      W.finalNegWhatever * (freqFinalNegWhatever A q₀ S q : ℝ≥0)
    else 0
  transPosWeight q s q' :=
    W.transPosAccept * (freqTransPosAccept A q₀ S q s q' : ℝ≥0) +
      W.transPosWhatever * (freqTransPosWhatever A q₀ S q s q' : ℝ≥0)
  transNegWeight q s q' :=
    W.transNegReject * (freqTransNegReject A q₀ S q s q' : ℝ≥0) +
      W.transNegWhatever * (freqTransNegWhatever A q₀ S q s q' : ℝ≥0)

/-- When `F₊` and `F₋` are disjoint, `Ω_{(f,+)}` vanishes on rejecting states (`main.tex:621`). -/
theorem toNWFFA_finalPosWeight_eq_zero_of_mem_reject [DecidableEq α] (A : ThreeSortNFA α Q)
    [Fintype Q] [DecidableEq Q] [∀ q s, DecidablePred (· ∈ A.step q s)]
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ A.reject)]
    (hdisj : Disjoint A.accept A.reject) (q₀ : Q) (S : Sample α) (W : WeightConfig)
    {q : Q} (hq : q ∈ A.reject) :
    (toNWFFA A q₀ S W).finalPosWeight q = 0 := by
  have hnotAcc : q ∉ A.accept := Set.disjoint_right.mp hdisj hq
  simp [toNWFFA, hnotAcc, hq]

/-- When `F₊` and `F₋` are disjoint, `Ω_{(f,-)}` vanishes on accepting states (`main.tex:635`). -/
theorem toNWFFA_finalNegWeight_eq_zero_of_mem_accept [DecidableEq α] (A : ThreeSortNFA α Q)
    [Fintype Q] [DecidableEq Q] [∀ q s, DecidablePred (· ∈ A.step q s)]
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ A.reject)]
    (hdisj : Disjoint A.accept A.reject) (q₀ : Q) (S : Sample α) (W : WeightConfig)
    {q : Q} (hq : q ∈ A.accept) :
    (toNWFFA A q₀ S W).finalNegWeight q = 0 := by
  have hnotRej : q ∉ A.reject := Set.disjoint_left.mp hdisj hq
  simp [toNWFFA, hnotRej, hq]

/-- `Ω_{(δ,+)}` vanishes on non-transitions (`q' ∉ δ(q, s)`). -/
theorem toNWFFA_transPosWeight_eq_zero_of_not_step [DecidableEq α] (A : ThreeSortNFA α Q)
    [Fintype Q] [DecidableEq Q] [∀ q s, DecidablePred (· ∈ A.step q s)]
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ A.reject)]
    (q₀ : Q) (S : Sample α) (W : WeightConfig) {q q' : Q} {s : α} (h : q' ∉ A.step q s) :
    (toNWFFA A q₀ S W).transPosWeight q s q' = 0 := by
  simp [toNWFFA, freqTransPosAccept, freqTransPosWhatever,
    transPathOccSum_eq_zero_of_not_step _ _ _ _ h]

/-- `Ω_{(δ,-)}` vanishes on non-transitions (`q' ∉ δ(q, s)`). -/
theorem toNWFFA_transNegWeight_eq_zero_of_not_step [DecidableEq α] (A : ThreeSortNFA α Q)
    [Fintype Q] [DecidableEq Q] [∀ q s, DecidablePred (· ∈ A.step q s)]
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ A.reject)]
    (q₀ : Q) (S : Sample α) (W : WeightConfig) {q q' : Q} {s : α} (h : q' ∉ A.step q s) :
    (toNWFFA A q₀ S W).transNegWeight q s q' = 0 := by
  simp [toNWFFA, freqTransNegReject, freqTransNegWhatever,
    transPathOccSum_eq_zero_of_not_step _ _ _ _ h]

/-- Weight specialization (`main.tex:721`): zeroing all negative weights zeros `Ω_{(f,-)}` and
`Ω_{(δ,-)}`. -/
theorem toNWFFA_neg_eq_zero_of_zero_weights [DecidableEq α] (A : ThreeSortNFA α Q)
    [Fintype Q] [DecidableEq Q] [∀ q s, DecidablePred (· ∈ A.step q s)]
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ A.reject)]
    (q₀ : Q) (S : Sample α) {W : WeightConfig}
    (h1 : W.finalNegReject = 0) (h2 : W.finalNegWhatever = 0)
    (h3 : W.transNegReject = 0) (h4 : W.transNegWhatever = 0) :
    (∀ q, (toNWFFA A q₀ S W).finalNegWeight q = 0) ∧
    (∀ q s q', (toNWFFA A q₀ S W).transNegWeight q s q' = 0) := by
  constructor
  · intro q
    simp [toNWFFA, h1, h2]
  · intro q s q'
    simp [toNWFFA, h3, h4]

/-- Weight specialization (`main.tex:721`): zeroing whatever-state positive weights restricts
positive weights strictly to paths ending in accepting states `F₊`. -/
theorem toNWFFA_pos_only_accept_of_zero_whatever [DecidableEq α] (A : ThreeSortNFA α Q)
    [Fintype Q] [DecidableEq Q] [∀ q s, DecidablePred (· ∈ A.step q s)]
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ A.reject)]
    (q₀ : Q) (S : Sample α) {W : WeightConfig}
    (h1 : W.finalPosWhatever = 0) (h2 : W.transPosWhatever = 0) :
    (∀ q, q ∉ A.accept → (toNWFFA A q₀ S W).finalPosWeight q = 0) ∧
    (∀ q s q', (toNWFFA A q₀ S W).transPosWeight q s q' =
      W.transPosAccept * (freqTransPosAccept A q₀ S q s q' : ℝ≥0)) := by
  constructor
  · intro q hq
    simp [toNWFFA, hq, h1]
  · intro q s q'
    simp [toNWFFA, h2]

/-- **Weighted Kirchhoff Flow Conservation (`main.tex:726-734`)**: when `F₊ ∩ F₋ = ∅` and final
weights equal transition weights (`ω_{(f,+,+)} = ω_{(δ,+,+)}` and `ω_{(f,+,?)} = ω_{(δ,+,?)}`),
every non-initial state `q ≠ q₀` satisfies exact weighted flow balance between incoming
transitions, termination, and outgoing transitions. -/
theorem toNWFFA_pos_flow_conservation [Fintype α] [DecidableEq α] (A : ThreeSortNFA α Q)
    [Fintype Q] [DecidableEq Q] [∀ q s, DecidablePred (· ∈ A.step q s)]
    [DecidablePred (· ∈ A.accept)] [DecidablePred (· ∈ A.reject)]
    (hdisj : Disjoint A.accept A.reject) (q₀ : Q) (S : Sample α) {W : WeightConfig}
    (hEqAcc : W.finalPosAccept = W.transPosAccept)
    (hEqWhat : W.finalPosWhatever = W.transPosWhatever) {q : Q} (hq : q ≠ q₀) :
    ∑ q' : Q, ∑ s : α, (toNWFFA A q₀ S W).transPosWeight q' s q =
      (toNWFFA A q₀ S W).finalPosWeight q +
        ∑ q' : Q, ∑ s : α, (toNWFFA A q₀ S W).transPosWeight q s q' := by
  let Facc : Finset Q := Finset.univ.filter (· ∈ A.accept)
  let Fwhat : Finset Q := Finset.univ.filter (fun x ↦ x ∉ A.accept ∧ x ∉ A.reject)
  have hbalAcc := transPathOccSum_flow_balance A q₀ S.pos Facc hq
  have hbalWhat := transPathOccSum_flow_balance A q₀ S.pos Fwhat hq
  have hbalAccR :
      ∑ q' : Q, ∑ s : α, (freqTransPosAccept A q₀ S q' s q : ℝ≥0) =
        (freqFinalPosAccept A q₀ S q : ℝ≥0) +
          ∑ q' : Q, ∑ s : α, (freqTransPosAccept A q₀ S q s q' : ℝ≥0) := by
    have hnat :
        ∑ q' : Q, ∑ s : α, freqTransPosAccept A q₀ S q' s q =
          freqFinalPosAccept A q₀ S q + ∑ q' : Q, ∑ s : α, freqTransPosAccept A q₀ S q s q' := by
      simpa [freqTransPosAccept, freqFinalPosAccept, Facc] using hbalAcc
    exact_mod_cast hnat
  have hbalWhatR :
      ∑ q' : Q, ∑ s : α, (freqTransPosWhatever A q₀ S q' s q : ℝ≥0) =
        (freqFinalPosWhatever A q₀ S q : ℝ≥0) +
          ∑ q' : Q, ∑ s : α, (freqTransPosWhatever A q₀ S q s q' : ℝ≥0) := by
    have hnat :
        ∑ q' : Q, ∑ s : α, freqTransPosWhatever A q₀ S q' s q =
          freqFinalPosWhatever A q₀ S q +
            ∑ q' : Q, ∑ s : α, freqTransPosWhatever A q₀ S q s q' := by
      simpa [freqTransPosWhatever, freqFinalPosWhatever, Fwhat] using hbalWhat
    exact_mod_cast hnat
  have hfinalEq :
      (toNWFFA A q₀ S W).finalPosWeight q =
        W.transPosAccept * (freqFinalPosAccept A q₀ S q : ℝ≥0) +
          W.transPosWhatever * (freqFinalPosWhatever A q₀ S q : ℝ≥0) := by
    by_cases hacc : q ∈ A.accept
    · have hnr : q ∉ A.reject := Set.disjoint_left.mp hdisj hacc
      simp [toNWFFA, freqFinalPosAccept, freqFinalPosWhatever, hacc, hEqAcc]
    · by_cases hrej : q ∈ A.reject
      · simp [toNWFFA, freqFinalPosAccept, freqFinalPosWhatever, hacc, hrej]
      · simp [toNWFFA, freqFinalPosAccept, freqFinalPosWhatever, hacc, hrej, hEqWhat]
  simp only [toNWFFA, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hbalAccR, hbalWhatR, mul_add, mul_add]
  have hfinalEq' :
      (if q ∈ A.accept then W.finalPosAccept * ↑(freqFinalPosAccept A q₀ S q)
        else if q ∉ A.reject then W.finalPosWhatever * ↑(freqFinalPosWhatever A q₀ S q)
        else 0) =
        W.transPosAccept * ↑(freqFinalPosAccept A q₀ S q) +
          W.transPosWhatever * ↑(freqFinalPosWhatever A q₀ S q) := hfinalEq
  rw [hfinalEq']
  ring

end ToNWFFA

/-! ### Transformation `3_NWFFA → 3_NPFA` (Section 3.3, `main.tex:787-885`) -/

section ToNPFA

variable {α : Type u} {Q : Type v}

/-- Positive normalization denominator `Ω_{(f,+)}(q) + ∑_{s, q'} Ω_{(δ,+)}(q, s, q')`
(`main.tex:818-821`). -/
def posDenom [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) (q : Q) : ℝ :=
  (A.finalPosWeight q : ℝ) + ∑ s : α, ∑ q' : Q, (A.transPosWeight q s q' : ℝ)

/-- Negative normalization denominator `Ω_{(f,-)}(q) + ∑_{s, q'} Ω_{(δ,-)}(q, s, q')`
(`main.tex:842, 877`). -/
def negDenom [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) (q : Q) : ℝ :=
  (A.finalNegWeight q : ℝ) + ∑ s : α, ∑ q' : Q, (A.transNegWeight q s q' : ℝ)

theorem posDenom_nonneg [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) (q : Q) :
    0 ≤ posDenom A q := by
  unfold posDenom
  positivity

theorem negDenom_nonneg [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) (q : Q) :
    0 ≤ negDenom A q := by
  unfold negDenom
  positivity

/-- Section 3.3 transformation from a `3_NWFFA` to a `3_NPFA` (`main.tex:796-884`),
using Lean's division (with `0 / 0 = 0` at zero-denominator states). -/
noncomputable def toNPFA [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) : ThreeSortNPFA α Q where
  step := A.step
  start := A.start
  finalPosProb q := (A.finalPosWeight q : ℝ) / posDenom A q
  finalNegProb q := (A.finalNegWeight q : ℝ) / negDenom A q
  transPosProb q s q' := (A.transPosWeight q s q' : ℝ) / posDenom A q
  transNegProb q s q' := (A.transNegWeight q s q' : ℝ) / negDenom A q

private theorem div_le_one_of_nonneg_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / y ≤ 1 := by
  rcases eq_or_lt_of_le (le_trans hx hxy) with hy0 | hypos
  · rw [← hy0, div_zero]
    exact zero_le_one
  · exact (div_le_one hypos).mpr hxy

/-- All probabilities derived by Section 3.3 lie in `[0, 1]` (`main.tex:757-763`). -/
theorem toNPFA_inUnitInterval [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) :
    (toNPFA A).InUnitInterval := by
  rw [ThreeSortNPFA.inUnitInterval_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    refine ⟨div_nonneg (NNReal.coe_nonneg _) (posDenom_nonneg A q),
      div_le_one_of_nonneg_of_le (NNReal.coe_nonneg _) ?_⟩
    have hsum : 0 ≤ ∑ s : α, ∑ q' : Q, (A.transPosWeight q s q' : ℝ) := by positivity
    unfold posDenom
    linarith
  · intro q
    refine ⟨div_nonneg (NNReal.coe_nonneg _) (negDenom_nonneg A q),
      div_le_one_of_nonneg_of_le (NNReal.coe_nonneg _) ?_⟩
    have hsum : 0 ≤ ∑ s : α, ∑ q' : Q, (A.transNegWeight q s q' : ℝ) := by positivity
    unfold negDenom
    linarith
  · intro q s q'
    refine ⟨div_nonneg (NNReal.coe_nonneg _) (posDenom_nonneg A q),
      div_le_one_of_nonneg_of_le (NNReal.coe_nonneg _) ?_⟩
    have hle1 : (A.transPosWeight q s q' : ℝ) ≤ ∑ q'' : Q, (A.transPosWeight q s q'' : ℝ) :=
      Finset.single_le_sum (fun x _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ q')
    have hle2 :
        ∑ q'' : Q, (A.transPosWeight q s q'' : ℝ) ≤
          ∑ s' : α, ∑ q'' : Q, (A.transPosWeight q s' q'' : ℝ) :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
        (Finset.mem_univ s)
    have hf : 0 ≤ (A.finalPosWeight q : ℝ) := NNReal.coe_nonneg _
    unfold posDenom
    linarith
  · intro q s q'
    refine ⟨div_nonneg (NNReal.coe_nonneg _) (negDenom_nonneg A q),
      div_le_one_of_nonneg_of_le (NNReal.coe_nonneg _) ?_⟩
    have hle1 : (A.transNegWeight q s q' : ℝ) ≤ ∑ q'' : Q, (A.transNegWeight q s q'' : ℝ) :=
      Finset.single_le_sum (fun x _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ q')
    have hle2 :
        ∑ q'' : Q, (A.transNegWeight q s q'' : ℝ) ≤
          ∑ s' : α, ∑ q'' : Q, (A.transNegWeight q s' q'' : ℝ) :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
        (Finset.mem_univ s)
    have hf : 0 ≤ (A.finalNegWeight q : ℝ) := NNReal.coe_nonneg _
    unfold negDenom
    linarith

/-- Exact positive probability sum formula at any state `q`: equals `posDenom A q / posDenom A q`
(hence `1` when `posDenom A q > 0`, and `0` when `posDenom A q = 0`). -/
theorem toNPFA_pos_sum_eq_div [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) (q : Q) :
    (toNPFA A).finalPosProb q + ∑ q' : Q, ∑ s : α, (toNPFA A).transPosProb q s q' =
      posDenom A q / posDenom A q := by
  simp only [toNPFA]
  rw [Finset.sum_comm]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul, ← div_eq_mul_inv, posDenom]

/-- Exact negative probability sum formula at any state `q`. -/
theorem toNPFA_neg_sum_eq_div [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) (q : Q) :
    (toNPFA A).finalNegProb q + ∑ q' : Q, ∑ s : α, (toNPFA A).transNegProb q s q' =
      negDenom A q / negDenom A q := by
  simp only [toNPFA]
  rw [Finset.sum_comm]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul, ← div_eq_mul_inv, negDenom]

/-- **Sharp Section 3.3 Stochastic Normalization (Positive, `main.tex:809-884`)**:
at every active state `q` with `0 < posDenom A q`, the positive final and outgoing probabilities
sum to `1`. -/
theorem toNPFA_pos_sum_eq_one_of_pos [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) {q : Q}
    (hpos : 0 < posDenom A q) :
    (toNPFA A).finalPosProb q + ∑ q' : Q, ∑ s : α, (toNPFA A).transPosProb q s q' = 1 := by
  rw [toNPFA_pos_sum_eq_div, div_self (ne_of_gt hpos)]

/-- **Sharp Section 3.3 Stochastic Normalization (Negative, `main.tex:842-884`)**:
at every active state `q` with `0 < negDenom A q`, the negative final and outgoing probabilities
sum to `1`. -/
theorem toNPFA_neg_sum_eq_one_of_pos [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) {q : Q}
    (hpos : 0 < negDenom A q) :
    (toNPFA A).finalNegProb q + ∑ q' : Q, ∑ s : α, (toNPFA A).transNegProb q s q' = 1 := by
  rw [toNPFA_neg_sum_eq_div, div_self (ne_of_gt hpos)]

theorem toNPFA_pos_sum_eq_zero_of_zero [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) {q : Q}
    (hz : posDenom A q = 0) :
    (toNPFA A).finalPosProb q + ∑ q' : Q, ∑ s : α, (toNPFA A).transPosProb q s q' = 0 := by
  rw [toNPFA_pos_sum_eq_div, hz, div_zero]

theorem toNPFA_neg_sum_eq_zero_of_zero [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) {q : Q}
    (hz : negDenom A q = 0) :
    (toNPFA A).finalNegProb q + ∑ q' : Q, ∑ s : α, (toNPFA A).transNegProb q s q' = 0 := by
  rw [toNPFA_neg_sum_eq_div, hz, div_zero]

/-- Every `3_NPFA` obtained from Section 3.3 is unconditionally substochastic (`≤ 1`). -/
theorem toNPFA_isSubstochastic [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) :
    (toNPFA A).IsSubstochastic := by
  rw [ThreeSortNPFA.isSubstochastic_iff]
  constructor <;> intro q
  · rcases eq_or_lt_of_le (posDenom_nonneg A q) with hz | hpos
    · rw [toNPFA_pos_sum_eq_zero_of_zero A hz.symm]
      exact zero_le_one
    · rw [toNPFA_pos_sum_eq_one_of_pos A hpos]
  · rcases eq_or_lt_of_le (negDenom_nonneg A q) with hz | hpos
    · rw [toNPFA_neg_sum_eq_zero_of_zero A hz.symm]
      exact zero_le_one
    · rw [toNPFA_neg_sum_eq_one_of_pos A hpos]

/-- Exact characterization of when `toNPFA A` satisfies full stochasticity `IsStochastic`. -/
theorem toNPFA_isStochastic_iff [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q) :
    (toNPFA A).IsStochastic ↔ (∀ q : Q, 0 < posDenom A q) ∧ (∀ q : Q, 0 < negDenom A q) := by
  rw [ThreeSortNPFA.isStochastic_iff]
  constructor
  · rintro ⟨hp, hn⟩
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · rcases eq_or_lt_of_le (posDenom_nonneg A q) with hz | hpos
      · have h0 := toNPFA_pos_sum_eq_zero_of_zero A hz.symm
        linarith [hp q]
      · exact hpos
    · rcases eq_or_lt_of_le (negDenom_nonneg A q) with hz | hpos
      · have h0 := toNPFA_neg_sum_eq_zero_of_zero A hz.symm
        linarith [hn q]
      · exact hpos
  · rintro ⟨hp, hn⟩
    exact ⟨fun q ↦ toNPFA_pos_sum_eq_one_of_pos A (hp q),
      fun q ↦ toNPFA_neg_sum_eq_one_of_pos A (hn q)⟩

/-- Positive scale invariance of Section 3.3 normalization: multiplying all positive weights by
a positive scalar `c > 0` leaves all derived positive probabilities invariant. -/
theorem toNPFA_scale_pos_invariant [Fintype α] [Fintype Q] (A : ThreeSortNWFFA α Q)
    {c : ℝ≥0} (hc : 0 < c) :
    let A' : ThreeSortNWFFA α Q := {
      A with
      finalPosWeight := fun q ↦ c * A.finalPosWeight q
      transPosWeight := fun q s q' ↦ c * A.transPosWeight q s q'
    }
    (∀ q, (toNPFA A').finalPosProb q = (toNPFA A).finalPosProb q) ∧
    (∀ q s q', (toNPFA A').transPosProb q s q' = (toNPFA A).transPosProb q s q') := by
  have hcR : (c : ℝ) ≠ 0 := ne_of_gt (NNReal.coe_pos.mpr hc)
  have hden : ∀ q,
      posDenom { A with
        finalPosWeight := fun q ↦ c * A.finalPosWeight q
        transPosWeight := fun q s q' ↦ c * A.transPosWeight q s q' } q =
        (c : ℝ) * posDenom A q := by
    intro q
    simp only [posDenom, NNReal.coe_mul, ← Finset.mul_sum]
    ring
  constructor
  · intro q
    simp only [toNPFA, NNReal.coe_mul, hden]
    exact mul_div_mul_left _ _ hcR
  · intro q s q'
    simp only [toNPFA, NNReal.coe_mul, hden]
    exact mul_div_mul_left _ _ hcR

end ToNPFA

/-! ### Formalization Notes 3 & 4: Definition 3 & Zero-Denominator Counterexamples -/

section Definition3Counterexamples

variable {α : Type u} {Q : Type v}

/-- Exact algebraic expansion of the literal Definition 3 sum (`main.tex:772-776`), where
`Γ_{(f,+)}(q)` sits inside the double sum over `(q', s) ∈ Q × Σ`. -/
theorem literal_def3_pos_sum_eq [Fintype α] [Fintype Q] (A : ThreeSortNPFA α Q) (q : Q) :
    ∑ q' : Q, ∑ s : α, (A.transPosProb q s q' + A.finalPosProb q) =
      (∑ q' : Q, ∑ s : α, A.transPosProb q s q') +
        (Fintype.card Q : ℝ) * (Fintype.card α : ℝ) * A.finalPosProb q := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Negative counterpart of `literal_def3_pos_sum_eq`. -/
theorem literal_def3_neg_sum_eq [Fintype α] [Fintype Q] (A : ThreeSortNPFA α Q) (q : Q) :
    ∑ q' : Q, ∑ s : α, (A.transNegProb q s q' + A.finalNegProb q) =
      (∑ q' : Q, ∑ s : α, A.transNegProb q s q') +
        (Fintype.card Q : ℝ) * (Fintype.card α : ℝ) * A.finalNegProb q := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- When `|Q| = 1` and `|Σ| = 1`, the literal Definition 3 parenthesization coincides with
`IsStochastic` (showing `IsLiteralDef3Stochastic` is non-vacuous in the degenerate 1×1 case). -/
theorem isLiteralDef3Stochastic_iff_isStochastic_of_card_one [Fintype α] [Fintype Q]
    (A : ThreeSortNPFA α Q) (hQ : Fintype.card Q = 1) (hα : Fintype.card α = 1) :
    A.IsLiteralDef3Stochastic ↔ A.IsStochastic := by
  rw [ThreeSortNPFA.isLiteralDef3Stochastic_iff, ThreeSortNPFA.isStochastic_iff]
  simp_rw [literal_def3_pos_sum_eq, literal_def3_neg_sum_eq, hQ, hα, Nat.cast_one, one_mul]
  simp_rw [add_comm (∑ q' : Q, ∑ s : α, _)]

/-- Any deterministic `3NFA` with disjoint accepting and rejecting states is non-ambiguous
(`L(A)_A ∩ L(A)_R = ∅`, `main.tex:311`). -/
theorem isNonAmbiguous_of_deterministic (A : ThreeSortNFA α Q)
    (hstart : A.start.Subsingleton) (hstep : ∀ q s, (A.step q s).Subsingleton)
    (hdisj : Disjoint A.accept A.reject) : A.IsNonAmbiguous := by
  have heval : ∀ (w : List α) (S : Set Q),
      S.Subsingleton → (A.toNFA.evalFrom S w).Subsingleton := by
    intro w
    induction w with
    | nil =>
      intro S hS
      simpa [NFA.evalFrom_nil] using hS
    | cons a x ih =>
      intro S hS
      rw [NFA.evalFrom_cons]
      refine ih _ ?_
      intro q₁ hq₁ q₂ hq₂
      rcases NFA.mem_stepSet.mp hq₁ with ⟨p₁, hp₁, hstep₁⟩
      rcases NFA.mem_stepSet.mp hq₂ with ⟨p₂, hp₂, hstep₂⟩
      have hp : p₁ = p₂ := hS hp₁ hp₂
      subst hp
      exact hstep p₁ a hstep₁ hstep₂
  rw [ThreeSortNFA.isNonAmbiguous_iff]
  intro w ⟨hacc, hrej⟩
  rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom] at hacc
  rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom] at hrej
  rcases hacc with ⟨t₁, ht₁acc, ht₁eval⟩
  rcases hrej with ⟨t₂, ht₂rej, ht₂eval⟩
  have heq : t₁ = t₂ := heval w A.start hstart ht₁eval ht₂eval
  subst heq
  exact Set.disjoint_left.mp hdisj ht₁acc ht₂rej

/-- Concrete 2-state `3NFA` on `Fin 2` (`0 --0--> 0 ∈ F₊`, `0 --1--> 1 ∈ F₋`, with `1` a
rejecting sink having no outgoing transitions). -/
@[expose]
def sinkCounterexampleNFA : ThreeSortNFA (Fin 2) (Fin 2) where
  step q s := {q' | (q = 0 ∧ s = 0 ∧ q' = 0) ∨ (q = 0 ∧ s = 1 ∧ q' = 1)}
  start := {0}
  accept := {0}
  reject := {1}

/-- `sinkCounterexampleNFA` is non-ambiguous (`L(A)_A ∩ L(A)_R = ∅`). -/
theorem sinkCounterexampleNFA_isNonAmbiguous : sinkCounterexampleNFA.IsNonAmbiguous := by
  refine isNonAmbiguous_of_deterministic sinkCounterexampleNFA Set.subsingleton_singleton ?_ ?_
  · intro q s q₁ h₁ q₂ h₂
    simp only [sinkCounterexampleNFA, Set.mem_ofPred_eq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases h₂ with ⟨_, h0, rfl⟩ | ⟨_, h1, rfl⟩
    · rfl
    · exact absurd h1 (by decide)
    · exact absurd h0 (by decide)
    · rfl
  · rw [Set.disjoint_left]
    intro q h1 h2
    simp only [sinkCounterexampleNFA, Set.mem_singleton_iff] at h1 h2
    exact absurd (h1.symm.trans h2) (by decide)

/-- Concrete 2-symbol sample `S⁺ = {[0]}, S⁻ = {[1]}` (no empty word). -/
def sinkCounterexampleSample : Sample (Fin 2) where
  pos := {[(0 : Fin 2)]}
  neg := {[(1 : Fin 2)]}

/-- Computable decidability of transitions for `sinkCounterexampleNFA`. -/
scoped instance instDecStepSink (q s : Fin 2) :
    DecidablePred (· ∈ sinkCounterexampleNFA.step q s) := by
  intro q'
  change Decidable ((q = 0 ∧ s = 0 ∧ q' = 0) ∨ (q = 0 ∧ s = 1 ∧ q' = 1))
  infer_instance

/-- Computable decidability of accepting states for `sinkCounterexampleNFA`. -/
scoped instance instDecAccSink : DecidablePred (· ∈ sinkCounterexampleNFA.accept) := by
  intro q
  change Decidable (q = 0)
  infer_instance

/-- Computable decidability of rejecting states for `sinkCounterexampleNFA`. -/
scoped instance instDecRejSink : DecidablePred (· ∈ sinkCounterexampleNFA.reject) := by
  intro q
  change Decidable (q = 1)
  infer_instance

/-- The 2-state sink example satisfies all standing assumptions (`NoEmptyWord`, `HasSingleStart`,
`IsConsistent`). -/
theorem sinkCounterexample_consistent :
    sinkCounterexampleSample.NoEmptyWord ∧
    sinkCounterexampleNFA.HasSingleStart 0 ∧
    sinkCounterexampleSample.IsConsistent sinkCounterexampleNFA := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Sample.noEmptyWord_iff]
    constructor <;> simp [sinkCounterexampleSample]
  · rw [ThreeSortNFA.hasSingleStart_iff]
    rfl
  · rw [Sample.isConsistent_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro q h1 h2
      simp only [sinkCounterexampleNFA, Set.mem_singleton_iff] at h1 h2
      exact absurd (h1.symm.trans h2) (by decide)
    · intro w hw
      simp only [sinkCounterexampleSample, Finset.mem_singleton] at hw
      subst hw
      constructor
      · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
        refine ⟨0, Set.mem_singleton 0, ?_⟩
        simp [sinkCounterexampleNFA, NFA.stepSet_singleton]
      · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
        rintro ⟨t, ht, heval⟩
        simp only [sinkCounterexampleNFA, Set.mem_singleton_iff] at ht
        subst ht
        simp [sinkCounterexampleNFA, NFA.stepSet_singleton] at heval
    · intro w hw
      simp only [sinkCounterexampleSample, Finset.mem_singleton] at hw
      subst hw
      constructor
      · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
        refine ⟨1, Set.mem_singleton 1, ?_⟩
        simp [sinkCounterexampleNFA, NFA.stepSet_singleton]
      · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
        rintro ⟨t, ht, heval⟩
        simp only [sinkCounterexampleNFA, Set.mem_singleton_iff] at ht
        subst ht
        simp [sinkCounterexampleNFA, NFA.stepSet_singleton] at heval

private theorem sink_pathFinset_card_00 :
    (pathFinset sinkCounterexampleNFA.toNFA 0 0 [(0 : Fin 2)]).card = 1 := by
  have hstep : (Finset.univ.filter (fun t : Fin 2 ↦ t ∈ sinkCounterexampleNFA.step 0 0)) = {0} := by
    ext t
    fin_cases t <;> simp [sinkCounterexampleNFA]
  have hsum :
      (pathFinset sinkCounterexampleNFA.toNFA 0 0 [(0 : Fin 2)]).card =
        ∑ _p ∈ pathFinset sinkCounterexampleNFA.toNFA 0 0 [(0 : Fin 2)], (1 : ℕ) := by
    simp
  rw [hsum, sum_pathFinset_cons]
  have h1 :
      ∑ t ∈ (Finset.univ.filter (fun t : Fin 2 ↦ t ∈ sinkCounterexampleNFA.step 0 0)).attach,
        ∑ _p ∈ pathFinset sinkCounterexampleNFA.toNFA t.1 0 [], (1 : ℕ) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin 2 ↦ t ∈ sinkCounterexampleNFA.step 0 0),
        (pathFinset sinkCounterexampleNFA.toNFA t 0 []).card := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.sum_attach _ (fun t ↦ (pathFinset sinkCounterexampleNFA.toNFA t 0 []).card)
  rw [h1, hstep]
  simp

/-- **Formalization Note 3 (Disproof of literal Definition 3 constraint, `main.tex:772-776`)**:
On the consistent 2-state `3NFA` `sinkCounterexampleNFA` with unit weights, the Section 3.3
derived `3_NPFA` has `0 < posDenom` at state `0`, satisfies the repaired stochastic equality `= 1`
at state `0`, yet strictly violates the literal Definition 3 constraint (where `Γ_{(f,+)}(0)` is
inside the double sum over `Q × Σ`, yielding a sum `> 1`). -/
theorem literal_def3_violated_by_section33 :
    let W := toNWFFA sinkCounterexampleNFA 0 sinkCounterexampleSample WeightConfig.unit
    let P := toNPFA W
    0 < posDenom W 0 ∧
    P.finalPosProb 0 + ∑ q' : Fin 2, ∑ s : Fin 2, P.transPosProb 0 s q' = 1 ∧
    ¬ P.IsLiteralDef3Stochastic := by
  let W := toNWFFA sinkCounterexampleNFA 0 sinkCounterexampleSample WeightConfig.unit
  let P := toNPFA W
  have h0acc : (0 : Fin 2) ∈ sinkCounterexampleNFA.accept := Set.mem_singleton 0
  have hfinal0 : W.finalPosWeight 0 = 1 := by
    dsimp only [W, toNWFFA]
    simp only [h0acc, ↓reduceIte, WeightConfig.unit_finalPosAccept, one_mul, freqFinalPosAccept,
      finalPathCount, sinkCounterexampleSample, Finset.sum_singleton, sink_pathFinset_card_00,
      Nat.cast_one]
  have hpos0 : 0 < posDenom W 0 := by
    unfold posDenom
    rw [hfinal0]
    have hnonneg : 0 ≤ ∑ s : Fin 2, ∑ q' : Fin 2, (W.transPosWeight 0 s q' : ℝ) := by positivity
    simp only [NNReal.coe_one]
    linarith
  have hrep : P.finalPosProb 0 + ∑ q' : Fin 2, ∑ s : Fin 2, P.transPosProb 0 s q' = 1 :=
    toNPFA_pos_sum_eq_one_of_pos W hpos0
  have hprobPos : 0 < P.finalPosProb 0 := by
    dsimp only [P, toNPFA]
    rw [hfinal0]
    simp only [NNReal.coe_one]
    exact div_pos zero_lt_one hpos0
  refine ⟨hpos0, hrep, ?_⟩
  rw [ThreeSortNPFA.isLiteralDef3Stochastic_iff]
  rintro ⟨hlit, _⟩
  have h0 := hlit 0
  rw [literal_def3_pos_sum_eq] at h0
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h0
  linarith

/-- **Formalization Note 4 (Disproof of universal stochasticity at inactive/sink states,
`main.tex:809-884`)**:
On the consistent 2-state `3NFA` `sinkCounterexampleNFA` (satisfying `NoEmptyWord`,
`HasSingleStart`, and `IsConsistent`) with unit weights, the rejecting sink state `1 ∈ F₋` has
`posDenom W 1 = 0`, so the Section 3.3 derived `3_NPFA` sums to `0 ≠ 1` at state `1` and does
not satisfy universal `IsStochastic`. -/
theorem section33_not_stochastic_at_reject_sink :
    let W := toNWFFA sinkCounterexampleNFA 0 sinkCounterexampleSample WeightConfig.unit
    let P := toNPFA W
    posDenom W 1 = 0 ∧
    P.finalPosProb 1 + ∑ q' : Fin 2, ∑ s : Fin 2, P.transPosProb 1 s q' = 0 ∧
    ¬ P.IsStochastic := by
  let W := toNWFFA sinkCounterexampleNFA 0 sinkCounterexampleSample WeightConfig.unit
  let P := toNPFA W
  have hdisj : Disjoint sinkCounterexampleNFA.accept sinkCounterexampleNFA.reject :=
    ((Sample.isConsistent_iff _ _).mp sinkCounterexample_consistent.2.2).1
  have hf1 : W.finalPosWeight 1 = 0 :=
    toNWFFA_finalPosWeight_eq_zero_of_mem_reject sinkCounterexampleNFA hdisj 0
      sinkCounterexampleSample WeightConfig.unit (Set.mem_singleton 1)
  have ht1 : ∀ s q', W.transPosWeight 1 s q' = 0 := by
    intro s q'
    apply toNWFFA_transPosWeight_eq_zero_of_not_step
    simp [sinkCounterexampleNFA]
  have hden0 : posDenom W 1 = 0 := by
    simp [posDenom, hf1, ht1]
  have hsum0 : P.finalPosProb 1 + ∑ q' : Fin 2, ∑ s : Fin 2, P.transPosProb 1 s q' = 0 :=
    toNPFA_pos_sum_eq_zero_of_zero W hden0
  refine ⟨hden0, hsum0, ?_⟩
  rw [toNPFA_isStochastic_iff]
  rintro ⟨hpos, _⟩
  linarith [hpos 1]

end Definition3Counterexamples

end Papers.arxiv_2401_01314
