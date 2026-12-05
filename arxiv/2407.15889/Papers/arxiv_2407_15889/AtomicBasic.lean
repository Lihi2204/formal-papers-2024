module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ji, Michael Li, Daniel Wang, "Periods
   and atomic firing sequences of parallel chip-firing games on directed graphs",
   arXiv:2407.15889, https://arxiv.org/abs/2407.15889. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15889.Cycles

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Atomic Firing Sequences: Basic Properties and Short Strings (`arXiv:2407.15889`)

Formalizes Section 4 (lines 830–1057) of David Ji, Michael Li, and Daniel Wang, *Periods and
atomic firing sequences of parallel chip-firing games on directed graphs* (`arXiv:2407.15889`),
covering binary firing sequences, string periodicity, Lemmas 4.1–4.3 (incl. Figure `\ref{11}`),
Examples 4.4–4.5, and `countOnes`, `lastOneIndex`, `trailingZeros` under standard Lean axioms on
canonical `Digraph` carriers (`parallelOrbit`, `parallelPeriod`, `parallelPeriodicOrbit`,
`parallelFire`).

## Source correspondence

- Sec. 4 defs (`832–835`): `firingSeq`, `firingSeqPrefix`, `atomicFiringSeq`,
  `HasAtomicFiringSeq`, `HasAtomicFiringSeqAny`, `IsPeriodicString`,
  `isPeriodicString_iff_replicate`, `HasPeriodicString`.
- Lemma 4.1 (`\label{notall0s}`, `836–843`): `not_atomicFiringSeq_allZeros_ge_two`.
- Lemma 4.2 (`\label{length1or2}`, Fig. `\ref{11}`, `847–905`):
  `exists_atomicFiringSeq_len_one_or_two`.
- Lemma 4.3 (`\label{non-periodic}`, `909–918`): `exists_firingSeqPrefix_cycle`.
- Example 4.4 (`\label{non-periodicexample}`, `920–1047`): `exampleNonPeriodic11000`.
- Invariants & Ex. 4.5 (`1052–1056`): `countOnes`, `lastOneIndex`, `trailingZeros`,
  `exampleInvariants_1010_111000`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_15889

/-! ### 1. Binary Firing Sequences and String Periodicity -/

section FiringSequences

variable {V : Type*}

/-- Infinite binary firing sequence `F₀(v), F₁(v), …` of `v` in the periodic regime. -/
noncomputable def firingSeq [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) : ℕ → Bool :=
  fun t ↦ decide (D.outDegree v ≤ D.parallelPeriodicOrbit c₀ t v)
/-- Definitional unfolding of `firingSeq`. -/
theorem firingSeq_def [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) :
    firingSeq D c₀ v = fun t ↦ decide (D.outDegree v ≤ D.parallelPeriodicOrbit c₀ t v) := by rfl
/-- Evaluation of `firingSeq` at round `t`. -/
@[simp] theorem firingSeq_apply [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) (t : ℕ) :
    firingSeq D c₀ v t = decide (D.outDegree v ≤ D.parallelPeriodicOrbit c₀ t v) := by rfl
/-- `firingSeq D c₀ v t = true` iff `v` fires at round `t` of the periodic regime. -/
theorem firingSeq_eq_true_iff [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) (t : ℕ) :
    firingSeq D c₀ v t = true ↔ D.parallelFire c₀ t v := by simp [Digraph.parallelFire_iff]
/-- `firingSeq D c₀ v t = false` iff `v` does not fire at round `t` of the periodic regime. -/
theorem firingSeq_eq_false_iff [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) (t : ℕ) :
    firingSeq D c₀ v t = false ↔ ¬ D.parallelFire c₀ t v := by simp [Digraph.parallelFire_iff]
/-- `firingSeq` is periodic with period `D.parallelPeriod c₀`. -/
theorem firingSeq_add_parallelPeriod [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) (t : ℕ) :
    firingSeq D c₀ v (t + D.parallelPeriod c₀) = firingSeq D c₀ v t := by
  simp [D.parallelPeriodicOrbit_add_parallelPeriod]

/-- Length-`ℓ` firing sequence `F₀(v) … F_{ℓ-1}(v)` of `v` in the periodic regime. -/
noncomputable def firingSeqPrefix [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V)
    (ℓ : ℕ) : List Bool :=
  List.ofFn fun t : Fin ℓ ↦ firingSeq D c₀ v t.val
/-- Definitional unfolding of `firingSeqPrefix`. -/
theorem firingSeqPrefix_def [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) (ℓ : ℕ) :
    firingSeqPrefix D c₀ v ℓ = List.ofFn fun t : Fin ℓ ↦ firingSeq D c₀ v t.val := by rfl
/-- Length of `firingSeqPrefix D c₀ v ℓ`. -/
@[simp] theorem firingSeqPrefix_length [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) (ℓ : ℕ) :
    (firingSeqPrefix D c₀ v ℓ).length = ℓ := by simp [firingSeqPrefix_def]
/-- Element access into `firingSeqPrefix D c₀ v ℓ`. -/
@[simp] theorem firingSeqPrefix_getElem [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V)
    (ℓ i : ℕ) (hi : i < (firingSeqPrefix D c₀ v ℓ).length) :
    (firingSeqPrefix D c₀ v ℓ)[i] = firingSeq D c₀ v i := by simp [firingSeqPrefix_def]
/-- Optional element access into `firingSeqPrefix D c₀ v ℓ`. -/
@[simp] theorem firingSeqPrefix_getElem? [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V)
    (ℓ i : ℕ) :
    (firingSeqPrefix D c₀ v ℓ)[i]? = if i < ℓ then some (firingSeq D c₀ v i) else none := by
  rw [firingSeqPrefix_def, List.getElem?_ofFn]; split_ifs <;> rfl
/-- Empty prefix at length `0`. -/
@[simp] theorem firingSeqPrefix_zero [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) :
    firingSeqPrefix D c₀ v 0 = [] := by simp [firingSeqPrefix_def]
/-- Extensional characterization of `firingSeqPrefix D c₀ v ℓ = s`. -/
theorem firingSeqPrefix_eq_iff [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) (ℓ : ℕ)
    (s : List Bool) :
    firingSeqPrefix D c₀ v ℓ = s ↔
      ℓ = s.length ∧ ∀ (i : ℕ) (_hi : i < s.length), firingSeq D c₀ v i = s[i] := by
  constructor
  · rintro rfl; exact ⟨(firingSeqPrefix_length D c₀ v ℓ).symm,
      fun i hi ↦ (firingSeqPrefix_getElem D c₀ v ℓ i hi).symm⟩
  · rintro ⟨rfl, h⟩
    refine List.ext_getElem (firingSeqPrefix_length D c₀ v s.length) fun i hi _ ↦ ?_
    rw [firingSeqPrefix_getElem]; exact h i (by simpa using hi)

/-- Atomic firing sequence of `v`: its firing sequence over one period `D.parallelPeriod c₀`. -/
noncomputable def atomicFiringSeq [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) : List Bool :=
  firingSeqPrefix D c₀ v (D.parallelPeriod c₀)
/-- Definitional unfolding of `atomicFiringSeq`. -/
theorem atomicFiringSeq_def [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) :
    atomicFiringSeq D c₀ v = firingSeqPrefix D c₀ v (D.parallelPeriod c₀) := by rfl
/-- Length of `atomicFiringSeq D c₀ v`. -/
@[simp] theorem atomicFiringSeq_length [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) :
    (atomicFiringSeq D c₀ v).length = D.parallelPeriod c₀ := by
  rw [atomicFiringSeq_def, firingSeqPrefix_length]
/-- Element access into `atomicFiringSeq D c₀ v`. -/
@[simp] theorem atomicFiringSeq_getElem [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) (i : ℕ)
    (hi : i < (atomicFiringSeq D c₀ v).length) :
    (atomicFiringSeq D c₀ v)[i] = firingSeq D c₀ v i := by simp [atomicFiringSeq_def]
/-- Optional element access into `atomicFiringSeq D c₀ v`. -/
@[simp] theorem atomicFiringSeq_getElem? [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V)
    (i : ℕ) : (atomicFiringSeq D c₀ v)[i]? =
      if i < D.parallelPeriod c₀ then some (firingSeq D c₀ v i) else none := by
  simp [atomicFiringSeq_def]
/-- Every atomic firing sequence has strictly positive length. -/
theorem atomicFiringSeq_length_pos [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V) :
    0 < (atomicFiringSeq D c₀ v).length := by
  rw [atomicFiringSeq_length]; exact D.parallelPeriod_pos c₀
/-- Rewriting `atomicFiringSeq` when `D.parallelPeriod c₀ = ℓ`. -/
theorem atomicFiringSeq_eq_firingSeqPrefix [Fintype V] (D : Digraph V) (c₀ : V → ℕ) (v : V)
    {ℓ : ℕ} (hℓ : D.parallelPeriod c₀ = ℓ) :
    atomicFiringSeq D c₀ v = firingSeqPrefix D c₀ v ℓ := by rw [atomicFiringSeq_def, hℓ]

end FiringSequences

/-- Binary string `s` is realizable as an atomic firing sequence on a strongly connected digraph. -/
def HasAtomicFiringSeq (s : List Bool) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (D : Digraph V) (c₀ : V → ℕ) (v : V),
    D.IsStronglyConnected ∧ atomicFiringSeq D c₀ v = s
/-- Definitional unfolding of `HasAtomicFiringSeq`. -/
theorem hasAtomicFiringSeq_def (s : List Bool) :
    HasAtomicFiringSeq s = ∃ (V : Type) (_ : Fintype V) (D : Digraph V) (c₀ : V → ℕ) (v : V),
      D.IsStronglyConnected ∧ atomicFiringSeq D c₀ v = s := by rfl
/-- Characterization of `HasAtomicFiringSeq`. -/
@[simp] theorem hasAtomicFiringSeq_iff (s : List Bool) :
    HasAtomicFiringSeq s ↔ ∃ (V : Type) (_ : Fintype V) (D : Digraph V) (c₀ : V → ℕ) (v : V),
      D.IsStronglyConnected ∧ atomicFiringSeq D c₀ v = s := by rfl

/-- Binary string `s` is realizable as an atomic firing sequence on some finite digraph. -/
def HasAtomicFiringSeqAny (s : List Bool) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (D : Digraph V) (c₀ : V → ℕ) (v : V), atomicFiringSeq D c₀ v = s
/-- Definitional unfolding of `HasAtomicFiringSeqAny`. -/
theorem hasAtomicFiringSeqAny_def (s : List Bool) :
    HasAtomicFiringSeqAny s = ∃ (V : Type) (_ : Fintype V) (D : Digraph V) (c₀ : V → ℕ) (v : V),
      atomicFiringSeq D c₀ v = s := by rfl
/-- Characterization of `HasAtomicFiringSeqAny`. -/
@[simp] theorem hasAtomicFiringSeqAny_iff (s : List Bool) :
    HasAtomicFiringSeqAny s ↔ ∃ (V : Type) (_ : Fintype V) (D : Digraph V) (c₀ : V → ℕ) (v : V),
      atomicFiringSeq D c₀ v = s := by rfl
/-- Strong-connectivity realizability implies general realizability. -/
theorem HasAtomicFiringSeq.hasAtomicFiringSeqAny {s : List Bool} (h : HasAtomicFiringSeq s) :
    HasAtomicFiringSeqAny s := by
  obtain ⟨V, inst, D, c₀, v, -, hs⟩ := h; exact ⟨V, inst, D, c₀, v, hs⟩

/-- `s` is periodic with period `k` iff `1 ≤ k ≤ s.length / 2`, `k ∣ s.length`, and shifts by `k`
preserve entries. -/
def IsPeriodicString (s : List Bool) (k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ s.length / 2 ∧ k ∣ s.length ∧ ∀ i : ℕ, i + k < s.length → s[i]? = s[i + k]?
/-- Definitional unfolding of `IsPeriodicString`. -/
theorem isPeriodicString_def (s : List Bool) (k : ℕ) :
    IsPeriodicString s k = (1 ≤ k ∧ k ≤ s.length / 2 ∧ k ∣ s.length ∧
      ∀ i : ℕ, i + k < s.length → s[i]? = s[i + k]?) := by rfl
/-- Characterization of `IsPeriodicString`. -/
@[simp] theorem isPeriodicString_iff (s : List Bool) (k : ℕ) :
    IsPeriodicString s k ↔ 1 ≤ k ∧ k ≤ s.length / 2 ∧ k ∣ s.length ∧
      ∀ i : ℕ, i + k < s.length → s[i]? = s[i + k]? := by rfl

private lemma flatten_replicate_getElem? {α : Type*} (m : ℕ) (w : List α) (i : ℕ) :
    (List.replicate m w).flatten[i]? = if i < m * w.length then w[i % w.length]? else none := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hi : i < w.length
    · have him : i < (m + 1) * w.length := by nlinarith
      rw [List.getElem?_append_left hi, Nat.mod_eq_of_lt hi,
        ite_eq_left_iff.mpr fun h ↦ absurd him h]
    · have hi_le : w.length ≤ i := Nat.le_of_not_lt hi
      rw [List.getElem?_append_right hi_le, ih (i - w.length)]
      by_cases hij : i - w.length < m * w.length <;>
        simp [hij, show i < (m + 1) * w.length ↔ i - w.length < m * w.length by
          rw [Nat.succ_mul]; omega, (Nat.mod_eq_sub_mod hi_le).symm]

private lemma getElem?_eq_mod_of_periodic {s : List Bool} {k : ℕ} (hk : 1 ≤ k)
    (hper : ∀ i : ℕ, i + k < s.length → s[i]? = s[i + k]?) :
    ∀ i : ℕ, i < s.length → s[i]? = s[i % k]? := by
  intro i; induction i using Nat.strongRecOn with | ind i ih =>
  intro hi; by_cases hik : i < k
  · rw [Nat.mod_eq_of_lt hik]
  · have hk_le : k ≤ i := Nat.le_of_not_lt hik
    have hstep := hper (i - k) (by omega); rw [Nat.sub_add_cancel hk_le] at hstep
    rw [← hstep, ih (i - k) (by omega) (by omega), Nat.mod_eq_sub_mod hk_le]

/-- `IsPeriodicString s k` iff `1 ≤ k` and `s` is `m ≥ 2` concatenated copies of a length-`k`
string `w`. -/
theorem isPeriodicString_iff_replicate (s : List Bool) (k : ℕ) :
    IsPeriodicString s k ↔ 1 ≤ k ∧ ∃ m : ℕ, 2 ≤ m ∧ ∃ w : List Bool, w.length = k ∧
      s = (List.replicate m w).flatten := by
  constructor
  · rintro ⟨hk, hk_half, ⟨m, hm⟩, hper⟩
    have h2k : 2 * k ≤ k * m := by rw [← hm]; omega
    have hm2 : 2 ≤ m := by nlinarith
    have hlen_take : (s.take k).length = k := by rw [List.length_take]; omega
    refine ⟨hk, m, hm2, s.take k, hlen_take, List.ext_getElem? fun i ↦ ?_⟩
    rw [flatten_replicate_getElem? m (s.take k) i, hlen_take, mul_comm m k, ← hm]
    by_cases hi : i < s.length
    · simp only [hi, ↓reduceIte, getElem?_eq_mod_of_periodic hk hper i hi]
      exact (List.getElem?_take_of_lt (Nat.mod_lt i (by omega))).symm
    · simp [hi]
  · rintro ⟨hk, m, hm, w, hw, rfl⟩
    have hlen : (List.replicate m w).flatten.length = m * k := by simp [hw]
    refine ⟨hk, by have : 2 * k ≤ m * k := Nat.mul_le_mul_right k hm; rw [hlen]; omega,
      ⟨m, by rw [hlen, Nat.mul_comm]⟩, fun i hi ↦ ?_⟩
    rw [hlen] at hi; rw [flatten_replicate_getElem? m w i, flatten_replicate_getElem? m w (i + k)]
    simp [hw, show i < m * k by omega, hi, Nat.add_mod_right]

/-- `s` is periodic if it admits some period `k`. -/
def HasPeriodicString (s : List Bool) : Prop := ∃ k, IsPeriodicString s k
/-- Definitional unfolding of `HasPeriodicString`. -/
theorem hasPeriodicString_def (s : List Bool) :
    HasPeriodicString s = ∃ k, IsPeriodicString s k := by rfl
/-- Characterization of `HasPeriodicString`. -/
@[simp] theorem hasPeriodicString_iff (s : List Bool) :
    HasPeriodicString s ↔ ∃ k, IsPeriodicString s k := by rfl

/-! ### 2. All-Zero Exclusion and Short Strings (Lemmas 4.1 and 4.2) -/

/-- **Lemma 4.1**: no all-`false` binary string of length `≥ 2` can be the
atomic firing sequence of a vertex in a strongly connected finite digraph. -/
theorem not_atomicFiringSeq_allZeros_ge_two {s : List Bool} (hlen : 2 ≤ s.length)
    (hall : ∀ b ∈ s, b = false) {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsStronglyConnected) (c₀ : V → ℕ) (v : V) :
    atomicFiringSeq D c₀ v ≠ s := by
  intro heq
  have hlen_eq : D.parallelPeriod c₀ = s.length := by
    have := congrArg List.length heq; rwa [atomicFiringSeq_length] at this
  have hfc_pos : 0 < D.parallelFireCount c₀ v :=
    stronglyConnected_fireCount_pos_of_one_lt_period hD c₀ (by omega) v
  have hfc_ne : ¬ D.parallelFireCountWindow c₀ (D.parallelPeriod c₀) v = 0 := by
    rw [← D.parallelFireCount_def]; omega
  rw [D.parallelFireCountWindow_eq_zero_iff] at hfc_ne
  push Not at hfc_ne; obtain ⟨t, ht_lt, ht_fire⟩ := hfc_ne
  have htrue : (atomicFiringSeq D c₀ v)[t]'(by simp [ht_lt]) = true := by
    rw [atomicFiringSeq_getElem]; exact (firingSeq_eq_true_iff D c₀ v t).mpr ht_fire
  have hfalse : s[t]'(hlen_eq ▸ ht_lt) = false := hall _ (List.getElem_mem (hlen_eq ▸ ht_lt))
  have hget := congrArg (fun l : List Bool ↦ l[t]?) heq
  rw [List.getElem?_eq_getElem (by simp [ht_lt]), List.getElem?_eq_getElem (hlen_eq ▸ ht_lt),
    htrue, hfalse] at hget; simp at hget

private lemma directedCycle_const_atomicFiringSeq {k : ℕ} (hk : k ≤ 1) (v : Fin 3) :
    atomicFiringSeq (directedCycle 3) (fun _ ↦ k) v = [decide (1 ≤ k)] := by
  have horb : ∀ t : ℕ, ∀ w : Fin 3, (directedCycle 3).parallelOrbit (fun _ ↦ k) t w = k :=
    fun t w ↦ directedCycle_parallelOrbit_of_le_one (by omega : 2 ≤ 3) (fun _ ↦ hk) t w
  have hper : ∀ t ≥ 0, (directedCycle 3).parallelOrbit (fun _ ↦ k) (t + 1) =
      (directedCycle 3).parallelOrbit (fun _ ↦ k) t := fun t _ ↦ by ext w; rw [horb, horb]
  have hpre : (directedCycle 3).parallelPreperiod (fun _ ↦ k) = 0 :=
    Nat.eq_zero_of_le_zero ((directedCycle 3).parallelPreperiod_le_of_periodic Nat.one_pos hper)
  have hT : (directedCycle 3).parallelPeriod (fun _ ↦ k) = 1 :=
    (directedCycle 3).parallelPeriod_eq_of_periodic Nat.one_pos hper fun _ hT' _ ↦ hT'
  rw [atomicFiringSeq_eq_firingSeqPrefix _ _ _ hT]
  refine (firingSeqPrefix_eq_iff _ _ _ 1 [decide (1 ≤ k)]).mpr ⟨rfl, fun i hi ↦ ?_⟩
  simp only [List.length_cons, List.length_nil, zero_add] at hi; obtain rfl : i = 0 := by omega
  rw [firingSeq_apply, directedCycle_outDegree (by omega : 2 ≤ 3),
    Digraph.parallelPeriodicOrbit_def, hpre, zero_add, horb]; rfl

private lemma directedCycle4_alt_atomicFiringSeq (v : Fin 4) :
    atomicFiringSeq (directedCycle 4) ![1, 0, 1, 0] v =
      if v.val % 2 = 0 then [true, false] else [false, true] := by
  let c₄ : Fin 4 → ℕ := ![1, 0, 1, 0]
  have hc₄_val : ∀ w : Fin 4, c₄ w = if w.val % 2 = 0 then 1 else 0 := fun w ↦ by
    fin_cases w <;> rfl
  have horb : ∀ t : ℕ, ∀ w : Fin 4,
      (directedCycle 4).parallelOrbit c₄ t w = if (w.val + t) % 2 = 0 then 1 else 0 := fun t w ↦ by
    rw [directedCycle_parallelOrbit_of_le_one (by omega : 2 ≤ 4)
      (fun u ↦ by rw [hc₄_val]; split_ifs <;> omega) t w, hc₄_val]
    dsimp only; rw [Nat.mod_mod_of_dvd _ (by decide)]
  have hper : ∀ t ≥ 0, (directedCycle 4).parallelOrbit c₄ (t + 2) =
      (directedCycle 4).parallelOrbit c₄ t := fun t _ ↦ by
    ext w; rw [horb, horb, show (w.val + (t + 2)) % 2 = (w.val + t) % 2 by omega]
  have hpre : (directedCycle 4).parallelPreperiod c₄ = 0 :=
    Nat.eq_zero_of_le_zero ((directedCycle 4).parallelPreperiod_le_of_periodic (by omega) hper)
  have hT : (directedCycle 4).parallelPeriod c₄ = 2 := by
    refine (directedCycle 4).parallelPeriod_eq_of_periodic (by omega) hper fun T' hT' hper' ↦ ?_
    by_contra hlt; obtain rfl : T' = 1 := by omega
    have h0 := congrFun (hper' 0 (Nat.le_refl 0)) 0; rw [zero_add, horb, horb] at h0; simp at h0
  rw [atomicFiringSeq_eq_firingSeqPrefix _ _ _ hT]
  split_ifs with hv <;> refine (firingSeqPrefix_eq_iff _ _ _ 2 _).mpr ⟨rfl, fun i hi ↦ ?_⟩ <;>
    · simp only [List.length_cons, List.length_nil] at hi
      rw [firingSeq_apply, directedCycle_outDegree (by omega : 2 ≤ 4),
        Digraph.parallelPeriodicOrbit_def, hpre, zero_add, horb]
      interval_cases i <;> simp [hv, show (v.val + 1) % 2 = 0 ↔ ¬ v.val % 2 = 0 by omega]

private def fig11Digraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 0)

private lemma fig11Digraph_outDegree (v : Fin 4) :
    fig11Digraph.outDegree v = if v = 1 then 2 else 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, Fin.sum_univ_four]
  fin_cases v <;> simp [fig11Digraph]

private lemma fig11Digraph_isStronglyConnected : fig11Digraph.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  obtain ⟨h01, h12, h13, h20, h30⟩ : fig11Digraph.Adj 0 1 ∧ fig11Digraph.Adj 1 2 ∧
      fig11Digraph.Adj 1 3 ∧ fig11Digraph.Adj 2 0 ∧ fig11Digraph.Adj 3 0 := by
    simp [fig11Digraph]
  intro u v; refine Relation.ReflTransGen.trans (b := 0) ?_ ?_
  · fin_cases u <;>
      [exact .refl; exact .head h12 (.single h20); exact .single h20; exact .single h30]
  · fin_cases v <;>
      [exact .refl; exact .single h01; exact .head h01 (.single h12); exact .head h01 (.single h13)]

private lemma fig11Digraph_parallelStep (c : Fin 4 → ℕ) :
    fig11Digraph.parallelStep c =
      ![(if 1 ≤ c 0 then c 0 - 1 else c 0) +
          ((if 1 ≤ c 2 then 1 else 0) + (if 1 ≤ c 3 then 1 else 0)),
        (if 2 ≤ c 1 then c 1 - 2 else c 1) + (if 1 ≤ c 0 then 1 else 0),
        (if 1 ≤ c 2 then c 2 - 1 else c 2) + (if 2 ≤ c 1 then 1 else 0),
        (if 1 ≤ c 3 then c 3 - 1 else c 3) + (if 2 ≤ c 1 then 1 else 0)] := by
  classical
  ext v; rw [Digraph.parallelStep_apply, fig11Digraph_outDegree v, Finset.sum_filter,
    Fin.sum_univ_four]; simp_rw [fig11Digraph_outDegree]; fin_cases v <;> simp [fig11Digraph]

private lemma fig11Digraph_atomicFiringSeq :
    atomicFiringSeq fig11Digraph ![2, 2, 0, 0] 0 = [true, true] := by
  have h1 : fig11Digraph.parallelOrbit ![2, 2, 0, 0] 1 = ![1, 1, 1, 1] := by
    rw [Digraph.parallelOrbit_succ, Digraph.parallelOrbit_zero, fig11Digraph_parallelStep]
    ext v; fin_cases v <;> simp
  have h2 : fig11Digraph.parallelOrbit ![2, 2, 0, 0] 2 = ![2, 2, 0, 0] := by
    rw [Digraph.parallelOrbit_succ, h1, fig11Digraph_parallelStep]; ext v; fin_cases v <;> simp
  have hper : ∀ t ≥ 0, fig11Digraph.parallelOrbit ![2, 2, 0, 0] (t + 2) =
      fig11Digraph.parallelOrbit ![2, 2, 0, 0] t := fun t _ ↦ by
    rw [Nat.add_comm t 2, Digraph.parallelOrbit_add, h2]
  have hpre : fig11Digraph.parallelPreperiod ![2, 2, 0, 0] = 0 :=
    Nat.eq_zero_of_le_zero (fig11Digraph.parallelPreperiod_le_of_periodic (by omega) hper)
  have hT : fig11Digraph.parallelPeriod ![2, 2, 0, 0] = 2 := by
    refine fig11Digraph.parallelPeriod_eq_of_periodic (by omega) hper fun T' hT' hper' ↦ ?_
    by_contra hlt; obtain rfl : T' = 1 := by omega
    have h0 := congrFun (hper' 0 (Nat.le_refl 0)) 0
    rw [zero_add, Digraph.parallelOrbit_zero, h1] at h0; simp at h0
  rw [atomicFiringSeq_eq_firingSeqPrefix _ _ _ hT]
  refine (firingSeqPrefix_eq_iff _ _ _ 2 [true, true]).mpr ⟨rfl, fun i hi ↦ ?_⟩
  rw [firingSeq_apply, fig11Digraph_outDegree, Digraph.parallelPeriodicOrbit_def, hpre, zero_add]
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> [rw [Digraph.parallelOrbit_zero]; rw [h1]] <;> simp

/-- **Lemma 4.2**: every binary string `s` of length `1` or `2` other than
`[false, false]` (`00`) is the atomic firing sequence of a vertex in some strongly connected
parallel chip-firing game. -/
theorem exists_atomicFiringSeq_len_one_or_two {s : List Bool}
    (hlen : s.length = 1 ∨ s.length = 2) (hne : s ≠ [false, false]) :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V) (c₀ : V → ℕ) (v : V),
      D.IsStronglyConnected ∧ atomicFiringSeq D c₀ v = s := by
  rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at hlen
  · cases a
    · exact ⟨Fin 3, inferInstance, directedCycle 3, 0, 0,
        directedCycle_isStronglyConnected (by omega),
        directedCycle_const_atomicFiringSeq (k := 0) (Nat.zero_le 1) 0⟩
    · refine ⟨Fin 3, inferInstance, directedCycle 3, ![1, 1, 1], 0,
        directedCycle_isStronglyConnected (by omega), ?_⟩
      rw [show (![1, 1, 1] : Fin 3 → ℕ) = fun _ ↦ 1 from by ext v; fin_cases v <;> rfl]
      exact directedCycle_const_atomicFiringSeq (k := 1) le_rfl 0
  · cases a <;> cases b
    · exact absurd rfl hne
    · exact ⟨Fin 4, inferInstance, directedCycle 4, ![1, 0, 1, 0], 1,
        directedCycle_isStronglyConnected (by omega),
        by simpa using directedCycle4_alt_atomicFiringSeq 1⟩
    · exact ⟨Fin 4, inferInstance, directedCycle 4, ![1, 0, 1, 0], 0,
        directedCycle_isStronglyConnected (by omega),
        by simpa using directedCycle4_alt_atomicFiringSeq 0⟩
    · exact ⟨Fin 4, inferInstance, fig11Digraph, ![2, 2, 0, 0], 0,
        fig11Digraph_isStronglyConnected, fig11Digraph_atomicFiringSeq⟩
  · simp at hlen

/-! ### 3. Directed-Cycle Realization for Non-Periodic Strings (Lemma 4.3 & Example 4.4) -/

private lemma directedCycle_prefix_and_period {s : List Bool} (hlen : 3 ≤ s.length) :
    let c₀ : Fin s.length → ℕ := fun i ↦ if s[i.val] then 1 else 0
    firingSeqPrefix (directedCycle s.length) c₀ ⟨0, by omega⟩ s.length = s ∧
      (¬ HasPeriodicString s → (directedCycle s.length).parallelPeriod c₀ = s.length) := by
  intro c₀
  have hc₀ : ∀ v : Fin s.length, c₀ v ≤ 1 := fun v ↦ by dsimp [c₀]; split_ifs <;> omega
  have horb : ∀ t : ℕ, ∀ v : Fin s.length, (directedCycle s.length).parallelOrbit c₀ t v =
      c₀ ⟨(v.val + t) % s.length, Nat.mod_lt _ (by omega)⟩ :=
    fun t v ↦ directedCycle_parallelOrbit_of_le_one (by omega : 2 ≤ s.length) hc₀ t v
  have hper_len : ∀ t ≥ 0, (directedCycle s.length).parallelOrbit c₀ (t + s.length) =
      (directedCycle s.length).parallelOrbit c₀ t := fun t _ ↦ by
    ext v; rw [horb, horb]; congr 1
    exact Fin.ext (by dsimp only; rw [← Nat.add_assoc, Nat.add_mod_right])
  have hpre : (directedCycle s.length).parallelPreperiod c₀ = 0 := Nat.eq_zero_of_le_zero
    ((directedCycle s.length).parallelPreperiod_le_of_periodic (by omega) hper_len)
  have hpref : firingSeqPrefix (directedCycle s.length) c₀ ⟨0, by omega⟩ s.length = s := by
    refine (firingSeqPrefix_eq_iff _ _ _ s.length s).mpr ⟨rfl, fun i hi ↦ ?_⟩
    rw [firingSeq_apply, directedCycle_outDegree (by omega : 2 ≤ s.length),
      Digraph.parallelPeriodicOrbit_def, hpre, zero_add, horb]
    dsimp only [c₀]; simp only [Nat.zero_add, Nat.mod_eq_of_lt hi]; cases s[i] <;> rfl
  refine ⟨hpref, fun hnp ↦ ?_⟩
  set T := (directedCycle s.length).parallelPeriod c₀
  have hT_pos : 0 < T := (directedCycle s.length).parallelPeriod_pos c₀
  have hdvd : T ∣ s.length :=
    (directedCycle s.length).parallelPeriod_dvd_of_periodic (by omega) hper_len
  by_contra hne
  have hT_lt : T < s.length := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
  obtain ⟨m, hm⟩ := hdvd; have hm2 : 2 ≤ m := by nlinarith
  have h2T : 2 * T ≤ T * m := by nlinarith
  have hT_half : T ≤ s.length / 2 := by omega
  apply hnp; refine ⟨T, hT_pos, hT_half, ⟨m, hm⟩, fun i hi ↦ ?_⟩
  have hper_T : (directedCycle s.length).parallelOrbit c₀ (i + T) ⟨0, by omega⟩ =
      (directedCycle s.length).parallelOrbit c₀ i ⟨0, by omega⟩ :=
    congrFun ((directedCycle s.length).parallelOrbit_add_parallelPeriod_of_le c₀
      (show (directedCycle s.length).parallelPreperiod c₀ ≤ i by omega)) ⟨0, by omega⟩
  rw [horb, horb] at hper_T; simp only [c₀, Nat.zero_add, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt (by omega : i < s.length)] at hper_T
  rw [List.getElem?_eq_getElem (by omega : i < s.length), List.getElem?_eq_getElem hi]
  cases hsi : s[i] <;> cases hsik : s[i + T] <;> simp_all

/-- **Lemma 4.3**: for `3 ≤ s.length`, `directedCycle s.length` has an
initial configuration realizing `s` as vertex `0`'s length-`s.length` firing sequence, and hence as
its atomic firing sequence whenever `s` is not periodic. -/
theorem exists_firingSeqPrefix_cycle {s : List Bool} (hlen : 3 ≤ s.length) :
    ∃ c₀ : Fin s.length → ℕ,
      (directedCycle s.length).IsStronglyConnected ∧
        firingSeqPrefix (directedCycle s.length) c₀ ⟨0, by omega⟩ s.length = s ∧
        (¬ HasPeriodicString s →
          atomicFiringSeq (directedCycle s.length) c₀ ⟨0, by omega⟩ = s) := by
  let c₀ : Fin s.length → ℕ := fun i ↦ if s[i.val] then 1 else 0
  obtain ⟨hpref, hper⟩ := directedCycle_prefix_and_period hlen
  refine ⟨c₀, directedCycle_isStronglyConnected (by omega), hpref, fun hnp ↦ ?_⟩
  rw [atomicFiringSeq_eq_firingSeqPrefix _ _ _ (hper hnp), hpref]

/-- **Example 4.4**: `s = 11000` is non-periodic, `directedCycle 5`
with `![1, 1, 0, 0, 0]` has period `5`, and vertex `0` has atomic firing sequence `s`. -/
theorem exampleNonPeriodic11000 :
    let s := [true, true, false, false, false]
    ¬ HasPeriodicString s ∧
      (directedCycle 5).parallelPeriod ![1, 1, 0, 0, 0] = 5 ∧
      atomicFiringSeq (directedCycle 5) ![1, 1, 0, 0, 0] 0 = s := by
  intro s
  have hnp : ¬ HasPeriodicString s := by
    rintro ⟨k, hk1, hk2, hdvd, hper⟩
    have hk_le : k ≤ 2 := by simpa [s] using hk2
    interval_cases k
    · exact absurd (hper 1 (by simp [s])) (by simp [s])
    · simp [s] at hdvd
  have hc_eq : (fun i : Fin s.length ↦ if s[i.val] then 1 else 0) = ![1, 1, 0, 0, 0] := by
    ext i; fin_cases i <;> rfl
  obtain ⟨hpref, hper⟩ := directedCycle_prefix_and_period (s := s) (by simp [s])
  have hper5 : (directedCycle 5).parallelPeriod ![1, 1, 0, 0, 0] = 5 := by
    have h := hper hnp; rwa [hc_eq] at h
  refine ⟨hnp, hper5, ?_⟩; rw [atomicFiringSeq_eq_firingSeqPrefix _ _ _ hper5, ← hc_eq]; exact hpref

/-! ### 4. String Invariants and Example 4.5 -/

/-- Number `n(s)` of `true` (`1`) entries in `s`. -/
def countOnes (s : List Bool) : ℕ := s.count true
/-- Definitional unfolding of `countOnes`. -/
theorem countOnes_def (s : List Bool) : countOnes s = s.count true := by rfl
/-- `countOnes s` is strictly positive iff `true ∈ s`. -/
@[simp] theorem countOnes_pos_iff (s : List Bool) : 0 < countOnes s ↔ true ∈ s := by
  rw [countOnes_def, List.count_pos_iff]
/-- `countOnes s = 0` iff `true ∉ s`. -/
@[simp] theorem countOnes_eq_zero_iff (s : List Bool) : countOnes s = 0 ↔ true ∉ s := by
  rw [countOnes_def, List.count_eq_zero]

private lemma getElem_ne_of_lt_idxOf {α : Type*} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l : List α) (i : ℕ) (_hi : i < l.length), i < l.idxOf x → l[i] ≠ x
  | [], _, hi, _ => by simp at hi
  | _ :: _, 0, _, hlt => by
    simp only [List.idxOf_cons] at hlt; split_ifs at hlt with h <;> [omega; simp_all]
  | _ :: l, i + 1, hi, hlt => by
    simp only [List.idxOf_cons] at hlt
    split_ifs at hlt with h
    · omega
    · exact getElem_ne_of_lt_idxOf x l i (by simpa using hi) (by omega)

/-- Index `k(s)` of the last `true` (`1`) entry in `s` (`0` when `true ∉ s`). -/
def lastOneIndex (s : List Bool) : ℕ :=
  if true ∈ s then s.length - 1 - s.reverse.idxOf true else 0
/-- Definitional unfolding of `lastOneIndex`. -/
theorem lastOneIndex_def (s : List Bool) :
    lastOneIndex s = if true ∈ s then s.length - 1 - s.reverse.idxOf true else 0 := by rfl
/-- When `true ∉ s`, `lastOneIndex s = 0`. -/
@[simp] theorem lastOneIndex_of_notMem {s : List Bool} (hs : true ∉ s) : lastOneIndex s = 0 := by
  simp [lastOneIndex_def, hs]
/-- When `true ∈ s`, `lastOneIndex s < s.length`. -/
theorem lastOneIndex_lt {s : List Bool} (hs : true ∈ s) : lastOneIndex s < s.length := by
  have hpos : 0 < s.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hs)
  rw [lastOneIndex_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]; omega
/-- When `true ∈ s`, `s[lastOneIndex s] = true`. -/
@[simp] theorem lastOneIndex_getElem {s : List Bool} (hs : true ∈ s) :
    s[lastOneIndex s]'(lastOneIndex_lt hs) = true := by
  have hrev_get := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_reverse.mpr hs))
  rw [List.getElem_reverse] at hrev_get; simpa [lastOneIndex_def, hs] using hrev_get
/-- Every entry strictly after `lastOneIndex s` in `s` is `false`. -/
theorem eq_false_of_lastOneIndex_lt {s : List Bool} (hs : true ∈ s) {j : ℕ}
    (hj_gt : lastOneIndex s < j) (hj_lt : j < s.length) : s[j] = false := by
  have hidx_lt : s.reverse.idxOf true < s.length := by
    simpa using List.idxOf_lt_length_of_mem (List.mem_reverse.mpr hs)
  rw [lastOneIndex_def, ite_eq_left_iff.mpr (fun h ↦ absurd hs h)] at hj_gt
  set r := s.length - 1 - j
  have hne := getElem_ne_of_lt_idxOf true s.reverse r (by simp [r]; omega) (by omega)
  rw [List.getElem_reverse] at hne
  simp only [show s.length - 1 - r = j by omega] at hne; exact Bool.eq_false_iff.mpr hne
/-- Combined specification of `lastOneIndex s` when `true ∈ s`. -/
theorem lastOneIndex_spec {s : List Bool} (hs : true ∈ s) :
    lastOneIndex s < s.length ∧ s[lastOneIndex s]'(lastOneIndex_lt hs) = true ∧
      ∀ (j : ℕ) (_hj_gt : lastOneIndex s < j) (hj_lt : j < s.length), s[j] = false :=
  ⟨lastOneIndex_lt hs, lastOneIndex_getElem hs, fun _ ↦ eq_false_of_lastOneIndex_lt hs⟩

/-- Number `d(s)` of trailing `false` (`0`) entries in `s`. -/
def trailingZeros (s : List Bool) : ℕ := s.length - 1 - lastOneIndex s
/-- Definitional unfolding of `trailingZeros`. -/
theorem trailingZeros_def (s : List Bool) :
    trailingZeros s = s.length - 1 - lastOneIndex s := by rfl
/-- Partition identity `k(s) + d(s) + 1 = ℓ(s)` when `true ∈ s`. -/
@[simp] theorem lastOneIndex_add_trailingZeros {s : List Bool} (hs : true ∈ s) :
    lastOneIndex s + trailingZeros s + 1 = s.length := by
  have hlt := lastOneIndex_lt hs; rw [trailingZeros_def]; omega

/-- **Example 4.5** (`sn-article.tex:1054–1056`): string invariants `(n(s), k(s), d(s))` equal
`(2, 2, 1)` for `s = 1010` and `(3, 2, 3)` for `s = 111000`. -/
theorem exampleInvariants_1010_111000 :
    countOnes [true, false, true, false] = 2 ∧ lastOneIndex [true, false, true, false] = 2 ∧
      trailingZeros [true, false, true, false] = 1 ∧
      countOnes [true, true, true, false, false, false] = 3 ∧
      lastOneIndex [true, true, true, false, false, false] = 2 ∧
      trailingZeros [true, true, true, false, false, false] = 3 := by decide

end Papers.arxiv_2407_15889
