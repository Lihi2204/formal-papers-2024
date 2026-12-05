module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.Transducer
public import Papers.arxiv_2412_11319.Defs
public import TauCeti.Computability.AutomaticSequence

import PaperLib.Computability.AutomaticSequence.UniformMorphism
import TauCeti.Computability.AutomaticSequence.Kernel

/-!
# Infinite and Truncated Ratio Transducers

This module formalizes the 1-uniform ratio transducer construction from Section 5 of Miska,
Sobolewski, and Ulas (`arXiv:2412.11319v2`): the infinite ratio transducer `𝒯` instantiated as a
`Computability.UniformTransducer` acting on pairs of universal ratios `(X, Y) ∈ ℚ(a, b) × ℚ(a, b)`,
its shortest-path distance truncation `𝒯_c`, constructive `k`-automaticity of `𝒯_c(v)` and
`metaFibRatRatio u` from finite state reachability, and exact agreement with `metaFibRatRatio u`
on the shifted binary sequence `k ↦ u (k + 3)` whenever `resetSet u` has bounded gaps `≤ c` and
`1 ∉ resetSet u`.

## Main declarations

* `ratioTransducerInit`, `ratioTransducerStep`, `ratioUniformTransducer`, `ratioTransducerState`,
  `ratioTransducerRun`, `ratioTransducerState_eq_stateAt`, `ratioTransducerRun_eq_transduce`,
  `ratioTransducerState_shift_three`, `ratioTransducerRun_shift_three`,
  `ratioTransducerStep_zero_one_zero`, `ratioTransducerWordEval`, `ratioTransducerWordEval_eq_eval`,
  `ratioTransducerDist`: infinite `1`-uniform ratio transducer `𝒯`, reset under input
  `(0, 1, 0)`, and shortest-path distance from the initial state `(1, a + b)`.
* `truncatedRatioTransducerStep`, `truncatedRatioUniformTransducer`,
  `truncatedRatioTransducerState`, `truncatedRatioTransducerRun`,
  `truncatedRatioTransducerState_eq_stateAt`, `truncatedRatioTransducerRun_eq_transduce`,
  `finite_ratioTransducerDist_le`, `ncard_ratioTransducerDist_le`,
  `range_truncatedRatioTransducerState_subset`, `isAutomatic_truncatedRatioTransducerRun`,
  `truncatedRatioTransducerState_shift_three_eq`, `truncatedRatioTransducerRun_shift_three_eq`,
  `isAutomatic_metaFibRatRatio_of_transducer`, `counterexample_truncatedRatioTransducerRun_one_mem`:
  finite truncated `1`-uniform transducer `𝒯_c`, state-space finiteness and bound `≤ 2 ^ c - 1`,
  constructive automaticity transfer via the finite invariant state subtype, exact equality
  `𝒯_c(ũ) = h` under bounded reset gaps, and `c = 2` sharpness counterexample.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`, Section 5
  `\label{sec:construction}`, lines 369–386): `ratioTransducerInit`, `ratioTransducerStep`,
  `ratioUniformTransducer`, `ratioTransducerState`, `ratioTransducerRun`,
  `ratioTransducerState_shift_three`, `ratioTransducerRun_shift_three`,
  `ratioTransducerStep_zero_one_zero`, `ratioTransducerWordEval`, `ratioTransducerDist`,
  `truncatedRatioTransducerStep`, `truncatedRatioUniformTransducer`,
  `truncatedRatioTransducerState`, `truncatedRatioTransducerRun`, `finite_ratioTransducerDist_le`,
  `ncard_ratioTransducerDist_le`, `range_truncatedRatioTransducerState_subset`,
  `isAutomatic_truncatedRatioTransducerRun`, `truncatedRatioTransducerState_shift_three_eq`,
  `truncatedRatioTransducerRun_shift_three_eq`, `isAutomatic_metaFibRatRatio_of_transducer`,
  `counterexample_truncatedRatioTransducerRun_one_mem`.

## Formalization notes

* Unlike Proposition 4.2 (which holds unconditionally for `c ≥ 3`), the Section 5 equality
  `𝒯_c(ũ) = h` (`Binary_meet_Fibonacci.tex`, lines 384–386) requires `(1 : ℕ) ∉ resetSet u` for
  every `c ≥ 2` (witnessed at `c = 2` by `altOneZeroShiftSeq`):
  `HasBoundedGaps (resetSet altOneZeroShiftSeq) 2` and `1 ∈ resetSet altOneZeroShiftSeq` hold, yet
  `truncatedRatioTransducerRun 2 (fun k ↦ altOneZeroShiftSeq (k + 3)) 2 = 1` whereas
  `metaFibRatRatio altOneZeroShiftSeq 2 = paramA + paramB / (paramA + paramB) ≠ 1`
  (`counterexample_truncatedRatioTransducerRun_one_mem`).
-/

public section

namespace Papers.arxiv_2412_11319

open PaperLib

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (t : α → Set β) :
    (⋃ x ∈ s, t x).ncard ≤ ∑ x ∈ s, (t x).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma ncard_range_le_natCard {α β : Type*} [Finite α] (f : α → β) :
    (Set.range f).ncard ≤ Nat.card α := by
  rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ α)

private lemma uniformTransducer_stateAt_add {V Δ Γ : Type*}
    (T : Computability.UniformTransducer V Δ Γ) (x : ℕ → Δ) (m j : ℕ) :
    T.stateAt x (m + j) =
      T.evalFrom (T.stateAt x m) ((List.range j).map fun k ↦ x (m + k)) := by
  rw [T.stateAt_eq_eval_map_range, T.stateAt_eq_eval_map_range, List.range_add,
    List.map_append, T.eval_def, T.eval_def, T.evalFrom_append, List.map_map]
  rfl

private lemma isAutomatic_uniformTransducer_stateAt {V Δ Γ : Type*} {k : ℕ} [NeZero k]
    (hk : 2 ≤ k) [Finite V] (T : Computability.UniformTransducer V Δ Γ) {x : ℕ → Δ}
    (hx : TauCeti.IsAutomatic k x) : TauCeti.IsAutomatic k (T.stateAt x) := by
  obtain ⟨A, _, μ, a₀, τ, hμ, hx_eq⟩ := hx.exists_uniformMorphism hk
  let u : ℕ → A := μ.fixedPoint a₀
  let runBlocks : (A → V → V) → ℕ → V := fun B m ↦
    Nat.rec T.start (fun t acc ↦ B (u t) acc) m
  refine TauCeti.isAutomatic_of_finite_kernel hk ?_
  let Φ : ((A → V → V) × (A → V → V)) → (ℕ → V) :=
    fun FG m ↦ FG.2 (u m) (runBlocks FG.1 m)
  refine (Set.finite_range Φ).subset fun b hb ↦ ?_
  obtain ⟨e, r, hr, rfl⟩ := TauCeti.mem_kernel.mp hb
  let B : A → V → V := fun a v ↦ T.evalFrom v (((μ.pow e).wordBlock a).map τ)
  let R : A → V → V := fun a v ↦ T.evalFrom v ((((μ.pow e).wordBlock a).take r).map τ)
  have hprefix_eq : ∀ (m s : ℕ) (hs : s ≤ k ^ e),
      (List.range s).map (fun j ↦ x (k ^ e * m + j)) =
        (((μ.pow e).wordBlock (u m)).take s).map τ := by
    intro m s hs
    refine List.ext_getElem (by simp [hs]) fun j hj₁ _ ↦ ?_
    have hj_ke : j < k ^ e := lt_of_lt_of_le (by simpa using hj₁) hs
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    rw [hx_eq, hμ.fixedPoint_pow_mul_add hk e m ⟨j, hj_ke⟩, (μ.pow e).getElem_wordBlock]
  have hrun : ∀ m : ℕ, T.stateAt x (k ^ e * m) = runBlocks B m := by
    intro m
    induction m with
    | zero => simp [runBlocks]
    | succ m ih =>
      have htake : ((μ.pow e).wordBlock (u m)).take (k ^ e) = (μ.pow e).wordBlock (u m) :=
        List.take_of_length_le (by simp)
      rw [show k ^ e * (m + 1) = k ^ e * m + k ^ e by ring, uniformTransducer_stateAt_add,
        hprefix_eq m (k ^ e) le_rfl, ih, htake]
  refine ⟨(B, R), funext fun m ↦ ?_⟩
  dsimp [Φ, R]
  rw [uniformTransducer_stateAt_add, hprefix_eq m r hr.le, hrun m]

/-! ### 1. Infinite and truncated ratio transducers (`𝒯` and `𝒯_c`) -/

/-- The initial state `(1, a + b)` of the universal ratio transducer over `ℚ(a, b) × ℚ(a, b)`. -/
noncomputable def ratioTransducerInit : MetaFibRatField × MetaFibRatField := (1, paramA + paramB)

/-- Definitional unfolding of `ratioTransducerInit`. -/
theorem ratioTransducerInit_def : ratioTransducerInit = (1, paramA + paramB) := (rfl)

/-- Single-step transition map of the infinite ratio transducer `𝒯`: on input `0` it maps
`(X, Y) ↦ (Y, a + b / Y)`, and on input `1` it maps `(X, Y) ↦ (Y, a / Y + b / (X * Y))`. -/
noncomputable def ratioTransducerStep (s : MetaFibRatField × MetaFibRatField) (ε : Fin 2) :
    MetaFibRatField × MetaFibRatField :=
  if ε = 0 then (s.2, paramA + paramB / s.2) else (s.2, paramA / s.2 + paramB / (s.1 * s.2))

/-- Definitional unfolding of `ratioTransducerStep`. -/
theorem ratioTransducerStep_def (s : MetaFibRatField × MetaFibRatField) (ε : Fin 2) :
    ratioTransducerStep s ε =
      if ε = 0 then (s.2, paramA + paramB / s.2)
      else (s.2, paramA / s.2 + paramB / (s.1 * s.2)) := (rfl)

@[simp, grind =] theorem ratioTransducerStep_zero (s : MetaFibRatField × MetaFibRatField) :
    ratioTransducerStep s 0 = (s.2, paramA + paramB / s.2) := (rfl)

@[simp, grind =] theorem ratioTransducerStep_one (s : MetaFibRatField × MetaFibRatField) :
    ratioTransducerStep s 1 = (s.2, paramA / s.2 + paramB / (s.1 * s.2)) := (rfl)

/-- Canonical `1`-uniform transducer `𝒯` acting on pairs of universal ratios in
`ℚ(a, b) × ℚ(a, b)`, starting at `ratioTransducerInit`, updating by `ratioTransducerStep`, and
emitting the first coordinate of the current state. -/
noncomputable def ratioUniformTransducer :
    Computability.UniformTransducer (MetaFibRatField × MetaFibRatField) (Fin 2)
      MetaFibRatField where
  step := ratioTransducerStep
  start := ratioTransducerInit
  output s _ := s.1

/-- Definitional unfolding of `ratioUniformTransducer`. -/
theorem ratioUniformTransducer_def :
    ratioUniformTransducer =
      { step := ratioTransducerStep
        start := ratioTransducerInit
        output := fun s _ ↦ s.1 } := (rfl)

@[simp, grind =] theorem ratioUniformTransducer_step
    (s : MetaFibRatField × MetaFibRatField) (ε : Fin 2) :
    ratioUniformTransducer.step s ε = ratioTransducerStep s ε := (rfl)

@[simp, grind =] theorem ratioUniformTransducer_start :
    ratioUniformTransducer.start = ratioTransducerInit := (rfl)

@[simp, grind =] theorem ratioUniformTransducer_output
    (s : MetaFibRatField × MetaFibRatField) (ε : Fin 2) :
    ratioUniformTransducer.output s ε = s.1 := (rfl)

/-- State trajectory of the infinite ratio transducer `𝒯` on a binary input sequence `v`. -/
noncomputable def ratioTransducerState (v : ℕ → Fin 2) :
    ℕ → MetaFibRatField × MetaFibRatField :=
  ratioUniformTransducer.stateAt v

/-- Output sequence of `𝒯`, projecting the first coordinate of `ratioTransducerState`. -/
noncomputable def ratioTransducerRun (v : ℕ → Fin 2) (n : ℕ) : MetaFibRatField :=
  ratioUniformTransducer.transduce v n

/-- Bridge expressing `ratioTransducerState` via `ratioUniformTransducer.stateAt`. -/
theorem ratioTransducerState_eq_stateAt (v : ℕ → Fin 2) :
    ratioTransducerState v = ratioUniformTransducer.stateAt v := (rfl)

/-- Unfolding equation for `ratioTransducerState`. -/
theorem ratioTransducerState_def (v : ℕ → Fin 2) (n : ℕ) :
    ratioTransducerState v n =
      match n with
      | 0 => ratioTransducerInit
      | m + 1 => ratioTransducerStep (ratioTransducerState v m) (v m) := by
  cases n with
  | zero => exact ratioUniformTransducer.stateAt_zero v
  | succ m => exact ratioUniformTransducer.stateAt_succ v m

@[simp, grind =] theorem ratioTransducerState_zero (v : ℕ → Fin 2) :
    ratioTransducerState v 0 = ratioTransducerInit :=
  ratioUniformTransducer.stateAt_zero v

@[simp, grind =] theorem ratioTransducerState_succ (v : ℕ → Fin 2) (n : ℕ) :
    ratioTransducerState v (n + 1) = ratioTransducerStep (ratioTransducerState v n) (v n) :=
  ratioUniformTransducer.stateAt_succ v n

/-- Definitional unfolding of `ratioTransducerRun`. -/
theorem ratioTransducerRun_def (v : ℕ → Fin 2) (n : ℕ) :
    ratioTransducerRun v n = (ratioTransducerState v n).1 :=
  ratioUniformTransducer.transduce_apply v n

/-- Bridge expressing `ratioTransducerRun` via `ratioUniformTransducer.transduce`. -/
theorem ratioTransducerRun_eq_transduce (v : ℕ → Fin 2) :
    ratioTransducerRun v = ratioUniformTransducer.transduce v := (rfl)

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with | ⟨0, _⟩ => exact Or.inl rfl | ⟨1, _⟩ => exact Or.inr rfl

/-- Running `ratioTransducerState` on `k ↦ u (k + 3)` produces
`(metaFibRatRatio u n, metaFibRatRatio u (n + 1))` for all `u` and `n`. -/
theorem ratioTransducerState_shift_three (u : ℕ → Fin 2) (n : ℕ) :
    ratioTransducerState (fun k ↦ u (k + 3)) n =
      (metaFibRatRatio u n, metaFibRatRatio u (n + 1)) := by
  induction n with
  | zero => simp [ratioTransducerInit_def]
  | succ m ih =>
    rw [ratioTransducerState_succ, ih]
    rcases fin2_cases (u (m + 3)) with h0 | h1
    · rw [h0, ratioTransducerStep_zero]
      simpa using (metaFibRatRatio_of_eq_zero u (n := m + 2) (by omega) h0).symm
    · rw [h1, ratioTransducerStep_one]
      have hrec := metaFibRatRatio_of_eq_one u (n := m + 2) (by omega) h1
      rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hrec
      dsimp; rw [hrec, mul_comm (metaFibRatRatio u (m + 1)) (metaFibRatRatio u m)]

/-- Running `ratioTransducerRun` on `k ↦ u (k + 3)` outputs `metaFibRatRatio u n` for all `n`. -/
theorem ratioTransducerRun_shift_three (u : ℕ → Fin 2) (n : ℕ) :
    ratioTransducerRun (fun k ↦ u (k + 3)) n = metaFibRatRatio u n := by
  rw [ratioTransducerRun_def, ratioTransducerState_shift_three]

/-- Algebraic `(0, 1, 0)` reset property of `ratioTransducerStep`: from any state `(X, Y)` with
`Y ≠ 0` and `paramA + paramB / Y ≠ 0`, reading `(0, 1, 0)` returns to `ratioTransducerInit`. -/
theorem ratioTransducerStep_zero_one_zero (X : MetaFibRatField) {Y : MetaFibRatField}
    (hY : Y ≠ 0) (hAYB : paramA + paramB / Y ≠ 0) :
    ratioTransducerStep (ratioTransducerStep (ratioTransducerStep (X, Y) 0) 1) 0 =
      ratioTransducerInit := by
  rw [ratioTransducerStep_zero, ratioTransducerStep_one, ratioTransducerStep_zero]; dsimp
  have hdenom : Y * (paramA + paramB / Y) = Y * paramA + paramB := by
    rw [mul_add, mul_div_cancel₀ _ hY]
  have hfst : paramA / (paramA + paramB / Y) + paramB / (Y * (paramA + paramB / Y)) = 1 := by
    rw [← mul_div_mul_left paramA _ hY, ← add_div, hdenom,
      div_self (hdenom ▸ mul_ne_zero hY hAYB)]
  rw [hfst, div_one, ratioTransducerInit_def]

private lemma metaFib_eq_of_eq_le {R : Type*} [CommRing R] (a b : R) {u u' : ℕ → Fin 2} {N : ℕ}
    (hu : ∀ k ≤ N, u k = u' k) {n : ℕ} (hn : n ≤ N) : metaFib a b u n = metaFib a b u' n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 => simp
    | m + 3 =>
      rw [metaFib_of_ge_three a b u (by omega), metaFib_of_ge_three a b u' (by omega),
        hu (m + 3) hn, ih _ (by omega) (by omega), ih _ (by omega) (by omega)]

/-- For every `u` and `n`, `paramA + paramB / metaFibRatRatio u n` is nonzero in `ℚ(a, b)`. -/
theorem paramA_add_paramB_div_metaFibRatRatio_ne_zero (u : ℕ → Fin 2) (n : ℕ) :
    paramA + paramB / metaFibRatRatio u n ≠ 0 := by
  cases n with
  | zero => rw [metaFibRatRatio_zero, div_one]; exact paramA_add_paramB_ne_zero
  | succ m =>
    let u' : ℕ → Fin 2 := fun k ↦ if k ≤ m + 2 then u k else 0
    have hu'_le : ∀ k ≤ m + 2, u' k = u k := fun k hk ↦ by simp [u', hk]
    have heq : metaFibRatRatio u' (m + 1) = metaFibRatRatio u (m + 1) := by
      rw [metaFibRatRatio_def, metaFibRatRatio_def, metaFibRat_def, metaFibRat_def,
        metaFib_eq_of_eq_le paramA paramB hu'_le le_rfl,
        metaFib_eq_of_eq_le paramA paramB hu'_le (by omega)]
    have hu'_zero : u' (m + 3) = 0 := by simp [u', show ¬ m + 3 ≤ m + 2 by omega]
    have hrec : metaFibRatRatio u' (m + 2) = paramA + paramB / metaFibRatRatio u' (m + 1) := by
      simpa using metaFibRatRatio_of_eq_zero u' (n := m + 2) (by omega) hu'_zero
    rw [← heq, ← hrec]; exact metaFibRatRatio_ne_zero u' (m + 2)

/-- Evaluation of `𝒯` from `ratioTransducerInit` along a finite binary word `w : List (Fin 2)`. -/
noncomputable def ratioTransducerWordEval (w : List (Fin 2)) :
    MetaFibRatField × MetaFibRatField :=
  ratioUniformTransducer.eval w

/-- Definitional unfolding of `ratioTransducerWordEval`. -/
theorem ratioTransducerWordEval_def (w : List (Fin 2)) :
    ratioTransducerWordEval w = w.foldl ratioTransducerStep ratioTransducerInit := by
  rw [ratioTransducerWordEval, ratioUniformTransducer.eval_def,
    ratioUniformTransducer.evalFrom_def]
  rfl

/-- Bridge expressing `ratioTransducerWordEval` via `ratioUniformTransducer.eval`. -/
theorem ratioTransducerWordEval_eq_eval (w : List (Fin 2)) :
    ratioTransducerWordEval w = ratioUniformTransducer.eval w := (rfl)

@[simp, grind =] theorem ratioTransducerWordEval_nil :
    ratioTransducerWordEval [] = ratioTransducerInit :=
  ratioUniformTransducer.eval_nil

@[simp, grind =] theorem ratioTransducerWordEval_append_singleton
    (w : List (Fin 2)) (ε : Fin 2) :
    ratioTransducerWordEval (w ++ [ε]) = ratioTransducerStep (ratioTransducerWordEval w) ε :=
  ratioUniformTransducer.eval_append_singleton w ε

/-- Appending `[0, 1, 0]` to any finite binary word returns `𝒯` to `ratioTransducerInit`. -/
@[simp] theorem ratioTransducerWordEval_append_zero_one_zero (w : List (Fin 2)) :
    ratioTransducerWordEval (w ++ [0, 1, 0]) = ratioTransducerInit := by
  rw [show w ++ [0, 1, 0] = ((w ++ [0]) ++ [1]) ++ [0] by simp,
    ratioTransducerWordEval_append_singleton, ratioTransducerWordEval_append_singleton,
    ratioTransducerWordEval_append_singleton]
  let u : ℕ → Fin 2 := fun k ↦ w.getD (k - 3) 0
  have hmap : (List.range w.length).map (fun k ↦ u (k + 3)) = w := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp [u, List.getD_eq_getElem?_getD, hi₂]
  have hst : ratioTransducerWordEval w =
      (metaFibRatRatio u w.length, metaFibRatRatio u (w.length + 1)) := by
    rw [ratioTransducerWordEval_eq_eval, ← hmap,
      ← ratioUniformTransducer.stateAt_eq_eval_map_range,
      ← ratioTransducerState_eq_stateAt, ratioTransducerState_shift_three, hmap]
  rw [hst]
  exact ratioTransducerStep_zero_one_zero _ (metaFibRatRatio_ne_zero u (w.length + 1))
    (paramA_add_paramB_div_metaFibRatRatio_ne_zero u (w.length + 1))

/-- Shortest-path word length in `ℕ∞` from `ratioTransducerInit` to `s` in `𝒯`. -/
noncomputable def ratioTransducerDist (s : MetaFibRatField × MetaFibRatField) : ℕ∞ :=
  ⨅ (w : List (Fin 2)) (_ : ratioTransducerWordEval w = s), (w.length : ℕ∞)

/-- Definitional unfolding of `ratioTransducerDist`. -/
theorem ratioTransducerDist_def (s : MetaFibRatField × MetaFibRatField) :
    ratioTransducerDist s =
      ⨅ (w : List (Fin 2)) (_ : ratioTransducerWordEval w = s), (w.length : ℕ∞) := (rfl)

@[simp, grind =] theorem ratioTransducerDist_init : ratioTransducerDist ratioTransducerInit = 0 :=
  eq_bot_iff.mpr <| by
    rw [ratioTransducerDist_def]
    exact iInf_le_of_le [] (iInf_le_of_le ratioTransducerWordEval_nil le_rfl)

/-- The shortest-path distance to `ratioTransducerWordEval w` is at most `w.length`. -/
theorem ratioTransducerDist_wordEval_le (w : List (Fin 2)) :
    ratioTransducerDist (ratioTransducerWordEval w) ≤ (w.length : ℕ∞) := by
  rw [ratioTransducerDist_def]; exact iInf_le_of_le w (iInf_le_of_le rfl le_rfl)

/-- Characterization of states within shortest-path distance `m : ℕ` from `ratioTransducerInit`. -/
theorem ratioTransducerDist_le_nat_iff (s : MetaFibRatField × MetaFibRatField) (m : ℕ) :
    ratioTransducerDist s ≤ (m : ℕ∞) ↔
      ∃ w : List (Fin 2), w.length ≤ m ∧ ratioTransducerWordEval w = s := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hlen, hw⟩ ↦
    hw ▸ le_trans (ratioTransducerDist_wordEval_le w) (Nat.cast_le.mpr hlen)⟩
  have hlt := lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self m))
  rw [ratioTransducerDist_def, iInf_lt_iff] at hlt
  obtain ⟨w, hw⟩ := hlt
  rw [iInf_lt_iff] at hw
  obtain ⟨rfl, hlen⟩ := hw
  exact ⟨w, Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlen), rfl⟩

/-- Transition map of `𝒯_c`: transitions from distance `< c - 1` follow `ratioTransducerStep`,
while transitions from `≥ c - 1` redirect to `ratioTransducerInit`. -/
noncomputable def truncatedRatioTransducerStep (c : ℕ) (s : MetaFibRatField × MetaFibRatField)
    (ε : Fin 2) : MetaFibRatField × MetaFibRatField :=
  if ratioTransducerDist s < ((c - 1 : ℕ) : ℕ∞) then ratioTransducerStep s ε
  else ratioTransducerInit

/-- Definitional unfolding of `truncatedRatioTransducerStep`. -/
theorem truncatedRatioTransducerStep_def (c : ℕ) (s : MetaFibRatField × MetaFibRatField)
    (ε : Fin 2) :
    truncatedRatioTransducerStep c s ε =
      if ratioTransducerDist s < ((c - 1 : ℕ) : ℕ∞) then ratioTransducerStep s ε
      else ratioTransducerInit := (rfl)

/-- Canonical `1`-uniform truncated ratio transducer `𝒯_c` over `ℚ(a, b) × ℚ(a, b)`, starting at
`ratioTransducerInit`, updating by `truncatedRatioTransducerStep c`, and emitting the first
coordinate of the current state. -/
noncomputable def truncatedRatioUniformTransducer (c : ℕ) :
    Computability.UniformTransducer (MetaFibRatField × MetaFibRatField) (Fin 2)
      MetaFibRatField where
  step := truncatedRatioTransducerStep c
  start := ratioTransducerInit
  output s _ := s.1

/-- Definitional unfolding of `truncatedRatioUniformTransducer`. -/
theorem truncatedRatioUniformTransducer_def (c : ℕ) :
    truncatedRatioUniformTransducer c =
      { step := truncatedRatioTransducerStep c
        start := ratioTransducerInit
        output := fun s _ ↦ s.1 } := (rfl)

@[simp, grind =] theorem truncatedRatioUniformTransducer_step (c : ℕ)
    (s : MetaFibRatField × MetaFibRatField) (ε : Fin 2) :
    (truncatedRatioUniformTransducer c).step s ε = truncatedRatioTransducerStep c s ε := (rfl)

@[simp, grind =] theorem truncatedRatioUniformTransducer_start (c : ℕ) :
    (truncatedRatioUniformTransducer c).start = ratioTransducerInit := (rfl)

@[simp, grind =] theorem truncatedRatioUniformTransducer_output (c : ℕ)
    (s : MetaFibRatField × MetaFibRatField) (ε : Fin 2) :
    (truncatedRatioUniformTransducer c).output s ε = s.1 := (rfl)

/-- State trajectory of the truncated transducer `𝒯_c` on a binary input sequence `v`. -/
noncomputable def truncatedRatioTransducerState (c : ℕ) (v : ℕ → Fin 2) :
    ℕ → MetaFibRatField × MetaFibRatField :=
  (truncatedRatioUniformTransducer c).stateAt v

/-- Output sequence of `𝒯_c`, projecting the first coordinate of its state. -/
noncomputable def truncatedRatioTransducerRun (c : ℕ) (v : ℕ → Fin 2) (n : ℕ) :
    MetaFibRatField :=
  (truncatedRatioUniformTransducer c).transduce v n

/-- Bridge expressing `truncatedRatioTransducerState` via
`(truncatedRatioUniformTransducer c).stateAt`. -/
theorem truncatedRatioTransducerState_eq_stateAt (c : ℕ) (v : ℕ → Fin 2) :
    truncatedRatioTransducerState c v = (truncatedRatioUniformTransducer c).stateAt v := (rfl)

/-- Unfolding equation for `truncatedRatioTransducerState`. -/
theorem truncatedRatioTransducerState_def (c : ℕ) (v : ℕ → Fin 2) (n : ℕ) :
    truncatedRatioTransducerState c v n =
      match n with
      | 0 => ratioTransducerInit
      | m + 1 =>
        truncatedRatioTransducerStep c (truncatedRatioTransducerState c v m) (v m) := by
  cases n with
  | zero => exact (truncatedRatioUniformTransducer c).stateAt_zero v
  | succ m => exact (truncatedRatioUniformTransducer c).stateAt_succ v m

@[simp, grind =] theorem truncatedRatioTransducerState_zero (c : ℕ) (v : ℕ → Fin 2) :
    truncatedRatioTransducerState c v 0 = ratioTransducerInit :=
  (truncatedRatioUniformTransducer c).stateAt_zero v

@[simp, grind =] theorem truncatedRatioTransducerState_succ (c : ℕ) (v : ℕ → Fin 2) (n : ℕ) :
    truncatedRatioTransducerState c v (n + 1) =
      truncatedRatioTransducerStep c (truncatedRatioTransducerState c v n) (v n) :=
  (truncatedRatioUniformTransducer c).stateAt_succ v n

/-- Definitional unfolding of `truncatedRatioTransducerRun`. -/
theorem truncatedRatioTransducerRun_def (c : ℕ) (v : ℕ → Fin 2) (n : ℕ) :
    truncatedRatioTransducerRun c v n = (truncatedRatioTransducerState c v n).1 :=
  (truncatedRatioUniformTransducer c).transduce_apply v n

/-- Bridge expressing `truncatedRatioTransducerRun` via
`(truncatedRatioUniformTransducer c).transduce`. -/
theorem truncatedRatioTransducerRun_eq_transduce (c : ℕ) (v : ℕ → Fin 2) :
    truncatedRatioTransducerRun c v = (truncatedRatioUniformTransducer c).transduce v := (rfl)

private lemma sum_range_two_pow (c : ℕ) : (∑ k ∈ Finset.range c, 2 ^ k) = 2 ^ c - 1 := by
  induction c with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    omega

private lemma dist_ball_eq_iUnion (m : ℕ) :
    {s : MetaFibRatField × MetaFibRatField | ratioTransducerDist s ≤ (m : ℕ∞)} =
      ⋃ k ∈ Finset.range (m + 1),
        Set.range (fun f : Fin k → Fin 2 ↦ ratioTransducerWordEval (List.ofFn f)) := by
  ext s
  simp only [Set.mem_ofPred_eq, ratioTransducerDist_le_nat_iff, Set.mem_iUnion, Finset.mem_range,
    Set.mem_range]
  exact ⟨fun ⟨w, hlen, hw⟩ ↦ ⟨w.length, by omega, fun i ↦ w[i.1],
      hw ▸ congr_arg ratioTransducerWordEval List.ofFn_getElem⟩,
    fun ⟨k, hk, f, hf⟩ ↦ ⟨List.ofFn f, by simp [Nat.lt_succ_iff.mp hk], hf⟩⟩

/-- The set of states of `𝒯` at shortest-path distance at most `c - 1` is finite. -/
theorem finite_ratioTransducerDist_le (c : ℕ) :
    {s : MetaFibRatField × MetaFibRatField |
      ratioTransducerDist s ≤ ((c - 1 : ℕ) : ℕ∞)}.Finite := by
  rw [dist_ball_eq_iUnion (c - 1)]
  exact (Finset.range (c - 1 + 1)).finite_toSet.biUnion fun k _ ↦ Set.finite_range _

/-- For `0 < c`, `{s | ratioTransducerDist s ≤ c - 1}` has cardinality at most `2 ^ c - 1`. -/
theorem ncard_ratioTransducerDist_le {c : ℕ} (hc : 0 < c) :
    {s : MetaFibRatField × MetaFibRatField |
      ratioTransducerDist s ≤ ((c - 1 : ℕ) : ℕ∞)}.ncard ≤ 2 ^ c - 1 := by
  have hsub : c - 1 + 1 = c := by omega
  rw [dist_ball_eq_iUnion (c - 1), hsub]
  refine (ncard_biUnion_finset_le (Finset.range c) _).trans ?_
  have hsum : ∑ k ∈ Finset.range c,
      (Set.range (fun f : Fin k → Fin 2 ↦ ratioTransducerWordEval (List.ofFn f))).ncard ≤
      ∑ k ∈ Finset.range c, 2 ^ k :=
    Finset.sum_le_sum fun k _ ↦ (ncard_range_le_natCard _).trans_eq (by simp)
  exact hsum.trans_eq (sum_range_two_pow c)

private lemma ratioTransducerDist_truncatedStep_le (c : ℕ)
    (s : MetaFibRatField × MetaFibRatField) (ε : Fin 2) :
    ratioTransducerDist (truncatedRatioTransducerStep c s ε) ≤ ((c - 1 : ℕ) : ℕ∞) := by
  rw [truncatedRatioTransducerStep_def]
  split_ifs with hlt
  · cases hc1 : c - 1 with
    | zero => simp [hc1] at hlt
    | succ d =>
      have hlt' : ratioTransducerDist s < ((d + 1 : ℕ) : ℕ∞) := by simpa [hc1] using hlt
      have hle : ratioTransducerDist s ≤ (d : ℕ∞) := by
        cases hx : ratioTransducerDist s with
        | top => simp [hx] at hlt'
        | coe a => exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hx ▸ hlt')))
      obtain ⟨w, hwlen, hweq⟩ := (ratioTransducerDist_le_nat_iff _ d).mp hle
      rw [← hweq, ← ratioTransducerWordEval_append_singleton]
      exact le_trans (ratioTransducerDist_wordEval_le _) (Nat.cast_le.mpr (by simp [hwlen]))
  · simp

private noncomputable def truncatedSubTransducer (c : ℕ) :
    Computability.UniformTransducer
      {s : MetaFibRatField × MetaFibRatField // ratioTransducerDist s ≤ ((c - 1 : ℕ) : ℕ∞)}
      (Fin 2) MetaFibRatField where
  step s ε := ⟨truncatedRatioTransducerStep c s.1 ε, ratioTransducerDist_truncatedStep_le c s.1 ε⟩
  start := ⟨ratioTransducerInit, by simp⟩
  output s _ := s.1.1

private lemma coe_truncatedSubTransducer_stateAt (c : ℕ) (v : ℕ → Fin 2) (n : ℕ) :
    ((truncatedSubTransducer c).stateAt v n : MetaFibRatField × MetaFibRatField) =
      (truncatedRatioUniformTransducer c).stateAt v n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [(truncatedSubTransducer c).stateAt_succ,
      (truncatedRatioUniformTransducer c).stateAt_succ]
    exact congrArg (fun s ↦ truncatedRatioTransducerStep c s (v m)) ih

/-- Every state visited by `truncatedRatioTransducerState c v` lies within distance `c - 1` of
`ratioTransducerInit`. -/
theorem range_truncatedRatioTransducerState_subset (c : ℕ) (v : ℕ → Fin 2) :
    Set.range (truncatedRatioTransducerState c v) ⊆
      {s : MetaFibRatField × MetaFibRatField |
        ratioTransducerDist s ≤ ((c - 1 : ℕ) : ℕ∞)} := by
  rintro _ ⟨n, rfl⟩
  rw [Set.mem_ofPred_eq, truncatedRatioTransducerState_eq_stateAt,
    ← coe_truncatedSubTransducer_stateAt]
  exact ((truncatedSubTransducer c).stateAt v n).2

/-- For `2 ≤ k`, running the finite truncated transducer `𝒯_c` on any `k`-automatic binary
sequence `v` yields a `k`-automatic sequence `truncatedRatioTransducerRun c v`. -/
theorem isAutomatic_truncatedRatioTransducerRun {k c : ℕ} [NeZero k] (hk : 2 ≤ k)
    {v : ℕ → Fin 2} (hv : TauCeti.IsAutomatic k v) :
    TauCeti.IsAutomatic k (truncatedRatioTransducerRun c v) := by
  have : Finite {s : MetaFibRatField × MetaFibRatField //
      ratioTransducerDist s ≤ ((c - 1 : ℕ) : ℕ∞)} :=
    (finite_ratioTransducerDist_le c).to_subtype
  have hstate : TauCeti.IsAutomatic k ((truncatedSubTransducer c).stateAt v) :=
    isAutomatic_uniformTransducer_stateAt hk (truncatedSubTransducer c) hv
  have heq : truncatedRatioTransducerRun c v =
      fun n ↦ ((truncatedSubTransducer c).stateAt v n).1.1 := by
    funext n
    rw [truncatedRatioTransducerRun_def, truncatedRatioTransducerState_eq_stateAt,
      coe_truncatedSubTransducer_stateAt]
  rw [heq]
  exact hstate.map fun s ↦ s.1.1

private lemma exists_nth_interval {S : Set ℕ} (hinf : S.Infinite) (h0 : 0 ∈ S) (n : ℕ) :
    ∃ k : ℕ, Nat.nth (· ∈ S) k ≤ n ∧ n < Nat.nth (· ∈ S) (k + 1) := by
  classical
  have hex : ∃ m : ℕ, n < Nat.nth (· ∈ S) m :=
    ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_nth fun hf ↦ absurd hf hinf)⟩
  have hm_spec : n < Nat.nth (· ∈ S) (Nat.find hex) := Nat.find_spec hex
  have hm_ne : Nat.find hex ≠ 0 := fun hzero ↦ by
    rw [hzero, nth_zero_of_zero_mem h0] at hm_spec; omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hk_lt : k < Nat.find hex := by omega
  rw [hk] at hm_spec
  exact ⟨k, le_of_not_gt (Nat.find_min hex hk_lt), hm_spec⟩

/-- When `0 < c`, `HasBoundedGaps (resetSet u) c`, and `1 ∉ resetSet u`, `𝒯_c` has the exact same
state trajectory on `k ↦ u (k + 3)` as `𝒯`. -/
theorem truncatedRatioTransducerState_shift_three_eq {u : ℕ → Fin 2} {c : ℕ} (hc : 0 < c)
    (hgaps : HasBoundedGaps (resetSet u) c) (h1 : (1 : ℕ) ∉ resetSet u) (n : ℕ) :
    truncatedRatioTransducerState c (fun k ↦ u (k + 3)) n =
      ratioTransducerState (fun k ↦ u (k + 3)) n := by
  obtain ⟨hinf, hbound⟩ := hasBoundedGaps_iff (resetSet u) c |>.mp hgaps
  have hreset_state : ∀ m ∈ resetSet u,
      ratioTransducerState (fun k ↦ u (k + 3)) m = ratioTransducerInit := by
    intro m hm
    rw [ratioTransducerState_shift_three, ratioTransducerInit_def]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm2 : 2 ≤ m := by have : m ≠ 1 := fun heq ↦ h1 (heq ▸ hm); omega
      rw [metaFibRatRatio_reset_zero u hm2 hm, metaFibRatRatio_reset_one u hm2 hm]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [truncatedRatioTransducerState_succ, ih]
    obtain ⟨k, hle, hlt⟩ := exists_nth_interval hinf (zero_mem_resetSet u) n
    let m := Nat.nth (· ∈ resetSet u) k
    let m' := Nat.nth (· ∈ resetSet u) (k + 1)
    have hm_mem : m ∈ resetSet u := Nat.nth_mem_of_infinite hinf k
    have hm'_mem : m' ∈ resetSet u := Nat.nth_mem_of_infinite hinf (k + 1)
    have hm'_le : m' ≤ m + c := hbound k
    let j := n - m
    have hdist_le : ratioTransducerDist (ratioTransducerState (fun k ↦ u (k + 3)) n) ≤ ↑j := by
      rw [show n = m + j from (Nat.add_sub_of_le hle).symm, ratioTransducerState_eq_stateAt,
        uniformTransducer_stateAt_add, ← ratioTransducerState_eq_stateAt,
        hreset_state m hm_mem, ← ratioUniformTransducer_start,
        ← ratioUniformTransducer.eval_def, ← ratioTransducerWordEval_eq_eval]
      simpa using ratioTransducerDist_wordEval_le ((List.range j).map fun k ↦ u (m + k + 3))
    rw [truncatedRatioTransducerStep_def]
    split_ifs with hlt_dist
    · rw [ratioTransducerState_succ]
    · have hj_ge : c - 1 ≤ j := Nat.cast_le.mp (le_trans (le_of_not_gt hlt_dist) hdist_le)
      rw [show n + 1 = m' by omega, hreset_state m' hm'_mem]

/-- When `0 < c`, `HasBoundedGaps (resetSet u) c`, and `1 ∉ resetSet u`, `𝒯_c` outputs
`metaFibRatRatio u n` for every `n ∈ ℕ`. -/
theorem truncatedRatioTransducerRun_shift_three_eq {u : ℕ → Fin 2} {c : ℕ} (hc : 0 < c)
    (hgaps : HasBoundedGaps (resetSet u) c) (h1 : (1 : ℕ) ∉ resetSet u) (n : ℕ) :
    truncatedRatioTransducerRun c (fun k ↦ u (k + 3)) n = metaFibRatRatio u n := by
  rw [truncatedRatioTransducerRun_def, truncatedRatioTransducerState_shift_three_eq hc hgaps h1,
    ← ratioTransducerRun_def, ratioTransducerRun_shift_three]

private lemma isAutomatic_comp_add_right {Δ : Type*} {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {a : ℕ → Δ} (ha : TauCeti.IsAutomatic k a) (c : ℕ) :
    TauCeti.IsAutomatic k fun n ↦ a (n + c) := by
  have h1 : ∀ {b : ℕ → Δ}, TauCeti.IsAutomatic k b →
      TauCeti.IsAutomatic k fun n ↦ b (n + 1) := by
    intro b hb
    refine TauCeti.isAutomatic_of_finite_kernel hk <|
      (hb.finite_kernel.union (hb.finite_kernel.image fun f n ↦ f (n + 1))).subset ?_
    intro g hg
    obtain ⟨e, r, hr, rfl⟩ := TauCeti.mem_kernel.mp hg
    by_cases hlt : r + 1 < k ^ e
    · exact Or.inl (TauCeti.mem_kernel.mpr
        ⟨e, r + 1, hlt, funext fun n ↦ congrArg b (by omega)⟩)
    · have heq : r + 1 = k ^ e := by omega
      have hpos : 0 < k ^ e := by omega
      refine Or.inr ⟨fun n ↦ b (k ^ e * n), TauCeti.mem_kernel.mpr ⟨e, 0, hpos, by simp⟩, ?_⟩
      funext n
      exact congrArg b (by rw [mul_add, mul_one, ← heq, add_assoc])
  induction c with
  | zero => simpa using ha
  | succ c ih => simpa [Nat.add_assoc, Nat.add_comm 1 c] using h1 ih

/-- Constructive transducer proof of `k`-automaticity (`2 ≤ k`) for `metaFibRatRatio u` when
`0 < c`, `HasBoundedGaps (resetSet u) c`, `(1 : ℕ) ∉ resetSet u`, and `u` is `k`-automatic:
`k ↦ u (k + 3)` is `k`-automatic, so feeding it into `truncatedRatioUniformTransducer c` yields
`metaFibRatRatio u`. -/
theorem isAutomatic_metaFibRatRatio_of_transducer {k c : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hc : 0 < c) {u : ℕ → Fin 2} (hgaps : HasBoundedGaps (resetSet u) c)
    (h1 : (1 : ℕ) ∉ resetSet u) (hu : TauCeti.IsAutomatic k u) :
    TauCeti.IsAutomatic k (metaFibRatRatio u) := by
  have hrun : TauCeti.IsAutomatic k (truncatedRatioTransducerRun c (fun n ↦ u (n + 3))) :=
    isAutomatic_truncatedRatioTransducerRun hk (isAutomatic_comp_add_right hk hu 3)
  have heq : truncatedRatioTransducerRun c (fun n ↦ u (n + 3)) = metaFibRatRatio u :=
    funext (truncatedRatioTransducerRun_shift_three_eq hc hgaps h1)
  exact heq ▸ hrun

/-- The `2`-periodic binary sequence `1, 0, 1, 0, ...`, taking value `1` on even indices and `0` on
odd indices. -/
def altOneZeroShiftSeq (n : ℕ) : Fin 2 :=
  if n % 2 = 0 then 1 else 0

/-- Definitional unfolding of `altOneZeroShiftSeq`. -/
theorem altOneZeroShiftSeq_def (n : ℕ) :
    altOneZeroShiftSeq n = if n % 2 = 0 then 1 else 0 := by
  unfold altOneZeroShiftSeq; rfl

private lemma mem_resetSet_altOneZeroShiftSeq_iff (n : ℕ) :
    n ∈ resetSet altOneZeroShiftSeq ↔ n = 0 ∨ n % 2 = 1 := by
  rw [mem_resetSet_iff]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [altOneZeroShiftSeq_def, h0, hn0]
    · simp [altOneZeroShiftSeq_def, h1, show (n + 1) % 2 = 0 by omega,
        show (n + 2) % 2 = 1 by omega, hn0]

private lemma nth_resetSet_altOneZeroShiftSeq (k : ℕ) :
    Nat.nth (· ∈ resetSet altOneZeroShiftSeq) k = if k = 0 then 0 else 2 * k - 1 := by
  let g : ℕ → ℕ := fun i ↦ if i = 0 then 0 else 2 * i - 1
  have hmaps : ∀ i, g i ∈ resetSet altOneZeroShiftSeq := fun i ↦ by
    rw [mem_resetSet_altOneZeroShiftSeq_iff]
    dsimp [g]; split_ifs
    · exact Or.inl rfl
    · right; omega
  have hsurj : ∀ m ∈ resetSet altOneZeroShiftSeq, ∃ i, g i = m := fun m hm ↦ by
    rw [mem_resetSet_altOneZeroShiftSeq_iff] at hm
    rcases hm with rfl | hodd
    · exact ⟨0, rfl⟩
    · refine ⟨(m + 1) / 2, ?_⟩
      dsimp [g]; split_ifs <;> omega
  have hmono : StrictMono g := fun i j hij ↦ by
    dsimp [g]; split_ifs <;> omega
  have hinf : (resetSet altOneZeroShiftSeq).Infinite :=
    Set.infinite_of_injective_forall_mem hmono.injective hmaps
  exact (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn
    (p := (· ∈ resetSet altOneZeroShiftSeq)) g
    (fun x hx ↦ by obtain ⟨i, rfl⟩ := hsurj x hx; exact ⟨i, fun hf ↦ absurd hf hinf, rfl⟩)
    (fun i _ ↦ hmaps i) (fun i _ j _ hij ↦ hmono hij) (fun hf ↦ absurd hf hinf)).symm

/-- Sharpness counterexample showing that the equality `\mathcal{T}_c(\tilde{\mathbf{u}}) = h`
fails at `c = 2` when `(1 : ℕ) ∈ resetSet u`: `altOneZeroShiftSeq` satisfies
`HasBoundedGaps (resetSet altOneZeroShiftSeq) 2` and `(1 : ℕ) ∈ resetSet altOneZeroShiftSeq`, yet
`truncatedRatioTransducerRun 2 (fun k ↦ altOneZeroShiftSeq (k + 3)) 2 = 1 ≠
metaFibRatRatio altOneZeroShiftSeq 2`. -/
theorem counterexample_truncatedRatioTransducerRun_one_mem :
    HasBoundedGaps (resetSet altOneZeroShiftSeq) 2 ∧
      (1 : ℕ) ∈ resetSet altOneZeroShiftSeq ∧
      truncatedRatioTransducerRun 2 (fun k ↦ altOneZeroShiftSeq (k + 3)) 2 ≠
        metaFibRatRatio altOneZeroShiftSeq 2 := by
  have h1 : (1 : ℕ) ∈ resetSet altOneZeroShiftSeq :=
    (mem_resetSet_altOneZeroShiftSeq_iff 1).mpr (Or.inr rfl)
  have hgaps : HasBoundedGaps (resetSet altOneZeroShiftSeq) 2 := by
    rw [hasBoundedGaps_iff]
    refine ⟨Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * m + 1)
      (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega) fun m ↦ ?_, fun k ↦ ?_⟩
    · rw [mem_resetSet_altOneZeroShiftSeq_iff]; right; omega
    · rw [nth_resetSet_altOneZeroShiftSeq, nth_resetSet_altOneZeroShiftSeq]
      split_ifs <;> omega
  have hAB_ne_one : paramA + paramB ≠ 1 := by
    intro heq
    rw [paramA_def, paramB_def, ← map_add,
      ← map_one (algebraMap MetaFibPolyRing MetaFibRatField)] at heq
    have hpoly := IsFractionRing.injective MetaFibPolyRing MetaFibRatField heq
    have heval := congr_arg (MvPolynomial.eval ![(1 : ℚ), 1]) hpoly
    simp only [map_add, map_one, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at heval
    norm_num at heval
  let s₁ := ratioTransducerStep ratioTransducerInit 0
  have hs₁_dist : ¬ ratioTransducerDist s₁ < ((2 - 1 : ℕ) : ℕ∞) := by
    intro hlt
    have hle : ratioTransducerDist s₁ ≤ (0 : ℕ∞) := by
      cases hx : ratioTransducerDist s₁ with
      | top => simp [hx] at hlt
      | coe a =>
        have hlt' : (a : ℕ∞) < ((1 : ℕ) : ℕ∞) := by simpa [hx] using hlt
        exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt'))
    obtain ⟨w, hwlen, hweq⟩ := (ratioTransducerDist_le_nat_iff s₁ 0).mp hle
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hwlen)
    rw [hwnil, ratioTransducerWordEval_nil] at hweq
    have hfst := congr_arg Prod.fst hweq
    simp only [s₁, ratioTransducerStep_zero, ratioTransducerInit_def] at hfst
    exact hAB_ne_one hfst.symm
  have hrun :
      truncatedRatioTransducerRun 2 (fun k ↦ altOneZeroShiftSeq (k + 3)) 2 = 1 := by
    have hv0 : altOneZeroShiftSeq (0 + 3) = 0 := by simp [altOneZeroShiftSeq_def]
    have hs1 :
        truncatedRatioTransducerState 2 (fun k ↦ altOneZeroShiftSeq (k + 3)) 1 = s₁ := by
      rw [truncatedRatioTransducerState_succ, truncatedRatioTransducerState_zero,
        truncatedRatioTransducerStep_def, ratioTransducerDist_init, hv0,
        ite_eq_left_iff.mpr fun hnot ↦ absurd (by decide : (0 : ℕ∞) < ((2 - 1 : ℕ) : ℕ∞)) hnot]
    have hs2 :
        truncatedRatioTransducerState 2 (fun k ↦ altOneZeroShiftSeq (k + 3)) 2 =
          ratioTransducerInit := by
      rw [truncatedRatioTransducerState_succ, hs1, truncatedRatioTransducerStep_def,
        ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hs₁_dist]
    rw [truncatedRatioTransducerRun_def, hs2, ratioTransducerInit_def]
  have hrat2 :
      metaFibRatRatio altOneZeroShiftSeq 2 = paramA + paramB / (paramA + paramB) := by
    rw [metaFibRatRatio_of_eq_zero altOneZeroShiftSeq (by omega)
        (by simp [altOneZeroShiftSeq_def]),
      metaFibRatRatio_one]
  have hneq : (1 : MetaFibRatField) ≠ metaFibRatRatio altOneZeroShiftSeq 2 := by
    intro heq
    rw [hrat2] at heq
    have hmul := congr_arg (· * (paramA + paramB)) heq
    rw [one_mul, add_mul, div_mul_cancel₀ _ paramA_add_paramB_ne_zero] at hmul
    have hmul' : paramA * (paramA + paramB) = paramA * 1 := by
      linear_combination -hmul
    exact hAB_ne_one (mul_left_cancel₀ paramA_ne_zero hmul')
  exact ⟨hgaps, h1, hrun.symm ▸ hneq⟩

end Papers.arxiv_2412_11319
