module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "QuAK: Quantitative Automata Kit", arXiv:2409.03569,
   https://arxiv.org/abs/2409.03569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03569.Defs

import Cslib.Foundations.Data.OmegaSequence.InfOcc
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Basic Decision Problems and Monitoring for Quantitative Automata

This module formalizes the basic decision-problem characterizations from Section 2.1 and Section
2.2 (Constant-Function Problem), as well as deterministic runtime monitoring soundness from Section
3.3, of *QuAK: Quantitative Automata Kit* (`arXiv:2409.03569`).

## Main results

* `QuantAutomaton.isNonEmpty_iff_le_topVal_of_attained` and lasso attainment of `topVal` for
  `Inf`, `Sup`, `LimInf`, and `LimSup` automata (`main.tex:388`).
* `QuantAutomaton.isUniversal_iff_le_botVal` (`main.tex:401`).
* `QuantAutomaton.botVal_eq_neg_topVal_negWeights_of_isDeterministic` (`main.tex:403`).
* `QuantAutomaton.botVal_eq_max_included_const_of_val_mem_weights` (`main.tex:404-405`).
* `QuantAutomaton.isIncluded_iff_thresholdLang_subset` (`main.tex:415`).
* `QuantAutomaton.isConstant_iff_forall_topVal_le` and `isConstant_iff_botVal_eq_topVal`
  (`main.tex:427`).
* `QuantAutomaton.monitor_inf_eq_botVal`, `monitor_sup_eq_topVal`, and monotonicity of monitor
  bounds (`main.tex:743-746`).
-/

public section

namespace Papers.arxiv_2409_03569

open Cslib Filter

namespace QuantAutomaton

variable {α Q : Type*}

/-! ### Non-emptiness and lasso attainment of top values -/

/-- Whenever `A` attains its top value on some word, non-emptiness w.r.t. `v` is equivalent to
`v ≤ topVal A val` (`main.tex:388`). -/
theorem isNonEmpty_iff_le_topVal_of_attained [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val)
    (hatt : ∃ w : ωSequence α, A.eval val w = A.topVal val) (v : ℚ) :
    A.IsNonEmpty val v ↔ (v : ℝ) ≤ A.topVal val := by
  rw [isNonEmpty_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact hw.trans (A.eval_le_topVal hb w)
  · intro hv
    obtain ⟨w, hw⟩ := hatt
    exact ⟨w, hw ▸ hv⟩

/-- For any value function whose run values lie in `A.weights` (`Inf`, `Sup`, `LimInf`, `LimSup`),
`topVal` is attained by a word and belongs to `A.weights`. -/
theorem exists_word_eval_eq_topVal_of_val_mem_weights [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (val : ValFunc)
    (hmem : ∀ (w : ωSequence α) (ρ : A.Run w), ∃ x ∈ A.weights, val ρ.weights = (x : ℝ)) :
    ∃ (w : ωSequence α) (x : ℚ),
      x ∈ A.weights ∧ A.eval val w = (x : ℝ) ∧ A.topVal val = (x : ℝ) := by
  classical
  let T : Finset ℚ := A.weights.filter fun q ↦ ∃ w : ωSequence α, A.eval val w = (q : ℝ)
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨_, x₀, hx₀W, _, hx₀eq⟩ := A.eval_attained_of_val_mem_weights val hmem (ωSequence.const a)
  have hTne : T.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀W, ωSequence.const a, hx₀eq⟩⟩
  let x : ℚ := T.max' hTne
  have hxT : x ∈ T := Finset.max'_mem T hTne
  obtain ⟨hxW, w, hweq⟩ := Finset.mem_filter.mp hxT
  refine ⟨w, x, hxW, hweq, le_antisymm ?_ ?_⟩
  · refine A.topVal_le_of_forall_eval fun w' ↦ ?_
    obtain ⟨_, y, hyW, _, hyeq⟩ := A.eval_attained_of_val_mem_weights val hmem w'
    rw [hyeq]
    exact Rat.cast_le.mpr (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hyW, w', hyeq⟩))
  · have hbdd : BddAbove (Set.range (A.eval val)) := by
      refine ⟨(x : ℝ), ?_⟩
      rintro _ ⟨w', rfl⟩
      obtain ⟨_, y, hyW, _, hyeq⟩ := A.eval_attained_of_val_mem_weights val hmem w'
      rw [hyeq]
      exact Rat.cast_le.mpr (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hyW, w', hyeq⟩))
    rw [topVal_eq_sSup_range, ← hweq]
    exact le_csSup hbdd ⟨w, rfl⟩

/-- For any value function whose run values lie in `A.weights` (`Inf`, `Sup`, `LimInf`, `LimSup`),
`botVal` is attained by a word and belongs to `A.weights`. -/
theorem exists_word_eval_eq_botVal_of_val_mem_weights [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (val : ValFunc)
    (hmem : ∀ (w : ωSequence α) (ρ : A.Run w), ∃ x ∈ A.weights, val ρ.weights = (x : ℝ)) :
    ∃ (w : ωSequence α) (x : ℚ),
      x ∈ A.weights ∧ A.eval val w = (x : ℝ) ∧ A.botVal val = (x : ℝ) := by
  classical
  let T : Finset ℚ := A.weights.filter fun q ↦ ∃ w : ωSequence α, A.eval val w = (q : ℝ)
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨_, x₀, hx₀W, _, hx₀eq⟩ := A.eval_attained_of_val_mem_weights val hmem (ωSequence.const a)
  have hTne : T.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀W, ωSequence.const a, hx₀eq⟩⟩
  let x : ℚ := T.min' hTne
  have hxT : x ∈ T := Finset.min'_mem T hTne
  obtain ⟨hxW, w, hweq⟩ := Finset.mem_filter.mp hxT
  refine ⟨w, x, hxW, hweq, le_antisymm ?_ ?_⟩
  · have hbdd : BddBelow (Set.range (A.eval val)) := by
      refine ⟨(x : ℝ), ?_⟩
      rintro _ ⟨w', rfl⟩
      obtain ⟨_, y, hyW, _, hyeq⟩ := A.eval_attained_of_val_mem_weights val hmem w'
      rw [hyeq]
      exact Rat.cast_le.mpr (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hyW, w', hyeq⟩))
    rw [botVal_eq_sInf_range, ← hweq]
    exact csInf_le hbdd ⟨w, rfl⟩
  · refine A.le_botVal_of_forall_eval fun w' ↦ ?_
    obtain ⟨_, y, hyW, _, hyeq⟩ := A.eval_attained_of_val_mem_weights val hmem w'
    rw [hyeq]
    exact Rat.cast_le.mpr (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hyW, w', hyeq⟩))

/-- Given any infinite run `ρ` and indices `p < q` with `ρ.states p = ρ.states q`, folding the
segment `[p, q)` into a loop yields a lasso run whose stem weights agree with `ρ[0..p)` and whose
periodic weights agree with `ρ[p..q)`. -/
lemma exists_lasso_of_repeated_state {A : QuantAutomaton α Q} {w : ωSequence α}
    (ρ : A.Run w) {p q : ℕ} (hpq : p < q) (hst : ρ.states p = ρ.states q) :
    ∃ (u v : List α) (hv : v ≠ []) (ρ' : A.Run (lasso u v hv)),
      u.length = p ∧ v.length = q - p ∧
      (∀ i < p, ρ'.weights i = ρ.weights i) ∧
      (∀ k r, r < q - p → ρ'.weights (p + (k * (q - p) + r)) = ρ.weights (p + r)) := by
  let len : ℕ := q - p
  have hlen_pos : 0 < len := Nat.sub_pos_of_lt hpq
  have hpeq : p + len = q := Nat.add_sub_of_le hpq.le
  obtain ⟨r₁, hr₁⟩ := ρ.exists_extractFinRun 0 p
  obtain ⟨r₂, hr₂⟩ := ρ.exists_extractFinRun p len
  have hst' : ρ.states (p + len) = ρ.states p := by rw [hpeq]; exact hst.symm
  let u : List α := w.extract 0 p
  let v : List α := w.extract p (p + len)
  have hu_len : u.length = p := by simp [u, ωSequence.length_extract]
  have hv_len : v.length = len := by simp [v, ωSequence.length_extract]
  have hv_ne : v ≠ [] := by
    intro h
    have : v.length = 0 := by simp [h]
    omega
  let r₁' : FinRun A A.init u (ρ.states p) :=
    r₁.cast ρ.start (by simp [u]) (by simp)
  let r₂' : FinRun A (ρ.states p) v (ρ.states p) :=
    r₂.cast rfl rfl hst'
  let ρ' : A.Run (lasso u v hv_ne) :=
    FinRun.chainLasso hv_ne (fun _ ↦ ρ.states p) r₁' (fun _ ↦ r₂')
  refine ⟨u, v, hv_ne, ρ', hu_len, hv_len, ?_, ?_⟩
  · intro i hi
    change (FinRun.chainLasso hv_ne (fun _ ↦ ρ.states p) r₁' (fun _ ↦ r₂')).weights i =
      ρ.weights i
    rw [FinRun.chainLasso_weights_lt hv_ne (fun _ ↦ ρ.states p) r₁' _ (hu_len.symm ▸ hi)]
    have hget : r₁'.weights[i]'(by rw [r₁'.length_weights, hu_len]; exact hi) =
        (List.ofFn (fun j : Fin p ↦ ρ.weights (0 + j)))[i]'(by simp [hi]) := by
      simp only [r₁', FinRun.weights_cast, hr₁]
    rw [hget, List.getElem_ofFn, Nat.zero_add]
  · intro k r hr
    have hrv : r < v.length := hv_len.symm ▸ hr
    have hidx : p + (k * len + r) = u.length + (k * v.length + r) := by rw [hu_len, hv_len]
    change (FinRun.chainLasso hv_ne (fun _ ↦ ρ.states p) r₁' (fun _ ↦ r₂')).weights
      (p + (k * len + r)) = ρ.weights (p + r)
    rw [hidx, FinRun.chainLasso_weights_period hv_ne (fun _ ↦ ρ.states p) r₁' _ k r hrv]
    have hget : r₂'.weights[r]'(by rw [r₂'.length_weights, hv_len]; exact hr) =
        (List.ofFn (fun j : Fin len ↦ ρ.weights (p + j)))[r]'(by
          rw [List.length_ofFn]; exact hr) := by
      simp only [r₂', FinRun.weights_cast, hr₂]
    rw [hget, List.getElem_ofFn]

/-- Top value of an `Inf` automaton is attained by a lasso word (`main.tex:388`). -/
theorem exists_lasso_eval_eq_topVal_valInf [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    ∃ (u v : List α) (hv : v ≠ []), A.eval valInf (lasso u v hv) = A.topVal valInf := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  obtain ⟨w, x, _, hweq, htop⟩ :=
    A.exists_word_eval_eq_topVal_of_val_mem_weights valInf A.valInf_run_mem_weights
  obtain ⟨ρ, x', _, hρeq, hweq'⟩ :=
    A.eval_attained_of_val_mem_weights valInf A.valInf_run_mem_weights w
  have hx : (x : ℝ) = (x' : ℝ) := hweq.symm.trans hweq'
  have hge : ∀ i, (x : ℝ) ≤ (ρ.weights i : ℝ) :=
    (le_valInf_iff_of_finite_range (A.run_weights_mem ρ) (x : ℝ)).mp (by rw [hρeq, ← hx])
  obtain ⟨p, q, hne, hst⟩ := Finite.exists_ne_map_eq_of_infinite ρ.states
  have hpq : ∃ p q, p < q ∧ ρ.states p = ρ.states q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨p, q, h, hst⟩
    · exact ⟨q, p, h, hst.symm⟩
  obtain ⟨p, q, hlt, hst⟩ := hpq
  obtain ⟨u, v, hv, ρ', _, _, hstem, hloop⟩ := exists_lasso_of_repeated_state ρ hlt hst
  refine ⟨u, v, hv, le_antisymm (A.eval_le_topVal valBounded_valInf _) ?_⟩
  rw [htop]
  refine le_trans ?_ (A.le_eval_of_run valBounded_valInf ρ')
  rw [le_valInf_iff_of_finite_range (A.run_weights_mem ρ')]
  intro i
  by_cases hi : i < p
  · rw [hstem i hi]; exact hge i
  · push Not at hi
    have hlen : 0 < q - p := Nat.sub_pos_of_lt hlt
    have hdiv : i = p + ((i - p) / (q - p) * (q - p) + (i - p) % (q - p)) := by
      have h := Nat.div_add_mod (i - p) (q - p)
      rw [Nat.mul_comm] at h
      omega
    rw [hdiv, hloop _ _ (Nat.mod_lt _ hlen)]
    exact hge _

/-- Top value of a `Sup` automaton is attained by a lasso word (`main.tex:388`). -/
theorem exists_lasso_eval_eq_topVal_valSup [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    ∃ (u v : List α) (hv : v ≠ []), A.eval valSup (lasso u v hv) = A.topVal valSup := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  obtain ⟨w, x, _, hweq, htop⟩ :=
    A.exists_word_eval_eq_topVal_of_val_mem_weights valSup A.valSup_run_mem_weights
  obtain ⟨ρ, x', _, hρeq, hweq'⟩ :=
    A.eval_attained_of_val_mem_weights valSup A.valSup_run_mem_weights w
  have hx : (x : ℝ) = (x' : ℝ) := hweq.symm.trans hweq'
  obtain ⟨n₀, hn₀⟩ :=
    (le_valSup_iff_of_finite_range (A.run_weights_mem ρ) (x : ℝ)).mp (by rw [hρeq, ← hx])
  obtain ⟨i₁, i₂, hne, hst⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ ρ.states (n₀ + 1 + n))
  have hpq : ∃ p q, n₀ < p ∧ p < q ∧ ρ.states p = ρ.states q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨n₀ + 1 + i₁, n₀ + 1 + i₂, by omega, by omega, hst⟩
    · exact ⟨n₀ + 1 + i₂, n₀ + 1 + i₁, by omega, by omega, hst.symm⟩
  obtain ⟨p, q, hn₀p, hlt, hst⟩ := hpq
  obtain ⟨u, v, hv, ρ', _, _, hstem, _⟩ := exists_lasso_of_repeated_state ρ hlt hst
  refine ⟨u, v, hv, le_antisymm (A.eval_le_topVal valBounded_valSup _) ?_⟩
  rw [htop]
  refine le_trans ?_ (A.le_eval_of_run valBounded_valSup ρ')
  rw [le_valSup_iff_of_finite_range (A.run_weights_mem ρ')]
  exact ⟨n₀, by rw [hstem n₀ hn₀p]; exact hn₀⟩

/-- Top value of a `LimInf` automaton is attained by a lasso word (`main.tex:388`). -/
theorem exists_lasso_eval_eq_topVal_valLimInf [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    ∃ (u v : List α) (hv : v ≠ []), A.eval valLimInf (lasso u v hv) = A.topVal valLimInf := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  obtain ⟨w, x, _, hweq, htop⟩ :=
    A.exists_word_eval_eq_topVal_of_val_mem_weights valLimInf A.valLimInf_run_mem_weights
  obtain ⟨ρ, x', _, hρeq, hweq'⟩ :=
    A.eval_attained_of_val_mem_weights valLimInf A.valLimInf_run_mem_weights w
  have hx : (x : ℝ) = (x' : ℝ) := hweq.symm.trans hweq'
  have hev : ∀ᶠ n in atTop, (x : ℝ) ≤ (ρ.weights n : ℝ) :=
    (le_valLimInf_iff_of_finite_range (A.run_weights_mem ρ) (x : ℝ)).mp (by rw [hρeq, ← hx])
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨i₁, i₂, hne, hst⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ ρ.states (k + n))
  have hpq : ∃ p q, k ≤ p ∧ p < q ∧ ρ.states p = ρ.states q := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨k + i₁, k + i₂, by omega, by omega, hst⟩
    · exact ⟨k + i₂, k + i₁, by omega, by omega, hst.symm⟩
  obtain ⟨p, q, hkp, hlt, hst⟩ := hpq
  obtain ⟨u, v, hv, ρ', _, _, _, hloop⟩ := exists_lasso_of_repeated_state ρ hlt hst
  refine ⟨u, v, hv, le_antisymm (A.eval_le_topVal valBounded_valLimInf _) ?_⟩
  rw [htop]
  refine le_trans ?_ (A.le_eval_of_run valBounded_valLimInf ρ')
  rw [le_valLimInf_iff_of_finite_range (A.run_weights_mem ρ')]
  refine Filter.eventually_atTop.mpr ⟨p, fun i hi ↦ ?_⟩
  have hlen : 0 < q - p := Nat.sub_pos_of_lt hlt
  have hdiv : i = p + ((i - p) / (q - p) * (q - p) + (i - p) % (q - p)) := by
    have h := Nat.div_add_mod (i - p) (q - p)
    rw [Nat.mul_comm] at h
    omega
  rw [hdiv, hloop _ _ (Nat.mod_lt _ hlen)]
  exact hk _ (by omega)

/-- Top value of a `LimSup` automaton is attained by a lasso word (`main.tex:388`). -/
theorem exists_lasso_eval_eq_topVal_valLimSup [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) :
    ∃ (u v : List α) (hv : v ≠ []), A.eval valLimSup (lasso u v hv) = A.topVal valLimSup := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  obtain ⟨w, x, _, hweq, htop⟩ :=
    A.exists_word_eval_eq_topVal_of_val_mem_weights valLimSup A.valLimSup_run_mem_weights
  obtain ⟨ρ, x', _, hρeq, hweq'⟩ :=
    A.eval_attained_of_val_mem_weights valLimSup A.valLimSup_run_mem_weights w
  have hx : (x : ℝ) = (x' : ℝ) := hweq.symm.trans hweq'
  have hfreq : ∃ᶠ n in atTop, (x : ℝ) ≤ (ρ.weights n : ℝ) :=
    (le_valLimSup_iff_of_finite_range (A.run_weights_mem ρ) (x : ℝ)).mp (by rw [hρeq, ← hx])
  obtain ⟨f, hf_mono, hf_ge⟩ := ωSequence.frequently_iff_strictMono.mp hfreq
  obtain ⟨a, b, hne, hst⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ ρ.states (f n))
  have hpq : ∃ p q, p < q ∧ ρ.states p = ρ.states q ∧ (x : ℝ) ≤ (ρ.weights p : ℝ) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨f a, f b, hf_mono h, hst, hf_ge a⟩
    · exact ⟨f b, f a, hf_mono h, hst.symm, hf_ge b⟩
  obtain ⟨p, q, hlt, hst, hxp⟩ := hpq
  obtain ⟨u, v, hv, ρ', _, _, _, hloop⟩ := exists_lasso_of_repeated_state ρ hlt hst
  refine ⟨u, v, hv, le_antisymm (A.eval_le_topVal valBounded_valLimSup _) ?_⟩
  rw [htop]
  refine le_trans ?_ (A.le_eval_of_run valBounded_valLimSup ρ')
  rw [le_valLimSup_iff_of_finite_range (A.run_weights_mem ρ')]
  rw [Filter.frequently_atTop]
  intro N
  have hlen : 0 < q - p := Nat.sub_pos_of_lt hlt
  refine ⟨p + (N * (q - p) + 0), ?_, ?_⟩
  · have hmul : N ≤ N * (q - p) := Nat.le_mul_of_pos_right N hlen
    omega
  · rw [hloop N 0 hlen, Nat.add_zero]
    exact hxp

theorem isNonEmpty_iff_le_topVal_valInf [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) (v : ℚ) :
    A.IsNonEmpty valInf v ↔ (v : ℝ) ≤ A.topVal valInf := by
  obtain ⟨u, v', hv', hw⟩ := A.exists_lasso_eval_eq_topVal_valInf
  exact A.isNonEmpty_iff_le_topVal_of_attained valBounded_valInf ⟨lasso u v' hv', hw⟩ v

theorem isNonEmpty_iff_le_topVal_valSup [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) (v : ℚ) :
    A.IsNonEmpty valSup v ↔ (v : ℝ) ≤ A.topVal valSup := by
  obtain ⟨u, v', hv', hw⟩ := A.exists_lasso_eval_eq_topVal_valSup
  exact A.isNonEmpty_iff_le_topVal_of_attained valBounded_valSup ⟨lasso u v' hv', hw⟩ v

theorem isNonEmpty_iff_le_topVal_valLimInf [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) (v : ℚ) :
    A.IsNonEmpty valLimInf v ↔ (v : ℝ) ≤ A.topVal valLimInf := by
  obtain ⟨u, v', hv', hw⟩ := A.exists_lasso_eval_eq_topVal_valLimInf
  exact A.isNonEmpty_iff_le_topVal_of_attained valBounded_valLimInf ⟨lasso u v' hv', hw⟩ v

theorem isNonEmpty_iff_le_topVal_valLimSup [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) (v : ℚ) :
    A.IsNonEmpty valLimSup v ↔ (v : ℝ) ≤ A.topVal valLimSup := by
  obtain ⟨u, v', hv', hw⟩ := A.exists_lasso_eval_eq_topVal_valLimSup
  exact A.isNonEmpty_iff_le_topVal_of_attained valBounded_valLimSup ⟨lasso u v' hv', hw⟩ v

/-! ### Universality and bottom value characterizations -/

/-- `A` is universal with respect to `v` iff `v ≤ botVal A val` (`main.tex:401`). -/
theorem isUniversal_iff_le_botVal [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) (v : ℚ) :
    A.IsUniversal val v ↔ (v : ℝ) ≤ A.botVal val := by
  rw [isUniversal_iff]
  constructor
  · exact A.le_botVal_of_forall_eval
  · intro hv w
    exact hv.trans (A.botVal_le_eval hb w)

/-- For a deterministic automaton `A`, `botVal A val = - topVal A.negWeights valDual`
(`main.tex:403`). -/
theorem botVal_eq_neg_topVal_negWeights_of_isDeterministic [Fintype Q] [Fintype α] [Nonempty α]
    {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    {val valDual : ValFunc} (hb : ValBounded val)
    (hdual : ∀ v : ℕ → ℚ, SeqBounded v A.minWeight A.maxWeight →
      valDual (fun i ↦ -v i) = -val v) :
    A.botVal val = -A.negWeights.topVal valDual := by
  have hdet_neg : A.negWeights.IsDeterministic := isDeterministic_iff.mpr fun q a ↦ by
    classical
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (isDeterministic_iff.mp hdet q a)
    have hdelta : A.negWeights.delta q a = {(-p.1, p.2)} := by
      ext ⟨y, r⟩
      rw [mem_negWeights_delta, hp, Finset.mem_singleton]
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨x, hxp, rfl⟩
        rcases p with ⟨p1, p2⟩
        simp only [Prod.mk.injEq] at hxp
        exact ⟨by rw [hxp.1], hxp.2⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨p.1, rfl, rfl⟩
    rw [hdelta, Finset.card_singleton]
  have heval_eq : ∀ w : ωSequence α, A.negWeights.eval valDual w = -A.eval val w := by
    intro w
    obtain ⟨ρ⟩ := A.run_nonempty w
    let ρ' : A.negWeights.Run w := {
      states := ρ.states
      weights := fun i ↦ -ρ.weights i
      start := by rw [negWeights_init]; exact ρ.start
      step := fun i ↦ (mem_negWeights_delta A).mpr ⟨ρ.weights i, ρ.step i, rfl⟩
    }
    rw [eval_eq_of_isDeterministic hdet val ρ, eval_eq_of_isDeterministic hdet_neg valDual ρ']
    exact hdual ρ.weights (A.run_seqBounded ρ)
  have hrange : Set.range (A.negWeights.eval valDual) = Neg.neg '' Set.range (A.eval val) := by
    ext r
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨A.eval val w, ⟨w, rfl⟩, (heval_eq w).symm⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, heval_eq w⟩
  rw [botVal_eq_sInf_range, topVal_eq_sSup_range, hrange]
  have hne := A.range_eval_nonempty val
  have hbd := A.range_eval_bddBelow hb
  have hbd' : BddAbove (Neg.neg '' Set.range (A.eval val)) := by
    obtain ⟨L, hL⟩ := hbd
    exact ⟨-L, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hL hy)⟩
  apply le_antisymm
  · rw [le_neg]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact neg_le_neg (csInf_le hbd hy)
  · refine le_csInf hne fun y hy ↦ ?_
    have := le_csSup hbd' ⟨y, hy, rfl⟩
    linarith

/-- For a nondeterministic `Inf`, `Sup`, `LimInf`, or `LimSup` automaton `A`, `botVal A val` equals
the largest weight `x ∈ A.weights` such that the constant automaton with weight `x` is included in
`A` (`main.tex:404-405`). -/
theorem botVal_eq_max_included_const_of_val_mem_weights [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val)
    (hmem : ∀ (w : ωSequence α) (ρ : A.Run w), ∃ x ∈ A.weights, val ρ.weights = (x : ℝ))
    (hconst : ∀ c : ℚ, val (fun _ ↦ c) = (c : ℝ)) :
    ∃ x : ℚ,
      IsGreatest { y : ℚ | y ∈ A.weights ∧ (constAutomaton α y).IsIncluded A val } x ∧
      A.botVal val = (x : ℝ) := by
  classical
  obtain ⟨w₀, x₀, hx₀W, hw₀eq, hbot⟩ := A.exists_word_eval_eq_botVal_of_val_mem_weights val hmem
  let S : Finset ℚ := A.weights.filter fun x ↦ (constAutomaton α x).IsIncluded A val
  have hx₀S : x₀ ∈ S := Finset.mem_filter.mpr ⟨hx₀W, isIncluded_iff.mpr fun w ↦ by
    rw [eval_constAutomaton_of_const (hconst x₀) w, ← hbot]
    exact A.botVal_le_eval hb w⟩
  have hSne : S.Nonempty := ⟨x₀, hx₀S⟩
  let x : ℚ := S.max' hSne
  have hmax_mem : x ∈ S := Finset.max'_mem S hSne
  refine ⟨x, ⟨Finset.mem_filter.mp hmax_mem,
      fun y hy ↦ Finset.le_max' S y (Finset.mem_filter.mpr hy)⟩, ?_⟩
  have hle1 : (x₀ : ℝ) ≤ (x : ℝ) := Rat.cast_le.mpr (Finset.le_max' S x₀ hx₀S)
  have hle2 : (x : ℝ) ≤ (x₀ : ℝ) := by
    have hinc := isIncluded_iff.mp (Finset.mem_filter.mp hmax_mem).2 w₀
    rw [eval_constAutomaton_of_const (hconst _) w₀, hw₀eq] at hinc
    exact hinc
  rw [hbot]
  exact le_antisymm hle1 hle2

/-! ### Inclusion via boolean threshold languages (`main.tex:415`) -/

/-- For `Inf`, `Sup`, `LimInf`, and `LimSup` automata, `A` is included in `B` iff
`L(A, v) ⊆ L(B, v)` for every transition weight `v` of `A` (`main.tex:415`). -/
theorem isIncluded_iff_thresholdLang_subset {Q₂ : Type*} [Fintype Q] [Fintype α]
    (A : QuantAutomaton α Q) (B : QuantAutomaton α Q₂) (val : ValFunc)
    (hmem : ∀ (w : ωSequence α) (ρ : A.Run w), ∃ x ∈ A.weights, val ρ.weights = (x : ℝ)) :
    A.IsIncluded B val ↔ ∀ v ∈ A.weights, A.thresholdLang val v ≤ B.thresholdLang val v := by
  rw [isIncluded_iff]
  constructor
  · intro hinc v _
    rw [ωLanguage.le_def]
    intro w hw
    change w ∈ B.thresholdLang val v
    change w ∈ A.thresholdLang val v at hw
    rw [mem_thresholdLang] at hw ⊢
    exact hw.trans (hinc w)
  · intro hsub w
    obtain ⟨_, v, hvW, _, hweq⟩ := A.eval_attained_of_val_mem_weights val hmem w
    have hmemA : w ∈ (A.thresholdLang val v).toSet := by
      change w ∈ A.thresholdLang val v
      rw [mem_thresholdLang, hweq]
    have hmemB : w ∈ B.thresholdLang val v := (ωLanguage.le_def _ _).mp (hsub v hvW) hmemA
    rw [mem_thresholdLang] at hmemB
    rwa [hweq]

theorem isIncluded_valInf_iff_thresholdLang {Q₂ : Type*} [Fintype Q] [Fintype α]
    (A : QuantAutomaton α Q) (B : QuantAutomaton α Q₂) :
    A.IsIncluded B valInf ↔
      ∀ v ∈ A.weights, A.thresholdLang valInf v ≤ B.thresholdLang valInf v :=
  A.isIncluded_iff_thresholdLang_subset B valInf A.valInf_run_mem_weights

theorem isIncluded_valSup_iff_thresholdLang {Q₂ : Type*} [Fintype Q] [Fintype α]
    (A : QuantAutomaton α Q) (B : QuantAutomaton α Q₂) :
    A.IsIncluded B valSup ↔
      ∀ v ∈ A.weights, A.thresholdLang valSup v ≤ B.thresholdLang valSup v :=
  A.isIncluded_iff_thresholdLang_subset B valSup A.valSup_run_mem_weights

theorem isIncluded_valLimInf_iff_thresholdLang {Q₂ : Type*} [Fintype Q] [Fintype α]
    (A : QuantAutomaton α Q) (B : QuantAutomaton α Q₂) :
    A.IsIncluded B valLimInf ↔
      ∀ v ∈ A.weights, A.thresholdLang valLimInf v ≤ B.thresholdLang valLimInf v :=
  A.isIncluded_iff_thresholdLang_subset B valLimInf A.valLimInf_run_mem_weights

theorem isIncluded_valLimSup_iff_thresholdLang {Q₂ : Type*} [Fintype Q] [Fintype α]
    (A : QuantAutomaton α Q) (B : QuantAutomaton α Q₂) :
    A.IsIncluded B valLimSup ↔
      ∀ v ∈ A.weights, A.thresholdLang valLimSup v ≤ B.thresholdLang valLimSup v :=
  A.isIncluded_iff_thresholdLang_subset B valLimSup A.valLimSup_run_mem_weights

/-! ### Constant-function problem (`main.tex:421-427`) -/

/-- A bounded automaton defines a constant function iff every word attains at least `topVal`
(i.e. universality w.r.t. `topVal`, `main.tex:427`). -/
theorem isConstant_iff_forall_topVal_le [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) :
    A.IsConstant val ↔ ∀ w : ωSequence α, A.topVal val ≤ A.eval val w := by
  rw [isConstant_iff]
  constructor
  · rintro ⟨c, hc⟩ w
    have htop : A.topVal val = c := by
      have hrange : Set.range (A.eval val) = {c} := by
        ext r
        simp only [Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w', rfl⟩; exact hc w'
        · rintro rfl; obtain ⟨a⟩ := ‹Nonempty α›; exact ⟨ωSequence.const a, hc _⟩
      rw [topVal_eq_sSup_range, hrange, csSup_singleton]
    rw [htop, hc w]
  · intro h
    exact ⟨A.topVal val, fun w ↦ le_antisymm (A.eval_le_topVal hb w) (h w)⟩

/-- Equivalently, a bounded automaton is constant iff `botVal = topVal`. -/
theorem isConstant_iff_botVal_eq_topVal [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) :
    A.IsConstant val ↔ A.botVal val = A.topVal val := by
  rw [A.isConstant_iff_forall_topVal_le hb]
  constructor
  · intro h
    exact le_antisymm (A.botVal_le_topVal hb) (A.le_botVal_of_forall_eval h)
  · intro h w
    rw [← h]
    exact A.botVal_le_eval hb w

/-! ### Deterministic monitoring soundness (`main.tex:743-746`) -/

/-- Deterministic transition step of a deterministic quantitative automaton. -/
noncomputable def detStep (A : QuantAutomaton α Q) (q : Q) (a : α) : Q :=
  (A.total q a).choose.2

/-- Deterministic state reached after reading a finite word `u`. -/
noncomputable def detRunState (A : QuantAutomaton α Q) : Q → List α → Q
  | q, [] => q
  | q, a :: u => detRunState A (detStep A q a) u

lemma detRunState_exists_finRun (A : QuantAutomaton α Q) (q : Q) (u : List α) :
    Nonempty (FinRun A q u (detRunState A q u)) := by
  induction u generalizing q with
  | nil => exact ⟨.nil q⟩
  | cons a u ih =>
    obtain ⟨r⟩ := ih (detStep A q a)
    exact ⟨.cons (A.total q a).choose.1 (A.total q a).choose_spec r⟩

lemma detRunState_unique {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    {q q' : Q} {u : List α} (r : FinRun A q u q') : q' = detRunState A q u := by
  induction r with
  | nil q => rfl
  | @cons q0 q1 q2 a u x h rest ih =>
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (isDeterministic_iff.mp hdet q0 a)
    have h1 : (x, q1) ∈ ({p} : Finset (ℚ × Q)) := hp ▸ h
    have h2 : (A.total q0 a).choose ∈ ({p} : Finset (ℚ × Q)) := hp ▸ (A.total q0 a).choose_spec
    rw [Finset.mem_singleton] at h1 h2
    have hq1 : q1 = detStep A q0 a := by
      have heq := h1.trans h2.symm
      simpa [detStep] using congrArg Prod.snd heq
    rw [ih, detRunState, hq1]

/-- For a deterministic automaton with a prefix-independent value function, the value on `u ++ω w`
equals the value of `A^q` on `w`, where `q = detRunState A A.init u`. -/
lemma eval_append_eq_fromState_of_isDeterministic [Finite Q] [Finite α] [Nonempty α]
    {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    {val : ValFunc} (hpi : IsPrefixIndep val) (u : List α) (w : ωSequence α) :
    A.eval val (u ++ω w) = (A.fromState (detRunState A A.init u)).eval val w := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  obtain ⟨r⟩ := detRunState_exists_finRun A A.init u
  obtain ⟨ρ₂⟩ := (A.fromState (detRunState A A.init u)).run_nonempty w
  let ρ₁ : A.Run (u ++ω w) := r.prependRun ρ₂
  have hdet_q : (A.fromState (detRunState A A.init u)).IsDeterministic :=
    isDeterministic_fromState hdet _
  rw [eval_eq_of_isDeterministic hdet val ρ₁, eval_eq_of_isDeterministic hdet_q val ρ₂]
  have hshift : (fun i ↦ ρ₁.weights (i + u.length)) = ρ₂.weights := funext fun i ↦ by
    rw [FinRun.prependRun_weights_ge r ρ₂ (Nat.le_add_left _ _), Nat.add_sub_cancel]
  rw [← hshift]
  exact (isPrefixIndep_iff.mp hpi ρ₁.weights A.minWeight A.maxWeight
    (A.run_seqBounded ρ₁) u.length).symm

/-- Soundness of the QuAK deterministic monitor (`main.tex:743-746`): after reading prefix `u`
reaching state `q`, the supremum over all continuations `w'` equals `topVal (A.fromState q)`. -/
theorem monitor_sup_eq_topVal [Finite Q] [Finite α] [Nonempty α]
    {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    {val : ValFunc} (hpi : IsPrefixIndep val) (u : List α) :
    (⨆ w' : ωSequence α, A.eval val (u ++ω w')) =
      (A.fromState (detRunState A A.init u)).topVal val := by
  rw [topVal_eq_sSup_range, iSup]
  congr 1
  ext r
  simp only [Set.mem_range]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, by rwa [← eval_append_eq_fromState_of_isDeterministic hdet hpi u w]⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, by rwa [eval_append_eq_fromState_of_isDeterministic hdet hpi u w]⟩⟩

/-- Soundness of the QuAK deterministic monitor (`main.tex:743-746`): after reading prefix `u`
reaching state `q`, the infimum over all continuations `w'` equals `botVal (A.fromState q)`. -/
theorem monitor_inf_eq_botVal [Finite Q] [Finite α] [Nonempty α]
    {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    {val : ValFunc} (hpi : IsPrefixIndep val) (u : List α) :
    (⨅ w' : ωSequence α, A.eval val (u ++ω w')) =
      (A.fromState (detRunState A A.init u)).botVal val := by
  rw [botVal_eq_sInf_range, iInf]
  congr 1
  ext r
  simp only [Set.mem_range]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, by rwa [← eval_append_eq_fromState_of_isDeterministic hdet hpi u w]⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, by rwa [eval_append_eq_fromState_of_isDeterministic hdet hpi u w]⟩⟩

/-- Enclosure of `A(w)` within the monitor's `[botVal, topVal]` interval along any execution `w`. -/
theorem monitor_bounds_enclose [Finite Q] [Finite α] [Nonempty α]
    {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    {val : ValFunc} (hb : ValBounded val) (hpi : IsPrefixIndep val)
    (w : ωSequence α) (n : ℕ) :
    (A.fromState (detRunState A A.init (w.take n))).botVal val ≤ A.eval val w ∧
    A.eval val w ≤ (A.fromState (detRunState A A.init (w.take n))).topVal val := by
  have hrew : A.eval val w =
      (A.fromState (detRunState A A.init (w.take n))).eval val (w.drop n) := by
    rw [← eval_append_eq_fromState_of_isDeterministic hdet hpi (w.take n) (w.drop n),
      ωSequence.append_take_drop]
  rw [hrew]
  exact ⟨(A.fromState _).botVal_le_eval hb _, (A.fromState _).eval_le_topVal hb _⟩

/-- Monotonicity of the monitor's lower and upper bounds as a new letter `a` is read. -/
theorem monitor_bounds_mono [Finite Q] [Finite α] [Nonempty α]
    {A : QuantAutomaton α Q} (hdet : A.IsDeterministic)
    {val : ValFunc} (hb : ValBounded val) (hpi : IsPrefixIndep val)
    (u : List α) (a : α) :
    (A.fromState (detRunState A A.init u)).botVal val ≤
      (A.fromState (detRunState A A.init (u ++ [a]))).botVal val ∧
    (A.fromState (detRunState A A.init (u ++ [a]))).topVal val ≤
      (A.fromState (detRunState A A.init u)).topVal val := by
  have hsub : ∀ w' : ωSequence α,
      (A.fromState (detRunState A A.init (u ++ [a]))).eval val w' =
        (A.fromState (detRunState A A.init u)).eval val ([a] ++ω w') := fun w' ↦ by
    rw [← eval_append_eq_fromState_of_isDeterministic hdet hpi (u ++ [a]) w',
      ← eval_append_eq_fromState_of_isDeterministic hdet hpi u ([a] ++ω w'),
      ωSequence.append_append_ωSequence]
  constructor
  · refine (A.fromState _).le_botVal_of_forall_eval fun w' ↦ ?_
    rw [hsub w']
    exact (A.fromState _).botVal_le_eval hb ([a] ++ω w')
  · refine (A.fromState _).topVal_le_of_forall_eval fun w' ↦ ?_
    rw [hsub w']
    exact (A.fromState _).eval_le_topVal hb ([a] ++ω w')

end QuantAutomaton

end Papers.arxiv_2409_03569
