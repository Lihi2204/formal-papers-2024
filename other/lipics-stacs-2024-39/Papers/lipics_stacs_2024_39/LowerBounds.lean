module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.ENat.Basic
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.ESetIncReductions
public import Papers.lipics_stacs_2024_39.PatternMatrix
public import Papers.lipics_stacs_2024_39.QuantumPattern

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Permutation-Invariant Functions (Lemmas 15–17, Theorem 13, Theorem 7 Lower)

This module proves the general lower bounds on `Q*(f)` and `log₂ approxRank(f)` in terms of the
complexity measure `m(f)` (`measureM f`):

* **Lemma 16** (`lemma16_QStar_esetInc_reduce`, `lemma16_approxRank_esetInc_reduce`): reduction of
  arbitrary feasible `ESetInc` instances to `(n₁ + n₂, n₁ + n₂, n₁, g)` on `n₁ + 3 n₂` bits.
* **Lemma 17** (`lemma17_QStar_esetInc_lower`, `lemma17_approxRank_esetInc_lower`): lower bound
  `Ω(√(n₁ n₂) / g)` on the normalized instances by reduction to Lemmas 19 and 29 across Cases 1–3.
* **Lemma 15** (`lemma15_QStar_esetInc_lower`, `lemma15_approxRank_esetInc_lower`): combined lower
  bound `Ω(√(n₁ n₂) / g)` for any feasible `ESetInc_{a,b,c,g}^n`.
* **Theorem 13** (`theorem13_quantum_lower`): `Q*(f) ≥ Ω(m(f))` for every permutation-invariant `f`.
* **Theorem 7 (lower bound)** (`theorem7_log_approxRank_lower`):
  `log₂ approxRank(f) ≥ Ω(m(f))` for every permutation-invariant `f`.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Real

/-! ### Subfunction and Feasibility Helpers -/

private theorem approxRankFun_mono_subfun {X Y : Type*} [Fintype Y]
    {f g : X → Y → Option Bool} (hsub : ∀ x y v, f x y = some v → g x y = some v) :
    approxRankFun f ≤ approxRankFun g := by
  change approxRank (2 / 3) f ≤ approxRank (2 / 3) g
  rw [le_approxRank_iff (by norm_num)]
  intro A hA
  refine approxRank_le_rank ?_
  refine ⟨fun x y v hv ↦ hA.1 x y v (hsub x y v hv), hA.2⟩

private theorem approxRankFun_flip_le {X Y : Type*} [Fintype Y] (f : X → Y → Option Bool) :
    approxRankFun (fun x y ↦ (f x y).map Bool.not) ≤ approxRankFun f := by
  change approxRank (2 / 3) (fun x y ↦ (f x y).map Bool.not) ≤ approxRank (2 / 3) f
  rw [le_approxRank_iff (by norm_num)]
  intro A hA
  have hneg : ApproxMatrix (fun x y ↦ (f x y).map Bool.not) (2 / 3) (-A) := by
    refine ⟨fun x y v hv ↦ ?_, fun x y ↦ ?_⟩
    · cases hf : f x y with
      | none => simp [hf] at hv
      | some b =>
        simp only [hf, Option.map_some, Option.some.injEq] at hv
        subst hv
        have hb := hA.1 x y b hf
        cases b
        · simp only [Matrix.neg_apply, Bool.not_false, optSignVal_some_true,
            optSignVal_some_false] at hb ⊢
          rw [show -A x y - (-1) = -(A x y - 1) by ring, abs_neg]; exact hb
        · simp only [Matrix.neg_apply, Bool.not_true, optSignVal_some_false,
            optSignVal_some_true] at hb ⊢
          rw [show -A x y - 1 = -(A x y - (-1)) by ring, abs_neg]; exact hb
    · simpa [Matrix.neg_apply, abs_neg] using hA.2 x y
  have hrank : (-A).rank ≤ A.rank := by
    rw [Matrix.rank, Matrix.rank, show (-A).mulVecLin = -A.mulVecLin by ext; simp,
      LinearMap.range_neg]
  exact (approxRank_le_rank hneg).trans hrank

private theorem approxRankFun_flip_eq {X Y : Type*} [Fintype Y] (f : X → Y → Option Bool) :
    approxRankFun (fun x y ↦ (f x y).map Bool.not) = approxRankFun f := by
  refine le_antisymm (approxRankFun_flip_le f) ?_
  have hinv : f = fun x y ↦ ((f x y).map Bool.not).map Bool.not := by
    funext x y; cases h : f x y <;> simp
  conv_lhs => rw [hinv]
  exact approxRankFun_flip_le _

private theorem QStar_flip_eq {X Y : Type*} (f : X → Y → Option Bool) :
    PublicCoinQuantum.QStar (fun x y ↦ (f x y).map Bool.not) = PublicCoinQuantum.QStar f := by
  rw [PublicCoinQuantum.QStar_eq_entangledComplexity,
    PublicCoinQuantum.QStar_eq_entangledComplexity]
  refine le_antisymm (PublicCoinQuantum.entangledComplexity_flip_le (1 / 3) f) ?_
  have hinv : f = fun x y ↦ ((f x y).map Bool.not).map Bool.not := by
    funext x y; cases h : f x y <;> simp
  conv_lhs => rw [hinv]
  exact PublicCoinQuantum.entangledComplexity_flip_le (1 / 3) _

private theorem esetInc_subfun_of_isJump {n a b : ℕ} {f : PartialBoolFun n}
    (hf : IsPermInvariant f) {c g : ℝ} (hjump : IsJump f a b c g) :
    (∀ x y v, esetInc n a b c g x y = some v → f x y = some v) ∨
      (∀ x y v, esetInc n a b c g x y = some v → (f x y).map Bool.not = some v) := by
  obtain ⟨l, u, hlu, hl, hu, v₁, v₂, hfl, hfu, hne, _⟩ := hjump
  have hextract : ∀ x y v, esetInc n a b c g x y = some v →
      weight x = a ∧ weight y = b ∧
        ((weight (bitAnd x y) = l ∧ v = true) ∨ (weight (bitAnd x y) = u ∧ v = false)) := by
    intro x y v hv
    rw [esetInc_apply] at hv
    split_ifs at hv with hxy hlo hhi
    · refine ⟨hxy.1, hxy.2, Or.inl ⟨?_, ?_⟩⟩
      · have hcast : (weight (bitAnd x y) : ℝ) = l := by linarith
        exact_mod_cast hcast
      · exact (Option.some.inj hv).symm
    · refine ⟨hxy.1, hxy.2, Or.inr ⟨?_, ?_⟩⟩
      · have hcast : (weight (bitAnd x y) : ℝ) = u := by linarith
        exact_mod_cast hcast
      · exact (Option.some.inj hv).symm
  cases hv1 : v₁ <;> cases hv2 : v₂
  · exact absurd (hv1.trans hv2.symm) hne
  · right
    intro x y v hv
    obtain ⟨hx, hy, ⟨hw, rfl⟩ | ⟨hw, rfl⟩⟩ := hextract x y v hv
    · rw [eq_sliceFun_of_isPermInvariant hf x y, hx, hy, hw, hfl, hv1]; rfl
    · rw [eq_sliceFun_of_isPermInvariant hf x y, hx, hy, hw, hfu, hv2]; rfl
  · left
    intro x y v hv
    obtain ⟨hx, hy, ⟨hw, rfl⟩ | ⟨hw, rfl⟩⟩ := hextract x y v hv
    · rw [eq_sliceFun_of_isPermInvariant hf x y, hx, hy, hw, hfl, hv1]
    · rw [eq_sliceFun_of_isPermInvariant hf x y, hx, hy, hw, hfu, hv2]
  · exact absurd (hv1.trans hv2.symm) hne

private theorem QStar_esetInc_le_of_isJump {n a b : ℕ} {f : PartialBoolFun n}
    (hf : IsPermInvariant f) {c g : ℝ} (hjump : IsJump f a b c g) :
    PublicCoinQuantum.QStar (esetInc n a b c g) ≤ PublicCoinQuantum.QStar f := by
  rcases esetInc_subfun_of_isJump hf hjump with hsub | hsub
  · simp only [PublicCoinQuantum.QStar_eq_entangledComplexity]
    exact PublicCoinQuantum.entangledComplexity_mono_subfun (by norm_num) hsub
  · rw [← QStar_flip_eq f]
    simp only [PublicCoinQuantum.QStar_eq_entangledComplexity]
    exact PublicCoinQuantum.entangledComplexity_mono_subfun (by norm_num) hsub

private theorem approxRankFun_esetInc_le_of_isJump {n a b : ℕ} {f : PartialBoolFun n}
    (hf : IsPermInvariant f) {c g : ℝ} (hjump : IsJump f a b c g) :
    approxRankFun (esetInc n a b c g) ≤ approxRankFun f := by
  rcases esetInc_subfun_of_isJump hf hjump with hsub | hsub
  · exact approxRankFun_mono_subfun hsub
  · rw [← approxRankFun_flip_eq f]
    exact approxRankFun_mono_subfun hsub

/-- Feasibility predicate for `esetInc n a b c g` corresponding to `c + g, c - g ∈ ℤ` in the
paper (there exists `0 ≤ l < u` with `c - g = l`, `c + g =
  u`, and feasible intersection weights). -/
@[expose] def ESetIncFeasible (n a b : ℕ) (c g : ℝ) : Prop :=
  ∃ l u : ℕ, l < u ∧ (l : ℝ) = c - g ∧ (u : ℝ) = c + g ∧
    a ≤ n ∧ b ≤ n ∧ u ≤ a ∧ u ≤ b ∧ a + b ≤ n + l

private theorem esetIncFeasible_of_isJump {n a b : ℕ} {f : PartialBoolFun n} {c g : ℝ}
    (hjump : IsJump f a b c g) : ESetIncFeasible n a b c g := by
  obtain ⟨l, u, hlu, hl, hu, v₁, v₂, hfl, hfu, _, _⟩ := hjump
  have h1 : a ≤ n ∧ b ≤ n ∧ l ≤ a ∧ l ≤ b ∧ a + b ≤ n + l := by
    by_contra h
    rw [sliceFun_eq_ite] at hfl
    simp only [h, ↓reduceIte] at hfl
    cases hfl
  have h2 : a ≤ n ∧ b ≤ n ∧ u ≤ a ∧ u ≤ b ∧ a + b ≤ n + u := by
    by_contra h
    rw [sliceFun_eq_ite] at hfu
    simp only [h, ↓reduceIte] at hfu
    cases hfu
  exact ⟨l, u, hlu, hl, hu, h1.1, h1.2.1, h2.2.2.1, h2.2.2.2.1, h1.2.2.2.2⟩

private theorem esetIncFeasible_flip_right {n a b : ℕ} {c g : ℝ}
    (h : ESetIncFeasible n a b c g) :
    ESetIncFeasible n a (n - b) ((a : ℝ) - c) g := by
  obtain ⟨l, u, hlu, hl, hu, ha, hb, hua, hub, hab⟩ := h
  refine ⟨a - u, a - l, by omega, ?_, ?_, ha, Nat.sub_le n b, by omega, by omega, by omega⟩
  · rw [Nat.cast_sub hua]; linarith
  · rw [Nat.cast_sub (by omega : l ≤ a)]; linarith

private theorem esetIncFeasible_flip_left {n a b : ℕ} {c g : ℝ}
    (h : ESetIncFeasible n a b c g) :
    ESetIncFeasible n (n - a) b ((b : ℝ) - c) g := by
  obtain ⟨l, u, hlu, hl, hu, ha, hb, hua, hub, hab⟩ := h
  refine ⟨b - u, b - l, by omega, ?_, ?_, Nat.sub_le n a, hb, by omega, by omega, by omega⟩
  · rw [Nat.cast_sub hub]; linarith
  · rw [Nat.cast_sub (by omega : l ≤ b)]; linarith

private theorem esetIncFeasible_bounds {n a b : ℕ} {c g : ℝ} (h : ESetIncFeasible n a b c g) :
    0 < g ∧ g ≤ n1Val n a b c ∧ n1Val n a b c ≤ n2Val n a b c := by
  obtain ⟨l, u, hlu, hl, hu, _, _, hua, hub, hab⟩ := h
  have hg : 0 < g := by
    have : (l : ℝ) < u := by exact_mod_cast hlu
    linarith
  have hn1 : g ≤ n1Val n a b c := by
    change g ≤ min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
    simp only [le_min_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : (u : ℝ) ≤ a := by exact_mod_cast hua
      linarith
    · have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      linarith
    · have : (u : ℝ) ≤ b := by exact_mod_cast hub
      linarith
    · have : (a : ℝ) + b ≤ n + l := by exact_mod_cast hab
      linarith
  exact ⟨hg, hn1, n1Val_le_n2Val n a b c⟩

private theorem n1Val_n2Val_flip_right_of_le {n a b : ℕ} (hb : b ≤ n) (c : ℝ) :
    n1Val n a (n - b) ((a : ℝ) - c) = n1Val n a b c ∧
      n2Val n a (n - b) ((a : ℝ) - c) = n2Val n a b c := by
  have hb_cast : ((n - b : ℕ) : ℝ) = (n : ℝ) - b := Nat.cast_sub hb
  have e1 : (a : ℝ) - ((a : ℝ) - c) = c := by ring
  have e2 : (n : ℝ) - (b : ℝ) - ((a : ℝ) - c) = (n : ℝ) - a - b + c := by ring
  have e3 : (n : ℝ) - a - ((n : ℝ) - (b : ℝ)) + ((a : ℝ) - c) = (b : ℝ) - c := by ring
  constructor
  · change min (min ((a : ℝ) - ((a : ℝ) - c)) ((a : ℝ) - c))
        (min (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) ((n : ℝ) - a - ((n - b : ℕ) : ℝ) +
          ((a : ℝ) - c))) =
      min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
    rw [hb_cast, e1, e2, e3, min_comm c ((a : ℝ) - c),
      min_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c)]
  · change min (max (min ((a : ℝ) - ((a : ℝ) - c)) ((a : ℝ) - c))
          (min (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) ((n : ℝ) - a - ((n - b : ℕ) : ℝ) +
            ((a : ℝ) - c))))
        (min (max ((a : ℝ) - ((a : ℝ) - c)) ((a : ℝ) - c))
          (max (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) ((n : ℝ) - a - ((n - b : ℕ) : ℝ) +
            ((a : ℝ) - c)))) =
      min (max (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
        (min (max ((a : ℝ) - c) c) (max ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
    rw [hb_cast, e1, e2, e3, min_comm c ((a : ℝ) - c), max_comm c ((a : ℝ) - c),
      min_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c),
      max_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c)]

private theorem n1Val_n2Val_flip_left_of_le {n a b : ℕ} (ha : a ≤ n) (c : ℝ) :
    n1Val n (n - a) b ((b : ℝ) - c) = n1Val n a b c ∧
      n2Val n (n - a) b ((b : ℝ) - c) = n2Val n a b c := by
  have ha_cast : ((n - a : ℕ) : ℝ) = (n : ℝ) - a := Nat.cast_sub ha
  have e1 : (n : ℝ) - (a : ℝ) - ((b : ℝ) - c) = (n : ℝ) - a - b + c := by ring
  have e2 : (b : ℝ) - ((b : ℝ) - c) = c := by ring
  have e3 : (n : ℝ) - ((n : ℝ) - (a : ℝ)) - b + ((b : ℝ) - c) = (a : ℝ) - c := by ring
  constructor
  · change min (min (((n - a : ℕ) : ℝ) - ((b : ℝ) - c)) ((b : ℝ) - c))
        (min ((b : ℝ) - ((b : ℝ) - c)) ((n : ℝ) - ((n - a : ℕ) : ℝ) - b + ((b : ℝ) - c))) =
      min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
    rw [ha_cast, e1, e2, e3,
      min_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c), min_comm c ((a : ℝ) - c),
      min_comm (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)) (min ((a : ℝ) - c) c)]
  · change min (max (min (((n - a : ℕ) : ℝ) - ((b : ℝ) - c)) ((b : ℝ) - c))
          (min ((b : ℝ) - ((b : ℝ) - c)) ((n : ℝ) - ((n - a : ℕ) : ℝ) - b + ((b : ℝ) - c))))
        (min (max (((n - a : ℕ) : ℝ) - ((b : ℝ) - c)) ((b : ℝ) - c))
          (max ((b : ℝ) - ((b : ℝ) - c)) ((n : ℝ) - ((n - a : ℕ) : ℝ) - b + ((b : ℝ) - c)))) =
      min (max (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
        (min (max ((a : ℝ) - c) c) (max ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
    rw [ha_cast, e1, e2, e3,
      min_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c),
      max_comm ((n : ℝ) - a - b + c) ((b : ℝ) - c),
      min_comm c ((a : ℝ) - c), max_comm c ((a : ℝ) - c),
      max_comm (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)) (min ((a : ℝ) - c) c),
      min_comm (max ((b : ℝ) - c) ((n : ℝ) - a - b + c)) (max ((a : ℝ) - c) c)]

private theorem n1Val_n2Val_sums_nat {n a b : ℕ} {c g : ℝ} (h : ESetIncFeasible n a b c g) :
    ∃ m₁₂ m₁₃ : ℕ, (m₁₂ : ℝ) = n1Val n a b c + n2Val n a b c ∧
      (m₁₃ : ℝ) = n1Val n a b c + 3 * n2Val n a b c ∧
      (∀ d : ℝ, (d = (a : ℝ) - c ∨ d = c ∨ d = (b : ℝ) - c ∨ d = (n : ℝ) - a - b + c) →
        ∃ k : ℤ, d - n1Val n a b c = k) ∧
      (∀ d : ℝ, (d = (a : ℝ) - c ∨ d = c ∨ d = (b : ℝ) - c ∨ d = (n : ℝ) - a - b + c) →
        ∃ k : ℤ, d - n2Val n a b c = k) := by
  obtain ⟨hg, hn1, hn12⟩ := esetIncFeasible_bounds h
  obtain ⟨l, u, _, hl, hu, _, _, _, _, _⟩ := h
  have h2c : 2 * c = ((l + u : ℕ) : ℝ) := by push_cast; linarith
  have hc_sub : ∀ d₁ d₂ : ℝ,
      (d₁ = (a : ℝ) - c ∨ d₁ = c ∨ d₁ = (b : ℝ) - c ∨ d₁ = (n : ℝ) - a - b + c) →
      (d₂ = (a : ℝ) - c ∨ d₂ = c ∨ d₂ = (b : ℝ) - c ∨ d₂ = (n : ℝ) - a - b + c) →
      ∃ k : ℤ, d₁ - d₂ = k := by
    intro d₁ d₂ h₁ h₂
    have h2 : ∀ d : ℝ,
        (d = (a : ℝ) - c ∨ d = c ∨ d = (b : ℝ) - c ∨ d = (n : ℝ) - a - b + c) →
        ∃ z : ℤ, d - c = z := by
      intro d hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact ⟨(a : ℤ) - ((l + u : ℕ) : ℤ), by push_cast; linarith⟩
      · exact ⟨0, by simp⟩
      · exact ⟨(b : ℤ) - ((l + u : ℕ) : ℤ), by push_cast; linarith⟩
      · exact ⟨(n : ℤ) - a - b, by push_cast; ring⟩
    obtain ⟨z₁, hz1⟩ := h2 d₁ h₁
    obtain ⟨z₂, hz2⟩ := h2 d₂ h₂
    exact ⟨z₁ - z₂, by push_cast; linarith⟩
  have hn1_mem : n1Val n a b c = (a : ℝ) - c ∨ n1Val n a b c = c ∨
      n1Val n a b c = (b : ℝ) - c ∨ n1Val n a b c = (n : ℝ) - a - b + c := by
    change min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)) = _ ∨ _
    rcases min_choice (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
        with h3 | h3
    · rcases min_choice ((a : ℝ) - c) c with h1 | h1
      · left; exact h3.trans h1
      · right; left; exact h3.trans h1
    · rcases min_choice ((b : ℝ) - c) ((n : ℝ) - a - b + c) with h2 | h2
      · right; right; left; exact h3.trans h2
      · right; right; right; exact h3.trans h2
  have hn2_mem : n2Val n a b c = (a : ℝ) - c ∨ n2Val n a b c = c ∨
      n2Val n a b c = (b : ℝ) - c ∨ n2Val n a b c = (n : ℝ) - a - b + c := by
    set x₁ := (a : ℝ) - c
    set x₂ := c
    set x₃ := (b : ℝ) - c
    set x₄ := (n : ℝ) - a - b + c
    have hn2_eq : n2Val n a b c =
        min (max (min x₁ x₂) (min x₃ x₄)) (min (max x₁ x₂) (max x₃ x₄)) := rfl
    rw [hn2_eq]
    rcases min_choice (max (min x₁ x₂) (min x₃ x₄))
        (min (max x₁ x₂) (max x₃ x₄)) with htop | htop <;>
      rw [htop]
    · rcases max_choice (min x₁ x₂) (min x₃ x₄) with hmax | hmax <;> rw [hmax]
      · rcases min_choice x₁ x₂ with hm | hm <;> [exact Or.inl hm; exact Or.inr (Or.inl hm)]
      · rcases min_choice x₃ x₄ with hm | hm <;>
          [exact Or.inr (Or.inr (Or.inl hm)); exact Or.inr (Or.inr (Or.inr hm))]
    · rcases min_choice (max x₁ x₂) (max x₃ x₄) with hmin | hmin <;> rw [hmin]
      · rcases max_choice x₁ x₂ with hm | hm <;> [exact Or.inl hm; exact Or.inr (Or.inl hm)]
      · rcases max_choice x₃ x₄ with hm | hm <;>
          [exact Or.inr (Or.inr (Or.inl hm)); exact Or.inr (Or.inr (Or.inr hm))]
  have hsum_int : ∀ d₁ d₂ : ℝ,
      (d₁ = (a : ℝ) - c ∨ d₁ = c ∨ d₁ = (b : ℝ) - c ∨ d₁ = (n : ℝ) - a - b + c) →
      (d₂ = (a : ℝ) - c ∨ d₂ = c ∨ d₂ = (b : ℝ) - c ∨ d₂ = (n : ℝ) - a - b + c) →
      ∃ z : ℤ, d₁ + d₂ = z := by
    intro d₁ d₂ h₁ h₂
    have h2 : ∀ d : ℝ,
        (d = (a : ℝ) - c ∨ d = c ∨ d = (b : ℝ) - c ∨ d = (n : ℝ) - a - b + c) →
        ∃ z : ℤ, d + c = z := by
      intro d hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact ⟨a, by simp⟩
      · exact ⟨(l + u : ℕ), by push_cast; linarith⟩
      · exact ⟨b, by simp⟩
      · exact ⟨(n : ℤ) - a - b + (l + u : ℕ), by push_cast; linarith⟩
    obtain ⟨z₁, hz1⟩ := h2 d₁ h₁
    obtain ⟨z₂, hz2⟩ := hc_sub d₂ c h₂ (Or.inr (Or.inl rfl))
    exact ⟨z₁ + z₂, by push_cast; linarith⟩
  have hn1_nonneg : 0 ≤ n1Val n a b c := le_trans hg.le hn1
  have hn2_nonneg : 0 ≤ n2Val n a b c := le_trans hn1_nonneg hn12
  obtain ⟨z12, hz12⟩ := hsum_int (n1Val n a b c) (n2Val n a b c) hn1_mem hn2_mem
  obtain ⟨z22, hz22⟩ := hsum_int (n2Val n a b c) (n2Val n a b c) hn2_mem hn2_mem
  have hz12_nonneg : 0 ≤ z12 := by
    have : (0 : ℝ) ≤ (z12 : ℝ) := by linarith
    exact_mod_cast this
  have hz13_nonneg : 0 ≤ z12 + z22 := by
    have : (0 : ℝ) ≤ ((z12 + z22 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨z12.toNat, (z12 + z22).toNat, ?_, ?_,
    fun d hd ↦ hc_sub d (n1Val n a b c) hd hn1_mem,
    fun d hd ↦ hc_sub d (n2Val n a b c) hd hn2_mem⟩
  · have hcast : ((z12.toNat : ℕ) : ℝ) = (z12 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz12_nonneg
    linarith
  · have hcast : (((z12 + z22).toNat : ℕ) : ℝ) = ((z12 + z22 : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz13_nonneg
    push_cast at hcast; linarith

/-! ### Lemma 16: Reduction of `ESetInc` to Normalized Parameters -/

private theorem lemma16_reduce_when_c_eq_n1 {n a b : ℕ} {c g : ℝ}
    (h : ESetIncFeasible n a b c g) (hc_eq : n1Val n a b c = c)
    {m₁₂ m₁₃ : ℕ} (hm₁₂ : (m₁₂ : ℝ) = n1Val n a b c + n2Val n a b c)
    (hm₁₃ : (m₁₃ : ℝ) = n1Val n a b c + 3 * n2Val n a b c) :
    PublicCoinQuantum.QStar (esetInc m₁₃ m₁₂ m₁₂ (n1Val n a b c) g) ≤
        PublicCoinQuantum.QStar (esetInc n a b c g) ∧
      approxRankFun (esetInc m₁₃ m₁₂ m₁₂ (n1Val n a b c) g) ≤
        approxRankFun (esetInc n a b c g) := by
  have hm_add_diff : ∀ d : ℝ, 0 ≤ d - n2Val n a b c →
      (d = (a : ℝ) - c ∨ d = c ∨ d = (b : ℝ) - c ∨ d = (n : ℝ) - a - b + c) →
      ∃ k : ℕ, d - n2Val n a b c = k := by
    intro d hd hmem
    obtain ⟨_, _, _, _, _, hsub2⟩ := n1Val_n2Val_sums_nat h
    obtain ⟨k, hk⟩ := hsub2 d hmem
    have hk0 : 0 ≤ k := by
      have : (0 : ℝ) ≤ (k : ℝ) := by linarith
      exact_mod_cast this
    have hkcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hk0
    exact ⟨k.toNat, by rw [hkcast, hk]⟩
  have hn2_def : n2Val n a b c = min ((a : ℝ) - c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)) := by
    have ha_le : n1Val n a b c ≤ (a : ℝ) - c :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hb_le : n1Val n a b c ≤ (b : ℝ) - c :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hd_le : n1Val n a b c ≤ (n : ℝ) - a - b + c :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [hc_eq] at ha_le hb_le hd_le
    change min (max (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)))
        (min (max ((a : ℝ) - c) c) (max ((b : ℝ) - c) ((n : ℝ) - a - b + c))) = _
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have hle_a : n2Val n a b c ≤ (a : ℝ) - c := by rw [hn2_def]; exact min_le_left _ _
  have hle_b : n2Val n a b c ≤ (b : ℝ) - c := by
    rw [hn2_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hle_d : n2Val n a b c ≤ (n : ℝ) - a - b + c := by
    rw [hn2_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ka, hka⟩ := hm_add_diff ((a : ℝ) - c) (by linarith) (Or.inl rfl)
  obtain ⟨kb, hkb⟩ := hm_add_diff ((b : ℝ) - c) (by linarith) (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨kd, hkd⟩ := hm_add_diff ((n : ℝ) - a - b + c) (by linarith)
    (Or.inr (Or.inr (Or.inr rfl)))
  have hpad_a : m₁₂ + ka + 0 = a := by
    have : ((m₁₂ + ka : ℕ) : ℝ) = (a : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hpad_b : m₁₂ + kb + 0 = b := by
    have : ((m₁₂ + kb : ℕ) : ℝ) = (b : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hpad_n : m₁₃ + (ka + kb + kd) = n := by
    have : ((m₁₃ + (ka + kb + kd) : ℕ) : ℝ) = (n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hc_pad : n1Val n a b c + ((0 : ℕ) : ℝ) = c := by rw [hc_eq]; simp
  have hl_le : ka + kb + 0 ≤ ka + kb + kd := by omega
  constructor
  · have hq := lemma18_QStar_esetInc_pad (n := m₁₃) (l := ka + kb + kd) (l₁ := ka) (l₂ := kb)
      (l₃ := 0) (a := m₁₂) (b := m₁₂) (c := n1Val n a b c) (g := g) hl_le
    rwa [hpad_n, hpad_a, hpad_b, hc_pad] at hq
  · have hr := lemma28_approxRank_esetInc_pad (ε := (2 : ℝ) / 3) (by norm_num)
      (n := m₁₃) (l := ka + kb + kd) (l₁ := ka) (l₂ := kb) (l₃ := 0) (a := m₁₂) (b := m₁₂)
      (c := n1Val n a b c) (g := g) hl_le
    rwa [hpad_n, hpad_a, hpad_b, hc_pad] at hr

/-- **Lemma 16**: for any feasible `ESetInc_{a,b,c,g}^n`, both `Q*` and `approxRankFun` are at
least those of the normalized instance `ESetInc_{n₁+n₂, n₁+n₂, n₁, g}^{n₁+3n₂}`. -/
theorem lemma16_esetInc_reduce {n a b : ℕ} {c g : ℝ} (h : ESetIncFeasible n a b c g) :
    ∃ m₁₂ m₁₃ : ℕ, (m₁₂ : ℝ) = n1Val n a b c + n2Val n a b c ∧
      (m₁₃ : ℝ) = n1Val n a b c + 3 * n2Val n a b c ∧
      PublicCoinQuantum.QStar (esetInc m₁₃ m₁₂ m₁₂ (n1Val n a b c) g) ≤
        PublicCoinQuantum.QStar (esetInc n a b c g) ∧
      approxRankFun (esetInc m₁₃ m₁₂ m₁₂ (n1Val n a b c) g) ≤
        approxRankFun (esetInc n a b c g) := by
  have hg_ne : g ≠ 0 := (esetIncFeasible_bounds h).1.ne'
  obtain ⟨m₁₂, m₁₃, hm₁₂, hm₁₃, _, _⟩ := n1Val_n2Val_sums_nat h
  have h_orig := h
  obtain ⟨_, _, _, _, _, ha, hb, _, _, _⟩ := h
  refine ⟨m₁₂, m₁₃, hm₁₂, hm₁₃, ?_⟩
  have hn1_cases : n1Val n a b c = c ∨ n1Val n a b c = (a : ℝ) - c ∨
      n1Val n a b c = (b : ℝ) - c ∨ n1Val n a b c = (n : ℝ) - a - b + c := by
    change min (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c)) = _ ∨ _
    rcases min_choice (min ((a : ℝ) - c) c) (min ((b : ℝ) - c) ((n : ℝ) - a - b + c))
        with h3 | h3
    · rcases min_choice ((a : ℝ) - c) c with h1 | h1
      · right; left; exact h3.trans h1
      · left; exact h3.trans h1
    · rcases min_choice ((b : ℝ) - c) ((n : ℝ) - a - b + c) with h2 | h2
      · right; right; left; exact h3.trans h2
      · right; right; right; exact h3.trans h2
  rcases hn1_cases with hn1 | hn1 | hn1 | hn1
  · exact lemma16_reduce_when_c_eq_n1 h_orig hn1 hm₁₂ hm₁₃
  · obtain ⟨hn1_eq, hn2_eq⟩ := n1Val_n2Val_flip_right_of_le hb c
    have h' := esetIncFeasible_flip_right h_orig
    have hm12' : (m₁₂ : ℝ) = n1Val n a (n - b) ((a : ℝ) - c) + n2Val n a (n - b) ((a : ℝ) - c) := by
      rw [hn1_eq, hn2_eq, hm₁₂]
    have hm13' : (m₁₃ : ℝ) = n1Val n a (n - b) ((a : ℝ) - c) +
        3 * n2Val n a (n - b) ((a : ℝ) - c) := by
      rw [hn1_eq, hn2_eq, hm₁₃]
    have hred := lemma16_reduce_when_c_eq_n1 h' (by rw [hn1_eq, hn1]) hm12' hm13'
    rw [hn1_eq] at hred
    rw [lemma18_QStar_esetInc_flip_right hb hg_ne]
    change _ ∧ approxRank (2 / 3) _ ≤ approxRank (2 / 3) _
    rw [lemma28_approxRank_esetInc_flip_right (by norm_num : (0 : ℝ) ≤ 2 / 3) hb hg_ne]
    exact hred
  · obtain ⟨hn1_eq, hn2_eq⟩ := n1Val_n2Val_flip_left_of_le ha c
    have h' := esetIncFeasible_flip_left h_orig
    have hm12' : (m₁₂ : ℝ) = n1Val n (n - a) b ((b : ℝ) - c) + n2Val n (n - a) b ((b : ℝ) - c) := by
      rw [hn1_eq, hn2_eq, hm₁₂]
    have hm13' : (m₁₃ : ℝ) = n1Val n (n - a) b ((b : ℝ) - c) +
        3 * n2Val n (n - a) b ((b : ℝ) - c) := by
      rw [hn1_eq, hn2_eq, hm₁₃]
    have hred := lemma16_reduce_when_c_eq_n1 h' (by rw [hn1_eq, hn1]) hm12' hm13'
    rw [hn1_eq] at hred
    rw [lemma18_QStar_esetInc_flip_left ha hg_ne]
    change _ ∧ approxRank (2 / 3) _ ≤ approxRank (2 / 3) _
    rw [lemma28_approxRank_esetInc_flip_left (by norm_num : (0 : ℝ) ≤ 2 / 3) ha hg_ne]
    exact hred
  · have h1 := esetIncFeasible_flip_right h_orig
    have h2 := esetIncFeasible_flip_left h1
    obtain ⟨hn1_r, hn2_r⟩ := n1Val_n2Val_flip_right_of_le hb c
    obtain ⟨hn1_l, hn2_l⟩ := n1Val_n2Val_flip_left_of_le ha ((a : ℝ) - c)
    have hn1_eq : n1Val n (n - a) (n - b) (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) = n1Val n a b c :=
      hn1_l.trans hn1_r
    have hn2_eq : n2Val n (n - a) (n - b) (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) = n2Val n a b c :=
      hn2_l.trans hn2_r
    have hc_new : ((n - b : ℕ) : ℝ) - ((a : ℝ) - c) = (n : ℝ) - a - b + c := by
      rw [Nat.cast_sub hb]; ring
    have hm12' : (m₁₂ : ℝ) = n1Val n (n - a) (n - b) (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) +
        n2Val n (n - a) (n - b) (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) := by
      rw [hn1_eq, hn2_eq, hm₁₂]
    have hm13' : (m₁₃ : ℝ) = n1Val n (n - a) (n - b) (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) +
        3 * n2Val n (n - a) (n - b) (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) := by
      rw [hn1_eq, hn2_eq, hm₁₃]
    have hred := lemma16_reduce_when_c_eq_n1 h2 (by rw [hn1_eq, hc_new, hn1]) hm12' hm13'
    rw [hn1_eq] at hred
    have hq_eq : PublicCoinQuantum.QStar (esetInc n a b c g) =
        PublicCoinQuantum.QStar (esetInc n (n - a) (n - b) (((n - b : ℕ) : ℝ) - ((a : ℝ) -
          c)) g) := by
      rw [lemma18_QStar_esetInc_flip_right hb hg_ne, lemma18_QStar_esetInc_flip_left ha hg_ne]
    have hr_eq : approxRankFun (esetInc n a b c g) =
        approxRankFun (esetInc n (n - a) (n - b) (((n - b : ℕ) : ℝ) - ((a : ℝ) - c)) g) := by
      change approxRank (2 / 3) (esetInc n a b c g) = approxRank (2 / 3) _
      rw [lemma28_approxRank_esetInc_flip_right (by norm_num) hb hg_ne,
        lemma28_approxRank_esetInc_flip_left (by norm_num) ha hg_ne]
    rw [hq_eq, hr_eq]
    exact hred

/-! ### Lemma 17: Lower Bound for Normalized `ESetInc` Instances -/

private theorem one_le_approxRank_esetInc_one_one :
    1 ≤ approxRankFun (esetInc 2 1 1 (1 / 2) (1 / 2)) := by
  have hx0 : weight ![true, false] = 1 := by decide
  have h00 : weight (bitAnd ![true, false] ![true, false]) = 1 := by decide
  have f00 : esetInc 2 1 1 (1 / 2) (1 / 2) ![true, false] ![true, false] = some false := by
    rw [esetInc_apply]; simp [hx0, h00]; norm_num
  change 1 ≤ approxRank (2 / 3) (esetInc 2 1 1 (1 / 2) (1 / 2))
  rw [le_approxRank_iff (by norm_num)]
  intro A hA
  by_contra hlt
  have hr0 : A.rank = 0 := by omega
  have hbot : LinearMap.range A.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hr0
  have hzero : A ![true, false] ![true, false] = 0 := by
    have hmem : A.mulVec (Pi.single ![true, false] 1) ∈ LinearMap.range A.mulVecLin :=
      ⟨Pi.single ![true, false] 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hpt := congrFun hmem ![true, false]
    simpa [Matrix.mulVec_single] using hpt
  have herr := hA.1 ![true, false] ![true, false] false f00
  rw [hzero, optSignVal_some_false] at herr
  norm_num at herr

private theorem one_le_QStar_esetInc_half {j₁ j₂ : ℕ} :
    1 ≤ PublicCoinQuantum.QStar
      (esetInc (j₁ + 3 * j₂ + 2) (j₁ + j₂ + 1) (j₁ + j₂ + 1) ((j₁ : ℝ) + 1 / 2) (1 / 2)) := by
  have hpad := lemma18_QStar_esetInc_pad (n := 2) (l := j₁ + 3 * j₂) (l₁ := j₂) (l₂ := j₂)
    (l₃ := j₁) (a := 1) (b := 1) (c := 1 / 2) (g := 1 / 2) (by omega)
  have h1 : PublicCoinQuantum.QStar (esetInc 2 1 1 (1 / 2) (1 / 2)) ≤
      PublicCoinQuantum.QStar
        (esetInc (j₁ + 3 * j₂ + 2) (j₁ + j₂ + 1) (j₁ + j₂ + 1) ((j₁ : ℝ) + 1 / 2) (1 / 2)) := by
    have ha : 1 + j₂ + j₁ = j₁ + j₂ + 1 := by omega
    have hn : 2 + (j₁ + 3 * j₂) = j₁ + 3 * j₂ + 2 := by omega
    have hc : (1 / 2 : ℝ) + (j₁ : ℝ) = (j₁ : ℝ) + 1 / 2 := by ring
    rwa [hn, ha, hc] at hpad
  have h2 : 1 ≤ PublicCoinQuantum.QStar (esetInc 2 1 1 (1 / 2) (1 / 2)) := by
    rw [PublicCoinQuantum.QStar_eq_entangledComplexity,
      PublicCoinQuantum.le_entangledComplexity_iff]
    intro μ hμ
    by_contra hlt
    have hcost0 : μ.cost ≤ 0 := by
      cases hc : μ.cost with
      | top => rw [hc] at hlt; simp at hlt
      | coe c =>
        rw [hc] at hlt
        have hlt' : (c : ℕ∞) < 1 := lt_of_not_ge hlt
        have hlt_nat : c < 1 := Nat.cast_lt.mp hlt'
        have hc0 : c = 0 := by omega
        simp [hc0]
    have hzero : ∀ P ∈ μ.support, P.steps = [] := by
      intro P hP
      have hle : (P.cost : ℕ∞) ≤ μ.cost := Cslib.Probability.PMF.le_maxCost hP
      have hp0 : P.cost ≤ 0 := WithTop.coe_le_coe.mp (hle.trans hcost0)
      exact List.eq_nil_of_length_eq_zero (by change P.steps.length ≤ 0 at hp0; omega)
    have hx0 : weight ![true, false] = 1 := by decide
    have hx1 : weight ![false, true] = 1 := by decide
    have h00 : weight (bitAnd ![true, false] ![true, false]) = 1 := by decide
    have h10 : weight (bitAnd ![false, true] ![true, false]) = 0 := by decide
    have f00 : esetInc 2 1 1 (1 / 2) (1 / 2) ![true, false] ![true, false] = some false := by
      rw [esetInc_apply]; simp [hx0, h00]; norm_num
    have f10 : esetInc 2 1 1 (1 / 2) (1 / 2) ![false, true] ![true, false] = some true := by
      rw [esetInc_apply]; simp [hx1, hx0, h10]
    have hacc_eq : μ.acceptProb ![true, false] ![true, false] =
        μ.acceptProb ![false, true] ![true, false] := by
      change ∑' P, (μ P).toReal * P.acceptProb ![true, false] ![true, false] =
        ∑' P, (μ P).toReal * P.acceptProb ![false, true] ![true, false]
      refine tsum_congr fun P ↦ ?_
      by_cases hP : P ∈ μ.support
      · rw [acceptProb_zero_cost_eq P (hzero P hP)]
      · have hμ0 : μ P = 0 := (PMF.apply_eq_zero_iff μ P).mpr hP
        simp [hμ0]
    have herr1 : μ.acceptProb ![true, false] ![true, false] ≤ 1 / 3 := by
      have h := hμ ![true, false] ![true, false]
      change (match esetInc 2 1 1 (1 / 2) (1 / 2) ![true, false] ![true, false] with
        | none => 0
        | some true => 1 - μ.acceptProb ![true, false] ![true, false]
        | some false => μ.acceptProb ![true, false] ![true, false]) ≤ 1 / 3 at h
      rw [f00] at h
      exact h
    have herr2 : 1 - μ.acceptProb ![false, true] ![true, false] ≤ 1 / 3 := by
      have h := hμ ![false, true] ![true, false]
      change (match esetInc 2 1 1 (1 / 2) (1 / 2) ![false, true] ![true, false] with
        | none => 0
        | some true => 1 - μ.acceptProb ![false, true] ![true, false]
        | some false => μ.acceptProb ![false, true] ![true, false]) ≤ 1 / 3 at h
      rw [f10] at h
      exact h
    linarith
  exact h2.trans h1

private theorem esetInc_half_bound {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    (∀ c : ℕ, PublicCoinQuantum.QStar
        (esetInc (j₁ + 3 * j₂ + 2) (j₁ + j₂ + 1) (j₁ + j₂ + 1) ((j₁ : ℝ) + 1 / 2) (1 / 2)) ≤
        (c : ℕ∞) →
      Real.sqrt (((j₁ : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2)) / 240000 ≤ (c : ℝ)) ∧
    Real.sqrt (((j₁ : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2)) / 240000 ≤
      max 1 (Real.logb 2 (approxRankFun
        (esetInc (j₁ + 3 * j₂ + 2) (j₁ + j₂ + 1) (j₁ + j₂ + 1) ((j₁ : ℝ) + 1 / 2) (1 / 2)))) := by
  let F := esetInc (j₁ + 3 * j₂ + 2) (j₁ + j₂ + 1) (j₁ + j₂ + 1) ((j₁ : ℝ) + 1 / 2) (1 / 2)
  have h11_q : ∀ c : ℕ, PublicCoinQuantum.QStar F ≤ (c : ℕ∞) → (1 : ℝ) ≤ (c : ℝ) := by
    intro c hc
    exact_mod_cast (show 1 ≤ c from Nat.cast_le.mp (one_le_QStar_esetInc_half.trans hc))
  by_cases hj1 : j₁ = 0
  · subst hj1
    by_cases hj2 : j₂ = 0
    · subst hj2
      have hsq : Real.sqrt ((((0 : ℕ) : ℝ) + 1 / 2) * (((0 : ℕ) : ℝ) + 1 / 2)) / 240000 ≤ 1 := by
        have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 / 2)) = 1 / 2 := by
          rw [← sq, Real.sqrt_sq (by norm_num)]
        simp only [CharP.cast_eq_zero, zero_add, hsqrt]; norm_num
      exact ⟨fun c hc ↦ hsq.trans (h11_q c hc), hsq.trans (le_max_left _ _)⟩
    · have hj2_pos : 1 ≤ j₂ := Nat.pos_of_ne_zero hj2
      let k := (j₂ + 1) / 2
      have hk_pos : 1 ≤ k := by omega
      have hl12 : (j₂ + 1 - 2 * k) + (j₂ + 1 - k) + 0 ≤ (3 * j₂ + 2) - 4 * k := by omega
      have ha_eq : 2 * k + (j₂ + 1 - 2 * k) + 0 = 0 + j₂ + 1 := by omega
      have hb_eq : k + (j₂ + 1 - k) + 0 = 0 + j₂ + 1 := by omega
      have hn_eq : 4 * k + ((3 * j₂ + 2) - 4 * k) = 0 + 3 * j₂ + 2 := by omega
      have hc_eq : ((0 : ℕ) : ℝ) + 1 / 2 + ((0 : ℕ) : ℝ) = ((0 : ℕ) : ℝ) + 1 / 2 := by ring
      have hbound_prod : (((0 : ℕ) : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2) ≤
          9 * ((k : ℝ) * (((0 : ℕ) : ℝ) + 1 / 2)) := by
        have hk3 : (j₂ : ℝ) + 1 / 2 ≤ 3 * (k : ℝ) := by
          have hnat : (2 * j₂ + 1 : ℝ) ≤ (6 * k : ℝ) := by
            exact_mod_cast (by omega : 2 * j₂ + 1 ≤ 6 * k)
          linarith
        simp only [CharP.cast_eq_zero, zero_add]
        nlinarith
      have hsqrt_le : Real.sqrt ((((0 : ℕ) : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2)) / 240000 ≤
          Real.sqrt ((k : ℝ) * (((0 : ℕ) : ℝ) + 1 / 2)) / 40000 := by
        have h1 : Real.sqrt ((((0 : ℕ) : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2)) ≤
            3 * Real.sqrt ((k : ℝ) * (((0 : ℕ) : ℝ) + 1 / 2)) := by
          calc Real.sqrt ((((0 : ℕ) : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2))
              ≤ Real.sqrt (3 ^ 2 * ((k : ℝ) * (((0 : ℕ) : ℝ) + 1 / 2))) :=
                Real.sqrt_le_sqrt (by linarith)
            _ = 3 * Real.sqrt ((k : ℝ) * (((0 : ℕ) : ℝ) + 1 / 2)) := by
                rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        linarith [Real.sqrt_nonneg ((k : ℝ) * (((0 : ℕ) : ℝ) + 1 / 2))]
      have hq_pad := lemma18_QStar_esetInc_pad (n := 4 * k) (l := (3 * j₂ + 2) - 4 * k)
        (l₁ := j₂ + 1 - 2 * k) (l₂ := j₂ + 1 - k) (l₃ := 0) (a := 2 * k) (b := k)
        (c := ((0 : ℕ) : ℝ) + 1 / 2) (g := 1 / 2) hl12
      rw [ha_eq, hb_eq, hn_eq, hc_eq] at hq_pad
      have hr_pad := lemma28_approxRank_esetInc_pad (ε := (2 : ℝ) / 3) (by norm_num) (n := 4 * k)
        (l := (3 * j₂ + 2) - 4 * k) (l₁ := j₂ + 1 - 2 * k) (l₂ := j₂ + 1 - k) (l₃ := 0)
        (a := 2 * k) (b := k) (c := ((0 : ℕ) : ℝ) + 1 / 2) (g := 1 / 2) hl12
      rw [ha_eq, hb_eq, hn_eq, hc_eq] at hr_pad
      have hr_pad' : approxRankFun (esetInc (4 * k) (2 * k) k (((0 : ℕ) : ℝ) + 1 / 2) (1 / 2)) ≤
          approxRankFun F := hr_pad
      constructor
      · intro c hc
        exact hsqrt_le.trans (lemma19_QStar_esetInc_special (k := k) (l₀ := 0) hk_pos c
          (hq_pad.trans hc))
      · have hlog_le : Real.logb 2 (approxRankFun
            (esetInc (4 * k) (2 * k) k (((0 : ℕ) : ℝ) + 1 / 2) (1 / 2))) ≤
            Real.logb 2 (approxRankFun F) := by
          have hpos : 0 < approxRankFun (esetInc (4 * k) (2 * k) k (((0 : ℕ) : ℝ) +
            1 / 2) (1 / 2)) :=
            lt_of_lt_of_le (by norm_num) (two_le_approxRank_esetInc_special hk_pos)
          exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos)
            (by exact_mod_cast hr_pad')
        exact (hsqrt_le.trans
          ((lemma29_log_approxRank_esetInc_special (k := k) (l₀ := 0) hk_pos).trans hlog_le)).trans
          (le_max_right _ _)
  · have hj1_pos : 1 ≤ j₁ := Nat.pos_of_ne_zero hj1
    let m := (j₁ + 3 * j₂ + 2) / 6
    let l₀ := (j₁ - 1) / 3
    have hm_cond : 2 * l₀ + 1 ≤ m := by omega
    let l₃ := j₁ - l₀
    let l₁ := (j₁ + j₂ + 1) - 2 * m - l₃
    let l₂ := (j₁ + j₂ + 1) - m - l₃
    let l := (j₁ + 3 * j₂ + 2) - 4 * m
    have hl_le : l₁ + l₂ + l₃ ≤ l := by omega
    have ha_eq : 2 * m + l₁ + l₃ = j₁ + j₂ + 1 := by omega
    have hb_eq : m + l₂ + l₃ = j₁ + j₂ + 1 := by omega
    have hn_eq : 4 * m + l = j₁ + 3 * j₂ + 2 := by omega
    have hc_eq : ((l₀ : ℝ) + 1 / 2) + (l₃ : ℝ) = (j₁ : ℝ) + 1 / 2 := by
      have hsub : l₀ + l₃ = j₁ := by omega
      have hcast : ((l₀ + l₃ : ℕ) : ℝ) = (j₁ : ℝ) := by exact_mod_cast hsub
      push_cast at hcast
      linarith
    have hbound1 : (j₁ : ℝ) + 1 / 2 ≤ 7 * ((l₀ : ℝ) + 1 / 2) := by
      have hnat : (2 * j₁ + 1 : ℝ) ≤ (14 * l₀ + 7 : ℝ) := by
        exact_mod_cast (by omega : 2 * j₁ + 1 ≤ 14 * l₀ + 7)
      linarith
    have hbound2 : (j₂ : ℝ) + 1 / 2 ≤ 4 * (m : ℝ) := by
      have hnat : (2 * j₂ + 1 : ℝ) ≤ (8 * m : ℝ) := by
        exact_mod_cast (by omega : 2 * j₂ + 1 ≤ 8 * m)
      linarith
    have hsqrt_le : Real.sqrt (((j₁ : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2)) / 240000 ≤
        Real.sqrt ((m : ℝ) * ((l₀ : ℝ) + 1 / 2)) / 40000 := by
      have h1 : Real.sqrt (((j₁ : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2)) ≤
          6 * Real.sqrt ((m : ℝ) * ((l₀ : ℝ) + 1 / 2)) := by
        calc Real.sqrt (((j₁ : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2))
            ≤ Real.sqrt (6 ^ 2 * ((m : ℝ) * ((l₀ : ℝ) + 1 / 2))) := by
              refine Real.sqrt_le_sqrt ?_
              nlinarith
          _ = 6 * Real.sqrt ((m : ℝ) * ((l₀ : ℝ) + 1 / 2)) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      linarith [Real.sqrt_nonneg ((m : ℝ) * ((l₀ : ℝ) + 1 / 2))]
    have hq_pad := lemma18_QStar_esetInc_pad (n := 4 * m) (l := l) (l₁ := l₁) (l₂ := l₂)
      (l₃ := l₃) (a := 2 * m) (b := m) (c := (l₀ : ℝ) + 1 / 2) (g := 1 / 2) hl_le
    rw [ha_eq, hb_eq, hn_eq, hc_eq] at hq_pad
    have hr_pad := lemma28_approxRank_esetInc_pad (ε := (2 : ℝ) / 3) (by norm_num) (n := 4 * m)
      (l := l) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) (a := 2 * m) (b := m)
      (c := (l₀ : ℝ) + 1 / 2) (g := 1 / 2) hl_le
    rw [ha_eq, hb_eq, hn_eq, hc_eq] at hr_pad
    have hr_pad' : approxRankFun (esetInc (4 * m) (2 * m) m ((l₀ : ℝ) + 1 / 2) (1 / 2)) ≤
        approxRankFun F := hr_pad
    constructor
    · intro c hc
      exact hsqrt_le.trans (lemma19_QStar_esetInc_special hm_cond c (hq_pad.trans hc))
    · have hlog_le : Real.logb 2 (approxRankFun
          (esetInc (4 * m) (2 * m) m ((l₀ : ℝ) + 1 / 2) (1 / 2))) ≤
          Real.logb 2 (approxRankFun F) := by
        have hpos : 0 < approxRankFun (esetInc (4 * m) (2 * m) m ((l₀ : ℝ) + 1 / 2) (1 / 2)) :=
          lt_of_lt_of_le (by norm_num) (two_le_approxRank_esetInc_special hm_cond)
        exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos)
          (by exact_mod_cast hr_pad')
      exact (hsqrt_le.trans
        ((lemma29_log_approxRank_esetInc_special hm_cond).trans hlog_le)).trans (le_max_right _ _)

/-- **Lemma 17**: lower bound on the normalized `ESetInc` instance `n₁ + n₂, n₁ + n₂, n₁, g` on
`n₁ + 3 n₂` bits, for both `Q*` and `max 1 (log₂ approxRankFun)`. -/
theorem lemma17_esetInc_lower {n a b m₁₂ m₁₃ : ℕ} {c g : ℝ} (h : ESetIncFeasible n a b c g)
    (hm₁₂ : (m₁₂ : ℝ) = n1Val n a b c + n2Val n a b c)
    (hm₁₃ : (m₁₃ : ℝ) = n1Val n a b c + 3 * n2Val n a b c) :
    (∀ ch : ℕ, PublicCoinQuantum.QStar (esetInc m₁₃ m₁₂ m₁₂ (n1Val n a b c) g) ≤ (ch : ℕ∞) →
      jumpMeasure n a b c g / 1440000 ≤ (ch : ℝ)) ∧
    jumpMeasure n a b c g / 1440000 ≤
      max 1 (Real.logb 2 (approxRankFun (esetInc m₁₃ m₁₂ m₁₂ (n1Val n a b c) g))) := by
  obtain ⟨hg, hn1, hn12⟩ := esetIncFeasible_bounds h
  obtain ⟨_, _, _, _, hsub1, hsub2⟩ := n1Val_n2Val_sums_nat h
  obtain ⟨l, u, hlu, hl, hu, _, _, _, _, _⟩ := h
  let kg : ℕ := u - l
  have hkg_pos : 1 ≤ kg := by omega
  have hkg_cast : (kg : ℝ) = 2 * g := by
    have : ((l + kg : ℕ) : ℝ) = u := by exact_mod_cast (by omega : l + kg = u)
    push_cast at this
    linarith
  let n₁ := n1Val n a b c
  let n₂ := n2Val n a b c
  let j₁ : ℕ := Nat.floor (n₁ / (2 * g) - 1 / 2)
  let j₂ : ℕ := Nat.floor (n₂ / (2 * g) - 1 / 2)
  have hj1_le_nat : j₁ ≤ j₂ := Nat.floor_mono (by gcongr)
  have hj1_bounds : (j₁ : ℝ) + 1 / 2 ≤ n₁ / (2 * g) ∧ n₁ / (2 * g) < (j₁ : ℝ) + 3 / 2 := by
    have hnonneg : 0 ≤ n₁ / (2 * g) - 1 / 2 := by
      have : 1 / 2 ≤ n₁ / (2 * g) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hfl := Nat.floor_le hnonneg
    have hlt := Nat.lt_floor_add_one (n₁ / (2 * g) - 1 / 2)
    constructor <;> linarith
  have hj2_bounds : (j₂ : ℝ) + 1 / 2 ≤ n₂ / (2 * g) ∧ n₂ / (2 * g) < (j₂ : ℝ) + 3 / 2 := by
    have hnonneg : 0 ≤ n₂ / (2 * g) - 1 / 2 := by
      have : 1 / 2 ≤ n₂ / (2 * g) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hfl := Nat.floor_le hnonneg
    have hlt := Nat.lt_floor_add_one (n₂ / (2 * g) - 1 / 2)
    constructor <;> linarith
  have hn1_g : ∃ z : ℤ, n₁ - g = z := by
    obtain ⟨z, hz⟩ := hsub1 c (Or.inr (Or.inl rfl))
    exact ⟨l - z, by push_cast; linarith⟩
  have hn2_g : ∃ z : ℤ, n₂ - g = z := by
    obtain ⟨z, hz⟩ := hsub2 c (Or.inr (Or.inl rfl))
    exact ⟨l - z, by push_cast; linarith⟩
  obtain ⟨zn1, hzn1⟩ := hn1_g
  obtain ⟨zn2, hzn2⟩ := hn2_g
  have hl3_nonneg : 0 ≤ zn1 - (kg : ℤ) * j₁ := by
    have h1 : ((kg : ℝ) * ((j₁ : ℝ) + 1 / 2)) ≤ n₁ := by
      rw [hkg_cast, ← le_div_iff₀' (by positivity)]; exact hj1_bounds.1
    have h2 : (0 : ℝ) ≤ (zn1 : ℝ) - (kg : ℝ) * (j₁ : ℝ) := by linarith
    exact_mod_cast h2
  have hl1_nonneg : 0 ≤ zn2 - (kg : ℤ) * j₂ := by
    have h1 : ((kg : ℝ) * ((j₂ : ℝ) + 1 / 2)) ≤ n₂ := by
      rw [hkg_cast, ← le_div_iff₀' (by positivity)]; exact hj2_bounds.1
    have h2 : (0 : ℝ) ≤ (zn2 : ℝ) - (kg : ℝ) * (j₂ : ℝ) := by linarith
    exact_mod_cast h2
  let l₃ := (zn1 - (kg : ℤ) * j₁).toNat
  let l₁ := (zn2 - (kg : ℤ) * j₂).toNat
  let l_pad := l₃ + 3 * l₁
  have hl3_eq : (l₃ : ℝ) = n₁ - (kg : ℝ) * ((j₁ : ℝ) + 1 / 2) := by
    have hcast : ((l₃ : ℕ) : ℝ) = ((zn1 - (kg : ℤ) * j₁ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hl3_nonneg
    push_cast at hcast; linarith
  have hl1_eq : (l₁ : ℝ) = n₂ - (kg : ℝ) * ((j₂ : ℝ) + 1 / 2) := by
    have hcast : ((l₁ : ℕ) : ℝ) = ((zn2 - (kg : ℤ) * j₂ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hl1_nonneg
    push_cast at hcast; linarith
  have hmul_c : (kg : ℝ) * ((j₁ : ℝ) + 1 / 2) + (l₃ : ℝ) = n₁ := by linarith
  have hmul_a : kg * (j₁ + j₂ + 1) + l₁ + l₃ = m₁₂ := by
    have : ((kg * (j₁ + j₂ + 1) + l₁ + l₃ : ℕ) : ℝ) = (m₁₂ : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hmul_n : kg * (j₁ + 3 * j₂ + 2) + l_pad = m₁₃ := by
    have : ((kg * (j₁ + 3 * j₂ + 2) + l_pad : ℕ) : ℝ) = (m₁₃ : ℝ) := by
      dsimp only [l_pad]; push_cast; linarith
    exact_mod_cast this
  have hmul_g : (kg : ℝ) * (1 / 2 : ℝ) = g := by rw [hkg_cast]; ring
  have hq_step : PublicCoinQuantum.QStar
      (esetInc (j₁ + 3 * j₂ + 2) (j₁ + j₂ + 1) (j₁ + j₂ + 1) ((j₁ : ℝ) + 1 / 2) (1 / 2)) ≤
      PublicCoinQuantum.QStar (esetInc m₁₃ m₁₂ m₁₂ n₁ g) := by
    have hmul := lemma18_QStar_esetInc_mul (n := j₁ + 3 * j₂ + 2) (a := j₁ + j₂ + 1)
      (b := j₁ + j₂ + 1) (k := kg) (c := (j₁ : ℝ) + 1 / 2) (g := 1 / 2) hkg_pos
    have hpad := lemma18_QStar_esetInc_pad (n := kg * (j₁ + 3 * j₂ + 2)) (l := l_pad) (l₁ := l₁)
      (l₂ := l₁) (l₃ := l₃) (a := kg * (j₁ + j₂ + 1)) (b := kg * (j₁ + j₂ + 1))
      (c := (kg : ℝ) * ((j₁ : ℝ) + 1 / 2)) (g := (kg : ℝ) * (1 / 2)) (by dsimp only [l_pad]; omega)
    rw [hmul_n, hmul_a, hmul_c, hmul_g] at hpad
    rw [hmul_g] at hmul
    exact hmul.trans hpad
  have hr_step : approxRankFun
      (esetInc (j₁ + 3 * j₂ + 2) (j₁ + j₂ + 1) (j₁ + j₂ + 1) ((j₁ : ℝ) + 1 / 2) (1 / 2)) ≤
      approxRankFun (esetInc m₁₃ m₁₂ m₁₂ n₁ g) := by
    change approxRank (2 / 3) _ ≤ approxRank (2 / 3) _
    have hmul := lemma28_approxRank_esetInc_mul (ε := (2 : ℝ) / 3) (by norm_num)
      (n := j₁ + 3 * j₂ + 2) (a := j₁ + j₂ + 1) (b := j₁ + j₂ + 1) (k := kg)
      (c := (j₁ : ℝ) + 1 / 2) (g := 1 / 2) hkg_pos
    have hpad := lemma28_approxRank_esetInc_pad (ε := (2 : ℝ) / 3) (by norm_num)
      (n := kg * (j₁ + 3 * j₂ + 2)) (l := l_pad) (l₁ := l₁) (l₂ := l₁) (l₃ := l₃)
      (a := kg * (j₁ + j₂ + 1)) (b := kg * (j₁ + j₂ + 1))
      (c := (kg : ℝ) * ((j₁ : ℝ) + 1 / 2)) (g := (kg : ℝ) * (1 / 2)) (by dsimp only [l_pad]; omega)
    rw [hmul_n, hmul_a, hmul_c, hmul_g] at hpad
    rw [hmul_g] at hmul
    exact hmul.trans hpad
  have hjump_le_half : jumpMeasure n a b c g / 1440000 ≤
      Real.sqrt (((j₁ : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2)) / 240000 := by
    have h1 : n₁ / (2 * g) ≤ 3 * ((j₁ : ℝ) + 1 / 2) := by linarith [hj1_bounds.2]
    have h2 : n₂ / (2 * g) ≤ 3 * ((j₂ : ℝ) + 1 / 2) := by linarith [hj2_bounds.2]
    have hn1_pos_div : 0 ≤ n₁ / (2 * g) := div_nonneg (le_trans hg.le hn1) (by positivity)
    have hprod : n₁ * n₂ / g ^ 2 ≤ 36 * (((j₁ : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2)) := by
      have h' : (n₁ / (2 * g)) * (n₂ / (2 * g)) ≤
          (3 * ((j₁ : ℝ) + 1 / 2)) * (3 * ((j₂ : ℝ) + 1 / 2)) :=
        mul_le_mul h1 h2 (div_nonneg (le_trans hg.le (hn1.trans hn12)) (by positivity))
          (by positivity)
      have heq : n₁ / (2 * g) * (n₂ / (2 * g)) = (n₁ * n₂ / g ^ 2) / 4 := by ring
      rw [heq] at h'
      linarith
    have hsqrt : jumpMeasure n a b c g ≤
        6 * Real.sqrt (((j₁ : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2)) := by
      change Real.sqrt (n₁ * n₂) / g ≤ _
      calc Real.sqrt (n₁ * n₂) / g
          = Real.sqrt (n₁ * n₂ / g ^ 2) := by
            rw [Real.sqrt_div (mul_nonneg (le_trans hg.le hn1) (le_trans hg.le (hn1.trans hn12))),
              Real.sqrt_sq hg.le]
        _ ≤ Real.sqrt (6 ^ 2 * (((j₁ : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2))) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = 6 * Real.sqrt (((j₁ : ℝ) + 1 / 2) * ((j₂ : ℝ) + 1 / 2)) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    linarith
  obtain ⟨hq_half, hr_half⟩ := esetInc_half_bound hj1_le_nat
  constructor
  · intro ch hch
    exact hjump_le_half.trans (hq_half ch (hq_step.trans hch))
  · have hpos : 0 < approxRankFun
        (esetInc (j₁ + 3 * j₂ + 2) (j₁ + j₂ + 1) (j₁ + j₂ + 1) ((j₁ : ℝ) + 1 / 2) (1 / 2)) := by
      have hpad := lemma28_approxRank_esetInc_pad (ε := (2 : ℝ) / 3) (by norm_num) (n := 2)
        (l := j₁ + 3 * j₂) (l₁ := j₂) (l₂ := j₂) (l₃ := j₁) (a := 1) (b := 1)
        (c := 1 / 2) (g := 1 / 2) (by omega)
      have ha : 1 + j₂ + j₁ = j₁ + j₂ + 1 := by omega
      have hn : 2 + (j₁ + 3 * j₂) = j₁ + 3 * j₂ + 2 := by omega
      have hc : (1 / 2 : ℝ) + (j₁ : ℝ) = (j₁ : ℝ) + 1 / 2 := by ring
      change 0 < approxRank (2 / 3) _
      rw [ha, hn, hc] at hpad
      exact lt_of_lt_of_le (by norm_num) (one_le_approxRank_esetInc_one_one.trans hpad)
    have hlog_le : Real.logb 2 (approxRankFun
        (esetInc (j₁ + 3 * j₂ + 2) (j₁ + j₂ + 1) (j₁ + j₂ + 1) ((j₁ : ℝ) + 1 / 2) (1 / 2))) ≤
        Real.logb 2 (approxRankFun (esetInc m₁₃ m₁₂ m₁₂ n₁ g)) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast hr_step)
    have hmax_le : max 1 (Real.logb 2 (approxRankFun
        (esetInc (j₁ + 3 * j₂ + 2) (j₁ + j₂ + 1) (j₁ + j₂ + 1) ((j₁ : ℝ) + 1 / 2) (1 / 2)))) ≤
        max 1 (Real.logb 2 (approxRankFun (esetInc m₁₃ m₁₂ m₁₂ n₁ g))) :=
      max_le_max_left 1 hlog_le
    exact hjump_le_half.trans (hr_half.trans hmax_le)

/-! ### Lemma 15, Theorem 13, and Theorem 7 Lower Bound -/

/-- **Lemma 15**: for any feasible `ESetInc_{a,b,c,g}^n`, both `Q*` and
`max 1 (log₂ approxRankFun)` are at least `jumpMeasure n a b c g / 1440000`. -/
theorem lemma15_esetInc_lower {n a b : ℕ} {c g : ℝ} (h : ESetIncFeasible n a b c g) :
    (∀ ch : ℕ, PublicCoinQuantum.QStar (esetInc n a b c g) ≤ (ch : ℕ∞) →
      jumpMeasure n a b c g / 1440000 ≤ (ch : ℝ)) ∧
    jumpMeasure n a b c g / 1440000 ≤ max 1 (Real.logb 2 (approxRankFun (esetInc n a b c g))) := by
  obtain ⟨m₁₂, m₁₃, hm₁₂, hm₁₃, hq_red, hr_red⟩ := lemma16_esetInc_reduce h
  obtain ⟨hq_17, hr_17⟩ := lemma17_esetInc_lower h hm₁₂ hm₁₃
  constructor
  · intro ch hch
    exact hq_17 ch (hq_red.trans hch)
  · by_cases hzero : approxRankFun (esetInc m₁₃ m₁₂ m₁₂ (n1Val n a b c) g) = 0
    · refine hr_17.trans ?_
      rw [hzero]
      simp only [Nat.cast_zero, Real.logb_zero, max_eq_left zero_le_one]
      exact le_max_left _ _
    · have hpos : 0 < approxRankFun (esetInc m₁₃ m₁₂ m₁₂ (n1Val n a b c) g) :=
        Nat.pos_of_ne_zero hzero
      have hlog : Real.logb 2 (approxRankFun (esetInc m₁₃ m₁₂ m₁₂ (n1Val n a b c) g)) ≤
          Real.logb 2 (approxRankFun (esetInc n a b c g)) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast hr_red)
      exact hr_17.trans (max_le_max_left 1 hlog)

/-- **Theorem 13 (Quantum Lower Bound)**: for any permutation-invariant function `f` and any
`c`-qubit public-coin entangled quantum protocol solving `f` with error `1/3`,
`m(f) / 1440000 ≤ c`. -/
theorem theorem13_quantum_lower {n : ℕ} {f : PartialBoolFun n} (hf : IsPermInvariant f) :
    ∀ c : ℕ, PublicCoinQuantum.QStar f ≤ (c : ℕ∞) → measureM f / 1440000 ≤ (c : ℝ) := by
  intro c hc
  have hm : measureM f ≤ 1440000 * (c : ℝ) := by
    rw [measureM_le_iff]
    refine ⟨by positivity, fun a _ b _ c' g' hjump ↦ ?_⟩
    have hq_le := (QStar_esetInc_le_of_isJump hf hjump).trans hc
    have h15 := (lemma15_esetInc_lower (esetIncFeasible_of_isJump hjump)).1 c hq_le
    linarith
  linarith

/-- **Theorem 7 (Approximate-Rank Lower Bound)**: for every permutation-invariant function `f`,
`m(f) / 1440000 ≤ max 1 (log₂ approxRank(f))`. -/
theorem theorem7_log_approxRank_lower {n : ℕ} {f : PartialBoolFun n} (hf : IsPermInvariant f) :
    measureM f / 1440000 ≤ max 1 (Real.logb 2 (approxRankFun f)) := by
  have hm : measureM f ≤ 1440000 * max 1 (Real.logb 2 (approxRankFun f)) := by
    rw [measureM_le_iff]
    refine ⟨by positivity, fun a _ b _ c' g' hjump ↦ ?_⟩
    have h15 := (lemma15_esetInc_lower (esetIncFeasible_of_isJump hjump)).2
    have hr_le := approxRankFun_esetInc_le_of_isJump hf hjump
    have hmax : max 1 (Real.logb 2 (approxRankFun (esetInc n a b c' g'))) ≤
        max 1 (Real.logb 2 (approxRankFun f)) := by
      by_cases hz : approxRankFun (esetInc n a b c' g') = 0
      · rw [hz]
        simp only [Nat.cast_zero, Real.logb_zero, max_eq_left zero_le_one]
        exact le_max_left _ _
      · have hpos : 0 < approxRankFun (esetInc n a b c' g') := Nat.pos_of_ne_zero hz
        exact max_le_max_left 1
          (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast hr_le))
    linarith [h15.trans hmax]
  linarith

/-- **Theorem 7 (Approximate-Rank Lower Bound, `approxRank ≥ 2`)**: whenever
`2 ≤ approxRankFun f`, `m(f) / 1440000 ≤ log₂ approxRank(f)`. -/
theorem theorem7_log_approxRank_lower_of_two_le {n : ℕ} {f : PartialBoolFun n}
    (hf : IsPermInvariant f) (hr : 2 ≤ approxRankFun f) :
    measureM f / 1440000 ≤ Real.logb 2 (approxRankFun f) := by
  have h1 : 1 ≤ Real.logb 2 (approxRankFun f) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hr)
  exact (theorem7_log_approxRank_lower hf).trans_eq (max_eq_right h1)

end Papers.lipics_stacs_2024_39
