module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17947.BlockingSummary
public import Papers.arxiv_2407_17947.TwinnedPebble
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Supercritical Width–Size Trade-Off Theorems (Sections 1 and 7)

This module establishes the three main theorems of Christoph Berkholz, Moritz Lichter, and Harry
Vinall-Smeeth, *Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph Isomorphism*
(`arXiv:2407.17947`), completely unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Theorem `thm: lowerbound-treelike-refutation-narrow-width`**
  (`lowerbound_treelike_refutation_narrow_width`): for all `k ≥ 3` and `1 ≤ t ≤ (2 / 5) * k - 1`,
  there exist constants `c₁, c₂, c₃ > 0` and `N₀` such that for all `n ≥ N₀`, there are
  non-isomorphic colored graphs `G, H` of order `Θ(n)` and color class size `16` such that
  `ISO(G, H)` has a `k`-narrow resolution refutation while every `(k + t - 1)`-narrow tree-like
  resolution refutation of `ISO(G, H)` has size at least `2 ^ (c₃ * n ^ (k / (t + 1)))`.
- **Theorem 1 (`thm: lowerbound-treelike-refutation-narrow-width-non-robust`)**
  (`lowerbound_treelike_refutation_narrow_width_non_robust`): sharp `t = 1` specialization for ALL
  `k ≥ 3`, giving a `k`-narrow refutation while every `k`-narrow tree-like refutation has size at
  least `2 ^ (c₃ * n ^ (k / 2))`.
- **Theorem 2 (`thm: lowerbound-treelike-refutation-width`)**
  (`lowerbound_treelike_refutation_width`): for all `k ≥ 3` and `1 ≤ t ≤ (2 / 5) * k - 1`,
  there are non-isomorphic colored graphs `G, H` of order `Θ(n)` and color class size `16` such
  that `ISO(G, H)` has a plain resolution refutation of width at most `k + 16`
  (`Cslib.Logic.PL.CNF.RefutableInWidth`), while every plain tree-like resolution refutation
  (`Cslib.Logic.PL.CNF.Derivation`) of width at most `k + t - 1` has size at least
  `2 ^ (c₃ * n ^ (k / (t + 1)))`.

## Main results

- `Papers.arxiv_2407_17947.lowerbound_treelike_refutation_narrow_width`
  (Theorem `thm: lowerbound-treelike-refutation-narrow-width`)
- `Papers.arxiv_2407_17947.lowerbound_treelike_refutation_narrow_width_non_robust`
  (Theorem 1 / Theorem `thm: lowerbound-treelike-refutation-narrow-width-non-robust`)
- `Papers.arxiv_2407_17947.lowerbound_treelike_refutation_width`
  (Theorem 2 / Theorem `thm: lowerbound-treelike-refutation-width`)
-/

public section

namespace Papers.arxiv_2407_17947

open Cslib.Logic.PL

section MainTradeOffs

/-- An isomorphism of colored graphs implies Duplicator wins the `r`-round `k`-pebble game. -/
private theorem duplicatorPebbleWins_of_iso {k : ℕ} {V W : Type*}
    {G : ColoredGraph V} {H : ColoredGraph W} (e : ColoredGraph.Iso G H) :
    ∀ (r : ℕ) (P : PebblePos k V W),
      (∀ i u v, P i = some (u, v) → e.toEquiv u = v) →
      DuplicatorPebbleWins G H r P
  | 0, P, hP => by
    rw [duplicatorPebbleWins_zero, isPartialIso_iff]
    refine ⟨fun i u v hi ↦ ?_, fun i j u₁ v₁ u₂ v₂ hi hj ↦ ?_⟩
    · rw [← hP i u v hi, e.map_color']
    · rw [← hP i u₁ v₁ hi, ← hP j u₂ v₂ hj]
      exact ⟨e.toEquiv.injective.eq_iff.symm, e.map_adj_iff'.symm⟩
  | r + 1, P, hP => by
    rw [duplicatorPebbleWins_succ]
    refine ⟨duplicatorPebbleWins_zero.1 (duplicatorPebbleWins_of_iso e 0 P hP),
      fun p u ↦ ⟨e.toEquiv u, duplicatorPebbleWins_of_iso e r _ fun i a b hi ↦ ?_⟩,
      fun p v ↦ ⟨e.toEquiv.symm v, duplicatorPebbleWins_of_iso e r _ fun i a b hi ↦ ?_⟩⟩
    · by_cases hip : i = p
      · subst hip
        simp only [PebblePos.place, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.1, ← hi.2]
      · simp only [PebblePos.place, Function.update_of_ne hip] at hi
        exact hP i a b hi
    · by_cases hip : i = p
      · subst hip
        simp only [PebblePos.place, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hi
        rw [← hi.1, ← hi.2, e.toEquiv.apply_symm_apply]
      · simp only [PebblePos.place, Function.update_of_ne hip] at hi
        exact hP i a b hi

/-- If Spoiler wins the `r`-round `k`-pebble game on `G, H`, then `G` and `H` are non-isomorphic. -/
private theorem not_nonempty_iso_of_spoilerPebbleWins {k r : ℕ} {V W : Type*}
    {G : ColoredGraph V} {H : ColoredGraph W}
    (hS : SpoilerPebbleWins G H r (PebblePos.empty (k := k))) :
    ¬ Nonempty (ColoredGraph.Iso G H) := by
  rintro ⟨e⟩
  exact spoilerPebbleWins_iff.1 hS
    (duplicatorPebbleWins_of_iso e r PebblePos.empty
      fun _ _ _ h ↦ by simp [PebblePos.empty_apply] at h)

/-- Existence of the integer `d`-th root `w` with `w ^ d ≤ n < (w + 1) ^ d` for `d ≥ 1`. -/
private theorem exists_nat_root_bounds {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ w : ℕ, w ^ d ≤ n ∧ n < (w + 1) ^ d := by
  induction n with
  | zero => exact ⟨0, by simp [show d ≠ 0 by omega], by simp⟩
  | succ m ih =>
    obtain ⟨w, hlo, hhi⟩ := ih
    by_cases hlt : m + 1 < (w + 1) ^ d
    · exact ⟨w, by omega, hlt⟩
    · have heq : m + 1 = (w + 1) ^ d := by omega
      refine ⟨w + 1, le_of_eq heq.symm, ?_⟩
      rw [heq]
      exact Nat.pow_lt_pow_left (Nat.lt_succ_self (w + 1)) (by omega)

/-- Arithmetic lower bound relating
`R = (k * (w / 2) ^ k - 12 * k) / ((3 * k + 3) * (2 * k - 1)) - 2` to `c₃ * n ^ (k / (t + 1))`
when `w ≥ 4 * k ^ 2 * (4 * k)!` and `n ≤ (6 * (w / 2)) ^ (t + 1)`. -/
private theorem rounds_rpow_bound {k t n w : ℕ} (hk : 3 ≤ k)
    (hw : 4 * k ^ 2 * (4 * k).factorial ≤ w)
    (hn : n ≤ (6 * (w / 2)) ^ (t + 1)) :
    (1 / (((2 * ((3 * k + 3) * (2 * k - 1)) : ℕ) : ℝ) * (6 : ℝ) ^ k)) *
        (n : ℝ) ^ ((k : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤
      (((k * (w / 2) ^ k - 12 * k) / ((3 * k + 3) * (2 * k - 1)) - 2 : ℕ) : ℝ) := by
  let stepDrop : ℕ := (3 * k + 3) * (2 * k - 1)
  let R : ℕ := (k * (w / 2) ^ k - 12 * k) / stepDrop - 2
  have hstep_pos : 0 < stepDrop := Nat.mul_pos (by omega) (by omega)
  have hfac_ge : 4 * k ≤ (4 * k).factorial := Nat.self_le_factorial (4 * k)
  have hhalf_ge : 2 * k ^ 2 * (4 * k) ≤ w / 2 := by
    have h1 : 4 * k ^ 2 * (4 * k) ≤ w := (Nat.mul_le_mul_left _ hfac_ge).trans hw
    have h2 : 2 * (2 * k ^ 2 * (4 * k)) = 4 * k ^ 2 * (4 * k) := by ring
    omega
  have hhalf_ge_10 : 10 * k ≤ w / 2 := by
    have h1 : 10 * k ≤ 2 * (3 * 3) * (4 * k) := by omega
    have h2 : 3 * 3 ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hk hk
    have h3 : 2 * (3 * 3) * (4 * k) ≤ 2 * k ^ 2 * (4 * k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2)
    omega
  have hstep_le : stepDrop ≤ 10 * k ^ 2 := by
    calc stepDrop = (3 * k + 3) * (2 * k - 1) := rfl
      _ ≤ (4 * k) * (2 * k) := Nat.mul_le_mul (by omega) (by omega)
      _ = 8 * k ^ 2 := by ring
      _ ≤ 10 * k ^ 2 := by omega
  have hpow_ge : 2 * (12 * k + 3 * stepDrop) ≤ k * (w / 2) ^ k := by
    have h12 : 12 * k ≤ 4 * k ^ 2 := by
      have h1 : 4 * 3 * k ≤ 4 * k * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 hk)
      calc 12 * k = 4 * 3 * k := by ring
        _ ≤ 4 * k * k := h1
        _ = 4 * k ^ 2 := by ring
    have hsq : (w / 2) ^ 2 ≤ (w / 2) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 100 * k ^ 2 ≤ (w / 2) ^ 2 := by
      calc 100 * k ^ 2 = (10 * k) ^ 2 := by ring
        _ ≤ (w / 2) ^ 2 := Nat.pow_le_pow_left hhalf_ge_10 2
    have h3 : (w / 2) ^ k ≤ k * (w / 2) ^ k := by
      calc (w / 2) ^ k = 1 * (w / 2) ^ k := (one_mul _).symm
        _ ≤ k * (w / 2) ^ k := Nat.mul_le_mul_right _ (by omega)
    omega
  have hR_nat : (w / 2) ^ k ≤ 2 * stepDrop * R := by
    have hnum : k * (w / 2) ^ k - 12 * k ≥ 6 * stepDrop := by omega
    have hdiv_ge : 2 ≤ (k * (w / 2) ^ k - 12 * k) / stepDrop :=
      (Nat.le_div_iff_mul_le hstep_pos).2 (by omega)
    have hmul_R : stepDrop * R + 3 * stepDrop ≥ k * (w / 2) ^ k - 12 * k := by
      have hlt : k * (w / 2) ^ k - 12 * k <
          ((k * (w / 2) ^ k - 12 * k) / stepDrop + 1) * stepDrop := by
        simpa [mul_comm stepDrop] using Nat.lt_mul_div_succ (k * (w / 2) ^ k - 12 * k) hstep_pos
      have hR2 : R + 3 = (k * (w / 2) ^ k - 12 * k) / stepDrop + 1 := by dsimp [R]; omega
      calc k * (w / 2) ^ k - 12 * k
          ≤ ((k * (w / 2) ^ k - 12 * k) / stepDrop + 1) * stepDrop := le_of_lt hlt
        _ = (R + 3) * stepDrop := by rw [hR2]
        _ = stepDrop * R + 3 * stepDrop := by ring
    have h2R : k * (w / 2) ^ k ≤ 2 * stepDrop * R := by
      have h2m : 2 * stepDrop * R = 2 * (stepDrop * R) := by ring
      omega
    have hk1 : (w / 2) ^ k ≤ k * (w / 2) ^ k := by
      calc (w / 2) ^ k = 1 * (w / 2) ^ k := (one_mul _).symm
        _ ≤ k * (w / 2) ^ k := Nat.mul_le_mul_right _ (by omega)
    omega
  have hR_real : (((w / 2) ^ k : ℕ) : ℝ) ≤ ((2 * stepDrop : ℕ) : ℝ) * (R : ℝ) := by
    simpa [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).2 hR_nat
  have hn_rpow : (n : ℝ) ^ ((k : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤
      (6 : ℝ) ^ k * (((w / 2) ^ k : ℕ) : ℝ) := by
    have hn_le_r : (n : ℝ) ≤ ((6 * (w / 2) : ℕ) : ℝ) ^ (t + 1 : ℕ) := by
      simpa [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).2 hn
    have hpow_le := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le_r
      (by positivity : (0 : ℝ) ≤ (k : ℝ) / ((t + 1 : ℕ) : ℝ))
    have hrhs : (((6 * (w / 2) : ℕ) : ℝ) ^ (t + 1 : ℕ)) ^ ((k : ℝ) / ((t + 1 : ℕ) : ℝ)) =
        (6 : ℝ) ^ k * (((w / 2) ^ k : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast ((6 * (w / 2) : ℕ) : ℝ) (t + 1),
          ← Real.rpow_mul (Nat.cast_nonneg _),
          mul_div_cancel₀ _ (by positivity : (((t + 1 : ℕ) : ℝ)) ≠ 0),
          Real.rpow_natCast]
      push_cast
      rw [mul_pow]
    exact hpow_le.trans_eq hrhs
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have h6pos : (0 : ℝ) < (6 : ℝ) ^ k := by positivity
  calc (n : ℝ) ^ ((k : ℝ) / ((t + 1 : ℕ) : ℝ))
      ≤ (6 : ℝ) ^ k * (((w / 2) ^ k : ℕ) : ℝ) := hn_rpow
    _ ≤ (6 : ℝ) ^ k * (((2 * stepDrop : ℕ) : ℝ) * (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hR_real h6pos.le
    _ = (R : ℝ) * (((2 * stepDrop : ℕ) : ℝ) * (6 : ℝ) ^ k) := by ring

/-- Unified core builder for Sections 1 and 7: given `k ≥ 3`, `1 ≤ t ≤ k - 1` satisfying
`5 * t + 5 ≤ 2 * k ∨ t = 1`, produces explicit positive constants `c₁, c₂, c₃ > 0` and threshold
`N₀` such that every `n ≥ N₀` admits non-isomorphic colored graphs `G', H'` of order `Θ(n)` and
color class size `16` with both a `k`-narrow color-clause resolution refutation and a
`2 ^ (c₃ * n ^ (k / (t + 1)))` lower bound on every `(k + t - 1)`-narrow tree-like refutation. -/
private theorem main_narrow_tradeoff_core {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (htk : t ≤ k - 1)
    (ht_regime : 5 * t + 5 ≤ 2 * k ∨ t = 1) :
    ∃ (c₁ c₂ c₃ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : ColoredGraph V),
          (c₁ * (n : ℝ) ≤ (Fintype.card V : ℝ) ∧ (Fintype.card V : ℝ) ≤ c₂ * (n : ℝ)) ∧
          G.colorClassSize = 16 ∧ H.colorClassSize = 16 ∧
          ¬ Nonempty (ColoredGraph.Iso G H) ∧
          (∃ d : ℕ, NarrowDerives (isoCNF G H) (IsColorClause G H) k d []) ∧
          (∀ (π : NarrowDerivation (isoCNF G H) []),
            π.narrowWidth ≤ k + t - 1 →
            (2 : ℝ) ^ (c₃ * (n : ℝ) ^ ((k : ℝ) / ((t + 1 : ℕ) : ℝ))) ≤ (π.size : ℝ)) := by
  let W₀ : ℕ := 4 * k ^ 2 * (4 * k).factorial
  let N₀ : ℕ := W₀ ^ (t + 1)
  let stepDrop : ℕ := (3 * k + 3) * (2 * k - 1)
  let c₁ : ℝ := 1 / ((6 : ℝ) ^ (t + 1))
  let c₂ : ℝ := (192 * k ^ 2 : ℕ)
  let c₃ : ℝ := 1 / ((2 * stepDrop : ℕ) * (6 : ℝ) ^ k)
  have hstep_pos : 0 < stepDrop := by
    dsimp [stepDrop]
    exact Nat.mul_pos (by omega) (by omega)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
  have hc₃ : 0 < c₃ := by dsimp [c₃]; positivity
  refine ⟨c₁, c₂, c₃, N₀, hc₁, hc₂, hc₃, fun n hn ↦ ?_⟩
  obtain ⟨w, hw_le, hw_gt⟩ := exists_nat_root_bounds (show 1 ≤ t + 1 by omega) n
  have hW₀_le : W₀ ≤ w := by
    by_contra hlt
    have hle1 : w + 1 ≤ W₀ := by omega
    have hpow : (w + 1) ^ (t + 1) ≤ N₀ := Nat.pow_le_pow_left hle1 (t + 1)
    exact not_lt.2 (hpow.trans hn) hw_gt
  -- Basic size inequalities on `w` and `w / 2`:
  have hfac_ge : 4 * k ≤ (4 * k).factorial := Nat.self_le_factorial (4 * k)
  have hw_ge2 : 2 ≤ w := by
    have : 4 * k ^ 2 * (4 * k) ≤ W₀ := Nat.mul_le_mul_left _ hfac_ge
    nlinarith
  have hw_le_3half : w ≤ 3 * (w / 2) := by omega
  have hw1_le_6half : w + 1 ≤ 6 * (w / 2) := by omega
  have hn_lt_6half : n ≤ (6 * (w / 2)) ^ (t + 1) :=
    (le_of_lt hw_gt).trans (Nat.pow_le_pow_left hw1_le_6half (t + 1))
  obtain ⟨V₀, hFinV₀, hDecV₀, G₀, H₀, ⟨hcardLo, hcardHi⟩, hcolG₀, hcolH₀, htwG₀, htwH₀,
      ⟨r₀, hSp₀⟩, hBlk₀⟩ :=
    compression_blocking_summary_of_w hk ht1 htk ht_regime hW₀_le
  -- Instantiate the twinned graphs `X(G₀), X(H₀)` over `V := V₀ × Bool`:
  let V := V₀ × Bool
  let G := G₀.twinned
  let H := H₀.twinned
  have hcardV : Fintype.card V = 2 * Fintype.card V₀ := by
    simp only [V, Fintype.card_prod, Fintype.card_bool, mul_comm]
  have hV_lo : c₁ * (n : ℝ) ≤ (Fintype.card V : ℝ) := by
    have hn_nat : n ≤ 6 ^ (t + 1) * Fintype.card V := by
      have h1 : (w / 2) ^ (t + 1) ≤ Fintype.card V := by
        rw [hcardV]
        have h16 : 1 ≤ 16 * k ^ 2 := by nlinarith
        calc (w / 2) ^ (t + 1) = 1 * (w / 2) ^ (t + 1) := (one_mul _).symm
          _ ≤ 16 * k ^ 2 * (w / 2) ^ (t + 1) := Nat.mul_le_mul_right _ h16
          _ = 2 * (k * (4 * k * (w / 2) ^ (t + 1)) * 2) := by ring
          _ ≤ 2 * Fintype.card V₀ := Nat.mul_le_mul_left 2 hcardLo
      calc n ≤ (6 * (w / 2)) ^ (t + 1) := hn_lt_6half
        _ = 6 ^ (t + 1) * (w / 2) ^ (t + 1) := Nat.mul_pow 6 (w / 2) (t + 1)
        _ ≤ 6 ^ (t + 1) * Fintype.card V := Nat.mul_le_mul_left _ h1
    have hn_real : (n : ℝ) ≤ (6 : ℝ) ^ (t + 1) * (Fintype.card V : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).2 hn_nat
    dsimp [c₁]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have hV_hi : (Fintype.card V : ℝ) ≤ c₂ * (n : ℝ) := by
    have hV_nat : Fintype.card V ≤ 192 * k ^ 2 * n := by
      have h1_le_w : 1 ≤ w ^ (t + 1) := Nat.one_le_pow (t + 1) w (by omega)
      calc Fintype.card V = 2 * Fintype.card V₀ := hcardV
        _ ≤ 2 * (8 * k * (2 * (4 * k) + 4 * k * w ^ (t + 1))) := Nat.mul_le_mul_left 2 hcardHi
        _ = 128 * k ^ 2 * 1 + 64 * k ^ 2 * w ^ (t + 1) := by ring
        _ ≤ 128 * k ^ 2 * w ^ (t + 1) + 64 * k ^ 2 * w ^ (t + 1) :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ h1_le_w) _
        _ = 192 * k ^ 2 * w ^ (t + 1) := by ring
        _ ≤ 192 * k ^ 2 * n := Nat.mul_le_mul_left _ hw_le
    dsimp [c₂]
    simpa [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).2 hV_nat
  have hcolG : G.colorClassSize = 16 := by
    rw [ColoredGraph.twinned_colorClassSize, hcolG₀]
  have hcolH : H.colorClassSize = 16 := by
    rw [ColoredGraph.twinned_colorClassSize, hcolH₀]
  have hSp : SpoilerPebbleWins G H (r₀ + 1) (PebblePos.empty (k := k + 1)) :=
    spoilerPebbleWins_twinned (by omega) htwG₀ htwH₀ hSp₀
  have hnotIso : ¬ Nonempty (ColoredGraph.Iso G H) :=
    not_nonempty_iso_of_spoilerPebbleWins hSp
  have hNar : NarrowDerives (isoCNF G H) (IsColorClause G H) k (r₀ + 1) [] :=
    logic_equiv_pebble_to_narrow (k := k + 1) (by omega) hSp
  -- Lower bound `R` in terms of `c₃ * n ^ (k / (t + 1))`:
  let R : ℕ := (k * (w / 2) ^ k - 12 * k) / stepDrop - 2
  have hR_bound : c₃ * (n : ℝ) ^ ((k : ℝ) / ((t + 1 : ℕ) : ℝ)) ≤ (R : ℝ) :=
    rounds_rpow_bound hk hW₀_le hn_lt_6half
  refine ⟨V, inferInstance, inferInstance, G, H, ⟨hV_lo, hV_hi⟩, hcolG, hcolH, hnotIso,
    ⟨r₀ + 1, hNar⟩, fun π hnw ↦ ?_⟩
  have hblk_cast : BlockingEquiv ((k + t - 1) + 1) R G₀ H₀ := by
    have : (k + t - 1) + 1 = k + t := by omega
    rwa [this]
  have hpow_nat : 2 ^ R ≤ π.size := block_to_lb (by omega : 1 ≤ k + t - 1) hblk_cast π hnw
  have hpow_real : ((2 : ℝ) ^ R) ≤ (π.size : ℝ) := by
    simpa [Nat.cast_pow] using (Nat.cast_le (α := ℝ)).2 hpow_nat
  calc (2 : ℝ) ^ (c₃ * (n : ℝ) ^ ((k : ℝ) / ((t + 1 : ℕ) : ℝ)))
      ≤ (2 : ℝ) ^ (R : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hR_bound
    _ = (2 : ℝ) ^ R := Real.rpow_natCast 2 R
    _ ≤ (π.size : ℝ) := hpow_real

/-- **Theorem `thm: lowerbound-treelike-refutation-narrow-width`** (`arXiv:2407.17947`, Section 7):
for all integers `k ≥ 3` and `1 ≤ t ≤ (2 / 5) * k - 1` (written in `ℕ` as `5 * t + 5 ≤ 2 * k`),
there exist constants `c₁, c₂, c₃ > 0` and `N₀` such that for every `n ≥ N₀`, there are
non-isomorphic colored graphs `G, H` of order `Θ(n)` (`c₁ * n ≤ |V| ≤ c₂ * n`) and color class
size `16` such that:
1. `ISO(G, H)` has a `k`-narrow resolution refutation, and
2. every `(k + t - 1)`-narrow tree-like resolution refutation `π` of `ISO(G, H)` has size at least
   `2 ^ (c₃ * n ^ (k / (t + 1)))`. -/
theorem lowerbound_treelike_refutation_narrow_width {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t)
    (ht5 : 5 * t + 5 ≤ 2 * k) :
    ∃ (c₁ c₂ c₃ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : ColoredGraph V),
          (c₁ * (n : ℝ) ≤ (Fintype.card V : ℝ) ∧ (Fintype.card V : ℝ) ≤ c₂ * (n : ℝ)) ∧
          G.colorClassSize = 16 ∧ H.colorClassSize = 16 ∧
          ¬ Nonempty (ColoredGraph.Iso G H) ∧
          (∃ d : ℕ, NarrowDerives (isoCNF G H) (IsColorClause G H) k d []) ∧
          (∀ (π : NarrowDerivation (isoCNF G H) []),
            π.narrowWidth ≤ k + t - 1 →
            (2 : ℝ) ^ (c₃ * (n : ℝ) ^ ((k : ℝ) / ((t + 1 : ℕ) : ℝ))) ≤ (π.size : ℝ)) :=
  main_narrow_tradeoff_core hk ht1 (by omega) (Or.inl ht5)

/-- **Theorem 1 (`thm: lowerbound-treelike-refutation-narrow-width-non-robust`)**
(`arXiv:2407.17947`, Section 1):
for ALL integers `k ≥ 3`, there exist constants `c₁, c₂, c₃ > 0` and `N₀` such that for every
`n ≥ N₀`, there are non-isomorphic colored graphs `G, H` of order `Θ(n)` and color class size `16`
such that:
1. `ISO(G, H)` has a `k`-narrow resolution refutation, and
2. every `k`-narrow tree-like resolution refutation `π` of `ISO(G, H)` has size at least
   `2 ^ (c₃ * n ^ (k / 2))`. -/
theorem lowerbound_treelike_refutation_narrow_width_non_robust {k : ℕ} (hk : 3 ≤ k) :
    ∃ (c₁ c₂ c₃ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : ColoredGraph V),
          (c₁ * (n : ℝ) ≤ (Fintype.card V : ℝ) ∧ (Fintype.card V : ℝ) ≤ c₂ * (n : ℝ)) ∧
          G.colorClassSize = 16 ∧ H.colorClassSize = 16 ∧
          ¬ Nonempty (ColoredGraph.Iso G H) ∧
          (∃ d : ℕ, NarrowDerives (isoCNF G H) (IsColorClause G H) k d []) ∧
          (∀ (π : NarrowDerivation (isoCNF G H) []),
            π.narrowWidth ≤ k →
            (2 : ℝ) ^ (c₃ * (n : ℝ) ^ ((k : ℝ) / 2)) ≤ (π.size : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, N₀, hc₁, hc₂, hc₃, hmain⟩ :=
    main_narrow_tradeoff_core hk le_rfl (by omega) (Or.inr rfl)
  refine ⟨c₁, c₂, c₃, N₀, hc₁, hc₂, hc₃, fun n hn ↦ ?_⟩
  obtain ⟨V, hFin, hDec, G, H, hord, hG, hH, hni, hnar, hlb⟩ := hmain n hn
  refine ⟨V, hFin, hDec, G, H, hord, hG, hH, hni, hnar, fun π hnw ↦ ?_⟩
  have h1 := hlb π (by omega)
  simpa using h1

/-- **Theorem 2 (`thm: lowerbound-treelike-refutation-width`)**
(`arXiv:2407.17947`, Sections 1 and 7):
for all integers `k ≥ 3` and `1 ≤ t ≤ (2 / 5) * k - 1` (`5 * t + 5 ≤ 2 * k`), there exist
constants `c₁, c₂, c₃ > 0` and `N₀` such that for every `n ≥ N₀`, there are non-isomorphic colored
graphs `G, H` of order `Θ(n)` and color class size `16` such that:
1. `ISO(G, H)` has a plain resolution refutation of width at most `k + 16`
   (`Cslib.Logic.PL.CNF.RefutableInWidth`), and
2. every plain tree-like resolution refutation `π : (isoCNF G H).Derivation []` of width at most
   `k + t - 1` has size at least `2 ^ (c₃ * n ^ (k / (t + 1)))`. -/
theorem lowerbound_treelike_refutation_width {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t)
    (ht5 : 5 * t + 5 ≤ 2 * k) :
    ∃ (c₁ c₂ c₃ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : ColoredGraph V),
          (c₁ * (n : ℝ) ≤ (Fintype.card V : ℝ) ∧ (Fintype.card V : ℝ) ≤ c₂ * (n : ℝ)) ∧
          G.colorClassSize = 16 ∧ H.colorClassSize = 16 ∧
          ¬ Nonempty (ColoredGraph.Iso G H) ∧
          (isoCNF G H).RefutableInWidth (k + 16) ∧
          (∀ (π : (isoCNF G H).Derivation []),
            NarrowDerivation.plainWidth π ≤ k + t - 1 →
            (2 : ℝ) ^ (c₃ * (n : ℝ) ^ ((k : ℝ) / ((t + 1 : ℕ) : ℝ))) ≤ (π.size : ℝ)) := by
  obtain ⟨c₁, c₂, c₃, N₀, hc₁, hc₂, hc₃, hmain⟩ :=
    lowerbound_treelike_refutation_narrow_width hk ht1 ht5
  refine ⟨c₁, c₂, c₃, N₀, hc₁, hc₂, hc₃, fun n hn ↦ ?_⟩
  obtain ⟨V, hFin, hDec, G, H, hord, hG, hH, hni, ⟨d, hnar⟩, hlb⟩ := hmain n hn
  have hcl_w : ∀ ax ∈ isoCNF G H, ax.width ≤ 16 := fun ax hax ↦ by
    have h1 := width_le_of_mem_isoCNF hax
    rw [hG, hH] at h1
    exact h1
  refine ⟨V, hFin, hDec, G, H, hord, hG, hH, hni,
    narrowDerives_to_refutableInWidth hcl_w hnar, fun π hpw ↦ ?_⟩
  have h1 := hlb (NarrowDerivation.ofPlain π)
    ((NarrowDerivation.narrowWidth_ofPlain_le π).trans hpw)
  rwa [NarrowDerivation.size_ofPlain] at h1

/-- Concrete non-vacuity witness for the main supercritical trade-off theorems:
instantiates Theorem 1 at `k = 3`, Theorem `thm: lowerbound-treelike-refutation-narrow-width` at
`(k, t) = (5, 1)`, and the robust supercritical regime of Theorem 2 at `(k, t) = (45, 17)` where
`k + 16 < k + t - 1` (`61 < 61` fails; `(46, 17)` gives `k + 16 = 62` and `k + t - 1 = 62`,
`(48, 18)` gives `k + 16 = 64 < 65 = k + t - 1`). -/
theorem main_tradeoff_nonvacuity_witness :
    (∃ (c₁ c₂ c₃ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : ColoredGraph V),
          (c₁ * (n : ℝ) ≤ (Fintype.card V : ℝ) ∧ (Fintype.card V : ℝ) ≤ c₂ * (n : ℝ)) ∧
          G.colorClassSize = 16 ∧ H.colorClassSize = 16 ∧
          ¬ Nonempty (ColoredGraph.Iso G H) ∧
          (∃ d : ℕ, NarrowDerives (isoCNF G H) (IsColorClause G H) 3 d []) ∧
          (∀ (π : NarrowDerivation (isoCNF G H) []),
            π.narrowWidth ≤ 3 → (2 : ℝ) ^ (c₃ * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤ (π.size : ℝ))) ∧
    (∃ (c₁ c₂ c₃ : ℝ) (N₀ : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ n : ℕ, N₀ ≤ n →
        ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G H : ColoredGraph V),
          (c₁ * (n : ℝ) ≤ (Fintype.card V : ℝ) ∧ (Fintype.card V : ℝ) ≤ c₂ * (n : ℝ)) ∧
          G.colorClassSize = 16 ∧ H.colorClassSize = 16 ∧
          ¬ Nonempty (ColoredGraph.Iso G H) ∧
          (isoCNF G H).RefutableInWidth (48 + 16) ∧
          (∀ (π : (isoCNF G H).Derivation []),
            NarrowDerivation.plainWidth π ≤ 48 + 18 - 1 →
            (2 : ℝ) ^ (c₃ * (n : ℝ) ^ ((48 : ℝ) / ((18 + 1 : ℕ) : ℝ))) ≤ (π.size : ℝ))) :=
  ⟨lowerbound_treelike_refutation_narrow_width_non_robust (k := 3) (by decide),
   lowerbound_treelike_refutation_width (k := 48) (t := 18) (by decide) (by decide) (by decide)⟩

end MainTradeOffs

end Papers.arxiv_2407_17947
