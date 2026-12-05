module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Barbay, "Fun Maximizing Search,
   (Non) Instance Optimality, and Video Games for Parrots", arXiv:2403.06547,
   https://arxiv.org/abs/2403.06547. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06547.ClassicalAlgorithms

/-!
# Fun Search (`arXiv:2403.06547`, Section 3.1, Algorithm 1 & Property `main.tex:713-723`)

Formalization of Algorithm 1 (`Fun Search`, `main.tex:698-709`), its correctness, its exact query
complexity on structured threshold families, and formal refutations (Case 2) of the Property at
`main.tex:713-723`.

Because Algorithm 1 leaves unspecified whether each inner `Gallop up from l` skips re-probing the
already-known upper endpoint `r`, we formalize both:
* `funSearchQ`: bounded inner gallops (never re-probing `r` or querying outside `[lo, hi)`).
* `funSearchUnboundedQ`: unbounded inner gallops (allowing `l + 2 ^ j = r` to be re-probed).

## Main results

* `isCorrectCAT_funSearchQ`, `isCorrectCAT_funSearchUnboundedQ`: both variants are correct CAT
  algorithms on `[lo, hi)`.
* `frustration_funSearchQ_two_pow`, `frustration_funSearchUnboundedQ_two_pow`:
  at threshold `p = lo + 2 ^ k` (`k ≥ 1`, `lo + 2 ^ k < hi`),
  - bounded `funSearchQ` has exact frustration `⟨1, 2 + k * (k + 1) / 2⟩`;
  - unbounded `funSearchUnboundedQ` has exact frustration `⟨k, 1 + k + k * (k + 1) / 2⟩`.
  Hence both variants take `Θ((log₂ p)²)` total tests rather than `1 + 2 log₂ p`.
* `frustration_funSearchQ_two_pow_add_one`: at `p = lo + 2 ^ k + 1` (`k ≥ 1`, `lo + 2^(k+1) < hi`),
  `funSearchQ` has exact frustration `⟨2, k + 4⟩`.
* `negativeTests_funSearchQ_altEven`: on alternating-bit thresholds `p = lo + altEven (m + 1) + 1`,
  bounded `funSearchQ` makes exactly `m + 2 = Ω(log₂(p - lo))` negative tests.
* `refute_funSearch_property_total`, `refute_funSearch_total_not_O_log`,
  `refute_funSearchUnbounded_property_total`, `refute_funSearch_negative_eq_ones`,
  `refute_funSearchUnbounded_negative_eq_ones`, `refute_funSearch_claimed_dominates_binary`:
  unconditional disproofs of the Property at `main.tex:713-723`.
-/

public section

namespace Papers.arxiv_2403_06547

open Cslib
open Cslib.FreeM
open Cslib.Query

/-! ### Bounded `Fun Search` (Algorithm 1, `main.tex:698-709`) -/

/-- Inner loop of `Fun Search` (Algorithm 1, `main.tex:703-707`): while `r - l > 1`, gallop up
from `l` inside `[l, r)` and replace `(l, r)` with `(l', r')`. -/
def funSearchLoop (l r : ℕ) : FreeM ProbeQuery ℕ :=
  if _ : l + 1 < r then do
    let lr ← gallopUpAux l r 0 1 (by omega)
    if _ : lr.2 - lr.1 < r - l then
      funSearchLoop lr.1 lr.2
    else
      pure lr.2
  else
    pure r
termination_by r - l
decreasing_by omega

/-- `Fun Search` (Algorithm 1, `main.tex:698-709`): tests `lo`, runs an initial upward gallop
from `lo` inside `[lo, hi)`, and iterates `funSearchLoop` until `r - l ≤ 1`. -/
def funSearchQ (lo hi : ℕ) : FreeM ProbeQuery ℕ :=
  if lo < hi then do
    let b ← ProbeQuery.ask lo
    if b then do
      let lr ← gallopUpAux lo hi 0 1 (by omega)
      funSearchLoop lr.1 lr.2
    else
      pure lo
  else
    pure lo

/-- `funSearchLoop l r` queries only inside `[l, r)`. -/
theorem queriesWithin_funSearchLoop (l r : ℕ) :
    QueriesWithin l r (funSearchLoop l r) := by
  fun_induction funSearchLoop l r with
  | case1 l r hlt ih =>
    exact queriesWithin_gallopUpAux_bind l r 0 1 (by omega) _ fun l' r' hl' hr' ↦ by
      split_ifs with hsh
      · exact (ih (l', r') hsh).mono hl' hr'
      · exact queriesWithin_pure l r r'
  | case2 l r hle =>
    exact queriesWithin_pure l r r

/-- `funSearchQ lo hi` queries only inside `[lo, hi)`. -/
theorem queriesWithin_funSearchQ (lo hi : ℕ) :
    QueriesWithin lo hi (funSearchQ lo hi) := by
  unfold funSearchQ
  split_ifs with hlt
  · apply queriesWithin_bind (queriesWithin_ask le_rfl hlt)
    intro b
    cases b
    · exact queriesWithin_pure lo hi lo
    · exact queriesWithin_gallopUpAux_bind lo hi 0 1 (by omega)
        (fun lr ↦ funSearchLoop lr.1 lr.2)
        (fun l' r' hl' hr' ↦ (queriesWithin_funSearchLoop l' r').mono hl' hr')
  · exact queriesWithin_pure lo hi lo

/-- `funSearchLoop l r` returns `p` whenever `l < p ≤ r`. -/
theorem eval_funSearchLoop {l r p : ℕ} (hlp : l < p) (hpr : p ≤ r) :
    (funSearchLoop l r).eval (thresholdOracle p) = p := by
  fun_induction funSearchLoop l r with
  | case1 l r hlt ih =>
    simp only [eval_bind]
    set lr := (gallopUpAux l r 0 1 (by omega)).eval (thresholdOracle p)
    have hsh : lr.2 - lr.1 < r - l :=
      gallopUpAux_shrink_any l r 0 1 (by omega) (thresholdOracle p) hlt (Or.inl rfl)
    have hspec := eval_gallopUpAux_bounds (base := l) (hi := r) (prev := 0) (step := 1) (p := p)
      (by omega) (by omega) (by omega) hpr
    simp only [hsh, ↓reduceDIte]
    exact ih lr hsh hspec.2.1 hspec.2.2.1
  | case2 l r hle =>
    simp only [eval_pure]
    omega

/-- `funSearchQ lo hi` returns `p` for every `lo ≤ p ≤ hi`. -/
theorem eval_funSearchQ {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p ≤ hi) :
    (funSearchQ lo hi).eval (thresholdOracle p) = p := by
  unfold funSearchQ
  split_ifs with hlt
  · simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : lo < p
    · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte, eval_bind]
      have hspec := eval_gallopUpAux_bounds (base := lo) (hi := hi) (prev := 0) (step := 1)
        (p := p) (by omega) (by omega) (by omega) hph
      exact eval_funSearchLoop hspec.2.1 hspec.2.2.1
    · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
        eval_pure]
      omega
  · simp only [eval_pure]; omega

/-- `funSearchQ lo hi` is a correct CAT algorithm on `[lo, hi)`. -/
theorem isCorrectCAT_funSearchQ (lo hi : ℕ) :
    IsCorrectCAT (funSearchQ lo hi) lo hi :=
  (isCorrectCAT_iff _ _ _).mpr fun _ hlp hph ↦ eval_funSearchQ hlp hph

/-! ### Exact Analysis of Bounded `Fun Search` on Key Threshold Families -/

/-- One-step unfolding of `funSearchLoop` when `l + 1 < r`. -/
private theorem funSearchLoop_step (l r : ℕ) (hlt : l + 1 < r)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    let lr := (gallopUpAux l r 0 1 (by omega)).eval oracle
    negativeTests (funSearchLoop l r) oracle =
      negativeTests (gallopUpAux l r 0 1 (by omega)) oracle +
        negativeTests (funSearchLoop lr.1 lr.2) oracle ∧
    positiveTests (funSearchLoop l r) oracle =
      positiveTests (gallopUpAux l r 0 1 (by omega)) oracle +
        positiveTests (funSearchLoop lr.1 lr.2) oracle := by
  have hsh := gallopUpAux_shrink_any l r 0 1 (by omega) oracle hlt (Or.inl rfl)
  constructor
  · rw [funSearchLoop, dite_eq_left hlt, negativeTests_bind]
    simp only [hsh, ↓reduceDIte]
  · rw [funSearchLoop, dite_eq_left hlt, positiveTests_bind]
    simp only [hsh, ↓reduceDIte]

/-- Exact counts for `funSearchLoop l (l + 2 ^ m)` when `p = l + 2 ^ m`:
all remaining bits of `p - l - 1` are `1`, so bounded inner gallops hit `r` without negative
tests and make `m * (m + 1) / 2` positive tests! -/
private theorem funSearchLoop_two_pow_right (m : ℕ) :
    ∀ l : ℕ,
      negativeTests (funSearchLoop l (l + 2 ^ m)) (thresholdOracle (l + 2 ^ m)) = 0 ∧
      positiveTests (funSearchLoop l (l + 2 ^ m)) (thresholdOracle (l + 2 ^ m)) =
        m * (m + 1) / 2 := by
  induction m with
  | zero =>
    intro l
    rw [pow_zero, funSearchLoop, dite_eq_right (by omega)]
    exact ⟨negativeTests_pure _ _, positiveTests_pure _ _⟩
  | succ m ih =>
    intro l
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hlt : l + 1 < l + 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hbp : l < l + 2 ^ (m + 1) := by omega
    obtain ⟨hneg_s, hpos_s⟩ := funSearchLoop_step l (l + 2 ^ (m + 1)) hlt
      (thresholdOracle (l + 2 ^ (m + 1)))
    obtain ⟨hl', hr', hpos_g, hneg_g⟩ := gallopUpAux_exact hbp (le_refl (l + 2 ^ (m + 1)))
    have hclog : Nat.clog 2 (l + 2 ^ (m + 1) - l) = m + 1 := by
      rw [Nat.add_sub_cancel_left, Nat.clog_pow 2 (m + 1) (by decide)]
    rw [hclog] at hl' hr' hpos_g hneg_g
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, min_self, lt_irrefl] at hl' hr' hneg_g
    have heq_r : l + 2 ^ (m + 1) = (l + 2 ^ m) + 2 ^ m := by rw [pow_succ]; omega
    obtain ⟨hneg_ih, hpos_ih⟩ := ih (l + 2 ^ m)
    rw [hneg_s, hpos_s, hl', hr', hpos_g, hneg_g, heq_r, hneg_ih, hpos_ih]
    refine ⟨by omega, ?_⟩
    have htri : (m + 1) + m * (m + 1) / 2 = (m + 1) * (m + 2) / 2 := by
      have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
      obtain ⟨q, hq⟩ := heven
      have hq2 : (m + 1) * (m + 2) = 2 * (m + 1 + q) := by
        have : (m + 1) * (m + 2) = 2 * (m + 1) + m * (m + 1) := by ring
        omega
      rw [hq, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    exact htri

/-- Exact frustration of bounded `funSearchQ` at `p = lo + 2 ^ k` (`k ≥ 1`, `lo + 2 ^ k < hi`):
`negativeTests = 1`, `positiveTests = 1 + k * (k + 1) / 2`,
`totalTests = 2 + k * (k + 1) / 2 = Θ((log₂ p)²)`. -/
theorem frustration_funSearchQ_two_pow {lo hi k : ℕ} (hk : 1 ≤ k) (hhi : lo + 2 ^ k < hi) :
    frustration (funSearchQ lo hi) (thresholdOracle (lo + 2 ^ k)) =
      ⟨1, 2 + k * (k + 1) / 2⟩ := by
  have hpow : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hlt : lo < hi := by omega
  have hbp : lo < lo + 2 ^ k := by omega
  have hph : lo + 2 ^ k ≤ hi := by omega
  obtain ⟨hl', hr', hpos_g, hneg_g⟩ := gallopUpAux_exact hbp hph
  have hclog : Nat.clog 2 (lo + 2 ^ k - lo) = k := by
    rw [Nat.add_sub_cancel_left, Nat.clog_pow 2 k (by decide)]
  rw [hclog] at hl' hr' hpos_g hneg_g
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte] at hl'
  have hr'_eq :
      ((gallopUpAux lo hi 0 1 (by omega)).eval (thresholdOracle (lo + 2 ^ k))).2 = lo + 2 ^ k := by
    rw [hr']; omega
  have hneg_g_eq :
      negativeTests (gallopUpAux lo hi 0 1 (by omega)) (thresholdOracle (lo + 2 ^ k)) = 1 := by
    simp only [hneg_g, hhi, ↓reduceIte]
  have heq_r : lo + 2 ^ k = (lo + 2 ^ (k - 1)) + 2 ^ (k - 1) := by
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
    omega
  obtain ⟨hneg_loop, hpos_loop⟩ := funSearchLoop_two_pow_right (k - 1) (lo + 2 ^ (k - 1))
  have hneg_eq : negativeTests (funSearchQ lo hi) (thresholdOracle (lo + 2 ^ k)) = 1 := by
    unfold funSearchQ
    simp only [hlt, ↓reduceIte, negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte, zero_add]
    rw [hneg_g_eq, hl', hr'_eq, heq_r, hneg_loop]
  have hpos_eq :
      positiveTests (funSearchQ lo hi) (thresholdOracle (lo + 2 ^ k)) =
        1 + k * (k + 1) / 2 := by
    unfold funSearchQ
    simp only [hlt, ↓reduceIte, positiveTests_bind, positiveTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte]
    rw [hpos_g, hl', hr'_eq, heq_r, hpos_loop]
    have htri : k + (k - 1) * (k - 1 + 1) / 2 = k * (k + 1) / 2 := by
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      rw [hk1]
      have heven : 2 ∣ (k - 1) * k := by
        have := Nat.even_mul_succ_self (k - 1) |>.two_dvd
        rwa [hk1] at this
      obtain ⟨q, hq⟩ := heven
      have hq2 : k * (k + 1) = 2 * (k + q) := by
        have : k * (k + 1) = 2 * k + (k - 1) * k := by
          cases k with
          | zero => omega
          | succ m => simp; ring
        omega
      rw [hq, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    omega
  have hsum := positiveTests_add_negativeTests (funSearchQ lo hi) (thresholdOracle (lo + 2 ^ k))
  ext
  · rw [frustration_negative, hneg_eq]
  · rw [frustration_total]; dsimp; omega

/-- Exact frustration of bounded `funSearchQ` at `p = lo + 2 ^ k + 1` (`k ≥ 1`,
`lo + 2 ^ (k + 1) < hi`): `negativeTests = 2`, `totalTests = k + 4`. -/
theorem frustration_funSearchQ_two_pow_add_one {lo hi k : ℕ} (hk : 1 ≤ k)
    (hhi : lo + 2 ^ (k + 1) < hi) :
    frustration (funSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) = ⟨2, k + 4⟩ := by
  have hpow : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hlt : lo < hi := by rw [pow_succ] at hhi; omega
  have hbp : lo < lo + 2 ^ k + 1 := by omega
  have hph : lo + 2 ^ k + 1 ≤ hi := by rw [pow_succ] at hhi; omega
  have hclog : Nat.clog 2 (lo + 2 ^ k + 1 - lo) = k + 1 := by
    rw [show lo + 2 ^ k + 1 - lo = 2 ^ k + 1 by omega]
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_succ]; omega
    · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]; omega
  obtain ⟨hl', hr', hpos_g, hneg_g⟩ := gallopUpAux_exact hbp hph
  rw [hclog] at hl' hr' hpos_g hneg_g
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel] at hl'
  have hr'_eq :
      ((gallopUpAux lo hi 0 1 (by omega)).eval (thresholdOracle (lo + 2 ^ k + 1))).2 =
        lo + 2 ^ (k + 1) := by
    rw [hr']; omega
  have hneg_g_eq :
      negativeTests (gallopUpAux lo hi 0 1 (by omega)) (thresholdOracle (lo + 2 ^ k + 1)) = 1 := by
    simp only [hneg_g, hhi, ↓reduceIte]
  -- Now inside funSearchLoop (lo + 2^k) (lo + 2^(k+1)): p = l + 1, so gallop probes l + 1 (F)!
  have hlt2 : lo + 2 ^ k + 1 < lo + 2 ^ (k + 1) := by rw [pow_succ]; omega
  obtain ⟨hneg_s, hpos_s⟩ := funSearchLoop_step (lo + 2 ^ k) (lo + 2 ^ (k + 1)) hlt2
    (thresholdOracle (lo + 2 ^ k + 1))
  obtain ⟨hl2, hr2, hpos2, hneg2⟩ :=
    gallopUpAux_exact (base := lo + 2 ^ k) (hi := lo + 2 ^ (k + 1)) (p := lo + 2 ^ k + 1)
      (by omega) (by omega)
  have hclog2 : Nat.clog 2 (lo + 2 ^ k + 1 - (lo + 2 ^ k)) = 0 := by
    rw [show lo + 2 ^ k + 1 - (lo + 2 ^ k) = 1 by omega, Nat.clog_one_right]
  rw [hclog2] at hl2 hr2 hpos2 hneg2
  simp only [↓reduceIte, pow_zero] at hl2 hr2 hneg2
  have hr2_eq :
      ((gallopUpAux (lo + 2 ^ k) (lo + 2 ^ (k + 1)) 0 1 (by omega)).eval
        (thresholdOracle (lo + 2 ^ k + 1))).2 = lo + 2 ^ k + 1 := by
    rw [hr2]; omega
  have hneg2_eq :
      negativeTests (gallopUpAux (lo + 2 ^ k) (lo + 2 ^ (k + 1)) 0 1 (by omega))
        (thresholdOracle (lo + 2 ^ k + 1)) = 1 := by
    simp only [hneg2, hlt2, ↓reduceIte]
  have hloop_end_neg :
      negativeTests (funSearchLoop (lo + 2 ^ k) (lo + 2 ^ k + 1))
        (thresholdOracle (lo + 2 ^ k + 1)) = 0 := by
    rw [funSearchLoop, dite_eq_right (by omega)]
    exact negativeTests_pure _ _
  have hloop_end_pos :
      positiveTests (funSearchLoop (lo + 2 ^ k) (lo + 2 ^ k + 1))
        (thresholdOracle (lo + 2 ^ k + 1)) = 0 := by
    rw [funSearchLoop, dite_eq_right (by omega)]
    exact positiveTests_pure _ _
  have hneg_eq : negativeTests (funSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) = 2 := by
    unfold funSearchQ
    simp only [hlt, ↓reduceIte, negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte, zero_add]
    rw [hneg_g_eq, hl', hr'_eq, hneg_s, hneg2_eq, hl2, hr2_eq, hloop_end_neg]
  have hpos_eq :
      positiveTests (funSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) = k + 2 := by
    unfold funSearchQ
    simp only [hlt, ↓reduceIte, positiveTests_bind, positiveTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte]
    rw [hpos_g, hl', hr'_eq, hpos_s, hpos2, hl2, hr2_eq, hloop_end_pos]
    omega
  have hsum :=
    positiveTests_add_negativeTests (funSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1))
  ext
  · rw [frustration_negative, hneg_eq]
  · rw [frustration_total]; dsimp; omega

/-! ### Alternating-Bit Lower Bound on Negative Tests for Bounded `Fun Search` -/

/-- Alternating-bit sequence `altEven 0 = 0`, `altEven 1 = 2 = (10)₂`, `altEven 2 = 10 = (1010)₂`,
satisfying `altEven (m + 1) = 2 ^ (2 * m + 1) + altEven m`. -/
@[expose] def altEven : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 ^ (2 * m + 1) + altEven m

/-- Zero base case of `altEven`. -/
@[simp] theorem altEven_zero : altEven 0 = 0 := rfl

/-- Recursive step of `altEven`. -/
@[simp] theorem altEven_succ (m : ℕ) : altEven (m + 1) = 2 ^ (2 * m + 1) + altEven m := rfl

/-- Upper bound `altEven m + 1 ≤ 2 ^ (2 * m)`. -/
theorem altEven_add_one_le (m : ℕ) : altEven m + 1 ≤ 2 ^ (2 * m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [altEven]
    have hpow : 2 ^ (2 * (m + 1)) = 2 ^ (2 * m + 1) + 2 ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]; omega
    have hpow2 : 2 ^ (2 * m) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Exact negative-test count of `funSearchLoop l (l + 2 ^ (2 * m + 1))` on
`p = l + altEven m + 1`: every run of zeroes triggers one negative test, giving `m + 1`. -/
private theorem negativeTests_funSearchLoop_altEven (m : ℕ) :
    ∀ l : ℕ,
      negativeTests (funSearchLoop l (l + 2 ^ (2 * m + 1)))
        (thresholdOracle (l + altEven m + 1)) = m + 1 := by
  induction m with
  | zero =>
    intro l
    simp only [altEven, mul_zero, zero_add, pow_one, add_zero]
    have hlt : l + 1 < l + 2 := by omega
    obtain ⟨hneg_s, _⟩ := funSearchLoop_step l (l + 2) hlt (thresholdOracle (l + 1))
    obtain ⟨hl', hr', _, hneg_g⟩ :=
      gallopUpAux_exact (base := l) (hi := l + 2) (p := l + 1) (by omega) (by omega)
    have hclog : Nat.clog 2 (l + 1 - l) = 0 := by
      rw [show l + 1 - l = 1 by omega, Nat.clog_one_right]
    rw [hclog] at hl' hr' hneg_g
    simp only [↓reduceIte, pow_zero] at hl' hr' hneg_g
    have hr'_eq :
        ((gallopUpAux l (l + 2) 0 1 (by omega)).eval (thresholdOracle (l + 1))).2 = l + 1 := by
      rw [hr']; omega
    have hneg_g_eq :
        negativeTests (gallopUpAux l (l + 2) 0 1 (by omega)) (thresholdOracle (l + 1)) = 1 := by
      simp only [hneg_g, hlt, ↓reduceIte]
    rw [hneg_s, hneg_g_eq, hl', hr'_eq, funSearchLoop, dite_eq_right (by omega),
      negativeTests_pure]
  | succ m ih =>
    intro l
    have hbound := altEven_add_one_le m
    have h2m1_pos : 1 ≤ 2 ^ (2 * m + 1) := Nat.one_le_pow _ 2 (by decide)
    have h2m2 : 2 ^ (2 * m + 2) = 2 * 2 ^ (2 * m + 1) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ, mul_comm]
    have h2m3 : 2 ^ (2 * (m + 1) + 1) = 2 * 2 ^ (2 * m + 2) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, pow_succ, mul_comm]
    have hlt : l + 1 < l + 2 ^ (2 * (m + 1) + 1) := by omega
    have hbp : l < l + altEven (m + 1) + 1 := by omega
    have hph : l + altEven (m + 1) + 1 ≤ l + 2 ^ (2 * (m + 1) + 1) := by
      simp only [altEven]
      have : 2 ^ (2 * m) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨hneg_s, _⟩ :=
      funSearchLoop_step l (l + 2 ^ (2 * (m + 1) + 1)) hlt
        (thresholdOracle (l + altEven (m + 1) + 1))
    obtain ⟨hl', hr', _, hneg_g⟩ := gallopUpAux_exact hbp hph
    have hclog : Nat.clog 2 (l + altEven (m + 1) + 1 - l) = 2 * m + 2 := by
      rw [show l + altEven (m + 1) + 1 - l = 2 ^ (2 * m + 1) + altEven m + 1 by
        simp [altEven]; omega]
      have h2m_le : 2 ^ (2 * m) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      apply le_antisymm
      · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]; omega
      · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]; omega
    rw [hclog] at hl' hr' hneg_g
    have hne : 2 * m + 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, show 2 * m + 2 - 1 = 2 * m + 1 by omega] at hl'
    have hlt_r : l + 2 ^ (2 * m + 2) < l + 2 ^ (2 * (m + 1) + 1) := by omega
    have hr'_eq :
        ((gallopUpAux l (l + 2 ^ (2 * (m + 1) + 1)) 0 1 (by omega)).eval
          (thresholdOracle (l + altEven (m + 1) + 1))).2 =
          (l + 2 ^ (2 * m + 1)) + 2 ^ (2 * m + 1) := by
      rw [hr']; omega
    have hneg_g_eq :
        negativeTests (gallopUpAux l (l + 2 ^ (2 * (m + 1) + 1)) 0 1 (by omega))
          (thresholdOracle (l + altEven (m + 1) + 1)) = 1 := by
      simp only [hneg_g, hlt_r, ↓reduceIte]
    have hp_eq : l + altEven (m + 1) + 1 = (l + 2 ^ (2 * m + 1)) + altEven m + 1 := by
      simp only [altEven]; omega
    rw [hneg_s, hneg_g_eq, hl', hr'_eq, hp_eq, ih (l + 2 ^ (2 * m + 1))]
    omega

/-- On alternating-bit threshold `p = lo + altEven (m + 1) + 1` (with `lo + 2 ^ (2 * m + 2) < hi`),
bounded `funSearchQ` makes exactly `m + 2 = Ω(log₂(p - lo))` negative tests! -/
theorem negativeTests_funSearchQ_altEven {lo hi m : ℕ} (hhi : lo + 2 ^ (2 * m + 2) < hi) :
    negativeTests (funSearchQ lo hi) (thresholdOracle (lo + altEven (m + 1) + 1)) = m + 2 := by
  have hbound := altEven_add_one_le m
  have h2m_le : 2 ^ (2 * m) ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2m2 : 2 ^ (2 * m + 2) = 2 * 2 ^ (2 * m + 1) := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ, mul_comm]
  have hlt : lo < hi := by omega
  have hbp : lo < lo + altEven (m + 1) + 1 := by omega
  have hph : lo + altEven (m + 1) + 1 ≤ hi := by simp only [altEven]; omega
  obtain ⟨hl', hr', _, hneg_g⟩ := gallopUpAux_exact hbp hph
  have hclog : Nat.clog 2 (lo + altEven (m + 1) + 1 - lo) = 2 * m + 2 := by
    rw [show lo + altEven (m + 1) + 1 - lo = 2 ^ (2 * m + 1) + altEven m + 1 by
      simp [altEven]; omega]
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]; omega
    · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]; omega
  rw [hclog] at hl' hr' hneg_g
  have hne : 2 * m + 2 ≠ 0 := by omega
  simp only [hne, ↓reduceIte, show 2 * m + 2 - 1 = 2 * m + 1 by omega] at hl'
  have hr'_eq :
      ((gallopUpAux lo hi 0 1 (by omega)).eval
        (thresholdOracle (lo + altEven (m + 1) + 1))).2 =
        (lo + 2 ^ (2 * m + 1)) + 2 ^ (2 * m + 1) := by
    rw [hr']; omega
  have hneg_g_eq :
      negativeTests (gallopUpAux lo hi 0 1 (by omega))
        (thresholdOracle (lo + altEven (m + 1) + 1)) = 1 := by
    simp only [hneg_g, hhi, ↓reduceIte]
  have hp_eq : lo + altEven (m + 1) + 1 = (lo + 2 ^ (2 * m + 1)) + altEven m + 1 := by
    simp only [altEven]; omega
  unfold funSearchQ
  simp only [hlt, ↓reduceIte, negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask,
    thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte, zero_add]
  rw [hneg_g_eq, hl', hr'_eq, hp_eq, negativeTests_funSearchLoop_altEven m (lo + 2 ^ (2 * m + 1))]
  omega

/-! ### Unbounded-Inner-Gallop Variant of `Fun Search` -/

/-- Unbounded upward gallop inside `[base, r]` (allowing `base + step = r` to be re-probed when
`r < hi`). Used to verify that the refutation of `main.tex:713-723` does not depend on whether
inner gallops skip re-testing the known endpoint `r`. -/
def gallopUpInclAux (base r prev step : ℕ) (hstep : 0 < step) : FreeM ProbeQuery (ℕ × ℕ) :=
  if _ : base + step ≤ r then do
    let b ← ProbeQuery.ask (base + step)
    if b then
      gallopUpInclAux base r step (2 * step) (by omega)
    else
      pure (base + prev, base + step)
  else
    pure (base + prev, r)
termination_by r + 1 - (base + step)
decreasing_by omega

/-- On any threshold `p` with `base + prev < p ≤ r` and `prev ≤ step`, `gallopUpInclAux` stops at
or before `r` and preserves the bracket `base + prev ≤ l' < p ≤ r' ≤ r`. -/
private theorem eval_gallopUpInclAux_bounds {base r prev step p : ℕ} (hstep : 0 < step)
    (hpst : prev ≤ step) (hprev : base + prev < p) (hpr : p ≤ r) :
    let res := (gallopUpInclAux base r prev step hstep).eval (thresholdOracle p)
    base + prev ≤ res.1 ∧ res.1 < p ∧ p ≤ res.2 ∧ res.2 ≤ r := by
  fun_induction gallopUpInclAux base r prev step hstep with
  | case1 prev step hstep hle ih =>
    simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : base + step < p
    · simp only [(thresholdPred_eq_true_iff p (base + step)).mpr hltp, ↓reduceIte]
      have hres := ih (by omega) hltp
      refine ⟨by omega, hres.2.1, hres.2.2.1, hres.2.2.2⟩
    · simp only [(thresholdPred_eq_false_iff p (base + step)).mpr (by omega), Bool.false_eq_true,
        ↓reduceIte, eval_pure]
      omega
  | case2 =>
    simp only [eval_pure]; omega

/-- If `base + 1 < r` and `step = 1` (or `0 < prev`), `gallopUpInclAux` strictly shrinks
`r' - l' < r - base` on every `thresholdOracle p`. -/
private theorem gallopUpInclAux_shrink_threshold {base r prev step p : ℕ} (hstep : 0 < step)
    (hlt : base + 1 < r) (hcond : step = 1 ∨ 0 < prev) :
    let res := (gallopUpInclAux base r prev step hstep).eval (thresholdOracle p)
    res.2 - res.1 < r - base := by
  fun_induction gallopUpInclAux base r prev step hstep with
  | case1 prev step hstep hle ih =>
    simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : base + step < p
    · simp only [(thresholdPred_eq_true_iff p (base + step)).mpr hltp, ↓reduceIte]
      exact ih (Or.inr hstep)
    · simp only [(thresholdPred_eq_false_iff p (base + step)).mpr (by omega), Bool.false_eq_true,
        ↓reduceIte, eval_pure]
      rcases hcond with rfl | hpos
      · omega
      · omega
  | case2 prev step hstep hgt =>
    simp only [eval_pure]
    rcases hcond with rfl | hpos
    · omega
    · omega

/-- Exact behavior of `gallopUpInclAux` when `base + 2 ^ m ≤ r`: makes `m` positive tests and
`1` negative test (even when `base + 2 ^ m = r`). -/
private theorem gallopUpInclAux_pow_spec (base r : ℕ) :
    ∀ (m j prev p : ℕ),
      base + prev < p → p ≤ r → base + 2 ^ (j + m) ≤ r →
      (∀ t, t < m → base + 2 ^ (j + t) < p) →
      p ≤ base + 2 ^ (j + m) →
      let prog := gallopUpInclAux base r prev (2 ^ j) (Nat.two_pow_pos j)
      let res := prog.eval (thresholdOracle p)
      res.1 = (if m = 0 then base + prev else base + 2 ^ (j + m - 1)) ∧
      res.2 = base + 2 ^ (j + m) ∧
      positiveTests prog (thresholdOracle p) = m ∧
      negativeTests prog (thresholdOracle p) = 1 := by
  intro m
  induction m with
  | zero =>
    intro j prev p hprev hpr hle_r _ hle
    simp only [add_zero] at hle_r hle ⊢
    rw [gallopUpInclAux, dite_eq_left hle_r]
    simp only [eval_bind, positiveTests_bind, negativeTests_bind, ProbeQuery.eval_ask,
      positiveTests_ask, negativeTests_ask, thresholdOracle_probe,
      (thresholdPred_eq_false_iff p (base + 2 ^ j)).mpr hle, Bool.false_eq_true, ↓reduceIte,
      eval_pure, positiveTests_pure, negativeTests_pure, add_zero]
    exact ⟨trivial, trivial, trivial, trivial⟩
  | succ m ih =>
    intro j prev p hprev hpr hle_r hlt_all hle
    have h0 : base + 2 ^ j < p := by simpa using hlt_all 0 (Nat.zero_lt_succ m)
    have hle_r0 : base + 2 ^ j ≤ r := le_trans (le_of_lt h0) hpr
    rw [gallopUpInclAux, dite_eq_left hle_r0]
    simp only [eval_bind, positiveTests_bind, negativeTests_bind, ProbeQuery.eval_ask,
      positiveTests_ask, negativeTests_ask, thresholdOracle_probe,
      (thresholdPred_eq_true_iff p (base + 2 ^ j)).mpr h0, ↓reduceIte, zero_add]
    have h2pow : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
    have hcast : gallopUpInclAux base r (2 ^ j) (2 * 2 ^ j) (by positivity) =
        gallopUpInclAux base r (2 ^ j) (2 ^ (j + 1)) (Nat.two_pow_pos (j + 1)) := by
      congr 1
    rw [hcast]
    have hlt_all' : ∀ t, t < m → base + 2 ^ (j + 1 + t) < p := by
      intro t ht
      have := hlt_all (t + 1) (by omega)
      rwa [show j + (t + 1) = j + 1 + t by omega] at this
    have hle' : p ≤ base + 2 ^ (j + 1 + m) := by
      rwa [show j + 1 + m = j + (m + 1) by omega]
    have hle_r' : base + 2 ^ (j + 1 + m) ≤ r := by
      rwa [show j + 1 + m = j + (m + 1) by omega]
    obtain ⟨h1, h2, hpos, hneg⟩ := ih (j + 1) (2 ^ j) p h0 hpr hle_r' hlt_all' hle'
    have hj : j + 1 + m = j + (m + 1) := by omega
    rw [hj] at h2
    refine ⟨?_, h2, by omega, hneg⟩
    rw [h1]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      congr 2
      omega

/-- Inner loop of unbounded `Fun Search` (re-probing `r` when `l + 2 ^ j = r`). -/
def funSearchUnboundedLoop (l r : ℕ) : FreeM ProbeQuery ℕ :=
  if _ : l + 1 < r then do
    let lr ← gallopUpInclAux l r 0 1 (by omega)
    if _ : lr.2 - lr.1 < r - l then
      funSearchUnboundedLoop lr.1 lr.2
    else
      pure lr.2
  else
    pure r
termination_by r - l
decreasing_by omega

/-- Unbounded-inner-gallop variant of `Fun Search` (Algorithm 1, `main.tex:698-709`). -/
def funSearchUnboundedQ (lo hi : ℕ) : FreeM ProbeQuery ℕ :=
  if lo < hi then do
    let b ← ProbeQuery.ask lo
    if b then do
      let lr ← gallopUpAux lo hi 0 1 (by omega)
      funSearchUnboundedLoop lr.1 lr.2
    else
      pure lo
  else
    pure lo

/-- `funSearchUnboundedLoop l r` returns `p` whenever `l < p ≤ r`. -/
theorem eval_funSearchUnboundedLoop {l r p : ℕ} (hlp : l < p) (hpr : p ≤ r) :
    (funSearchUnboundedLoop l r).eval (thresholdOracle p) = p := by
  fun_induction funSearchUnboundedLoop l r with
  | case1 l r hlt ih =>
    simp only [eval_bind]
    set lr := (gallopUpInclAux l r 0 1 (by omega)).eval (thresholdOracle p)
    have hsh : lr.2 - lr.1 < r - l :=
      gallopUpInclAux_shrink_threshold (by omega) hlt (Or.inl rfl)
    have hspec := eval_gallopUpInclAux_bounds (base := l) (r := r) (prev := 0) (step := 1)
      (p := p) (by omega) (by omega) (by omega) hpr
    simp only [hsh, ↓reduceDIte]
    exact ih lr hsh hspec.2.1 hspec.2.2.1
  | case2 l r hle =>
    simp only [eval_pure]; omega

/-- `funSearchUnboundedQ lo hi` is a correct CAT algorithm on `[lo, hi)`. -/
theorem isCorrectCAT_funSearchUnboundedQ (lo hi : ℕ) :
    IsCorrectCAT (funSearchUnboundedQ lo hi) lo hi := by
  rw [isCorrectCAT_iff]
  intro p hlp hph
  unfold funSearchUnboundedQ
  split_ifs with hlt
  · simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : lo < p
    · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte, eval_bind]
      have hspec := eval_gallopUpAux_bounds (base := lo) (hi := hi) (prev := 0) (step := 1)
        (p := p) (by omega) (by omega) (by omega) hph
      exact eval_funSearchUnboundedLoop hspec.2.1 hspec.2.2.1
    · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
        eval_pure]
      omega
  · simp only [eval_pure]; omega

/-- Exact counts for `funSearchUnboundedLoop l (l + 2 ^ m)` at `p = l + 2 ^ m`:
makes `m` negative tests and `m * (m + 1) / 2` positive tests. -/
private theorem funSearchUnboundedLoop_two_pow_right (m : ℕ) :
    ∀ l : ℕ,
      negativeTests (funSearchUnboundedLoop l (l + 2 ^ m)) (thresholdOracle (l + 2 ^ m)) = m ∧
      positiveTests (funSearchUnboundedLoop l (l + 2 ^ m)) (thresholdOracle (l + 2 ^ m)) =
        m * (m + 1) / 2 := by
  induction m with
  | zero =>
    intro l
    rw [pow_zero, funSearchUnboundedLoop, dite_eq_right (by omega)]
    exact ⟨negativeTests_pure _ _, positiveTests_pure _ _⟩
  | succ m ih =>
    intro l
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hlt : l + 1 < l + 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hsh := gallopUpInclAux_shrink_threshold (base := l) (r := l + 2 ^ (m + 1)) (prev := 0)
      (step := 1) (p := l + 2 ^ (m + 1)) (by omega) hlt (Or.inl rfl)
    have hlt_all : ∀ t, t < m + 1 → l + 2 ^ (0 + t) < l + 2 ^ (m + 1) := by
      intro t ht
      simp only [zero_add]
      have : 2 ^ t < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide) ht
      omega
    obtain ⟨hl', hr', hpos_g, hneg_g⟩ :=
      gallopUpInclAux_pow_spec l (l + 2 ^ (m + 1)) (m + 1) 0 0 (l + 2 ^ (m + 1))
        (by omega) le_rfl (by simp) hlt_all (by simp)
    simp only [zero_add, pow_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hl' hr' hpos_g hneg_g
    have heq_r : l + 2 ^ (m + 1) = (l + 2 ^ m) + 2 ^ m := by rw [pow_succ]; omega
    obtain ⟨hneg_ih, hpos_ih⟩ := ih (l + 2 ^ m)
    constructor
    · rw [funSearchUnboundedLoop, dite_eq_left hlt, negativeTests_bind]
      simp only [hsh, ↓reduceDIte]
      rw [hneg_g, hl', hr', heq_r, hneg_ih]
      omega
    · rw [funSearchUnboundedLoop, dite_eq_left hlt, positiveTests_bind]
      simp only [hsh, ↓reduceDIte]
      rw [hpos_g, hl', hr', heq_r, hpos_ih]
      have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
      obtain ⟨q, hq⟩ := heven
      have hq2 : (m + 1) * (m + 2) = 2 * (m + 1 + q) := by
        have : (m + 1) * (m + 2) = 2 * (m + 1) + m * (m + 1) := by ring
        omega
      rw [hq, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]

/-- Exact frustration of unbounded `funSearchUnboundedQ` at `p = lo + 2 ^ k` (`k ≥ 1`,
`lo + 2 ^ k < hi`): `⟨k, 1 + k + k * (k + 1) / 2⟩`. -/
theorem frustration_funSearchUnboundedQ_two_pow {lo hi k : ℕ} (hk : 1 ≤ k)
    (hhi : lo + 2 ^ k < hi) :
    frustration (funSearchUnboundedQ lo hi) (thresholdOracle (lo + 2 ^ k)) =
      ⟨k, 1 + k + k * (k + 1) / 2⟩ := by
  have hpow : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hlt : lo < hi := by omega
  have hbp : lo < lo + 2 ^ k := by omega
  have hph : lo + 2 ^ k ≤ hi := by omega
  obtain ⟨hl', hr', hpos_g, hneg_g⟩ := gallopUpAux_exact hbp hph
  have hclog : Nat.clog 2 (lo + 2 ^ k - lo) = k := by
    rw [Nat.add_sub_cancel_left, Nat.clog_pow 2 k (by decide)]
  rw [hclog] at hl' hr' hpos_g hneg_g
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte] at hl'
  have hr'_eq :
      ((gallopUpAux lo hi 0 1 (by omega)).eval (thresholdOracle (lo + 2 ^ k))).2 = lo + 2 ^ k := by
    rw [hr']; omega
  have hneg_g_eq :
      negativeTests (gallopUpAux lo hi 0 1 (by omega)) (thresholdOracle (lo + 2 ^ k)) = 1 := by
    simp only [hneg_g, hhi, ↓reduceIte]
  have heq_r : lo + 2 ^ k = (lo + 2 ^ (k - 1)) + 2 ^ (k - 1) := by
    have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
    omega
  obtain ⟨hneg_loop, hpos_loop⟩ := funSearchUnboundedLoop_two_pow_right (k - 1) (lo + 2 ^ (k - 1))
  have hneg_eq : negativeTests (funSearchUnboundedQ lo hi) (thresholdOracle (lo + 2 ^ k)) = k := by
    unfold funSearchUnboundedQ
    simp only [hlt, ↓reduceIte, negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte, zero_add]
    rw [hneg_g_eq, hl', hr'_eq, heq_r, hneg_loop]
    omega
  have hpos_eq :
      positiveTests (funSearchUnboundedQ lo hi) (thresholdOracle (lo + 2 ^ k)) =
        1 + k * (k + 1) / 2 := by
    unfold funSearchUnboundedQ
    simp only [hlt, ↓reduceIte, positiveTests_bind, positiveTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte]
    rw [hpos_g, hl', hr'_eq, heq_r, hpos_loop]
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    rw [hk1]
    have heven : 2 ∣ (k - 1) * k := by
      have := Nat.even_mul_succ_self (k - 1) |>.two_dvd
      rwa [hk1] at this
    obtain ⟨q, hq⟩ := heven
    have hq2 : k * (k + 1) = 2 * (k + q) := by
      have : k * (k + 1) = 2 * k + (k - 1) * k := by
        cases k with
        | zero => omega
        | succ m => simp; ring
      omega
    rw [hq, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
  have hsum :=
    positiveTests_add_negativeTests (funSearchUnboundedQ lo hi) (thresholdOracle (lo + 2 ^ k))
  ext
  · rw [frustration_negative, hneg_eq]
  · rw [frustration_total]; dsimp; omega

/-! ### Case-2 Refutations of Property (`main.tex:713-723`) -/

/-- Refutation of the total-test formula `1 + 2 log₂ p` in Property (`main.tex:713-723`) for
bounded `Fun Search`: at `n = 33, p = 32`, `funSearchQ` takes `17` total tests while
`1 + 2 * ⌈log₂ 32⌉ = 11`. -/
theorem refute_funSearch_property_total :
    ∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      1 + 2 * Nat.clog 2 p < totalTests (funSearchQ 0 n) (thresholdOracle p) := by
  refine ⟨33, 32, by omega, by omega, ?_⟩
  have hfr := frustration_funSearchQ_two_pow (lo := 0) (hi := 33) (k := 5) (by omega) (by decide)
  have htot : totalTests (funSearchQ 0 33) (thresholdOracle 32) = 17 := by
    have := congrArg Frustration.total hfr
    simpa [frustration_total] using this
  have hclog : Nat.clog 2 32 = 5 := by
    simpa using Nat.clog_pow 2 5 (by decide)
  rw [htot, hclog]
  omega

/-- Stronger asymptotic refutation of Property (`main.tex:713-723`): total tests of `funSearchQ`
are not even `O(log₂ p)`, since they grow quadratically as `Θ((log₂ p)²)`. -/
theorem refute_funSearch_total_not_O_log :
    ∀ C : ℕ, ∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      C * (Nat.clog 2 p + 1) < totalTests (funSearchQ 0 n) (thresholdOracle p) := by
  intro C
  set k := 2 * C + 4
  refine ⟨2 ^ k + 1, 2 ^ k, Nat.one_le_pow k 2 (by decide), by omega, ?_⟩
  have hfr := frustration_funSearchQ_two_pow (lo := 0) (hi := 2 ^ k + 1) (k := k)
    (by omega) (by omega)
  have htot : totalTests (funSearchQ 0 (2 ^ k + 1)) (thresholdOracle (2 ^ k)) =
      2 + k * (k + 1) / 2 := by
    have := congrArg Frustration.total hfr
    simpa [frustration_total] using this
  have hclog : Nat.clog 2 (2 ^ k) = k := Nat.clog_pow 2 k (by decide)
  rw [htot, hclog]
  have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  obtain ⟨q, hq⟩ := heven
  have hmul : 2 * (C * (k + 1)) < k * (k + 1) := by
    have hk_gt : 2 * C < k := by omega
    have h1 : 0 < k + 1 := by omega
    nlinarith
  rw [hq, Nat.mul_div_cancel_left _ (by decide)]
  omega

/-- Refutation of the total-test formula `1 + 2 log₂ p` in Property (`main.tex:713-723`) for
unbounded-inner-gallop `Fun Search`: at `n = 17, p = 16`, `funSearchUnboundedQ` takes `15` total
tests while `1 + 2 * ⌈log₂ 16⌉ = 9`. -/
theorem refute_funSearchUnbounded_property_total :
    ∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      1 + 2 * Nat.clog 2 p < totalTests (funSearchUnboundedQ 0 n) (thresholdOracle p) := by
  refine ⟨17, 16, by omega, by omega, ?_⟩
  have hfr := frustration_funSearchUnboundedQ_two_pow (lo := 0) (hi := 17) (k := 4)
    (by omega) (by decide)
  have htot : totalTests (funSearchUnboundedQ 0 17) (thresholdOracle 16) = 15 := by
    have := congrArg Frustration.total hfr
    simpa [frustration_total] using this
  have hclog : Nat.clog 2 16 = 4 := by
    simpa using Nat.clog_pow 2 4 (by decide)
  rw [htot, hclog]
  omega

/-- Refutation of the negative-test claim `negative = binaryOnes` in Property (`main.tex:713-723`)
for bounded `Fun Search`, under both 0-based (`p`) and 1-based (`p - 1`) threshold conventions:
at `n = 10, p = 3`, `funSearchQ` makes `2` negative tests while `binaryOnes 2 = 1`; and at
`n = 9, p = 7`, `funSearchQ` makes `2` negative tests while `binaryOnes 7 = 3`. -/
theorem refute_funSearch_negative_eq_ones :
    (∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      negativeTests (funSearchQ 0 n) (thresholdOracle p) ≠ binaryOnes (p - 1)) ∧
    (∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      negativeTests (funSearchQ 0 n) (thresholdOracle p) ≠ binaryOnes p) := by
  constructor
  · refine ⟨10, 3, by omega, by omega, ?_⟩
    have hfr := frustration_funSearchQ_two_pow_add_one (lo := 0) (hi := 10) (k := 1)
      (by omega) (by decide)
    have hneg : negativeTests (funSearchQ 0 10) (thresholdOracle 3) = 2 := by
      have := congrArg Frustration.negative hfr
      simpa [frustration_negative] using this
    rw [hneg]
    have h1 : binaryOnes (3 - 1) = 1 := by decide
    omega
  · refine ⟨9, 7, by omega, by omega, ?_⟩
    -- Step 1: initial gallop on [0, 9) for p = 7 gives (4, 8) with 1 negative test.
    obtain ⟨hl1, hr1, _, hneg1⟩ :=
      gallopUpAux_exact (base := 0) (hi := 9) (p := 7) (by omega) (by omega)
    have hc1 : Nat.clog 2 (7 - 0) = 3 := by decide
    rw [hc1] at hl1 hr1 hneg1
    norm_num at hl1 hr1 hneg1
    -- Step 2: gallop on [4, 8) for p = 7 gives (6, 8) with 0 negative tests.
    obtain ⟨hstep1, _⟩ := funSearchLoop_step 4 8 (by omega) (thresholdOracle 7)
    obtain ⟨hl2, hr2, _, hneg2⟩ :=
      gallopUpAux_exact (base := 4) (hi := 8) (p := 7) (by omega) (by omega)
    have hc2 : Nat.clog 2 (7 - 4) = 2 := by decide
    rw [hc2] at hl2 hr2 hneg2
    norm_num at hl2 hr2 hneg2
    -- Step 3: gallop on [6, 8) for p = 7 gives (6, 7) with 1 negative test.
    obtain ⟨hstep2, _⟩ := funSearchLoop_step 6 8 (by omega) (thresholdOracle 7)
    obtain ⟨hl3, hr3, _, hneg3⟩ :=
      gallopUpAux_exact (base := 6) (hi := 8) (p := 7) (by omega) (by omega)
    have hc3 : Nat.clog 2 (7 - 6) = 0 := by decide
    rw [hc3] at hl3 hr3 hneg3
    norm_num at hl3 hr3 hneg3
    have hend : negativeTests (funSearchLoop 6 7) (thresholdOracle 7) = 0 := by
      rw [funSearchLoop, dite_eq_right (by omega)]
      exact negativeTests_pure _ _
    have hneg_total : negativeTests (funSearchQ 0 9) (thresholdOracle 7) = 2 := by
      unfold funSearchQ
      simp only [show (0 : ℕ) < 9 by omega, ↓reduceIte, negativeTests_bind, negativeTests_ask,
        ProbeQuery.eval_ask, thresholdOracle_probe,
        (thresholdPred_eq_true_iff 7 0).mpr (by omega), zero_add]
      rw [hneg1, hl1, hr1, hstep1, hneg2, hl2, hr2, hstep2, hneg3, hl3, hr3, hend]
    have hones : binaryOnes 7 = 3 := by decide
    omega

/-- Refutation of the negative-test claim `negative = binaryOnes` for unbounded `Fun Search`,
under both `p` (`n = 17, p = 16`) and `p - 1` (`n = 10, p = 3`) threshold conventions. -/
theorem refute_funSearchUnbounded_negative_eq_ones :
    (∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      negativeTests (funSearchUnboundedQ 0 n) (thresholdOracle p) ≠ binaryOnes (p - 1)) ∧
    (∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      negativeTests (funSearchUnboundedQ 0 n) (thresholdOracle p) ≠ binaryOnes p) := by
  constructor
  · refine ⟨10, 3, by omega, by omega, ?_⟩
    obtain ⟨hl1, hr1, _, hneg1⟩ :=
      gallopUpAux_exact (base := 0) (hi := 10) (p := 3) (by omega) (by omega)
    have hc1 : Nat.clog 2 (3 - 0) = 2 := by decide
    rw [hc1] at hl1 hr1 hneg1
    norm_num at hl1 hr1 hneg1
    have hsh := gallopUpInclAux_shrink_threshold (base := 2) (r := 4) (prev := 0) (step := 1)
      (p := 3) (by omega) (by omega) (Or.inl rfl)
    obtain ⟨hl2, hr2, _, hneg2⟩ :=
      gallopUpInclAux_pow_spec 2 4 0 0 0 3 (by omega) (by omega) (by norm_num)
        (fun _ ht ↦ by omega) (by norm_num)
    norm_num at hl2 hr2 hneg2
    have hend : negativeTests (funSearchUnboundedLoop 2 3) (thresholdOracle 3) = 0 := by
      rw [funSearchUnboundedLoop, dite_eq_right (by omega)]
      exact negativeTests_pure _ _
    have hneg_total : negativeTests (funSearchUnboundedQ 0 10) (thresholdOracle 3) = 2 := by
      unfold funSearchUnboundedQ
      simp only [show (0 : ℕ) < 10 by omega, ↓reduceIte, negativeTests_bind, negativeTests_ask,
        ProbeQuery.eval_ask, thresholdOracle_probe,
        (thresholdPred_eq_true_iff 3 0).mpr (by omega), zero_add]
      rw [hneg1, hl1, hr1, funSearchUnboundedLoop, dite_eq_left (by omega), negativeTests_bind]
      simp only [hsh, ↓reduceDIte]
      rw [hneg2, hl2, hr2, hend]
    have hones : binaryOnes (3 - 1) = 1 := by decide
    omega
  · refine ⟨17, 16, by omega, by omega, ?_⟩
    have hfr := frustration_funSearchUnboundedQ_two_pow (lo := 0) (hi := 17) (k := 4)
      (by omega) (by decide)
    have hneg : negativeTests (funSearchUnboundedQ 0 17) (thresholdOracle 16) = 4 := by
      have := congrArg Frustration.negative hfr
      simpa [frustration_negative] using this
    have h1 : binaryOnes 16 = 1 := by
      simpa using binaryOnes_two_pow 4
    omega

/-- Refutation of the claimed comparison `(\ones, 1 + 2 log₂ p) ⊂ (log₂ n, 1 + log₂ n)` in
Property (`main.tex:720-721`): even algebraically, `1 + 2 * Nat.log 2 p` exceeds
`1 + Nat.log 2 n` when `p > √n` (e.g., `n = 32, p = 16`), and the actual `funSearchQ` makes
strictly more total tests (`12`) than `binarySearchQ` (`≤ 6`). -/
theorem refute_funSearch_claimed_dominates_binary :
    ∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      1 + Nat.log 2 n < 1 + 2 * Nat.log 2 p ∧
      totalTests (binarySearchQ 0 n) (thresholdOracle p) <
        totalTests (funSearchQ 0 n) (thresholdOracle p) := by
  refine ⟨32, 16, by omega, by omega, ?_, ?_⟩
  · decide
  · have hbin : totalTests (binarySearchQ 0 32) (thresholdOracle 16) ≤ 1 + Nat.clog 2 (32 - 0) :=
      totalTests_binarySearchQ_le (by omega)
    have hclog32 : Nat.clog 2 32 = 5 := by simpa using Nat.clog_pow 2 5 (by decide)
    have hfr := frustration_funSearchQ_two_pow (lo := 0) (hi := 32) (k := 4)
      (by omega) (by decide)
    have hfun : totalTests (funSearchQ 0 32) (thresholdOracle 16) = 12 := by
      have := congrArg Frustration.total hfr
      simpa [frustration_total] using this
    rw [Nat.sub_zero, hclog32] at hbin
    omega

end Papers.arxiv_2403_06547
