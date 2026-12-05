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
# Frustrating Search (`arXiv:2403.06547`, Section 3.2, Algorithm 2 & Property `main.tex:746-754`)

Formalization of Algorithm 2 (`Frustrating Search`, `main.tex:732-743`), its correctness, its
exact query complexity on structured threshold families, and formal refutations (Case 2) of the
Property at `main.tex:746-754`.

As with `Fun Search`, we formalize both:
* `frustratingSearchQ`: bounded downward gallops (never re-probing the already-known lower endpoint
  `l` or querying outside `[lo, hi)`).
* `frustratingSearchUnboundedQ`: unbounded downward gallops (allowing `base - 2 ^ j = l` to be
  re-probed).

## Main results

* `isCorrectCAT_frustratingSearchQ`, `isCorrectCAT_frustratingSearchUnboundedQ`: both variants are
  correct CAT algorithms on `[lo, hi)`.
* `frustration_frustratingSearchQ_two_pow_add_one`,
  `frustration_frustratingSearchUnboundedQ_two_pow_add_one`:
  at threshold `p = lo + 2 ^ k + 1` (`k ≥ 1`, `lo + 2 ^ (k + 1) < hi`),
  - bounded `frustratingSearchQ` has exact frustration
    `⟨1 + k * (k + 1) / 2, k + 3 + k * (k + 1) / 2⟩`;
  - unbounded `frustratingSearchUnboundedQ` has exact frustration
    `⟨1 + k * (k + 1) / 2, 2 * k + 3 + k * (k + 1) / 2⟩`.
  Thus BOTH negative tests and total tests grow as `Θ((log₂ p)²)`, rather than
  `(zeroes, 1 + 2 log₂ p)`.
* `frustration_frustratingSearchQ_two_pow`: at `p = lo + 2 ^ k` (`k ≥ 2`, `lo + 2 ^ k < hi`),
  `frustratingSearchQ` has exact frustration `⟨1, k + 3⟩` (best case for negative tests).
* `refute_frustratingSearch_negative_eq_zeroes`, `refute_frustratingSearch_negative_not_O_log`,
  `refute_frustratingSearch_property_total`, `refute_frustratingSearchUnbounded_property`,
  `refute_frustratingSearch_claimed_dominates_binary`:
  unconditional disproofs of the Property at `main.tex:746-754`.
-/

public section

namespace Papers.arxiv_2403_06547

open Cslib
open Cslib.FreeM
open Cslib.Query

/-! ### Bounded Downward Gallop and `Frustrating Search` (Algorithm 2, `main.tex:732-743`) -/

/-- Bounded downward gallop from an unknown upper endpoint `base` inside `(l, base]`: probes
`base - step, base - 2 * step, ...` while `l + step < base` until hitting a positive (`true`) test
or reaching `l`, returning `(l', r')` with `l'` known and `r'` unknown. -/
def gallopDownAux (l base prev step : ℕ) (hstep : 0 < step) : FreeM ProbeQuery (ℕ × ℕ) :=
  if _ : l + step < base then do
    let b ← ProbeQuery.ask (base - step)
    if b then
      pure (base - step, base - prev)
    else
      gallopDownAux l base step (2 * step) (by omega)
  else
    pure (l, base - prev)
termination_by base - (l + step)
decreasing_by omega

/-- Any continuation `f (l', r')` querying inside `[l, base)` whenever `l ≤ l'` and `r' ≤ base`
composes with `gallopDownAux l base prev step` inside `[l, base)`. -/
theorem queriesWithin_gallopDownAux_bind {α : Type} (l base prev step : ℕ) (hstep : 0 < step)
    (f : ℕ × ℕ → FreeM ProbeQuery α)
    (hf : ∀ l' r', l ≤ l' → r' ≤ base → QueriesWithin l base (f (l', r'))) :
    QueriesWithin l base (gallopDownAux l base prev step hstep >>= f) := by
  fun_induction gallopDownAux l base prev step hstep with
  | case1 prev step hstep hlt ih =>
    rw [bind_assoc]
    apply queriesWithin_bind (queriesWithin_ask (by omega) (by omega))
    intro b
    cases b
    · exact ih
    · simpa using hf (base - step) (base - prev) (by omega) (by omega)
  | case2 prev step hstep hle =>
    simpa using hf l (base - prev) le_rfl (by omega)

/-- For every oracle, if `l + 1 < base` and `step = 1` (or `0 < prev`), `gallopDownAux` strictly
shrinks the interval width `r' - l' < base - l`. -/
theorem gallopDownAux_shrink_any (l base prev step : ℕ) (hstep : 0 < step)
    (oracle : {ι : Type} → ProbeQuery ι → ι) (h1 : l + 1 < base)
    (hcond : step = 1 ∨ 0 < prev) :
    let res := (gallopDownAux l base prev step hstep).eval oracle
    res.2 - res.1 < base - l := by
  fun_induction gallopDownAux l base prev step hstep with
  | case1 prev step hstep hlt ih =>
    simp only [eval_bind, ProbeQuery.eval_ask]
    by_cases hb : oracle (.probe (base - step)) = true
    · simp only [hb, ↓reduceIte, eval_pure]
      omega
    · rw [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      exact ih (Or.inr hstep)
  | case2 prev step hstep hle =>
    simp only [eval_pure]
    rcases hcond with rfl | hpos
    · omega
    · omega

/-- Bracket invariant of `gallopDownAux`: if `l < p ≤ base - prev`, the returned pair `(l', r')`
satisfies `l ≤ l' < p ≤ r' ≤ base`. -/
theorem eval_gallopDownAux_bounds {l base prev step p : ℕ} (hstep : 0 < step)
    (hlp : l < p) (hpb : p ≤ base - prev) :
    let res := (gallopDownAux l base prev step hstep).eval (thresholdOracle p)
    l ≤ res.1 ∧ res.1 < p ∧ p ≤ res.2 ∧ res.2 ≤ base := by
  fun_induction gallopDownAux l base prev step hstep with
  | case1 prev step hstep hlt ih =>
    simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : base - step < p
    · simp only [(thresholdPred_eq_true_iff p (base - step)).mpr hltp, ↓reduceIte, eval_pure]
      omega
    · simp only [(thresholdPred_eq_false_iff p (base - step)).mpr (by omega), Bool.false_eq_true,
        ↓reduceIte]
      exact ih (by omega)
  | case2 prev step hstep hle =>
    simp only [eval_pure]
    omega

/-- Inner loop of `Frustrating Search` (Algorithm 2, `main.tex:737-741`): while `r - l > 1`,
gallop down from `r` inside `(l, r]` and replace `(l, r)` with `(l', r')`. -/
def frustratingSearchLoop (l r : ℕ) : FreeM ProbeQuery ℕ :=
  if _ : l + 1 < r then do
    let lr ← gallopDownAux l r 0 1 (by omega)
    if _ : lr.2 - lr.1 < r - l then
      frustratingSearchLoop lr.1 lr.2
    else
      pure lr.2
  else
    pure r
termination_by r - l
decreasing_by omega

/-- `Frustrating Search` (Algorithm 2, `main.tex:732-743`): tests `lo`, runs an initial upward
gallop from `lo`, and then iterates downward gallops from `r` via `frustratingSearchLoop`. -/
def frustratingSearchQ (lo hi : ℕ) : FreeM ProbeQuery ℕ :=
  if lo < hi then do
    let b ← ProbeQuery.ask lo
    if b then do
      let lr ← gallopUpAux lo hi 0 1 (by omega)
      frustratingSearchLoop lr.1 lr.2
    else
      pure lo
  else
    pure lo

/-- `frustratingSearchLoop l r` queries only inside `[l, r)`. -/
theorem queriesWithin_frustratingSearchLoop (l r : ℕ) :
    QueriesWithin l r (frustratingSearchLoop l r) := by
  fun_induction frustratingSearchLoop l r with
  | case1 l r hlt ih =>
    exact queriesWithin_gallopDownAux_bind l r 0 1 (by omega) _ fun l' r' hl' hr' ↦ by
      split_ifs with hsh
      · exact (ih (l', r') hsh).mono hl' hr'
      · exact queriesWithin_pure l r r'
  | case2 l r hle =>
    exact queriesWithin_pure l r r

/-- `frustratingSearchQ lo hi` queries only inside `[lo, hi)`. -/
theorem queriesWithin_frustratingSearchQ (lo hi : ℕ) :
    QueriesWithin lo hi (frustratingSearchQ lo hi) := by
  unfold frustratingSearchQ
  split_ifs with hlt
  · apply queriesWithin_bind (queriesWithin_ask le_rfl hlt)
    intro b
    cases b
    · exact queriesWithin_pure lo hi lo
    · exact queriesWithin_gallopUpAux_bind lo hi 0 1 (by omega)
        (fun lr ↦ frustratingSearchLoop lr.1 lr.2)
        (fun l' r' hl' hr' ↦ (queriesWithin_frustratingSearchLoop l' r').mono hl' hr')
  · exact queriesWithin_pure lo hi lo

/-- `frustratingSearchLoop l r` returns `p` whenever `l < p ≤ r`. -/
theorem eval_frustratingSearchLoop {l r p : ℕ} (hlp : l < p) (hpr : p ≤ r) :
    (frustratingSearchLoop l r).eval (thresholdOracle p) = p := by
  fun_induction frustratingSearchLoop l r with
  | case1 l r hlt ih =>
    simp only [eval_bind]
    set lr := (gallopDownAux l r 0 1 (by omega)).eval (thresholdOracle p)
    have hsh : lr.2 - lr.1 < r - l :=
      gallopDownAux_shrink_any l r 0 1 (by omega) (thresholdOracle p) hlt (Or.inl rfl)
    have hspec := eval_gallopDownAux_bounds (l := l) (base := r) (prev := 0) (step := 1) (p := p)
      (by omega) hlp (by omega)
    simp only [hsh, ↓reduceDIte]
    exact ih lr hsh hspec.2.1 hspec.2.2.1
  | case2 l r hle =>
    simp only [eval_pure]; omega

/-- `frustratingSearchQ lo hi` returns `p` for every `lo ≤ p ≤ hi`. -/
theorem eval_frustratingSearchQ {lo hi p : ℕ} (hlp : lo ≤ p) (hph : p ≤ hi) :
    (frustratingSearchQ lo hi).eval (thresholdOracle p) = p := by
  unfold frustratingSearchQ
  split_ifs with hlt
  · simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : lo < p
    · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte, eval_bind]
      have hspec := eval_gallopUpAux_bounds (base := lo) (hi := hi) (prev := 0) (step := 1)
        (p := p) (by omega) (by omega) (by omega) hph
      exact eval_frustratingSearchLoop hspec.2.1 hspec.2.2.1
    · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
        eval_pure]
      omega
  · simp only [eval_pure]; omega

/-- `frustratingSearchQ lo hi` is a correct CAT algorithm on `[lo, hi)`. -/
theorem isCorrectCAT_frustratingSearchQ (lo hi : ℕ) :
    IsCorrectCAT (frustratingSearchQ lo hi) lo hi :=
  (isCorrectCAT_iff _ _ _).mpr fun _ hlp hph ↦ eval_frustratingSearchQ hlp hph

/-! ### Exact Analysis of Bounded `Frustrating Search` on Key Threshold Families -/

/-- One-step unfolding of `frustratingSearchLoop` when `l + 1 < r`. -/
private theorem frustratingSearchLoop_step (l r : ℕ) (hlt : l + 1 < r)
    (oracle : {ι : Type} → ProbeQuery ι → ι) :
    let lr := (gallopDownAux l r 0 1 (by omega)).eval oracle
    negativeTests (frustratingSearchLoop l r) oracle =
      negativeTests (gallopDownAux l r 0 1 (by omega)) oracle +
        negativeTests (frustratingSearchLoop lr.1 lr.2) oracle ∧
    positiveTests (frustratingSearchLoop l r) oracle =
      positiveTests (gallopDownAux l r 0 1 (by omega)) oracle +
        positiveTests (frustratingSearchLoop lr.1 lr.2) oracle := by
  have hsh := gallopDownAux_shrink_any l r 0 1 (by omega) oracle hlt (Or.inl rfl)
  constructor
  · rw [frustratingSearchLoop, dite_eq_left hlt, negativeTests_bind]
    simp only [hsh, ↓reduceDIte]
  · rw [frustratingSearchLoop, dite_eq_left hlt, positiveTests_bind]
    simp only [hsh, ↓reduceDIte]

/-- Exact behavior of `gallopDownAux l (l + 2 ^ (j + m)) prev (2 ^ j)` at `p = l + 1`:
all `m` probes `l + 2 ^ (j + m) - 2 ^ (j + t)` (`0 ≤ t < m`) fail (`false`), producing `m`
negative tests, `0` positive tests, and returning `(l, l + 2 ^ (j + m - 1))` (when `m ≥ 1`). -/
private theorem gallopDownAux_left_worst (l : ℕ) :
    ∀ (m j prev : ℕ),
      let base := l + 2 ^ (j + m)
      let prog := gallopDownAux l base prev (2 ^ j) (Nat.two_pow_pos j)
      let res := prog.eval (thresholdOracle (l + 1))
      res.1 = l ∧
      res.2 = (if m = 0 then base - prev else l + 2 ^ (j + m - 1)) ∧
      negativeTests prog (thresholdOracle (l + 1)) = m ∧
      positiveTests prog (thresholdOracle (l + 1)) = 0 := by
  intro m
  induction m with
  | zero =>
    intro j prev
    dsimp only
    simp only [add_zero, ↓reduceIte]
    rw [gallopDownAux, dite_eq_right (by omega)]
    exact ⟨rfl, rfl, negativeTests_pure _ _, positiveTests_pure _ _⟩
  | succ m ih =>
    intro j prev
    dsimp only
    have hlt_pow : 2 ^ j < 2 ^ (j + (m + 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hlt : l + 2 ^ j < l + 2 ^ (j + (m + 1)) := by omega
    have hge : l + 1 ≤ l + 2 ^ (j + (m + 1)) - 2 ^ j := by omega
    rw [gallopDownAux, dite_eq_left hlt]
    simp only [eval_bind, negativeTests_bind, positiveTests_bind, ProbeQuery.eval_ask,
      negativeTests_ask, positiveTests_ask, thresholdOracle_probe,
      (thresholdPred_eq_false_iff (l + 1) _).mpr hge, Bool.false_eq_true, ↓reduceIte, zero_add]
    have h2pow : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
    have hj : j + (m + 1) = j + 1 + m := by omega
    have hcast :
        gallopDownAux l (l + 2 ^ (j + (m + 1))) (2 ^ j) (2 * 2 ^ j) (by positivity) =
          gallopDownAux l (l + 2 ^ (j + 1 + m)) (2 ^ j) (2 ^ (j + 1))
            (Nat.two_pow_pos (j + 1)) := by
      congr 1
      · rw [hj]
    rw [hcast]
    obtain ⟨h1, h2, hneg, hpos⟩ := ih (j + 1) (2 ^ j)
    refine ⟨h1, ?_, by omega, hpos⟩
    rw [h2]
    cases m with
    | zero =>
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      have h2j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
      omega
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      congr 2
      omega

/-- Exact counts for `frustratingSearchLoop l (l + 2 ^ m)` at `p = l + 1`:
makes `m * (m + 1) / 2` negative tests and `0` positive tests! -/
private theorem frustratingSearchLoop_left_worst (m : ℕ) :
    ∀ l : ℕ,
      negativeTests (frustratingSearchLoop l (l + 2 ^ m)) (thresholdOracle (l + 1)) =
        m * (m + 1) / 2 ∧
      positiveTests (frustratingSearchLoop l (l + 2 ^ m)) (thresholdOracle (l + 1)) = 0 := by
  induction m with
  | zero =>
    intro l
    rw [pow_zero, frustratingSearchLoop, dite_eq_right (by omega)]
    exact ⟨negativeTests_pure _ _, positiveTests_pure _ _⟩
  | succ m ih =>
    intro l
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hlt : l + 1 < l + 2 ^ (m + 1) := by rw [pow_succ]; omega
    obtain ⟨hneg_s, hpos_s⟩ :=
      frustratingSearchLoop_step l (l + 2 ^ (m + 1)) hlt (thresholdOracle (l + 1))
    obtain ⟨hl', hr', hneg_g, hpos_g⟩ := gallopDownAux_left_worst l (m + 1) 0 0
    simp only [zero_add, pow_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hl' hr' hneg_g hpos_g
    obtain ⟨hneg_ih, hpos_ih⟩ := ih l
    rw [hneg_s, hpos_s, hl', hr', hneg_g, hpos_g, hneg_ih, hpos_ih]
    refine ⟨?_, by omega⟩
    have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
    obtain ⟨q, hq⟩ := heven
    have hq2 : (m + 1) * (m + 2) = 2 * (m + 1 + q) := by
      have : (m + 1) * (m + 2) = 2 * (m + 1) + m * (m + 1) := by ring
      omega
    rw [hq, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]

/-- Exact worst-case frustration of bounded `frustratingSearchQ` at `p = lo + 2 ^ k + 1` (`k ≥ 1`,
`lo + 2 ^ (k + 1) < hi`):
`negativeTests = 1 + k * (k + 1) / 2 = Θ((log₂ p)²)`,
`totalTests = k + 3 + k * (k + 1) / 2 = Θ((log₂ p)²)`. -/
theorem frustration_frustratingSearchQ_two_pow_add_one {lo hi k : ℕ} (hk : 1 ≤ k)
    (hhi : lo + 2 ^ (k + 1) < hi) :
    frustration (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) =
      ⟨1 + k * (k + 1) / 2, k + 3 + k * (k + 1) / 2⟩ := by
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
        (lo + 2 ^ k) + 2 ^ k := by
    rw [hr', pow_succ]; omega
  have hneg_g_eq :
      negativeTests (gallopUpAux lo hi 0 1 (by omega)) (thresholdOracle (lo + 2 ^ k + 1)) = 1 := by
    simp only [hneg_g, hhi, ↓reduceIte]
  obtain ⟨hneg_loop, hpos_loop⟩ := frustratingSearchLoop_left_worst k (lo + 2 ^ k)
  have hneg_eq :
      negativeTests (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) =
        1 + k * (k + 1) / 2 := by
    unfold frustratingSearchQ
    simp only [hlt, ↓reduceIte, negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte, zero_add]
    rw [hneg_g_eq, hl', hr'_eq, hneg_loop]
  have hpos_eq :
      positiveTests (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) = k + 2 := by
    unfold frustratingSearchQ
    simp only [hlt, ↓reduceIte, positiveTests_bind, positiveTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte]
    rw [hpos_g, hl', hr'_eq, hpos_loop]
    omega
  have hsum :=
    positiveTests_add_negativeTests (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k + 1))
  ext
  · rw [frustration_negative, hneg_eq]
  · rw [frustration_total]; dsimp; omega

/-- Exact best-case frustration of bounded `frustratingSearchQ` at `p = lo + 2 ^ k` (`k ≥ 2`,
`lo + 2 ^ k < hi`): after the initial gallop gives `[lo + 2 ^ (k - 1), lo + 2 ^ k]`, a single
downward probe at `lo + 2 ^ k - 1` succeeds (`true`), yielding `⟨1, k + 3⟩`. -/
theorem frustration_frustratingSearchQ_two_pow {lo hi k : ℕ} (hk : 2 ≤ k)
    (hhi : lo + 2 ^ k < hi) :
    frustration (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k)) = ⟨1, k + 3⟩ := by
  have hpow_m1 : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ, mul_comm]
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
  -- Now inside frustratingSearchLoop (lo + 2^(k-1)) (lo + 2^k): r - 1 < p, so 1 positive probe!
  have hlt2 : lo + 2 ^ (k - 1) + 1 < lo + 2 ^ k := by omega
  obtain ⟨hneg_s, hpos_s⟩ :=
    frustratingSearchLoop_step (lo + 2 ^ (k - 1)) (lo + 2 ^ k) hlt2
      (thresholdOracle (lo + 2 ^ k))
  have hdown_eval :
      (gallopDownAux (lo + 2 ^ (k - 1)) (lo + 2 ^ k) 0 1 (by omega)).eval
        (thresholdOracle (lo + 2 ^ k)) = (lo + 2 ^ k - 1, lo + 2 ^ k) := by
    rw [gallopDownAux, dite_eq_left hlt2]
    simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe,
      (thresholdPred_eq_true_iff (lo + 2 ^ k) (lo + 2 ^ k - 1)).mpr (by omega), ↓reduceIte,
      eval_pure, Nat.sub_zero]
  have hdown_neg :
      negativeTests (gallopDownAux (lo + 2 ^ (k - 1)) (lo + 2 ^ k) 0 1 (by omega))
        (thresholdOracle (lo + 2 ^ k)) = 0 := by
    rw [gallopDownAux, dite_eq_left hlt2]
    simp only [negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe,
      (thresholdPred_eq_true_iff (lo + 2 ^ k) (lo + 2 ^ k - 1)).mpr (by omega), ↓reduceIte,
      negativeTests_pure, add_zero]
  have hdown_pos :
      positiveTests (gallopDownAux (lo + 2 ^ (k - 1)) (lo + 2 ^ k) 0 1 (by omega))
        (thresholdOracle (lo + 2 ^ k)) = 1 := by
    rw [gallopDownAux, dite_eq_left hlt2]
    simp only [positiveTests_bind, positiveTests_ask, ProbeQuery.eval_ask, thresholdOracle_probe,
      (thresholdPred_eq_true_iff (lo + 2 ^ k) (lo + 2 ^ k - 1)).mpr (by omega), ↓reduceIte,
      positiveTests_pure, add_zero]
  have hend_neg :
      negativeTests (frustratingSearchLoop (lo + 2 ^ k - 1) (lo + 2 ^ k))
        (thresholdOracle (lo + 2 ^ k)) = 0 := by
    rw [frustratingSearchLoop, dite_eq_right (by omega)]
    exact negativeTests_pure _ _
  have hend_pos :
      positiveTests (frustratingSearchLoop (lo + 2 ^ k - 1) (lo + 2 ^ k))
        (thresholdOracle (lo + 2 ^ k)) = 0 := by
    rw [frustratingSearchLoop, dite_eq_right (by omega)]
    exact positiveTests_pure _ _
  have hneg_eq : negativeTests (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k)) = 1 := by
    unfold frustratingSearchQ
    simp only [hlt, ↓reduceIte, negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte, zero_add]
    rw [hneg_g_eq, hl', hr'_eq, hneg_s, hdown_neg, hdown_eval, hend_neg]
  have hpos_eq :
      positiveTests (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k)) = k + 2 := by
    unfold frustratingSearchQ
    simp only [hlt, ↓reduceIte, positiveTests_bind, positiveTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte]
    rw [hpos_g, hl', hr'_eq, hpos_s, hdown_pos, hdown_eval, hend_pos]
    omega
  have hsum :=
    positiveTests_add_negativeTests (frustratingSearchQ lo hi) (thresholdOracle (lo + 2 ^ k))
  ext
  · rw [frustration_negative, hneg_eq]
  · rw [frustration_total]; dsimp; omega

/-! ### Unbounded-Inner-Gallop Variant of `Frustrating Search` -/

/-- Unbounded downward gallop inside `[l, base]` (allowing `l + step = base`, i.e. re-probing `l`).
Used to confirm that the refutation of `main.tex:746-754` is independent of endpoint handling. -/
def gallopDownInclAux (l base prev step : ℕ) (hstep : 0 < step) : FreeM ProbeQuery (ℕ × ℕ) :=
  if _ : l + step ≤ base then do
    let b ← ProbeQuery.ask (base - step)
    if b then
      pure (base - step, base - prev)
    else
      gallopDownInclAux l base step (2 * step) (by omega)
  else
    pure (l, base - prev)
termination_by base + 1 - (l + step)
decreasing_by omega

/-- Bracket invariant of `gallopDownInclAux`. -/
private theorem eval_gallopDownInclAux_bounds {l base prev step p : ℕ} (hstep : 0 < step)
    (hlp : l < p) (hpb : p ≤ base - prev) :
    let res := (gallopDownInclAux l base prev step hstep).eval (thresholdOracle p)
    l ≤ res.1 ∧ res.1 < p ∧ p ≤ res.2 ∧ res.2 ≤ base := by
  fun_induction gallopDownInclAux l base prev step hstep with
  | case1 prev step hstep hle ih =>
    simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : base - step < p
    · simp only [(thresholdPred_eq_true_iff p (base - step)).mpr hltp, ↓reduceIte, eval_pure]
      omega
    · simp only [(thresholdPred_eq_false_iff p (base - step)).mpr (by omega), Bool.false_eq_true,
        ↓reduceIte]
      exact ih (by omega)
  | case2 =>
    simp only [eval_pure]; omega

/-- Shrinking of `gallopDownInclAux` on every `thresholdOracle p` when `l + 1 < base`. -/
private theorem gallopDownInclAux_shrink_threshold {l base prev step p : ℕ} (hstep : 0 < step)
    (hlt : l + 1 < base) (hcond : step = 1 ∨ 0 < prev) :
    let res := (gallopDownInclAux l base prev step hstep).eval (thresholdOracle p)
    res.2 - res.1 < base - l := by
  fun_induction gallopDownInclAux l base prev step hstep with
  | case1 prev step hstep hle ih =>
    simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : base - step < p
    · simp only [(thresholdPred_eq_true_iff p (base - step)).mpr hltp, ↓reduceIte, eval_pure]
      rcases hcond with rfl | hpos
      · omega
      · omega
    · simp only [(thresholdPred_eq_false_iff p (base - step)).mpr (by omega), Bool.false_eq_true,
        ↓reduceIte]
      exact ih (Or.inr hstep)
  | case2 prev step hstep hgt =>
    simp only [eval_pure]
    rcases hcond with rfl | hpos
    · omega
    · omega

/-- Inner loop of unbounded `Frustrating Search`. -/
def frustratingSearchUnboundedLoop (l r : ℕ) : FreeM ProbeQuery ℕ :=
  if _ : l + 1 < r then do
    let lr ← gallopDownInclAux l r 0 1 (by omega)
    if _ : lr.2 - lr.1 < r - l then
      frustratingSearchUnboundedLoop lr.1 lr.2
    else
      pure lr.2
  else
    pure r
termination_by r - l
decreasing_by omega

/-- Unbounded-inner-gallop variant of `Frustrating Search` (Algorithm 2, `main.tex:732-743`). -/
def frustratingSearchUnboundedQ (lo hi : ℕ) : FreeM ProbeQuery ℕ :=
  if lo < hi then do
    let b ← ProbeQuery.ask lo
    if b then do
      let lr ← gallopUpAux lo hi 0 1 (by omega)
      frustratingSearchUnboundedLoop lr.1 lr.2
    else
      pure lo
  else
    pure lo

/-- `frustratingSearchUnboundedLoop l r` returns `p` whenever `l < p ≤ r`. -/
theorem eval_frustratingSearchUnboundedLoop {l r p : ℕ} (hlp : l < p) (hpr : p ≤ r) :
    (frustratingSearchUnboundedLoop l r).eval (thresholdOracle p) = p := by
  fun_induction frustratingSearchUnboundedLoop l r with
  | case1 l r hlt ih =>
    simp only [eval_bind]
    set lr := (gallopDownInclAux l r 0 1 (by omega)).eval (thresholdOracle p)
    have hsh : lr.2 - lr.1 < r - l :=
      gallopDownInclAux_shrink_threshold (by omega) hlt (Or.inl rfl)
    have hspec := eval_gallopDownInclAux_bounds (l := l) (base := r) (prev := 0) (step := 1)
      (p := p) (by omega) hlp (by omega)
    simp only [hsh, ↓reduceDIte]
    exact ih lr hsh hspec.2.1 hspec.2.2.1
  | case2 l r hle =>
    simp only [eval_pure]; omega

/-- `frustratingSearchUnboundedQ lo hi` is a correct CAT algorithm on `[lo, hi)`. -/
theorem isCorrectCAT_frustratingSearchUnboundedQ (lo hi : ℕ) :
    IsCorrectCAT (frustratingSearchUnboundedQ lo hi) lo hi := by
  rw [isCorrectCAT_iff]
  intro p hlp hph
  unfold frustratingSearchUnboundedQ
  split_ifs with hlt
  · simp only [eval_bind, ProbeQuery.eval_ask, thresholdOracle_probe]
    by_cases hltp : lo < p
    · simp only [(thresholdPred_eq_true_iff p lo).mpr hltp, ↓reduceIte, eval_bind]
      have hspec := eval_gallopUpAux_bounds (base := lo) (hi := hi) (prev := 0) (step := 1)
        (p := p) (by omega) (by omega) (by omega) hph
      exact eval_frustratingSearchUnboundedLoop hspec.2.1 hspec.2.2.1
    · simp only [(thresholdPred_eq_false_iff p lo).mpr (by omega), Bool.false_eq_true, ↓reduceIte,
        eval_pure]
      omega
  · simp only [eval_pure]; omega

/-- Exact behavior of `gallopDownInclAux l (l + 2 ^ (j + m)) prev (2 ^ j)` at `p = l + 1`:
makes `m` negative tests and `1` positive test (when re-probing `l`), returning
`(l, l + 2 ^ (j + m - 1))` for `m ≥ 1`. -/
private theorem gallopDownInclAux_left_worst (l : ℕ) :
    ∀ (m j prev : ℕ),
      let base := l + 2 ^ (j + m)
      let prog := gallopDownInclAux l base prev (2 ^ j) (Nat.two_pow_pos j)
      let res := prog.eval (thresholdOracle (l + 1))
      res.1 = l ∧
      res.2 = (if m = 0 then base - prev else l + 2 ^ (j + m - 1)) ∧
      negativeTests prog (thresholdOracle (l + 1)) = m ∧
      positiveTests prog (thresholdOracle (l + 1)) = 1 := by
  intro m
  induction m with
  | zero =>
    intro j prev
    dsimp only
    simp only [add_zero, ↓reduceIte]
    rw [gallopDownInclAux, dite_eq_left (by omega)]
    have hsub : l + 2 ^ j - 2 ^ j = l := by omega
    simp only [hsub, eval_bind, negativeTests_bind, positiveTests_bind, ProbeQuery.eval_ask,
      negativeTests_ask, positiveTests_ask, thresholdOracle_probe,
      (thresholdPred_eq_true_iff (l + 1) l).mpr (by omega), ↓reduceIte, eval_pure,
      negativeTests_pure, positiveTests_pure, add_zero]
    exact ⟨trivial, trivial, trivial, trivial⟩
  | succ m ih =>
    intro j prev
    dsimp only
    have hlt_pow : 2 ^ j < 2 ^ (j + (m + 1)) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hle : l + 2 ^ j ≤ l + 2 ^ (j + (m + 1)) := by omega
    have hge : l + 1 ≤ l + 2 ^ (j + (m + 1)) - 2 ^ j := by omega
    rw [gallopDownInclAux, dite_eq_left hle]
    simp only [eval_bind, negativeTests_bind, positiveTests_bind, ProbeQuery.eval_ask,
      negativeTests_ask, positiveTests_ask, thresholdOracle_probe,
      (thresholdPred_eq_false_iff (l + 1) _).mpr hge, Bool.false_eq_true, ↓reduceIte, zero_add]
    have h2pow : 2 * 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]
    have hj : j + (m + 1) = j + 1 + m := by omega
    have hcast :
        gallopDownInclAux l (l + 2 ^ (j + (m + 1))) (2 ^ j) (2 * 2 ^ j) (by positivity) =
          gallopDownInclAux l (l + 2 ^ (j + 1 + m)) (2 ^ j) (2 ^ (j + 1))
            (Nat.two_pow_pos (j + 1)) := by
      congr 1
      · rw [hj]
    rw [hcast]
    obtain ⟨h1, h2, hneg, hpos⟩ := ih (j + 1) (2 ^ j)
    refine ⟨h1, ?_, by omega, hpos⟩
    rw [h2]
    cases m with
    | zero =>
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      have h2j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
      omega
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      congr 2
      omega

/-- Exact counts for `frustratingSearchUnboundedLoop l (l + 2 ^ m)` at `p = l + 1`:
makes `m * (m + 1) / 2` negative tests and `m` positive tests. -/
private theorem frustratingSearchUnboundedLoop_left_worst (m : ℕ) :
    ∀ l : ℕ,
      negativeTests (frustratingSearchUnboundedLoop l (l + 2 ^ m)) (thresholdOracle (l + 1)) =
        m * (m + 1) / 2 ∧
      positiveTests (frustratingSearchUnboundedLoop l (l + 2 ^ m)) (thresholdOracle (l + 1)) =
        m := by
  induction m with
  | zero =>
    intro l
    rw [pow_zero, frustratingSearchUnboundedLoop, dite_eq_right (by omega)]
    exact ⟨negativeTests_pure _ _, positiveTests_pure _ _⟩
  | succ m ih =>
    intro l
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hlt : l + 1 < l + 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hsh := gallopDownInclAux_shrink_threshold (l := l) (base := l + 2 ^ (m + 1)) (prev := 0)
      (step := 1) (p := l + 1) (by omega) hlt (Or.inl rfl)
    obtain ⟨hl', hr', hneg_g, hpos_g⟩ := gallopDownInclAux_left_worst l (m + 1) 0 0
    simp only [zero_add, pow_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hl' hr' hneg_g hpos_g
    obtain ⟨hneg_ih, hpos_ih⟩ := ih l
    constructor
    · rw [frustratingSearchUnboundedLoop, dite_eq_left hlt, negativeTests_bind]
      simp only [hsh, ↓reduceDIte]
      rw [hneg_g, hl', hr', hneg_ih]
      have heven : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
      obtain ⟨q, hq⟩ := heven
      have hq2 : (m + 1) * (m + 2) = 2 * (m + 1 + q) := by
        have : (m + 1) * (m + 2) = 2 * (m + 1) + m * (m + 1) := by ring
        omega
      rw [hq, hq2, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
    · rw [frustratingSearchUnboundedLoop, dite_eq_left hlt, positiveTests_bind]
      simp only [hsh, ↓reduceDIte]
      rw [hpos_g, hl', hr', hpos_ih]
      omega

/-- Exact worst-case frustration of unbounded `frustratingSearchUnboundedQ` at `p = lo + 2 ^ k + 1`
(`k ≥ 1`, `lo + 2 ^ (k + 1) < hi`):
`⟨1 + k * (k + 1) / 2, 2 * k + 3 + k * (k + 1) / 2⟩`. -/
theorem frustration_frustratingSearchUnboundedQ_two_pow_add_one {lo hi k : ℕ} (hk : 1 ≤ k)
    (hhi : lo + 2 ^ (k + 1) < hi) :
    frustration (frustratingSearchUnboundedQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) =
      ⟨1 + k * (k + 1) / 2, 2 * k + 3 + k * (k + 1) / 2⟩ := by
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
        (lo + 2 ^ k) + 2 ^ k := by
    rw [hr', pow_succ]; omega
  have hneg_g_eq :
      negativeTests (gallopUpAux lo hi 0 1 (by omega)) (thresholdOracle (lo + 2 ^ k + 1)) = 1 := by
    simp only [hneg_g, hhi, ↓reduceIte]
  obtain ⟨hneg_loop, hpos_loop⟩ := frustratingSearchUnboundedLoop_left_worst k (lo + 2 ^ k)
  have hneg_eq :
      negativeTests (frustratingSearchUnboundedQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) =
        1 + k * (k + 1) / 2 := by
    unfold frustratingSearchUnboundedQ
    simp only [hlt, ↓reduceIte, negativeTests_bind, negativeTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte, zero_add]
    rw [hneg_g_eq, hl', hr'_eq, hneg_loop]
  have hpos_eq :
      positiveTests (frustratingSearchUnboundedQ lo hi) (thresholdOracle (lo + 2 ^ k + 1)) =
        2 * k + 2 := by
    unfold frustratingSearchUnboundedQ
    simp only [hlt, ↓reduceIte, positiveTests_bind, positiveTests_ask, ProbeQuery.eval_ask,
      thresholdOracle_probe, (thresholdPred_eq_true_iff _ lo).mpr hbp, ↓reduceIte]
    rw [hpos_g, hl', hr'_eq, hpos_loop]
    omega
  have hsum := positiveTests_add_negativeTests (frustratingSearchUnboundedQ lo hi)
    (thresholdOracle (lo + 2 ^ k + 1))
  ext
  · rw [frustration_negative, hneg_eq]
  · rw [frustration_total]; dsimp; omega

/-! ### Case-2 Refutations of Property (`main.tex:746-754`) -/

/-- Refutation of the negative-test formula `negative = binaryZeroes` in Property
(`main.tex:746-754`) for bounded `Frustrating Search`, under both `p - 1` and `p` indexing:
at `n = 10, p = 5`, `frustratingSearchQ` makes `4` negative tests while `binaryZeroes 4 = 2`
and `binaryZeroes 5 = 1`. -/
theorem refute_frustratingSearch_negative_eq_zeroes :
    ∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      binaryZeroes (p - 1) < negativeTests (frustratingSearchQ 0 n) (thresholdOracle p) ∧
      binaryZeroes p < negativeTests (frustratingSearchQ 0 n) (thresholdOracle p) := by
  refine ⟨10, 5, by omega, by omega, ?_, ?_⟩
  · have hfr := frustration_frustratingSearchQ_two_pow_add_one (lo := 0) (hi := 10) (k := 2)
      (by omega) (by decide)
    have hneg : negativeTests (frustratingSearchQ 0 10) (thresholdOracle 5) = 4 := by
      have := congrArg Frustration.negative hfr
      simpa [frustration_negative] using this
    have hz : binaryZeroes (5 - 1) = 2 := by decide
    omega
  · have hfr := frustration_frustratingSearchQ_two_pow_add_one (lo := 0) (hi := 10) (k := 2)
      (by omega) (by decide)
    have hneg : negativeTests (frustratingSearchQ 0 10) (thresholdOracle 5) = 4 := by
      have := congrArg Frustration.negative hfr
      simpa [frustration_negative] using this
    have hz : binaryZeroes 5 = 1 := by decide
    omega

/-- Asymptotic refutation of Property (`main.tex:746-754`): negative tests (and hence total tests)
of `frustratingSearchQ` are not even `O(log₂ p)`, growing as `Θ((log₂ p)²)`. -/
theorem refute_frustratingSearch_negative_not_O_log :
    ∀ C : ℕ, ∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      C * (Nat.clog 2 p + 1) < negativeTests (frustratingSearchQ 0 n) (thresholdOracle p) := by
  intro C
  set k := 2 * C + 5 with hk_def
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
  refine ⟨2 ^ (k + 1) + 1, 2 ^ k + 1, by omega, by omega, ?_⟩
  have hfr := frustration_frustratingSearchQ_two_pow_add_one (lo := 0) (hi := 2 ^ (k + 1) + 1)
    (k := k) (by omega) (by omega)
  have hneg : negativeTests (frustratingSearchQ 0 (2 ^ (k + 1) + 1))
      (thresholdOracle (2 ^ k + 1)) = 1 + k * (k + 1) / 2 := by
    have := congrArg Frustration.negative hfr
    simpa [frustration_negative] using this
  have hclog : Nat.clog 2 (2 ^ k + 1) = k + 1 := by
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]; omega
    · rw [Nat.succ_le_iff, Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]; omega
  rw [hneg, hclog]
  have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
  obtain ⟨q, hq⟩ := heven
  have hmul : 2 * (C * (k + 1 + 1)) < k * (k + 1) := by nlinarith
  rw [hq, Nat.mul_div_cancel_left _ (by decide)]
  omega

/-- Refutation of the total-test formula `1 + 2 log₂ p` in Property (`main.tex:746-754`) for
bounded `Frustrating Search`: at `n = 17, p = 9`, `frustratingSearchQ` makes `12` total tests
while `1 + 2 * ⌈log₂ 9⌉ = 9`. -/
theorem refute_frustratingSearch_property_total :
    ∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      1 + 2 * Nat.clog 2 p < totalTests (frustratingSearchQ 0 n) (thresholdOracle p) := by
  refine ⟨17, 9, by omega, by omega, ?_⟩
  have hfr := frustration_frustratingSearchQ_two_pow_add_one (lo := 0) (hi := 17) (k := 3)
    (by omega) (by decide)
  have htot : totalTests (frustratingSearchQ 0 17) (thresholdOracle 9) = 12 := by
    have := congrArg Frustration.total hfr
    simpa [frustration_total] using this
  have hclog : Nat.clog 2 9 = 4 := by decide
  rw [htot, hclog]
  omega

/-- Refutation of Property (`main.tex:746-754`) for the unbounded-inner-gallop variant
`frustratingSearchUnboundedQ`: at `n = 17, p = 9`, negative tests equal `7 > 3 = binaryZeroes 8`
(and `> 2 = binaryZeroes 9`), and total tests equal `15 > 9 = 1 + 2 * ⌈log₂ 9⌉`. -/
theorem refute_frustratingSearchUnbounded_property :
    ∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      binaryZeroes (p - 1) < negativeTests (frustratingSearchUnboundedQ 0 n) (thresholdOracle p) ∧
      binaryZeroes p < negativeTests (frustratingSearchUnboundedQ 0 n) (thresholdOracle p) ∧
      1 + 2 * Nat.clog 2 p < totalTests (frustratingSearchUnboundedQ 0 n) (thresholdOracle p) := by
  refine ⟨17, 9, by omega, by omega, ?_, ?_, ?_⟩
  · have hfr := frustration_frustratingSearchUnboundedQ_two_pow_add_one (lo := 0) (hi := 17)
      (k := 3) (by omega) (by decide)
    have hneg : negativeTests (frustratingSearchUnboundedQ 0 17) (thresholdOracle 9) = 7 := by
      have := congrArg Frustration.negative hfr
      simpa [frustration_negative] using this
    have hz : binaryZeroes (9 - 1) = 3 := by decide
    omega
  · have hfr := frustration_frustratingSearchUnboundedQ_two_pow_add_one (lo := 0) (hi := 17)
      (k := 3) (by omega) (by decide)
    have hneg : negativeTests (frustratingSearchUnboundedQ 0 17) (thresholdOracle 9) = 7 := by
      have := congrArg Frustration.negative hfr
      simpa [frustration_negative] using this
    have hz : binaryZeroes 9 = 2 := by decide
    omega
  · have hfr := frustration_frustratingSearchUnboundedQ_two_pow_add_one (lo := 0) (hi := 17)
      (k := 3) (by omega) (by decide)
    have htot : totalTests (frustratingSearchUnboundedQ 0 17) (thresholdOracle 9) = 15 := by
      have := congrArg Frustration.total hfr
      simpa [frustration_total] using this
    have hclog : Nat.clog 2 9 = 4 := by decide
    rw [htot, hclog]
    omega

/-- Refutation of the claimed comparison `(\zeroes, 1 + 2 log₂ p) ⊂ (log₂ n, 1 + log₂ n)` in
Property (`main.tex:750-752`): at `n = 17, p = 9`, `frustratingSearchQ` makes strictly more
negative tests (`7 > 5`) AND strictly more total tests (`12 > 6`) than `binarySearchQ`! -/
theorem refute_frustratingSearch_claimed_dominates_binary :
    ∃ n p : ℕ, 1 ≤ p ∧ p < n ∧
      negativeTests (binarySearchQ 0 n) (thresholdOracle p) <
        negativeTests (frustratingSearchQ 0 n) (thresholdOracle p) ∧
      totalTests (binarySearchQ 0 n) (thresholdOracle p) <
        totalTests (frustratingSearchQ 0 n) (thresholdOracle p) := by
  refine ⟨17, 9, by omega, by omega, ?_, ?_⟩
  · have hbin : negativeTests (binarySearchQ 0 17) (thresholdOracle 9) ≤ Nat.clog 2 (17 - 0) :=
      negativeTests_binarySearchQ_le (by omega)
    have hc17 : Nat.clog 2 17 = 5 := by decide
    have hfr := frustration_frustratingSearchQ_two_pow_add_one (lo := 0) (hi := 17) (k := 3)
      (by omega) (by decide)
    have hneg : negativeTests (frustratingSearchQ 0 17) (thresholdOracle 9) = 7 := by
      have := congrArg Frustration.negative hfr
      simpa [frustration_negative] using this
    rw [Nat.sub_zero, hc17] at hbin
    omega
  · have hbin : totalTests (binarySearchQ 0 17) (thresholdOracle 9) ≤ 1 + Nat.clog 2 (17 - 0) :=
      totalTests_binarySearchQ_le (by omega)
    have hc17 : Nat.clog 2 17 = 5 := by decide
    have hfr := frustration_frustratingSearchQ_two_pow_add_one (lo := 0) (hi := 17) (k := 3)
      (by omega) (by decide)
    have htot : totalTests (frustratingSearchQ 0 17) (thresholdOracle 9) = 12 := by
      have := congrArg Frustration.total hfr
      simpa [frustration_total] using this
    rw [Nat.sub_zero, hc17] at hbin
    omega

end Papers.arxiv_2403_06547
