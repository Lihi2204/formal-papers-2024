module

/- Source paper attribution (adapted work):
   Adapted from: Maciej Radziejewski, "Forbidden conductors and sequences of ±1s",
   arXiv:2408.10385 (v2), https://arxiv.org/abs/2408.10385v2 (DOI: 10.7169/facm/2121;
   Funct. Approx. Comment. Math. 71(1): 127-136, 2024). Copyright (c) 2024 Maciej
   Radziejewski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source paper; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2408_10385.Preliminaries

/-!
# Long Alternating $\pm 1$ Chains in Non-Zero Proper Conductor Loops

This module formalizes Section 2 (*A necessary condition for loops*) of Maciej Radziejewski,
*Forbidden conductors and sequences of $\pm 1$s* (`arXiv:2408.10385v2`). For parameters
$2 < q < 4$, every non-zero proper loop $\mathbf{m} = (m_0, \dots, m_k) \in L(q)$ must contain an
alternating chain $m_j = (-1)^j \varepsilon$ ($\varepsilon = \pm 1$) of length at least $C(q)$
starting at the first index $\ell$ from which all subsequent prefix continued-fraction values
satisfy $|c(q, \mathbf{m}_j)| \le 1$.

## Main declarations

- **Loop threshold sequence $(x_n)_{n \ge 0}$ and chain length $C(q)$**:
  - `Papers.arxiv_2408_10385.loopThresholdReal`, `Papers.arxiv_2408_10385.loopThresholdSeq`: the
    real sequence $(x_n)_{n \ge 1}$ with $x_1 = 1$ and $x_{n+1} = 1 - \frac{1}{q x_n}$ for
    $x_n \ge \frac{1}{q}$ ($0$ otherwise), and its extended-real extension $(x_n)_{n \ge 0}$ with
    $x_0 = +\infty$, together with evaluation lemmas (`loopThresholdReal_two`,
    `loopThresholdReal_three`, `loopThresholdSeq_succ_of_one_le`).
  - `Papers.arxiv_2408_10385.antitone_loopThresholdReal`,
    `Papers.arxiv_2408_10385.antitone_loopThresholdSeq`,
    `Papers.arxiv_2408_10385.one_sub_inv_mul_ne_self`,
    `Papers.arxiv_2408_10385.step_drop_ge_of_inv_le`,
    `Papers.arxiv_2408_10385.eventually_loopThresholdReal_eq_zero`,
    `Papers.arxiv_2408_10385.tendsto_loopThresholdReal_atTop`,
    `Papers.arxiv_2408_10385.tendsto_loopThresholdSeq_atTop`: monotonicity, absence of positive
    fixed points of $x \mapsto 1 - \frac{1}{q x}$, uniform step-drop
    $\ge \frac{4 - q}{4 q} > 0$, eventual vanishing, and convergence $\lim_{n \to \infty} x_n = 0$
    for $2 < q < 4$.
  - `Papers.arxiv_2408_10385.maxChainLen`: largest integer $C(q)$ such that
    $x_{C(q)} \ge \frac{1}{q}$, with threshold characterizations (`bddAbove_threshold_set`,
    `le_maxChainLen_iff`, `inv_le_loopThresholdReal_maxChainLen`,
    `loopThresholdReal_lt_inv_of_gt`, `two_le_maxChainLen`) and golden-ratio lower bound
    `three_le_maxChainLen_of_golden` ($C(q) \ge 3$ for $\frac{3 + \sqrt{5}}{2} \le q < 4$).
- **Tail entry index and forced alternating $\pm 1$ chains**:
  - `Papers.arxiv_2408_10385.tailEntryIndex`: smallest index $\ell \in \{0, \dots, k\}$ on a loop
    $\mathbf{m} \in L(q)$ such that $|c(q, \mathbf{m}_j)| \le 1$ for all $\ell \le j \le k$, with
    characterizations `tailEntryIndex_le_pred_length`,
    `abs_contFracVal_le_one_of_tailEntryIndex_le`, `one_lt_abs_contFracVal_pred_tailEntryIndex`,
    and `tailEntryIndex_eq_iff`.
  - `Papers.arxiv_2408_10385.nonzeroProperLoop_step_of_threshold_mem`,
    `Papers.arxiv_2408_10385.nonzeroProperLoop_step`: single-step sign-flip and threshold-shift
    transition across $(x_{j+1}, x_j]$.
  - `Papers.arxiv_2408_10385.long_chain_of_nonzero_proper_loop`,
    `Papers.arxiv_2408_10385.long_chain_of_nonzero_proper_loop_getElem`,
    `Papers.arxiv_2408_10385.long_chain_tailEntryIndex`,
    `Papers.arxiv_2408_10385.long_chain_tailEntryIndex_getElem`: forced alternating chain
    $m_j = (-1)^j \varepsilon$ ($\ell \le j \le \ell + C(q) - 1$) and length bound
    $k \ge \ell + C(q)$ for every non-zero proper loop when $2 < q < 4$.
  - `Papers.arxiv_2408_10385.five_halves_nonzeroProperLoop_witness`,
    `Papers.arxiv_2408_10385.maxChainLen_five_halves`: concrete non-vacuity benchmark
    $[1, -1, 1, -1, -2] \in L(5 / 2)$ with $C(5 / 2) = 2$.

## Source correspondence

- Section 2, threshold sequence $(x_n)_{n \ge 0}$ and $C(q)$ (lines 256–266):
  `loopThresholdReal`, `loopThresholdSeq`, `antitone_loopThresholdSeq`,
  `one_sub_inv_mul_ne_self`, `tendsto_loopThresholdSeq_atTop`, `maxChainLen`,
  `le_maxChainLen_iff`, `two_le_maxChainLen`, `three_le_maxChainLen_of_golden`.
- Section 2, Proposition 6 `\label{prop:long-chain}` and Eq. `\label{eq:cq-interval}`
  (lines 267–322): `tailEntryIndex`, `tailEntryIndex_eq_iff`,
  `nonzeroProperLoop_step_of_threshold_mem`, `nonzeroProperLoop_step`,
  `long_chain_of_nonzero_proper_loop`, `long_chain_of_nonzero_proper_loop_getElem`,
  `long_chain_tailEntryIndex`, `long_chain_tailEntryIndex_getElem`.
-/

public section

namespace Papers.arxiv_2408_10385

/-! ### 1. Loop threshold sequence $(x_n)_{n \ge 0}$ and chain length $C(q)$ -/

section ThresholdSeq

/-- Real-valued loop threshold sequence $(x_n)_{n \ge 1}$ (extended by $x_0 = 1$ on $\mathbb{R}$)
associated to parameter $q \in \mathbb{R}$, satisfying $x_1 = 1$ and
$x_{n+1} = 1 - \frac{1}{q x_n}$ when $x_n \ge \frac{1}{q}$ and $0$ otherwise for $n \ge 1$. -/
noncomputable def loopThresholdReal (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 =>
    if 1 / q ≤ loopThresholdReal q (n + 1) then
      1 - 1 / (q * loopThresholdReal q (n + 1))
    else
      0

theorem loopThresholdReal_def (q : ℝ) (n : ℕ) :
    loopThresholdReal q n =
      match n with
      | 0 => 1
      | 1 => 1
      | k + 2 =>
        if 1 / q ≤ loopThresholdReal q (k + 1) then
          1 - 1 / (q * loopThresholdReal q (k + 1))
        else 0 := by
  rcases n with _ | _ | m <;> rfl

@[simp, grind =]
theorem loopThresholdReal_zero (q : ℝ) : loopThresholdReal q 0 = 1 := by rfl

@[simp, grind =]
theorem loopThresholdReal_one (q : ℝ) : loopThresholdReal q 1 = 1 := by rfl

theorem loopThresholdReal_add_two (q : ℝ) (n : ℕ) :
    loopThresholdReal q (n + 2) =
      if 1 / q ≤ loopThresholdReal q (n + 1) then
        1 - 1 / (q * loopThresholdReal q (n + 1))
      else
        0 := by rfl

/-- Step recurrence for `loopThresholdReal` at indices $n \ge 1$. -/
theorem loopThresholdReal_succ_of_one_le (q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    loopThresholdReal q (n + 1) =
      if 1 / q ≤ loopThresholdReal q n then
        1 - 1 / (q * loopThresholdReal q n)
      else
        0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- For $q \ge 1$, the second threshold value is $x_2 = 1 - \frac{1}{q}$. -/
theorem loopThresholdReal_two {q : ℝ} (hq : 1 ≤ q) :
    loopThresholdReal q 2 = 1 - 1 / q := by
  have hq0 : 0 < q := by linarith
  have hle : 1 / q ≤ 1 := div_le_one_of_le₀ hq hq0.le
  rw [show (2 : ℕ) = 0 + 2 from rfl, loopThresholdReal_add_two, Nat.zero_add,
    loopThresholdReal_one]
  simp only [hle, ↓reduceIte, mul_one]

/-- For $q \ge 2$, the third threshold value is $x_3 = \frac{q - 2}{q - 1}$. -/
theorem loopThresholdReal_three {q : ℝ} (hq : 2 ≤ q) :
    loopThresholdReal q 3 = (q - 2) / (q - 1) := by
  have hq0 : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hx2 : loopThresholdReal q 2 = 1 - 1 / q := loopThresholdReal_two (by linarith)
  have hle : 1 / q ≤ loopThresholdReal q 2 := by
    rw [hx2]
    have h2q : 2 / q ≤ 1 := div_le_one_of_le₀ hq hq0.le
    linarith [show 1 / q + 1 / q = 2 / q by ring]
  rw [show (3 : ℕ) = 1 + 2 from rfl, loopThresholdReal_add_two, show 1 + 1 = 2 from rfl]
  simp only [hle, ↓reduceIte]
  rw [hx2]
  field_simp [hq0.ne', hq1_pos.ne']
  ring

/-- Extended-real loop threshold sequence $(x_n)_{n \ge 0}$ in $[0, +\infty]$ associated to
parameter $q \in \mathbb{R}$, with $x_0 = +\infty$ (`⊤`) and
$x_n = \mathrm{loopThresholdReal}\ q\ n$ for $n \ge 1$. -/
noncomputable def loopThresholdSeq (q : ℝ) : ℕ → EReal
  | 0 => ⊤
  | n + 1 => (loopThresholdReal q (n + 1) : EReal)

theorem loopThresholdSeq_def (q : ℝ) (n : ℕ) :
    loopThresholdSeq q n =
      match n with
      | 0 => ⊤
      | k + 1 => (loopThresholdReal q (k + 1) : EReal) := by
  cases n <;> rfl

@[simp, grind =]
theorem loopThresholdSeq_zero (q : ℝ) : loopThresholdSeq q 0 = ⊤ := by rfl

@[simp, grind =]
theorem loopThresholdSeq_one (q : ℝ) : loopThresholdSeq q 1 = 1 := by rfl

theorem loopThresholdSeq_add_one (q : ℝ) (n : ℕ) :
    loopThresholdSeq q (n + 1) = (loopThresholdReal q (n + 1) : EReal) := by rfl

/-- For $n \ge 1$, the coercion of `loopThresholdReal q n` to `EReal` agrees with
`loopThresholdSeq q n`. -/
@[grind =]
theorem coe_loopThresholdReal_eq (q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (loopThresholdReal q n : EReal) = loopThresholdSeq q n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Extended-real step recurrence for `loopThresholdSeq` at indices $n \ge 1$. -/
theorem loopThresholdSeq_succ_of_one_le (q : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    loopThresholdSeq q (n + 1) =
      if (1 / q : EReal) ≤ loopThresholdSeq q n then
        1 - 1 / ((q : EReal) * loopThresholdSeq q n)
      else
        0 := by
  rw [← coe_loopThresholdReal_eq q (by omega : 1 ≤ n + 1), ← coe_loopThresholdReal_eq q hn,
    loopThresholdReal_succ_of_one_le q hn]
  have hcond : ((1 : EReal) / (q : EReal) ≤ (loopThresholdReal q n : EReal)) ↔
      1 / q ≤ loopThresholdReal q n := by
    rw [← EReal.coe_one, ← EReal.coe_div, EReal.coe_le_coe_iff]
  by_cases h1 : 1 / q ≤ loopThresholdReal q n
  · have h2 : (1 : EReal) / (q : EReal) ≤ (loopThresholdReal q n : EReal) := hcond.mpr h1
    simp only [h1, h2, ↓reduceIte]
    rw [← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_div, ← EReal.coe_sub]
  · have h2 : ¬ ((1 : EReal) / (q : EReal) ≤ (loopThresholdReal q n : EReal)) :=
      fun hc ↦ h1 (hcond.mp hc)
    simp only [h1, h2, ↓reduceIte, EReal.coe_zero]

/-- For $q > 0$, every term of `loopThresholdReal q` is non-negative. -/
theorem loopThresholdReal_nonneg {q : ℝ} (hq : 0 < q) (n : ℕ) :
    0 ≤ loopThresholdReal q n := by
  rcases n with _ | _ | k
  · simp
  · simp
  · rw [loopThresholdReal_add_two]
    split_ifs with h
    · have hmul : 1 ≤ q * loopThresholdReal q (k + 1) := by
        have := mul_le_mul_of_nonneg_left h hq.le
        rwa [mul_one_div_cancel hq.ne'] at this
      linarith [div_le_one_of_le₀ hmul (by linarith)]
    · exact le_rfl

/-- For $q > 0$, every term of `loopThresholdReal q` is bounded above by $1$. -/
theorem loopThresholdReal_le_one {q : ℝ} (hq : 0 < q) (n : ℕ) :
    loopThresholdReal q n ≤ 1 := by
  rcases n with _ | _ | k
  · simp
  · simp
  · rw [loopThresholdReal_add_two]
    split_ifs with h
    · have hx_pos : 0 < loopThresholdReal q (k + 1) := lt_of_lt_of_le (one_div_pos.mpr hq) h
      linarith [show 0 < 1 / (q * loopThresholdReal q (k + 1)) by positivity]
    · norm_num

/-- For $q > 0$, every term of `loopThresholdSeq q` is non-negative in `EReal`. -/
theorem loopThresholdSeq_nonneg {q : ℝ} (hq : 0 < q) (n : ℕ) :
    0 ≤ loopThresholdSeq q n := by
  rcases n with _ | k
  · exact le_top
  · exact EReal.coe_nonneg.mpr (loopThresholdReal_nonneg hq (k + 1))

/-- For $0 < q < 4$ and $x > 0$, the transition map satisfies $1 - \frac{1}{q x} < x$. -/
theorem one_sub_inv_mul_lt_self {q : ℝ} (hq0 : 0 < q) (hq4 : q < 4) {x : ℝ} (hx : 0 < x) :
    1 - 1 / (q * x) < x := by
  have hqx : 0 < q * x := mul_pos hq0 hx
  have hquad : 0 < q * x ^ 2 - q * x + 1 := by
    have hsq : 0 ≤ q * (x - 1 / 2) ^ 2 := mul_nonneg hq0.le (sq_nonneg _)
    nlinarith
  have hdiff : x - (1 - 1 / (q * x)) = (q * x ^ 2 - q * x + 1) / (q * x) := by
    field_simp [hqx.ne']
    ring
  have hpos : 0 < x - (1 - 1 / (q * x)) := by
    rw [hdiff]
    exact div_pos hquad hqx
  linarith

/-- For $2 < q < 4$, the map $x \mapsto 1 - \frac{1}{q x}$ has no fixed point in $(0, +\infty)$. -/
theorem one_sub_inv_mul_ne_self {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) {x : ℝ} (hx : 0 < x) :
    1 - 1 / (q * x) ≠ x :=
  (one_sub_inv_mul_lt_self (by linarith) hq4 hx).ne

/-- Uniform positive step-drop: for $2 < q < 4$ and $\frac{1}{q} \le x \le 1$,
$x - \left(1 - \frac{1}{q x}\right) \ge \frac{4 - q}{4 q} > 0$. -/
theorem step_drop_ge_of_inv_le {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) {x : ℝ}
    (hx_ge : 1 / q ≤ x) (hx_le : x ≤ 1) :
    (4 - q) / (4 * q) ≤ x - (1 - 1 / (q * x)) := by
  have hq0 : 0 < q := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (one_div_pos.mpr hq0) hx_ge
  have h4qx : 0 < 4 * q * x := by positivity
  have h4q : (4 * q : ℝ) ≠ 0 := by positivity
  have hqx : (q * x : ℝ) ≠ 0 := by positivity
  rw [← sub_nonneg]
  have hident :
      x - (1 - 1 / (q * x)) - (4 - q) / (4 * q) =
        (4 * q * (x - 1 / 2) ^ 2 + (4 - q) * (1 - x)) / (4 * q * x) := by
    field_simp [h4q, hqx, hq0.ne', hx0.ne']
    ring
  rw [hident]
  refine div_nonneg ?_ h4qx.le
  have h1 : 0 ≤ 4 * q * (x - 1 / 2) ^ 2 := by positivity
  have h2 : 0 ≤ (4 - q) * (1 - x) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- For $2 < q < 4$, the real threshold sequence `loopThresholdReal q` is weakly decreasing. -/
theorem antitone_loopThresholdReal {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) :
    Antitone (loopThresholdReal q) := by
  have hq0 : 0 < q := by linarith
  refine antitone_nat_of_succ_le fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k =>
    rw [loopThresholdReal_add_two]
    split_ifs with h
    · have hx : 0 < loopThresholdReal q (k + 1) :=
        lt_of_lt_of_le (one_div_pos.mpr hq0) h
      exact (one_sub_inv_mul_lt_self hq0 hq4 hx).le
    · exact loopThresholdReal_nonneg hq0 (k + 1)

/-- For $2 < q < 4$, the extended-real threshold sequence `loopThresholdSeq q` is weakly
decreasing. -/
theorem antitone_loopThresholdSeq {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) :
    Antitone (loopThresholdSeq q) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  cases n with
  | zero => exact le_top
  | succ k =>
    rw [loopThresholdSeq_add_one, loopThresholdSeq_add_one, EReal.coe_le_coe_iff]
    exact antitone_loopThresholdReal hq2 hq4 (Nat.le_succ (k + 1))

private theorem loopThresholdReal_le_one_sub_mul_drop {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) :
    ∀ k : ℕ, 1 / q ≤ loopThresholdReal q (k + 1) →
      loopThresholdReal q (k + 1) ≤ 1 - (k : ℝ) * ((4 - q) / (4 * q))
  | 0, _ => by simp
  | k + 1, hk => by
    have hq0 : 0 < q := by linarith
    have hk_prev : 1 / q ≤ loopThresholdReal q (k + 1) :=
      le_trans hk (antitone_loopThresholdReal hq2 hq4 (Nat.le_succ (k + 1)))
    have hih := loopThresholdReal_le_one_sub_mul_drop hq2 hq4 k hk_prev
    have hstep : loopThresholdReal q (k + 2) =
        1 - 1 / (q * loopThresholdReal q (k + 1)) := by
      rw [loopThresholdReal_add_two]
      simp only [hk_prev, ↓reduceIte]
    have hdrop := step_drop_ge_of_inv_le hq2 hq4 hk_prev (loopThresholdReal_le_one hq0 (k + 1))
    rw [hstep, Nat.cast_add, Nat.cast_one]
    linarith

/-- For $2 < q < 4$, `loopThresholdReal q n` equals `0` for all sufficiently large $n$. -/
theorem eventually_loopThresholdReal_eq_zero {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) :
    ∀ᶠ n in Filter.atTop, loopThresholdReal q n = 0 := by
  have hq0 : 0 < q := by linarith
  set δ : ℝ := (4 - q) / (4 * q)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hlt_inv : loopThresholdReal q (K + 1) < 1 / q := by
    by_contra! hge
    have hub := loopThresholdReal_le_one_sub_mul_drop hq2 hq4 K hge
    have hmul : 1 < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
    have hx_pos : 0 < loopThresholdReal q (K + 1) :=
      lt_of_lt_of_le (one_div_pos.mpr hq0) hge
    linarith
  rw [Filter.eventually_atTop]
  refine ⟨K + 2, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hle : loopThresholdReal q (m + K + 1) ≤ loopThresholdReal q (K + 1) :=
    antitone_loopThresholdReal hq2 hq4 (by omega)
  have hnot : ¬ (1 / q ≤ loopThresholdReal q (m + K + 1)) := by linarith
  rw [show m + (K + 2) = (m + K) + 2 by omega, loopThresholdReal_add_two]
  simp only [hnot, ↓reduceIte]

/-- For $2 < q < 4$, $\lim_{n \to \infty} x_n = 0$ in $\mathbb{R}$. -/
theorem tendsto_loopThresholdReal_atTop {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) :
    Filter.Tendsto (loopThresholdReal q) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.congr'
    ((eventually_loopThresholdReal_eq_zero hq2 hq4).mono fun _ hn ↦ hn.symm)

/-- For $2 < q < 4$, $\lim_{n \to \infty} x_n = 0$ in `EReal`. -/
theorem tendsto_loopThresholdSeq_atTop {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) :
    Filter.Tendsto (loopThresholdSeq q) Filter.atTop (nhds 0) := by
  have hcoe : Filter.Tendsto (fun n ↦ (loopThresholdReal q n : EReal))
      Filter.atTop (nhds (0 : EReal)) := by
    rw [← EReal.coe_zero, EReal.tendsto_coe]
    exact tendsto_loopThresholdReal_atTop hq2 hq4
  exact hcoe.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ coe_loopThresholdReal_eq q hn⟩)

/-- Largest integer $C(q)$ such that $x_{C(q)} \ge \frac{1}{q}$ in the extended-real threshold
sequence $(x_n)_{n \ge 0}$. -/
noncomputable def maxChainLen (q : ℝ) : ℕ :=
  sSup {n : ℕ | (1 / q : EReal) ≤ loopThresholdSeq q n}

theorem maxChainLen_def (q : ℝ) :
    maxChainLen q = sSup {n : ℕ | (1 / q : EReal) ≤ loopThresholdSeq q n} := by rfl

/-- Both $1$ and $2$ belong to $\{n \in \mathbb{N} \mid \frac{1}{q} \le x_n\}$ when $2 < q$. -/
theorem one_and_two_mem_threshold_set {q : ℝ} (hq2 : 2 < q) :
    1 ∈ {n : ℕ | (1 / q : EReal) ≤ loopThresholdSeq q n} ∧
      2 ∈ {n : ℕ | (1 / q : EReal) ≤ loopThresholdSeq q n} := by
  have hq0 : 0 < q := by linarith
  have hinv_lt_half : 1 / q < 1 / 2 := by
    rw [div_lt_div_iff₀ hq0 (by norm_num)]
    linarith
  refine ⟨?_, ?_⟩
  · rw [Set.mem_ofPred_eq, loopThresholdSeq_one, ← EReal.coe_one, ← EReal.coe_div,
      EReal.coe_le_coe_iff]
    linarith
  · rw [Set.mem_ofPred_eq, show (2 : ℕ) = 1 + 1 from rfl, loopThresholdSeq_add_one,
      ← EReal.coe_one, ← EReal.coe_div, EReal.coe_le_coe_iff, loopThresholdReal_two (by linarith)]
    linarith

/-- For $2 < q < 4$, the set $\{n \in \mathbb{N} \mid \frac{1}{q} \le x_n\}$ is bounded above. -/
theorem bddAbove_threshold_set {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) :
    BddAbove {n : ℕ | (1 / q : EReal) ≤ loopThresholdSeq q n} := by
  have hq0 : 0 < q := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_loopThresholdReal_eq_zero hq2 hq4)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  by_contra! hgt
  have hn1 : 1 ≤ n := by omega
  have hnN : N ≤ n := by omega
  rw [Set.mem_ofPred_eq, ← coe_loopThresholdReal_eq q hn1, ← EReal.coe_one, ← EReal.coe_div,
    EReal.coe_le_coe_iff, hN n hnN] at hn
  linarith [one_div_pos.mpr hq0]

/-- For $2 < q < 4$, $n \le C(q)$ if and only if $\frac{1}{q} \le x_n$ in `EReal`. -/
theorem le_maxChainLen_iff {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) {n : ℕ} :
    n ≤ maxChainLen q ↔ (1 / q : EReal) ≤ loopThresholdSeq q n := by
  set S : Set ℕ := {k : ℕ | (1 / q : EReal) ≤ loopThresholdSeq q k}
  have hne : S.Nonempty := ⟨1, (one_and_two_mem_threshold_set hq2).1⟩
  have hbdd : BddAbove S := bddAbove_threshold_set hq2 hq4
  have hmem : maxChainLen q ∈ S := Nat.sSup_mem hne hbdd
  exact ⟨fun hle ↦ le_trans hmem (antitone_loopThresholdSeq hq2 hq4 hle),
    fun hn ↦ le_csSup hbdd hn⟩

/-- For $2 < q < 4$ and $n \ge 1$, $n \le C(q)$ if and only if
$\frac{1}{q} \le \mathrm{loopThresholdReal}\ q\ n$. -/
theorem le_maxChainLen_iff_loopThresholdReal {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) {n : ℕ}
    (hn : 1 ≤ n) :
    n ≤ maxChainLen q ↔ 1 / q ≤ loopThresholdReal q n := by
  rw [le_maxChainLen_iff hq2 hq4, ← coe_loopThresholdReal_eq q hn, ← EReal.coe_one,
    ← EReal.coe_div, EReal.coe_le_coe_iff]

/-- For $2 < q < 4$, the chain length $C(q)$ is at least $2$. -/
theorem two_le_maxChainLen {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) :
    2 ≤ maxChainLen q :=
  (le_maxChainLen_iff hq2 hq4).mpr (one_and_two_mem_threshold_set hq2).2

/-- For $2 < q < 4$, the threshold at $C(q)$ satisfies $x_{C(q)} \ge \frac{1}{q}$. -/
theorem inv_le_loopThresholdReal_maxChainLen {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) :
    1 / q ≤ loopThresholdReal q (maxChainLen q) := by
  have h1 : 1 ≤ maxChainLen q := le_trans (by decide : 1 ≤ 2) (two_le_maxChainLen hq2 hq4)
  exact (le_maxChainLen_iff_loopThresholdReal hq2 hq4 h1).mp le_rfl

/-- For $2 < q < 4$, every index $n > C(q)$ satisfies $x_n < \frac{1}{q}$. -/
theorem loopThresholdReal_lt_inv_of_gt {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) {n : ℕ}
    (hn : maxChainLen q < n) :
    loopThresholdReal q n < 1 / q := by
  have hn1 : 1 ≤ n := by omega
  by_contra! hge
  have hle := (le_maxChainLen_iff_loopThresholdReal hq2 hq4 hn1).mpr hge
  omega

/-- For $2 < q < 4$, every index $n \ge C(q) + 2$ satisfies
$\mathrm{loopThresholdReal}\ q\ n = 0$. -/
theorem loopThresholdReal_eq_zero_of_add_two_le {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) {n : ℕ}
    (hn : maxChainLen q + 2 ≤ n) :
    loopThresholdReal q n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnot : ¬ (1 / q ≤ loopThresholdReal q (k + maxChainLen q + 1)) :=
    not_le_of_gt (loopThresholdReal_lt_inv_of_gt hq2 hq4 (by omega))
  rw [show k + (maxChainLen q + 2) = (k + maxChainLen q) + 2 by omega, loopThresholdReal_add_two]
  simp only [hnot, ↓reduceIte]

/-- For $\frac{3 + \sqrt{5}}{2} \le q < 4$, the chain length satisfies $C(q) \ge 3$
(since $x_3 = \frac{q - 2}{q - 1} \ge \frac{1}{q} \iff q^2 - 3 q + 1 \ge 0$). -/
theorem three_le_maxChainLen_of_golden {q : ℝ} (hq_gold : (3 + Real.sqrt 5) / 2 ≤ q)
    (hq4 : q < 4) :
    3 ≤ maxChainLen q := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt_two : 2 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  have hq2 : 2 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  rw [le_maxChainLen_iff_loopThresholdReal hq2 hq4 (by decide : 1 ≤ 3),
    loopThresholdReal_three hq2.le, div_le_div_iff₀ hq0 hq1]
  have hquad : 0 ≤ q ^ 2 - 3 * q + 1 := by
    have hfac : q ^ 2 - 3 * q + 1 =
        (q - (3 + Real.sqrt 5) / 2) * (q - (3 - Real.sqrt 5) / 2) := by
      nlinarith [hsq5]
    have hpos2 : 0 ≤ q - (3 - Real.sqrt 5) / 2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hq_gold) hpos2]
  nlinarith

end ThresholdSeq

/-! ### 2. Tail entry index $\ell$ and forced alternating $\pm 1$ chains -/

section LongChain

private theorem exists_tailEntry_of_isConductorLoop {q : ℝ} {m : List ℤ}
    (hm : IsConductorLoop q m) :
    ∃ ℓ ≤ m.length - 1,
      ∀ j, ℓ ≤ j → j ≤ m.length - 1 → |contFracVal q (m.take (j + 1))| ≤ 1 := by
  refine ⟨m.length - 1, le_rfl, fun j hj1 hj2 ↦ ?_⟩
  have hjeq : j = m.length - 1 := le_antisymm hj2 hj1
  have hlen : 1 ≤ m.length := List.length_pos_of_ne_nil hm.ne_nil
  have htake : m.take (j + 1) = m := by
    rw [hjeq, Nat.sub_add_cancel hlen, List.take_length]
  rw [htake, hm.contFracVal_eq_zero, abs_zero]
  exact zero_le_one

/-- For a loop $\mathbf{m} = (m_0, \dots, m_k) \in L(q)$, the smallest non-negative integer
$\ell \le k$ such that $|c(q, \mathbf{m}_j)| \le 1$ for all $\ell \le j \le k$
(defaulting to `0` when $\mathbf{m} \notin L(q)$). -/
noncomputable def tailEntryIndex (q : ℝ) (m : List ℤ) : ℕ := by
  classical
  exact if hm : IsConductorLoop q m then
    Nat.find (exists_tailEntry_of_isConductorLoop hm)
  else
    0

theorem tailEntryIndex_of_not_isConductorLoop {q : ℝ} {m : List ℤ}
    (hm : ¬ IsConductorLoop q m) :
    tailEntryIndex q m = 0 := by
  classical
  simp only [tailEntryIndex, hm, ↓reduceDIte]

/-- The tail entry index satisfies $\mathrm{tailEntryIndex}\ q\ m \le m.\mathrm{length} - 1$. -/
theorem tailEntryIndex_le_pred_length (q : ℝ) (m : List ℤ) :
    tailEntryIndex q m ≤ m.length - 1 := by
  classical
  by_cases hm : IsConductorLoop q m
  · simp only [tailEntryIndex, hm, ↓reduceDIte]
    exact (Nat.find_spec (exists_tailEntry_of_isConductorLoop hm)).1
  · simp only [tailEntryIndex_of_not_isConductorLoop hm, Nat.zero_le]

/-- On a loop $\mathbf{m} \in L(q)$, every prefix index $j$ with
$\mathrm{tailEntryIndex}\ q\ m \le j \le m.\mathrm{length} - 1$ satisfies
$|c(q, \mathbf{m}_j)| \le 1$. -/
theorem abs_contFracVal_le_one_of_tailEntryIndex_le {q : ℝ} {m : List ℤ}
    (hm : IsConductorLoop q m) {j : ℕ} (hj_lo : tailEntryIndex q m ≤ j)
    (hj_hi : j ≤ m.length - 1) :
    |contFracVal q (m.take (j + 1))| ≤ 1 := by
  classical
  have hspec := (Nat.find_spec (exists_tailEntry_of_isConductorLoop hm)).2
  have heq : tailEntryIndex q m = Nat.find (exists_tailEntry_of_isConductorLoop hm) := by
    simp only [tailEntryIndex, hm, ↓reduceDIte]
  rw [heq] at hj_lo
  exact hspec j hj_lo hj_hi

/-- Uniqueness characterization of `tailEntryIndex q m` on a loop $\mathbf{m} \in L(q)$. -/
theorem tailEntryIndex_eq_iff {q : ℝ} {m : List ℤ} (hm : IsConductorLoop q m) (ℓ : ℕ) :
    tailEntryIndex q m = ℓ ↔
      ℓ ≤ m.length - 1 ∧
        (∀ j, ℓ ≤ j → j ≤ m.length - 1 → |contFracVal q (m.take (j + 1))| ≤ 1) ∧
        ∀ ℓ' < ℓ, ∃ j, ℓ' ≤ j ∧ j ≤ m.length - 1 ∧
          1 < |contFracVal q (m.take (j + 1))| := by
  classical
  have heq : tailEntryIndex q m = Nat.find (exists_tailEntry_of_isConductorLoop hm) := by
    simp only [tailEntryIndex, hm, ↓reduceDIte]
  rw [heq, Nat.find_eq_iff]
  constructor
  · rintro ⟨⟨hℓ_le, hℓ_ub⟩, hmin⟩
    refine ⟨hℓ_le, hℓ_ub, fun ℓ' hℓ' ↦ ?_⟩
    have hnot := hmin ℓ' hℓ'
    have hℓ'_le : ℓ' ≤ m.length - 1 := by omega
    push Not at hnot
    exact hnot hℓ'_le
  · rintro ⟨hℓ_le, hℓ_ub, hmin⟩
    refine ⟨⟨hℓ_le, hℓ_ub⟩, fun ℓ' hℓ' hP ↦ ?_⟩
    obtain ⟨j, hj1, hj2, hjgt⟩ := hmin ℓ' hℓ'
    linarith [hP.2 j hj1 hj2]

/-- When $\ell = \mathrm{tailEntryIndex}\ q\ m > 0$ on a loop $\mathbf{m} \in L(q)$, the
immediately preceding prefix $\mathbf{m}_{\ell - 1}$ satisfies
$|c(q, \mathbf{m}_{\ell - 1})| > 1$. -/
theorem one_lt_abs_contFracVal_pred_tailEntryIndex {q : ℝ} {m : List ℤ}
    (hm : IsConductorLoop q m) (hpos : 0 < tailEntryIndex q m) :
    1 < |contFracVal q (m.take (tailEntryIndex q m))| := by
  set ℓ := tailEntryIndex q m
  obtain ⟨_, hℓ_ub, hℓ_min⟩ := (tailEntryIndex_eq_iff hm ℓ).mp rfl
  obtain ⟨j, hj1, hj2, hjgt⟩ := hℓ_min (ℓ - 1) (by omega)
  have hj_lt : j < ℓ := by
    by_contra! hge
    linarith [hℓ_ub j hge hj2]
  have hjeq : j + 1 = ℓ := by omega
  rwa [hjeq] at hjgt

private theorem contFracVal_take_add_two {q : ℝ} {m : List ℤ} (hm : IsConductorPath q m)
    {i : ℕ} (hi : i < m.length - 1) :
    contFracVal q (m.take (i + 2)) =
      (m.getD (i + 1) 0 : ℝ) + 1 / (q * contFracVal q (m.take (i + 1))) := by
  have hlen : i + 1 < m.length := by omega
  have htake_cat : m.take (i + 2) = m.take (i + 1) ++ [m[i + 1]] := by
    have h := List.take_add_one (l := m) (i := i + 1)
    rwa [List.getElem?_eq_getElem hlen, Option.toList_some] at h
  have hgetD : m.getD (i + 1) 0 = m[i + 1] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  have hne : m.take (i + 1) ≠ [] := by
    simp only [ne_eq, List.take_eq_nil_iff, not_or]
    exact ⟨by omega, hm.ne_nil⟩
  have hpath2 : IsConductorPath q (m.take (i + 1) ++ [m[i + 1]]) := by
    rw [← htake_cat]
    exact hm.take (by omega)
  rw [htake_cat, hgetD, contFracVal_concat hne hpath2]

private theorem getD_ne_zero_of_nonzeroProperLoop {q : ℝ} {m : List ℤ}
    (hm : IsNonzeroProperConductorLoop q m) {k : ℕ} (hk : k < m.length) :
    m.getD k 0 ≠ 0 := by
  obtain ⟨_, _, hall⟩ := (isNonzeroProperConductorLoop_iff q m).mp hm
  have hgetD : m.getD k 0 = m[k] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  rw [hgetD]
  exact hall m[k] (List.getElem_mem hk)

/-- Single-step transition across threshold intervals: if $q > 0$, $\mathbf{m} \in L(q)$ is a
non-zero proper loop, $|c(q, \mathbf{m}_i)| > \frac{1}{q}$ lies in $(x_j, x_{j-1}]$ ($j \ge 1$),
and $|c(q, \mathbf{m}_{i+1})| \le 1$, then $m_{i+1} = -\mathrm{sgn}(c(q, \mathbf{m}_i)) \in
\{1, -1\}$, $\mathrm{sgn}(c(q, \mathbf{m}_{i+1})) = -\mathrm{sgn}(c(q, \mathbf{m}_i))$,
$0 < |c(q, \mathbf{m}_{i+1})| < 1$, $i + 2 \le m.\mathrm{length} - 1$,
$c(q, \mathbf{m}_{i+1}) = \mathrm{sgn}(c(q, \mathbf{m}_i))\left(-1 +
\frac{1}{q |c(q, \mathbf{m}_i)|}\right)$, and $|c(q, \mathbf{m}_{i+1})| \in (x_{j+1}, x_j]$. -/
theorem nonzeroProperLoop_step_of_threshold_mem {q : ℝ} (hq0 : 0 < q)
    {m : List ℤ} (hm : IsNonzeroProperConductorLoop q m) {i j : ℕ}
    (hi : i < m.length - 1) (hj1 : 1 ≤ j)
    (hci : 1 / q < |contFracVal q (m.take (i + 1))|)
    (hci1 : |contFracVal q (m.take (i + 2))| ≤ 1)
    (hlo : loopThresholdSeq q j < (↑|contFracVal q (m.take (i + 1))| : EReal))
    (hhi : (↑|contFracVal q (m.take (i + 1))| : EReal) ≤ loopThresholdSeq q (j - 1)) :
    m.getD (i + 1) 0 = -(SignType.sign (contFracVal q (m.take (i + 1))) : ℤ) ∧
      (m.getD (i + 1) 0 = 1 ∨ m.getD (i + 1) 0 = -1) ∧
      SignType.sign (contFracVal q (m.take (i + 2))) =
        -SignType.sign (contFracVal q (m.take (i + 1))) ∧
      (0 < |contFracVal q (m.take (i + 2))| ∧ |contFracVal q (m.take (i + 2))| < 1) ∧
      i + 2 ≤ m.length - 1 ∧
      contFracVal q (m.take (i + 2)) =
        (SignType.sign (contFracVal q (m.take (i + 1))) : ℝ) *
          (-1 + 1 / (q * |contFracVal q (m.take (i + 1))|)) ∧
      loopThresholdSeq q (j + 1) < (↑|contFracVal q (m.take (i + 2))| : EReal) ∧
      (↑|contFracVal q (m.take (i + 2))| : EReal) ≤ loopThresholdSeq q j := by
  obtain ⟨hloop, hlen2, _⟩ := (isNonzeroProperConductorLoop_iff q m).mp hm
  set v := contFracVal q (m.take (i + 1))
  set v' := contFracVal q (m.take (i + 2))
  set a := m.getD (i + 1) 0
  have hv_abs_pos : 0 < |v| := lt_trans (one_div_pos.mpr hq0) hci
  have hv_ne : v ≠ 0 := abs_pos.mp hv_abs_pos
  have hqv_gt_one : 1 < q * |v| := by
    have := mul_lt_mul_of_pos_left hci hq0
    rwa [mul_one_div_cancel hq0.ne'] at this
  have hinv_pos : 0 < 1 / (q * |v|) := by positivity
  have hinv_lt_one : 1 / (q * |v|) < 1 := (div_lt_one (by linarith)).mpr hqv_gt_one
  have hv'_eq : v' = (a : ℝ) + 1 / (q * v) := contFracVal_take_add_two hloop.isConductorPath hi
  have ha_ne : a ≠ 0 := getD_ne_zero_of_nonzeroProperLoop hm (by omega)
  have ha_abs_lt_two : |(a : ℝ)| < 2 := by
    have hinv_abs : |1 / (q * v)| < 1 := by
      rwa [abs_div, abs_one, abs_mul, abs_of_pos hq0]
    have ha_sub : (a : ℝ) = v' - 1 / (q * v) := by linarith
    calc |(a : ℝ)| = |v' - 1 / (q * v)| := by rw [ha_sub]
      _ ≤ |v'| + |1 / (q * v)| := abs_sub _ _
      _ < 1 + 1 := by linarith
      _ = 2 := by norm_num
  have ha_pm1 : a = 1 ∨ a = -1 := by
    have habs_int : |a| < 2 := by exact_mod_cast ha_abs_lt_two
    have hle1 := (abs_lt.mp habs_int).2
    have hge1 := (abs_lt.mp habs_int).1
    omega
  have hmain :
      a = -(SignType.sign v : ℤ) ∧
        SignType.sign v' = -SignType.sign v ∧
        v' = (SignType.sign v : ℝ) * (-1 + 1 / (q * |v|)) ∧
        |v'| = 1 - 1 / (q * |v|) := by
    rcases lt_trichotomy v 0 with hv_neg | hv_zero | hv_pos
    · have hsign_v : SignType.sign v = -1 := _root_.sign_neg hv_neg
      have hdiv_eq : 1 / (q * v) = -(1 / (q * |v|)) := by rw [abs_of_neg hv_neg]; ring
      have ha_one : a = 1 := by
        rcases ha_pm1 with ha1 | ha1
        · exact ha1
        · exfalso
          have hv'_lt : v' < -1 := by
            rw [hv'_eq, ha1, Int.cast_neg, Int.cast_one, hdiv_eq]; linarith
          linarith [(abs_le.mp hci1).1]
      have hv'_pos : 0 < v' := by rw [hv'_eq, ha_one, Int.cast_one, hdiv_eq]; linarith
      have hsign_v' : SignType.sign v' = 1 := _root_.sign_pos hv'_pos
      refine ⟨by rw [ha_one, hsign_v]; rfl, by rw [hsign_v', hsign_v]; rfl, ?_, ?_⟩
      · rw [hv'_eq, ha_one, Int.cast_one, hdiv_eq, hsign_v]
        simp only [SignType.coe_neg, SignType.coe_one]; ring
      · rw [abs_of_pos hv'_pos, hv'_eq, ha_one, Int.cast_one, hdiv_eq]; ring
    · exact (hv_ne hv_zero).elim
    · have hsign_v : SignType.sign v = 1 := _root_.sign_pos hv_pos
      have hdiv_eq : 1 / (q * v) = 1 / (q * |v|) := by rw [abs_of_pos hv_pos]
      have ha_neg_one : a = -1 := by
        rcases ha_pm1 with ha1 | ha1
        · exfalso
          have hv'_gt : 1 < v' := by rw [hv'_eq, ha1, Int.cast_one, hdiv_eq]; linarith
          linarith [(abs_le.mp hci1).2]
        · exact ha1
      have hv'_neg : v' < 0 := by
        rw [hv'_eq, ha_neg_one, Int.cast_neg, Int.cast_one, hdiv_eq]; linarith
      have hsign_v' : SignType.sign v' = -1 := _root_.sign_neg hv'_neg
      refine ⟨by rw [ha_neg_one, hsign_v]; rfl, by rw [hsign_v', hsign_v], ?_, ?_⟩
      · rw [hv'_eq, ha_neg_one, Int.cast_neg, Int.cast_one, hdiv_eq, hsign_v]
        simp only [SignType.coe_one, one_mul]
      · rw [abs_of_neg hv'_neg, hv'_eq, ha_neg_one, Int.cast_neg, Int.cast_one, hdiv_eq]; ring
  obtain ⟨ha_eq, hsign_eq, hv'_form, hv'_abs⟩ := hmain
  have hv'_pos : 0 < |v'| := by linarith
  have hv'_lt1 : |v'| < 1 := by linarith
  have hi_bound : i + 2 ≤ m.length - 1 := by
    by_contra! hgt
    have heq_len : i + 2 = m.length := by omega
    have hzero : v' = 0 := by
      change contFracVal q (m.take (i + 2)) = 0
      rw [heq_len, List.take_length, hloop.contFracVal_eq_zero]
    rw [hzero, abs_zero] at hv'_pos
    exact lt_irrefl 0 hv'_pos
  have hlo_next : loopThresholdSeq q (j + 1) < (↑|v'| : EReal) := by
    rw [← coe_loopThresholdReal_eq q (by omega : 1 ≤ j + 1), EReal.coe_lt_coe_iff,
      loopThresholdReal_succ_of_one_le q hj1]
    split_ifs with hxj
    · have hxj_lt : loopThresholdReal q j < |v| := by
        rwa [← coe_loopThresholdReal_eq q hj1, EReal.coe_lt_coe_iff] at hlo
      have hxj_pos : 0 < loopThresholdReal q j := lt_of_lt_of_le (one_div_pos.mpr hq0) hxj
      have hdiv_lt : 1 / (q * |v|) < 1 / (q * loopThresholdReal q j) :=
        one_div_lt_one_div_of_lt (mul_pos hq0 hxj_pos) (mul_lt_mul_of_pos_left hxj_lt hq0)
      linarith [hv'_abs]
    · exact hv'_pos
  have hhi_next : (↑|v'| : EReal) ≤ loopThresholdSeq q j := by
    rw [← coe_loopThresholdReal_eq q hj1, EReal.coe_le_coe_iff]
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · rw [loopThresholdReal_one]
      exact hv'_lt1.le
    · have hj_pred1 : 1 ≤ j - 1 := by omega
      have hv_le_prev : |v| ≤ loopThresholdReal q (j - 1) := by
        rwa [← coe_loopThresholdReal_eq q hj_pred1, EReal.coe_le_coe_iff] at hhi
      have hprev_ge : 1 / q ≤ loopThresholdReal q (j - 1) := le_trans hci.le hv_le_prev
      have hxj_eq : loopThresholdReal q j = 1 - 1 / (q * loopThresholdReal q (j - 1)) := by
        have hrec := loopThresholdReal_succ_of_one_le q hj_pred1
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hrec
        simp only [hprev_ge, ↓reduceIte] at hrec
        exact hrec
      have hdiv_le : 1 / (q * loopThresholdReal q (j - 1)) ≤ 1 / (q * |v|) :=
        one_div_le_one_div_of_le (mul_pos hq0 hv_abs_pos)
          (mul_le_mul_of_nonneg_left hv_le_prev hq0.le)
      linarith [hv'_abs, hxj_eq]
  exact ⟨ha_eq, ha_pm1, hsign_eq, ⟨hv'_pos, hv'_lt1⟩, hi_bound, hv'_form, hlo_next, hhi_next⟩

/-- Partition and step lemma for non-zero proper loops ($2 < q < 4$): whenever
$i < m.\mathrm{length} - 1$, $|c(q, \mathbf{m}_i)| > \frac{1}{q}$, and
$|c(q, \mathbf{m}_{i+1})| \le 1$, there exists $1 \le j \le C(q) + 1$ such that
$x_j < |c(q, \mathbf{m}_i)| \le x_{j-1}$ and the sign-flip transition to $\mathbf{m}_{i+1}$ and
$(x_{j+1}, x_j]$ holds. -/
theorem nonzeroProperLoop_step {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4)
    {m : List ℤ} (hm : IsNonzeroProperConductorLoop q m) {i : ℕ}
    (hi : i < m.length - 1)
    (hci : 1 / q < |contFracVal q (m.take (i + 1))|)
    (hci1 : |contFracVal q (m.take (i + 2))| ≤ 1) :
    ∃ j, 1 ≤ j ∧ j ≤ maxChainLen q + 1 ∧
      loopThresholdSeq q j < (↑|contFracVal q (m.take (i + 1))| : EReal) ∧
      (↑|contFracVal q (m.take (i + 1))| : EReal) ≤ loopThresholdSeq q (j - 1) ∧
      m.getD (i + 1) 0 = -(SignType.sign (contFracVal q (m.take (i + 1))) : ℤ) ∧
      (m.getD (i + 1) 0 = 1 ∨ m.getD (i + 1) 0 = -1) ∧
      SignType.sign (contFracVal q (m.take (i + 2))) =
        -SignType.sign (contFracVal q (m.take (i + 1))) ∧
      (0 < |contFracVal q (m.take (i + 2))| ∧ |contFracVal q (m.take (i + 2))| < 1) ∧
      i + 2 ≤ m.length - 1 ∧
      contFracVal q (m.take (i + 2)) =
        (SignType.sign (contFracVal q (m.take (i + 1))) : ℝ) *
          (-1 + 1 / (q * |contFracVal q (m.take (i + 1))|)) ∧
      loopThresholdSeq q (j + 1) < (↑|contFracVal q (m.take (i + 2))| : EReal) ∧
      (↑|contFracVal q (m.take (i + 2))| : EReal) ≤ loopThresholdSeq q j := by
  classical
  have htop_lt : loopThresholdSeq q (maxChainLen q + 1) <
      (↑|contFracVal q (m.take (i + 1))| : EReal) := by
    rw [← coe_loopThresholdReal_eq q (by omega : 1 ≤ maxChainLen q + 1), EReal.coe_lt_coe_iff]
    exact lt_trans (loopThresholdReal_lt_inv_of_gt hq2 hq4 (Nat.lt_succ_self _)) hci
  have hex : ∃ j, 1 ≤ j ∧
      loopThresholdSeq q j < (↑|contFracVal q (m.take (i + 1))| : EReal) :=
    ⟨maxChainLen q + 1, by omega, htop_lt⟩
  set j := Nat.find hex
  have hj1 : 1 ≤ j := (Nat.find_spec hex).1
  have hj_lt : loopThresholdSeq q j < (↑|contFracVal q (m.take (i + 1))| : EReal) :=
    (Nat.find_spec hex).2
  have hj_le : j ≤ maxChainLen q + 1 := Nat.find_min' hex ⟨by omega, htop_lt⟩
  have hj_hi : (↑|contFracVal q (m.take (i + 1))| : EReal) ≤ loopThresholdSeq q (j - 1) := by
    rcases eq_or_lt_of_le hj1 with hjeq | hj2
    · have hsub : j - 1 = 0 := by omega
      rw [hsub, loopThresholdSeq_zero]
      exact le_top
    · have hnot := Nat.find_min hex (by omega : j - 1 < j)
      exact le_of_not_gt fun hlt ↦ hnot ⟨by omega, hlt⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    nonzeroProperLoop_step_of_threshold_mem (by linarith) hm hi hj1 hci hci1 hj_lt hj_hi
  exact ⟨j, hj1, hj_le, hj_lt, hj_hi, h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem chain_step_induction {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4)
    {m : List ℤ} (hm : IsNonzeroProperConductorLoop q m)
    {i₀ j₀ : ℕ} {s : ℤ}
    (hj₀_pos : 1 ≤ j₀)
    (hi₀ : i₀ < m.length - 1)
    (hs_eq : (SignType.sign (contFracVal q (m.take (i₀ + 1))) : ℤ) = s)
    (hlo₀ : loopThresholdSeq q j₀ < (↑|contFracVal q (m.take (i₀ + 1))| : EReal))
    (hhi₀ : (↑|contFracVal q (m.take (i₀ + 1))| : EReal) ≤ loopThresholdSeq q (j₀ - 1))
    (hub : ∀ r, i₀ + 1 ≤ r → r ≤ m.length - 1 → |contFracVal q (m.take (r + 1))| ≤ 1) :
    ∀ t : ℕ, j₀ + t ≤ maxChainLen q →
      i₀ + t + 2 ≤ m.length - 1 ∧
      m.getD (i₀ + t + 1) 0 = (-1) ^ (t + 1) * s ∧
      (SignType.sign (contFracVal q (m.take (i₀ + t + 2))) : ℤ) = (-1) ^ (t + 1) * s ∧
      loopThresholdSeq q (j₀ + t + 1) < (↑|contFracVal q (m.take (i₀ + t + 2))| : EReal) ∧
      (↑|contFracVal q (m.take (i₀ + t + 2))| : EReal) ≤ loopThresholdSeq q (j₀ + t)
  | 0, hle => by
    simp only [Nat.add_zero]
    have hci : 1 / q < |contFracVal q (m.take (i₀ + 1))| := by
      have hge : 1 / q ≤ loopThresholdReal q j₀ :=
        (le_maxChainLen_iff_loopThresholdReal hq2 hq4 hj₀_pos).mp hle
      have hlt : loopThresholdReal q j₀ < |contFracVal q (m.take (i₀ + 1))| := by
        rwa [← coe_loopThresholdReal_eq q hj₀_pos, EReal.coe_lt_coe_iff] at hlo₀
      exact lt_of_le_of_lt hge hlt
    have hci1 : |contFracVal q (m.take (i₀ + 2))| ≤ 1 := hub (i₀ + 1) le_rfl (by omega)
    obtain ⟨ha_eq, _, hsign_eq, _, hi_bound, _, hlo1, hhi1⟩ :=
      nonzeroProperLoop_step_of_threshold_mem (by linarith) hm hi₀ hj₀_pos hci hci1 hlo₀ hhi₀
    have ha_final : m.getD (i₀ + 1) 0 = (-1) ^ 1 * s := by
      rw [ha_eq, hs_eq]; ring
    have hsign_int :
        (SignType.sign (contFracVal q (m.take (i₀ + 2))) : ℤ) = (-1) ^ 1 * s := by
      rw [hsign_eq, SignType.coe_neg, hs_eq]; ring
    exact ⟨hi_bound, ha_final, hsign_int, hlo1, hhi1⟩
  | t + 1, hle => by
    obtain ⟨hi_prev, _, hsign_prev, hlo_prev, hhi_prev⟩ :=
      chain_step_induction hq2 hq4 hm hj₀_pos hi₀ hs_eq hlo₀ hhi₀ hub t (by omega)
    have hj_pos : 1 ≤ j₀ + (t + 1) := by omega
    have hi_lt : i₀ + (t + 1) < m.length - 1 := by omega
    have hlo_prev' : loopThresholdSeq q (j₀ + (t + 1)) <
        (↑|contFracVal q (m.take (i₀ + (t + 1) + 1))| : EReal) := by
      simpa only [Nat.add_assoc] using hlo_prev
    have hhi_prev' : (↑|contFracVal q (m.take (i₀ + (t + 1) + 1))| : EReal) ≤
        loopThresholdSeq q (j₀ + (t + 1) - 1) := by
      have hsub : j₀ + (t + 1) - 1 = j₀ + t := by omega
      rw [hsub]
      simpa only [Nat.add_assoc] using hhi_prev
    have hci : 1 / q < |contFracVal q (m.take (i₀ + (t + 1) + 1))| := by
      have hge : 1 / q ≤ loopThresholdReal q (j₀ + (t + 1)) :=
        (le_maxChainLen_iff_loopThresholdReal hq2 hq4 hj_pos).mp hle
      have hlt : loopThresholdReal q (j₀ + (t + 1)) <
          |contFracVal q (m.take (i₀ + (t + 1) + 1))| := by
        rwa [← coe_loopThresholdReal_eq q hj_pos, EReal.coe_lt_coe_iff] at hlo_prev'
      exact lt_of_le_of_lt hge hlt
    have hci1 : |contFracVal q (m.take (i₀ + (t + 1) + 2))| ≤ 1 :=
      hub (i₀ + (t + 1) + 1) (by omega) (by omega)
    obtain ⟨ha_eq, _, hsign_eq, _, hi_bound, _, hlo_next, hhi_next⟩ :=
      nonzeroProperLoop_step_of_threshold_mem (by linarith) hm hi_lt hj_pos hci hci1
        hlo_prev' hhi_prev'
    have hsign_prev' :
        (SignType.sign (contFracVal q (m.take (i₀ + (t + 1) + 1))) : ℤ) = (-1) ^ (t + 1) * s := by
      simpa only [Nat.add_assoc] using hsign_prev
    have hpow : -((-1 : ℤ) ^ (t + 1) * s) = (-1) ^ (t + 1 + 1) * s := by
      rw [pow_succ]; ring
    have ha_final : m.getD (i₀ + (t + 1) + 1) 0 = (-1) ^ (t + 1 + 1) * s := by
      rw [ha_eq, hsign_prev', hpow]
    have hsign_final :
        (SignType.sign (contFracVal q (m.take (i₀ + (t + 1) + 2))) : ℤ) =
          (-1) ^ (t + 1 + 1) * s := by
      rw [hsign_eq, SignType.coe_neg, hsign_prev', hpow]
    exact ⟨hi_bound, ha_final, hsign_final, hlo_next, hhi_next⟩

/-- Forced alternating chain for non-zero proper loops (explicit $\ell$-binder form): if
$2 < q < 4$, $\mathbf{m} = (m_0, \dots, m_k) \in L(q)$ is a non-zero proper loop, and $\ell \le k$
is minimal such that $|c(q, \mathbf{m}_j)| \le 1$ for all $\ell \le j \le k$, then
$k \ge \ell + C(q)$ and there exists $\varepsilon \in \{1, -1\}$ such that
$m_j = (-1)^j \varepsilon$ for all $\ell \le j \le \ell + C(q) - 1$. -/
theorem long_chain_of_nonzero_proper_loop {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4)
    {m : List ℤ} (hm : IsNonzeroProperConductorLoop q m) {ℓ : ℕ}
    (hℓ_le : ℓ ≤ m.length - 1)
    (hℓ_ub : ∀ j, ℓ ≤ j → j ≤ m.length - 1 → |contFracVal q (m.take (j + 1))| ≤ 1)
    (hℓ_min : ∀ ℓ' < ℓ, ∃ j, ℓ' ≤ j ∧ j ≤ m.length - 1 ∧
      1 < |contFracVal q (m.take (j + 1))|) :
    ℓ + maxChainLen q ≤ m.length - 1 ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ j, ℓ ≤ j → j ≤ ℓ + maxChainLen q - 1 → m.getD j 0 = (-1) ^ j * ε := by
  have hC2 : 2 ≤ maxChainLen q := two_le_maxChainLen hq2 hq4
  obtain ⟨_, hlen2, _⟩ := (isNonzeroProperConductorLoop_iff q m).mp hm
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · -- Case `ℓ = 0`: `m_0 = ±1` and threshold induction starts at `j₀ = 2, i₀ = 0`.
    have hm0_nz : m.getD 0 0 ≠ 0 := getD_ne_zero_of_nonzeroProperLoop hm (by omega)
    have htake1 : m.take 1 = [m.getD 0 0] := by
      rcases m with _ | ⟨x, xs⟩; · simp at hlen2
      rfl
    have habs_m0 : |(m.getD 0 0 : ℝ)| ≤ 1 := by
      simpa only [htake1, contFracVal_singleton] using hℓ_ub 0 le_rfl (by omega)
    have hm0_pm1 : m.getD 0 0 = 1 ∨ m.getD 0 0 = -1 := by
      have habs_int : |m.getD 0 0| ≤ 1 := by exact_mod_cast habs_m0
      have h1 := (abs_le.mp habs_int).1
      have h2 := (abs_le.mp habs_int).2
      omega
    set s : ℤ := m.getD 0 0
    have hs_sign : (SignType.sign (contFracVal q (m.take 1)) : ℤ) = s := by
      rw [htake1, contFracVal_singleton]
      rcases hm0_pm1 with hs1 | hs1 <;> rw [hs1]
      · simp [_root_.sign_pos (zero_lt_one' ℝ)]
      · simp [_root_.sign_neg (by norm_num : (-1 : ℝ) < 0)]
    have habs_c0 : |contFracVal q (m.take 1)| = 1 := by
      rw [htake1, contFracVal_singleton]
      rcases hm0_pm1 with hs1 | hs1 <;> simp [hs1]
    have hlo₀ : loopThresholdSeq q 2 < (↑|contFracVal q (m.take 1)| : EReal) := by
      rw [habs_c0, ← coe_loopThresholdReal_eq q (by decide : 1 ≤ 2), EReal.coe_lt_coe_iff,
        loopThresholdReal_two (by linarith : 1 ≤ q)]
      linarith [one_div_pos.mpr (by linarith : 0 < q)]
    have hhi₀ : (↑|contFracVal q (m.take 1)| : EReal) ≤ loopThresholdSeq q 1 := by
      rw [habs_c0, loopThresholdSeq_one, EReal.coe_one]
    have hind := chain_step_induction hq2 hq4 hm (j₀ := 2) (i₀ := 0) (s := s)
      (by decide) (by omega) hs_sign hlo₀ hhi₀ (fun r _ hr ↦ hℓ_ub r (Nat.zero_le r) hr)
    have htop := (hind (maxChainLen q - 2) (by omega)).1
    refine ⟨by omega, s, hm0_pm1, fun j _ hj_hi ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · simp [s]
    · simpa only [Nat.zero_add, Nat.sub_add_cancel hj_pos] using (hind (j - 1) (by omega)).2.1
  · -- Case `ℓ > 0`: `|c(q, m_{ℓ - 1})| > 1` and threshold induction starts at `j₀ = 1, i₀ = ℓ - 1`.
    obtain ⟨r₀, hr₀_lo, hr₀_hi, hr₀_gt⟩ := hℓ_min (ℓ - 1) (by omega)
    have hr₀_eq : r₀ = ℓ - 1 := by
      by_contra! hne
      linarith [hℓ_ub r₀ (by omega) hr₀_hi]
    subst hr₀_eq
    set v₀ := contFracVal q (m.take (ℓ - 1 + 1))
    have hv₀_ne : v₀ ≠ 0 := abs_pos.mp (by linarith)
    set s : ℤ := (SignType.sign v₀ : ℤ)
    have hs_pm1 : s = 1 ∨ s = -1 := by
      rcases lt_or_gt_of_ne hv₀_ne with hv_neg | hv_pos
      · exact Or.inr (by simp [s, _root_.sign_neg hv_neg])
      · exact Or.inl (by simp [s, _root_.sign_pos hv_pos])
    have hlo₀ : loopThresholdSeq q 1 < (↑|v₀| : EReal) := by
      rwa [loopThresholdSeq_one, ← EReal.coe_one, EReal.coe_lt_coe_iff]
    have hubℓ : ∀ r, ℓ - 1 + 1 ≤ r → r ≤ m.length - 1 → |contFracVal q (m.take (r + 1))| ≤ 1 := by
      rwa [Nat.sub_add_cancel hℓ_pos]
    have hind := chain_step_induction hq2 hq4 hm (j₀ := 1) (i₀ := ℓ - 1) (s := s)
      le_rfl (by omega) rfl hlo₀ le_top hubℓ
    have htop := (hind (maxChainLen q - 1) (by omega)).1
    set ε : ℤ := (-1) ^ (ℓ + 1) * s
    have hε_pm1 : ε = 1 ∨ ε = -1 := by
      rcases Nat.even_or_odd (ℓ + 1) with heven | hodd
      · rw [show ε = (-1) ^ (ℓ + 1) * s from rfl, heven.neg_one_pow, one_mul]; exact hs_pm1
      · rw [show ε = (-1) ^ (ℓ + 1) * s from rfl, hodd.neg_one_pow, neg_one_mul]
        rcases hs_pm1 with hs1 | hs1 <;> [exact Or.inr (by omega); exact Or.inl (by omega)]
    refine ⟨by omega, ε, hε_pm1, fun j hj_lo hj_hi ↦ ?_⟩
    have hstep := (hind (j - ℓ) (by omega)).2.1
    rw [show (ℓ - 1) + (j - ℓ) + 1 = j by omega] at hstep
    have hexp : (-1 : ℤ) ^ j * ((-1 : ℤ) ^ (ℓ + 1) * s) = (-1 : ℤ) ^ (j - ℓ + 1) * s := by
      rw [← mul_assoc, ← pow_add, show j + (ℓ + 1) = 2 * ℓ + (j - ℓ + 1) by omega,
        pow_add, pow_mul]
      norm_num
    exact hstep.trans hexp.symm

/-- `List.getElem` (`m[j]`) companion form of `long_chain_of_nonzero_proper_loop`. -/
theorem long_chain_of_nonzero_proper_loop_getElem {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4)
    {m : List ℤ} (hm : IsNonzeroProperConductorLoop q m) {ℓ : ℕ}
    (hℓ_le : ℓ ≤ m.length - 1)
    (hℓ_ub : ∀ j, ℓ ≤ j → j ≤ m.length - 1 → |contFracVal q (m.take (j + 1))| ≤ 1)
    (hℓ_min : ∀ ℓ' < ℓ, ∃ j, ℓ' ≤ j ∧ j ≤ m.length - 1 ∧
      1 < |contFracVal q (m.take (j + 1))|) :
    ℓ + maxChainLen q ≤ m.length - 1 ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ (j : ℕ) (hj : j < m.length), ℓ ≤ j → j ≤ ℓ + maxChainLen q - 1 →
          m[j] = (-1) ^ j * ε := by
  obtain ⟨hbound, ε, hε, hchain⟩ :=
    long_chain_of_nonzero_proper_loop hq2 hq4 hm hℓ_le hℓ_ub hℓ_min
  refine ⟨hbound, ε, hε, fun j hj hlo hhi ↦ ?_⟩
  have hgetD : m.getD j 0 = m[j] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [← hgetD]
  exact hchain j hlo hhi

/-- Forced alternating chain specialized to `tailEntryIndex q m`: for every $2 < q < 4$ and every
non-zero proper loop $\mathbf{m} \in L(q)$, $\mathrm{tailEntryIndex}\ q\ m + C(q) \le
m.\mathrm{length} - 1$ and there exists $\varepsilon \in \{1, -1\}$ such that
$m_j = (-1)^j \varepsilon$ for all
$\mathrm{tailEntryIndex}\ q\ m \le j \le \mathrm{tailEntryIndex}\ q\ m + C(q) - 1$. -/
theorem long_chain_tailEntryIndex {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4)
    {m : List ℤ} (hm : IsNonzeroProperConductorLoop q m) :
    tailEntryIndex q m + maxChainLen q ≤ m.length - 1 ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ j, tailEntryIndex q m ≤ j → j ≤ tailEntryIndex q m + maxChainLen q - 1 →
          m.getD j 0 = (-1) ^ j * ε := by
  obtain ⟨hℓ_le, hℓ_ub, hℓ_min⟩ :=
    (tailEntryIndex_eq_iff hm.isConductorLoop (tailEntryIndex q m)).mp rfl
  exact long_chain_of_nonzero_proper_loop hq2 hq4 hm hℓ_le hℓ_ub hℓ_min

/-- `List.getElem` (`m[j]`) companion form of `long_chain_tailEntryIndex`. -/
theorem long_chain_tailEntryIndex_getElem {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4)
    {m : List ℤ} (hm : IsNonzeroProperConductorLoop q m) :
    tailEntryIndex q m + maxChainLen q ≤ m.length - 1 ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ (j : ℕ) (hj : j < m.length), tailEntryIndex q m ≤ j →
          j ≤ tailEntryIndex q m + maxChainLen q - 1 →
          m[j] = (-1) ^ j * ε := by
  obtain ⟨hℓ_le, hℓ_ub, hℓ_min⟩ :=
    (tailEntryIndex_eq_iff hm.isConductorLoop (tailEntryIndex q m)).mp rfl
  exact long_chain_of_nonzero_proper_loop_getElem hq2 hq4 hm hℓ_le hℓ_ub hℓ_min

private theorem path_and_val_step {q v w : ℝ} (hq : q ≠ 0) (hv_ne : v ≠ 0) {m : List ℤ}
    (hm_ne : m ≠ []) (hp : IsConductorPath q m) (hv : contFracVal q m = v) (a : ℤ)
    (hw : (a : ℝ) + 1 / (q * v) = w) :
    IsConductorPath q (m ++ [a]) ∧ contFracVal q (m ++ [a]) = w := by
  have hp' : IsConductorPath q (m ++ [a]) :=
    (isConductorPath_concat_iff hq hm_ne a).mpr ⟨hp, by rwa [hv]⟩
  exact ⟨hp', by rw [contFracVal_concat hm_ne hp', hv, hw]⟩

/-- Intended-domain non-vacuity witness: $q = 5 / 2 \in (2, 4)$ and
$\mathbf{m} = [1, -1, 1, -1, -2]$ is a genuine non-zero proper loop in $L(5 / 2)$. -/
theorem five_halves_nonzeroProperLoop_witness :
    (2 : ℝ) < 5 / 2 ∧ (5 / 2 : ℝ) < 4 ∧
      IsNonzeroProperConductorLoop (5 / 2) [1, -1, 1, -1, -2] := by
  have hq : (5 / 2 : ℝ) ≠ 0 := by norm_num
  have hp1 : IsConductorPath (5 / 2) [1] := isConductorPath_singleton _ 1
  have hv1 : contFracVal (5 / 2) [1] = 1 := by simp
  obtain ⟨hp2, hv2⟩ := path_and_val_step (w := -3 / 5) hq (by norm_num) (List.cons_ne_nil _ _)
    hp1 hv1 (-1) (by norm_num)
  obtain ⟨hp3, hv3⟩ := path_and_val_step (w := 1 / 3) hq (by norm_num) (List.cons_ne_nil _ _)
    hp2 hv2 1 (by norm_num)
  obtain ⟨hp4, hv4⟩ := path_and_val_step (w := 1 / 5) hq (by norm_num) (List.cons_ne_nil _ _)
    hp3 hv3 (-1) (by norm_num)
  obtain ⟨hp5, hv5⟩ := path_and_val_step (w := 0) hq (by norm_num) (List.cons_ne_nil _ _)
    hp4 hv4 (-2) (by norm_num)
  have hloop : IsConductorLoop (5 / 2) [1, -1, 1, -1, -2] :=
    (isConductorLoop_def _ _).mpr ⟨hp5, hv5⟩
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [isNonzeroProperConductorLoop_iff]
  refine ⟨hloop, by decide, ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

/-- Concrete benchmark evaluation $C(5 / 2) = 2$ ($x_2 = 3 / 5 \ge 2 / 5 > 1 / 3 = x_3$). -/
theorem maxChainLen_five_halves : maxChainLen (5 / 2) = 2 := by
  have hq2 : (2 : ℝ) < 5 / 2 := by norm_num
  have hq4 : (5 / 2 : ℝ) < 4 := by norm_num
  apply le_antisymm
  · by_contra! hgt
    have h3 : 3 ≤ maxChainLen (5 / 2) := by omega
    have hge :=
      (le_maxChainLen_iff_loopThresholdReal hq2 hq4 (by decide : 1 ≤ 3)).mp h3
    rw [loopThresholdReal_three (by norm_num : (2 : ℝ) ≤ 5 / 2)] at hge
    norm_num at hge
  · exact two_le_maxChainLen hq2 hq4

end LongChain

end Papers.arxiv_2408_10385

end
