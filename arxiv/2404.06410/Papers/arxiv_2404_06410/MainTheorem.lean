module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "The maximum
   degree of the $r$th power of a sparse random graph", arXiv:2404.06410,
   https://arxiv.org/abs/2404.06410. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06410.UpperBound
public import Papers.arxiv_2404_06410.LowerBound

/-!
# Main Asymptotic Concentration Theorem for Powers of Sparse Random Graphs

This module combines the first-moment upper-tail analysis (`UpperBound.lean`) and the
Paley–Zygmund second-moment lower-tail analysis (`LowerBound.lean`) to establish in Lean with
standard axioms the two-sided quantitative and fixed-$\varepsilon$ high-probability concentration of
the maximum degree $\Delta(G_{n,p}^r)$ of the $r$th distance power of a sparse Erdős–Rényi random
graph $G(n, p)$ around $d_* = \frac{\log n}{\log_{(r+1)} n}$ for every $c > 0$ and integer
$r \ge 2$.

## Main declarations

* **Combined quantitative rate constant**:
  `Papers.«arxiv-2404.06410».rateConst`, `Papers.«arxiv-2404.06410».rateConst_def`,
  `Papers.«arxiv-2404.06410».rateConst_pos`,
  `Papers.«arxiv-2404.06410».upperRateConst_le_rateConst`,
  `Papers.«arxiv-2404.06410».lowerRateConst_le_rateConst`.
* **Two-sided quantitative high-probability concentration**:
  `Papers.«arxiv-2404.06410».tendsto_binomialRandom_powerMaxDegree_quantitative`,
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_powerMaxDegree_quantitative`,
  `Papers.«arxiv-2404.06410».tendsto_binomialRandom_abs_div_targetDegree_sub_one_le_quantitative`,
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_abs_div_targetDegree_sub_one_le_quantitative`.
* **Main asymptotic equivalence $\Delta(G_{n,p}^r) \sim \frac{\log n}{\log_{(r+1)} n}$ w.h.p.**:
  `Papers.«arxiv-2404.06410».tendsto_binomialRandom_powerMaxDegree_sandwich`,
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_powerMaxDegree_sandwich`,
  `Papers.«arxiv-2404.06410».tendsto_binomialRandom_abs_powerMaxDegree_div_targetDegree_sub_one_le`,
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_abs_powerMaxDegree_div_targetDegree_sub_one_le`,
  `Papers.«arxiv-2404.06410».tendsto_binomialRandom_maxDegree_graphPower_asymptotic`,
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_maxDegree_graphPower_asymptotic`.
* **Intended-domain joint non-vacuity and finite graph benchmark witnesses**:
  `Papers.«arxiv-2404.06410».sparseRandom_intended_domain_witness`,
  `Papers.«arxiv-2404.06410».pathGraph4`, `Papers.«arxiv-2404.06410».pathGraph4_def`,
  `Papers.«arxiv-2404.06410».pathGraph4_adj`,
  `Papers.«arxiv-2404.06410».powerMaxDegree_pathGraph4_one`,
  `Papers.«arxiv-2404.06410».powerMaxDegree_pathGraph4_two`.

## Source correspondence

* `main.tex` (arXiv:2404.06410v1):
  - Abstract (lines 222–224) and Theorem 1 (`\label{th1}`, lines 234–236):
    `tendsto_binomialRandom_powerMaxDegree_sandwich`,
    `tendsto_sparseRandom_powerMaxDegree_sandwich`,
    `tendsto_binomialRandom_abs_powerMaxDegree_div_targetDegree_sub_one_le`,
    `tendsto_sparseRandom_abs_powerMaxDegree_div_targetDegree_sub_one_le`,
    `tendsto_binomialRandom_maxDegree_graphPower_asymptotic`,
    `tendsto_sparseRandom_maxDegree_graphPower_asymptotic`.
  - Combined quantitative synthesis of Section 2.1 (`\label{sec3.1}`, lines 323–370) and
    Section 2.2 (lines 371–399): `rateConst`,
    `tendsto_binomialRandom_powerMaxDegree_quantitative`,
    `tendsto_sparseRandom_powerMaxDegree_quantitative`,
    `tendsto_binomialRandom_abs_div_targetDegree_sub_one_le_quantitative`,
    `tendsto_sparseRandom_abs_div_targetDegree_sub_one_le_quantitative`.

## Formalization notes

* Theorem 1 (`\label{th1}`, `main.tex` lines 234–236), asserting that
  $\Delta(G_{n,p}^r) \sim \frac{\log n}{\log_{(r+1)} n}$ holds with high probability for $p = c / n$
  ($c > 0$, $r \ge 2$), holds unconditionally as stated in `arXiv:2404.06410v1`. In the intermediate
  quantitative proof steps (Section 2.1 line 328 and Section 2.2 lines 372–394), the relative error
  rate on $1 / \log_{(r+1)} n$ requires an explicit $(c, r)$-dependent factor rather than the
  unscaled constant $1$ (and the second-moment radius split occurs at distance $2r$); see
  `UpperBound.lean`, `LowerBound.lean`, and `README.md#formalization-notes` for details and
  standing-assumption
  counterexamples. Here `rateConst c r = max (upperRateConst c) (lowerRateConst c r)` provides the
  repaired two-sided quantitative rate constant.
-/

public section

namespace Papers.arxiv_2404_06410

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Probability limit and algebraic ratio helpers -/

/-- Monotone high-probability lifting along `Filter.atTop`: if `A n ⊆ B n` eventually and
`P(A n) → 1`, then `P(B n) → 1`. -/
private lemma tendsto_binomialRandom_mono_one {p : ℕ → unitInterval}
    {A B : ∀ n : ℕ, Set (SimpleGraph (Fin n))}
    (hsub : ∀ᶠ n : ℕ in atTop, A n ⊆ B n)
    (hA : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (B n)) atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hA tendsto_const_nhds
    (hsub.mono fun _ hn ↦ measureReal_mono hn (measure_ne_top _ _))
    (Eventually.of_forall fun _ ↦ measureReal_le_one)

/-- Complementary probability of a high-probability graph event tends to `0`. -/
private lemma tendsto_binomialRandom_compl_zero {p : ℕ → unitInterval}
    {A : ∀ n : ℕ, Set (SimpleGraph (Fin n))}
    (hA : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)ᶜ) atTop (nhds 0) := by
  have heq : (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)ᶜ) =
      fun n : ℕ ↦ 1 - (G(Fin n, p n)).real (A n) := by
    funext n
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hA

/-- Intersection of two high-probability graph events retains probability tending to `1`. -/
private lemma tendsto_binomialRandom_inter_one {p : ℕ → unitInterval}
    {A B : ∀ n : ℕ, Set (SimpleGraph (Fin n))}
    (hA : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) atTop (nhds 1))
    (hB : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (B n)) atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n ∩ B n)) atTop (nhds 1) := by
  have hsum := (tendsto_binomialRandom_compl_zero hA).add (tendsto_binomialRandom_compl_zero hB)
  have hcompl_inter : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n ∩ B n)ᶜ) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hsum)
      (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    rw [Set.compl_inter]
    exact measureReal_union_le (A n)ᶜ (B n)ᶜ
  have heq : (fun n : ℕ ↦ (G(Fin n, p n)).real (A n ∩ B n)) =
      fun n : ℕ ↦ 1 - (G(Fin n, p n)).real (A n ∩ B n)ᶜ := by
    funext n
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
    ring
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcompl_inter

/-- Converting a two-sided multiplicative sandwich `d * (1 - δ) ≤ x ≤ d * (1 + δ)` with `0 < d`
into the relative ratio bound `|x / d - 1| ≤ δ`. -/
private lemma abs_div_sub_one_le_of_sandwich {x d δ : ℝ} (hd : 0 < d)
    (hlo : d * (1 - δ) ≤ x) (hhi : x ≤ d * (1 + δ)) :
    |x / d - 1| ≤ δ := by
  rw [abs_le]
  constructor
  · have h1 : 1 - δ ≤ x / d := (le_div_iff₀ hd).mpr (by linarith)
    linarith
  · have h2 : x / d ≤ 1 + δ := (div_le_iff₀ hd).mpr (by linarith)
    linarith

/-! ### 2. Combined two-sided quantitative rate constant -/

/-- Explicit positive constant `max (upperRateConst c) (lowerRateConst c r)` governing the
two-sided `O_{c, r}(1 / log_{(r + 1)} n)` relative concentration rate of `powerMaxDegree G r`
around `targetDegree r n`. -/
noncomputable def rateConst (c : ℝ) (r : ℕ) : ℝ :=
  max (upperRateConst c) (lowerRateConst c r)

/-- Definitional expansion of `rateConst`. -/
theorem rateConst_def (c : ℝ) (r : ℕ) :
    rateConst c r = max (upperRateConst c) (lowerRateConst c r) := by rfl

/-- Strict positivity of `rateConst c r` for every `c : ℝ` and `r : ℕ`. -/
theorem rateConst_pos (c : ℝ) (r : ℕ) : 0 < rateConst c r := by
  rw [rateConst_def]
  exact (upperRateConst_pos c).trans_le (le_max_left _ _)

/-- `rateConst c r` dominates the upper-tail rate constant `upperRateConst c`. -/
theorem upperRateConst_le_rateConst (c : ℝ) (r : ℕ) :
    upperRateConst c ≤ rateConst c r := by
  rw [rateConst_def]
  exact le_max_left _ _

/-- `rateConst c r` dominates the lower-tail rate constant `lowerRateConst c r`. -/
theorem lowerRateConst_le_rateConst (c : ℝ) (r : ℕ) :
    lowerRateConst c r ≤ rateConst c r := by
  rw [rateConst_def]
  exact le_max_right _ _

/-! ### 3. Quantitative two-sided high-probability concentration -/

/-- Two-sided quantitative high-probability concentration of `powerMaxDegree G r` under
`G(Fin n, p n)`: for `0 < c`, `2 ≤ r`, and any edge-probability schedule `p : ℕ → unitInterval`
eventually equal to `c / n`, the probability that `powerMaxDegree G r` lies in
`(d_* (1 - rateConst c r / log_{(r+1)} n), d_* (1 + rateConst c r / log_{(r+1)} n)]` converges to
`1` as `n → ∞`. -/
theorem tendsto_binomialRandom_powerMaxDegree_quantitative
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = c / (n : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        targetDegree r n *
            (1 - rateConst c r / Real.iteratedLog (r + 1) (n : ℝ)) <
          (powerMaxDegree G r : ℝ) ∧
        (powerMaxDegree G r : ℝ) ≤
          targetDegree r n *
            (1 + rateConst c r / Real.iteratedLog (r + 1) (n : ℝ))})
      Filter.atTop (nhds 1) := by
  have hlo := tendsto_binomialRandom_powerMaxDegree_gt_quantitative hc hr hp
  have hhi := tendsto_binomialRandom_powerMaxDegree_le_quantitative hc hr
    (hp.mono fun _ h ↦ h.le)
  have hinter := tendsto_binomialRandom_inter_one hlo hhi
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_binomialRandom_mono_one ?_ hinter
  filter_upwards [hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1))] with
    n hn_exp G ⟨hG_lo, hG_hi⟩
  have htd_nn : 0 ≤ targetDegree r n := (targetDegree_pos hn_exp).le
  have hL_nn : 0 ≤ Real.iteratedLog (r + 1) (n : ℝ) := (Real.iteratedLog_pos le_rfl hn_exp).le
  have hdiv_lo :
      lowerRateConst c r / Real.iteratedLog (r + 1) (n : ℝ) ≤
        rateConst c r / Real.iteratedLog (r + 1) (n : ℝ) :=
    div_le_div_of_nonneg_right (lowerRateConst_le_rateConst c r) hL_nn
  have hdiv_hi :
      upperRateConst c / Real.iteratedLog (r + 1) (n : ℝ) ≤
        rateConst c r / Real.iteratedLog (r + 1) (n : ℝ) :=
    div_le_div_of_nonneg_right (upperRateConst_le_rateConst c r) hL_nn
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (by linarith) htd_nn).trans_lt hG_lo
  · exact hG_hi.trans (mul_le_mul_of_nonneg_left (by linarith) htd_nn)

/-- Specialization of `tendsto_binomialRandom_powerMaxDegree_quantitative` to the canonical sparse
schedule `sparseProb c hc.le` (`min (c / n) 1`). -/
theorem tendsto_sparseRandom_powerMaxDegree_quantitative
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb c hc.le n)).real {G : SimpleGraph (Fin n) |
        targetDegree r n *
            (1 - rateConst c r / Real.iteratedLog (r + 1) (n : ℝ)) <
          (powerMaxDegree G r : ℝ) ∧
        (powerMaxDegree G r : ℝ) ≤
          targetDegree r n *
            (1 + rateConst c r / Real.iteratedLog (r + 1) (n : ℝ))})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_powerMaxDegree_quantitative hc hr (eventually_coe_sparseProb hc.le)

/-- Quantitative relative-error form of two-sided concentration under `G(Fin n, p n)`:
with probability tending to `1`,
`|(powerMaxDegree G r : ℝ) / targetDegree r n - 1| ≤ rateConst c r / log_{(r+1)} n`. -/
theorem tendsto_binomialRandom_abs_div_targetDegree_sub_one_le_quantitative
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = c / (n : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        |(powerMaxDegree G r : ℝ) / targetDegree r n - 1| ≤
          rateConst c r / Real.iteratedLog (r + 1) (n : ℝ)})
      Filter.atTop (nhds 1) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_binomialRandom_mono_one ?_
    (tendsto_binomialRandom_powerMaxDegree_quantitative hc hr hp)
  filter_upwards [hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1))] with
    n hn_exp G ⟨hG_lo, hG_hi⟩
  exact abs_div_sub_one_le_of_sandwich (targetDegree_pos hn_exp) hG_lo.le hG_hi

/-- Quantitative relative-error concentration specialized to `sparseProb c hc.le`. -/
theorem tendsto_sparseRandom_abs_div_targetDegree_sub_one_le_quantitative
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb c hc.le n)).real {G : SimpleGraph (Fin n) |
        |(powerMaxDegree G r : ℝ) / targetDegree r n - 1| ≤
          rateConst c r / Real.iteratedLog (r + 1) (n : ℝ)})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_abs_div_targetDegree_sub_one_le_quantitative hc hr
    (eventually_coe_sparseProb hc.le)

/-! ### 4. Main asymptotic equivalence `Δ(G_{n,p}^r) ~ (log n) / log_{(r+1)} n` w.h.p. -/

/-- Two-sided fixed-`ε` asymptotic concentration of `powerMaxDegree G r` under `G(Fin n, p n)`:
for `0 < c`, `2 ≤ r`, any schedule `p : ℕ → unitInterval` eventually equal to `c / n`, and any
`0 < ε`, the probability that
`(1 - ε) * targetDegree r n ≤ powerMaxDegree G r ≤ (1 + ε) * targetDegree r n` converges to `1` as
`n → ∞`. -/
theorem tendsto_binomialRandom_powerMaxDegree_sandwich
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = c / (n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (1 - ε) * targetDegree r n ≤ (powerMaxDegree G r : ℝ) ∧
        (powerMaxDegree G r : ℝ) ≤ (1 + ε) * targetDegree r n})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_inter_one
    (tendsto_binomialRandom_powerMaxDegree_ge hc hr hp hε)
    (tendsto_binomialRandom_powerMaxDegree_le hc hr (hp.mono fun _ h ↦ h.le) hε)

/-- Two-sided fixed-`ε` asymptotic sandwich specialized to `sparseProb c hc.le`. -/
theorem tendsto_sparseRandom_powerMaxDegree_sandwich
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb c hc.le n)).real {G : SimpleGraph (Fin n) |
        (1 - ε) * targetDegree r n ≤ (powerMaxDegree G r : ℝ) ∧
        (powerMaxDegree G r : ℝ) ≤ (1 + ε) * targetDegree r n})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_powerMaxDegree_sandwich hc hr (eventually_coe_sparseProb hc.le) hε

/-- Asymptotic ratio concentration of `powerMaxDegree G r / targetDegree r n` around `1` under
`G(Fin n, p n)` when `(p n : ℝ) = c / n` eventually (`c > 0`, `r ≥ 2`, `ε > 0`). -/
theorem tendsto_binomialRandom_abs_powerMaxDegree_div_targetDegree_sub_one_le
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = c / (n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        |(powerMaxDegree G r : ℝ) / targetDegree r n - 1| ≤ ε})
      Filter.atTop (nhds 1) := by
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_binomialRandom_mono_one ?_
    (tendsto_binomialRandom_powerMaxDegree_sandwich hc hr hp hε)
  filter_upwards [hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1))] with
    n hn_exp G ⟨hG_lo, hG_hi⟩
  exact abs_div_sub_one_le_of_sandwich (targetDegree_pos hn_exp)
    (by linarith) (by linarith)

/-- Asymptotic ratio concentration of `powerMaxDegree G r / targetDegree r n` around `1` for the
canonical sparse schedule `sparseProb c hc.le`. -/
theorem tendsto_sparseRandom_abs_powerMaxDegree_div_targetDegree_sub_one_le
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb c hc.le n)).real {G : SimpleGraph (Fin n) |
        |(powerMaxDegree G r : ℝ) / targetDegree r n - 1| ≤ ε})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_abs_powerMaxDegree_div_targetDegree_sub_one_le hc hr
    (eventually_coe_sparseProb hc.le) hε

/-- Main asymptotic equivalence stated directly in terms of `SimpleGraph.maxDegree`,
`SimpleGraph.graphPower`, `Real.log`, and `Real.iteratedLog`: for `c > 0`, `r ≥ 2`, any schedule
`p : ℕ → unitInterval` eventually equal to `c / n`, and any `ε > 0`,
`P(|Δ(G_{n,p}^r) / ((log n) / log_{(r+1)} n) - 1| ≤ ε) → 1` as `n → ∞`. -/
theorem tendsto_binomialRandom_maxDegree_graphPower_asymptotic
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) = c / (n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        |((@SimpleGraph.maxDegree (Fin n) (G.graphPower r) inferInstance
              (Classical.decRel (G.graphPower r).Adj) : ℕ) : ℝ) /
            (Real.log (n : ℝ) / Real.iteratedLog (r + 1) (n : ℝ)) - 1| ≤ ε})
      Filter.atTop (nhds 1) := by
  simpa only [powerMaxDegree_def, targetDegree_def] using
    tendsto_binomialRandom_abs_powerMaxDegree_div_targetDegree_sub_one_le hc hr hp hε

/-- Main asymptotic equivalence on `G(Fin n, sparseProb c hc.le n)` stated directly in terms of
`SimpleGraph.maxDegree`, `SimpleGraph.graphPower`, `Real.log`, and `Real.iteratedLog`. -/
theorem tendsto_sparseRandom_maxDegree_graphPower_asymptotic
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb c hc.le n)).real {G : SimpleGraph (Fin n) |
        |((@SimpleGraph.maxDegree (Fin n) (G.graphPower r) inferInstance
              (Classical.decRel (G.graphPower r).Adj) : ℕ) : ℝ) /
            (Real.log (n : ℝ) / Real.iteratedLog (r + 1) (n : ℝ)) - 1| ≤ ε})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_maxDegree_graphPower_asymptotic hc hr
    (eventually_coe_sparseProb hc.le) hε

/-! ### 5. Intended-domain joint non-vacuity and finite graph benchmark witnesses -/

/-- Joint intended-domain non-vacuity witness at `c = 2`, `r = 2`, and `ε = 1 / 10`, verifying
simultaneously that (a) `sparseProb 2 _ n = 2 / n` eventually, (b) `targetDegree 2 n → +∞`,
(c) the `1 / 10`-relative concentration event has probability converging to `1`, and
(d) eventually there exist concrete graphs `G : SimpleGraph (Fin n)` with `1 ≤ powerMaxDegree G 2`
attaining `|(powerMaxDegree G 2 : ℝ) / targetDegree 2 n - 1| ≤ 1 / 10`. -/
theorem sparseRandom_intended_domain_witness :
    (∀ᶠ n : ℕ in Filter.atTop, (sparseProb 2 (by norm_num) n : ℝ) = 2 / (n : ℝ)) ∧
    Filter.Tendsto (targetDegree 2) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb 2 (by norm_num) n)).real {G : SimpleGraph (Fin n) |
        |(powerMaxDegree G 2 : ℝ) / targetDegree 2 n - 1| ≤ 1 / 10})
      Filter.atTop (nhds 1) ∧
    (∀ᶠ n : ℕ in Filter.atTop, ∃ G : SimpleGraph (Fin n),
      1 ≤ powerMaxDegree G 2 ∧
      |(powerMaxDegree G 2 : ℝ) / targetDegree 2 n - 1| ≤ 1 / 10) := by
  have hc : (0 : ℝ) < 2 := by norm_num
  have hr : 2 ≤ 2 := le_rfl
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have hp := eventually_coe_sparseProb hc.le
  have htd := tendsto_targetDegree_atTop (by decide : 1 ≤ 2)
  have hconc := tendsto_sparseRandom_abs_powerMaxDegree_div_targetDegree_sub_one_le hc hr hε
  refine ⟨hp, htd, hconc, ?_⟩
  have hpos_prob : ∀ᶠ n : ℕ in atTop,
      0 < (G(Fin n, sparseProb 2 hc.le n)).real {G : SimpleGraph (Fin n) |
        |(powerMaxDegree G 2 : ℝ) / targetDegree 2 n - 1| ≤ 1 / 10} :=
    hconc.eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hpos_prob, htd.eventually (eventually_ge_atTop 2)] with n hprob htd_ge
  have hne : {G : SimpleGraph (Fin n) |
      |(powerMaxDegree G 2 : ℝ) / targetDegree 2 n - 1| ≤ 1 / 10}.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, measureReal_empty] at hprob
    exact lt_irrefl 0 hprob
  obtain ⟨G, hG⟩ := hne
  rw [Set.mem_ofPred_eq] at hG
  refine ⟨G, ?_, hG⟩
  have htd_pos : 0 < targetDegree 2 n := by linarith
  have hlo : 9 / 10 ≤ (powerMaxDegree G 2 : ℝ) / targetDegree 2 n := by
    linarith [(abs_le.mp hG).1]
  have hmul : (9 / 10) * targetDegree 2 n ≤ (powerMaxDegree G 2 : ℝ) :=
    (le_div_iff₀ htd_pos).mp hlo
  have hone_le : (1 : ℝ) ≤ (powerMaxDegree G 2 : ℝ) := by linarith
  exact_mod_cast hone_le

/-- The 4-vertex path graph `0 - 1 - 2 - 3` on `Fin 4`. -/
def pathGraph4 : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4

/-- Definitional expansion of `pathGraph4`. -/
theorem pathGraph4_def : pathGraph4 = SimpleGraph.pathGraph 4 := by rfl

/-- Adjacency characterization in `pathGraph4`: `u` and `v` are adjacent iff their vertex indices
differ by `1`. -/
@[simp, grind =]
theorem pathGraph4_adj {u v : Fin 4} :
    pathGraph4.Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  rw [pathGraph4_def, SimpleGraph.pathGraph_adj]

/-- On the 4-vertex path `0 - 1 - 2 - 3`, the 1st power `pathGraph4^1 = pathGraph4` has maximum
degree `2`. -/
theorem powerMaxDegree_pathGraph4_one : powerMaxDegree pathGraph4 1 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [powerMaxDegree_le_iff]
    intro v
    rw [SimpleGraph.graphPower_one, pathGraph4_def, ← SimpleGraph.coe_neighborFinset,
      Set.ncard_coe_finset]
    fin_cases v <;> decide
  · refine le_trans ?_ (ncard_neighborSet_graphPower_le_powerMaxDegree pathGraph4 1 1)
    rw [SimpleGraph.graphPower_one]
    have hsub : ({(0 : Fin 4), 2} : Set (Fin 4)) ⊆ pathGraph4.neighborSet 1 := by
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl <;> simp
    have hcard : ({(0 : Fin 4), 2} : Set (Fin 4)).ncard = 2 := by
      rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_singleton]
    exact hcard.symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite _))

/-- On the 4-vertex path `0 - 1 - 2 - 3`, the 2nd distance power `pathGraph4^2` has maximum degree
`3` (attained at internal vertices `1` and `2`, whereas endpoints `0` and `3` remain at distance
`3 > 2`). -/
theorem powerMaxDegree_pathGraph4_two : powerMaxDegree pathGraph4 2 = 3 := by
  refine le_antisymm ?_ ?_
  · have hlt := powerMaxDegree_lt_card pathGraph4 2
    rw [Fintype.card_fin] at hlt
    omega
  · refine le_trans ?_ (ncard_neighborSet_graphPower_le_powerMaxDegree pathGraph4 2 1)
    have hsub : ({(0 : Fin 4), 2, 3} : Set (Fin 4)) ⊆
        (pathGraph4.graphPower 2).neighborSet 1 := by
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.graphPower_adj]
      rcases hu with rfl | rfl | rfl
      · refine ⟨by decide, ?_⟩
        have hadj : pathGraph4.Adj 1 0 := by simp
        exact (pathGraph4.edist_le hadj.toWalk).trans (by simp)
      · refine ⟨by decide, ?_⟩
        have hadj : pathGraph4.Adj 1 2 := by simp
        exact (pathGraph4.edist_le hadj.toWalk).trans (by simp)
      · refine ⟨by decide, ?_⟩
        let w : pathGraph4.Walk 1 3 :=
          SimpleGraph.Walk.cons (by simp : pathGraph4.Adj 1 2)
            (SimpleGraph.Walk.cons (by simp : pathGraph4.Adj 2 3) SimpleGraph.Walk.nil)
        exact (pathGraph4.edist_le w).trans (by simp [w])
    have hcard : ({(0 : Fin 4), 2, 3} : Set (Fin 4)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_singleton]
    exact hcard.symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite _))

end Papers.arxiv_2404_06410
