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

public import Papers.arxiv_2404_06410.IteratedLogEstimates
public import Papers.arxiv_2404_06410.SphereExploration

/-!
# Asymptotic Upper Bound on the Maximum Degree of Sparse Random Graph Powers

This module formalizes under standard Lean axioms the single-vertex and union-bound degree tail
inequalities, the quantitative high-probability upper bound on the maximum degree $\Delta(G^r)$ of
the $r$th distance power of a sparse Erdős–Rényi random graph $G(n, p)$ for $r \ge 2$ and
$p \le c / n$, the fixed-$\varepsilon$ asymptotic upper bound, and the standing-assumption
counterexample showing that the unscaled lower-tail perturbation $1 - 1 / \log_{(r+1)} n$ has
probability tending to $0$ when $c = e^{-6}$.

## Main declarations

* `Papers.«arxiv-2404.06410».binomialRandom_real_ncard_neighborSet_graphPower_eq_le_exp_iteratedLog`
  — single-vertex finite-$n$ upper bound
  $\mathbb{P}(|N_{G^r}(v)| = d) \le (d + 1)^r \exp(d (\log(e c) + 2 - \log_{(r)} d))$
  for $p \le c / |V|$, $r \ge 1$, and $d \ge \exp^{(r)}(2)$.
* `Papers.«arxiv-2404.06410».binomialRandom_real_powerMaxDegree_ge_le_sum`:
  union-bound upper tail inequality bounding $\mathbb{P}(\Delta(G^r) \ge d_0)$ on `Fin n` by
  $n \sum_{d = d_0}^{n - 1} (d + 1)^r \exp(d (\log(e c) + 2 - \log_{(r)} d))$.
* `Papers.«arxiv-2404.06410».upperRateConst`, `Papers.«arxiv-2404.06410».upperRateConst_def`,
  `Papers.«arxiv-2404.06410».upperRateConst_pos`: explicit rate constant
  $K(c) = |\log c| + 6 > 0$ governing the quantitative upper-tail relative error
  $K(c) / \log_{(r+1)} n$.
* `Papers.«arxiv-2404.06410».tendsto_binomialRandom_powerMaxDegree_le_quantitative`,
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_powerMaxDegree_le_quantitative`:
  for $c > 0$, $r \ge 2$, and eventually $p_n \le c / n$,
  $\mathbb{P}(\Delta(G^r) \le d_* (1 + K(c) / \log_{(r+1)} n)) \to 1$ as $n \to \infty$.
* `Papers.«arxiv-2404.06410».tendsto_binomialRandom_powerMaxDegree_le`,
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_powerMaxDegree_le`:
  for every fixed $\varepsilon > 0$, $\mathbb{P}(\Delta(G^r) \le (1 + \varepsilon) d_*) \to 1$.
* `Papers.«arxiv-2404.06410».tendsto_sparseRandom_powerMaxDegree_ge_unscaled_sub_zero`,
  `Papers.«arxiv-2404.06410».tendsto_sparseRandom_powerMaxDegree_lt_unscaled_sub_one`:
  at $c = e^{-6} > 0$, for every $r \ge 2$,
  $\mathbb{P}(\Delta(G^r) \ge d_* (1 - 1 / \log_{(r+1)} n)) \to 0$ (and the strict reverse
  inequality holds with probability tending to $1$).

## Source correspondence

* `main.tex`:
  - Section 2.1 (`\label{sec3.1}`, lines 323–370):
    - Single-vertex degree tail bound (lines 355–366):
      `binomialRandom_real_ncard_neighborSet_graphPower_eq_le_exp_iteratedLog`.
    - Vertex union bound over $v \in [n]$ (lines 368–369):
      `binomialRandom_real_powerMaxDegree_ge_le_sum`.
    - Quantitative and fixed-$\varepsilon$ high-probability upper bounds on $\Delta(G^r)$
      (lines 328, 355–370): `upperRateConst`,
      `tendsto_binomialRandom_powerMaxDegree_le_quantitative`,
      `tendsto_binomialRandom_powerMaxDegree_le`.

## Formalization notes

* In `main.tex` (arXiv:2404.06410v1, Section 2.1 line 328 and
  Section 2.2 lines 372–378), the authors set the unscaled rate $\varepsilon = 1 / \log_{(r+1)} n$
  independent of $c > 0$ and assert in Section 2.2 that $\Delta(G^r) \ge d_*(1 - \varepsilon)$
  holds with high probability because
  $\exp(-d_*(1 - \varepsilon)\log_{(r)}(d_*(1 - \varepsilon)) + \mathcal{O}(d_*)) \ge
  n^{-(1 - \varepsilon / 2)}$. However, $d_* \varepsilon \log_{(r)} d_* \sim d_*$ has the same
  order $\Theta(d_*)$ as the $d \log c$ term absorbed into $\mathcal{O}(d_*)$: for small positive
  constants such as $c = e^{-6}$, the negative linear drift $d \log c = -6 d$ dominates $+d_*$.
  Theorem `tendsto_sparseRandom_powerMaxDegree_ge_unscaled_sub_zero` verifies that under all
  standing assumptions of the paper ($p = c / n$, $c = e^{-6} > 0$, $r \ge 2$), the event
  $\Delta(G^r) \ge d_*(1 - 1 / \log_{(r+1)} n)$ in fact has probability converging to $0$ as
  $n \to \infty$. On the upper-bound side, `upperRateConst c = |\log c| + 6` supplies the explicit
  $c$-dependent constant ensuring $\Delta(G^r) \le d_*(1 + K(c) / \log_{(r+1)} n)$ with high
  probability for every $c > 0$.
-/

public section

namespace Papers.arxiv_2404_06410

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal ProbabilityTheory Topology

/-! ### 1. Elementary logarithmic, geometric-series, and probability limit helpers -/

/-- Elementary bound `Real.log x ≤ 2 * √x` for every `x > 0`. -/
private lemma log_le_two_mul_sqrt_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * √x := by
  have hs_pos : 0 < √x := Real.sqrt_pos.mpr hx
  have hsq : √x * √x = x := Real.mul_self_sqrt hx.le
  have hlog : Real.log x = 2 * Real.log √x := by
    conv_lhs => rw [← hsq, Real.log_mul hs_pos.ne' hs_pos.ne']
    ring
  linarith [Real.log_le_sub_one_of_pos hs_pos]

/-- Explicit sublinear logarithm domination: for `C ≥ 0` and any natural number `d` satisfying
`max 1 ((8 * C) ^ 2) ≤ d`, one has `C * Real.log (d + 1) ≤ d / 2`. -/
private lemma mul_log_nat_add_one_le_half {C : ℝ} (hC : 0 ≤ C) {d : ℕ}
    (hd : max 1 ((8 * C) ^ 2) ≤ (d : ℝ)) :
    C * Real.log ((d + 1 : ℕ) : ℝ) ≤ (d : ℝ) / 2 := by
  have hd1 : 1 ≤ (d : ℝ) := (le_max_left _ _).trans hd
  have hdC : (8 * C) ^ 2 ≤ (d : ℝ) := (le_max_right _ _).trans hd
  have hs_nn : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  have hs_sq : √(d : ℝ) * √(d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (by linarith)
  have h8C_le : 8 * C ≤ √(d : ℝ) := by nlinarith
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
  have ht_nn : 0 ≤ √(((d + 1 : ℕ) : ℝ)) := Real.sqrt_nonneg _
  have ht_sq : √(((d + 1 : ℕ) : ℝ)) * √(((d + 1 : ℕ) : ℝ)) = ((d + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt hd1_pos.le
  have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ 4 * (d : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have ht_le : √(((d + 1 : ℕ) : ℝ)) ≤ 2 * √(d : ℝ) := by nlinarith
  have hlog_le : Real.log ((d + 1 : ℕ) : ℝ) ≤ 4 * √(d : ℝ) :=
    (log_le_two_mul_sqrt_of_pos hd1_pos).trans (by linarith)
  have hmul : C * Real.log ((d + 1 : ℕ) : ℝ) ≤ 4 * C * √(d : ℝ) := by
    calc
      C * Real.log ((d + 1 : ℕ) : ℝ) ≤ C * (4 * √(d : ℝ)) := mul_le_mul_of_nonneg_left hlog_le hC
      _ = 4 * C * √(d : ℝ) := by ring
  nlinarith

/-- Finite geometric series bound `∑ j ∈ Finset.range N, q ^ j ≤ 2` whenever `0 ≤ q ≤ 1 / 2`. -/
private lemma sum_range_pow_le_two {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    ∀ N : ℕ, ∑ j ∈ Finset.range N, q ^ j ≤ 2
  | 0 => by simp
  | N + 1 => by
    have ih := sum_range_pow_le_two hq0 hq N
    have hnn : 0 ≤ ∑ j ∈ Finset.range N, q ^ j := Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _
    rw [Finset.sum_range_succ']
    have hfactor : (∑ j ∈ Finset.range N, q ^ (j + 1)) = q * ∑ j ∈ Finset.range N, q ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
    rw [hfactor, pow_zero]
    nlinarith

/-- Finite exponential tail sum bound: if `1 ≤ α`, then for any `d₀, m : ℕ`,
`∑ d ∈ Finset.Icc d₀ m, Real.exp (-(d : ℝ) * α) ≤ 2 * Real.exp (-(d₀ : ℝ) * α)`. -/
private lemma sum_Icc_exp_neg_mul_le {α : ℝ} (hα : 1 ≤ α) (d₀ m : ℕ) :
    (∑ d ∈ Finset.Icc d₀ m, Real.exp (-(d : ℝ) * α)) ≤ 2 * Real.exp (-(d₀ : ℝ) * α) := by
  by_cases hle : d₀ ≤ m
  · let q : ℝ := Real.exp (-α)
    have hq0 : 0 ≤ q := (Real.exp_pos _).le
    have hq_half : q ≤ 1 / 2 := by
      have hexp : 2 ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
      dsimp only [q]
      rw [Real.exp_neg]
      calc
        (Real.exp α)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp
        _ = 1 / 2 := by norm_num
    have hbij : (∑ d ∈ Finset.Icc d₀ m, Real.exp (-(d : ℝ) * α)) =
        ∑ j ∈ Finset.range (m - d₀ + 1), Real.exp (-(d₀ : ℝ) * α) * q ^ j := by
      refine Finset.sum_bij (fun d _ ↦ d - d₀)
        (fun d hd ↦ by
          obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
          rw [Finset.mem_range]
          omega)
        (fun d₁ hd₁ d₂ hd₂ heq ↦ by
          obtain ⟨h1, _⟩ := Finset.mem_Icc.mp hd₁
          obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hd₂
          omega)
        (fun j hj ↦ ⟨d₀ + j, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
          by omega⟩)
        (fun d hd ↦ ?_)
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      have hd_eq : (d : ℝ) = (d₀ : ℝ) + ((d - d₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : d = _)
      dsimp only [q]
      rw [hd_eq, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hbij, ← Finset.mul_sum]
    calc
      Real.exp (-(d₀ : ℝ) * α) * (∑ j ∈ Finset.range (m - d₀ + 1), q ^ j)
        ≤ Real.exp (-(d₀ : ℝ) * α) * 2 :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_two hq0 hq_half _) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(d₀ : ℝ) * α) := mul_comm _ _
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
    positivity

/-- Complement-probability convergence helper on `G(Fin n, p n)`: if the complementary event `B n`
has probability tending to `0`, then `A n = (B n)ᶜ` has probability tending to `1`. -/
private lemma tendsto_binomialRandom_one_of_compl_zero {p : ℕ → unitInterval}
    {A B : ∀ n : ℕ, Set (SimpleGraph (Fin n))} (hAB : ∀ n : ℕ, A n = (B n)ᶜ)
    (hB : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (B n)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) atTop (nhds 1) := by
  have heq : (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) =
      fun n : ℕ ↦ 1 - (G(Fin n, p n)).real (B n) := by
    funext n
    rw [hAB n, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
  rw [heq]
  simpa using tendsto_const_nhds.sub hB

/-- If `f : ℕ → ℝ` diverges to `+∞`, then `C * Real.exp (-f n) → 0` as `n → +∞`. -/
private lemma tendsto_const_mul_exp_neg_atTop (C : ℝ) {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ ↦ C * Real.exp (-f n)) atTop (nhds 0) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-f n)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hf)
  simpa using tendsto_const_nhds.mul hexp

/-! ### 2. Single-vertex and union-bound degree tail inequalities -/

/-- Finite-`n` exponential upper bound on the probability that a fixed vertex `v` has degree `d` in
`G.graphPower r`: for `1 ≤ |V|`, `0 < c`, `p ≤ c / |V|`, `1 ≤ r`, and `d ≥ exp^{(r)}(2)`,
`P(|N_{G^r}(v)| = d) ≤ (d + 1)^r * exp (d * (log (e * c) + 2 - log_{(r)} d))`. -/
theorem binomialRandom_real_ncard_neighborSet_graphPower_eq_le_exp_iteratedLog
    {V : Type*} [Fintype V] (hV : 1 ≤ Fintype.card V) (v : V) (p : unitInterval)
    {c : ℝ} (hc : 0 < c) (hp : (p : ℝ) ≤ c / (Fintype.card V : ℝ))
    {r d : ℕ} (hr : 1 ≤ r) (hd : Real.iteratedExp r 2 ≤ (d : ℝ)) :
    (G(V, p)).real {G : SimpleGraph V | ((G.graphPower r).neighborSet v).ncard = d} ≤
      ((d + 1 : ℕ) : ℝ) ^ r *
        Real.exp ((d : ℝ) * (Real.log (Real.exp 1 * c) + 2 - Real.iteratedLog r (d : ℝ))) := by
  have hent : ∀ ℓ : ℕ → ℕ, ℓ 0 = 1 → ∑ t ∈ Finset.Icc 1 r, ℓ t = d →
      (∀ t ∈ Finset.Icc 1 (r - 1), ℓ t = 0 → ℓ (t + 1) = 0) →
      (d : ℝ) * Real.iteratedLog r (d : ℝ) - 2 * (d : ℝ) ≤
        ∑ t ∈ Finset.Icc 1 r, (ℓ t : ℝ) * Real.log ((ℓ t : ℝ) / (ℓ (t - 1) : ℝ)) := by
    intro ℓ hℓ0 hsum hval
    have hprof : IsValidLayerProfile r d ℓ := isValidLayerProfile_iff.mpr ⟨hℓ0, hsum, hval⟩
    rw [← layerEntropy_def]
    exact layerEntropy_ge_mul_iteratedLog_sub hr hd hprof
  have hle := binomialRandom_real_ncard_neighborSet_graphPower_eq_le hV v p hc hp hent
  have hexp_eq :
      (d : ℝ) * Real.log (Real.exp 1 * c) -
          ((d : ℝ) * Real.iteratedLog r (d : ℝ) - 2 * (d : ℝ)) =
        (d : ℝ) * (Real.log (Real.exp 1 * c) + 2 - Real.iteratedLog r (d : ℝ)) := by ring
  rwa [hexp_eq] at hle

/-- Union-bound upper tail inequality for the maximum degree `powerMaxDegree G r` on `Fin n`:
for `1 ≤ n`, `0 < c`, `p ≤ c / n`, `1 ≤ r`, and `d₀ ≥ exp^{(r)}(2)`, the probability that
`d₀ ≤ powerMaxDegree G r` is bounded above by `n` times the sum over `d ∈ [d₀, n - 1]` of the
single-vertex iterated-logarithm tail bound. -/
theorem binomialRandom_real_powerMaxDegree_ge_le_sum
    {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {c : ℝ} (hc : 0 < c)
    (hp : (p : ℝ) ≤ c / (n : ℝ)) {r d₀ : ℕ} (hr : 1 ≤ r)
    (hd₀ : Real.iteratedExp r 2 ≤ (d₀ : ℝ)) :
    (G(Fin n, p)).real {G : SimpleGraph (Fin n) | d₀ ≤ powerMaxDegree G r} ≤
      (n : ℝ) * ∑ d ∈ Finset.Icc d₀ (n - 1),
        ((d + 1 : ℕ) : ℝ) ^ r *
          Real.exp ((d : ℝ) * (Real.log (Real.exp 1 * c) + 2 - Real.iteratedLog r (d : ℝ))) := by
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hsub : {G : SimpleGraph (Fin n) | d₀ ≤ powerMaxDegree G r} ⊆
      ⋃ v ∈ (Finset.univ : Finset (Fin n)), ⋃ d ∈ Finset.Icc d₀ (n - 1),
        {G : SimpleGraph (Fin n) | ((G.graphPower r).neighborSet v).ncard = d} := by
    intro G hG
    rw [Set.mem_ofPred_eq] at hG
    obtain ⟨v, hv⟩ := exists_ncard_neighborSet_graphPower_eq_powerMaxDegree G r
    have hlt : powerMaxDegree G r < n := by
      simpa [Fintype.card_fin] using powerMaxDegree_lt_card G r
    have hd_mem : powerMaxDegree G r ∈ Finset.Icc d₀ (n - 1) :=
      Finset.mem_Icc.mpr ⟨hG, by omega⟩
    exact Set.mem_biUnion (Finset.mem_univ v) (Set.mem_biUnion hd_mem hv.symm)
  have hV : 1 ≤ Fintype.card (Fin n) := by simpa [Fintype.card_fin] using hn
  have hpV : (p : ℝ) ≤ c / (Fintype.card (Fin n) : ℝ) := by simpa [Fintype.card_fin] using hp
  let term : ℕ → ℝ := fun d ↦
    ((d + 1 : ℕ) : ℝ) ^ r *
      Real.exp ((d : ℝ) * (Real.log (Real.exp 1 * c) + 2 - Real.iteratedLog r (d : ℝ)))
  have hv_le : ∀ v ∈ (Finset.univ : Finset (Fin n)),
      (G(Fin n, p)).real (⋃ d ∈ Finset.Icc d₀ (n - 1),
        {G : SimpleGraph (Fin n) | ((G.graphPower r).neighborSet v).ncard = d}) ≤
      ∑ d ∈ Finset.Icc d₀ (n - 1), term d := by
    intro v _
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    have hd_ge : Real.iteratedExp r 2 ≤ (d : ℝ) :=
      hd₀.trans (by exact_mod_cast (Finset.mem_Icc.mp hd).1)
    exact binomialRandom_real_ncard_neighborSet_graphPower_eq_le_exp_iteratedLog
      hV v p hc hpV hr hd_ge
  calc
    (G(Fin n, p)).real {G : SimpleGraph (Fin n) | d₀ ≤ powerMaxDegree G r}
      ≤ (G(Fin n, p)).real (⋃ v ∈ (Finset.univ : Finset (Fin n)), ⋃ d ∈ Finset.Icc d₀ (n - 1),
          {G : SimpleGraph (Fin n) | ((G.graphPower r).neighborSet v).ncard = d}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin n)),
          (G(Fin n, p)).real (⋃ d ∈ Finset.Icc d₀ (n - 1),
            {G : SimpleGraph (Fin n) | ((G.graphPower r).neighborSet v).ncard = d}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)), ∑ d ∈ Finset.Icc d₀ (n - 1), term d :=
        Finset.sum_le_sum hv_le
    _ = (n : ℝ) * ∑ d ∈ Finset.Icc d₀ (n - 1), term d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Pointwise geometric-tail master bound: when every `d ≥ d₀` satisfies
`M ≤ Real.iteratedLog r d` and `(r : ℝ) * Real.log (d + 1) ≤ d / 2`, with decay rate
`α ≥ 1` bounded by `M - (Real.log (e * c) + 5 / 2)` and `(d₀ : ℝ) * α ≥ Real.log n + β`, the upper
tail probability `P(d₀ ≤ powerMaxDegree G r)` is at most `2 * exp (-β)`. -/
private lemma binomialRandom_real_powerMaxDegree_ge_le_two_mul_exp
    {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {c : ℝ} (hc : 0 < c)
    (hp : (p : ℝ) ≤ c / (n : ℝ)) {r d₀ : ℕ} (hr : 1 ≤ r)
    (hd₀_exp : Real.iteratedExp r 2 ≤ (d₀ : ℝ))
    (hd₀_lin : max 1 ((8 * (r : ℝ)) ^ 2) ≤ (d₀ : ℝ))
    {M α β : ℝ} (hM : ∀ d : ℕ, d₀ ≤ d → M ≤ Real.iteratedLog r (d : ℝ))
    (hα_le : α ≤ M - (Real.log (Real.exp 1 * c) + 5 / 2)) (hα1 : 1 ≤ α)
    (hprod : Real.log (n : ℝ) + β ≤ (d₀ : ℝ) * α) :
    (G(Fin n, p)).real {G : SimpleGraph (Fin n) | d₀ ≤ powerMaxDegree G r} ≤
      2 * Real.exp (-β) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_bound := binomialRandom_real_powerMaxDegree_ge_le_sum hn p hc hp hr hd₀_exp
  have hterm_le : ∀ d ∈ Finset.Icc d₀ (n - 1),
      ((d + 1 : ℕ) : ℝ) ^ r *
          Real.exp ((d : ℝ) * (Real.log (Real.exp 1 * c) + 2 - Real.iteratedLog r (d : ℝ))) ≤
        Real.exp (-(d : ℝ) * α) := by
    intro d hd
    have hd0_le : d₀ ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_real : (d₀ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0_le
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
    have hpow_eq : ((d + 1 : ℕ) : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log ((d + 1 : ℕ) : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hd1_pos]
    have hlog_le : (r : ℝ) * Real.log ((d + 1 : ℕ) : ℝ) ≤ (d : ℝ) / 2 :=
      mul_log_nat_add_one_le_half (Nat.cast_nonneg r) (hd₀_lin.trans hd_real)
    have hiter_ge : M ≤ Real.iteratedLog r (d : ℝ) := hM d hd0_le
    have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [hpow_eq, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (d : ℝ) * (Real.log (Real.exp 1 * c) + 2 - Real.iteratedLog r (d : ℝ)) ≤
        (d : ℝ) * (Real.log (Real.exp 1 * c) + 2 - M) :=
      mul_le_mul_of_nonneg_left (by linarith) hd_nn
    have h2 : (d : ℝ) * α ≤ (d : ℝ) * (M - (Real.log (Real.exp 1 * c) + 5 / 2)) :=
      mul_le_mul_of_nonneg_left hα_le hd_nn
    linarith
  have hgeom : (∑ d ∈ Finset.Icc d₀ (n - 1),
      ((d + 1 : ℕ) : ℝ) ^ r *
        Real.exp ((d : ℝ) * (Real.log (Real.exp 1 * c) + 2 - Real.iteratedLog r (d : ℝ)))) ≤
      2 * Real.exp (-Real.log (n : ℝ) - β) := by
    calc
      (∑ d ∈ Finset.Icc d₀ (n - 1),
          ((d + 1 : ℕ) : ℝ) ^ r *
            Real.exp ((d : ℝ) * (Real.log (Real.exp 1 * c) + 2 - Real.iteratedLog r (d : ℝ))))
        ≤ ∑ d ∈ Finset.Icc d₀ (n - 1), Real.exp (-(d : ℝ) * α) := Finset.sum_le_sum hterm_le
      _ ≤ 2 * Real.exp (-(d₀ : ℝ) * α) := sum_Icc_exp_neg_mul_le hα1 d₀ (n - 1)
      _ ≤ 2 * Real.exp (-Real.log (n : ℝ) - β) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  calc
    (G(Fin n, p)).real {G : SimpleGraph (Fin n) | d₀ ≤ powerMaxDegree G r}
      ≤ (n : ℝ) * (2 * Real.exp (-Real.log (n : ℝ) - β)) :=
        hsum_bound.trans (mul_le_mul_of_nonneg_left hgeom hn_pos.le)
    _ = 2 * (Real.exp (Real.log (n : ℝ)) * Real.exp (-Real.log (n : ℝ) - β)) := by
        rw [Real.exp_log hn_pos]
        ring
    _ = 2 * Real.exp (-β) := by
        rw [← Real.exp_add]
        ring_nf

/-! ### 3. Quantitative and fixed-`ε` asymptotic upper bounds -/

/-- Explicit positive constant `|log c| + 6` governing the second-order upper-bound rate
`upperRateConst c / log_{(r + 1)} n` for the maximum degree of `G(n, p)^r` when `p ≤ c / n`. -/
noncomputable def upperRateConst (c : ℝ) : ℝ := |Real.log c| + 6

/-- Definitional expansion of `upperRateConst`. -/
theorem upperRateConst_def (c : ℝ) : upperRateConst c = |Real.log c| + 6 := by rfl

/-- Strict positivity of `upperRateConst c` for every `c : ℝ`. -/
theorem upperRateConst_pos (c : ℝ) : 0 < upperRateConst c := by
  rw [upperRateConst_def]
  have hnn : 0 ≤ |Real.log c| := abs_nonneg _
  linarith

/-- Quantitative high-probability upper bound on the maximum degree of the `r`th power of `G(n, p)`:
for `0 < c`, `2 ≤ r`, and any probability schedule `p : ℕ → unitInterval` eventually satisfying
`p n ≤ c / n`, the probability that
`powerMaxDegree G r ≤ targetDegree r n * (1 + upperRateConst c / log_{(r + 1)} n)` converges to `1`
as `n → ∞`. -/
theorem tendsto_binomialRandom_powerMaxDegree_le_quantitative
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ c / (n : ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (powerMaxDegree G r : ℝ) ≤
          targetDegree r n *
            (1 + upperRateConst c / Real.iteratedLog (r + 1) (n : ℝ))})
      Filter.atTop (nhds 1) := by
  set K : ℝ := upperRateConst c
  have hK_def : K = |Real.log c| + 6 := upperRateConst_def c
  have hK_pos : 0 < K := upperRateConst_pos c
  let L : ℕ → ℝ := fun n ↦ Real.iteratedLog (r + 1) (n : ℝ)
  let x : ℕ → ℝ := fun n ↦ targetDegree r n * (1 + K / L n)
  let A : ∀ n : ℕ, Set (SimpleGraph (Fin n)) :=
    fun n ↦ {G | (powerMaxDegree G r : ℝ) ≤ x n}
  let B : ∀ n : ℕ, Set (SimpleGraph (Fin n)) :=
    fun n ↦ {G | x n < (powerMaxDegree G r : ℝ)}
  refine tendsto_binomialRandom_one_of_compl_zero (A := A) (B := B)
    (fun n ↦ by ext G; simp [A, B, not_lt]) ?_
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htd : Tendsto (targetDegree r) atTop atTop := tendsto_targetDegree_atTop (by omega)
  have hL : Tendsto L atTop atTop := (Real.tendsto_iteratedLog_atTop (r + 1)).comp hcast
  have hev : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, p n)).real (B n) ≤ 2 * Real.exp (-targetDegree r n) := by
    filter_upwards [
      hp,
      eventually_ge_atTop 1,
      hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
      htd.eventually (eventually_ge_atTop (Real.iteratedExp r 2)),
      htd.eventually (eventually_ge_atTop (max 1 ((8 * (r : ℝ)) ^ 2))),
      eventually_iteratedLog_targetDegree_ge hr (by norm_num : (0 : ℝ) < 1 / 2),
      hL.eventually (eventually_ge_atTop (max (K - 1) (K * (K - 2))))
    ] with n hpn hn1 hn_exp htd_exp htd_lin htd_iter hL_ge
    have htd_pos : 0 < targetDegree r n := targetDegree_pos hn_exp
    have hKm1 : K - 1 ≤ L n := (le_max_left _ _).trans hL_ge
    have hKK2 : K * (K - 2) ≤ L n := (le_max_right _ _).trans hL_ge
    have hL_pos : 0 < L n := by linarith [abs_nonneg (Real.log c)]
    have hx_ge_td : targetDegree r n ≤ x n := by
      dsimp only [x]
      have hdiv_pos : 0 < K / L n := div_pos hK_pos hL_pos
      nlinarith
    let d₀ : ℕ := ⌊x n⌋₊ + 1
    have hx_le_d₀ : x n ≤ (d₀ : ℝ) := by
      dsimp only [d₀]
      push_cast
      exact (Nat.lt_floor_add_one (x n)).le
    have hB_sub : B n ⊆ {G : SimpleGraph (Fin n) | d₀ ≤ powerMaxDegree G r} := by
      intro G hG
      rw [Set.mem_ofPred_eq] at hG ⊢
      by_contra hlt
      have hm_le : (powerMaxDegree G r : ℝ) ≤ (⌊x n⌋₊ : ℝ) := by exact_mod_cast (by omega)
      linarith [Nat.floor_le (htd_pos.le.trans hx_ge_td)]
    have hd₀_exp : Real.iteratedExp r 2 ≤ (d₀ : ℝ) := htd_exp.trans (hx_ge_td.trans hx_le_d₀)
    have hd₀_lin : max 1 ((8 * (r : ℝ)) ^ 2) ≤ (d₀ : ℝ) := htd_lin.trans (hx_ge_td.trans hx_le_d₀)
    have hM : ∀ d : ℕ, d₀ ≤ d → L n - 1 / 2 ≤ Real.iteratedLog r (d : ℝ) := by
      intro d hd
      have hd_ge_td : targetDegree r n ≤ (d : ℝ) :=
        hx_ge_td.trans (hx_le_d₀.trans (by exact_mod_cast hd))
      have hexp0_lt : Real.iteratedExp r 0 < targetDegree r n :=
        (Real.strictMono_iteratedExp r (by norm_num : (0 : ℝ) < 2)).trans_le htd_exp
      exact htd_iter.trans
        (Real.monotoneOn_iteratedLog r hexp0_lt (hexp0_lt.trans_le hd_ge_td) hd_ge_td)
    set α : ℝ := L n - (K - 2)
    have hα1 : 1 ≤ α := by dsimp only [α]; linarith
    have hlog_ec : Real.log (Real.exp 1 * c) ≤ |Real.log c| + 1 := by
      rw [Real.log_mul (Real.exp_pos 1).ne' hc.ne', Real.log_exp]
      linarith [le_abs_self (Real.log c)]
    have hα_le : α ≤ (L n - 1 / 2) - (Real.log (Real.exp 1 * c) + 5 / 2) := by
      dsimp only [α]
      linarith
    have hprod : Real.log (n : ℝ) + targetDegree r n ≤ (d₀ : ℝ) * α := by
      have hratio_le : K * (K - 2) / L n ≤ 1 := (div_le_one hL_pos).mpr hKK2
      have hfac : L n + 1 ≤ (1 + K / L n) * α := by
        have hident : (1 + K / L n) * α = L n + 2 - K * (K - 2) / L n := by
          dsimp only [α]
          field_simp [hL_pos.ne']
          ring
        linarith
      have htd_L : targetDegree r n * L n = Real.log (n : ℝ) := by
        dsimp only [L]
        rw [targetDegree_def]
        exact div_mul_cancel₀ _ hL_pos.ne'
      calc
        Real.log (n : ℝ) + targetDegree r n
          = targetDegree r n * (L n + 1) := by rw [← htd_L]; ring
        _ ≤ targetDegree r n * ((1 + K / L n) * α) :=
            mul_le_mul_of_nonneg_left hfac htd_pos.le
        _ = x n * α := by dsimp only [x]; ring
        _ ≤ (d₀ : ℝ) * α := mul_le_mul_of_nonneg_right hx_le_d₀ (by linarith)
    exact (measureReal_mono hB_sub (measure_ne_top _ _)).trans
      (binomialRandom_real_powerMaxDegree_ge_le_two_mul_exp hn1 (p n) hc hpn (by omega)
        hd₀_exp hd₀_lin hM hα_le hα1 hprod)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_exp_neg_atTop 2 htd)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev

/-- Quantitative high-probability upper bound specialized to the canonical sparse schedule
`sparseProb c hc.le`: for `0 < c` and `2 ≤ r`, the probability under `G(Fin n, min (c / n) 1)` that
`powerMaxDegree G r ≤ targetDegree r n * (1 + upperRateConst c / log_{(r + 1)} n)` tends to `1`. -/
theorem tendsto_sparseRandom_powerMaxDegree_le_quantitative
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb c hc.le n)).real {G : SimpleGraph (Fin n) |
        (powerMaxDegree G r : ℝ) ≤
          targetDegree r n *
            (1 + upperRateConst c / Real.iteratedLog (r + 1) (n : ℝ))})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_powerMaxDegree_le_quantitative hc hr
    (Eventually.of_forall (coe_sparseProb_le c hc.le))

/-- Fixed-`ε` high-probability upper bound on the maximum degree of `G(n, p)^r`:
for `0 < c`, `2 ≤ r`, any schedule `p : ℕ → unitInterval` eventually satisfying `p n ≤ c / n`, and
any `0 < ε`, the probability that `powerMaxDegree G r ≤ (1 + ε) * targetDegree r n` converges to
`1` as `n → ∞`. -/
theorem tendsto_binomialRandom_powerMaxDegree_le
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, (p n : ℝ) ≤ c / (n : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (powerMaxDegree G r : ℝ) ≤ (1 + ε) * targetDegree r n})
      Filter.atTop (nhds 1) := by
  have hquant := tendsto_binomialRandom_powerMaxDegree_le_quantitative hc hr hp
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ ↦ Real.iteratedLog (r + 1) (n : ℝ)) atTop atTop :=
    (Real.tendsto_iteratedLog_atTop (r + 1)).comp hcast
  have hev_le : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (powerMaxDegree G r : ℝ) ≤
          targetDegree r n * (1 + upperRateConst c / Real.iteratedLog (r + 1) (n : ℝ))} ≤
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (powerMaxDegree G r : ℝ) ≤ (1 + ε) * targetDegree r n} := by
    filter_upwards [
      hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
      hL.eventually (eventually_ge_atTop (upperRateConst c / ε))
    ] with n hn_exp hL_ge
    have htd_pos : 0 < targetDegree r n := targetDegree_pos hn_exp
    have hL_pos : 0 < Real.iteratedLog (r + 1) (n : ℝ) := Real.iteratedLog_pos le_rfl hn_exp
    have hdiv_le : upperRateConst c / Real.iteratedLog (r + 1) (n : ℝ) ≤ ε := by
      rw [div_le_iff₀ hL_pos]
      have hmul := (div_le_iff₀ hε).mp hL_ge
      linarith
    refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
    rw [Set.mem_ofPred_eq] at hG ⊢
    calc
      (powerMaxDegree G r : ℝ)
        ≤ targetDegree r n * (1 + upperRateConst c / Real.iteratedLog (r + 1) (n : ℝ)) := hG
      _ ≤ targetDegree r n * (1 + ε) :=
          mul_le_mul_of_nonneg_left (by linarith) htd_pos.le
      _ = (1 + ε) * targetDegree r n := mul_comm _ _
  have hev_le_one : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
        (powerMaxDegree G r : ℝ) ≤ (1 + ε) * targetDegree r n} ≤ 1 :=
    Eventually.of_forall fun n ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hquant tendsto_const_nhds hev_le hev_le_one

/-- Fixed-`ε` high-probability upper bound specialized to `sparseProb c hc.le`. -/
theorem tendsto_sparseRandom_powerMaxDegree_le
    {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 2 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb c hc.le n)).real {G : SimpleGraph (Fin n) |
        (powerMaxDegree G r : ℝ) ≤ (1 + ε) * targetDegree r n})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_powerMaxDegree_le hc hr
    (Eventually.of_forall (coe_sparseProb_le c hc.le)) hε

/-! ### 4. Counterexample to unscaled `1 - 1 / log_{(r + 1)} n` lower bound at `c = exp (-6)` -/

/-- Standing-assumption counterexample to an unscaled `1 / log_{(r + 1)} n` lower-tail rate:
at `c = exp (-6) > 0`, for every fixed integer `r ≥ 2`, the event
`targetDegree r n * (1 - 1 / log_{(r + 1)} n) ≤ powerMaxDegree G r` under the sparse Erdős–Rényi
graph `G(Fin n, sparseProb (exp (-6)) _ n)` has probability converging to `0` as `n → ∞`. -/
theorem tendsto_sparseRandom_powerMaxDegree_ge_unscaled_sub_zero
    {r : ℕ} (hr : 2 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb (Real.exp (-6)) (Real.exp_pos (-6)).le n)).real
        {G : SimpleGraph (Fin n) |
          targetDegree r n * (1 - 1 / Real.iteratedLog (r + 1) (n : ℝ)) ≤
            (powerMaxDegree G r : ℝ)})
      Filter.atTop (nhds 0) := by
  set c₀ : ℝ := Real.exp (-6)
  have hc₀ : 0 < c₀ := Real.exp_pos (-6)
  have hlog_ec₀ : Real.log (Real.exp 1 * c₀) = -5 := by
    dsimp only [c₀]
    rw [← Real.exp_add, Real.log_exp]
    norm_num
  let L : ℕ → ℝ := fun n ↦ Real.iteratedLog (r + 1) (n : ℝ)
  let y : ℕ → ℝ := fun n ↦ targetDegree r n * (1 - 1 / L n)
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htd : Tendsto (targetDegree r) atTop atTop := tendsto_targetDegree_atTop (by omega)
  have htd_half : Tendsto (fun n : ℕ ↦ targetDegree r n / 2) atTop atTop :=
    htd.atTop_div_const (by norm_num)
  have htd_quarter : Tendsto (fun n : ℕ ↦ targetDegree r n / 4) atTop atTop :=
    htd.atTop_div_const (by norm_num)
  have hL : Tendsto L atTop atTop := (Real.tendsto_iteratedLog_atTop (r + 1)).comp hcast
  have hev : ∀ᶠ n : ℕ in atTop,
      (G(Fin n, sparseProb c₀ hc₀.le n)).real
        {G : SimpleGraph (Fin n) | y n ≤ (powerMaxDegree G r : ℝ)} ≤
      2 * Real.exp (-(targetDegree r n / 4)) := by
    filter_upwards [
      eventually_ge_atTop 1,
      hcast.eventually (eventually_ge_atTop (Real.iteratedExp (r + 1) 1)),
      htd_half.eventually (eventually_ge_atTop (Real.iteratedExp r 2)),
      htd_half.eventually (eventually_ge_atTop (max 1 ((8 * (r : ℝ)) ^ 2))),
      eventually_iteratedLog_half_targetDegree_ge hr zero_lt_one,
      hL.eventually (eventually_ge_atTop (6 : ℝ))
    ] with n hn1 hn_exp hhalf_exp hhalf_lin hhalf_iter hL_ge6
    have htd_pos : 0 < targetDegree r n := targetDegree_pos hn_exp
    have hL_pos : 0 < L n := by linarith
    have hinv_le : 1 / L n ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hy_ge_half : targetDegree r n / 2 ≤ y n := by
      dsimp only [y]
      nlinarith
    let d₀ : ℕ := ⌈y n⌉₊
    have hy_le_d₀ : y n ≤ (d₀ : ℝ) := Nat.le_ceil (y n)
    have hsub : {G : SimpleGraph (Fin n) | y n ≤ (powerMaxDegree G r : ℝ)} ⊆
        {G : SimpleGraph (Fin n) | d₀ ≤ powerMaxDegree G r} :=
      fun G hG ↦ Nat.ceil_le.mpr hG
    have hd₀_exp : Real.iteratedExp r 2 ≤ (d₀ : ℝ) := hhalf_exp.trans (hy_ge_half.trans hy_le_d₀)
    have hd₀_lin : max 1 ((8 * (r : ℝ)) ^ 2) ≤ (d₀ : ℝ) :=
      hhalf_lin.trans (hy_ge_half.trans hy_le_d₀)
    have hM : ∀ d : ℕ, d₀ ≤ d → L n - 1 ≤ Real.iteratedLog r (d : ℝ) := by
      intro d hd
      have hd_ge_half : targetDegree r n / 2 ≤ (d : ℝ) :=
        hy_ge_half.trans (hy_le_d₀.trans (by exact_mod_cast hd))
      have hexp0_lt : Real.iteratedExp r 0 < targetDegree r n / 2 :=
        (Real.strictMono_iteratedExp r (by norm_num : (0 : ℝ) < 2)).trans_le hhalf_exp
      exact hhalf_iter.trans
        (Real.monotoneOn_iteratedLog r hexp0_lt (hexp0_lt.trans_le hd_ge_half) hd_ge_half)
    set α : ℝ := L n + 3 / 2
    have hα1 : 1 ≤ α := by dsimp only [α]; linarith
    have hα_le : α ≤ (L n - 1) - (Real.log (Real.exp 1 * c₀) + 5 / 2) := by
      dsimp only [α]
      linarith [hlog_ec₀]
    have hprod : Real.log (n : ℝ) + targetDegree r n / 4 ≤ (d₀ : ℝ) * α := by
      have h3_div : 3 / (2 * L n) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hfac : L n + 1 / 4 ≤ (1 - 1 / L n) * α := by
        have hident : (1 - 1 / L n) * α = L n + 1 / 2 - 3 / (2 * L n) := by
          dsimp only [α]
          field_simp [hL_pos.ne']
          ring
        linarith
      have htd_L : targetDegree r n * L n = Real.log (n : ℝ) := by
        dsimp only [L]
        rw [targetDegree_def]
        exact div_mul_cancel₀ _ hL_pos.ne'
      calc
        Real.log (n : ℝ) + targetDegree r n / 4
          = targetDegree r n * (L n + 1 / 4) := by rw [← htd_L]; ring
        _ ≤ targetDegree r n * ((1 - 1 / L n) * α) :=
            mul_le_mul_of_nonneg_left hfac htd_pos.le
        _ = y n * α := by dsimp only [y]; ring
        _ ≤ (d₀ : ℝ) * α := mul_le_mul_of_nonneg_right hy_le_d₀ (by linarith)
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (binomialRandom_real_powerMaxDegree_ge_le_two_mul_exp hn1 (sparseProb c₀ hc₀.le n) hc₀
        (coe_sparseProb_le c₀ hc₀.le n) (by omega) hd₀_exp hd₀_lin hM hα_le hα1 hprod)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_exp_neg_atTop 2 htd_quarter)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev

/-- Complementary high-probability strict upper bound at `c = exp (-6)`: for every fixed `r ≥ 2`,
with probability tending to `1` as `n → ∞`, every vertex of `G(Fin n, sparseProb (exp (-6)) _ n)^r`
has degree strictly below `targetDegree r n * (1 - 1 / log_{(r + 1)} n)`. -/
theorem tendsto_sparseRandom_powerMaxDegree_lt_unscaled_sub_one
    {r : ℕ} (hr : 2 ≤ r) :
    Filter.Tendsto (fun n : ℕ ↦
      (G(Fin n, sparseProb (Real.exp (-6)) (Real.exp_pos (-6)).le n)).real
        {G : SimpleGraph (Fin n) |
          (powerMaxDegree G r : ℝ) <
            targetDegree r n * (1 - 1 / Real.iteratedLog (r + 1) (n : ℝ))})
      Filter.atTop (nhds 1) :=
  tendsto_binomialRandom_one_of_compl_zero
    (fun n ↦ by ext G; simp [not_le])
    (tendsto_sparseRandom_powerMaxDegree_ge_unscaled_sub_zero hr)

end Papers.arxiv_2404_06410
