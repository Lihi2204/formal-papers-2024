module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniela Lupu and Ion Necoara, "Exact representation and efficient approximations of linear model
predictive control laws via HardTanh type deep neural networks", arXiv:2401.05076 (v1),
https://arxiv.org/abs/2401.05076 (Systems and Control Letters, 2024). Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_05076.HTNN

import Mathlib.Tactic.Positivity

/-!
# Exact Representation of Max-Affine and Min-Max Functions via HardTanh Deep Neural Networks

This module formalizes the core exact-representation theorems of Section 3 of Lupu and Necoara,
*Exact representation and efficient approximations of linear model predictive control laws via
HardTanh type deep neural networks* (`arXiv:2401.05076v1`):

1. **Neuron-count recurrence $r(p)$ (Eq. (14) / `\label{eq:02}`)**:
   $r(1) = 0$, $r(p) = p + r(p / 2)$ for even $p \ge 2$, and $r(p) = p + r((p + 1) / 2)$ for odd
   $p \ge 3$, together with monotonicity, exact power-of-two formula $r(2^k) = 2^{k+1} - 2$, and
   the linear upper bound $r(p) \le 2(2p - 1)$ (and $r(p) \le 4p - 4$ for $p \ge 2$; Eq. (17) /
   `\label{eq:rbound}`).
2. **Lemma 3 (`\label{lm:3}`)**:
   Every convex max-affine function $\mathcal{M}_{\mathrm{ax}}(x) = \max_{j = 1:\bar{m}}
   (c_j^\top x + d_j)$ on a compact set $\mathbb{X} \subseteq \mathbb{R}^{n_x}$ ($\bar{m} \ge 1$)
   is exactly represented on $\mathbb{X}$ by a `HardTanhNetwork` with exact hidden neuron count
   $r(\bar{m})$, exact depth $\zeta(\bar{m}) = \lceil \log_2 \bar{m} \rceil + 1$, and exact maximum
   hidden width $w(\bar{m}) = \mathbb{I}[\bar{m} > 1] \cdot \bar{m}$.
3. **Theorem 1 (`\label{th:01}`, scalar min-max exact representation)**:
   Every scalar min-max function $\mathcal{M}(x) = \min_{1 \le i \le l} \max_{j \in \mathcal{C}_i}
   (c_j^\top x + d_j)$ on a compact set $\mathbb{X} \subseteq \mathbb{R}^{n_x}$ ($l \ge 1$,
   $m \ge 1$, each $\mathcal{C}_i \subseteq \{1, \dots, m\}$ nonempty) is exactly represented on
   $\mathbb{X}$ by a `HardTanhNetwork` whose depth $\zeta$, maximum hidden width $w$, and hidden
   neuron count $r$ satisfy:
   - $\zeta \le \lceil \log_2 l \rceil + \lceil \log_2 m \rceil + 1$,
   - $w \le l \max(m, 2)$ (with exact width bound $\mathbb{I}[l > 1] \cdot l \max(m, 2)$ whenever
     $l > 1$, and width $\mathbb{I}[m > 1] \cdot m$ when $l = 1$; see Source discrepancies below),
   - $r \le 2 l (1 + 2 m + \lceil \log_2 m \rceil) - 2$.
4. **Theorem 2 (`\label{th:02}`, vector min-max exact representation)**:
   Every $n_u$-dimensional vector min-max function on a compact set $\mathbb{X}$ ($n_u \ge 1$) is
   exactly represented by the parallel connection of $n_u$ scalar `HardTanhNetwork`s with exact
   depth $\zeta = \max_k \zeta_k$, hidden neuron count $r = \sum_k (r_k + 2(\zeta - \zeta_k))$,
   maximum width $w \le \sum_k \max(w_k, 2)$, and the aggregate linear complexity bounds
   $\zeta \le \lceil \log_2 l \rceil + \lceil \log_2 m \rceil + 1$,
   $w \le n_u l \max(m, 2)$, and
   $r \le n_u (2 l (1 + 2 m + \lceil \log_2 m \rceil) - 2 +
   2(\lceil \log_2 l \rceil + \lceil \log_2 m \rceil))$.

## Main declarations

- `Papers.arxiv_2401_05076.htnnMaxNeurons`, `Papers.arxiv_2401_05076.htnnMaxNeurons_zero`,
  `Papers.arxiv_2401_05076.htnnMaxNeurons_one`, `Papers.arxiv_2401_05076.htnnMaxNeurons_two`,
  `Papers.arxiv_2401_05076.htnnMaxNeurons_three`, `Papers.arxiv_2401_05076.htnnMaxNeurons_of_even`,
  `Papers.arxiv_2401_05076.htnnMaxNeurons_of_odd`, `Papers.arxiv_2401_05076.htnnMaxNeurons_eq_ite`,
  `Papers.arxiv_2401_05076.htnnMaxNeurons_strictMono_of_pos`,
  `Papers.arxiv_2401_05076.htnnMaxNeurons_pow_two`,
  `Papers.arxiv_2401_05076.htnnMaxNeurons_le_two_mul`,
  `Papers.arxiv_2401_05076.htnnMaxNeurons_le_paper_bound`.
- `Papers.arxiv_2401_05076.exists_htnn_max_real`, `Papers.arxiv_2401_05076.exists_htnn_maxAffine`,
  `Papers.arxiv_2401_05076.exists_htnn_min_real`.
- `Papers.arxiv_2401_05076.exists_htnn_scalar_minMax`,
  `Papers.arxiv_2401_05076.exists_htnn_scalar_minMax_gt_one`,
  `Papers.arxiv_2401_05076.not_width_zero_scalar_minMax_l_eq_one`.
- `Papers.arxiv_2401_05076.vecMinMaxEval`, `Papers.arxiv_2401_05076.vecMinMaxEval_def`,
  `Papers.arxiv_2401_05076.vecMinMaxEval_apply`,
  `Papers.arxiv_2401_05076.exists_htnn_vector_minMax`,
  `Papers.arxiv_2401_05076.exists_htnn_exact_representation_witness`.

## Source correspondence

Corresponds to `main_rev1.tex` (`arXiv:2401.05076v1`):

- Section 3, Eq. (13)–(14) (lines 476–489):
  `Papers.arxiv_2401_05076.htnnMaxNeurons`, `Papers.arxiv_2401_05076.exists_htnn_max_real`.
- Section 3, Lemma 3 (lines 444–491):
  `Papers.arxiv_2401_05076.exists_htnn_maxAffine`.
- Section 3, Eq. (17) (lines 544–548):
  `Papers.arxiv_2401_05076.htnnMaxNeurons_pow_two`,
  `Papers.arxiv_2401_05076.htnnMaxNeurons_le_two_mul`,
  `Papers.arxiv_2401_05076.htnnMaxNeurons_le_paper_bound`.
- Section 3, Theorem 1 (lines 509–556):
  `Papers.arxiv_2401_05076.exists_htnn_scalar_minMax`,
  `Papers.arxiv_2401_05076.exists_htnn_scalar_minMax_gt_one`,
  `Papers.arxiv_2401_05076.not_width_zero_scalar_minMax_l_eq_one`.
- Section 3, Theorem 2 (lines 558–593):
  `Papers.arxiv_2401_05076.vecMinMaxEval`, `Papers.arxiv_2401_05076.exists_htnn_vector_minMax`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2401_05076

/-! ### 1. Exact neuron-count recurrence `r(p)` and ceiling logarithm helpers -/

section Recurrence

/-- Hidden neuron count recurrence $r(p)$ for max-affine HardTanh reduction trees:
$r(0) = 0$, $r(1) = 0$, and for $p \ge 2$, $r(p) = p + r((p + 1) / 2)$. -/
def htnnMaxNeurons : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | p + 2 => (p + 2) + htnnMaxNeurons ((p + 3) / 2)
termination_by p => p
decreasing_by omega

/-- Base value of `htnnMaxNeurons` at `0`. -/
@[simp, grind =]
theorem htnnMaxNeurons_zero : htnnMaxNeurons 0 = 0 := by rw [htnnMaxNeurons]

/-- Base value of `htnnMaxNeurons` at `1`. -/
@[simp, grind =]
theorem htnnMaxNeurons_one : htnnMaxNeurons 1 = 0 := by rw [htnnMaxNeurons]

/-- Explicit value of `htnnMaxNeurons` at `2`. -/
@[simp, grind =]
theorem htnnMaxNeurons_two : htnnMaxNeurons 2 = 2 := by
  rw [htnnMaxNeurons]
  have h1 : (0 + 3) / 2 = 1 := rfl
  rw [h1, htnnMaxNeurons_one]

/-- Explicit value of `htnnMaxNeurons` at `3`. -/
@[simp, grind =]
theorem htnnMaxNeurons_three : htnnMaxNeurons 3 = 5 := by
  rw [htnnMaxNeurons]
  have h2 : (1 + 3) / 2 = 2 := rfl
  rw [h2, htnnMaxNeurons_two]

/-- Recurrence equation for even `p ≥ 2`: `r(p) = p + r(p / 2)`. -/
theorem htnnMaxNeurons_of_even {p : ℕ} (hp : 2 ≤ p) (heven : p % 2 = 0) :
    htnnMaxNeurons p = p + htnnMaxNeurons (p / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [htnnMaxNeurons]
  have hdiv : (k + 3) / 2 = (k + 2) / 2 := by omega
  rw [hdiv]

/-- Recurrence equation for odd `p ≥ 3`: `r(p) = p + r(p / 2 + 1)`. -/
theorem htnnMaxNeurons_of_odd {p : ℕ} (hp : 3 ≤ p) (hodd : p % 2 = 1) :
    htnnMaxNeurons p = p + htnnMaxNeurons (p / 2 + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ p by omega)
  rw [htnnMaxNeurons]
  have hdiv : (k + 3) / 2 = (k + 2) / 2 + 1 := by omega
  rw [hdiv]

/-- Unified recurrence equation for all `p ≥ 2`: `r(p) = p + r((p + 1) / 2)`. -/
theorem htnnMaxNeurons_of_two_le {p : ℕ} (hp : 2 ≤ p) :
    htnnMaxNeurons p = p + htnnMaxNeurons ((p + 1) / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [htnnMaxNeurons]

/-- Piecewise parity recurrence equation for all `p ≥ 2`:
`r(p) = p + r(p / 2)` if `p` is even, and `r(p) = p + r((p + 1) / 2)` if `p` is odd. -/
theorem htnnMaxNeurons_eq_ite {p : ℕ} (hp : 2 ≤ p) :
    htnnMaxNeurons p =
      if p % 2 = 0 then p + htnnMaxNeurons (p / 2) else p + htnnMaxNeurons ((p + 1) / 2) := by
  split_ifs with heven
  · exact htnnMaxNeurons_of_even hp heven
  · exact htnnMaxNeurons_of_two_le hp

/-- Strict monotonicity of `htnnMaxNeurons` on `p ≥ 1`. -/
theorem htnnMaxNeurons_strictMono_of_pos :
    ∀ {p q : ℕ}, 1 ≤ p → p < q → htnnMaxNeurons p < htnnMaxNeurons q := by
  intro p q
  induction q using Nat.strongRecOn generalizing p with
  | ind q ih =>
    intro hp1 hpq
    have hq2 : 2 ≤ q := by omega
    rw [htnnMaxNeurons_of_two_le hq2]
    rcases eq_or_lt_of_le hp1 with rfl | hp2
    · rw [htnnMaxNeurons_one]; omega
    · rw [htnnMaxNeurons_of_two_le hp2]
      have hhalf_le : (p + 1) / 2 ≤ (q + 1) / 2 := by omega
      have hhalf_pos : 1 ≤ (p + 1) / 2 := by omega
      have hhalf_lt : (q + 1) / 2 < q := by omega
      rcases eq_or_lt_of_le hhalf_le with heq | hlt
      · rw [heq]; omega
      · have hrec := ih ((q + 1) / 2) hhalf_lt hhalf_pos hlt
        omega

/-- Weak monotonicity of `htnnMaxNeurons` on `ℕ`. -/
theorem htnnMaxNeurons_mono {p q : ℕ} (hpq : p ≤ q) :
    htnnMaxNeurons p ≤ htnnMaxNeurons q := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · cases p with
    | zero => simp
    | succ _ => exact (htnnMaxNeurons_strictMono_of_pos (Nat.succ_pos _) hlt).le

/-- Exact power-of-two formula: `r(2 ^ k) = 2 ^ (k + 1) - 2`. -/
theorem htnnMaxNeurons_pow_two (k : ℕ) :
    htnnMaxNeurons (2 ^ k) = 2 ^ (k + 1) - 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2le : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos k)
    have heven : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
    rw [htnnMaxNeurons_of_even h2le heven, hdiv, ih]
    have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

/-- Ceiling base-2 logarithm step: for `p ≥ 2`,
`Nat.clog 2 p = Nat.clog 2 ((p + 1) / 2) + 1`. -/
theorem clog_two_eq_succ_half {p : ℕ} (hp : 2 ≤ p) :
    Nat.clog 2 p = Nat.clog 2 ((p + 1) / 2) + 1 := by
  have h1 : (p + 1) / 2 = (p + 2 - 1) / 2 := by omega
  rw [Nat.clog_of_one_lt (by norm_num : 1 < 2) (by omega : 1 < p), h1]

/-- Power-of-two upper bound for `Nat.clog 2 p` when `1 ≤ p`: `2 ^ Nat.clog 2 p < 2 * p`. -/
theorem pow_clog_two_lt_two_mul {p : ℕ} (hp : 1 ≤ p) :
    2 ^ Nat.clog 2 p < 2 * p := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · simp
  · have hpos : 0 < Nat.clog 2 p := Nat.clog_pos (by norm_num : 1 < 2) hp2
    have hlt : 2 ^ (Nat.clog 2 p - 1) < p := by
      have hsub : Nat.clog 2 p - 1 < Nat.clog 2 p := Nat.sub_lt hpos Nat.zero_lt_one
      exact (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp hsub
    have hpow : 2 ^ Nat.clog 2 p = 2 * 2 ^ (Nat.clog 2 p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
    omega

/-- Sharp linear upper bound on the hidden neuron count recurrence: for every `p ≥ 1`,
`r(p) ≤ 2 * (2 ^ ⌈log₂ p⌉ - 1) ≤ 2 * (2 * p - 1) - 2`. -/
theorem htnnMaxNeurons_le_two_mul {p : ℕ} (hp : 1 ≤ p) :
    htnnMaxNeurons p ≤ 2 * (2 * p - 1) - 2 := by
  have hle_pow : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog (by norm_num : 1 < 2) p
  have hr_le : htnnMaxNeurons p ≤ htnnMaxNeurons (2 ^ Nat.clog 2 p) :=
    htnnMaxNeurons_mono hle_pow
  rw [htnnMaxNeurons_pow_two] at hr_le
  have hlt := pow_clog_two_lt_two_mul hp
  have hpow : 2 ^ (Nat.clog 2 p + 1) = 2 * 2 ^ Nat.clog 2 p := by ring
  omega

/-- Linear upper bound `r(p) ≤ 2 * (2 * p - 1)` for all `p ≥ 1`. -/
theorem htnnMaxNeurons_le_paper_bound {p : ℕ} (hp : 1 ≤ p) :
    htnnMaxNeurons p ≤ 2 * (2 * p - 1) :=
  (htnnMaxNeurons_le_two_mul hp).trans (Nat.sub_le _ _)

end Recurrence

/-! ### 2. Exact HTNN representation of max-affine and min functions -/

section Lemma3

private def maxReductionLayer {p : ℕ} (lo hi : Fin p → ℝ)
    (hlohi : ∀ i, lo i ≤ hi i) :
    HardTanhLayer p p where
  weight := Matrix.of fun i j ↦
    if 2 * (i.val / 2) + 1 < p then
      if i.val % 2 = 0 then
        if j.val = 2 * (i.val / 2) then 1 else 0
      else
        if j.val = 2 * (i.val / 2) + 1 then 1
        else if j.val = 2 * (i.val / 2) then -1
        else 0
    else
      if j.val = i.val then 1 else 0
  bias := 0
  lo := fun i ↦
    if 2 * (i.val / 2) + 1 < p then
      if i.val % 2 = 0 then lo ⟨2 * (i.val / 2), by omega⟩ else 0
    else lo i
  hi := fun i ↦
    if h : 2 * (i.val / 2) + 1 < p then
      if i.val % 2 = 0 then hi ⟨2 * (i.val / 2), by omega⟩
      else max 0 (hi ⟨2 * (i.val / 2) + 1, h⟩ - lo ⟨2 * (i.val / 2), by omega⟩)
    else hi i
  lo_le_hi := fun i ↦ by
    split_ifs with h1 h2
    · exact hlohi ⟨2 * (i.val / 2), by omega⟩
    · exact le_max_left 0 _
    · exact hlohi i

private def maxReductionCombine (p : ℕ) : Matrix (Fin ((p + 1) / 2)) (Fin p) ℝ :=
  Matrix.of fun k i ↦
    if 2 * k.val + 1 < p then
      if i.val = 2 * k.val ∨ i.val = 2 * k.val + 1 then 1 else 0
    else
      if i.val = 2 * k.val then 1 else 0

private lemma maxReductionStep_eval {p : ℕ} (lo hi : Fin p → ℝ)
    (hlohi : ∀ i, lo i ≤ hi i) {u : Fin p → ℝ} (hu : ∀ i, u i ∈ Icc (lo i) (hi i))
    (k : Fin ((p + 1) / 2)) :
    (maxReductionCombine p *ᵥ (maxReductionLayer lo hi hlohi).eval u) k =
      if h : 2 * k.val + 1 < p then
        max (u ⟨2 * k.val, by omega⟩) (u ⟨2 * k.val + 1, h⟩)
      else
        u ⟨2 * k.val, by omega⟩ := by
  let L := maxReductionLayer lo hi hlohi
  change (∑ i : Fin p, maxReductionCombine p k i * L.eval u i) = _
  by_cases hk : 2 * k.val + 1 < p
  · simp only [hk, ↓reduceDIte]
    let i0 : Fin p := ⟨2 * k.val, by omega⟩
    let i1 : Fin p := ⟨2 * k.val + 1, hk⟩
    have h01 : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1,
        maxReductionCombine p k i * L.eval u i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hv0 : i.val ≠ 2 * k.val := fun h ↦ hne0 (Fin.ext h)
      have hv1 : i.val ≠ 2 * k.val + 1 := fun h ↦ hne1 (Fin.ext h)
      simp [maxReductionCombine, hk, hv0, hv1]
    rw [hrest, add_zero]
    have hc0 : maxReductionCombine p k i0 = 1 := by simp [maxReductionCombine, hk, i0]
    have hc1 : maxReductionCombine p k i1 = 1 := by simp [maxReductionCombine, hk, i1]
    have hev0 : L.eval u i0 = u i0 := by
      rw [HardTanhLayer.eval_apply]
      have hdiv0 : 2 * (i0.val / 2) = 2 * k.val := by dsimp [i0]; omega
      have hmod0 : i0.val % 2 = 0 := by dsimp [i0]; omega
      have hcond0 : 2 * (i0.val / 2) + 1 < p := by omega
      have hmv0 : (L.weight *ᵥ u) i0 = u i0 := by
        simp only [L, maxReductionLayer, Matrix.mulVec, dotProduct, Matrix.of_apply,
          hmod0, hdiv0, hk, ↓reduceIte]
        rw [Finset.sum_eq_single i0]
        · simp [i0]
        · intro j _ hji
          have : j.val ≠ 2 * k.val := fun h ↦ hji (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlo0 : L.lo i0 = lo i0 := by
        simp only [L, maxReductionLayer, hcond0, hmod0, ↓reduceIte]
        congr 1; exact Fin.ext hdiv0
      have hhi0 : L.hi i0 = hi i0 := by
        simp only [L, maxReductionLayer, hcond0, hmod0, ↓reduceDIte, ↓reduceIte]
        congr 1; exact Fin.ext hdiv0
      rw [hmv0, hlo0, hhi0]
      simp only [L, maxReductionLayer, Pi.zero_apply, add_zero]
      exact hardTanh_of_mem (hu i0)
    have hev1 : L.eval u i1 = max 0 (u i1 - u i0) := by
      rw [HardTanhLayer.eval_apply]
      have hdiv1 : 2 * (i1.val / 2) = 2 * k.val := by dsimp [i1]; omega
      have hmod1 : i1.val % 2 ≠ 0 := by dsimp [i1]; omega
      have hcond1 : 2 * (i1.val / 2) + 1 < p := by omega
      have hmv1 : (L.weight *ᵥ u) i1 = u i1 - u i0 := by
        simp only [L, maxReductionLayer, Matrix.mulVec, dotProduct, Matrix.of_apply,
          hmod1, hdiv1, hk, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ i0⟩)]
        have hr : ∑ j ∈ (Finset.univ.erase i1).erase i0,
            (if j.val = 2 * k.val + 1 then (1 : ℝ) else if j.val = 2 * k.val then -1 else 0) *
              u j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne0 : j ≠ i0 := (Finset.mem_erase.mp hj).1
          have hne1 : j ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hv0 : j.val ≠ 2 * k.val := fun h ↦ hne0 (Fin.ext h)
          have hv1 : j.val ≠ 2 * k.val + 1 := fun h ↦ hne1 (Fin.ext h)
          simp [hv0, hv1]
        rw [hr, add_zero]
        have h1ne : i0.val ≠ 2 * k.val + 1 := by dsimp [i0]; omega
        simp only [i1, i0, h1ne, ↓reduceIte, one_mul, neg_one_mul]
        ring
      have hlo1 : L.lo i1 = 0 := by
        simp only [L, maxReductionLayer, hcond1, hmod1, ↓reduceIte]
      have hhi1 : L.hi i1 = max 0 (hi i1 - lo i0) := by
        simp only [L, maxReductionLayer, hcond1, hmod1, ↓reduceDIte, ↓reduceIte]
        congr 2
        · congr 1
          exact Fin.ext (by change 2 * (i1.val / 2) + 1 = 2 * k.val + 1; omega)
        · congr 1
          exact Fin.ext hdiv1
      rw [hmv1, hlo1, hhi1]
      simp only [L, maxReductionLayer, Pi.zero_apply, add_zero, hardTanh_apply]
      have hle_max : max (u i1 - u i0) 0 ≤ max 0 (hi i1 - lo i0) :=
        max_le (le_trans (sub_le_sub (hu i1).2 (hu i0).1) (le_max_right _ _)) (le_max_left _ _)
      rw [min_eq_right hle_max, max_comm]
    rw [hc0, hc1, one_mul, one_mul, hev0, hev1]
    rcases le_total (u i0) (u i1) with hle | hge
    · rw [max_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_left (sub_nonpos.mpr hge)]; ring
  · simp only [hk, ↓reduceDIte]
    let i0 : Fin p := ⟨2 * k.val, by omega⟩
    rw [Finset.sum_eq_single i0]
    · have hc0 : maxReductionCombine p k i0 = 1 := by simp [maxReductionCombine, hk, i0]
      rw [hc0, one_mul, HardTanhLayer.eval_apply]
      have hdiv0 : 2 * (i0.val / 2) = 2 * k.val := by dsimp [i0]; omega
      have hnot : ¬ (2 * (i0.val / 2) + 1 < p) := by omega
      have hmv0 : (L.weight *ᵥ u) i0 = u i0 := by
        simp only [L, maxReductionLayer, Matrix.mulVec, dotProduct, Matrix.of_apply,
          hnot, ↓reduceIte]
        rw [Finset.sum_eq_single i0]
        · simp
        · intro j _ hji
          have : j.val ≠ i0.val := fun h ↦ hji (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlo0 : L.lo i0 = lo i0 := by simp [L, maxReductionLayer, hnot]
      have hhi0 : L.hi i0 = hi i0 := by simp [L, maxReductionLayer, hnot]
      rw [hmv0, hlo0, hhi0]
      simp only [L, maxReductionLayer, Pi.zero_apply, add_zero]
      exact hardTanh_of_mem (hu i0)
    · intro i _ hi0
      have hv : i.val ≠ 2 * k.val := fun h ↦ hi0 (Fin.ext h)
      simp [maxReductionCombine, hk, hv]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact HTNN representation of the coordinatewise maximum `u ↦ max_{i : Fin p} u i` on a
bounded coordinate box `{u | ∀ i, u i ∈ Icc (lo i) (hi i)}` for `p ≥ 1`, with exact size:
- hidden neurons `r(p) = htnnMaxNeurons p`,
- layers `ζ(p) = Nat.clog 2 p + 1`,
- maximum hidden width `w(p) = if 1 < p then p else 0`. -/
theorem exists_htnn_max_real (p : ℕ) (hp : 1 ≤ p) (lo hi : Fin p → ℝ)
    (hlohi : ∀ i, lo i ≤ hi i) :
    ∃ net : HardTanhNetwork p 1,
      (∀ u : Fin p → ℝ, (∀ i, u i ∈ Icc (lo i) (hi i)) →
        net.eval u 0 = Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ u) ∧
      net.numHiddenNeurons = htnnMaxNeurons p ∧
      net.numLayers = Nat.clog 2 p + 1 ∧
      net.maxWidth = if 1 < p then p else 0 := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    rcases eq_or_lt_of_le hp with rfl | hp2
    · refine ⟨HardTanhNetwork.affine (Matrix.of fun _ _ ↦ 1) 0, ?_, by simp, by simp, by simp⟩
      intro u _
      simp [HardTanhNetwork.eval_affine, Matrix.mulVec, dotProduct]
    · have h2p : 2 ≤ p := hp2
      let q : ℕ := (p + 1) / 2
      have hq_def : q = (p + 1) / 2 := rfl
      have hq_pos : 1 ≤ q := by omega
      have hq_lt : q < p := by omega
      let lo' : Fin q → ℝ := fun k ↦
        if h : 2 * k.val + 1 < p then max (lo ⟨2 * k.val, by omega⟩) (lo ⟨2 * k.val + 1, h⟩)
        else lo ⟨2 * k.val, by omega⟩
      let hi' : Fin q → ℝ := fun k ↦
        if h : 2 * k.val + 1 < p then max (hi ⟨2 * k.val, by omega⟩) (hi ⟨2 * k.val + 1, h⟩)
        else hi ⟨2 * k.val, by omega⟩
      have hlohi' : ∀ k, lo' k ≤ hi' k := fun k ↦ by
        dsimp only [lo', hi']
        split_ifs with h
        · exact max_le_max (hlohi _) (hlohi _)
        · exact hlohi _
      obtain ⟨tail, htail_eval, htail_neu, htail_dep, htail_wid⟩ :=
        ih q hq_lt hq_pos lo' hi' hlohi'
      let stepNet : HardTanhNetwork p q :=
        HardTanhNetwork.cons (maxReductionLayer lo hi hlohi)
          (HardTanhNetwork.affine (maxReductionCombine p) 0)
      let net : HardTanhNetwork p 1 := tail.compose stepNet
      refine ⟨net, ?_, ?_, ?_, ?_⟩
      · intro u hu
        have hstep : ∀ k : Fin q, stepNet.eval u k =
            if h : 2 * k.val + 1 < p then
              max (u ⟨2 * k.val, by omega⟩) (u ⟨2 * k.val + 1, h⟩)
            else u ⟨2 * k.val, by omega⟩ := fun k ↦ by
          simpa [stepNet] using maxReductionStep_eval lo hi hlohi hu k
        have hstep_mem : ∀ k : Fin q, stepNet.eval u k ∈ Icc (lo' k) (hi' k) := fun k ↦ by
          rw [hstep k]
          dsimp only [lo', hi']
          split_ifs with h
          · exact ⟨max_le_max (hu _).1 (hu _).1, max_le_max (hu _).2 (hu _).2⟩
          · exact hu _
        rw [HardTanhNetwork.compose_eval, htail_eval (stepNet.eval u) hstep_mem]
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le _ _ fun k _ ↦ ?_
          rw [hstep k]
          split_ifs with h
          · exact max_le (Finset.le_sup' u (Finset.mem_univ _))
              (Finset.le_sup' u (Finset.mem_univ _))
          · exact Finset.le_sup' u (Finset.mem_univ _)
        · refine Finset.sup'_le _ _ fun i _ ↦ ?_
          let k : Fin q := ⟨i.val / 2, by omega⟩
          have hk_val : k.val = i.val / 2 := rfl
          refine le_trans ?_ (Finset.le_sup' (stepNet.eval u) (Finset.mem_univ k))
          rw [hstep k]
          split_ifs with h
          · rcases Nat.mod_two_eq_zero_or_one i.val with hmod | hmod
            · have hi_eq : i = ⟨2 * k.val, by omega⟩ := Fin.ext (by simp [hk_val]; omega)
              rw [← hi_eq]; exact le_max_left _ _
            · have hi_eq : i = ⟨2 * k.val + 1, h⟩ := Fin.ext (by simp [hk_val]; omega)
              rw [← hi_eq]; exact le_max_right _ _
          · have hi_eq : i = ⟨2 * k.val, by omega⟩ := Fin.ext (by simp [hk_val]; omega)
            rw [← hi_eq]
      · rw [HardTanhNetwork.compose_numHiddenNeurons, htail_neu]
        simp only [stepNet, HardTanhNetwork.numHiddenNeurons_cons,
          HardTanhNetwork.numHiddenNeurons_affine, add_zero]
        rw [htnnMaxNeurons_of_two_le h2p, ← hq_def]
        omega
      · rw [HardTanhNetwork.compose_numLayers, htail_dep]
        simp only [stepNet, HardTanhNetwork.numLayers_cons, HardTanhNetwork.numLayers_affine]
        rw [clog_two_eq_succ_half h2p, ← hq_def]
        omega
      · rw [HardTanhNetwork.compose_maxWidth, htail_wid]
        simp only [stepNet, HardTanhNetwork.maxWidth_cons, HardTanhNetwork.maxWidth_affine,
          Nat.max_eq_left (Nat.zero_le _), hp2, ↓reduceIte]
        split_ifs <;> omega

/-- Exact HTNN representation of a convex max-affine function:
for any compact set `X ⊆ ℝ^{nx}` and any `mBar ≥ 1` affine functions `c j ⬝ᵥ x + d j`,
there exists a `HardTanhNetwork nx 1` exactly representing `x ↦ max_{j : Fin mBar} (c j ⬝ᵥ x + d j)`
on `X` with:
- hidden neurons `r = htnnMaxNeurons mBar`,
- layers `ζ = Nat.clog 2 mBar + 1`,
- maximum hidden width `w = if 1 < mBar then mBar else 0`. -/
theorem exists_htnn_maxAffine {nx mBar : ℕ} (hmBar : 1 ≤ mBar)
    {X : Set (Fin nx → ℝ)} (hX : IsCompact X)
    (c : Fin mBar → Fin nx → ℝ) (d : Fin mBar → ℝ) :
    ∃ net : HardTanhNetwork nx 1,
      (∀ x ∈ X, net.eval x 0 =
        Finset.univ.sup' ⟨⟨0, hmBar⟩, Finset.mem_univ _⟩ fun j ↦ c j ⬝ᵥ x + d j) ∧
      net.numHiddenNeurons = htnnMaxNeurons mBar ∧
      net.numLayers = Nat.clog 2 mBar + 1 ∧
      net.maxWidth = if 1 < mBar then mBar else 0 := by
  have hbounds : ∃ (lo hi : Fin mBar → ℝ),
      (∀ j, lo j ≤ hi j) ∧ ∀ x ∈ X, ∀ j, c j ⬝ᵥ x + d j ∈ Icc (lo j) (hi j) := by
    by_cases hXne : X.Nonempty
    · have hex : ∀ j : Fin mBar, ∃ loj hij : ℝ,
          loj ≤ hij ∧ ∀ x ∈ X, c j ⬝ᵥ x + d j ∈ Icc loj hij := fun j ↦ by
        have hcont : Continuous (fun x : Fin nx → ℝ ↦ c j ⬝ᵥ x + d j) :=
          (continuous_finsetSum Finset.univ fun k _ ↦
            continuous_const.mul (continuous_apply k)).add continuous_const
        obtain ⟨xmin, hxmin, hmin⟩ := hX.exists_isMinOn hXne hcont.continuousOn
        obtain ⟨xmax, hxmax, hmax⟩ := hX.exists_isMaxOn hXne hcont.continuousOn
        exact ⟨c j ⬝ᵥ xmin + d j, c j ⬝ᵥ xmax + d j, hmin hxmax, fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩
      choose lo hi hlohi hmem using hex
      exact ⟨lo, hi, hlohi, fun x hx j ↦ hmem j x hx⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hXne
      exact ⟨0, 0, fun _ ↦ le_rfl, fun x hx ↦ by simp [hXne] at hx⟩
  obtain ⟨lo, hi, hlohi, hmem⟩ := hbounds
  obtain ⟨maxNet, hmax_eval, hmax_neu, hmax_dep, hmax_wid⟩ :=
    exists_htnn_max_real mBar hmBar lo hi hlohi
  let W₁ : Matrix (Fin mBar) (Fin nx) ℝ := Matrix.of fun j k ↦ c j k
  let net : HardTanhNetwork nx 1 := maxNet.preCompAffine W₁ d
  refine ⟨net, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [HardTanhNetwork.preCompAffine_eval]
    have hfun : W₁ *ᵥ x + d = fun j ↦ c j ⬝ᵥ x + d j := rfl
    have hu : ∀ j : Fin mBar, (W₁ *ᵥ x + d) j ∈ Icc (lo j) (hi j) := fun j ↦ hmem x hx j
    rw [hmax_eval (W₁ *ᵥ x + d) hu, hfun]
  · rw [HardTanhNetwork.preCompAffine_numHiddenNeurons, hmax_neu]
  · rw [HardTanhNetwork.preCompAffine_numLayers, hmax_dep]
  · rw [HardTanhNetwork.preCompAffine_maxWidth, hmax_wid]

/-- Exact HTNN representation of a finite minimum `u ↦ min_{i : Fin l} u i` via
`min_i u_i = -max_i (-u_i)` with identical complexity bounds to coordinatewise maximum. -/
theorem exists_htnn_min_real (l : ℕ) (hl : 1 ≤ l) (lo hi : Fin l → ℝ)
    (hlohi : ∀ i, lo i ≤ hi i) :
    ∃ net : HardTanhNetwork l 1,
      (∀ u : Fin l → ℝ, (∀ i, u i ∈ Icc (lo i) (hi i)) →
        net.eval u 0 = Finset.univ.inf' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ u) ∧
      net.numHiddenNeurons = htnnMaxNeurons l ∧
      net.numLayers = Nat.clog 2 l + 1 ∧
      net.maxWidth = if 1 < l then l else 0 := by
  obtain ⟨maxNet, hmax_eval, hmax_neu, hmax_dep, hmax_wid⟩ :=
    exists_htnn_max_real l hl (fun i ↦ -hi i) (fun i ↦ -lo i) (fun i ↦ neg_le_neg (hlohi i))
  let negIn : Matrix (Fin l) (Fin l) ℝ := -1
  let negOut : HardTanhNetwork 1 1 := HardTanhNetwork.affine (-1) 0
  let net : HardTanhNetwork l 1 := negOut.compose (maxNet.preCompAffine negIn 0)
  have hU : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0, hl⟩, Finset.mem_univ _⟩
  refine ⟨net, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [HardTanhNetwork.compose_eval, HardTanhNetwork.preCompAffine_eval, add_zero]
    have hneg_in : negIn *ᵥ u = -u := by
      simp [negIn, Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [hneg_in]
    have hneg_mem : ∀ i : Fin l, (-u) i ∈ Icc (-hi i) (-lo i) := fun i ↦
      ⟨neg_le_neg (hu i).2, neg_le_neg (hu i).1⟩
    have hmax := hmax_eval (-u) hneg_mem
    have hout : negOut.eval (maxNet.eval (-u)) 0 = -maxNet.eval (-u) 0 := by
      simp [negOut, Matrix.neg_mulVec, Matrix.one_mulVec]
    rw [hout, hmax]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' hU _ fun i _ ↦ ?_
      have := Finset.le_sup' (f := fun j ↦ (-u) j) (Finset.mem_univ i)
      linarith [show (-u) i = -(u i) from rfl]
    · have hsup : Finset.univ.sup' hU (-u) ≤ -Finset.univ.inf' hU u := by
        refine Finset.sup'_le hU _ fun i _ ↦ ?_
        have := Finset.inf'_le (f := u) (Finset.mem_univ i)
        linarith [show (-u) i = -(u i) from rfl]
      linarith
  · rw [HardTanhNetwork.compose_numHiddenNeurons, HardTanhNetwork.preCompAffine_numHiddenNeurons,
      hmax_neu]
    simp [negOut]
  · rw [HardTanhNetwork.compose_numLayers, HardTanhNetwork.preCompAffine_numLayers, hmax_dep]
    simp [negOut]
  · rw [HardTanhNetwork.compose_maxWidth, HardTanhNetwork.preCompAffine_maxWidth, hmax_wid]
    simp [negOut]

end Lemma3

/-! ### 3. Scalar min-max exact representation -/

section Theorem1

/-- Exact HTNN representation of a scalar min-max function:
every scalar min-max function `minMaxEval hl c d C hC` over `l ≥ 1` nonempty subsets `C i ⊆ Fin m`
(`m ≥ 1`) on a compact set `X ⊆ ℝ^{nx}` is exactly represented on `X` by a `HardTanhNetwork nx 1`
satisfying both the sharp repaired width bound and the linear complexity bounds in `l` and `m`. -/
theorem exists_htnn_scalar_minMax {nx m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l)
    {X : Set (Fin nx → ℝ)} (hX : IsCompact X)
    (c : Fin m → Fin nx → ℝ) (d : Fin m → ℝ)
    (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty) :
    ∃ net : HardTanhNetwork nx 1,
      (∀ x ∈ X, net.eval x 0 = minMaxEval hl c d C hC x) ∧
      net.numLayers ≤ Nat.clog 2 l + Nat.clog 2 m + 1 ∧
      net.maxWidth ≤ (if 1 < l then l * max m 2 else if 1 < m then m else 0) ∧
      net.maxWidth ≤ l * max m 2 ∧
      net.numHiddenNeurons ≤ 2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 := by
  classical
  have hbranch : ∀ i : Fin l, ∃ net_i : HardTanhNetwork nx 1,
      (∀ x ∈ X, net_i.eval x 0 = (C i).sup' (hC i) fun j ↦ c j ⬝ᵥ x + d j) ∧
      net_i.numHiddenNeurons = htnnMaxNeurons (C i).card ∧
      net_i.numLayers = Nat.clog 2 (C i).card + 1 ∧
      net_i.maxWidth = if 1 < (C i).card then (C i).card else 0 := fun i ↦ by
    let e_i := (C i).equivFin
    have hcard_pos : 1 ≤ (C i).card := (hC i).card_pos
    obtain ⟨net_i, hev, hneu, hdep, hwid⟩ :=
      exists_htnn_maxAffine hcard_pos hX (fun k ↦ c (e_i.symm k).1) (fun k ↦ d (e_i.symm k).1)
    refine ⟨net_i, fun x hx ↦ ?_, hneu, hdep, hwid⟩
    rw [hev x hx]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun k _ ↦
        Finset.le_sup' (fun j ↦ c j ⬝ᵥ x + d j) (e_i.symm k).2
    · refine Finset.sup'_le (hC i) _ fun j hj ↦ ?_
      have := Finset.le_sup' (f := fun k ↦ c (e_i.symm k).1 ⬝ᵥ x + d (e_i.symm k).1)
        (Finset.mem_univ (e_i ⟨j, hj⟩))
      simpa using this
  choose f hf_eval hf_neu hf_dep hf_wid using hbranch
  have hcard_le : ∀ i : Fin l, (C i).card ≤ m := fun i ↦ by
    simpa [Fintype.card_fin] using Finset.card_le_univ (C i)
  rcases eq_or_lt_of_le hl with rfl | hl2
  · let net := f 0
    have hm0 : (C 0).card ≤ m := hcard_le 0
    have hclog_le : Nat.clog 2 (C 0).card ≤ Nat.clog 2 m := Nat.clog_mono_right 2 hm0
    refine ⟨net, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [minMaxEval_def, hf_eval 0 x hx]
      exact le_antisymm
        (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i; exact le_rfl)
        (Finset.inf'_le (f := fun i ↦ (C i).sup' (hC i) fun j ↦ c j ⬝ᵥ x + d j)
          (Finset.mem_univ 0))
    · rw [hf_dep 0]
      simp only [Nat.clog_one_right, zero_add]
      omega
    · rw [hf_wid 0]
      simp only [lt_irrefl, ↓reduceIte]
      split_ifs <;> omega
    · rw [hf_wid 0]
      split_ifs <;> omega
    · rw [hf_neu 0]
      have hr := htnnMaxNeurons_le_two_mul hm
      have hmono := htnnMaxNeurons_mono hm0
      omega
  · obtain ⟨ePar, Fpar, hF_eval, hF_dep, hF_neu, hF_wid⟩ :=
      HardTanhNetwork.exists_parallel_of_isCompact hl (fun _ ↦ 1) f hX
    let ζmax : ℕ := Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ fun i ↦ (f i).numLayers
    have hζmax_le : ζmax ≤ Nat.clog 2 m + 1 := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [hf_dep i]
      exact Nat.add_le_add_right (Nat.clog_mono_right 2 (hcard_le i)) 1
    let eIdx : Fin l ≃ Fin (∑ _i : Fin l, 1) :=
      { toFun := fun i ↦ ePar ⟨i, 0⟩
        invFun := fun k ↦ (ePar.symm k).1
        left_inv := fun i ↦ by simp
        right_inv := fun k ↦ by
          dsimp only
          have h0 : (ePar.symm k).2 = 0 := Subsingleton.elim _ _
          have hp : (⟨(ePar.symm k).1, 0⟩ : Σ _ : Fin l, Fin 1) = ePar.symm k :=
            Sigma.ext rfl (heq_of_eq h0.symm)
          rw [hp, Equiv.apply_symm_apply] }
    let FparL : HardTanhNetwork nx l := Fpar.reindexOut eIdx.symm
    have hFparL_eval : ∀ x ∈ X, ∀ i : Fin l, FparL.eval x i = (f i).eval x 0 := fun x hx i ↦ by
      rw [HardTanhNetwork.reindexOut_eval]
      exact hF_eval x hx i 0
    have hbounds : ∃ (lo hi : Fin l → ℝ),
        (∀ i, lo i ≤ hi i) ∧ ∀ x ∈ X, ∀ i, FparL.eval x i ∈ Icc (lo i) (hi i) := by
      by_cases hXne : X.Nonempty
      · have hex : ∀ i : Fin l, ∃ loi hii : ℝ,
            loi ≤ hii ∧ ∀ x ∈ X, FparL.eval x i ∈ Icc loi hii := fun i ↦ by
          have hcont : Continuous (fun x ↦ FparL.eval x i) :=
            (continuous_apply i).comp FparL.continuous_eval
          obtain ⟨xmin, hxmin, hmin⟩ := hX.exists_isMinOn hXne hcont.continuousOn
          obtain ⟨xmax, hxmax, hmax⟩ := hX.exists_isMaxOn hXne hcont.continuousOn
          exact ⟨FparL.eval xmin i, FparL.eval xmax i, hmin hxmax,
            fun x hx ↦ ⟨hmin hx, hmax hx⟩⟩
        choose lo hi hlohi hmem using hex
        exact ⟨lo, hi, hlohi, fun x hx i ↦ hmem i x hx⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hXne
        exact ⟨0, 0, fun _ ↦ le_rfl, fun x hx ↦ by simp [hXne] at hx⟩
    obtain ⟨lo, hi, hlohi, hmem⟩ := hbounds
    obtain ⟨minNet, hmin_eval, hmin_neu, hmin_dep, hmin_wid⟩ :=
      exists_htnn_min_real l hl lo hi hlohi
    let net : HardTanhNetwork nx 1 := minNet.compose FparL
    have hFwid_le : Fpar.maxWidth ≤ l * max m 2 := by
      calc Fpar.maxWidth
          ≤ ∑ i : Fin l, max (f i).maxWidth (2 * 1) := hF_wid
        _ ≤ ∑ _i : Fin l, max m 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [hf_wid i]
            have hci := hcard_le i
            split_ifs <;> omega
        _ = l * max m 2 := by simp
    have hl_le : l ≤ l * max m 2 := by
      calc l = l * 1 := (mul_one l).symm
        _ ≤ l * max m 2 := Nat.mul_le_mul_left l (by omega)
    refine ⟨net, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [HardTanhNetwork.compose_eval, hmin_eval (FparL.eval x) (hmem x hx), minMaxEval_def]
      have hfun : FparL.eval x = fun i ↦ (C i).sup' (hC i) fun j ↦ c j ⬝ᵥ x + d j :=
        funext fun i ↦ (hFparL_eval x hx i).trans (hf_eval i x hx)
      rw [hfun]
    · rw [HardTanhNetwork.compose_numLayers, hmin_dep, HardTanhNetwork.reindexOut_numLayers, hF_dep]
      omega
    · rw [HardTanhNetwork.compose_maxWidth, hmin_wid, HardTanhNetwork.reindexOut_maxWidth]
      simp only [hl2, ↓reduceIte]
      exact max_le hl_le hFwid_le
    · rw [HardTanhNetwork.compose_maxWidth, hmin_wid, HardTanhNetwork.reindexOut_maxWidth]
      simp only [hl2, ↓reduceIte]
      exact max_le hl_le hFwid_le
    · rw [HardTanhNetwork.compose_numHiddenNeurons, hmin_neu,
        HardTanhNetwork.reindexOut_numHiddenNeurons, hF_neu]
      have hsum_le :
          (∑ i : Fin l, ((f i).numHiddenNeurons + 2 * 1 * (ζmax - (f i).numLayers))) ≤
            l * (htnnMaxNeurons m + 2 * Nat.clog 2 m) := by
        calc ∑ i : Fin l, ((f i).numHiddenNeurons + 2 * 1 * (ζmax - (f i).numLayers))
            ≤ ∑ _i : Fin l, (htnnMaxNeurons m + 2 * Nat.clog 2 m) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [hf_neu i, hf_dep i]
              have h1 : htnnMaxNeurons (C i).card ≤ htnnMaxNeurons m :=
                htnnMaxNeurons_mono (hcard_le i)
              have h2 : ζmax - (Nat.clog 2 (C i).card + 1) ≤ Nat.clog 2 m := by omega
              omega
          _ = l * (htnnMaxNeurons m + 2 * Nat.clog 2 m) := by simp
      have hrl := htnnMaxNeurons_le_two_mul hl
      have hrm := htnnMaxNeurons_le_two_mul hm
      have hmul_le : l * (htnnMaxNeurons m + 2 * Nat.clog 2 m) ≤
          l * (4 * m - 2 + 2 * Nat.clog 2 m) := Nat.mul_le_mul_left l (by omega)
      have hbound_arith :
          (4 * l - 4) + l * (4 * m - 2 + 2 * Nat.clog 2 m) ≤
            2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 := by
        zify [show 4 ≤ 4 * l by omega, show 2 ≤ 4 * m by omega,
          show 2 ≤ 2 * l * (1 + 2 * m + Nat.clog 2 m) by nlinarith]
        nlinarith
      calc htnnMaxNeurons l + ∑ i : Fin l,
            ((f i).numHiddenNeurons + 2 * 1 * (ζmax - (f i).numLayers))
          ≤ (4 * l - 4) + l * (htnnMaxNeurons m + 2 * Nat.clog 2 m) := by omega
        _ ≤ (4 * l - 4) + l * (4 * m - 2 + 2 * Nat.clog 2 m) := by omega
        _ ≤ 2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 := hbound_arith

/-- Scalar min-max exact representation in indicator width form for `1 < l`:
whenever `1 < l`, the indicator `if 1 < l then l * max m 2 else 0` matches `l * max m 2`. -/
theorem exists_htnn_scalar_minMax_gt_one {nx m l : ℕ} (hm : 1 ≤ m) (hl : 1 < l)
    {X : Set (Fin nx → ℝ)} (hX : IsCompact X)
    (c : Fin m → Fin nx → ℝ) (d : Fin m → ℝ)
    (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty) :
    ∃ net : HardTanhNetwork nx 1,
      (∀ x ∈ X, net.eval x 0 = minMaxEval (Nat.zero_lt_of_lt hl) c d C hC x) ∧
      net.numLayers ≤ Nat.clog 2 l + Nat.clog 2 m + 1 ∧
      net.maxWidth ≤ (if 1 < l then l * max m 2 else 0) ∧
      net.numHiddenNeurons ≤ 2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 := by
  obtain ⟨net, hev, hdep, hwid, _, hneu⟩ :=
    exists_htnn_scalar_minMax hm (Nat.le_of_lt hl) hX c d C hC
  refine ⟨net, hev, hdep, ?_, hneu⟩
  simpa [hl] using hwid

/-- Width-zero impossibility witness for `l = 1`:
for `nx = 1`, compact domain `X = {x | x 0 ∈ Icc (-1) 1}`, `l = 1`, `m = 2`, and the convex
max-affine function `M(x) = max(0, x 0)` (which is a valid min-max function with `l = 1, m = 2`),
the indicator formula `if 1 < l then l * max m 2 else 0` evaluates to `0`, yet no `HardTanhNetwork`
with `maxWidth ≤ 0` can represent `M` on `X`. -/
theorem not_width_zero_scalar_minMax_l_eq_one :
    let X : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc (-1 : ℝ) 1}
    let c : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1]
    let d : Fin 2 → ℝ := ![0, 0]
    let C : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
    IsCompact X ∧
    ¬ ∃ net : HardTanhNetwork 1 1,
      (∀ x ∈ X, net.eval x 0 =
        minMaxEval Nat.zero_lt_one c d C (fun _ ↦ Finset.univ_nonempty) x) ∧
      net.maxWidth ≤ 0 := by
  intro X c d C
  have hX_comp : IsCompact X := by
    have heq : X = (fun t : ℝ ↦ fun _ : Fin 1 ↦ t) '' Icc (-1 : ℝ) 1 := by
      ext x
      simp only [X, mem_ofPred_eq, mem_image]
      refine ⟨fun hx ↦ ⟨x 0, hx, funext fun i ↦ by fin_cases i; rfl⟩, ?_⟩
      rintro ⟨t, ht, rfl⟩
      exact ht
    rw [heq]
    exact isCompact_Icc.image (continuous_pi fun _ ↦ continuous_id)
  refine ⟨hX_comp, ?_⟩
  rintro ⟨net, hev, hwid⟩
  have haff : ∀ {a b : ℕ} (N : HardTanhNetwork a b), N.maxWidth = 0 →
      ∃ (W : Matrix (Fin b) (Fin a) ℝ) (v : Fin b → ℝ), ∀ x, N.eval x = W *ᵥ x + v := by
    intro a b N
    induction N with
    | affine W v => intro _; exact ⟨W, v, fun _ ↦ rfl⟩
    | @cons _ midDim _ L tail ih =>
      intro hw
      simp only [HardTanhNetwork.maxWidth_cons] at hw
      have hmid : midDim = 0 := by omega
      have htail : tail.maxWidth = 0 := by omega
      obtain ⟨W, v, hW⟩ := ih htail
      subst hmid
      refine ⟨0, v, fun x ↦ ?_⟩
      rw [HardTanhNetwork.eval_cons, hW]
      ext i
      simp [Matrix.mulVec, dotProduct]
  obtain ⟨W, v, hW⟩ := haff net (Nat.eq_zero_of_le_zero hwid)
  have heval_pt : ∀ t ∈ Icc (-1 : ℝ) 1,
      W 0 0 * t + v 0 = max 0 t := fun t ht ↦ by
    let x : Fin 1 → ℝ := fun _ ↦ t
    have hx : x ∈ X := ht
    have h1 := hev x hx
    rw [hW x] at h1
    have hlhs : (W *ᵥ x + v) 0 = W 0 0 * t + v 0 := by
      simp [Matrix.mulVec, dotProduct, x]
    have hrhs : minMaxEval Nat.zero_lt_one c d C (fun _ ↦ Finset.univ_nonempty) x = max 0 t := by
      have hC : ∀ i : Fin 1, (C i).Nonempty := fun _ ↦ Finset.univ_nonempty
      change minMaxEval Nat.zero_lt_one c d C hC x = max 0 t
      rw [minMaxEval_def]
      have huniv2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      have hinf : (Finset.univ : Finset (Fin 1)).inf' ⟨0, Finset.mem_univ 0⟩
          (fun i ↦ (C i).sup' (hC i) fun j ↦ c j ⬝ᵥ x + d j) =
          (C 0).sup' (hC 0) fun j ↦ c j ⬝ᵥ x + d j := by
        simp
      rw [hinf]
      change (Finset.univ : Finset (Fin 2)).sup' _ (fun j ↦ c j ⬝ᵥ x + d j) = max 0 t
      simp only [huniv2, c, d, x, dotProduct, Fin.sum_univ_one]
      norm_num
    linarith
  have hm1 := heval_pt (-1) (by norm_num)
  have h0 := heval_pt 0 (by norm_num)
  have hp1 := heval_pt 1 (by norm_num)
  norm_num at hm1 h0 hp1
  linarith

end Theorem1

/-! ### 4. Vector min-max exact representation -/

section Theorem2

/-- Vector min-max evaluation on `Fin nx → ℝ` producing `Fin nu → ℝ`:
coordinate `k` equals `min_{i : Fin l} max_{j ∈ C i} ((Cmat j *ᵥ x) k + d j k)`. -/
def vecMinMaxEval {nx nu m l : ℕ} (hl : 0 < l)
    (Cmat : Fin m → Matrix (Fin nu) (Fin nx) ℝ) (d : Fin m → Fin nu → ℝ)
    (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty)
    (x : Fin nx → ℝ) (k : Fin nu) : ℝ :=
  minMaxEval hl (fun j ↦ Cmat j k) (fun j ↦ d j k) C hC x

/-- Curried definitional formula for `Optimization.vecMinMaxEval`. -/
theorem vecMinMaxEval_def {nx nu m l : ℕ} (hl : 0 < l)
    (Cmat : Fin m → Matrix (Fin nu) (Fin nx) ℝ) (d : Fin m → Fin nu → ℝ)
    (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty)
    (x : Fin nx → ℝ) :
    vecMinMaxEval hl Cmat d C hC x =
      fun k ↦ minMaxEval hl (fun j ↦ Cmat j k) (fun j ↦ d j k) C hC x := rfl

/-- Coordinatewise evaluation formula for `Optimization.vecMinMaxEval`. -/
@[simp, grind =]
theorem vecMinMaxEval_apply {nx nu m l : ℕ} (hl : 0 < l)
    (Cmat : Fin m → Matrix (Fin nu) (Fin nx) ℝ) (d : Fin m → Fin nu → ℝ)
    (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty)
    (x : Fin nx → ℝ) (k : Fin nu) :
    vecMinMaxEval hl Cmat d C hC x k =
      minMaxEval hl (fun j ↦ Cmat j k) (fun j ↦ d j k) C hC x := rfl

/-- Exact HTNN representation of a vector min-max function:
for any `nu ≥ 1`, `m ≥ 1`, `l ≥ 1`, compact set `X ⊆ ℝ^{nx}`, and vector min-max function
`M(x)_k = min_{i : Fin l} max_{j ∈ C i} (Cmat j *ᵥ x + d j)_k`:
1. Each coordinate `k : Fin nu` is exactly represented on `X` by a scalar `HardTanhNetwork nx 1`,
   `f k`.
2. Their parallel connection is a single `HardTanhNetwork nx nu` exactly representing `M` on `X`
   with depth `ζ = max_k (f k).numLayers`, hidden neuron count
   `r = ∑ k, ((f k).numHiddenNeurons + 2 * (ζ - (f k).numLayers))`, and maximum hidden width
   `w ≤ ∑ k, max (f k).maxWidth 2`.
3. Consequently, the aggregate network satisfies the explicit linear-in-`(nu, l, m)` bounds:
   - `ζ ≤ Nat.clog 2 l + Nat.clog 2 m + 1`,
   - `w ≤ nu * (l * max m 2)`,
   - `r ≤ nu * (2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 + 2 * (Nat.clog 2 l + Nat.clog 2 m))`. -/
theorem exists_htnn_vector_minMax {nx nu m l : ℕ} (hnu : 1 ≤ nu) (hm : 1 ≤ m) (hl : 1 ≤ l)
    {X : Set (Fin nx → ℝ)} (hX : IsCompact X)
    (Cmat : Fin m → Matrix (Fin nu) (Fin nx) ℝ) (d : Fin m → Fin nu → ℝ)
    (C : Fin l → Finset (Fin m)) (hC : ∀ i, (C i).Nonempty) :
    ∃ (f : Fin nu → HardTanhNetwork nx 1) (F : HardTanhNetwork nx nu),
      let ζ : ℕ := Finset.univ.sup' ⟨⟨0, hnu⟩, Finset.mem_univ _⟩ fun k ↦ (f k).numLayers
      (∀ k : Fin nu, ∀ x ∈ X, (f k).eval x 0 = vecMinMaxEval hl Cmat d C hC x k) ∧
      (∀ x ∈ X, F.eval x = vecMinMaxEval hl Cmat d C hC x) ∧
      F.numLayers = ζ ∧
      F.numHiddenNeurons = ∑ k : Fin nu, ((f k).numHiddenNeurons + 2 * (ζ - (f k).numLayers)) ∧
      F.maxWidth ≤ ∑ k : Fin nu, max (f k).maxWidth 2 ∧
      F.numLayers ≤ Nat.clog 2 l + Nat.clog 2 m + 1 ∧
      F.maxWidth ≤ nu * (l * max m 2) ∧
      F.numHiddenNeurons ≤
        nu * (2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 + 2 * (Nat.clog 2 l + Nat.clog 2 m)) := by
  have hcoord : ∀ k : Fin nu, ∃ fk : HardTanhNetwork nx 1,
      (∀ x ∈ X, fk.eval x 0 = vecMinMaxEval hl Cmat d C hC x k) ∧
      fk.numLayers ≤ Nat.clog 2 l + Nat.clog 2 m + 1 ∧
      fk.maxWidth ≤ l * max m 2 ∧
      fk.numHiddenNeurons ≤ 2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 := fun k ↦ by
    obtain ⟨fk, hev, hdep, _, hwid, hneu⟩ :=
      exists_htnn_scalar_minMax hm hl hX (fun j ↦ Cmat j k) (fun j ↦ d j k) C hC
    exact ⟨fk, hev, hdep, hwid, hneu⟩
  choose f hf_eval hf_dep hf_wid hf_neu using hcoord
  obtain ⟨ePar, Fpar, hF_eval, hF_dep, hF_neu, hF_wid⟩ :=
    HardTanhNetwork.exists_parallel_of_isCompact hnu (fun _ ↦ 1) f hX
  let eIdx : Fin nu ≃ Fin (∑ _k : Fin nu, 1) :=
    { toFun := fun k ↦ ePar ⟨k, 0⟩
      invFun := fun idx ↦ (ePar.symm idx).1
      left_inv := fun k ↦ by simp
      right_inv := fun idx ↦ by
        dsimp only
        have h0 : (ePar.symm idx).2 = 0 := Subsingleton.elim _ _
        have hp : (⟨(ePar.symm idx).1, 0⟩ : Σ _ : Fin nu, Fin 1) = ePar.symm idx :=
          Sigma.ext rfl (heq_of_eq h0.symm)
        rw [hp, Equiv.apply_symm_apply] }
  let F : HardTanhNetwork nx nu := Fpar.reindexOut eIdx.symm
  let ζ : ℕ := Finset.univ.sup' ⟨⟨0, hnu⟩, Finset.mem_univ _⟩ fun k ↦ (f k).numLayers
  have hζ_le : ζ ≤ Nat.clog 2 l + Nat.clog 2 m + 1 :=
    Finset.sup'_le _ _ fun k _ ↦ hf_dep k
  refine ⟨f, F, hf_eval, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    funext k
    rw [HardTanhNetwork.reindexOut_eval]
    exact (hF_eval x hx k 0).trans (hf_eval k x hx)
  · rw [HardTanhNetwork.reindexOut_numLayers, hF_dep]
  · rw [HardTanhNetwork.reindexOut_numHiddenNeurons, hF_neu]
  · rw [HardTanhNetwork.reindexOut_maxWidth]
    simpa using hF_wid
  · rw [HardTanhNetwork.reindexOut_numLayers, hF_dep]
    exact hζ_le
  · rw [HardTanhNetwork.reindexOut_maxWidth]
    calc Fpar.maxWidth
        ≤ ∑ k : Fin nu, max (f k).maxWidth (2 * 1) := hF_wid
      _ ≤ ∑ _k : Fin nu, (l * max m 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h2 : 2 ≤ l * max m 2 := by
            calc 2 = 1 * 2 := by ring
              _ ≤ l * max m 2 := Nat.mul_le_mul hl (le_max_right m 2)
          have hwk := hf_wid k
          omega
      _ = nu * (l * max m 2) := by simp
  · rw [HardTanhNetwork.reindexOut_numHiddenNeurons, hF_neu]
    calc ∑ k : Fin nu, ((f k).numHiddenNeurons + 2 * 1 * (ζ - (f k).numLayers))
        ≤ ∑ _k : Fin nu,
            (2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 + 2 * (Nat.clog 2 l + Nat.clog 2 m)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 := hf_neu k
          have h2 := (f k).one_le_numLayers
          have h3 : ζ - (f k).numLayers ≤ Nat.clog 2 l + Nat.clog 2 m := by omega
          omega
      _ = nu * (2 * l * (1 + 2 * m + Nat.clog 2 m) - 2 + 2 * (Nat.clog 2 l + Nat.clog 2 m)) := by
          simp

/-- End-to-end non-vacuity witness on a genuine non-affine `2`-input, `2`-output, `m = 3`, `l = 2`
vector min-max function over the compact box `[-1, 1]^2`:
`M(x) = (max (-|x₀|) x₁, max (-|x₁|) x₀)` is exactly represented on `[-1, 1]^2` by a
`HardTanhNetwork 2 2` satisfying `numLayers ≤ 4`, `maxWidth ≤ 12`, and `numHiddenNeurons ≤ 80`,
and `F.eval` is provably not affine on `[-1, 1]^2`. -/
theorem exists_htnn_exact_representation_witness :
    let X : Set (Fin 2 → ℝ) := {x | ∀ i : Fin 2, x i ∈ Icc (-1 : ℝ) 1}
    let Cmat : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 0,
        Matrix.of fun i j : Fin 2 ↦ if i = j then -1 else 0,
        Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0]
    let d : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 0
    let C : Fin 2 → Finset (Fin 3) := ![{0, 2}, {1, 2}]
    let hC : ∀ i : Fin 2, (C i).Nonempty := fun i ↦ by
      fin_cases i
      · exact ⟨0, by simp [C]⟩
      · exact ⟨1, by simp [C]⟩
    IsCompact X ∧
    ∃ F : HardTanhNetwork 2 2,
      (∀ x ∈ X, F.eval x = vecMinMaxEval (by decide : 0 < 2) Cmat d C hC x) ∧
      F.numLayers ≤ 4 ∧
      F.maxWidth ≤ 12 ∧
      F.numHiddenNeurons ≤ 80 ∧
      ¬ ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
        ∀ x ∈ X, F.eval x = W *ᵥ x + b := by
  intro X Cmat d C hC
  have hX_eq : X = Set.pi Set.univ fun _ : Fin 2 ↦ Icc (-1 : ℝ) 1 := by
    ext x
    simp only [X, mem_ofPred_eq, mem_pi, mem_univ, mem_Icc, true_implies, Fin.forall_fin_two]
  have hX : IsCompact X := hX_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨_, F, _, hF_eval, _, _, _, hF_dep, hF_wid, hF_neu⟩ :=
    exists_htnn_vector_minMax (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) (by decide : 1 ≤ 2)
      hX Cmat d C hC
  have hclog2 : Nat.clog 2 2 = 1 := by decide
  have hclog3 : Nat.clog 2 3 = 2 := by decide
  have hF_dep' : F.numLayers ≤ 4 := by
    rw [hclog2, hclog3] at hF_dep; omega
  have hF_wid' : F.maxWidth ≤ 12 := by
    simpa using hF_wid
  have hF_neu' : F.numHiddenNeurons ≤ 80 := by
    rw [hclog2, hclog3] at hF_neu; omega
  refine ⟨hX, F, hF_eval, hF_dep', hF_wid', hF_neu', ?_⟩
  rintro ⟨W, b, haff⟩
  let x₁ : Fin 2 → ℝ := ![-1, -1 / 2]
  let x₂ : Fin 2 → ℝ := ![0, -1 / 2]
  let x₃ : Fin 2 → ℝ := ![1, -1 / 2]
  have hx₁ : x₁ ∈ X := fun i ↦ by fin_cases i <;> norm_num [x₁]
  have hx₂ : x₂ ∈ X := fun i ↦ by fin_cases i <;> norm_num [x₂]
  have hx₃ : x₃ ∈ X := fun i ↦ by fin_cases i <;> norm_num [x₃]
  have hev_coord0 : ∀ x : Fin 2 → ℝ,
      vecMinMaxEval (by decide : 0 < 2) Cmat d C hC x 0 =
        min (max (x 0) (x 1)) (max (-x 0) (x 1)) := fun x ↦ by
    rw [vecMinMaxEval_apply, minMaxEval_def]
    have hinf : (Finset.univ : Finset (Fin 2)).inf' ⟨0, Finset.mem_univ 0⟩
        (fun i ↦ (C i).sup' (hC i) fun j ↦ Cmat j 0 ⬝ᵥ x + d j 0) =
        min ((C 0).sup' (hC 0) fun j ↦ Cmat j 0 ⬝ᵥ x + d j 0)
            ((C 1).sup' (hC 1) fun j ↦ Cmat j 0 ⬝ᵥ x + d j 0) := by
      simp [Fin.univ_succ, Finset.inf'_insert]
    rw [hinf]
    have hs0 : (C 0).sup' (hC 0) (fun j ↦ Cmat j 0 ⬝ᵥ x + d j 0) = max (x 0) (x 1) := by
      have h02 : C 0 = {0, 2} := rfl
      have h2ne : ({2} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty 2
      have hsup : (C 0).sup' (hC 0) (fun j ↦ Cmat j 0 ⬝ᵥ x + d j 0) =
          max (Cmat 0 0 ⬝ᵥ x + d 0 0) (Cmat 2 0 ⬝ᵥ x + d 2 0) := by
        simp [h02, Finset.sup'_insert h2ne]
      rw [hsup]
      simp [Cmat, d, dotProduct, Fin.sum_univ_two]
    have hs1 : (C 1).sup' (hC 1) (fun j ↦ Cmat j 0 ⬝ᵥ x + d j 0) = max (-x 0) (x 1) := by
      have h12 : C 1 = {1, 2} := rfl
      have h2ne : ({2} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty 2
      have hsup : (C 1).sup' (hC 1) (fun j ↦ Cmat j 0 ⬝ᵥ x + d j 0) =
          max (Cmat 1 0 ⬝ᵥ x + d 1 0) (Cmat 2 0 ⬝ᵥ x + d 2 0) := by
        simp [h12, Finset.sup'_insert h2ne]
      rw [hsup]
      simp [Cmat, d, dotProduct, Fin.sum_univ_two]
    rw [hs0, hs1]
  have hv₁ : F.eval x₁ 0 = -1 / 2 := by
    rw [congrFun (hF_eval x₁ hx₁) 0, hev_coord0 x₁]
    norm_num [x₁]
  have hv₂ : F.eval x₂ 0 = 0 := by
    rw [congrFun (hF_eval x₂ hx₂) 0, hev_coord0 x₂]
    norm_num [x₂]
  have hv₃ : F.eval x₃ 0 = -1 / 2 := by
    rw [congrFun (hF_eval x₃ hx₃) 0, hev_coord0 x₃]
    norm_num [x₃]
  have ha₁ := congrFun (haff x₁ hx₁) 0
  have ha₂ := congrFun (haff x₂ hx₂) 0
  have ha₃ := congrFun (haff x₃ hx₃) 0
  rw [hv₁] at ha₁
  rw [hv₂] at ha₂
  rw [hv₃] at ha₃
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    x₁, x₂, x₃, Matrix.cons_val_zero, Matrix.cons_val_one] at ha₁ ha₂ ha₃
  linarith

end Theorem2

end Papers.arxiv_2401_05076
