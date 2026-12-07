module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Veličković, Christos
   Perivolaropoulos, Federico Barbero, Razvan Pascanu, "Softmax is not Enough (for Sharp Size
   Generalisation)", arXiv:2410.01104 (v3), https://arxiv.org/abs/2410.01104v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01104.Dispersion
public import Papers.arxiv_2410_01104.WeightsAndEntropy

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Temperature Softmax and Online Streaming Attentional Entropy

This module formalizes the adaptive-temperature softmax scheme and the online $O(1)$-state
streaming attentional entropy algorithm from Section 3 and Appendices F–G of Veličković,
Perivolaropoulos, Barbero, and Pascanu, *"Softmax is not Enough (for Sharp Size
Generalisation)"* (`arXiv:2410.01104v3`), in Lean with standard axioms:

1. **Adaptive temperature polynomial, clamping, and JAX equivalence**: defining the degree-4
   inverse-temperature polynomial `adaptivePoly`, temperature schedule `adaptiveTemp`, clamped
   inverse-temperature schedule `adaptiveBeta`, exact and epsilon-smoothed adaptive softmax maps
   (`adaptiveTemperatureSoftmax`, `jaxAdaptiveTemperatureSoftmax`,
   `jaxAdaptiveTemperatureSoftmaxEps`), and proving `adaptiveTemperatureSoftmax_eq_jax` whenever
   `H ≤ 1 / 2 ∨ 0 < adaptivePoly H`.
2. **Monotonic entropy reduction and sharpness witness**: proving that adaptive temperature never
   increases discrete Shannon entropy (`entropy_jaxAdaptiveTemperatureSoftmax_le` and
   `entropy_adaptiveTemperatureSoftmax_le`) via Boltzmann entropy monotonicity, checking the
   high-entropy negative polynomial value at `H = 10` (`adaptivePoly_ten_eq`,
   `adaptiveTemp_ten_lt_zero`, `adaptiveBeta_ten_eq_one`), and constructing an explicit 8-token
   witness with `0 < adaptiveTemp H < 1`, strictly sharper peak weight, and strictly lower
   entropy (`exists_adaptiveTemp_lt_one_and_entropy_lt`).
3. **Online streaming attentional entropy algorithm and source discrepancies**: defining the
accumulator
   state `StreamEntropyState`, streaming update `StreamEntropyState.step`, prefix runner
   `runStream`, and entropy readout `streamEntropy`, proving the loop invariant
   `runStream_invariant` and exact Shannon entropy recovery `streamEntropy_runStream_eq`, and
   verifying counterexamples for the unnegated entropy readout and unrescaled new-token recurrence
   term written in the appendix (`exists_paper_streamEntropy_sign_erratum` and
   `exists_paper_streamRecurrence_erratum`).

## Main declarations

- `Papers.arxiv_2410_01104.adaptivePoly`, `Papers.arxiv_2410_01104.adaptivePoly_def`,
  `Papers.arxiv_2410_01104.adaptivePoly_eq_horner`,
  `Papers.arxiv_2410_01104.adaptiveTemp`, `Papers.arxiv_2410_01104.adaptiveTemp_def`,
  `Papers.arxiv_2410_01104.adaptiveTemp_of_le_half`,
  `Papers.arxiv_2410_01104.adaptiveTemp_of_half_lt`,
  `Papers.arxiv_2410_01104.adaptiveTemp_le_one`,
  `Papers.arxiv_2410_01104.adaptiveBeta`, `Papers.arxiv_2410_01104.adaptiveBeta_def`,
  `Papers.arxiv_2410_01104.one_le_adaptiveBeta`,
  `Papers.arxiv_2410_01104.adaptiveTemp_pos_of_poly_pos`,
  `Papers.arxiv_2410_01104.adaptiveBeta_eq_inv_adaptiveTemp`.
- `Papers.arxiv_2410_01104.adaptiveTemperatureSoftmax`,
  `Papers.arxiv_2410_01104.jaxAdaptiveTemperatureSoftmax`,
  `Papers.arxiv_2410_01104.jaxAdaptiveTemperatureSoftmaxEps`,
  `Papers.arxiv_2410_01104.adaptiveTemperatureSoftmax_eq_jax`,
  `Papers.arxiv_2410_01104.entropy_jaxAdaptiveTemperatureSoftmax_le`,
  `Papers.arxiv_2410_01104.entropy_adaptiveTemperatureSoftmax_le`.
- `Papers.arxiv_2410_01104.adaptivePoly_ten_eq`,
  `Papers.arxiv_2410_01104.adaptivePoly_ten_lt_zero`,
  `Papers.arxiv_2410_01104.adaptiveTemp_ten_eq`,
  `Papers.arxiv_2410_01104.adaptiveTemp_ten_lt_zero`,
  `Papers.arxiv_2410_01104.adaptiveBeta_ten_eq_one`,
  `Papers.arxiv_2410_01104.exists_adaptiveTemp_lt_one_and_entropy_lt`.
- `Papers.arxiv_2410_01104.tendsto_softmaxTemp_atTop`,
  `Papers.arxiv_2410_01104.tendsto_softmaxTemp_nhdsGT_zero_of_lt_sup'`,
  `Papers.arxiv_2410_01104.tendsto_softmaxTemp_nhdsGT_zero_of_unique_max`,
  `Papers.arxiv_2410_01104.softmaxTemp_lt_inv_of_le_mean`,
  `Papers.arxiv_2410_01104.exists_pos_forall_softmaxTemp_le_iff_mean_lt`,
  `Papers.arxiv_2410_01104.exists_softmaxTemp_no_pos_maximizer`.
- `Papers.arxiv_2410_01104.StreamEntropyState`,
  `Papers.arxiv_2410_01104.streamMax`, `Papers.arxiv_2410_01104.streamMax_eq_sup'`,
  `Papers.arxiv_2410_01104.streamWeight`, `Papers.arxiv_2410_01104.streamLambda`,
  `Papers.arxiv_2410_01104.streamLambda_pos`, `Papers.arxiv_2410_01104.streamKappa`,
  `Papers.arxiv_2410_01104.StreamEntropyState.step`,
  `Papers.arxiv_2410_01104.runStream`, `Papers.arxiv_2410_01104.streamEntropy`,
  `Papers.arxiv_2410_01104.runStream_invariant`,
  `Papers.arxiv_2410_01104.streamEntropy_runStream_eq`.
- `Papers.arxiv_2410_01104.paperWrittenStreamEntropy`,
  `Papers.arxiv_2410_01104.exists_paper_streamEntropy_sign_erratum`,
  `Papers.arxiv_2410_01104.paperWrittenStep`,
  `Papers.arxiv_2410_01104.exists_paper_streamRecurrence_erratum`.

## Source correspondence

- Section 3 (Figure 4, Figure 6) and Appendix F (`\label{app:scheme}`, Equations 15–18):
  `adaptivePoly`, `adaptivePoly_eq_horner`, `adaptiveTemp`, `adaptiveBeta`,
  `adaptiveTemperatureSoftmax`, `jaxAdaptiveTemperatureSoftmax`,
  `jaxAdaptiveTemperatureSoftmaxEps`, `adaptiveTemperatureSoftmax_eq_jax`,
  `entropy_jaxAdaptiveTemperatureSoftmax_le`, `entropy_adaptiveTemperatureSoftmax_le`,
  `exists_adaptiveTemp_lt_one_and_entropy_lt`, `tendsto_softmaxTemp_atTop`,
  `tendsto_softmaxTemp_nhdsGT_zero_of_lt_sup'`,
  `tendsto_softmaxTemp_nhdsGT_zero_of_unique_max`, `softmaxTemp_lt_inv_of_le_mean`,
  `exists_pos_forall_softmaxTemp_le_iff_mean_lt`, `exists_softmaxTemp_no_pos_maximizer`.
- Appendix G: `StreamEntropyState`, `streamMax`, `streamMax_eq_sup'`,
  `streamWeight`, `streamLambda`, `streamLambda_pos`, `streamKappa`, `StreamEntropyState.step`,
  `runStream`, `streamEntropy`, `runStream_invariant`, `streamEntropy_runStream_eq`.

## Formalization Notes

- In `arXiv:2410.01104v3` (Appendix F), for a target item `i` that does not
  have the strictly largest logit (`e i < max_k e k`), although `softmaxTemp θ e i → 0` as
  `θ → 0+` (`tendsto_softmaxTemp_nhdsGT_zero_of_lt_sup'`) and `softmaxTemp θ e i → 1 / n` as
  `θ → +∞` (`tendsto_softmaxTemp_atTop`), a finite positive optimal temperature `θ_opt > 0`
  maximizing `softmaxTemp θ e i` over `(0, ∞)` exists if and only if `e i` strictly exceeds the
  arithmetic mean `(∑ k, e k) / n` (`exists_pos_forall_softmaxTemp_le_iff_mean_lt`). When
  `e i ≤ (∑ k, e k) / n` (e.g., `e = ![0, 1, 5]`, `i = 1`), `softmaxTemp θ e i < 1 / n` for all
  `θ > 0` and no finite maximizer exists (`exists_softmaxTemp_no_pos_maximizer`).
- In `arXiv:2410.01104v3` (Appendix F, Equation 18), the quartic
  polynomial `adaptivePoly H` turns negative for large entropies (e.g., `adaptivePoly 10 =
  -71621 / 1000 < 0` in `adaptivePoly_ten_eq`), so the unguarded temperature formula
  $\min(\hat{f}(H), 1)$ produces a negative temperature `-1000 / 71621 < 0`
  (`adaptiveTemp_ten_lt_zero`), whereas the JAX implementation in Figure 4 clamps
  $\beta = \max(\mathrm{poly\_fit}(H), 1) \ge 1$ (`adaptiveBeta_ten_eq_one`).
- In `arXiv:2410.01104v3` (Appendix G), the streaming entropy display
  equations write $\mathcal{K}_i^{(n)} / \Lambda_i^{(n)} - m_i^{(n)} - \log \Lambda_i^{(n)}$
  (`paperWrittenStreamEntropy`), omitting the overall minus sign of Shannon entropy
  (`paperWrittenStreamEntropy_eq_neg`) and yielding `-Real.log 2 < 0` instead of `Real.log 2 > 0`
  on a uniform two-token input (`exists_paper_streamEntropy_sign_erratum`).
- In `arXiv:2410.01104v3` (Appendix G), the streaming recurrence formulas
  for $\Lambda_i^{(N+1)}$ and $\mathcal{K}_i^{(N+1)}$ write the newly added term with
  $\lambda_{iN}^{(N)} = \exp(\mathbf{q}_i^\top \mathbf{k}_N - m_i^{(N)})$ scaled by the
  previous maximum $m_i^{(N)}$ rather than the updated maximum $m_i^{(N+1)}$
  (`paperWrittenStep`), which disagrees with the true partial sums whenever $s_N > m^{(N)}$
  (`exists_paper_streamRecurrence_erratum`).
-/

@[expose] public section

open scoped BigOperators Topology

namespace Papers.arxiv_2410_01104

/-! ### 1. Adaptive Temperature Schedule and Entropy Sharpening -/

section AdaptiveTemperature

/-- Fitted degree-4 polynomial used to predict inverse temperature from Shannon entropy `H`. -/
noncomputable def adaptivePoly (H : ℝ) : ℝ :=
  -1791 / 1000 + 4917 / 1000 * H - 23 / 10 * H ^ 2 + 481 / 1000 * H ^ 3 - 37 / 1000 * H ^ 4

/-- Definitional expansion of `adaptivePoly`. -/
lemma adaptivePoly_def (H : ℝ) :
    adaptivePoly H =
      -1791 / 1000 + 4917 / 1000 * H - 23 / 10 * H ^ 2 + 481 / 1000 * H ^ 3 -
        37 / 1000 * H ^ 4 :=
  rfl

/-- Horner-form evaluation identity matching `jnp.polyval(poly_fit, H)` for
`poly_fit = [-0.037, 0.481, -2.3, 4.917, -1.791]`. -/
lemma adaptivePoly_eq_horner (H : ℝ) :
    adaptivePoly H =
      ((((-37 / 1000 * H + 481 / 1000) * H - 23 / 10) * H + 4917 / 1000) * H - 1791 / 1000) := by
  rw [adaptivePoly_def]
  ring

/-- Adaptive temperature schedule $\hat{\theta}(H)$ returning `1` when `H ≤ 1 / 2` and
`min ((adaptivePoly H)⁻¹) 1` when `1 / 2 < H`. -/
noncomputable def adaptiveTemp (H : ℝ) : ℝ :=
  if H ≤ 1 / 2 then 1 else min ((adaptivePoly H)⁻¹) 1

/-- Definitional expansion of `adaptiveTemp`. -/
lemma adaptiveTemp_def (H : ℝ) :
    adaptiveTemp H = if H ≤ 1 / 2 then 1 else min ((adaptivePoly H)⁻¹) 1 :=
  rfl

/-- Below or at the entropy threshold `1 / 2`, `adaptiveTemp H` equals `1`. -/
lemma adaptiveTemp_of_le_half {H : ℝ} (hH : H ≤ 1 / 2) :
    adaptiveTemp H = 1 := by
  rw [adaptiveTemp_def]
  split_ifs
  rfl

/-- Strictly above the entropy threshold `1 / 2`, `adaptiveTemp H` equals
`min ((adaptivePoly H)⁻¹) 1`. -/
lemma adaptiveTemp_of_half_lt {H : ℝ} (hH : 1 / 2 < H) :
    adaptiveTemp H = min ((adaptivePoly H)⁻¹) 1 := by
  rw [adaptiveTemp_def]
  split_ifs with h
  · exact absurd hH (not_lt.mpr h)
  · rfl

/-- Adaptive temperature never exceeds `1`. -/
theorem adaptiveTemp_le_one (H : ℝ) :
    adaptiveTemp H ≤ 1 := by
  by_cases hH : H ≤ 1 / 2
  · rw [adaptiveTemp_of_le_half hH]
  · rw [adaptiveTemp_of_half_lt (lt_of_not_ge hH)]
    exact min_le_right _ _

/-- Clamped inverse-temperature schedule `beta` returning `max (adaptivePoly H) 1` when
`H > 1 / 2` and `1` otherwise. -/
noncomputable def adaptiveBeta (H : ℝ) : ℝ :=
  if H > 1 / 2 then max (adaptivePoly H) 1 else 1

/-- Definitional expansion of `adaptiveBeta`. -/
lemma adaptiveBeta_def (H : ℝ) :
    adaptiveBeta H = if H > 1 / 2 then max (adaptivePoly H) 1 else 1 :=
  rfl

/-- Clamped inverse temperature `adaptiveBeta H` is always at least `1`. -/
theorem one_le_adaptiveBeta (H : ℝ) :
    1 ≤ adaptiveBeta H := by
  rw [adaptiveBeta_def]
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- Whenever `H ≤ 1 / 2` or `0 < adaptivePoly H`, the adaptive temperature `adaptiveTemp H` is
strictly positive. -/
theorem adaptiveTemp_pos_of_poly_pos {H : ℝ} (hH : H ≤ 1 / 2 ∨ 0 < adaptivePoly H) :
    0 < adaptiveTemp H := by
  by_cases hle : H ≤ 1 / 2
  · rw [adaptiveTemp_of_le_half hle]
    exact zero_lt_one
  · have hpoly : 0 < adaptivePoly H := hH.resolve_left hle
    rw [adaptiveTemp_of_half_lt (lt_of_not_ge hle)]
    exact lt_min (inv_pos.mpr hpoly) zero_lt_one

/-- Whenever `H ≤ 1 / 2` or `0 < adaptivePoly H`, the clamped inverse temperature
`adaptiveBeta H` equals the reciprocal `(adaptiveTemp H)⁻¹`. -/
theorem adaptiveBeta_eq_inv_adaptiveTemp {H : ℝ} (hH : H ≤ 1 / 2 ∨ 0 < adaptivePoly H) :
    adaptiveBeta H = (adaptiveTemp H)⁻¹ := by
  by_cases hle : H ≤ 1 / 2
  · rw [adaptiveBeta_def, adaptiveTemp_of_le_half hle]
    split_ifs with hgt
    · exact absurd hgt (not_lt.mpr hle)
    · simp
  · have hlt : 1 / 2 < H := lt_of_not_ge hle
    have hpoly : 0 < adaptivePoly H := hH.resolve_left hle
    rw [adaptiveBeta_def, adaptiveTemp_of_half_lt hlt]
    split_ifs with hgt
    · rcases le_total (adaptivePoly H) 1 with hp1 | hp1
      · have hinv : 1 ≤ (adaptivePoly H)⁻¹ := by
          simpa only [inv_one] using inv_anti₀ hpoly hp1
        rw [max_eq_right hp1, min_eq_right hinv, inv_one]
      · have hinv : (adaptivePoly H)⁻¹ ≤ 1 := by
          simpa only [inv_one] using inv_anti₀ zero_lt_one hp1
        rw [max_eq_left hp1, min_eq_left hinv, inv_inv]
    · exact absurd hlt hgt

/-- Temperature-adapted softmax distribution `softmaxTemp (adaptiveTemp H) e`, where
`H = InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)`. -/
noncomputable def adaptiveTemperatureSoftmax {n : ℕ} (e : Fin n → ℝ) : Fin n → ℝ :=
  let H := InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)
  softmaxTemp (adaptiveTemp H) e

/-- Function-level definitional expansion of `adaptiveTemperatureSoftmax`. -/
lemma adaptiveTemperatureSoftmax_def {n : ℕ} (e : Fin n → ℝ) :
    adaptiveTemperatureSoftmax e =
      let H := InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)
      softmaxTemp (adaptiveTemp H) e :=
  rfl

/-- Pointwise evaluation formula for `adaptiveTemperatureSoftmax`. -/
@[simp, grind =]
lemma adaptiveTemperatureSoftmax_apply {n : ℕ} (e : Fin n → ℝ) (i : Fin n) :
    adaptiveTemperatureSoftmax e i =
      let H := InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)
      softmaxTemp (adaptiveTemp H) e i :=
  rfl

/-- Inverse-temperature adaptive softmax distribution
`Finset.univ.softmax (fun k ↦ adaptiveBeta H * e k)`, where
`H = InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)`. -/
noncomputable def jaxAdaptiveTemperatureSoftmax {n : ℕ} (e : Fin n → ℝ) : Fin n → ℝ :=
  let H := InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)
  Finset.univ.softmax (fun k ↦ adaptiveBeta H * e k)

/-- Function-level definitional expansion of `jaxAdaptiveTemperatureSoftmax`. -/
lemma jaxAdaptiveTemperatureSoftmax_def {n : ℕ} (e : Fin n → ℝ) :
    jaxAdaptiveTemperatureSoftmax e =
      let H := InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)
      Finset.univ.softmax (fun k ↦ adaptiveBeta H * e k) :=
  rfl

/-- Pointwise evaluation formula for `jaxAdaptiveTemperatureSoftmax`. -/
@[simp, grind =]
lemma jaxAdaptiveTemperatureSoftmax_apply {n : ℕ} (e : Fin n → ℝ) (i : Fin n) :
    jaxAdaptiveTemperatureSoftmax e i =
      let H := InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)
      Finset.univ.softmax (fun k ↦ adaptiveBeta H * e k) i :=
  rfl

/-- Epsilon-regularized inverse-temperature adaptive softmax computing entropy with
`Real.log (p k + eps)` before evaluating `adaptiveBeta`. -/
noncomputable def jaxAdaptiveTemperatureSoftmaxEps {n : ℕ} (eps : ℝ) (e : Fin n → ℝ) :
    Fin n → ℝ :=
  let p := softmaxTemp 1 e
  let H := -∑ k : Fin n, p k * Real.log (p k + eps)
  Finset.univ.softmax (fun k ↦ adaptiveBeta H * e k)

/-- Function-level definitional expansion of `jaxAdaptiveTemperatureSoftmaxEps`. -/
lemma jaxAdaptiveTemperatureSoftmaxEps_def {n : ℕ} (eps : ℝ) (e : Fin n → ℝ) :
    jaxAdaptiveTemperatureSoftmaxEps eps e =
      let p := softmaxTemp 1 e
      let H := -∑ k : Fin n, p k * Real.log (p k + eps)
      Finset.univ.softmax (fun k ↦ adaptiveBeta H * e k) :=
  rfl

/-- Pointwise evaluation formula for `jaxAdaptiveTemperatureSoftmaxEps`. -/
@[simp, grind =]
lemma jaxAdaptiveTemperatureSoftmaxEps_apply {n : ℕ} (eps : ℝ) (e : Fin n → ℝ) (i : Fin n) :
    jaxAdaptiveTemperatureSoftmaxEps eps e i =
      let p := softmaxTemp 1 e
      let H := -∑ k : Fin n, p k * Real.log (p k + eps)
      Finset.univ.softmax (fun k ↦ adaptiveBeta H * e k) i :=
  rfl

/-- At `eps = 0`, `jaxAdaptiveTemperatureSoftmaxEps 0` coincides with
`jaxAdaptiveTemperatureSoftmax`. -/
@[simp, grind =]
lemma jaxAdaptiveTemperatureSoftmaxEps_zero {n : ℕ} (e : Fin n → ℝ) :
    jaxAdaptiveTemperatureSoftmaxEps 0 e = jaxAdaptiveTemperatureSoftmax e := by
  simp [jaxAdaptiveTemperatureSoftmaxEps_def, jaxAdaptiveTemperatureSoftmax_def,
    InformationTheory.finiteShannonEntropy_def]

/-- Whenever `H ≤ 1 / 2` or `0 < adaptivePoly H`, `adaptiveTemperatureSoftmax e` coincides
with `jaxAdaptiveTemperatureSoftmax e`. -/
theorem adaptiveTemperatureSoftmax_eq_jax {n : ℕ} (e : Fin n → ℝ)
    (hH : let H := InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)
      H ≤ 1 / 2 ∨ 0 < adaptivePoly H) :
    adaptiveTemperatureSoftmax e = jaxAdaptiveTemperatureSoftmax e := by
  dsimp only at hH ⊢
  rw [adaptiveTemperatureSoftmax_def, jaxAdaptiveTemperatureSoftmax_def, softmaxTemp_def]
  have hbeta := adaptiveBeta_eq_inv_adaptiveTemp hH
  have hfun :
      (fun k : Fin n ↦
          e k / adaptiveTemp (InformationTheory.finiteShannonEntropy (softmaxTemp 1 e))) =
        fun k : Fin n ↦
          adaptiveBeta (InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)) * e k := by
    ext k
    rw [div_eq_inv_mul, hbeta]
  rw [hfun]

private lemma jaxAdaptiveTemperatureSoftmax_eq_boltzmannProb {n : ℕ} (e : Fin n → ℝ) :
    jaxAdaptiveTemperatureSoftmax e =
      boltzmannProb (adaptiveBeta (InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)))
        (-e) := by
  ext i
  rw [jaxAdaptiveTemperatureSoftmax_apply, boltzmannProb_apply, boltzmannPartition_def,
    Finset.softmax_apply]
  congr 1
  · congr 1
    simp [mul_neg, neg_neg]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_neg, neg_neg]

private lemma softmaxTemp_one_eq_boltzmannProb {n : ℕ} (e : Fin n → ℝ) :
    softmaxTemp 1 e = boltzmannProb 1 (-e) := by
  ext i
  rw [softmaxTemp_apply, boltzmannProb_apply, boltzmannPartition_def, Finset.softmax_apply]
  congr 1
  · congr 1
    simp
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp

/-- For any logit vector `e : Fin n → ℝ`, applying `jaxAdaptiveTemperatureSoftmax` never increases
Shannon entropy relative to unit-temperature `softmaxTemp 1 e`. -/
theorem entropy_jaxAdaptiveTemperatureSoftmax_le {n : ℕ} (e : Fin n → ℝ) :
    InformationTheory.finiteShannonEntropy (jaxAdaptiveTemperatureSoftmax e) ≤
      InformationTheory.finiteShannonEntropy (softmaxTemp 1 e) := by
  let H := InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)
  have h1 : (0 : ℝ) ≤ 1 := zero_le_one
  have hbeta : 1 ≤ adaptiveBeta H := one_le_adaptiveBeta H
  have hle := boltzmannEntropy_antitoneOn_nonneg (-e) h1 (h1.trans hbeta) hbeta
  dsimp only at hle
  rw [boltzmannEntropy_def, boltzmannEntropy_def,
    ← jaxAdaptiveTemperatureSoftmax_eq_boltzmannProb e,
    ← softmaxTemp_one_eq_boltzmannProb e] at hle
  exact hle

/-- Whenever `H ≤ 1 / 2` or `0 < adaptivePoly H`, applying `adaptiveTemperatureSoftmax` never
increases Shannon entropy relative to unit-temperature `softmaxTemp 1 e`. -/
theorem entropy_adaptiveTemperatureSoftmax_le {n : ℕ} (e : Fin n → ℝ)
    (hH : let H := InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)
      H ≤ 1 / 2 ∨ 0 < adaptivePoly H) :
    InformationTheory.finiteShannonEntropy (adaptiveTemperatureSoftmax e) ≤
      InformationTheory.finiteShannonEntropy (softmaxTemp 1 e) := by
  rw [adaptiveTemperatureSoftmax_eq_jax e hH]
  exact entropy_jaxAdaptiveTemperatureSoftmax_le e

end AdaptiveTemperature

/-! ### 2. High-Entropy Polynomial Sign Check and Sharpness Witness -/

section AdaptiveWitness

/-- Exact value `adaptivePoly 10 = -71621 / 1000` at high entropy `H = 10`. -/
theorem adaptivePoly_ten_eq : adaptivePoly 10 = -71621 / 1000 := by
  rw [adaptivePoly_def]; norm_num

/-- At `H = 10`, the fitted degree-4 polynomial is strictly negative (`adaptivePoly 10 < 0`). -/
theorem adaptivePoly_ten_lt_zero : adaptivePoly 10 < 0 := by
  rw [adaptivePoly_ten_eq]; norm_num

/-- At `H = 10`, the unguarded adaptive temperature formula equals `-1000 / 71621`. -/
theorem adaptiveTemp_ten_eq : adaptiveTemp 10 = -1000 / 71621 := by
  rw [adaptiveTemp_of_half_lt (by norm_num), adaptivePoly_ten_eq]; norm_num

/-- At `H = 10`, the unguarded adaptive temperature `adaptiveTemp 10` is strictly negative. -/
theorem adaptiveTemp_ten_lt_zero : adaptiveTemp 10 < 0 := by
  rw [adaptiveTemp_ten_eq]; norm_num

/-- At `H = 10`, the clamped inverse temperature `adaptiveBeta 10` evaluates to `1`. -/
theorem adaptiveBeta_ten_eq_one : adaptiveBeta 10 = 1 := by
  rw [adaptiveBeta_def]; norm_num [adaptivePoly_ten_eq]

private lemma one_lt_adaptivePoly_of_mem_Icc {H : ℝ} (h1 : 1 ≤ H) (h3 : H ≤ 3) :
    1 < adaptivePoly H := by
  set u : ℝ := H - 2
  have hu1 : -1 ≤ u := by linarith
  have hu2 : u ≤ 1 := by linarith
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith
  have hu_four : u ^ 4 ≤ 1 := by nlinarith [sq_nonneg u]
  have hid :
      adaptivePoly H - 1 =
        (1099 + 305 * u - 302 * u ^ 2 + 185 * u ^ 3 - 37 * u ^ 4) / 1000 := by
    rw [adaptivePoly_def]; simp only [u]; ring
  have hnum : 0 < 1099 + 305 * u - 302 * u ^ 2 + 185 * u ^ 3 - 37 * u ^ 4 := by
    have h305 : -305 ≤ 305 * u := by linarith
    have h302 : -302 ≤ -(302 * u ^ 2) := by linarith
    have h185 : -185 ≤ 185 * u ^ 3 := by nlinarith [sq_nonneg u]
    have h37 : -37 ≤ -(37 * u ^ 4) := by linarith
    linarith
  linarith

/-- Explicit 8-token sharpness witness `e : Fin 8 → ℝ` (`e 0 = 1`, `e i = 0` for `i ≠ 0`) for
which the initial entropy `H` lies in `(1, 3)`, yielding `0 < adaptiveTemp H < 1`,
`1 < adaptiveBeta H`, strictly increased weight on token `0`, and strictly reduced Shannon
entropy. -/
theorem exists_adaptiveTemp_lt_one_and_entropy_lt :
    ∃ e : Fin 8 → ℝ,
      let H := InformationTheory.finiteShannonEntropy (softmaxTemp 1 e)
      0 < adaptiveTemp H ∧ adaptiveTemp H < 1 ∧ 1 < adaptiveBeta H ∧
        softmaxTemp 1 e 0 < adaptiveTemperatureSoftmax e 0 ∧
        InformationTheory.finiteShannonEntropy (adaptiveTemperatureSoftmax e) < H := by
  let e : Fin 8 → ℝ := fun i ↦ if i = 0 then 1 else 0
  refine ⟨e, ?_⟩
  intro H
  set Z : ℝ := Real.exp 1 + 7
  have hZ_pos : 0 < Z := by positivity
  have hsum_exp : ∑ k : Fin 8, Real.exp (e k / 1) = Z := by
    rw [Fin.sum_univ_eight]
    simp [e, Z]
    ring
  have hp0 : softmaxTemp 1 e 0 = Real.exp 1 / Z := by
    rw [softmaxTemp_apply, Finset.softmax_apply, hsum_exp]
    simp [e]
  have hpi : ∀ i : Fin 8, i ≠ 0 → softmaxTemp 1 e i = 1 / Z := by
    intro i hi
    rw [softmaxTemp_apply, Finset.softmax_apply, hsum_exp]
    simp [e, hi]
  have hH_eq : H = Real.log Z - Real.exp 1 / Z := by
    have hlog0 : Real.log (Real.exp 1 / Z) = 1 - Real.log Z := by
      rw [Real.log_div (Real.exp_ne_zero 1) hZ_pos.ne', Real.log_exp]
    have hlogi : Real.log (1 / Z) = -Real.log Z := by
      rw [one_div, Real.log_inv]
    have hp_ne : ∀ i : Fin 8, i ≠ 0 →
        softmaxTemp 1 e i * Real.log (softmaxTemp 1 e i) = (1 / Z) * (-Real.log Z) := by
      intro i hi
      rw [hpi i hi, hlogi]
    rw [show H = InformationTheory.finiteShannonEntropy (softmaxTemp 1 e) from rfl,
      InformationTheory.finiteShannonEntropy_def, Fin.sum_univ_eight, hp0, hlog0,
      hp_ne 1 (by decide), hp_ne 2 (by decide), hp_ne 3 (by decide), hp_ne 4 (by decide),
      hp_ne 5 (by decide), hp_ne 6 (by decide), hp_ne 7 (by decide)]
    have hZ_ne : Z ≠ 0 := hZ_pos.ne'
    have hZ_split : Real.exp 1 = Z - 7 := by simp [Z]
    rw [hZ_split]
    field_simp
    ring
  have he3 : Real.exp 1 < 3 := by
    have hb := (abs_sub_le_iff.mp
      (Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by norm_num : 0 < 4))).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      one_pow, Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, abs_one] at hb
    norm_num at hb
    linarith
  have hH_gt : 1 < H := by
    have hexp2_lt : Real.exp 2 < Z := by
      have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have hsq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      have h9Z : (9 : ℝ) < Z := by
        have h2e : (2 : ℝ) < Real.exp 1 := by
          simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
            Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        simp only [Z]
        linarith
      linarith
    have hlog2 : (2 : ℝ) < Real.log Z := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hexp2_lt
    have hfrac_lt : Real.exp 1 / Z < 1 :=
      (div_lt_one hZ_pos).mpr (by simp only [Z]; linarith)
    linarith
  have hH_lt : H < 3 := by
    have hexp3_gt : Z < Real.exp 3 := by
      have h83 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
        have hsum4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          one_pow, Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum4
        norm_num at hsum4
        linarith
      have hpow : (8 / 3 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
        pow_le_pow_left₀ (by norm_num) h83 3
      have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hexp3] at hpow
      have hZ10 : Z < 10 := by simp only [Z]; linarith
      linarith
    have hlog3 : Real.log Z < 3 := by
      simpa only [Real.log_exp] using Real.log_lt_log hZ_pos hexp3_gt
    have hfrac_pos : 0 < Real.exp 1 / Z := by positivity
    linarith
  have hpoly_gt : 1 < adaptivePoly H :=
    one_lt_adaptivePoly_of_mem_Icc hH_gt.le hH_lt.le
  have hhalf_lt : 1 / 2 < H := by linarith
  have hbeta_eq : adaptiveBeta H = adaptivePoly H := by
    rw [adaptiveBeta_def]
    split_ifs with h
    · exact max_eq_left hpoly_gt.le
    · exact absurd hhalf_lt h
  have hbeta_gt : 1 < adaptiveBeta H := hbeta_eq ▸ hpoly_gt
  have htemp_eq : adaptiveTemp H = (adaptivePoly H)⁻¹ := by
    rw [adaptiveTemp_of_half_lt hhalf_lt,
      min_eq_left (inv_le_one_of_one_le₀ hpoly_gt.le)]
  have htemp_pos : 0 < adaptiveTemp H := by
    rw [htemp_eq]
    exact inv_pos.mpr (zero_lt_one.trans hpoly_gt)
  have htemp_lt : adaptiveTemp H < 1 := by
    rw [htemp_eq]
    exact inv_lt_one_of_one_lt₀ hpoly_gt
  refine ⟨htemp_pos, htemp_lt, hbeta_gt, ?_, ?_⟩
  · set θ := adaptiveTemp H
    have hinv_gt : 1 < 1 / θ := (one_lt_div htemp_pos).mpr htemp_lt
    have hexp_gt : Real.exp 1 < Real.exp (1 / θ) := Real.exp_lt_exp.mpr hinv_gt
    have hsum_θ : ∑ k : Fin 8, Real.exp (e k / θ) = Real.exp (1 / θ) + 7 := by
      rw [Fin.sum_univ_eight]
      simp [e]
      ring
    have had0 : adaptiveTemperatureSoftmax e 0 =
        Real.exp (1 / θ) / (Real.exp (1 / θ) + 7) := by
      rw [adaptiveTemperatureSoftmax_apply]
      change softmaxTemp θ e 0 = _
      rw [softmaxTemp_apply, Finset.softmax_apply, hsum_θ]
      simp [e]
    rw [hp0, had0, div_lt_div_iff₀ hZ_pos (by positivity)]
    simp only [Z]
    linarith
  · set β := adaptiveBeta H
    have hle_or : H ≤ 1 / 2 ∨ 0 < adaptivePoly H := Or.inr (zero_lt_one.trans hpoly_gt)
    have had_eq : adaptiveTemperatureSoftmax e = boltzmannProb β (-e) := by
      rw [adaptiveTemperatureSoftmax_eq_jax e hle_or,
        jaxAdaptiveTemperatureSoftmax_eq_boltzmannProb e]
    have hent_ad :
        InformationTheory.finiteShannonEntropy (adaptiveTemperatureSoftmax e) =
          boltzmannEntropy β (-e) := by
      rw [had_eq, boltzmannEntropy_def]
    have hent_1 : H = boltzmannEntropy 1 (-e) := by
      rw [boltzmannEntropy_def, ← softmaxTemp_one_eq_boltzmannProb e]
    rw [hent_ad, hent_1]
    have hanti : StrictAntiOn (fun b ↦ boltzmannEntropy b (-e)) (Set.Icc 1 β) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 1 β)
        (fun b _ ↦ (hasDerivAt_boltzmannEntropy (by omega : 0 < 8) b (-e)).continuousAt
          |>.continuousWithinAt)
        fun b hb ↦ ?_
      rw [interior_Icc] at hb
      have hb_pos : 0 < b := zero_lt_one.trans hb.1
      rw [(hasDerivAt_boltzmannEntropy (by omega : 0 < 8) b (-e)).deriv]
      set p := boltzmannProb b (-e)
      set μ := ∑ j : Fin 8, (-e j) * p j
      have hp0_pos : 0 < p 0 := boltzmannProb_pos (by omega : 0 < 8) b (-e) 0
      have hp1_pos : 0 < p 1 := boltzmannProb_pos (by omega : 0 < 8) b (-e) 1
      set m := min (p 0) (p 1)
      have hm_pos : 0 < m := lt_min hp0_pos hp1_pos
      have hterm_nonneg : ∀ i : Fin 8, 0 ≤ (-e i - μ) ^ 2 * p i := fun i ↦
        mul_nonneg (sq_nonneg _) (boltzmannProb_nonneg b (-e) i)
      have hpair_le : (-e 0 - μ) ^ 2 * p 0 + (-e 1 - μ) ^ 2 * p 1 ≤
          ∑ i : Fin 8, (-e i - μ) ^ 2 * p i := by
        rw [Fin.sum_univ_eight]
        linarith [hterm_nonneg 2, hterm_nonneg 3, hterm_nonneg 4, hterm_nonneg 5,
          hterm_nonneg 6, hterm_nonneg 7]
      have he0 : -e 0 = -1 := by simp [e]
      have he1 : -e 1 = 0 := by simp [e]
      have h0_ge : (-1 - μ) ^ 2 * m ≤ (-e 0 - μ) ^ 2 * p 0 := by
        rw [he0]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
      have h1_ge : (0 - μ) ^ 2 * m ≤ (-e 1 - μ) ^ 2 * p 1 := by
        rw [he1]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
      have hquad : (1 / 2 : ℝ) ≤ (-1 - μ) ^ 2 + (0 - μ) ^ 2 := by
        nlinarith [sq_nonneg (μ + 1 / 2)]
      have hvar_pos : 0 < ∑ i : Fin 8, (-e i - μ) ^ 2 * p i := by
        have hm_half : 0 < (1 / 2 : ℝ) * m := by positivity
        have hmul_le : (1 / 2 : ℝ) * m ≤ ((-1 - μ) ^ 2 + (0 - μ) ^ 2) * m :=
          mul_le_mul_of_nonneg_right hquad hm_pos.le
        linarith
      exact neg_neg_of_pos (mul_pos hb_pos hvar_pos)
    exact hanti ⟨le_rfl, hbeta_gt.le⟩ ⟨hbeta_gt.le, le_rfl⟩ hbeta_gt

end AdaptiveWitness

/-! ### 2b. Extremal Temperature Limits and Optimal Temperature Existence -/

section OptimalTemperatureRegime

/-- As temperature `θ → +∞`, `softmaxTemp θ e i` converges to the uniform probability `(n : ℝ)⁻¹`
for `0 < n`. -/
theorem tendsto_softmaxTemp_atTop {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ) (i : Fin n) :
    Filter.Tendsto (fun θ : ℝ ↦ softmaxTemp θ e i) Filter.atTop (nhds (n : ℝ)⁻¹) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hexp : ∀ k : Fin n, Filter.Tendsto (fun θ : ℝ ↦ Real.exp (e k / θ)) Filter.atTop (nhds 1) :=
    fun k ↦ by
      have hdiv : Filter.Tendsto (fun θ : ℝ ↦ e k / θ) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hcomp := (Real.continuous_exp.tendsto 0).comp hdiv
      rw [Real.exp_zero] at hcomp
      exact hcomp
  have hsum_gen : ∀ s : Finset (Fin n),
      Filter.Tendsto (fun θ : ℝ ↦ ∑ k ∈ s, Real.exp (e k / θ)) Filter.atTop
        (nhds (s.card : ℝ)) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      have hadd := (hexp a).add ih
      rwa [add_comm (1 : ℝ) (s.card : ℝ)] at hadd
  have hsum :
      Filter.Tendsto (fun θ : ℝ ↦ ∑ k : Fin n, Real.exp (e k / θ)) Filter.atTop (nhds (n : ℝ)) := by
    simpa [Finset.card_univ, Fintype.card_fin] using hsum_gen Finset.univ
  have hquot := (hexp i).div hsum hn_ne
  rw [one_div] at hquot
  exact hquot.congr fun θ ↦ (Finset.softmax_apply Finset.univ (fun k ↦ e k / θ) i).symm

/-- If `e i` is strictly below the maximum logit `sup' e`, then `softmaxTemp θ e i → 0` as
`θ → 0+`. -/
theorem tendsto_softmaxTemp_nhdsGT_zero_of_lt_sup' {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ)
    {i : Fin n} (hlt : e i < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e) :
    Filter.Tendsto (fun θ : ℝ ↦ softmaxTemp θ e i) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  let hnne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hinf_lt : Finset.univ.inf' hnne (-e) < (-e) i := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hnne e
    have h1 : Finset.univ.inf' hnne (-e) ≤ -e j₀ := Finset.inf'_le (-e) (Finset.mem_univ j₀)
    have h2 : -e j₀ < -e i := neg_lt_neg (hj₀ ▸ hlt)
    exact h1.trans_lt h2
  have hsoft :=
    (Finset.tendsto_softmax_neg_mul_atTop_of_gt hnne (-e) hinf_lt).comp tendsto_inv_nhdsGT_zero
  refine hsoft.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ _
  dsimp only [Function.comp_def]
  rw [softmaxTemp_apply]
  congr 1
  ext k
  simp [div_eq_inv_mul]

/-- If `i` is the unique global maximizer of `e`, then `softmaxTemp θ e i → 1` as `θ → 0+`. -/
theorem tendsto_softmaxTemp_nhdsGT_zero_of_unique_max {n : ℕ} (e : Fin n → ℝ) {i : Fin n}
    (hmax : ∀ j : Fin n, j ≠ i → e j < e i) :
    Filter.Tendsto (fun θ : ℝ ↦ softmaxTemp θ e i) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  classical
  have hn : 0 < n := i.pos
  let hnne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hinf_eq : (-e) i = Finset.univ.inf' hnne (-e) := by
    refine le_antisymm ?_ (Finset.inf'_le (-e) (Finset.mem_univ i))
    refine Finset.le_inf' hnne (-e) fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; exact le_rfl
    · exact neg_le_neg (hmax j hji).le
  have hset :
      {j ∈ ((Finset.univ : Finset (Fin n)) : Set (Fin n)) |
        (-e) j = Finset.univ.inf' hnne (-e)} = {i} := by
    ext j
    constructor
    · rintro ⟨_, hj_eq⟩
      have hj_val : e j = e i := by
        have h1 : (-e) j = (-e) i := hj_eq.trans hinf_eq.symm
        rw [Pi.neg_apply, Pi.neg_apply] at h1
        linarith
      by_contra hne
      exact (hmax j (fun h ↦ hne (Set.mem_singleton_iff.mpr h))).ne hj_val
    · intro hji
      rw [Set.mem_singleton_iff.mp hji]
      exact ⟨Finset.mem_coe.mpr (Finset.mem_univ i), hinf_eq⟩
  have hsoft :=
    (Finset.tendsto_softmax_neg_mul_atTop_of_eq_inf' hnne (-e) hinf_eq).comp
      tendsto_inv_nhdsGT_zero
  rw [hset, Set.ncard_singleton, Nat.cast_one, inv_one] at hsoft
  refine hsoft.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ _
  dsimp only [Function.comp_def]
  rw [softmaxTemp_apply]
  congr 1
  ext k
  simp [div_eq_inv_mul]

/-- Whenever `e` is non-constant (`∃ k, e k ≠ e i`) and `e i ≤ (∑ k, e k) / n`, the softmax weight
`softmaxTemp θ e i` is strictly below `(n : ℝ)⁻¹` for every positive temperature `θ > 0`. -/
theorem softmaxTemp_lt_inv_of_le_mean {n : ℕ} (hn : 0 < n) {e : Fin n → ℝ} {i : Fin n}
    (hne : ∃ k : Fin n, e k ≠ e i) (hmean : e i ≤ (∑ k : Fin n, e k) / (n : ℝ))
    {θ : ℝ} (hθ : 0 < θ) :
    softmaxTemp θ e i < (n : ℝ)⁻¹ := by
  obtain ⟨k₀, hk₀⟩ := hne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hshift :
      softmaxTemp θ e i = (∑ k : Fin n, Real.exp ((e k - e i) / θ))⁻¹ := by
    have h1 := congrFun (softmaxTemp_add_const θ e (-e i)) i
    simp only [sub_eq_add_neg] at h1 ⊢
    rw [← h1, softmaxTemp_apply, Finset.softmax_apply, add_neg_cancel, zero_div, Real.exp_zero,
      one_div]
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      1 + (e k - e i) / θ ≤ Real.exp ((e k - e i) / θ) := fun k _ ↦ by
    linarith [Real.add_one_le_exp ((e k - e i) / θ)]
  have hlt₀ : 1 + (e k₀ - e i) / θ < Real.exp ((e k₀ - e i) / θ) := by
    have hdiv_ne : (e k₀ - e i) / θ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hk₀) hθ.ne'
    linarith [Real.add_one_lt_exp hdiv_ne]
  have hsum_lt :
      ∑ k : Fin n, (1 + (e k - e i) / θ) < ∑ k : Fin n, Real.exp ((e k - e i) / θ) :=
    Finset.sum_lt_sum hle ⟨k₀, Finset.mem_univ k₀, hlt₀⟩
  have hsum_lin :
      (n : ℝ) ≤ ∑ k : Fin n, (1 + (e k - e i) / θ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub_nn : 0 ≤ ∑ x : Fin n, e x - (n : ℝ) * e i := by
      have hm := (le_div_iff₀ hn_pos).mp hmean
      linarith
    exact le_add_of_nonneg_right (div_nonneg hsub_nn hθ.le)
  rw [hshift]
  exact inv_strictAnti₀ hn_pos (hsum_lin.trans_lt hsum_lt)

/-- **Necessary and sufficient condition for a finite positive optimal temperature**: for `0 < n`
and a non-maximal logit `e i < sup' e`, there exists `θ_opt > 0` maximizing `softmaxTemp θ e i`
over all `θ > 0` if and only if `e i` strictly exceeds the mean logit `(∑ k, e k) / n`. -/
theorem exists_pos_forall_softmaxTemp_le_iff_mean_lt {n : ℕ} (hn : 0 < n) (e : Fin n → ℝ)
    {i : Fin n} (hlt : e i < Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e) :
    (∃ θ_opt : ℝ, 0 < θ_opt ∧ ∀ θ : ℝ, 0 < θ → softmaxTemp θ e i ≤ softmaxTemp θ_opt e i) ↔
      (∑ k : Fin n, e k) / (n : ℝ) < e i := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  constructor
  · rintro ⟨θ_opt, hθ_opt, hmax⟩
    by_contra hnot
    have hmean : e i ≤ (∑ k : Fin n, e k) / (n : ℝ) := not_lt.mp hnot
    obtain ⟨k₀, _, hk₀_eq⟩ :=
      Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ e
    have hne : ∃ k : Fin n, e k ≠ e i := ⟨k₀, (hk₀_eq ▸ hlt).ne'⟩
    have hstrict := softmaxTemp_lt_inv_of_le_mean hn hne hmean hθ_opt
    have hlim : (n : ℝ)⁻¹ ≤ softmaxTemp θ_opt e i := by
      refine le_of_tendsto (tendsto_softmaxTemp_atTop hn e i) ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with θ hθ
      exact hmax θ hθ
    linarith
  · intro hmean_lt
    let g : ℝ → ℝ := fun b ↦ Finset.univ.softmax (fun k ↦ b * e k) i
    have hg0 : g 0 = (n : ℝ)⁻¹ := by
      let hnne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      dsimp only [g]
      simpa [zero_mul] using Finset.softmax_const hnne (0 : ℝ) i
    have hderiv_num : HasDerivAt (fun b : ℝ ↦ Real.exp (b * e i)) (e i) 0 := by
      have hlin : HasDerivAt (fun b : ℝ ↦ b * e i) (e i) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (e i)
      simpa using hlin.exp
    have hderiv_den :
        HasDerivAt (fun b : ℝ ↦ ∑ k : Fin n, Real.exp (b * e k)) (∑ k : Fin n, e k) 0 := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hlin : HasDerivAt (fun b : ℝ ↦ b * e k) (e k) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (e k)
      simpa using hlin.exp
    have hden0 : (∑ k : Fin n, Real.exp ((0 : ℝ) * e k)) = (n : ℝ) := by
      simp [Finset.card_univ]
    have hderiv_g :
        HasDerivAt g ((e i * (n : ℝ) - 1 * ∑ k : Fin n, e k) / (n : ℝ) ^ 2) 0 := by
      have hq := hderiv_num.div hderiv_den (by rw [hden0]; exact hn_ne)
      rw [hden0, zero_mul, Real.exp_zero] at hq
      exact hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun b ↦
        (Finset.softmax_apply Finset.univ (fun k ↦ b * e k) i).symm)
    have hd_pos : 0 < (e i * (n : ℝ) - 1 * ∑ k : Fin n, e k) / (n : ℝ) ^ 2 := by
      refine div_pos ?_ (sq_pos_of_pos hn_pos)
      have hm := (div_lt_iff₀ hn_pos).mp hmean_lt
      linarith
    have hsub_compl : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun x hx h0 ↦
      (Set.mem_Ioi.mp hx).ne' (Set.mem_singleton_iff.mp h0)
    have hslope :=
      (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_g).mono_left (nhdsWithin_mono 0 hsub_compl)
    have hev_slope := hslope.eventually (lt_mem_nhds hd_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_slope
    obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := hev_slope
    set β₀ : ℝ := δ_s / 2
    have hβ₀_pos : 0 < β₀ := half_pos hδ_s_pos
    have hβ₀_dist : dist β₀ 0 < δ_s := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ₀_pos]
      exact half_lt_self hδ_s_pos
    have hβ₀_slope : 0 < β₀⁻¹ * (g β₀ - g 0) := by
      have hgt : 0 < β₀⁻¹ • (g (0 + β₀) - g 0) := hδ_s hβ₀_dist hβ₀_pos
      rwa [zero_add, smul_eq_mul] at hgt
    have hg_gt : (n : ℝ)⁻¹ < g β₀ := by
      have hsub_pos : 0 < g β₀ - g 0 :=
        (mul_pos_iff_of_pos_left (inv_pos.mpr hβ₀_pos)).mp hβ₀_slope
      linarith [hg0]
    set θ₀ : ℝ := β₀⁻¹
    have hθ₀_pos : 0 < θ₀ := inv_pos.mpr hβ₀_pos
    have hθ₀_eq : softmaxTemp θ₀ e i = g β₀ := by
      rw [softmaxTemp_apply]
      dsimp only [g, θ₀]
      congr 1
      ext k
      rw [div_eq_inv_mul, inv_inv]
    set y₀ : ℝ := softmaxTemp θ₀ e i
    have hy₀_gt_inv : (n : ℝ)⁻¹ < y₀ := by
      rwa [hθ₀_eq]
    have hy₀_pos : 0 < y₀ := (inv_pos.mpr hn_pos).trans hy₀_gt_inv
    have hlim0 :=
      (tendsto_softmaxTemp_nhdsGT_zero_of_lt_sup' hn e hlt).eventually (gt_mem_nhds hy₀_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlim0
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hlim0
    have hlim_inf :=
      (tendsto_softmaxTemp_atTop hn e i).eventually (gt_mem_nhds hy₀_gt_inv)
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hlim_inf
    set a : ℝ := min (δ₀ / 2) θ₀
    set b : ℝ := max (max M₀ θ₀) 1
    have ha_pos : 0 < a := lt_min (half_pos hδ₀_pos) hθ₀_pos
    have ha_le_θ₀ : a ≤ θ₀ := min_le_right _ _
    have hθ₀_le_b : θ₀ ≤ b := (le_max_right M₀ θ₀).trans (le_max_left _ _)
    have hab_nonempty : (Set.Icc a b).Nonempty := ⟨θ₀, ha_le_θ₀, hθ₀_le_b⟩
    have hcont : ContinuousOn (fun θ : ℝ ↦ softmaxTemp θ e i) (Set.Icc a b) := by
      have hne_zero : ∀ θ ∈ Set.Icc a b, θ ≠ 0 := fun θ hθ ↦ (ha_pos.trans_le hθ.1).ne'
      have hexp_c : ∀ k : Fin n, ContinuousOn (fun θ : ℝ ↦ Real.exp (e k / θ)) (Set.Icc a b) :=
        fun k ↦ Real.continuous_exp.comp_continuousOn
          (continuousOn_const.div continuousOn_id hne_zero)
      have hden_gen : ∀ s : Finset (Fin n),
          ContinuousOn (fun θ : ℝ ↦ ∑ k ∈ s, Real.exp (e k / θ)) (Set.Icc a b) := by
        intro s
        induction s using Finset.induction with
        | empty => simp [continuousOn_const]
        | insert x s hx ih =>
          have hfn : (fun θ : ℝ ↦ ∑ k ∈ insert x s, Real.exp (e k / θ)) =
              (fun θ : ℝ ↦ Real.exp (e x / θ) + ∑ k ∈ s, Real.exp (e k / θ)) := by
            ext θ
            exact Finset.sum_insert hx
          rw [hfn]
          exact (hexp_c x).add ih
      have hden_ne : ∀ θ ∈ Set.Icc a b, (∑ k : Fin n, Real.exp (e k / θ)) ≠ 0 := fun θ _ ↦
        (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩).ne'
      exact ((hexp_c i).div (hden_gen Finset.univ) hden_ne).congr fun θ _ ↦
        Finset.softmax_apply Finset.univ (fun k ↦ e k / θ) i
    obtain ⟨θ_opt, hθ_mem, hθ_max⟩ := isCompact_Icc.exists_isMaxOn hab_nonempty hcont
    have hy₀_le_opt : y₀ ≤ softmaxTemp θ_opt e i :=
      hθ_max ⟨ha_le_θ₀, hθ₀_le_b⟩
    refine ⟨θ_opt, ha_pos.trans_le hθ_mem.1, fun θ hθ ↦ ?_⟩
    by_cases h_lo : θ < a
    · have hdist : dist θ 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ]
        exact h_lo.trans_le ((min_le_left _ _).trans (half_le_self hδ₀_pos.le))
      exact (hδ₀ hdist hθ).le.trans hy₀_le_opt
    · by_cases h_hi : b < θ
      · have hM_le : M₀ ≤ θ :=
          ((le_max_left M₀ θ₀).trans (le_max_left _ _)).trans h_hi.le
        exact (hM₀ θ hM_le).le.trans hy₀_le_opt
      · exact hθ_max ⟨not_lt.mp h_lo, not_lt.mp h_hi⟩

/-- **Sub-mean non-maximal logit counterexample**: for `n = 3`, `e = ![0, 1, 5]`, and target item
`i = 1`, `e 1 < sup' e`, `softmaxTemp θ e 1 → 0` as `θ → 0+`, and `softmaxTemp θ e 1 → 1 / 3` as
`θ → +∞`, yet `softmaxTemp θ e 1 < 1 / 3` for all `θ > 0` and no positive temperature `θ_opt > 0`
maximizes `softmaxTemp θ e 1` on `(0, ∞)`. -/
theorem exists_softmaxTemp_no_pos_maximizer :
    ∃ (e : Fin 3 → ℝ) (i : Fin 3),
      let hnne : (Finset.univ : Finset (Fin 3)).Nonempty := Finset.univ_nonempty
      e i < Finset.univ.sup' hnne e ∧
      Filter.Tendsto (fun θ : ℝ ↦ softmaxTemp θ e i) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun θ : ℝ ↦ softmaxTemp θ e i) Filter.atTop (nhds (1 / 3 : ℝ)) ∧
      (∀ θ : ℝ, 0 < θ → softmaxTemp θ e i < 1 / 3) ∧
      ¬ (∃ θ_opt : ℝ, 0 < θ_opt ∧
          ∀ θ : ℝ, 0 < θ → softmaxTemp θ e i ≤ softmaxTemp θ_opt e i) := by
  let e : Fin 3 → ℝ := ![0, 1, 5]
  have hn : 0 < 3 := by omega
  let hnne : (Finset.univ : Finset (Fin 3)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : e 1 < Finset.univ.sup' hnne e := by
    have hle5 : (5 : ℝ) ≤ Finset.univ.sup' hnne e := by
      have h2 := Finset.le_sup' e (Finset.mem_univ (2 : Fin 3))
      have he2 : e 2 = 5 := by simp [e]
      linarith
    have he1 : e 1 = 1 := by simp [e]
    linarith
  have hmean : e 1 ≤ (∑ k : Fin 3, e k) / (3 : ℝ) := by
    rw [Fin.sum_univ_three]
    simp [e]
    norm_num
  have hne : ∃ k : Fin 3, e k ≠ e 1 := ⟨2, by simp [e]⟩
  refine ⟨e, 1, hlt, tendsto_softmaxTemp_nhdsGT_zero_of_lt_sup' hn e hlt, ?_, ?_, ?_⟩
  · simpa only [one_div, Nat.cast_ofNat] using tendsto_softmaxTemp_atTop hn e 1
  · intro θ hθ
    simpa only [one_div, Nat.cast_ofNat] using softmaxTemp_lt_inv_of_le_mean hn hne hmean hθ
  · rw [exists_pos_forall_softmaxTemp_le_iff_mean_lt hn e hlt]
    exact not_lt.mpr hmean

end OptimalTemperatureRegime

/-! ### 3. Online Streaming Attentional Entropy Algorithm and Appendix Errata -/

section StreamingEntropy

/-- State carried across tokens by the $O(1)$-memory streaming attentional entropy algorithm:
running logit maximum `m`, shifted partition sum `lam`, and shifted logit-weighted sum `kap`. -/
@[ext]
structure StreamEntropyState where
  /-- Running maximum logit over processed tokens. -/
  m : ℝ
  /-- Running shifted partition sum $\sum_{j < N} \exp(s_j - m)$. -/
  lam : ℝ
  /-- Running shifted logit-weighted sum $\sum_{j < N} \exp(s_j - m) s_j$. -/
  kap : ℝ

/-- Prefix maximum `max_{j < N} s j` over the first `0 < N` logits of a stream `s : ℕ → ℝ`. -/
noncomputable def streamMax (s : ℕ → ℝ) : (N : ℕ) → 0 < N → ℝ
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => s 0
  | n + 2, _ => max (streamMax s (n + 1) (Nat.succ_pos n)) (s (n + 1))

/-- Base-case equation `streamMax s 1 h = s 0`. -/
@[simp, grind =]
lemma streamMax_one (s : ℕ → ℝ) (h : 0 < 1) : streamMax s 1 h = s 0 := rfl

/-- Recurrence equation `streamMax s (N + 1) hN1 = max (streamMax s N hN) (s N)`. -/
lemma streamMax_succ (s : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (hN1 : 0 < N + 1) :
    streamMax s (N + 1) hN1 = max (streamMax s N hN) (s N) := by
  rcases N with _ | n
  · exact absurd hN (Nat.lt_irrefl 0)
  · rfl

/-- For `0 < N`, `streamMax s N hN` coincides with `(Finset.range N).sup' _ s`. -/
theorem streamMax_eq_sup' (s : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    streamMax s N hN = (Finset.range N).sup' ⟨0, Finset.mem_range.mpr hN⟩ s := by
  induction N with
  | zero => exact absurd hN (Nat.lt_irrefl 0)
  | succ n ih =>
    rcases n with _ | m
    · simp [streamMax_one]
    · have hm : 0 < m + 1 := Nat.succ_pos m
      have hne : (Finset.range (m + 1)).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
      rw [streamMax_succ s hm hN, ih hm]
      refine le_antisymm ?_ ?_
      · refine max_le
          (Finset.sup'_le hne s fun j hj ↦
            Finset.le_sup' s (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))
          (Finset.le_sup' s (Finset.mem_range.mpr (Nat.lt_succ_self (m + 1))))
      · refine Finset.sup'_le _ s fun j hj ↦ ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hj' | rfl
        · exact le_max_of_le_left (Finset.le_sup' s (Finset.mem_range.mpr hj'))
        · exact le_max_right _ _

/-- Max-shifted exponential weight `Real.exp (s j - streamMax s N hN)` for prefix length `N`. -/
noncomputable def streamWeight (s : ℕ → ℝ) (N : ℕ) (hN : 0 < N) (j : ℕ) : ℝ :=
  Real.exp (s j - streamMax s N hN)

/-- Definitional expansion of `streamWeight`. -/
lemma streamWeight_def (s : ℕ → ℝ) (N : ℕ) (hN : 0 < N) (j : ℕ) :
    streamWeight s N hN j = Real.exp (s j - streamMax s N hN) := rfl

/-- Exact max-shifted partition sum `∑ j ∈ Finset.range N, streamWeight s N hN j`. -/
noncomputable def streamLambda (s : ℕ → ℝ) (N : ℕ) (hN : 0 < N) : ℝ :=
  ∑ j ∈ Finset.range N, streamWeight s N hN j

/-- Definitional expansion of `streamLambda`. -/
lemma streamLambda_def (s : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    streamLambda s N hN = ∑ j ∈ Finset.range N, streamWeight s N hN j := rfl

/-- For `0 < N`, the shifted partition sum `streamLambda s N hN` is strictly positive. -/
theorem streamLambda_pos (s : ℕ → ℝ) (N : ℕ) (hN : 0 < N) : 0 < streamLambda s N hN :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_range.mpr hN⟩

/-- Exact max-shifted logit-weighted sum `∑ j ∈ Finset.range N, streamWeight s N hN j * s j`. -/
noncomputable def streamKappa (s : ℕ → ℝ) (N : ℕ) (hN : 0 < N) : ℝ :=
  ∑ j ∈ Finset.range N, streamWeight s N hN j * s j

/-- Definitional expansion of `streamKappa`. -/
lemma streamKappa_def (s : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    streamKappa s N hN = ∑ j ∈ Finset.range N, streamWeight s N hN j * s j := rfl

namespace StreamEntropyState

/-- One $O(1)$-memory online streaming update incorporating a new logit `sNew`. -/
noncomputable def step (st : StreamEntropyState) (sNew : ℝ) : StreamEntropyState :=
  let m' := max st.m sNew
  ⟨m',
    st.lam * Real.exp (st.m - m') + Real.exp (sNew - m'),
    st.kap * Real.exp (st.m - m') + Real.exp (sNew - m') * sNew⟩

/-- Definitional expansion of `StreamEntropyState.step`. -/
lemma step_def (st : StreamEntropyState) (sNew : ℝ) :
    st.step sNew =
      let m' := max st.m sNew
      ⟨m',
        st.lam * Real.exp (st.m - m') + Real.exp (sNew - m'),
        st.kap * Real.exp (st.m - m') + Real.exp (sNew - m') * sNew⟩ := rfl

/-- Running maximum field after one `StreamEntropyState.step`. -/
@[simp, grind =]
lemma step_m (st : StreamEntropyState) (sNew : ℝ) : (st.step sNew).m = max st.m sNew := rfl

/-- Shifted partition sum field after one `StreamEntropyState.step`. -/
@[simp, grind =]
lemma step_lam (st : StreamEntropyState) (sNew : ℝ) :
    (st.step sNew).lam =
      st.lam * Real.exp (st.m - max st.m sNew) + Real.exp (sNew - max st.m sNew) := rfl

/-- Shifted logit-weighted sum field after one `StreamEntropyState.step`. -/
@[simp, grind =]
lemma step_kap (st : StreamEntropyState) (sNew : ℝ) :
    (st.step sNew).kap =
      st.kap * Real.exp (st.m - max st.m sNew) + Real.exp (sNew - max st.m sNew) * sNew := rfl

end StreamEntropyState

/-- State produced by executing the streaming entropy algorithm over the first `0 < N` items of
`s : ℕ → ℝ`. -/
noncomputable def runStream (s : ℕ → ℝ) : (N : ℕ) → 0 < N → StreamEntropyState
  | 0, h => False.elim (Nat.lt_irrefl 0 h)
  | 1, _ => ⟨s 0, 1, s 0⟩
  | n + 2, _ => (runStream s (n + 1) (Nat.succ_pos n)).step (s (n + 1))

/-- Base case `runStream s 1 h = ⟨s 0, 1, s 0⟩`. -/
@[simp, grind =]
lemma runStream_one (s : ℕ → ℝ) (h : 0 < 1) : runStream s 1 h = ⟨s 0, 1, s 0⟩ := rfl

/-- Step recurrence `runStream s (N + 1) hN1 = (runStream s N hN).step (s N)`. -/
lemma runStream_succ (s : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (hN1 : 0 < N + 1) :
    runStream s (N + 1) hN1 = (runStream s N hN).step (s N) := by
  rcases N with _ | n
  · exact absurd hN (Nat.lt_irrefl 0)
  · rfl

/-- Shannon entropy readout `Real.log st.lam + st.m - st.kap / st.lam` from a
`StreamEntropyState`. -/
noncomputable def streamEntropy (st : StreamEntropyState) : ℝ :=
  Real.log st.lam + st.m - st.kap / st.lam

/-- Definitional expansion of `streamEntropy`. -/
lemma streamEntropy_def (st : StreamEntropyState) :
    streamEntropy st = Real.log st.lam + st.m - st.kap / st.lam := rfl

/-- **Streaming loop invariant**: after processing `0 < N` logits, `(runStream s N hN)` matches the
exact running maximum `streamMax`, shifted partition sum `streamLambda`, and shifted
logit-weighted sum `streamKappa`. -/
theorem runStream_invariant (s : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    (runStream s N hN).m = streamMax s N hN ∧
      (runStream s N hN).lam = streamLambda s N hN ∧
      (runStream s N hN).kap = streamKappa s N hN := by
  induction N with
  | zero => exact absurd hN (Nat.lt_irrefl 0)
  | succ n ih =>
    rcases n with _ | k
    · simp [runStream_one, streamMax_one, streamLambda_def, streamKappa_def, streamWeight_def]
    · have hk : 0 < k + 1 := Nat.succ_pos k
      obtain ⟨ihm, ihlam, ihkap⟩ := ih hk
      have hm_succ : streamMax s (k + 2) hN = max (streamMax s (k + 1) hk) (s (k + 1)) :=
        streamMax_succ s hk hN
      have hexp_rescale : ∀ j : ℕ,
          streamWeight s (k + 2) hN j =
            streamWeight s (k + 1) hk j *
              Real.exp (streamMax s (k + 1) hk - streamMax s (k + 2) hN) := by
        intro j
        rw [streamWeight_def, streamWeight_def, ← Real.exp_add]
        congr 1
        ring
      rw [runStream_succ s hk hN]
      refine ⟨?_, ?_, ?_⟩
      · rw [StreamEntropyState.step_m, ihm, hm_succ]
      · rw [StreamEntropyState.step_lam, ihm, ihlam, ← hm_succ]
        conv_rhs => rw [streamLambda_def, Finset.sum_range_succ, streamWeight_def]
        congr 1
        rw [streamLambda_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ (hexp_rescale j).symm
      · rw [StreamEntropyState.step_kap, ihm, ihkap, ← hm_succ]
        conv_rhs => rw [streamKappa_def, Finset.sum_range_succ, streamWeight_def]
        congr 1
        rw [streamKappa_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hexp_rescale j]
        ring

/-- **Exact streaming entropy recovery**: for any logit stream `s : ℕ → ℝ` and prefix length
`0 < N`, `streamEntropy (runStream s N hN)` equals the discrete Shannon entropy of
`softmaxTemp 1 (fun j : Fin N ↦ s j.1)`. -/
theorem streamEntropy_runStream_eq (s : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    streamEntropy (runStream s N hN) =
      InformationTheory.finiteShannonEntropy (softmaxTemp 1 (fun j : Fin N ↦ s j.1)) := by
  obtain ⟨hm, hlam, hkap⟩ := runStream_invariant s N hN
  let m := streamMax s N hN
  let Λ := streamLambda s N hN
  let K := streamKappa s N hN
  have hΛ_pos : 0 < Λ := streamLambda_pos s N hN
  have hΛ_ne : Λ ≠ 0 := hΛ_pos.ne'
  have hden_eq :
      (∑ k : Fin N, Real.exp (s k.1 / 1)) * Real.exp (-m) = Λ := by
    dsimp only [Λ]
    rw [Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k ↦ Real.exp (s k / 1) * Real.exp (-m)) N,
      streamLambda_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_one, ← Real.exp_add, streamWeight_def]
    congr 1
  have hp_eq : ∀ j : Fin N,
      softmaxTemp 1 (fun k : Fin N ↦ s k.1) j = streamWeight s N hN j.1 / Λ := by
    intro j
    rw [softmaxTemp_apply, Finset.softmax_apply, div_one]
    have hnum : Real.exp (s j.1) * Real.exp (-m) = streamWeight s N hN j.1 := by
      rw [← Real.exp_add, streamWeight_def]
      congr 1
    rw [← hnum, ← hden_eq, mul_div_mul_right _ _ (Real.exp_ne_zero (-m))]
  rw [InformationTheory.finiteShannonEntropy_def, ← Finset.sum_neg_distrib]
  have hterm : ∀ j : Fin N,
      -(softmaxTemp 1 (fun k : Fin N ↦ s k.1) j *
          Real.log (softmaxTemp 1 (fun k : Fin N ↦ s k.1) j)) =
        (streamWeight s N hN j.1 * Real.log Λ + m * streamWeight s N hN j.1 -
          streamWeight s N hN j.1 * s j.1) / Λ := by
    intro j
    rw [hp_eq j, streamWeight_def, Real.log_div (Real.exp_ne_zero _) hΛ_ne, Real.log_exp]
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum_w : ∑ j : Fin N, streamWeight s N hN j.1 = Λ := by
    dsimp only [Λ]
    rw [Fin.sum_univ_eq_sum_range (streamWeight s N hN) N, ← streamLambda_def]
  have hsum_ws : ∑ j : Fin N, streamWeight s N hN j.1 * s j.1 = K := by
    dsimp only [K]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ streamWeight s N hN j * s j) N, ← streamKappa_def]
  rw [hsum_w, hsum_ws, streamEntropy_def, hm, hlam, hkap]
  have hne : streamLambda s N hN ≠ 0 := hΛ_ne
  field_simp
  ring

/-- Unnegated streaming entropy readout `st.kap / st.lam - st.m - Real.log st.lam`, omitting the
overall minus sign of Shannon entropy. -/
noncomputable def paperWrittenStreamEntropy (st : StreamEntropyState) : ℝ :=
  st.kap / st.lam - st.m - Real.log st.lam

/-- Definitional expansion of `paperWrittenStreamEntropy`. -/
lemma paperWrittenStreamEntropy_def (st : StreamEntropyState) :
    paperWrittenStreamEntropy st = st.kap / st.lam - st.m - Real.log st.lam := rfl

/-- `paperWrittenStreamEntropy` is the negation of `streamEntropy`. -/
lemma paperWrittenStreamEntropy_eq_neg (st : StreamEntropyState) :
    paperWrittenStreamEntropy st = -streamEntropy st := by
  rw [paperWrittenStreamEntropy_def, streamEntropy_def]; ring

/-- **Sign-omission counterexample for unnegated streaming entropy**: for `N = 2` and the zero
stream `s = fun _ ↦ 0`, `paperWrittenStreamEntropy (runStream s 2 _) = -Real.log 2 < 0`, whereas
the true Shannon entropy is `Real.log 2 > 0`. -/
theorem exists_paper_streamEntropy_sign_erratum :
    ∃ (N : ℕ) (hN : 0 < N) (s : ℕ → ℝ),
      paperWrittenStreamEntropy (runStream s N hN) = -Real.log 2 ∧
      InformationTheory.finiteShannonEntropy (softmaxTemp 1 (fun j : Fin N ↦ s j.1)) =
        Real.log 2 ∧
      paperWrittenStreamEntropy (runStream s N hN) < 0 ∧
      0 < InformationTheory.finiteShannonEntropy (softmaxTemp 1 (fun j : Fin N ↦ s j.1)) := by
  let s : ℕ → ℝ := fun _ ↦ 0
  have hN : 0 < 2 := by omega
  have hrun2 : runStream s 2 hN = ⟨0, 2, 0⟩ := by
    rw [runStream_succ s (by omega : 0 < 1) hN, runStream_one]
    ext <;> simp [s]
    norm_num
  have htrue :
      InformationTheory.finiteShannonEntropy (softmaxTemp 1 (fun j : Fin 2 ↦ s j.1)) =
        Real.log 2 := by
    rw [← streamEntropy_runStream_eq s 2 hN, hrun2, streamEntropy_def]; simp
  have hpap : paperWrittenStreamEntropy (runStream s 2 hN) = -Real.log 2 := by
    rw [paperWrittenStreamEntropy_eq_neg, streamEntropy_runStream_eq s 2 hN, htrue]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨2, hN, s, hpap, htrue, by linarith, by linarith⟩

/-- Streaming update step scaling the new token `sNew` by `Real.exp (sNew - st.m)` (using the
previous maximum `st.m`) rather than `Real.exp (sNew - max st.m sNew)`. -/
noncomputable def paperWrittenStep (st : StreamEntropyState) (sNew : ℝ) : StreamEntropyState :=
  let m' := max st.m sNew
  ⟨m',
    st.lam * Real.exp (st.m - m') + Real.exp (sNew - st.m),
    st.kap * Real.exp (st.m - m') + Real.exp (sNew - st.m) * sNew⟩

/-- Definitional expansion of `paperWrittenStep`. -/
lemma paperWrittenStep_def (st : StreamEntropyState) (sNew : ℝ) :
    paperWrittenStep st sNew =
      let m' := max st.m sNew
      ⟨m',
        st.lam * Real.exp (st.m - m') + Real.exp (sNew - st.m),
        st.kap * Real.exp (st.m - m') + Real.exp (sNew - st.m) * sNew⟩ := rfl

/-- **Recurrence-rescaling mismatch counterexample**: for `s n = if n = 0 then 0 else 1` at
`N = 1`, `paperWrittenStep (runStream s 1 _) (s 1)` produces `.lam = Real.exp (-1) + Real.exp 1`
and `.kap = Real.exp 1` instead of the true `.lam = Real.exp (-1) + 1` and `.kap = 1`, causing
both accumulator fields and the resulting entropy readout to disagree with `runStream s 2 _`. -/
theorem exists_paper_streamRecurrence_erratum :
    ∃ (s : ℕ → ℝ) (N : ℕ) (hN : 0 < N) (hN1 : 0 < N + 1),
      (paperWrittenStep (runStream s N hN) (s N)).lam ≠ (runStream s (N + 1) hN1).lam ∧
      (paperWrittenStep (runStream s N hN) (s N)).kap ≠ (runStream s (N + 1) hN1).kap ∧
      streamEntropy (paperWrittenStep (runStream s N hN) (s N)) ≠
        streamEntropy (runStream s (N + 1) hN1) := by
  let s : ℕ → ℝ := fun n ↦ if n = 0 then 0 else 1
  have h1 : 0 < 1 := by omega
  have h2 : 0 < 2 := by omega
  have herr_lam : (paperWrittenStep (runStream s 1 h1) (s 1)).lam = Real.exp (-1) + Real.exp 1 := by
    rw [runStream_one, paperWrittenStep_def]; simp [s]
  have htrue_lam : (runStream s 2 h2).lam = Real.exp (-1) + 1 := by
    rw [runStream_succ s h1 h2, runStream_one, StreamEntropyState.step_lam]; simp [s]
  have herr_kap : (paperWrittenStep (runStream s 1 h1) (s 1)).kap = Real.exp 1 := by
    rw [runStream_one, paperWrittenStep_def]; simp [s]
  have htrue_kap : (runStream s 2 h2).kap = 1 := by
    rw [runStream_succ s h1 h2, runStream_one, StreamEntropyState.step_kap]; simp [s]
  have herr_m : (paperWrittenStep (runStream s 1 h1) (s 1)).m = 1 := by
    rw [runStream_one, paperWrittenStep_def]; simp [s]
  have hexp1_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hlam_ne : (paperWrittenStep (runStream s 1 h1) (s 1)).lam ≠ (runStream s 2 h2).lam := by
    rw [herr_lam, htrue_lam]; intro h; linarith
  have hkap_ne : (paperWrittenStep (runStream s 1 h1) (s 1)).kap ≠ (runStream s 2 h2).kap := by
    rw [herr_kap, htrue_kap]; exact hexp1_gt.ne'
  have hent_ne :
      streamEntropy (paperWrittenStep (runStream s 1 h1) (s 1)) ≠
        streamEntropy (runStream s 2 h2) := by
    have htrue_le : streamEntropy (runStream s 2 h2) ≤ Real.log 2 := by
      rw [streamEntropy_runStream_eq s 2 h2, softmaxTemp_one_eq_boltzmannProb,
        ← boltzmannEntropy_def]
      simpa only [Nat.cast_ofNat] using
        boltzmannEntropy_le_log h2 1 (-(fun j : Fin 2 ↦ s j.1))
    have herr_gt : Real.log 2 < streamEntropy (paperWrittenStep (runStream s 1 h1) (s 1)) := by
      rw [streamEntropy_def, herr_lam, herr_kap, herr_m]
      have h2_lt : (2 : ℝ) < Real.exp (-1) + Real.exp 1 := by
        have h2e : (2 : ℝ) < Real.exp 1 := by
          simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
            Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith [Real.exp_pos (-1)]
      have hlog_gt : Real.log 2 < Real.log (Real.exp (-1) + Real.exp 1) :=
        Real.log_lt_log (by norm_num) h2_lt
      have hdiv_lt : Real.exp 1 / (Real.exp (-1) + Real.exp 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos (-1)])
      linarith
    linarith
  exact ⟨s, 1, h1, h2, hlam_ne, hkap_ne, hent_ne⟩

end StreamingEntropy

end Papers.arxiv_2410_01104
