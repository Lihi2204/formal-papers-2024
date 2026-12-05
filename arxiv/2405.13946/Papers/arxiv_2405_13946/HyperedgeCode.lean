module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jin Lee, Sofía González-García,
Zheng Zhang, Haewon Jeong, "Coded Computing Meets Quantum Circuit Simulation:
Coded Parallel Tensor Network Contraction Algorithm", arXiv:2405.13946 (v1),
https://arxiv.org/abs/2405.13946v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_13946/README.md.
-/

public import Papers.arxiv_2405_13946.TensorNetwork
public import Papers.arxiv_2405_13946.NetworkSlicing
public import Papers.arxiv_2405_13946.CodedScheme
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# General Hyperedge Polynomial Code for Parallel Tensor Network Contraction

This module formalizes the general hyperedge polynomial coding scheme for parallel tensor network
contraction sliced along $n$ pairwise non-adjacent $m_i$-node closed hyperedges of dimensions
$L_i$ from Lee, González-García, Zhang, and Jeong (`arXiv:2405.13946v1`): exact integer geometric
sums and divisibility $(m_i - 1) \mid (m_i^{L_i} - 1)$, mixed-radix exponent isolation, template
and worker output polynomials, per-worker realization as a contraction on `G.sliceTopology`, and
the $f$-resilient worker threshold $f + \prod_{i=1}^n \frac{m_i^{L_i} - 1}{m_i - 1}$.

## Main declarations

* `Papers.arxiv_2405_13946.geomSum`, `Papers.arxiv_2405_13946.sub_one_dvd_pow_sub_one`,
  `Papers.arxiv_2405_13946.hyperedgeBlockSize`, `Papers.arxiv_2405_13946.hyperedgePrefixProd`,
  `Papers.arxiv_2405_13946.hyperedgeTotalProd`, `Papers.arxiv_2405_13946.hyperedgePolyDegree`,
  and `Papers.arxiv_2405_13946.hyperedgeTargetDeg`: exact integer geometric sum, divisibility of
  $m^k - 1$ by $m - 1$, and mixed-radix degree and target-exponent functions.
* `Papers.arxiv_2405_13946.hyperedgeTemplatePoly`,
  `Papers.arxiv_2405_13946.hyperedgeEncodedPoly`, `Papers.arxiv_2405_13946.hyperedgeEdgePoly`,
  `Papers.arxiv_2405_13946.hyperedgeOutputPoly`, and
  `Papers.arxiv_2405_13946.hyperedgeWorkerNetwork`: hyperedge encoding polynomials, output
  polynomial degree bound, distinct-exponent slice isolation, and worker contraction model.
* `Papers.arxiv_2405_13946.hyperedgeResilientNumber`,
  `Papers.arxiv_2405_13946.hyperedgeResilientNumberDiv`,
  `Papers.arxiv_2405_13946.hyperedgeCodingScheme`, and
  `Papers.arxiv_2405_13946.topologyHyperedgeCodingScheme`: end-to-end $f$-resilient schemes and
  `sliceTopology` worker realization.

## Source correspondence

* Section IV-B Theorem 2 (`results.tex` lines 89–121): `hyperedgeResilientNumber`,
  `hyperedgeResilientNumberDiv`,
  `hyperedgeResilientNumber_eq_div`, `hyperedgeCodingScheme_isResilient`,
  `topologyHyperedgeCodingScheme_isResilient`,
  `topologyHyperedgeCodingScheme_workerEval_eq_sliceTopology_contract`,
  `exists_topologyHyperedgeCodingScheme_isResilient_div`,
  `exists_topologyHyperedgeCodingScheme_isResilient_div_of_card_le`.
* Appendix B (`appendix.tex` lines 94–187): `geomSum`,
  `sub_one_dvd_pow_sub_one`, `geomSum_eq_div`, `geomSum_sum_eq_mul_iff`, `hyperedgeTemplatePoly`,
  `hyperedgeEncodedPoly`, `hyperedgeEdgePoly_coeff_target`, `hyperedgeOutputPoly_natDegree_le`,
  `hyperedgeOutputPoly_coeff_targetDeg`, `sum_hyperedgeOutputPoly_coeff_targetDeg`.

## Formalization Notes

* Appendix B (`appendix.tex` line 165, `arXiv:2405.13946v1`): in the illustrative display for the
  last sliced index $n$, writes $\tilde{\boldsymbol{Z}}^{(k)}_- = \sum_{j=1}^{L_n}
  \boldsymbol{Z}^{(k)}_{j,-} x^{\prod_{j=1}^{n-1} \frac{m_j^{L_j}-1}{m_j-1}}$, omitting the
  factor $\frac{m_n^{j-1}-1}{m_n-1}$ from $p_n(x^{\prod_{\ell=1}^{n-1} \frac{m_\ell^{L_\ell}-1}
  {m_\ell-1}})$ stated on line 161. Formalized with the full factor in `hyperedgeEncodedPoly`; see
  `HyperedgeComparison.lean` and `README.md#formalization-notes` for the genuine-carrier
  counterexample.
-/

namespace Papers.arxiv_2405_13946

open Polynomial

public section

/-! ### 1. Geometric Sums and Hyperedge Mixed-Radix Exponents -/

/-- Exact integer geometric sum $\sum_{j=0}^{k-1} m^j$, matching $(m^k - 1)/(m - 1)$ for
$m \ge 2$ without integer division truncation. -/
def geomSum (m k : ℕ) : ℕ := ∑ j : Fin k, m ^ j.1
/-- Definitional expansion of `geomSum`. -/
theorem geomSum_def (m k : ℕ) : geomSum m k = ∑ j : Fin k, m ^ j.1 := by rw [geomSum]
@[simp] theorem geomSum_zero (m : ℕ) : geomSum m 0 = 0 := by simp [geomSum]
@[simp] theorem geomSum_one (m : ℕ) : geomSum m 1 = 1 := by simp [geomSum]

/-- Recurrence `geomSum m (k + 1) = geomSum m k + m ^ k`. -/
theorem geomSum_succ (m k : ℕ) : geomSum m (k + 1) = geomSum m k + m ^ k := by
  rw [geomSum, Fin.sum_univ_castSucc, geomSum]; rfl
/-- Horner recurrence `geomSum m (k + 1) = 1 + m * geomSum m k`. -/
theorem geomSum_succ' (m k : ℕ) : geomSum m (k + 1) = 1 + m * geomSum m k := by
  rw [geomSum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', ← Finset.mul_sum, geomSum]
/-- Base-2 geometric sum identity `geomSum 2 k = 2 ^ k - 1`. -/
theorem geomSum_two_left (k : ℕ) : geomSum 2 k = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [geomSum_succ, ih, pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide); omega
/-- Positivity of `geomSum m k` whenever `0 < k`. -/
theorem geomSum_pos {m k : ℕ} (hk : 0 < k) : 0 < geomSum m k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk); rw [geomSum_succ']; omega
/-- Monotonicity of `geomSum m` in the length argument. -/
theorem geomSum_mono_right (m : ℕ) : Monotone (geomSum m) := by
  intro a b hab; induction hab with
  | refl => exact le_rfl
  | step _ ih => rw [geomSum_succ]; exact le_trans ih (Nat.le_add_right _ _)
/-- Monotonicity of `geomSum` in the base argument. -/
theorem geomSum_mono_left {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (k : ℕ) : geomSum m₁ k ≤ geomSum m₂ k := by
  rw [geomSum, geomSum]; exact Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left hm j.1
/-- Strict monotonicity of `geomSum m` when `1 ≤ m`. -/
theorem geomSum_strictMono_right {m : ℕ} (hm : 1 ≤ m) : StrictMono (geomSum m) := by
  intro a b hab; have hle := geomSum_mono_right m hab
  have hpow : 0 < m ^ a := Nat.pow_pos hm; rw [geomSum_succ] at hle; omega
/-- Injectivity of `geomSum m` when `1 ≤ m`. -/
theorem geomSum_inj {m : ℕ} (hm : 1 ≤ m) : Function.Injective (geomSum m) :=
  (geomSum_strictMono_right hm).injective
/-- Telescoping identity `geomSum m k * (m - 1) = m ^ k - 1` whenever `1 ≤ m`. -/
theorem geomSum_mul_sub_one {m k : ℕ} (hm : 1 ≤ m) : geomSum m k * (m - 1) = m ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [geomSum_succ, add_mul, ih]
    have hpow : 1 ≤ m ^ k := Nat.one_le_pow k m hm
    have hle : m ^ k ≤ m ^ (k + 1) := Nat.pow_le_pow_right hm (Nat.le_succ k)
    have hmul : m ^ k * (m - 1) = m ^ (k + 1) - m ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    rw [hmul]; omega
/-- Exact integer divisibility `(m - 1) ∣ (m ^ k - 1)` whenever `1 ≤ m`. -/
theorem sub_one_dvd_pow_sub_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : (m - 1) ∣ (m ^ k - 1) :=
  ⟨geomSum m k, by rw [mul_comm, geomSum_mul_sub_one hm]⟩
/-- Exact division identity `geomSum m k = (m ^ k - 1) / (m - 1)` whenever `2 ≤ m`. -/
theorem geomSum_eq_div {m k : ℕ} (hm : 2 ≤ m) : geomSum m k = (m ^ k - 1) / (m - 1) := by
  rw [← geomSum_mul_sub_one (by omega : 1 ≤ m), Nat.mul_div_cancel _ (by omega)]
/-- Hyperedge exponent isolation: for `1 ≤ m`,
`∑ u : Fin m, geomSum m (f u).1 = m * geomSum m s.1 ↔ f = fun _ ↦ s`. -/
theorem geomSum_sum_eq_mul_iff {m L : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin L) (s : Fin L) :
    (∑ u : Fin m, geomSum m (f u).1) = m * geomSum m s.1 ↔ f = fun _ ↦ s := by
  refine ⟨fun heq ↦ funext fun u ↦ Fin.ext ?_, fun h ↦ by subst h; simp⟩
  have hle : ∀ v : Fin m, (f v).1 ≤ s.1 := fun v ↦ by
    by_contra hgt; push Not at hgt
    have h1 := geomSum_mono_right m hgt
    have h2 := Finset.single_le_sum (fun w _ ↦ Nat.zero_le (geomSum m (f w).1))
      (Finset.mem_univ v)
    rw [geomSum_succ'] at h1; omega
  by_contra hne
  have hlt : (∑ v : Fin m, geomSum m (f v).1) < ∑ _v : Fin m, geomSum m s.1 :=
    Finset.sum_lt_sum (fun v _ ↦ geomSum_mono_right m (hle v)) ⟨u, Finset.mem_univ u,
      (geomSum_strictMono_right hm).lt_iff_lt.mpr (lt_of_le_of_ne (hle u) hne)⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt; omega

section MixedRadix
variable {n : ℕ} {m L : Fin n → ℕ}

/-- Mixed-radix block size $\mathrm{geomSum}(m_i, L_i)$ assigned to sliced edge `i`. -/
def hyperedgeBlockSize (m L : Fin n → ℕ) (i : Fin n) : ℕ := geomSum (m i) (L i)
/-- Definitional expansion of `hyperedgeBlockSize`. -/
theorem hyperedgeBlockSize_def (m L : Fin n → ℕ) (i : Fin n) :
    hyperedgeBlockSize m L i = geomSum (m i) (L i) := by rw [hyperedgeBlockSize]
/-- Prefix product $\prod_{k < i} \mathrm{hyperedgeBlockSize}(m, L, k)$ for sliced edge `i`. -/
def hyperedgePrefixProd (m L : Fin n → ℕ) (i : Fin n) : ℕ := prefixProd (hyperedgeBlockSize m L) i
/-- Definitional expansion of `hyperedgePrefixProd`. -/
theorem hyperedgePrefixProd_def (m L : Fin n → ℕ) (i : Fin n) :
    hyperedgePrefixProd m L i = prefixProd (hyperedgeBlockSize m L) i := by
  rw [hyperedgePrefixProd]
/-- Product expansion of `hyperedgePrefixProd m L i` over `k < i`. -/
theorem hyperedgePrefixProd_eq_prod (m L : Fin n → ℕ) (i : Fin n) :
    hyperedgePrefixProd m L i =
      ∏ k : Fin i.1, hyperedgeBlockSize m L ⟨k.1, Nat.lt_trans k.2 i.2⟩ := by
  rw [hyperedgePrefixProd_def, prefixProd_def]
@[simp] theorem hyperedgePrefixProd_zero (m L : Fin n → ℕ) [NeZero n] :
    hyperedgePrefixProd m L 0 = 1 := by rw [hyperedgePrefixProd_def, prefixProd_zero]
/-- Total hyperedge product $\prod_{i=1}^n \mathrm{geomSum}(m_i, L_i)$. -/
def hyperedgeTotalProd (m L : Fin n → ℕ) : ℕ := ∏ i : Fin n, hyperedgeBlockSize m L i
/-- Definitional expansion of `hyperedgeTotalProd`. -/
theorem hyperedgeTotalProd_def (m L : Fin n → ℕ) :
    hyperedgeTotalProd m L = ∏ i : Fin n, hyperedgeBlockSize m L i := by rw [hyperedgeTotalProd]
/-- Output polynomial degree bound `hyperedgeTotalProd m L - 1`. -/
def hyperedgePolyDegree (m L : Fin n → ℕ) : ℕ := hyperedgeTotalProd m L - 1
/-- Definitional expansion of `hyperedgePolyDegree`. -/
theorem hyperedgePolyDegree_def (m L : Fin n → ℕ) :
    hyperedgePolyDegree m L = hyperedgeTotalProd m L - 1 := by rw [hyperedgePolyDegree]
/-- Target output-polynomial exponent isolating slice contraction $\boldsymbol{\sigma}_s$. -/
def hyperedgeTargetDeg (m L : Fin n → ℕ) (s : SliceIndex L) : ℕ :=
  ∑ i : Fin n, m i * geomSum (m i) (s i).1 * hyperedgePrefixProd m L i
/-- Definitional expansion of `hyperedgeTargetDeg`. -/
theorem hyperedgeTargetDeg_def (m L : Fin n → ℕ) (s : SliceIndex L) :
    hyperedgeTargetDeg m L s =
      ∑ i : Fin n, m i * geomSum (m i) (s i).1 * hyperedgePrefixProd m L i := by
  rw [hyperedgeTargetDeg]

/-- Positivity of `hyperedgeBlockSize m L i` when `∀ i, 0 < L i`. -/
theorem hyperedgeBlockSize_pos (hL : ∀ i, 0 < L i) (i : Fin n) :
    0 < hyperedgeBlockSize m L i := by rw [hyperedgeBlockSize_def]; exact geomSum_pos (hL i)
/-- Quotient formula for `hyperedgeBlockSize m L i` when `∀ i, 2 ≤ m i`. -/
theorem hyperedgeBlockSize_eq_div (hm : ∀ i, 2 ≤ m i) (i : Fin n) :
    hyperedgeBlockSize m L i = (m i ^ L i - 1) / (m i - 1) := by
  rw [hyperedgeBlockSize_def, geomSum_eq_div (hm i)]
/-- Specialization of `hyperedgeBlockSize` at multiplicity `2`: `2 ^ L i - 1`. -/
theorem hyperedgeBlockSize_two_left (L : Fin n → ℕ) (i : Fin n) :
    hyperedgeBlockSize (fun _ ↦ 2) L i = 2 ^ L i - 1 := by
  rw [hyperedgeBlockSize_def, geomSum_two_left]
/-- Identity `hyperedgeBlockSize m L i - 1 = m i * geomSum (m i) (L i - 1)`. -/
theorem hyperedgeBlockSize_sub_one (hL : ∀ i, 0 < L i) (i : Fin n) :
    hyperedgeBlockSize m L i - 1 = m i * geomSum (m i) (L i - 1) := by
  rw [hyperedgeBlockSize_def]
  have h1 : L i = (L i - 1) + 1 := (Nat.sub_add_cancel (hL i)).symm
  nth_rw 1 [h1]; rw [geomSum_succ']; omega
/-- Positivity of `hyperedgePrefixProd m L i` when `∀ i, 0 < L i`. -/
theorem hyperedgePrefixProd_pos (hL : ∀ i, 0 < L i) (i : Fin n) :
    0 < hyperedgePrefixProd m L i := by
  rw [hyperedgePrefixProd_def]; exact prefixProd_pos (hyperedgeBlockSize_pos hL) i
/-- Positivity of `hyperedgeTotalProd m L` when `∀ i, 0 < L i`. -/
theorem hyperedgeTotalProd_pos (hL : ∀ i, 0 < L i) : 0 < hyperedgeTotalProd m L := by
  rw [hyperedgeTotalProd_def]; exact Finset.prod_pos fun i _ ↦ hyperedgeBlockSize_pos hL i
/-- Product-of-quotients formula for `hyperedgeTotalProd m L` when `∀ i, 2 ≤ m i`. -/
theorem hyperedgeTotalProd_eq_prod_div (hm : ∀ i, 2 ≤ m i) :
    hyperedgeTotalProd m L = ∏ i : Fin n, (m i ^ L i - 1) / (m i - 1) := by
  rw [hyperedgeTotalProd_def]
  exact Finset.prod_congr rfl fun i _ ↦ hyperedgeBlockSize_eq_div hm i

/-- Mixed-radix telescoping sum expression for `hyperedgePolyDegree`. -/
theorem hyperedgePolyDegree_eq_sum (hL : ∀ i, 0 < L i) :
    hyperedgePolyDegree m L =
      ∑ i : Fin n, (hyperedgeBlockSize m L i - 1) * hyperedgePrefixProd m L i := by
  rw [hyperedgePolyDegree_def, hyperedgeTotalProd_def, ← numSlices_def]
  simpa [hyperedgePrefixProd_def] using (sum_pred_mul_prefixProd (hyperedgeBlockSize_pos hL)).symm

private theorem mul_geomSum_lt_blockSize (m L : Fin n → ℕ) (i : Fin n) (s_i : Fin (L i)) :
    m i * geomSum (m i) s_i.1 < hyperedgeBlockSize m L i := by
  have h1 : 1 ≤ L i := s_i.pos
  have hgs : hyperedgeBlockSize m L i = 1 + m i * geomSum (m i) (L i - 1) := by
    rw [hyperedgeBlockSize_def]; nth_rw 1 [← Nat.sub_add_cancel h1]; rw [geomSum_succ']
  have hs : s_i.1 ≤ L i - 1 := by omega
  have hm_le := Nat.mul_le_mul_left (m i) (geomSum_mono_right (m i) hs)
  omega

/-- Every target exponent `hyperedgeTargetDeg m L s` is at most `hyperedgePolyDegree m L`. -/
theorem hyperedgeTargetDeg_le_degree (hL : ∀ i, 0 < L i) (s : SliceIndex L) :
    hyperedgeTargetDeg m L s ≤ hyperedgePolyDegree m L := by
  rw [hyperedgeTargetDeg_def, hyperedgePolyDegree_eq_sum hL]
  refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ ?_
  rw [hyperedgeBlockSize_sub_one hL i]
  have hs : (s i).1 ≤ L i - 1 := by have := (s i).2; omega
  exact Nat.mul_le_mul_left _ (geomSum_mono_right (m i) hs)

/-- Injectivity of `hyperedgeTargetDeg m L` on `SliceIndex L` whenever `∀ i, 1 ≤ m i`. -/
theorem hyperedgeTargetDeg_inj (hm : ∀ i, 1 ≤ m i) :
    Function.Injective (hyperedgeTargetDeg m L) := by
  intro s₁ s₂ heq
  let r₁ : SliceIndex (hyperedgeBlockSize m L) :=
    fun i ↦ ⟨m i * geomSum (m i) (s₁ i).1, mul_geomSum_lt_blockSize m L i (s₁ i)⟩
  let r₂ : SliceIndex (hyperedgeBlockSize m L) :=
    fun i ↦ ⟨m i * geomSum (m i) (s₂ i).1, mul_geomSum_lt_blockSize m L i (s₂ i)⟩
  have hsum : (∑ i : Fin n, (r₁ i).1 * prefixProd (hyperedgeBlockSize m L) i) =
      ∑ i : Fin n, (r₂ i).1 * prefixProd (hyperedgeBlockSize m L) i := by
    simpa [hyperedgeTargetDeg_def, hyperedgePrefixProd_def, r₁, r₂] using heq
  have hr := prefixProd_radix_inj (hyperedgeBlockSize m L) hsum
  ext i; exact congrArg Fin.val (Fin.ext (geomSum_inj (hm i) (Nat.mul_left_cancel (hm i)
    (congrArg (fun r : SliceIndex (hyperedgeBlockSize m L) ↦ (r i).1) hr))))
end MixedRadix

/-! ### 2. Hyperedge Encoding Polynomials and Contraction -/

/-- Template polynomial $\sum_{j=0}^{L_i - 1} X^{\mathrm{geomSum}(m_i, j)}$ for an $m_i$-node
edge of dimension $L_i$. -/
noncomputable def hyperedgeTemplatePoly (R : Type*) [Semiring R] (m_i L_i : ℕ) : R[X] :=
  ∑ j : Fin L_i, X ^ geomSum m_i j.1
/-- Definitional expansion of `hyperedgeTemplatePoly`. -/
theorem hyperedgeTemplatePoly_def (R : Type*) [Semiring R] (m_i L_i : ℕ) :
    hyperedgeTemplatePoly R m_i L_i = ∑ j : Fin L_i, X ^ geomSum m_i j.1 := by
  rw [hyperedgeTemplatePoly]
/-- Composition of `hyperedgeTemplatePoly` with `X ^ P`. -/
theorem hyperedgeTemplatePoly_comp_X_pow (R : Type*) [Semiring R] (m_i L_i P : ℕ) :
    (hyperedgeTemplatePoly R m_i L_i).comp (X ^ P) =
      ∑ j : Fin L_i, X ^ (geomSum m_i j.1 * P) := by
  rw [hyperedgeTemplatePoly_def, Polynomial.sum_comp]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.X_pow_comp, ← pow_mul, mul_comm P]

section PolynomialModel
variable {n : ℕ} {m L : Fin n → ℕ} {IdxRem R : Type*}

/-- Encoding polynomial $\tilde{\boldsymbol{B}}^{(i,u)}_\gamma(X)$ for node `u` on edge `i`. -/
noncomputable def hyperedgeEncodedPoly [Semiring R] (N : FactoredSlicedNetwork n m L IdxRem R)
    (i : Fin n) (u : Fin (m i)) (γ : IdxRem) : R[X] :=
  ∑ j : Fin (L i),
    C (N.slicedTensor i u j γ) * X ^ (geomSum (m i) j.1 * hyperedgePrefixProd m L i)
/-- Definitional expansion of `hyperedgeEncodedPoly`. -/
theorem hyperedgeEncodedPoly_def [Semiring R] (N : FactoredSlicedNetwork n m L IdxRem R)
    (i : Fin n) (u : Fin (m i)) (γ : IdxRem) :
    hyperedgeEncodedPoly N i u γ = ∑ j : Fin (L i),
      C (N.slicedTensor i u j γ) * X ^ (geomSum (m i) j.1 * hyperedgePrefixProd m L i) := by
  rw [hyperedgeEncodedPoly]
@[simp] theorem hyperedgeEncodedPoly_eval [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) (i : Fin n) (u : Fin (m i)) (γ : IdxRem) (x : R) :
    (hyperedgeEncodedPoly N i u γ).eval x = ∑ j : Fin (L i),
      N.slicedTensor i u j γ * x ^ (geomSum (m i) j.1 * hyperedgePrefixProd m L i) := by
  rw [hyperedgeEncodedPoly_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp
/-- Degree bound on `hyperedgeEncodedPoly N i u γ`. -/
theorem hyperedgeEncodedPoly_natDegree_le [Semiring R] (N : FactoredSlicedNetwork n m L IdxRem R)
    (i : Fin n) (u : Fin (m i)) (γ : IdxRem) :
    (hyperedgeEncodedPoly N i u γ).natDegree ≤
      geomSum (m i) (L i - 1) * hyperedgePrefixProd m L i := by
  rw [hyperedgeEncodedPoly_def]; refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  have hdeg : (C (N.slicedTensor i u j γ) *
      X ^ (geomSum (m i) j.1 * hyperedgePrefixProd m L i)).natDegree ≤
      geomSum (m i) j.1 * hyperedgePrefixProd m L i :=
    Polynomial.natDegree_mul_le.trans
      (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le (R := R) _)
  have hj : j.1 ≤ L i - 1 := by have := j.2; omega
  exact hdeg.trans (Nat.mul_le_mul_right _ (geomSum_mono_right (m i) hj))
/-- Product polynomial $\prod_{u=1}^{m_i} \tilde{\boldsymbol{B}}^{(i,u)}_\gamma(X)$ along sliced
edge `i`. -/
noncomputable def hyperedgeEdgePoly [CommSemiring R] (N : FactoredSlicedNetwork n m L IdxRem R)
    (i : Fin n) (γ : IdxRem) : R[X] := ∏ u : Fin (m i), hyperedgeEncodedPoly N i u γ
/-- Definitional expansion of `hyperedgeEdgePoly`. -/
theorem hyperedgeEdgePoly_def [CommSemiring R] (N : FactoredSlicedNetwork n m L IdxRem R)
    (i : Fin n) (γ : IdxRem) :
    hyperedgeEdgePoly N i γ = ∏ u : Fin (m i), hyperedgeEncodedPoly N i u γ := by
  rw [hyperedgeEdgePoly]
/-- Evaluation of `hyperedgeEdgePoly N i γ` at `x`. -/
theorem hyperedgeEdgePoly_eval [CommSemiring R] (N : FactoredSlicedNetwork n m L IdxRem R)
    (i : Fin n) (γ : IdxRem) (x : R) :
    (hyperedgeEdgePoly N i γ).eval x =
      ∏ u : Fin (m i), (hyperedgeEncodedPoly N i u γ).eval x := by
  rw [hyperedgeEdgePoly_def, Polynomial.eval_prod]
/-- Degree bound `(hyperedgeBlockSize m L i - 1) * hyperedgePrefixProd m L i` for edge `i`. -/
theorem hyperedgeEdgePoly_natDegree_le [CommSemiring R] (N : FactoredSlicedNetwork n m L IdxRem R)
    (hL : ∀ j, 0 < L j) (i : Fin n) (γ : IdxRem) :
    (hyperedgeEdgePoly N i γ).natDegree ≤
      (hyperedgeBlockSize m L i - 1) * hyperedgePrefixProd m L i := by
  rw [hyperedgeEdgePoly_def]; refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc (∑ u : Fin (m i), (hyperedgeEncodedPoly N i u γ).natDegree)
      ≤ ∑ _u : Fin (m i), geomSum (m i) (L i - 1) * hyperedgePrefixProd m L i :=
        Finset.sum_le_sum fun u _ ↦ hyperedgeEncodedPoly_natDegree_le N i u γ
    _ = (hyperedgeBlockSize m L i - 1) * hyperedgePrefixProd m L i := by
        simp [Finset.sum_const, Finset.card_univ, mul_assoc, hyperedgeBlockSize_sub_one hL i]
/-- Expansion of `hyperedgeEdgePoly N i γ` over tuple assignments `f : Fin (m i) → Fin (L i)`. -/
theorem hyperedgeEdgePoly_eq_sum [CommSemiring R] (N : FactoredSlicedNetwork n m L IdxRem R)
    (i : Fin n) (γ : IdxRem) :
    hyperedgeEdgePoly N i γ = ∑ f : Fin (m i) → Fin (L i),
      C (∏ u : Fin (m i), N.slicedTensor i u (f u) γ) *
        X ^ ((∑ u : Fin (m i), geomSum (m i) (f u).1) * hyperedgePrefixProd m L i) := by
  rw [hyperedgeEdgePoly_def]; simp_rw [hyperedgeEncodedPoly_def]; rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun f _ ↦ by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
/-- Single-edge coefficient isolation for `hyperedgeEdgePoly N i γ`. -/
theorem hyperedgeEdgePoly_coeff_target [CommSemiring R] (N : FactoredSlicedNetwork n m L IdxRem R)
    (i : Fin n) (hm : 1 ≤ m i) (hL : ∀ j, 0 < L j) (γ : IdxRem) (s_i : Fin (L i)) :
    (hyperedgeEdgePoly N i γ).coeff (m i * geomSum (m i) s_i.1 * hyperedgePrefixProd m L i) =
      ∏ u : Fin (m i), N.slicedTensor i u s_i γ := by
  rw [hyperedgeEdgePoly_eq_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  have hP := hyperedgePrefixProd_pos (m := m) hL i
  rw [Finset.sum_eq_single (fun _ ↦ s_i)]
  · simp
  · intro f _ hf; split_ifs with heq
    · exact False.elim
        (hf ((geomSum_sum_eq_mul_iff hm f s_i).mp (Nat.mul_right_cancel hP heq.symm)))
    · rfl
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Output polynomial $\tilde{\boldsymbol{\sigma}}(X)$ produced by worker contraction. -/
noncomputable def hyperedgeOutputPoly [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) : R[X] :=
  ∑ γ : IdxRem, (∏ i : Fin n, hyperedgeEdgePoly N i γ) * C (N.remainderTensor γ)
/-- Definitional expansion of `hyperedgeOutputPoly`. -/
theorem hyperedgeOutputPoly_def [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) :
    hyperedgeOutputPoly N =
      ∑ γ : IdxRem, (∏ i : Fin n, hyperedgeEdgePoly N i γ) * C (N.remainderTensor γ) := by
  rw [hyperedgeOutputPoly]

/-- Global degree bound `(hyperedgeOutputPoly N).natDegree ≤ hyperedgePolyDegree m L`. -/
theorem hyperedgeOutputPoly_natDegree_le [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) (hL : ∀ i, 0 < L i) :
    (hyperedgeOutputPoly N).natDegree ≤ hyperedgePolyDegree m L := by
  rw [hyperedgeOutputPoly_def]; refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun γ _ ↦ ?_
  have hmul : ((∏ i : Fin n, hyperedgeEdgePoly N i γ) * C (N.remainderTensor γ)).natDegree ≤
      (∏ i : Fin n, hyperedgeEdgePoly N i γ).natDegree :=
    Polynomial.natDegree_mul_le.trans (by simp)
  refine hmul.trans (le_trans (Polynomial.natDegree_prod_le _ _) ?_)
  rw [hyperedgePolyDegree_eq_sum hL]
  exact Finset.sum_le_sum fun i _ ↦ hyperedgeEdgePoly_natDegree_le N hL i γ

private theorem sum_geomSum_lt_blockSize (hL : ∀ i, 0 < L i)
    (F : ∀ i : Fin n, Fin (m i) → Fin (L i)) (i : Fin n) :
    (∑ u : Fin (m i), geomSum (m i) (F i u).1) < hyperedgeBlockSize m L i := by
  have hle : (∑ u : Fin (m i), geomSum (m i) (F i u).1) ≤ m i * geomSum (m i) (L i - 1) := by
    calc (∑ u : Fin (m i), geomSum (m i) (F i u).1)
        ≤ ∑ _u : Fin (m i), geomSum (m i) (L i - 1) := Finset.sum_le_sum fun u _ ↦
          geomSum_mono_right (m i) (by have := (F i u).2; omega)
      _ = m i * geomSum (m i) (L i - 1) := by simp
  rw [← hyperedgeBlockSize_sub_one hL i] at hle
  exact Nat.lt_of_le_of_lt hle (Nat.pred_lt (Nat.ne_of_gt (hyperedgeBlockSize_pos hL i)))

/-- Multi-edge coefficient extraction: `(hyperedgeOutputPoly N).coeff (hyperedgeTargetDeg m L s)`
equals `N.sliceContraction s`. -/
theorem hyperedgeOutputPoly_coeff_targetDeg [Fintype IdxRem] [CommSemiring R]
    (hm : ∀ i, 1 ≤ m i) (hL : ∀ i, 0 < L i)
    (N : FactoredSlicedNetwork n m L IdxRem R) (s : SliceIndex L) :
    (hyperedgeOutputPoly N).coeff (hyperedgeTargetDeg m L s) = N.sliceContraction s := by
  rw [hyperedgeOutputPoly_def, FactoredSlicedNetwork.sliceContraction_def,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_; rw [Polynomial.coeff_mul_C]; congr 1
  have hprod : (∏ i : Fin n, hyperedgeEdgePoly N i γ) =
      ∑ F : (∀ i : Fin n, Fin (m i) → Fin (L i)),
        C (∏ i : Fin n, ∏ u : Fin (m i), N.slicedTensor i u (F i u) γ) *
          X ^ (∑ i : Fin n, (∑ u : Fin (m i), geomSum (m i) (F i u).1) *
            hyperedgePrefixProd m L i) := by
    simp_rw [hyperedgeEdgePoly_eq_sum]; rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun F _ ↦ by
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (fun i _ ↦ s i)]
  · simp [hyperedgeTargetDeg_def]
  · intro F _ hF; split_ifs with heq
    · exfalso; apply hF
      let rF : SliceIndex (hyperedgeBlockSize m L) :=
        fun i ↦ ⟨∑ u : Fin (m i), geomSum (m i) (F i u).1, sum_geomSum_lt_blockSize hL F i⟩
      let rS : SliceIndex (hyperedgeBlockSize m L) :=
        fun i ↦ ⟨m i * geomSum (m i) (s i).1, mul_geomSum_lt_blockSize m L i (s i)⟩
      have hrad : (∑ i : Fin n, (rF i).1 * prefixProd (hyperedgeBlockSize m L) i) =
          ∑ i : Fin n, (rS i).1 * prefixProd (hyperedgeBlockSize m L) i := by
        simpa [rF, rS, hyperedgeTargetDeg_def, hyperedgePrefixProd_def] using heq.symm
      have hr := prefixProd_radix_inj (hyperedgeBlockSize m L) hrad
      ext i u; exact congrArg Fin.val (congrFun ((geomSum_sum_eq_mul_iff (hm i) (F i) (s i)).mp
        (congrArg (fun r : SliceIndex (hyperedgeBlockSize m L) ↦ (r i).1) hr)) u)
    · rfl
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Summing `hyperedgeOutputPoly N` coefficients at `hyperedgeTargetDeg m L s` recovers
`N.finalContraction`. -/
theorem sum_hyperedgeOutputPoly_coeff_targetDeg [Fintype IdxRem] [CommSemiring R]
    (hm : ∀ i, 1 ≤ m i) (hL : ∀ i, 0 < L i) (N : FactoredSlicedNetwork n m L IdxRem R) :
    (∑ s : SliceIndex L, (hyperedgeOutputPoly N).coeff (hyperedgeTargetDeg m L s)) =
      N.finalContraction := by
  rw [FactoredSlicedNetwork.finalContraction_def]
  exact Finset.sum_congr rfl fun s _ ↦ hyperedgeOutputPoly_coeff_targetDeg hm hL N s

/-- Worker-level encoded tensor network evaluated at `x : R`. -/
def hyperedgeWorkerNetwork [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) (x : R) : EncodedWorkerNetwork n m IdxRem R where
  encodedTensor i u γ :=
    ∑ j : Fin (L i), N.slicedTensor i u j γ * x ^ (geomSum (m i) j.1 * hyperedgePrefixProd m L i)
  remainderTensor := N.remainderTensor
@[simp, grind =] theorem hyperedgeWorkerNetwork_encodedTensor [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) (x : R) (i : Fin n) (u : Fin (m i)) (γ : IdxRem) :
    (hyperedgeWorkerNetwork N x).encodedTensor i u γ = ∑ j : Fin (L i),
      N.slicedTensor i u j γ * x ^ (geomSum (m i) j.1 * hyperedgePrefixProd m L i) := by
  rw [hyperedgeWorkerNetwork]
@[simp, grind =] theorem hyperedgeWorkerNetwork_remainderTensor [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) (x : R) :
    (hyperedgeWorkerNetwork N x).remainderTensor = N.remainderTensor := by
  rw [hyperedgeWorkerNetwork]

/-- Local contraction of `hyperedgeWorkerNetwork N x` equals `(hyperedgeOutputPoly N).eval x`. -/
theorem hyperedgeWorkerNetwork_workerContraction [Fintype IdxRem] [CommSemiring R]
    (N : FactoredSlicedNetwork n m L IdxRem R) (x : R) :
    (hyperedgeWorkerNetwork N x).workerContraction = (hyperedgeOutputPoly N).eval x := by
  rw [EncodedWorkerNetwork.workerContraction_def, hyperedgeOutputPoly_def,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp_rw [hyperedgeEdgePoly_eval, hyperedgeEncodedPoly_eval,
    hyperedgeWorkerNetwork_encodedTensor, hyperedgeWorkerNetwork_remainderTensor]
end PolynomialModel

/-! ### 3. $f$-Resilient Number and End-to-End Schemes -/

/-- The $f$-resilient worker count $f + \prod_{i=1}^n \mathrm{geomSum}(m_i, L_i)$. -/
def hyperedgeResilientNumber {n : ℕ} (m L : Fin n → ℕ) (f : ℕ) : ℕ := f + hyperedgeTotalProd m L
/-- Definitional expansion of `hyperedgeResilientNumber`. -/
theorem hyperedgeResilientNumber_def {n : ℕ} (m L : Fin n → ℕ) (f : ℕ) :
    hyperedgeResilientNumber m L f = f + hyperedgeTotalProd m L := by
  rw [hyperedgeResilientNumber]

/-- Division form $f + \prod_{i=1}^n \frac{m_i^{L_i} - 1}{m_i - 1}$ of the $f$-resilient count. -/
def hyperedgeResilientNumberDiv {n : ℕ} (m L : Fin n → ℕ) (f : ℕ) : ℕ :=
  f + ∏ i : Fin n, (m i ^ L i - 1) / (m i - 1)
/-- Definitional expansion of `hyperedgeResilientNumberDiv`. -/
theorem hyperedgeResilientNumberDiv_def {n : ℕ} (m L : Fin n → ℕ) (f : ℕ) :
    hyperedgeResilientNumberDiv m L f = f + ∏ i : Fin n, (m i ^ L i - 1) / (m i - 1) := by
  rw [hyperedgeResilientNumberDiv]

/-- Agreement of `hyperedgeResilientNumber` and `hyperedgeResilientNumberDiv` when `∀ i, 2 ≤ m i`.
-/
theorem hyperedgeResilientNumber_eq_div {n : ℕ} {m L : Fin n → ℕ} (hm : ∀ i, 2 ≤ m i) (f : ℕ) :
    hyperedgeResilientNumber m L f = hyperedgeResilientNumberDiv m L f := by
  rw [hyperedgeResilientNumber_def, hyperedgeResilientNumberDiv_def,
    hyperedgeTotalProd_eq_prod_div hm]

/-- `polyCodeResilientNumber (hyperedgePolyDegree m L) f` equals `hyperedgeResilientNumber m L f`.
-/
theorem polyCodeResilientNumber_hyperedgePolyDegree {n : ℕ} {m L : Fin n → ℕ}
    (hL : ∀ i, 0 < L i) (f : ℕ) :
    polyCodeResilientNumber (hyperedgePolyDegree m L) f = hyperedgeResilientNumber m L f := by
  rw [polyCodeResilientNumber_def, hyperedgePolyDegree_def, hyperedgeResilientNumber_def]
  have hpos := hyperedgeTotalProd_pos (m := m) hL; omega

section FactoredScheme
variable {n : ℕ} {m L : Fin n → ℕ} {IdxRem F : Type*} [Fintype IdxRem] [Field F]

/-- Hyperedge polynomial coding scheme on `FactoredSlicedNetwork n m L IdxRem F`. -/
noncomputable def hyperedgeCodingScheme (f : ℕ) (v : Fin (hyperedgePolyDegree m L + f + 1) → F) :
    DistributedCodingScheme (FactoredSlicedNetwork n m L IdxRem F) F :=
  sumCoeffPolyCodingScheme (hyperedgePolyDegree m L) f (hyperedgeTargetDeg m L)
    FactoredSlicedNetwork.finalContraction hyperedgeOutputPoly v
/-- Definitional expansion of `hyperedgeCodingScheme`. -/
theorem hyperedgeCodingScheme_def (f : ℕ) (v : Fin (hyperedgePolyDegree m L + f + 1) → F) :
    hyperedgeCodingScheme (IdxRem := IdxRem) f v =
      sumCoeffPolyCodingScheme (hyperedgePolyDegree m L) f (hyperedgeTargetDeg m L)
        FactoredSlicedNetwork.finalContraction hyperedgeOutputPoly v := by
  rw [hyperedgeCodingScheme]
@[simp] theorem hyperedgeCodingScheme_numWorkers (f : ℕ)
    (v : Fin (hyperedgePolyDegree m L + f + 1) → F) :
    (hyperedgeCodingScheme (IdxRem := IdxRem) f v).numWorkers =
      polyCodeResilientNumber (hyperedgePolyDegree m L) f := by
  rw [hyperedgeCodingScheme_def, sumCoeffPolyCodingScheme_def, polynomialCodingScheme_numWorkers]
/-- Worker count of `hyperedgeCodingScheme` equals `hyperedgeResilientNumber m L f`. -/
theorem hyperedgeCodingScheme_numWorkers_eq (hL : ∀ i, 0 < L i) (f : ℕ)
    (v : Fin (hyperedgePolyDegree m L + f + 1) → F) :
    (hyperedgeCodingScheme (IdxRem := IdxRem) f v).numWorkers =
      hyperedgeResilientNumber m L f := by
  rw [hyperedgeCodingScheme_numWorkers, polyCodeResilientNumber_hyperedgePolyDegree hL f]
@[simp] theorem hyperedgeCodingScheme_target (f : ℕ)
    (v : Fin (hyperedgePolyDegree m L + f + 1) → F) (N : FactoredSlicedNetwork n m L IdxRem F) :
    (hyperedgeCodingScheme f v).target N = N.finalContraction := by
  rw [hyperedgeCodingScheme_def, sumCoeffPolyCodingScheme_def, polynomialCodingScheme_target]

/-- Each worker in `hyperedgeCodingScheme` computes `hyperedgeWorkerNetwork` contraction. -/
theorem hyperedgeCodingScheme_workerEval_eq_workerContraction (f : ℕ)
    (v : Fin (hyperedgePolyDegree m L + f + 1) → F) (N : FactoredSlicedNetwork n m L IdxRem F)
    (w : Fin (hyperedgeCodingScheme (IdxRem := IdxRem) f v).numWorkers) :
    (hyperedgeCodingScheme f v).workerEval N w =
      (hyperedgeWorkerNetwork N
        (v (Fin.cast (by rw [hyperedgeCodingScheme_numWorkers, polyCodeResilientNumber_def])
          w))).workerContraction := by
  rw [hyperedgeWorkerNetwork_workerContraction]; dsimp only [hyperedgeCodingScheme]; rfl

/-- $f$-resilience of `hyperedgeCodingScheme` on `FactoredSlicedNetwork`. -/
theorem hyperedgeCodingScheme_isResilient (hm : ∀ i, 1 ≤ m i) (hL : ∀ i, 0 < L i)
    (f : ℕ) (v : Fin (hyperedgePolyDegree m L + f + 1) → F) (hv : Function.Injective v) :
    (hyperedgeCodingScheme (IdxRem := IdxRem) f v).IsResilient f := by
  rw [hyperedgeCodingScheme_def]
  exact sumCoeffPolyCodingScheme_isResilient (hyperedgePolyDegree m L) f (hyperedgeTargetDeg m L)
    FactoredSlicedNetwork.finalContraction hyperedgeOutputPoly v hv
    (fun N ↦ hyperedgeOutputPoly_natDegree_le N hL)
    (fun N ↦ sum_hyperedgeOutputPoly_coeff_targetDeg hm hL N)

/-- Existence of an $f$-resilient hyperedge coding scheme over any infinite field `F`. -/
theorem exists_hyperedgeCodingScheme_isResilient [Infinite F]
    (hm : ∀ i, 1 ≤ m i) (hL : ∀ i, 0 < L i) (f : ℕ) :
    ∃ C : DistributedCodingScheme (FactoredSlicedNetwork n m L IdxRem F) F,
      C.numWorkers = hyperedgeResilientNumber m L f ∧
      C.target = FactoredSlicedNetwork.finalContraction ∧
      (∀ w N, ∃ x : F, C.workerEval N w = (hyperedgeWorkerNetwork N x).workerContraction) ∧
      C.IsResilient f := by
  obtain ⟨v, hv⟩ := exists_injective_of_infinite F (hyperedgePolyDegree m L + f + 1)
  exact ⟨hyperedgeCodingScheme f v, hyperedgeCodingScheme_numWorkers_eq hL f v,
    funext (hyperedgeCodingScheme_target f v),
    fun w N ↦ ⟨_, hyperedgeCodingScheme_workerEval_eq_workerContraction f v N w⟩,
    hyperedgeCodingScheme_isResilient hm hL f v hv⟩

/-- Existence of an $f$-resilient hyperedge coding scheme over a finite field `F`. -/
theorem exists_hyperedgeCodingScheme_isResilient_of_card_le [Fintype F]
    (hm : ∀ i, 1 ≤ m i) (hL : ∀ i, 0 < L i) (f : ℕ)
    (hcard : hyperedgeResilientNumber m L f ≤ Fintype.card F) :
    ∃ C : DistributedCodingScheme (FactoredSlicedNetwork n m L IdxRem F) F,
      C.numWorkers = hyperedgeResilientNumber m L f ∧
      C.target = FactoredSlicedNetwork.finalContraction ∧
      (∀ w N, ∃ x : F, C.workerEval N w = (hyperedgeWorkerNetwork N x).workerContraction) ∧
      C.IsResilient f := by
  have hcard' : hyperedgePolyDegree m L + f + 1 ≤ Fintype.card F := by
    rwa [← polyCodeResilientNumber_def, polyCodeResilientNumber_hyperedgePolyDegree hL f]
  obtain ⟨v, hv⟩ := exists_injective_of_card_le F hcard'
  exact ⟨hyperedgeCodingScheme f v, hyperedgeCodingScheme_numWorkers_eq hL f v,
    funext (hyperedgeCodingScheme_target f v),
    fun w N ↦ ⟨_, hyperedgeCodingScheme_workerEval_eq_workerContraction f v N w⟩,
    hyperedgeCodingScheme_isResilient hm hL f v hv⟩

/-- Division-form existence of an $f$-resilient hyperedge coding scheme over an infinite field. -/
theorem exists_hyperedgeCodingScheme_isResilient_div [Infinite F]
    (hm : ∀ i, 2 ≤ m i) (hL : ∀ i, 0 < L i) (f : ℕ) :
    ∃ C : DistributedCodingScheme (FactoredSlicedNetwork n m L IdxRem F) F,
      C.numWorkers = f + ∏ i : Fin n, (m i ^ L i - 1) / (m i - 1) ∧
      C.target = FactoredSlicedNetwork.finalContraction ∧
      (∀ w N, ∃ x : F, C.workerEval N w = (hyperedgeWorkerNetwork N x).workerContraction) ∧
      C.IsResilient f := by
  obtain ⟨C, hW, ht, hw, hres⟩ := exists_hyperedgeCodingScheme_isResilient
    (fun i ↦ le_trans (by decide) (hm i)) hL (IdxRem := IdxRem) (F := F) f
  exact ⟨C, by rwa [hyperedgeResilientNumber_eq_div hm f, hyperedgeResilientNumberDiv_def] at hW,
    ht, hw, hres⟩
end FactoredScheme

section TopologyScheme
variable {V EOpen EClosed : Type*} [Fintype V] [DecidableEq EClosed]
  (G : TensorNetworkTopology V EOpen EClosed) {n : ℕ} (sliceEdge : Fin n → EClosed)
  (hinj : Function.Injective sliceEdge)
  (hnonadj : Pairwise (fun i j ↦ G.AreNonAdjacent (sliceEdge i) (sliceEdge j)))

/-- Scalar linear-combination weights at evaluation point `x` for the hyperedge code on `G`. -/
def TensorNetworkTopology.hyperedgeEncodingWeights {R : Type*} [CommSemiring R] (x : R)
    (i : Fin n) (_u : Fin (G.edgeMultiplicity (sliceEdge i)))
    (s_i : Fin (G.closedDim (sliceEdge i))) : R :=
  x ^ (geomSum (G.edgeMultiplicity (sliceEdge i)) s_i.1 *
    hyperedgePrefixProd (fun j ↦ G.edgeMultiplicity (sliceEdge j))
      (fun j ↦ G.closedDim (sliceEdge j)) i)

/-- Encoded worker node tensors on `G.sliceTopology (Finset.univ.image sliceEdge)` produced by
the hyperedge polynomial encoding at evaluation point `x`. -/
noncomputable def TensorNetworkTopology.hyperedgeEncodedNodeTensors {R : Type*} [CommSemiring R]
    (A : G.NodeTensors R) (x : R) :
    (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors R :=
  G.linearEncodedNodeTensors A sliceEdge hinj hnonadj (G.hyperedgeEncodingWeights sliceEdge x)

/-- Contracting `G.sliceTopology (Finset.univ.image sliceEdge)` with
`G.hyperedgeEncodedNodeTensors` at `x` equals the worker contraction of `hyperedgeWorkerNetwork`.
-/
theorem TensorNetworkTopology.sliceTopology_contract_hyperedgeEncodedNodeTensors [Fintype EClosed]
    {R : Type*} [CommSemiring R] (A : G.NodeTensors R) (ω : G.OpenAssignment) (x : R) :
    (G.sliceTopology (Finset.univ.image sliceEdge)).contract
        (G.hyperedgeEncodedNodeTensors sliceEdge hinj hnonadj A x)
        (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω) =
      (hyperedgeWorkerNetwork
        (G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj) x).workerContraction := by
  rw [TensorNetworkTopology.hyperedgeEncodedNodeTensors,
    G.sliceTopology_contract_linearEncoded A ω sliceEdge hinj hnonadj,
    EncodedWorkerNetwork.workerContraction_def, EncodedWorkerNetwork.workerContraction_def]
  refine Finset.sum_congr rfl fun γRem _ ↦ ?_
  dsimp only [hyperedgeWorkerNetwork_remainderTensor]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
  rw [hyperedgeWorkerNetwork_encodedTensor]
  exact Finset.sum_congr rfl fun s_i _ ↦ mul_comm _ _

section FieldScheme
variable [Fintype EClosed] {F : Type*} [Field F]

/-- End-to-end hyperedge coding scheme on `TensorNetworkTopology` sliced along `n` injective
pairwise non-adjacent closed edges `sliceEdge`: takes node tensors `A : G.NodeTensors F` and
recovers the full open-edge-indexed contracted tensor `fun ω ↦ G.contract A ω`, with each worker
contracting `G.sliceTopology (Finset.univ.image sliceEdge)` on `G.hyperedgeEncodedNodeTensors`. -/
@[expose] noncomputable def topologyHyperedgeCodingScheme (f : ℕ)
    (v : Fin (hyperedgePolyDegree (fun i ↦ G.edgeMultiplicity (sliceEdge i))
      (fun i ↦ G.closedDim (sliceEdge i)) + f + 1) → F) :
    DistributedCodingScheme (G.NodeTensors F) (G.OpenAssignment → F) where
  numWorkers := hyperedgePolyDegree (fun i ↦ G.edgeMultiplicity (sliceEdge i))
    (fun i ↦ G.closedDim (sliceEdge i)) + f + 1
  target A ω := G.contract A ω
  workerEval A w ω :=
    (G.sliceTopology (Finset.univ.image sliceEdge)).contract
      (G.hyperedgeEncodedNodeTensors sliceEdge hinj hnonadj A (v w))
      (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω)
  decode S r ω := ∑ s : SliceIndex (fun i ↦ G.closedDim (sliceEdge i)),
    (Lagrange.interpolate S v (fun w ↦ r w ω)).coeff (hyperedgeTargetDeg
      (fun i ↦ G.edgeMultiplicity (sliceEdge i)) (fun i ↦ G.closedDim (sliceEdge i)) s)
  decode_congr S r₁ r₂ hr := funext fun ω ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Lagrange.interpolate_eq_of_values_eq_on _ _ fun w hw ↦ congrFun (hr w hw) ω]

/-- Worker count of `topologyHyperedgeCodingScheme` equals `hyperedgeResilientNumber`. -/
theorem topologyHyperedgeCodingScheme_numWorkers
    (hL : ∀ i, 0 < G.closedDim (sliceEdge i)) (f : ℕ)
    (v : Fin (hyperedgePolyDegree (fun i ↦ G.edgeMultiplicity (sliceEdge i))
      (fun i ↦ G.closedDim (sliceEdge i)) + f + 1) → F) :
    (topologyHyperedgeCodingScheme G sliceEdge hinj hnonadj f v).numWorkers =
      hyperedgeResilientNumber (fun i ↦ G.edgeMultiplicity (sliceEdge i))
        (fun i ↦ G.closedDim (sliceEdge i)) f := by
  have hpos := hyperedgeTotalProd_pos (m := fun i ↦ G.edgeMultiplicity (sliceEdge i)) hL
  dsimp only [topologyHyperedgeCodingScheme]
  rw [hyperedgeResilientNumber_def, hyperedgePolyDegree_def]; omega

@[simp] theorem topologyHyperedgeCodingScheme_target (f : ℕ)
    (v : Fin (hyperedgePolyDegree (fun i ↦ G.edgeMultiplicity (sliceEdge i))
      (fun i ↦ G.closedDim (sliceEdge i)) + f + 1) → F)
    (A : G.NodeTensors F) (ω : G.OpenAssignment) :
    (topologyHyperedgeCodingScheme G sliceEdge hinj hnonadj f v).target A ω =
      G.contract A ω := rfl

/-- Every worker `w` in `topologyHyperedgeCodingScheme` executes a full tensor contraction on the
sliced topology `G.sliceTopology (Finset.univ.image sliceEdge)` with `G.hyperedgeEncodedNodeTensors`
(independent of the open-edge assignment `ω`), sharing the exact same residual network topology and
`contractionCost` as any uncoded slice. -/
theorem topologyHyperedgeCodingScheme_workerEval_eq_sliceTopology_contract (f : ℕ)
    (v : Fin (hyperedgePolyDegree (fun i ↦ G.edgeMultiplicity (sliceEdge i))
      (fun i ↦ G.closedDim (sliceEdge i)) + f + 1) → F)
    (A : G.NodeTensors F)
    (w : Fin (hyperedgePolyDegree (fun i ↦ G.edgeMultiplicity (sliceEdge i))
      (fun i ↦ G.closedDim (sliceEdge i)) + f + 1)) :
    (topologyHyperedgeCodingScheme G sliceEdge hinj hnonadj f v).workerEval A w =
      fun ω ↦
        (G.sliceTopology (Finset.univ.image sliceEdge)).contract
          (G.hyperedgeEncodedNodeTensors sliceEdge hinj hnonadj A (v w))
          (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω) :=
  rfl

/-- End-to-end $f$-resilience of `topologyHyperedgeCodingScheme` on `TensorNetworkTopology`
recovering the full contracted output tensor `fun ω ↦ G.contract A ω`. -/
theorem topologyHyperedgeCodingScheme_isResilient
    (hm : ∀ i, 1 ≤ G.edgeMultiplicity (sliceEdge i))
    (hL : ∀ i, 0 < G.closedDim (sliceEdge i)) (f : ℕ)
    (v : Fin (hyperedgePolyDegree (fun i ↦ G.edgeMultiplicity (sliceEdge i))
      (fun i ↦ G.closedDim (sliceEdge i)) + f + 1) → F) (hv : Function.Injective v) :
    (topologyHyperedgeCodingScheme G sliceEdge hinj hnonadj f v).IsResilient f := by
  rw [DistributedCodingScheme.isResilient_iff]
  intro A S hS; ext ω; dsimp only [topologyHyperedgeCodingScheme] at S hS ⊢
  let N := G.toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj
  have hcard : hyperedgePolyDegree (fun i ↦ G.edgeMultiplicity (sliceEdge i))
      (fun i ↦ G.closedDim (sliceEdge i)) + 1 ≤ S.card := by omega
  have hval :
      Lagrange.interpolate S v
        (fun w ↦ (G.sliceTopology (Finset.univ.image sliceEdge)).contract
          (G.hyperedgeEncodedNodeTensors sliceEdge hinj hnonadj A (v w))
          (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω)) =
      Lagrange.interpolate S v (fun w ↦ (hyperedgeOutputPoly N).eval (v w)) :=
    Lagrange.interpolate_eq_of_values_eq_on _ _ fun w _ ↦
      (G.sliceTopology_contract_hyperedgeEncodedNodeTensors sliceEdge hinj hnonadj A ω (v w)).trans
        (hyperedgeWorkerNetwork_workerContraction N (v w))
  rw [hval, sum_coeff_lagrange_interpolate_eq_of_natDegree_le hv.injOn
      (hyperedgeOutputPoly_natDegree_le N hL) hcard,
    sum_hyperedgeOutputPoly_coeff_targetDeg hm hL N,
    G.contract_eq_toFactoredSlicedNetwork A ω sliceEdge hinj hnonadj]

include hinj hnonadj in
/-- Infinite-field existence of an $f$-resilient topology coding scheme (`geomSum` threshold)
recovering the full output tensor with per-worker realization on `G.sliceTopology`. -/
theorem exists_topologyHyperedgeCodingScheme_isResilient [Infinite F]
    (hm : ∀ i, 1 ≤ G.edgeMultiplicity (sliceEdge i))
    (hL : ∀ i, 0 < G.closedDim (sliceEdge i)) (f : ℕ) :
    ∃ C : DistributedCodingScheme (G.NodeTensors F) (G.OpenAssignment → F),
      C.numWorkers = hyperedgeResilientNumber (fun i ↦ G.edgeMultiplicity (sliceEdge i))
        (fun i ↦ G.closedDim (sliceEdge i)) f ∧
      C.target = (fun A ω ↦ G.contract A ω) ∧
      (∀ w (A : G.NodeTensors F),
        ∃ encA : (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors F,
          C.workerEval A w = fun ω ↦
            (G.sliceTopology (Finset.univ.image sliceEdge)).contract encA
              (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω)) ∧
      C.IsResilient f := by
  obtain ⟨v, hv⟩ := exists_injective_of_infinite F (hyperedgePolyDegree
    (fun i ↦ G.edgeMultiplicity (sliceEdge i)) (fun i ↦ G.closedDim (sliceEdge i)) + f + 1)
  exact ⟨topologyHyperedgeCodingScheme G sliceEdge hinj hnonadj f v,
    topologyHyperedgeCodingScheme_numWorkers G sliceEdge hinj hnonadj hL f v, rfl,
    fun w A ↦ ⟨G.hyperedgeEncodedNodeTensors sliceEdge hinj hnonadj A (v w), rfl⟩,
    topologyHyperedgeCodingScheme_isResilient G sliceEdge hinj hnonadj hm hL f v hv⟩

include hinj hnonadj in
/-- End-to-end Theorem 2 over any infinite field `F`: existence of an $f$-resilient hyperedge
coding scheme recovering `fun ω ↦ G.contract A ω` with worker count
$f + \prod_{i=1}^n \frac{m_i^{L_i} - 1}{m_i - 1}$, per-worker realization on `G.sliceTopology`,
and coding gain $\Delta = (\prod_{i=1}^n L_i - 1)(f + 1) - \prod_{i=1}^n \frac{m_i^{L_i}-1}{m_i-1}
+ 1$. -/
theorem exists_topologyHyperedgeCodingScheme_isResilient_div [Infinite F]
    (hm : ∀ i, 2 ≤ G.edgeMultiplicity (sliceEdge i))
    (hL : ∀ i, 0 < G.closedDim (sliceEdge i)) (f : ℕ) :
    ∃ C : DistributedCodingScheme (G.NodeTensors F) (G.OpenAssignment → F),
      C.numWorkers = f + ∏ i : Fin n,
        (G.edgeMultiplicity (sliceEdge i) ^ G.closedDim (sliceEdge i) - 1) /
          (G.edgeMultiplicity (sliceEdge i) - 1) ∧
      C.target = (fun A ω ↦ G.contract A ω) ∧
      (∀ w (A : G.NodeTensors F),
        ∃ encA : (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors F,
          C.workerEval A w = fun ω ↦
            (G.sliceTopology (Finset.univ.image sliceEdge)).contract encA
              (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω)) ∧
      C.IsResilient f ∧
      (naiveReplicationWorkers (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f : ℤ) -
        (C.numWorkers : ℤ) =
        ((∏ i : Fin n, (G.closedDim (sliceEdge i) : ℤ)) - 1) * ((f : ℤ) + 1) -
          (∏ i : Fin n, (((G.edgeMultiplicity (sliceEdge i) ^ G.closedDim (sliceEdge i) - 1) /
            (G.edgeMultiplicity (sliceEdge i) - 1) : ℕ) : ℤ)) + 1 := by
  have hm1 : ∀ i, 1 ≤ G.edgeMultiplicity (sliceEdge i) := fun i ↦ le_trans (by decide) (hm i)
  obtain ⟨C, hW, ht, hw, hres⟩ := exists_topologyHyperedgeCodingScheme_isResilient (F := F)
    G sliceEdge hinj hnonadj hm1 hL f
  have hW' : C.numWorkers = f + ∏ i : Fin n,
      (G.edgeMultiplicity (sliceEdge i) ^ G.closedDim (sliceEdge i) - 1) /
        (G.edgeMultiplicity (sliceEdge i) - 1) := by
    rwa [hyperedgeResilientNumber_eq_div hm f, hyperedgeResilientNumberDiv_def] at hW
  refine ⟨C, hW', ht, hw, hres, ?_⟩
  rw [hW', naiveReplicationWorkers_def, numSlices_def]
  push_cast
  ring

include hinj hnonadj in
/-- End-to-end Theorem 2 over a finite field `F` of sufficient cardinality: existence of an
$f$-resilient hyperedge coding scheme recovering `fun ω ↦ G.contract A ω` with per-worker
realization on `G.sliceTopology` and coding gain Eq. (12). -/
theorem exists_topologyHyperedgeCodingScheme_isResilient_div_of_card_le [Fintype F]
    (hm : ∀ i, 2 ≤ G.edgeMultiplicity (sliceEdge i))
    (hL : ∀ i, 0 < G.closedDim (sliceEdge i)) (f : ℕ)
    (hcard : f + ∏ i : Fin n, (G.edgeMultiplicity (sliceEdge i) ^ G.closedDim (sliceEdge i) - 1) /
      (G.edgeMultiplicity (sliceEdge i) - 1) ≤ Fintype.card F) :
    ∃ C : DistributedCodingScheme (G.NodeTensors F) (G.OpenAssignment → F),
      C.numWorkers = f + ∏ i : Fin n,
        (G.edgeMultiplicity (sliceEdge i) ^ G.closedDim (sliceEdge i) - 1) /
          (G.edgeMultiplicity (sliceEdge i) - 1) ∧
      C.target = (fun A ω ↦ G.contract A ω) ∧
      (∀ w (A : G.NodeTensors F),
        ∃ encA : (G.sliceTopology (Finset.univ.image sliceEdge)).NodeTensors F,
          C.workerEval A w = fun ω ↦
            (G.sliceTopology (Finset.univ.image sliceEdge)).contract encA
              (G.sliceOpenAssignment (Finset.univ.image sliceEdge) ω)) ∧
      C.IsResilient f ∧
      (naiveReplicationWorkers (numSlices (fun i ↦ G.closedDim (sliceEdge i))) f : ℤ) -
        (C.numWorkers : ℤ) =
        ((∏ i : Fin n, (G.closedDim (sliceEdge i) : ℤ)) - 1) * ((f : ℤ) + 1) -
          (∏ i : Fin n, (((G.edgeMultiplicity (sliceEdge i) ^ G.closedDim (sliceEdge i) - 1) /
            (G.edgeMultiplicity (sliceEdge i) - 1) : ℕ) : ℤ)) + 1 := by
  have hcard' : hyperedgePolyDegree (fun i ↦ G.edgeMultiplicity (sliceEdge i))
      (fun i ↦ G.closedDim (sliceEdge i)) + f + 1 ≤ Fintype.card F := by
    rwa [← polyCodeResilientNumber_def, polyCodeResilientNumber_hyperedgePolyDegree hL f,
      hyperedgeResilientNumber_eq_div hm f, hyperedgeResilientNumberDiv_def]
  obtain ⟨v, hv⟩ := exists_injective_of_card_le F hcard'
  have hW : (topologyHyperedgeCodingScheme G sliceEdge hinj hnonadj f v).numWorkers =
      f + ∏ i : Fin n,
        (G.edgeMultiplicity (sliceEdge i) ^ G.closedDim (sliceEdge i) - 1) /
          (G.edgeMultiplicity (sliceEdge i) - 1) := by
    rw [topologyHyperedgeCodingScheme_numWorkers G sliceEdge hinj hnonadj hL f v,
      hyperedgeResilientNumber_eq_div hm f, hyperedgeResilientNumberDiv_def]
  refine ⟨topologyHyperedgeCodingScheme G sliceEdge hinj hnonadj f v, hW, rfl,
    fun w A ↦ ⟨G.hyperedgeEncodedNodeTensors sliceEdge hinj hnonadj A (v w), rfl⟩,
    topologyHyperedgeCodingScheme_isResilient G sliceEdge hinj hnonadj
      (fun i ↦ le_trans (by decide) (hm i)) hL f v hv, ?_⟩
  rw [hW, naiveReplicationWorkers_def, numSlices_def]
  push_cast
  ring
end FieldScheme
end TopologyScheme

end

end Papers.arxiv_2405_13946
