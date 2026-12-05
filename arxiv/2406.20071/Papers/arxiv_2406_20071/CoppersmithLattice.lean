module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yameen Ajani, Curtis Bright, "SAT and
   Lattice Reduction for Integer Factorization", arXiv:2406.20071,
   https://arxiv.org/abs/2406.20071, DOI: https://doi.org/10.1145/3666000.3669712. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Computability.RAM.Cost
public import CslibFrontier.Crypto.Computational.Factoring.PollardRho
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2406_20071.LowExponentRSA
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# LLL Bounds and Coppersmith's Method for Factoring (`arXiv:2406.20071`, §§2.5–2.7 & 4.2)

Formalizes the lattice reduction bounds (§2.5), Howgrave–Graham's small-root criterion (§2.6),
MSB factoring and the worked Figure 2 example (§2.7), LSB monic polynomial construction
Equation (1) (`\label{eq:def_f}`, §2.7.1), and the full dimension-5 Coppersmith lattice
root-recovery theorem using the executable LLL algorithm `Cslib.Algorithms.LatticeReduction.lll`
(§4.2, `main.tex:582-606`) from Yameen Ajani and Curtis Bright, *SAT and Lattice Reduction for
Integer Factorization* (`arXiv:2406.20071`).

## Main definitions

* `Papers.arxiv_2406_20071.scaledCoeffVec`: the Coppersmith coefficient vector
  `(a₀, X a₁, …, X^{d-1} a_{d-1})` associated to a polynomial `g ∈ ℤ[X]` (§2.7, `main.tex:414-416`).
* `Papers.arxiv_2406_20071.msbPoly`: `f(x) = x + p̂` for factoring with known MSBs (§2.7,
  `main.tex:406`).
* `Papers.arxiv_2406_20071.coppersmithLSBConst`, `Papers.arxiv_2406_20071.coppersmithLSBPoly`:
  the monic LSB polynomial `f(x) = x + (2^{-m} p̌ mod N)` of Equation (1) (`\label{eq:def_f}`,
  `main.tex:447`).
* `Papers.arxiv_2406_20071.coppersmithDim5Basis`: the explicit `5 × 5` integer basis matrix for
  `{N², N f(x), f(x)², x f(x)², x² f(x)²}` scaled by `(1, X, X², X³, X⁴)` (§4.2, `main.tex:585`).
* `Papers.arxiv_2406_20071.coppersmithDim5ReducedPoly`: the integer polynomial `f_red` decoded
  from the first row of `Cslib.Algorithms.LatticeReduction.lll (coppersmithDim5Basis N c X)`.

## Main results

* `Papers.arxiv_2406_20071.isReduced_norm_pow_le_gramPrefixDet` and
  `Papers.arxiv_2406_20071.lll_first_row_sq_norm_pow_le_det_sq`: Lenstra–Lenstra–Lovász
  Proposition (1.6) determinant bound on the first vector of `lll B`.
* `Papers.arxiv_2406_20071.howgrave_graham_int` and
  `Papers.arxiv_2406_20071.howgrave_graham_real`: Howgrave–Graham's lemma converting modular
  roots into integer roots (§2.6, `main.tex:369-370`).
* `Papers.arxiv_2406_20071.fig2_coppersmith_example`: verification of the Figure 2 worked
  example `N = 16803551 = 2837 * 5923`, `f(x) = 2830 + x`, and `g(x) = x³ + 8x² - 120x + 105`
  (`main.tex:382,396,428-431`).
* `Papers.arxiv_2406_20071.coppersmithLSBPoly_eval_mod_p` and
  `Papers.arxiv_2406_20071.coppersmithLSBPoly_gcd_eq_prime`: modular root and GCD factor
  extraction for Equation (1) (`main.tex:447-452`).
* `Papers.arxiv_2406_20071.coppersmithDim5ReducedPoly_eval_eq_zero` and
  `Papers.arxiv_2406_20071.coppersmithDim5_recovers_pHat`: complete correctness of the
  dimension-5 Coppersmith lattice with `X ≤ N^{1/5} / 4` using executable LLL (`main.tex:582-606`).
-/

public section

namespace Papers.arxiv_2406_20071

open Cslib.Algorithms.LatticeReduction Cslib.Crypto Cslib.RAM InnerProductSpace Polynomial

/-! ### Section 2.5: LLL Shortest-Vector and Determinant Bounds -/

/-- Recall of the LLL `2^{(n-1)/2}` shortest-vector approximation guarantee on an `(n + 1)`-row
basis (§2.5, `main.tex:353-355`; recalled from
`Cslib.Algorithms.LatticeReduction.dotProduct_lll_zero_le`). -/
theorem lll_shortest_vector_approx {m n : ℕ} (B : Vector (Vector ℤ m) (n + 1))
    (hB : LinearIndependent ℝ (realRows B)) {x : Fin m → ℤ}
    (hx : x ∈ Submodule.span ℤ (Set.range (rows B))) (hx0 : x ≠ 0) :
    dotProduct (rows (lll B) 0) (rows (lll B) 0) ≤ 2 ^ n * dotProduct x x :=
  dotProduct_lll_zero_le B hB hx hx0

/-- **LLL Proposition (1.6) determinant bound**: for a `δ`-reduced family `b : Fin (n + 1) → E`
with `1 / 4 < δ`, the first vector satisfies
`(‖b 0‖²) ^ (n + 1) ≤ (4 / (4δ - 1)) ^ ((n + 1) * n / 2) * gramPrefixDet b (n + 1)`. -/
theorem isReduced_norm_pow_le_gramPrefixDet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} {δ : ℝ} {b : Fin (n + 1) → E} (hb : IsReduced δ b)
    (hδ : 1 / 4 < δ) :
    (‖b 0‖ ^ 2) ^ (n + 1) ≤
      (4 / (4 * δ - 1)) ^ ((n + 1) * n / 2) * gramPrefixDet b (n + 1) := by
  have hpoint : ∀ j : Fin (n + 1),
      ‖b 0‖ ^ 2 ≤ (4 / (4 * δ - 1)) ^ (j : ℕ) * ‖gramSchmidt ℝ b j‖ ^ 2 := by
    intro j
    have hch := hb.norm_sq_gramSchmidt_chain hδ 0 (j : ℕ) (by simp [j.isLt])
    have hidx : (⟨(0 : Fin (n + 1)) + (j : ℕ), by simp [j.isLt]⟩ : Fin (n + 1)) = j := by
      ext; simp
    rw [hidx, ← bot_eq_zero, gramSchmidt_bot ℝ b] at hch
    exact hch
  have hprod :
      ∏ _j : Fin (n + 1), ‖b 0‖ ^ 2 ≤
        ∏ j : Fin (n + 1), ((4 / (4 * δ - 1)) ^ (j : ℕ) * ‖gramSchmidt ℝ b j‖ ^ 2) := by
    gcongr with j _
    exact hpoint j
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
  have hsum : (∑ j : Fin (n + 1), (j : ℕ)) = (n + 1) * n / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id]
    simp [Nat.mul_comm]
  have hdet : (∏ j : Fin (n + 1), ‖gramSchmidt ℝ b j‖ ^ 2) = gramPrefixDet b (n + 1) := by
    rw [gramPrefixDet]
    congr 1
    ext j
    simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
    exact j.isLt
  rw [hsum, hdet] at hprod
  exact hprod

private theorem gramPrefixDet_realRows_eq_det_sq {n : ℕ} (B : Vector (Vector ℤ n) n) :
    gramPrefixDet (realRows B) n = ((Matrix.of (rows B)).det : ℝ) ^ 2 := by
  rw [gramPrefixDet_eq_det (realRows B) le_rfl]
  have hcomp : realRows B ∘ Fin.castLE le_rfl = realRows B := by
    funext i; rfl
  rw [hcomp]
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of (rows B)
  have hgram : Matrix.gram ℝ (realRows B) = (Int.castRingHom ℝ).mapMatrix (M * M.transpose) := by
    ext i j
    simp only [Matrix.gram_apply, inner_realRows, RingHom.mapMatrix_apply, Matrix.map_apply,
      eq_intCast, Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, dotProduct]
  rw [hgram, ← RingHom.map_det, Matrix.det_mul, Matrix.det_transpose, ← sq]
  simp [M]

private theorem det_sq_eq_of_span_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (hspan : Submodule.span ℤ (Set.range (fun i => A i)) =
      Submodule.span ℤ (Set.range (fun i => B i)))
    (hBdet : B.det ≠ 0) :
    A.det ^ 2 = B.det ^ 2 := by
  have hexU : ∀ i, ∃ u : Fin n → ℤ, ∑ k, u k • B k = A i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hexV : ∀ i, ∃ v : Fin n → ℤ, ∑ k, v k • A k = B i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hspan.symm ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose u hu using hexU
  choose v hv using hexV
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of u
  let V : Matrix (Fin n) (Fin n) ℤ := Matrix.of v
  have hUM : U * B = A := by
    ext i j
    have := congrFun (hu i) j
    simpa [Matrix.mul_apply, U, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hVM : V * A = B := by
    ext i j
    have := congrFun (hv i) j
    simpa [Matrix.mul_apply, V, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hdetA : A.det = U.det * B.det := by rw [← hUM, Matrix.det_mul]
  have hdetB : B.det = V.det * (U.det * B.det) := by rw [← hdetA, ← hVM, Matrix.det_mul]
  have hVU : V.det * U.det = 1 := by
    have : (V.det * U.det) * B.det = 1 * B.det := by linarith
    exact mul_right_cancel₀ hBdet this
  have hUunit : U.det = 1 ∨ U.det = -1 := Int.mul_eq_one_iff_eq_one_or_neg_one.1 hVU |>.imp
    And.right And.right
  rcases hUunit with h1 | hneg
  · rw [hdetA, h1, one_mul]
  · rw [hdetA, hneg]; ring

/-- **LLL determinant bound on `Cslib.Algorithms.LatticeReduction.lll`**:
for any square `(n + 1) × (n + 1)` integer basis matrix `B` with linearly independent rows,
the squared Euclidean norm of the first LLL-reduced vector satisfies
`‖b₀‖^{2(n+1)} ≤ 2^{(n+1)n/2} * (det B)²`. -/
theorem lll_first_row_sq_norm_pow_le_det_sq {n : ℕ} (B : Vector (Vector ℤ (n + 1)) (n + 1))
    (hB : LinearIndependent ℝ (realRows B)) :
    (dotProduct (rows (lll B) 0) (rows (lll B) 0)) ^ (n + 1) ≤
      2 ^ ((n + 1) * n / 2) * (Matrix.of (rows B)).det ^ 2 := by
  obtain ⟨hred, _⟩ := isReduced_lll B hB
  have hbound := isReduced_norm_pow_le_gramPrefixDet hred (by norm_num)
  rw [show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num,
    norm_sq_realRows, gramPrefixDet_realRows_eq_det_sq] at hbound
  have hBdet_ne : (Matrix.of (rows B)).det ≠ 0 := by
    have hpos := gramPrefixDet_pos hB (n + 1)
    rw [gramPrefixDet_realRows_eq_det_sq] at hpos
    intro h0
    rw [h0, Int.cast_zero, sq, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hdet_sq : (Matrix.of (rows (lll B))).det ^ 2 = (Matrix.of (rows B)).det ^ 2 :=
    det_sq_eq_of_span_eq (span_lll B) hBdet_ne
  have hbound' : (((dotProduct (rows (lll B) 0) (rows (lll B) 0)) ^ (n + 1) : ℤ) : ℝ) ≤
      (((2 ^ ((n + 1) * n / 2) * (Matrix.of (rows B)).det ^ 2 : ℤ) : ℝ)) := by
    rw [← hdet_sq]
    simpa only [Int.cast_pow, Int.cast_mul, Int.cast_ofNat] using hbound
  exact_mod_cast hbound'

/-! ### Section 2.6: Howgrave–Graham's Small-Root Criterion -/

/-- The Coppersmith scaled coefficient vector `(a₀, X a₁, …, X^{d-1} a_{d-1}) ∈ ℤ^d` associated
to a polynomial `g ∈ ℤ[X]` and root bound `X ∈ ℤ` (§2.7, `main.tex:414-416`). -/
@[expose] def scaledCoeffVec (d : ℕ) (X : ℤ) (g : Polynomial ℤ) : Fin d → ℤ :=
  fun i => g.coeff i * X ^ (i : ℕ)

/-- **Howgrave–Graham's Lemma** (integer form; §2.6, `main.tex:369-370`, §2.7, `main.tex:414-418`):
if `g ∈ ℤ[X]` has degree `< d` (all coefficients at indices `≥ d` vanish), `M > 0`, `X ≥ 0`,
`|x₀| ≤ X`, `M ∣ g(x₀)`, and `d * ‖v(g, X)‖₂² < M²`, then `g(x₀) = 0` over `ℤ`. -/
theorem howgrave_graham_int {d : ℕ} {M X x₀ : ℤ} {g : Polynomial ℤ}
    (hdeg : ∀ i, d ≤ i → g.coeff i = 0)
    (hM : 0 < M) (hX : 0 ≤ X) (hx₀ : |x₀| ≤ X) (hdvd : M ∣ g.eval x₀)
    (hnorm : (d : ℤ) * dotProduct (scaledCoeffVec d X g) (scaledCoeffVec d X g) < M ^ 2) :
    g.eval x₀ = 0 := by
  by_cases hg : g = 0
  · subst hg; simp
  have heval : g.eval x₀ = ∑ i : Fin d, g.coeff i * x₀ ^ (i : ℕ) := by
    rw [Polynomial.eval_eq_sum_range' (n := d)]
    · exact (Fin.sum_univ_eq_sum_range (fun i => g.coeff i * x₀ ^ i) d).symm
    · rw [Polynomial.natDegree_lt_iff_degree_lt hg, Polynomial.degree_lt_iff_coeff_zero]
      exact hdeg
  have habs_le : |g.eval x₀| ≤ ∑ i : Fin d, (1 : ℤ) * |scaledCoeffVec d X g i| := by
    rw [heval]
    calc
      |∑ i : Fin d, g.coeff i * x₀ ^ (i : ℕ)|
          ≤ ∑ i : Fin d, |g.coeff i * x₀ ^ (i : ℕ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |g.coeff i| * |x₀| ^ (i : ℕ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_pow]
      _ ≤ ∑ i : Fin d, |g.coeff i| * X ^ (i : ℕ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x₀) hx₀ _) (abs_nonneg _)
      _ = ∑ i : Fin d, (1 : ℤ) * |scaledCoeffVec d X g i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [one_mul, scaledCoeffVec, abs_mul, abs_pow, abs_of_nonneg hX]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℤ)) (fun i => |scaledCoeffVec d X g i|)
  have hsq_le : (g.eval x₀) ^ 2 ≤
      (d : ℤ) * dotProduct (scaledCoeffVec d X g) (scaledCoeffVec d X g) := by
    calc
      (g.eval x₀) ^ 2 = |g.eval x₀| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i : Fin d, (1 : ℤ) * |scaledCoeffVec d X g i|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      _ ≤ (∑ _i : Fin d, (1 : ℤ) ^ 2) * ∑ i : Fin d, |scaledCoeffVec d X g i| ^ 2 := hcs
      _ = (d : ℤ) * dotProduct (scaledCoeffVec d X g) (scaledCoeffVec d X g) := by
          simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, sq_abs]
          simp only [dotProduct, sq]
  have hsq_lt : (g.eval x₀) ^ 2 < M ^ 2 := lt_of_le_of_lt hsq_le hnorm
  rcases hdvd with ⟨k, hk⟩
  rw [hk] at hsq_lt ⊢
  have hk_sq : k ^ 2 < 1 := by
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
    nlinarith
  have hk0 : k = 0 := by nlinarith
  simp [hk0]

/-- **Howgrave–Graham's Lemma** (Euclidean-norm form; §2.6–§2.7, `main.tex:369-370,414-418`):
if `‖v(g, X)‖₂ < M / √d`, then every modular root `|x₀| ≤ X` of `g mod M` is an integer root. -/
theorem howgrave_graham_real {d : ℕ} {M X x₀ : ℤ} {g : Polynomial ℤ}
    (hd : 0 < d) (hdeg : ∀ i, d ≤ i → g.coeff i = 0)
    (hM : 0 < M) (hX : 0 ≤ X) (hx₀ : |x₀| ≤ X) (hdvd : M ∣ g.eval x₀)
    (hnorm : ‖intToEuclidean (scaledCoeffVec d X g)‖ < (M : ℝ) / Real.sqrt d) :
    g.eval x₀ = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 hd_pos
  have hlt_mul : Real.sqrt d * ‖intToEuclidean (scaledCoeffVec d X g)‖ < M := by
    have := (lt_div_iff₀ hsqrt_pos).1 hnorm
    linarith
  have hsq : (Real.sqrt d * ‖intToEuclidean (scaledCoeffVec d X g)‖) ^ 2 < (M : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hlt_mul (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt hd_pos.le, norm_sq_intToEuclidean] at hsq
  have hint : (d : ℤ) * dotProduct (scaledCoeffVec d X g) (scaledCoeffVec d X g) < M ^ 2 := by
    exact_mod_cast hsq
  exact howgrave_graham_int hdeg hM hX hx₀ hdvd hint

/-! ### Section 2.7: MSB Factoring and Worked Figure 2 Example -/

/-- The linear polynomial `f(x) = x + p̂` used when the high bits `p̂` of `p = p̂ + p̌` are known
(§2.7, `main.tex:406`). -/
@[expose] noncomputable def msbPoly (pHat : ℤ) : Polynomial ℤ :=
  Polynomial.X + Polynomial.C pHat

/-- For `p = p̂ + p̌`, `p̌` is a root of `f(x) = x + p̂` modulo `p` (§2.7, `main.tex:406-407`). -/
theorem msbPoly_eval_dvd {p pHat pLow : ℤ} (hp : p = pHat + pLow) :
    p ∣ (msbPoly pHat).eval pLow := by
  simp [msbPoly, hp, add_comm]

/-- Every integer linear combination of `{N, f(x), x f(x), x² f(x)}` has `p̌` as a root modulo `p`
whenever `p ∣ N` and `p = p̂ + p̌` (§2.7, `main.tex:409-413`). -/
theorem msb_lattice_eval_dvd {N p pHat pLow c0 c1 c2 c3 : ℤ}
    (hpN : p ∣ N) (hp : p = pHat + pLow) :
    p ∣ (C c0 * C N + C c1 * msbPoly pHat + C c2 * (X * msbPoly pHat) +
      C c3 * (X ^ 2 * msbPoly pHat)).eval pLow := by
  have hf : p ∣ (msbPoly pHat).eval pLow := msbPoly_eval_dvd hp
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hpN _) (dvd_mul_of_dvd_right hf _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hf _) _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hf _) _)

/-- **Figure 2 worked example** (§2.7, `main.tex:382,396,428-431`):
for `N = 16803551 = 2837 * 5923`, `f(x) = x + 2830`, the reduced polynomial
`g(x) = x³ + 8 x² - 120 x + 105` lies in the `ℤ`-span of `{N, f(x), x f(x), x² f(x)}`,
has integer root `x₀ = 7`, and yields the nontrivial prime factor `f(7) = 2837` of `N`. -/
theorem fig2_coppersmith_example :
    Nat.Prime 2837 ∧
    Nat.Prime 5923 ∧
    2837 * 5923 = 16803551 ∧
    let f := msbPoly 2830
    let g : Polynomial ℤ := X ^ 3 + C 8 * X ^ 2 - C 120 * X + C 105
    g = C (-1345) * C 16803551 + C 7986140 * f + C (-2822) * (X * f) + X ^ 2 * f ∧
    g.eval 7 = 0 ∧
    f.eval 7 = 2837 ∧
    IsNontrivialFactor 16803551 2837 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · dsimp only [msbPoly]
    simp only [map_neg, map_ofNat]
    ring
  · simp [eval_add, eval_sub, eval_mul, eval_pow, eval_X]
  · simp [msbPoly]
  · refine ⟨⟨5923, by norm_num⟩, by norm_num, by norm_num⟩

/-! ### Section 2.7.1: Factoring with LSBs and Equation (1) -/

/-- The constant term `(2^{-m} * p̌) mod N` of the monic LSB polynomial `f(x)` in Equation (1)
(`\label{eq:def_f}`, `main.tex:447`), canonicalized in `[0, N)`. -/
@[expose] def coppersmithLSBConst (N m pLow : ℕ) : ℤ :=
  (((2 ^ m : ZMod N)⁻¹ * (pLow : ZMod N)).val : ℤ)

/-- **Equation (1)** (`\label{eq:def_f}`, `main.tex:447`): the monic linear polynomial
`f(x) = x + (2^{-m} p̌ mod N)` used by Coppersmith's method when the `m` least significant bits
`p̌` of a factor `p` of an odd integer `N` are known. -/
@[expose] noncomputable def coppersmithLSBPoly (N m pLow : ℕ) : Polynomial ℤ :=
  Polynomial.X + Polynomial.C (coppersmithLSBConst N m pLow)

/-- `coppersmithLSBPoly` is monic (§2.7.1, `main.tex:445-447`). -/
theorem coppersmithLSBPoly_monic (N m pLow : ℕ) : (coppersmithLSBPoly N m pLow).Monic := by
  simpa [coppersmithLSBPoly] using Polynomial.monic_X_add_C (coppersmithLSBConst N m pLow)

/-- Zero low-bit residue gives zero constant term in `coppersmithLSBConst`. -/
@[simp] theorem coppersmithLSBConst_zero (N m : ℕ) : coppersmithLSBConst N m 0 = 0 := by
  simp [coppersmithLSBConst]

/-- Evaluation of `coppersmithLSBPoly` at an integer point `x`. -/
@[simp] theorem coppersmithLSBPoly_eval (N m pLow : ℕ) (x : ℤ) :
    (coppersmithLSBPoly N m pLow).eval x = x + coppersmithLSBConst N m pLow := by
  simp [coppersmithLSBPoly]

/-- The defining modular congruence of `coppersmithLSBConst`: for odd `N`,
`N ∣ 2 ^ m * coppersmithLSBConst N m pLow - pLow`. -/
theorem coppersmithLSBConst_spec {N : ℕ} (hodd : Odd N) (m pLow : ℕ) :
    (N : ℤ) ∣ (2 ^ m : ℤ) * coppersmithLSBConst N m pLow - (pLow : ℤ) := by
  have hN0 : N ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hodd
  have : NeZero N := ⟨hN0⟩
  have hcop : Nat.Coprime (2 ^ m) N := (Nat.coprime_two_left.2 hodd).pow_left m
  have hunit : IsUnit ((2 ^ m : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime (2 ^ m) N).2 hcop
  have hmul_inv : ((2 ^ m : ℕ) : ZMod N) * ((2 ^ m : ℕ) : ZMod N)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ hunit
  have hz : (((2 ^ m : ℤ) * coppersmithLSBConst N m pLow - (pLow : ℤ) : ℤ) : ZMod N) = 0 := by
    rw [coppersmithLSBConst]
    push_cast
    rw [ZMod.natCast_zmod_val, ← mul_assoc]
    have hpow : ((2 : ZMod N) ^ m) = ((2 ^ m : ℕ) : ZMod N) := by push_cast; rfl
    rw [hpow, hmul_inv, one_mul, sub_self]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 hz

/-- **LSB Modular Root Property** (§2.7.1, `main.tex:447-448`, §4.2, `main.tex:594`):
if `N` is odd, `p ∣ N`, and `p = 2 ^ m * p̂ + p̌`, then `f(p̂) ≡ 0 (mod p)`. -/
theorem coppersmithLSBPoly_eval_mod_p {N p m pHat pLow : ℕ}
    (hodd : Odd N) (hpN : p ∣ N) (hp : p = 2 ^ m * pHat + pLow) :
    (p : ℤ) ∣ (coppersmithLSBPoly N m pLow).eval (pHat : ℤ) := by
  have hmodN : (N : ℤ) ∣ (2 ^ m : ℤ) * coppersmithLSBConst N m pLow - (pLow : ℤ) :=
    coppersmithLSBConst_spec hodd m pLow
  have hmodp : (p : ℤ) ∣ (2 ^ m : ℤ) * coppersmithLSBConst N m pLow - (pLow : ℤ) :=
    dvd_trans (Int.ofNat_dvd.2 hpN) hmodN
  have hmul : (p : ℤ) ∣ (2 ^ m : ℤ) * ((pHat : ℤ) + coppersmithLSBConst N m pLow) := by
    have heq : (2 ^ m : ℤ) * ((pHat : ℤ) + coppersmithLSBConst N m pLow) =
        (p : ℤ) + ((2 ^ m : ℤ) * coppersmithLSBConst N m pLow - (pLow : ℤ)) := by
      have hpZ : (p : ℤ) = (2 ^ m : ℤ) * (pHat : ℤ) + (pLow : ℤ) := by exact_mod_cast hp
      linarith
    rw [heq]
    exact dvd_add (dvd_refl _) hmodp
  have hp_odd : Odd p := hodd.of_dvd_nat hpN
  have hcop : IsCoprime (2 ^ m : ℤ) (p : ℤ) := by
    have hnat : Nat.Coprime (2 ^ m) p := (Nat.coprime_two_left.2 hp_odd).pow_left m
    exact_mod_cast hnat.isCoprime
  have hdvd : (p : ℤ) ∣ (pHat : ℤ) + coppersmithLSBConst N m pLow :=
    hcop.symm.dvd_of_dvd_mul_left hmul
  simpa [coppersmithLSBPoly] using hdvd

/-- **LSB GCD Factor Extraction** (§2.7.1, `main.tex:451-452`, §4.2, `main.tex:609-611`):
for an odd semiprime `N = p * q` with distinct primes `p, q` and `p = 2 ^ m * p̂ + p̌`,
`gcd(f(p̂), N) = p`, which is a nontrivial factor of `N`. -/
theorem coppersmithLSBPoly_gcd_eq_prime {p q m pHat pLow : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hodd : Odd (p * q))
    (hp_eq : p = 2 ^ m * pHat + pLow) :
    Int.gcd ((coppersmithLSBPoly (p * q) m pLow).eval (pHat : ℤ)) ((p * q : ℕ) : ℤ) = p ∧
      IsNontrivialFactor (p * q)
        (Int.gcd ((coppersmithLSBPoly (p * q) m pLow).eval (pHat : ℤ)) ((p * q : ℕ) : ℤ)) := by
  have hp_dvd : (p : ℤ) ∣ (coppersmithLSBPoly (p * q) m pLow).eval (pHat : ℤ) :=
    coppersmithLSBPoly_eval_mod_p hodd (dvd_mul_right p q) hp_eq
  have hq_not_dvd : ¬ (q : ℤ) ∣ (coppersmithLSBPoly (p * q) m pLow).eval (pHat : ℤ) := by
    intro hq_dvd
    have hmodN : ((p * q : ℕ) : ℤ) ∣
        (2 ^ m : ℤ) * coppersmithLSBConst (p * q) m pLow - (pLow : ℤ) :=
      coppersmithLSBConst_spec hodd m pLow
    have hmodq : (q : ℤ) ∣ (2 ^ m : ℤ) * coppersmithLSBConst (p * q) m pLow - (pLow : ℤ) :=
      dvd_trans (Int.ofNat_dvd.2 (dvd_mul_left q p)) hmodN
    have hmulq : (q : ℤ) ∣ (2 ^ m : ℤ) * ((pHat : ℤ) + coppersmithLSBConst (p * q) m pLow) := by
      simpa [coppersmithLSBPoly] using dvd_mul_of_dvd_right hq_dvd (2 ^ m : ℤ)
    have hpZ : (p : ℤ) =
        (2 ^ m : ℤ) * ((pHat : ℤ) + coppersmithLSBConst (p * q) m pLow) -
          ((2 ^ m : ℤ) * coppersmithLSBConst (p * q) m pLow - (pLow : ℤ)) := by
      have hpe : (p : ℤ) = (2 ^ m : ℤ) * (pHat : ℤ) + (pLow : ℤ) := by exact_mod_cast hp_eq
      linarith
    have hqpZ : (q : ℤ) ∣ (p : ℤ) := hpZ ▸ dvd_sub hmulq hmodq
    have hqp : q ∣ p := Int.ofNat_dvd.1 hqpZ
    rcases hp.eq_one_or_self_of_dvd q hqp with hq1 | hqeq
    · exact hq.ne_one hq1
    · exact hpq hqeq.symm
  set g := Int.gcd ((coppersmithLSBPoly (p * q) m pLow).eval (pHat : ℤ)) ((p * q : ℕ) : ℤ)
  have hg_dvd_N : g ∣ p * q := Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)
  have hp_dvd_g : p ∣ g := Int.dvd_gcd hp_dvd (Int.ofNat_dvd.2 (dvd_mul_right p q))
  have hq_not_dvd_g : ¬ q ∣ g := by
    intro hqg
    exact hq_not_dvd (dvd_trans (Int.ofNat_dvd.2 hqg) (Int.gcd_dvd_left _ _))
  obtain ⟨r, hr⟩ := hp_dvd_g
  have hr_dvd_q : r ∣ q := by
    rw [hr] at hg_dvd_N
    exact (Nat.mul_dvd_mul_iff_left hp.pos).1 hg_dvd_N
  have hr1 : r = 1 := by
    rcases hq.eq_one_or_self_of_dvd r hr_dvd_q with h1 | hqeq
    · exact h1
    · exfalso; exact hq_not_dvd_g ⟨p, by rw [hr, hqeq, mul_comm]⟩
  have hgp : g = p := by rw [hr, hr1, mul_one]
  refine ⟨hgp, ?_⟩
  rw [hgp]
  refine ⟨dvd_mul_right p q, hp.one_lt, ?_⟩
  have hq1 : 1 < q := hq.one_lt
  nlinarith [hp.pos]

/-- If `p` has `k` bits (`bitLength p = k`), then the high-bit quotient `p / 2 ^ m` satisfies
`p / 2 ^ m < 2 ^ (k - m)` (§2.7.1, `main.tex:442-443`). -/
theorem highBits_lt_two_pow_sub {p k m : ℕ} (hpk : bitLength p = k) :
    p / 2 ^ m < 2 ^ (k - m) := by
  have hlt : p < 2 ^ k := hpk ▸ lt_two_pow_bitLength p
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
  calc
    p < 2 ^ k := hlt
    _ ≤ 2 ^ (k - m + m) := Nat.pow_le_pow_right Nat.two_pos (by omega)
    _ = 2 ^ (k - m) * 2 ^ m := pow_add 2 (k - m) m

/-! ### Section 4.2: Dimension-5 Coppersmith Lattice with Executable LLL -/

/-- The five generator polynomials `{N², N f(x), f(x)², x f(x)², x² f(x)²}` of the dimension-5
Coppersmith lattice for `f(x) = x + c` (§4.2, `main.tex:585`). -/
@[expose] noncomputable def coppersmithDim5Poly (N c : ℤ) : Fin 5 → Polynomial ℤ
  | ⟨0, _⟩ => C (N ^ 2)
  | ⟨1, _⟩ => C N * (X + C c)
  | ⟨2, _⟩ => (X + C c) ^ 2
  | ⟨3, _⟩ => X * (X + C c) ^ 2
  | ⟨4, _⟩ => X ^ 2 * (X + C c) ^ 2

/-- The explicit `5 × 5` lower-triangular integer basis matrix for the dimension-5 Coppersmith
lattice `{N², N f(x), f(x)², x f(x)², x² f(x)²}` scaled by `(1, X, X², X³, X⁴)`
(§4.2, `main.tex:585-586`). -/
@[expose] def coppersmithDim5Basis (N c X : ℤ) : Vector (Vector ℤ 5) 5 :=
  #v[
    #v[N ^ 2, 0, 0, 0, 0],
    #v[N * c, N * X, 0, 0, 0],
    #v[c ^ 2, 2 * c * X, X ^ 2, 0, 0],
    #v[0, c ^ 2 * X, 2 * c * X ^ 2, X ^ 3, 0],
    #v[0, 0, c ^ 2 * X ^ 2, 2 * c * X ^ 3, X ^ 4]
  ]

private theorem coppersmithDim5Poly_expand (N c : ℤ) :
    coppersmithDim5Poly N c ⟨0, by decide⟩ = C (N ^ 2) ∧
    coppersmithDim5Poly N c ⟨1, by decide⟩ = C (N * c) + C N * X ∧
    coppersmithDim5Poly N c ⟨2, by decide⟩ = C (c ^ 2) + C (2 * c) * X + X ^ 2 ∧
    coppersmithDim5Poly N c ⟨3, by decide⟩ = C (c ^ 2) * X + C (2 * c) * X ^ 2 + X ^ 3 ∧
    coppersmithDim5Poly N c ⟨4, by decide⟩ = C (c ^ 2) * X ^ 2 + C (2 * c) * X ^ 3 + X ^ 4 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
    simp only [coppersmithDim5Poly, map_mul, map_pow, map_ofNat] <;> ring

/-- Each row `r` of `coppersmithDim5Basis N c X` is the scaled coefficient vector
`scaledCoeffVec 5 X (coppersmithDim5Poly N c r)`. -/
theorem rows_coppersmithDim5Basis_eq (N c X : ℤ) (r j : Fin 5) :
    rows (coppersmithDim5Basis N c X) r j = scaledCoeffVec 5 X (coppersmithDim5Poly N c r) j := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coppersmithDim5Poly_expand N c
  rw [rows_apply, scaledCoeffVec]
  fin_cases r
  · dsimp only; rw [h0]
    fin_cases j <;> (simp only [coeff_C]; dsimp [coppersmithDim5Basis]; norm_num)
  · dsimp only; rw [h1]
    fin_cases j <;>
      (simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X];
       dsimp [coppersmithDim5Basis]; norm_num)
  · dsimp only; rw [h2]
    fin_cases j <;>
      (simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow];
       dsimp [coppersmithDim5Basis]; norm_num)
  · dsimp only; rw [h3]
    fin_cases j <;>
      (simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow];
       dsimp [coppersmithDim5Basis]; norm_num)
  · dsimp only; rw [h4]
    fin_cases j <;>
      (simp only [coeff_add, coeff_C_mul, coeff_X_pow];
       dsimp [coppersmithDim5Basis]; norm_num)

/-- Every generator polynomial `coppersmithDim5Poly N c r` has zero coefficients at degrees
`≥ 5`. -/
theorem coeff_coppersmithDim5Poly_eq_zero (N c : ℤ) (r : Fin 5) {i : ℕ} (hi : 5 ≤ i) :
    (coppersmithDim5Poly N c r).coeff i = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := coppersmithDim5Poly_expand N c
  fin_cases r
  · dsimp only; rw [h0]
    simp only [coeff_C, show i ≠ 0 by omega, ↓reduceIte]
  · dsimp only; rw [h1]
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, show i ≠ 0 by omega,
      show 1 ≠ i by omega, ↓reduceIte, mul_zero, add_zero]
  · dsimp only; rw [h2]
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, show i ≠ 0 by omega,
      show 1 ≠ i by omega, show i ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero]
  · dsimp only; rw [h3]
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, show 1 ≠ i by omega,
      show i ≠ 2 by omega, show i ≠ 3 by omega, ↓reduceIte, mul_zero, add_zero]
  · dsimp only; rw [h4]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, show i ≠ 2 by omega,
      show i ≠ 3 by omega, show i ≠ 4 by omega, ↓reduceIte, mul_zero, add_zero]

/-- Every generator polynomial in `coppersmithDim5Poly N c` vanishes at `x₀` modulo `p²` whenever
`p ∣ N` and `p ∣ x₀ + c` (§4.2, `main.tex:585,593-594`). -/
theorem coppersmithDim5Poly_eval_mod_sq {N c p x₀ : ℤ} (hpN : p ∣ N) (hfx : p ∣ x₀ + c)
    (r : Fin 5) : p ^ 2 ∣ (coppersmithDim5Poly N c r).eval x₀ := by
  fin_cases r <;> simp only [coppersmithDim5Poly, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  · exact pow_dvd_pow_of_dvd hpN 2
  · rw [sq]; exact mul_dvd_mul hpN hfx
  · exact pow_dvd_pow_of_dvd hfx 2
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hfx 2) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hfx 2) _

/-- The determinant of the `5 × 5` Coppersmith lattice basis matrix is `N³ X¹⁰`
(§4.2, `main.tex:585-586`). -/
theorem coppersmithDim5Basis_det (N c X : ℤ) :
    (Matrix.of (rows (coppersmithDim5Basis N c X))).det = N ^ 3 * X ^ 10 := by
  let M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of (rows (coppersmithDim5Basis N c X))
  have htri : M.IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.1 hij
    change rows (coppersmithDim5Basis N c X) i j = 0
    rw [rows_apply]
    fin_cases i <;> fin_cases j <;> simp at hij' <;> rfl
  rw [Matrix.det_of_isLowerTriangular M htri, Fin.prod_univ_five]
  simp [M, rows_apply, coppersmithDim5Basis]
  ring

/-- The rows of `coppersmithDim5Basis N c X` are linearly independent over `ℝ` whenever
`N ≠ 0` and `X ≠ 0`. -/
theorem coppersmithDim5Basis_linearIndependent {N c X : ℤ} (hN : N ≠ 0) (hX : X ≠ 0) :
    LinearIndependent ℝ (realRows (coppersmithDim5Basis N c X)) := by
  rw [linearIndependent_realRows_iff]
  let M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of (rows (coppersmithDim5Basis N c X))
  have hgram : (Matrix.of fun i j => dotProduct (rows (coppersmithDim5Basis N c X) i)
      (rows (coppersmithDim5Basis N c X) j)) = M * M.transpose := by
    ext i j
    simp [M, Matrix.mul_apply, dotProduct]
  rw [hgram, Matrix.det_mul, Matrix.det_transpose, coppersmithDim5Basis_det]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hN) (pow_ne_zero 10 hX))
    (mul_ne_zero (pow_ne_zero 3 hN) (pow_ne_zero 10 hX))

/-- The polynomial `f_red ∈ ℤ[X]` associated to the first row of the LLL-reduced dimension-5
Coppersmith basis `Cslib.Algorithms.LatticeReduction.lll (coppersmithDim5Basis N c X)`
(§4.2, `main.tex:597-598`). -/
noncomputable def coppersmithDim5ReducedPoly (N c X : ℤ) : Polynomial ℤ :=
  ∑ j : Fin 5,
    Polynomial.C (rows (lll (coppersmithDim5Basis N c X)) 0 j / X ^ (j : ℕ)) *
      Polynomial.X ^ (j : ℕ)

private theorem coppersmithDim5ReducedPoly_spec {N c X : ℤ} (hX : X ≠ 0) :
    (∀ i, 5 ≤ i → (coppersmithDim5ReducedPoly N c X).coeff i = 0) ∧
    scaledCoeffVec 5 X (coppersmithDim5ReducedPoly N c X) =
      rows (lll (coppersmithDim5Basis N c X)) 0 ∧
    ∃ u : Fin 5 → ℤ,
      coppersmithDim5ReducedPoly N c X = ∑ r : Fin 5, C (u r) * coppersmithDim5Poly N c r := by
  set B := coppersmithDim5Basis N c X
  set v0 := rows (lll B) 0
  have hv0_mem : v0 ∈ Submodule.span ℤ (Set.range (rows B)) := by
    rw [← span_lll B]
    exact Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hv0_mem
  let g : Polynomial ℤ := ∑ r : Fin 5, C (u r) * coppersmithDim5Poly N c r
  have coeff_sum : ∀ (f : Fin 5 → Polynomial ℤ) (i : ℕ),
      (∑ r : Fin 5, f r).coeff i = ∑ r : Fin 5, (f r).coeff i := fun f i =>
    map_sum (Polynomial.lcoeff ℤ i) f Finset.univ
  have hg_coeff_zero : ∀ i, 5 ≤ i → g.coeff i = 0 := by
    intro i hi
    rw [show g.coeff i = ∑ r : Fin 5, (C (u r) * coppersmithDim5Poly N c r).coeff i from
      coeff_sum _ i]
    exact Finset.sum_eq_zero fun r _ => by
      rw [coeff_C_mul, coeff_coppersmithDim5Poly_eq_zero N c r hi, mul_zero]
  have hv0_eq : ∀ j : Fin 5, v0 j = g.coeff j * X ^ (j : ℕ) := by
    intro j
    have hcoord := congrFun hu j
    rw [← hcoord]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [show g.coeff j = ∑ r : Fin 5, (C (u r) * coppersmithDim5Poly N c r).coeff j from
      coeff_sum _ j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [coeff_C_mul, rows_coppersmithDim5Basis_eq N c X r j, scaledCoeffVec, mul_assoc]
  have hred_eq : coppersmithDim5ReducedPoly N c X = g := by
    ext i
    rw [coppersmithDim5ReducedPoly, coeff_sum]
    by_cases hi : i < 5
    · let j0 : Fin 5 := ⟨i, hi⟩
      have hsum : (∑ j : Fin 5, (C (v0 j / X ^ (j : ℕ)) * Polynomial.X ^ (j : ℕ)).coeff i) =
          v0 j0 / X ^ (j0 : ℕ) := by
        rw [Finset.sum_eq_single j0]
        · simp only [coeff_C_mul, coeff_X_pow, j0, ↓reduceIte, mul_one]
        · intro j _ hjne
          have hne : i ≠ (j : ℕ) := fun h => hjne (Fin.ext h.symm)
          simp only [coeff_C_mul, coeff_X_pow, hne, ↓reduceIte, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ j0)).elim
      rw [hsum, hv0_eq j0, Int.mul_ediv_cancel _ (pow_ne_zero _ hX)]
    · have hzero :
          (∑ j : Fin 5, (C (v0 j / X ^ (j : ℕ)) * Polynomial.X ^ (j : ℕ)).coeff i) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i ≠ (j : ℕ) := by omega
        simp only [coeff_C_mul, coeff_X_pow, hne, ↓reduceIte, mul_zero]
      rw [hzero, hg_coeff_zero i (by omega)]
  refine ⟨fun i hi => hred_eq ▸ hg_coeff_zero i hi, ?_, u, hred_eq⟩
  funext j
  rw [scaledCoeffVec, hred_eq, hv0_eq j]

/-- The LLL-reduced Coppersmith polynomial `coppersmithDim5ReducedPoly N c X` is nonzero whenever
`N ≠ 0` and `X ≠ 0`. -/
theorem coppersmithDim5ReducedPoly_ne_zero {N c X : ℤ} (hN : N ≠ 0) (hX : X ≠ 0) :
    coppersmithDim5ReducedPoly N c X ≠ 0 := by
  obtain ⟨_, hscaled, _⟩ := coppersmithDim5ReducedPoly_spec (N := N) (c := c) hX
  obtain ⟨_, hli⟩ := isReduced_lll (coppersmithDim5Basis N c X)
    (coppersmithDim5Basis_linearIndependent hN hX)
  intro h0
  have hv0 : rows (lll (coppersmithDim5Basis N c X)) 0 = 0 := by
    rw [← hscaled, h0]
    funext j
    simp [scaledCoeffVec]
  have hreal0 : realRows (lll (coppersmithDim5Basis N c X)) 0 = 0 := by
    rw [realRows_eq_intToEuclidean, hv0, map_zero]
  exact hli.ne_zero 0 hreal0

/-- Equivalence between the real bound `X ≤ N^{1/5} / 4` (§4.2, `main.tex:586`) and the exact
integer polynomial inequality `(4 * X) ^ 5 ≤ N`. -/
theorem le_rpow_one_fifth_div_four_iff {X N : ℕ} :
    (X : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) / 4 ↔ (4 * X) ^ 5 ≤ N := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hpow5 : ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 5 = N := by
    rw [one_div, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num]
    exact Real.rpow_inv_natCast_pow hN0 (by norm_num)
  constructor
  · intro h
    have h4 : (4 : ℝ) * X ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by linarith
    have h5 : ((4 : ℝ) * X) ^ 5 ≤ ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by positivity) h4 5
    rw [hpow5] at h5
    exact_mod_cast h5
  · intro h
    have hR : ((4 : ℝ) * X) ^ 5 ≤ ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 5 := by
      rw [hpow5]
      exact_mod_cast h
    have h4 : (4 : ℝ) * X ≤ (N : ℝ) ^ (1 / 5 : ℝ) :=
      le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg hN0 _) hR
    linarith

/-- **Dimension-5 Coppersmith Root Recovery Theorem** (§4.2, `main.tex:582-606`):
let `N = p * q` be the product of two positive integers of equal bitlength
(`bitLength p = bitLength q`), `X > 0` with `X ≤ N^{1/5} / 4`, and `c : ℤ`. Let `f_red` be the
polynomial decoded from the first row of
`Cslib.Algorithms.LatticeReduction.lll (coppersmithDim5Basis N c X)`.
Then every integer root `x₀` of `x + c ≡ 0 (mod p)` with `|x₀| ≤ X` is an exact integer root
`f_red(x₀) = 0` over `ℤ`. -/
theorem coppersmithDim5ReducedPoly_eval_eq_zero {p q X : ℕ} {c x₀ : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hbit : bitLength p = bitLength q)
    (hXpos : 0 < X) (hXle : (X : ℝ) ≤ ((p * q : ℕ) : ℝ) ^ (1 / 5 : ℝ) / 4)
    (hx₀ : |x₀| ≤ (X : ℤ)) (hmod : (p : ℤ) ∣ x₀ + c) :
    (coppersmithDim5ReducedPoly ((p * q : ℕ) : ℤ) c (X : ℤ)).eval x₀ = 0 := by
  set N : ℕ := p * q with hN_def
  have hNpos : 0 < N := Nat.mul_pos (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq)
  have hNZ : (N : ℤ) ≠ 0 := Int.ofNat_ne_zero.2 hNpos.ne'
  have hXZ : (X : ℤ) ≠ 0 := Int.ofNat_ne_zero.2 hXpos.ne'
  have hX5 : (4 * X) ^ 5 ≤ N := le_rpow_one_fifth_div_four_iff.1 hXle
  obtain ⟨_, hq2p⟩ := same_bitLength_ratio_lt_two hp hq hbit
  have hN_lt_2p2 : N < 2 * p ^ 2 := by
    have hmul : p * q < p * (2 * p) := Nat.mul_lt_mul_of_pos_left hq2p (Nat.pos_of_ne_zero hp)
    rw [hN_def]
    nlinarith
  obtain ⟨hdeg, hscaled, u, hred_span⟩ :=
    coppersmithDim5ReducedPoly_spec (N := (N : ℤ)) (c := c) hXZ
  have hdvd_p2 : ((p : ℤ) ^ 2) ∣ (coppersmithDim5ReducedPoly (N : ℤ) c (X : ℤ)).eval x₀ := by
    rw [hred_span]
    have hev : (∑ r : Fin 5, C (u r) * coppersmithDim5Poly (N : ℤ) c r).eval x₀ =
        ∑ r : Fin 5, (C (u r) * coppersmithDim5Poly (N : ℤ) c r).eval x₀ :=
      map_sum (Polynomial.evalRingHom x₀) _ _
    rw [hev]
    refine Finset.dvd_sum fun r _ => ?_
    rw [eval_mul, eval_C]
    exact dvd_mul_of_dvd_right
      (coppersmithDim5Poly_eval_mod_sq (Int.ofNat_dvd.2 (dvd_mul_right p q)) hmod r) _
  have hlll := lll_first_row_sq_norm_pow_le_det_sq (coppersmithDim5Basis (N : ℤ) c (X : ℤ))
    (coppersmithDim5Basis_linearIndependent hNZ hXZ)
  rw [coppersmithDim5Basis_det] at hlll
  set S : ℤ := dotProduct (rows (lll (coppersmithDim5Basis (N : ℤ) c (X : ℤ))) 0)
    (rows (lll (coppersmithDim5Basis (N : ℤ) c (X : ℤ))) 0)
  have hS_pow : S ^ 5 ≤ 2 ^ 10 * (N : ℤ) ^ 6 * (X : ℤ) ^ 20 := by
    have hlll5 : S ^ 5 ≤ 2 ^ 10 * ((N : ℤ) ^ 3 * (X : ℤ) ^ 10) ^ 2 := by
      simpa only [show 4 + 1 = 5 by rfl, show 5 * 4 / 2 = 10 by rfl] using hlll
    have hcalc : (2 : ℤ) ^ 10 * ((N : ℤ) ^ 3 * (X : ℤ) ^ 10) ^ 2 =
        2 ^ 10 * (N : ℤ) ^ 6 * (X : ℤ) ^ 20 := by ring
    linarith
  have hX20 : (2 : ℤ) ^ 40 * (X : ℤ) ^ 20 ≤ (N : ℤ) ^ 4 := by
    have h4X : (4 * (X : ℤ)) ^ 5 ≤ (N : ℤ) := by exact_mod_cast hX5
    have hpow4 : ((4 * (X : ℤ)) ^ 5) ^ 4 ≤ (N : ℤ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h4X 4
    have hlhs : ((4 * (X : ℤ)) ^ 5) ^ 4 = (2 : ℤ) ^ 40 * (X : ℤ) ^ 20 := by ring
    linarith
  have hN10 : (N : ℤ) ^ 10 < 2 ^ 10 * (p : ℤ) ^ 20 := by
    have hltZ : (N : ℤ) < 2 * (p : ℤ) ^ 2 := by exact_mod_cast hN_lt_2p2
    have hpow10 : (N : ℤ) ^ 10 < (2 * (p : ℤ) ^ 2) ^ 10 :=
      pow_lt_pow_left₀ hltZ (Int.natCast_nonneg N) (by norm_num)
    have hrhs : (2 * (p : ℤ) ^ 2) ^ 10 = 2 ^ 10 * (p : ℤ) ^ 20 := by ring
    linarith
  have h5S_pow : (5 * S) ^ 5 < ((p : ℤ) ^ 4) ^ 5 := by
    have h1 : (2 : ℤ) ^ 30 * (5 * S) ^ 5 ≤
        3125 * (N : ℤ) ^ 6 * ((2 : ℤ) ^ 40 * (X : ℤ) ^ 20) := by
      have heq1 : (2 : ℤ) ^ 30 * (5 * S) ^ 5 = 3125 * 2 ^ 30 * S ^ 5 := by ring
      have heq2 : 3125 * 2 ^ 30 * (2 ^ 10 * (N : ℤ) ^ 6 * (X : ℤ) ^ 20) =
          3125 * (N : ℤ) ^ 6 * ((2 : ℤ) ^ 40 * (X : ℤ) ^ 20) := by ring
      nlinarith
    have h2 : 3125 * (N : ℤ) ^ 6 * ((2 : ℤ) ^ 40 * (X : ℤ) ^ 20) ≤ 3125 * (N : ℤ) ^ 10 := by
      have hN6 : (0 : ℤ) ≤ 3125 * (N : ℤ) ^ 6 := by positivity
      have := mul_le_mul_of_nonneg_left hX20 hN6
      have heq : 3125 * (N : ℤ) ^ 6 * (N : ℤ) ^ 4 = 3125 * (N : ℤ) ^ 10 := by ring
      linarith
    have h3 : 3125 * (N : ℤ) ^ 10 < (2 : ℤ) ^ 30 * ((p : ℤ) ^ 4) ^ 5 := by
      have hp20_pos : (0 : ℤ) < (p : ℤ) ^ 20 :=
        pow_pos (Int.natCast_pos.2 (Nat.pos_of_ne_zero hp)) 20
      have hrhs : (2 : ℤ) ^ 30 * ((p : ℤ) ^ 4) ^ 5 = (2 : ℤ) ^ 20 * (2 ^ 10 * (p : ℤ) ^ 20) := by
        ring
      nlinarith
    have htot : (2 : ℤ) ^ 30 * (5 * S) ^ 5 < (2 : ℤ) ^ 30 * ((p : ℤ) ^ 4) ^ 5 := by linarith
    linarith
  have h5S : 5 * S < (p : ℤ) ^ 4 := by
    by_contra hge
    push Not at hge
    have hp4_nn : (0 : ℤ) ≤ (p : ℤ) ^ 4 := by positivity
    have := pow_le_pow_left₀ hp4_nn hge 5
    linarith
  have hnorm_lt : (5 : ℤ) * dotProduct
      (scaledCoeffVec 5 (X : ℤ) (coppersmithDim5ReducedPoly (N : ℤ) c (X : ℤ)))
      (scaledCoeffVec 5 (X : ℤ) (coppersmithDim5ReducedPoly (N : ℤ) c (X : ℤ))) <
      ((p : ℤ) ^ 2) ^ 2 := by
    rw [hscaled]
    have : ((p : ℤ) ^ 2) ^ 2 = (p : ℤ) ^ 4 := by ring
    linarith
  exact howgrave_graham_int hdeg (pow_pos (Int.natCast_pos.2 (Nat.pos_of_ne_zero hp)) 2)
    (Int.natCast_nonneg X) hx₀ hdvd_p2 hnorm_lt

/-- **Dimension-5 Coppersmith LSB Factoring Completeness** (§4.2, `main.tex:592-611`):
for an odd semiprime `N = p * q` with distinct primes `p, q` of equal bitlength, if the `m` low
bits `p̌ = p % 2 ^ m` are correctly given and `p̂ = p / 2 ^ m ≤ X ≤ N^{1/5} / 4`, then the
LLL-reduced polynomial `f_red` is nonzero, has `p̂` as an exact integer root, and
`gcd(f(p̂), N) = p` is a nontrivial factor of `N`. -/
theorem coppersmithDim5_recovers_pHat {p q m X : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hodd : Odd (p * q))
    (hbit : bitLength p = bitLength q)
    (hXpos : 0 < X) (hXle : (X : ℝ) ≤ ((p * q : ℕ) : ℝ) ^ (1 / 5 : ℝ) / 4)
    (hpHat_le : p / 2 ^ m ≤ X) :
    let c := coppersmithLSBConst (p * q) m (p % 2 ^ m)
    let fRed := coppersmithDim5ReducedPoly ((p * q : ℕ) : ℤ) c (X : ℤ)
    fRed ≠ 0 ∧
      fRed.eval ((p / 2 ^ m : ℕ) : ℤ) = 0 ∧
      Int.gcd ((coppersmithLSBPoly (p * q) m (p % 2 ^ m)).eval ((p / 2 ^ m : ℕ) : ℤ))
        ((p * q : ℕ) : ℤ) = p ∧
      IsNontrivialFactor (p * q)
        (Int.gcd ((coppersmithLSBPoly (p * q) m (p % 2 ^ m)).eval ((p / 2 ^ m : ℕ) : ℤ))
          ((p * q : ℕ) : ℤ)) := by
  have hp_eq : p = 2 ^ m * (p / 2 ^ m) + p % 2 ^ m := (Nat.div_add_mod p (2 ^ m)).symm
  have hmod : (p : ℤ) ∣ ((p / 2 ^ m : ℕ) : ℤ) + coppersmithLSBConst (p * q) m (p % 2 ^ m) := by
    simpa [coppersmithLSBPoly] using
      coppersmithLSBPoly_eval_mod_p hodd (dvd_mul_right p q) hp_eq
  have hx₀ : |((p / 2 ^ m : ℕ) : ℤ)| ≤ (X : ℤ) := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hpHat_le
  have hNne : ((p * q : ℕ) : ℤ) ≠ 0 := Int.ofNat_ne_zero.2 (Nat.mul_pos hp.pos hq.pos).ne'
  have hXne : (X : ℤ) ≠ 0 := Int.ofNat_ne_zero.2 hXpos.ne'
  obtain ⟨hgcd, hnontriv⟩ := coppersmithLSBPoly_gcd_eq_prime hp hq hpq hodd hp_eq
  exact ⟨coppersmithDim5ReducedPoly_ne_zero hNne hXne,
    coppersmithDim5ReducedPoly_eval_eq_zero hp.ne_zero hq.ne_zero hbit hXpos hXle hx₀ hmod,
    hgcd, hnontriv⟩

/-- Sufficient known-bit threshold (`main.tex:587-594`): if `k - m ≤ Nat.log 2 X` where
`bitLength p = k`, then `p / 2 ^ m < X` (and hence `p / 2 ^ m ≤ X`). -/
theorem highBits_lt_of_sub_le_log {p k m X : ℕ} (hpk : bitLength p = k)
    (hXpos : 0 < X) (hm : k - m ≤ Nat.log 2 X) : p / 2 ^ m < X := by
  calc
    p / 2 ^ m < 2 ^ (k - m) := highBits_lt_two_pow_sub hpk
    _ ≤ 2 ^ Nat.log 2 X := Nat.pow_le_pow_right Nat.two_pos hm
    _ ≤ X := Nat.pow_log_le_self 2 hXpos.ne'

/-- Joint non-vacuity witness for `coppersmithDim5_recovers_pHat`: the 20-bit odd semiprime
`N = 827 * 953` with `m = 8` known low bits and `X = 3` satisfies all hypotheses simultaneously. -/
theorem nonvacuity_coppersmithDim5 :
    ∃ p q m X : ℕ,
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd (p * q) ∧
      bitLength p = bitLength q ∧ 0 < X ∧
      (X : ℝ) ≤ ((p * q : ℕ) : ℝ) ^ (1 / 5 : ℝ) / 4 ∧
      p / 2 ^ m ≤ X := by
  have hp10 : bitLength 827 = 10 :=
    (bitLength_eq_iff (by norm_num) (by norm_num)).2 (by norm_num)
  have hq10 : bitLength 953 = 10 :=
    (bitLength_eq_iff (by norm_num) (by norm_num)).2 (by norm_num)
  refine ⟨827, 953, 8, 3, by norm_num, by norm_num, by norm_num, ⟨394065, by norm_num⟩,
    hp10.trans hq10.symm, by norm_num, ?_, by norm_num⟩
  exact le_rpow_one_fifth_div_four_iff.2 (by norm_num)

end Papers.arxiv_2406_20071
