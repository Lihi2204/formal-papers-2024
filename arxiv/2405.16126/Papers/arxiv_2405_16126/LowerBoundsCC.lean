module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.DFOModel
public import Papers.arxiv_2405_16126.OptimalityCriteria

import Mathlib.Algebra.Order.Chebyshev

/-!
# Bidiagonal Lower-Bound Core and DFO Model Re-exports

Formalization of the bidiagonal bilinear operators and core duality-gap lower bound (Han–Xie–Zhang
2024 Proposition 3.31, used across Propositions `\label{prop:lowerccrounds}`–
`\label{prop:lowerccrounds3}`) used to prove the convex-concave and strongly-convex-strongly-concave
lower bounds in `Papers.arxiv_2405_16126.LowerBoundsCCRounds`,
`Papers.arxiv_2405_16126.LowerBoundsCCComm`,
`Papers.arxiv_2405_16126.LowerBoundsSCSCRounds`, and
`Papers.arxiv_2405_16126.LowerBoundsSCSCComm`.

The coordinate space `Vec`, coordinate zero-chain subspaces `inZeroChain` / `zeroChainSubspace`,
first standard basis vector `stdBasis0`, Definition 1 deterministic oracle
classes `DFOMemory` and `DFOTrace`, and uniform-batch randomized DFO expectations `BatchDFOOutcome`
and `batchDFOExp` are imported and publicly re-exported from `Papers.arxiv_2405_16126.DFOModel`;
`dualityGap` is imported from `Papers.arxiv_2405_16126.OptimalityCriteria`.

## Main declarations

- `Papers.arxiv_2405_16126.lowerBidiagMul`, `Papers.arxiv_2405_16126.upperBidiagMul`:
  bidiagonal operators $B = A^\top$ and $B^\top = A$, with adjointness and norm bounds.
- `Papers.arxiv_2405_16126.lowerBidiag_dualityGap_ge`: exact Cauchy–Schwarz duality-gap lower
  bound $\mathrm{Gap}(x, y) \ge c R_x R_y / \sqrt{d (k + 1)}$ for every $(x, y) \in
  (\overline{B}(0, R_x) \cap \mathcal{F}_k) \times (\overline{B}(0, R_y) \cap \mathcal{F}_k)$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.16126`):
- Appendix E (`\label{appx:lowercc}`, lines 1476–1665).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Note 4) for the upper- vs.
lower-bidiagonal orientation of $A$ with $e_1^\top x$ in `\label{def:fcc}`–`\label{def:fcc3}`.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Lower-Bidiagonal Operators and Core Duality-Gap Bound -/

section BidiagonalCore

/-- Lower-bidiagonal matrix-vector product $(B y)_0 = y_0$ and $(B y)_j = y_j - y_{j-1}$ for
$j \ge 1$ (this is $A^\top y$ for $A$ in `\label{eq:matrixA}`). -/
def lowerBidiagMul {d : ℕ} (y : Vec d) : Vec d :=
  WithLp.toLp 2 fun j : Fin d ↦
    if h : j.val = 0 then y.ofLp j else y.ofLp j - y.ofLp ⟨j.val - 1, by omega⟩

/-- Coordinate evaluation of `lowerBidiagMul`. -/
@[simp, grind =]
theorem lowerBidiagMul_apply {d : ℕ} (y : Vec d) (j : Fin d) :
    (lowerBidiagMul y).ofLp j =
      if j.val = 0 then y.ofLp j else y.ofLp j - y.ofLp ⟨j.val - 1, by omega⟩ := rfl

/-- Upper-bidiagonal (transpose) matrix-vector product $(B^\top x)_j = x_j - x_{j+1}$ for
$j + 1 < d$ and $(B^\top x)_{d-1} = x_{d-1}$ (this is $A x$ for $A$ in `\label{eq:matrixA}`). -/
def upperBidiagMul {d : ℕ} (x : Vec d) : Vec d :=
  WithLp.toLp 2 fun j : Fin d ↦
    if h : j.val + 1 < d then x.ofLp j - x.ofLp ⟨j.val + 1, h⟩ else x.ofLp j

/-- Coordinate evaluation of `upperBidiagMul`. -/
@[simp, grind =]
theorem upperBidiagMul_apply {d : ℕ} (x : Vec d) (j : Fin d) :
    (upperBidiagMul x).ofLp j =
      if h : j.val + 1 < d then x.ofLp j - x.ofLp ⟨j.val + 1, h⟩ else x.ofLp j := rfl

/-- Adjoint identity $\langle x, B y \rangle = \langle B^\top x, y \rangle$. -/
theorem inner_lowerBidiagMul {d : ℕ} (x y : Vec d) :
    inner ℝ x (lowerBidiagMul y) = inner ℝ (upperBidiagMul x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    lowerBidiagMul, upperBidiagMul]
  have h1 : ∑ j : Fin d, (if h : j.val = 0 then y.ofLp j else
        y.ofLp j - y.ofLp ⟨j.val - 1, by omega⟩) * x.ofLp j =
      (∑ j : Fin d, y.ofLp j * x.ofLp j) -
      ∑ j : Fin d, if h : 0 < j.val then y.ofLp ⟨j.val - 1, by omega⟩ * x.ofLp j else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val = 0
    · simp [hj]
    · have hpos : 0 < j.val := by omega
      simp [hj, hpos]; ring
  have h2 : ∑ j : Fin d, y.ofLp j * (if h : j.val + 1 < d then
        x.ofLp j - x.ofLp ⟨j.val + 1, h⟩ else x.ofLp j) =
      (∑ j : Fin d, y.ofLp j * x.ofLp j) -
      ∑ j : Fin d, if h : j.val + 1 < d then y.ofLp j * x.ofLp ⟨j.val + 1, h⟩ else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.val + 1 < d
    · simp [hj]; ring
    · simp [hj]
  rw [h1, h2]
  congr 1
  cases d with
  | zero => simp
  | succ d' =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hzeroL : (if h : 0 < (0 : Fin (d' + 1)).val then
        y.ofLp ⟨(0 : Fin (d' + 1)).val - 1, by omega⟩ * x.ofLp 0 else 0) = 0 := by simp
    have hlastR : (if h : (Fin.last d').val + 1 < d' + 1 then
        y.ofLp (Fin.last d') * x.ofLp ⟨(Fin.last d').val + 1, h⟩ else 0) = 0 := by simp
    rw [hzeroL, zero_add, hlastR, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : 0 < (k.succ).val := Nat.succ_pos k.val
    have hlt : (k.castSucc).val + 1 < d' + 1 := Nat.succ_lt_succ k.isLt
    have hpred : (⟨(k.succ).val - 1, by omega⟩ : Fin (d' + 1)) = k.castSucc :=
      Fin.ext (by simp)
    have hsucc : (⟨(k.castSucc).val + 1, hlt⟩ : Fin (d' + 1)) = k.succ :=
      Fin.ext (by simp)
    simp only [hpos, ↓reduceDIte, hlt, hpred, hsucc]

/-- Operator norm bound $\|B y\| \le 2 \|y\|$ (via $\|B y\|^2 \le 4 \|y\|^2$). -/
theorem norm_lowerBidiagMul_le {d : ℕ} (y : Vec d) :
    ‖lowerBidiagMul y‖ ≤ 2 * ‖y‖ := by
  have hsq : ‖lowerBidiagMul y‖ ^ 2 ≤ (2 * ‖y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, lowerBidiagMul]
    have hterm : ∀ j : Fin d,
        (if h : j.val = 0 then y.ofLp j else y.ofLp j - y.ofLp ⟨j.val - 1, by omega⟩) ^ 2 ≤
        2 * (y.ofLp j) ^ 2 +
        2 * (if h : 0 < j.val then (y.ofLp ⟨j.val - 1, by omega⟩) ^ 2 else 0) := by
      intro j
      by_cases hj : j.val = 0
      · have h1 : (if h : j.val = 0 then y.ofLp j else y.ofLp j - y.ofLp ⟨j.val - 1, by omega⟩) =
            y.ofLp j := by simp [hj]
        have h2 : (if h : 0 < j.val then (y.ofLp ⟨j.val - 1, by omega⟩) ^ 2 else 0) = 0 := by
          simp [hj]
        rw [h1, h2]
        nlinarith [sq_nonneg (y.ofLp j)]
      · have hpos : 0 < j.val := by omega
        have h1 : (if h : j.val = 0 then y.ofLp j else y.ofLp j - y.ofLp ⟨j.val - 1, by omega⟩) =
            y.ofLp j - y.ofLp ⟨j.val - 1, by omega⟩ := by simp [hj]
        have h2 : (if h : 0 < j.val then (y.ofLp ⟨j.val - 1, by omega⟩) ^ 2 else 0) =
            (y.ofLp ⟨j.val - 1, by omega⟩) ^ 2 := by simp [hpos]
        rw [h1, h2]
        nlinarith [sq_nonneg (y.ofLp j + y.ofLp ⟨j.val - 1, by omega⟩)]
    have hsum1 : ∑ j : Fin d,
        (if h : 0 < j.val then (y.ofLp ⟨j.val - 1, by omega⟩) ^ 2 else 0) ≤
        ∑ j : Fin d, (y.ofLp j) ^ 2 := by
      cases d with
      | zero => simp
      | succ d' =>
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have hzero : (if h : 0 < (0 : Fin (d' + 1)).val then
            (y.ofLp ⟨(0 : Fin (d' + 1)).val - 1, by omega⟩) ^ 2 else 0) = 0 := by simp
        rw [hzero, zero_add]
        have hcong : ∑ k : Fin d', (if h : 0 < (k.succ).val then
            (y.ofLp ⟨(k.succ).val - 1, by omega⟩) ^ 2 else 0) =
            ∑ k : Fin d', (y.ofLp k.castSucc) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hpos : 0 < (k.succ).val := Nat.succ_pos k.val
          have hpred : (⟨(k.succ).val - 1, by omega⟩ : Fin (d' + 1)) = k.castSucc :=
            Fin.ext (by simp)
          simp only [hpos, ↓reduceDIte, hpred]
        rw [hcong]
        linarith [sq_nonneg (y.ofLp (Fin.last d'))]
    have hle := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    linarith
  nlinarith [norm_nonneg (lowerBidiagMul y), norm_nonneg y]

/-- Operator norm bound $\|B^\top x\| \le 2 \|x\|$. -/
theorem norm_upperBidiagMul_le {d : ℕ} (x : Vec d) :
    ‖upperBidiagMul x‖ ≤ 2 * ‖x‖ := by
  have hsq : ‖upperBidiagMul x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, upperBidiagMul]
    have hterm : ∀ j : Fin d,
        (if h : j.val + 1 < d then x.ofLp j - x.ofLp ⟨j.val + 1, h⟩ else x.ofLp j) ^ 2 ≤
        2 * (x.ofLp j) ^ 2 +
        2 * (if h : j.val + 1 < d then (x.ofLp ⟨j.val + 1, h⟩) ^ 2 else 0) := by
      intro j
      by_cases hj : j.val + 1 < d
      · simp only [hj, ↓reduceDIte]
        nlinarith [sq_nonneg (x.ofLp j + x.ofLp ⟨j.val + 1, hj⟩)]
      · simp only [hj, ↓reduceDIte, mul_zero, add_zero]
        nlinarith [sq_nonneg (x.ofLp j)]
    have hsum1 : ∑ j : Fin d,
        (if h : j.val + 1 < d then (x.ofLp ⟨j.val + 1, h⟩) ^ 2 else 0) ≤
        ∑ j : Fin d, (x.ofLp j) ^ 2 := by
      cases d with
      | zero => simp
      | succ d' =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        have hlast : (if h : (Fin.last d').val + 1 < d' + 1 then
            (x.ofLp ⟨(Fin.last d').val + 1, h⟩) ^ 2 else 0) = 0 := by simp
        rw [hlast, add_zero]
        have hcong : ∑ k : Fin d', (if h : (k.castSucc).val + 1 < d' + 1 then
            (x.ofLp ⟨(k.castSucc).val + 1, h⟩) ^ 2 else 0) =
            ∑ k : Fin d', (x.ofLp k.succ) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hlt : (k.castSucc).val + 1 < d' + 1 := Nat.succ_lt_succ k.isLt
          have hsucc : (⟨(k.castSucc).val + 1, hlt⟩ : Fin (d' + 1)) = k.succ :=
            Fin.ext (by simp)
          simp only [hlt, ↓reduceDIte, hsucc]
        rw [hcong]
        linarith [sq_nonneg (x.ofLp 0)]
    have hle := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hle
    linarith
  nlinarith [norm_nonneg (upperBidiagMul x), norm_nonneg x]

/-- **Core Duality-Gap Lower Bound** (Han–Xie–Zhang 2024 Prop. 3.31, used in Propositions 2, 3,
and 4 of `\label{appx:lowercc}`):
for the bilinear objective
$$f(x, y) = c \langle x, B y \rangle - \frac{c R_y}{\sqrt{d}} \langle e_0, x \rangle$$
on closed balls $X = \overline{B}(0, R_x)$ and $Y = \overline{B}(0, R_y)$ with $c > 0$,
$R_x, R_y > 0$, $d \ge 2$, and $0 \le k \le d - 1$:
for every $(x, y) \in (X \cap \mathcal{F}_k) \times (Y \cap \mathcal{F}_k)$,
$$\mathrm{Gap}_{X, Y}(f; x, y) \ge \frac{c R_x R_y}{\sqrt{d (k + 1)}}.$$ -/
theorem lowerBidiag_dualityGap_ge {d k : ℕ} (hd : 0 < d) (hk : k < d)
    {c Rx Ry : ℝ} (hc : 0 < c) (hRx : 0 < Rx) (hRy : 0 < Ry)
    {x y : Vec d} (hx_ball : ‖x‖ ≤ Rx) (_hy_ball : ‖y‖ ≤ Ry)
    (hy_chain : inZeroChain k y) :
    let f : SaddleSpace (Vec d) (Vec d) → ℝ := fun z ↦
      c * inner ℝ z.fst (lowerBidiagMul z.snd) -
      (c * Ry / Real.sqrt d) * inner ℝ (stdBasis0 d) z.fst
    let Xset : Set (Vec d) := {u | ‖u‖ ≤ Rx}
    let Yset : Set (Vec d) := {v | ‖v‖ ≤ Ry}
    c * Rx * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) ≤ dualityGap Xset Yset f (mkZ x y) := by
  intro f Xset Yset
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdR
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let yStar : Vec d := WithLp.toLp 2 fun _ : Fin d ↦ Ry / Real.sqrt d
  have hyStar_mem : yStar ∈ Yset := by
    change ‖yStar‖ ≤ Ry
    have hsq : ‖yStar‖ ^ 2 = Ry ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [yStar, Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hdR.le]
      field_simp [hdR.ne']
    nlinarith [norm_nonneg yStar]
  have hf_yStar : f (mkZ x yStar) = 0 := by
    have hBy : lowerBidiagMul yStar = (Ry / Real.sqrt d) • stdBasis0 d := by
      apply WithLp.ofLp_injective 2
      ext j
      change (if h : j.val = 0 then Ry / Real.sqrt d else
        Ry / Real.sqrt d - Ry / Real.sqrt d) =
        (Ry / Real.sqrt d) * (if j.val = 0 then (1 : ℝ) else 0)
      by_cases hj : j.val = 0
      · simp [hj]
      · simp [hj]
    simp only [f, mkZ_fst, mkZ_snd, hBy, inner_smul_right, real_inner_comm (stdBasis0 d) x]
    ring
  let g : Vec d := c • lowerBidiagMul y - (c * Ry / Real.sqrt d) • stdBasis0 d
  have hf_eq_inner : ∀ x' : Vec d, f (mkZ x' y) = inner ℝ x' g := by
    intro x'
    simp only [f, g, mkZ_fst, mkZ_snd, inner_sub_right, inner_smul_right,
      real_inner_comm (stdBasis0 d) x']
  have hsum_g : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k), g.ofLp j =
      -(c * Ry / Real.sqrt d) := by
    have hcoord : ∀ j : Fin d,
        g.ofLp j = c * (if h : j.val = 0 then y.ofLp j else
            y.ofLp j - y.ofLp ⟨j.val - 1, by omega⟩) -
          (c * Ry / Real.sqrt d) * (if j.val = 0 then (1 : ℝ) else 0) := fun _ ↦ rfl
    have htele : ∀ m : ℕ, (hm : m < d) →
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ m), g.ofLp j =
          c * y.ofLp ⟨m, hm⟩ - c * Ry / Real.sqrt d := by
      intro m
      induction m with
      | zero =>
        intro h0
        have hfilt : Finset.univ.filter (fun j : Fin d ↦ j.val ≤ 0) = {⟨0, h0⟩} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ by rw [h]⟩
        rw [hfilt, Finset.sum_singleton, hcoord]
        simp
      | succ m ih =>
        intro hm1
        have hfilt : Finset.univ.filter (fun j : Fin d ↦ j.val ≤ m + 1) =
            insert ⟨m + 1, hm1⟩ (Finset.univ.filter (fun j : Fin d ↦ j.val ≤ m)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            by_cases heq : j.val = m + 1
            · left; exact Fin.ext heq
            · right; omega
          · rintro (rfl | hj)
            · exact le_rfl
            · omega
        have hnotmem : (⟨m + 1, hm1⟩ : Fin d) ∉
            Finset.univ.filter (fun j : Fin d ↦ j.val ≤ m) := by simp
        rw [hfilt, Finset.sum_insert hnotmem, ih (by omega), hcoord]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, ↓reduceIte,
          mul_zero, sub_zero, Nat.add_sub_cancel]
        ring
    rw [htele k hk, hy_chain ⟨k, hk⟩ le_rfl, mul_zero, zero_sub]
  have hcard_k1 : (Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k)).card = k + 1 := by
    let e : Fin (k + 1) ≃ {j : Fin d // j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k)} :=
      { toFun := fun i ↦ ⟨⟨i.val, by omega⟩, by simp; omega⟩
        invFun := fun j ↦ ⟨j.val.val, by
          have := (Finset.mem_filter.mp j.2).2; omega⟩
        left_inv := fun i ↦ Fin.ext rfl
        right_inv := fun j ↦ Subtype.ext (Fin.ext rfl) }
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]
  have hnorm_g : c * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) ≤ ‖g‖ := by
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k)) (f := fun j : Fin d ↦ g.ofLp j)
    rw [hsum_g, hcard_k1, Nat.cast_add, Nat.cast_one] at hcs
    have hsub_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.val ≤ k), (g.ofLp j) ^ 2 ≤
        ‖g‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hsq : (c * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1))) ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      have h1 : (-(c * Ry / Real.sqrt d)) ^ 2 = (c * Ry) ^ 2 / (d : ℝ) := by
        rw [neg_sq, div_pow, Real.sq_sqrt hdR.le]
      rw [h1] at hcs
      have h2 : (c * Ry) ^ 2 / (d : ℝ) ≤ ((k : ℝ) + 1) * ‖g‖ ^ 2 :=
        le_trans hcs (mul_le_mul_of_nonneg_left hsub_sum hk1_pos.le)
      rw [div_le_iff₀ (by positivity)]
      have h3 := (div_le_iff₀ hdR).mp h2
      linarith
    have hpos_lhs : 0 ≤ c * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) := by positivity
    nlinarith [norm_nonneg g]
  have hg_pos : 0 < ‖g‖ := lt_of_lt_of_le (by positivity) hnorm_g
  let xStar : Vec d := (-(Rx / ‖g‖)) • g
  have hxStar_mem : xStar ∈ Xset := by
    change ‖xStar‖ ≤ Rx
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hRx hg_pos),
      div_mul_cancel₀ _ hg_pos.ne']
  have hf_xStar : f (mkZ xStar y) = -Rx * ‖g‖ := by
    rw [hf_eq_inner, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [hg_pos.ne']
  have hYbdd : BddAbove ((fun y' ↦ f (mkZ x y')) '' Yset) := by
    refine ⟨c * Rx * (2 * Ry) + (c * Ry / Real.sqrt d) * ‖x‖, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    change c * inner ℝ x (lowerBidiagMul y') -
      (c * Ry / Real.sqrt d) * inner ℝ (stdBasis0 d) x ≤ _
    have h1 : inner ℝ x (lowerBidiagMul y') ≤ ‖x‖ * ‖lowerBidiagMul y'‖ :=
      le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
    have h2 : ‖lowerBidiagMul y'‖ ≤ 2 * Ry :=
      le_trans (norm_lowerBidiagMul_le y') (mul_le_mul_of_nonneg_left hy' (by norm_num))
    have h3 : -inner ℝ (stdBasis0 d) x ≤ ‖stdBasis0 d‖ * ‖x‖ :=
      le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
    have h4 : ‖stdBasis0 d‖ = 1 := by
      have hsq : ‖stdBasis0 d‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, stdBasis0_apply]
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          simp [hj0]
        · intro h; exact absurd (Finset.mem_univ _) h
      nlinarith [norm_nonneg (stdBasis0 d)]
    rw [h4, one_mul] at h3
    have h5 : ‖x‖ * ‖lowerBidiagMul y'‖ ≤ Rx * (2 * Ry) :=
      mul_le_mul hx_ball h2 (norm_nonneg _) hRx.le
    have h6 : 0 ≤ c * Ry / Real.sqrt d := by positivity
    nlinarith
  have hXbdd : BddBelow ((fun x' ↦ f (mkZ x' y)) '' Xset) := by
    refine ⟨-Rx * ‖g‖, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    dsimp only
    rw [hf_eq_inner]
    have hcs : -inner ℝ x' g ≤ ‖x'‖ * ‖g‖ :=
      le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
    have hle : ‖x'‖ * ‖g‖ ≤ Rx * ‖g‖ := mul_le_mul_of_nonneg_right hx' (norm_nonneg _)
    linarith
  rw [dualityGap_def, mkZ_fst, mkZ_snd]
  have hsup : 0 ≤ sSup ((fun y' ↦ f (mkZ x y')) '' Yset) := by
    rw [← hf_yStar]
    exact le_csSup hYbdd ⟨yStar, hyStar_mem, rfl⟩
  have hinf : sInf ((fun x' ↦ f (mkZ x' y)) '' Xset) ≤ -Rx * ‖g‖ := by
    rw [← hf_xStar]
    exact csInf_le hXbdd ⟨xStar, hxStar_mem, rfl⟩
  have hprod : c * Rx * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) ≤ Rx * ‖g‖ := by
    have hmul := mul_le_mul_of_nonneg_left hnorm_g hRx.le
    have heq : Rx * (c * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1))) =
        c * Rx * Ry / Real.sqrt ((d : ℝ) * ((k : ℝ) + 1)) := by ring
    linarith
  linarith

end BidiagonalCore

end Papers.arxiv_2405_16126
