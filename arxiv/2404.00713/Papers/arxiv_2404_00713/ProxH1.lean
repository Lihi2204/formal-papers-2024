module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqing Jia, Ashley Prater-Bennette, Lixin
   Shen, "Computing Proximity Operators of Scale and Signed Permutation Invariant Functions",
   arXiv:2404.00713v1, https://arxiv.org/abs/2404.00713. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_00713/README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Papers.arxiv_2404_00713.ProxH1Dim2.Sphere
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Proximity Operator of $h_1$ in Arbitrary Dimension

This module formalizes Section 4.3 of *Computing Proximity Operators of Scale and Signed
Permutation Invariant Functions* (`arXiv:2404.00713v1`) under standard Lean axioms:

1. **Zero-tail vanishing and dimension reduction**: repaired zero-tail theorem requiring
$\mathbf{x} \ne \mathbf{0}$, prefix/zero-padding maps
   `trimPrefixH1` and `padTailH1`, positive-coordinate counter `posCoordCountH1`, and exact
   reduction of both `wrdG` minimizers and `proxOp (hpEReal 1) (1 / ρ) x`.
2. **Convex-ball relaxation**: equivalence between nonzero
   minimizers of the concave quadratic $\frac{1}{2}\mathbf{w}^\top \mathbf{A}_{\rho,\mathbf{x}}
   \mathbf{w} + \mathbf{e}^\top \mathbf{w}$ over $\mathbb{B}^n_\downarrow(\mathbf{0}, 1)$ and
   minimizers over $\mathbb{S}^{n-1}_+$ when $x_n > 0$, together with membership of
   $\langle \mathbf{x}, \mathbf{w}^\star \rangle \mathbf{w}^\star$ in
   $\mathrm{prox}_{\frac{1}{\rho}h_1}(\mathbf{x})$.
3. **Projected gradient convergence via Kurdyka–Łojasiewicz descent**: semialgebraicity of
   $\mathbb{B}^n_\downarrow(\mathbf{0}, 1)$ and of the extended-real ball objective
   `h1BallERealObj`, identification of `metricProj` with `moreauYosidaResolvent` of the
   characteristic indicator, verification of the KL descent conditions, and finite-length global
   convergence of `\eqref{eq:iterate-w}`.
4. **Algorithm 2**: both the exact optimization formulation `algProxH1Exact`
   (unconditionally in `proxOp`) and the projected-gradient limit formulation `algProxH1` (in
   `proxOp` whenever the projected-gradient limit is globally optimal on the reduced ball).

## Main declarations

- `Papers.arxiv_2404_00713.trimPrefixH1`, `Papers.arxiv_2404_00713.padTailH1`,
  `Papers.arxiv_2404_00713.posCoordCountH1`,
  `Papers.arxiv_2404_00713.wStar_tail_eq_zero_of_tail_zero`,
  `Papers.arxiv_2404_00713.isMinOn_wrdG_h1_iff_padTailH1`,
  `Papers.arxiv_2404_00713.mem_proxOp_h1_iff_padTailH1`.
- `Papers.arxiv_2404_00713.eq_zero_or_isMinOn_sphere_of_isMinOn_ball`,
  `Papers.arxiv_2404_00713.inner_smul_mem_proxOp_h1_of_isMinOn_ball`,
  `Papers.arxiv_2404_00713.exists_isMinOn_sphereQuadObj_A1_ball`.
- `Papers.arxiv_2404_00713.projGradStepH1`, `Papers.arxiv_2404_00713.projGradSeqH1`,
  `Papers.arxiv_2404_00713.h1BallERealObj`,
  `Papers.arxiv_2404_00713.isSemialgebraic_unitBallMonotone`,
  `Papers.arxiv_2404_00713.isSubdiffKLFun_h1BallERealObj`,
  `Papers.arxiv_2404_00713.projGradSeqH1_converges`.
- `Papers.arxiv_2404_00713.algProxH1Exact`,
  `Papers.arxiv_2404_00713.algProxH1Exact_mem_proxOp`,
  `Papers.arxiv_2404_00713.algProxH1`, `Papers.arxiv_2404_00713.algProxH1_mem_proxOp`.

## Source correspondence

Corresponds to Section 4.3 (`\label{thm:h1:n>2-xn=0}`,
`\eqref{eqn:proxrewrite-convex}`, `\eqref{eq:iterate-w}`, lines 1425–1530)
of `MP_Main.tex`.

## Formalization Notes

- In `\label{thm:h1:n>2-xn=0}` (`arXiv:2404.00713v1`, lines 1433–1440), the hypothesis
  $\mathbf{x} \ne \mathbf{0}$ is omitted: for $\mathbf{x} = \mathbf{0} \in \mathbb{R}^2_\downarrow$,
  the last entry is zero while $\mathbf{e}_2 \in \mathbb{S}^1_+$ minimizes $G$ with nonzero last
  coordinate (see `Papers.arxiv_2404_00713.erratum_h1_zero_tail`). The theorem
  `wStar_tail_eq_zero_of_tail_zero` includes the needed hypothesis `hx0 : x ≠ 0`.
- In Step 7 of `\label{alg:prox_h1}` (`arXiv:2404.00713v1`, line 1523), proximal membership need
  not hold when the projected-gradient limit is only a non-optimal critical point (see
  `witness_projGrad_zero_trapped`); `algProxH1_mem_proxOp` makes global optimality on
  $\mathbb{B}^m_\downarrow(\mathbf{0}, 1)$ explicit alongside unconditional
  `algProxH1Exact_mem_proxOp` (see `README.md#formalization-notes`).
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2404_00713

/-! ### 1. Zero-tail vanishing and dimension reduction -/

section ZeroTailReduction

variable {n : ℕ}

/-- Prefix truncation of `x : EuclideanSpace ℝ (Fin n)` to dimension `m`. -/
def trimPrefixH1 (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i : Fin m ↦ if h : i.val < n then x ⟨i.val, h⟩ else 0)

/-- Definitional unfolding of `trimPrefixH1`. -/
lemma trimPrefixH1_def (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    trimPrefixH1 m x = WithLp.toLp 2 (fun i : Fin m ↦ if h : i.val < n then x ⟨i.val, h⟩ else 0) :=
  rfl

/-- Coordinate evaluation of `trimPrefixH1` when `i.val < n`. -/
@[simp, grind =] lemma trimPrefixH1_apply_lt {m : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {i : Fin m} (hi : i.val < n) : trimPrefixH1 m x i = x ⟨i.val, hi⟩ := by
  simp [trimPrefixH1_def, hi]

lemma trimPrefixH1_mem_monotoneCone {m : ℕ} (hm : m ≤ n) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) : trimPrefixH1 m x ∈ monotoneCone m :=
  ⟨fun i ↦ by rw [trimPrefixH1_apply_lt x (i.isLt.trans_le hm)]; exact hx.1 _,
   fun i j hij ↦ by
     rw [trimPrefixH1_apply_lt x (i.isLt.trans_le hm), trimPrefixH1_apply_lt x (j.isLt.trans_le hm)]
     exact hx.2 ⟨i.val, i.isLt.trans_le hm⟩ ⟨j.val, j.isLt.trans_le hm⟩ hij⟩

/-- Zero-padding of `w : EuclideanSpace ℝ (Fin m)` to dimension `n`. -/
def padTailH1 (n : ℕ) {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if h : i.val < m then w ⟨i.val, h⟩ else 0)

/-- Definitional unfolding of `padTailH1`. -/
lemma padTailH1_def (n : ℕ) {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) :
    padTailH1 n w = WithLp.toLp 2 (fun i : Fin n ↦ if h : i.val < m then w ⟨i.val, h⟩ else 0) :=
  rfl

/-- Coordinate evaluation of `padTailH1` in the leading prefix `i.val < m`. -/
@[simp, grind =] lemma padTailH1_apply_lt {m : ℕ} (w : EuclideanSpace ℝ (Fin m))
    {i : Fin n} (hi : i.val < m) : padTailH1 n w i = w ⟨i.val, hi⟩ := by
  simp [padTailH1_def, hi]

/-- Coordinate evaluation of `padTailH1` in the zero tail `m ≤ i.val`. -/
@[simp, grind =] lemma padTailH1_apply_ge {m : ℕ} (w : EuclideanSpace ℝ (Fin m))
    {i : Fin n} (hi : m ≤ i.val) : padTailH1 n w i = 0 := by
  simp [padTailH1_def, not_lt.mpr hi]

lemma padTailH1_trimPrefixH1_eq_self {m : ℕ} (hm : m ≤ n) {w : EuclideanSpace ℝ (Fin n)}
    (hzero : ∀ i : Fin n, m ≤ i.val → w i = 0) : padTailH1 n (trimPrefixH1 m w) = w := by
  ext i
  by_cases hi : i.val < m
  · simp [hi, hi.trans_le hm]
  · rw [padTailH1_apply_ge _ (not_lt.mp hi), hzero i (not_lt.mp hi)]

lemma trimPrefixH1_padTailH1 {m : ℕ} (hm : m ≤ n) (w : EuclideanSpace ℝ (Fin m)) :
    trimPrefixH1 m (padTailH1 n w) = w := by
  ext i
  rw [trimPrefixH1_apply_lt (padTailH1 n w) (i.isLt.trans_le hm)]
  exact padTailH1_apply_lt w (i := ⟨i.val, i.isLt.trans_le hm⟩) i.isLt

private lemma sum_eq_sum_prefixH1 {m : ℕ} (hm : m ≤ n) (g : Fin n → ℝ)
    (h0 : ∀ i : Fin n, m ≤ i.val → g i = 0) :
    ∑ i : Fin n, g i = ∑ j : Fin m, g ⟨j.val, j.isLt.trans_le hm⟩ := by
  let f : Fin m → Fin n := fun j ↦ ⟨j.val, j.isLt.trans_le hm⟩
  have hfinj : Function.Injective f := fun _ _ h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun i _ hi ↦
      h0 i (by by_contra hlt; exact hi (Finset.mem_image.mpr ⟨⟨i.val, not_le.mp hlt⟩,
        Finset.mem_univ _, rfl⟩)),
    Finset.sum_image (fun a _ b _ h ↦ hfinj h)]

private lemma norm_padTailH1 {m : ℕ} (hm : m ≤ n) (w : EuclideanSpace ℝ (Fin m)) :
    ‖padTailH1 n w‖ = ‖w‖ := by
  have hsq : ‖padTailH1 n w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      sum_eq_sum_prefixH1 hm (fun i ↦ padTailH1 n w i ^ 2) fun i hi ↦ by
        rw [padTailH1_apply_ge w hi, zero_pow two_ne_zero]]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [padTailH1_apply_lt w (i := ⟨j.val, j.isLt.trans_le hm⟩) j.isLt]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg w), hsq]

private lemma l1Norm_padTailH1 {m : ℕ} (hm : m ≤ n) (w : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace.l1Norm (padTailH1 n w) = EuclideanSpace.l1Norm w := by
  rw [EuclideanSpace.l1Norm_def, EuclideanSpace.l1Norm_def,
    sum_eq_sum_prefixH1 hm (fun i ↦ |padTailH1 n w i|) fun i hi ↦ by
      rw [padTailH1_apply_ge w hi, abs_zero]]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [padTailH1_apply_lt w (i := ⟨j.val, j.isLt.trans_le hm⟩) j.isLt]

private lemma padTailH1_eq_zero_iff {m : ℕ} (hm : m ≤ n) (w : EuclideanSpace ℝ (Fin m)) :
    padTailH1 n w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨i.val, i.isLt.trans_le hm⟩) h
    rwa [padTailH1_apply_lt w (i := ⟨i.val, i.isLt.trans_le hm⟩) i.isLt] at hi
  · rintro rfl; ext i; by_cases hi : i.val < m <;> [simp [hi];
      exact (padTailH1_apply_ge _ (not_lt.mp hi)).trans rfl]

lemma padTailH1_mem_unitSpherePlus {m : ℕ} (hm : m ≤ n) (w : EuclideanSpace ℝ (Fin m)) :
    padTailH1 n w ∈ unitSpherePlus n ↔ w ∈ unitSpherePlus m := by
  have hnorm_eq := norm_padTailH1 hm w
  refine ⟨fun ⟨hsph, hnn⟩ ↦
    ⟨by rw [mem_unitSphere_iff, ← hnorm_eq]; exact mem_unitSphere_iff.mp hsph,
      fun j ↦ by
        have h := hnn ⟨j.val, j.isLt.trans_le hm⟩
        rwa [padTailH1_apply_lt w (i := ⟨j.val, j.isLt.trans_le hm⟩) j.isLt] at h⟩,
    fun ⟨hsph, hnn⟩ ↦ ⟨by rw [mem_unitSphere_iff, hnorm_eq]; exact mem_unitSphere_iff.mp hsph,
      fun i ↦ by by_cases hi : i.val < m <;> [exact (padTailH1_apply_lt w hi).symm ▸ hnn _;
        exact (padTailH1_apply_ge w (not_lt.mp hi)).symm ▸ le_rfl]⟩⟩

lemma padTailH1_mem_unitBallMonotone {m : ℕ} (hm : m ≤ n) (w : EuclideanSpace ℝ (Fin m)) :
    padTailH1 n w ∈ unitBallMonotone n ↔ w ∈ unitBallMonotone m := by
  have hnorm_eq := norm_padTailH1 hm w
  refine ⟨fun ⟨hball, hnn, hanti⟩ ↦
    ⟨by rw [mem_unitBall_iff, ← hnorm_eq]; exact mem_unitBall_iff.mp hball,
      fun j ↦ by
        have h := hnn ⟨j.val, j.isLt.trans_le hm⟩
        rwa [padTailH1_apply_lt w (i := ⟨j.val, j.isLt.trans_le hm⟩) j.isLt] at h,
      fun i j hij ↦ by
        have h := hanti ⟨i.val, i.isLt.trans_le hm⟩ ⟨j.val, j.isLt.trans_le hm⟩ hij
        rwa [padTailH1_apply_lt w (i := ⟨i.val, i.isLt.trans_le hm⟩) i.isLt,
          padTailH1_apply_lt w (i := ⟨j.val, j.isLt.trans_le hm⟩) j.isLt] at h⟩,
    fun ⟨hball, hnn, hanti⟩ ↦
    ⟨by rw [mem_unitBall_iff, hnorm_eq]; exact mem_unitBall_iff.mp hball,
      fun i ↦ by by_cases hi : i.val < m <;> [exact (padTailH1_apply_lt w hi).symm ▸ hnn _;
        exact (padTailH1_apply_ge w (not_lt.mp hi)).symm ▸ le_rfl],
      fun i j hij ↦ by
        by_cases hj : j.val < m
        · have hi : i.val < m := lt_of_le_of_lt hij hj
          rw [padTailH1_apply_lt w hi, padTailH1_apply_lt w hj]; exact hanti _ _ hij
        · rw [padTailH1_apply_ge w (not_lt.mp hj)]
          by_cases hi : i.val < m <;> [exact (padTailH1_apply_lt w hi).symm ▸ hnn _;
            exact (padTailH1_apply_ge w (not_lt.mp hi)).symm ▸ le_rfl]⟩⟩

lemma inner_padTailH1 {m : ℕ} (hm : m ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) :
    ⟪x, padTailH1 n w⟫_ℝ = ⟪trimPrefixH1 m x, w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  rw [sum_eq_sum_prefixH1 hm (fun i ↦ padTailH1 n w i * x i) fun i hi ↦ by
    rw [padTailH1_apply_ge w hi, zero_mul]]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [padTailH1_apply_lt w (i := ⟨j.val, j.isLt.trans_le hm⟩) j.isLt,
      trimPrefixH1_apply_lt x (j.isLt.trans_le hm)]

lemma wrdG_h1_padTailH1 {m : ℕ} (hm : m ≤ n) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ unitSpherePlus m) :
    wrdG (hpEReal 1) ρ x (padTailH1 n w) = wrdG (hpEReal 1) ρ (trimPrefixH1 m x) w := by
  have hpad := (padTailH1_mem_unitSpherePlus hm w).mpr hw
  rw [wrdG_hpEReal_one_eq_real ρ x hpad, wrdG_hpEReal_one_eq_real ρ (trimPrefixH1 m x) hw,
    inner_padTailH1 hm x w]
  have hsum : ∑ i : Fin n, padTailH1 n w i = ∑ j : Fin m, w j := by
    rw [sum_eq_sum_prefixH1 hm (fun i ↦ padTailH1 n w i) fun i hi ↦ padTailH1_apply_ge w hi]
    exact Finset.sum_congr rfl fun j _ ↦
      padTailH1_apply_lt w (i := ⟨j.val, j.isLt.trans_le hm⟩) j.isLt
  rw [hsum]

/-- Count of strictly positive coordinates of `x : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def posCoordCountH1 (x : EuclideanSpace ℝ (Fin n)) : ℕ := by
  classical exact (Finset.univ.filter (fun i : Fin n ↦ 0 < x i)).card

/-- Definitional unfolding of `posCoordCountH1`. -/
lemma posCoordCountH1_def (x : EuclideanSpace ℝ (Fin n)) :
    posCoordCountH1 x = by classical exact (Finset.univ.filter (fun i : Fin n ↦ 0 < x i)).card :=
  rfl

lemma posCoordCountH1_le (x : EuclideanSpace ℝ (Fin n)) : posCoordCountH1 x ≤ n := by
  classical rw [posCoordCountH1_def]
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin n)) _).trans_eq (Fintype.card_fin n)

lemma lt_posCoordCountH1_iff {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (i : Fin n) : i.val < posCoordCountH1 x ↔ 0 < x i := by
  classical
  let P : Fin n → Prop := fun j ↦ 0 < x j
  let S := Finset.univ.filter P
  have hS_down : ∀ a b : Fin n, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P] at hb ⊢
    exact hb.trans_le (hx.2 a b hab)
  have hS_eq : S = Finset.univ.filter (fun j : Fin n ↦ j.val < S.card) := by
    refine Finset.eq_of_subset_of_card_le
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
        have hle := Finset.card_le_card fun a ha ↦ hS_down a j (Finset.mem_Iic.mp ha) hj
        rw [Fin.card_Iic] at hle; omega⟩) ?_
    have hle : S.card ≤ n := by
      simpa [S] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) P
    have hbij : (Finset.univ.filter fun j : Fin n ↦ j.val < S.card).card =
        (Finset.range S.card).card :=
      Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hmem : i ∈ S ↔ i.val < S.card := by
    nth_rw 1 [hS_eq]; rw [Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
  simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem.symm

lemma posCoordCountH1_pos_of_ne_zero [NeZero n] {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) (hx0 : x ≠ 0) : 0 < posCoordCountH1 x :=
  (lt_posCoordCountH1_iff hx (0 : Fin n)).mpr (head_pos_of_mem_monotoneCone hx hx0)

lemma posCoordCountH1_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n) :
    posCoordCountH1 x = 0 ↔ x = 0 :=
  ⟨fun hm ↦ by
    ext i
    have hnot : ¬ (0 < x i) := fun hp ↦ by have := (lt_posCoordCountH1_iff hx i).mpr hp; omega
    exact le_antisymm (not_lt.mp hnot) (hx.1 i),
   by rintro rfl; classical simp [posCoordCountH1_def]⟩

lemma eq_zero_of_posCoordCountH1_le {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    {i : Fin n} (hi : posCoordCountH1 x ≤ i.val) : x i = 0 :=
  le_antisymm (not_lt.mp fun hp ↦ not_lt_of_ge hi ((lt_posCoordCountH1_iff hx i).mpr hp)) (hx.1 i)

lemma trimPrefixH1_posCoordCountH1_pos {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (i : Fin (posCoordCountH1 x)) : 0 < trimPrefixH1 (posCoordCountH1 x) x i := by
  have hi := i.isLt.trans_le (posCoordCountH1_le x)
  rw [trimPrefixH1_apply_lt x hi]
  exact (lt_posCoordCountH1_iff hx ⟨i.val, hi⟩).mp i.isLt

lemma trimPrefixH1_posCoordCountH1_ne_zero {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hm : 0 < posCoordCountH1 x) : trimPrefixH1 (posCoordCountH1 x) x ≠ 0 := fun h0 ↦
  (trimPrefixH1_posCoordCountH1_pos hx ⟨0, hm⟩).ne' (by rw [h0]; rfl)

/-- Repaired zero-tail theorem: when `x ∈ monotoneCone n` is nonzero and its last `k` entries
vanish, every minimizer `wStar` of `wrdG (hpEReal 1) ρ x` on `unitSpherePlus n` also vanishes on
its last `k` entries. -/
theorem wStar_tail_eq_zero_of_tail_zero [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n) (hx0 : x ≠ 0)
    {k : ℕ} (htail : ∀ i : Fin n, n - k ≤ i.val → x i = 0)
    {wStar : EuclideanSpace ℝ (Fin n)} (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG (hpEReal 1) ρ x) (unitSpherePlus n) wStar) :
    ∀ i : Fin n, n - k ≤ i.val → wStar i = 0 := by
  let m : ℕ := n - k
  have hx0_pos : 0 < x 0 := head_pos_of_mem_monotoneCone hx hx0
  let wHead : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ if i.val < m then wStar i else 0
  let wTail : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ if m ≤ i.val then wStar i else 0
  have hwStar_split : wStar = wHead + wTail := by
    ext i; simp only [PiLp.add_apply, wHead, wTail]
    by_cases hi : i.val < m <;> simp [hi, not_le]
  have horth : ⟪wHead, wTail⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    change wTail i * wHead i = 0; simp only [wHead, wTail]
    split_ifs <;> first | omega | ring
  have hnorm_split : ‖wHead‖ ^ 2 + ‖wTail‖ ^ 2 = 1 := by
    have h1 := mem_unitSphere_iff.mp hwStar.1
    rw [← sq_eq_sq₀ (norm_nonneg wStar) zero_le_one, one_pow, hwStar_split,
      norm_add_sq_real, horth, mul_zero, add_zero] at h1
    exact h1
  have hinner_eq : ⟪x, wStar⟫_ℝ = ⟪x, wHead⟫_ℝ := by
    rw [hwStar_split, inner_add_right]
    have hxt : ⟪x, wTail⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      change wTail i * x i = 0; simp only [wTail]
      split_ifs with hi <;> [rw [htail i hi, mul_zero]; ring]
    rw [hxt, add_zero]
  have hsum_eq : ∑ i : Fin n, wStar i = (∑ i : Fin n, wHead i) + ∑ i : Fin n, wTail i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hwStar_split
  have he0_mem : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ unitSpherePlus n :=
    ⟨by rw [mem_unitSphere_iff]; simp,
     fun i ↦ by by_cases hi : i = 0 <;> simp [PiLp.single_apply, hi]⟩
  have hG_lt_one : -(ρ / 2) * ⟪x, wStar⟫_ℝ ^ 2 + ∑ i : Fin n, wStar i < 1 := by
    have hsum1 : (∑ i : Fin n, (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) i) = 1 := by
      rw [Finset.sum_eq_single 0] <;> simp +contextual
    have h0 := hmin he0_mem
    change wrdG (hpEReal 1) ρ x wStar ≤ wrdG (hpEReal 1) ρ x (EuclideanSpace.single 0 1) at h0
    rw [wrdG_hpEReal_one_eq_real ρ x hwStar, wrdG_hpEReal_one_eq_real ρ x he0_mem,
      EReal.coe_le_coe_iff, EuclideanSpace.inner_single_right] at h0
    simp only [starRingEnd_apply, star_trivial, one_mul, hsum1] at h0
    nlinarith [sq_pos_of_pos hx0_pos]
  let t : ℝ := ‖wHead‖
  have ht_nonneg : 0 ≤ t := norm_nonneg wHead
  have ht_le : t ≤ 1 := by nlinarith [sq_nonneg ‖wTail‖]
  rcases eq_or_lt_of_le ht_nonneg with ht0 | ht_pos
  · exfalso
    have hinner0 : ⟪x, wStar⟫_ℝ = 0 := by rw [hinner_eq, norm_eq_zero.mp ht0.symm, inner_zero_right]
    have hsum_ge : 1 ≤ ∑ i : Fin n, wStar i := by
      rw [← inner_onesVec_left, inner_onesVec_eq_l1Norm hwStar.2]
      exact EuclideanSpace.one_le_l1Norm_of_norm_eq_one (mem_unitSphere_iff.mp hwStar.1)
    rw [hinner0, zero_pow two_ne_zero, mul_zero] at hG_lt_one; linarith
  · rcases eq_or_lt_of_le ht_le with ht1 | ht_lt
    · have hwTail0 : wTail = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        have ht_sq : t ^ 2 = 1 := by rw [ht1, one_pow]
        linarith))
      intro i hi
      have hwi := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hwStar_split
      have hwHi : wHead i = 0 := by simp only [wHead]; exact ite_eq_right (not_lt.mpr hi)
      have hwTi : wTail i = 0 := by rw [hwTail0]; rfl
      simpa [hwHi, hwTi] using hwi
    · exfalso
      let wTil : EuclideanSpace ℝ (Fin n) := t⁻¹ • wHead
      have hwTil_mem : wTil ∈ unitSpherePlus n :=
        ⟨by rw [mem_unitSphere_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
            exact inv_mul_cancel₀ ht_pos.ne',
         fun i ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (by
           change 0 ≤ if i.val < m then wStar i else 0
           split_ifs <;> [exact hwStar.2 i; exact le_rfl])⟩
      have hG_star_le_til :
          -(ρ / 2) * ⟪x, wStar⟫_ℝ ^ 2 + ∑ i : Fin n, wStar i ≤
            -(ρ / 2) * ⟪x, wTil⟫_ℝ ^ 2 + ∑ i : Fin n, wTil i := by
        have h := hmin hwTil_mem
        change wrdG (hpEReal 1) ρ x wStar ≤ wrdG (hpEReal 1) ρ x wTil at h
        rwa [wrdG_hpEReal_one_eq_real ρ x hwStar, wrdG_hpEReal_one_eq_real ρ x hwTil_mem,
          EReal.coe_le_coe_iff] at h
      have hwHead_eq : wHead = t • wTil := by
        dsimp [wTil]; rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      have hinner_star : ⟪x, wStar⟫_ℝ = t * ⟪x, wTil⟫_ℝ := by
        rw [hinner_eq, hwHead_eq, real_inner_smul_right]
      have hsum_head : ∑ i : Fin n, wHead i = t * ∑ i : Fin n, wTil i := by
        rw [hwHead_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
      have hsum_tail_ge_norm : ‖wTail‖ ≤ ∑ i : Fin n, wTail i := by
        rw [← inner_onesVec_left, inner_onesVec_eq_l1Norm fun i ↦ by
          change 0 ≤ if m ≤ i.val then wStar i else 0
          split_ifs <;> [exact hwStar.2 i; exact le_rfl]]
        exact EuclideanSpace.norm_le_l1Norm wTail
      have hsum_tail_gt : 1 - t < ∑ i : Fin n, wTail i := by
        have hsq_lt : (1 - t) ^ 2 < ‖wTail‖ ^ 2 := by
          have : ‖wTail‖ ^ 2 - (1 - t) ^ 2 = 2 * t * (1 - t) := by linarith
          nlinarith [sub_pos.mpr ht_lt]
        exact lt_of_lt_of_le (by nlinarith [sub_pos.mpr ht_lt, norm_nonneg wTail]) hsum_tail_ge_norm
      let gStar : ℝ := -(ρ / 2) * ⟪x, wStar⟫_ℝ ^ 2 + ∑ i : Fin n, wStar i
      let gTil : ℝ := -(ρ / 2) * ⟪x, wTil⟫_ℝ ^ 2 + ∑ i : Fin n, wTil i
      have hsplit_g : (1 - t) * 1 + t * gTil ≤ gStar - (∑ i : Fin n, wTail i - (1 - t)) := by
        have hquad : 0 ≤ (ρ / 2) * t * (1 - t) * ⟪x, wTil⟫_ℝ ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (half_pos hρ).le ht_pos.le) (sub_pos.mpr ht_lt).le)
            (sq_nonneg _)
        dsimp [gStar, gTil]; rw [hinner_star, hsum_eq, hsum_head]; nlinarith
      have hconv_lt : gStar < (1 - t) * 1 + t * gTil := by
        have h1 : gStar = (1 - t) * gStar + t * gStar := by ring
        have h2 : (1 - t) * gStar < (1 - t) * 1 :=
          mul_lt_mul_of_pos_left hG_lt_one (sub_pos.mpr ht_lt)
        have h3 : t * gStar ≤ t * gTil := mul_le_mul_of_nonneg_left hG_star_le_til ht_pos.le
        linarith
      linarith

private lemma padTailH1_trimPrefixH1_of_isMinOn_wrdG [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n) (hx0 : x ≠ 0)
    {m : ℕ} (hm_le : m ≤ n) (htail : ∀ i : Fin n, m ≤ i.val → x i = 0)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ unitSpherePlus n)
    (hw_min : IsMinOn (wrdG (hpEReal 1) ρ x) (unitSpherePlus n) w) :
    w = padTailH1 n (trimPrefixH1 m w) := by
  rcases eq_or_lt_of_le hm_le with rfl | hm_lt
  · exact (padTailH1_trimPrefixH1_eq_self le_rfl fun i hi ↦ absurd hi (not_le_of_gt i.isLt)).symm
  · exact (padTailH1_trimPrefixH1_eq_self hm_le fun i hi ↦ wStar_tail_eq_zero_of_tail_zero hρ hx
      hx0 (k := n - m) (fun j hj ↦ htail j (by omega)) hw hw_min i (by omega)).symm

/-- Exact reduction of `wrdG (hpEReal 1) ρ x` minimizers under a zero tail. -/
theorem isMinOn_wrdG_h1_iff_padTailH1 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) (hx0 : x ≠ 0) {m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ n)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = 0) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ unitSpherePlus n) :
    IsMinOn (wrdG (hpEReal 1) ρ x) (unitSpherePlus n) w ↔
      ∃ wTilde ∈ unitSpherePlus m,
        IsMinOn (wrdG (hpEReal 1) ρ (trimPrefixH1 m x)) (unitSpherePlus m) wTilde ∧
        w = padTailH1 n wTilde := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le hm_pos hm_le)⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  constructor
  · intro hw_min
    let wTilde := trimPrefixH1 m w
    have hw_eq := padTailH1_trimPrefixH1_of_isMinOn_wrdG hρ hx hx0 hm_le htail hw hw_min
    have hwTilde_mem := (padTailH1_mem_unitSpherePlus hm_le wTilde).mp (hw_eq ▸ hw)
    refine ⟨wTilde, hwTilde_mem, fun v hv ↦ ?_, hw_eq⟩
    change wrdG (hpEReal 1) ρ (trimPrefixH1 m x) wTilde ≤ wrdG (hpEReal 1) ρ (trimPrefixH1 m x) v
    rw [← wrdG_h1_padTailH1 hm_le ρ x hwTilde_mem, ← wrdG_h1_padTailH1 hm_le ρ x hv, ← hw_eq]
    exact hw_min ((padTailH1_mem_unitSpherePlus hm_le v).mpr hv)
  · rintro ⟨wTilde, hwTilde_mem, hwTilde_min, rfl⟩ v hv
    obtain ⟨wStar, hwStar_mem, hwStar_min⟩ :=
      exists_isMinOn_wrdG (isProperLsc_hpEReal 1 n).2.2 ρ x
    let wStarTilde := trimPrefixH1 m wStar
    have hwStar_eq :=
      padTailH1_trimPrefixH1_of_isMinOn_wrdG hρ hx hx0 hm_le htail hwStar_mem hwStar_min
    have hwStarTilde_mem := (padTailH1_mem_unitSpherePlus hm_le wStarTilde).mp
      (hwStar_eq ▸ hwStar_mem)
    change wrdG (hpEReal 1) ρ x (padTailH1 n wTilde) ≤ wrdG (hpEReal 1) ρ x v
    rw [wrdG_h1_padTailH1 hm_le ρ x hwTilde_mem]
    calc wrdG (hpEReal 1) ρ (trimPrefixH1 m x) wTilde
        ≤ wrdG (hpEReal 1) ρ (trimPrefixH1 m x) wStarTilde := hwTilde_min hwStarTilde_mem
      _ = wrdG (hpEReal 1) ρ x wStar := by
          rw [← wrdG_h1_padTailH1 hm_le ρ x hwStarTilde_mem, ← hwStar_eq]
      _ ≤ wrdG (hpEReal 1) ρ x v := hwStar_min hv

/-- At `x = 0`, `proxOp (hpEReal 1) (1 / ρ) 0 = {0}`. -/
theorem proxOp_h1_zero_eq {ρ : ℝ} (hρ : 0 < ρ) :
    proxOp (hpEReal 1) (1 / ρ) (0 : EuclideanSpace ℝ (Fin n)) = {0} := by
  ext u; rw [mem_proxOp_inv_iff hρ, isMinOn_univ_iff, Set.mem_singleton_iff]
  refine ⟨fun hmin ↦ ?_, fun h0 v ↦ by
    subst h0; simp only [sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero,
      zero_add, hpEReal_def, hpFun_zero]
    exact add_nonneg (EReal.coe_nonneg.mpr (mul_nonneg (half_pos hρ).le (sq_nonneg _)))
      (EReal.coe_nonneg.mpr (hpFun_nonneg 1 v))⟩
  have h0 := hmin 0
  simp only [sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, zero_add,
    hpEReal_def, hpFun_zero] at h0
  by_contra hu
  have h1 : (1 : ℝ) ≤ hpFun 1 u := one_le_hpFun_of_ne_zero 1 hu
  have hpos : 0 < ρ / 2 * ‖u‖ ^ 2 := mul_pos (half_pos hρ) (sq_pos_of_pos (norm_pos_iff.mpr hu))
  rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
  linarith

private lemma wrdF_h1_padTailH1 {m : ℕ} (hm : m ≤ n) (ρ : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (htail : ∀ i : Fin n, m ≤ i.val → x i = 0) (v : EuclideanSpace ℝ (Fin m)) :
    wrdF (hpEReal 1) ρ x (padTailH1 n v) = wrdF (hpEReal 1) ρ (trimPrefixH1 m x) v := by
  have hnorm_sq : ‖padTailH1 n v - x‖ ^ 2 = ‖v - trimPrefixH1 m x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    change ∑ i : Fin n, (padTailH1 n v i - x i) ^ 2 =
      ∑ j : Fin m, (v j - trimPrefixH1 m x j) ^ 2
    rw [sum_eq_sum_prefixH1 hm (fun i ↦ (padTailH1 n v i - x i) ^ 2) fun i hi ↦ by
      rw [padTailH1_apply_ge v hi, htail i hi, sub_self, zero_pow two_ne_zero]]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [padTailH1_apply_lt v (i := ⟨j.val, j.isLt.trans_le hm⟩) j.isLt,
        trimPrefixH1_apply_lt x (j.isLt.trans_le hm)]
  have hhp : hpFun 1 (padTailH1 n v) = hpFun 1 v := by
    by_cases hv : v = 0
    · rw [(padTailH1_eq_zero_iff hm v).mpr hv, hv, hpFun_zero, hpFun_zero]
    · have hpne : padTailH1 n v ≠ 0 := mt (padTailH1_eq_zero_iff hm v).mp hv
      rw [hpFun_ne_zero 1 hpne, hpFun_ne_zero 1 hv, l1Norm_padTailH1 hm v, norm_padTailH1 hm v]
  rw [wrdF_def, wrdF_def, hnorm_sq, hpEReal_def, hpEReal_def, hhp]

private lemma mem_proxOp_h1_tail_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) (hx0 : x ≠ 0) {m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ n)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = 0) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ proxOp (hpEReal 1) (1 / ρ) x) :
    ∀ i : Fin n, m ≤ i.val → u i = 0 := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le hm_pos hm_le)⟩
  let uAbs : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ |u i|
  have huAbs_mem : uAbs ∈ proxOp (hpEReal 1) (1 / ρ) x ∩ nonnegOrthant n :=
    ⟨absVec_mem_proxOp (isSignedPermInvariant_hpEReal 1 n) (one_div_pos.mpr hρ) hx.1 hu,
     fun i ↦ abs_nonneg (u i)⟩
  obtain ⟨wStar, hwStar, hmin⟩ := exists_isMinOn_wrdG (isProperLsc_hpEReal 1 n).2.2 ρ x
  rw [mem_proxOp_inter_nonneg_iff_wrd (isScaleInvariant_hpEReal 1 n)
    (isSignedPermInvariant_hpEReal 1 n) (isProperLsc_hpEReal 1 n) hρ hx hwStar hmin] at huAbs_mem
  intro i hi
  have huAbs_i : uAbs i = 0 := by
    rcases huAbs_mem with ⟨h0, _⟩ | ⟨w', hw', hw'_min, _, hsmul⟩
    · rw [h0]; rfl
    · rcases eq_or_lt_of_le hm_le with rfl | hm_lt
      · exact absurd hi (not_le_of_gt i.isLt)
      · have hw'_i := wStar_tail_eq_zero_of_tail_zero hρ hx hx0 (k := n - m)
          (fun j hj ↦ htail j (by omega)) hw' hw'_min i (by omega)
        rw [hsmul, PiLp.smul_apply, smul_eq_mul, hw'_i, mul_zero]
  exact abs_eq_zero.mp (by simpa [uAbs] using huAbs_i)

/-- Full reduction of `proxOp (hpEReal 1) (1 / ρ) x` to the leading `m`-dimensional prefix when
`x ∈ monotoneCone n` is nonzero and vanishes on coordinates `m ≤ i`. -/
theorem mem_proxOp_h1_iff_padTailH1 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) (hx0 : x ≠ 0) {m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ n)
    (htail : ∀ i : Fin n, m ≤ i.val → x i = 0) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ proxOp (hpEReal 1) (1 / ρ) x ↔
      ∃ uTilde ∈ proxOp (hpEReal 1) (1 / ρ) (trimPrefixH1 m x), u = padTailH1 n uTilde := by
  constructor
  · intro hu
    let uTilde := trimPrefixH1 m u
    have hu_eq : u = padTailH1 n uTilde :=
      (padTailH1_trimPrefixH1_eq_self hm_le
        (mem_proxOp_h1_tail_eq_zero hρ hx hx0 hm_pos hm_le htail hu)).symm
    refine ⟨uTilde, ?_, hu_eq⟩
    rw [mem_proxOp_inv_iff hρ, isMinOn_univ_iff]; intro v
    change wrdF (hpEReal 1) ρ (trimPrefixH1 m x) uTilde ≤ wrdF (hpEReal 1) ρ (trimPrefixH1 m x) v
    rw [← wrdF_h1_padTailH1 hm_le ρ htail uTilde, ← wrdF_h1_padTailH1 hm_le ρ htail v, ← hu_eq]
    exact (mem_proxOp_inv_iff hρ).mp hu (Set.mem_univ (padTailH1 n v))
  · rintro ⟨uTilde, huTilde, rfl⟩
    obtain ⟨w, hw⟩ := nonempty_proxOp_hpEReal 1 (one_div_pos.mpr hρ) x
    let wTilde := trimPrefixH1 m w
    have hw_eq : w = padTailH1 n wTilde :=
      (padTailH1_trimPrefixH1_eq_self hm_le
        (mem_proxOp_h1_tail_eq_zero hρ hx hx0 hm_pos hm_le htail hw)).symm
    rw [mem_proxOp_inv_iff hρ, isMinOn_univ_iff]; intro v
    change wrdF (hpEReal 1) ρ x (padTailH1 n uTilde) ≤ wrdF (hpEReal 1) ρ x v
    rw [wrdF_h1_padTailH1 hm_le ρ htail uTilde]
    calc wrdF (hpEReal 1) ρ (trimPrefixH1 m x) uTilde
        ≤ wrdF (hpEReal 1) ρ (trimPrefixH1 m x) wTilde :=
          (mem_proxOp_inv_iff hρ).mp huTilde (Set.mem_univ wTilde)
      _ = wrdF (hpEReal 1) ρ x w := by
          rw [← wrdF_h1_padTailH1 hm_le ρ htail wTilde, ← hw_eq]
      _ ≤ wrdF (hpEReal 1) ρ x v := (mem_proxOp_inv_iff hρ).mp hw (Set.mem_univ v)

/-- Specialization of `mem_proxOp_h1_iff_padTailH1` to `m = posCoordCountH1 x`. -/
theorem mem_proxOp_h1_iff_padTailH1_posCoordCount [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n) (hx0 : x ≠ 0)
    (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ proxOp (hpEReal 1) (1 / ρ) x ↔
      ∃ uTilde ∈ proxOp (hpEReal 1) (1 / ρ) (trimPrefixH1 (posCoordCountH1 x) x),
        u = padTailH1 n uTilde :=
  mem_proxOp_h1_iff_padTailH1 hρ hx hx0 (posCoordCountH1_pos_of_ne_zero hx hx0)
    (posCoordCountH1_le x) (fun _ hi ↦ eq_zero_of_posCoordCountH1_le hx hi) u

end ZeroTailReduction

/-! ### 2. Convex-ball relaxation (`thm:ball-condition:h1`) -/

section BallCondition

variable {n : ℕ}

/-- Existence of a global minimizer of `sphereQuadObj (A1 ρ x) (onesVec n)` on
`unitBallMonotone n`. -/
theorem exists_isMinOn_sphereQuadObj_A1_ball (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ wStar ∈ unitBallMonotone n,
      IsMinOn (sphereQuadObj (A1 ρ x) (onesVec n)) (unitBallMonotone n) wStar := by
  have hcont : Continuous (sphereQuadObj (A1 ρ x) (onesVec n)) := by
    rw [show sphereQuadObj (A1 ρ x) (onesVec n) = fun w ↦ -(ρ / 2) * ⟪x, w⟫_ℝ ^ 2 + ∑ i, w i
      from funext (sphereQuadObj_A1_eq ρ x)]
    have hinner : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪x, w⟫_ℝ) :=
      continuous_const.inner continuous_id
    have hcoord : ∀ i : Fin n, Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) :=
      fun i ↦ PiLp.continuous_apply 2 _ i
    fun_prop
  exact (isCompact_unitBallMonotone n).exists_isMinOn
    ⟨0, ⟨mem_unitBall_iff.mpr (by norm_num), zero_mem_monotoneCone n⟩⟩ hcont.continuousOn

private lemma sort_mem_unitBallMonotone {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ unitSpherePlus n) :
    let σ := Tuple.sortDesc (WithLp.ofLp v)
    let vSort : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ v (σ i)
    vSort ∈ unitBallMonotone n ∧ ∑ i : Fin n, vSort i = ∑ i : Fin n, v i ∧
      ∀ {x : EuclideanSpace ℝ (Fin n)}, x ∈ monotoneCone n → ⟪x, v⟫_ℝ ≤ ⟪x, vSort⟫_ℝ := by
  intro σ vSort
  have hvSort_mono : vSort ∈ monotoneCone n :=
    ⟨fun i ↦ hv.2 (σ i), fun _ _ hij ↦ Tuple.antitone_sortDesc (WithLp.ofLp v) hij⟩
  have hnorm : ‖vSort‖ = 1 := by
    have hsq : ‖vSort‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact Equiv.sum_comp σ (fun i ↦ v i ^ 2)
    rw [mem_unitSphere_iff.mp hv.1, one_pow] at hsq; nlinarith [norm_nonneg vSort]
  refine ⟨⟨hnorm.le, hvSort_mono⟩, Equiv.sum_comp σ (fun i ↦ v i), fun {x} hx ↦ ?_⟩
  have hrearr := (show Monovary (WithLp.ofLp x) (WithLp.ofLp vSort) from fun i j hij ↦
    hx.2 j i (le_of_lt (lt_of_not_ge fun hle ↦
      not_le_of_gt hij (hvSort_mono.2 i j hle)))).sum_mul_comp_perm_le_sum_mul (σ := σ⁻¹)
  rw [PiLp.inner_apply, PiLp.inner_apply]
  change ∑ i : Fin n, v i * x i ≤ ∑ i : Fin n, vSort i * x i
  simpa [vSort, mul_comm, Function.comp_apply] using hrearr

private lemma sphereQuadObj_A1_le_of_unitSpherePlus {ρ : ℝ} (hρ : 0 < ρ)
    {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hmin : IsMinOn (sphereQuadObj (A1 ρ x) (onesVec n)) (unitBallMonotone n) wStar)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ unitSpherePlus n) :
    sphereQuadObj (A1 ρ x) (onesVec n) wStar ≤ sphereQuadObj (A1 ρ x) (onesVec n) v := by
  obtain ⟨hvSort_mem, hsum, hinner⟩ := sort_mem_unitBallMonotone hv
  let vSort : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ v (Tuple.sortDesc (WithLp.ofLp v) i)
  have hinner_nn : 0 ≤ ⟪x, v⟫_ℝ := inner_nonneg_of_mem_orthant hx.1 hv.2
  have hinner_sq : ⟪x, v⟫_ℝ ^ 2 ≤ ⟪x, vSort⟫_ℝ ^ 2 :=
    sq_le_sq' (by linarith [hinner hx]) (hinner hx)
  exact (hmin hvSort_mem).trans <| by rw [sphereQuadObj_A1_eq, sphereQuadObj_A1_eq, hsum]; nlinarith

/-- Convex-ball relaxation characterization: when `x ∈ monotoneCone n` has positive last entry,
every minimizer `wStar` of `sphereQuadObj (A1 ρ x) (onesVec n)` on `unitBallMonotone n` is
either `0` or a global minimizer of `wrdG (hpEReal 1) ρ x` on `unitSpherePlus n`. -/
theorem eq_zero_or_isMinOn_sphere_of_isMinOn_ball [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hx_last : 0 < x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩)
    {wStar : EuclideanSpace ℝ (Fin n)} (hwStar : wStar ∈ unitBallMonotone n)
    (hmin : IsMinOn (sphereQuadObj (A1 ρ x) (onesVec n)) (unitBallMonotone n) wStar) :
    wStar = 0 ∨
      (wStar ∈ unitSpherePlus n ∧ IsMinOn (wrdG (hpEReal 1) ρ x) (unitSpherePlus n) wStar) := by
  by_cases hw0 : wStar = 0
  · exact Or.inl hw0
  · right
    have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦ lt_of_lt_of_le hx_last
      (hx.2 i ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ (by change i.val ≤ n - 1; omega))
    let t : ℝ := ‖wStar‖
    have ht_pos : 0 < t := norm_pos_iff.mpr hw0
    have ht_eq : t = 1 := by
      by_contra hne
      have ht_lt : t < 1 := lt_of_le_of_ne hwStar.1 hne
      let wTil : EuclideanSpace ℝ (Fin n) := t⁻¹ • wStar
      have hwTil_norm : ‖wTil‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_cancel₀ ht_pos.ne']
      have hwTil_mem : wTil ∈ unitBallMonotone n :=
        ⟨hwTil_norm.le, smul_mem_monotoneCone (inv_nonneg.mpr ht_pos.le) hwStar.2⟩
      have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitBallMonotone n :=
        ⟨mem_unitBall_iff.mpr (by norm_num), zero_mem_monotoneCone n⟩
      have hwStar_eq : wStar = t • wTil := by
        dsimp [wTil]; rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      have ha_pos : 0 < ⟪x, wTil⟫_ℝ := by
        have hwTil_ne : wTil ≠ 0 := fun h0 ↦ by
          rw [h0, norm_zero] at hwTil_norm; norm_num at hwTil_norm
        rw [PiLp.inner_apply]
        exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hwTil_mem.2.1 i) (hx.1 i))
          ⟨0, Finset.mem_univ 0,
            mul_pos (head_pos_of_mem_monotoneCone hwTil_mem.2 hwTil_ne) (hx_pos 0)⟩
      have hmin_0 : sphereQuadObj (A1 ρ x) (onesVec n) wStar ≤
          sphereQuadObj (A1 ρ x) (onesVec n) 0 := hmin h0_mem
      have hmin_til : sphereQuadObj (A1 ρ x) (onesVec n) wStar ≤
          sphereQuadObj (A1 ρ x) (onesVec n) wTil := hmin hwTil_mem
      have hconv : t * sphereQuadObj (A1 ρ x) (onesVec n) wTil +
          (1 - t) * sphereQuadObj (A1 ρ x) (onesVec n) 0 <
          sphereQuadObj (A1 ρ x) (onesVec n) wStar := by
        rw [sphereQuadObj_zero, mul_zero, add_zero]; conv_rhs => rw [hwStar_eq]
        rw [sphereQuadObj_A1_eq, sphereQuadObj_A1_eq,
          show ⟪x, t • wTil⟫_ℝ = t * ⟪x, wTil⟫_ℝ from real_inner_smul_right _ _ _,
          show (∑ i : Fin n, (t • wTil) i) = t * ∑ i : Fin n, wTil i by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl]
        nlinarith [mul_pos (mul_pos (mul_pos (half_pos hρ) ht_pos) (sub_pos.mpr ht_lt))
          (sq_pos_of_pos ha_pos)]
      nlinarith
    have hwStar_sph : wStar ∈ unitSpherePlus n := ⟨mem_unitSphere_iff.mpr ht_eq, hwStar.2.1⟩
    refine ⟨hwStar_sph, fun v hv ↦ ?_⟩
    change wrdG (hpEReal 1) ρ x wStar ≤ wrdG (hpEReal 1) ρ x v
    rw [wrdG_hpEReal_one_eq_sphereQuadObj ρ x hwStar_sph,
      wrdG_hpEReal_one_eq_sphereQuadObj ρ x hv, EReal.coe_le_coe_iff]
    exact sphereQuadObj_A1_le_of_unitSpherePlus hρ hx hmin hv

/-- Proximal recovery from a monotone-ball minimizer: for any minimizer `wStar` of
`sphereQuadObj (A1 ρ x) (onesVec n)` on `unitBallMonotone n`, `⟪x, wStar⟫_ℝ • wStar` lies in
`proxOp (hpEReal 1) (1 / ρ) x`. -/
theorem inner_smul_mem_proxOp_h1_of_isMinOn_ball [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hx_last : 0 < x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩)
    {wStar : EuclideanSpace ℝ (Fin n)} (hwStar : wStar ∈ unitBallMonotone n)
    (hmin : IsMinOn (sphereQuadObj (A1 ρ x) (onesVec n)) (unitBallMonotone n) wStar) :
    (⟪x, wStar⟫_ℝ • wStar) ∈ proxOp (hpEReal 1) (1 / ρ) x := by
  have hx0_pos := lt_of_lt_of_le hx_last (hx.2 0 ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
    (Fin.zero_le _))
  have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0] at hx0_pos; exact lt_irrefl _ hx0_pos
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitBallMonotone n :=
    ⟨mem_unitBall_iff.mpr (by norm_num), zero_mem_monotoneCone n⟩
  have hF0 : wrdF (hpEReal 1) ρ x 0 = ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rw [wrdF_def, hpEReal_def, hpFun_zero, zero_sub, norm_neg, EReal.coe_zero, add_zero]
  rcases eq_zero_or_isMinOn_sphere_of_isMinOn_ball hρ hx hx_last hwStar hmin with
    rfl | ⟨hwStar_sph, hwStar_min⟩
  · rw [inner_zero_right, zero_smul]
    obtain ⟨w₀, hw₀_sph, hw₀_min⟩ := exists_isMinOn_wrdG (isProperLsc_hpEReal 1 n).2.2 ρ x
    have hinner_pos := inner_pos_of_isMinOn_wrdG (isSignedPermInvariant_hpEReal 1 n)
      (fun _ ↦ EReal.coe_ne_bot _) hρ hx hx0 hw₀_sph hw₀_min (EReal.coe_ne_top _)
    have hG_nonneg : ((0 : ℝ) : EReal) ≤ wrdG (hpEReal 1) ρ x w₀ := by
      rw [wrdG_hpEReal_one_eq_sphereQuadObj ρ x hw₀_sph, EReal.coe_le_coe_iff,
        ← sphereQuadObj_zero (A1 ρ x) (onesVec n)]
      exact sphereQuadObj_A1_le_of_unitSpherePlus hρ hx hmin hw₀_sph
    have hF_le : wrdF (hpEReal 1) ρ x 0 ≤ wrdF (hpEReal 1) ρ x (⟪x, w₀⟫_ℝ • w₀) := by
      rw [wrdF_smul_eq_wrdG (isScaleInvariant_hpEReal 1 n) ρ x hw₀_sph.1 hinner_pos,
        sub_self, zero_pow two_ne_zero, mul_zero, zero_add, hF0]
      nth_rw 1 [← add_zero ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)]; exact add_le_add le_rfl hG_nonneg
    have hd := wrd_mem_proxOp_of_isMinOn (isScaleInvariant_hpEReal 1 n)
      (isSignedPermInvariant_hpEReal 1 n) (isProperLsc_hpEReal 1 n) hρ hx hw₀_sph hw₀_min
    rcases lt_or_eq_of_le hF_le with hlt | heq <;> [exact hd.1 hlt; exact (hd.2.1 heq).1]
  · have hinner_pos := inner_pos_of_isMinOn_wrdG (isSignedPermInvariant_hpEReal 1 n)
      (fun _ ↦ EReal.coe_ne_bot _) hρ hx hx0 hwStar_sph hwStar_min (EReal.coe_ne_top _)
    have hG_nonpos : wrdG (hpEReal 1) ρ x wStar ≤ ((0 : ℝ) : EReal) := by
      rw [wrdG_hpEReal_one_eq_sphereQuadObj ρ x hwStar_sph, EReal.coe_le_coe_iff,
        ← sphereQuadObj_zero (A1 ρ x) (onesVec n)]
      exact hmin h0_mem
    have hF_le : wrdF (hpEReal 1) ρ x (⟪x, wStar⟫_ℝ • wStar) ≤ wrdF (hpEReal 1) ρ x 0 := by
      rw [wrdF_smul_eq_wrdG (isScaleInvariant_hpEReal 1 n) ρ x hwStar_sph.1 hinner_pos,
        sub_self, zero_pow two_ne_zero, mul_zero, zero_add, hF0]
      nth_rw 2 [← add_zero ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)]; exact add_le_add le_rfl hG_nonpos
    have hd := wrd_mem_proxOp_of_isMinOn (isScaleInvariant_hpEReal 1 n)
      (isSignedPermInvariant_hpEReal 1 n) (isProperLsc_hpEReal 1 n) hρ hx hwStar_sph hwStar_min
    rcases lt_or_eq_of_le hF_le with hlt | heq <;> [exact hd.2.2 hlt; exact (hd.2.1 heq.symm).2]

end BallCondition

/-! ### 3. Projected gradient iteration (`eq:iterate-w`) and KL convergence -/

section ProjectedGradientConvergence

variable {n : ℕ}

/-- One projected-gradient step for minimizing `sphereQuadObj (A1 ρ x) (onesVec n)` over
`unitBallMonotone n`. -/
noncomputable def projGradStepH1 (ρ : ℝ) (x w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  Optimization.metricProj (unitBallMonotone n)
    (w - (1 / (2 * ρ * ‖x‖ ^ 2)) • (WithLp.toLp 2 ((A1 ρ x).mulVec (WithLp.ofLp w)) + onesVec n))

/-- Definitional unfolding of `projGradStepH1`. -/
lemma projGradStepH1_def (ρ : ℝ) (x w : EuclideanSpace ℝ (Fin n)) :
    projGradStepH1 ρ x w = Optimization.metricProj (unitBallMonotone n)
      (w - (1 / (2 * ρ * ‖x‖ ^ 2)) •
        (WithLp.toLp 2 ((A1 ρ x).mulVec (WithLp.ofLp w)) + onesVec n)) :=
  rfl

/-- Projected-gradient sequence starting from `w0 : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def projGradSeqH1 (ρ : ℝ) (x w0 : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => w0
  | k + 1 => projGradStepH1 ρ x (projGradSeqH1 ρ x w0 k)

/-- Definitional unfolding of `projGradSeqH1` at `0`. -/
@[simp, grind =] lemma projGradSeqH1_zero (ρ : ℝ) (x w0 : EuclideanSpace ℝ (Fin n)) :
    projGradSeqH1 ρ x w0 0 = w0 := rfl

/-- Definitional unfolding of `projGradSeqH1` at `k + 1`. -/
@[simp, grind =] lemma projGradSeqH1_succ (ρ : ℝ) (x w0 : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    projGradSeqH1 ρ x w0 (k + 1) = projGradStepH1 ρ x (projGradSeqH1 ρ x w0 k) := rfl

private lemma unitBallMonotone_nonempty (n : ℕ) : (unitBallMonotone n).Nonempty :=
  ⟨0, ⟨mem_unitBall_iff.mpr (by norm_num), zero_mem_monotoneCone n⟩⟩

private lemma isClosed_unitBallMonotone (n : ℕ) : IsClosed (unitBallMonotone n) :=
  (isCompact_unitBallMonotone n).isClosed

lemma projGradStepH1_mem_unitBallMonotone (ρ : ℝ) (x w : EuclideanSpace ℝ (Fin n)) :
    projGradStepH1 ρ x w ∈ unitBallMonotone n :=
  Optimization.metricProj_mem (unitBallMonotone_nonempty n) (isClosed_unitBallMonotone n)
    (convex_unitBallMonotone n) _

lemma projGradSeqH1_succ_mem_unitBallMonotone (ρ : ℝ) (x w0 : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : projGradSeqH1 ρ x w0 (k + 1) ∈ unitBallMonotone n :=
  projGradStepH1_mem_unitBallMonotone ρ x (projGradSeqH1 ρ x w0 k)

lemma projGradSeqH1_mem_unitBallMonotone (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {w0 : EuclideanSpace ℝ (Fin n)} (hw0 : w0 ∈ unitBallMonotone n) :
    ∀ k : ℕ, projGradSeqH1 ρ x w0 k ∈ unitBallMonotone n
  | 0 => hw0
  | k + 1 => projGradSeqH1_succ_mem_unitBallMonotone ρ x w0 k

/-- Extended-real objective
`sphereQuadObj (A1 ρ x) (onesVec n) w + charIndicator (unitBallMonotone n) w`. -/
noncomputable def h1BallERealObj (ρ : ℝ) (x w : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((sphereQuadObj (A1 ρ x) (onesVec n) w : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (unitBallMonotone n) w

/-- Definitional unfolding of `h1BallERealObj`. -/
lemma h1BallERealObj_def (ρ : ℝ) (x w : EuclideanSpace ℝ (Fin n)) :
    h1BallERealObj ρ x w =
      ((sphereQuadObj (A1 ρ x) (onesVec n) w : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (unitBallMonotone n) w :=
  rfl

/-- `unitBallMonotone n` is semialgebraic in coordinate space `Fin n → ℝ`. -/
theorem isSemialgebraic_unitBallMonotone (n : ℕ) :
    TauCeti.IsSemialgebraic {u : Fin n → ℝ | WithLp.toLp 2 u ∈ unitBallMonotone n} := by
  have heq : {u : Fin n → ℝ | WithLp.toLp 2 u ∈ unitBallMonotone n} =
      {u : Fin n → ℝ | MvPolynomial.eval u (∑ i : Fin n, MvPolynomial.X i ^ 2) ≤
        MvPolynomial.eval u (MvPolynomial.C (1 : ℝ))} ∩
      (⋂ i : Fin n, {u : Fin n → ℝ | 0 ≤ MvPolynomial.eval u (MvPolynomial.X i)}) ∩
      (⋂ p : {p : Fin n × Fin n // p.1 ≤ p.2},
        {u : Fin n → ℝ | MvPolynomial.eval u (MvPolynomial.X p.1.2) ≤
          MvPolynomial.eval u (MvPolynomial.X p.1.1)}) := by
    ext u
    simp only [Set.mem_ofPred_eq, mem_unitBallMonotone_iff, mem_monotoneCone_iff,
      mem_nonnegOrthant_iff, Set.mem_inter_iff, Set.mem_iInter, map_sum, map_pow,
      MvPolynomial.eval_X, MvPolynomial.eval_C, Subtype.forall, Prod.forall]
    have hnorm : ‖WithLp.toLp 2 u‖ ≤ 1 ↔ ∑ i : Fin n, u i ^ 2 ≤ 1 := by
      rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
    rw [hnorm]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [heq]
  exact ((TauCeti.isSemialgebraic_eval_le _ _).inter
    (TauCeti.IsSemialgebraic.iInter fun i ↦
      TauCeti.isSemialgebraic_eval_nonneg (MvPolynomial.X i))).inter
    (TauCeti.IsSemialgebraic.iInter fun p ↦
      TauCeti.isSemialgebraic_eval_le (MvPolynomial.X p.1.2) (MvPolynomial.X p.1.1))

/-- Coordinate pullback of `h1BallERealObj ρ x` is semialgebraic (`IsSemialgebraicEReal`). -/
theorem isSemialgebraicEReal_h1BallERealObj (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsSemialgebraicEReal
      (h1BallERealObj ρ x ∘ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  let P : MvPolynomial (Fin n) ℝ :=
    -(MvPolynomial.C (ρ / 2)) * (∑ i : Fin n, MvPolynomial.C (x i) * MvPolynomial.X i) ^ 2 +
      ∑ i : Fin n, MvPolynomial.X i
  have hP : (fun u : Fin n → ℝ ↦ ((sphereQuadObj (A1 ρ x) (onesVec n) (e u) : ℝ) : EReal)) =
      fun u ↦ ((MvPolynomial.eval u P : ℝ) : EReal) := by
    ext u; rw [EReal.coe_eq_coe_iff, sphereQuadObj_A1_eq, PiLp.inner_apply]
    simp only [P, map_add, map_mul, map_neg, map_pow, map_sum, MvPolynomial.eval_C,
      MvPolynomial.eval_X, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_congr rfl fun i _ ↦ (by change u i * x i = x i * u i; ring : (e u) i * x i = _)]
    rfl
  have hquad : VariationalAnalysis.IsSemialgebraicEReal
      (fun u : Fin n → ℝ ↦ ((sphereQuadObj (A1 ρ x) (onesVec n) (e u) : ℝ) : EReal)) := by
    rw [hP]; exact VariationalAnalysis.isSemialgebraicEReal_mvPolynomial P
  have hind : VariationalAnalysis.IsSemialgebraicEReal
      (VariationalAnalysis.charIndicator {u : Fin n → ℝ | WithLp.toLp 2 u ∈ unitBallMonotone n}) :=
    VariationalAnalysis.isSemialgebraicEReal_charIndicator (isSemialgebraic_unitBallMonotone n)
  have hcomp : (h1BallERealObj ρ x ∘ e) = fun u : Fin n → ℝ ↦
      ((sphereQuadObj (A1 ρ x) (onesVec n) (e u) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator
          {u : Fin n → ℝ | WithLp.toLp 2 u ∈ unitBallMonotone n} u := by
    ext u; simp only [Function.comp_apply, h1BallERealObj_def]; congr 1
    by_cases hu : WithLp.toLp 2 u ∈ unitBallMonotone n
    · have hu1 : e u ∈ unitBallMonotone n := hu
      have hu2 : u ∈ {u : Fin n → ℝ | WithLp.toLp 2 u ∈ unitBallMonotone n} := hu
      rw [VariationalAnalysis.charIndicator_of_mem hu1,
        VariationalAnalysis.charIndicator_of_mem hu2]
    · have hu1 : e u ∉ unitBallMonotone n := hu
      have hu2 : u ∉ {u : Fin n → ℝ | WithLp.toLp 2 u ∈ unitBallMonotone n} := hu
      rw [VariationalAnalysis.charIndicator_of_notMem hu1,
        VariationalAnalysis.charIndicator_of_notMem hu2]
  rw [hcomp]
  exact VariationalAnalysis.isSemialgebraicEReal_add hquad hind

/-- `h1BallERealObj ρ x` satisfies the subdifferential Kurdyka–Łojasiewicz property everywhere. -/
theorem isSubdiffKLFun_h1BallERealObj (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    VariationalAnalysis.IsSubdiffKLFun (h1BallERealObj ρ x) :=
  VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
    (isSemialgebraicEReal_h1BallERealObj ρ x)

/-- Exact identification of the Moreau–Yosida resolvent of `charIndicator Ω` at `τ > 0` with the
singleton `{Optimization.metricProj Ω c}` for any nonempty closed convex set `Ω`. -/
theorem moreauYosidaResolvent_charIndicator_eq_singleton_metricProj {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    {τ : ℝ≥0} (hτ : 0 < τ) (c : E) :
    TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator Ω) τ c =
      {Optimization.metricProj Ω c} := by
  let p := Optimization.metricProj Ω c
  have hp_mem : p ∈ Ω := Optimization.metricProj_mem hne hclosed hconv c
  ext y
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, Set.mem_singleton_iff]
  constructor
  · intro hy
    have hp_le := hy p
    simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ] at hp_le
    have hy_mem : y ∈ Ω := by
      by_contra hny
      rw [VariationalAnalysis.charIndicator_of_notMem hny,
        VariationalAnalysis.charIndicator_of_mem hp_mem, EReal.top_add_coe, zero_add,
        top_le_iff] at hp_le
      exact EReal.coe_ne_top _ hp_le
    rw [VariationalAnalysis.charIndicator_of_mem hy_mem,
      VariationalAnalysis.charIndicator_of_mem hp_mem, zero_add, zero_add, EReal.coe_le_coe_iff,
      dist_eq_norm, dist_eq_norm, norm_sub_rev c y, norm_sub_rev c p] at hp_le
    have hnorm_le : ‖y - c‖ ^ 2 ≤ ‖p - c‖ ^ 2 :=
      (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * τ)).mp hp_le
    have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv c hy_mem
    have hpy_sq : ‖y - c‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * ⟪y - p, p - c⟫_ℝ + ‖p - c‖ ^ 2 := by
      rw [show y - c = (y - p) + (p - c) by abel, norm_add_sq_real]
    have hinner_nn : 0 ≤ ⟪y - p, p - c⟫_ℝ := by
      rw [show ⟪y - p, p - c⟫_ℝ = -⟪c - p, y - p⟫_ℝ by
        rw [real_inner_comm, ← inner_neg_left, neg_sub]]
      linarith [Optimization.inner_sub_metricProj_le_zero hne hclosed hconv c hy_mem]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖y - p‖])))
  · rintro rfl z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      VariationalAnalysis.charIndicator_of_mem hp_mem, zero_add]
    by_cases hz : z ∈ Ω
    · rw [VariationalAnalysis.charIndicator_of_mem hz, zero_add, EReal.coe_le_coe_iff]
      refine div_le_div_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ 2 * τ)
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev c p, norm_sub_rev c z,
        show z - c = (z - p) + (p - c) by abel, norm_add_sq_real]
      have hinner_nn : 0 ≤ ⟪z - p, p - c⟫_ℝ := by
        rw [show ⟪z - p, p - c⟫_ℝ = -⟪c - p, z - p⟫_ℝ by
          rw [real_inner_comm, ← inner_neg_left, neg_sub]]
        linarith [Optimization.inner_sub_metricProj_le_zero hne hclosed hconv c hz]
      nlinarith [sq_nonneg ‖z - p‖]
    · rw [VariationalAnalysis.charIndicator_of_notMem hz, EReal.top_add_coe]; exact le_top

private lemma hasFDerivAt_sphereQuadObj_A1 (ρ : ℝ) (x w : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (sphereQuadObj (A1 ρ x) (onesVec n))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 ((A1 ρ x).mulVec (WithLp.ofLp w)) + onesVec n)) w := by
  let h := sphereQuadObj (A1 ρ x) (onesVec n)
  let g := WithLp.toLp 2 ((A1 ρ x).mulVec (WithLp.ofLp w)) + onesVec n
  let L' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ g
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  let C : ℝ := |ρ| / 2 * ‖x‖ ^ 2
  have hC_nn : 0 ≤ C := mul_nonneg (div_nonneg (abs_nonneg ρ) zero_le_two) (sq_nonneg _)
  let δ : ℝ := if C = 0 then 1 else ε / C
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hC0 <;> [exact zero_lt_one;
      exact div_pos hε (lt_of_le_of_ne hC_nn (Ne.symm hC0))]
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ_pos] with u hu
  rw [Metric.mem_ball, dist_zero_right] at hu
  have htaylor := sphereQuadObj_sub_eq_add_quad (isHermitian_A1 ρ x) (onesVec n) w (w + u)
  rw [add_sub_cancel_left] at htaylor
  have hsq_inner : ⟪x, u⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
    have h1 := mul_self_le_mul_self (abs_nonneg ⟪x, u⟫_ℝ) (abs_real_inner_le_norm x u)
    rw [abs_mul_abs_self] at h1; nlinarith
  have hbound : ‖h (w + u) - h w - L' u‖ ≤ C * ‖u‖ ^ 2 := by
    change ‖sphereQuadObj (A1 ρ x) (onesVec n) (w + u) -
        sphereQuadObj (A1 ρ x) (onesVec n) w - L' u‖ ≤ C * ‖u‖ ^ 2
    rw [htaylor, (InnerProductSpace.toDual_apply_apply : L' u = ⟪g, u⟫_ℝ), add_sub_cancel_left,
      dotProduct_A1_mulVec, Real.norm_eq_abs,
      show (1 / 2 : ℝ) * -(ρ * ⟪x, u⟫_ℝ ^ 2) = -(ρ / 2 * ⟪x, u⟫_ℝ ^ 2) by ring,
      abs_neg, abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg (⟪x, u⟫_ℝ))]
    exact (mul_le_mul_of_nonneg_left hsq_inner (div_nonneg (abs_nonneg ρ) zero_le_two)).trans_eq
      (by dsimp [C]; ring)
  have hCu : C * ‖u‖ ≤ ε := by
    dsimp [δ] at hu; split_ifs at hu with hC0 <;>
      [exact (by rw [hC0, zero_mul]; exact hε.le);
       exact (le_div_iff₀' (lt_of_le_of_ne hC_nn (Ne.symm hC0))).mp hu.le]
  calc ‖h (w + u) - h w - L' u‖ ≤ C * ‖u‖ ^ 2 := hbound
    _ = (C * ‖u‖) * ‖u‖ := by ring
    _ ≤ ε * ‖u‖ := mul_le_mul_of_nonneg_right hCu (norm_nonneg u)

private lemma grad_sphereQuadObj_A1_lipschitz {ρ : ℝ} (hρ : 0 < ρ)
    (x w₁ w₂ : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 ((A1 ρ x).mulVec (WithLp.ofLp w₁)) + onesVec n) -
        (WithLp.toLp 2 ((A1 ρ x).mulVec (WithLp.ofLp w₂)) + onesVec n)‖ ≤
      (ρ * ‖x‖ ^ 2) * ‖w₁ - w₂‖ := by
  have hdiff : (WithLp.toLp 2 ((A1 ρ x).mulVec (WithLp.ofLp w₁)) + onesVec n) -
      (WithLp.toLp 2 ((A1 ρ x).mulVec (WithLp.ofLp w₂)) + onesVec n) =
      -(ρ * ⟪x, w₁ - w₂⟫_ℝ) • x := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := congrFun (A1_mulVec ρ x w₁) i; have h2 := congrFun (A1_mulVec ρ x w₂) i
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    change ((A1 ρ x).mulVec (WithLp.ofLp w₁)) i + onesVec n i -
      (((A1 ρ x).mulVec (WithLp.ofLp w₂)) i + onesVec n i) = -(ρ * ⟪x, w₁ - w₂⟫_ℝ) * x i
    rw [h1, h2, inner_sub_right]; ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hρ]
  calc ρ * |⟪x, w₁ - w₂⟫_ℝ| * ‖x‖ ≤ ρ * (‖x‖ * ‖w₁ - w₂‖) * ‖x‖ := by
        gcongr; exact abs_real_inner_le_norm x (w₁ - w₂)
    _ = (ρ * ‖x‖ ^ 2) * ‖w₁ - w₂‖ := by ring

private lemma continuous_A1_mulVec (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 ((A1 ρ x).mulVec (WithLp.ofLp w))) := by
  rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦
      WithLp.toLp 2 ((A1 ρ x).mulVec (WithLp.ofLp w))) = fun w ↦ -(ρ * ⟪x, w⟫_ℝ) • x from by
    ext w i; simpa using congrFun (A1_mulVec ρ x w) i]
  have hinner : Continuous (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪x, w⟫_ℝ) :=
    continuous_const.inner continuous_id
  fun_prop

private lemma continuous_projGradStepH1 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (projGradStepH1 ρ x) :=
  (Optimization.continuous_metricProj (unitBallMonotone n)).comp <| continuous_id.sub
    ((continuous_const (y := 1 / (2 * ρ * ‖x‖ ^ 2))).smul
      ((continuous_A1_mulVec ρ x).add continuous_const))

/-- Global finite-length convergence of the projected-gradient iteration via nonsmooth
Kurdyka–Łojasiewicz descent (`TauCeti.summable_norm_sub_and_tendsto_of_kl_descent`). -/
theorem projGradSeqH1_converges {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin n)}
    (hx0 : x ≠ 0) (w0 : EuclideanSpace ℝ (Fin n)) :
    Summable (fun k ↦ ‖projGradSeqH1 ρ x w0 (k + 1) - projGradSeqH1 ρ x w0 k‖) ∧
      ∃ wStar ∈ unitBallMonotone n,
        Tendsto (projGradSeqH1 ρ x w0) atTop (𝓝 wStar) ∧
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∈
          VariationalAnalysis.limitingSubdiff (h1BallERealObj ρ x) wStar ∧
        projGradStepH1 ρ x wStar = wStar := by
  let z : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ projGradSeqH1 ρ x w0 (k + 1)
  let φ : EuclideanSpace ℝ (Fin n) → EReal := h1BallERealObj ρ x
  let g : EuclideanSpace ℝ (Fin n) → EReal := VariationalAnalysis.charIndicator (unitBallMonotone n)
  let h : EuclideanSpace ℝ (Fin n) → ℝ := sphereQuadObj (A1 ρ x) (onesVec n)
  let gh : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w ↦ WithLp.toLp 2 ((A1 ρ x).mulVec (WithLp.ofLp w)) + onesVec n
  let L : ℝ := ρ * ‖x‖ ^ 2; let α : ℝ := 1 / (2 * L)
  have hL_pos : 0 < L := mul_pos hρ (sq_pos_of_pos (norm_pos_iff.mpr hx0))
  have hα_pos : 0 < α := one_div_pos.mpr (mul_pos two_pos hL_pos)
  have hbot_φ : ∀ w, φ w ≠ ⊥ := fun w ↦
    EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩
  have hbot_g : ∀ w, g w ≠ ⊥ := fun w ↦ VariationalAnalysis.charIndicator_ne_bot _ _
  have hbdd : Bornology.IsBounded (Set.range z) :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).subset <| by
      rintro _ ⟨k, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using
        (show ‖z k‖ ≤ 1 from (projGradSeqH1_succ_mem_unitBallMonotone ρ x w0 k).1)
  have htop : ∀ k, φ (z k) ≠ ⊤ := fun k ↦ by
    dsimp only [φ, h1BallERealObj]
    rw [VariationalAnalysis.charIndicator_of_mem
      (projGradSeqH1_succ_mem_unitBallMonotone ρ x w0 k), add_zero]
    exact EReal.coe_ne_top _
  have hz_step : ∀ k, z (k + 1) ∈ TauCeti.moreauYosidaResolvent g (Real.toNNReal α)
      (z k - α • gh (z k)) := fun k ↦ by
    rw [moreauYosidaResolvent_charIndicator_eq_singleton_metricProj
      (unitBallMonotone_nonempty n) (isClosed_unitBallMonotone n) (convex_unitBallMonotone n)
      (Real.toNNReal_pos.mpr hα_pos), Set.mem_singleton_iff,
      show α = 1 / (2 * ρ * ‖x‖ ^ 2) by dsimp [α, L]; ring]
    rfl
  have hH1 : ∃ a > (0 : ℝ), ∀ k,
      φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k) := by
    refine ⟨L / 2, half_pos hL_pos, fun k ↦ ?_⟩
    have hsmooth : h (z (k + 1)) ≤ h (z k) + ⟪gh (z k), z (k + 1) - z k⟫_ℝ +
        L / 2 * ‖z (k + 1) - z k‖ ^ 2 := by
      have htaylor := sphereQuadObj_sub_eq_add_quad (isHermitian_A1 ρ x) (onesVec n)
        (z k) (z (k + 1))
      rw [dotProduct_A1_mulVec] at htaylor
      have h1 : (1 / 2 : ℝ) * -(ρ * ⟪x, z (k + 1) - z k⟫_ℝ ^ 2) ≤ 0 := by
        have := mul_nonneg hρ.le (sq_nonneg ⟪x, z (k + 1) - z k⟫_ℝ); linarith
      linarith [mul_nonneg (half_pos hL_pos).le (sq_nonneg ‖z (k + 1) - z k‖)]
    have hdec := PaperLib.Optimization.apply_add_le_sub_of_mem_moreauYosidaResolvent hα_pos hbot_g
      hsmooth (hz_step k)
    rwa [show 1 / α - L = L by dsimp [α]; field_simp [hL_pos.ne']; ring] at hdec
  have hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ ξ ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)),
        ‖ξ‖ ≤ b * ‖z (k + 1) - z k‖ := by
    refine ⟨3 * L, mul_pos (by norm_num) hL_pos, fun k ↦ ?_⟩
    have htop_g : g (z (k + 1)) ≠ ⊤ := by
      dsimp only [g]
      rw [VariationalAnalysis.charIndicator_of_mem
        (projGradSeqH1_succ_mem_unitBallMonotone ρ x w0 (k + 1))]
      exact EReal.zero_ne_top
    have hsub_g := PaperLib.Optimization.toDual_prox_mem_limitingSubdiff hα_pos hbot_g htop_g
      (hz_step k)
    let ξ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _
      ((1 / α) • (z k - z (k + 1)) + (gh (z (k + 1)) - gh (z k)))
    have hcont_fderiv : ContinuousAt (fderiv ℝ h) (z (k + 1)) := by
      rw [show fderiv ℝ h = fun w ↦ InnerProductSpace.toDual ℝ _ (gh w) from
        funext fun w ↦ (hasFDerivAt_sphereQuadObj_A1 ρ x w).fderiv]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.continuousAt.comp
        ((continuous_A1_mulVec ρ x).add continuous_const).continuousAt
    have hξ_mem : ξ ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)) := by
      rw [show φ = fun w ↦ g w + (h w : EReal) from funext fun w ↦ add_comm _ _,
        VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
          (hasFDerivAt_sphereQuadObj_A1 ρ x (z (k + 1)))
          (Eventually.of_forall fun w ↦ (hasFDerivAt_sphereQuadObj_A1 ρ x w).differentiableAt)
          hcont_fderiv]
      rwa [show ξ - InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gh (z (k + 1))) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            ((1 / α) • (z k - z (k + 1)) - gh (z k)) from by rw [← map_sub]; congr 1; abel]
    have hnorm_ξ : ‖ξ‖ ≤ (3 * L) * ‖z (k + 1) - z k‖ := by
      rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).norm_map _]
      have htri := norm_add_le ((1 / α) • (z k - z (k + 1))) (gh (z (k + 1)) - gh (z k))
      have hterm1 : ‖(1 / α) • (z k - z (k + 1))‖ = (2 * L) * ‖z (k + 1) - z k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hα_pos.le), norm_sub_rev,
          show 1 / α = 2 * L by dsimp [α]; field_simp [hL_pos.ne']]
      linarith [grad_sphereQuadObj_A1_lipschitz hρ x (z (k + 1)) (z k)]
    exact ⟨ξ, hξ_mem, hnorm_ξ⟩
  have hH3 : ∀ (w : EuclideanSpace ℝ (Fin n)) (σ : ℕ → ℕ), StrictMono σ →
      Tendsto (z ∘ σ) atTop (𝓝 w) →
      φ w ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ w).toReal) := by
    intro w σ _ hσ_lim
    have hw_mem : w ∈ unitBallMonotone n := (isClosed_unitBallMonotone n).mem_of_tendsto hσ_lim
      (Eventually.of_forall fun j ↦ projGradSeqH1_succ_mem_unitBallMonotone ρ x w0 (σ j))
    have hφw : φ w = (h w : EReal) := by
      dsimp [φ, h1BallERealObj]; rw [VariationalAnalysis.charIndicator_of_mem hw_mem, add_zero]
    have hφz : ∀ j, (φ (z (σ j))).toReal = h (z (σ j)) := fun j ↦ by
      dsimp [φ, h1BallERealObj]
      rw [VariationalAnalysis.charIndicator_of_mem
        (projGradSeqH1_succ_mem_unitBallMonotone ρ x w0 (σ j)), add_zero, EReal.toReal_coe]
    have hcont_h : Continuous h := by
      rw [show h = fun v : EuclideanSpace ℝ (Fin n) ↦ -(ρ / 2) * ⟪x, v⟫_ℝ ^ 2 + ∑ i : Fin n, v i
        from funext (sphereQuadObj_A1_eq ρ x)]
      have hinner : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪x, v⟫_ℝ) :=
        continuous_const.inner continuous_id
      have hcoord : ∀ i : Fin n, Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) :=
        fun i ↦ PiLp.continuous_apply 2 _ i
      fun_prop
    refine ⟨by rw [hφw]; exact EReal.coe_ne_top _, ?_⟩
    rw [hφw, EReal.toReal_coe]
    exact (hcont_h.continuousAt.tendsto.comp hσ_lim).congr fun j ↦ (hφz j).symm
  obtain ⟨_, _, hsumm_z, wStar, hwStar_lim, hwStar_crit⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent hbot_φ
      (isSubdiffKLFun_h1BallERealObj ρ x) hbdd htop hH1 hH2 hH3
  have hwStar_mem : wStar ∈ unitBallMonotone n := (isClosed_unitBallMonotone n).mem_of_tendsto
    hwStar_lim (Eventually.of_forall fun k ↦ projGradSeqH1_succ_mem_unitBallMonotone ρ x w0 k)
  have hseq_lim : Tendsto (projGradSeqH1 ρ x w0) atTop (𝓝 wStar) :=
    (tendsto_add_atTop_iff_nat 1).mp hwStar_lim
  have hfix : projGradStepH1 ρ x wStar = wStar := tendsto_nhds_unique
    ((continuous_projGradStepH1 ρ x).continuousAt.tendsto.comp hseq_lim) hwStar_lim
  refine ⟨(summable_nat_add_iff 1).mp hsumm_z, wStar, hwStar_mem, hseq_lim, hwStar_crit, hfix⟩

end ProjectedGradientConvergence

/-! ### 4. Algorithm 2 (`alg:prox_h1`) and concrete witnesses -/

section Algorithm2AndWitnesses

/-- Exact optimization version of the reduced convex-domain quadratic proximal algorithm for
`hpEReal 1`. -/
noncomputable def algProxH1Exact {n : ℕ} (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let p := (exists_signedPerm_mem_monotoneCone x).choose
  let y := signedPermAct p x
  let m := posCoordCountH1 y
  if m = 0 then 0
  else
    let xTilde := trimPrefixH1 m y
    let wTilde := (exists_isMinOn_sphereQuadObj_A1_ball ρ xTilde).choose
    let wStar := padTailH1 n wTilde
    signedPermAct p⁻¹ (⟪y, wStar⟫_ℝ • wStar)

/-- Definitional unfolding of `algProxH1Exact`. -/
lemma algProxH1Exact_def {n : ℕ} (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    algProxH1Exact ρ x =
      let p := (exists_signedPerm_mem_monotoneCone x).choose
      let y := signedPermAct p x; let m := posCoordCountH1 y
      if m = 0 then 0 else
        let xTilde := trimPrefixH1 m y
        let wStar := padTailH1 n (exists_isMinOn_sphereQuadObj_A1_ball ρ xTilde).choose
        signedPermAct p⁻¹ (⟪y, wStar⟫_ℝ • wStar) := rfl

private lemma signedPerm_padTailH1_mem_proxOp {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ (Fin n)} (p : SignedPerm n)
    (hy_mono : signedPermAct p x ∈ monotoneCone n)
    (hm_ne : posCoordCountH1 (signedPermAct p x) ≠ 0)
    (wTilde : EuclideanSpace ℝ (Fin (posCoordCountH1 (signedPermAct p x))))
    (hwTilde_mem : wTilde ∈ unitBallMonotone (posCoordCountH1 (signedPermAct p x)))
    (hwTilde_min : IsMinOn
      (sphereQuadObj (A1 ρ (trimPrefixH1 (posCoordCountH1 (signedPermAct p x))
        (signedPermAct p x))) (onesVec (posCoordCountH1 (signedPermAct p x))))
      (unitBallMonotone (posCoordCountH1 (signedPermAct p x))) wTilde) :
    signedPermAct p⁻¹ (⟪signedPermAct p x, padTailH1 n wTilde⟫_ℝ • padTailH1 n wTilde) ∈
      proxOp (hpEReal 1) (1 / ρ) x := by
  let y := signedPermAct p x; let m := posCoordCountH1 y
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne
  have hm_le : m ≤ n := posCoordCountH1_le y
  have : NeZero m := ⟨hm_ne⟩
  let xTilde := trimPrefixH1 m y
  have huTilde_mem : (⟪xTilde, wTilde⟫_ℝ • wTilde) ∈ proxOp (hpEReal 1) (1 / ρ) xTilde :=
    inner_smul_mem_proxOp_h1_of_isMinOn_ball hρ (trimPrefixH1_mem_monotoneCone hm_le hy_mono)
      (trimPrefixH1_posCoordCountH1_pos hy_mono _) hwTilde_mem hwTilde_min
  have hpad_eq : ⟪y, padTailH1 n wTilde⟫_ℝ • padTailH1 n wTilde =
      padTailH1 n (⟪xTilde, wTilde⟫_ℝ • wTilde) := by
    rw [inner_padTailH1 hm_le y wTilde]; ext i; by_cases hi : i.val < m
    · rw [PiLp.smul_apply, smul_eq_mul, padTailH1_apply_lt wTilde hi,
        padTailH1_apply_lt (⟪xTilde, wTilde⟫_ℝ • wTilde) hi, PiLp.smul_apply, smul_eq_mul]
    · rw [PiLp.smul_apply, smul_eq_mul, padTailH1_apply_ge wTilde (not_lt.mp hi),
        padTailH1_apply_ge _ (not_lt.mp hi), mul_zero]
  have hy_mem : (⟪y, padTailH1 n wTilde⟫_ℝ • padTailH1 n wTilde) ∈
      proxOp (hpEReal 1) (1 / ρ) y := by
    rw [hpad_eq]
    exact (mem_proxOp_h1_iff_padTailH1 hρ hy_mono
      (fun h0 ↦ hm_ne ((posCoordCountH1_eq_zero_iff hy_mono).mpr h0))
      hm_pos hm_le (fun _ hi ↦ eq_zero_of_posCoordCountH1_le hy_mono hi) _).mpr
      ⟨⟪xTilde, wTilde⟫_ℝ • wTilde, huTilde_mem, rfl⟩
  exact (proxOp_signedPermInvariant (isSignedPermInvariant_hpEReal 1 n) p
    (one_div_pos.mpr hρ)).mpr (by simpa [y] using hy_mem)

/-- Unconditional correctness of `algProxH1Exact`: for all `ρ > 0` and `x`, `algProxH1Exact ρ x`
lies in `proxOp (hpEReal 1) (1 / ρ) x`. -/
theorem algProxH1Exact_mem_proxOp {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin n)) :
    algProxH1Exact ρ x ∈ proxOp (hpEReal 1) (1 / ρ) x := by
  dsimp only [algProxH1Exact]
  by_cases hm : posCoordCountH1 (signedPermAct (exists_signedPerm_mem_monotoneCone x).choose x) = 0
  · rw [ite_eq_left hm]
    have hy0 := (posCoordCountH1_eq_zero_iff
      (exists_signedPerm_mem_monotoneCone x).choose_spec).mp hm
    rw [signedPermAct_injective _ (hy0.trans (signedPermAct_zero _).symm), proxOp_h1_zero_eq hρ]
    exact Set.mem_singleton 0
  · rw [ite_eq_right hm]
    have hwTilde_spec := (exists_isMinOn_sphereQuadObj_A1_ball ρ (trimPrefixH1
      (posCoordCountH1 (signedPermAct (exists_signedPerm_mem_monotoneCone x).choose x))
      (signedPermAct (exists_signedPerm_mem_monotoneCone x).choose x))).choose_spec
    exact signedPerm_padTailH1_mem_proxOp hρ (exists_signedPerm_mem_monotoneCone x).choose
      (exists_signedPerm_mem_monotoneCone x).choose_spec hm _ hwTilde_spec.1 hwTilde_spec.2

/-- Projected-gradient limit version of the reduced convex-domain proximal algorithm for
`hpEReal 1`, using the limit of `projGradSeqH1` on `trimPrefixH1 m y` from `trimPrefixH1 m w0`. -/
noncomputable def algProxH1 {n : ℕ} (ρ : ℝ) (x w0 : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let p := (exists_signedPerm_mem_monotoneCone x).choose
  let y := signedPermAct p x
  let m := posCoordCountH1 y
  if m = 0 then 0
  else
    let xTilde := trimPrefixH1 m y
    let wTilde := Filter.limUnder Filter.atTop (projGradSeqH1 ρ xTilde (trimPrefixH1 m w0))
    let wStar := padTailH1 n wTilde
    signedPermAct p⁻¹ (⟪y, wStar⟫_ℝ • wStar)

/-- Definitional unfolding of `algProxH1`. -/
lemma algProxH1_def {n : ℕ} (ρ : ℝ) (x w0 : EuclideanSpace ℝ (Fin n)) :
    algProxH1 ρ x w0 =
      let p := (exists_signedPerm_mem_monotoneCone x).choose
      let y := signedPermAct p x; let m := posCoordCountH1 y
      if m = 0 then 0 else
        let seq := projGradSeqH1 ρ (trimPrefixH1 m y) (trimPrefixH1 m w0)
        let wStar := padTailH1 n (Filter.limUnder Filter.atTop seq)
        signedPermAct p⁻¹ (⟪y, wStar⟫_ℝ • wStar) := rfl

/-- Convergence of the inner projected-gradient iteration in `algProxH1`. -/
theorem algProxH1_inner_tendsto {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (x w0 : EuclideanSpace ℝ (Fin n)) (hx0 : x ≠ 0) :
    let p := (exists_signedPerm_mem_monotoneCone x).choose
    let y := signedPermAct p x; let m := posCoordCountH1 y; let xTilde := trimPrefixH1 m y
    let seq := projGradSeqH1 ρ xTilde (trimPrefixH1 m w0)
    let wTilde := Filter.limUnder Filter.atTop seq
    0 < m ∧ wTilde ∈ unitBallMonotone m ∧ Tendsto seq atTop (𝓝 wTilde) ∧
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (h1BallERealObj ρ xTilde) wTilde ∧
      projGradStepH1 ρ xTilde wTilde = wTilde := by
  intro p y m xTilde seq wTilde
  have hy_mono : y ∈ monotoneCone n := (exists_signedPerm_mem_monotoneCone x).choose_spec
  have hy0 : y ≠ 0 := fun h0 ↦
    hx0 (signedPermAct_injective p (h0.trans (signedPermAct_zero p).symm))
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun hm ↦ hy0 ((posCoordCountH1_eq_zero_iff hy_mono).mp hm)
  obtain ⟨_, wStar, hwStar_mem, hwStar_lim, hwStar_crit, hwStar_fix⟩ :=
    projGradSeqH1_converges hρ (trimPrefixH1_posCoordCountH1_ne_zero hy_mono hm_pos)
      (trimPrefixH1 m w0)
  have hlim_eq : wTilde = wStar := Filter.Tendsto.limUnder_eq hwStar_lim
  refine ⟨hm_pos, hlim_eq ▸ hwStar_mem, hlim_eq ▸ hwStar_lim, hlim_eq ▸ hwStar_crit,
    hlim_eq ▸ hwStar_fix⟩

/-- Soundness of `algProxH1`: whenever the projected-gradient limit `wTilde` on
`unitBallMonotone m` achieves global optimality (vacuously when `x = 0`),
`algProxH1 ρ x w0 ∈ proxOp (hpEReal 1) (1 / ρ) x`. -/
theorem algProxH1_mem_proxOp {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (x w0 : EuclideanSpace ℝ (Fin n))
    (hmin : let p := (exists_signedPerm_mem_monotoneCone x).choose
      let y := signedPermAct p x; let m := posCoordCountH1 y
      0 < m → IsMinOn (sphereQuadObj (A1 ρ (trimPrefixH1 m y)) (onesVec m))
        (unitBallMonotone m) (Filter.limUnder Filter.atTop
          (projGradSeqH1 ρ (trimPrefixH1 m y) (trimPrefixH1 m w0)))) :
    algProxH1 ρ x w0 ∈ proxOp (hpEReal 1) (1 / ρ) x := by
  dsimp only [algProxH1]
  by_cases hm : posCoordCountH1 (signedPermAct (exists_signedPerm_mem_monotoneCone x).choose x) = 0
  · rw [ite_eq_left hm]
    have hy0 := (posCoordCountH1_eq_zero_iff
      (exists_signedPerm_mem_monotoneCone x).choose_spec).mp hm
    rw [signedPermAct_injective _ (hy0.trans (signedPermAct_zero _).symm), proxOp_h1_zero_eq hρ]
    exact Set.mem_singleton 0
  · rw [ite_eq_right hm]
    have hy_ne : signedPermAct (exists_signedPerm_mem_monotoneCone x).choose x ≠ 0 :=
      fun h0 ↦ hm ((posCoordCountH1_eq_zero_iff
        (exists_signedPerm_mem_monotoneCone x).choose_spec).mpr h0)
    obtain ⟨hm_pos, hwTilde_mem, _, _, _⟩ :=
      algProxH1_inner_tendsto hρ x w0 fun h0 ↦ hy_ne (by simp [h0])
    exact signedPerm_padTailH1_mem_proxOp hρ (exists_signedPerm_mem_monotoneCone x).choose
      (exists_signedPerm_mem_monotoneCone x).choose_spec hm _ hwTilde_mem (hmin hm_pos)

/-- Positive benchmark witness: for `x = (3, 0, 0)` and `ρ = 1`, `posCoordCountH1 x = 1`,
`algProxH1Exact 1 x` lies in `proxOp (hpEReal 1) 1 x`, and initializing `algProxH1` at
`w0 = (1, 0, 0)` converges in one step to `x ∈ proxOp (hpEReal 1) 1 x`. -/
theorem witness_fin3_zero_tail_proxOp :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 0, 0]
    let w0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    posCoordCountH1 x = 1 ∧ algProxH1Exact 1 x ∈ proxOp (hpEReal 1) 1 x ∧
      algProxH1 1 x w0 = x ∧ x ∈ proxOp (hpEReal 1) 1 x := by
  intro x w0
  have hx_mono : x ∈ monotoneCone 3 := ⟨fun i ↦ by fin_cases i <;> simp [x],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢⟩
  have hm : posCoordCountH1 x = 1 := by
    refine le_antisymm ?_ (Nat.succ_le_of_lt ((lt_posCoordCountH1_iff hx_mono 0).mpr (by simp [x])))
    by_contra hgt; push Not at hgt
    have h1 : (1 : Fin 3).val < posCoordCountH1 x := hgt
    rw [lt_posCoordCountH1_iff hx_mono 1] at h1; simp [x] at h1
  have hx_prox : x ∈ proxOp (hpEReal 1) 1 x := by
    rw [show (1 : ℝ) = 1 / 1 by norm_num, mem_proxOp_inv_iff one_pos, isMinOn_univ_iff]
    intro v; change wrdF (hpEReal 1) 1 x x ≤ wrdF (hpEReal 1) 1 x v
    have hx_ne : x ≠ 0 := fun h0 ↦ absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0)
      (by simp [x])
    have hx_h1 : hpFun 1 x = 1 := by
      rw [hpFun_ne_zero 1 hx_ne, pow_one, EuclideanSpace.l1Norm_def, EuclideanSpace.norm_eq,
        Fin.sum_univ_three, Fin.sum_univ_three]; simp [x]
    rw [wrdF_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, zero_add,
      hpEReal_def, hx_h1, EReal.coe_one]
    by_cases hv : v = 0
    · rw [hv, wrdF_def, hpEReal_def, hpFun_zero, zero_sub, norm_neg, EReal.coe_zero, add_zero,
        ← EReal.coe_one, EReal.coe_le_coe_iff, show ‖x‖ ^ 2 = 9 by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
          change (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 9; simp [x]; norm_num]; norm_num
    · calc (1 : EReal) ≤ ((hpFun 1 v : ℝ) : EReal) := by
            exact_mod_cast one_le_hpFun_of_ne_zero 1 hv
        _ = 0 + hpEReal 1 v := (zero_add _).symm
        _ ≤ ((1 / 2 * ‖v - x‖ ^ 2 : ℝ) : EReal) + hpEReal 1 v :=
          add_le_add (EReal.coe_nonneg.mpr (mul_nonneg (by norm_num) (sq_nonneg _))) le_rfl
  have hexact : algProxH1Exact 1 x ∈ proxOp (hpEReal 1) 1 x := by
    simpa using algProxH1Exact_mem_proxOp (n := 3) one_pos x
  have halg : algProxH1 1 x w0 = x := by
    dsimp only [algProxH1]; set p := (exists_signedPerm_mem_monotoneCone x).choose
    have hp_mono : signedPermAct p x ∈ monotoneCone 3 :=
      (exists_signedPerm_mem_monotoneCone x).choose_spec
    let y := signedPermAct p x
    have hy_perm : ∀ i, ∃ j, y i = |x j| := fun i ↦ ⟨p.perm⁻¹ i, by
      rw [← abs_of_nonneg (hp_mono.1 i)]
      change |(if p.sign (p.perm⁻¹ i) then (-1 : ℝ) else 1) * x (p.perm⁻¹ i)| = |x (p.perm⁻¹ i)|
      rw [abs_mul, show |(if p.sign (p.perm⁻¹ i) then (-1 : ℝ) else 1)| = 1 by
        split_ifs <;> norm_num, one_mul]⟩
    have hy_eq_x : y = x := by
      have hy_abs : |y 0| + |y 1| + |y 2| = 3 := by
        simpa [y, x, EuclideanSpace.l1Norm_def, Fin.sum_univ_three] using l1Norm_signedPermAct p x
      have hy_l1 : y 0 + y 1 + y 2 = 3 := by
        rwa [abs_of_nonneg (hp_mono.1 0), abs_of_nonneg (hp_mono.1 1),
          abs_of_nonneg (hp_mono.1 2)] at hy_abs
      have hy0_eq : y 0 = 3 := by
        obtain ⟨j, hj⟩ := hy_perm 0; fin_cases j
        · simpa [x] using hj
        · exfalso; have hy0 : y 0 = 0 := by simpa [x] using hj
          linarith [hp_mono.1 1, hp_mono.1 2, hp_mono.2 0 1 (by decide), hp_mono.2 0 2 (by decide)]
        · exfalso; have hy0 : y 0 = 0 := by simpa [x] using hj
          linarith [hp_mono.1 1, hp_mono.1 2, hp_mono.2 0 1 (by decide), hp_mono.2 0 2 (by decide)]
      ext i; fin_cases i <;> simp [x, hy0_eq] <;> linarith [hp_mono.1 1, hp_mono.1 2]
    have hm_y : posCoordCountH1 y = 1 := by rw [hy_eq_x, hm]
    have hstep_fix : ∀ k, projGradSeqH1 1 (trimPrefixH1 (posCoordCountH1 y) y)
        (trimPrefixH1 (posCoordCountH1 y) w0) k = onesVec (posCoordCountH1 y) := by
      intro k; induction k with
      | zero =>
        ext i; have hi0 : i.val = 0 := by have := i.isLt; omega
        have hi_lt : i.val < 3 := i.isLt.trans_le (posCoordCountH1_le y)
        rw [projGradSeqH1_zero, trimPrefixH1_apply_lt w0 hi_lt, onesVec_apply,
          show (⟨i.val, hi_lt⟩ : Fin 3) = 0 from Fin.ext hi0]; simp [w0]
      | succ k ih =>
        rw [projGradSeqH1_succ, ih, projGradStepH1_def]; symm
        rw [Optimization.eq_metricProj_iff (unitBallMonotone_nonempty _)
          (isClosed_unitBallMonotone _) (convex_unitBallMonotone _)]
        refine ⟨⟨by rw [mem_unitBall_iff, norm_onesVec, hm_y]; norm_num,
          ⟨fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩⟩, fun v hv ↦ ?_⟩
        rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
        refine Finset.sum_nonpos fun i _ ↦ ?_
        have hi0 : i.val = 0 := by have := i.isLt; omega
        have hi_lt : i.val < 3 := i.isLt.trans_le (posCoordCountH1_le y)
        have huniv : (Finset.univ : Finset (Fin (posCoordCountH1 y))) = {i} := by
          ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Fin.ext (by have := j.isLt; omega)
        have hy_i : trimPrefixH1 (posCoordCountH1 y) y i = 3 := by
          rw [trimPrefixH1_apply_lt y hi_lt]
          have heq := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z ⟨i.val, hi_lt⟩) hy_eq_x
          rw [heq, show (⟨i.val, hi_lt⟩ : Fin 3) = 0 from Fin.ext hi0]; simp [x]
        have hnorm_xT : ‖trimPrefixH1 (posCoordCountH1 y) y‖ ^ 2 = 9 := by
          rw [EuclideanSpace.real_norm_sq_eq, huniv, Finset.sum_singleton, hy_i]; norm_num
        have hinner_xy :
            ⟪trimPrefixH1 (posCoordCountH1 y) y, onesVec (posCoordCountH1 y)⟫_ℝ = 3 := by
          rw [inner_onesVec_right, huniv, Finset.sum_singleton, hy_i]
        have hA_i : ((A1 1 (trimPrefixH1 (posCoordCountH1 y) y)).mulVec
            (WithLp.ofLp (onesVec (posCoordCountH1 y)))) i = -9 := by
          have h := congrFun
            (A1_mulVec 1 (trimPrefixH1 (posCoordCountH1 y) y) (onesVec (posCoordCountH1 y))) i
          simp only [Pi.smul_apply, smul_eq_mul] at h; rw [h, hinner_xy, hy_i]; norm_num
        have hterm : ((onesVec (posCoordCountH1 y) -
            (1 / (2 * 1 * ‖trimPrefixH1 (posCoordCountH1 y) y‖ ^ 2)) •
              (WithLp.toLp 2 ((A1 1 (trimPrefixH1 (posCoordCountH1 y) y)).mulVec
                (WithLp.ofLp (onesVec (posCoordCountH1 y)))) + onesVec (posCoordCountH1 y))) -
            onesVec (posCoordCountH1 y)) i = 4 / 9 := by
          change (onesVec _ i - 1 / (2 * 1 * ‖trimPrefixH1 _ y‖ ^ 2) *
            (((A1 1 (trimPrefixH1 _ y)).mulVec (WithLp.ofLp (onesVec _))) i +
              onesVec _ i)) - onesVec _ i = 4 / 9
          rw [hA_i, onesVec_apply, hnorm_xT]; norm_num
        change (v i - onesVec (posCoordCountH1 y) i) * _ ≤ 0; rw [hterm]
        have hvi_le : v i ≤ 1 := by
          have hb := hv.1; rw [mem_unitBall_iff] at hb
          exact le_trans ((abs_le.mp (EuclideanSpace.abs_apply_le_pi_norm v i)).2.trans
            (EuclideanSpace.pi_norm_le_norm v)) hb
        rw [onesVec_apply]; nlinarith
    have hlim : Filter.limUnder Filter.atTop
        (projGradSeqH1 1 (trimPrefixH1 (posCoordCountH1 y) y)
          (trimPrefixH1 (posCoordCountH1 y) w0)) = onesVec (posCoordCountH1 y) :=
      Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr fun k ↦ (hstep_fix k).symm)
    rw [ite_eq_right (by rw [hm_y]; exact one_ne_zero), hlim]
    have hpad_eq : padTailH1 3 (onesVec (posCoordCountH1 y)) = w0 := by
      ext i; fin_cases i
      · rw [padTailH1_apply_lt _ (by simp [hm_y]), onesVec_apply]; simp [w0]
      · rw [padTailH1_apply_ge _ (by simp [hm_y])]; simp [w0]
      · rw [padTailH1_apply_ge _ (by simp [hm_y])]; simp [w0]
    have hinner_yw : ⟪y, w0⟫_ℝ = 3 := by
      rw [hy_eq_x, PiLp.inner_apply, Fin.sum_univ_three]
      change w0 0 * x 0 + w0 1 * x 1 + w0 2 * x 2 = 3; simp [x, w0]
    have hsmul_eq : ⟪y, w0⟫_ℝ • w0 = y := by
      rw [hinner_yw, hy_eq_x]; ext i; fin_cases i <;> simp [x, w0]
    rw [hpad_eq, hsmul_eq]; exact signedPermAct_inv_cancel p x
  exact ⟨hm, hexact, halg, hx_prox⟩

/-- Sharpness witness for `algProxH1_mem_proxOp`: initializing `projGradSeqH1` at `w0 = 0` yields
the constant sequence `0`, so for `x = (10, 10)` and `ρ = 1`, `algProxH1 1 x 0 = 0` is stationary
yet lies outside `proxOp (hpEReal 1) 1 x`. -/
theorem witness_projGrad_zero_trapped :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 10]
    (∀ (n : ℕ) {ρ : ℝ}, 0 < ρ → ∀ z : EuclideanSpace ℝ (Fin n), projGradStepH1 ρ z 0 = 0) ∧
    algProxH1 1 x 0 = 0 ∧ 0 ∉ proxOp (hpEReal 1) 1 x := by
  intro x
  have hstep0 : ∀ (n : ℕ) {ρ : ℝ}, 0 < ρ → ∀ z : EuclideanSpace ℝ (Fin n),
      projGradStepH1 ρ z 0 = 0 := fun n ρ hρ z ↦ by
    rw [projGradStepH1_def]; symm
    rw [Optimization.eq_metricProj_iff (unitBallMonotone_nonempty n) (isClosed_unitBallMonotone n)
      (convex_unitBallMonotone n)]
    refine ⟨⟨mem_unitBall_iff.mpr (by norm_num), zero_mem_monotoneCone n⟩, fun v hv ↦ ?_⟩
    have hA0 : (A1 ρ z).mulVec (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n))) = 0 := by
      ext i; rw [A1_mulVec, inner_zero_right, mul_zero, neg_zero, zero_smul, Pi.zero_apply]
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have hsum : ∑ i : Fin n, (v - (0 : EuclideanSpace ℝ (Fin n))) i *
        ((0 : EuclideanSpace ℝ (Fin n)) - (1 / (2 * ρ * ‖z‖ ^ 2)) •
          (WithLp.toLp 2 ((A1 ρ z).mulVec (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n)))) +
            onesVec n) - (0 : EuclideanSpace ℝ (Fin n))) i =
        -(1 / (2 * ρ * ‖z‖ ^ 2)) * ∑ i : Fin n, v i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (v i - 0) * (0 - (1 / (2 * ρ * ‖z‖ ^ 2)) *
        (((A1 ρ z).mulVec (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin n)))) i + onesVec n i) - 0) =
        -(1 / (2 * ρ * ‖z‖ ^ 2)) * v i
      rw [hA0, Pi.zero_apply, onesVec_apply]; ring
    change ∑ i : Fin n, (v - 0) i * _ ≤ 0; rw [hsum]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (Finset.sum_nonneg fun i _ ↦ hv.2.1 i)
  have halg0 : algProxH1 1 x 0 = 0 := by
    dsimp only [algProxH1]; set p := (exists_signedPerm_mem_monotoneCone x).choose
    let y := signedPermAct p x; let m := posCoordCountH1 y
    by_cases hm : m = 0
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      have hseq0 : ∀ k, projGradSeqH1 1 (trimPrefixH1 m y) (trimPrefixH1 m 0) k = 0 := fun k ↦ by
        induction k with
        | zero => ext i; rw [projGradSeqH1_zero,
            trimPrefixH1_apply_lt 0 (i.isLt.trans_le (posCoordCountH1_le y))]; rfl
        | succ k ih => rw [projGradSeqH1_succ, ih, hstep0 m one_pos]
      have hlim0 : Filter.limUnder Filter.atTop
          (projGradSeqH1 1 (trimPrefixH1 m y) (trimPrefixH1 m 0)) = 0 :=
        Filter.Tendsto.limUnder_eq (tendsto_const_nhds.congr fun k ↦ (hseq0 k).symm)
      rw [hlim0, (padTailH1_eq_zero_iff (posCoordCountH1_le y) 0).mpr rfl,
        inner_zero_right, zero_smul, signedPermAct_zero]
  have hnot_prox : 0 ∉ proxOp (hpEReal 1) 1 x := fun h0 ↦ by
    rw [show (1 : ℝ) = 1 / 1 by norm_num, mem_proxOp_inv_iff one_pos, isMinOn_univ_iff] at h0
    have hle := h0 x; change wrdF (hpEReal 1) 1 x 0 ≤ wrdF (hpEReal 1) 1 x x at hle
    have hx_ne : x ≠ 0 := fun h0 ↦ absurd (congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0)
      (by simp [x])
    have hx_norm_sq : ‖x‖ ^ 2 = 200 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change (x 0) ^ 2 + (x 1) ^ 2 = 200; simp [x]; norm_num
    have hx_h1_le : hpFun 1 x ≤ 20 := by
      rw [hpFun_ne_zero 1 hx_ne, pow_one, EuclideanSpace.l1Norm_def, Fin.sum_univ_two,
        show |x 0| + |x 1| = 20 by simp [x]; norm_num]
      exact div_le_self (by norm_num) (by nlinarith [norm_nonneg x])
    rw [wrdF_def, wrdF_def, hpEReal_def, hpEReal_def, hpFun_zero, zero_sub, norm_neg,
      EReal.coe_zero, add_zero, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      EReal.coe_zero, zero_add, EReal.coe_le_coe_iff, hx_norm_sq] at hle
    linarith
  exact ⟨hstep0, halg0, hnot_prox⟩

end Algorithm2AndWitnesses

end Papers.arxiv_2404_00713
