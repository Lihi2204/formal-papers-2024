module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elizabeth Sattler,
"Hausdorff and box dimension bounds for subfractals induced by $S$-gap shifts",
arXiv:2403.15608 (v1), https://arxiv.org/abs/2403.15608v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.Normed.Order.GeneralizedLimit
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Subfractals of Bi-Lipschitz Iterated Function Systems and Shift-Invariant Banach Limits

This module formalizes the geometric and functional-analytic foundations for subfractals of
hyperbolic bi-Lipschitz iterated function systems on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`)
from Elizabeth Sattler, *"Hausdorff and box dimension bounds for subfractals induced by $S$-gap
shifts"* (`arXiv:2403.15608v1`):

1. **Hyperbolic bi-Lipschitz IFS and Open Set Condition**: two-branch bi-Lipschitz systems
   `Papers.arxiv_2403_15608.IsBiLipschitzIFS` on compact nonempty $\mathcal{K} \subseteq
   \mathbb{R}^d$ with ratios $0 < c_i \le \bar{c}_i < 1$, word-level distance/diameter bounds,
   drop-last nesting, and `Papers.arxiv_2403_15608.SatisfiesSubfractalOSC` with diameter
   positivity and prefix-incomparable open-cell disjointness.
2. **Coding map, full attractor, and subfractals**: `Papers.arxiv_2403_15608.ifsCodingMap` sending
   $\omega \in \{0, 1\}^{\mathbb{N}}$ to the unique point of $\bigcap_{n \ge 0}
   f_{\omega|_n}(\mathcal{K})$, Hausdorff convergence $d_{\mathrm{H}}(f_{\omega|_n}(\mathcal{K}),
   \{\pi(\omega)\}) \to 0$, shift-prepend equivariance, continuity and measurability,
   `Papers.arxiv_2403_15608.ifsAttractor`, and `Papers.arxiv_2403_15608.subfractal`.
3. **Word-composition benchmark on the middle-thirds Cantor IFS**: right-to-left composition
   `Papers.arxiv_2403_15608.reverseWordMap` ($f_{\omega_n} \circ \cdots \circ f_{\omega_1}$) on
   `Papers.arxiv_2403_15608.cantorIFS`, showing that alternating cylinder images stay at Hausdorff
   distance at least $1/3$ and fail to converge.
4. **Fractal dimension hierarchy**:
   $\dim_{\mathrm{H}}(E) \le \underline{\dim}_{\mathrm{B}}(E) \le \overline{\dim}_{\mathrm{B}}(E)$
   on $\mathbb{R}^d$ (`Papers.arxiv_2403_15608.dimH_le_lowerBoxDim_le_upperBoxDim`).
5. **Shift-invariant Banach limits**: the unilateral shift
   `Papers.arxiv_2403_15608.shiftBoundedSeq`
   on $\mathbb{N} \to_{\mathrm{b}} \mathbb{R}$, `Papers.arxiv_2403_15608.IsBanachLimit`, and
   `Papers.arxiv_2403_15608.exists_isBanachLimit` proved via Agnew--Morse sublinear Hahn--Banach
   extension over finite Cesàro shift averages.

## Main declarations

- `Papers.arxiv_2403_15608.IsBiLipschitzIFS`, `Papers.arxiv_2403_15608.SatisfiesSubfractalOSC`,
  `Papers.arxiv_2403_15608.IsBiLipschitzIFS.dist_wordMap_bounds`,
  `Papers.arxiv_2403_15608.IsBiLipschitzIFS.diam_image_wordMap_bounds`,
  `Papers.arxiv_2403_15608.IsBiLipschitzIFS.diam_ifsCell_bounds`,
  `Papers.arxiv_2403_15608.IsBiLipschitzIFS.diam_ifsCell_le_pow`,
  `Papers.arxiv_2403_15608.IsBiLipschitzIFS.ifsCell_dropLast_superset`,
  `Papers.arxiv_2403_15608.closure_subset_K_of_isCompact`,
  `Papers.arxiv_2403_15608.diam_pos_of_subfractalOSC_witness`,
  `Papers.arxiv_2403_15608.diam_closure_pos_of_subfractalOSC_witness`,
  `Papers.arxiv_2403_15608.disjoint_image_wordMap_of_not_isPrefix`.
- `Papers.arxiv_2403_15608.ifsCodingMap`, `Papers.arxiv_2403_15608.ifsAttractor`,
  `Papers.arxiv_2403_15608.subfractal`, `Papers.arxiv_2403_15608.iInter_ifsCell_eq_singleton`,
  `Papers.arxiv_2403_15608.tendsto_hausdorffDist_ifsCell_codingMap`,
  `Papers.arxiv_2403_15608.continuous_ifsCodingMap`,
  `Papers.arxiv_2403_15608.ifsAttractor_eq_union_image`.
- `Papers.arxiv_2403_15608.reverseWordMap`, `Papers.arxiv_2403_15608.cantorIFS`,
  `Papers.arxiv_2403_15608.isBiLipschitzIFS_cantorIFS`,
  `Papers.arxiv_2403_15608.satisfiesSubfractalOSC_cantorIFS`,
  `Papers.arxiv_2403_15608.one_third_le_hausdorffDist_reverseWordMap_cantorIFS`,
  `Papers.arxiv_2403_15608.not_exists_tendsto_hausdorffEDist_reverseWordMap_cantorIFS`,
  `Papers.arxiv_2403_15608.not_exists_tendsto_hausdorffDist_reverseWordMap_cantorIFS`,
  `Papers.arxiv_2403_15608.not_exists_point_tendsto_hausdorffDist_reverseWordMap_cantorIFS`.
- `Papers.arxiv_2403_15608.dimH_le_lowerBoxDim_le_upperBoxDim`,
  `Papers.arxiv_2403_15608.shiftBoundedSeq`, `Papers.arxiv_2403_15608.IsBanachLimit`,
  `Papers.arxiv_2403_15608.exists_isBanachLimit`.

## Source correspondence

- `sgapsubshifts.tex`, Section 2 (lines 104--115): `Papers.arxiv_2403_15608.IsBiLipschitzIFS`,
  `Papers.arxiv_2403_15608.SatisfiesSubfractalOSC`, `Papers.arxiv_2403_15608.ifsCodingMap`,
  `Papers.arxiv_2403_15608.ifsAttractor`, `Papers.arxiv_2403_15608.subfractal`.
- `sgapsubshifts.tex`, Section 2 (line 133):
  `Papers.arxiv_2403_15608.dimH_le_lowerBoxDim_le_upperBoxDim`.
- `sgapsubshifts.tex`, Section 4 (line 343): `Papers.arxiv_2403_15608.shiftBoundedSeq`,
  `Papers.arxiv_2403_15608.IsBanachLimit`, `Papers.arxiv_2403_15608.exists_isBanachLimit`.

## Formalization Notes

- In `sgapsubshifts.tex` (Section 2, line 108 of `arXiv:2403.15608v1`), $f_\omega$ is written in
  right-to-left order $f_{\omega_n} \circ \cdots \circ f_{\omega_1}$, whereas $\pi(\omega) =
  \lim_{n \to \infty} f_{\omega|_n}(\mathcal{K})$ (line 113) and $f_\omega(\mathcal{K}) \subseteq
  f_{\omega^-}(\mathcal{K})$ (line 353) require left-to-right composition $f_{\omega_1} \circ \cdots
  \circ f_{\omega_n}$ (`Dynamics.wordMap`), as witnessed on `Papers.arxiv_2403_15608.cantorIFS`.
-/

@[expose] public section

namespace Papers.arxiv_2403_15608

open Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 1. Hyperbolic Bi-Lipschitz IFS and Open Set Condition -/

section BiLipschitzIFSAndOSC

/-- A two-branch iterated function system $\{f_{\mathrm{false}}, f_{\mathrm{true}}\}$ on a compact
nonempty subset $K \subseteq \mathbb{R}^d$ is hyperbolic bi-Lipschitz with ratios
$0 < c_i \le \bar{c}_i < 1$ if $f_i(K) \subseteq K$ and
$c_i\, \mathrm{dist}(x, y) \le \mathrm{dist}(f_i(x), f_i(y)) \le \bar{c}_i\, \mathrm{dist}(x, y)$
for all $i$ and $x, y \in K$. -/
def IsBiLipschitzIFS {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c cBar : Bool → ℝ) : Prop :=
  IsCompact K ∧ K.Nonempty ∧ (∀ i : Bool, Set.MapsTo (f i) K K) ∧
    (∀ i : Bool, 0 < c i) ∧ (∀ i : Bool, c i ≤ cBar i) ∧ (∀ i : Bool, cBar i < 1) ∧
    (∀ i : Bool, ∀ x ∈ K, ∀ y ∈ K,
      c i * dist x y ≤ dist (f i x) (f i y) ∧ dist (f i x) (f i y) ≤ cBar i * dist x y)

lemma isBiLipschitzIFS_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (c cBar : Bool → ℝ) :
    IsBiLipschitzIFS K f c cBar =
      (IsCompact K ∧ K.Nonempty ∧ (∀ i : Bool, Set.MapsTo (f i) K K) ∧
        (∀ i : Bool, 0 < c i) ∧ (∀ i : Bool, c i ≤ cBar i) ∧ (∀ i : Bool, cBar i < 1) ∧
        (∀ i : Bool, ∀ x ∈ K, ∀ y ∈ K,
          c i * dist x y ≤ dist (f i x) (f i y) ∧ dist (f i x) (f i y) ≤ cBar i * dist x y)) :=
  rfl

@[simp, grind =]
lemma isBiLipschitzIFS_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c cBar : Bool → ℝ} :
    IsBiLipschitzIFS K f c cBar ↔
      IsCompact K ∧ K.Nonempty ∧ (∀ i : Bool, Set.MapsTo (f i) K K) ∧
        (∀ i : Bool, 0 < c i) ∧ (∀ i : Bool, c i ≤ cBar i) ∧ (∀ i : Bool, cBar i < 1) ∧
        (∀ i : Bool, ∀ x ∈ K, ∀ y ∈ K,
          c i * dist x y ≤ dist (f i x) (f i y) ∧ dist (f i x) (f i y) ≤ cBar i * dist x y) :=
  Iff.rfl

section Projections

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
  {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c cBar : Bool → ℝ}

/-- Compactness of the carrier $K$. -/
lemma IsBiLipschitzIFS.isCompact_K (h : IsBiLipschitzIFS K f c cBar) : IsCompact K := h.1

/-- Metric boundedness of the carrier $K$. -/
lemma IsBiLipschitzIFS.isBounded_K (h : IsBiLipschitzIFS K f c cBar) : Bornology.IsBounded K :=
  h.isCompact_K.isBounded

/-- Nonemptiness of the carrier $K$. -/
lemma IsBiLipschitzIFS.nonempty_K (h : IsBiLipschitzIFS K f c cBar) : K.Nonempty := h.2.1

/-- Forward invariance $f_i(K) \subseteq K$ for each branch $i$. -/
lemma IsBiLipschitzIFS.mapsTo_K (h : IsBiLipschitzIFS K f c cBar) (i : Bool) :
    Set.MapsTo (f i) K K := h.2.2.1 i

/-- Set-image containment $f_i '' K \subseteq K$ for each branch $i$. -/
lemma IsBiLipschitzIFS.image_subset_K (h : IsBiLipschitzIFS K f c cBar) (i : Bool) :
    f i '' K ⊆ K := (h.mapsTo_K i).image_subset

/-- Strict positivity $0 < c_i$ of lower contraction ratios. -/
lemma IsBiLipschitzIFS.c_pos (h : IsBiLipschitzIFS K f c cBar) (i : Bool) : 0 < c i := h.2.2.2.1 i

/-- Nonnegativity $0 \le c_i$ of lower contraction ratios. -/
lemma IsBiLipschitzIFS.c_nonneg (h : IsBiLipschitzIFS K f c cBar) (i : Bool) : 0 ≤ c i :=
  (h.c_pos i).le

/-- Ordering $c_i \le \bar{c}_i$ between lower and upper contraction ratios. -/
lemma IsBiLipschitzIFS.c_le_cBar (h : IsBiLipschitzIFS K f c cBar) (i : Bool) : c i ≤ cBar i :=
  h.2.2.2.2.1 i

/-- Strict contractivity $\bar{c}_i < 1$ of upper contraction ratios. -/
lemma IsBiLipschitzIFS.cBar_lt_one (h : IsBiLipschitzIFS K f c cBar) (i : Bool) : cBar i < 1 :=
  h.2.2.2.2.2.1 i

/-- Strict positivity $0 < \bar{c}_i$ of upper contraction ratios. -/
lemma IsBiLipschitzIFS.cBar_pos (h : IsBiLipschitzIFS K f c cBar) (i : Bool) : 0 < cBar i :=
  (h.c_pos i).trans_le (h.c_le_cBar i)

/-- Nonnegativity $0 \le \bar{c}_i$ of upper contraction ratios. -/
lemma IsBiLipschitzIFS.cBar_nonneg (h : IsBiLipschitzIFS K f c cBar) (i : Bool) : 0 ≤ cBar i :=
  (h.cBar_pos i).le

/-- Lower bi-Lipschitz bound $c_i\, \mathrm{dist}(x, y) \le \mathrm{dist}(f_i(x), f_i(y))$
on $K$. -/
lemma IsBiLipschitzIFS.le_dist (h : IsBiLipschitzIFS K f c cBar) (i : Bool)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hy : y ∈ K) :
    c i * dist x y ≤ dist (f i x) (f i y) := (h.2.2.2.2.2.2 i x hx y hy).1

/-- Upper Lipschitz bound $\mathrm{dist}(f_i(x), f_i(y)) \le \bar{c}_i\, \mathrm{dist}(x, y)$
on $K$. -/
lemma IsBiLipschitzIFS.dist_le (h : IsBiLipschitzIFS K f c cBar) (i : Bool)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) (hy : y ∈ K) :
    dist (f i x) (f i y) ≤ cBar i * dist x y := (h.2.2.2.2.2.2 i x hx y hy).2

/-- Each branch $f_i$ is $\bar{c}_i$-Lipschitz on $K$. -/
lemma IsBiLipschitzIFS.lipschitzOnWith (h : IsBiLipschitzIFS K f c cBar) (i : Bool) :
    LipschitzOnWith (Real.toNNReal (cBar i)) (f i) K :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.coe_toNNReal (cBar i) (h.cBar_nonneg i)]; exact h.dist_le i hx hy

/-- Continuity of each branch $f_i$ on $K$. -/
lemma IsBiLipschitzIFS.continuousOn (h : IsBiLipschitzIFS K f c cBar) (i : Bool) :
    ContinuousOn (f i) K := (h.lipschitzOnWith i).continuousOn

/-- Injectivity of each branch $f_i$ on $K$. -/
lemma IsBiLipschitzIFS.injOn_K (h : IsBiLipschitzIFS K f c cBar) (i : Bool) :
    Set.InjOn (f i) K := fun x hx y hy hxy ↦
  dist_le_zero.mp <| nonpos_of_mul_nonpos_right (by simpa [hxy] using h.le_dist i hx hy) (h.c_pos i)

/-- Forward invariance of the composite word map $f_w$ on $K$. -/
theorem IsBiLipschitzIFS.mapsTo_wordMap (h : IsBiLipschitzIFS K f c cBar) (w : List Bool) :
    Set.MapsTo (Dynamics.wordMap f w) K K := by
  induction w with
  | nil => rw [Dynamics.wordMap_nil]; exact Set.mapsTo_id K
  | cons i w ih => rw [Dynamics.wordMap_cons]; exact (h.mapsTo_K i).comp ih

/-- Continuity of the composite word map $f_w$ on $K$. -/
lemma IsBiLipschitzIFS.continuousOn_wordMap (h : IsBiLipschitzIFS K f c cBar) (w : List Bool) :
    ContinuousOn (Dynamics.wordMap f w) K := by
  induction w with
  | nil => rw [Dynamics.wordMap_nil]; exact continuousOn_id
  | cons i w ih => rw [Dynamics.wordMap_cons]; exact (h.continuousOn i).comp ih (h.mapsTo_wordMap w)

/-- Injectivity of the composite word map $f_w$ on $K$. -/
lemma IsBiLipschitzIFS.injOn_wordMap (h : IsBiLipschitzIFS K f c cBar) (w : List Bool) :
    Set.InjOn (Dynamics.wordMap f w) K := by
  induction w with
  | nil => rw [Dynamics.wordMap_nil]; exact Set.injOn_id K
  | cons i w ih => rw [Dynamics.wordMap_cons]; exact (h.injOn_K i).comp ih (h.mapsTo_wordMap w)

/-- Compactness of every cylinder cell $f_w(K)$. -/
lemma IsBiLipschitzIFS.isCompact_ifsCell (h : IsBiLipschitzIFS K f c cBar) (w : List Bool) :
    IsCompact (Dynamics.ifsCell f K w) := by
  rw [Dynamics.ifsCell_def]; exact h.isCompact_K.image_of_continuousOn (h.continuousOn_wordMap w)

/-- Word-level bi-Lipschitz bounds
$c_w\, \mathrm{dist}(x, y) \le \mathrm{dist}(f_w(x), f_w(y)) \le \bar{c}_w\, \mathrm{dist}(x, y)$
on $K$. -/
theorem IsBiLipschitzIFS.dist_wordMap_bounds (h : IsBiLipschitzIFS K f c cBar) (w : List Bool) :
    ∀ x ∈ K, ∀ y ∈ K,
      Dynamics.wordProd c w * dist x y ≤
        dist (Dynamics.wordMap f w x) (Dynamics.wordMap f w y) ∧
      dist (Dynamics.wordMap f w x) (Dynamics.wordMap f w y) ≤
        Dynamics.wordProd cBar w * dist x y := by
  induction w with
  | nil => intro _ _ _ _; simp [Dynamics.wordProd_nil, Dynamics.wordMap_nil]
  | cons i w ih =>
    intro x hx y hy
    rcases ih x hx y hy with ⟨hlow, hupp⟩
    have hwx := h.mapsTo_wordMap w hx
    have hwy := h.mapsTo_wordMap w hy
    rw [Dynamics.wordProd_cons, Dynamics.wordProd_cons, Dynamics.wordMap_cons]
    simp only [Function.comp_apply]
    refine ⟨?_, ?_⟩
    · exact (mul_assoc _ _ _).trans_le <|
        (mul_le_mul_of_nonneg_left hlow (h.c_nonneg i)).trans (h.le_dist i hwx hwy)
    · exact (h.dist_le i hwx hwy).trans <|
        (mul_le_mul_of_nonneg_left hupp (h.cBar_nonneg i)).trans_eq (mul_assoc _ _ _).symm

/-- Word-level diameter bounds
$c_w\, \mathrm{diam}(S) \le \mathrm{diam}(f_w(S)) \le \bar{c}_w\, \mathrm{diam}(S)$
for any subset $S \subseteq K$. -/
theorem IsBiLipschitzIFS.diam_image_wordMap_bounds (h : IsBiLipschitzIFS K f c cBar)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSK : S ⊆ K) (w : List Bool) :
    Dynamics.wordProd c w * Metric.diam S ≤ Metric.diam (Dynamics.wordMap f w '' S) ∧
      Metric.diam (Dynamics.wordMap f w '' S) ≤ Dynamics.wordProd cBar w * Metric.diam S := by
  have hS_bdd : Bornology.IsBounded S := h.isBounded_K.subset hSK
  have hfwS_bdd : Bornology.IsBounded (Dynamics.wordMap f w '' S) := by
    refine (h.isCompact_ifsCell w).isBounded.subset ?_
    rw [Dynamics.ifsCell_def]; exact Set.image_mono hSK
  have hcw_pos : 0 < Dynamics.wordProd c w := Dynamics.wordProd_pos h.c_pos w
  have hcBar_nonneg : 0 ≤ Dynamics.wordProd cBar w := Dynamics.wordProd_nonneg h.cBar_nonneg w
  constructor
  · rw [← le_div_iff₀' hcw_pos]
    refine Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg hcw_pos.le)
      fun x hx y hy ↦ (le_div_iff₀' hcw_pos).mpr ?_
    exact (h.dist_wordMap_bounds w x (hSK hx) y (hSK hy)).1.trans <|
      Metric.dist_le_diam_of_mem hfwS_bdd (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)
  · refine Metric.diam_le_of_forall_dist_le (mul_nonneg hcBar_nonneg Metric.diam_nonneg) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (h.dist_wordMap_bounds w x (hSK hx) y (hSK hy)).2.trans <|
      mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hS_bdd hx hy) hcBar_nonneg

/-- Word-level cell diameter bounds
$c_w\, \mathrm{diam}(K) \le \mathrm{diam}(f_w(K)) \le \bar{c}_w\, \mathrm{diam}(K)$. -/
theorem IsBiLipschitzIFS.diam_ifsCell_bounds (h : IsBiLipschitzIFS K f c cBar) (w : List Bool) :
    Dynamics.wordProd c w * Metric.diam K ≤ Metric.diam (Dynamics.ifsCell f K w) ∧
      Metric.diam (Dynamics.ifsCell f K w) ≤ Dynamics.wordProd cBar w * Metric.diam K := by
  rw [Dynamics.ifsCell_def]; exact h.diam_image_wordMap_bounds Subset.rfl w

private lemma wordProd_le_max_pow {r : Bool → ℝ} (hr : ∀ i : Bool, 0 ≤ r i) (w : List Bool) :
    Dynamics.wordProd r w ≤ (max (r false) (r true)) ^ w.length := by
  have hmax_nonneg : 0 ≤ max (r false) (r true) := (hr false).trans (le_max_left _ _)
  induction w with
  | nil => simp [Dynamics.wordProd_nil]
  | cons i w ih =>
    rw [Dynamics.wordProd_cons, List.length_cons, pow_succ']
    have hi : r i ≤ max (r false) (r true) := by
      cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    exact mul_le_mul hi ih (Dynamics.wordProd_nonneg hr w) hmax_nonneg

/-- Exponential cell diameter decay
$\mathrm{diam}(f_w(K)) \le (\max(\bar{c}_{\mathrm{false}}, \bar{c}_{\mathrm{true}}))^{|w|}\,
\mathrm{diam}(K)$. -/
theorem IsBiLipschitzIFS.diam_ifsCell_le_pow (h : IsBiLipschitzIFS K f c cBar) (w : List Bool) :
    Metric.diam (Dynamics.ifsCell f K w) ≤
      (max (cBar false) (cBar true)) ^ w.length * Metric.diam K :=
  (h.diam_ifsCell_bounds w).2.trans <|
    mul_le_mul_of_nonneg_right (wordProd_le_max_pow h.cBar_nonneg w) Metric.diam_nonneg

/-- For any forward-invariant subset $S \subseteq \mathbb{R}^d$ under $f$, dropping the last symbol
enlarges the image $f_w(S) \subseteq f_{w.\mathrm{dropLast}}(S)$. -/
theorem image_wordMap_dropLast_superset {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ i : Bool, Set.MapsTo (f i) S S) (w : List Bool) :
    Dynamics.wordMap f w '' S ⊆ Dynamics.wordMap f w.dropLast '' S := by
  by_cases hw : w = []
  · subst hw; rfl
  · conv_lhs => rw [← List.dropLast_append_getLast hw]
    rw [Dynamics.wordMap_append, Set.image_comp, Dynamics.wordMap_singleton]
    exact Set.image_mono (hS (w.getLast hw)).image_subset

/-- Dropping the last letter of a word yields a superset cell
$f_w(K) \subseteq f_{w.\mathrm{dropLast}}(K)$. -/
theorem IsBiLipschitzIFS.ifsCell_dropLast_superset (h : IsBiLipschitzIFS K f c cBar)
    (w : List Bool) : Dynamics.ifsCell f K w ⊆ Dynamics.ifsCell f K w.dropLast := by
  rw [Dynamics.ifsCell_def, Dynamics.ifsCell_def]
  exact image_wordMap_dropLast_superset h.mapsTo_K w

/-- If $V \subseteq K$ is forward-invariant under $f$, then $\mathrm{cl}(V)$ is also
forward-invariant under $f$. -/
theorem IsBiLipschitzIFS.mapsTo_closure_of_mapsTo (h : IsBiLipschitzIFS K f c cBar)
    {V : Set (EuclideanSpace ℝ (Fin d))} (hVK : V ⊆ K)
    (hV : ∀ i : Bool, Set.MapsTo (f i) V V) (i : Bool) :
    Set.MapsTo (f i) (closure V) (closure V) := by
  have hclK : closure V ⊆ K := closure_minimal hVK h.isCompact_K.isClosed
  intro x hx
  rw [mem_closure_iff]
  intro U hU hfxU
  rcases mem_nhdsWithin.mp ((h.continuousOn i x (hclK hx)).preimage_mem_nhdsWithin
    (hU.mem_nhds hfxU)) with ⟨W, hW_open, hxW, hWK⟩
  rcases mem_closure_iff.mp hx W hW_open hxW with ⟨y, hyW, hyV⟩
  exact ⟨f i y, hWK ⟨hyW, hVK hyV⟩, hV i hyV⟩

end Projections

/-- Sattler's Open Set Condition on $K \subseteq \mathbb{R}^d$: there exists a nonempty open subset
$V \subseteq K$ with $f_i(V) \subseteq V$ and $f_{\mathrm{false}}(V) \cap f_{\mathrm{true}}(V) =
\emptyset$. -/
def SatisfiesSubfractalOSC {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ V : Set (EuclideanSpace ℝ (Fin d)),
    IsOpen V ∧ V.Nonempty ∧ V ⊆ K ∧ (∀ i : Bool, Set.MapsTo (f i) V V) ∧
      Disjoint (f false '' V) (f true '' V)

lemma satisfiesSubfractalOSC_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    SatisfiesSubfractalOSC K f =
      (∃ V : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen V ∧ V.Nonempty ∧ V ⊆ K ∧ (∀ i : Bool, Set.MapsTo (f i) V V) ∧
          Disjoint (f false '' V) (f true '' V)) :=
  rfl

@[simp, grind =]
lemma satisfiesSubfractalOSC_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    SatisfiesSubfractalOSC K f ↔
      ∃ V : Set (EuclideanSpace ℝ (Fin d)),
        IsOpen V ∧ V.Nonempty ∧ V ⊆ K ∧ (∀ i : Bool, Set.MapsTo (f i) V V) ∧
          Disjoint (f false '' V) (f true '' V) :=
  Iff.rfl

section OSCConsequences

variable {d : ℕ} {K V : Set (EuclideanSpace ℝ (Fin d))}
  {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private lemma exists_pair_mem_of_disjoint_images (hV_ne : V.Nonempty)
    (hV_maps : ∀ i : Bool, Set.MapsTo (f i) V V)
    (hV_disj : Disjoint (f false '' V) (f true '' V)) :
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y := by
  obtain ⟨v, hv⟩ := hV_ne
  refine ⟨f false v, hV_maps false hv, f true v, hV_maps true hv, fun h_eq ↦ ?_⟩
  exact Set.disjoint_left.mp hV_disj (Set.mem_image_of_mem _ hv)
    (h_eq.symm ▸ Set.mem_image_of_mem _ hv)

/-- If $(K, f)$ satisfies `SatisfiesSubfractalOSC`, $\mathbb{R}^d$ is nontrivial. -/
theorem SatisfiesSubfractalOSC.nontrivial (hOSC : SatisfiesSubfractalOSC K f) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨V, -, hV_ne, -, hV_maps, hV_disj⟩ := hOSC
  obtain ⟨x, -, y, -, hxy⟩ := exists_pair_mem_of_disjoint_images hV_ne hV_maps hV_disj
  exact ⟨⟨x, y, hxy⟩⟩

/-- If $(K, f)$ satisfies `SatisfiesSubfractalOSC`, the Euclidean dimension satisfies $0 < d$. -/
theorem SatisfiesSubfractalOSC.pos_dim (hOSC : SatisfiesSubfractalOSC K f) : 0 < d := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := hOSC.nontrivial
  by_contra hd
  obtain rfl : d = 0 := Nat.eq_zero_of_not_pos hd
  exact not_subsingleton (EuclideanSpace ℝ (Fin 0)) inferInstance

/-- If $K$ is compact and $V \subseteq K$, then $\mathrm{cl}(V) \subseteq K$. -/
theorem closure_subset_K_of_isCompact (hK : IsCompact K) (hVK : V ⊆ K) : closure V ⊆ K :=
  closure_minimal hVK hK.isClosed

/-- For any Open Set Condition witness $V \subseteq K$ inside compact $K$, $\mathrm{diam}(V) > 0$.
-/
theorem diam_pos_of_subfractalOSC_witness (hK : IsCompact K) (hV_ne : V.Nonempty) (hVK : V ⊆ K)
    (hV_maps : ∀ i : Bool, Set.MapsTo (f i) V V)
    (hV_disj : Disjoint (f false '' V) (f true '' V)) :
    0 < Metric.diam V := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_pair_mem_of_disjoint_images hV_ne hV_maps hV_disj
  exact (dist_pos.mpr hxy).trans_le (Metric.dist_le_diam_of_mem (hK.isBounded.subset hVK) hx hy)

/-- For any Open Set Condition witness $V \subseteq K$ inside compact $K$,
$\mathrm{diam}(\mathrm{cl}(V)) > 0$. -/
theorem diam_closure_pos_of_subfractalOSC_witness (hK : IsCompact K) (hV_ne : V.Nonempty)
    (hVK : V ⊆ K) (hV_maps : ∀ i : Bool, Set.MapsTo (f i) V V)
    (hV_disj : Disjoint (f false '' V) (f true '' V)) :
    0 < Metric.diam (closure V) := by
  rw [Metric.diam_closure]; exact diam_pos_of_subfractalOSC_witness hK hV_ne hVK hV_maps hV_disj

/-- Under `SatisfiesSubfractalOSC` on compact $K$, $\mathrm{diam}(K) > 0$. -/
theorem SatisfiesSubfractalOSC.diam_K_pos (hOSC : SatisfiesSubfractalOSC K f) (hK : IsCompact K) :
    0 < Metric.diam K := by
  obtain ⟨V, -, hV_ne, hVK, hV_maps, hV_disj⟩ := hOSC
  exact (diam_pos_of_subfractalOSC_witness hK hV_ne hVK hV_maps hV_disj).trans_le
    (Metric.diam_mono hVK hK.isBounded)

private lemma image_wordMap_subset_of_mapsTo (hV_maps : ∀ i : Bool, Set.MapsTo (f i) V V)
    (w : List Bool) : Dynamics.wordMap f w '' V ⊆ V := by
  induction w with
  | nil => simp [Dynamics.wordMap_nil]
  | cons i w ih =>
    rw [Dynamics.wordMap_cons, Set.image_comp]
    exact (Set.image_mono ih).trans (hV_maps i).image_subset

/-- If $V \subseteq K$ is forward-invariant under $f$ with disjoint branch images and each branch
is injective on $K$, then prefix-incomparable words $w_1, w_2$ satisfy
$f_{w_1}(V) \cap f_{w_2}(V) = \emptyset$. -/
theorem disjoint_image_wordMap_of_not_isPrefix (hVK : V ⊆ K)
    (hV_maps : ∀ i : Bool, Set.MapsTo (f i) V V)
    (hV_disj : Disjoint (f false '' V) (f true '' V)) (hinj : ∀ i : Bool, Set.InjOn (f i) K)
    {w₁ w₂ : List Bool} (h₁₂ : ¬ w₁ <+: w₂) (h₂₁ : ¬ w₂ <+: w₁) :
    Disjoint (Dynamics.wordMap f w₁ '' V) (Dynamics.wordMap f w₂ '' V) := by
  induction w₁ generalizing w₂ with
  | nil => exact (h₁₂ List.nil_prefix).elim
  | cons i₁ u₁ ih =>
    cases w₂ with
    | nil => exact (h₂₁ List.nil_prefix).elim
    | cons i₂ u₂ =>
      rw [Dynamics.wordMap_cons, Dynamics.wordMap_cons, Set.image_comp, Set.image_comp]
      by_cases hi : i₁ = i₂
      · subst hi
        have hdisj_u := ih (fun h ↦ h₁₂ (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h ↦ h₂₁ (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        have hsub₁ := (image_wordMap_subset_of_mapsTo hV_maps u₁).trans hVK
        have hsub₂ := (image_wordMap_subset_of_mapsTo hV_maps u₂).trans hVK
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
        have heq : a = b := hinj i₁ (hsub₁ ha) (hsub₂ hb) hab.symm
        exact Set.disjoint_left.mp hdisj_u ha (heq ▸ hb)
      · have hdisj_top : Disjoint (f i₁ '' V) (f i₂ '' V) := by
          cases i₁ <;> cases i₂
          · exact (hi rfl).elim
          · exact hV_disj
          · exact hV_disj.symm
          · exact (hi rfl).elim
        exact hdisj_top.mono (Set.image_mono (image_wordMap_subset_of_mapsTo hV_maps u₁))
          (Set.image_mono (image_wordMap_subset_of_mapsTo hV_maps u₂))

/-- Under `IsBiLipschitzIFS`, any Open Set Condition witness $V \subseteq K$ has disjoint open word
images $f_{w_1}(V)$ and $f_{w_2}(V)$ whenever $w_1$ and $w_2$ are prefix-incomparable. -/
theorem IsBiLipschitzIFS.disjoint_image_wordMap_of_not_isPrefix {c cBar : Bool → ℝ}
    (hIFS : IsBiLipschitzIFS K f c cBar) (hVK : V ⊆ K)
    (hV_maps : ∀ i : Bool, Set.MapsTo (f i) V V)
    (hV_disj : Disjoint (f false '' V) (f true '' V))
    {w₁ w₂ : List Bool} (h₁₂ : ¬ w₁ <+: w₂) (h₂₁ : ¬ w₂ <+: w₁) :
    Disjoint (Dynamics.wordMap f w₁ '' V) (Dynamics.wordMap f w₂ '' V) :=
  Papers.arxiv_2403_15608.disjoint_image_wordMap_of_not_isPrefix
    hVK hV_maps hV_disj hIFS.injOn_K h₁₂ h₂₁

end OSCConsequences

end BiLipschitzIFSAndOSC

/-! ### 2. Symbolic Coding Map, Full Attractor, and Subfractal -/

section CodingMapAndSubfractal

/-- The symbolic coding map $\pi : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}^d$ associated with
$(K, f)$, defined as $\lim_{n \to \infty} f_{\omega|_n}(x_0)$ for a Hilbert-choice basepoint
$x_0 = \varepsilon(\cdot \in K)$. -/
noncomputable def ifsCodingMap {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : ℕ → Bool) : EuclideanSpace ℝ (Fin d) :=
  limUnder atTop fun n ↦
    Dynamics.wordMap f (Dynamics.seqRestrict ω n) (Classical.epsilon (· ∈ K))

lemma ifsCodingMap_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℕ → Bool) :
    ifsCodingMap K f ω =
      limUnder atTop fun n ↦
        Dynamics.wordMap f (Dynamics.seqRestrict ω n) (Classical.epsilon (· ∈ K)) :=
  rfl

/-- The full attractor $\mathcal{F} = \mathrm{range}(\pi)$ of $(K, f)$. -/
noncomputable def ifsAttractor {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (ifsCodingMap K f)

lemma ifsAttractor_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ifsAttractor K f = Set.range (ifsCodingMap K f) := rfl

@[simp, grind =]
lemma mem_ifsAttractor_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ ifsAttractor K f ↔ ∃ ω : ℕ → Bool, ifsCodingMap K f ω = x := Iff.rfl

/-- The subfractal $\mathcal{F}_Y = \{\pi(\omega) : \omega \in Y\} = \pi '' Y$ induced by
$Y \subseteq \{0, 1\}^{\mathbb{N}}$. -/
noncomputable def subfractal {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Y : Set (ℕ → Bool)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ifsCodingMap K f '' Y

lemma subfractal_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (Y : Set (ℕ → Bool)) :
    subfractal K f Y = ifsCodingMap K f '' Y := rfl

@[simp, grind =]
lemma mem_subfractal_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Y : Set (ℕ → Bool)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ subfractal K f Y ↔ ∃ ω ∈ Y, ifsCodingMap K f ω = x := Iff.rfl

@[simp]
lemma subfractal_univ {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    subfractal K f Set.univ = ifsAttractor K f := Set.image_univ

/-- Inclusion monotonicity of `subfractal` in the symbolic set $Y$. -/
@[gcongr]
lemma subfractal_mono {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Y₁ Y₂ : Set (ℕ → Bool)} (hY : Y₁ ⊆ Y₂) :
    subfractal K f Y₁ ⊆ subfractal K f Y₂ := Set.image_mono hY

/-- Every subfractal $\mathcal{F}_Y$ is contained in the full attractor $\mathcal{F}$. -/
lemma subfractal_subset_ifsAttractor {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (Y : Set (ℕ → Bool)) :
    subfractal K f Y ⊆ ifsAttractor K f := Set.image_subset_range _ _

/-- Every infinite word $\omega$ belongs to the word cylinder of `Dynamics.seqRestrict ω n`. -/
lemma mem_wordCylinder_seqRestrict {Sigma : Type*} (ω : ℕ → Sigma) (n : ℕ) :
    ω ∈ PiNat.wordCylinder (Dynamics.seqRestrict ω n) := by
  induction n generalizing ω with
  | zero => simp [Dynamics.seqRestrict_zero, PiNat.wordCylinder_nil]
  | succ n ih =>
    rw [Dynamics.seqRestrict_succ, PiNat.mem_wordCylinder_iff]
    intro i hi
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < (Dynamics.seqRestrict (Dynamics.seqShift ω) n).length := by
        simpa [List.length_cons] using hi
      simpa [Dynamics.seqShift_apply] using
        PiNat.mem_wordCylinder_iff.mp (ih (Dynamics.seqShift ω)) j hj

/-- If $\omega \in \mathrm{wordCylinder}(w)$, then its prefix of length $|w|$ equals $w$. -/
lemma seqRestrict_eq_of_mem_wordCylinder {Sigma : Type*} {ω : ℕ → Sigma} {w : List Sigma}
    (hω : ω ∈ PiNat.wordCylinder w) : Dynamics.seqRestrict ω w.length = w := by
  induction w generalizing ω with
  | nil => simp [Dynamics.seqRestrict_zero]
  | cons a u ih =>
    rw [List.length_cons, Dynamics.seqRestrict_succ]
    have h0 : ω 0 = a := by simpa using PiNat.mem_wordCylinder_iff.mp hω 0 (Nat.succ_pos _)
    have hshift : Dynamics.seqShift ω ∈ PiNat.wordCylinder u :=
      PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ by
        simpa [Dynamics.seqShift_apply] using
          PiNat.mem_wordCylinder_iff.mp hω (j + 1) (Nat.succ_lt_succ hj)
    rw [h0, ih hshift]

section UpperContractiveHelpers

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
  {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {cBar : Bool → ℝ}

private lemma mapsTo_wordMap_of_mapsTo (hK_maps : ∀ i : Bool, Set.MapsTo (f i) K K)
    (w : List Bool) : Set.MapsTo (Dynamics.wordMap f w) K K := by
  induction w with
  | nil => rw [Dynamics.wordMap_nil]; exact Set.mapsTo_id K
  | cons i w ih => rw [Dynamics.wordMap_cons]; exact (hK_maps i).comp ih

private lemma continuousOn_wordMap_of_dist_le (hK_maps : ∀ i : Bool, Set.MapsTo (f i) K K)
    (hcBar_nonneg : ∀ i : Bool, 0 ≤ cBar i)
    (hdist_le : ∀ i : Bool, ∀ x ∈ K, ∀ y ∈ K, dist (f i x) (f i y) ≤ cBar i * dist x y)
    (w : List Bool) : ContinuousOn (Dynamics.wordMap f w) K := by
  have hcont : ∀ i : Bool, ContinuousOn (f i) K := fun i ↦
    (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (cBar i)) fun x hx y hy ↦ by
      rw [Real.coe_toNNReal (cBar i) (hcBar_nonneg i)]; exact hdist_le i x hx y hy).continuousOn
  induction w with
  | nil => rw [Dynamics.wordMap_nil]; exact continuousOn_id
  | cons i w ih =>
    rw [Dynamics.wordMap_cons]; exact (hcont i).comp ih (mapsTo_wordMap_of_mapsTo hK_maps w)

private lemma isBounded_ifsCell_of_mapsTo (hK_comp : IsCompact K)
    (hK_maps : ∀ i : Bool, Set.MapsTo (f i) K K) (w : List Bool) :
    Bornology.IsBounded (Dynamics.ifsCell f K w) :=
  hK_comp.isBounded.subset (Dynamics.ifsCell_subset_of_mapsTo (fun i ↦ (hK_maps i).image_subset) w)

private lemma diam_ifsCell_le_max_pow_of_dist_le (hK_comp : IsCompact K)
    (hK_maps : ∀ i : Bool, Set.MapsTo (f i) K K) (hcBar_nonneg : ∀ i : Bool, 0 ≤ cBar i)
    (hdist_le : ∀ i : Bool, ∀ x ∈ K, ∀ y ∈ K, dist (f i x) (f i y) ≤ cBar i * dist x y)
    (w : List Bool) :
    Metric.diam (Dynamics.ifsCell f K w) ≤
      (max (cBar false) (cBar true)) ^ w.length * Metric.diam K := by
  have hdist_w : ∀ x ∈ K, ∀ y ∈ K,
      dist (Dynamics.wordMap f w x) (Dynamics.wordMap f w y) ≤
        Dynamics.wordProd cBar w * dist x y := by
    induction w with
    | nil => intro _ _ _ _; simp [Dynamics.wordProd_nil, Dynamics.wordMap_nil]
    | cons i u ih =>
      intro x hx y hy
      rw [Dynamics.wordProd_cons, Dynamics.wordMap_cons]; simp only [Function.comp_apply]
      exact (hdist_le i _ (mapsTo_wordMap_of_mapsTo hK_maps u hx)
        _ (mapsTo_wordMap_of_mapsTo hK_maps u hy)).trans <|
        (mul_le_mul_of_nonneg_left (ih x hx y hy) (hcBar_nonneg i)).trans_eq (mul_assoc _ _ _).symm
  have hcBar_w_nonneg : 0 ≤ Dynamics.wordProd cBar w := Dynamics.wordProd_nonneg hcBar_nonneg w
  have hdiam_le : Metric.diam (Dynamics.ifsCell f K w) ≤
      Dynamics.wordProd cBar w * Metric.diam K := by
    rw [Dynamics.ifsCell_def]
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg hcBar_w_nonneg Metric.diam_nonneg) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hdist_w x hx y hy).trans <|
      mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hK_comp.isBounded hx hy) hcBar_w_nonneg
  exact hdiam_le.trans <|
    mul_le_mul_of_nonneg_right (wordProd_le_max_pow hcBar_nonneg w) Metric.diam_nonneg

private lemma tendsto_max_pow_mul_diam_zero (hcBar_nonneg : ∀ i : Bool, 0 ≤ cBar i)
    (hcBar_lt_one : ∀ i : Bool, cBar i < 1) (D : ℝ) :
    Tendsto (fun n : ℕ ↦ (max (cBar false) (cBar true)) ^ n * D) atTop (𝓝 0) := by
  have hr₀ : 0 ≤ max (cBar false) (cBar true) := (hcBar_nonneg false).trans (le_max_left _ _)
  have hr₁ : max (cBar false) (cBar true) < 1 := max_lt (hcBar_lt_one false) (hcBar_lt_one true)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).mul_const D

end UpperContractiveHelpers

section UpperContractiveCoding

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
  {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {cBar : Bool → ℝ}
  (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_maps : ∀ i : Bool, Set.MapsTo (f i) K K)
  (hcBar_nonneg : ∀ i : Bool, 0 ≤ cBar i) (hcBar_lt_one : ∀ i : Bool, cBar i < 1)
  (hdist_le : ∀ i : Bool, ∀ x ∈ K, ∀ y ∈ K, dist (f i x) (f i y) ≤ cBar i * dist x y)

include hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le

private lemma exists_mem_iInter_and_tendsto (ω : ℕ → Bool) :
    ∃ p ∈ ⋂ n : ℕ, Dynamics.ifsCell f K (Dynamics.seqRestrict ω n),
      ∀ x ∈ K, Tendsto (fun n ↦ Dynamics.wordMap f (Dynamics.seqRestrict ω n) x) atTop (𝓝 p) := by
  have hcell_comp : ∀ n : ℕ, IsCompact (Dynamics.ifsCell f K (Dynamics.seqRestrict ω n)) :=
    fun _ ↦ by
      rw [Dynamics.ifsCell_def]
      exact hK_comp.image_of_continuousOn
        (continuousOn_wordMap_of_dist_le hK_maps hcBar_nonneg hdist_le _)
  obtain ⟨p, hp⟩ : (⋂ n : ℕ, Dynamics.ifsCell f K (Dynamics.seqRestrict ω n)).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n ↦ Dynamics.ifsCell f K (Dynamics.seqRestrict ω n))
      (fun n ↦ Dynamics.ifsCell_seqRestrict_antitone (fun i ↦ (hK_maps i).image_subset) ω
        (Nat.le_succ n))
      (fun _ ↦ Dynamics.ifsCell_nonempty hK_ne _) (hcell_comp 0)
      (fun n ↦ (hcell_comp n).isClosed)
  refine ⟨p, hp, fun x hx ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have htend0 := tendsto_max_pow_mul_diam_zero hcBar_nonneg hcBar_lt_one (Metric.diam K)
  rcases (Filter.Tendsto.eventually_lt_const hε htend0).exists_forall_of_atTop with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hxp : dist (Dynamics.wordMap f (Dynamics.seqRestrict ω n) x) p ≤
      (max (cBar false) (cBar true)) ^ n * Metric.diam K := by
    calc
      dist (Dynamics.wordMap f (Dynamics.seqRestrict ω n) x) p
          ≤ Metric.diam (Dynamics.ifsCell f K (Dynamics.seqRestrict ω n)) := by
          refine Metric.dist_le_diam_of_mem (hcell_comp n).isBounded ?_ (Set.mem_iInter.mp hp n)
          rw [Dynamics.ifsCell_def]; exact Set.mem_image_of_mem _ hx
      _ ≤ (max (cBar false) (cBar true)) ^ (Dynamics.seqRestrict ω n).length * Metric.diam K :=
          diam_ifsCell_le_max_pow_of_dist_le hK_comp hK_maps hcBar_nonneg hdist_le _
      _ = (max (cBar false) (cBar true)) ^ n * Metric.diam K := by rw [Dynamics.length_seqRestrict]
  exact hxp.trans_lt (hN n hn)

/-- Under upper contractivity on compact nonempty $K$, $\pi(\omega)$ belongs to every level-$n$
cylinder cell $f_{\omega|_n}(K)$. -/
theorem ifsCodingMap_mem_ifsCell (ω : ℕ → Bool) (n : ℕ) :
    ifsCodingMap K f ω ∈ Dynamics.ifsCell f K (Dynamics.seqRestrict ω n) := by
  obtain ⟨p, hp, htend⟩ := exists_mem_iInter_and_tendsto hK_comp hK_ne hK_maps hcBar_nonneg
    hcBar_lt_one hdist_le ω
  have hlim : ifsCodingMap K f ω = p := by
    rw [ifsCodingMap_def]
    exact (htend _ (Classical.epsilon_spec hK_ne)).limUnder_eq
  rw [hlim]
  exact Set.mem_iInter.mp hp n

/-- Under upper contractivity on compact nonempty $K$, $\bigcap_{n \ge 0} f_{\omega|_n}(K) =
\{\pi(\omega)\}$. -/
theorem iInter_ifsCell_eq_singleton (ω : ℕ → Bool) :
    (⋂ n : ℕ, Dynamics.ifsCell f K (Dynamics.seqRestrict ω n)) = {ifsCodingMap K f ω} := by
  refine Subset.antisymm (fun q hq ↦ Set.mem_singleton_iff.mpr ?_)
    (Set.singleton_subset_iff.mpr <| Set.mem_iInter.mpr <|
      ifsCodingMap_mem_ifsCell hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le ω)
  have htend0 := tendsto_max_pow_mul_diam_zero hcBar_nonneg hcBar_lt_one (Metric.diam K)
  refine dist_le_zero.mp (ge_of_tendsto' htend0 fun n ↦ ?_)
  calc
    dist q (ifsCodingMap K f ω)
        ≤ Metric.diam (Dynamics.ifsCell f K (Dynamics.seqRestrict ω n)) :=
        Metric.dist_le_diam_of_mem (isBounded_ifsCell_of_mapsTo hK_comp hK_maps _)
          (Set.mem_iInter.mp hq n)
          (ifsCodingMap_mem_ifsCell hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le ω n)
    _ ≤ (max (cBar false) (cBar true)) ^ (Dynamics.seqRestrict ω n).length * Metric.diam K :=
        diam_ifsCell_le_max_pow_of_dist_le hK_comp hK_maps hcBar_nonneg hdist_le _
    _ = (max (cBar false) (cBar true)) ^ n * Metric.diam K := by rw [Dynamics.length_seqRestrict]

/-- Hausdorff convergence $\lim_{n \to \infty} d_{\mathrm{H}}(f_{\omega|_n}(K), \{\pi(\omega)\})
= 0$. -/
theorem tendsto_hausdorffDist_ifsCell_codingMap (ω : ℕ → Bool) :
    Tendsto (fun n ↦ Metric.hausdorffDist (Dynamics.ifsCell f K (Dynamics.seqRestrict ω n))
      {ifsCodingMap K f ω}) atTop (𝓝 0) := by
  have htend0 := tendsto_max_pow_mul_diam_zero hcBar_nonneg hcBar_lt_one (Metric.diam K)
  refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) (fun n ↦ ?_) htend0
  have hmem := ifsCodingMap_mem_ifsCell hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le ω n
  calc
    Metric.hausdorffDist (Dynamics.ifsCell f K (Dynamics.seqRestrict ω n)) {ifsCodingMap K f ω}
        ≤ Metric.diam (Dynamics.ifsCell f K (Dynamics.seqRestrict ω n) ∪ {ifsCodingMap K f ω}) :=
        Metric.hausdorffDist_le_diam ⟨_, hmem⟩ (isBounded_ifsCell_of_mapsTo hK_comp hK_maps _)
          (Set.singleton_nonempty _) Bornology.isBounded_singleton
    _ = Metric.diam (Dynamics.ifsCell f K (Dynamics.seqRestrict ω n)) := by
        rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hmem)]
    _ ≤ (max (cBar false) (cBar true)) ^ (Dynamics.seqRestrict ω n).length * Metric.diam K :=
        diam_ifsCell_le_max_pow_of_dist_le hK_comp hK_maps hcBar_nonneg hdist_le _
    _ = (max (cBar false) (cBar true)) ^ n * Metric.diam K := by rw [Dynamics.length_seqRestrict]

/-- Branch equivariance $\pi(i\omega) = f_i(\pi(\omega))$ of the coding map. -/
theorem ifsCodingMap_seqPrepend (i : Bool) (ω : ℕ → Bool) :
    ifsCodingMap K f (Dynamics.seqPrepend i ω) = f i (ifsCodingMap K f ω) := by
  have hmem : f i (ifsCodingMap K f ω) ∈
      ⋂ n : ℕ, Dynamics.ifsCell f K (Dynamics.seqRestrict (Dynamics.seqPrepend i ω) n) := by
    refine Set.mem_iInter.mpr fun n ↦ ?_
    cases n with
    | zero =>
      rw [Dynamics.seqRestrict_zero, Dynamics.ifsCell_nil]
      have h0 := ifsCodingMap_mem_ifsCell hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one
        hdist_le ω 0
      rw [Dynamics.seqRestrict_zero, Dynamics.ifsCell_nil] at h0
      exact hK_maps i h0
    | succ n =>
      rw [Dynamics.seqRestrict_seqPrepend_succ, Dynamics.ifsCell_cons]
      exact Set.mem_image_of_mem (f i)
        (ifsCodingMap_mem_ifsCell hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le ω n)
  rw [iInter_ifsCell_eq_singleton hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le
    (Dynamics.seqPrepend i ω)] at hmem
  exact (Set.mem_singleton_iff.mp hmem).symm

/-- Word-prepending equivariance $\pi(w\omega) = f_w(\pi(\omega))$ of the coding map. -/
theorem ifsCodingMap_seqAppendWord (w : List Bool) (ω : ℕ → Bool) :
    ifsCodingMap K f (Dynamics.seqAppendWord w ω) = Dynamics.wordMap f w (ifsCodingMap K f ω) := by
  induction w with
  | nil => simp [Dynamics.seqAppendWord_nil, Dynamics.wordMap_nil]
  | cons i w ih =>
    rw [Dynamics.seqAppendWord_cons, Dynamics.wordMap_cons, Function.comp_apply,
      ifsCodingMap_seqPrepend hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le, ih]

/-- If $\omega \in \mathrm{wordCylinder}(w)$, then $\pi(\omega) \in f_w(K)$. -/
theorem ifsCodingMap_mem_ifsCell_of_mem_wordCylinder {w : List Bool} {ω : ℕ → Bool}
    (hω : ω ∈ PiNat.wordCylinder w) : ifsCodingMap K f ω ∈ Dynamics.ifsCell f K w := by
  simpa [seqRestrict_eq_of_mem_wordCylinder hω] using
    ifsCodingMap_mem_ifsCell hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le ω w.length

/-- Continuity of the coding map $\pi : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}^d$. -/
theorem continuous_ifsCodingMap : Continuous (ifsCodingMap K f) := by
  refine continuous_iff_continuousAt.mpr fun ω ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  have htend0 := tendsto_max_pow_mul_diam_zero hcBar_nonneg hcBar_lt_one (Metric.diam K)
  obtain ⟨N, hN⟩ := (Filter.Tendsto.eventually_lt_const hε htend0).exists
  filter_upwards [(PiNat.isOpen_wordCylinder _).mem_nhds (mem_wordCylinder_seqRestrict ω N)]
    with τ hτ
  calc
    dist (ifsCodingMap K f τ) (ifsCodingMap K f ω)
        ≤ Metric.diam (Dynamics.ifsCell f K (Dynamics.seqRestrict ω N)) :=
        Metric.dist_le_diam_of_mem (isBounded_ifsCell_of_mapsTo hK_comp hK_maps _)
          (ifsCodingMap_mem_ifsCell_of_mem_wordCylinder hK_comp hK_ne hK_maps hcBar_nonneg
            hcBar_lt_one hdist_le hτ)
          (ifsCodingMap_mem_ifsCell hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le ω N)
    _ ≤ (max (cBar false) (cBar true)) ^ (Dynamics.seqRestrict ω N).length * Metric.diam K :=
        diam_ifsCell_le_max_pow_of_dist_le hK_comp hK_maps hcBar_nonneg hdist_le _
    _ = (max (cBar false) (cBar true)) ^ N * Metric.diam K := by rw [Dynamics.length_seqRestrict]
    _ < ε := hN

/-- Borel measurability of the coding map $\pi : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}^d$.
-/
theorem measurable_ifsCodingMap : Measurable (ifsCodingMap K f) :=
  (continuous_ifsCodingMap hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le).measurable

/-- Every point of `ifsAttractor K f` lies in $K$. -/
theorem ifsAttractor_subset_K : ifsAttractor K f ⊆ K := by
  rintro _ ⟨ω, rfl⟩
  have h0 := ifsCodingMap_mem_ifsCell hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le ω 0
  rwa [Dynamics.seqRestrict_zero, Dynamics.ifsCell_nil] at h0

/-- Every subfractal $\mathcal{F}_Y$ is contained in $K$. -/
theorem subfractal_subset_K (Y : Set (ℕ → Bool)) : subfractal K f Y ⊆ K :=
  (subfractal_subset_ifsAttractor K f Y).trans
    (ifsAttractor_subset_K hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le)

/-- Compactness of the full attractor $\mathcal{F}$. -/
theorem isCompact_ifsAttractor : IsCompact (ifsAttractor K f) :=
  isCompact_range (continuous_ifsCodingMap hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le)

/-- If $Y \subseteq \{0, 1\}^{\mathbb{N}}$ is closed, then $\mathcal{F}_Y$ is compact. -/
theorem isCompact_subfractal {Y : Set (ℕ → Bool)} (hY : IsClosed Y) :
    IsCompact (subfractal K f Y) :=
  hY.isCompact.image
    (continuous_ifsCodingMap hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le)

/-- Every subfractal $\mathcal{F}_Y$ is metrically bounded. -/
theorem isBounded_subfractal (Y : Set (ℕ → Bool)) : Bornology.IsBounded (subfractal K f Y) :=
  hK_comp.isBounded.subset
    (subfractal_subset_K hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le Y)

/-- Self-referential decomposition $\mathcal{F} = f_{\mathrm{false}}(\mathcal{F}) \cup
f_{\mathrm{true}}(\mathcal{F})$ of the full attractor. -/
theorem ifsAttractor_eq_union_image :
    ifsAttractor K f = f false '' ifsAttractor K f ∪ f true '' ifsAttractor K f := by
  ext x
  simp only [mem_ifsAttractor_iff, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨ω, rfl⟩
    have hsplit : ifsCodingMap K f ω = f (ω 0) (ifsCodingMap K f (Dynamics.seqShift ω)) := by
      conv_lhs => rw [← Dynamics.seqPrepend_zero_seqShift ω]
      exact ifsCodingMap_seqPrepend hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le
        (ω 0) (Dynamics.seqShift ω)
    cases h0 : ω 0
    · exact Or.inl ⟨_, ⟨Dynamics.seqShift ω, rfl⟩, by simpa [h0] using hsplit.symm⟩
    · exact Or.inr ⟨_, ⟨Dynamics.seqShift ω, rfl⟩, by simpa [h0] using hsplit.symm⟩
  · rintro (⟨_, ⟨ω, rfl⟩, rfl⟩ | ⟨_, ⟨ω, rfl⟩, rfl⟩)
    · exact ⟨Dynamics.seqPrepend false ω,
        ifsCodingMap_seqPrepend hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le false ω⟩
    · exact ⟨Dynamics.seqPrepend true ω,
        ifsCodingMap_seqPrepend hK_comp hK_ne hK_maps hcBar_nonneg hcBar_lt_one hdist_le true ω⟩

end UpperContractiveCoding

section BiLipschitzCodingDotAPI

variable {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
  {f : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c cBar : Bool → ℝ}

/-- Dot-notation specialization of `ifsCodingMap_mem_ifsCell` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.ifsCodingMap_mem_ifsCell (h : IsBiLipschitzIFS K f c cBar)
    (ω : ℕ → Bool) (n : ℕ) : ifsCodingMap K f ω ∈ Dynamics.ifsCell f K (Dynamics.seqRestrict ω n) :=
  Papers.arxiv_2403_15608.ifsCodingMap_mem_ifsCell
    h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy) ω n

/-- Dot-notation specialization of `iInter_ifsCell_eq_singleton` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.iInter_ifsCell_eq_singleton (h : IsBiLipschitzIFS K f c cBar)
    (ω : ℕ → Bool) :
    (⋂ n : ℕ, Dynamics.ifsCell f K (Dynamics.seqRestrict ω n)) = {ifsCodingMap K f ω} :=
  Papers.arxiv_2403_15608.iInter_ifsCell_eq_singleton
    h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy) ω

/-- Dot-notation specialization of `tendsto_hausdorffDist_ifsCell_codingMap`. -/
theorem IsBiLipschitzIFS.tendsto_hausdorffDist_ifsCell_codingMap (h : IsBiLipschitzIFS K f c cBar)
    (ω : ℕ → Bool) :
    Tendsto (fun n ↦ Metric.hausdorffDist (Dynamics.ifsCell f K (Dynamics.seqRestrict ω n))
      {ifsCodingMap K f ω}) atTop (𝓝 0) :=
  Papers.arxiv_2403_15608.tendsto_hausdorffDist_ifsCell_codingMap
    h.isCompact_K h.nonempty_K h.mapsTo_K
    h.cBar_nonneg h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy) ω

/-- Dot-notation specialization of `ifsCodingMap_seqPrepend` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.ifsCodingMap_seqPrepend (h : IsBiLipschitzIFS K f c cBar)
    (i : Bool) (ω : ℕ → Bool) :
    ifsCodingMap K f (Dynamics.seqPrepend i ω) = f i (ifsCodingMap K f ω) :=
  Papers.arxiv_2403_15608.ifsCodingMap_seqPrepend
    h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy) i ω

/-- Dot-notation specialization of `ifsCodingMap_seqAppendWord` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.ifsCodingMap_seqAppendWord (h : IsBiLipschitzIFS K f c cBar)
    (w : List Bool) (ω : ℕ → Bool) :
    ifsCodingMap K f (Dynamics.seqAppendWord w ω) = Dynamics.wordMap f w (ifsCodingMap K f ω) :=
  Papers.arxiv_2403_15608.ifsCodingMap_seqAppendWord
    h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy) w ω

/-- Dot-notation specialization of `ifsCodingMap_mem_ifsCell_of_mem_wordCylinder`. -/
theorem IsBiLipschitzIFS.ifsCodingMap_mem_ifsCell_of_mem_wordCylinder
    (h : IsBiLipschitzIFS K f c cBar) {w : List Bool} {ω : ℕ → Bool}
    (hω : ω ∈ PiNat.wordCylinder w) : ifsCodingMap K f ω ∈ Dynamics.ifsCell f K w :=
  Papers.arxiv_2403_15608.ifsCodingMap_mem_ifsCell_of_mem_wordCylinder
    h.isCompact_K h.nonempty_K h.mapsTo_K
    h.cBar_nonneg h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy) hω

/-- Dot-notation specialization of `continuous_ifsCodingMap` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.continuous_ifsCodingMap (h : IsBiLipschitzIFS K f c cBar) :
    Continuous (ifsCodingMap K f) :=
  Papers.arxiv_2403_15608.continuous_ifsCodingMap
    h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy)

/-- Dot-notation specialization of `measurable_ifsCodingMap` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.measurable_ifsCodingMap (h : IsBiLipschitzIFS K f c cBar) :
    Measurable (ifsCodingMap K f) :=
  Papers.arxiv_2403_15608.measurable_ifsCodingMap
    h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy)

/-- Dot-notation specialization of `ifsAttractor_subset_K` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.ifsAttractor_subset_K (h : IsBiLipschitzIFS K f c cBar) :
    ifsAttractor K f ⊆ K :=
  Papers.arxiv_2403_15608.ifsAttractor_subset_K
    h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy)

/-- Dot-notation specialization of `subfractal_subset_K` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.subfractal_subset_K (h : IsBiLipschitzIFS K f c cBar)
    (Y : Set (ℕ → Bool)) : subfractal K f Y ⊆ K :=
  Papers.arxiv_2403_15608.subfractal_subset_K h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy) Y

/-- Dot-notation specialization of `isCompact_ifsAttractor` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.isCompact_ifsAttractor (h : IsBiLipschitzIFS K f c cBar) :
    IsCompact (ifsAttractor K f) :=
  Papers.arxiv_2403_15608.isCompact_ifsAttractor
    h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy)

/-- Dot-notation specialization of `isCompact_subfractal` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.isCompact_subfractal (h : IsBiLipschitzIFS K f c cBar)
    {Y : Set (ℕ → Bool)} (hY : IsClosed Y) : IsCompact (subfractal K f Y) :=
  Papers.arxiv_2403_15608.isCompact_subfractal h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy) hY

/-- Dot-notation specialization of `isBounded_subfractal` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.isBounded_subfractal (h : IsBiLipschitzIFS K f c cBar)
    (Y : Set (ℕ → Bool)) : Bornology.IsBounded (subfractal K f Y) :=
  Papers.arxiv_2403_15608.isBounded_subfractal h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy) Y

/-- Dot-notation specialization of `ifsAttractor_eq_union_image` for `IsBiLipschitzIFS`. -/
theorem IsBiLipschitzIFS.ifsAttractor_eq_union_image (h : IsBiLipschitzIFS K f c cBar) :
    ifsAttractor K f = f false '' ifsAttractor K f ∪ f true '' ifsAttractor K f :=
  Papers.arxiv_2403_15608.ifsAttractor_eq_union_image
    h.isCompact_K h.nonempty_K h.mapsTo_K h.cBar_nonneg
    h.cBar_lt_one (fun i _ hx _ hy ↦ h.dist_le i hx hy)

end BiLipschitzCodingDotAPI

end CodingMapAndSubfractal

/-! ### 3. Reverse Word Composition Counterexample on the Middle-Thirds Cantor IFS -/

section ReverseWordMapCounterexample

/-- Right-to-left composite map $f_{w_n} \circ f_{w_{n-1}} \circ \cdots \circ f_{w_1}$
(`Dynamics.wordMap F w.reverse`). -/
def reverseWordMap {X : Type*} (F : Bool → X → X) (w : List Bool) : X → X :=
  Dynamics.wordMap F w.reverse

lemma reverseWordMap_def {X : Type*} (F : Bool → X → X) (w : List Bool) :
    reverseWordMap F w = Dynamics.wordMap F w.reverse := rfl

@[simp, grind =]
lemma reverseWordMap_nil {X : Type*} (F : Bool → X → X) : reverseWordMap F [] = id := by
  simp [reverseWordMap_def, Dynamics.wordMap_nil]

@[simp, grind =]
lemma reverseWordMap_append {X : Type*} (F : Bool → X → X) (w₁ w₂ : List Bool) :
    reverseWordMap F (w₁ ++ w₂) = reverseWordMap F w₂ ∘ reverseWordMap F w₁ := by
  rw [reverseWordMap_def, List.reverse_append, Dynamics.wordMap_append,
    ← reverseWordMap_def, ← reverseWordMap_def]

@[simp, grind =]
lemma reverseWordMap_cons {X : Type*} (F : Bool → X → X) (i : Bool) (w : List Bool) :
    reverseWordMap F (i :: w) = reverseWordMap F w ∘ F i := by
  rw [← List.singleton_append, reverseWordMap_append]; rfl

/-- The compact unit interval $[0, 1] \subseteq \mathbb{R}^1$ in `EuclideanSpace ℝ (Fin 1)`. -/
def cantorUnitInterval : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

lemma cantorUnitInterval_def :
    cantorUnitInterval = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} := rfl

@[simp, grind =]
lemma mem_cantorUnitInterval_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ cantorUnitInterval ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := Iff.rfl

private lemma zero_mem_cantorUnitInterval : (0 : EuclideanSpace ℝ (Fin 1)) ∈ cantorUnitInterval :=
  by simp

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}^1$ in `EuclideanSpace ℝ (Fin 1)`. -/
def cantorOpenInterval : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}

lemma cantorOpenInterval_def :
    cantorOpenInterval = {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} := rfl

@[simp, grind =]
lemma mem_cantorOpenInterval_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ cantorOpenInterval ↔ 0 < x 0 ∧ x 0 < 1 := Iff.rfl

/-- The middle-thirds Cantor iterated function system on `EuclideanSpace ℝ (Fin 1)`:
$f_{\mathrm{false}}(x) = \frac{1}{3} x$ and
$f_{\mathrm{true}}(x) = \frac{1}{3} x + \frac{2}{3} e_0$. -/
noncomputable def cantorIFS (i : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  if i then (1 / 3 : ℝ) • x + EuclideanSpace.single 0 (2 / 3 : ℝ) else (1 / 3 : ℝ) • x

lemma cantorIFS_def (i : Bool) (x : EuclideanSpace ℝ (Fin 1)) :
    cantorIFS i x =
      if i then (1 / 3 : ℝ) • x + EuclideanSpace.single 0 (2 / 3 : ℝ) else (1 / 3 : ℝ) • x :=
  rfl

@[simp, grind =]
lemma cantorIFS_false (x : EuclideanSpace ℝ (Fin 1)) : cantorIFS false x = (1 / 3 : ℝ) • x := rfl

@[simp, grind =]
lemma cantorIFS_true (x : EuclideanSpace ℝ (Fin 1)) :
    cantorIFS true x = (1 / 3 : ℝ) • x + EuclideanSpace.single 0 (2 / 3 : ℝ) := rfl

private lemma norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp hsq

private lemma dist_cantorIFS (i : Bool) (x y : EuclideanSpace ℝ (Fin 1)) :
    dist (cantorIFS i x) (cantorIFS i y) = (1 / 3 : ℝ) * dist x y := by
  cases i
  · rw [cantorIFS_false, cantorIFS_false, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), ← dist_eq_norm]
  · rw [cantorIFS_true, cantorIFS_true, dist_add_right, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), ← dist_eq_norm]

/-- The middle-thirds Cantor IFS on $[0, 1] \subseteq \mathbb{R}^1$ satisfies `IsBiLipschitzIFS`
with contraction ratios $c_i = \bar{c}_i = 1 / 3$. -/
theorem isBiLipschitzIFS_cantorIFS :
    IsBiLipschitzIFS cantorUnitInterval cantorIFS (fun _ ↦ 1 / 3) (fun _ ↦ 1 / 3) := by
  refine ⟨?_, ⟨0, zero_mem_cantorUnitInterval⟩, ?_, fun _ ↦ by norm_num, fun _ ↦ le_rfl,
    fun _ ↦ by norm_num, fun i x _ y _ ↦ ?_⟩
  · refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · have heq : cantorUnitInterval =
          (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Icc (0 : ℝ) 1 := by
        ext x; simp [Set.mem_Icc]
      rw [heq]; exact isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun x hx ↦ ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one, abs_le]
      exact ⟨by linarith [hx.1], hx.2⟩
  · intro i x hx
    cases i
    · simp only [cantorIFS_false, mem_cantorUnitInterval_iff, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · simp only [cantorIFS_true, mem_cantorUnitInterval_iff, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.single_apply, ite_true]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [dist_cantorIFS]; exact ⟨le_rfl, le_rfl⟩

/-- The middle-thirds Cantor IFS satisfies `SatisfiesSubfractalOSC` with open witness
$V = (0, 1) \subseteq [0, 1]$. -/
theorem satisfiesSubfractalOSC_cantorIFS :
    SatisfiesSubfractalOSC cantorUnitInterval cantorIFS := by
  refine ⟨cantorOpenInterval, ?_, ?_, fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩, ?_, ?_⟩
  · have heq : cantorOpenInterval =
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
      ext x; simp [Set.mem_Ioo]
    rw [heq]; exact isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  · refine ⟨EuclideanSpace.single 0 (1 / 2 : ℝ), ?_⟩
    simp only [mem_cantorOpenInterval_iff, PiLp.single_apply, ite_true]; norm_num
  · intro i x hx
    cases i
    · simp only [cantorIFS_false, mem_cantorOpenInterval_iff, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · simp only [cantorIFS_true, mem_cantorOpenInterval_iff, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.single_apply, ite_true]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hxy
    simp only [cantorIFS_true, cantorIFS_false, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ite_true] at h0
    linarith [hx.2, hy.1]

/-- The alternating symbolic sequence $\omega_n = \mathrm{decide}(n \bmod 2 = 1)$. -/
def alternatingSeq (n : ℕ) : Bool := decide (n % 2 = 1)

lemma alternatingSeq_def (n : ℕ) : alternatingSeq n = decide (n % 2 = 1) := rfl

@[simp, grind =]
lemma alternatingSeq_apply (n : ℕ) : alternatingSeq n = decide (n % 2 = 1) := rfl

private noncomputable abbrev altRevCell (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  reverseWordMap cantorIFS (Dynamics.seqRestrict alternatingSeq n) '' cantorUnitInterval

private lemma altRevCell_nonempty (n : ℕ) : (altRevCell n).Nonempty :=
  ⟨_, Set.mem_image_of_mem _ zero_mem_cantorUnitInterval⟩

private lemma altRevCell_isBounded (n : ℕ) : Bornology.IsBounded (altRevCell n) := by
  refine isBiLipschitzIFS_cantorIFS.isBounded_K.subset ?_
  rw [altRevCell, reverseWordMap_def]
  exact (isBiLipschitzIFS_cantorIFS.mapsTo_wordMap _).image_subset

private lemma altRevCell_succ_subset (n : ℕ) :
    altRevCell (n + 1) ⊆ cantorIFS (alternatingSeq n) '' cantorUnitInterval := by
  rw [altRevCell, Dynamics.seqRestrict_succ_append, reverseWordMap_append, Set.image_comp]
  have hstep : reverseWordMap cantorIFS [alternatingSeq n] = cantorIFS (alternatingSeq n) := rfl
  rw [hstep]; refine Set.image_mono ?_
  rw [reverseWordMap_def]; exact (isBiLipschitzIFS_cantorIFS.mapsTo_wordMap _).image_subset

private lemma one_third_le_dist_altRevCell {n : ℕ} (hn : 1 ≤ n)
    {x y : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ altRevCell n) (hy : y ∈ altRevCell (n + 1)) :
    (1 / 3 : ℝ) ≤ dist x y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m] at hx hy
  have hx_br := altRevCell_succ_subset m hx
  have hy_br := altRevCell_succ_subset (m + 1) hy
  have hcoord : (1 / 3 : ℝ) ≤ |x 0 - y 0| := by
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hm0 : alternatingSeq (2 * k) = false := by simp [alternatingSeq_apply]
      have hm1 : alternatingSeq (2 * k + 1) = true := by simp [alternatingSeq_apply]
      rw [hm0] at hx_br; rw [hm1] at hy_br
      rcases hx_br with ⟨u, hu, rfl⟩; rcases hy_br with ⟨v, hv, rfl⟩
      simp only [cantorIFS_false, cantorIFS_true, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, ite_true]
      rw [abs_of_nonpos (by linarith [hu.2, hv.1])]; linarith [hu.2, hv.1]
    · have hm0 : alternatingSeq (2 * k + 1) = true := by simp [alternatingSeq_apply]
      have hm1 : alternatingSeq (2 * k + 1 + 1) = false := by simp [alternatingSeq_apply]; omega
      rw [hm0] at hx_br; rw [hm1] at hy_br
      rcases hx_br with ⟨u, hu, rfl⟩; rcases hy_br with ⟨v, hv, rfl⟩
      simp only [cantorIFS_false, cantorIFS_true, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, ite_true]
      rw [abs_of_nonneg (by linarith [hu.1, hv.2])]; linarith [hu.1, hv.2]
  calc
    (1 / 3 : ℝ) ≤ |x 0 - y 0| := hcoord
    _ = ‖(x - y) 0‖ := by rw [PiLp.sub_apply, Real.norm_eq_abs]
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
    _ = dist x y := (dist_eq_norm x y).symm

private lemma ofReal_one_third_le_hausdorffEDist_altRevCell (n : ℕ) (hn : 1 ≤ n) :
    ENNReal.ofReal (1 / 3 : ℝ) ≤ Metric.hausdorffEDist (altRevCell n) (altRevCell (n + 1)) := by
  have hx0 : reverseWordMap cantorIFS (Dynamics.seqRestrict alternatingSeq n) 0 ∈ altRevCell n :=
    Set.mem_image_of_mem _ zero_mem_cantorUnitInterval
  refine (Metric.le_infEDist.mpr fun y hy ↦ ?_).trans
    (Metric.infEDist_le_hausdorffEDist_of_mem hx0)
  rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (one_third_le_dist_altRevCell hn hx0 hy)

/-- Under right-to-left word composition (`reverseWordMap`), consecutive cylinder images of the
alternating sequence on the middle-thirds Cantor IFS stay at Hausdorff distance at least $1 / 3$
for every $n \ge 1$. -/
theorem one_third_le_hausdorffDist_reverseWordMap_cantorIFS (n : ℕ) (hn : 1 ≤ n) :
    (1 / 3 : ℝ) ≤
      Metric.hausdorffDist
        (reverseWordMap cantorIFS (Dynamics.seqRestrict alternatingSeq n) '' cantorUnitInterval)
        (reverseWordMap cantorIFS (Dynamics.seqRestrict alternatingSeq (n + 1)) ''
          cantorUnitInterval) := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (altRevCell_nonempty n) (altRevCell_nonempty (n + 1))
    (altRevCell_isBounded n) (altRevCell_isBounded (n + 1))
  rw [Metric.hausdorffDist, ← ENNReal.ofReal_le_iff_le_toReal hfin]
  exact ofReal_one_third_le_hausdorffEDist_altRevCell n hn

/-- Under right-to-left word composition (`reverseWordMap`), there is no set $A \subseteq
\mathbb{R}^1$ to which the alternating cylinder images converge in extended Hausdorff distance. -/
theorem not_exists_tendsto_hausdorffEDist_reverseWordMap_cantorIFS :
    ¬ ∃ A : Set (EuclideanSpace ℝ (Fin 1)),
      Tendsto (fun n ↦ Metric.hausdorffEDist
        (reverseWordMap cantorIFS (Dynamics.seqRestrict alternatingSeq n) '' cantorUnitInterval) A)
        atTop (𝓝 0) := by
  rintro ⟨A, hA⟩
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 6 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
  rcases (Filter.Tendsto.eventually_lt_const hpos hA).exists_forall_of_atTop with ⟨N, hN⟩
  set n : ℕ := max N 1
  have hlow := ofReal_one_third_le_hausdorffEDist_altRevCell n (le_max_right N 1)
  have htri : Metric.hausdorffEDist (altRevCell n) (altRevCell (n + 1)) ≤
      Metric.hausdorffEDist (altRevCell n) A + Metric.hausdorffEDist (altRevCell (n + 1)) A :=
    Metric.hausdorffEDist_triangle.trans_eq (by rw [Metric.hausdorffEDist_comm (s := A)])
  have hlt : Metric.hausdorffEDist (altRevCell n) A +
      Metric.hausdorffEDist (altRevCell (n + 1)) A < ENNReal.ofReal (1 / 3 : ℝ) := by
    calc
      _ < ENNReal.ofReal (1 / 6 : ℝ) + ENNReal.ofReal (1 / 6 : ℝ) :=
          ENNReal.add_lt_add (hN n (le_max_left N 1))
            (hN (n + 1) ((le_max_left N 1).trans (Nat.le_succ n)))
      _ = ENNReal.ofReal (1 / 3 : ℝ) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  exact (hlow.trans_lt (htri.trans_lt hlt)).false

/-- Under right-to-left word composition (`reverseWordMap`), there is no nonempty bounded set
$A \subseteq \mathbb{R}^1$ to which the alternating cylinder images converge in Hausdorff
distance. -/
theorem not_exists_tendsto_hausdorffDist_reverseWordMap_cantorIFS :
    ¬ ∃ A : Set (EuclideanSpace ℝ (Fin 1)), A.Nonempty ∧ Bornology.IsBounded A ∧
      Tendsto (fun n ↦ Metric.hausdorffDist
        (reverseWordMap cantorIFS (Dynamics.seqRestrict alternatingSeq n) '' cantorUnitInterval) A)
        atTop (𝓝 0) := by
  rintro ⟨A, hA_ne, hA_bdd, hA_tend⟩
  apply not_exists_tendsto_hausdorffEDist_reverseWordMap_cantorIFS
  refine ⟨A, ?_⟩
  have h_ofReal : Tendsto (fun n ↦ ENNReal.ofReal (Metric.hausdorffDist (altRevCell n) A))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hA_tend
  refine h_ofReal.congr fun n ↦ ENNReal.ofReal_toReal ?_
  exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (altRevCell_nonempty n) hA_ne (altRevCell_isBounded n) hA_bdd

/-- Under right-to-left word composition (`reverseWordMap`), there is no point $p \in \mathbb{R}^1$
with $d_{\mathrm{H}}(f_{\omega|_n}([0, 1]), \{p\}) \to 0$ for the alternating sequence $\omega$. -/
theorem not_exists_point_tendsto_hausdorffDist_reverseWordMap_cantorIFS :
    ¬ ∃ p : EuclideanSpace ℝ (Fin 1),
      Tendsto (fun n ↦ Metric.hausdorffDist
        (reverseWordMap cantorIFS (Dynamics.seqRestrict alternatingSeq n) '' cantorUnitInterval)
        {p}) atTop (𝓝 0) := by
  rintro ⟨p, hp⟩
  exact not_exists_tendsto_hausdorffDist_reverseWordMap_cantorIFS
    ⟨{p}, Set.singleton_nonempty p, Bornology.isBounded_singleton, hp⟩

end ReverseWordMapCounterexample

/-! ### 4. Fractal Dimension Hierarchy -/

section DimensionHierarchy

/-- For every subset $E \subseteq \mathbb{R}^d$,
$\dim_{\mathrm{H}}(E) \le \underline{\dim}_{\mathrm{B}}(E) \le \overline{\dim}_{\mathrm{B}}(E)$. -/
theorem dimH_le_lowerBoxDim_le_upperBoxDim {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    dimH E ≤ Metric.lowerBoxDim E ∧ Metric.lowerBoxDim E ≤ Metric.upperBoxDim E :=
  ⟨Metric.dimH_le_lowerBoxDim E, Metric.lowerBoxDim_le_upperBoxDim E⟩

end DimensionHierarchy

/-! ### 5. Shift-Invariant Banach Limits -/

section BanachLimit

/-- The unilateral left-shift operator $(\sigma f)_n = f_{n + 1}$ on bounded real sequences
$\mathbb{N} \to_{\mathrm{b}} \mathbb{R}$. -/
def shiftBoundedSeq (f : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  f.compContinuous ⟨Nat.succ, continuous_of_discreteTopology⟩

lemma shiftBoundedSeq_def (f : ℕ →ᵇ ℝ) :
    shiftBoundedSeq f = f.compContinuous ⟨Nat.succ, continuous_of_discreteTopology⟩ := rfl

@[simp, grind =]
lemma shiftBoundedSeq_apply (f : ℕ →ᵇ ℝ) (n : ℕ) : shiftBoundedSeq f n = f (n + 1) := rfl

@[simp]
lemma shiftBoundedSeq_zero : shiftBoundedSeq 0 = 0 := by ext n; simp

@[simp]
lemma shiftBoundedSeq_add (f g : ℕ →ᵇ ℝ) :
    shiftBoundedSeq (f + g) = shiftBoundedSeq f + shiftBoundedSeq g := rfl

@[simp]
lemma shiftBoundedSeq_sub (f g : ℕ →ᵇ ℝ) :
    shiftBoundedSeq (f - g) = shiftBoundedSeq f - shiftBoundedSeq g := rfl

@[simp]
lemma shiftBoundedSeq_neg (f : ℕ →ᵇ ℝ) : shiftBoundedSeq (-f) = -shiftBoundedSeq f := by
  ext n; simp

@[simp]
lemma shiftBoundedSeq_smul (c : ℝ) (f : ℕ →ᵇ ℝ) :
    shiftBoundedSeq (c • f) = c • shiftBoundedSeq f := by ext n; simp

@[simp, grind =]
lemma shiftBoundedSeq_iterate_apply (k : ℕ) (f : ℕ →ᵇ ℝ) (n : ℕ) :
    shiftBoundedSeq^[k] f n = f (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftBoundedSeq_apply, ih (n + 1)]
    congr 1; omega

/-- A generalized limit $\omega : (\mathbb{N} \to_{\mathrm{b}} \mathbb{R}) \to \mathbb{R}$ is a
shift-invariant *Banach limit* if $\omega(\sigma f) = \omega(f)$ for every bounded sequence $f$. -/
def IsBanachLimit (ω : TauCeti.GeneralizedLimit) : Prop :=
  ∀ f : ℕ →ᵇ ℝ, ω (shiftBoundedSeq f) = ω f

lemma isBanachLimit_def (ω : TauCeti.GeneralizedLimit) :
    IsBanachLimit ω = ∀ f : ℕ →ᵇ ℝ, ω (shiftBoundedSeq f) = ω f := rfl

@[simp, grind =]
lemma isBanachLimit_iff {ω : TauCeti.GeneralizedLimit} :
    IsBanachLimit ω ↔ ∀ f : ℕ →ᵇ ℝ, ω (shiftBoundedSeq f) = ω f := Iff.rfl

/-- Shift invariance $\omega(\sigma f) = \omega(f)$ for a Banach limit $\omega$. -/
theorem IsBanachLimit.map_shiftBoundedSeq {ω : TauCeti.GeneralizedLimit} (hω : IsBanachLimit ω)
    (f : ℕ →ᵇ ℝ) : ω (shiftBoundedSeq f) = ω f := hω f

/-- Iterated shift invariance $\omega(\sigma^k f) = \omega(f)$ for a Banach limit $\omega$. -/
theorem IsBanachLimit.map_shiftBoundedSeq_iterate {ω : TauCeti.GeneralizedLimit}
    (hω : IsBanachLimit ω) (k : ℕ) (f : ℕ →ᵇ ℝ) : ω (shiftBoundedSeq^[k] f) = ω f := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hω.map_shiftBoundedSeq, ih]

section Existence

private def shiftUpperBounds (f : ℕ → ℝ) : Set ℝ :=
  {c | ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (s : ι → ℕ),
    ∀ᶠ n in atTop, (𝔼 i, f (n + s i)) ≤ c}

private lemma mem_shiftUpperBounds_of_eventually_le {f : ℕ → ℝ} {c : ℝ}
    (h : ∀ᶠ n in atTop, f n ≤ c) : c ∈ shiftUpperBounds f :=
  ⟨Unit, inferInstance, inferInstance, fun _ ↦ 0, by simpa using h⟩

private lemma neg_norm_le_of_mem_shiftUpperBounds {f : ℕ →ᵇ ℝ} {c : ℝ}
    (hc : c ∈ shiftUpperBounds f) : -‖f‖ ≤ c := by
  obtain ⟨ι, _, _, s, h⟩ := hc
  obtain ⟨n, hn⟩ := h.exists
  exact (Finset.le_expect Finset.univ_nonempty fun i _ ↦ f.neg_norm_le_apply _).trans hn

private lemma add_mem_shiftUpperBounds {f g : ℕ → ℝ} {c d : ℝ}
    (hc : c ∈ shiftUpperBounds f) (hd : d ∈ shiftUpperBounds g) :
    c + d ∈ shiftUpperBounds (f + g) := by
  obtain ⟨ι, _, _, s, hc⟩ := hc
  obtain ⟨κ, _, _, t, hd⟩ := hd
  refine ⟨ι × κ, inferInstance, inferInstance, fun p ↦ s p.1 + t p.2, ?_⟩
  filter_upwards [eventually_all.2 fun j ↦ (tendsto_add_atTop_nat (t j)).eventually hc,
    eventually_all.2 fun i ↦ (tendsto_add_atTop_nat (s i)).eventually hd] with n hc hd
  simp only [Pi.add_apply, Finset.expect_add_distrib, ← Finset.univ_product_univ,
    Finset.expect_product]
  rw [Finset.expect_comm]
  refine add_le_add (Finset.expect_le Finset.univ_nonempty fun j _ ↦ ?_)
    (Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_)
  · simpa [Nat.add_assoc, Nat.add_comm (t j)] using hc j
  · simpa [Nat.add_assoc] using hd i

private lemma smul_mem_shiftUpperBounds {f : ℕ → ℝ} {c r : ℝ} (hr : 0 ≤ r)
    (hc : c ∈ shiftUpperBounds f) : r * c ∈ shiftUpperBounds (r • f) := by
  obtain ⟨ι, _, _, s, hc⟩ := hc
  refine ⟨ι, inferInstance, inferInstance, s, hc.mono fun n hn ↦ ?_⟩
  simpa [← Finset.mul_expect] using mul_le_mul_of_nonneg_left hn hr

private lemma two_mul_norm_div_mem_shiftUpperBounds (f : ℕ →ᵇ ℝ) {N : ℕ} (hN : 0 < N) :
    2 * ‖f‖ / N ∈ shiftUpperBounds ⇑(f - shiftBoundedSeq f) := by
  have hne : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine ⟨Fin N, inferInstance, hne, fun j ↦ (j : ℕ), Eventually.of_forall fun n ↦ ?_⟩
  have hsum : ∑ j : Fin N, (f - shiftBoundedSeq f) (n + (j : ℕ)) = f n - f (n + N) := by
    simp only [FunLike.coe_sub, Pi.sub_apply, shiftBoundedSeq_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ f (n + j) - f (n + j + 1))]
    simpa only [Nat.add_assoc, Nat.add_zero] using Finset.sum_range_sub' (fun j ↦ f (n + j)) N
  rw [Fintype.expect_eq_sum_div_card, hsum, Fintype.card_fin]
  gcongr
  linarith [f.apply_le_norm n, f.neg_norm_le_apply (n + N)]

private noncomputable def shiftUpperBound (f : ℕ →ᵇ ℝ) : ℝ := sInf (shiftUpperBounds f)

private lemma bddBelow_shiftUpperBounds (f : ℕ →ᵇ ℝ) : BddBelow (shiftUpperBounds f) :=
  ⟨-‖f‖, fun _ ↦ neg_norm_le_of_mem_shiftUpperBounds⟩

private lemma nonempty_shiftUpperBounds (f : ℕ →ᵇ ℝ) : (shiftUpperBounds f).Nonempty :=
  ⟨‖f‖, mem_shiftUpperBounds_of_eventually_le (Eventually.of_forall f.apply_le_norm)⟩

private lemma shiftUpperBound_le_of_eventually_le {f : ℕ →ᵇ ℝ} {c : ℝ}
    (h : ∀ᶠ n in atTop, f n ≤ c) : shiftUpperBound f ≤ c :=
  csInf_le (bddBelow_shiftUpperBounds f) (mem_shiftUpperBounds_of_eventually_le h)

private lemma shiftUpperBound_add_le (f g : ℕ →ᵇ ℝ) :
    shiftUpperBound (f + g) ≤ shiftUpperBound f + shiftUpperBound g := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (nonempty_shiftUpperBounds f) fun c hc ↦ ?_
  rw [sub_le_comm]
  refine le_csInf (nonempty_shiftUpperBounds g) fun d hd ↦ ?_
  rw [sub_le_iff_le_add']
  exact csInf_le (bddBelow_shiftUpperBounds _) (add_mem_shiftUpperBounds hc hd)

private lemma shiftUpperBound_smul_le {r : ℝ} (hr : 0 ≤ r) (f : ℕ →ᵇ ℝ) :
    shiftUpperBound (r • f) ≤ r * shiftUpperBound f := by
  simp only [shiftUpperBound]
  rw [← smul_eq_mul, ← Real.sInf_smul_of_nonneg hr]
  refine csInf_le_csInf (bddBelow_shiftUpperBounds _)
    ((nonempty_shiftUpperBounds f).smul_set) ?_
  rintro _ ⟨c, hc, rfl⟩
  exact smul_mem_shiftUpperBounds hr hc

private lemma shiftUpperBound_smul {r : ℝ} (hr : 0 < r) (f : ℕ →ᵇ ℝ) :
    shiftUpperBound (r • f) = r * shiftUpperBound f := by
  refine le_antisymm (shiftUpperBound_smul_le hr.le f) ?_
  have h := shiftUpperBound_smul_le (inv_nonneg.2 hr.le) (r • f)
  rw [inv_smul_smul₀ hr.ne'] at h
  rwa [← le_inv_mul_iff₀ hr]

private lemma shiftUpperBound_sub_shift_nonpos (f : ℕ →ᵇ ℝ) :
    shiftUpperBound (f - shiftBoundedSeq f) ≤ 0 := by
  refine ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖f‖)) ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact csInf_le (bddBelow_shiftUpperBounds _) (two_mul_norm_div_mem_shiftUpperBounds f hN)

private lemma shiftUpperBound_zero_nonneg : 0 ≤ shiftUpperBound 0 :=
  le_csInf (nonempty_shiftUpperBounds 0) fun _ hc ↦ by
    simpa using neg_norm_le_of_mem_shiftUpperBounds hc

/-- Existence of a shift-invariant Banach limit on bounded real sequences `ℕ →ᵇ ℝ`. -/
theorem exists_isBanachLimit : ∃ ω : TauCeti.GeneralizedLimit, IsBanachLimit ω := by
  let f₀ : (ℕ →ᵇ ℝ) →ₗ.[ℝ] ℝ := ⟨⊥, 0⟩
  have h₀ : ∀ x : f₀.domain, f₀ x ≤ shiftUpperBound x := by
    rintro ⟨x, hx⟩
    obtain rfl : x = 0 := (Submodule.mem_bot ℝ).mp hx
    simpa [f₀] using shiftUpperBound_zero_nonneg
  obtain ⟨φ, -, hφ⟩ := exists_extension_of_le_sublinear f₀ shiftUpperBound
    (fun r hr f ↦ shiftUpperBound_smul hr f) shiftUpperBound_add_le h₀
  have hle {f : ℕ →ᵇ ℝ} {c : ℝ} (h : ∀ᶠ n in atTop, f n ≤ c) : φ f ≤ c :=
    (hφ f).trans (shiftUpperBound_le_of_eventually_le h)
  have hge {f : ℕ →ᵇ ℝ} {c : ℝ} (h : ∀ᶠ n in atTop, c ≤ f n) : c ≤ φ f := by
    have hneg := hle (f := -f) (c := -c) (h.mono fun n hn ↦ by simpa using hn)
    rw [map_neg] at hneg; linarith
  refine ⟨TauCeti.GeneralizedLimit.mk₀ φ (fun f hf ↦ hge (Eventually.of_forall hf))
    (fun f c hf ↦ ?_), isBanachLimit_iff.2 fun f ↦ ?_⟩
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ hle ?_)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    · exact hf.eventually (Iic_mem_nhds (lt_add_of_pos_right c hε))
    · rw [← sub_le_iff_le_add]
      exact hge (hf.eventually (Ici_mem_nhds (sub_lt_self c hε)))
  · have h₁ := (hφ _).trans (shiftUpperBound_sub_shift_nonpos f)
    have h₂ := (hφ _).trans (shiftUpperBound_sub_shift_nonpos (-f))
    simp only [map_sub, map_neg, shiftBoundedSeq_neg] at h₁ h₂
    simp only [TauCeti.GeneralizedLimit.mk₀_apply]
    linarith

end Existence

end BanachLimit

end Papers.arxiv_2403_15608
