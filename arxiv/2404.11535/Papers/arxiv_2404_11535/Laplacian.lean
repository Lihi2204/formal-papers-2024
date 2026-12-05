module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535,
   https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, and Lejla
Smajlović, "Constructing heat kernels on infinite graphs", arXiv:2404.11535 (v1),
https://arxiv.org/abs/2404.11535. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2404.11535/README.md.
-/

public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import PaperLib.Probability.Independence.DependencyGraph
public import Papers.arxiv_2404_11535.Setup
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Weighted Graph Laplacian, Heat Kernel Specification, and Concrete Graph Instances

This module formalizes the vertex-weighted graph Laplacian $\Delta_G$, its $L^\infty(\theta)$ and
$L^2(\theta)$ boundedness under `(G1)`, the heat operator $L_{G,x} = \Delta_{G,x} + \partial_t$,
the heat kernel specification `IsHeatKernel`, and concrete instantiations on $\mathbb{Z}$ and
$(q + 1)$-regular trees $T_{q+1}$.

## Main declarations

- **Weighted graph Laplacian**: `graphWeightLaplacian`, `InLaplacianL2Domain`,
  `summable_graphWeightLaplacian_terms`, `norm_graphWeightLaplacian_le`,
  `norm_graphWeightLaplacian_le_of_inLpTheta_top`, `inLpTheta_top_graphWeightLaplacian`,
  `inLpTheta_two_graphWeightLaplacian`, and `lpThetaNorm_two_graphWeightLaplacian_le`.
- **Heat operator and heat kernel**: `heatOp`, `IsHeatKernel`, `isHeatKernel_iff`.
- **Concrete instances**: full instantiations on $\mathbb{Z}$ (`SimpleGraph.intLineGraph`,
  `laplacianSupRatio_intLine`) and on the $(q + 1)$-regular tree
  `SimpleGraph.RegularTreeVertex (q + 1)` (`[NeZero q]`, `laplacianSupRatio_regularTree`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.11535v1`):
- Section 2 (`\label{ref our setup}`): $\Delta_G$ (`\label{eq. lapl operator}`),
  $\mathcal{D}(\Delta_G)$, boundedness on $L^2(\theta)$, and heat kernel initial condition
  (`\label{eq. initial cond}`).
- Section 4 (`\label{sec:The-parametrix-construction}`): $L_G = \Delta_G + \partial_t$.
- Section 5 (`\label{sec. Dirac delta param}`): $\mathbb{Z}$ and $T_{q+1}$ examples.
-/

@[expose] public section

open scoped ENNReal NNReal Topology Filter

namespace Papers.arxiv_2404_11535

open WeightedGraph

/-! ### 1. The Weighted Graph Laplacian $\Delta_G$ and $L^2(\theta)$ Boundedness -/

section GraphLaplacian

section LaplacianBasic

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weighted graph Laplacian
$(\Delta_G f)(x) = \theta(x)^{-1} \sum_{y \in V} w(x, y) (f(x) - f(y))$ acting on $E$-valued
functions on $V$. -/
noncomputable def graphWeightLaplacian (w : V → V → ℝ) (θ : V → ℝ) (f : V → E) (x : V) : E :=
  (θ x)⁻¹ • ∑' y : V, w x y • (f x - f y)

lemma graphWeightLaplacian_def (w : V → V → ℝ) (θ : V → ℝ) (f : V → E) (x : V) :
    graphWeightLaplacian w θ f x = (θ x)⁻¹ • ∑' y : V, w x y • (f x - f y) := rfl

lemma graphWeightLaplacian_real (w : V → V → ℝ) (θ : V → ℝ) (f : V → ℝ) (x : V) :
    graphWeightLaplacian w θ f x = (θ x)⁻¹ * ∑' y : V, w x y * (f x - f y) := rfl

lemma graphWeightLaplacian_real_eq_inv_mul_formalLaplacian
    (w : V → V → ℝ) (θ : V → ℝ) (f : V → ℝ) (x : V) :
    graphWeightLaplacian w θ f x = (θ x)⁻¹ * formalLaplacian w f x := by
  rw [graphWeightLaplacian_real, formalLaplacian_def]

@[simp, grind =]
lemma graphWeightLaplacian_zero (w : V → V → ℝ) (θ : V → ℝ) (x : V) :
    graphWeightLaplacian w θ (0 : V → E) x = 0 := by simp [graphWeightLaplacian_def]

@[simp]
lemma graphWeightLaplacian_const (w : V → V → ℝ) (θ : V → ℝ) (c : E) (x : V) :
    graphWeightLaplacian w θ (fun _ ↦ c) x = 0 := by simp [graphWeightLaplacian_def]

lemma graphWeightLaplacian_neg (w : V → V → ℝ) (θ : V → ℝ) (f : V → E) (x : V) :
    graphWeightLaplacian w θ (-f) x = -graphWeightLaplacian w θ f x := by
  rw [graphWeightLaplacian_def, graphWeightLaplacian_def, ← smul_neg, ← tsum_neg]
  refine congrArg ((θ x)⁻¹ • ·) (tsum_congr fun y ↦ ?_)
  simp only [Pi.neg_apply]; rw [← smul_neg]; exact congrArg (w x y • ·) (by abel)

lemma graphWeightLaplacian_smul (w : V → V → ℝ) (θ : V → ℝ) (c : ℝ) (f : V → E) (x : V) :
    graphWeightLaplacian w θ (c • f) x = c • graphWeightLaplacian w θ f x := by
  rw [graphWeightLaplacian_def, graphWeightLaplacian_def, smul_comm c (θ x)⁻¹,
    ← tsum_const_smul'' c]
  refine congrArg ((θ x)⁻¹ • ·) (tsum_congr fun y ↦ ?_)
  simp only [Pi.smul_apply]; rw [← smul_sub, smul_comm]

lemma graphWeightLaplacian_add {w : V → V → ℝ} (θ : V → ℝ) {f g : V → E} (x : V)
    (hf : Summable (fun y : V ↦ w x y • (f x - f y)))
    (hg : Summable (fun y : V ↦ w x y • (g x - g y))) :
    graphWeightLaplacian w θ (f + g) x =
      graphWeightLaplacian w θ f x + graphWeightLaplacian w θ g x := by
  rw [graphWeightLaplacian_def, graphWeightLaplacian_def, graphWeightLaplacian_def, ← smul_add,
    ← hf.tsum_add hg]
  refine congrArg ((θ x)⁻¹ • ·) (tsum_congr fun y ↦ ?_)
  simp only [Pi.add_apply]; rw [← smul_add]; exact congrArg (w x y • ·) (by abel)

lemma graphWeightLaplacian_sub {w : V → V → ℝ} (θ : V → ℝ) {f g : V → E} (x : V)
    (hf : Summable (fun y : V ↦ w x y • (f x - f y)))
    (hg : Summable (fun y : V ↦ w x y • (g x - g y))) :
    graphWeightLaplacian w θ (f - g) x =
      graphWeightLaplacian w θ f x - graphWeightLaplacian w θ g x := by
  rw [sub_eq_add_neg, graphWeightLaplacian_add θ x hf (hg.neg.congr fun y ↦ by
    simp only [Pi.neg_apply]; rw [← smul_neg]; exact congrArg (w x y • ·) (by abel)),
    graphWeightLaplacian_neg, sub_eq_add_neg]

private lemma summable_norm_graphWeightLaplacian_terms_of_bdd {w : V → V → ℝ}
    (hw : IsGraphWeight w) {f : V → E} {B : ℝ} (hf : ∀ y : V, ‖f y‖ ≤ B) (x : V) :
    Summable (fun y : V ↦ ‖w x y • (f x - f y)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
    ((hw.summable x).mul_right (‖f x‖ + B))
  rw [norm_smul, Real.norm_of_nonneg (hw.nonneg x y)]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hf y]))
    (hw.nonneg x y)

/-- For a graph weight $w$ and any bounded function $f : V \to E$, the Laplacian terms
$y \mapsto w(x, y) \cdot (f(x) - f(y))$ are summable at every vertex $x$. -/
theorem summable_graphWeightLaplacian_terms [CompleteSpace E] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {f : V → E} {B : ℝ} (hf : ∀ y : V, ‖f y‖ ≤ B) (x : V) :
    Summable (fun y : V ↦ w x y • (f x - f y)) :=
  Summable.of_norm (summable_norm_graphWeightLaplacian_terms_of_bdd hw hf x)

/-- Under `(G3)`, the Laplacian terms $y \mapsto w(x, y) \cdot (f(x) - f(y))$ are summable for
every $f : V \to E$. -/
theorem summable_graphWeightLaplacian_terms_of_locallyFinite (w : V → V → ℝ)
    [hfin : IsCombinatorialLocallyFinite w] (f : V → E) (x : V) :
    Summable (fun y : V ↦ w x y • (f x - f y)) := by
  refine summable_of_ne_finset_zero (s := (hfin.finite_neighbors x).toFinset) fun y hy ↦ ?_
  have h0 : w x y = 0 := by
    by_contra hne
    exact hy ((hfin.finite_neighbors x).mem_toFinset.mpr hne)
  rw [h0, zero_smul]

/-- Pointwise bound $\|(\Delta_G f)(x)\| \le 2 M B$ for bounded functions $\|f\|_\infty \le B$
under `(G1)`. -/
theorem norm_graphWeightLaplacian_le {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ} (hw : IsGraphWeight w)
    (hθ : ∀ x, 0 < θ x) [hbd : IsLaplacianBounded w θ M] {f : V → E} {B : ℝ}
    (hf : ∀ y : V, ‖f y‖ ≤ B) (x : V) : ‖graphWeightLaplacian w θ f x‖ ≤ 2 * M * B := by
  have hs := summable_norm_graphWeightLaplacian_terms_of_bdd hw hf x
  rw [graphWeightLaplacian_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hθ x).le)]
  have hts : ‖∑' y : V, w x y • (f x - f y)‖ ≤ ∑' y : V, w x y * (2 * B) := by
    refine (norm_tsum_le_tsum_norm hs).trans ?_
    refine hs.tsum_le_tsum (fun y ↦ ?_) ((hw.summable x).mul_right (2 * B))
    rw [norm_smul, Real.norm_of_nonneg (hw.nonneg x y)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hf x, hf y]))
      (hw.nonneg x y)
  rw [tsum_mul_right, ← weightedDegree_def] at hts
  calc (θ x)⁻¹ * ‖∑' y : V, w x y • (f x - f y)‖
      ≤ (θ x)⁻¹ * (weightedDegree w x * (2 * B)) :=
        mul_le_mul_of_nonneg_left hts (inv_nonneg.mpr (hθ x).le)
    _ = (weightedDegree w x / θ x) * (2 * B) := by ring
    _ ≤ M * (2 * B) :=
        mul_le_mul_of_nonneg_right (hbd.ratio_le x) (by linarith [norm_nonneg (f x), hf x])
    _ = 2 * M * B := by ring

/-- Pointwise bound $\|(\Delta_G f)(x)\| \le 2 M \|f\|_{\infty, \theta}$ for
$f \in L^\infty(\theta)$ under `(G1)`. -/
theorem norm_graphWeightLaplacian_le_of_inLpTheta_top [Countable V] {w : V → V → ℝ} {θ : V → ℝ}
    {M : ℝ} (hw : IsGraphWeight w) (hθ : ∀ x, 0 < θ x) [IsLaplacianBounded w θ M]
    {f : V → E} (hf : InLpTheta θ ∞ f) (x : V) :
    ‖graphWeightLaplacian w θ f x‖ ≤ 2 * M * lpThetaNorm θ ∞ f :=
  norm_graphWeightLaplacian_le hw hθ (norm_apply_le_lpThetaNorm_top hθ hf) x

/-- Under `(G1)`, $\Delta_G$ maps $L^\infty(\theta)$ into $L^\infty(\theta)$. -/
theorem inLpTheta_top_graphWeightLaplacian [Countable V] {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    (hw : IsGraphWeight w) (hθ : ∀ x, 0 < θ x) [IsLaplacianBounded w θ M]
    {f : V → E} (hf : InLpTheta θ ∞ f) : InLpTheta θ ∞ (graphWeightLaplacian w θ f) :=
  inLpTheta_top_of_bdd hθ (norm_graphWeightLaplacian_le_of_inLpTheta_top (M := M) hw hθ hf)

/-- The natural $L^2(\theta)$ domain $\mathcal{D}(\Delta_G) =
\{f \in L^2(\theta) \mid \Delta_G f \in L^2(\theta)\}$ of the graph Laplacian. -/
def InLaplacianL2Domain (w : V → V → ℝ) (θ : V → ℝ) (f : V → E) : Prop :=
  InLpTheta θ 2 f ∧ InLpTheta θ 2 (graphWeightLaplacian w θ f)

lemma inLaplacianL2Domain_def (w : V → V → ℝ) (θ : V → ℝ) (f : V → E) :
    InLaplacianL2Domain w θ f = (InLpTheta θ 2 f ∧ InLpTheta θ 2 (graphWeightLaplacian w θ f)) :=
  rfl

@[simp, grind =]
lemma inLaplacianL2Domain_iff (w : V → V → ℝ) (θ : V → ℝ) (f : V → E) :
    InLaplacianL2Domain w θ f ↔ InLpTheta θ 2 f ∧ InLpTheta θ 2 (graphWeightLaplacian w θ f) :=
  Iff.rfl

end LaplacianBasic

lemma weight_le_mul_theta_right {V : Type*} {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    (hw : IsGraphWeight w) (hθ : ∀ x, 0 < θ x) [IsLaplacianBounded w θ M] (x y : V) :
    w x y ≤ M * θ y := by
  have hle : w y x ≤ weightedDegree w y := by
    rw [weightedDegree_def]; exact (hw.summable y).le_tsum x fun z _ ↦ hw.nonneg y z
  rw [hw.symm x y]
  exact hle.trans (weightedDegree_le_mul_theta M hθ y)

section LaplacianL2Bound

variable {V E : Type*} [Countable V] [NormedAddCommGroup E]

private lemma summable_weight_mul_norm_sq {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    (hw : IsGraphWeight w) (hθ : ∀ x, 0 < θ x) [IsLaplacianBounded w θ M] {f : V → E}
    (hf : InLpTheta θ 2 f) (x : V) : Summable (fun y : V ↦ w x y * ‖f y‖ ^ 2) := by
  have h2 := (inLpTheta_two_iff (fun z ↦ (hθ z).le) f).mp hf
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hw.nonneg x y) (sq_nonneg _))
    (fun y ↦ ?_) (h2.mul_left M)
  calc w x y * ‖f y‖ ^ 2 ≤ (M * θ y) * ‖f y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (weight_le_mul_theta_right M hw hθ x y) (sq_nonneg _)
    _ = M * (‖f y‖ ^ 2 * θ y) := by ring

private lemma summable_weight_mul_norm {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    (hw : IsGraphWeight w) (hθ : ∀ x, 0 < θ x) [IsLaplacianBounded w θ M] {f : V → E}
    (hf : InLpTheta θ 2 f) (x : V) : Summable (fun y : V ↦ w x y * ‖f y‖) := by
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hw.nonneg x y) (norm_nonneg _))
    (fun y ↦ ?_) ((hw.summable x).add (summable_weight_mul_norm_sq M hw hθ hf x))
  have hr : ‖f y‖ ≤ 1 + ‖f y‖ ^ 2 := by nlinarith [sq_nonneg (‖f y‖ - 1)]
  calc w x y * ‖f y‖ ≤ w x y * (1 + ‖f y‖ ^ 2) := mul_le_mul_of_nonneg_left hr (hw.nonneg x y)
    _ = w x y + w x y * ‖f y‖ ^ 2 := by ring

private lemma summable_norm_graphWeightLaplacian_terms_of_inLpTheta_two [NormedSpace ℝ E]
    {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ) (hw : IsGraphWeight w) (hθ : ∀ x, 0 < θ x)
    [IsLaplacianBounded w θ M] {f : V → E} (hf : InLpTheta θ 2 f) (x : V) :
    Summable (fun y : V ↦ ‖w x y • (f x - f y)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_)
    (((hw.summable x).mul_right ‖f x‖).add (summable_weight_mul_norm M hw hθ hf x))
  rw [norm_smul, Real.norm_of_nonneg (hw.nonneg x y)]
  calc w x y * ‖f x - f y‖ ≤ w x y * (‖f x‖ + ‖f y‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw.nonneg x y)
    _ = w x y * ‖f x‖ + w x y * ‖f y‖ := by ring

/-- Under `(G1)`, for every $f \in L^2(\theta)$, the Laplacian terms
$y \mapsto w(x, y) \cdot (f(x) - f(y))$ are summable at every vertex $x$. -/
theorem summable_graphWeightLaplacian_terms_of_inLpTheta_two [NormedSpace ℝ E] [CompleteSpace E]
    {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ) (hw : IsGraphWeight w) (hθ : ∀ x, 0 < θ x)
    [IsLaplacianBounded w θ M] {f : V → E} (hf : InLpTheta θ 2 f) (x : V) :
    Summable (fun y : V ↦ w x y • (f x - f y)) :=
  Summable.of_norm (summable_norm_graphWeightLaplacian_terms_of_inLpTheta_two M hw hθ hf x)

private lemma tsum_weight_mul_norm_sq_le {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    (hw : IsGraphWeight w) (hθ : ∀ x, 0 < θ x) [IsLaplacianBounded w θ M] {f : V → E}
    (hf : InLpTheta θ 2 f) (x : V) :
    (∑' y : V, w x y * ‖f y‖) ^ 2 ≤ weightedDegree w x * ∑' y : V, w x y * ‖f y‖ ^ 2 := by
  have h1 : InLpTheta (w x) 2 (fun _ : V ↦ (1 : ℝ)) := by
    rw [inLpTheta_two_iff (hw.nonneg x)]; simpa using hw.summable x
  have h2 : InLpTheta (w x) 2 (fun y : V ↦ ‖f y‖) := by
    rw [inLpTheta_two_iff (hw.nonneg x)]
    refine (summable_weight_mul_norm_sq M hw hθ hf x).congr fun y ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _), mul_comm]
  have hhold := tsum_abs_mul_theta_le (hw.nonneg x) h1 h2
  rw [show (∑' y : V, w x y * ‖f y‖) = ∑' y : V, |(1 : ℝ) * ‖f y‖| * w x y from
    tsum_congr fun y ↦ by rw [one_mul, abs_of_nonneg (norm_nonneg _), mul_comm]]
  have h_nonneg : 0 ≤ ∑' y : V, |(1 : ℝ) * ‖f y‖| * w x y :=
    tsum_nonneg fun y ↦ mul_nonneg (abs_nonneg _) (hw.nonneg x y)
  have h_prod_nonneg :
      0 ≤ lpThetaNorm (w x) 2 (fun _ : V ↦ (1 : ℝ)) * lpThetaNorm (w x) 2 (fun y ↦ ‖f y‖) :=
    mul_nonneg (lpThetaNorm_nonneg _ _ _) (lpThetaNorm_nonneg _ _ _)
  refine (sq_le_sq' (by linarith) hhold).trans_eq ?_
  rw [mul_pow, lpThetaNorm_two_sq_eq_tsum (hw.nonneg x), lpThetaNorm_two_sq_eq_tsum (hw.nonneg x)]
  congr 1
  · simp [weightedDegree_def]
  · exact tsum_congr fun y ↦ by rw [Real.norm_of_nonneg (norm_nonneg _), mul_comm]

private lemma summable_prod_weight_mul_norm_sq_swapped {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    (hw : IsGraphWeight w) (hθ : ∀ x, 0 < θ x) [IsLaplacianBounded w θ M] {f : V → E}
    (hf : InLpTheta θ 2 f) : Summable (fun p : V × V ↦ w p.2 p.1 * ‖f p.1‖ ^ 2) := by
  have h2 := (inLpTheta_two_iff (fun z ↦ (hθ z).le) f).mp hf
  refine (summable_prod_of_nonneg (f := fun p : V × V ↦ w p.2 p.1 * ‖f p.1‖ ^ 2)
    (fun p ↦ mul_nonneg (hw.nonneg p.2 p.1) (sq_nonneg _))).mpr ⟨fun y ↦ ?_, ?_⟩
  · exact ((hw.summable y).mul_right (‖f y‖ ^ 2)).congr fun x ↦ by rw [hw.symm y x]
  · have heq : (fun y : V ↦ ∑' x : V, w x y * ‖f y‖ ^ 2) =
        fun y : V ↦ weightedDegree w y * ‖f y‖ ^ 2 := funext fun y ↦ by
      rw [tsum_mul_right, weightedDegree_def]
      exact congrArg (· * ‖f y‖ ^ 2) (tsum_congr fun x ↦ hw.symm x y)
    rw [heq]
    refine Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (weightedDegree_nonneg hw y) (sq_nonneg _)) (fun y ↦ ?_)
      (h2.mul_left M)
    calc weightedDegree w y * ‖f y‖ ^ 2 ≤ (M * θ y) * ‖f y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (weightedDegree_le_mul_theta M hθ y) (sq_nonneg _)
      _ = M * (‖f y‖ ^ 2 * θ y) := by ring

private lemma nonlocal_part_l2_bound {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ) (hw : IsGraphWeight w)
    (hθ : ∀ x, 0 < θ x) [hbd : IsLaplacianBounded w θ M] {f : V → E} (hf : InLpTheta θ 2 f) :
    let g : V → ℝ := fun x ↦ (θ x)⁻¹ * ∑' y : V, w x y * ‖f y‖
    InLpTheta θ 2 g ∧ lpThetaNorm θ 2 g ≤ M * lpThetaNorm θ 2 f := by
  have hθ_nn : ∀ x, 0 ≤ θ x := fun x ↦ (hθ x).le
  have hswapped := summable_prod_weight_mul_norm_sq_swapped M hw hθ hf
  have hprod : Summable (fun p : V × V ↦ w p.1 p.2 * ‖f p.2‖ ^ 2) :=
    (hswapped.comp_injective (Equiv.prodComm V V).injective).congr fun _ ↦ rfl
  have houter := ((summable_prod_of_nonneg (f := fun p : V × V ↦ w p.1 p.2 * ‖f p.2‖ ^ 2)
    (fun p ↦ mul_nonneg (hw.nonneg p.1 p.2) (sq_nonneg _))).mp hprod).2
  have hswap_snd := ((summable_prod_of_nonneg (f := fun p : V × V ↦ w p.2 p.1 * ‖f p.1‖ ^ 2)
    (fun p ↦ mul_nonneg (hw.nonneg p.2 p.1) (sq_nonneg _))).mp hswapped).2
  have hsum_comm : (∑' x : V, ∑' y : V, w x y * ‖f y‖ ^ 2) ≤
      M * ∑' y : V, ‖f y‖ ^ 2 * θ y := by
    have hswap_eq : (∑' p : V × V, w p.1 p.2 * ‖f p.2‖ ^ 2) =
        ∑' p : V × V, w p.2 p.1 * ‖f p.1‖ ^ 2 := by
      simpa using (Equiv.prodComm V V).tsum_eq (fun p : V × V ↦ w p.2 p.1 * ‖f p.1‖ ^ 2)
    rw [← hprod.tsum_prod, hswap_eq, hswapped.tsum_prod, ← tsum_mul_left]
    refine hswap_snd.tsum_le_tsum (fun y ↦ ?_) (((inLpTheta_two_iff hθ_nn f).mp hf).mul_left M)
    have heq : (∑' x : V, w x y * ‖f y‖ ^ 2) = weightedDegree w y * ‖f y‖ ^ 2 := by
      rw [tsum_mul_right, weightedDegree_def]
      exact congrArg (· * ‖f y‖ ^ 2) (tsum_congr fun x ↦ hw.symm x y)
    rw [heq]
    calc weightedDegree w y * ‖f y‖ ^ 2 ≤ (M * θ y) * ‖f y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (weightedDegree_le_mul_theta M hθ y) (sq_nonneg _)
      _ = M * (‖f y‖ ^ 2 * θ y) := by ring
  intro g
  have hg_sq_le : ∀ x : V, ‖g x‖ ^ 2 * θ x ≤ M * ∑' y : V, w x y * ‖f y‖ ^ 2 := fun x ↦ by
    have hg_nn : 0 ≤ g x := mul_nonneg (inv_nonneg.mpr (hθ_nn x))
      (tsum_nonneg fun y ↦ mul_nonneg (hw.nonneg x y) (norm_nonneg _))
    rw [Real.norm_of_nonneg hg_nn]
    have hθx : θ x ≠ 0 := (hθ x).ne'
    calc g x ^ 2 * θ x = (θ x)⁻¹ * (∑' y : V, w x y * ‖f y‖) ^ 2 := by
          dsimp only [g]; field_simp [hθx]
      _ ≤ (θ x)⁻¹ * (weightedDegree w x * ∑' y : V, w x y * ‖f y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (tsum_weight_mul_norm_sq_le M hw hθ hf x)
            (inv_nonneg.mpr (hθ_nn x))
      _ = (weightedDegree w x / θ x) * ∑' y : V, w x y * ‖f y‖ ^ 2 := by ring
      _ ≤ M * ∑' y : V, w x y * ‖f y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hbd.ratio_le x)
            (tsum_nonneg fun y ↦ mul_nonneg (hw.nonneg x y) (sq_nonneg _))
  have hg_in : InLpTheta θ 2 g := by
    rw [inLpTheta_two_iff hθ_nn]
    exact Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (sq_nonneg _) (hθ_nn x)) hg_sq_le
      (houter.mul_left M)
  refine ⟨hg_in, ?_⟩
  have hsq_le : lpThetaNorm θ 2 g ^ 2 ≤ (M * lpThetaNorm θ 2 f) ^ 2 := by
    rw [lpThetaNorm_two_sq_eq_tsum hθ_nn, mul_pow, lpThetaNorm_two_sq_eq_tsum hθ_nn]
    calc ∑' x : V, ‖g x‖ ^ 2 * θ x
        ≤ ∑' x : V, M * ∑' y : V, w x y * ‖f y‖ ^ 2 :=
          ((inLpTheta_two_iff hθ_nn g).mp hg_in).tsum_le_tsum hg_sq_le (houter.mul_left M)
      _ = M * ∑' x : V, ∑' y : V, w x y * ‖f y‖ ^ 2 := tsum_mul_left
      _ ≤ M * (M * ∑' y : V, ‖f y‖ ^ 2 * θ y) :=
          mul_le_mul_of_nonneg_left hsum_comm hbd.bound_pos.le
      _ = M ^ 2 * ∑' y : V, ‖f y‖ ^ 2 * θ y := by ring
  exact le_of_sq_le_sq hsq_le (mul_nonneg hbd.bound_pos.le (lpThetaNorm_nonneg θ 2 f))

/-- Under `(G1)`, $\Delta_G$ maps $L^2(\theta)$ into $L^2(\theta)$ with operator norm at most
$2 M$: $\|\Delta_G f\|_{2, \theta} \le 2 M \|f\|_{2, \theta}$. -/
theorem lpThetaNorm_two_graphWeightLaplacian_le_of_isGraphWeight [NormedSpace ℝ E]
    {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ} (hw : IsGraphWeight w) (hθ : ∀ x, 0 < θ x)
    [hbd : IsLaplacianBounded w θ M] {f : V → E} (hf : InLpTheta θ 2 f) :
    InLpTheta θ 2 (graphWeightLaplacian w θ f) ∧
      lpThetaNorm θ 2 (graphWeightLaplacian w θ f) ≤ 2 * M * lpThetaNorm θ 2 f := by
  have hθ_nn : ∀ x, 0 ≤ θ x := fun x ↦ (hθ x).le
  obtain ⟨hg_in, hg_norm_le⟩ := nonlocal_part_l2_bound M hw hθ hf
  let g : V → ℝ := fun x ↦ (θ x)⁻¹ * ∑' y : V, w x y * ‖f y‖
  let h : V → ℝ := fun x ↦ M * ‖f x‖ + g x
  have hM_in : InLpTheta θ 2 (fun x ↦ M * ‖f x‖) := by
    rw [inLpTheta_two_iff hθ_nn]
    refine (((inLpTheta_two_iff hθ_nn f).mp hf).mul_left (M ^ 2)).congr fun x ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg hbd.bound_pos.le (norm_nonneg _))]; ring
  have hM_norm : lpThetaNorm θ 2 (fun x ↦ M * ‖f x‖) = M * lpThetaNorm θ 2 f := by
    have hsm : (fun x : V ↦ M * ‖f x‖) = M • (fun x : V ↦ ‖f x‖) := rfl
    rw [hsm, lpThetaNorm_const_smul, Real.norm_of_nonneg hbd.bound_pos.le]
    congr 1
    let _ : MeasurableSpace V := ⊤
    have hms : MeasurableSingletonClass V :=
      @DiscreteMeasurableSpace.toMeasurableSingletonClass V ⊤ inferInstance
    rw [lpThetaNorm_def, lpThetaNorm_def]; dsimp only
    rw [MeasureTheory.lpNorm_norm MeasureTheory.AEStronglyMeasurable.of_discrete]
  have hh_in : InLpTheta θ 2 h := inLpTheta_add hM_in hg_in
  have hpt : ∀ x : V, ‖graphWeightLaplacian w θ f x‖ ≤ h x := fun x ↦ by
    have hs := summable_norm_graphWeightLaplacian_terms_of_inLpTheta_two M hw hθ hf x
    rw [graphWeightLaplacian_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hθ_nn x))]
    have hts : ‖∑' y : V, w x y • (f x - f y)‖ ≤ ∑' y : V, (w x y * ‖f x‖ + w x y * ‖f y‖) := by
      refine (norm_tsum_le_tsum_norm hs).trans ?_
      refine hs.tsum_le_tsum (fun y ↦ ?_)
        (((hw.summable x).mul_right ‖f x‖).add (summable_weight_mul_norm M hw hθ hf x))
      rw [norm_smul, Real.norm_of_nonneg (hw.nonneg x y)]
      calc w x y * ‖f x - f y‖ ≤ w x y * (‖f x‖ + ‖f y‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hw.nonneg x y)
        _ = w x y * ‖f x‖ + w x y * ‖f y‖ := by ring
    rw [((hw.summable x).mul_right ‖f x‖).tsum_add (summable_weight_mul_norm M hw hθ hf x),
      tsum_mul_right, ← weightedDegree_def] at hts
    calc (θ x)⁻¹ * ‖∑' y : V, w x y • (f x - f y)‖
        ≤ (θ x)⁻¹ * (weightedDegree w x * ‖f x‖ + ∑' y : V, w x y * ‖f y‖) :=
          mul_le_mul_of_nonneg_left hts (inv_nonneg.mpr (hθ_nn x))
      _ = (weightedDegree w x / θ x) * ‖f x‖ + g x := by dsimp only [g]; ring
      _ ≤ M * ‖f x‖ + g x := by gcongr; exact hbd.ratio_le x
  refine ⟨inLpTheta_mono_real hh_in hpt, (lpThetaNorm_mono_real hh_in hpt).trans ?_⟩
  refine (lpThetaNorm_add_le (by norm_num) hM_in).trans ?_
  rw [hM_norm]; linarith

end LaplacianL2Bound

/-- Under `(G1)`, the graph Laplacian maps every $f \in L^2(\theta)$ into $L^2(\theta)$. -/
theorem inLpTheta_two_graphWeightLaplacian {V E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M]
    {f : V → E} (hf : InLpTheta θ 2 f) : InLpTheta θ 2 (graphWeightLaplacian w θ f) := by
  have hc : Countable V := hG.countable
  exact (lpThetaNorm_two_graphWeightLaplacian_le_of_isGraphWeight (M := M) hG.graphWeight
    hG.weight_pos hf).1

/-- Under `(G1)`, $\|\Delta_G f\|_{2, \theta} \le 2 M \|f\|_{2, \theta}$ for all
$f \in L^2(\theta)$. -/
theorem lpThetaNorm_two_graphWeightLaplacian_le {V E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : V → V → ℝ} {θ : V → ℝ} {M : ℝ}
    [hG : IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M]
    {f : V → E} (hf : InLpTheta θ 2 f) :
    lpThetaNorm θ 2 (graphWeightLaplacian w θ f) ≤ 2 * M * lpThetaNorm θ 2 f := by
  have hc : Countable V := hG.countable
  exact (lpThetaNorm_two_graphWeightLaplacian_le_of_isGraphWeight (M := M) hG.graphWeight
    hG.weight_pos hf).2

/-- Under `(G1)`, every $f \in L^2(\theta)$ lies in $\mathcal{D}(\Delta_G)$. -/
theorem inLaplacianL2Domain_of_inLpTheta_two {V E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : V → V → ℝ} {θ : V → ℝ} (M : ℝ)
    [IsInfiniteWeightedGraph V w θ] [IsLaplacianBounded w θ M]
    {f : V → E} (hf : InLpTheta θ 2 f) : InLaplacianL2Domain w θ f :=
  ⟨hf, inLpTheta_two_graphWeightLaplacian M hf⟩

end GraphLaplacian

/-! ### 2. The Heat Operator $L_{G,x} = \Delta_{G,x} + \partial_t$ and Heat Kernel Predicate -/

section HeatOperatorAndKernel

/-- The heat operator $(L_{G,x} u)(x, y; t) = \Delta_{G,x} u(\cdot, y; t)(x) +
\frac{\partial}{\partial t} u(x, y; t)$ on kernels $u : V \to V \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def heatOp {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    (u : V → V → ℝ → ℝ) (x y : V) (t : ℝ) : ℝ :=
  graphWeightLaplacian w θ (fun z ↦ u z y t) x + deriv (fun s ↦ u x y s) t

lemma heatOp_def {V : Type*} (w : V → V → ℝ) (θ : V → ℝ)
    (u : V → V → ℝ → ℝ) (x y : V) (t : ℝ) :
    heatOp w θ u x y t =
      graphWeightLaplacian w θ (fun z ↦ u z y t) x + deriv (fun s ↦ u x y s) t := rfl

/-- A kernel $H_G : V \to V \to \mathbb{R} \to \mathbb{R}$ is a heat kernel on $(V, w, \theta)$ if
it is continuous on $[0, \infty)$ in $t$, differentiable on $(0, \infty)$ solving
$(\Delta_{G,x} + \partial_t) H_G(x, y; t) = 0$, satisfies the initial condition
$H_G(x, y; 0) = \lim_{t \to 0^+} H_G(x, y; t) = \theta(x)^{-1} \delta_{x=y}$, and is uniformly
bounded on $V \times V \times [0, T]$ for every $T > 0$. -/
def IsHeatKernel {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (H_G : V → V → ℝ → ℝ) : Prop :=
  (∀ x y : V, ContinuousOn (fun t ↦ H_G x y t) (Set.Ici 0)) ∧
  (∀ x y : V, ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (fun s ↦ H_G x y s) t) ∧
  (∀ x y : V, ∀ t : ℝ, 0 < t → heatOp w θ H_G x y t = 0) ∧
  (∀ x y : V, H_G x y 0 = by classical exact if x = y then (θ x)⁻¹ else 0) ∧
  (∀ x y : V, Filter.Tendsto (fun t ↦ H_G x y t) (nhdsWithin 0 (Set.Ioi 0))
    (nhds (by classical exact if x = y then (θ x)⁻¹ else 0))) ∧
  (∀ T : ℝ, 0 < T → ∃ B : ℝ, ∀ x y : V, ∀ t ∈ Set.Icc (0 : ℝ) T, |H_G x y t| ≤ B)

lemma isHeatKernel_def {V : Type*} (w : V → V → ℝ) (θ : V → ℝ) (H_G : V → V → ℝ → ℝ) :
    IsHeatKernel w θ H_G =
      ((∀ x y : V, ContinuousOn (fun t ↦ H_G x y t) (Set.Ici 0)) ∧
      (∀ x y : V, ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (fun s ↦ H_G x y s) t) ∧
      (∀ x y : V, ∀ t : ℝ, 0 < t → heatOp w θ H_G x y t = 0) ∧
      (∀ x y : V, H_G x y 0 = by classical exact if x = y then (θ x)⁻¹ else 0) ∧
      (∀ x y : V, Filter.Tendsto (fun t ↦ H_G x y t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (by classical exact if x = y then (θ x)⁻¹ else 0))) ∧
      (∀ T : ℝ, 0 < T → ∃ B : ℝ, ∀ x y : V, ∀ t ∈ Set.Icc (0 : ℝ) T, |H_G x y t| ≤ B)) := rfl

end HeatOperatorAndKernel

/-! ### 3. Concrete Intended-Domain Instances on $\mathbb{Z}$ and Regular Trees -/

section ConcreteInstances

lemma weightedDegree_simpleGraphWeight {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (x : V) : weightedDegree (simpleGraphWeight G) x = (G.degree x : ℝ) := by
  rw [weightedDegree_def, tsum_eq_sum (s := G.neighborFinset x)]
  · have hsum : ∑ y ∈ G.neighborFinset x, simpleGraphWeight G x y =
        ∑ _y ∈ G.neighborFinset x, (1 : ℝ) :=
      Finset.sum_congr rfl fun y hy ↦
        simpleGraphWeight_of_adj ((G.mem_neighborFinset x y).mp hy)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
  · intro y hy
    exact simpleGraphWeight_of_not_adj (fun h ↦ hy ((G.mem_neighborFinset x y).mpr h))

private lemma finite_neighbors_simpleGraphWeight {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (x : V) : {y : V | simpleGraphWeight G x y ≠ 0}.Finite := by
  have heq : {y : V | simpleGraphWeight G x y ≠ 0} = (G.neighborFinset x : Set V) := by
    ext y
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, G.mem_neighborFinset]
    by_cases h : G.Adj x y <;> simp [h]
  rw [heq]; exact (G.neighborFinset x).finite_toSet

private lemma card_neighbors_simpleGraphWeight {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (x : V) : (finite_neighbors_simpleGraphWeight G x).toFinset.card = G.degree x := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1; ext y
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, G.mem_neighborFinset]
  by_cases h : G.Adj x y <;> simp [h]

private lemma hasVertexWeightLowerBound_const_one (V : Type*) [Nonempty V] :
    HasVertexWeightLowerBound (fun _ : V ↦ (1 : ℝ)) (1 / 2) where
  lower_pos := by norm_num
  lt_sInf := by rw [Set.range_const, csInf_singleton]; norm_num

/-- The integer line graph on $\mathbb{Z}$ with unit edge and vertex weights is an infinite
connected weighted graph. -/
theorem intLine_isInfiniteWeightedGraph :
    IsInfiniteWeightedGraph ℤ (simpleGraphWeight SimpleGraph.intLineGraph) (fun _ ↦ 1) where
  countable := inferInstance
  infinite := inferInstance
  weight_pos _ := zero_lt_one
  graphWeight := isGraphWeight_simpleGraphWeight SimpleGraph.intLineGraph
  connected := by
    rw [supportGraph_simpleGraphWeight SimpleGraph.intLineGraph]
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨p, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top (G := SimpleGraph.intLineGraph)
      (u := u) (v := v) (by rw [SimpleGraph.edist_intLineGraph]; exact ENat.natCast_ne_top _)
    exact ⟨p⟩

/-- The integer line graph with unit weights satisfies `(G1)` with $M = 2$. -/
theorem intLine_isLaplacianBounded :
    IsLaplacianBounded (simpleGraphWeight SimpleGraph.intLineGraph) (fun _ : ℤ ↦ 1) 2 where
  bound_pos := by norm_num
  ratio_le x := by
    rw [weightedDegree_simpleGraphWeight SimpleGraph.intLineGraph x,
      SimpleGraph.intLineGraph_degree x]
    norm_num

/-- Constant unit vertex weights on $\mathbb{Z}$ satisfy `(G2)` with $\eta = 1 / 2$. -/
theorem intLine_hasVertexWeightLowerBound :
    HasVertexWeightLowerBound (fun _ : ℤ ↦ (1 : ℝ)) (1 / 2) :=
  hasVertexWeightLowerBound_const_one ℤ

/-- The integer line graph with unit edge weights satisfies `(G3)`. -/
theorem intLine_isCombinatorialLocallyFinite :
    IsCombinatorialLocallyFinite (simpleGraphWeight SimpleGraph.intLineGraph) where
  finite_neighbors := finite_neighbors_simpleGraphWeight SimpleGraph.intLineGraph

/-- The integer line graph with unit edge weights satisfies `(G3')` with $N = 2$. -/
theorem intLine_isBoundedCombinatorialDegree :
    IsBoundedCombinatorialDegree (simpleGraphWeight SimpleGraph.intLineGraph) 2 where
  deg_bound_pos := by norm_num
  finite_neighbors := finite_neighbors_simpleGraphWeight SimpleGraph.intLineGraph
  card_le x := by
    rw [card_neighbors_simpleGraphWeight SimpleGraph.intLineGraph x,
      SimpleGraph.intLineGraph_degree x]

/-- For every $q \ge 1$, the $(q + 1)$-regular tree with unit edge and vertex weights is an
infinite connected weighted graph. -/
theorem regularTree_isInfiniteWeightedGraph (q : ℕ) [NeZero q] :
    IsInfiniteWeightedGraph (SimpleGraph.RegularTreeVertex (q + 1))
      (simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1))) (fun _ ↦ 1) where
  countable := SimpleGraph.instCountableRegularTreeVertex (q + 1)
  infinite := SimpleGraph.infinite_regularTreeVertex (by have := NeZero.pos q; omega)
  weight_pos _ := zero_lt_one
  graphWeight := isGraphWeight_simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1))
  connected := by
    rw [supportGraph_simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1))]
    exact SimpleGraph.connected_regularTreeGraph (q + 1)

/-- For every $q \in \mathbb{N}$, the $(q + 1)$-regular tree with unit weights satisfies `(G1)`
with $M = q + 1$. -/
theorem regularTree_isLaplacianBounded (q : ℕ) :
    IsLaplacianBounded (simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1)))
      (fun _ : SimpleGraph.RegularTreeVertex (q + 1) ↦ 1) (q + 1 : ℝ) where
  bound_pos := by positivity
  ratio_le x := by
    rw [weightedDegree_simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1)) x,
      SimpleGraph.degree_regularTreeGraph (q + 1) x, div_one]
    push_cast; exact le_rfl

/-- Constant unit vertex weights on `SimpleGraph.RegularTreeVertex (q + 1)` satisfy `(G2)` with
$\eta = 1 / 2$. -/
theorem regularTree_hasVertexWeightLowerBound (q : ℕ) :
    HasVertexWeightLowerBound (fun _ : SimpleGraph.RegularTreeVertex (q + 1) ↦ (1 : ℝ)) (1 / 2) :=
  hasVertexWeightLowerBound_const_one (SimpleGraph.RegularTreeVertex (q + 1))

/-- The $(q + 1)$-regular tree with unit edge weights satisfies `(G3)`. -/
theorem regularTree_isCombinatorialLocallyFinite (q : ℕ) :
    IsCombinatorialLocallyFinite (simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1))) where
  finite_neighbors := finite_neighbors_simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1))

/-- The $(q + 1)$-regular tree with unit edge weights satisfies `(G3')` with $N = q + 1$. -/
theorem regularTree_isBoundedCombinatorialDegree (q : ℕ) :
    IsBoundedCombinatorialDegree (simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1)))
      (q + 1) where
  deg_bound_pos := Nat.succ_pos q
  finite_neighbors := finite_neighbors_simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1))
  card_le x := by
    rw [card_neighbors_simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1)) x,
      SimpleGraph.degree_regularTreeGraph (q + 1) x]

/-- Exact supremum ratio $A(\mathbb{Z}, 1, 1) = 2$ on the integer line graph. -/
theorem laplacianSupRatio_intLine :
    let _ := intLine_isLaplacianBounded
    laplacianSupRatio (simpleGraphWeight SimpleGraph.intLineGraph) (fun _ : ℤ ↦ 1) = 2 := by
  let _ := intLine_isLaplacianBounded
  refine le_antisymm (laplacianSupRatio_le (M := 2)) ?_
  have h0 := ratio_le_laplacianSupRatio (w := simpleGraphWeight SimpleGraph.intLineGraph)
    (θ := fun _ : ℤ ↦ 1) 2 0
  rw [weightedDegree_simpleGraphWeight SimpleGraph.intLineGraph 0,
    SimpleGraph.intLineGraph_degree 0, div_one] at h0
  norm_num at h0 ⊢
  exact h0

/-- Exact supremum ratio $A(T_{q+1}, 1, 1) = q + 1$ on the $(q + 1)$-regular tree. -/
theorem laplacianSupRatio_regularTree (q : ℕ) :
    let _ := regularTree_isLaplacianBounded q
    laplacianSupRatio (simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1)))
      (fun _ : SimpleGraph.RegularTreeVertex (q + 1) ↦ 1) = q + 1 := by
  let _ := regularTree_isLaplacianBounded q
  refine le_antisymm (laplacianSupRatio_le (M := (q + 1 : ℝ))) ?_
  have h0 := ratio_le_laplacianSupRatio
    (w := simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1)))
    (θ := fun _ : SimpleGraph.RegularTreeVertex (q + 1) ↦ 1) (q + 1 : ℝ) default
  rw [weightedDegree_simpleGraphWeight (SimpleGraph.regularTreeGraph (q + 1)) default,
    SimpleGraph.degree_regularTreeGraph (q + 1) default, div_one] at h0
  simpa using h0

end ConcreteInstances

end Papers.arxiv_2404_11535
