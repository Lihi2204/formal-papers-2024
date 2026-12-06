module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioana Rădulescu, Alexandra Băicoianu, Adela
   Mihai, "Conformal Transformation of Kernels: A Geometric Perspective on Text Classification",
   arXiv:2406.00499 (v1), https://arxiv.org/abs/2406.00499v1, DOI:
   https://doi.org/10.22190/FUMI250126019R. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00499.RiemannianMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Conformal Kernel Transformations and Coordinate Partial Derivatives

This module formalizes in Lean with standard axioms the conformal transformation factors,
nearest-support-vector bandwidth parameters, conformally modified Mercer kernels, and coordinate
partial derivatives of the cosine-distance and geodesic conformal factors from Sections 3.2, 3.4,
and 3.5 of Rădulescu, Băicoianu, and Mihai,
*Conformal Transformation of Kernels: A Geometric Perspective on Text Classification*
(`arXiv:2406.00499v1`).

## Main declarations

* `Papers.arxiv_2406_00499.amariWuFactor1999`, `Papers.arxiv_2406_00499.wuAmariFactor2002`,
  `Papers.arxiv_2406_00499.IsNearestSVSubset`,
  `Papers.arxiv_2406_00499.wuAmariTau`, `Papers.arxiv_2406_00499.williamsFactor2005`:
  Euclidean-distance and decision-boundary conformal factors from the prior literature ($D_1$,
  $D_2$ with $M$-nearest support-vector neighborhoods `IsNearestSVSubset` and local bandwidths
  $\tau_i$, and $D_3$).
* `Papers.arxiv_2406_00499.cosineConformalTerm`,
  `Papers.arxiv_2406_00499.cosineConformalFactor`,
  `Papers.arxiv_2406_00499.cosineConformalTau`:
  proposed cosine-distance conformal transformation $D_{\mathrm{cos}}(x)$ and its $M$-nearest
  support-vector average cosine-distance bandwidth $\tau_s$, together with positivity, upper
  bounds, and positive scale invariance $D_{\mathrm{cos}}(c \cdot x) = D_{\mathrm{cos}}(x)$.
* `Papers.arxiv_2406_00499.arccosConformalTerm`,
  `Papers.arxiv_2406_00499.arccosConformalFactor`,
  `Papers.arxiv_2406_00499.arccosConformalTau`:
  proposed multinomial geodesic (arccos) conformal transformation $D_{\mathrm{arc}}(x)$ and its
  $M$-nearest support-vector average geodesic-distance bandwidth $\tau_s$.
* `Papers.arxiv_2406_00499.isMercerKernelOn_conformal_linearKernel_cosine`,
  `Papers.arxiv_2406_00499.isMercerKernel_conformal_linearKernel_cosine`,
  `Papers.arxiv_2406_00499.isMercerKernelOn_conformal_gaussianKernel_cosine`,
  `Papers.arxiv_2406_00499.isMercerKernel_conformal_gaussianKernel_cosine`,
  `Papers.arxiv_2406_00499.isMercerKernelOn_conformal_gaussianCosineKernel_cosine`,
  `Papers.arxiv_2406_00499.isMercerKernel_conformal_gaussianCosineKernel_cosine`,
  `Papers.arxiv_2406_00499.isMercerKernelOn_conformal_gaussianCosineKernel_arccos`,
  `Papers.arxiv_2406_00499.isMercerKernel_conformal_gaussianCosineKernel_arccos`:
  Mercer kernel proofs for the four conformally modified kernels evaluated in the experimental
  procedure ($D_{\mathrm{cos}}$-Linear, $D_{\mathrm{cos}}$-Gaussian, $D_{\mathrm{cos}}$-GC, and
  $D_{\mathrm{arc}}$-GC).
* `Papers.arxiv_2406_00499.coordPartial_cosineConformalTerm`,
  `Papers.arxiv_2406_00499.coordPartial_cosineConformalFactor`,
  `Papers.arxiv_2406_00499.paperPrintedEq42CosineDeriv`,
  `Papers.arxiv_2406_00499.simplex_counterexample_paperPrintedEq42CosineDeriv`:
  coordinate partial derivatives of $D_{\mathrm{cos}}(x)$ and comparison against the literally
  printed un-summed expression in Section 3.4.
* `Papers.arxiv_2406_00499.hasDerivAt_sqrtInner_coord_line`,
  `Papers.arxiv_2406_00499.coordPartial_arccosConformalTerm`,
  `Papers.arxiv_2406_00499.coordPartial_arccosConformalFactor`,
  `Papers.arxiv_2406_00499.coordPartial_arccosConformalFactor_of_mem_probSimplex`:
  coordinate partial derivatives of the Bhattacharyya square-root inner product and the geodesic
  conformal factor $D_{\mathrm{arc}}(x)$.

## Source correspondence

* Section 3.2 (Eqs. (27)–(30), `main.tex`, lines 333–353):
  - Eq. (27) ↔ `amariWuFactor1999`, `amariWuFactor1999_nonneg`,
    `amariWuFactor1999_pos`
  - Eq. (28) ↔ `wuAmariFactor2002`, `wuAmariFactor2002_nonneg`,
    `wuAmariFactor2002_pos`, `wuAmariFactor2002_le_card`
  - Eq. (29) ↔ `IsNearestSVSubset`, `wuAmariTau`, `wuAmariTau_nonneg`,
    `wuAmariTau_pos`, `IsNearestSVSubset.wuAmariTau_pos`
  - Eq. (30) ↔ `williamsFactor2005`, `williamsFactor2005_pos`,
    `williamsFactor2005_eq_one_of_eq_zero`, `williamsFactor2005_lt_one_of_ne_zero`
* Section 3.2 (Eqs. (32)–(35), `main.tex`, lines 402–433):
  - Macro `\DOneCos` (line 40) ↔ `cosineConformalTerm`,
    `cosineConformalTerm_eq_gaussianCosineKernel`
  - Eq. (32) ↔ `cosineConformalFactor`,
    `cosineConformalFactor_eq_sum_cosineConformalTerm`,
    `cosineConformalFactor_eq_sum_gaussianCosineKernel`, `cosineConformalFactor_nonneg`,
    `cosineConformalFactor_pos`, `cosineConformalFactor_le_card`, `cosineConformalFactor_smul`
  - Eq. (33) ↔ `cosineConformalTau`, `cosineConformalTau_nonneg`,
    `cosineConformalTau_pos`, `IsNearestSVSubset.cosineConformalTau_pos`
  - Macro `\DOneArccos` (line 42) ↔ `arccosConformalTerm`,
    `arccosConformalTerm_eq_exp_sphereGeodesicDist`
  - Eq. (34) ↔ `arccosConformalFactor`,
    `arccosConformalFactor_eq_sum_arccosConformalTerm`, `arccosConformalFactor_nonneg`,
    `arccosConformalFactor_pos`, `arccosConformalFactor_le_card_of_mem_probSimplex`
  - Eq. (35) ↔ `arccosConformalTau`,
    `arccosConformalTau_eq_sum_sphereGeodesicDist`, `arccosConformalTau_nonneg`,
    `arccosConformalTau_pos`, `IsNearestSVSubset.arccosConformalTau_pos`
* Section 3.4 (Eq. (42) and macros `\dercossim`, `\derarccos`, lines 48, 50, 492–507):
  - Eq. (42) and macro `\dercossim` (lines 48, 492–502) ↔ `coordPartial_cosineConformalTerm`,
    `coordPartial_cosineConformalFactor`, `paperPrintedEq42CosineDeriv`,
    `coordPartial_cosineConformalFactor_singleton`,
    `coordPartial_cosineConformalFactor_singleton_eq_paperPrintedEq42CosineDeriv`,
    `simplex_counterexample_paperPrintedEq42CosineDeriv`
  - Macro `\derarccos` (lines 50, 505–507) ↔ `hasDerivAt_sqrtInner_coord_line`,
    `coordPartial_arccosConformalTerm`, `coordPartial_arccosConformalFactor`,
    `coordPartial_arccosConformalFactor_of_mem_probSimplex`
* Section 3.5 (`main.tex`, lines 520–533):
  - Conformally modified kernels ↔ `isMercerKernelOn_conformal_linearKernel_cosine`,
    `isMercerKernel_conformal_linearKernel_cosine`,
    `isMercerKernelOn_conformal_gaussianKernel_cosine`,
    `isMercerKernel_conformal_gaussianKernel_cosine`,
    `isMercerKernelOn_conformal_gaussianCosineKernel_cosine`,
    `isMercerKernel_conformal_gaussianCosineKernel_cosine`,
    `isMercerKernelOn_conformal_gaussianCosineKernel_arccos`,
    `isMercerKernel_conformal_gaussianCosineKernel_arccos`

## Formalization Notes

* In Section 3.4, Eq. (42) (`main.tex`, lines 492–494) writes
  $$D_i(\bm{x}) = \frac{\partial D_{\mathrm{cos}}(\bm{x})}{\partial x_i} =
    \left(\sum_{s \in SV} e^{-\frac{1}{\tau_s}(1 - \frac{\langle \bm{x}, \bm{x}_s \rangle}
      {\|\bm{x}\| \|\bm{x}_s\|})}\right) \cdot
    \frac{x_s \|\bm{x}\|^2 - x_i \langle \bm{x}, \bm{x}_s \rangle}{\|\bm{x}\|^3 \|\bm{x}_s\|},$$
  which pulls the $s$-dependent rational factor outside the sum over $s \in SV$, omits the
  chain-rule factor $1 / \tau_s$, and writes $x_s$ instead of the $i$-th coordinate $(x_s)_i$ (as
  does the macro `\dercossim` on line 48 via `#1_{#4}`). In the very next displayed equation (lines
  498–502), `\dercossim` restores the factor $1 / \tau_s$ and places the rational factor inside the
  sum $\sum_{s \in SV}$. We prove the exact sum-of-products derivative in
  `coordPartial_cosineConformalFactor`, formalize the un-summed single-support-vector expression as
  `paperPrintedEq42CosineDeriv`, show that the two agree for a singleton support-vector set
  $SV = \{s_0\}$ when $\tau_{s_0} = 1$, and provide a concrete counterexample on
  `Convex.probSimplexInt (Fin 2)` with $\tau_{s_0} = 2$ in
  `simplex_counterexample_paperPrintedEq42CosineDeriv`.
-/

public section

namespace Papers.arxiv_2406_00499

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

/-! ### Section 3.2: Conformal Factors from the Literature -/

section NearestSVSubset

/-- Predicate stating that for every support vector $s \in SV$, `nearestSV s` selects a set of
$M$ support vectors in $SV \setminus \{s\}$ that are closest to $x_s$ with respect to the distance
function `dist`:
1. every $j \in \text{nearestSV}\, s$ belongs to $SV$;
2. $s \notin \text{nearestSV}\, s$;
3. `(nearestSV s).card = M`;
4. every chosen neighbor $j \in \text{nearestSV}\, s$ is at least as close to $x_s$ as every
   excluded distinct support vector $k \in SV \setminus (\{s\} \cup \text{nearestSV}\, s)$. -/
@[expose] def IsNearestSVSubset {ι α : Type*} (dist : α → α → ℝ) (sv : Finset ι) (M : ℕ)
    (x_sv : ι → α) (nearestSV : ι → Finset ι) : Prop :=
  ∀ s ∈ sv, (∀ j ∈ nearestSV s, j ∈ sv) ∧ s ∉ nearestSV s ∧ (nearestSV s).card = M ∧
    ∀ j ∈ nearestSV s, ∀ k ∈ sv, k ≠ s → k ∉ nearestSV s →
      dist (x_sv s) (x_sv j) ≤ dist (x_sv s) (x_sv k)

theorem isNearestSVSubset_iff {ι α : Type*} (dist : α → α → ℝ) (sv : Finset ι) (M : ℕ)
    (x_sv : ι → α) (nearestSV : ι → Finset ι) :
    IsNearestSVSubset dist sv M x_sv nearestSV ↔
      ∀ s ∈ sv, (∀ j ∈ nearestSV s, j ∈ sv) ∧ s ∉ nearestSV s ∧ (nearestSV s).card = M ∧
        ∀ j ∈ nearestSV s, ∀ k ∈ sv, k ≠ s → k ∉ nearestSV s →
          dist (x_sv s) (x_sv j) ≤ dist (x_sv s) (x_sv k) := Iff.rfl

theorem IsNearestSVSubset.mem_sv {ι α : Type*} {dist : α → α → ℝ} {sv : Finset ι} {M : ℕ}
    {x_sv : ι → α} {nearestSV : ι → Finset ι}
    (h : IsNearestSVSubset dist sv M x_sv nearestSV) {s j : ι} (hs : s ∈ sv)
    (hj : j ∈ nearestSV s) : j ∈ sv := (h s hs).1 j hj

theorem IsNearestSVSubset.subset {ι α : Type*} {dist : α → α → ℝ}
    {sv : Finset ι} {M : ℕ} {x_sv : ι → α} {nearestSV : ι → Finset ι}
    (h : IsNearestSVSubset dist sv M x_sv nearestSV) {s : ι} (hs : s ∈ sv) :
    nearestSV s ⊆ sv := fun _ hj ↦ h.mem_sv hs hj

theorem IsNearestSVSubset.notMem_self {ι α : Type*} {dist : α → α → ℝ} {sv : Finset ι} {M : ℕ}
    {x_sv : ι → α} {nearestSV : ι → Finset ι}
    (h : IsNearestSVSubset dist sv M x_sv nearestSV) {s : ι} (hs : s ∈ sv) :
    s ∉ nearestSV s := (h s hs).2.1

theorem IsNearestSVSubset.card_eq {ι α : Type*} {dist : α → α → ℝ} {sv : Finset ι} {M : ℕ}
    {x_sv : ι → α} {nearestSV : ι → Finset ι}
    (h : IsNearestSVSubset dist sv M x_sv nearestSV) {s : ι} (hs : s ∈ sv) :
    (nearestSV s).card = M := (h s hs).2.2.1

theorem IsNearestSVSubset.nonempty {ι α : Type*} {dist : α → α → ℝ} {sv : Finset ι} {M : ℕ}
    {x_sv : ι → α} {nearestSV : ι → Finset ι}
    (h : IsNearestSVSubset dist sv M x_sv nearestSV) (hM : 0 < M) {s : ι} (hs : s ∈ sv) :
    (nearestSV s).Nonempty :=
  Finset.card_pos.mp ((h s hs).2.2.1.symm ▸ hM)

theorem IsNearestSVSubset.le_of_notMem {ι α : Type*} {dist : α → α → ℝ} {sv : Finset ι} {M : ℕ}
    {x_sv : ι → α} {nearestSV : ι → Finset ι}
    (h : IsNearestSVSubset dist sv M x_sv nearestSV) {s : ι} (hs : s ∈ sv)
    {j k : ι} (hj : j ∈ nearestSV s) (hk : k ∈ sv) (hks : k ≠ s) (hk_not : k ∉ nearestSV s) :
    dist (x_sv s) (x_sv j) ≤ dist (x_sv s) (x_sv k) := (h s hs).2.2.2 j hj k hk hks hk_not

end NearestSVSubset

section LiteratureConformalFactors

variable {ι α E : Type*}

/-- The 1999 Amari–Wu conformal factor
$D_1(x) = \sum_{i \in SV} \alpha_i \exp\left(-\frac{\|x - x_i\|^2}{2 \tau^2}\right)$
weighted by SVM multipliers $\alpha_i$ with a single bandwidth parameter $\tau \in \mathbb{R}$. -/
@[expose] noncomputable def amariWuFactor1999 [SeminormedAddCommGroup E] (sv : Finset ι)
    (α_coeff : ι → ℝ) (x_sv : ι → E) (τ : ℝ) (x : E) : ℝ :=
  ∑ i ∈ sv, α_coeff i * Real.exp (-‖x - x_sv i‖ ^ 2 / (2 * τ ^ 2))
@[simp, grind =] theorem amariWuFactor1999_apply [SeminormedAddCommGroup E] (sv : Finset ι)
    (α_coeff : ι → ℝ) (x_sv : ι → E) (τ : ℝ) (x : E) : amariWuFactor1999 sv α_coeff x_sv τ x =
      ∑ i ∈ sv, α_coeff i * Real.exp (-‖x - x_sv i‖ ^ 2 / (2 * τ ^ 2)) := rfl
theorem amariWuFactor1999_def [SeminormedAddCommGroup E] (sv : Finset ι)
    (α_coeff : ι → ℝ) (x_sv : ι → E) (τ : ℝ) : amariWuFactor1999 sv α_coeff x_sv τ =
      fun x ↦ ∑ i ∈ sv, α_coeff i * Real.exp (-‖x - x_sv i‖ ^ 2 / (2 * τ ^ 2)) := rfl
/-- If $\alpha_i \ge 0$ for all $i \in SV$, then $D_1(x) \ge 0$ for every $x$. -/
theorem amariWuFactor1999_nonneg [SeminormedAddCommGroup E] {sv : Finset ι}
    {α_coeff : ι → ℝ} (hα : ∀ i ∈ sv, 0 ≤ α_coeff i) (x_sv : ι → E) (τ : ℝ) (x : E) :
    0 ≤ amariWuFactor1999 sv α_coeff x_sv τ x :=
  Finset.sum_nonneg fun i hi ↦ mul_nonneg (hα i hi) (Real.exp_nonneg _)
/-- If $SV$ is nonempty and $\alpha_i > 0$ for all $i \in SV$, then $D_1(x) > 0$ for every $x$. -/
theorem amariWuFactor1999_pos [SeminormedAddCommGroup E] {sv : Finset ι} (hsv : sv.Nonempty)
    {α_coeff : ι → ℝ} (hα : ∀ i ∈ sv, 0 < α_coeff i) (x_sv : ι → E) (τ : ℝ) (x : E) :
    0 < amariWuFactor1999 sv α_coeff x_sv τ x :=
  Finset.sum_pos (fun i hi ↦ mul_pos (hα i hi) (Real.exp_pos _)) hsv
/-- Under soft-margin SVM multiplier constraints on a nonempty support-vector set $SV$, the 1999
Amari–Wu conformal factor $D_1(x)$ is strictly positive everywhere. -/
theorem IsSoftMarginMultiplier.amariWuFactor1999_pos [SeminormedAddCommGroup E] {sv : Finset ι}
    (hsv : sv.Nonempty) {C : ℝ} {α_coeff : ι → ℝ} (h : IsSoftMarginMultiplier sv C α_coeff)
    (x_sv : ι → E) (τ : ℝ) (x : E) : 0 < amariWuFactor1999 sv α_coeff x_sv τ x :=
  Papers.arxiv_2406_00499.amariWuFactor1999_pos hsv (fun _ hi ↦ h.pos_of_mem hi) x_sv τ x

/-- The 2002 Wu–Amari conformal factor $D_2(x) = \sum_{i \in SV} \exp\left(-\frac{\|x - x_i\|^2}{2
\tau_i^2}\right)$ with per-support-vector bandwidth parameters $\tau_i \in \mathbb{R}$. -/
@[expose] noncomputable def wuAmariFactor2002 [SeminormedAddCommGroup E] (sv : Finset ι)
    (x_sv : ι → E) (τ : ι → ℝ) (x : E) : ℝ :=
  ∑ i ∈ sv, Real.exp (-‖x - x_sv i‖ ^ 2 / (2 * (τ i) ^ 2))
@[simp, grind =] theorem wuAmariFactor2002_apply [SeminormedAddCommGroup E] (sv : Finset ι)
    (x_sv : ι → E) (τ : ι → ℝ) (x : E) : wuAmariFactor2002 sv x_sv τ x =
      ∑ i ∈ sv, Real.exp (-‖x - x_sv i‖ ^ 2 / (2 * (τ i) ^ 2)) := rfl
theorem wuAmariFactor2002_def [SeminormedAddCommGroup E] (sv : Finset ι)
    (x_sv : ι → E) (τ : ι → ℝ) : wuAmariFactor2002 sv x_sv τ =
      fun x ↦ ∑ i ∈ sv, Real.exp (-‖x - x_sv i‖ ^ 2 / (2 * (τ i) ^ 2)) := rfl
/-- The 2002 Wu–Amari factor with constant bandwidth $\tau_i = \tau$ coincides with the 1999
Amari–Wu factor with unit weights $\alpha_i = 1$. -/
theorem wuAmariFactor2002_eq_amariWuFactor1999_of_const_tau [SeminormedAddCommGroup E]
    (sv : Finset ι) (x_sv : ι → E) (τ : ℝ) (x : E) :
    wuAmariFactor2002 sv x_sv (fun _ ↦ τ) x = amariWuFactor1999 sv (fun _ ↦ 1) x_sv τ x := by
  simp [wuAmariFactor2002, amariWuFactor1999]
/-- The 2002 Wu–Amari conformal factor is nonnegative for every $x$. -/
theorem wuAmariFactor2002_nonneg [SeminormedAddCommGroup E] (sv : Finset ι)
    (x_sv : ι → E) (τ : ι → ℝ) (x : E) : 0 ≤ wuAmariFactor2002 sv x_sv τ x :=
  Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
/-- Whenever the support-vector set $SV$ is nonempty, the 2002 Wu–Amari conformal factor is
strictly positive: $0 < D_2(x)$. -/
theorem wuAmariFactor2002_pos [SeminormedAddCommGroup E] {sv : Finset ι} (hsv : sv.Nonempty)
    (x_sv : ι → E) (τ : ι → ℝ) (x : E) : 0 < wuAmariFactor2002 sv x_sv τ x :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hsv
/-- The 2002 Wu–Amari conformal factor is bounded above by the number of support vectors $|SV|$. -/
theorem wuAmariFactor2002_le_card [SeminormedAddCommGroup E] (sv : Finset ι)
    (x_sv : ι → E) (τ : ι → ℝ) (x : E) : wuAmariFactor2002 sv x_sv τ x ≤ sv.card := by
  rw [wuAmariFactor2002_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Nat.cast_one, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- The 2002 Wu–Amari local support-vector bandwidth parameter
$\tau_i = \frac{1}{M} \sum_{j \in M_i} \|x_j - x_i\|^2$
averaging the squared Euclidean distances from support vector $x_i$ to its $M$ nearest support
vectors `nearestSV i` $\subset SV$. -/
@[expose] noncomputable def wuAmariTau [SeminormedAddCommGroup E] (M : ℕ) (nearestSV : ι → Finset ι)
    (x_sv : ι → E) (i : ι) : ℝ :=
  (1 / (M : ℝ)) * ∑ j ∈ nearestSV i, ‖x_sv j - x_sv i‖ ^ 2
@[simp, grind =] theorem wuAmariTau_apply [SeminormedAddCommGroup E] (M : ℕ)
    (nearestSV : ι → Finset ι) (x_sv : ι → E) (i : ι) :
    wuAmariTau M nearestSV x_sv i = (1 / (M : ℝ)) * ∑ j ∈ nearestSV i, ‖x_sv j - x_sv i‖ ^ 2 := rfl
theorem wuAmariTau_def [SeminormedAddCommGroup E] (M : ℕ) (nearestSV : ι → Finset ι)
    (x_sv : ι → E) : wuAmariTau M nearestSV x_sv =
      fun i ↦ (1 / (M : ℝ)) * ∑ j ∈ nearestSV i, ‖x_sv j - x_sv i‖ ^ 2 := rfl
/-- For $M > 0$, the local support-vector bandwidth $\tau_i$ is nonnegative. -/
theorem wuAmariTau_nonneg [SeminormedAddCommGroup E] {M : ℕ} (_hM : 0 < M)
    (nearestSV : ι → Finset ι) (x_sv : ι → E) (i : ι) :
    0 ≤ wuAmariTau M nearestSV x_sv i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- When $M > 0$ and the neighborhood $M_i$ contains at least one support vector $x_j \ne x_i$,
the Wu–Amari bandwidth $\tau_i$ is strictly positive. -/
theorem wuAmariTau_pos [NormedAddCommGroup E] {M : ℕ} (hM : 0 < M)
    {nearestSV : ι → Finset ι} (x_sv : ι → E) (i : ι)
    (hne : ∃ j ∈ nearestSV i, x_sv j ≠ x_sv i) :
    0 < wuAmariTau M nearestSV x_sv i := by
  rcases hne with ⟨j, hj, hji⟩
  refine mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hM)) ?_
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, hj, sq_pos_of_pos (norm_sub_pos_iff.mpr hji)⟩
/-- When `nearestSV` satisfies `IsNearestSVSubset` for a positive integer $M > 0$ on distinct
support vectors $x_i$, every Wu–Amari bandwidth $\tau_i$ is strictly positive. -/
theorem IsNearestSVSubset.wuAmariTau_pos [NormedAddCommGroup E] {sv : Finset ι} {M : ℕ}
    {x_sv : ι → E} {nearestSV : ι → Finset ι}
    (hnear : IsNearestSVSubset (fun u v : E ↦ ‖u - v‖ ^ 2) sv M x_sv nearestSV)
    (hM : 0 < M) (hinj : Set.InjOn x_sv ↑sv) {i : ι} (hi : i ∈ sv) :
    0 < wuAmariTau M nearestSV x_sv i := by
  rcases hnear.nonempty hM hi with ⟨j, hj⟩
  have hjsv : j ∈ sv := hnear.mem_sv hi hj
  have hji : j ≠ i := fun heq ↦ hnear.notMem_self hi (heq ▸ hj)
  exact _root_.Papers.arxiv_2406_00499.wuAmariTau_pos hM x_sv i
    ⟨j, hj, fun hEq ↦ hji (hinj hjsv hi hEq)⟩

/-- The 2005 Williams et al. conformal factor $D_3(x) = \exp(-\kappa f(x)^2)$ determined by a
decision function $f : \alpha \to \mathbb{R}$ and decay parameter $\kappa \in \mathbb{R}$. -/
@[expose] noncomputable def williamsFactor2005 (κ : ℝ) (f : α → ℝ) (x : α) : ℝ :=
  Real.exp (-κ * (f x) ^ 2)
@[simp, grind =] theorem williamsFactor2005_apply (κ : ℝ) (f : α → ℝ) (x : α) :
    williamsFactor2005 κ f x = Real.exp (-κ * (f x) ^ 2) := rfl
theorem williamsFactor2005_def (κ : ℝ) (f : α → ℝ) :
    williamsFactor2005 κ f = fun x ↦ Real.exp (-κ * (f x) ^ 2) := rfl
/-- The Williams conformal factor $D_3(x)$ is strictly positive everywhere. -/
theorem williamsFactor2005_pos (κ : ℝ) (f : α → ℝ) (x : α) : 0 < williamsFactor2005 κ f x :=
  Real.exp_pos _
/-- The Williams conformal factor $D_3(x)$ is nonnegative everywhere. -/
theorem williamsFactor2005_nonneg (κ : ℝ) (f : α → ℝ) (x : α) : 0 ≤ williamsFactor2005 κ f x :=
  (williamsFactor2005_pos κ f x).le
/-- For $\kappa \ge 0$, the Williams conformal factor satisfies $D_3(x) \le 1$. -/
theorem williamsFactor2005_le_one {κ : ℝ} (hκ : 0 ≤ κ) (f : α → ℝ) (x : α) :
    williamsFactor2005 κ f x ≤ 1 := by
  rw [williamsFactor2005_apply, Real.exp_le_one_iff]; nlinarith [sq_nonneg (f x)]
/-- On the SVM decision boundary $f(x) = 0$, the Williams conformal factor attains its maximum
value $D_3(x) = 1$. -/
theorem williamsFactor2005_eq_one_of_eq_zero (κ : ℝ) {f : α → ℝ} {x : α} (hf : f x = 0) :
    williamsFactor2005 κ f x = 1 := by simp [williamsFactor2005, hf]
/-- Away from the decision boundary ($f(x) \ne 0$), for any $\kappa > 0$ the Williams conformal
factor satisfies $D_3(x) < 1$. -/
theorem williamsFactor2005_lt_one_of_ne_zero {κ : ℝ} (hκ : 0 < κ) {f : α → ℝ} {x : α}
    (hf : f x ≠ 0) : williamsFactor2005 κ f x < 1 := by
  rw [williamsFactor2005_apply, Real.exp_lt_one_iff]; nlinarith [sq_pos_of_ne_zero hf]

end LiteratureConformalFactors

/-! ### Sections 3.2 & 3.5: Proposed Cosine-Distance Conformal Transformation -/

section CosineConformalTransformation

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single support-vector summand $\exp\left(-\frac{1}{\tau_s}\left(1 - \frac{\langle x, x_s
\rangle}{\|x\| \|x_s\|}\right)\right)$ of the cosine-distance conformal transformation. -/
@[expose] noncomputable def cosineConformalTerm (τ_s : ℝ) (x x_s : E) : ℝ :=
  Real.exp (-(1 / τ_s) * cosineDistance x x_s)
@[simp, grind =] theorem cosineConformalTerm_apply (τ_s : ℝ) (x x_s : E) :
    cosineConformalTerm τ_s x x_s = Real.exp (-(1 / τ_s) * cosineDistance x x_s) := rfl
theorem cosineConformalTerm_def (τ_s : ℝ) : (cosineConformalTerm τ_s : E → E → ℝ) =
      fun x x_s ↦ Real.exp (-(1 / τ_s) * cosineDistance x x_s) := rfl
/-- Each cosine conformal summand with parameter $\tau_s$ coincides with the Gaussian Cosine kernel
evaluated at parameter $\gamma = 1 / \tau_s$. -/
theorem cosineConformalTerm_eq_gaussianCosineKernel (τ_s : ℝ) (x x_s : E) :
    cosineConformalTerm τ_s x x_s = gaussianCosineKernel (1 / τ_s) x x_s := rfl
/-- Every cosine conformal summand is strictly positive. -/
theorem cosineConformalTerm_pos (τ_s : ℝ) (x x_s : E) : 0 < cosineConformalTerm τ_s x x_s :=
  Real.exp_pos _
/-- Symmetry of `cosineConformalTerm` in its two vector arguments. -/
theorem cosineConformalTerm_symm (τ_s : ℝ) (x x_s : E) :
    cosineConformalTerm τ_s x x_s = cosineConformalTerm τ_s x_s x :=
  gaussianCosineKernel_symm (1 / τ_s) x x_s
/-- At a nonzero support vector $x = x_s \ne 0$, the cosine conformal summand evaluates to $1$. -/
theorem cosineConformalTerm_self (τ_s : ℝ) {x : E} (hx : x ≠ 0) :
    cosineConformalTerm τ_s x x = 1 := gaussianCosineKernel_self (1 / τ_s) hx
/-- For $\tau_s > 0$, each cosine conformal summand is bounded above by $1$. -/
theorem cosineConformalTerm_le_one {τ_s : ℝ} (hτ : 0 < τ_s) (x x_s : E) :
    cosineConformalTerm τ_s x x_s ≤ 1 :=
  gaussianCosineKernel_le_one (one_div_nonneg.mpr hτ.le) x x_s
/-- Positive scale invariance of `cosineConformalTerm` in its first vector argument. -/
theorem cosineConformalTerm_smul_left (τ_s : ℝ) {c : ℝ} (hc : 0 < c) (x x_s : E) :
    cosineConformalTerm τ_s (c • x) x_s = cosineConformalTerm τ_s x x_s := by
  simp only [cosineConformalTerm_apply, cosineDistance_eq_one_sub_cosineSimilarity,
    cosineSimilarity_smul_left hc]

/-- The proposed cosine-distance conformal transformation factor
$D_{\mathrm{cos}}(x) = \sum_{s \in SV}
\exp\left(-\frac{1}{\tau_s}\left(1 - \frac{\langle x, x_s \rangle}{\|x\| \|x_s\|}\right)\right)$. -/
@[expose] noncomputable def cosineConformalFactor (sv : Finset ι) (x_sv : ι → E) (τ : ι → ℝ) (x : E)
    : ℝ :=
  ∑ s ∈ sv, Real.exp (-(1 / τ s) * (1 - ⟪x, x_sv s⟫_ℝ / (‖x‖ * ‖x_sv s‖)))
@[simp, grind =] theorem cosineConformalFactor_apply (sv : Finset ι) (x_sv : ι → E) (τ : ι → ℝ)
    (x : E) : cosineConformalFactor sv x_sv τ x =
      ∑ s ∈ sv, Real.exp (-(1 / τ s) * (1 - ⟪x, x_sv s⟫_ℝ / (‖x‖ * ‖x_sv s‖))) := rfl
theorem cosineConformalFactor_def (sv : Finset ι) (x_sv : ι → E) (τ : ι → ℝ) :
    cosineConformalFactor sv x_sv τ =
      fun x ↦ ∑ s ∈ sv, Real.exp (-(1 / τ s) * (1 - ⟪x, x_sv s⟫_ℝ / (‖x‖ * ‖x_sv s‖))) := rfl
/-- Decomposition of `cosineConformalFactor` into a sum of `cosineConformalTerm` summands. -/
theorem cosineConformalFactor_eq_sum_cosineConformalTerm (sv : Finset ι) (x_sv : ι → E)
    (τ : ι → ℝ) (x : E) :
    cosineConformalFactor sv x_sv τ x = ∑ s ∈ sv, cosineConformalTerm (τ s) x (x_sv s) := rfl
/-- Decomposition of `cosineConformalFactor` into a sum of Gaussian Cosine kernels with bandwidths
$\gamma_s = 1 / \tau_s$. -/
theorem cosineConformalFactor_eq_sum_gaussianCosineKernel (sv : Finset ι) (x_sv : ι → E)
    (τ : ι → ℝ) (x : E) :
    cosineConformalFactor sv x_sv τ x = ∑ s ∈ sv, gaussianCosineKernel (1 / τ s) x (x_sv s) := rfl
/-- The cosine conformal factor $D_{\mathrm{cos}}(x)$ is nonnegative for every $x$. -/
theorem cosineConformalFactor_nonneg (sv : Finset ι) (x_sv : ι → E) (τ : ι → ℝ) (x : E) :
    0 ≤ cosineConformalFactor sv x_sv τ x :=
  Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
/-- Whenever the support-vector set $SV$ is nonempty, the cosine conformal factor is strictly
positive: $0 < D_{\mathrm{cos}}(x)$. -/
theorem cosineConformalFactor_pos {sv : Finset ι} (hsv : sv.Nonempty) (x_sv : ι → E)
    (τ : ι → ℝ) (x : E) : 0 < cosineConformalFactor sv x_sv τ x :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hsv
/-- When $\tau_s > 0$ for all $s \in SV$, the cosine conformal factor is bounded above by the
number of support vectors $|SV|$. -/
theorem cosineConformalFactor_le_card {sv : Finset ι} {τ : ι → ℝ}
    (hτ : ∀ s ∈ sv, 0 < τ s) (x_sv : ι → E) (x : E) :
    cosineConformalFactor sv x_sv τ x ≤ sv.card := by
  rw [cosineConformalFactor_eq_sum_cosineConformalTerm, Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_le_sum fun s hs ↦ by simpa using cosineConformalTerm_le_one (hτ s hs) x (x_sv s)
/-- Because cosine distance depends only on vector orientation and not magnitude, the cosine
conformal factor is invariant under positive scalar rescaling:
$D_{\mathrm{cos}}(c \cdot x) = D_{\mathrm{cos}}(x)$ for all $c > 0$. -/
theorem cosineConformalFactor_smul (sv : Finset ι) (x_sv : ι → E) (τ : ι → ℝ)
    {c : ℝ} (hc : 0 < c) (x : E) :
    cosineConformalFactor sv x_sv τ (c • x) = cosineConformalFactor sv x_sv τ x := by
  simp_rw [cosineConformalFactor_eq_sum_cosineConformalTerm, cosineConformalTerm_smul_left _ hc]

/-- The local cosine-distance bandwidth parameter
$\tau_s = \frac{1}{M} \sum_{j \in M_s} \left(1 - \frac{\langle x_j, x_s \rangle}
{\|x_j\| \|x_s\|}\right)$
averaging the cosine distances from support vector $x_s$ to its $M$ closest support vectors
`nearestSV s`. -/
@[expose] noncomputable def cosineConformalTau (M : ℕ) (nearestSV : ι → Finset ι) (x_sv : ι → E)
    (s : ι) : ℝ :=
  (1 / (M : ℝ)) * ∑ j ∈ nearestSV s, (1 - ⟪x_sv j, x_sv s⟫_ℝ / (‖x_sv j‖ * ‖x_sv s‖))
@[simp, grind =] theorem cosineConformalTau_apply (M : ℕ) (nearestSV : ι → Finset ι)
    (x_sv : ι → E) (s : ι) : cosineConformalTau M nearestSV x_sv s =
      (1 / (M : ℝ)) * ∑ j ∈ nearestSV s, (1 - ⟪x_sv j, x_sv s⟫_ℝ / (‖x_sv j‖ * ‖x_sv s‖)) := rfl
theorem cosineConformalTau_def (M : ℕ) (nearestSV : ι → Finset ι) (x_sv : ι → E) :
    cosineConformalTau M nearestSV x_sv = fun s ↦ (1 / (M : ℝ)) *
        ∑ j ∈ nearestSV s, (1 - ⟪x_sv j, x_sv s⟫_ℝ / (‖x_sv j‖ * ‖x_sv s‖)) := rfl
/-- Expression of `cosineConformalTau` in terms of `cosineDistance`. -/
theorem cosineConformalTau_eq_sum_cosineDistance (M : ℕ) (nearestSV : ι → Finset ι)
    (x_sv : ι → E) (s : ι) : cosineConformalTau M nearestSV x_sv s =
      (1 / (M : ℝ)) * ∑ j ∈ nearestSV s, cosineDistance (x_sv j) (x_sv s) := rfl
/-- For $M > 0$ and nonzero support vectors, $\tau_s \ge 0$. -/
theorem cosineConformalTau_nonneg {M : ℕ} (_hM : 0 < M) (nearestSV : ι → Finset ι)
    {x_sv : ι → E} {s : ι} (_hxs : x_sv s ≠ 0) (_hnear : ∀ j ∈ nearestSV s, x_sv j ≠ 0) :
    0 ≤ cosineConformalTau M nearestSV x_sv s := by
  rw [cosineConformalTau_eq_sum_cosineDistance]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ cosineDistance_nonneg _ _)
/-- When $M > 0$, the support vectors $x_s$ and $x_j$ ($j \in \text{nearestSV}\, s$) are nonzero,
and `nearestSV s` contains at least one support vector $x_j$ with
$k_{\mathrm{sim}}(x_j, x_s) < 1$, the cosine conformal bandwidth $\tau_s$ is strictly positive. -/
theorem cosineConformalTau_pos {M : ℕ} (hM : 0 < M) {nearestSV : ι → Finset ι}
    {x_sv : ι → E} {s : ι} (_hxs : x_sv s ≠ 0) (_hnear : ∀ j ∈ nearestSV s, x_sv j ≠ 0)
    (hlt : ∃ j ∈ nearestSV s, cosineSimilarity (x_sv j) (x_sv s) < 1) :
    0 < cosineConformalTau M nearestSV x_sv s := by
  rcases hlt with ⟨j, hj, hsim⟩
  rw [cosineConformalTau_eq_sum_cosineDistance]
  refine mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hM)) ?_
  refine Finset.sum_pos' (fun _ _ ↦ cosineDistance_nonneg _ _) ⟨j, hj, ?_⟩
  rw [cosineDistance_eq_one_sub_cosineSimilarity]; linarith
/-- When `nearestSV` satisfies `IsNearestSVSubset cosineDistance sv M x_sv nearestSV` for $M > 0$
on nonzero support vectors such that every distinct pair of support vectors has nonzero cosine
distance (`cosineSimilarity < 1`), every cosine conformal bandwidth $\tau_s$ ($s \in SV$) is
strictly positive. -/
theorem IsNearestSVSubset.cosineConformalTau_pos {sv : Finset ι} {M : ℕ} {x_sv : ι → E}
    {nearestSV : ι → Finset ι} (hnear : IsNearestSVSubset cosineDistance sv M x_sv nearestSV)
    (hM : 0 < M) (hnonzero : ∀ j ∈ sv, x_sv j ≠ 0)
    (hsim : ∀ j ∈ sv, ∀ k ∈ sv, j ≠ k → cosineSimilarity (x_sv j) (x_sv k) < 1)
    {s : ι} (hs : s ∈ sv) : 0 < cosineConformalTau M nearestSV x_sv s := by
  rcases hnear.nonempty hM hs with ⟨j, hj⟩
  have hjs : j ≠ s := fun heq ↦ hnear.notMem_self hs (heq ▸ hj)
  exact _root_.Papers.arxiv_2406_00499.cosineConformalTau_pos hM (hnonzero s hs)
    (fun k hk ↦ hnonzero k (hnear.mem_sv hs hk))
    ⟨j, hj, hsim j (hnear.mem_sv hs hj) s hs hjs⟩

/-- The Linear kernel conformally transformed by $D_{\mathrm{cos}}$ is a Mercer kernel on any
subset $S \subseteq E$. -/
theorem isMercerKernelOn_conformal_linearKernel_cosine (S : Set E) (sv : Finset ι)
    (x_sv : ι → E) (τ : ι → ℝ) : IsMercerKernelOn S
      (conformalKernel (cosineConformalFactor sv x_sv τ) (linearKernel : E → E → ℝ)) :=
  (isMercerKernelOn_linearKernel S).conformalKernel (cosineConformalFactor sv x_sv τ)
/-- The Linear kernel conformally transformed by $D_{\mathrm{cos}}$ is a global Mercer kernel on
$E$. -/
theorem isMercerKernel_conformal_linearKernel_cosine (sv : Finset ι) (x_sv : ι → E) (τ : ι → ℝ) :
    IsMercerKernel (conformalKernel (cosineConformalFactor sv x_sv τ) (linearKernel : E → E → ℝ)) :=
  isMercerKernel_linearKernel.conformalKernel (cosineConformalFactor sv x_sv τ)
/-- For $\gamma > 0$, the Gaussian kernel conformally transformed by $D_{\mathrm{cos}}$ is a Mercer
kernel on any subset $S \subseteq E$. -/
theorem isMercerKernelOn_conformal_gaussianKernel_cosine {γ : ℝ} (hγ : 0 < γ) (S : Set E)
    (sv : Finset ι) (x_sv : ι → E) (τ : ι → ℝ) : IsMercerKernelOn S
      (conformalKernel (cosineConformalFactor sv x_sv τ)
        (RadialBasis.gaussianKernel γ : E → E → ℝ)) :=
  (isMercerKernelOn_gaussianKernel hγ S).conformalKernel (cosineConformalFactor sv x_sv τ)
/-- For $\gamma > 0$, the Gaussian kernel conformally transformed by $D_{\mathrm{cos}}$ is a global
Mercer kernel on $E$. -/
theorem isMercerKernel_conformal_gaussianKernel_cosine {γ : ℝ} (hγ : 0 < γ)
    (sv : Finset ι) (x_sv : ι → E) (τ : ι → ℝ) : IsMercerKernel
      (conformalKernel (cosineConformalFactor sv x_sv τ)
        (RadialBasis.gaussianKernel γ : E → E → ℝ)) :=
  (isMercerKernel_gaussianKernel hγ).conformalKernel (cosineConformalFactor sv x_sv τ)
/-- For $\gamma > 0$, the Gaussian Cosine kernel conformally transformed by $D_{\mathrm{cos}}$ is a
Mercer kernel on any subset $S \subseteq E$. -/
theorem isMercerKernelOn_conformal_gaussianCosineKernel_cosine {γ : ℝ} (hγ : 0 < γ) (S : Set E)
    (sv : Finset ι) (x_sv : ι → E) (τ : ι → ℝ) : IsMercerKernelOn S
      (conformalKernel (cosineConformalFactor sv x_sv τ) (gaussianCosineKernel γ : E → E → ℝ)) :=
  (isMercerKernelOn_gaussianCosineKernel hγ S).conformalKernel (cosineConformalFactor sv x_sv τ)
/-- For $\gamma > 0$, the Gaussian Cosine kernel conformally transformed by $D_{\mathrm{cos}}$ is a
global Mercer kernel on $E$. -/
theorem isMercerKernel_conformal_gaussianCosineKernel_cosine {γ : ℝ} (hγ : 0 < γ)
    (sv : Finset ι) (x_sv : ι → E) (τ : ι → ℝ) : IsMercerKernel
      (conformalKernel (cosineConformalFactor sv x_sv τ) (gaussianCosineKernel γ : E → E → ℝ)) :=
  (isMercerKernel_gaussianCosineKernel hγ).conformalKernel (cosineConformalFactor sv x_sv τ)

end CosineConformalTransformation

/-! ### Sections 3.2 & 3.5: Proposed Geodesic / Arccos Conformal Transformation -/

section ArccosConformalTransformation

variable {ι : Type*} {d : ℕ}

/-- Single support-vector summand $\exp\left(-\frac{2 \arccos \langle \sqrt{x}, \sqrt{x_s}
\rangle}{\tau_s}\right)$ of the multinomial geodesic conformal transformation. -/
@[expose] noncomputable def arccosConformalTerm (τ_s : ℝ) (x x_s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(2 * Real.arccos (sqrtInner x x_s)) / τ_s)
@[simp, grind =] theorem arccosConformalTerm_apply (τ_s : ℝ) (x x_s : EuclideanSpace ℝ (Fin d)) :
    arccosConformalTerm τ_s x x_s = Real.exp (-(2 * Real.arccos (sqrtInner x x_s)) / τ_s) := rfl
theorem arccosConformalTerm_def (τ_s : ℝ) :
    (arccosConformalTerm τ_s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x x_s ↦ Real.exp (-(2 * Real.arccos (sqrtInner x x_s)) / τ_s) := rfl
/-- Expression of `arccosConformalTerm` in terms of the spherical geodesic distance
$d(x, x_s) = 2 \arccos \langle \sqrt{x}, \sqrt{x_s} \rangle$. -/
theorem arccosConformalTerm_eq_exp_sphereGeodesicDist (τ_s : ℝ) (x x_s : EuclideanSpace ℝ (Fin d)) :
    arccosConformalTerm τ_s x x_s = Real.exp (-sphereGeodesicDist x x_s / τ_s) := rfl
/-- Every geodesic conformal summand is strictly positive. -/
theorem arccosConformalTerm_pos (τ_s : ℝ) (x x_s : EuclideanSpace ℝ (Fin d)) :
    0 < arccosConformalTerm τ_s x x_s := Real.exp_pos _
/-- Symmetry of `arccosConformalTerm` in its two vector arguments. -/
theorem arccosConformalTerm_symm (τ_s : ℝ) (x x_s : EuclideanSpace ℝ (Fin d)) :
    arccosConformalTerm τ_s x x_s = arccosConformalTerm τ_s x_s x := by
  simp only [arccosConformalTerm_eq_exp_sphereGeodesicDist, sphereGeodesicDist_comm]
/-- At any point $x \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$ of the probability
simplex, the self conformal summand evaluates to $1$. -/
theorem arccosConformalTerm_self (τ_s : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Convex.probSimplexInt (Fin d)) : arccosConformalTerm τ_s x x = 1 := by
  rw [arccosConformalTerm_eq_exp_sphereGeodesicDist, sphereGeodesicDist_self hx,
    neg_zero, zero_div, Real.exp_zero]
/-- For $\tau_s > 0$ and $x, x_s \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$, each
geodesic conformal summand is bounded above by $1$. -/
theorem arccosConformalTerm_le_one {τ_s : ℝ} (hτ : 0 < τ_s)
    {x x_s : EuclideanSpace ℝ (Fin d)} (_hx : x ∈ Convex.probSimplexInt (Fin d))
    (_hxs : x_s ∈ Convex.probSimplexInt (Fin d)) : arccosConformalTerm τ_s x x_s ≤ 1 := by
  rw [arccosConformalTerm_eq_exp_sphereGeodesicDist, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sphereGeodesicDist_nonneg x x_s)) hτ.le

/-- The proposed multinomial geodesic (arccos) conformal transformation factor
$D_{\mathrm{arc}}(x) = \sum_{s \in SV}
\exp\left(-\frac{2 \arccos \langle \sqrt{x}, \sqrt{x_s} \rangle}{\tau_s}\right)$. -/
@[expose] noncomputable def arccosConformalFactor (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ s ∈ sv, Real.exp (-(2 * Real.arccos (sqrtInner x (x_sv s))) / τ s)
@[simp, grind =] theorem arccosConformalFactor_apply (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    arccosConformalFactor sv x_sv τ x =
      ∑ s ∈ sv, Real.exp (-(2 * Real.arccos (sqrtInner x (x_sv s))) / τ s) := rfl
theorem arccosConformalFactor_def (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) : arccosConformalFactor sv x_sv τ =
      fun x ↦ ∑ s ∈ sv, Real.exp (-(2 * Real.arccos (sqrtInner x (x_sv s))) / τ s) := rfl
/-- Decomposition of `arccosConformalFactor` into a sum of `arccosConformalTerm` summands. -/
theorem arccosConformalFactor_eq_sum_arccosConformalTerm (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    arccosConformalFactor sv x_sv τ x = ∑ s ∈ sv, arccosConformalTerm (τ s) x (x_sv s) := rfl
/-- Decomposition of `arccosConformalFactor` in terms of `sphereGeodesicDist`. -/
theorem arccosConformalFactor_eq_sum_exp_sphereGeodesicDist (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    arccosConformalFactor sv x_sv τ x =
      ∑ s ∈ sv, Real.exp (-sphereGeodesicDist x (x_sv s) / τ s) := rfl
/-- The geodesic conformal factor $D_{\mathrm{arc}}(x)$ is nonnegative for every $x$. -/
theorem arccosConformalFactor_nonneg (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ arccosConformalFactor sv x_sv τ x :=
  Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
/-- Whenever the support-vector set $SV$ is nonempty, the geodesic conformal factor is strictly
positive: $0 < D_{\mathrm{arc}}(x)$. -/
theorem arccosConformalFactor_pos {sv : Finset ι} (hsv : sv.Nonempty)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < arccosConformalFactor sv x_sv τ x :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hsv
/-- When $x \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$,
$x_s \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$, and $\tau_s > 0$ for all $s \in SV$,
the Bhattacharyya inner product lies in $[0, 1]$ and $D_{\mathrm{arc}}(x) \le |SV|$. -/
theorem arccosConformalFactor_le_card_of_mem_probSimplex {sv : Finset ι}
    {x_sv : ι → EuclideanSpace ℝ (Fin d)} {τ : ι → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Convex.probSimplexInt (Fin d))
    (hx_sv : ∀ s ∈ sv, x_sv s ∈ Convex.probSimplexInt (Fin d))
    (hτ : ∀ s ∈ sv, 0 < τ s) : arccosConformalFactor sv x_sv τ x ≤ sv.card := by
  rw [arccosConformalFactor_eq_sum_arccosConformalTerm, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hterm_le : arccosConformalTerm (τ s) x (x_sv s) ≤ 1 :=
    arccosConformalTerm_le_one (hτ s hs) hx (hx_sv s hs)
  rw [Nat.cast_one]; exact hterm_le

/-- The local geodesic-distance bandwidth parameter
$\tau_s = \frac{1}{M} \sum_{j \in M_s} 2 \arccos \langle \sqrt{x_j}, \sqrt{x_s} \rangle$
averaging the spherical geodesic distances from support vector $x_s$ to its $M$ closest support
vectors `nearestSV s`. -/
@[expose] noncomputable def arccosConformalTau (M : ℕ) (nearestSV : ι → Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (s : ι) : ℝ :=
  (1 / (M : ℝ)) * ∑ j ∈ nearestSV s, 2 * Real.arccos (sqrtInner (x_sv j) (x_sv s))
@[simp, grind =] theorem arccosConformalTau_apply (M : ℕ) (nearestSV : ι → Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (s : ι) : arccosConformalTau M nearestSV x_sv s =
      (1 / (M : ℝ)) * ∑ j ∈ nearestSV s, 2 * Real.arccos (sqrtInner (x_sv j) (x_sv s)) := rfl
theorem arccosConformalTau_def (M : ℕ) (nearestSV : ι → Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) : arccosConformalTau M nearestSV x_sv = fun s ↦
      (1 / (M : ℝ)) * ∑ j ∈ nearestSV s, 2 * Real.arccos (sqrtInner (x_sv j) (x_sv s)) := rfl
/-- Expression of `arccosConformalTau` as the average of `sphereGeodesicDist` over $M_s$. -/
theorem arccosConformalTau_eq_sum_sphereGeodesicDist (M : ℕ) (nearestSV : ι → Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (s : ι) : arccosConformalTau M nearestSV x_sv s =
      (1 / (M : ℝ)) * ∑ j ∈ nearestSV s, sphereGeodesicDist (x_sv j) (x_sv s) := rfl
/-- For $M > 0$ on `Convex.probSimplexInt (Fin d)`, the geodesic conformal bandwidth $\tau_s$ is
nonnegative. -/
theorem arccosConformalTau_nonneg {M : ℕ} (_hM : 0 < M) {nearestSV : ι → Finset ι}
    {x_sv : ι → EuclideanSpace ℝ (Fin d)} {s : ι}
    (_hs : x_sv s ∈ Convex.probSimplexInt (Fin d))
    (_hnearest : ∀ j ∈ nearestSV s, x_sv j ∈ Convex.probSimplexInt (Fin d)) :
    0 ≤ arccosConformalTau M nearestSV x_sv s := by
  rw [arccosConformalTau_eq_sum_sphereGeodesicDist]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sphereGeodesicDist_nonneg _ _)
/-- On the probability simplex $\mathcal{P}_{d-1}$, when $M > 0$ and the nearest-neighbor set
`nearestSV s` contains at least one support vector $x_j \ne x_s$, the geodesic bandwidth
$\tau_s$ is strictly positive. -/
theorem arccosConformalTau_pos {M : ℕ} (hM : 0 < M) {nearestSV : ι → Finset ι}
    {x_sv : ι → EuclideanSpace ℝ (Fin d)} {s : ι}
    (hs : x_sv s ∈ Convex.probSimplexInt (Fin d))
    (hnearest : ∀ j ∈ nearestSV s, x_sv j ∈ Convex.probSimplexInt (Fin d))
    (hne : ∃ j ∈ nearestSV s, x_sv j ≠ x_sv s) : 0 < arccosConformalTau M nearestSV x_sv s := by
  rcases hne with ⟨j, hj, hjs⟩
  rw [arccosConformalTau_eq_sum_sphereGeodesicDist]
  refine mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hM)) ?_
  refine Finset.sum_pos' (fun _ _ ↦ sphereGeodesicDist_nonneg _ _) ⟨j, hj, ?_⟩
  have hne0 : sphereGeodesicDist (x_sv j) (x_sv s) ≠ 0 := by
    rwa [ne_eq, sphereGeodesicDist_eq_zero_iff (hnearest j hj) hs]
  exact lt_of_le_of_ne (sphereGeodesicDist_nonneg _ _) (Ne.symm hne0)
/-- When `nearestSV` satisfies `IsNearestSVSubset sphereGeodesicDist sv M x_sv nearestSV` for
$M > 0$ on distinct support vectors in `Convex.probSimplexInt (Fin d)`, every geodesic conformal
bandwidth $\tau_s$ ($s \in SV$) is strictly positive. -/
theorem IsNearestSVSubset.arccosConformalTau_pos {sv : Finset ι} {M : ℕ}
    {x_sv : ι → EuclideanSpace ℝ (Fin d)} {nearestSV : ι → Finset ι}
    (hnear : IsNearestSVSubset sphereGeodesicDist sv M x_sv nearestSV)
    (hM : 0 < M) (hmem : ∀ j ∈ sv, x_sv j ∈ Convex.probSimplexInt (Fin d))
    (hinj : Set.InjOn x_sv ↑sv) {s : ι} (hs : s ∈ sv) :
    0 < arccosConformalTau M nearestSV x_sv s := by
  rcases hnear.nonempty hM hs with ⟨j, hj⟩
  have hjsv : j ∈ sv := hnear.mem_sv hs hj
  have hji : j ≠ s := fun heq ↦ hnear.notMem_self hs (heq ▸ hj)
  exact _root_.Papers.arxiv_2406_00499.arccosConformalTau_pos hM (hmem s hs)
    (fun k hk ↦ hmem k (hnear.mem_sv hs hk))
    ⟨j, hj, fun hEq ↦ hji (hinj hjsv hs hEq)⟩
/-- For $\gamma > 0$, the Gaussian Cosine kernel conformally transformed by $D_{\mathrm{arc}}$ is a
Mercer kernel on any subset $S \subseteq \mathbb{R}^d$. -/
theorem isMercerKernelOn_conformal_gaussianCosineKernel_arccos {γ : ℝ} (hγ : 0 < γ)
    (S : Set (EuclideanSpace ℝ (Fin d))) (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) : IsMercerKernelOn S
      (conformalKernel (arccosConformalFactor sv x_sv τ) (gaussianCosineKernel γ :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)) :=
  (isMercerKernelOn_gaussianCosineKernel hγ S).conformalKernel (arccosConformalFactor sv x_sv τ)
/-- For $\gamma > 0$, the Gaussian Cosine kernel conformally transformed by $D_{\mathrm{arc}}$ is a
global Mercer kernel on `EuclideanSpace ℝ (Fin d)`. -/
theorem isMercerKernel_conformal_gaussianCosineKernel_arccos {γ : ℝ} (hγ : 0 < γ)
    (sv : Finset ι) (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) : IsMercerKernel
      (conformalKernel (arccosConformalFactor sv x_sv τ) (gaussianCosineKernel γ :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)) :=
  (isMercerKernel_gaussianCosineKernel hγ).conformalKernel (arccosConformalFactor sv x_sv τ)

end ArccosConformalTransformation

/-! ### Section 3.4: Coordinate Partial Derivatives of $D_{\mathrm{cos}}$ and $D_{\mathrm{arc}}$ -/

section ConformalDerivatives

variable {ι : Type*} {d : ℕ}

/-- Derivative of a single cosine conformal summand $t \mapsto \mathrm{cosineConformalTerm}\,
\tau_s\, (x + t e_i)\, x_s$ at $t = 0$ for $x \ne 0$, $\tau_s \ne 0$, and $x_s \ne 0$. -/
theorem hasDerivAt_cosineConformalTerm_coord_line {τ_s : ℝ} (_hτ : τ_s ≠ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {x_s : EuclideanSpace ℝ (Fin d)} (_hxs : x_s ≠ 0)
    (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ cosineConformalTerm τ_s (x + t • EuclideanSpace.single i (1 : ℝ)) x_s)
      ((1 / τ_s) * cosineConformalTerm τ_s x x_s *
        ((x_s i * ‖x‖ ^ 2 - x i * ⟪x, x_s⟫_ℝ) / (‖x‖ ^ 3 * ‖x_s‖))) 0 :=
  hasDerivAt_gaussianCosineKernel_coord_line_left (1 / τ_s) i hx x_s
/-- Coordinate partial derivative of a single cosine conformal summand for $x \ne 0$,
$\tau_s \ne 0$, and $x_s \ne 0$. -/
theorem coordPartial_cosineConformalTerm {τ_s : ℝ} (hτ : τ_s ≠ 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {x_s : EuclideanSpace ℝ (Fin d)} (hxs : x_s ≠ 0)
    (i : Fin d) :
    coordPartial (fun x' ↦ cosineConformalTerm τ_s x' x_s) i x =
      (1 / τ_s) * cosineConformalTerm τ_s x x_s *
        ((x_s i * ‖x‖ ^ 2 - x i * ⟪x, x_s⟫_ℝ) / (‖x‖ ^ 3 * ‖x_s‖)) :=
  HasDerivAt.coordPartial_eq (hasDerivAt_cosineConformalTerm_coord_line hτ hx hxs i)
/-- Coordinate partial derivative of the cosine-distance conformal factor $D_{\mathrm{cos}}(x)$:
for any nonzero vector $x \ne 0$ and support vectors satisfying $\tau_s \ne 0$ and $x_s \ne 0$,
$$\frac{\partial D_{\mathrm{cos}}(x)}{\partial x_i} =
\sum_{s \in SV} \frac{1}{\tau_s}
\exp\left(-\frac{1}{\tau_s}\left(1 - \frac{\langle x, x_s \rangle}{\|x\| \|x_s\|}\right)\right)
\frac{(x_s)_i \|x\|^2 - x_i \langle x, x_s \rangle}{\|x\|^3 \|x_s\|}.$$ -/
theorem coordPartial_cosineConformalFactor (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (i : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (hτ : ∀ s ∈ sv, τ s ≠ 0) (hx_sv : ∀ s ∈ sv, x_sv s ≠ 0) :
    coordPartial (cosineConformalFactor sv x_sv τ) i x = ∑ s ∈ sv, (1 / τ s) *
        Real.exp (-(1 / τ s) * (1 - ⟪x, x_sv s⟫_ℝ / (‖x‖ * ‖x_sv s‖))) *
        (((x_sv s) i * ‖x‖ ^ 2 - x i * ⟪x, x_sv s⟫_ℝ) / (‖x‖ ^ 3 * ‖x_sv s‖)) :=
  HasDerivAt.coordPartial_eq
    (HasDerivAt.fun_sum fun s hs ↦
      hasDerivAt_cosineConformalTerm_coord_line (hτ s hs) hx (hx_sv s hs) i)

/-- The un-summed single-support-vector expression
$D_{\mathrm{cos}}(x) \cdot \frac{(x_{s_0})_i \|x\|^2 - x_i \langle x, x_{s_0} \rangle}
{\|x\|^3 \|x_{s_0}\|}$
as literally printed in the first display of Section 3.4 before expanding into the sum over
$s \in SV$ with factor $1 / \tau_s$. -/
@[expose] noncomputable def paperPrintedEq42CosineDeriv (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (s₀ : ι) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cosineConformalFactor sv x_sv τ x *
    (((x_sv s₀) i * ‖x‖ ^ 2 - x i * ⟪x, x_sv s₀⟫_ℝ) / (‖x‖ ^ 3 * ‖x_sv s₀‖))
@[simp, grind =] theorem paperPrintedEq42CosineDeriv_apply (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (s₀ : ι) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : paperPrintedEq42CosineDeriv sv x_sv τ s₀ i x =
      cosineConformalFactor sv x_sv τ x *
        (((x_sv s₀) i * ‖x‖ ^ 2 - x i * ⟪x, x_sv s₀⟫_ℝ) / (‖x‖ ^ 3 * ‖x_sv s₀‖)) := rfl
theorem paperPrintedEq42CosineDeriv_def (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (s₀ : ι) (i : Fin d) :
    paperPrintedEq42CosineDeriv sv x_sv τ s₀ i = fun x ↦ cosineConformalFactor sv x_sv τ x *
        (((x_sv s₀) i * ‖x‖ ^ 2 - x i * ⟪x, x_sv s₀⟫_ℝ) / (‖x‖ ^ 3 * ‖x_sv s₀‖)) := rfl
/-- For a singleton support-vector set $SV = \{s_0\}$ with $\tau_{s_0} \ne 0$, $x_{s_0} \ne 0$,
and any $x \ne 0$, the true partial derivative of $D_{\mathrm{cos}}$ equals $(1 / \tau_{s_0})$
times `paperPrintedEq42CosineDeriv`. -/
theorem coordPartial_cosineConformalFactor_singleton (x_sv : ι → EuclideanSpace ℝ (Fin d))
    (τ : ι → ℝ) (s₀ : ι) (i : Fin d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (hτ : τ s₀ ≠ 0) (hxs : x_sv s₀ ≠ 0) :
    coordPartial (cosineConformalFactor {s₀} x_sv τ) i x =
      (1 / τ s₀) * paperPrintedEq42CosineDeriv {s₀} x_sv τ s₀ i x := by
  rw [coordPartial_cosineConformalFactor {s₀} x_sv τ i hx
      (fun s hs ↦ by rw [Finset.mem_singleton.mp hs]; exact hτ)
      (fun s hs ↦ by rw [Finset.mem_singleton.mp hs]; exact hxs),
    paperPrintedEq42CosineDeriv_apply, cosineConformalFactor_apply, Finset.sum_singleton,
    Finset.sum_singleton, mul_assoc]
/-- When $SV = \{s_0\}$ is a singleton with unit bandwidth $\tau_{s_0} = 1$, $x_{s_0} \ne 0$, and
$x \ne 0$, the true partial derivative `coordPartial (cosineConformalFactor {s₀} x_sv τ) i x`
coincides with `paperPrintedEq42CosineDeriv {s₀} x_sv τ s₀ i x`. -/
theorem coordPartial_cosineConformalFactor_singleton_eq_paperPrintedEq42CosineDeriv
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (s₀ : ι) (i : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hτ : τ s₀ = 1) (hxs : x_sv s₀ ≠ 0) :
    coordPartial (cosineConformalFactor {s₀} x_sv τ) i x =
      paperPrintedEq42CosineDeriv {s₀} x_sv τ s₀ i x := by
  rw [coordPartial_cosineConformalFactor_singleton x_sv τ s₀ i hx (by rw [hτ]; norm_num) hxs,
    hτ, div_one, one_mul]

/-- Concrete witness on the open probability simplex `Convex.probSimplexInt (Fin 2)`
($x = (1/2, 1/2) \in \mathcal{P}_1$, support vector $x_{s_0} = (1/3, 2/3) \in \mathcal{P}_1$, and
bandwidth $\tau_{s_0} = 2 > 0$) demonstrating that the true partial derivative
`coordPartial (cosineConformalFactor {0} x_sv τ) 0 x` differs by the factor $1 / \tau_{s_0} = 1/2$
from `paperPrintedEq42CosineDeriv {0} x_sv τ 0 0 x`, with both quantities strictly nonzero. -/
theorem simplex_counterexample_paperPrintedEq42CosineDeriv :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (x_sv : Fin 1 → EuclideanSpace ℝ (Fin 2)) (τ : Fin 1 → ℝ),
      x ∈ Convex.probSimplexInt (Fin 2) ∧ x_sv 0 ∈ Convex.probSimplexInt (Fin 2) ∧ 0 < τ 0 ∧
      coordPartial (cosineConformalFactor {0} x_sv τ) 0 x =
        (1 / 2 : ℝ) * paperPrintedEq42CosineDeriv {0} x_sv τ 0 0 x ∧
      coordPartial (cosineConformalFactor {0} x_sv τ) 0 x ≠ 0 ∧
      paperPrintedEq42CosineDeriv {0} x_sv τ 0 0 x ≠ 0 ∧
      coordPartial (cosineConformalFactor {0} x_sv τ) 0 x ≠
        paperPrintedEq42CosineDeriv {0} x_sv τ 0 0 x := by
  let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 1 / 2]
  let x0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 3, 2 / 3]
  let x_sv : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ x0
  let τ : Fin 1 → ℝ := fun _ ↦ 2
  have hx : x ∈ Convex.probSimplexInt (Fin 2) := by
    rw [mem_probSimplexInt_fin_iff]
    refine ⟨by simp [x, Fin.sum_univ_two]; norm_num, fun i ↦ ?_⟩
    fin_cases i <;> simp [x]
  have hx0 : x_sv 0 ∈ Convex.probSimplexInt (Fin 2) := by
    rw [mem_probSimplexInt_fin_iff]
    refine ⟨by simp [x_sv, x0, Fin.sum_univ_two]; norm_num, fun i ↦ ?_⟩
    fin_cases i <;> simp [x_sv, x0]
  have hhalf :
      coordPartial (cosineConformalFactor {0} x_sv τ) 0 x =
        (1 / 2 : ℝ) * paperPrintedEq42CosineDeriv {0} x_sv τ 0 0 x :=
    coordPartial_cosineConformalFactor_singleton x_sv τ 0 0 (probSimplexInt_ne_zero hx)
      (by norm_num [τ]) (probSimplexInt_ne_zero hx0)
  have hnorm_x_sq : ‖x‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x]; norm_num
  have hinner : ⟪x, x0⟫_ℝ = 1 / 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [x, x0]; norm_num
  have hnum : (x_sv 0) 0 * ‖x‖ ^ 2 - x 0 * ⟪x, x_sv 0⟫_ℝ = -(1 / 12 : ℝ) := by
    change x0 0 * ‖x‖ ^ 2 - x 0 * ⟪x, x0⟫_ℝ = -(1 / 12 : ℝ); rw [hnorm_x_sq, hinner]
    change (1 / 3 : ℝ) * (1 / 2) - (1 / 2) * (1 / 2) = -(1 / 12 : ℝ); norm_num
  have hden_pos : 0 < ‖x‖ ^ 3 * ‖x_sv 0‖ :=
    mul_pos (pow_pos (norm_pos_iff.mpr (probSimplexInt_ne_zero hx)) 3)
      (norm_pos_iff.mpr (probSimplexInt_ne_zero hx0))
  have hfac_pos : 0 < cosineConformalFactor {0} x_sv τ x :=
    cosineConformalFactor_pos (Finset.singleton_nonempty 0) x_sv τ x
  have hprinted_ne : paperPrintedEq42CosineDeriv {0} x_sv τ 0 0 x ≠ 0 := by
    rw [paperPrintedEq42CosineDeriv_apply, hnum]
    exact mul_ne_zero hfac_pos.ne' (div_ne_zero (by norm_num) hden_pos.ne')
  refine ⟨x, x_sv, τ, hx, hx0, by norm_num [τ], hhalf, ?_, hprinted_ne, ?_⟩
  · rw [hhalf]; exact mul_ne_zero (by norm_num) hprinted_ne
  · rw [hhalf]; intro hEq; apply hprinted_ne; linarith

/-- Along the $i$-th coordinate line at $t = 0$, the Bhattacharyya square-root inner product
$t \mapsto \langle \sqrt{x + t e_i}, \sqrt{y} \rangle$ has derivative
$\frac{\sqrt{y_i}}{2 \sqrt{x_i}}$ whenever $x_i > 0$ and $y_i \ge 0$. -/
theorem hasDerivAt_sqrtInner_coord_line (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hx : 0 < x i) (hy : 0 ≤ y i) :
    HasDerivAt (fun t : ℝ ↦ sqrtInner (x + t • EuclideanSpace.single i (1 : ℝ)) y)
      (Real.sqrt (y i) / (2 * Real.sqrt (x i))) 0 := by
  have hterm : ∀ k : Fin d,
      HasDerivAt (fun t : ℝ ↦ Real.sqrt ((x + t • EuclideanSpace.single i (1 : ℝ)) k * y k))
        (if k = i then Real.sqrt (y i) / (2 * Real.sqrt (x i)) else 0) 0 := by
    intro k
    by_cases hki : k = i
    · subst hki
      have hfun : (fun t : ℝ ↦ Real.sqrt ((x + t • EuclideanSpace.single k (1 : ℝ)) k * y k)) =
          fun t : ℝ ↦ Real.sqrt (y k) *
            Real.sqrt ((x + t • EuclideanSpace.single k (1 : ℝ)) k) := by
        ext t; rw [mul_comm ((x + t • EuclideanSpace.single k (1 : ℝ)) k) (y k), Real.sqrt_mul hy]
      rw [hfun]; simp only [↓reduceIte]
      have hcoord := hasDerivAt_coord_line x k k 0; simp only [↓reduceIte] at hcoord
      have hne : (x + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)) k ≠ 0 := by simpa using hx.ne'
      have hsqrt := (hcoord.sqrt hne).const_mul (Real.sqrt (y k))
      simp only [zero_smul, add_zero] at hsqrt; convert hsqrt using 1; ring
    · simp only [hki, ↓reduceIte]
      have hfun : (fun t : ℝ ↦ Real.sqrt ((x + t • EuclideanSpace.single i (1 : ℝ)) k * y k)) =
          fun _ : ℝ ↦ Real.sqrt (x k * y k) := by ext t; simp [EuclideanSpace.single, hki]
      rw [hfun]; exact hasDerivAt_const 0 (Real.sqrt (x k * y k))
  simpa [sqrtInner_def] using (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k)
/-- Coordinate partial derivative of `sqrtInner` with respect to its first vector argument:
whenever $x_i > 0$ and $y_i \ge 0$,
$\frac{\partial}{\partial x_i} \langle \sqrt{x}, \sqrt{y} \rangle =
\frac{\sqrt{y_i}}{2 \sqrt{x_i}}$. -/
theorem coordPartial_sqrtInner_left (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hx : 0 < x i) (hy : 0 ≤ y i) :
    coordPartial (fun x' ↦ sqrtInner x' y) i x = Real.sqrt (y i) / (2 * Real.sqrt (x i)) :=
  HasDerivAt.coordPartial_eq (hasDerivAt_sqrtInner_coord_line x y i hx hy)

/-- Derivative of a single geodesic conformal summand
$t \mapsto \mathrm{arccosConformalTerm}\, \tau_s\, (x + t e_i)\, x_s$ at $t = 0$ when
$\tau_s \ne 0$, $x_i > 0$, $(x_s)_i \ge 0$, and $|\langle \sqrt{x}, \sqrt{x_s} \rangle| < 1$. -/
theorem hasDerivAt_arccosConformalTerm_coord_line {τ_s : ℝ} (_hτ : τ_s ≠ 0)
    (x x_s : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hx : 0 < x i) (hxs : 0 ≤ x_s i) (hinner : |sqrtInner x x_s| < 1) :
    HasDerivAt (fun t : ℝ ↦ arccosConformalTerm τ_s (x + t • EuclideanSpace.single i (1 : ℝ)) x_s)
      ((1 / τ_s) * arccosConformalTerm τ_s x x_s * (1 / Real.sqrt (1 - sqrtInner x x_s ^ 2)) *
        (Real.sqrt (x_s i) / Real.sqrt (x i))) 0 := by
  have hbounds := abs_lt.mp hinner
  have hne_neg1 : sqrtInner (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) x_s ≠ -1 := by
    simp only [zero_smul, add_zero]; linarith
  have hne_1 : sqrtInner (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) x_s ≠ 1 := by
    simp only [zero_smul, add_zero]; linarith
  have harccos := (Real.hasDerivAt_arccos hne_neg1 hne_1).comp (0 : ℝ)
    (hasDerivAt_sqrtInner_coord_line x x_s i hx hxs)
  have hexp := (((harccos.const_mul 2).neg).div_const τ_s).exp
  simp only [zero_smul, add_zero] at hexp
  convert hexp using 1
  · ext t; simp [arccosConformalTerm_apply]
  · simp only [arccosConformalTerm_apply, Function.comp_apply, zero_smul, add_zero, Pi.neg_apply]
    ring
/-- Coordinate partial derivative of a single geodesic conformal summand when $\tau_s \ne 0$,
$x_i > 0$, $(x_s)_i \ge 0$, and $|\langle \sqrt{x}, \sqrt{x_s} \rangle| < 1$. -/
theorem coordPartial_arccosConformalTerm {τ_s : ℝ} (hτ : τ_s ≠ 0)
    (x x_s : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (hx : 0 < x i) (hxs : 0 ≤ x_s i) (hinner : |sqrtInner x x_s| < 1) :
    coordPartial (fun x' ↦ arccosConformalTerm τ_s x' x_s) i x =
      (1 / τ_s) * arccosConformalTerm τ_s x x_s * (1 / Real.sqrt (1 - sqrtInner x x_s ^ 2)) *
        (Real.sqrt (x_s i) / Real.sqrt (x i)) :=
  HasDerivAt.coordPartial_eq (hasDerivAt_arccosConformalTerm_coord_line hτ x x_s i hx hxs hinner)
/-- Coordinate partial derivative of the geodesic conformal factor $D_{\mathrm{arc}}(x)$:
for any $x$ with $x_i > 0$ and support vectors satisfying $\tau_s \ne 0$, $(x_s)_i \ge 0$, and
$|\langle \sqrt{x}, \sqrt{x_s} \rangle| < 1$ for all $s \in SV$,
$$\frac{\partial D_{\mathrm{arc}}(x)}{\partial x_i} =
\sum_{s \in SV} \frac{1}{\tau_s}
\exp\left(-\frac{2 \arccos \langle \sqrt{x}, \sqrt{x_s} \rangle}{\tau_s}\right)
\frac{1}{\sqrt{1 - \langle \sqrt{x}, \sqrt{x_s} \rangle^2}}
\frac{\sqrt{(x_s)_i}}{\sqrt{x_i}}.$$ -/
theorem coordPartial_arccosConformalFactor (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (i : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 0 < x i)
    (hτ : ∀ s ∈ sv, τ s ≠ 0)
    (hxs : ∀ s ∈ sv, 0 ≤ (x_sv s) i ∧ |sqrtInner x (x_sv s)| < 1) :
    coordPartial (arccosConformalFactor sv x_sv τ) i x = ∑ s ∈ sv, (1 / τ s) *
        Real.exp (-(2 * Real.arccos (sqrtInner x (x_sv s))) / τ s) *
        (1 / Real.sqrt (1 - sqrtInner x (x_sv s) ^ 2)) *
        (Real.sqrt ((x_sv s) i) / Real.sqrt (x i)) :=
  HasDerivAt.coordPartial_eq
    (HasDerivAt.fun_sum fun s hs ↦
      hasDerivAt_arccosConformalTerm_coord_line (hτ s hs) x (x_sv s) i hx (hxs s hs).1
        (hxs s hs).2)

/-- For any two distinct points $\theta \ne \theta'$ in the open probability simplex
`Convex.probSimplexInt (Fin d)`, the Bhattacharyya inner product satisfies
$|\langle \sqrt{\theta}, \sqrt{\theta'} \rangle| < 1$. -/
theorem abs_sqrtInner_lt_one_of_mem_probSimplex_of_ne
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Convex.probSimplexInt (Fin d))
    (hθ' : θ' ∈ Convex.probSimplexInt (Fin d)) (hne : θ ≠ θ') : |sqrtInner θ θ'| < 1 := by
  rw [abs_of_nonneg (sqrtInner_nonneg θ θ')]
  have hne1 : sqrtInner θ θ' ≠ 1 := by
    rwa [ne_eq, sqrtInner_eq_one_iff_of_mem_probSimplex hθ hθ']
  exact lt_of_le_of_ne (sqrtInner_le_one_of_mem_probSimplex hθ hθ') hne1
/-- Specialization of `coordPartial_arccosConformalFactor` to the open probability simplex
`Convex.probSimplexInt (Fin d)`: if $x \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$ is
distinct from every support vector $x_s \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$
and $\tau_s \ne 0$ ($s \in SV$), then the geodesic conformal factor derivative formula holds along
every coordinate $i$. -/
theorem coordPartial_arccosConformalFactor_of_mem_probSimplex (sv : Finset ι)
    (x_sv : ι → EuclideanSpace ℝ (Fin d)) (τ : ι → ℝ) (i : Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Convex.probSimplexInt (Fin d))
    (hτ : ∀ s ∈ sv, τ s ≠ 0)
    (hx_sv : ∀ s ∈ sv, x_sv s ∈ Convex.probSimplexInt (Fin d) ∧ x ≠ x_sv s) :
    coordPartial (arccosConformalFactor sv x_sv τ) i x = ∑ s ∈ sv, (1 / τ s) *
        Real.exp (-(2 * Real.arccos (sqrtInner x (x_sv s))) / τ s) *
        (1 / Real.sqrt (1 - sqrtInner x (x_sv s) ^ 2)) *
        (Real.sqrt ((x_sv s) i) / Real.sqrt (x i)) :=
  coordPartial_arccosConformalFactor sv x_sv τ i (probSimplexInt_coord_pos hx i) hτ fun s hs ↦
    ⟨probSimplexInt_coord_nonneg (hx_sv s hs).1 i,
      abs_sqrtInner_lt_one_of_mem_probSimplex_of_ne hx (hx_sv s hs).1 (hx_sv s hs).2⟩

end ConformalDerivatives

end Papers.arxiv_2406_00499
