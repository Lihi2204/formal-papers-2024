module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiji Yang, Wanyi Chen, Huan Zhang, Yitian
   Xu, Lei Shi, Jianhua Zhao, "A Safe Screening Rule with Bi-level Optimization of $\nu$ Support
   Vector Machine", arXiv:2403.01769 (v1), https://arxiv.org/abs/2403.01769v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01769.Model
import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Safe Screening Rules, Spherical Feasible Region, and Order-Statistic Bounds on $\rho^*$

This module formalizes Section 3.1 (`The Basic Rule`), Section 3.2 (`Feasible Region W`), and
Section 3.3 (`Upper and Lower Bounds of \rho^*`) of Zhiji Yang et al., *A Safe Screening Rule with
Bi-level Optimization of $\nu$ Support Vector Machine* (`arXiv:2403.01769v1`):

1. **Basic safe screening rule** (Eq. `(11)`): pointwise and `sInf`/`sSup` sufficient conditions
   for $\alpha_i^* = 0$ and $\alpha_i^* = 1/l$ from a feasible weight region $\mathcal{W} \ni w^*$
   and margin-threshold bounds $\rho_{\mathrm{lower}} \le \rho^* \le \rho_{\mathrm{upper}}$.
2. **Variational inequality for $\nu$-SVM dual optimization** (Lemma 1, Güler 2010, Eq. `(12)`):
   `variational_inequality_of_isLocalMinOn`, `hasGradientAt_nuSVMDualObj`, and
   `nuSVMDual_variational_inequality`, derived directly from
   `VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone` and
   `VariationalAnalysis.sub_mem_feasibleDirCone` on `EuclideanSpace ℝ ι`.
3. **Spherical feasible weight region $\mathcal{W}$** (Theorem 1, Eqs. `(13)`–`(15)`, `(18)`):
   proving $w_1 \in \mathcal{W} = \{w \mid \|w - c\|^2 \le r\}$ with $0 \le r$ for every
   $\delta \in \Delta$, the quadratic form $r(\delta) = \frac{1}{4}\delta^\top Q \delta +
   (\alpha^0)^\top Q \delta$, convexity of $\Delta$, and existence of a minimum-radius shift
   $\delta^* \in \arg\min_{\delta \in \Delta} r(\delta)$.
4. **Extremal inner-product bounds on $\mathcal{W}$** (Corollary 1, Eqs. `(16)`–`(17)`):
   Cauchy–Schwarz lower and upper bounds on $\inf_{w \in \mathcal{W}} y_i \langle w, \Phi(x_i)
   \rangle$ and $\sup_{w \in \mathcal{W}} y_i \langle w, \Phi(x_i) \rangle$.
5. **Order-statistic bounds on $\rho^*$ and computable $\rho_{\mathrm{upper}},
   \rho_{\mathrm{lower}}$** (Theorem 2 and Corollary 2, Eqs. `(20)`–`(21)`): proved from the
   $\nu$-property (Lemma 2), together with concrete counterexamples documenting the
   integer-boundary condition for $d(\lceil i^* \rceil) \le \rho^*$ and the corrected index
   $\lfloor i^* \rfloor + 1$ in $\rho_{\mathrm{lower}}$.
-/

public section

open Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2403_01769

section BasicScreeningRule

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- Basic safe screening rule (pointwise form, Eq. `(11)`): if $w^* \in \mathcal{W}$,
$\rho^* \le \rho_{\mathrm{upper}}$, and $y_i \langle w, \Phi(x_i) \rangle > \rho_{\mathrm{upper}}$
for every $w \in \mathcal{W}$, then $i \in \mathcal{R}$ and hence $\alpha_i^* = 0$. -/
theorem alpha_eq_zero_of_forall_mem_gt_rhoUpper {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    {W : Set H} {ρUpper : ℝ} {i : ι}
    (hw : wStar ∈ W) (hρ : ρStar ≤ ρUpper)
    (hgt : ∀ w ∈ W, ρUpper < y i * ⟪w, Φ (x i)⟫_ℝ) :
    αStar i = 0 := by
  apply alpha_eq_zero_of_mem_properlySeparatedSet h
  rw [mem_properlySeparatedSet_iff]
  exact lt_of_le_of_lt hρ (hgt wStar hw)

/-- Basic safe screening rule (pointwise form, Eq. `(11)`): if $w^* \in \mathcal{W}$,
$\rho_{\mathrm{lower}} \le \rho^*$, and $y_i \langle w, \Phi(x_i) \rangle < \rho_{\mathrm{lower}}$
for every $w \in \mathcal{W}$, then $i \in \mathcal{L}$ and hence $\alpha_i^* = 1/l$. -/
theorem alpha_eq_inv_card_of_forall_mem_lt_rhoLower {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    {W : Set H} {ρLower : ℝ} {i : ι}
    (hw : wStar ∈ W) (hρ : ρLower ≤ ρStar)
    (hlt : ∀ w ∈ W, y i * ⟪w, Φ (x i)⟫_ℝ < ρLower) :
    αStar i = 1 / (Fintype.card ι : ℝ) := by
  apply alpha_eq_inv_card_of_mem_marginErrorSet h
  rw [mem_marginErrorSet_iff]
  exact lt_of_lt_of_le (hlt wStar hw) hρ

/-- Basic safe screening rule (`sInf` form, Eq. `(11)`): if $w^* \in \mathcal{W}$,
$\rho^* \le \rho_{\mathrm{upper}}$, and $\inf_{w \in \mathcal{W}} y_i \langle w, \Phi(x_i) \rangle
> \rho_{\mathrm{upper}}$, then $\alpha_i^* = 0$. -/
theorem alpha_eq_zero_of_sInf_gt_rhoUpper {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    {W : Set H} {ρUpper : ℝ} {i : ι}
    (hw : wStar ∈ W) (hρ : ρStar ≤ ρUpper)
    (hbdd : BddBelow {v : ℝ | ∃ w ∈ W, v = y i * ⟪w, Φ (x i)⟫_ℝ})
    (hgt : ρUpper < sInf {v : ℝ | ∃ w ∈ W, v = y i * ⟪w, Φ (x i)⟫_ℝ}) :
    αStar i = 0 :=
  alpha_eq_zero_of_forall_mem_gt_rhoUpper h hw hρ fun w hw' ↦
    lt_of_lt_of_le hgt (csInf_le hbdd ⟨w, hw', rfl⟩)

/-- Basic safe screening rule (`sSup` form, Eq. `(11)`): if $w^* \in \mathcal{W}$,
$\rho_{\mathrm{lower}} \le \rho^*$, and $\sup_{w \in \mathcal{W}} y_i \langle w, \Phi(x_i) \rangle
< \rho_{\mathrm{lower}}$, then $\alpha_i^* = 1/l$. -/
theorem alpha_eq_inv_card_of_sSup_lt_rhoLower {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    {W : Set H} {ρLower : ℝ} {i : ι}
    (hw : wStar ∈ W) (hρ : ρLower ≤ ρStar)
    (hbdd : BddAbove {v : ℝ | ∃ w ∈ W, v = y i * ⟪w, Φ (x i)⟫_ℝ})
    (hlt : sSup {v : ℝ | ∃ w ∈ W, v = y i * ⟪w, Φ (x i)⟫_ℝ} < ρLower) :
    αStar i = 1 / (Fintype.card ι : ℝ) :=
  alpha_eq_inv_card_of_forall_mem_lt_rhoLower h hw hρ fun w hw' ↦
    lt_of_le_of_lt (le_csSup hbdd ⟨w, hw', rfl⟩) hlt

end BasicScreeningRule

section VariationalInequality

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- Lemma 1 (Variational Inequality, Güler 2010, Eq. `(12)`): if $\alpha^*$ is a
local minimizer of a differentiable function $F$ on a convex set $\mathcal{A} \subseteq
\mathbb{R}^l$ with gradient $g = \nabla F(\alpha^*)$, then $\langle g, \alpha - \alpha^* \rangle
\ge 0$ for every $\alpha \in \mathcal{A}$. -/
theorem variational_inequality_of_isLocalMinOn
    {F : EuclideanSpace ℝ ι → ℝ} {A : Set (EuclideanSpace ℝ ι)} {αStar g α : EuclideanSpace ℝ ι}
    (hA : Convex ℝ A) (hαStar : αStar ∈ A) (hmin : IsLocalMinOn F A αStar)
    (hgrad : HasGradientAt F g αStar) (hα : α ∈ A) :
    0 ≤ ⟪g, α - αStar⟫_ℝ :=
  VariationalAnalysis.inner_grad_nonneg_of_isLocalMinOn_feasibleDirCone
    hαStar hA hmin hgrad (α - αStar) (VariationalAnalysis.sub_mem_feasibleDirCone hα)

/-- Exact Fréchet gradient $\nabla F(\alpha) = Q \alpha$ of the $\nu$-SVM dual quadratic
objective $F(\alpha) = \frac{1}{2} \alpha^\top Q \alpha$ on `EuclideanSpace ℝ ι`. -/
theorem hasGradientAt_nuSVMDualObj (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (uStar : EuclideanSpace ℝ ι) :
    HasGradientAt (fun u : EuclideanSpace ℝ ι ↦ nuSVMDualObj Φ x y u.ofLp)
      (WithLp.toLp 2 ((nuSVMGramMatrix Φ x y) *ᵥ uStar.ofLp)) uStar := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro c hc
  let B : ℝ := ∑ i : ι, ‖signedFeature Φ x y i‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  let δ : ℝ := (2 * c) / (B ^ 2 + 1)
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι) hδ] with h hh
  have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hrem :
      nuSVMDualObj Φ x y (uStar + h).ofLp - nuSVMDualObj Φ x y uStar.ofLp -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
          (WithLp.toLp 2 ((nuSVMGramMatrix Φ x y) *ᵥ uStar.ofLp))) h =
        (1 / 2 : ℝ) * ‖nuSVMPrimalWeight Φ x y h.ofLp‖ ^ 2 := by
    rw [InnerProductSpace.toDual_apply_apply, nuSVMDualObj_eq_half_norm_sq,
      nuSVMDualObj_eq_half_norm_sq]
    have hadd :
        nuSVMPrimalWeight Φ x y (uStar + h).ofLp =
          nuSVMPrimalWeight Φ x y uStar.ofLp + nuSVMPrimalWeight Φ x y h.ofLp :=
      nuSVMPrimalWeight_add Φ x y uStar.ofLp h.ofLp
    have hgrad_inner :
        ⟪WithLp.toLp 2 ((nuSVMGramMatrix Φ x y) *ᵥ uStar.ofLp), h⟫_ℝ =
          ⟪nuSVMPrimalWeight Φ x y uStar.ofLp, nuSVMPrimalWeight Φ x y h.ofLp⟫_ℝ := by
      rw [PiLp.inner_apply, real_inner_comm, ← dotProduct_nuSVMGramMatrix_mulVec]
      simp [dotProduct, mul_comm]
    rw [hadd, hgrad_inner, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (nuSVMPrimalWeight Φ x y h.ofLp) (nuSVMPrimalWeight Φ x y uStar.ofLp)]
    ring
  have hw_bound : ‖nuSVMPrimalWeight Φ x y h.ofLp‖ ≤ B * ‖h‖ := by
    calc ‖nuSVMPrimalWeight Φ x y h.ofLp‖
        ≤ ∑ i : ι, ‖h.ofLp i • signedFeature Φ x y i‖ := norm_sum_le _ _
      _ = ∑ i : ι, |h.ofLp i| * ‖signedFeature Φ x y i‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : ι, ‖h‖ * ‖signedFeature Φ x y i‖ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (PiLp.norm_apply_le h i) (norm_nonneg _)
      _ = B * ‖h‖ := by rw [← Finset.mul_sum, mul_comm]
  have hsq_bound : ‖nuSVMPrimalWeight Φ x y h.ofLp‖ ^ 2 ≤ B ^ 2 * ‖h‖ ^ 2 := by
    calc ‖nuSVMPrimalWeight Φ x y h.ofLp‖ ^ 2
        ≤ (B * ‖h‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw_bound 2
      _ = B ^ 2 * ‖h‖ ^ 2 := by ring
  rw [hrem, Real.norm_of_nonneg (by positivity)]
  have hB_le : (1 / 2 : ℝ) * B ^ 2 * ‖h‖ ≤ c := by
    have h1 : (1 / 2 : ℝ) * B ^ 2 * ‖h‖ ≤ (1 / 2 : ℝ) * (B ^ 2 + 1) * δ := by
      have : B ^ 2 * ‖h‖ ≤ (B ^ 2 + 1) * δ := by nlinarith [norm_nonneg h]
      linarith
    have h2 : (1 / 2 : ℝ) * (B ^ 2 + 1) * δ = c := by
      dsimp only [δ]
      field_simp
    linarith
  calc (1 / 2 : ℝ) * ‖nuSVMPrimalWeight Φ x y h.ofLp‖ ^ 2
      ≤ (1 / 2 : ℝ) * (B ^ 2 * ‖h‖ ^ 2) := by linarith
    _ = ((1 / 2 : ℝ) * B ^ 2 * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hB_le (norm_nonneg h)

/-- Variational inequality `(12)` specialized to the $\nu$-SVM dual problem `(4)`: if $\alpha^*$
minimizes $F(\alpha) = \frac{1}{2}\alpha^\top Q \alpha$ over $\mathcal{A}_\nu$ and $\alpha \in
\mathcal{A}_\nu$, then $(\alpha - \alpha^*)^\top (Q \alpha^*) \ge 0$. -/
theorem nuSVMDual_variational_inequality {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {αStar α : ι → ℝ}
    (hopt : IsNuSVMDualOpt Φ x y ν αStar) (hfeas : IsNuSVMDualFeasible ν α) :
    0 ≤ (α - αStar) ⬝ᵥ ((nuSVMGramMatrix Φ x y) *ᵥ αStar) := by
  let A : Set (EuclideanSpace ℝ ι) := {u | u.ofLp ∈ nuSVMDualFeasibleSet ι ν}
  have hA : Convex ℝ A := by
    intro u hu v hv a b ha hb hab
    exact convex_nuSVMDualFeasibleSet ι ν hu hv ha hb hab
  let uStar : EuclideanSpace ℝ ι := WithLp.toLp 2 αStar
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 α
  have huStar : uStar ∈ A := hopt.1
  have hu : u ∈ A := hfeas
  have hmin : IsLocalMinOn (fun v : EuclideanSpace ℝ ι ↦ nuSVMDualObj Φ x y v.ofLp) A uStar :=
    eventually_nhdsWithin_iff.2
      (Filter.Eventually.of_forall fun v hv ↦ by simpa [uStar] using hopt.2 v.ofLp hv)
  have hvi := variational_inequality_of_isLocalMinOn hA huStar hmin
    (hasGradientAt_nuSVMDualObj Φ x y uStar) hu
  have hinner :
      ⟪WithLp.toLp 2 ((nuSVMGramMatrix Φ x y) *ᵥ uStar.ofLp), u - uStar⟫_ℝ =
        (α - αStar) ⬝ᵥ ((nuSVMGramMatrix Φ x y) *ᵥ αStar) := by
    rw [PiLp.inner_apply]
    simp only [dotProduct, WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial,
      u, uStar]
  rwa [hinner] at hvi

end VariationalInequality

section SphericalFeasibleRegion

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Feasible shift set $\Delta = \{\delta \mid \alpha^0 + \delta \in \mathcal{A}_{\nu_1}\}$
from Theorem 1 (Eq. `(15)`). -/
@[expose] def nuSVMDeltaSet [Fintype ι] (α₀ : ι → ℝ) (ν₁ : ℝ) : Set (ι → ℝ) :=
  {δ : ι → ℝ | IsNuSVMDualFeasible ν₁ (α₀ + δ)}

lemma nuSVMDeltaSet_def [Fintype ι] (α₀ : ι → ℝ) (ν₁ : ℝ) :
    nuSVMDeltaSet α₀ ν₁ = {δ : ι → ℝ | IsNuSVMDualFeasible ν₁ (α₀ + δ)} := by rfl

@[simp] lemma mem_nuSVMDeltaSet_iff [Fintype ι] {α₀ : ι → ℝ} {ν₁ : ℝ} {δ : ι → ℝ} :
    δ ∈ nuSVMDeltaSet α₀ ν₁ ↔ IsNuSVMDualFeasible ν₁ (α₀ + δ) := by rfl

/-- Center $c = w_0 + \frac{1}{2} Z^\top \delta$ of the spherical feasible weight region
$\mathcal{W}$ in Theorem 1 (Eq. `(13)`). -/
noncomputable def srboCenter [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (w₀ : H) (δ : ι → ℝ) : H :=
  w₀ + (1 / 2 : ℝ) • nuSVMPrimalWeight Φ x y δ

lemma srboCenter_def [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (w₀ : H) (δ : ι → ℝ) :
    srboCenter Φ x y w₀ δ = w₀ + (1 / 2 : ℝ) • nuSVMPrimalWeight Φ x y δ := by rfl

/-- Squared radius $r = \|c\|^2 - \|w_0\|^2$ of the spherical feasible weight region $\mathcal{W}$
in Theorem 1. -/
noncomputable def srboRadiusSq (c w₀ : H) : ℝ :=
  ‖c‖ ^ 2 - ‖w₀‖ ^ 2

omit [InnerProductSpace ℝ H] in
lemma srboRadiusSq_def (c w₀ : H) :
    srboRadiusSq c w₀ = ‖c‖ ^ 2 - ‖w₀‖ ^ 2 := by rfl

/-- Spherical feasible weight region $\mathcal{W} = \{w \in H \mid \|w - c\|^2 \le r\}$. -/
@[expose] def srboWeightRegion (c : H) (r : ℝ) : Set H :=
  {w : H | ‖w - c‖ ^ 2 ≤ r}

omit [InnerProductSpace ℝ H] in
lemma srboWeightRegion_def (c : H) (r : ℝ) :
    srboWeightRegion c r = {w : H | ‖w - c‖ ^ 2 ≤ r} := by rfl

omit [InnerProductSpace ℝ H] in
@[simp] lemma mem_srboWeightRegion_iff {c w : H} {r : ℝ} :
    w ∈ srboWeightRegion c r ↔ ‖w - c‖ ^ 2 ≤ r := by rfl

/-- Theorem 1 (Spherical Feasible Region $\mathcal{W}$, Eqs. `(13)`–`(15)`):
given $\nu_0 \le \nu_1$, dual optimal solutions $\alpha^0$ at $\nu_0$ and $\alpha^1$ at $\nu_1$,
primal weights $w_0 = Z^\top \alpha^0$ and $w_1 = Z^\top \alpha^1$, and any shift
$\delta \in \Delta$, the weight vector $w_1$ lies in the ball $\mathcal{W} = \{w \mid \|w - c\|^2
\le r\}$ centered at $c = w_0 + \frac{1}{2} Z^\top \delta$ with squared radius
$r = \|c\|^2 - \|w_0\|^2 \ge 0$. -/
theorem mem_srboWeightRegion_of_isNuSVMDualOpt [Fintype ι]
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν₀ ν₁ : ℝ}
    {α₀ α₁ : ι → ℝ} {w₀ w₁ : H} {δ : ι → ℝ}
    (hν : ν₀ ≤ ν₁)
    (hopt₀ : IsNuSVMDualOpt Φ x y ν₀ α₀)
    (hopt₁ : IsNuSVMDualOpt Φ x y ν₁ α₁)
    (hw₀ : w₀ = nuSVMPrimalWeight Φ x y α₀)
    (hw₁ : w₁ = nuSVMPrimalWeight Φ x y α₁)
    (hδ : δ ∈ nuSVMDeltaSet α₀ ν₁) :
    w₁ ∈ srboWeightRegion (srboCenter Φ x y w₀ δ) (srboRadiusSq (srboCenter Φ x y w₀ δ) w₀) ∧
      0 ≤ srboRadiusSq (srboCenter Φ x y w₀ δ) w₀ := by
  have hvi₁ := nuSVMDual_variational_inequality hopt₁ hδ
  have hvi₀ := nuSVMDual_variational_inequality hopt₀ (nuSVMDualFeasibleSet_anti hν hopt₁.1)
  set wδ : H := nuSVMPrimalWeight Φ x y δ
  have hinner₁ : ⟪w₀ + wδ - w₁, w₁⟫_ℝ ≥ 0 := by
    have hdot := dotProduct_nuSVMGramMatrix_mulVec Φ x y (α₀ + δ - α₁) α₁
    rw [nuSVMPrimalWeight_sub, nuSVMPrimalWeight_add, ← hw₀, ← hw₁] at hdot
    linarith
  have hinner₀ : ⟪w₁ - w₀, w₀⟫_ℝ ≥ 0 := by
    have hdot := dotProduct_nuSVMGramMatrix_mulVec Φ x y (α₁ - α₀) α₀
    rw [nuSVMPrimalWeight_sub, ← hw₀, ← hw₁] at hdot
    linarith
  have h1 : ‖w₁‖ ^ 2 ≤ ⟪w₀, w₁⟫_ℝ + ⟪wδ, w₁⟫_ℝ := by
    rw [inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq] at hinner₁
    linarith
  have h0 : ‖w₀‖ ^ 2 ≤ ⟪w₀, w₁⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at hinner₀
    linarith
  set c : H := srboCenter Φ x y w₀ δ
  have hc_eq : c = w₀ + (1 / 2 : ℝ) • wδ := rfl
  have hwc : ‖w₁ - c‖ ^ 2 = ‖w₁‖ ^ 2 - 2 * ⟪w₁, c⟫_ℝ + ‖c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm c w₁]
    ring
  have hinner_c : ⟪w₁, c⟫_ℝ = ⟪w₀, w₁⟫_ℝ + (1 / 2 : ℝ) * ⟪wδ, w₁⟫_ℝ := by
    rw [hc_eq, inner_add_right, inner_smul_right, real_inner_comm w₁ w₀, real_inner_comm w₁ wδ]
  have hmem : ‖w₁ - c‖ ^ 2 ≤ ‖c‖ ^ 2 - ‖w₀‖ ^ 2 := by linarith
  exact ⟨hmem, le_trans (sq_nonneg _) hmem⟩

/-- Quadratic form of the squared radius $r(\delta) = \frac{1}{4}\delta^\top Q \delta +
(\alpha^0)^\top Q \delta$ (Eq. `(18)`). -/
theorem srboRadiusSq_eq_quadratic [Fintype ι] (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (α₀ δ : ι → ℝ) :
    srboRadiusSq (srboCenter Φ x y (nuSVMPrimalWeight Φ x y α₀) δ)
      (nuSVMPrimalWeight Φ x y α₀) =
      (1 / 4 : ℝ) * (δ ⬝ᵥ ((nuSVMGramMatrix Φ x y) *ᵥ δ)) +
        α₀ ⬝ᵥ ((nuSVMGramMatrix Φ x y) *ᵥ δ) := by
  simp only [srboRadiusSq_def, srboCenter_def, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    dotProduct_nuSVMGramMatrix_mulVec]
  rw [real_inner_comm (nuSVMPrimalWeight Φ x y δ) (nuSVMPrimalWeight Φ x y α₀)]
  ring

/-- Convexity of the shift feasible set $\Delta = \{\delta \mid \alpha^0 + \delta \in
\mathcal{A}_{\nu_1}\}$. -/
theorem convex_nuSVMDeltaSet [Fintype ι] (α₀ : ι → ℝ) (ν₁ : ℝ) :
    Convex ℝ (nuSVMDeltaSet α₀ ν₁) := by
  intro δ₁ hδ₁ δ₂ hδ₂ a b ha hb hab
  rw [mem_nuSVMDeltaSet_iff] at hδ₁ hδ₂ ⊢
  have heq : α₀ + (a • δ₁ + b • δ₂) = a • (α₀ + δ₁) + b • (α₀ + δ₂) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc α₀ i + (a * δ₁ i + b * δ₂ i)
        = (a + b) * α₀ i + (a * δ₁ i + b * δ₂ i) := by rw [hab, one_mul]
      _ = a * (α₀ i + δ₁ i) + b * (α₀ i + δ₂ i) := by ring
  rw [heq]
  exact convex_nuSVMDualFeasibleSet ι ν₁ hδ₁ hδ₂ ha hb hab

/-- Existence of an optimal shift $\delta^* \in \arg\min_{\delta \in \Delta} r(\delta)$
for the inner QPP `(18)` whenever $\Delta$ is nonempty. -/
theorem exists_isMinOn_srboRadiusSq [Fintype ι]
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) (α₀ : ι → ℝ) (ν₁ : ℝ)
    (hne : (nuSVMDeltaSet α₀ ν₁).Nonempty) :
    ∃ δStar ∈ nuSVMDeltaSet α₀ ν₁,
      IsMinOn (fun δ ↦ srboRadiusSq (srboCenter Φ x y (nuSVMPrimalWeight Φ x y α₀) δ)
        (nuSVMPrimalWeight Φ x y α₀)) (nuSVMDeltaSet α₀ ν₁) δStar := by
  have hcomp : IsCompact (nuSVMDeltaSet α₀ ν₁) := by
    have himg :
        nuSVMDeltaSet α₀ ν₁ = (fun α : ι → ℝ ↦ α - α₀) '' nuSVMDualFeasibleSet ι ν₁ := by
      ext δ
      simp only [mem_nuSVMDeltaSet_iff, Set.mem_image, mem_nuSVMDualFeasibleSet_iff]
      refine ⟨fun h ↦ ⟨α₀ + δ, h, add_sub_cancel_left α₀ δ⟩, ?_⟩
      rintro ⟨α, hα, rfl⟩
      rwa [add_sub_cancel]
    rw [himg]
    exact (isCompact_nuSVMDualFeasibleSet ι ν₁).image (continuous_id.sub continuous_const)
  have hcont :
      Continuous (fun δ : ι → ℝ ↦
        srboRadiusSq (srboCenter Φ x y (nuSVMPrimalWeight Φ x y α₀) δ)
          (nuSVMPrimalWeight Φ x y α₀)) := by
    have hw_cont : Continuous (fun δ : ι → ℝ ↦ nuSVMPrimalWeight Φ x y δ) := by
      simp only [nuSVMPrimalWeight_def]
      fun_prop
    have hc_cont : Continuous (fun δ : ι → ℝ ↦
        srboCenter Φ x y (nuSVMPrimalWeight Φ x y α₀) δ) :=
      continuous_const.add (continuous_const.smul hw_cont)
    exact (hc_cont.norm.pow 2).sub continuous_const
  exact hcomp.exists_isMinOn hne hcont.continuousOn

end SphericalFeasibleRegion

section SphericalInnerBounds

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Corollary 1 (Eqs. `(16)`–`(17)`): for any $w \in \mathcal{W} =
\{w \mid \|w - c\|^2 \le r\}$, the signed margin $y_i \langle w, \Phi(x_i) \rangle =
\langle Z_i, w \rangle$ satisfies
$$Z_i c - \|Z_i\| |r|^{1/2} \le y_i \langle w, \Phi(x_i) \rangle \le Z_i c + \|Z_i\| |r|^{1/2}.$$ -/
theorem signedFeature_inner_bounds_of_mem_srboWeightRegion
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {c w : H} {r : ℝ} {i : ι}
    (hw : w ∈ srboWeightRegion c r) :
    ⟪signedFeature Φ x y i, c⟫_ℝ - ‖signedFeature Φ x y i‖ * Real.sqrt |r| ≤
      y i * ⟪w, Φ (x i)⟫_ℝ ∧
    y i * ⟪w, Φ (x i)⟫_ℝ ≤
      ⟪signedFeature Φ x y i, c⟫_ℝ + ‖signedFeature Φ x y i‖ * Real.sqrt |r| := by
  have hzw : y i * ⟪w, Φ (x i)⟫_ℝ = ⟪signedFeature Φ x y i, w⟫_ℝ := by
    rw [signedFeature_def, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  have hdiff :
      ⟪signedFeature Φ x y i, w⟫_ℝ - ⟪signedFeature Φ x y i, c⟫_ℝ =
        ⟪signedFeature Φ x y i, w - c⟫_ℝ := by
    rw [inner_sub_right]
  have hcs : |⟪signedFeature Φ x y i, w - c⟫_ℝ| ≤ ‖signedFeature Φ x y i‖ * ‖w - c‖ :=
    abs_real_inner_le_norm _ _
  have hnorm_wc : ‖w - c‖ ≤ Real.sqrt |r| := by
    rw [← Real.sqrt_sq (norm_nonneg (w - c))]
    exact Real.sqrt_le_sqrt (le_trans hw (le_abs_self r))
  have habs :
      |y i * ⟪w, Φ (x i)⟫_ℝ - ⟪signedFeature Φ x y i, c⟫_ℝ| ≤
        ‖signedFeature Φ x y i‖ * Real.sqrt |r| := by
    rw [hzw, hdiff]
    exact le_trans hcs (mul_le_mul_of_nonneg_left hnorm_wc (norm_nonneg _))
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/-- Lower-bound readiness (`BddBelow`) for $\{y_i \langle w, \Phi(x_i) \rangle \mid
w \in \mathcal{W}\}$. -/
theorem bddBelow_signedFeature_inner_srboWeightRegion
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) (c : H) (r : ℝ) (i : ι) :
    BddBelow {v : ℝ | ∃ w ∈ srboWeightRegion c r, v = y i * ⟪w, Φ (x i)⟫_ℝ} :=
  ⟨⟪signedFeature Φ x y i, c⟫_ℝ - ‖signedFeature Φ x y i‖ * Real.sqrt |r|, by
    rintro _ ⟨w, hw, rfl⟩
    exact (signedFeature_inner_bounds_of_mem_srboWeightRegion hw).1⟩

/-- Upper-bound readiness (`BddAbove`) for $\{y_i \langle w, \Phi(x_i) \rangle \mid
w \in \mathcal{W}\}$. -/
theorem bddAbove_signedFeature_inner_srboWeightRegion
    (Φ : X → H) (x : ι → X) (y : ι → ℝ) (c : H) (r : ℝ) (i : ι) :
    BddAbove {v : ℝ | ∃ w ∈ srboWeightRegion c r, v = y i * ⟪w, Φ (x i)⟫_ℝ} :=
  ⟨⟪signedFeature Φ x y i, c⟫_ℝ + ‖signedFeature Φ x y i‖ * Real.sqrt |r|, by
    rintro _ ⟨w, hw, rfl⟩
    exact (signedFeature_inner_bounds_of_mem_srboWeightRegion hw).2⟩

/-- Corollary 1 (Eq. `(16)`): infimum lower bound over a nonempty spherical
region $\mathcal{W}$. -/
theorem signedFeature_inner_le_sInf_srboWeightRegion
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {c : H} {r : ℝ} {i : ι}
    (hne : (srboWeightRegion c r).Nonempty) :
    ⟪signedFeature Φ x y i, c⟫_ℝ - ‖signedFeature Φ x y i‖ * Real.sqrt |r| ≤
      sInf {v : ℝ | ∃ w ∈ srboWeightRegion c r, v = y i * ⟪w, Φ (x i)⟫_ℝ} := by
  have hS_ne : {v : ℝ | ∃ w ∈ srboWeightRegion c r, v = y i * ⟪w, Φ (x i)⟫_ℝ}.Nonempty :=
    let ⟨w, hw⟩ := hne; ⟨_, w, hw, rfl⟩
  refine le_csInf hS_ne ?_
  rintro _ ⟨w, hw, rfl⟩
  exact (signedFeature_inner_bounds_of_mem_srboWeightRegion hw).1

/-- Corollary 1 (Eq. `(17)`): supremum upper bound over a nonempty spherical
region $\mathcal{W}$. -/
theorem sSup_srboWeightRegion_le_signedFeature_inner
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {c : H} {r : ℝ} {i : ι}
    (hne : (srboWeightRegion c r).Nonempty) :
    sSup {v : ℝ | ∃ w ∈ srboWeightRegion c r, v = y i * ⟪w, Φ (x i)⟫_ℝ} ≤
      ⟪signedFeature Φ x y i, c⟫_ℝ + ‖signedFeature Φ x y i‖ * Real.sqrt |r| := by
  have hS_ne : {v : ℝ | ∃ w ∈ srboWeightRegion c r, v = y i * ⟪w, Φ (x i)⟫_ℝ}.Nonempty :=
    let ⟨w, hw⟩ := hne; ⟨_, w, hw, rfl⟩
  refine csSup_le hS_ne ?_
  rintro _ ⟨w, hw, rfl⟩
  exact (signedFeature_inner_bounds_of_mem_srboWeightRegion hw).2

end SphericalInnerBounds

section RhoOrderStatisticBounds

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- Descending order predicate on signed functional margins $d(i') = y_{i'} \langle w^*,
\Phi(x_{i'}) \rangle$ indexed by `Fin (Fintype.card ι)`. -/
def IsDescendingMarginOrder (Φ : X → H) (x : ι → X) (y : ι → ℝ) (wStar : H)
    (σ : Fin (Fintype.card ι) ≃ ι) : Prop :=
  ∀ ⦃k₁ k₂ : Fin (Fintype.card ι)⦄, k₁ ≤ k₂ →
    y (σ k₂) * ⟪wStar, Φ (x (σ k₂))⟫_ℝ ≤ y (σ k₁) * ⟪wStar, Φ (x (σ k₁))⟫_ℝ

lemma isDescendingMarginOrder_def (Φ : X → H) (x : ι → X) (y : ι → ℝ) (wStar : H)
    (σ : Fin (Fintype.card ι) ≃ ι) :
    IsDescendingMarginOrder Φ x y wStar σ =
      (∀ ⦃k₁ k₂ : Fin (Fintype.card ι)⦄, k₁ ≤ k₂ →
        y (σ k₂) * ⟪wStar, Φ (x (σ k₂))⟫_ℝ ≤ y (σ k₁) * ⟪wStar, Φ (x (σ k₁))⟫_ℝ) := by rfl

lemma isDescendingMarginOrder_iff {Φ : X → H} {x : ι → X} {y : ι → ℝ} {wStar : H}
    {σ : Fin (Fintype.card ι) ≃ ι} :
    IsDescendingMarginOrder Φ x y wStar σ ↔
      ∀ ⦃k₁ k₂ : Fin (Fintype.card ι)⦄, k₁ ≤ k₂ →
        y (σ k₂) * ⟪wStar, Φ (x (σ k₂))⟫_ℝ ≤ y (σ k₁) * ⟪wStar, Φ (x (σ k₁))⟫_ℝ := by rfl

private lemma injOn_comp_clamp_fin {ι : Type*} {l : ℕ} (hl : 0 < l) (σ : Fin l ≃ ι)
    (a m : ℕ) (ham : a + m ≤ l) :
    Set.InjOn (fun r ↦ σ ⟨min (a + r) (l - 1), by omega⟩) (Finset.range m) := by
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
  have hfin := σ.injective heq
  have hval := congrArg Fin.val hfin
  dsimp only at hval
  omega

private lemma card_properlySeparatedSet_add_supportVector_le
    {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar) :
    (properlySeparatedSet Φ x y wStar ρStar).card + (supportVectorIndexSet αStar).card ≤
      Fintype.card ι := by
  classical
  have hR_sub :
      properlySeparatedSet Φ x y wStar ρStar ⊆ Finset.univ \ supportVectorIndexSet αStar := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_supportVectorIndexSet_iff,
      not_not]
    exact alpha_eq_zero_of_mem_properlySeparatedSet h hi
  have h1 := Finset.card_le_card hR_sub
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at h1
  have hS_le : (supportVectorIndexSet αStar).card ≤ Fintype.card ι := Finset.card_le_univ _
  omega

/-- Theorem 2 (upper bound, Eq. `(20)`): with $i^* = l - \nu l$, for the
1-based rank $(k : \mathbb{N}) + 1 = \lfloor i^* \rfloor$, we have $\rho^* \le d(\sigma k)$. -/
theorem rhoStar_le_descending_floor {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    (hν : 0 ≤ ν)
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsDescendingMarginOrder Φ x y wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) + 1 = Int.toNat ⌊(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌋) :
    ρStar ≤ y (σ k) * ⟪wStar, Φ (x (σ k))⟫_ℝ := by
  classical
  have : Nonempty ι := ⟨σ k⟩
  let l : ℕ := Fintype.card ι
  have hk_l : (k : ℕ) + 1 = Int.toNat ⌊(l : ℝ) - ν * (l : ℝ)⌋ := hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.2 Fintype.card_pos
  have hnu := (nu_property hν h).1
  let M := marginErrorSet Φ x y wStar ρStar
  have hM_le : (M.card : ℝ) ≤ ν * (l : ℝ) := (div_le_iff₀ hl_pos).1 hnu
  let m : ℕ := (k : ℕ) + 1
  have hfl_pos : (0 : ℤ) < ⌊(l : ℝ) - ν * (l : ℝ)⌋ := by
    by_contra hle
    push Not at hle
    have h0 : Int.toNat ⌊(l : ℝ) - ν * (l : ℝ)⌋ = 0 := Int.toNat_of_nonpos hle
    omega
  have hm_le_real : (m : ℝ) ≤ (l : ℝ) - ν * (l : ℝ) := by
    have hm_eq : (m : ℤ) = ⌊(l : ℝ) - ν * (l : ℝ)⌋ := by
      have := Int.toNat_of_nonneg hfl_pos.le
      omega
    have h1 : ((m : ℤ) : ℝ) ≤ (⌊(l : ℝ) - ν * (l : ℝ)⌋ : ℝ) := by exact_mod_cast hm_eq.le
    exact le_trans h1 (Int.floor_le _)
  have hM_add : M.card + m ≤ l := by
    have hreal : ((M.card + m : ℕ) : ℝ) ≤ (l : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hreal
  let tailMap : ℕ → ι := fun r ↦ σ ⟨min ((k : ℕ) + r) (l - 1), by omega⟩
  let tailSet : Finset ι := (Finset.range (l - (k : ℕ))).image tailMap
  have htailSet_card : tailSet.card = l - (k : ℕ) := by
    rw [Finset.card_image_of_injOn
        (injOn_comp_clamp_fin Fintype.card_pos σ (k : ℕ) (l - (k : ℕ)) (by omega)),
      Finset.card_range]
  have hnot_sub : ¬ tailSet ⊆ M := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [htailSet_card] at hle
    omega
  obtain ⟨i, hi_tail, hi_notM⟩ := Finset.not_subset.1 hnot_sub
  obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.1 hi_tail
  rw [Finset.mem_range] at hr_mem
  have hkj : k ≤ ⟨min ((k : ℕ) + r) (l - 1), by omega⟩ := by
    change (k : ℕ) ≤ min ((k : ℕ) + r) (l - 1)
    omega
  have hρ_le : ρStar ≤ y (tailMap r) * ⟪wStar, Φ (x (tailMap r))⟫_ℝ := by
    rw [mem_marginErrorSet_iff, not_lt] at hi_notM
    exact hi_notM
  exact le_trans hρ_le (hord hkj)

/-- Theorem 2 (unconditional lower bound at rank $\lfloor i^* \rfloor + 1$):
for $(k : \mathbb{N}) = \lfloor i^* \rfloor$, we have $d(\sigma k) \le \rho^*$. -/
theorem descending_succ_floor_le_rhoStar {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    (hν : 0 ≤ ν)
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsDescendingMarginOrder Φ x y wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) = Int.toNat ⌊(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌋) :
    y (σ k) * ⟪wStar, Φ (x (σ k))⟫_ℝ ≤ ρStar := by
  classical
  have : Nonempty ι := ⟨σ k⟩
  let l : ℕ := Fintype.card ι
  have hk_l : (k : ℕ) = Int.toNat ⌊(l : ℝ) - ν * (l : ℝ)⌋ := hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.2 Fintype.card_pos
  have hnu := (nu_property hν h).2
  let S := supportVectorIndexSet αStar
  let R := properlySeparatedSet Φ x y wStar ρStar
  have hS_ge : ν * (l : ℝ) ≤ (S.card : ℝ) := (le_div_iff₀ hl_pos).1 hnu
  have hi_lt : (l : ℝ) - ν * (l : ℝ) < ((k : ℕ) : ℝ) + 1 := by
    have hfl : (l : ℝ) - ν * (l : ℝ) < (⌊(l : ℝ) - ν * (l : ℝ)⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have htoNat : (⌊(l : ℝ) - ν * (l : ℝ)⌋ : ℝ) ≤ ((k : ℕ) : ℝ) := by
      have : ⌊(l : ℝ) - ν * (l : ℝ)⌋ ≤ ((k : ℕ) : ℤ) := by
        rw [hk_l]
        exact Int.self_le_toNat _
      exact_mod_cast this
    linarith
  have hR_le_sdiff : R.card + S.card ≤ l := card_properlySeparatedSet_add_supportVector_le h
  have hR_lt : R.card < (k : ℕ) + 1 := by
    have hreal : (R.card : ℝ) < ((k : ℕ) + 1 : ℕ) := by
      push_cast
      have hRS : (R.card : ℝ) + (S.card : ℝ) ≤ (l : ℝ) := by exact_mod_cast hR_le_sdiff
      linarith
    exact_mod_cast hreal
  let prefMap : ℕ → ι := fun r ↦ σ ⟨min (0 + r) (l - 1), by omega⟩
  let prefSet : Finset ι := (Finset.range ((k : ℕ) + 1)).image prefMap
  have hprefSet_card : prefSet.card = (k : ℕ) + 1 := by
    rw [Finset.card_image_of_injOn
        (injOn_comp_clamp_fin Fintype.card_pos σ 0 ((k : ℕ) + 1) (by omega)),
      Finset.card_range]
  have hnot_sub : ¬ prefSet ⊆ R := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [hprefSet_card] at hle
    omega
  obtain ⟨i, hi_pref, hi_notR⟩ := Finset.not_subset.1 hnot_sub
  obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.1 hi_pref
  rw [Finset.mem_range] at hr_mem
  have hjk : ⟨min (0 + r) (l - 1), by omega⟩ ≤ k := by
    change min (0 + r) (l - 1) ≤ (k : ℕ)
    omega
  have hle_ρ : y (prefMap r) * ⟪wStar, Φ (x (prefMap r))⟫_ℝ ≤ ρStar := by
    rw [mem_properlySeparatedSet_iff, not_lt] at hi_notR
    exact hi_notR
  exact le_trans (hord hjk) hle_ρ

/-- Theorem 2 (lower bound at rank $\lceil i^* \rceil$, Eq. `(20)`):
when $i^* = l - \nu l$ is non-integral or satisfies the strict $\nu$-property
$\nu l < |\mathcal{S}|$, we have $d(\sigma k) \le \rho^*$ for
$(k : \mathbb{N}) + 1 = \lceil i^* \rceil$. -/
theorem descending_ceil_le_rhoStar {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    (hν : 0 ≤ ν)
    {wStar : H} {ξStar : ι → ℝ} {ρStar : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsDescendingMarginOrder Φ x y wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) + 1 = Int.toNat ⌈(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌉)
    (hstrict : (∀ z : ℤ, (Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ) ≠ z) ∨
      ν * (Fintype.card ι : ℝ) < ((supportVectorIndexSet αStar).card : ℝ)) :
    y (σ k) * ⟪wStar, Φ (x (σ k))⟫_ℝ ≤ ρStar := by
  classical
  have : Nonempty ι := ⟨σ k⟩
  let l : ℕ := Fintype.card ι
  have hk_l : (k : ℕ) + 1 = Int.toNat ⌈(l : ℝ) - ν * (l : ℝ)⌉ := hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.2 Fintype.card_pos
  have hnu := (nu_property hν h).2
  let S := supportVectorIndexSet αStar
  let R := properlySeparatedSet Φ x y wStar ρStar
  have hS_ge : ν * (l : ℝ) ≤ (S.card : ℝ) := (le_div_iff₀ hl_pos).1 hnu
  let c : ℕ := (k : ℕ) + 1
  have hc_pos : (0 : ℤ) < ⌈(l : ℝ) - ν * (l : ℝ)⌉ := by
    by_contra hle
    push Not at hle
    have h0 : Int.toNat ⌈(l : ℝ) - ν * (l : ℝ)⌉ = 0 := Int.toNat_of_nonpos hle
    omega
  have hc_eq : (c : ℤ) = ⌈(l : ℝ) - ν * (l : ℝ)⌉ := by
    have := Int.toNat_of_nonneg hc_pos.le
    omega
  have hi_le_c : (l : ℝ) - ν * (l : ℝ) ≤ (c : ℝ) := by
    have h1 : ((⌈(l : ℝ) - ν * (l : ℝ)⌉ : ℤ) : ℝ) = (c : ℝ) := by exact_mod_cast hc_eq.symm
    rw [← h1]
    exact Int.le_ceil _
  have hR_le_sdiff : R.card + S.card ≤ l := card_properlySeparatedSet_add_supportVector_le h
  have hR_lt : R.card < c := by
    have hreal : (R.card : ℝ) < (c : ℝ) := by
      have hRS : (R.card : ℝ) + (S.card : ℝ) ≤ (l : ℝ) := by exact_mod_cast hR_le_sdiff
      rcases hstrict with hnonint | hS_strict
      · have hne : (l : ℝ) - ν * (l : ℝ) ≠ (c : ℤ) := hnonint (c : ℤ)
        have hlt_c : (l : ℝ) - ν * (l : ℝ) < (c : ℝ) :=
          lt_of_le_of_ne hi_le_c (by exact_mod_cast hne)
        linarith
      · linarith
    exact_mod_cast hreal
  let prefMap : ℕ → ι := fun r ↦ σ ⟨min (0 + r) (l - 1), by omega⟩
  let prefSet : Finset ι := (Finset.range c).image prefMap
  have hprefSet_card : prefSet.card = c := by
    rw [Finset.card_image_of_injOn
        (injOn_comp_clamp_fin Fintype.card_pos σ 0 c (by omega)),
      Finset.card_range]
  have hnot_sub : ¬ prefSet ⊆ R := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [hprefSet_card] at hle
    omega
  obtain ⟨i, hi_pref, hi_notR⟩ := Finset.not_subset.1 hnot_sub
  obtain ⟨r, hr_mem, rfl⟩ := Finset.mem_image.1 hi_pref
  rw [Finset.mem_range] at hr_mem
  have hjk : ⟨min (0 + r) (l - 1), by omega⟩ ≤ k := by
    change min (0 + r) (l - 1) ≤ (k : ℕ)
    omega
  have hle_ρ : y (prefMap r) * ⟪wStar, Φ (x (prefMap r))⟫_ℝ ≤ ρStar := by
    rw [mem_properlySeparatedSet_iff, not_lt] at hi_notR
    exact hi_notR
  exact le_trans (hord hjk) hle_ρ

/-- Integer-boundary counterexample to the unguarded inequality $d(\lceil i^* \rceil) \le \rho^*$
in Theorem 2: on $\iota = \mathrm{Fin}\ 2$, $H = \mathbb{R}$, with
$\Phi(x_0) = 2$, $\Phi(x_1) = 1$, $y = (1, 1)$, and $\nu = 1/2$, we have
$i^* = 2 - (1/2) \cdot 2 = 1 \in \mathbb{Z}$, $\rho^* = 1/2$, and
$d(\lceil i^* \rceil) = d(1) = 1 > 1/2 = \rho^*$. -/
theorem exists_rhoBound_integer_boundary_counterexample :
    ∃ (Φ : ℝ → ℝ) (x : Fin 2 → ℝ) (y : Fin 2 → ℝ) (ν : ℝ)
      (wStar : ℝ) (ξStar : Fin 2 → ℝ) (ρStar : ℝ) (αStar βStar : Fin 2 → ℝ) (γStar : ℝ)
      (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2) (k : Fin (Fintype.card (Fin 2))),
      0 ≤ ν ∧
      IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar ∧
      IsDescendingMarginOrder Φ x y wStar σ ∧
      (k : ℕ) + 1 = Int.toNat ⌈(Fintype.card (Fin 2) : ℝ) - ν * (Fintype.card (Fin 2) : ℝ)⌉ ∧
      ρStar < y (σ k) * ⟪wStar, Φ (x (σ k))⟫_ℝ := by
  let σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Equiv.refl (Fin (Fintype.card (Fin 2)))
  have hσ0 : σ ⟨0, by decide⟩ = 0 := rfl
  have hσ1 : σ ⟨1, by decide⟩ = 1 := rfl
  refine ⟨id, ![2, 1], ![1, 1], 1 / 2, 1 / 2, ![0, 0], 1 / 2, ![0, 1 / 2], ![1 / 2, 0], 0,
    σ, 0, by norm_num, ?_, ?_, ?_, ?_⟩
  · refine
      { stationarity_w := by
          simp [nuSVMPrimalWeight_def, signedFeature_def, Fin.sum_univ_two]
        stationarity_ρ := by simp [Fin.sum_univ_two]
        stationarity_ξ := fun i ↦ by fin_cases i <;> simp
        primal_feas := ⟨fun i ↦ by fin_cases i <;> norm_num, by positivity,
          fun i ↦ by fin_cases i <;> norm_num⟩
        alpha_nonneg := fun i ↦ by fin_cases i <;> norm_num
        beta_nonneg := fun i ↦ by fin_cases i <;> norm_num
        gamma_nonneg := le_rfl
        comp_ρ := by norm_num
        comp_margin := fun i ↦ by fin_cases i <;> simp
        comp_ξ := fun i ↦ by fin_cases i <;> simp }
  · intro k₁ k₂ hle
    fin_cases k₁ <;> fin_cases k₂
    · exact le_rfl
    · dsimp only; rw [hσ0, hσ1]; norm_num
    · exact absurd hle (by decide)
    · exact le_rfl
  · norm_num
  · rw [show (0 : Fin (Fintype.card (Fin 2))) = ⟨0, by decide⟩ from rfl, hσ0]; simp; norm_num

end RhoOrderStatisticBounds

section ComputableRhoBounds

variable {X H ι : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Computable upper bound $\rho_{\mathrm{upper}} = Z_{j_{\mathrm{up}}} c + |r|^{1/2}
\|Z_{j_{\mathrm{up}}}\|$ on $\rho^*$ (Corollary 2, Eq. `(21)`). -/
noncomputable def srboRhoUpper (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (c : H) (r : ℝ) (jUp : ι) : ℝ :=
  ⟪signedFeature Φ x y jUp, c⟫_ℝ + Real.sqrt |r| * ‖signedFeature Φ x y jUp‖

lemma srboRhoUpper_def (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (c : H) (r : ℝ) (jUp : ι) :
    srboRhoUpper Φ x y c r jUp =
      ⟪signedFeature Φ x y jUp, c⟫_ℝ + Real.sqrt |r| * ‖signedFeature Φ x y jUp‖ := by rfl

/-- Computable lower bound $\rho_{\mathrm{lower}} = Z_{j_{\mathrm{low}}} c - |r|^{1/2}
\|Z_{j_{\mathrm{low}}}\|$ on $\rho^*$ (Corollary 2, Eq. `(21)`). -/
noncomputable def srboRhoLower (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (c : H) (r : ℝ) (jLow : ι) : ℝ :=
  ⟪signedFeature Φ x y jLow, c⟫_ℝ - Real.sqrt |r| * ‖signedFeature Φ x y jLow‖

lemma srboRhoLower_def (Φ : X → H) (x : ι → X) (y : ι → ℝ)
    (c : H) (r : ℝ) (jLow : ι) :
    srboRhoLower Φ x y c r jLow =
      ⟪signedFeature Φ x y jLow, c⟫_ℝ - Real.sqrt |r| * ‖signedFeature Φ x y jLow‖ := by rfl

/-- Corollary 2 (upper bound, Eq. `(21)`): if $w^* \in \mathcal{W}(c, r)$
and $(k : \mathbb{N}) + 1 = \lfloor l - \nu l \rfloor$, then
$\rho^* \le \rho_{\mathrm{upper}}(c, r, \sigma k)$. -/
theorem rhoStar_le_srboRhoUpper [Fintype ι] {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    (hν : 0 ≤ ν)
    {wStar c : H} {ξStar : ι → ℝ} {ρStar r : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    (hw : wStar ∈ srboWeightRegion c r)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsDescendingMarginOrder Φ x y wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) + 1 = Int.toNat ⌊(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌋) :
    ρStar ≤ srboRhoUpper Φ x y c r (σ k) := by
  have h1 := rhoStar_le_descending_floor hν h hord hk
  have h2 :=
    (signedFeature_inner_bounds_of_mem_srboWeightRegion (Φ := Φ) (x := x) (y := y) (i := σ k) hw).2
  rw [srboRhoUpper_def, mul_comm (Real.sqrt |r|)]
  exact le_trans h1 h2

/-- Corollary 2 (corrected lower bound at rank $\lfloor l - \nu l \rfloor + 1$):
if $w^* \in \mathcal{W}(c, r)$ and $(k : \mathbb{N}) = \lfloor l - \nu l \rfloor$, then
$\rho_{\mathrm{lower}}(c, r, \sigma k) \le \rho^*$. -/
theorem srboRhoLower_le_rhoStar [Fintype ι] {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    (hν : 0 ≤ ν)
    {wStar c : H} {ξStar : ι → ℝ} {ρStar r : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    (hw : wStar ∈ srboWeightRegion c r)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsDescendingMarginOrder Φ x y wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) = Int.toNat ⌊(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌋) :
    srboRhoLower Φ x y c r (σ k) ≤ ρStar := by
  have h1 := descending_succ_floor_le_rhoStar hν h hord hk
  have h2 :=
    (signedFeature_inner_bounds_of_mem_srboWeightRegion (Φ := Φ) (x := x) (y := y) (i := σ k) hw).1
  rw [srboRhoLower_def, mul_comm (Real.sqrt |r|)]
  exact le_trans h2 h1

/-- Corollary 2 / Table 2 (guarded lower bound at rank $\lceil l - \nu l \rceil$):
if $w^* \in \mathcal{W}(c, r)$, $(k : \mathbb{N}) + 1 = \lceil l - \nu l \rceil$, and
either $l - \nu l \notin \mathbb{Z}$ or $\nu l < |\mathcal{S}|$, then
$\rho_{\mathrm{lower}}(c, r, \sigma k) \le \rho^*$. -/
theorem srboRhoLower_le_rhoStar_ceil [Fintype ι] {Φ : X → H} {x : ι → X} {y : ι → ℝ} {ν : ℝ}
    (hν : 0 ≤ ν)
    {wStar c : H} {ξStar : ι → ℝ} {ρStar r : ℝ} {αStar βStar : ι → ℝ} {γStar : ℝ}
    (h : IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar)
    (hw : wStar ∈ srboWeightRegion c r)
    {σ : Fin (Fintype.card ι) ≃ ι}
    (hord : IsDescendingMarginOrder Φ x y wStar σ)
    {k : Fin (Fintype.card ι)}
    (hk : (k : ℕ) + 1 = Int.toNat ⌈(Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ)⌉)
    (hstrict : (∀ z : ℤ, (Fintype.card ι : ℝ) - ν * (Fintype.card ι : ℝ) ≠ z) ∨
      ν * (Fintype.card ι : ℝ) < ((supportVectorIndexSet αStar).card : ℝ)) :
    srboRhoLower Φ x y c r (σ k) ≤ ρStar := by
  have h1 := descending_ceil_le_rhoStar hν h hord hk hstrict
  have h2 :=
    (signedFeature_inner_bounds_of_mem_srboWeightRegion (Φ := Φ) (x := x) (y := y) (i := σ k) hw).1
  rw [srboRhoLower_def, mul_comm (Real.sqrt |r|)]
  exact le_trans h2 h1

/-- Counterexample showing that using index $\lfloor i^* \rfloor$ in $\rho_{\mathrm{lower}}$
(as printed in Eq. `(21)`) violates $\rho_{\mathrm{lower}} \le \rho^*$ even when $r = 0$: on
$\iota = \mathrm{Fin}\ 2$, $H = \mathbb{R}$, with $\Phi(x_0) = 2$, $\Phi(x_1) = 1$, $y = (1, 1)$,
$\nu_0 = \nu_1 = 1/2$, and $\delta = 0$, we have $r = 0$, $\rho^* = 1/2$, and
$\rho_{\mathrm{lower}}(c, r, \sigma(\lfloor i^* \rfloor)) = 1 > 1/2 = \rho^*$. -/
theorem exists_rhoUL_floor_lower_counterexample :
    ∃ (Φ : ℝ → ℝ) (x : Fin 2 → ℝ) (y : Fin 2 → ℝ) (ν : ℝ)
      (wStar : ℝ) (ξStar : Fin 2 → ℝ) (ρStar : ℝ) (αStar βStar : Fin 2 → ℝ) (γStar : ℝ)
      (δ : Fin 2 → ℝ) (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2)
      (k : Fin (Fintype.card (Fin 2))),
      0 ≤ ν ∧
      IsNuSVMKKT Φ x y ν wStar ξStar ρStar αStar βStar γStar ∧
      δ ∈ nuSVMDeltaSet αStar ν ∧
      let c := srboCenter Φ x y wStar δ
      let r := srboRadiusSq c wStar
      r = 0 ∧
      wStar ∈ srboWeightRegion c r ∧
      IsDescendingMarginOrder Φ x y wStar σ ∧
      (k : ℕ) + 1 = Int.toNat ⌊(Fintype.card (Fin 2) : ℝ) - ν * (Fintype.card (Fin 2) : ℝ)⌋ ∧
      ρStar < srboRhoLower Φ x y c r (σ k) := by
  let σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Equiv.refl (Fin (Fintype.card (Fin 2)))
  have hσ0 : σ ⟨0, by decide⟩ = 0 := rfl
  have hσ1 : σ ⟨1, by decide⟩ = 1 := rfl
  refine ⟨id, ![2, 1], ![1, 1], 1 / 2, 1 / 2, ![0, 0], 1 / 2, ![0, 1 / 2], ![1 / 2, 0], 0,
    ![0, 0], σ, 0, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine
      { stationarity_w := by
          simp [nuSVMPrimalWeight_def, signedFeature_def, Fin.sum_univ_two]
        stationarity_ρ := by simp [Fin.sum_univ_two]
        stationarity_ξ := fun i ↦ by fin_cases i <;> simp
        primal_feas := ⟨fun i ↦ by fin_cases i <;> norm_num, by positivity,
          fun i ↦ by fin_cases i <;> norm_num⟩
        alpha_nonneg := fun i ↦ by fin_cases i <;> norm_num
        beta_nonneg := fun i ↦ by fin_cases i <;> norm_num
        gamma_nonneg := le_rfl
        comp_ρ := by norm_num
        comp_margin := fun i ↦ by fin_cases i <;> simp
        comp_ξ := fun i ↦ by fin_cases i <;> simp }
  · refine ⟨by simp [Fin.sum_univ_two], fun i ↦ ?_⟩
    fin_cases i <;> norm_num
  · simp [srboRadiusSq_def, srboCenter_def, nuSVMPrimalWeight_def, signedFeature_def,
      Fin.sum_univ_two]
  · simp [srboWeightRegion_def, srboRadiusSq_def, srboCenter_def, nuSVMPrimalWeight_def,
      signedFeature_def, Fin.sum_univ_two]
  · intro k₁ k₂ hle
    fin_cases k₁ <;> fin_cases k₂
    · exact le_rfl
    · dsimp only; rw [hσ0, hσ1]; norm_num
    · exact absurd hle (by decide)
    · exact le_rfl
  · norm_num
  · rw [show (0 : Fin (Fintype.card (Fin 2))) = ⟨0, by decide⟩ from rfl, hσ0]
    simp [srboRhoLower_def, srboRadiusSq_def, srboCenter_def, nuSVMPrimalWeight_def,
      signedFeature_def, Fin.sum_univ_two]
    norm_num

end ComputableRhoBounds

end Papers.arxiv_2403_01769
