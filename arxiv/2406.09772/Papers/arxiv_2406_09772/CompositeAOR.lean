module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.StrongConvexAOR
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.BregmanIteration

import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Composite Convex Optimization via `AOR-HB-composite` (Algorithm 2 & Theorem E.1)

Formalization of `eq:composite`, `eq: AOR-HB-composite flow`, Algorithm 2
(`alg:AOR-HB-composite`), Lemma E.1 (`lem: strong Lya AOR-compostite appendix`), and Theorem E.1
(`thm:convergence rate of AOR-HB-composite`) from Jingrong Wei and Long Chen, *Accelerated
Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
Generalization* (`arXiv:2406.09772`, staged revision `arXiv:2406.09772v2`, Section 2 and
Appendix E), on arbitrary real inner product and Hilbert spaces under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Objective & optimality**: `compositeObjReal`, `compositeObjReal_eq_compositeObj`,
  `isMinOn_add_of_neg_grad_mem_hilbertSubdiff`, `neg_grad_mem_hilbertSubdiff_of_isMinOn_add`,
  `isMinOn_add_iff_neg_grad_mem_hilbertSubdiff`,
  `isMinOn_compositeObjReal_iff_neg_grad_mem_hilbertSubdiff`,
  `existsUnique_isMinOn_composite_of_strongConvexOn`.
- **Flow & Lemma E.1**: `IsCompositeAORHBFlow`, `isCompositeAORHBFlow_iff_exists_subgrad`,
  `compositeLyapunovGrad`, `hasFDerivAt_agdLyapunovBregman`, `compositeFlow_strong_lyapunov`,
  `compositeFlow_exp_decay`.
- **Discrete, prox & Theorem E.1**: `IsCompositeAORHBStep`, `compositeAORHB_correctionIE`,
  `compositeAORHBSeq`, `isCompositeAORHBStep_iff_proximalMap`, `compositeAORHBSeq_isStep`,
  `composite_modified_lyapunov_diff_eq`, `composite_modified_lyapunov_one_step_decay`,
  `composite_modified_lyapunov_decay`, `thm_convergence_rate_of_aorhb_composite_with_step`,
  `thm_convergence_rate_of_aorhb_composite`,
  `thm_convergence_rate_of_aorhb_composite_primal_with_step`,
  `thm_convergence_rate_of_aorhb_composite_prox`,
  `thm_convergence_rate_of_aorhb_composite_prox_primal`,
  `exists_nontrivial_compositeFlow_witness`, `exists_nontrivial_compositeAORHB_witness`.

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772v2`):
- Section 1 & Section 2 (Eqs. (10) and (23), Algorithm 2, lines 211–221 and 527–554):
  `compositeObjReal`, `IsCompositeAORHBFlow`, `IsCompositeAORHBStep`, `compositeAORHBSeq`,
  `isCompositeAORHBStep_iff_proximalMap`.
- Appendix E (Lemma E.1 and Theorem E.1, Eq. (49), lines 1565–1624):
  `compositeFlow_strong_lyapunov`, `compositeFlow_exp_decay`,
  `thm_convergence_rate_of_aorhb_composite`, `thm_convergence_rate_of_aorhb_composite_prox`.

## Formalization notes

- **Section 2, Eq. (23) (line 529)**: the printed inclusion
  `μ y' - [μ(x - y) - ∇ f(x)] ∈ ∂ g(y)` has the opposite sign on the left-hand side; matching
  Appendix E (`y' = x - y - μ⁻¹(∇ f(x) + ξ)`, `ξ ∈ ∂ g(y)` at line 1577) requires
  `-(μ y' - [μ(x - y) - ∇ f(x)]) ∈ ∂ g(y)`.
- **Section 2, line 538**: the printed discretization
  `μ(y_{k+1} - y_k)/α - μ(x_{k+1} - y_{k+1}) + (2 ∇ f(x_{k+1}) - ∇ f(x_k)) ∈ ∂ g(y_{k+1})` also
  has the opposite sign on the left-hand side; equivalence with Algorithm 2 (lines 549–550) and
  Theorem E.1 requires the negated left-hand side.
- **Appendix E, Eq. (49) (line 1618)**: the printed bound writes `D_f(x, x^*)` with `x` missing the
  iterate subscript `k + 1` (`D_f(x_{k+1}, x^*)`), and holds for all `k ≥ 0` (in particular
  `k ≥ 1`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09772

/-! ### Private algebraic, topological, and decay helpers -/

private lemma lowerSemicontinuous_coe {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    (hg : LowerSemicontinuous g) : LowerSemicontinuous (fun z ↦ (g z : EReal)) := by
  intro x y hx; induction y using EReal.rec with
  | bot => simp
  | top => exact absurd hx (not_lt_of_ge le_top)
  | coe r => simpa only [EReal.coe_lt_coe_iff] using hg x r (EReal.coe_lt_coe_iff.mp hx)

private lemma convex_epigraph_coe {E : Type*} [AddCommGroup E] [Module ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ univ g) : Convex ℝ {p : E × ℝ | (g p.1 : EReal) ≤ p.2} := by
  simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using hg.convex_epigraph

private lemma inner_cross_diff_id_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g₁ g₀ v₁ v₀ : E) : ⟪g₁, v₁⟫_ℝ - ⟪g₀, v₀⟫_ℝ =
      ⟪g₁, v₁ - v₀⟫_ℝ + ⟪v₁, g₁ - g₀⟫_ℝ - ⟪v₁ - v₀, g₁ - g₀⟫_ℝ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_comm v₁ g₁, real_inner_comm v₀ g₁,
    real_inner_comm v₀ g₀]; ring

private lemma geom_decay_of_step_comp {u : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ m : ℕ, u (m + 1) - u m ≤ -c * u (m + 1)) (k : ℕ) :
    u k ≤ (1 / (1 + c)) ^ k * u 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < 1 + c := by positivity
    have hstep : u (m + 1) ≤ (1 / (1 + c)) * u m := by
      rw [one_div, le_inv_mul_iff₀ hpos]; linarith [h m]
    rw [pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-! ### Composite objective, Fermat optimality, and Hilbert minimizer existence -/

section CompositeObjDefs

variable {E : Type*}

/-- Real-valued composite objective `F(x) = f x + g x`. -/
def compositeObjReal (f g : E → ℝ) (x : E) : ℝ := f x + g x

/-- Defining formula for `compositeObjReal`. -/
theorem compositeObjReal_def (f g : E → ℝ) (x : E) : compositeObjReal f g x = f x + g x := rfl

/-- When `g = 0`, `compositeObjReal f 0 x = f x`. -/
@[simp, grind =] theorem compositeObjReal_zero_right (f : E → ℝ) (x : E) :
    compositeObjReal f 0 x = f x := by simp [compositeObjReal_def]

/-- When `f = 0`, `compositeObjReal 0 g x = g x`. -/
@[simp, grind =] theorem compositeObjReal_zero_left (g : E → ℝ) (x : E) :
    compositeObjReal 0 g x = g x := by simp [compositeObjReal_def]

/-- Bridge between `compositeObjReal` and `TauCeti.compositeObj`. -/
theorem compositeObjReal_eq_compositeObj (f g : E → ℝ) (x : E) :
    compositeObjReal f g x = TauCeti.compositeObj f (fun z ↦ (g z : EReal)) x :=
  (TauCeti.compositeObj_coe f g x).symm

end CompositeObjDefs

section CompositeFermat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sufficient first-order Fermat optimality condition for `f + g` on any real inner product
space: `-gradf xStar ∈ Optimization.hilbertSubdiff g xStar` implies global minimality. -/
theorem isMinOn_add_of_neg_grad_mem_hilbertSubdiff {f g : E → ℝ} {gradf : E → E} {xStar : E}
    (hf : ConvexOn ℝ univ f) (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar)
    (hsub : -gradf xStar ∈ Optimization.hilbertSubdiff g xStar) :
    IsMinOn (fun x ↦ f x + g x) univ xStar := by
  intro y _
  have hf_le := hf.add_inner_le_of_hasFDerivAt hxStar y
  have hg_le := Optimization.mem_hilbertSubdiff_iff.mp hsub y
  rw [inner_neg_left] at hg_le
  change f xStar + g xStar ≤ f y + g y; linarith

/-- Necessary first-order Fermat optimality condition for `f + g` on any real inner product
space: if `g` is convex, `f` has gradient `gradf xStar` at `xStar`, and `xStar` minimizes `f + g`,
then `-gradf xStar ∈ Optimization.hilbertSubdiff g xStar`. -/
theorem neg_grad_mem_hilbertSubdiff_of_isMinOn_add {f g : E → ℝ} {gradf : E → E} {xStar : E}
    (hg : ConvexOn ℝ univ g) (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar)
    (hmin : IsMinOn (fun x ↦ f x + g x) univ xStar) :
    -gradf xStar ∈ Optimization.hilbertSubdiff g xStar := by
  rw [Optimization.mem_hilbertSubdiff_iff]; intro z; rw [inner_neg_left]
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • (z - xStar))
  have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • (z - xStar)) (z - xStar) 0 :=
    ((hasDerivAt_const (0 : ℝ) xStar).add
      ((hasDerivAt_id (0 : ℝ)).smul_const (z - xStar))).congr_deriv (by simp)
  have hderiv : HasDerivAt φ ⟪gradf xStar, z - xStar⟫_ℝ 0 := by
    convert (show HasFDerivAt f (innerSL ℝ (gradf xStar)) (xStar + (0 : ℝ) • (z - xStar)) from
      by simpa using hxStar).comp_hasDerivAt 0 hline using 1 <;> [rfl; simp [innerSL_apply_apply]]
  have hslope_lim : Tendsto (slope φ 0) (𝓝[>] 0) (𝓝 ⟪gradf xStar, z - xStar⟫_ℝ) :=
    (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hderiv.hasDerivWithinAt
  have hslope_ge : ∀ᶠ t in 𝓝[>] (0 : ℝ), g xStar - g z ≤ slope φ 0 t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : xStar + t • (z - xStar) = (1 - t) • xStar + t • z := by module
    have hmin_t := isMinOn_iff.mp hmin _ (mem_univ (xStar + t • (z - xStar)))
    have hg_conv := hg.2 (mem_univ xStar) (mem_univ z) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, ← hcomb] at hg_conv
    rw [slope_def_field]; simp only [φ, sub_zero, zero_smul, add_zero]
    exact (le_div_iff₀ ht.1).mpr (by linarith)
  linarith [ge_of_tendsto hslope_lim hslope_ge]

/-- First-order Fermat optimality equivalence for convex `f + g` on any real inner product space.
-/
theorem isMinOn_add_iff_neg_grad_mem_hilbertSubdiff {f g : E → ℝ} {gradf : E → E} {xStar : E}
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g)
    (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar) :
    IsMinOn (fun x ↦ f x + g x) univ xStar ↔ -gradf xStar ∈ Optimization.hilbertSubdiff g xStar :=
  ⟨neg_grad_mem_hilbertSubdiff_of_isMinOn_add hg hxStar,
    isMinOn_add_of_neg_grad_mem_hilbertSubdiff hf hxStar⟩

/-- First-order Fermat optimality equivalence for `compositeObjReal f g`. -/
theorem isMinOn_compositeObjReal_iff_neg_grad_mem_hilbertSubdiff {f g : E → ℝ} {gradf : E → E}
    {xStar : E} (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g)
    (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar) :
    IsMinOn (compositeObjReal f g) univ xStar ↔
      -gradf xStar ∈ Optimization.hilbertSubdiff g xStar :=
  isMinOn_add_iff_neg_grad_mem_hilbertSubdiff hf hg hxStar

end CompositeFermat

section CompositeExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence and uniqueness of the composite global minimizer** on an arbitrary real Hilbert
space `H` for `0 < μ`, `μ`-strongly convex differentiable `f`, and convex lower semicontinuous
`g`. -/
theorem existsUnique_isMinOn_composite_of_strongConvexOn {μ : ℝ} (hμ : 0 < μ)
    {f g : H → ℝ} {gradf : H → H} (hf : StrongConvexOn univ μ f)
    (hfg : ∀ z : H, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hg : ConvexOn ℝ univ g) (hlsc : LowerSemicontinuous g) :
    ∃! xStar : H, IsMinOn (compositeObjReal f g) univ xStar ∧
      -gradf xStar ∈ Optimization.hilbertSubdiff g xStar := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hfg z).continuousAt
  obtain ⟨xStar, ⟨_, hmin⟩, huniq⟩ :=
    TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn isClosed_univ (subset_univ _)
      (TauCeti.isProper_coe g) (lowerSemicontinuous_coe hlsc) (convex_epigraph_coe hg) hμ hf
      (hf_cont.lowerSemicontinuous.lowerSemicontinuousOn univ)
  have hdom : {x : H | (g x : EReal) ≠ ⊤} = univ := by ext x; simp [EReal.coe_ne_top]
  have hobj : TauCeti.compositeObj f (fun z ↦ (g z : EReal)) = compositeObjReal f g := by
    ext x; exact (compositeObjReal_eq_compositeObj f g x).symm
  rw [hdom, hobj] at hmin
  refine ⟨xStar, ⟨hmin, neg_grad_mem_hilbertSubdiff_of_isMinOn_add hg (hfg xStar) hmin⟩, ?_⟩
  rintro y ⟨hy_min, _⟩; exact huniq y ⟨EReal.coe_ne_top _, by rwa [hdom, hobj]⟩

end CompositeExistence

/-! ### Continuous `AOR-HB-composite` flow and Lemma E.1 -/

section CompositeFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuous `AOR-HB-composite` differential inclusion on `[0, ∞)`. -/
def IsCompositeAORHBFlow (μ : ℝ) (gradf : E → E) (g : E → ℝ) (x y : ℝ → E) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivAt x (y t - x t) t ∧
    ∃ y' : E, HasDerivAt y y' t ∧
      -(μ • y' - (μ • (x t - y t) - gradf (x t))) ∈ Optimization.hilbertSubdiff g (y t)

/-- Defining condition for `IsCompositeAORHBFlow`. -/
theorem isCompositeAORHBFlow_def (μ : ℝ) (gradf : E → E) (g : E → ℝ) (x y : ℝ → E) :
    IsCompositeAORHBFlow μ gradf g x y =
      (∀ t ≥ (0 : ℝ), HasDerivAt x (y t - x t) t ∧ ∃ y' : E, HasDerivAt y y' t ∧
        -(μ • y' - (μ • (x t - y t) - gradf (x t))) ∈ Optimization.hilbertSubdiff g (y t)) := rfl

/-- Subgradient vector-field equivalence for `IsCompositeAORHBFlow` (`μ ≠ 0`). -/
theorem isCompositeAORHBFlow_iff_exists_subgrad {μ : ℝ} (hμ : μ ≠ 0) (gradf : E → E)
    (g : E → ℝ) (x y : ℝ → E) :
    IsCompositeAORHBFlow μ gradf g x y ↔
      ∀ t ≥ (0 : ℝ), HasDerivAt x (y t - x t) t ∧
        ∃ ξ ∈ Optimization.hilbertSubdiff g (y t),
          HasDerivAt y (x t - y t - μ⁻¹ • (gradf (x t) + ξ)) t := by
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨y', hy', hξ⟩
    refine ⟨-(μ • y' - (μ • (x t - y t) - gradf (x t))), hξ, hy'.congr_deriv ?_⟩
    have hid := congrArg (μ⁻¹ • ·) (show μ • y' = μ • (x t - y t - μ⁻¹ • (gradf (x t) +
        -(μ • y' - (μ • (x t - y t) - gradf (x t))))) by
      rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]; module)
    simpa [smul_smul, inv_mul_cancel₀ hμ] using hid
  · rintro ⟨ξ, hξ, hy'⟩
    refine ⟨x t - y t - μ⁻¹ • (gradf (x t) + ξ), hy', ?_⟩
    rwa [show -(μ • (x t - y t - μ⁻¹ • (gradf (x t) + ξ)) -
        (μ • (x t - y t) - gradf (x t))) = ξ by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ, one_smul]; module]

/-- Gradient `∇ℰ(x, y) = (gradf x - gradf xStar, μ • (y - xStar))` of `agdLyapunovBregman`. -/
def compositeLyapunovGrad (μ : ℝ) (gradf : E → E) (xStar x y : E) : WithLp 2 (E × E) :=
  WithLp.toLp 2 (gradf x - gradf xStar, μ • (y - xStar))

/-- Defining formula for `compositeLyapunovGrad`. -/
theorem compositeLyapunovGrad_def (μ : ℝ) (gradf : E → E) (xStar x y : E) :
    compositeLyapunovGrad μ gradf xStar x y =
      WithLp.toLp 2 (gradf x - gradf xStar, μ • (y - xStar)) := rfl

/-- First component of `compositeLyapunovGrad`. -/
@[simp, grind =] theorem compositeLyapunovGrad_fst (μ : ℝ) (gradf : E → E) (xStar x y : E) :
    (compositeLyapunovGrad μ gradf xStar x y).fst = gradf x - gradf xStar := rfl

/-- Second component of `compositeLyapunovGrad`. -/
@[simp, grind =] theorem compositeLyapunovGrad_snd (μ : ℝ) (gradf : E → E) (xStar x y : E) :
    (compositeLyapunovGrad μ gradf xStar x y).snd = μ • (y - xStar) := rfl

/-- At `(xStar, xStar)`, `compositeLyapunovGrad` vanishes. -/
@[simp, grind =] theorem compositeLyapunovGrad_self (μ : ℝ) (gradf : E → E) (xStar : E) :
    compositeLyapunovGrad μ gradf xStar xStar xStar = 0 := by
  rw [compositeLyapunovGrad_def, sub_self, sub_self, smul_zero]; rfl

/-- Fréchet differentiability of `q ↦ agdLyapunovBregman μ f q.fst q.snd xStar xStar`. -/
theorem hasFDerivAt_agdLyapunovBregman {μ : ℝ} {f : E → ℝ} {gradf : E → E} {xStar : E}
    (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar)
    {p : WithLp 2 (E × E)} (hx : HasFDerivAt f (innerSL ℝ (gradf p.fst)) p.fst) :
    HasFDerivAt (fun q : WithLp 2 (E × E) ↦ agdLyapunovBregman μ f q.fst q.snd xStar xStar)
      (innerSL ℝ (compositeLyapunovGrad μ gradf xStar p.fst p.snd)) p := by
  have heq : (fun q : WithLp 2 (E × E) ↦ agdLyapunovBregman μ f q.fst q.snd xStar xStar) =
      fun q ↦ (f q.fst - f xStar - (innerSL ℝ (gradf xStar) q.fst -
        innerSL ℝ (gradf xStar) xStar)) + (μ / 2) * ‖q.snd - xStar‖ ^ 2 := by
    funext q; rw [agdLyapunovBregman_def, bregmanDivergence_eq_sub_inner hxStar q.fst,
      innerSL_apply_apply, innerSL_apply_apply, inner_sub_right]
  rw [heq]
  have hf_comp := ((hx.comp p (WithLp.fstL 2 ℝ E E).hasFDerivAt).sub_const (f xStar)).sub
    ((((innerSL ℝ (gradf xStar)).comp (WithLp.fstL 2 ℝ E E)).hasFDerivAt).sub_const
      (innerSL ℝ (gradf xStar) xStar))
  have hy_comp : HasFDerivAt (fun q : WithLp 2 (E × E) ↦ (μ / 2) * ‖q.snd - xStar‖ ^ 2)
      (μ • ((innerSL ℝ (p.snd - xStar)).comp (WithLp.sndL 2 ℝ E E))) p :=
    (((hasFDerivAt_half_norm_sq (p.snd - xStar)).comp p
      ((WithLp.sndL 2 ℝ E E).hasFDerivAt.sub_const xStar)).const_mul μ).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp only [Function.comp_def, WithLp.sndL_apply]; ring)
  refine (hf_comp.add hy_comp).congr_fderiv ?_
  ext v; simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, innerSL_apply_apply, smul_eq_mul,
    WithLp.prod_inner_apply, compositeLyapunovGrad_def, inner_sub_left, real_inner_smul_left]; rfl

/-- Strong Lyapunov inequality for the continuous `AOR-HB-composite` flow on any real inner
product space `E`. -/
theorem compositeFlow_strong_lyapunov {μ : ℝ} (hμ : μ ≠ 0) {f g : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) {xStar : E}
    (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar)
    (hsubStar : -gradf xStar ∈ Optimization.hilbertSubdiff g xStar)
    {x : E} (hx : HasFDerivAt f (innerSL ℝ (gradf x)) x)
    {y ξ : E} (hξ : ξ ∈ Optimization.hilbertSubdiff g y) :
    agdLyapunovBregman μ f x y xStar xStar + (μ / 2) * ‖x - y‖ ^ 2 ≤
      -⟪compositeLyapunovGrad μ gradf xStar x y,
        WithLp.toLp 2 (y - x, x - y - μ⁻¹ • (gradf x + ξ))⟫_ℝ := by
  have hsymm := inner_grad_sub_eq_bregmanDivergence_add hx hxStar
  have hsc := half_mul_norm_sub_sq_le_bregmanDivergence hf hx xStar
  have hmono := Optimization.inner_sub_nonneg_of_mem_hilbertSubdiff hsubStar hξ
  rw [sub_neg_eq_add] at hmono
  have hμsq : (μ / 2) * ‖x - xStar‖ ^ 2 =
      (μ / 2) * ‖x - y‖ ^ 2 + μ * ⟪x - y, y - xStar⟫_ℝ + (μ / 2) * ‖y - xStar‖ ^ 2 := by
    have hsq := norm_add_sq_real (x - y) (y - xStar)
    rw [sub_add_sub_cancel] at hsq; rw [hsq]; ring
  have hrhs : -⟪compositeLyapunovGrad μ gradf xStar x y,
      WithLp.toLp 2 (y - x, x - y - μ⁻¹ • (gradf x + ξ))⟫_ℝ =
      ⟪gradf x - gradf xStar, x - xStar⟫_ℝ - μ * ⟪x - y, y - xStar⟫_ℝ +
        ⟪ξ + gradf xStar, y - xStar⟫_ℝ := by
    have h1 : ⟪gradf x - gradf xStar, y - x⟫_ℝ =
        ⟪gradf x - gradf xStar, y - xStar⟫_ℝ - ⟪gradf x - gradf xStar, x - xStar⟫_ℝ := by
      rw [show y - x = (y - xStar) - (x - xStar) by abel, inner_sub_right]
    have h2 : ⟪μ • (y - xStar), x - y - μ⁻¹ • (gradf x + ξ)⟫_ℝ =
        μ * ⟪x - y, y - xStar⟫_ℝ - ⟪gradf x + ξ, y - xStar⟫_ℝ := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_comm (y - xStar) (x - y), real_inner_comm (y - xStar) (gradf x + ξ),
        mul_sub, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
    have h3 : ⟪gradf x + ξ, y - xStar⟫_ℝ - ⟪gradf x - gradf xStar, y - xStar⟫_ℝ =
        ⟪ξ + gradf xStar, y - xStar⟫_ℝ := by rw [← inner_sub_left]; congr 1; abel
    rw [WithLp.prod_inner_apply, compositeLyapunovGrad_def]; linarith
  rw [hrhs, agdLyapunovBregman_def]; linarith

/-- **Continuous-time exponential decay for `IsCompositeAORHBFlow`** (`t ≥ 0`). -/
theorem compositeFlow_exp_decay {μ : ℝ} (hμ : 0 < μ) {f g : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) (hfg : ∀ z : E, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    {xStar : E} (hsubStar : -gradf xStar ∈ Optimization.hilbertSubdiff g xStar)
    {x y : ℝ → E} (hflow : IsCompositeAORHBFlow μ gradf g x y) :
    ∀ t ≥ (0 : ℝ), agdLyapunovBregman μ f (x t) (y t) xStar xStar ≤
      Real.exp (-t) * agdLyapunovBregman μ f (x 0) (y 0) xStar xStar := by
  intro t ht
  let L : E × E →L[ℝ] WithLp 2 (E × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.toContinuousLinearMap
  let z : ℝ → WithLp 2 (E × E) := fun s ↦ WithLp.toLp 2 (x s, y s)
  let Efun : ℝ → ℝ := fun s ↦ agdLyapunovBregman μ f (x s) (y s) xStar xStar
  have hxy_cont : ContinuousOn (fun s ↦ (x s, y s)) (Icc 0 t) := ContinuousOn.prodMk
    (fun s hs ↦ (hflow s hs.1).1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hflow s hs.1).2.choose_spec.1.continuousAt.continuousWithinAt)
  have hE_cont : Continuous (fun w : WithLp 2 (E × E) ↦ agdLyapunovBregman μ f w.fst w.snd xStar
      xStar) := continuous_iff_continuousAt.mpr fun w ↦
    (hasFDerivAt_agdLyapunovBregman (hfg xStar) (hfg w.fst)).continuousAt
  have hEfun_cont : ContinuousOn Efun (Icc 0 t) :=
    hE_cont.comp_continuousOn (L.continuous.comp_continuousOn hxy_cont)
  have hflow_sub := (isCompositeAORHBFlow_iff_exists_subgrad hμ.ne' gradf g x y).mp hflow
  have hpoint : ∀ s ∈ Ioo (0 : ℝ) t,
      HasDerivAt Efun (deriv Efun s) s ∧ deriv Efun s ≤ (-1 : ℝ) * Efun s := by
    intro s hs
    obtain ⟨hx_d, ξ, hξ, hy_d⟩ := hflow_sub s hs.1.le
    have hz_d : HasDerivAt z
        (WithLp.toLp 2 (y s - x s, x s - y s - μ⁻¹ • (gradf (x s) + ξ))) s := by
      simpa [z, L, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt s (hx_d.prodMk hy_d)
    have hEd : HasDerivAt Efun ⟪compositeLyapunovGrad μ gradf xStar (x s) (y s),
          WithLp.toLp 2 (y s - x s, x s - y s - μ⁻¹ • (gradf (x s) + ξ))⟫_ℝ s := by
      simpa [Efun, z, Function.comp_def, innerSL_apply_apply] using
        (hasFDerivAt_agdLyapunovBregman (hfg xStar) (p := z s) (hfg (x s))).comp_hasDerivAt s hz_d
    have hslya := compositeFlow_strong_lyapunov hμ.ne' hf (hfg xStar) hsubStar (hfg (x s)) hξ
    have hdiff_nn : 0 ≤ (μ / 2) * ‖x s - y s‖ ^ 2 := by positivity
    exact ⟨hEd.deriv ▸ hEd, by linarith [hEd.deriv]⟩
  simpa [intervalIntegral.integral_const, mul_comm (Efun 0) (Real.exp (-t))] using
    TauCeti.le_mul_exp_integral_of_deriv_le_mul ht hEfun_cont continuousOn_const
      intervalIntegrable_const (fun s hs ↦ (hpoint s hs).1) (fun s hs ↦ (hpoint s hs).2)

end CompositeFlow

/-! ### Discrete `AOR-HB-composite` scheme and proximal equivalence -/

section CompositeDiscrete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single step of the implicit-`g` and over-relaxed-`∇f` discretization for `AOR-HB-composite`
using the Hilbert subdifferential `∂g(y_{k+1})`. -/
def IsCompositeAORHBStep (μ α : ℝ) (gradf : E → E) (g : E → ℝ) (x y : ℕ → E) (k : ℕ) : Prop :=
  α⁻¹ • (x (k + 1) - x k) = y k - x (k + 1) ∧
    -(μ • (α⁻¹ • (y (k + 1) - y k)) - μ • (x (k + 1) - y (k + 1)) +
      ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) ∈ Optimization.hilbertSubdiff g (y (k + 1))

/-- Defining condition for `IsCompositeAORHBStep`. -/
theorem isCompositeAORHBStep_def (μ α : ℝ) (gradf : E → E) (g : E → ℝ) (x y : ℕ → E) (k : ℕ) :
    IsCompositeAORHBStep μ α gradf g x y k = (α⁻¹ • (x (k + 1) - x k) = y k - x (k + 1) ∧
      -(μ • (α⁻¹ • (y (k + 1) - y k)) - μ • (x (k + 1) - y (k + 1)) +
        ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) ∈
        Optimization.hilbertSubdiff g (y (k + 1))) := rfl

/-- Implicit-Euler + AOR correction identity for `IsCompositeAORHBStep`. -/
theorem compositeAORHB_correctionIE {μ α : ℝ} (hμ : μ ≠ 0) (hα : α ≠ 0)
    {gradf : E → E} {g : E → ℝ} {x y : ℕ → E} {k : ℕ}
    (hk : IsCompositeAORHBStep μ α gradf g x y k) :
    ∃ ξ ∈ Optimization.hilbertSubdiff g (y (k + 1)),
      x (k + 1) - x k = α • (y (k + 1) - x (k + 1)) - α • (y (k + 1) - y k) ∧
      y (k + 1) - y k =
        α • (x (k + 1) - y (k + 1) - μ⁻¹ • (gradf (x (k + 1)) + ξ)) -
          α • (μ⁻¹ • (gradf (x (k + 1)) - gradf (x k))) := by
  let ξ := -(μ • (α⁻¹ • (y (k + 1) - y k)) - μ • (x (k + 1) - y (k + 1)) +
    ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)))
  have hx := congrArg (α • ·) hk.1
  rw [smul_smul, mul_inv_cancel₀ hα, one_smul] at hx
  refine ⟨ξ, hk.2, by rw [hx, ← smul_sub]; congr 1; abel, ?_⟩
  have h2 := congrArg ((α * μ⁻¹) • ·) (show μ • (α⁻¹ • (y (k + 1) - y k)) =
      μ • (x (k + 1) - y (k + 1)) - ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k)) - ξ by
    dsimp [ξ]; module)
  simp only [smul_sub, smul_smul, show α * μ⁻¹ * (μ * α⁻¹) = 1 by field_simp, one_smul,
    show α * μ⁻¹ * μ = α by field_simp, show α * μ⁻¹ * 2 = 2 * (α * μ⁻¹) by ring] at h2
  rw [h2]; simp only [smul_add, smul_smul]; module

end CompositeDiscrete

section CompositeProximal

/-- Constructive proximal iterate sequence `(x_k, y_k)` for `AOR-HB-composite`. -/
def compositeAORHBSeq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ α : ℝ) (gradf : H → H) (g : H → ℝ) (x₀ y₀ : H) : ℕ → H × H
  | 0 => (x₀, y₀)
  | k + 1 =>
    let xy := compositeAORHBSeq μ α gradf g x₀ y₀ k
    let xNext := (1 + α)⁻¹ • (xy.1 + α • xy.2)
    let lam := α / ((1 + α) * μ)
    let z := (1 + α)⁻¹ • (xy.2 + α • xNext) - lam • ((2 : ℝ) • gradf xNext - gradf xy.1)
    (xNext, TauCeti.proximalMap (fun w ↦ (g w : EReal)) (Real.toNNReal lam) z)

/-- Base case `k = 0` of `compositeAORHBSeq`. -/
@[simp, grind =] theorem compositeAORHBSeq_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (μ α : ℝ) (gradf : H → H) (g : H → ℝ) (x₀ y₀ : H) :
    compositeAORHBSeq μ α gradf g x₀ y₀ 0 = (x₀, y₀) := rfl

/-- Step recurrence `k + 1` of `compositeAORHBSeq`. -/
theorem compositeAORHBSeq_succ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ α : ℝ) (gradf : H → H) (g : H → ℝ) (x₀ y₀ : H) (k : ℕ) :
    compositeAORHBSeq μ α gradf g x₀ y₀ (k + 1) =
      let xy := compositeAORHBSeq μ α gradf g x₀ y₀ k
      let xNext := (1 + α)⁻¹ • (xy.1 + α • xy.2)
      let lam := α / ((1 + α) * μ)
      let z := (1 + α)⁻¹ • (xy.2 + α • xNext) - lam • ((2 : ℝ) • gradf xNext - gradf xy.1)
      (xNext, TauCeti.proximalMap (fun w ↦ (g w : EReal)) (Real.toNNReal lam) z) := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Equivalence on any Hilbert space `H` between the subdifferential step `IsCompositeAORHBStep`
and the explicit `proximalMap` update of `AOR-HB-composite`. -/
theorem isCompositeAORHBStep_iff_proximalMap {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α)
    (gradf : H → H) {g : H → ℝ} (hg : ConvexOn ℝ univ g) (hlsc : LowerSemicontinuous g)
    (x y : ℕ → H) (k : ℕ) :
    IsCompositeAORHBStep μ α gradf g x y k ↔
      x (k + 1) = (1 + α)⁻¹ • (x k + α • y k) ∧
        y (k + 1) = TauCeti.proximalMap (fun w ↦ (g w : EReal))
          (Real.toNNReal (α / ((1 + α) * μ)))
          ((1 + α)⁻¹ • (y k + α • x (k + 1)) -
            (α / ((1 + α) * μ)) • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) := by
  have h1α : 0 < 1 + α := by positivity
  have hlam_pos : 0 < α / ((1 + α) * μ) := by positivity
  let τ : ℝ≥0 := Real.toNNReal (α / ((1 + α) * μ))
  have hτ : 0 < τ := Real.toNNReal_pos.mpr hlam_pos
  have hτ_coe : (τ : ℝ) = α / ((1 + α) * μ) := Real.coe_toNNReal _ hlam_pos.le
  let z := (1 + α)⁻¹ • (y k + α • x (k + 1)) -
    (α / ((1 + α) * μ)) • ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))
  have hx_iff : α⁻¹ • (x (k + 1) - x k) = y k - x (k + 1) ↔
      x (k + 1) = (1 + α)⁻¹ • (x k + α • y k) := by
    rw [inv_smul_eq_iff₀ hα.ne', eq_inv_smul_iff₀ h1α.ne']
    exact ⟨fun h ↦ eq_of_sub_eq_zero (by
        rw [show (1 + α) • x (k + 1) - (x k + α • y k) =
          (x (k + 1) - x k) - α • (y k - x (k + 1)) by module, h, sub_self]),
      fun h ↦ eq_of_sub_eq_zero (by
        rw [show (x (k + 1) - x k) - α • (y k - x (k + 1)) =
          (1 + α) • x (k + 1) - (x k + α • y k) by module, h, sub_self])⟩
  have hy_vec : ((τ : ℝ)⁻¹ • (z - y (k + 1))) =
      -(μ • (α⁻¹ • (y (k + 1) - y k)) - μ • (x (k + 1) - y (k + 1)) +
        ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) := by
    have hα0 := hα.ne'; have hinv : (τ : ℝ)⁻¹ = ((1 + α) * μ) / α := by rw [hτ_coe, inv_div]
    have hc1 : (((1 + α) * μ) / α) * (1 + α)⁻¹ = μ * α⁻¹ := by
      have := h1α.ne'; field_simp
    have hc2 : (((1 + α) * μ) / α) * (α / ((1 + α) * μ)) = 1 := by
      have := h1α.ne'; have := hμ.ne'; field_simp
    have hc3 : ((1 + α) * μ) / α = μ * α⁻¹ + μ := by field_simp
    have hμa : μ * α⁻¹ * α = μ := by rw [mul_assoc, inv_mul_cancel₀ hα0, mul_one]
    dsimp [z]
    rw [smul_sub, smul_sub, hinv, smul_smul, smul_smul, hc1, hc2, one_smul, smul_add, smul_smul,
      hc3, hμa, add_smul, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul]; module
  have hy_iff : -(μ • (α⁻¹ • (y (k + 1) - y k)) - μ • (x (k + 1) - y (k + 1)) +
      ((2 : ℝ) • gradf (x (k + 1)) - gradf (x k))) ∈ Optimization.hilbertSubdiff g (y (k + 1)) ↔
      y (k + 1) = TauCeti.proximalMap (fun w ↦ (g w : EReal)) τ z := by
    rw [← hy_vec, Optimization.hilbertSubdiff_def,
      ← TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (TauCeti.isProper_coe g)
        (convex_epigraph_coe hg) hτ,
      ← TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe g)
        (convex_epigraph_coe hg) (lowerSemicontinuous_coe hlsc) hτ]
  rw [isCompositeAORHBStep_def, hx_iff, hy_iff]

/-- Every iterate generated by `compositeAORHBSeq` satisfies `IsCompositeAORHBStep` on any real
Hilbert space `H` for `0 < μ`, `0 < α`, convex lower semicontinuous `g`. -/
theorem compositeAORHBSeq_isStep {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α) (gradf : H → H)
    {g : H → ℝ} (hg : ConvexOn ℝ univ g) (hlsc : LowerSemicontinuous g)
    (x₀ y₀ : H) (k : ℕ) :
    IsCompositeAORHBStep μ α gradf g
      (fun j ↦ (compositeAORHBSeq μ α gradf g x₀ y₀ j).1)
      (fun j ↦ (compositeAORHBSeq μ α gradf g x₀ y₀ j).2) k :=
  (isCompositeAORHBStep_iff_proximalMap hμ hα gradf hg hlsc _ _ k).mpr ⟨rfl, rfl⟩

end CompositeProximal

/-! ### Composite convergence analysis and Theorem E.1 -/

section CompositeConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Telescoping bridge identity for `bregmanModifiedLyapunov` along a composite `AOR-HB` step
(valid without assuming `gradf xStar = 0`). -/
theorem composite_modified_lyapunov_diff_eq {μ α : ℝ} (hμ : μ ≠ 0) (hα : α ≠ 0)
    {f g : E → ℝ} {gradf : E → E} {xStar : E}
    (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar)
    {x y : ℕ → E} {k : ℕ}
    (hx₁ : HasFDerivAt f (innerSL ℝ (gradf (x (k + 1)))) (x (k + 1)))
    (hk : IsCompositeAORHBStep μ α gradf g x y k) :
    ∃ ξ ∈ Optimization.hilbertSubdiff g (y (k + 1)),
      bregmanModifiedLyapunov μ α f gradf xStar (x (k + 1)) (y (k + 1)) -
          bregmanModifiedLyapunov μ α f gradf xStar (x k) (y k) =
        α * ⟪compositeLyapunovGrad μ gradf xStar (x (k + 1)) (y (k + 1)),
            WithLp.toLp 2 (y (k + 1) - x (k + 1),
              x (k + 1) - y (k + 1) - μ⁻¹ • (gradf (x (k + 1)) + ξ))⟫_ℝ -
          agdLyapunovBregman μ f (x k) (y k) (x (k + 1)) (y (k + 1)) -
          α * ⟪y (k + 1) - y k, gradf (x (k + 1)) - gradf (x k)⟫_ℝ := by
  obtain ⟨ξ, hξ, hx_ie, hy_ie⟩ := compositeAORHB_correctionIE hμ hα hk
  refine ⟨ξ, hξ, ?_⟩
  have hsub := agdLyapunovBregman_sub_eq (μ := μ) xStar hxStar hx₁ (x₀ := x k) (y₀ := y k)
    (y₁ := y (k + 1))
  have h1 : ⟪gradf (x (k + 1)) - gradf xStar, x (k + 1) - x k⟫_ℝ =
      α * ⟪gradf (x (k + 1)) - gradf xStar, y (k + 1) - x (k + 1)⟫_ℝ -
        α * ⟪gradf (x (k + 1)) - gradf xStar, y (k + 1) - y k⟫_ℝ := by
    rw [hx_ie, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  have h2 : μ * ⟪y (k + 1) - xStar, y (k + 1) - y k⟫_ℝ =
      α * ⟪μ • (y (k + 1) - xStar),
          x (k + 1) - y (k + 1) - μ⁻¹ • (gradf (x (k + 1)) + ξ)⟫_ℝ -
        α * ⟪y (k + 1) - xStar, gradf (x (k + 1)) - gradf (x k)⟫_ℝ := by
    rw [hy_ie, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_left, mul_sub, mul_left_comm μ α,
      mul_left_comm μ α, mul_inv_cancel_left₀ hμ]
  have hcross := congrArg (α * ·) <| inner_cross_diff_id_comp (gradf (x (k + 1)) - gradf xStar)
    (gradf (x k) - gradf xStar) (y (k + 1) - xStar) (y k - xStar)
  rw [show (y (k + 1) - xStar) - (y k - xStar) = y (k + 1) - y k by abel,
    show (gradf (x (k + 1)) - gradf xStar) - (gradf (x k) - gradf xStar) =
      gradf (x (k + 1)) - gradf (x k) by abel] at hcross
  rw [bregmanModifiedLyapunov_def, bregmanModifiedLyapunov_def,
    WithLp.prod_inner_apply, compositeLyapunovGrad_def]
  linear_combination hsub + h1 + h2 + hcross

/-- One-step contraction of `bregmanModifiedLyapunov` along `IsCompositeAORHBStep` for
`0 < α ≤ √(μ / L)`. -/
theorem composite_modified_lyapunov_one_step_decay {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : 0 < α) (hα : α ≤ Real.sqrt (μ / L)) {f g : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : E} (hsubStar : -gradf xStar ∈ Optimization.hilbertSubdiff g xStar)
    {x y : ℕ → E} {k : ℕ} (hk : IsCompositeAORHBStep μ α gradf g x y k) :
    bregmanModifiedLyapunov μ α f gradf xStar (x (k + 1)) (y (k + 1)) -
        bregmanModifiedLyapunov μ α f gradf xStar (x k) (y k) ≤
      -α * agdLyapunovBregman μ f (x (k + 1)) (y (k + 1)) xStar xStar ∧
    bregmanModifiedLyapunov μ α f gradf xStar (x (k + 1)) (y (k + 1)) -
        bregmanModifiedLyapunov μ α f gradf xStar (x k) (y k) ≤
      -(α / 2) * bregmanModifiedLyapunov μ α f gradf xStar (x (k + 1)) (y (k + 1)) := by
  obtain ⟨ξ, hξ, hdiff⟩ := composite_modified_lyapunov_diff_eq hμ.ne' hα0.ne'
    (hsmooth.hasFDerivAt xStar) (hsmooth.hasFDerivAt (x (k + 1))) hk
  have hcross := (agdLyapunovBregman_cross_bounds hμ hL hα0.le hf hsmooth
    (x k) (y k) (x (k + 1)) (y (k + 1))).1
  have hr : 0 ≤ agdLyapunovBregman μ f (x k) (y k) (x (k + 1)) (y (k + 1)) +
      α * ⟪y (k + 1) - y k, gradf (x (k + 1)) - gradf (x k)⟫_ℝ :=
    (mul_nonneg (sub_nonneg.mpr ((div_le_one (Real.sqrt_pos.mpr (div_pos hμ hL))).mpr hα))
      (agdLyapunovBregman_nonneg hμ.le hf (hsmooth.hasFDerivAt (x (k + 1)))
        (x k) (y k) (y (k + 1)))).trans hcross
  have hslya := compositeFlow_strong_lyapunov hμ.ne' hf (hsmooth.hasFDerivAt xStar) hsubStar
    (hsmooth.hasFDerivAt (x (k + 1))) hξ
  have hpos_diff : 0 ≤ (μ / 2) * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by positivity
  have hbd := (bregmanModifiedLyapunov_bounds hμ hL hα0.le hα hf hsmooth xStar
    (x (k + 1)) (y (k + 1))).2.2
  exact ⟨by nlinarith, by nlinarith⟩

/-- Global geometric decay of `bregmanModifiedLyapunov` and `agdLyapunovBregman` along
`IsCompositeAORHBStep` for general `0 < α ≤ √(μ / L)`. -/
theorem composite_modified_lyapunov_decay {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : 0 < α) (hα : α ≤ Real.sqrt (μ / L)) {f g : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    {xStar : E} (hsubStar : -gradf xStar ∈ Optimization.hilbertSubdiff g xStar)
    {x y : ℕ → E} (hsteps : ∀ j : ℕ, IsCompositeAORHBStep μ α gradf g x y j) (k : ℕ) :
    bregmanModifiedLyapunov μ α f gradf xStar (x k) (y k) ≤
        (1 / (1 + α / 2)) ^ k * bregmanModifiedLyapunov μ α f gradf xStar (x 0) (y 0) ∧
      agdLyapunovBregman μ f (x (k + 1)) (y (k + 1)) xStar xStar ≤
        α⁻¹ * (1 / (1 + α / 2)) ^ k * bregmanModifiedLyapunov μ α f gradf xStar (x 0) (y 0) := by
  have hdec := fun m ↦ composite_modified_lyapunov_one_step_decay hμ hL hα0 hα hf hsmooth hsubStar
    (hsteps m)
  have hrate := geom_decay_of_step_comp (u := fun m ↦
    bregmanModifiedLyapunov μ α f gradf xStar (x m) (y m)) (by positivity) fun m ↦ (hdec m).2
  refine ⟨hrate k, ?_⟩
  have hbd := bregmanModifiedLyapunov_bounds hμ hL hα0.le hα hf hsmooth xStar
    (x (k + 1)) (y (k + 1))
  have hnn : 0 ≤ bregmanModifiedLyapunov μ α f gradf xStar (x (k + 1)) (y (k + 1)) :=
    hbd.1.trans hbd.2.1
  have hle : agdLyapunovBregman μ f (x (k + 1)) (y (k + 1)) xStar xStar ≤
      α⁻¹ * bregmanModifiedLyapunov μ α f gradf xStar (x k) (y k) := by
    rw [le_inv_mul_iff₀ hα0, mul_comm]; linarith [(hdec k).1]
  simpa only [mul_assoc] using hle.trans (mul_le_mul_of_nonneg_left (hrate k) (inv_nonneg.mpr
    hα0.le))

/-- Parameterized global linear convergence rate of `AOR-HB-composite` for any step size
`0 < α ≤ √(μ / L)` on an arbitrary real inner product space `E`. -/
theorem thm_convergence_rate_of_aorhb_composite_with_step {μ L α : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hα0 : 0 < α) (hα : α ≤ Real.sqrt (μ / L)) {f g : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg : ConvexOn ℝ univ g) {xStar : E} (hmin : IsMinOn (compositeObjReal f g) univ xStar)
    {x y : ℕ → E} (hsteps : ∀ j : ℕ, IsCompositeAORHBStep μ α gradf g x y j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C₀ = α⁻¹ * bregmanModifiedLyapunov μ α f gradf xStar (x 0) (y 0) ∧
      ∀ k : ℕ, bregmanDivergence f (x (k + 1)) xStar + (μ / 2) * ‖y (k + 1) - xStar‖ ^ 2 ≤
        C₀ * (1 / (1 + α / 2)) ^ k := by
  have hsubStar := neg_grad_mem_hilbertSubdiff_of_isMinOn_add hg (hsmooth.hasFDerivAt xStar) hmin
  have hbd0 := bregmanModifiedLyapunov_bounds hμ hL hα0.le hα hf hsmooth xStar (x 0) (y 0)
  refine ⟨α⁻¹ * bregmanModifiedLyapunov μ α f gradf xStar (x 0) (y 0),
    mul_nonneg (inv_nonneg.mpr hα0.le) (hbd0.1.trans hbd0.2.1), rfl, fun k ↦ ?_⟩
  have hdec := (composite_modified_lyapunov_decay hμ hL hα0 hα hf hsmooth hsubStar hsteps k).2
  rw [agdLyapunovBregman_def] at hdec; linarith

/-- Global accelerated linear convergence rate of `AOR-HB-composite` with step size
`α = √(μ / L)` on an arbitrary real inner product space `E`. -/
theorem thm_convergence_rate_of_aorhb_composite {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f g : E → ℝ} {gradf : E → E} (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf) (hg : ConvexOn ℝ univ g) {xStar : E}
    (hmin : IsMinOn (compositeObjReal f g) univ xStar) {x y : ℕ → E}
    (hsteps : ∀ j : ℕ, IsCompositeAORHBStep μ (Real.sqrt (μ / L)) gradf g x y j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      C₀ = (Real.sqrt (μ / L))⁻¹ *
        bregmanModifiedLyapunov μ (Real.sqrt (μ / L)) f gradf xStar (x 0) (y 0) ∧
      ∀ k : ℕ, bregmanDivergence f (x (k + 1)) xStar + (μ / 2) * ‖y (k + 1) - xStar‖ ^ 2 ≤
        C₀ * (1 / (1 + (1 / 2) * Real.sqrt (μ / L))) ^ k := by
  have hα0 : 0 < Real.sqrt (μ / L) := Real.sqrt_pos.mpr (div_pos hμ hL)
  simpa only [show Real.sqrt (μ / L) / 2 = (1 / 2) * Real.sqrt (μ / L) by ring] using
    thm_convergence_rate_of_aorhb_composite_with_step hμ hL hα0 le_rfl hf hsmooth hg hmin hsteps

/-- Primal and auxiliary squared-norm iterate decay of `AOR-HB-composite` on an arbitrary real
inner product space `E` for any `0 < α ≤ √(μ / L)`. -/
theorem thm_convergence_rate_of_aorhb_composite_primal_with_step {μ L α : ℝ} (hμ : 0 < μ)
    (hL : 0 < L) (hα0 : 0 < α) (hα : α ≤ Real.sqrt (μ / L)) {f g : E → ℝ} {gradf : E → E}
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg : ConvexOn ℝ univ g) {xStar : E} (hmin : IsMinOn (compositeObjReal f g) univ xStar)
    {x y : ℕ → E} (hsteps : ∀ j : ℕ, IsCompositeAORHBStep μ α gradf g x y j) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C₀ = α⁻¹ * bregmanModifiedLyapunov μ α f gradf xStar (x 0) (y 0) ∧
      ∀ k : ℕ, (μ / 2) * (‖x (k + 1) - xStar‖ ^ 2 + ‖y (k + 1) - xStar‖ ^ 2) ≤
        C₀ * (1 / (1 + α / 2)) ^ k := by
  obtain ⟨C₀, hC0, hC0_eq, hrate⟩ :=
    thm_convergence_rate_of_aorhb_composite_with_step hμ hL hα0 hα hf hsmooth hg hmin hsteps
  refine ⟨C₀, hC0, hC0_eq, fun k ↦ ?_⟩
  have hsc := half_mul_norm_sub_sq_le_bregmanDivergence hf (hsmooth.hasFDerivAt xStar) (x (k + 1))
  rw [norm_sub_rev xStar (x (k + 1))] at hsc; linarith [hrate k]

/-- Global Hilbert-space convergence of `compositeAORHBSeq`: existence and uniqueness of the
composite minimizer `xStar` together with accelerated linear convergence of
`D_f(x_{k+1}, x*) + (μ / 2) * ‖y_{k+1} - x*‖ ^ 2`. -/
theorem thm_convergence_rate_of_aorhb_composite_prox {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f g : H → ℝ} {gradf : H → H} (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg : ConvexOn ℝ univ g) (hlsc : LowerSemicontinuous g) (x₀ y₀ : H) :
    ∃! xStar : H, IsMinOn (compositeObjReal f g) univ xStar ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C₀ = (Real.sqrt (μ / L))⁻¹ *
        bregmanModifiedLyapunov μ (Real.sqrt (μ / L)) f gradf xStar x₀ y₀ ∧
        ∀ k : ℕ, bregmanDivergence f
            ((compositeAORHBSeq μ (Real.sqrt (μ / L)) gradf g x₀ y₀ (k + 1)).1) xStar +
          (μ / 2) *
            ‖(compositeAORHBSeq μ (Real.sqrt (μ / L)) gradf g x₀ y₀ (k + 1)).2 - xStar‖ ^ 2 ≤
          C₀ * (1 / (1 + (1 / 2) * Real.sqrt (μ / L))) ^ k := by
  obtain ⟨xStar, ⟨hmin, _⟩, huniq⟩ :=
    existsUnique_isMinOn_composite_of_strongConvexOn hμ hf hsmooth.hasFDerivAt hg hlsc
  exact ⟨xStar, ⟨hmin, thm_convergence_rate_of_aorhb_composite hμ hL hf hsmooth hg hmin
      (compositeAORHBSeq_isStep hμ (Real.sqrt_pos.mpr (div_pos hμ hL)) gradf hg hlsc x₀ y₀)⟩,
    fun z ⟨hz_min, _⟩ ↦ huniq z ⟨hz_min, neg_grad_mem_hilbertSubdiff_of_isMinOn_add hg
      (hsmooth.hasFDerivAt z) hz_min⟩⟩

/-- Primal quadratic iterate decay corollary of `thm_convergence_rate_of_aorhb_composite_prox` for
`compositeAORHBSeq` on any real Hilbert space `H`. -/
theorem thm_convergence_rate_of_aorhb_composite_prox_primal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    {f g : H → ℝ} {gradf : H → H} (hf : StrongConvexOn univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (hg : ConvexOn ℝ univ g) (hlsc : LowerSemicontinuous g) (x₀ y₀ : H) :
    ∃! xStar : H, IsMinOn (compositeObjReal f g) univ xStar ∧
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C₀ = (Real.sqrt (μ / L))⁻¹ *
        bregmanModifiedLyapunov μ (Real.sqrt (μ / L)) f gradf xStar x₀ y₀ ∧
        ∀ k : ℕ, (μ / 2) *
            (‖(compositeAORHBSeq μ (Real.sqrt (μ / L)) gradf g x₀ y₀ (k + 1)).1 - xStar‖ ^ 2 +
              ‖(compositeAORHBSeq μ (Real.sqrt (μ / L)) gradf g x₀ y₀ (k + 1)).2 - xStar‖ ^ 2) ≤
          C₀ * (1 / (1 + (1 / 2) * Real.sqrt (μ / L))) ^ k := by
  have hα0 : 0 < Real.sqrt (μ / L) := Real.sqrt_pos.mpr (div_pos hμ hL)
  obtain ⟨xStar, ⟨hmin, _⟩, huniq⟩ :=
    existsUnique_isMinOn_composite_of_strongConvexOn hμ hf hsmooth.hasFDerivAt hg hlsc
  exact ⟨xStar, ⟨hmin, by
      simpa only [show Real.sqrt (μ / L) / 2 = (1 / 2) * Real.sqrt (μ / L) by ring,
        compositeAORHBSeq_zero] using
        thm_convergence_rate_of_aorhb_composite_primal_with_step hμ hL hα0 le_rfl hf hsmooth hg
          hmin (compositeAORHBSeq_isStep hμ hα0 gradf hg hlsc x₀ y₀)⟩,
    fun z ⟨hz_min, _⟩ ↦ huniq z ⟨hz_min, neg_grad_mem_hilbertSubdiff_of_isMinOn_add hg
      (hsmooth.hasFDerivAt z) hz_min⟩⟩

end CompositeConvergence

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

private lemma compositeWitness_props :
    let f := quadObj (.id ℝ ℝ) (1 / 2 : ℝ) 0
    let gradf := quadGrad (.id ℝ ℝ) (1 / 2 : ℝ)
    StrongConvexOn univ 1 f ∧ (∀ z : ℝ, HasFDerivAt f (innerSL ℝ (gradf z)) z) ∧
      TauCeti.HasLipschitzGrad 4 f gradf ∧ ConvexOn ℝ univ (abs : ℝ → ℝ) ∧
      LowerSemicontinuous (abs : ℝ → ℝ) ∧ IsMinOn (compositeObjReal f abs) univ 0 ∧
      gradf 0 ≠ 0 ∧ -gradf 0 ∈ Optimization.hilbertSubdiff (abs : ℝ → ℝ) 0 := by
  have hA : ((ContinuousLinearMap.id ℝ ℝ : ℝ →ₗ[ℝ] ℝ)).IsSymmetric := fun _ _ ↦ rfl
  have hsc := strongConvexOn_quadObj (μ := 1) hA (fun v ↦ by simp) (1 / 2) 0
  have hfg := hasFDerivAt_quadObj hA (1 / 2 : ℝ) 0
  have hg_conv : ConvexOn ℝ univ (abs : ℝ → ℝ) := ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
    simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)⟩
  have hsub0 : -(quadGrad (.id ℝ ℝ) (1 / 2 : ℝ) 0) ∈ Optimization.hilbertSubdiff (abs : ℝ → ℝ)
      0 := by
    rw [Optimization.mem_hilbertSubdiff_iff]; intro y
    simp only [quadGrad_def, ContinuousLinearMap.id_apply, zero_sub, neg_neg, sub_zero, abs_zero,
      zero_add, RCLike.inner_apply, conj_trivial]; nlinarith [le_abs_self y, neg_le_abs y]
  exact ⟨hsc, hfg, TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, hfg, fun a b ↦ by
      simp only [quadGrad_def, ContinuousLinearMap.id_apply, sub_sub_sub_cancel_right]
      linarith [norm_nonneg (a - b)]⟩, hg_conv, continuous_abs.lowerSemicontinuous,
    isMinOn_add_of_neg_grad_mem_hilbertSubdiff (hsc.convexOn (fun _ ↦ by positivity))
      (hfg 0) hsub0, by simp [quadGrad_def], hsub0⟩

/-- Nontrivial continuous-time composite witness with non-smooth `g = |·|`, non-vanishing
smooth gradient `gradf xStar ≠ 0`, and exponential Lyapunov decay on `ℝ`. -/
theorem exists_nontrivial_compositeFlow_witness :
    ∃ (μ : ℝ) (f g : ℝ → ℝ) (gradf : ℝ → ℝ) (xStar : ℝ) (x y : ℝ → ℝ),
      0 < μ ∧ StrongConvexOn univ μ f ∧ (∀ z : ℝ, HasFDerivAt f (innerSL ℝ (gradf z)) z) ∧
      ConvexOn ℝ univ g ∧ IsMinOn (compositeObjReal f g) univ xStar ∧ gradf xStar ≠ 0 ∧
      x 0 ≠ xStar ∧ IsCompositeAORHBFlow μ gradf g x y ∧
      ∀ t ≥ (0 : ℝ), agdLyapunovBregman μ f (x t) (y t) xStar xStar ≤
        Real.exp (-t) * agdLyapunovBregman μ f (x 0) (y 0) xStar xStar := by
  obtain ⟨hsc, hfg, _, hg_conv, _, hmin, hgrad0, hsub0⟩ := compositeWitness_props
  have hflow : IsCompositeAORHBFlow 1 (quadGrad (.id ℝ ℝ) (1 / 2 : ℝ)) abs
      (fun t ↦ Real.exp (-t)) (fun _ ↦ 0) := fun t _ ↦
    ⟨((hasDerivAt_neg t).exp).congr_deriv (by ring), 0, hasDerivAt_const t 0, by
      simpa [quadGrad_def] using hsub0⟩
  exact ⟨1, _, abs, _, 0, fun t ↦ Real.exp (-t), fun _ ↦ 0, zero_lt_one, hsc, hfg, hg_conv,
    hmin, hgrad0, by norm_num, hflow, compositeFlow_exp_decay zero_lt_one hsc hfg hsub0 hflow⟩

/-- Nontrivial discrete `AOR-HB-composite` convergence witness on `ℝ` with non-smooth `g = |·|`,
non-vanishing smooth gradient `gradf xStar ≠ 0`, `μ = 1`, `L = 4`, `α = 1 / 2`. -/
theorem exists_nontrivial_compositeAORHB_witness :
    ∃ (μ L : ℝ) (f g : ℝ → ℝ) (gradf : ℝ → ℝ) (xStar : ℝ) (x y : ℕ → ℝ),
      0 < μ ∧ 0 < L ∧ StrongConvexOn univ μ f ∧ TauCeti.HasLipschitzGrad L f gradf ∧
      ConvexOn ℝ univ g ∧ LowerSemicontinuous g ∧ IsMinOn (compositeObjReal f g) univ xStar ∧
      gradf xStar ≠ 0 ∧ x 0 ≠ xStar ∧
      (∀ k : ℕ, IsCompositeAORHBStep μ (Real.sqrt (μ / L)) gradf g x y k) ∧
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ k : ℕ, bregmanDivergence f (x (k + 1)) xStar + (μ / 2) * ‖y (k + 1) - xStar‖ ^ 2 ≤
          C₀ * (1 / (1 + (1 / 2) * Real.sqrt (μ / L))) ^ k := by
  obtain ⟨hsc, hfg, hsmooth, hg_conv, hg_lsc, hmin, hgrad0, _⟩ := compositeWitness_props
  let gradf := quadGrad (.id ℝ ℝ) (1 / 2 : ℝ)
  have hnum : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
    rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let seq := compositeAORHBSeq 1 (Real.sqrt ((1 : ℝ) / 4)) gradf abs 1 1
  have hsteps := compositeAORHBSeq_isStep zero_lt_one
    (by rw [hnum]; norm_num : 0 < Real.sqrt ((1 : ℝ) / 4)) gradf hg_conv hg_lsc 1 1
  obtain ⟨C₀, _, hc, hrate⟩ := thm_convergence_rate_of_aorhb_composite zero_lt_one
    (by norm_num : (0 : ℝ) < 4) hsc hsmooth hg_conv hmin hsteps
  refine ⟨1, 4, _, abs, gradf, 0, fun j ↦ (seq j).1, fun j ↦ (seq j).2, zero_lt_one, by norm_num,
    hsc, hsmooth, hg_conv, hg_lsc, hmin, hgrad0, by simp [seq], hsteps, C₀, by
      simp only [compositeAORHBSeq_zero] at hc
      rw [hc, hnum, bregmanModifiedLyapunov_def, agdLyapunovBregman_def,
        bregmanDivergence_eq_sub_inner (hfg 0) 1]; norm_num [quadObj_def, quadGrad_def], hrate⟩

end Witnesses
end Papers.arxiv_2406_09772
