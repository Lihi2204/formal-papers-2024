module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "A proximal-gradient
   inertial algorithm with Tikhonov regularization: strong convergence to the minimal norm
   solution", arXiv:2407.10350, https://arxiv.org/abs/2407.10350. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Problem Setup, Condition `(T)`, and the `(TIREPROG)` Proximal-Gradient Algorithm

Core definitions and foundational properties for the composite convex optimization problem
$\inf_{x \in \mathcal{H}} f(x) + g(x)$, the Nesterov-inspired weight condition `(T)`, the inertial
proximal-gradient algorithm `(TIREPROG)` with double Tikhonov regularization, and its polynomial
parameter specialization `(TIREPROG-p)`.

## Main declarations

* `Papers.arxiv_2407_10350.argminComposite`,
  `Papers.arxiv_2407_10350.IsCompositeConvexProblem`,
  `Papers.arxiv_2407_10350.IsMinNormMinimizer`,
  `Papers.arxiv_2407_10350.existsUnique_isMinNormMinimizer`,
  `Papers.arxiv_2407_10350.minNormMinimizer`: composite convex optimization problem `(P)` and
  existence/uniqueness of the minimal-norm minimizer in a real Hilbert space.
* `Papers.arxiv_2407_10350.IsConditionT`, `Papers.arxiv_2407_10350.alphaSeq`: Nesterov-type
  weight condition `(T)`, strict monotonicity, slack positivity, and asymptotic limits when
  `t_k → +∞`.
* `Papers.arxiv_2407_10350.tireprogStepY`, `Papers.arxiv_2407_10350.tireprogStepX`,
  `Papers.arxiv_2407_10350.IsTireprogSeq`, `Papers.arxiv_2407_10350.tireprogX`,
  `Papers.arxiv_2407_10350.tireprogY`: algorithm `(TIREPROG)` updates, trajectory predicate, and
  canonical sequence generator.
* `Papers.arxiv_2407_10350.polyWeight`, `Papers.arxiv_2407_10350.polyTikhonov`,
  `Papers.arxiv_2407_10350.isConditionT_polyWeight`,
  `Papers.arxiv_2407_10350.tireprogStepY_polyWeight_half_one`: polynomial schedule `(TIREPROG-p)`
  and the `(TIREPROG-spec)` algebraic simplification.

## Source correspondence

*  (`proxgradtikhonovnew1.tex:142`): `argminComposite`,
  `IsCompositeConvexProblem`, `IsMinNormMinimizer`, `existsUnique_isMinNormMinimizer`,
  `minNormMinimizer`.
*  (`proxgradtikhonovnew1.tex:146`): `IsConditionT`, `alphaSeq`.
*  (`proxgradtikhonovnew1.tex:154`): `tireprogStepY`, `tireprogStepX`,
  `IsTireprogSeq`, `tireprogX`, `tireprogY`.
* , ,
  (`proxgradtikhonovnew1.tex:255-283, 702`): `IsConditionT.tendsto_div_prev_one`,
  `IsConditionT.tendsto_inertial_one`, `IsConditionT.tendsto_tikhonov_zero`, `polyWeight`,
  `polyTikhonov`, `isConditionT_polyWeight`, `tireprogStepY_polyWeight_half_one`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_10350

/-! ### Composite convex problem `(P)` and minimal-norm minimizer -/

section ProblemSetup

/-- The set of global minimizers $\arg\min_{x \in H} (f(x) + g(x))$ of the extended-real
composite objective `TauCeti.erealCompositeObj g f`. -/
def argminComposite {H : Type*} (g : H → ℝ) (f : H → EReal) : Set H :=
  {x : H | IsMinOn (TauCeti.erealCompositeObj g f) Set.univ x}

/-- Definitional unfolding of `argminComposite`. -/
theorem argminComposite_def {H : Type*} (g : H → ℝ) (f : H → EReal) :
    argminComposite g f = {x : H | IsMinOn (TauCeti.erealCompositeObj g f) Set.univ x} := rfl

/-- Membership characterization for `argminComposite`. -/
@[simp, grind =]
theorem mem_argminComposite_iff {H : Type*} {g : H → ℝ} {f : H → EReal} {x : H} :
    x ∈ argminComposite g f ↔ ∀ z : H, TauCeti.erealCompositeObj g f x ≤
      TauCeti.erealCompositeObj g f z :=
  isMinOn_univ_iff

/-- Standing assumptions on the composite convex minimization problem `(P)`:
`f : H → EReal` is proper, lower semicontinuous, and convex; `g : H → ℝ` is convex on `Set.univ`
with `L`-Lipschitz continuous Fréchet gradient `gradG`; and `argminComposite g f` is nonempty. -/
def IsCompositeConvexProblem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (g : H → ℝ) (gradG : H → H) (L : ℝ) : Prop :=
  TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧
    ConvexOn ℝ Set.univ g ∧ TauCeti.HasLipschitzGrad L g gradG ∧ (argminComposite g f).Nonempty

/-- Definitional unfolding of `IsCompositeConvexProblem`. -/
theorem isCompositeConvexProblem_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (g : H → ℝ) (gradG : H → H) (L : ℝ) :
    IsCompositeConvexProblem f g gradG L =
      (TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧
        ConvexOn ℝ Set.univ g ∧ TauCeti.HasLipschitzGrad L g gradG ∧
        (argminComposite g f).Nonempty) := rfl

/-- Unfolding equivalence for `IsCompositeConvexProblem`. -/
@[simp, grind =]
theorem isCompositeConvexProblem_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ} :
    IsCompositeConvexProblem f g gradG L ↔
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧
        ConvexOn ℝ Set.univ g ∧ TauCeti.HasLipschitzGrad L g gradG ∧
        (argminComposite g f).Nonempty := Iff.rfl

/-- `xStar` is the minimal-norm minimizer of `f + g` if `xStar ∈ argminComposite g f` and
`‖xStar‖ ≤ ‖z‖` for every `z ∈ argminComposite g f`. -/
def IsMinNormMinimizer {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) (f : H → EReal)
    (xStar : H) : Prop :=
  xStar ∈ argminComposite g f ∧ ∀ z ∈ argminComposite g f, ‖xStar‖ ≤ ‖z‖

/-- Definitional unfolding of `IsMinNormMinimizer`. -/
theorem isMinNormMinimizer_def {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) (f : H → EReal)
    (xStar : H) :
    IsMinNormMinimizer g f xStar =
      (xStar ∈ argminComposite g f ∧ ∀ z ∈ argminComposite g f, ‖xStar‖ ≤ ‖z‖) := rfl

/-- Unfolding equivalence for `IsMinNormMinimizer`. -/
@[simp, grind =]
theorem isMinNormMinimizer_iff {H : Type*} [NormedAddCommGroup H] {g : H → ℝ} {f : H → EReal}
    {xStar : H} :
    IsMinNormMinimizer g f xStar ↔
      xStar ∈ argminComposite g f ∧ ∀ z ∈ argminComposite g f, ‖xStar‖ ≤ ‖z‖ := Iff.rfl

/-- Every point of `argminComposite g f` lies in the effective domain `{x | f x ≠ ⊤}` whenever
`f` is proper. -/
theorem ne_top_of_mem_argminComposite {H : Type*} {g : H → ℝ} {f : H → EReal}
    (hf : TauCeti.IsProper f) {x : H} (hx : x ∈ argminComposite g f) : f x ≠ ⊤ := by
  intro htop
  obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
  have hle := mem_argminComposite_iff.mp hx z₀
  rw [TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top, top_le_iff,
    TauCeti.erealCompositeObj_eq_top_iff] at hle
  exact hz₀ hle

/-- In a topological space, `argminComposite g f` is closed when `f` is proper and lower
semicontinuous and `g` is continuous. -/
theorem isClosed_argminComposite {H : Type*} [TopologicalSpace H]
    {g : H → ℝ} {f : H → EReal} (hf : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hg : Continuous g) :
    IsClosed (argminComposite g f) := by
  have hlsc_comp : LowerSemicontinuous (TauCeti.erealCompositeObj g f) := fun x r hr ↦ by
    rcases eq_or_ne r ⊥ with rfl | hr_bot
    · exact Eventually.of_forall fun y ↦
        bot_lt_iff_ne_bot.2 (TauCeti.erealCompositeObj_ne_bot hf.ne_bot y)
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · exact absurd hr not_top_lt
    have hr_coe : ((r.toReal : ℝ) : EReal) = r := EReal.coe_toReal hr_top hr_bot
    rw [← hr_coe] at hr ⊢
    rw [TauCeti.erealCompositeObj_def] at hr
    have hlt_f : (((r.toReal - g x : ℝ)) : EReal) < f x := by
      rcases eq_or_ne (f x) ⊤ with htop | htop
      · rw [htop]; exact EReal.coe_lt_top _
      have hbot : f x ≠ ⊥ := hf.ne_bot x
      rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add] at hr
      have hr' : r.toReal < g x + (f x).toReal := EReal.coe_lt_coe_iff.1 hr
      rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]
      linarith
    set δ : ℝ := if h : f x = ⊤ then 1 else ((f x).toReal - (r.toReal - g x)) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with htop
      · exact zero_lt_one
      · have hbot : f x ≠ ⊥ := hf.ne_bot x
        rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hlt_f
        linarith
    have hf_ev : ∀ᶠ y in 𝓝 x, (((r.toReal - g x + δ : ℝ)) : EReal) < f y := by
      refine hlsc x _ ?_
      rcases eq_or_ne (f x) ⊤ with htop | htop
      · rw [htop]; exact EReal.coe_lt_top _
      have hbot : f x ≠ ⊥ := hf.ne_bot x
      rw [← EReal.coe_toReal htop hbot, gt_iff_lt, EReal.coe_lt_coe_iff]
      have hδ_eq : δ = ((f x).toReal - (r.toReal - g x)) / 2 := by
        dsimp only [δ]
        split_ifs with h
        · exact absurd h htop
        · rfl
      rw [hδ_eq]
      rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hlt_f
      linarith
    have hg_ev : ∀ᶠ y in 𝓝 x, g x - δ < g y :=
      hg.continuousAt.eventually (Ioi_mem_nhds (by linarith))
    filter_upwards [hf_ev, hg_ev] with y hfy hgy
    rw [TauCeti.erealCompositeObj_def]
    rcases eq_or_ne (f y) ⊤ with htop | htop
    · rw [htop, EReal.coe_add_top]; exact EReal.coe_lt_top _
    have hbot : f y ≠ ⊥ := hf.ne_bot y
    rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hfy
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, gt_iff_lt, EReal.coe_lt_coe_iff]
    linarith
  have heq : argminComposite g f = ⋂ z : H, {x : H | TauCeti.erealCompositeObj g f x ≤
      TauCeti.erealCompositeObj g f z} := by
    ext x
    simp [mem_argminComposite_iff]
  rw [heq]
  exact isClosed_iInter fun z ↦ hlsc_comp.isClosed_preimage (TauCeti.erealCompositeObj g f z)

/-- Convexity of `argminComposite g f` for convex `f` (`f ≠ ⊥`) and convex `g`. -/
theorem convex_argminComposite {H : Type*} [AddCommGroup H] [Module ℝ H]
    {g : H → ℝ} {f : H → EReal} (hf : TauCeti.IsProper f)
    (hconv_f : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hconv_g : ConvexOn ℝ Set.univ g) :
    Convex ℝ (argminComposite g f) := by
  intro x hx y hy a b ha hb hab
  rw [mem_argminComposite_iff] at hx hy ⊢
  intro z
  have hx_top := ne_top_of_mem_argminComposite hf (mem_argminComposite_iff.mpr hx)
  have hy_top := ne_top_of_mem_argminComposite hf (mem_argminComposite_iff.mpr hy)
  have hcomp_conv := TauCeti.convexOn_compositeObj hconv_g hconv_f hf.ne_bot
  have hw_top : f (a • x + b • y) ≠ ⊤ :=
    (TauCeti.convex_setOf_ne_top hconv_f) hx_top hy_top ha hb hab
  rcases eq_or_ne (f z) ⊤ with hz_top | hz_top
  · rw [TauCeti.erealCompositeObj_def, TauCeti.erealCompositeObj_def, hz_top, EReal.coe_add_top]
    exact le_top
  have hle_w := hcomp_conv.2 hx_top hy_top ha hb hab
  simp only [smul_eq_mul] at hle_w
  have hxz : TauCeti.compositeObj g f x ≤ TauCeti.compositeObj g f z := by
    have h1 := hx z
    rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (hf.ne_bot x) hx_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hf.ne_bot z) hz_top,
      EReal.coe_le_coe_iff] at h1
  have hyz : TauCeti.compositeObj g f y ≤ TauCeti.compositeObj g f z := by
    have h2 := hy z
    rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (hf.ne_bot y) hy_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hf.ne_bot z) hz_top,
      EReal.coe_le_coe_iff] at h2
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hf.ne_bot _) hw_top,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hf.ne_bot z) hz_top, EReal.coe_le_coe_iff]
  have hsum : a * TauCeti.compositeObj g f z + b * TauCeti.compositeObj g f z =
      TauCeti.compositeObj g f z := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- **Existence and uniqueness of the minimal-norm minimizer** for a composite convex problem
in a real Hilbert space. -/
theorem existsUnique_isMinNormMinimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H}
    {L : ℝ} (hprob : IsCompositeConvexProblem f g gradG L) :
    ∃! xStar : H, IsMinNormMinimizer g f xStar := by
  obtain ⟨hf_prop, hf_lsc, hf_conv, hg_conv, hg_lip, hne⟩ := hprob
  have hS_closed := isClosed_argminComposite hf_prop hf_lsc hg_lip.continuous
  have hS_conv := convex_argminComposite hf_prop hf_conv hg_conv
  obtain ⟨xStar, hxStar, hnorm_eq⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hS_closed.isComplete hS_conv (0 : H)
  have hxStar_min : ∀ z ∈ argminComposite g f, ‖xStar‖ ≤ ‖z‖ := fun z hz ↦ by
    have hbdd : BddBelow (range fun w : argminComposite g f ↦ ‖(0 : H) - (w : H)‖) :=
      ⟨0, forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    have hle : ⨅ w : argminComposite g f, ‖(0 : H) - (w : H)‖ ≤ ‖(0 : H) - z‖ :=
      ciInf_le hbdd (⟨z, hz⟩ : argminComposite g f)
    rw [← hnorm_eq] at hle
    simpa only [zero_sub, norm_neg] using hle
  refine ⟨xStar, ⟨hxStar, hxStar_min⟩, fun y ⟨hyS, hymin⟩ ↦ ?_⟩
  by_contra hne_xy
  have hmid : (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y ∈ argminComposite g f :=
    hS_conv hxStar hyS (by positivity) (by positivity) (by norm_num)
  have hneq_norm : ‖xStar‖ = ‖y‖ := le_antisymm (hxStar_min y hyS) (hymin xStar hxStar)
  have hpara := parallelogram_law_with_norm ℝ xStar y
  rw [← hneq_norm] at hpara
  have hmid_le : ‖xStar‖ ≤ ‖(1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y‖ := hxStar_min _ hmid
  have htwo : 2 * ‖xStar‖ ≤ ‖xStar + y‖ := by
    have hsm : ‖(1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y‖ = (1 / 2 : ℝ) * ‖xStar + y‖ := by
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hpos : 0 < ‖xStar - y‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne_xy)))
  have hsq : (2 * ‖xStar‖) ^ 2 ≤ ‖xStar + y‖ ^ 2 :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr htwo
  nlinarith

/-- The unique minimal-norm minimizer `xStar = pr_{argmin(f+g)}(0)` when one exists (and `0`
otherwise). -/
def minNormMinimizer {H : Type*} [NormedAddCommGroup H] (g : H → ℝ) (f : H → EReal) : H := by
  classical
  exact if h : ∃ xStar : H, IsMinNormMinimizer g f xStar then h.choose else 0

/-- Defining specification of `minNormMinimizer` under `IsCompositeConvexProblem`. -/
theorem minNormMinimizer_spec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hprob : IsCompositeConvexProblem f g gradG L) :
    IsMinNormMinimizer g f (minNormMinimizer g f) := by
  classical
  have hex : ∃ xStar : H, IsMinNormMinimizer g f xStar :=
    (existsUnique_isMinNormMinimizer hprob).exists
  simp only [minNormMinimizer, hex, ↓reduceDIte]
  exact hex.choose_spec

/-- Uniqueness characterization of `minNormMinimizer`. -/
theorem minNormMinimizer_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → EReal} {g : H → ℝ} {gradG : H → H} {L : ℝ}
    (hprob : IsCompositeConvexProblem f g gradG L) {x : H} (hx : IsMinNormMinimizer g f x) :
    x = minNormMinimizer g f :=
  (existsUnique_isMinNormMinimizer hprob).unique hx (minNormMinimizer_spec hprob)

end ProblemSetup

/-! ### Weight condition `(T)` and auxiliary schedule `α_k` -/

section ConditionT

/-- Condition `(T)` on a real weight sequence `(t_k)_{k ≥ 0}`: `t 0 = 1` and for every `k ≥ 1`,
`t (k - 1) < t k < (1 + √(1 + 4 t (k - 1)^2)) / 2`. -/
def IsConditionT (t : ℕ → ℝ) : Prop :=
  t 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k →
    t (k - 1) < t k ∧ t k < (1 + Real.sqrt (1 + 4 * t (k - 1) ^ 2)) / 2

/-- Definitional unfolding of `IsConditionT`. -/
theorem isConditionT_def (t : ℕ → ℝ) :
    IsConditionT t =
      (t 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k →
        t (k - 1) < t k ∧ t k < (1 + Real.sqrt (1 + 4 * t (k - 1) ^ 2)) / 2) := rfl

/-- Unfolding equivalence for `IsConditionT`. -/
@[simp, grind =]
theorem isConditionT_iff {t : ℕ → ℝ} :
    IsConditionT t ↔
      t 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k →
        t (k - 1) < t k ∧ t k < (1 + Real.sqrt (1 + 4 * t (k - 1) ^ 2)) / 2 := Iff.rfl

/-- Auxiliary sequence $\alpha_k = \frac{-t_k^2 + t_k + t_{k-1}^2}{t_{k-1}^2}$. -/
def alphaSeq (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  (-t k ^ 2 + t k + t (k - 1) ^ 2) / t (k - 1) ^ 2

/-- Definitional unfolding of `alphaSeq`. -/
theorem alphaSeq_def (t : ℕ → ℝ) (k : ℕ) :
    alphaSeq t k = (-t k ^ 2 + t k + t (k - 1) ^ 2) / t (k - 1) ^ 2 := rfl

namespace IsConditionT

/-- Initial value `t 0 = 1`. -/
theorem zero_eq {t : ℕ → ℝ} (ht : IsConditionT t) : t 0 = 1 := ht.1

/-- Strict step growth `t k < t (k + 1)` for all `k : ℕ`. -/
theorem lt_succ {t : ℕ → ℝ} (ht : IsConditionT t) (k : ℕ) : t k < t (k + 1) :=
  (ht.2 (k + 1) (Nat.le_add_left 1 k)).1

/-- Strict upper bound `t (k + 1) < (1 + √(1 + 4 t k ^ 2)) / 2` for all `k : ℕ`. -/
theorem succ_lt_sqrt {t : ℕ → ℝ} (ht : IsConditionT t) (k : ℕ) :
    t (k + 1) < (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2 :=
  (ht.2 (k + 1) (Nat.le_add_left 1 k)).2

/-- Strict monotonicity of `t` under `IsConditionT`. -/
theorem strictMono {t : ℕ → ℝ} (ht : IsConditionT t) : StrictMono t :=
  strictMono_nat_of_lt_succ ht.lt_succ

/-- Lower bound `1 ≤ t k` for all `k : ℕ`. -/
theorem one_le {t : ℕ → ℝ} (ht : IsConditionT t) (k : ℕ) : 1 ≤ t k :=
  ht.zero_eq ▸ ht.strictMono.monotone (Nat.zero_le k)

/-- Strict lower bound `1 < t k` for all `k ≥ 1`. -/
theorem one_lt {t : ℕ → ℝ} (ht : IsConditionT t) {k : ℕ} (hk : 1 ≤ k) : 1 < t k :=
  ht.zero_eq ▸ ht.strictMono (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))

/-- Strict positivity `0 < t k` for all `k : ℕ`. -/
theorem pos {t : ℕ → ℝ} (ht : IsConditionT t) (k : ℕ) : 0 < t k :=
  zero_lt_one.trans_le (ht.one_le k)

/-- Nonvanishing `t k ≠ 0` for all `k : ℕ`. -/
theorem ne_zero {t : ℕ → ℝ} (ht : IsConditionT t) (k : ℕ) : t k ≠ 0 :=
  (ht.pos k).ne'

/-- Strict positivity `-t k ^ 2 + t k + t (k - 1) ^ 2 > 0` for all `k ≥ 1`. -/
theorem quad_slack_pos {t : ℕ → ℝ} (ht : IsConditionT t) {k : ℕ} (hk : 1 ≤ k) :
    0 < -t k ^ 2 + t k + t (k - 1) ^ 2 := by
  have hub := (ht.2 k hk).2
  have h1 : 2 * t k - 1 < Real.sqrt (1 + 4 * t (k - 1) ^ 2) := by linarith
  have h1_pos : 0 < 2 * t k - 1 := by linarith [ht.one_lt hk]
  have hsqrt_pos : 0 < Real.sqrt (1 + 4 * t (k - 1) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsq : (2 * t k - 1) ^ 2 < 1 + 4 * t (k - 1) ^ 2 := by
    calc (2 * t k - 1) ^ 2 < Real.sqrt (1 + 4 * t (k - 1) ^ 2) ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos h1_pos, abs_of_pos hsqrt_pos]; exact h1)
      _ = 1 + 4 * t (k - 1) ^ 2 := Real.sq_sqrt (by positivity)
  linarith

/-- Strict positivity `0 < t k ^ 2 - t k` for all `k ≥ 1`. -/
theorem sq_sub_pos {t : ℕ → ℝ} (ht : IsConditionT t) {k : ℕ} (hk : 1 ≤ k) :
    0 < t k ^ 2 - t k := by
  nlinarith [ht.one_lt hk]

/-- `0 < alphaSeq t k` for all `k ≥ 1`. -/
theorem alphaSeq_pos {t : ℕ → ℝ} (ht : IsConditionT t) {k : ℕ} (hk : 1 ≤ k) :
    0 < alphaSeq t k :=
  div_pos (ht.quad_slack_pos hk) (sq_pos_of_pos (ht.pos (k - 1)))

/-- `alphaSeq t k < 1` for all `k ≥ 1`. -/
theorem alphaSeq_lt_one {t : ℕ → ℝ} (ht : IsConditionT t) {k : ℕ} (hk : 1 ≤ k) :
    alphaSeq t k < 1 := by
  rw [alphaSeq_def, div_lt_one (sq_pos_of_pos (ht.pos (k - 1)))]
  linarith [ht.sq_sub_pos hk]

/-- Exact formula `1 - alphaSeq t k = (t k ^ 2 - t k) / t (k - 1) ^ 2` for `k ≥ 1`. -/
theorem one_sub_alphaSeq_eq {t : ℕ → ℝ} (ht : IsConditionT t) {k : ℕ} (_hk : 1 ≤ k) :
    1 - alphaSeq t k = (t k ^ 2 - t k) / t (k - 1) ^ 2 := by
  have hne : t (k - 1) ≠ 0 := ht.ne_zero (k - 1)
  rw [alphaSeq_def]
  field_simp
  ring

/-- When `t k → +∞`, `t k / t (k - 1) → 1`. -/
theorem tendsto_div_prev_one {t : ℕ → ℝ} (ht : IsConditionT t) (htop : Tendsto t atTop atTop) :
    Tendsto (fun k ↦ t k / t (k - 1)) atTop (𝓝 1) := by
  have htop_prev : Tendsto (fun k ↦ t (k - 1)) atTop atTop :=
    htop.comp (tendsto_sub_atTop_nat 1)
  have hsq_prev : Tendsto (fun k ↦ t (k - 1) ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_self_pow₀ (ht.one_le (k - 1)) two_ne_zero) htop_prev
  have hupper : Tendsto (fun k ↦ 1 / (2 * t (k - 1)) +
      Real.sqrt (1 + 1 / (4 * t (k - 1) ^ 2))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k ↦ 1 / (2 * t (k - 1))) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (htop_prev.const_mul_atTop zero_lt_two)
    have h2 : Tendsto (fun k ↦ 1 + 1 / (4 * t (k - 1) ^ 2)) atTop (𝓝 1) := by
      have hsq : Tendsto (fun k ↦ 4 * t (k - 1) ^ 2) atTop atTop :=
        hsq_prev.const_mul_atTop (by norm_num)
      have hdiv0 : Tendsto (fun k ↦ 1 / (4 * t (k - 1) ^ 2)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsq
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0
    have h3 : Tendsto (fun k ↦ Real.sqrt (1 + 1 / (4 * t (k - 1) ^ 2))) atTop (𝓝 (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp h2
    rw [Real.sqrt_one] at h3
    simpa using h1.add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos := ht.pos (k - 1)
    rw [one_le_div hpos]
    exact (ht.2 k hk).1.le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos := ht.pos (k - 1)
    have hne := hpos.ne'
    have hub := (ht.2 k hk).2
    have hsqrt_eq : Real.sqrt (1 + 4 * t (k - 1) ^ 2) =
        2 * t (k - 1) * Real.sqrt (1 + 1 / (4 * t (k - 1) ^ 2)) := by
      have harg : 1 + 4 * t (k - 1) ^ 2 =
          (2 * t (k - 1)) ^ 2 * (1 + 1 / (4 * t (k - 1) ^ 2)) := by
        field_simp
        ring
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    calc t k / t (k - 1) ≤ ((1 + Real.sqrt (1 + 4 * t (k - 1) ^ 2)) / 2) / t (k - 1) := by
          gcongr
      _ = 1 / (2 * t (k - 1)) + Real.sqrt (1 + 1 / (4 * t (k - 1) ^ 2)) := by
          rw [hsqrt_eq]
          field_simp

/-- When `t k → +∞`, the inertial coefficient `(t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2 → 1`. -/
theorem tendsto_inertial_one {t : ℕ → ℝ} (ht : IsConditionT t) (htop : Tendsto t atTop atTop) :
    Tendsto (fun k ↦ (t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2) atTop (𝓝 1) := by
  have htop_prev : Tendsto (fun k ↦ t (k - 1)) atTop atTop :=
    htop.comp (tendsto_sub_atTop_nat 1)
  have h1 : Tendsto (fun k ↦ t k / t (k - 1) - 1 / t (k - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k ↦ 1 / t (k - 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop_prev
    simpa using (ht.tendsto_div_prev_one htop).sub hinv
  have h2 : Tendsto (fun k ↦ 1 - 1 / t (k - 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun k ↦ 1 / t (k - 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop_prev
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hmul : Tendsto (fun k ↦ (t k / t (k - 1) - 1 / t (k - 1)) * (1 - 1 / t (k - 1)))
      atTop (𝓝 1) := by
    simpa using h1.mul h2
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hne := ht.ne_zero (k - 1)
  field_simp

/-- When `t k → +∞`, the Tikhonov coefficient
`(-t k ^ 2 + t k + t (k - 1) ^ 2) / (t (k - 1) ^ 2 * t k) → 0`. -/
theorem tendsto_tikhonov_zero {t : ℕ → ℝ} (ht : IsConditionT t) (htop : Tendsto t atTop atTop) :
    Tendsto (fun k ↦ (-t k ^ 2 + t k + t (k - 1) ^ 2) / (t (k - 1) ^ 2 * t k)) atTop (𝓝 0) := by
  have htop_prev : Tendsto (fun k ↦ t (k - 1)) atTop atTop :=
    htop.comp (tendsto_sub_atTop_nat 1)
  have hsq_prev : Tendsto (fun k ↦ t (k - 1) ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_self_pow₀ (ht.one_le (k - 1)) two_ne_zero) htop_prev
  have hdiv := ht.tendsto_div_prev_one htop
  have h1 : Tendsto (fun k ↦ -(t k / t (k - 1)) * (1 / t (k - 1))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k ↦ 1 / t (k - 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop_prev
    simpa using hdiv.neg.mul hinv
  have h2 : Tendsto (fun k ↦ 1 / t (k - 1) ^ 2) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsq_prev
  have h3 : Tendsto (fun k ↦ 1 / t k) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop htop
  have hsum : Tendsto (fun k ↦ -(t k / t (k - 1)) * (1 / t (k - 1)) +
      1 / t (k - 1) ^ 2 + 1 / t k) atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hne1 := ht.ne_zero (k - 1)
  have hne2 := ht.ne_zero k
  field_simp

end IsConditionT

end ConditionT

/-! ### Algorithm `(TIREPROG)` and polynomial parameter schedules `(TIREPROG-p)` -/

section AlgorithmDefs

/-- Extrapolation step `y_k` of `(TIREPROG)`:
`y_k = x_k + ((t_k - 1)(t_{k-1} - 1) / t_{k-1}^2)(x_k - x_{k-1}) -`
`((-t_k^2 + t_k + t_{k-1}^2) / (t_{k-1}^2 t_k)) x_k`. -/
def tireprogStepY {H : Type*} [AddCommGroup H] [Module ℝ H] (t : ℕ → ℝ) (xPrev xCurr : H)
    (k : ℕ) : H :=
  xCurr + ((t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2) • (xCurr - xPrev) -
    ((-t k ^ 2 + t k + t (k - 1) ^ 2) / (t (k - 1) ^ 2 * t k)) • xCurr

/-- Defining formula for `tireprogStepY`. -/
theorem tireprogStepY_def {H : Type*} [AddCommGroup H] [Module ℝ H] (t : ℕ → ℝ)
    (xPrev xCurr : H) (k : ℕ) :
    tireprogStepY t xPrev xCurr k =
      xCurr + ((t k - 1) * (t (k - 1) - 1) / t (k - 1) ^ 2) • (xCurr - xPrev) -
        ((-t k ^ 2 + t k + t (k - 1) ^ 2) / (t (k - 1) ^ 2 * t k)) • xCurr := rfl

/-- Proximal-gradient step `x_{k+1} = prox_{s f}(y_k - s ∇g(y_k) - s ε_k y_k)` of `(TIREPROG)`. -/
def tireprogStepX {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (gradG : H → H)
    (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (k : ℕ) (y : H) : H :=
  TauCeti.proxGradStep (fun z ↦ gradG z + ε k • z) f (Real.toNNReal s) y

/-- Defining formula for `tireprogStepX`. -/
theorem tireprogStepX_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (gradG : H → H)
    (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (k : ℕ) (y : H) :
    tireprogStepX gradG f s ε k y =
      TauCeti.proxGradStep (fun z ↦ gradG z + ε k • z) f (Real.toNNReal s) y := rfl

/-- Predicate stating that `(x, y)` is a trajectory generated by Algorithm `(TIREPROG)` for all
`k ≥ 1`. -/
def IsTireprogSeq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (t : ℕ → ℝ)
    (gradG : H → H) (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (x y : ℕ → H) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    y k = tireprogStepY t (x (k - 1)) (x k) k ∧
      x (k + 1) = tireprogStepX gradG f s ε k (y k)

/-- Definitional unfolding of `IsTireprogSeq`. -/
theorem isTireprogSeq_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (t : ℕ → ℝ)
    (gradG : H → H) (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (x y : ℕ → H) :
    IsTireprogSeq t gradG f s ε x y =
      (∀ k : ℕ, 1 ≤ k →
        y k = tireprogStepY t (x (k - 1)) (x k) k ∧
          x (k + 1) = tireprogStepX gradG f s ε k (y k)) := rfl

/-- Unfolding equivalence for `IsTireprogSeq`. -/
@[simp, grind =]
theorem isTireprogSeq_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {t : ℕ → ℝ}
    {gradG : H → H} {f : H → EReal} {s : ℝ} {ε : ℕ → ℝ} {x y : ℕ → H} :
    IsTireprogSeq t gradG f s ε x y ↔
      ∀ k : ℕ, 1 ≤ k →
        y k = tireprogStepY t (x (k - 1)) (x k) k ∧
          x (k + 1) = tireprogStepX gradG f s ε k (y k) := Iff.rfl

/-- Canonical state recursion `(x_k, x_{k+1})` starting from initial points `x₀, x₁ : H`. -/
def tireprogState {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (t : ℕ → ℝ)
    (gradG : H → H) (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (x₀ x₁ : H) : ℕ → H × H
  | 0 => (x₀, x₁)
  | k + 1 =>
    let st := tireprogState t gradG f s ε x₀ x₁ k
    let yk := tireprogStepY t st.1 st.2 (k + 1)
    (st.2, tireprogStepX gradG f s ε (k + 1) yk)

/-- Primal iterate sequence `(x_k)_{k ≥ 0}` generated by `(TIREPROG)` from `x₀, x₁ : H`. -/
def tireprogX {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (t : ℕ → ℝ) (gradG : H → H)
    (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  (tireprogState t gradG f s ε x₀ x₁ k).1

/-- Extrapolated sequence `(y_k)_{k ≥ 0}` generated by `(TIREPROG)` from `x₀, x₁ : H`. -/
def tireprogY {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (t : ℕ → ℝ) (gradG : H → H)
    (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (x₀ x₁ : H) (k : ℕ) : H :=
  tireprogStepY t (tireprogX t gradG f s ε x₀ x₁ (k - 1))
    (tireprogX t gradG f s ε x₀ x₁ k) k

@[simp, grind =]
theorem tireprogX_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (t : ℕ → ℝ)
    (gradG : H → H) (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (x₀ x₁ : H) :
    tireprogX t gradG f s ε x₀ x₁ 0 = x₀ := rfl

@[simp, grind =]
theorem tireprogX_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (t : ℕ → ℝ)
    (gradG : H → H) (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (x₀ x₁ : H) :
    tireprogX t gradG f s ε x₀ x₁ 1 = x₁ := rfl

/-- Defining formula for `tireprogY`. -/
theorem tireprogY_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (t : ℕ → ℝ)
    (gradG : H → H) (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (x₀ x₁ : H) (k : ℕ) :
    tireprogY t gradG f s ε x₀ x₁ k =
      tireprogStepY t (tireprogX t gradG f s ε x₀ x₁ (k - 1))
        (tireprogX t gradG f s ε x₀ x₁ k) k := rfl

/-- The canonical sequences `(tireprogX, tireprogY)` satisfy `IsTireprogSeq`. -/
theorem isTireprogSeq_tireprog {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (t : ℕ → ℝ)
    (gradG : H → H) (f : H → EReal) (s : ℝ) (ε : ℕ → ℝ) (x₀ x₁ : H) :
    IsTireprogSeq t gradG f s ε (tireprogX t gradG f s ε x₀ x₁)
      (tireprogY t gradG f s ε x₀ x₁) := by
  have hshift : ∀ m : ℕ,
      (tireprogState t gradG f s ε x₀ x₁ (m + 1)).1 =
        (tireprogState t gradG f s ε x₀ x₁ m).2 := fun _ ↦ rfl
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨rfl, ?_⟩
  simp only [tireprogX, tireprogY, Nat.add_sub_cancel, hshift]
  rfl

/-- Polynomial weight schedule `t_k = (a k + 1)^q` used in `(TIREPROG-p)`. -/
def polyWeight (a q : ℝ) (k : ℕ) : ℝ :=
  (a * (k : ℝ) + 1) ^ q

/-- Definitional unfolding of `polyWeight`. -/
theorem polyWeight_def (a q : ℝ) (k : ℕ) : polyWeight a q k = (a * (k : ℝ) + 1) ^ q := rfl

/-- Polynomial Tikhonov regularization schedule `ε_k = c / k^p` used in `(TIREPROG-p)`. -/
def polyTikhonov (c p : ℝ) (k : ℕ) : ℝ :=
  c / (k : ℝ) ^ p

/-- Definitional unfolding of `polyTikhonov`. -/
theorem polyTikhonov_def (c p : ℝ) (k : ℕ) : polyTikhonov c p k = c / (k : ℝ) ^ p := rfl

/-- For `1 / 2 ≤ q ≤ 1` and `0 < a ≤ 1 / (2 * q)`, the polynomial sequence
`t_k = (a k + 1)^q` satisfies condition `(T)`. -/
theorem isConditionT_polyWeight {a q : ℝ} (hq1 : 1 / 2 ≤ q) (hq2 : q ≤ 1) (ha1 : 0 < a)
    (ha2 : a ≤ 1 / (2 * q)) : IsConditionT (polyWeight a q) := by
  have hq_pos : 0 < q := by linarith
  refine ⟨by simp [polyWeight_def], fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have hprev_eq : a * ((k - 1 : ℕ) : ℝ) + 1 = a * (k : ℝ) + 1 - a := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  have hprev_pos : 0 < a * ((k - 1 : ℕ) : ℝ) + 1 := by positivity
  have hcurr_pos : 0 < a * (k : ℝ) + 1 := by positivity
  refine ⟨?_, ?_⟩
  · simp only [polyWeight_def]
    refine Real.rpow_lt_rpow hprev_pos.le ?_ hq_pos
    rw [hprev_eq]
    linarith
  · have hslack : 0 < -(polyWeight a q k) ^ 2 + polyWeight a q k +
        (polyWeight a q (k - 1)) ^ 2 := by
      simp only [polyWeight_def]
      rw [← Real.rpow_natCast ((a * (k : ℝ) + 1) ^ q) 2, ← Real.rpow_mul hcurr_pos.le,
        ← Real.rpow_natCast ((a * ((k - 1 : ℕ) : ℝ) + 1) ^ q) 2, ← Real.rpow_mul hprev_pos.le]
      simp only [Nat.cast_ofNat]
      rcases hq1.eq_or_lt with rfl | hq_gt
      · have ha_le_one : a ≤ 1 := by linarith
        have hroot_gt_one : 1 < (a * (k : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
          Real.one_lt_rpow (by linarith [mul_pos ha1 hk_pos]) (by norm_num)
        rw [show (1 : ℝ) / 2 * 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one, hprev_eq]
        linarith
      · set u : ℝ := a * (k : ℝ) + 1 - a
        set v : ℝ := a * (k : ℝ) + 1
        have hu_pos : 0 < u := by dsimp only [u]; linarith [hprev_eq, hprev_pos]
        have hv_gt_one : 1 < v := by dsimp only [v]; linarith [mul_pos ha1 hk_pos]
        have huv : u ≤ v := by dsimp only [u, v]; linarith
        have hq2_sub_pos : 0 < q * 2 - 1 := by linarith
        have hle_mvt := image_le_of_deriv_right_le_deriv_boundary
          (f := fun z : ℝ ↦ z ^ (q * 2))
          (f' := fun z : ℝ ↦ q * 2 * z ^ (q * 2 - 1))
          (B := fun z : ℝ ↦ u ^ (q * 2) + q * 2 * v ^ (q * 2 - 1) * (z - u))
          (B' := fun _ : ℝ ↦ q * 2 * v ^ (q * 2 - 1))
          (fun z hz ↦ ((Real.hasDerivAt_rpow_const
            (Or.inl (hu_pos.trans_le hz.1).ne')).continuousAt.continuousWithinAt))
          (fun z hz ↦ ((Real.hasDerivAt_rpow_const
            (Or.inl (hu_pos.trans_le hz.1).ne')).hasDerivWithinAt))
          (by simp)
          (fun z _ ↦ (by fun_prop : Continuous fun w : ℝ ↦
            u ^ (q * 2) + q * 2 * v ^ (q * 2 - 1) * (w - u)).continuousWithinAt)
          (fun z _ ↦ by
            have hd : HasDerivAt (fun w : ℝ ↦ u ^ (q * 2) + q * 2 * v ^ (q * 2 - 1) * (w - u))
                (q * 2 * v ^ (q * 2 - 1)) z := by
              simpa [mul_one] using
                (((hasDerivAt_id z).sub_const u).const_mul (q * 2 * v ^ (q * 2 - 1))).const_add
                  (u ^ (q * 2))
            exact hd.hasDerivWithinAt)
          (fun z hz ↦ by
            have hpow : z ^ (q * 2 - 1) ≤ v ^ (q * 2 - 1) :=
              Real.rpow_le_rpow (hu_pos.trans_le hz.1).le hz.2.le hq2_sub_pos.le
            exact mul_le_mul_of_nonneg_left hpow (by positivity))
          (right_mem_Icc.2 huv)
        have hsub_eq : v - u = a := by dsimp only [u, v]; ring
        rw [hsub_eq] at hle_mvt
        have haq2_le : a * (q * 2) ≤ 1 := by
          have hle := mul_le_mul_of_nonneg_right ha2 (by positivity : 0 ≤ 2 * q)
          rw [one_div_mul_cancel (by positivity : 2 * q ≠ 0)] at hle
          linarith
        rw [hprev_eq]
        change 0 < -(v ^ (q * 2)) + v ^ q + u ^ (q * 2)
        rcases hq2.eq_or_lt with rfl | hq_lt
        · have hv2 : v ^ ((1 : ℝ) * 2) = v ^ 2 := by norm_num
          have hu2 : u ^ ((1 : ℝ) * 2) = u ^ 2 := by norm_num
          have hv1 : v ^ (1 : ℝ) = v := Real.rpow_one v
          rw [hv2, hu2, hv1]
          dsimp only [u]
          nlinarith [sq_pos_of_pos ha1]
        · have hpow_lt_q : v ^ (q * 2 - 1) < v ^ q :=
            Real.rpow_lt_rpow_of_exponent_lt hv_gt_one (by linarith)
          have hterm_lt : q * 2 * v ^ (q * 2 - 1) * a < v ^ q := by
            calc q * 2 * v ^ (q * 2 - 1) * a
                = (a * (q * 2)) * v ^ (q * 2 - 1) := by ring
              _ ≤ 1 * v ^ (q * 2 - 1) := mul_le_mul_of_nonneg_right haq2_le
                  (Real.rpow_nonneg (zero_le_one.trans hv_gt_one.le) _)
              _ = v ^ (q * 2 - 1) := one_mul _
              _ < v ^ q := hpow_lt_q
          linarith
    have hprev_sq_pos : 0 < 4 * (polyWeight a q (k - 1)) ^ 2 := by
      have : 0 < polyWeight a q (k - 1) := Real.rpow_pos_of_pos hprev_pos q
      positivity
    have hsqrt_gt : 2 * polyWeight a q k - 1 <
        Real.sqrt (1 + 4 * (polyWeight a q (k - 1)) ^ 2) := by
      have hsq_lt : (2 * polyWeight a q k - 1) ^ 2 < 1 + 4 * (polyWeight a q (k - 1)) ^ 2 := by
        linarith
      exact Real.lt_sqrt_of_sq_lt hsq_lt
    linarith

/-- Exact algebraic simplification of `tireprogStepY` for the special case `q = 1, a = 1 / 2`
(`(TIREPROG-spec)`). -/
theorem tireprogStepY_polyWeight_half_one {H : Type*} [AddCommGroup H] [Module ℝ H]
    (xPrev xCurr : H) {k : ℕ} (hk : 1 ≤ k) :
    tireprogStepY (polyWeight (1 / 2) 1) xPrev xCurr k =
      xCurr + (((k : ℝ) - 1) * (k : ℝ) / ((k : ℝ) + 1) ^ 2) • (xCurr - xPrev) -
        (2 / (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2))) • xCurr := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  have ht_k : polyWeight (1 / 2) 1 k = ((k : ℝ) + 2) / 2 := by
    simp only [polyWeight_def, Real.rpow_one]
    ring
  have ht_prev : polyWeight (1 / 2) 1 (k - 1) = ((k : ℝ) + 1) / 2 := by
    simp only [polyWeight_def, Real.rpow_one, Nat.cast_sub hk, Nat.cast_one]
    ring
  rw [tireprogStepY_def, ht_k, ht_prev]
  congr 1
  · congr 2
    field_simp
    ring
  · congr 1
    field_simp
    ring

end AlgorithmDefs

end Papers.arxiv_2407_10350
