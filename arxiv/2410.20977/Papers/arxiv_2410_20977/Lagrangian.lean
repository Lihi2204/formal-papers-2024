module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, Monika Syga,
   "Primal-dual algorithm for weakly convex functions under sharpness conditions",
   arXiv:2410.20977, https://arxiv.org/abs/2410.20977v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2410_20977.Preliminaries

import PaperLib.Analysis.Variational.MoreauDecomposition
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Section 3 (Part 1): Composite Primal-Dual Lagrangian, Lemma 1, and Saddle Point Set

Formalization of the composite primal-dual Lagrangian, primal-dual variational identities,
weak-convexity reduction, and saddle point set properties from Section 3 (`sec: pd-preliminary`) of
Bednarczuk, Tran, and Syga, *Primal-dual algorithm for weakly convex functions under sharpness
conditions* (`arXiv:2410.20977`).

## Main declarations

* `Papers.arxiv_2410_20977.lagrangian`: Lagrangian $\mathcal{L}(x, y) = f(x) + \langle Lx, y
  \rangle - g^*(y)$ extended cleanly off $\mathrm{dom}\,f \times \mathrm{dom}\,g^*$.
* `Papers.arxiv_2410_20977.iSup_lagrangian_eq_primal`,
  `Papers.arxiv_2410_20977.iInf_lagrangian_eq_dual`: primal-dual variational equivalences.
* `Papers.arxiv_2410_20977.lemma1_weaklyConvex_reduction`: reduction of a doubly weakly convex
  composite problem to a weakly convex plus convex composite problem.
* `Papers.arxiv_2410_20977.saddlePointSet`,
  `Papers.arxiv_2410_20977.mem_saddlePointSet_lagrangian_effDom`,
  `Papers.arxiv_2410_20977.isClosed_saddlePointSet_lagrangian`: saddle point set on
  `WithLp 2 (X × Y)`, effective-domain membership, and closedness.

## Source correspondence

* Equations (3)–(5) (`main.tex:428-448`): `lagrangian`, `iSup_lagrangian_eq_primal`,
  `iInf_lagrangian_eq_dual`.
* Lemma 1 (`main.tex:452-486`): `lemma1_weaklyConvex_reduction`.
* Equation (6) (`main.tex:517-520`): `saddlePointSet`, `isClosed_saddlePointSet_lagrangian`.

## Formalization Notes

None for these declarations.
-/

@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

/-! ### Lagrangian, primal-dual equivalences, and weak-convexity reduction -/

section Lagrangian

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Extended Lagrangian `ℒ(x, y) = f(x) + ⟪L x, y⟫ - g⋆(y)`, set to `⊤` when `f x = ⊤` so that
`⊤ - ⊤` never produces `⊥` outside `effDom f × effDom g⋆`. -/
def lagrangian (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (x : X) (y : Y) : EReal :=
  if f x = ⊤ then ⊤ else f x + (⟪L x, y⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ Y) g y

/-- Definitional formula for `lagrangian`. -/
theorem lagrangian_def (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (x : X) (y : Y) :
    lagrangian f g L x y =
      if f x = ⊤ then ⊤ else
        f x + (⟪L x, y⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ Y) g y :=
  rfl

/-- Evaluation of `lagrangian` when `f x = ⊤`. -/
@[simp, grind =]
theorem lagrangian_of_eq_top {f : X → EReal} (g : Y → EReal) (L : X →L[ℝ] Y) {x : X}
    (hx : f x = ⊤) (y : Y) :
    lagrangian f g L x y = ⊤ := by
  simp [lagrangian_def, hx]

/-- Evaluation of `lagrangian` when `f x ≠ ⊤`. -/
@[simp, grind =]
theorem lagrangian_of_ne_top {f : X → EReal} (g : Y → EReal) (L : X →L[ℝ] Y) {x : X}
    (hx : f x ≠ ⊤) (y : Y) :
    lagrangian f g L x y =
      f x + (⟪L x, y⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ Y) g y := by
  simp [lagrangian_def, hx]

/-- When `g` is proper, `lagrangian f g L x y ≠ ⊤` whenever `f x ≠ ⊤`. -/
theorem lagrangian_ne_top_of_ne_top {f : X → EReal} {g : Y → EReal} (hg : TauCeti.IsProper g)
    (L : X →L[ℝ] Y) {x : X} (hx : f x ≠ ⊤) (y : Y) :
    lagrangian f g L x y ≠ ⊤ := by
  rw [lagrangian_of_ne_top g L hx y]
  obtain ⟨y₀, hy₀⟩ := hg.exists_ne_top
  have hgc_bot : TauCeti.fenchelConjugate (innerₗ Y) g y ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hy₀ y
  have hadd : f x + (⟪L x, y⟫_ℝ : EReal) ≠ ⊤ := EReal.add_ne_top hx (EReal.coe_ne_top _)
  rw [sub_eq_add_neg]
  exact EReal.add_ne_top hadd (by rwa [ne_eq, EReal.neg_eq_top_iff])

/-- When `∀ z, f z ≠ ⊥` and `g⋆ y ≠ ⊤`, `lagrangian f g L x y ≠ ⊥`. -/
theorem lagrangian_ne_bot_of_ne_top {f : X → EReal} (hf_bot : ∀ z, f z ≠ ⊥)
    {g : Y → EReal} (L : X →L[ℝ] Y) (x : X) {y : Y}
    (hy : TauCeti.fenchelConjugate (innerₗ Y) g y ≠ ⊤) :
    lagrangian f g L x y ≠ ⊥ := by
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · simp [hxt]
  · rw [lagrangian_of_ne_top g L hxt y, sub_eq_add_neg, EReal.add_ne_bot_iff]
    refine ⟨?_, ?_⟩
    · rw [EReal.add_ne_bot_iff]; exact ⟨hf_bot x, EReal.coe_ne_bot _⟩
    · rwa [ne_eq, EReal.neg_eq_bot_iff]

/-- Primal representation of the Lagrangian supremum: for proper lower semicontinuous convex `g`
on a Hilbert space `Y` and `f` avoiding `⊥`, `⨆ y : Y, lagrangian f g L x y = f x + g (L x)`. -/
theorem iSup_lagrangian_eq_primal [CompleteSpace Y] {f : X → EReal} (hf_bot : ∀ z, f z ≠ ⊥)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) (x : X) :
    (⨆ y : Y, lagrangian f g L x y) = f x + g (L x) := by
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · rw [hxt, EReal.top_add_of_ne_bot (hg_prop.ne_bot (L x))]
    simp [lagrangian_of_eq_top g L hxt]
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal hxt (hf_bot x)).symm⟩
    have hbiconj : TauCeti.fenchelConjugate (innerₗ Y)
        (TauCeti.fenchelConjugate (innerₗ Y) g) (L x) = g (L x) := by
      have h :=
        TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg_conv hg_lsc hg_prop.ne_bot
      exact congrFun h (L x)
    calc (⨆ y : Y, lagrangian f g L x y)
        = ⨆ y : Y, ((r : EReal) + ((⟪L x, y⟫_ℝ : EReal) -
            TauCeti.fenchelConjugate (innerₗ Y) g y)) := by
          refine iSup_congr fun y ↦ ?_
          rw [lagrangian_of_ne_top g L hxt y, hr, add_sub_assoc]
      _ = (r : EReal) + ⨆ y : Y, ((⟪L x, y⟫_ℝ : EReal) -
            TauCeti.fenchelConjugate (innerₗ Y) g y) := by
          have hshift := EReal.iSup_sub_coe
            (fun y : Y ↦ ((⟪L x, y⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ Y) g y)) (-r)
          have hsub_add (a : EReal) : a - ((-r : ℝ) : EReal) = a + (r : EReal) := by
            rw [EReal.coe_neg, sub_eq_add_neg, neg_neg]
          simp_rw [hsub_add] at hshift
          rw [add_comm (r : EReal), ← hshift]
          exact iSup_congr fun y ↦ add_comm _ _
      _ = (r : EReal) + g (L x) := by
          rw [← hbiconj, fenchelConjugate_innerₗ_eq_iSup]
      _ = f x + g (L x) := by rw [hr]

/-- Dual representation of the Lagrangian infimum: for proper `f` and `g`,
`⨅ x : X, lagrangian f g L x y = -f⋆(-L† y) - g⋆(y)`. -/
theorem iInf_lagrangian_eq_dual [CompleteSpace X] [CompleteSpace Y]
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (L : X →L[ℝ] Y) (y : Y) :
    (⨅ x : X, lagrangian f g L x y) =
      -TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y)) -
        TauCeti.fenchelConjugate (innerₗ Y) g y := by
  set gsy := TauCeti.fenchelConjugate (innerₗ Y) g y
  have hgsy_bot : gsy ≠ ⊥ := by
    obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ y
  rcases eq_or_ne gsy ⊤ with htop | htop
  · obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
    have hinf_bot : (⨅ x : X, lagrangian f g L x y) = ⊥ := by
      rw [eq_bot_iff]
      refine iInf_le_of_le x₀ ?_
      rw [lagrangian_of_ne_top g L hx₀ y]
      change f x₀ + (⟪L x₀, y⟫_ℝ : EReal) - gsy ≤ ⊥
      rw [htop, EReal.sub_top]
    change (⨅ x : X, lagrangian f g L x y) = _ - gsy
    rw [hinf_bot, htop, EReal.sub_top]
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, gsy = s := ⟨gsy.toReal, (EReal.coe_toReal htop hgsy_bot).symm⟩
    have hlhs : (⨅ x : X, lagrangian f g L x y) =
        (⨅ x : X, (f x + (⟪L x, y⟫_ℝ : EReal))) - (s : EReal) := by
      rw [← EReal.iInf_sub_coe (fun x : X ↦ f x + (⟪L x, y⟫_ℝ : EReal)) s]
      refine iInf_congr fun x ↦ ?_
      rcases eq_or_ne (f x) ⊤ with hxt | hxt
      · simp [hxt]
      · rw [lagrangian_of_ne_top g L hxt y]
        change f x + (⟪L x, y⟫_ℝ : EReal) - gsy = _
        rw [hs]
    have hneg : -TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y)) =
        ⨅ x : X, (f x + (⟪L x, y⟫_ℝ : EReal)) := by
      have hneg_iSup :
          -(⨆ x : X, ((⟪-(ContinuousLinearMap.adjoint L y), x⟫_ℝ : EReal) - f x)) =
            ⨅ x : X, -(((⟪-(ContinuousLinearMap.adjoint L y), x⟫_ℝ : EReal) - f x)) :=
        le_antisymm
          (le_iInf fun x ↦ EReal.neg_le_neg_iff.2
            (le_iSup (fun x : X ↦ ((⟪-(ContinuousLinearMap.adjoint L y), x⟫_ℝ : EReal) - f x)) x))
          (EReal.le_neg.1 (iSup_le fun x ↦ EReal.le_neg.2
            (iInf_le (fun x : X ↦ -(((⟪-(ContinuousLinearMap.adjoint L y), x⟫_ℝ : EReal) - f x)))
              x)))
      rw [fenchelConjugate_innerₗ_eq_iSup, hneg_iSup]
      refine iInf_congr fun x ↦ ?_
      rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, EReal.neg_coe_sub,
        EReal.coe_neg, sub_eq_add_neg, neg_neg, real_inner_comm (L x) y]
    change (⨅ x : X, lagrangian f g L x y) = _ - gsy
    rw [hlhs, hneg, ← hs]

private lemma norm_affine_combo_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ‖lam • x + (1 - lam) • y‖ ^ 2 =
      lam * ‖x‖ ^ 2 + (1 - lam) * ‖y‖ ^ 2 - lam * (1 - lam) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_sub_sq_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (sub_nonneg.mpr h1), real_inner_smul_left, real_inner_smul_right, mul_pow,
    mul_pow]
  ring

private lemma convexOn_opNorm_sq_sub_norm_sq (L : X →L[ℝ] Y) :
    ConvexOn ℝ Set.univ (fun x : X ↦ ‖L‖ ^ 2 * ‖x‖ ^ 2 - ‖L x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid (u v : X) :
      (‖L‖ ^ 2 * ‖a • u + b • v‖ ^ 2 - ‖L (a • u + b • v)‖ ^ 2) -
        (a * (‖L‖ ^ 2 * ‖u‖ ^ 2 - ‖L u‖ ^ 2) + b * (‖L‖ ^ 2 * ‖v‖ ^ 2 - ‖L v‖ ^ 2)) =
      -(a * b) * (‖L‖ ^ 2 * ‖u - v‖ ^ 2 - ‖L (u - v)‖ ^ 2) := by
    have h1 : a ≤ 1 := by linarith
    have hba : 1 - a = b := by linarith
    have hp1 := norm_affine_combo_sq u v ha h1
    have hp2 : ‖L (a • u + b • v)‖ ^ 2 =
        a * ‖L u‖ ^ 2 + b * ‖L v‖ ^ 2 - a * b * ‖L (u - v)‖ ^ 2 := by
      have hl : L (a • u + b • v) = a • L u + (1 - a) • L v := by
        rw [map_add, map_smul, map_smul, hba]
      have h := norm_affine_combo_sq (L u) (L v) ha h1
      rwa [← hl, hba, ← map_sub] at h
    rw [hba] at hp1
    rw [hp1, hp2]
    ring
  have hpos : 0 ≤ ‖L‖ ^ 2 * ‖x - y‖ ^ 2 - ‖L (x - y)‖ ^ 2 := by
    have hle := L.le_opNorm (x - y)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [mul_pow] at hsq
    linarith
  have hmul : 0 ≤ a * b * (‖L‖ ^ 2 * ‖x - y‖ ^ 2 - ‖L (x - y)‖ ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) hpos
  have he := hid x y
  dsimp only [smul_eq_mul]
  linarith

/-- Weak-convexity reduction for doubly weakly convex composite objectives: given proper lower
semicontinuous `ρ_f`-weakly convex `f`, proper lower semicontinuous `ρ_g`-weakly convex `g`, and
bounded linear `L : X →L[ℝ] Y`, setting `F x = f x - (ρ_g / 2) ‖L x‖²` and
`G y = g y + (ρ_g / 2) ‖y‖²` yields proper lsc `(ρ_f + ρ_g * ‖L‖²)`-weakly convex `F`, proper lsc
convex `G`, pointwise equality `F x + G (L x) = f x + g (L x)`, and matching Lagrangian primal
value. -/
theorem lemma1_weaklyConvex_reduction [CompleteSpace Y] {ρ_f ρ_g : ℝ}
    {f : X → EReal} {g : Y → EReal} (L : X →L[ℝ] Y)
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_wc : IsRhoWeaklyConvex ρ_f f)
    (hg_prop : TauCeti.IsProper g) (hg_lsc : LowerSemicontinuous g)
    (hg_wc : IsRhoWeaklyConvex ρ_g g) :
    let F : X → EReal := fun x ↦ f x - ((ρ_g / 2 * ‖L x‖ ^ 2 : ℝ) : EReal)
    let G : Y → EReal := fun y ↦ g y + ((ρ_g / 2 * ‖y‖ ^ 2 : ℝ) : EReal)
    TauCeti.IsProper F ∧ LowerSemicontinuous F ∧
      IsRhoWeaklyConvex (ρ_f + ρ_g * ‖L‖ ^ 2) F ∧
      TauCeti.IsProper G ∧ LowerSemicontinuous G ∧
      Convex ℝ {q : Y × ℝ | G q.1 ≤ q.2} ∧
      (∀ x : X, F x + G (L x) = f x + g (L x)) ∧
      (⨅ x : X, ⨆ y : Y, lagrangian F G L x y) = ⨅ x : X, (f x + g (L x)) := by
  intro F G
  have hF_prop : TauCeti.IsProper F := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun x ↦ ?_, ?_⟩
    · dsimp only [F]
      rcases eq_or_ne (f x) ⊤ with hxt | hxt
      · rw [hxt, EReal.top_sub_coe]; exact top_ne_bot
      · rw [← EReal.coe_toReal hxt (hf_prop.ne_bot x), ← EReal.coe_sub]; exact EReal.coe_ne_bot _
    · obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
      refine ⟨x₀, ?_⟩
      dsimp only [F]
      rw [← EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀), ← EReal.coe_sub]; exact EReal.coe_ne_top _
  have hF_lsc : LowerSemicontinuous F := by
    have hcont : Continuous (fun x : X ↦ ((-(ρ_g / 2 * ‖L x‖ ^ 2) : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp ((L.continuous.norm.pow 2).const_mul (ρ_g / 2)).neg
    have hadd : LowerSemicontinuous (fun x ↦ f x + ((-(ρ_g / 2 * ‖L x‖ ^ 2) : ℝ) : EReal)) :=
      hf_lsc.add' hcont.lowerSemicontinuous fun _ ↦
        EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
    simpa only [F, EReal.coe_neg, ← sub_eq_add_neg] using hadd
  have hF_wc : IsRhoWeaklyConvex (ρ_f + ρ_g * ‖L‖ ^ 2) F := by
    have hρ_tot : 0 ≤ ρ_f + ρ_g * ‖L‖ ^ 2 := by nlinarith [hf_wc.1, hg_wc.1, sq_nonneg ‖L‖]
    rw [isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq hρ_tot hF_prop.ne_bot]
    have hconv_f :=
      (isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq hf_wc.1 hf_prop.ne_bot).1 hf_wc
    have hconv_q :=
      (convexOn_opNorm_sq_sub_norm_sq L).smul (by linarith [hg_wc.1] : 0 ≤ ρ_g / 2)
    intro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hx₁ hx₂ ⊢
    change F x₁ + ((_ : ℝ) : EReal) ≤ r₁ at hx₁
    change F x₂ + ((_ : ℝ) : EReal) ≤ r₂ at hx₂
    change F (a • x₁ + b • x₂) + ((_ : ℝ) : EReal) ≤ a * r₁ + b * r₂
    dsimp only [F] at hx₁ hx₂ ⊢
    have hxt1 : f x₁ ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_sub_coe, EReal.top_add_coe] at hx₁
      exact (not_le_of_gt (EReal.coe_lt_top r₁)) hx₁
    have hxt2 : f x₂ ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_sub_coe, EReal.top_add_coe] at hx₂
      exact (not_le_of_gt (EReal.coe_lt_top r₂)) hx₂
    have hfx_epi := TauCeti.le_coe_of_convex_epigraph
      (f := fun z ↦ f z + ((ρ_f / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) hconv_f
      (EReal.add_ne_top hxt1 (EReal.coe_ne_top _)) (EReal.add_ne_top hxt2 (EReal.coe_ne_top _))
      ha hb hab
    set z := a • x₁ + b • x₂
    have hzt : f z ≠ ⊤ := by
      intro htop
      rw [htop, EReal.top_add_coe] at hfx_epi
      exact (not_le_of_gt (EReal.coe_lt_top _)) hfx_epi
    rw [← EReal.coe_toReal hxt1 (hf_prop.ne_bot x₁), ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hx₁
    rw [← EReal.coe_toReal hxt2 (hf_prop.ne_bot x₂), ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hx₂
    have hf1_val : (f x₁ + ((ρ_f / 2 * ‖x₁‖ ^ 2 : ℝ) : EReal)).toReal =
        (f x₁).toReal + ρ_f / 2 * ‖x₁‖ ^ 2 := by
      conv_lhs =>
        rw [← EReal.coe_toReal hxt1 (hf_prop.ne_bot x₁), ← EReal.coe_add, EReal.toReal_coe]
    have hf2_val : (f x₂ + ((ρ_f / 2 * ‖x₂‖ ^ 2 : ℝ) : EReal)).toReal =
        (f x₂).toReal + ρ_f / 2 * ‖x₂‖ ^ 2 := by
      conv_lhs =>
        rw [← EReal.coe_toReal hxt2 (hf_prop.ne_bot x₂), ← EReal.coe_add, EReal.toReal_coe]
    rw [← EReal.coe_toReal hzt (hf_prop.ne_bot z), ← EReal.coe_add, hf1_val, hf2_val,
      EReal.coe_le_coe_iff] at hfx_epi
    have hq_in := hconv_q.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hq_in
    rw [← EReal.coe_toReal hzt (hf_prop.ne_bot z), ← EReal.coe_sub, ← EReal.coe_add,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have ha_le := mul_le_mul_of_nonneg_left hx₁ ha
    have hb_le := mul_le_mul_of_nonneg_left hx₂ hb
    nlinarith
  have hG_prop : TauCeti.IsProper G := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · dsimp only [G]; rw [EReal.add_ne_bot_iff]; exact ⟨hg_prop.ne_bot y, EReal.coe_ne_bot _⟩
    · obtain ⟨y₀, hy₀⟩ := hg_prop.exists_ne_top
      exact ⟨y₀, EReal.add_ne_top hy₀ (EReal.coe_ne_top _)⟩
  have hG_lsc : LowerSemicontinuous G := by
    have hcont : Continuous (fun y : Y ↦ ((ρ_g / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp ((continuous_norm.pow 2).const_mul (ρ_g / 2))
    exact hg_lsc.add' hcont.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hG_conv : Convex ℝ {q : Y × ℝ | G q.1 ≤ q.2} :=
    (isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq hg_wc.1 hg_prop.ne_bot).1 hg_wc
  have hsum_eq (x : X) : F x + G (L x) = f x + g (L x) := by
    dsimp only [F, G]
    rcases eq_or_ne (f x) ⊤ with hxt | hxt
    · rw [hxt, EReal.top_sub_coe, EReal.top_add_of_ne_bot (hG_prop.ne_bot (L x)),
        EReal.top_add_of_ne_bot (hg_prop.ne_bot (L x))]
    rcases eq_or_ne (g (L x)) ⊤ with hgt | hgt
    · have hFt : F x ≠ ⊥ := hF_prop.ne_bot x
      rw [hgt, EReal.top_add_coe, EReal.add_top_of_ne_bot hFt,
        EReal.add_top_of_ne_bot (hf_prop.ne_bot x)]
    rw [← EReal.coe_toReal hxt (hf_prop.ne_bot x), ← EReal.coe_toReal hgt (hg_prop.ne_bot (L x))]
    norm_cast
    ring
  refine ⟨hF_prop, hF_lsc, hF_wc, hG_prop, hG_lsc, hG_conv, hsum_eq, ?_⟩
  refine iInf_congr fun x ↦ ?_
  rw [iSup_lagrangian_eq_primal hF_prop.ne_bot hG_prop hG_conv hG_lsc L x, hsum_eq x]

end Lagrangian

/-! ### Saddle point set and closedness for the composite Lagrangian -/

section SaddleSetGeneral

variable {X Y : Type*}

/-- Set of saddle points of `K : X → Y → EReal` inside the Euclidean product Hilbert space
`WithLp 2 (X × Y)`. -/
def saddlePointSet (K : X → Y → EReal) : Set (WithLp 2 (X × Y)) :=
  {z | IsSaddlePointOn Set.univ Set.univ K z.ofLp.1 z.ofLp.2}

/-- Definitional formula for `saddlePointSet`. -/
theorem saddlePointSet_def (K : X → Y → EReal) :
    saddlePointSet K = {z | IsSaddlePointOn Set.univ Set.univ K z.ofLp.1 z.ofLp.2} :=
  rfl

/-- Membership characterization for `saddlePointSet`. -/
@[simp, grind =]
theorem mem_saddlePointSet_iff {K : X → Y → EReal} {z : WithLp 2 (X × Y)} :
    z ∈ saddlePointSet K ↔ ∀ (x : X) (y : Y), K z.ofLp.1 y ≤ K x z.ofLp.2 := by
  simp [saddlePointSet_def, IsSaddlePointOn]

/-- Alternative two-sided inequality characterization of `saddlePointSet`. -/
theorem mem_saddlePointSet_iff_le {K : X → Y → EReal} {z : WithLp 2 (X × Y)} :
    z ∈ saddlePointSet K ↔
      (∀ y : Y, K z.ofLp.1 y ≤ K z.ofLp.1 z.ofLp.2) ∧
        (∀ x : X, K z.ofLp.1 z.ofLp.2 ≤ K x z.ofLp.2) := by
  rw [mem_saddlePointSet_iff]
  exact ⟨fun h ↦ ⟨fun y ↦ h z.ofLp.1 y, fun x ↦ h x z.ofLp.2⟩,
    fun ⟨h1, h2⟩ x y ↦ (h1 y).trans (h2 x)⟩

end SaddleSetGeneral

section SaddleSetLagrangian

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma lagrangian_le_effDom_implies {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (L : X →L[ℝ] Y) {x₀ : X} (hx₀ : f x₀ ≠ ⊤)
    {y₀ : Y} (hy₀ : TauCeti.fenchelConjugate (innerₗ Y) g y₀ ≠ ⊤)
    {z : WithLp 2 (X × Y)} (h0 : lagrangian f g L z.ofLp.1 y₀ ≤ lagrangian f g L x₀ z.ofLp.2) :
    f z.ofLp.1 ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 ≠ ⊤ := by
  have hzx : f z.ofLp.1 ≠ ⊤ := fun htop ↦ by
    rw [lagrangian_of_eq_top g L htop y₀] at h0
    exact absurd h0 (not_le_of_gt (lt_top_iff_ne_top.mpr
      (lagrangian_ne_top_of_ne_top hg L hx₀ z.ofLp.2)))
  have hzy : TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 ≠ ⊤ := fun htop ↦ by
    rw [lagrangian_of_ne_top g L hx₀ z.ofLp.2] at h0
    have hsub : f x₀ + (⟪L x₀, z.ofLp.2⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 = ⊥ := by
      rw [htop, EReal.sub_top]
    rw [hsub] at h0
    exact absurd h0 (not_le_of_gt (bot_lt_iff_ne_bot.mpr
      (lagrangian_ne_bot_of_ne_top hf.ne_bot L z.ofLp.1 hy₀)))
  exact ⟨hzx, hzy⟩

/-- Every saddle point of `lagrangian f g L` lies in `effDom f × effDom g⋆` and takes a finite
value. -/
theorem mem_saddlePointSet_lagrangian_effDom [CompleteSpace Y] {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) {z : WithLp 2 (X × Y)} (hz : z ∈ saddlePointSet (lagrangian f g L)) :
    f z.ofLp.1 ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 ≠ ⊤ ∧
      lagrangian f g L z.ofLp.1 z.ofLp.2 ≠ ⊥ ∧ lagrangian f g L z.ofLp.1 z.ofLp.2 ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hf.exists_ne_top
  obtain ⟨y₀, hy₀⟩ := (TauCeti.isProper_fenchelConjugate_innerₗ hg hg_conv hg_lsc).exists_ne_top
  rw [mem_saddlePointSet_iff] at hz
  obtain ⟨hzx, hzy⟩ := lagrangian_le_effDom_implies hf hg L hx₀ hy₀ (hz x₀ y₀)
  exact ⟨hzx, hzy, lagrangian_ne_bot_of_ne_top hf.ne_bot L z.ofLp.1 hzy,
    lagrangian_ne_top_of_ne_top hg L hzx z.ofLp.2⟩

/-- For proper lower semicontinuous `f` and proper lower semicontinuous convex `g`,
`saddlePointSet (lagrangian f g L)` is closed in `WithLp 2 (X × Y)`. -/
theorem isClosed_saddlePointSet_lagrangian [CompleteSpace Y] {f : X → EReal} {g : Y → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g) (L : X →L[ℝ] Y) :
    IsClosed (saddlePointSet (lagrangian f g L)) := by
  obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
  obtain ⟨y₀, hy₀⟩ :=
    (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc).exists_ne_top
  have hset : saddlePointSet (lagrangian f g L) =
      ⋂ (x' : effDom f) (y' : effDom (TauCeti.fenchelConjugate (innerₗ Y) g)),
        {z : WithLp 2 (X × Y) |
          lagrangian f g L z.ofLp.1 y'.1 ≤ lagrangian f g L x'.1 z.ofLp.2} := by
    ext z
    simp only [mem_saddlePointSet_iff, mem_iInter, mem_ofPred_eq, Subtype.forall, mem_effDom_iff]
    refine ⟨fun h x' _ y' _ ↦ h x' y', fun h x' y' ↦ ?_⟩
    obtain ⟨hzx, hzy⟩ := lagrangian_le_effDom_implies hf_prop hg_prop L hx₀ hy₀ (h x₀ hx₀ y₀ hy₀)
    rcases eq_or_ne (f x') ⊤ with hxt | hxt
    · rw [lagrangian_of_eq_top g L hxt z.ofLp.2]
      exact le_top
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y') ⊤ with hyt | hyt
    · rw [lagrangian_of_ne_top g L hzx y']
      have hsub : f z.ofLp.1 + (⟪L z.ofLp.1, y'⟫_ℝ : EReal) -
          TauCeti.fenchelConjugate (innerₗ Y) g y' = ⊥ := by
        rw [hyt, EReal.sub_top]
      rw [hsub]
      exact bot_le
    exact h x' hxt y' hyt
  rw [hset]
  refine isClosed_iInter fun x' ↦ isClosed_iInter fun y' ↦ ?_
  have hgs_bot : ∀ w : Y, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥ := fun w ↦ by
    obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ w
  let r' : ℝ := (f x'.1).toReal
  let s' : ℝ := (TauCeti.fenchelConjugate (innerₗ Y) g y'.1).toReal
  have hr' : f x'.1 = r' := (EReal.coe_toReal x'.2 (hf_prop.ne_bot x'.1)).symm
  have hs' : TauCeti.fenchelConjugate (innerₗ Y) g y'.1 = s' :=
    (EReal.coe_toReal y'.2 (hgs_bot y'.1)).symm
  let Φ : WithLp 2 (X × Y) → EReal := fun z ↦
    (f z.ofLp.1 + TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2) +
      ((⟪L z.ofLp.1, y'.1⟫_ℝ - ⟪L x'.1, z.ofLp.2⟫_ℝ - r' - s' : ℝ) : EReal)
  have hpre :
      {z : WithLp 2 (X × Y) | lagrangian f g L z.ofLp.1 y'.1 ≤ lagrangian f g L x'.1 z.ofLp.2} =
        Φ ⁻¹' Set.Iic 0 := by
    ext z
    simp only [mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic]
    rcases eq_or_ne (f z.ofLp.1) ⊤ with hzt | hzt
    · have hne_top := lagrangian_ne_top_of_ne_top hg_prop L x'.2 z.ofLp.2
      have hLHS : ¬ lagrangian f g L z.ofLp.1 y'.1 ≤ lagrangian f g L x'.1 z.ofLp.2 := by
        rw [lagrangian_of_eq_top g L hzt y'.1, top_le_iff]; exact hne_top
      have hRHS : ¬ Φ z ≤ 0 := by
        dsimp only [Φ]
        rw [hzt, EReal.top_add_of_ne_bot (hgs_bot z.ofLp.2), EReal.top_add_coe]
        exact not_le_of_gt (EReal.coe_lt_top 0)
      exact iff_of_false hLHS hRHS
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2) ⊤ with hgs | hgs
    · have hne_bot := lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L z.ofLp.1 y'.2
      have hLHS : ¬ lagrangian f g L z.ofLp.1 y'.1 ≤ lagrangian f g L x'.1 z.ofLp.2 := by
        rw [lagrangian_of_ne_top g L x'.2 z.ofLp.2]
        have hsub : f x'.1 + (⟪L x'.1, z.ofLp.2⟫_ℝ : EReal) -
            TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 = ⊥ := by
          rw [hgs, EReal.sub_top]
        rw [hsub, le_bot_iff]
        exact hne_bot
      have hRHS : ¬ Φ z ≤ 0 := by
        dsimp only [Φ]
        rw [hgs, EReal.add_top_of_ne_bot (hf_prop.ne_bot z.ofLp.1), EReal.top_add_coe]
        exact not_le_of_gt (EReal.coe_lt_top 0)
      exact iff_of_false hLHS hRHS
    have hr : f z.ofLp.1 = ((f z.ofLp.1).toReal : EReal) :=
      (EReal.coe_toReal hzt (hf_prop.ne_bot z.ofLp.1)).symm
    have hs : TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 =
        ((TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2).toReal : EReal) :=
      (EReal.coe_toReal hgs (hgs_bot z.ofLp.2)).symm
    rw [lagrangian_of_ne_top g L hzt y'.1, lagrangian_of_ne_top g L x'.2 z.ofLp.2]
    dsimp only [Φ]
    rw [hr, hs, hr', hs', ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith
  rw [hpre]
  have hf_comp : LowerSemicontinuous (fun z : WithLp 2 (X × Y) ↦ f z.ofLp.1) :=
    hf_lsc.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 X Y))
  have hgs_comp : LowerSemicontinuous (fun z : WithLp 2 (X × Y) ↦
      TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2) :=
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g).comp
      (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 X Y))
  have hsum_lsc : LowerSemicontinuous (fun z : WithLp 2 (X × Y) ↦
      f z.ofLp.1 + TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2) :=
    hf_comp.add' hgs_comp fun z ↦
      EReal.continuousAt_add (Or.inr (hgs_bot z.ofLp.2)) (Or.inl (hf_prop.ne_bot z.ofLp.1))
  have hlin_cont : Continuous (fun z : WithLp 2 (X × Y) ↦
      ((⟪L z.ofLp.1, y'.1⟫_ℝ - ⟪L x'.1, z.ofLp.2⟫_ℝ - r' - s' : ℝ) : EReal)) := by
    refine continuous_coe_real_ereal.comp ?_
    have c1 : Continuous (fun z : WithLp 2 (X × Y) ↦ ⟪L z.ofLp.1, y'.1⟫_ℝ) :=
      (L.continuous.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 X Y))).inner
        continuous_const
    have c2 : Continuous (fun z : WithLp 2 (X × Y) ↦ ⟪L x'.1, z.ofLp.2⟫_ℝ) :=
      continuous_const.inner (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 X Y))
    exact ((c1.sub c2).sub continuous_const).sub continuous_const
  have hΦ_lsc : LowerSemicontinuous Φ :=
    hsum_lsc.add' hlin_cont.lowerSemicontinuous fun _ ↦
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  exact hΦ_lsc.isClosed_preimage 0

end SaddleSetLagrangian

end

end Papers.arxiv_2410_20977

end
