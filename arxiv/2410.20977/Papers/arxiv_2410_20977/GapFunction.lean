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

public import Papers.arxiv_2410_20977.Lagrangian

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Section 3 (Part 2): Standard Duality Gap Function and Weak Convexity

Formalization of the standard duality gap function $\mathcal{G}_{\mathcal{K}}$, its conjugate and
primal-dual expansion for the composite Lagrangian, nonnegativity, and joint $\rho_f$-weak
convexity from Section 3 (`sec: pd-preliminary`) of Bednarczuk, Tran, and Syga,
*Primal-dual algorithm for weakly convex functions under sharpness conditions* (`arXiv:2410.20977`).

## Main declarations

* `Papers.arxiv_2410_20977.gapFun`: standard duality gap $\mathcal{G}_{\mathcal{K}}$.
* `Papers.arxiv_2410_20977.gapFun_eq_zero_iff_mem_saddlePointSet`,
  `Papers.arxiv_2410_20977.gapFun_lagrangian_eq_zero_iff_mem_saddlePointSet`: saddle-point
  vanishing characterizations.
* `Papers.arxiv_2410_20977.gapFun_lagrangian_eq_conjugate`,
  `Papers.arxiv_2410_20977.gapFun_lagrangian_eq`: conjugate and primal forms of the duality gap
  for `lagrangian f g L`.
* `Papers.arxiv_2410_20977.gapFun_lagrangian_nonneg`: nonnegativity of the duality gap.
* `Papers.arxiv_2410_20977.isRhoWeaklyConvex_gapFun_lagrangian`: joint `ρ_f`-weak convexity of
  `gapFun (lagrangian f g L)` on `WithLp 2 (X × Y)`.

## Source correspondence

* Equations (8)–(11) (`main.tex:535-580`): `gapFun`, `gapFun_eq_zero_iff_mem_saddlePointSet`,
  `gapFun_lagrangian_eq_conjugate`, `gapFun_lagrangian_eq`, `isRhoWeaklyConvex_gapFun_lagrangian`.

## Formalization Notes

* `main.tex:544` writes `- f^*(-L^* y)` instead of `+ f^*(-L^* y)` in the unlabelled second line
  under `eq: def sharpness Lagrangian inseparable`; `gapFun_lagrangian_eq_conjugate` and
  `gapFun_lagrangian_eq` formalize the valid `+ f^*(-L^* y)` identity (counterexample in
  `Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

/-! ### Standard duality gap function -/

section GapGeneral

variable {X Y : Type*}

/-- Standard duality gap function `𝒢_K(x, y) := sup_{(x', y')} (K(x, y') - K(x', y))`. -/
def gapFun (K : X → Y → EReal) (z : WithLp 2 (X × Y)) : EReal :=
  ⨆ p : X × Y, (K z.ofLp.1 p.2 - K p.1 z.ofLp.2)

/-- Definitional formula for `gapFun`. -/
theorem gapFun_def (K : X → Y → EReal) :
    gapFun K = fun z ↦ ⨆ p : X × Y, (K z.ofLp.1 p.2 - K p.1 z.ofLp.2) :=
  rfl

/-- Applied formula for `gapFun`. -/
@[simp, grind =]
theorem gapFun_apply (K : X → Y → EReal) (z : WithLp 2 (X × Y)) :
    gapFun K z = ⨆ p : X × Y, (K z.ofLp.1 p.2 - K p.1 z.ofLp.2) :=
  rfl

private lemma ereal_sub_le_zero_iff (a b : EReal) : a - b ≤ 0 ↔ a ≤ b := by
  induction a using EReal.rec <;> induction b using EReal.rec
  · simp [sub_eq_add_neg]
  · simp [sub_eq_add_neg]
  · simp [EReal.sub_top]
  · simp [sub_eq_add_neg]
  · simp only [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos]
  · simp [EReal.sub_top]
  · simp [sub_eq_add_neg]
  · simp
  · simp [EReal.sub_top]

/-- Nonnegativity of `gapFun K z` whenever `K z.ofLp.1 z.ofLp.2` is finite. -/
theorem gapFun_nonneg_of_ne {K : X → Y → EReal} {z : WithLp 2 (X × Y)}
    (hbot : K z.ofLp.1 z.ofLp.2 ≠ ⊥) (htop : K z.ofLp.1 z.ofLp.2 ≠ ⊤) :
    0 ≤ gapFun K z := by
  have hval : K z.ofLp.1 z.ofLp.2 - K z.ofLp.1 z.ofLp.2 = 0 := by
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_sub, sub_self, EReal.coe_zero]
  exact hval.symm.le.trans (le_iSup (fun p : X × Y ↦ K z.ofLp.1 p.2 - K p.1 z.ofLp.2) z.ofLp)

/-- Characterization of saddle points via vanishing of `gapFun` when `K z.ofLp.1 z.ofLp.2` is
finite. -/
theorem gapFun_eq_zero_iff_mem_saddlePointSet {K : X → Y → EReal} {z : WithLp 2 (X × Y)}
    (hbot : K z.ofLp.1 z.ofLp.2 ≠ ⊥) (htop : K z.ofLp.1 z.ofLp.2 ≠ ⊤) :
    gapFun K z = 0 ↔ z ∈ saddlePointSet K := by
  constructor
  · intro h
    rw [mem_saddlePointSet_iff]
    intro x' y'
    rw [← ereal_sub_le_zero_iff]
    exact (le_iSup (fun p : X × Y ↦ K z.ofLp.1 p.2 - K p.1 z.ofLp.2) (x', y')).trans h.le
  · intro hz
    refine le_antisymm ?_ (gapFun_nonneg_of_ne hbot htop)
    refine iSup_le fun p ↦ ?_
    rw [ereal_sub_le_zero_iff]
    exact (mem_saddlePointSet_iff.1 hz) p.1 p.2

end GapGeneral

/-! ### Composite Lagrangian duality gap formulas and joint weak convexity -/

section GapLagrangian

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Characterization of saddle points of `lagrangian f g L` via vanishing of `gapFun`. -/
theorem gapFun_lagrangian_eq_zero_iff_mem_saddlePointSet [CompleteSpace Y]
    {f : X → EReal} {g : Y → EReal}
    (hf : TauCeti.IsProper f) (hg : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    gapFun (lagrangian f g L) z = 0 ↔ z ∈ saddlePointSet (lagrangian f g L) := by
  constructor
  · intro h
    rw [mem_saddlePointSet_iff]
    intro x' y'
    rw [← ereal_sub_le_zero_iff]
    exact (le_iSup (fun p : X × Y ↦ lagrangian f g L z.ofLp.1 p.2 - lagrangian f g L p.1 z.ofLp.2)
      (x', y')).trans h.le
  · intro hz
    obtain ⟨_, _, hbot, htop⟩ := mem_saddlePointSet_lagrangian_effDom hf hg hg_conv hg_lsc L hz
    exact (gapFun_eq_zero_iff_mem_saddlePointSet hbot htop).2 hz

/-- Conjugate identity for the composite Lagrangian duality gap:
`gapFun (lagrangian f g L) (x, y) = f x + g⋆ y + g⋆⋆ (L x) + f⋆ (-L† y)`. -/
theorem gapFun_lagrangian_eq_conjugate [CompleteSpace X] [CompleteSpace Y]
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    gapFun (lagrangian f g L) z =
      f z.ofLp.1 + TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 +
        TauCeti.fenchelConjugate (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) (L z.ofLp.1) +
        TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L z.ofLp.2)) := by
  set x := z.ofLp.1
  set y := z.ofLp.2
  obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
  obtain ⟨y₀, hy₀⟩ :=
    (TauCeti.isProper_fenchelConjugate_innerₗ hg_prop hg_conv hg_lsc).exists_ne_top
  have hgs_bot : ∀ w : Y, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥ := fun w ↦ by
    obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ w
  have hbiconj : TauCeti.fenchelConjugate (innerₗ Y)
      (TauCeti.fenchelConjugate (innerₗ Y) g) (L x) = g (L x) :=
    congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hg_conv hg_lsc hg_prop.ne_bot) (L x)
  have hfs_bot :
      TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y)) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ X) hx₀ _
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · have hLHS : gapFun (lagrangian f g L) z = ⊤ := by
      rw [eq_top_iff]
      refine le_iSup_of_le (x₀, y₀) ?_
      change ⊤ ≤ lagrangian f g L x y₀ - lagrangian f g L x₀ y
      rw [lagrangian_of_eq_top g L hxt y₀]
      rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hyt | hyt
      · rw [lagrangian_of_ne_top g L hx₀ y]
        have hsub : f x₀ + (⟪L x₀, y⟫_ℝ : EReal) -
            TauCeti.fenchelConjugate (innerₗ Y) g y = ⊥ := by
          rw [hyt, EReal.sub_top]
        rw [hsub]; exact le_top
      · have hfin := lagrangian_ne_top_of_ne_top hg_prop L hx₀ y
        have hfb := lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L x₀ hyt
        rw [← EReal.coe_toReal hfin hfb, EReal.top_sub_coe]
    have hRHS : f x + TauCeti.fenchelConjugate (innerₗ Y) g y +
        TauCeti.fenchelConjugate (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) (L x) +
        TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y)) = ⊤ := by
      rw [hxt, EReal.top_add_of_ne_bot (hgs_bot y), hbiconj,
        EReal.top_add_of_ne_bot (hg_prop.ne_bot (L x)), EReal.top_add_of_ne_bot hfs_bot]
    rw [hLHS, hRHS]
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hyt | hyt
  · have hLHS : gapFun (lagrangian f g L) z = ⊤ := by
      rw [eq_top_iff]
      refine le_iSup_of_le (x₀, y₀) ?_
      change ⊤ ≤ lagrangian f g L x y₀ - lagrangian f g L x₀ y
      rw [lagrangian_of_ne_top g L hx₀ y]
      have hsub : f x₀ + (⟪L x₀, y⟫_ℝ : EReal) -
          TauCeti.fenchelConjugate (innerₗ Y) g y = ⊥ := by
        rw [hyt, EReal.sub_top]
      rw [hsub]
      have hnt := lagrangian_ne_top_of_ne_top hg_prop L hxt y₀
      have hnb := lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L x hy₀
      rw [← EReal.coe_toReal hnt hnb, sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top]
    have hRHS : f x + TauCeti.fenchelConjugate (innerₗ Y) g y +
        TauCeti.fenchelConjugate (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) (L x) +
        TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y)) = ⊤ := by
      rw [hyt, EReal.add_top_of_ne_bot (hf_prop.ne_bot x), hbiconj,
        EReal.top_add_of_ne_bot (hg_prop.ne_bot (L x)), EReal.top_add_of_ne_bot hfs_bot]
    rw [hLHS, hRHS]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r :=
    ⟨(f x).toReal, (EReal.coe_toReal hxt (hf_prop.ne_bot x)).symm⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, TauCeti.fenchelConjugate (innerₗ Y) g y = s :=
    ⟨(TauCeti.fenchelConjugate (innerₗ Y) g y).toReal,
      (EReal.coe_toReal hyt (hgs_bot y)).symm⟩
  let A : Y → EReal := fun y' ↦ (⟪L x, y'⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ Y) g y'
  let B : X → EReal := fun x' ↦ (⟪-(ContinuousLinearMap.adjoint L y), x'⟫_ℝ : EReal) - f x'
  have hterm (x' : X) (y' : Y) :
      lagrangian f g L x y' - lagrangian f g L x' y = ((r + s : ℝ) : EReal) + A y' + B x' := by
    rw [lagrangian_of_ne_top g L hxt y']
    rcases eq_or_ne (f x') ⊤ with hxt' | hxt'
    · rw [lagrangian_of_eq_top g L hxt' y, EReal.sub_top]
      have hB : B x' = ⊥ := by dsimp [B]; rw [hxt', EReal.sub_top]
      rw [hB, EReal.add_bot]
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y') ⊤ with hyt' | hyt'
    · have hsub : f x + (⟪L x, y'⟫_ℝ : EReal) -
          TauCeti.fenchelConjugate (innerₗ Y) g y' = ⊥ := by rw [hyt', EReal.sub_top]
      rw [hsub]
      have hnb : lagrangian f g L x' y ≠ ⊥ := lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L x' hyt
      have hnt : lagrangian f g L x' y ≠ ⊤ := lagrangian_ne_top_of_ne_top hg_prop L hxt' y
      have hA : A y' = ⊥ := by dsimp [A]; rw [hyt', EReal.sub_top]
      rw [← EReal.coe_toReal hnt hnb, sub_eq_add_neg, EReal.bot_add, hA, EReal.add_bot,
        EReal.bot_add]
    obtain ⟨r', hr'⟩ : ∃ r' : ℝ, f x' = r' :=
      ⟨(f x').toReal, (EReal.coe_toReal hxt' (hf_prop.ne_bot x')).symm⟩
    obtain ⟨s', hs'⟩ : ∃ s' : ℝ, TauCeti.fenchelConjugate (innerₗ Y) g y' = s' :=
      ⟨(TauCeti.fenchelConjugate (innerₗ Y) g y').toReal,
        (EReal.coe_toReal hyt' (hgs_bot y')).symm⟩
    rw [lagrangian_of_ne_top g L hxt' y, hr, hs, hr', hs']
    dsimp only [A, B]
    rw [hr', hs', inner_neg_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm (L x') y]
    norm_cast
    ring
  have hSupA : ⨆ y' : Y, A y' =
      TauCeti.fenchelConjugate (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) (L x) := by
    rw [fenchelConjugate_innerₗ_eq_iSup]
  have hSupB : ⨆ x' : X, B x' =
      TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y)) :=
    (fenchelConjugate_innerₗ_eq_iSup f _).symm
  have hA0_bot : A y₀ ≠ ⊥ := by
    dsimp [A]
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, TauCeti.fenchelConjugate (innerₗ Y) g y₀ = s₀ :=
      ⟨(TauCeti.fenchelConjugate (innerₗ Y) g y₀).toReal,
        (EReal.coe_toReal hy₀ (hgs_bot y₀)).symm⟩
    rw [hs₀, ← EReal.coe_sub]; exact EReal.coe_ne_bot _
  have hB0_bot : B x₀ ≠ ⊥ := by
    dsimp [B]
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, f x₀ = r₀ :=
      ⟨(f x₀).toReal, (EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀)).symm⟩
    rw [hr₀, ← EReal.coe_sub]; exact EReal.coe_ne_bot _
  have hSupA_bot : (⨆ y' : Y, A y') ≠ ⊥ := fun hb ↦
    hA0_bot (le_antisymm ((le_iSup A y₀).trans hb.le) bot_le)
  have hSupB_bot : (⨆ x' : X, B x') ≠ ⊥ := fun hb ↦
    hB0_bot (le_antisymm ((le_iSup B x₀).trans hb.le) bot_le)
  have hRHS_eq : f x + TauCeti.fenchelConjugate (innerₗ Y) g y +
      TauCeti.fenchelConjugate (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) (L x) +
      TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y)) =
      ((r + s : ℝ) : EReal) + (⨆ y' : Y, A y') + (⨆ x' : X, B x') := by
    rw [hr, hs, ← EReal.coe_add, hSupA, hSupB]
  rw [hRHS_eq]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨x', y'⟩ ↦ ?_
    rw [hterm x' y']
    exact add_le_add (add_le_add le_rfl (le_iSup A y')) (le_iSup B x')
  · obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, A y₀ = a₀ := by
      obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, TauCeti.fenchelConjugate (innerₗ Y) g y₀ = s₀ :=
        ⟨(TauCeti.fenchelConjugate (innerₗ Y) g y₀).toReal,
          (EReal.coe_toReal hy₀ (hgs_bot y₀)).symm⟩
      exact ⟨⟪L x, y₀⟫_ℝ - s₀, by dsimp [A]; rw [hs₀, ← EReal.coe_sub]⟩
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, B x₀ = b₀ := by
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, f x₀ = r₀ :=
        ⟨(f x₀).toReal, (EReal.coe_toReal hx₀ (hf_prop.ne_bot x₀)).symm⟩
      exact ⟨⟪-(ContinuousLinearMap.adjoint L y), x₀⟫_ℝ - r₀,
        by dsimp [B]; rw [hr₀, ← EReal.coe_sub]⟩
    rcases eq_or_ne (⨆ y' : Y, A y') ⊤ with hAt | hAt
    · rw [hAt, EReal.coe_add_top, EReal.top_add_of_ne_bot hSupB_bot]
      refine le_of_forall_lt_imp_le_of_dense fun M hM ↦ ?_
      induction M using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd hM (lt_irrefl _)
      | coe m =>
        have hlt : ((m - (r + s) - b₀ : ℝ) : EReal) < ⨆ y' : Y, A y' := by
          rw [hAt]; exact EReal.coe_lt_top _
        obtain ⟨y', hy'⟩ := lt_iSup_iff.1 hlt
        refine le_trans ?_
          (le_iSup (fun p : X × Y ↦ lagrangian f g L x p.2 - lagrangian f g L p.1 y) (x₀, y'))
        rw [hterm x₀ y', hb₀]
        rcases eq_or_ne (A y') ⊤ with hAyt | hAyt
        · rw [hAyt, EReal.coe_add_top, EReal.top_add_coe]; exact le_top
        · have hAyb : A y' ≠ ⊥ := fun hb ↦ by
            rw [hb] at hy'; exact (not_lt_of_ge bot_le) hy'
          rw [← EReal.coe_toReal hAyt hAyb, ← EReal.coe_add, ← EReal.coe_add,
            EReal.coe_le_coe_iff]
          rw [← EReal.coe_toReal hAyt hAyb, EReal.coe_lt_coe_iff] at hy'
          linarith
    rcases eq_or_ne (⨆ x' : X, B x') ⊤ with hBt | hBt
    · rw [hBt, EReal.add_top_of_ne_bot (by
          rw [← EReal.coe_toReal hAt hSupA_bot, ← EReal.coe_add]; exact EReal.coe_ne_bot _)]
      refine le_of_forall_lt_imp_le_of_dense fun M hM ↦ ?_
      induction M using EReal.rec with
      | bot => exact bot_le
      | top => exact absurd hM (lt_irrefl _)
      | coe m =>
        have hlt : ((m - (r + s) - a₀ : ℝ) : EReal) < ⨆ x' : X, B x' := by
          rw [hBt]; exact EReal.coe_lt_top _
        obtain ⟨x', hx'⟩ := lt_iSup_iff.1 hlt
        refine le_trans ?_
          (le_iSup (fun p : X × Y ↦ lagrangian f g L x p.2 - lagrangian f g L p.1 y) (x', y₀))
        rw [hterm x' y₀, ha₀]
        rcases eq_or_ne (B x') ⊤ with hBxt | hBxt
        · rw [← EReal.coe_add, hBxt, EReal.coe_add_top]; exact le_top
        · have hBxb : B x' ≠ ⊥ := fun hb ↦ by
            rw [hb] at hx'; exact (not_lt_of_ge bot_le) hx'
          rw [← EReal.coe_toReal hBxt hBxb, ← EReal.coe_add, ← EReal.coe_add,
            EReal.coe_le_coe_iff]
          rw [← EReal.coe_toReal hBxt hBxb, EReal.coe_lt_coe_iff] at hx'
          linarith
    obtain ⟨sa, hsa⟩ : ∃ sa : ℝ, (⨆ y' : Y, A y') = sa :=
      ⟨(⨆ y' : Y, A y').toReal, (EReal.coe_toReal hAt hSupA_bot).symm⟩
    obtain ⟨sb, hsb⟩ : ∃ sb : ℝ, (⨆ x' : X, B x') = sb :=
      ⟨(⨆ x' : X, B x').toReal, (EReal.coe_toReal hBt hSupB_bot).symm⟩
    rw [hsa, hsb, ← EReal.coe_add, ← EReal.coe_add]
    refine le_of_forall_lt_imp_le_of_dense fun M hM ↦ ?_
    induction M using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hM (not_lt_of_ge le_top)
    | coe m =>
      have hε : 0 < (r + s + sa + sb) - m := by
        rw [EReal.coe_lt_coe_iff] at hM; linarith
      set ε : ℝ := (r + s + sa + sb) - m
      have hltA : ((sa - ε / 2 : ℝ) : EReal) < ⨆ y' : Y, A y' := by
        rw [hsa, EReal.coe_lt_coe_iff]; linarith
      have hltB : ((sb - ε / 2 : ℝ) : EReal) < ⨆ x' : X, B x' := by
        rw [hsb, EReal.coe_lt_coe_iff]; linarith
      obtain ⟨y', hy'⟩ := lt_iSup_iff.1 hltA
      obtain ⟨x', hx'⟩ := lt_iSup_iff.1 hltB
      have hAyb : A y' ≠ ⊥ := fun hb ↦ by rw [hb] at hy'; exact (not_lt_of_ge bot_le) hy'
      have hBxb : B x' ≠ ⊥ := fun hb ↦ by rw [hb] at hx'; exact (not_lt_of_ge bot_le) hx'
      have hAyt : A y' ≠ ⊤ := ne_top_of_le_ne_top hAt (le_iSup A y')
      have hBxt : B x' ≠ ⊤ := ne_top_of_le_ne_top hBt (le_iSup B x')
      refine le_trans ?_
        (le_iSup (fun p : X × Y ↦ lagrangian f g L x p.2 - lagrangian f g L p.1 y) (x', y'))
      rw [hterm x' y', ← EReal.coe_toReal hAyt hAyb, ← EReal.coe_toReal hBxt hBxb,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [← EReal.coe_toReal hAyt hAyb, EReal.coe_lt_coe_iff] at hy'
      rw [← EReal.coe_toReal hBxt hBxb, EReal.coe_lt_coe_iff] at hx'
      linarith

/-- Primal-dual expansion of the composite Lagrangian duality gap (`g⋆⋆ = g`):
`gapFun (lagrangian f g L) (x, y) = f x + g⋆ y + g (L x) + f⋆ (-L† y)`. -/
theorem gapFun_lagrangian_eq [CompleteSpace X] [CompleteSpace Y]
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    gapFun (lagrangian f g L) z =
      f z.ofLp.1 + TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 + g (L z.ofLp.1) +
        TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L z.ofLp.2)) := by
  rw [gapFun_lagrangian_eq_conjugate hf_prop hg_prop hg_conv hg_lsc L z]
  have hbiconj := congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hg_conv hg_lsc hg_prop.ne_bot) (L z.ofLp.1)
  rw [hbiconj]

/-- The duality gap of `lagrangian f g L` is nonnegative everywhere. -/
theorem gapFun_lagrangian_nonneg [CompleteSpace X] [CompleteSpace Y]
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) (z : WithLp 2 (X × Y)) :
    0 ≤ gapFun (lagrangian f g L) z := by
  rcases eq_or_ne (f z.ofLp.1) ⊤ with hxt | hxt
  · rw [gapFun_lagrangian_eq hf_prop hg_prop hg_conv hg_lsc L z, hxt]
    obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
    obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
    have h1 : TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ _
    have h2 : g (L z.ofLp.1) ≠ ⊥ := hg_prop.ne_bot _
    have h3 : TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L z.ofLp.2)) ≠
        ⊥ := TauCeti.fenchelConjugate_ne_bot (innerₗ X) hx₀ _
    rw [EReal.top_add_of_ne_bot h1, EReal.top_add_of_ne_bot h2, EReal.top_add_of_ne_bot h3]
    exact le_top
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2) ⊤ with hyt | hyt
  · rw [gapFun_lagrangian_eq hf_prop hg_prop hg_conv hg_lsc L z, hyt]
    obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
    have h2 : g (L z.ofLp.1) ≠ ⊥ := hg_prop.ne_bot _
    have h3 : TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L z.ofLp.2)) ≠
        ⊥ := TauCeti.fenchelConjugate_ne_bot (innerₗ X) hx₀ _
    rw [EReal.add_top_of_ne_bot (hf_prop.ne_bot _), EReal.top_add_of_ne_bot h2,
      EReal.top_add_of_ne_bot h3]
    exact le_top
  exact gapFun_nonneg_of_ne (lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L z.ofLp.1 hyt)
    (lagrangian_ne_top_of_ne_top hg_prop L hxt z.ofLp.2)

private lemma norm_affine_combo_sq_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ‖lam • x + (1 - lam) • y‖ ^ 2 =
      lam * ‖x‖ ^ 2 + (1 - lam) * ‖y‖ ^ 2 - lam * (1 - lam) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_sub_sq_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (sub_nonneg.mpr h1), real_inner_smul_left, real_inner_smul_right, mul_pow,
    mul_pow]
  ring

private lemma convex_epigraph_add_ereal {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {h₁ h₂ : E → EReal}
    (hh₁ : Convex ℝ {p : E × ℝ | h₁ p.1 ≤ p.2}) (hh₂ : Convex ℝ {p : E × ℝ | h₂ p.1 ≤ p.2})
    (hb₁ : ∀ x, h₁ x ≠ ⊥) (hb₂ : ∀ x, h₂ x ≠ ⊥) :
    Convex ℝ {p : E × ℝ | h₁ p.1 + h₂ p.1 ≤ p.2} := by
  intro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hx₁ hx₂ ⊢
  have h1t1 : h₁ x₁ ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (hb₂ x₁)] at hx₁
    exact (not_le_of_gt (EReal.coe_lt_top r₁)) hx₁
  have h2t1 : h₂ x₁ ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot (hb₁ x₁)] at hx₁
    exact (not_le_of_gt (EReal.coe_lt_top r₁)) hx₁
  have h1t2 : h₁ x₂ ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.top_add_of_ne_bot (hb₂ x₂)] at hx₂
    exact (not_le_of_gt (EReal.coe_lt_top r₂)) hx₂
  have h2t2 : h₂ x₂ ≠ ⊤ := fun ht ↦ by
    rw [ht, EReal.add_top_of_ne_bot (hb₁ x₂)] at hx₂
    exact (not_le_of_gt (EReal.coe_lt_top r₂)) hx₂
  have he1 := TauCeti.le_coe_of_convex_epigraph hh₁ h1t1 h1t2 ha hb hab
  have he2 := TauCeti.le_coe_of_convex_epigraph hh₂ h2t1 h2t2 ha hb hab
  rw [← EReal.coe_toReal h1t1 (hb₁ x₁), ← EReal.coe_toReal h2t1 (hb₂ x₁), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hx₁
  rw [← EReal.coe_toReal h1t2 (hb₁ x₂), ← EReal.coe_toReal h2t2 (hb₂ x₂), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hx₂
  refine le_trans (add_le_add he1 he2) ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]

private lemma convex_epigraph_comp_linear {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {h : F → EReal} (hh : Convex ℝ {p : F × ℝ | h p.1 ≤ p.2}) (T : E →ₗ[ℝ] F) :
    Convex ℝ {p : E × ℝ | h (T p.1) ≤ p.2} := by
  intro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  have hx₁' : (T x₁, r₁) ∈ {p : F × ℝ | h p.1 ≤ p.2} := hx₁
  have hx₂' : (T x₂, r₂) ∈ {p : F × ℝ | h p.1 ≤ p.2} := hx₂
  have hmem := hh hx₁' hx₂' ha hb hab
  simpa only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, map_add, map_smul] using hmem

/-- Joint weak convexity of the duality gap: for `ρ_f`-weakly convex proper `f` and proper lsc
convex `g`, `gapFun (lagrangian f g L)` is jointly `ρ_f`-weakly convex on `WithLp 2 (X × Y)`. -/
theorem isRhoWeaklyConvex_gapFun_lagrangian [CompleteSpace X] [CompleteSpace Y] {ρ_f : ℝ}
    {f : X → EReal} {g : Y → EReal}
    (hf_prop : TauCeti.IsProper f) (hf_wc : IsRhoWeaklyConvex ρ_f f)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) :
    IsRhoWeaklyConvex ρ_f (gapFun (lagrangian f g L)) := by
  have hbot : ∀ z : WithLp 2 (X × Y), gapFun (lagrangian f g L) z ≠ ⊥ := fun z ↦
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
      (gapFun_lagrangian_nonneg hf_prop hg_prop hg_conv hg_lsc L z))
  rw [isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq hf_wc.1 hbot]
  have hfun_eq : (fun z : WithLp 2 (X × Y) ↦
      gapFun (lagrangian f g L) z + ((ρ_f / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) =
      fun z : WithLp 2 (X × Y) ↦
        (f z.ofLp.1 + ((ρ_f / 2 * ‖z.ofLp.1‖ ^ 2 : ℝ) : EReal)) +
        (((ρ_f / 2 * ‖z.ofLp.2‖ ^ 2 : ℝ) : EReal) +
          (TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 +
            (g (L z.ofLp.1) +
              TauCeti.fenchelConjugate (innerₗ X) f
                (-(ContinuousLinearMap.adjoint L z.ofLp.2))))) := by
    ext z
    rw [gapFun_lagrangian_eq hf_prop hg_prop hg_conv hg_lsc L z]
    have hnorm : ‖z‖ ^ 2 = ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 := by
      simpa using WithLp.prod_norm_sq_eq_of_L2 z
    rw [hnorm, mul_add, EReal.coe_add]
    ac_rfl
  change Convex ℝ {p : WithLp 2 (X × Y) × ℝ |
    (fun z : WithLp 2 (X × Y) ↦
      gapFun (lagrangian f g L) z + ((ρ_f / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) p.1 ≤ p.2}
  rw [hfun_eq]
  have hconv_f_shift : Convex ℝ {p : X × ℝ |
      f p.1 + ((ρ_f / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} :=
    (isRhoWeaklyConvex_iff_convex_epigraph_add_half_sq hf_wc.1 hf_prop.ne_bot).1 hf_wc
  let π₁ : WithLp 2 (X × Y) →ₗ[ℝ] X :=
    { toFun := fun z ↦ z.ofLp.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let π₂ : WithLp 2 (X × Y) →ₗ[ℝ] Y :=
    { toFun := fun z ↦ z.ofLp.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h1 : Convex ℝ {p : WithLp 2 (X × Y) × ℝ |
      f p.1.ofLp.1 + ((ρ_f / 2 * ‖p.1.ofLp.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} :=
    convex_epigraph_comp_linear
      (h := fun z : X ↦ f z + ((ρ_f / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) hconv_f_shift π₁
  have h2_base : Convex ℝ {p : Y × ℝ | ((ρ_f / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} := by
    intro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hy₁ hy₂ ⊢
    have hba : 1 - a = b := by linarith
    have ha1 : a ≤ 1 := by linarith
    have hpar := norm_affine_combo_sq_gap y₁ y₂ ha ha1
    rw [hba] at hpar
    rw [hpar]
    have hρ : 0 ≤ ρ_f := hf_wc.1
    nlinarith [mul_le_mul_of_nonneg_left hy₁ ha, mul_le_mul_of_nonneg_left hy₂ hb,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖y₁ - y₂‖)]
  have h2 : Convex ℝ {p : WithLp 2 (X × Y) × ℝ |
      ((ρ_f / 2 * ‖p.1.ofLp.2‖ ^ 2 : ℝ) : EReal) ≤ p.2} :=
    convex_epigraph_comp_linear (h := fun y : Y ↦ ((ρ_f / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) h2_base π₂
  have h3 : Convex ℝ {p : WithLp 2 (X × Y) × ℝ |
      TauCeti.fenchelConjugate (innerₗ Y) g p.1.ofLp.2 ≤ p.2} :=
    convex_epigraph_comp_linear (TauCeti.convex_epigraph_fenchelConjugate (innerₗ Y) g) π₂
  have h4 : Convex ℝ {p : WithLp 2 (X × Y) × ℝ | g (L p.1.ofLp.1) ≤ p.2} :=
    convex_epigraph_comp_linear hg_conv ((L : X →ₗ[ℝ] Y).comp π₁)
  have h5 : Convex ℝ {p : WithLp 2 (X × Y) × ℝ |
      TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L p.1.ofLp.2)) ≤ p.2} :=
    convex_epigraph_comp_linear (TauCeti.convex_epigraph_fenchelConjugate (innerₗ X) f)
      ((-(ContinuousLinearMap.adjoint L : Y →ₗ[ℝ] X)).comp π₂)
  obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
  obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
  have hb1 (z : WithLp 2 (X × Y)) :
      f z.ofLp.1 + ((ρ_f / 2 * ‖z.ofLp.1‖ ^ 2 : ℝ) : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨hf_prop.ne_bot _, EReal.coe_ne_bot _⟩
  have hb3 (z : WithLp 2 (X × Y)) : TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ _
  have hb4 (z : WithLp 2 (X × Y)) : g (L z.ofLp.1) ≠ ⊥ := hg_prop.ne_bot _
  have hb5 (z : WithLp 2 (X × Y)) :
      TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L z.ofLp.2)) ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ X) hx₀ _
  have hb45 (z : WithLp 2 (X × Y)) :
      g (L z.ofLp.1) +
        TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L z.ofLp.2)) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨hb4 z, hb5 z⟩
  have hb345 (z : WithLp 2 (X × Y)) :
      TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 +
        (g (L z.ofLp.1) +
          TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L z.ofLp.2))) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨hb3 z, hb45 z⟩
  have hb2345 (z : WithLp 2 (X × Y)) :
      ((ρ_f / 2 * ‖z.ofLp.2‖ ^ 2 : ℝ) : EReal) +
        (TauCeti.fenchelConjugate (innerₗ Y) g z.ofLp.2 +
          (g (L z.ofLp.1) +
            TauCeti.fenchelConjugate (innerₗ X) f
              (-(ContinuousLinearMap.adjoint L z.ofLp.2)))) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hb345 z⟩
  exact convex_epigraph_add_ereal h1
    (convex_epigraph_add_ereal
      (h₁ := fun z : WithLp 2 (X × Y) ↦ ((ρ_f / 2 * ‖z.ofLp.2‖ ^ 2 : ℝ) : EReal)) h2
      (convex_epigraph_add_ereal h3 (convex_epigraph_add_ereal h4 h5 hb4 hb5) hb3 hb45)
      (fun _ ↦ EReal.coe_ne_bot _) hb345)
    hb1 hb2345

end GapLagrangian

end

end Papers.arxiv_2410_20977

end
