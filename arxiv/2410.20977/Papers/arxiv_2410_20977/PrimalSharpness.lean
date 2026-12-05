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

public import Papers.arxiv_2410_20977.PrimalFirstAlgorithm

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Section 6 (Part 1): Primal Sharpness, Dual Sharpness, and Gap Estimates

Formalization of the primal/dual sharpness definitions, gap-function relations, and Lemma 2 in the
first half of Section 6 (`sec: primal sharp only`, `main.tex:1518-1752`) of Bednarczuk, Tran, and
Syga, *Primal-dual algorithm for weakly convex functions under sharpness conditions*
(`arXiv:2410.20977`).

## Main declarations

* `Papers.arxiv_2410_20977.primalObj`, `Papers.arxiv_2410_20977.dualObj`,
  `Papers.arxiv_2410_20977.primalSolSet`, `Papers.arxiv_2410_20977.dualSolSet`: primal and
  dual objectives and their sets of finite optimal solutions.
* `Papers.arxiv_2410_20977.IsSharpPrimal`, `Papers.arxiv_2410_20977.IsSharpDual`: sharpness
  conditions for the composite primal and Lagrangian dual problems.
* `Papers.arxiv_2410_20977.gapFun_lagrangian_eq_primalObj_sub_dualObj`,
  `Papers.arxiv_2410_20977.dualObj_le_primalObj`,
  `Papers.arxiv_2410_20977.iInf_gapFun_lagrangian_ge_primal_sub`: duality-gap identities and weak
  duality lower bound.
* `Papers.arxiv_2410_20977.mem_primal_dualSolSet_of_mem_saddlePointSet`,
  `Papers.arxiv_2410_20977.isSharpPrimal_of_isSharpLagrangian`,
  `Papers.arxiv_2410_20977.gapFun_lagrangian_ge_of_isSharpPrimal_isSharpDual`: relations between
  primal/dual sharpness and Lagrangian duality-gap sharpness.
* `Papers.arxiv_2410_20977.primalObj_sub_iInf_le_lagrangian_add_inner`,
  `Papers.arxiv_2410_20977.modGapFun_lagrangian_ge_of_isSharpPrimal`: Lemma 2 linking the
  primal objective gap and the modified duality gap under strong convexity of `g` and `g⋆`.
* `Papers.arxiv_2410_20977.lagrangian_sub_ge_primalObj_sub`: Lagrangian-to-primal inequality on
  `∂g(L x)`.

## Source correspondence

* Equation (22) (`\label{eq: inf gap and primal}`, `main.tex:1531-1538`):
  `iInf_gapFun_lagrangian_ge_primal_sub`.
* Definition 6 (`\label{def: sharpness primal composite}`, `main.tex:1544-1558`): `primalObj`,
  `dualObj`, `primalSolSet`, `dualSolSet`, `IsSharpPrimal`, `IsSharpDual`.
* Proposition (`main.tex:1562-1675`): `isSharpPrimal_of_isSharpLagrangian`,
  `gapFun_lagrangian_ge_of_isSharpPrimal_isSharpDual`.
* Lemma 2 (`main.tex:1678-1738`): `primalObj_sub_iInf_le_lagrangian_add_inner`,
  `modGapFun_lagrangian_ge_of_isSharpPrimal`.
* Equations (25)–(26) (`main.tex:1742-1752`): `lagrangian_sub_ge_primalObj_sub`.

## Formalization Notes

None in `main.tex:1518-1752` (in Lemma 2 the proof takes `α = η`).
-/

@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set
open scoped InnerProductSpace

/-! ### Primal and dual objectives, solution sets, and sharpness -/

section PrimalDefs

variable {X Y : Type*}

/-- Composite primal objective `primalObj f g L x := f x + g (L x)`. -/
def primalObj (f : X → EReal) (g : Y → EReal) (L : X → Y) (x : X) : EReal :=
  f x + g (L x)

/-- Definitional formula for `primalObj`. -/
theorem primalObj_def (f : X → EReal) (g : Y → EReal) (L : X → Y) :
    primalObj f g L = fun x ↦ f x + g (L x) := rfl

/-- Applied formula for `primalObj`. -/
@[simp, grind =]
theorem primalObj_apply (f : X → EReal) (g : Y → EReal) (L : X → Y) (x : X) :
    primalObj f g L x = f x + g (L x) := rfl

/-- Finite minimizer set `S_P = argmin (f + g ∘ L)` (avoiding `⊥` and `⊤`). -/
def primalSolSet (f : X → EReal) (g : Y → EReal) (L : X → Y) : Set X :=
  {x : X | primalObj f g L x ≠ ⊥ ∧ primalObj f g L x ≠ ⊤ ∧
    ∀ z : X, primalObj f g L x ≤ primalObj f g L z}

/-- Definitional formula for `primalSolSet`. -/
theorem primalSolSet_def (f : X → EReal) (g : Y → EReal) (L : X → Y) :
    primalSolSet f g L = {x : X | primalObj f g L x ≠ ⊥ ∧ primalObj f g L x ≠ ⊤ ∧
      ∀ z : X, primalObj f g L x ≤ primalObj f g L z} := rfl

/-- Membership characterization for `primalSolSet`. -/
@[simp, grind =]
theorem mem_primalSolSet_iff {f : X → EReal} {g : Y → EReal} {L : X → Y} {x : X} :
    x ∈ primalSolSet f g L ↔
      primalObj f g L x ≠ ⊥ ∧ primalObj f g L x ≠ ⊤ ∧
        ∀ z : X, primalObj f g L x ≤ primalObj f g L z := Iff.rfl

end PrimalDefs

section PrimalSharpnessDef

variable {X Y : Type*} [NormedAddCommGroup X]

/-- Definition 6: sharpness of the composite primal
objective `f + g ∘ L` with respect to `S_P = primalSolSet f g L`. -/
def IsSharpPrimal (f : X → EReal) (g : Y → EReal) (L : X → Y) (μ : ℝ) : Prop :=
  (primalSolSet f g L).Nonempty ∧ 0 < μ ∧
    ∀ x : X, ((μ * Metric.infDist x (primalSolSet f g L) : ℝ) : EReal) ≤
      primalObj f g L x - ⨅ z : X, primalObj f g L z

/-- Definitional characterization of `IsSharpPrimal`. -/
theorem isSharpPrimal_def (f : X → EReal) (g : Y → EReal) (L : X → Y) (μ : ℝ) :
    IsSharpPrimal f g L μ ↔
      (primalSolSet f g L).Nonempty ∧ 0 < μ ∧
        ∀ x : X, ((μ * Metric.infDist x (primalSolSet f g L) : ℝ) : EReal) ≤
          primalObj f g L x - ⨅ z : X, primalObj f g L z := Iff.rfl

/-- Simplification equivalence for `IsSharpPrimal`. -/
@[simp, grind =]
theorem isSharpPrimal_iff {f : X → EReal} {g : Y → EReal} {L : X → Y} {μ : ℝ} :
    IsSharpPrimal f g L μ ↔
      (primalSolSet f g L).Nonempty ∧ 0 < μ ∧
        ∀ x : X, ((μ * Metric.infDist x (primalSolSet f g L) : ℝ) : EReal) ≤
          primalObj f g L x - ⨅ z : X, primalObj f g L z := Iff.rfl

end PrimalSharpnessDef

section DualDefs

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Lagrangian dual objective `y ↦ -f⋆(-L† y) - g⋆(y)`. -/
def dualObj (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (y : Y) : EReal :=
  -TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y)) -
    TauCeti.fenchelConjugate (innerₗ Y) g y

/-- Definitional formula for `dualObj`. -/
theorem dualObj_def (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) :
    dualObj f g L = fun y ↦
      -TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y)) -
        TauCeti.fenchelConjugate (innerₗ Y) g y := rfl

/-- Applied formula for `dualObj`. -/
@[simp, grind =]
theorem dualObj_apply (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (y : Y) :
    dualObj f g L y =
      -TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y)) -
        TauCeti.fenchelConjugate (innerₗ Y) g y := rfl

/-- Finite maximizer set `S_D = argmax_y (⨅ x, lagrangian f g L x y)`. -/
def dualSolSet (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) : Set Y :=
  {y : Y | dualObj f g L y ≠ ⊥ ∧ dualObj f g L y ≠ ⊤ ∧
    ∀ w : Y, dualObj f g L w ≤ dualObj f g L y}

/-- Definitional formula for `dualSolSet`. -/
theorem dualSolSet_def (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) :
    dualSolSet f g L = {y : Y | dualObj f g L y ≠ ⊥ ∧ dualObj f g L y ≠ ⊤ ∧
      ∀ w : Y, dualObj f g L w ≤ dualObj f g L y} := rfl

/-- Membership characterization for `dualSolSet`. -/
@[simp, grind =]
theorem mem_dualSolSet_iff {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} {y : Y} :
    y ∈ dualSolSet f g L ↔
      dualObj f g L y ≠ ⊥ ∧ dualObj f g L y ≠ ⊤ ∧
        ∀ w : Y, dualObj f g L w ≤ dualObj f g L y := Iff.rfl

/-- Sharpness of the Lagrangian dual problem. -/
def IsSharpDual (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (η : ℝ) : Prop :=
  (dualSolSet f g L).Nonempty ∧ 0 < η ∧
    ∀ y : Y, ((η * Metric.infDist y (dualSolSet f g L) : ℝ) : EReal) ≤
      (⨆ w : Y, dualObj f g L w) - dualObj f g L y

/-- Definitional characterization of `IsSharpDual`. -/
theorem isSharpDual_def (f : X → EReal) (g : Y → EReal) (L : X →L[ℝ] Y) (η : ℝ) :
    IsSharpDual f g L η ↔
      (dualSolSet f g L).Nonempty ∧ 0 < η ∧
        ∀ y : Y, ((η * Metric.infDist y (dualSolSet f g L) : ℝ) : EReal) ≤
          (⨆ w : Y, dualObj f g L w) - dualObj f g L y := Iff.rfl

/-- Simplification equivalence for `IsSharpDual`. -/
@[simp, grind =]
theorem isSharpDual_iff {f : X → EReal} {g : Y → EReal} {L : X →L[ℝ] Y} {η : ℝ} :
    IsSharpDual f g L η ↔
      (dualSolSet f g L).Nonempty ∧ 0 < η ∧
        ∀ y : Y, ((η * Metric.infDist y (dualSolSet f g L) : ℝ) : EReal) ≤
          (⨆ w : Y, dualObj f g L w) - dualObj f g L y := Iff.rfl

end DualDefs

/-! ### Relations between primal/dual sharpness and the Lagrangian gap -/

section GapRelations

/-- Optimal primal value identity at a primal minimizer. -/
theorem eq_iInf_primalObj_of_mem {X Y : Type*} {f : X → EReal} {g : Y → EReal}
    {L : X → Y} {x : X} (hx : x ∈ primalSolSet f g L) :
    primalObj f g L x = ⨅ z : X, primalObj f g L z :=
  le_antisymm (le_iInf hx.2.2) (iInf_le (primalObj f g L) x)

/-- Componentwise finiteness of `f x` and `g (L x)` at a primal minimizer `x ∈ primalSolSet`. -/
theorem primalObj_add_ne_bot_of_mem {X Y : Type*} {f : X → EReal} {g : Y → EReal}
    {L : X → Y} (hf_bot : ∀ z, f z ≠ ⊥) (hg_bot : ∀ w, g w ≠ ⊥)
    {x : X} (hx : x ∈ primalSolSet f g L) :
    f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ g (L x) ≠ ⊥ ∧ g (L x) ≠ ⊤ := by
  have h1 : f x ≠ ⊤ := fun ht ↦ by
    have h := hx.2.1; rw [primalObj_apply, ht, EReal.top_add_of_ne_bot (hg_bot (L x))] at h
    exact h rfl
  have h2 : g (L x) ≠ ⊤ := fun ht ↦ by
    have h := hx.2.1; rw [primalObj_apply, ht, EReal.add_top_of_ne_bot (hf_bot x)] at h
    exact h rfl
  exact ⟨hf_bot x, h1, hg_bot (L x), h2⟩

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Pointwise duality-gap identity:
`gapFun (lagrangian f g L) (x, y) = primalObj f g L x - dualObj f g L y`. -/
theorem gapFun_lagrangian_eq_primalObj_sub_dualObj
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) (x : X) (y : Y) :
    gapFun (lagrangian f g L) (WithLp.toLp 2 (x, y)) = primalObj f g L x - dualObj f g L y := by
  have htop_sub : ∀ b : EReal, b ≠ ⊤ → (⊤ : EReal) - b = ⊤ := fun b hb ↦ by
    induction b using EReal.rec with
    | bot => exact EReal.top_sub_bot
    | top => exact absurd rfl hb
    | coe r => exact EReal.top_sub_coe r
  obtain ⟨x₀, hx₀⟩ := hf_prop.exists_ne_top
  obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
  have hfs_bot :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ X) hx₀ (-(ContinuousLinearMap.adjoint L y))
  have hgs_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ y
  have hdual_nt : dualObj f g L y ≠ ⊤ := by
    rw [dualObj_apply]
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y))) ⊤
      with hfst | hfst
    · rw [hfst, EReal.neg_top, EReal.bot_sub]; simp
    · rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hgst | hgst
      · rw [hgst, EReal.sub_top]; simp
      · rw [← EReal.coe_toReal hfst hfs_bot, ← EReal.coe_toReal hgst hgs_bot, ← EReal.coe_neg,
          ← EReal.coe_sub]
        exact EReal.coe_ne_top _
  rw [gapFun_lagrangian_eq hf_prop hg_prop hg_conv hg_lsc L, primalObj_apply]
  change f x + TauCeti.fenchelConjugate (innerₗ Y) g y + g (L x) +
      TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y)) =
    f x + g (L x) - dualObj f g L y
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · rw [hxt, EReal.top_add_of_ne_bot hgs_bot, EReal.top_add_of_ne_bot (hg_prop.ne_bot _),
      EReal.top_add_of_ne_bot hfs_bot, htop_sub _ hdual_nt]
  rcases eq_or_ne (g (L x)) ⊤ with hgt | hgt
  · rw [hgt, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨hf_prop.ne_bot x, hgs_bot⟩),
      EReal.top_add_of_ne_bot hfs_bot, EReal.add_top_of_ne_bot (hf_prop.ne_bot x),
      htop_sub _ hdual_nt]
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ X) f (-(ContinuousLinearMap.adjoint L y))) ⊤
    with hfst | hfst
  · rw [hfst, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
        ⟨EReal.add_ne_bot_iff.mpr ⟨hf_prop.ne_bot x, hgs_bot⟩, hg_prop.ne_bot (L x)⟩),
      dualObj_apply, hfst, EReal.neg_top, EReal.bot_sub,
      ← EReal.coe_toReal hxt (hf_prop.ne_bot x), ← EReal.coe_toReal hgt (hg_prop.ne_bot (L x)),
      ← EReal.coe_add, EReal.coe_sub_bot]
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hgst | hgst
  · rw [hgst, EReal.add_top_of_ne_bot (hf_prop.ne_bot x),
      EReal.top_add_of_ne_bot (hg_prop.ne_bot _), EReal.top_add_of_ne_bot hfs_bot,
      dualObj_apply, hgst, EReal.sub_top,
      ← EReal.coe_toReal hxt (hf_prop.ne_bot x), ← EReal.coe_toReal hgt (hg_prop.ne_bot (L x)),
      ← EReal.coe_add, EReal.coe_sub_bot]
  rw [dualObj_apply, ← EReal.coe_toReal hxt (hf_prop.ne_bot x),
    ← EReal.coe_toReal hgt (hg_prop.ne_bot (L x)), ← EReal.coe_toReal hfst hfs_bot,
    ← EReal.coe_toReal hgst hgs_bot]
  norm_cast; ring

/-- Weak duality relating `dualObj` and `primalObj`. -/
theorem dualObj_le_primalObj
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) (x : X) (y : Y) :
    dualObj f g L y ≤ primalObj f g L x := by
  rw [dualObj_apply, ← iInf_lagrangian_eq_dual hf_prop hg_prop L y,
    primalObj_apply, ← iSup_lagrangian_eq_primal hf_prop.ne_bot hg_prop hg_conv hg_lsc L x]
  exact (iInf_le (fun x' ↦ lagrangian f g L x' y) x).trans
    (le_iSup (fun y' ↦ lagrangian f g L x y') y)

/-- Equation (`eq: inf gap and primal`, `main.tex:1531-1538`):
`(f + g ∘ L)(x) - ⨅ (f + g ∘ L) ≤ ⨅ y, gapFun (lagrangian f g L) (x, y)`. -/
theorem iInf_gapFun_lagrangian_ge_primal_sub
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) (x : X) :
    primalObj f g L x - (⨅ z : X, primalObj f g L z) ≤
      ⨅ y : Y, gapFun (lagrangian f g L) (WithLp.toLp 2 (x, y)) := by
  refine le_iInf fun y ↦ ?_
  rw [gapFun_lagrangian_eq_primalObj_sub_dualObj hf_prop hg_prop hg_conv hg_lsc L x y]
  exact EReal.sub_le_sub le_rfl
    (le_iInf fun z ↦ dualObj_le_primalObj hf_prop hg_prop hg_conv hg_lsc L z y)

/-- Every saddle point of `lagrangian f g L` projects to `primalSolSet f g L` and
`dualSolSet f g L`, with coinciding optimal objective values. -/
theorem mem_primal_dualSolSet_of_mem_saddlePointSet
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) {s : WithLp 2 (X × Y)} (hs : s ∈ saddlePointSet (lagrangian f g L)) :
    s.ofLp.1 ∈ primalSolSet f g L ∧ s.ofLp.2 ∈ dualSolSet f g L ∧
      primalObj f g L s.ofLp.1 = lagrangian f g L s.ofLp.1 s.ofLp.2 ∧
      dualObj f g L s.ofLp.2 = lagrangian f g L s.ofLp.1 s.ofLp.2 := by
  obtain ⟨_, _, hbot, htop⟩ :=
    mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L hs
  have hs_le := mem_saddlePointSet_iff_le.1 hs
  have hp_eq : primalObj f g L s.ofLp.1 = lagrangian f g L s.ofLp.1 s.ofLp.2 := by
    rw [primalObj_apply,
      ← iSup_lagrangian_eq_primal hf_prop.ne_bot hg_prop hg_conv hg_lsc L s.ofLp.1]
    exact le_antisymm (iSup_le hs_le.1)
      (le_iSup (fun y ↦ lagrangian f g L s.ofLp.1 y) s.ofLp.2)
  have hd_eq : dualObj f g L s.ofLp.2 = lagrangian f g L s.ofLp.1 s.ofLp.2 := by
    rw [dualObj_apply, ← iInf_lagrangian_eq_dual hf_prop hg_prop L s.ofLp.2]
    exact le_antisymm (iInf_le (fun x ↦ lagrangian f g L x s.ofLp.2) s.ofLp.1) (le_iInf hs_le.2)
  refine ⟨⟨hp_eq ▸ hbot, hp_eq ▸ htop, fun z ↦ ?_⟩, ⟨hd_eq ▸ hbot, hd_eq ▸ htop, fun w ↦ ?_⟩,
    hp_eq, hd_eq⟩
  · exact (hp_eq.trans hd_eq.symm).le.trans
      (dualObj_le_primalObj hf_prop hg_prop hg_conv hg_lsc L z s.ofLp.2)
  · exact (dualObj_le_primalObj hf_prop hg_prop hg_conv hg_lsc L s.ofLp.1 w).trans
      (hp_eq.trans hd_eq.symm).le

/-- Proposition (`main.tex:1562-1606`): sharpness of `lagrangian f g L` implies primal sharpness
`IsSharpPrimal f g L μ` with the same sharpness constant `μ`. -/
theorem isSharpPrimal_of_isSharpLagrangian
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) {μ : ℝ} (hsharp : IsSharpLagrangian (lagrangian f g L) μ) :
    IsSharpPrimal f g L μ := by
  obtain ⟨s₀, hs₀⟩ := hsharp.1
  obtain ⟨hs₀_P, _, hp_eq, hd_eq⟩ :=
    mem_primal_dualSolSet_of_mem_saddlePointSet hf_prop hg_prop hg_conv hg_lsc L hs₀
  refine ⟨⟨s₀.ofLp.1, hs₀_P⟩, hsharp.2.1, fun x ↦ ?_⟩
  have hdist : Metric.infDist x (primalSolSet f g L) ≤
      Metric.infDist (WithLp.toLp 2 (x, s₀.ofLp.2)) (saddlePointSet (lagrangian f g L)) := by
    refine (Metric.le_infDist hsharp.1).mpr fun s hs ↦ ?_
    obtain ⟨hs_P, _⟩ :=
      mem_primal_dualSolSet_of_mem_saddlePointSet hf_prop hg_prop hg_conv hg_lsc L hs
    have h1 := Metric.infDist_le_dist_of_mem hs_P (x := x)
    have h2 : dist x s.ofLp.1 ≤ dist (WithLp.toLp 2 (x, s₀.ofLp.2)) s := by
      rw [dist_eq_norm, dist_eq_norm, WithLp.prod_norm_eq_of_L2]
      refine (Real.sqrt_sq (norm_nonneg (x - s.ofLp.1))).symm.trans_le (Real.sqrt_le_sqrt ?_)
      have hfst : (WithLp.toLp 2 (x, s₀.ofLp.2) - s).fst = x - s.ofLp.1 := rfl
      have hsnd : (WithLp.toLp 2 (x, s₀.ofLp.2) - s).snd = s₀.ofLp.2 - s.ofLp.2 := rfl
      rw [hfst, hsnd]
      linarith [sq_nonneg ‖s₀.ofLp.2 - s.ofLp.2‖]
    exact h1.trans h2
  have hgap : gapFun (lagrangian f g L) (WithLp.toLp 2 (x, s₀.ofLp.2)) =
      primalObj f g L x - ⨅ z : X, primalObj f g L z := by
    rw [gapFun_lagrangian_eq_primalObj_sub_dualObj hf_prop hg_prop hg_conv hg_lsc L x s₀.ofLp.2,
      hd_eq, ← hp_eq, eq_iInf_primalObj_of_mem hs₀_P]
  have hle_coe : ((μ * Metric.infDist x (primalSolSet f g L) : ℝ) : EReal) ≤
      ((μ * Metric.infDist (WithLp.toLp 2 (x, s₀.ofLp.2)) (saddlePointSet (lagrangian f g L)) :
        ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hdist hsharp.2.1.le)
  exact hle_coe.trans ((hsharp.2.2 (WithLp.toLp 2 (x, s₀.ofLp.2))).trans_eq hgap)

/-- Proposition (`main.tex:1565-1675`): if both the composite primal problem and the Lagrangian dual
problem are sharp with constants `μ > 0` and `η > 0`, then `gapFun (lagrangian f g L)` satisfies
sharpness with `ξ = min μ η / 2 > 0` against `dist(x, S_P) + dist(y, S_D)`. -/
theorem gapFun_lagrangian_ge_of_isSharpPrimal_isSharpDual
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) {μ η : ℝ} (hP : IsSharpPrimal f g L μ) (hD : IsSharpDual f g L η)
    (z : WithLp 2 (X × Y)) :
    ((min μ η / 2 * (Metric.infDist z.ofLp.1 (primalSolSet f g L) +
        Metric.infDist z.ofLp.2 (dualSolSet f g L)) : ℝ) : EReal) ≤
      gapFun (lagrangian f g L) z := by
  have hp_le : ((μ * Metric.infDist z.ofLp.1 (primalSolSet f g L) : ℝ) : EReal) ≤
      gapFun (lagrangian f g L) z := by
    have hz_eq : z = WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) := rfl
    refine (hP.2.2 z.ofLp.1).trans
      ((iInf_gapFun_lagrangian_ge_primal_sub hf_prop hg_prop hg_conv hg_lsc L z.ofLp.1).trans ?_)
    conv_rhs => rw [hz_eq]
    exact iInf_le (fun y ↦ gapFun (lagrangian f g L) (WithLp.toLp 2 (z.ofLp.1, y))) z.ofLp.2
  have hd_le : ((η * Metric.infDist z.ofLp.2 (dualSolSet f g L) : ℝ) : EReal) ≤
      gapFun (lagrangian f g L) z := by
    refine (hD.2.2 z.ofLp.2).trans ?_
    have hz_eq : z = WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) := rfl
    conv_rhs =>
      rw [hz_eq, gapFun_lagrangian_eq_primalObj_sub_dualObj hf_prop hg_prop hg_conv hg_lsc]
    have hsup_le : (⨆ w : Y, dualObj f g L w) ≤ primalObj f g L z.ofLp.1 :=
      iSup_le fun w ↦ dualObj_le_primalObj hf_prop hg_prop hg_conv hg_lsc L z.ofLp.1 w
    exact EReal.sub_le_sub hsup_le le_rfl
  rcases eq_or_ne (gapFun (lagrangian f g L) z) ⊤ with hgt | hgt
  · rw [hgt]; exact le_top
  have hgb : gapFun (lagrangian f g L) z ≠ ⊥ := ne_of_gt
    (lt_of_lt_of_le EReal.bot_lt_zero (gapFun_lagrangian_nonneg hf_prop hg_prop hg_conv hg_lsc L z))
  rw [← EReal.coe_toReal hgt hgb, EReal.coe_le_coe_iff] at hp_le hd_le ⊢
  have h1 := mul_le_mul_of_nonneg_right (min_le_left μ η)
    (Metric.infDist_nonneg (x := z.ofLp.1) (s := primalSolSet f g L))
  have h2 := mul_le_mul_of_nonneg_right (min_le_right μ η)
    (Metric.infDist_nonneg (x := z.ofLp.2) (s := dualSolSet f g L))
  linarith

end GapRelations

/-! ### Modified duality gap bound and Lagrangian-to-primal inequality (Lemma 2) -/

section Lemma2AndBridge

private lemma inner_le_half_weighted_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η : ℝ} (hη : 0 < η) (a b : E) :
    ⟪a, b⟫_ℝ ≤ η / 2 * ‖a‖ ^ 2 + η⁻¹ / 2 * ‖b‖ ^ 2 := by
  have hsq : 0 ≤ ‖Real.sqrt η • a - (Real.sqrt η)⁻¹ • b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg η),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg η)), real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hη.le,
    ← mul_assoc (Real.sqrt η) (Real.sqrt η)⁻¹ ⟪a, b⟫_ℝ,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hη).ne', one_mul] at hsq
  linarith

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Lemma 2 (`\label{eq: primal prob and Lagrangian}`, `main.tex:1682`):
for any `(x*, y*) ∈ saddlePointSet (lagrangian f g L)`, any `(x, y) : X × Y`, and any
`ybar ∈ ∂g(L x)`, `(f + g ∘ L)(x) - ⨅ (f + g ∘ L) ≤ ℒ(x, y*) - ℒ(x*, y) + ⟨L x - L x*, ybar - y*⟩`.
-/
theorem primalObj_sub_iInf_le_lagrangian_add_inner
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    (L : X →L[ℝ] Y) {s : WithLp 2 (X × Y)} (hs : s ∈ saddlePointSet (lagrangian f g L))
    {x : X} {y ybar : Y} (hybar : ybar ∈ TauCeti.subdifferential (innerₗ Y) g (L x)) :
    primalObj f g L x - (⨅ z : X, primalObj f g L z) ≤
      lagrangian f g L x s.ofLp.2 - lagrangian f g L s.ofLp.1 y +
        ((⟪L x - L s.ofLp.1, ybar - s.ofLp.2⟫_ℝ : ℝ) : EReal) := by
  obtain ⟨hsx, hsy, hs_bot, hs_top⟩ :=
    mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L hs
  obtain ⟨hs_P, _, hp_eq, _⟩ :=
    mem_primal_dualSolSet_of_mem_saddlePointSet hf_prop hg_prop hg_conv hg_lsc L hs
  obtain ⟨_, _, hgLx_bot, hgLx_top⟩ :=
    primalObj_add_ne_bot_of_mem hf_prop.ne_bot hg_prop.ne_bot hs_P
  rw [← eq_iInf_primalObj_of_mem hs_P]
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · rw [primalObj_apply, hxt, EReal.top_add_of_ne_bot (hg_prop.ne_bot (L x)), hp_eq,
      ← EReal.coe_toReal hs_top hs_bot, EReal.top_sub_coe,
      lagrangian_of_eq_top g L hxt s.ofLp.2]
    rcases eq_or_ne (lagrangian f g L s.ofLp.1 y) ⊥ with hsb | hsb
    · rw [hsb, sub_eq_add_neg, EReal.neg_bot, EReal.top_add_top, EReal.top_add_coe]
    · have hnt := lagrangian_ne_top_of_ne_top hg_prop L hsx y
      rw [← EReal.coe_toReal hnt hsb, EReal.top_sub_coe, EReal.top_add_coe]
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hyt | hyt
  · rw [lagrangian_of_ne_top g L hsx y, show f s.ofLp.1 + (⟪L s.ofLp.1, y⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ Y) g y = ⊥ by rw [hyt, EReal.sub_top],
      ← EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hxt s.ofLp.2)
        (lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L x hsy),
      EReal.coe_sub_bot, EReal.top_add_coe]
    exact le_top
  obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
  have hgs_bot : ∀ w, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥ := fun w ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ w
  have hgLx_mem : g (L x) ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) hybar
  have hgLx_fin : g (L x) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hybar
  have h1' : (g (L x)).toReal + ⟪L s.ofLp.1 - L x, ybar⟫_ℝ ≤ (g (L s.ofLp.1)).toReal := by
    have h := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hybar hgLx_top
    rw [innerₗ_apply_apply] at h; exact h
  have h2 : ⟪L s.ofLp.1, y⟫_ℝ ≤
      (g (L s.ofLp.1)).toReal + (TauCeti.fenchelConjugate (innerₗ Y) g y).toReal := by
    have h := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ Y) hgLx_top hyt
    rw [innerₗ_apply_apply] at h
    exact h
  have h3 : (g (L s.ofLp.1)).toReal + (TauCeti.fenchelConjugate (innerₗ Y) g s.ofLp.2).toReal =
      ⟪L s.ofLp.1, s.ofLp.2⟫_ℝ := by
    have hle_fy : ⟪L s.ofLp.1, s.ofLp.2⟫_ℝ ≤
        (g (L s.ofLp.1)).toReal + (TauCeti.fenchelConjugate (innerₗ Y) g s.ofLp.2).toReal := by
      have h := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ Y) hgLx_top hsy
      rw [innerₗ_apply_apply] at h
      exact h
    have hp_real : (f s.ofLp.1).toReal + (g (L s.ofLp.1)).toReal =
        (f s.ofLp.1).toReal + ⟪L s.ofLp.1, s.ofLp.2⟫_ℝ -
          (TauCeti.fenchelConjugate (innerₗ Y) g s.ofLp.2).toReal := by
      have h := hp_eq
      rw [primalObj_apply, lagrangian_of_ne_top g L hsx s.ofLp.2,
        ← EReal.coe_toReal hsx (hf_prop.ne_bot _), ← EReal.coe_toReal hgLx_top hgLx_bot,
        ← EReal.coe_toReal hsy (hgs_bot _)] at h
      norm_cast at h
    linarith
  rw [primalObj_apply, primalObj_apply, lagrangian_of_ne_top g L hxt s.ofLp.2,
    lagrangian_of_ne_top g L hsx y,
    ← EReal.coe_toReal hxt (hf_prop.ne_bot x), ← EReal.coe_toReal hgLx_fin hgLx_mem,
    ← EReal.coe_toReal hsx (hf_prop.ne_bot _), ← EReal.coe_toReal hgLx_top hgLx_bot,
    ← EReal.coe_toReal hsy (hgs_bot _), ← EReal.coe_toReal hyt (hgs_bot _)]
  norm_cast
  rw [inner_sub_left] at h1'
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

/-- Lemma 2, second part (`main.tex:1684-1688`): under `IsSharpPrimal f g L μ`, strong convexity of
`g` (`η > 0`), and strong convexity of `g⋆` (`η⁻¹`), for every `(x, y)` with `y ∈ ∂g(L x)`,
`μ * dist(x, S_P) ≤ modGapFun (lagrangian f g L) (x, y)`. -/
theorem modGapFun_lagrangian_ge_of_isSharpPrimal
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {q : Y × ℝ | g q.1 ≤ q.2}) (hg_lsc : LowerSemicontinuous g)
    {η : ℝ} (hη : 0 < η) (hg_str : VariationalAnalysis.IsStronglyConvexWith η g)
    (hgs_str : VariationalAnalysis.IsStronglyConvexWith η⁻¹ (TauCeti.fenchelConjugate (innerₗ Y) g))
    (L : X →L[ℝ] Y)
    {μ : ℝ} (hP : IsSharpPrimal f g L μ) {x : X} {y : Y}
    (hy : y ∈ TauCeti.subdifferential (innerₗ Y) g (L x)) :
    ((μ * Metric.infDist x (primalSolSet f g L) : ℝ) : EReal) ≤
      modGapFun (lagrangian f g L) (WithLp.toLp 2 (x, y)) := by
  refine le_modGapFun_iff.mpr fun s hs ↦ ?_
  obtain ⟨hsx, hsy, _, _⟩ :=
    mem_saddlePointSet_lagrangian_effDom hf_prop hg_prop hg_conv hg_lsc L hs
  obtain ⟨hs_P, _, hp_eq, _⟩ :=
    mem_primal_dualSolSet_of_mem_saddlePointSet hf_prop hg_prop hg_conv hg_lsc L hs
  obtain ⟨_, _, hgLx_bot, hgLx_top⟩ :=
    primalObj_add_ne_bot_of_mem hf_prop.ne_bot hg_prop.ne_bot hs_P
  obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
  have hgs_bot : ∀ w, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥ := fun w ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ w
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · rw [lagrangian_of_eq_top g L hxt s.ofLp.2]
    rcases eq_or_ne (lagrangian f g L s.ofLp.1 y) ⊥ with hsb | hsb
    · rw [hsb, sub_eq_add_neg, EReal.neg_bot, EReal.top_add_top]; exact le_top
    · rw [← EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hsx y) hsb, EReal.top_sub_coe]
      exact le_top
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hyt | hyt
  · rw [lagrangian_of_ne_top g L hsx y, show f s.ofLp.1 + (⟪L s.ofLp.1, y⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ Y) g y = ⊥ by rw [hyt, EReal.sub_top],
      ← EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hxt s.ofLp.2)
        (lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L x hsy), EReal.coe_sub_bot]
    exact le_top
  have hgLx_mem := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) hy
  have hgLx_fin := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hy
  have hLs_gs : L s.ofLp.1 ∈
      TauCeti.subdifferential (innerₗ Y) (TauCeti.fenchelConjugate (innerₗ Y) g) s.ofLp.2 := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hgs_bot _, hsy, fun w ↦ ?_⟩
    have hle := (mem_saddlePointSet_iff_le.1 hs).1 w
    rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g w) ⊤ with hwt | hwt
    · rw [hwt]; exact le_top
    rw [lagrangian_of_ne_top g L hsx w, lagrangian_of_ne_top g L hsx s.ofLp.2,
      ← EReal.coe_toReal hsx (hf_prop.ne_bot _), ← EReal.coe_toReal hwt (hgs_bot w),
      ← EReal.coe_toReal hsy (hgs_bot _)] at hle
    rw [← EReal.coe_toReal hwt (hgs_bot w), ← EReal.coe_toReal hsy (hgs_bot _), innerₗ_apply_apply]
    norm_cast at hle ⊢
    rw [inner_sub_left, real_inner_comm (L s.ofLp.1) w, real_inner_comm (L s.ofLp.1) s.ofLp.2]
    linarith
  have hg_str_ineq := hg_str.toReal_add_inner_add_sq_le hy hgLx_top
  have hgs_str_ineq := hgs_str.toReal_add_inner_add_sq_le hLs_gs hyt
  have h3 : (g (L s.ofLp.1)).toReal + (TauCeti.fenchelConjugate (innerₗ Y) g s.ofLp.2).toReal =
      ⟪L s.ofLp.1, s.ofLp.2⟫_ℝ := by
    have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ Y) hgLx_top hsy
    rw [innerₗ_apply_apply, real_inner_comm] at hle
    have hp_real : (f s.ofLp.1).toReal + (g (L s.ofLp.1)).toReal =
        (f s.ofLp.1).toReal + ⟪L s.ofLp.1, s.ofLp.2⟫_ℝ -
          (TauCeti.fenchelConjugate (innerₗ Y) g s.ofLp.2).toReal := by
      have h := hp_eq
      rw [primalObj_apply, lagrangian_of_ne_top g L hsx s.ofLp.2,
        ← EReal.coe_toReal hsx (hf_prop.ne_bot _), ← EReal.coe_toReal hgLx_top hgLx_bot,
        ← EReal.coe_toReal hsy (hgs_bot _)] at h
      norm_cast at h
    linarith
  have hP_x := hP.2.2 x
  rw [← eq_iInf_primalObj_of_mem hs_P, primalObj_apply, primalObj_apply,
    ← EReal.coe_toReal hxt (hf_prop.ne_bot x), ← EReal.coe_toReal hgLx_fin hgLx_mem,
    ← EReal.coe_toReal hsx (hf_prop.ne_bot _), ← EReal.coe_toReal hgLx_top hgLx_bot,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hP_x
  have hcs := inner_le_half_weighted_sq hη (L x - L s.ofLp.1) (y - s.ofLp.2)
  have htarget : lagrangian f g L x s.ofLp.2 - lagrangian f g L s.ofLp.1 y =
      (((f x).toReal + ⟪L x, s.ofLp.2⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ Y) g s.ofLp.2).toReal -
        ((f s.ofLp.1).toReal + ⟪L s.ofLp.1, y⟫_ℝ -
          (TauCeti.fenchelConjugate (innerₗ Y) g y).toReal) : ℝ) : EReal) := by
    rw [lagrangian_of_ne_top g L hxt s.ofLp.2, lagrangian_of_ne_top g L hsx y,
      ← EReal.coe_toReal hxt (hf_prop.ne_bot x), ← EReal.coe_toReal hsx (hf_prop.ne_bot _),
      ← EReal.coe_toReal hsy (hgs_bot _), ← EReal.coe_toReal hyt (hgs_bot _)]
    norm_cast
  rw [htarget, EReal.coe_le_coe_iff]
  rw [norm_sub_rev (L s.ofLp.1) (L x), show L s.ofLp.1 - L x = -(L x - L s.ofLp.1) by abel,
    inner_neg_left, inner_sub_left] at hg_str_ineq
  rw [inner_sub_left, real_inner_comm (L s.ofLp.1) y, real_inner_comm (L s.ofLp.1) s.ofLp.2]
    at hgs_str_ineq
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at hcs
  linarith

end Lemma2AndBridge

section NonVacuityAndBridge

/-- Non-vacuity check for Lemma 2: on any real inner product space `Y`, the quadratic function
`g y = (η / 2 * ‖y‖ ^ 2 : ℝ)` (`0 < η`) is both `η`-strongly convex and has `η⁻¹`-strongly convex
Fenchel conjugate. -/
theorem isStronglyConvexWith_half_norm_sq_and_conjugate
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {η : ℝ} (hη : 0 < η) :
    let g : Y → EReal := fun y ↦ ((η / 2 * ‖y‖ ^ 2 : ℝ) : EReal)
    VariationalAnalysis.IsStronglyConvexWith η g ∧
      VariationalAnalysis.IsStronglyConvexWith η⁻¹ (TauCeti.fenchelConjugate (innerₗ Y) g) := by
  intro g
  have hquad : ∀ c : ℝ, 0 < c →
      VariationalAnalysis.IsStronglyConvexWith c (fun w : Y ↦ ((c / 2 * ‖w‖ ^ 2 : ℝ) : EReal)) := by
    intro c _
    rw [VariationalAnalysis.isStronglyConvexWith_coe_iff, strongConvexOn_iff_convex]
    simpa using convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (Set.univ : Set Y))
  have hg : VariationalAnalysis.IsStronglyConvexWith η g := hquad η hη
  have hgs_eq : TauCeti.fenchelConjugate (innerₗ Y) g =
      fun w : Y ↦ ((η⁻¹ / 2 * ‖w‖ ^ 2 : ℝ) : EReal) := by
    ext w
    rw [fenchelConjugate_innerₗ_eq_iSup]
    refine le_antisymm (iSup_le fun y ↦ ?_) (le_iSup_of_le (η⁻¹ • w) ?_)
    · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hsq : 0 ≤ η / 2 * ‖y - η⁻¹ • w‖ ^ 2 := by positivity
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hη.le), mul_pow] at hsq
      have heq : η / 2 * (‖y‖ ^ 2 - 2 * (η⁻¹ * ⟪y, w⟫_ℝ) + (η⁻¹) ^ 2 * ‖w‖ ^ 2) =
          (η⁻¹ / 2 * ‖w‖ ^ 2) - (⟪w, y⟫_ℝ - η / 2 * ‖y‖ ^ 2) := by
        rw [real_inner_comm w y]; field_simp [hη.ne']; ring
      linarith
    · dsimp only [g]
      rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le), mul_pow,
        real_inner_self_eq_norm_sq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      apply le_of_eq; field_simp [hη.ne']; ring
  exact ⟨hg, by rw [hgs_eq]; exact hquad η⁻¹ (inv_pos.mpr hη)⟩

/-- Equation (`eq: Lagrange to primal obj-1`, `main.tex:1750`): for `y₀ ∈ ∂g(L x)`,
`(f + g ∘ L)(x) - (f + g ∘ L)(x₀) ≤ ℒ(x, y₀) - ℒ(x₀, y)`. -/
theorem lagrangian_sub_ge_primalObj_sub
    {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {f : X → EReal} (hf_prop : TauCeti.IsProper f)
    {g : Y → EReal} (hg_prop : TauCeti.IsProper g)
    (L : X →L[ℝ] Y) {x x₀ : X} {y y₀ : Y}
    (hy₀ : y₀ ∈ TauCeti.subdifferential (innerₗ Y) g (L x)) :
    primalObj f g L x - primalObj f g L x₀ ≤ lagrangian f g L x y₀ - lagrangian f g L x₀ y := by
  obtain ⟨w₀, hw₀⟩ := hg_prop.exists_ne_top
  have hgs_bot : ∀ w, TauCeti.fenchelConjugate (innerₗ Y) g w ≠ ⊥ := fun w ↦
    TauCeti.fenchelConjugate_ne_bot (innerₗ Y) hw₀ w
  have hgLx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ Y) hy₀
  have hgLx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hy₀
  have hy₀_top := TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ Y) hy₀
  rcases eq_or_ne (f x₀) ⊤ with hx₀t | hx₀t
  · simp only [primalObj_apply, hx₀t, EReal.top_add_of_ne_bot (hg_prop.ne_bot _), EReal.sub_top,
      lagrangian_of_eq_top g L hx₀t y, EReal.sub_top]
    exact le_rfl
  rcases eq_or_ne (f x) ⊤ with hxt | hxt
  · simp only [primalObj_apply, hxt, EReal.top_add_of_ne_bot hgLx_bot,
      lagrangian_of_eq_top g L hxt y₀]
    rcases eq_or_ne (g (L x₀)) ⊤ with hgx₀t | hgx₀t
    · rw [hgx₀t, EReal.add_top_of_ne_bot (hf_prop.ne_bot x₀), EReal.sub_top]
      exact bot_le
    · rw [← EReal.coe_toReal hx₀t (hf_prop.ne_bot x₀),
        ← EReal.coe_toReal hgx₀t (hg_prop.ne_bot _), ← EReal.coe_add, EReal.top_sub_coe]
      rcases eq_or_ne (lagrangian f g L x₀ y) ⊥ with hsb | hsb
      · rw [hsb, sub_eq_add_neg, EReal.neg_bot, EReal.top_add_top]
      · rw [← EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hx₀t y) hsb,
          EReal.top_sub_coe]
  rcases eq_or_ne (g (L x₀)) ⊤ with hgx₀t | hgx₀t
  · simp only [primalObj_apply, hgx₀t, EReal.add_top_of_ne_bot (hf_prop.ne_bot x₀), EReal.sub_top]
    exact bot_le
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ Y) g y) ⊤ with hyt | hyt
  · rw [lagrangian_of_ne_top g L hx₀t y, show f x₀ + (⟪L x₀, y⟫_ℝ : EReal) -
        TauCeti.fenchelConjugate (innerₗ Y) g y = ⊥ by rw [hyt, EReal.sub_top],
      ← EReal.coe_toReal (lagrangian_ne_top_of_ne_top hg_prop L hxt y₀)
        (lagrangian_ne_bot_of_ne_top hf_prop.ne_bot L x hy₀_top), EReal.coe_sub_bot]
    exact le_top
  have hfy_x₀ := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ Y) hgx₀t hyt
  rw [innerₗ_apply_apply] at hfy_x₀
  have hfy_x_eq :=
    TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ Y) hy₀
  rw [innerₗ_apply_apply] at hfy_x_eq
  rw [primalObj_apply, primalObj_apply, lagrangian_of_ne_top g L hxt y₀,
    lagrangian_of_ne_top g L hx₀t y, ← EReal.coe_toReal hxt (hf_prop.ne_bot x),
    ← EReal.coe_toReal hgLx_top hgLx_bot, ← EReal.coe_toReal hx₀t (hf_prop.ne_bot x₀),
    ← EReal.coe_toReal hgx₀t (hg_prop.ne_bot _), ← EReal.coe_toReal hy₀_top (hgs_bot y₀),
    ← EReal.coe_toReal hyt (hgs_bot y)]
  norm_cast
  linarith

end NonVacuityAndBridge

end

end Papers.arxiv_2410_20977

end
