module

/- Source paper attribution (adapted work):
   Adapted from: Henry W J Reeve, "A short proof of the
   Dvoretzky--Kiefer--Wolfowitz--Massart inequality", arXiv:2403.16651 (v1),
   https://arxiv.org/abs/2403.16651v1. Copyright (c) 2024 Henry W J Reeve,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied. -/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Statistics.CoinBetting.BinaryInverse

/-!
# Topological Implicit Crossing, Binary KL Modulus, and Minimax Saddle Point

This module formalizes the topological implicit function machinery, the binary Kullback–Leibler
modulus of continuity, and the minimax saddle-point theorem for the localized empirical process
error function from Henry W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality* (`arXiv:2403.16651v1`).

## Main declarations

* `Papers.arxiv_2403_16651.IsSignMonotonicOn`, `Papers.arxiv_2403_16651.implicitCrossingFun`,
  `Papers.arxiv_2403_16651.generalised_implicit_function_theorem`,
  `generalised_implicit_function_theorem_borel`: sign-monotonicity on extended
  real subsets and the topological implicit crossing theorem.
* `Papers.arxiv_2403_16651.dkwmEps`, `Papers.arxiv_2403_16651.klModulus`,
  `Papers.arxiv_2403_16651.bijOn_binaryKLDiv_add`, `Papers.arxiv_2403_16651.continuous_klModulus`,
  `Papers.arxiv_2403_16651.continuousOn_klModulus`: sample scale parameter, strict monotonicity and
  bijectivity of shifted binary KL divergence, and continuity of the binary KL modulus of
  continuity.
* `Papers.arxiv_2403_16651.dkwmDelta`, `Papers.arxiv_2403_16651.strictConcaveOn_dkwmDelta_fst`,
  `Papers.arxiv_2403_16651.exists_dkwmDelta_saddlePoint`,
  `exists_dkwmDelta_saddlePoint_Icc`: localized martingale error function, strict
  concavity in the probability argument, and existence of a saddle point attaining the binary KL
  modulus.

## Source correspondence

* `main.tex`:
  * `\label{eq:signMonotonicityCondition}` and `\label{lemma:generalisedImplicitFunctionTheorem}`:
    `Papers.arxiv_2403_16651.IsSignMonotonicOn`, `Papers.arxiv_2403_16651.isSignMonotonicOn_iff`,
    `Papers.arxiv_2403_16651.isSignMonotonicOn_iff_mem_prod_union`,
    `Papers.arxiv_2403_16651.isSignMonotonicOn_of_monotoneOn_subsingleton_zero`,
    `Papers.arxiv_2403_16651.implicitCrossingFun`,
    `Papers.arxiv_2403_16651.generalised_implicit_function_theorem`,
    `Papers.arxiv_2403_16651.generalised_implicit_function_theorem_borel`.
  * `\label{lemma:modulusContinuityWellDefinedByKLProperty}` and
    `\label{lemma:checkContinuityModulusIsCont}`:
    `Papers.arxiv_2403_16651.dkwmEps`, `Papers.arxiv_2403_16651.strictMonoOn_binaryKLDiv_add`,
    `continuousOn_binaryKLDiv_add`, `bijOn_binaryKLDiv_add`,
    `Papers.arxiv_2403_16651.existsUnique_binaryKLDiv_add_eq`,
    `Papers.arxiv_2403_16651.binaryKLDiv_add_lt_of_exp_neg_lt`, `Papers.arxiv_2403_16651.klModulus`,
    `continuous_klModulus`, `continuousOn_klModulus`.
  * `\label{lemma:technicalLemma}`:
    `Papers.arxiv_2403_16651.dkwmDelta`, `Papers.arxiv_2403_16651.dkwmDelta_nonneg`,
    `Papers.arxiv_2403_16651.continuousOn_dkwmDelta_fst`,
    `Papers.arxiv_2403_16651.strictConcaveOn_dkwmDelta_fst`,
    `Papers.arxiv_2403_16651.exists_dkwmDelta_saddlePoint`,
    `Papers.arxiv_2403_16651.exists_dkwmDelta_saddlePoint_Icc`.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2403_16651

/-! ### 1. Sign-Monotonicity and the Topological Implicit Crossing Theorem -/

section ImplicitCrossing

/-- A function `g : EReal → EReal` is sign-monotonic on `Y : Set EReal` if whenever `ya, yb ∈ Y`
satisfy `ya < yb`, either `g ya < 0` or `0 < g yb` (equivalently, `(g ya, g yb)` lies in
`([-∞, 0) × [-∞, ∞]) ∪ ([-∞, ∞] × (0, ∞])`). -/
def IsSignMonotonicOn (g : EReal → EReal) (Y : Set EReal) : Prop :=
  ∀ ⦃ya⦄, ya ∈ Y → ∀ ⦃yb⦄, yb ∈ Y → ya < yb → g ya < 0 ∨ 0 < g yb

/-- Definitional unfolding of `IsSignMonotonicOn`. -/
theorem isSignMonotonicOn_def (g : EReal → EReal) (Y : Set EReal) :
    IsSignMonotonicOn g Y ↔
      ∀ ⦃ya⦄, ya ∈ Y → ∀ ⦃yb⦄, yb ∈ Y → ya < yb → g ya < 0 ∨ 0 < g yb :=
  Iff.rfl

@[simp, grind =]
theorem isSignMonotonicOn_iff {g : EReal → EReal} {Y : Set EReal} :
    IsSignMonotonicOn g Y ↔ ∀ ya ∈ Y, ∀ yb ∈ Y, ya < yb → g ya < 0 ∨ 0 < g yb :=
  Iff.rfl

/-- Product-union characterization of `IsSignMonotonicOn`: for all `ya, yb ∈ Y` with `ya < yb`,
`(g ya, g yb) ∈ ([-∞, 0) × [-∞, ∞]) ∪ ([-∞, ∞] × (0, ∞])`. -/
theorem isSignMonotonicOn_iff_mem_prod_union {g : EReal → EReal} {Y : Set EReal} :
    IsSignMonotonicOn g Y ↔
      ∀ ⦃ya⦄, ya ∈ Y → ∀ ⦃yb⦄, yb ∈ Y → ya < yb →
        (g ya, g yb) ∈ (Set.Ico ⊥ 0 ×ˢ Set.Icc ⊥ ⊤) ∪ (Set.Icc ⊥ ⊤ ×ˢ Set.Ioc 0 ⊤) := by
  simp [IsSignMonotonicOn]

/-- Sufficient condition for sign-monotonicity: any function that is monotone on `Y` and vanishes
at most once on `Y` is sign-monotonic on `Y`. -/
theorem isSignMonotonicOn_of_monotoneOn_subsingleton_zero {g : EReal → EReal} {Y : Set EReal}
    (hmono : MonotoneOn g Y) (hzero : {y ∈ Y | g y = 0}.Subsingleton) :
    IsSignMonotonicOn g Y := by
  intro ya hya yb hyb hab
  by_contra h
  push Not at h
  have hle : g ya ≤ g yb := hmono hya hyb hab.le
  exact hab.ne (hzero ⟨hya, le_antisymm (hle.trans h.2) h.1⟩
    ⟨hyb, le_antisymm h.2 (h.1.trans hle)⟩)

/-- Any strictly increasing function on `Y : Set EReal` is sign-monotonic on `Y`. -/
theorem isSignMonotonicOn_of_strictMonoOn {g : EReal → EReal} {Y : Set EReal}
    (hstrict : StrictMonoOn g Y) : IsSignMonotonicOn g Y :=
  isSignMonotonicOn_of_monotoneOn_subsingleton_zero hstrict.monotoneOn fun _ ha _ hb ↦
    hstrict.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)

/-- The implicit zero-crossing function associated to `Y : Set EReal` and `Γ : X → EReal → EReal`,
equal to `sSup Y` when `Γ x y < 0` for all `y ∈ Y`, and `sInf {y ∈ Y | 0 ≤ Γ x y}` otherwise. -/
noncomputable def implicitCrossingFun {X : Type*} (Y : Set EReal) (Γ : X → EReal → EReal)
    (x : X) : EReal :=
  @ite _ (∀ y ∈ Y, Γ x y < 0) (Classical.propDecidable _) (sSup Y) (sInf {y ∈ Y | 0 ≤ Γ x y})

/-- Definitional formula for `implicitCrossingFun`. -/
theorem implicitCrossingFun_def {X : Type*} (Y : Set EReal) (Γ : X → EReal → EReal) (x : X) :
    implicitCrossingFun Y Γ x =
      @ite _ (∀ y ∈ Y, Γ x y < 0) (Classical.propDecidable _)
        (sSup Y) (sInf {y ∈ Y | 0 ≤ Γ x y}) := by rfl

/-- When `Γ x y < 0` for all `y ∈ Y`, `implicitCrossingFun Y Γ x = sSup Y`. -/
theorem implicitCrossingFun_of_forall_neg {X : Type*} {Y : Set EReal} {Γ : X → EReal → EReal}
    {x : X} (h : ∀ y ∈ Y, Γ x y < 0) : implicitCrossingFun Y Γ x = sSup Y := by
  rw [implicitCrossingFun_def, ite_eq_left h]

/-- When `0 ≤ Γ x y` for some `y ∈ Y`, `implicitCrossingFun Y Γ x = sInf {y ∈ Y | 0 ≤ Γ x y}`. -/
theorem implicitCrossingFun_of_exists_nonneg {X : Type*} {Y : Set EReal} {Γ : X → EReal → EReal}
    {x : X} (h : ∃ y ∈ Y, 0 ≤ Γ x y) :
    implicitCrossingFun Y Γ x = sInf {y ∈ Y | 0 ≤ Γ x y} := by
  rcases h with ⟨y, hy, hnonneg⟩
  rw [implicitCrossingFun_def, ite_eq_right fun hall ↦ not_lt_of_ge hnonneg (hall y hy)]

/-- Lower bound `sInf Y ≤ implicitCrossingFun Y Γ x` for nonempty `Y`. -/
theorem sInf_le_implicitCrossingFun {X : Type*} {Y : Set EReal} (hY_ne : Y.Nonempty)
    (Γ : X → EReal → EReal) (x : X) : sInf Y ≤ implicitCrossingFun Y Γ x := by
  by_cases h : ∀ y ∈ Y, Γ x y < 0
  · rw [implicitCrossingFun_of_forall_neg h]
    rcases hY_ne with ⟨y, hy⟩
    exact (sInf_le hy).trans (le_sSup hy)
  · push Not at h
    rw [implicitCrossingFun_of_exists_nonneg h]
    exact le_sInf fun _ hy ↦ sInf_le hy.1

/-- Upper bound `implicitCrossingFun Y Γ x ≤ sSup Y`. -/
theorem implicitCrossingFun_le_sSup {X : Type*} (Y : Set EReal)
    (Γ : X → EReal → EReal) (x : X) : implicitCrossingFun Y Γ x ≤ sSup Y := by
  by_cases h : ∀ y ∈ Y, Γ x y < 0
  · rw [implicitCrossingFun_of_forall_neg h]
  · push Not at h
    rw [implicitCrossingFun_of_exists_nonneg h]
    rcases h with ⟨y, hy, hnonneg⟩
    exact (sInf_le (Set.mem_sep hy hnonneg)).trans (le_sSup hy)

/-- For any nonempty `Y : Set EReal`, `implicitCrossingFun Y Γ x` lies in `closure Y`. -/
theorem implicitCrossingFun_mem_closure {X : Type*} {Y : Set EReal} (hY_ne : Y.Nonempty)
    (Γ : X → EReal → EReal) (x : X) : implicitCrossingFun Y Γ x ∈ closure Y := by
  by_cases h : ∀ y ∈ Y, Γ x y < 0
  · rw [implicitCrossingFun_of_forall_neg h]
    exact csSup_mem_closure hY_ne (OrderTop.bddAbove Y)
  · push Not at h
    rw [implicitCrossingFun_of_exists_nonneg h]
    rcases h with ⟨y, hy, hnonneg⟩
    exact closure_mono (sep_subset Y _)
      (csInf_mem_closure ⟨y, Set.mem_sep hy hnonneg⟩ (OrderBot.bddBelow _))

/-- If `Γ x` is sign-monotonic on `Y` and vanishes at `y ∈ Y`, then
`implicitCrossingFun Y Γ x = y`. -/
theorem implicitCrossingFun_eq_of_eq_zero {X : Type*} {Y : Set EReal} {Γ : X → EReal → EReal}
    {x : X} {y : EReal} (hsign : IsSignMonotonicOn (Γ x) Y) (hy : y ∈ Y) (h0 : Γ x y = 0) :
    implicitCrossingFun Y Γ x = y := by
  rw [implicitCrossingFun_of_exists_nonneg ⟨y, hy, h0.ge⟩]
  refine le_antisymm (sInf_le (Set.mem_sep hy h0.ge)) (le_sInf fun z hz ↦ ?_)
  by_contra hlt
  rcases hsign hz.1 hy (lt_of_not_ge hlt) with hneg | hpos
  · exact not_lt_of_ge hz.2 hneg
  · exact hpos.ne' h0

private lemma neg_of_lt_implicitCrossingFun {X : Type*} {Y : Set EReal} {Γ : X → EReal → EReal}
    {x : X} {y : EReal} (hy : y ∈ Y) (hlt : y < implicitCrossingFun Y Γ x) : Γ x y < 0 := by
  by_cases h : ∀ z ∈ Y, Γ x z < 0
  · exact h y hy
  · push Not at h
    rw [implicitCrossingFun_of_exists_nonneg h] at hlt
    exact lt_of_not_ge fun hnn ↦ not_le_of_gt hlt (sInf_le (Set.mem_sep hy hnn))

private lemma pos_of_implicitCrossingFun_lt {X : Type*} {Y : Set EReal} {Γ : X → EReal → EReal}
    {x : X} {y : EReal} (hsign : IsSignMonotonicOn (Γ x) Y) (hy : y ∈ Y)
    (hlt : implicitCrossingFun Y Γ x < y) : 0 < Γ x y := by
  have hnot_all : ¬ ∀ z ∈ Y, Γ x z < 0 := fun hall ↦
    not_le_of_gt (implicitCrossingFun_of_forall_neg hall ▸ hlt) (le_sSup hy)
  push Not at hnot_all
  rw [implicitCrossingFun_of_exists_nonneg hnot_all, sInf_lt_iff] at hlt
  rcases hlt with ⟨z, ⟨hzY, hz0⟩, hzy⟩
  exact (hsign hzY hy hzy).resolve_left (not_lt_of_ge hz0)

/-- Sign-separation property of `implicitCrossingFun`: whenever `Γ x` is sign-monotonic on `Y`,
`0 < Γ x y * (y - implicitCrossingFun Y Γ x)` for every `y ∈ Y \ {implicitCrossingFun Y Γ x}`. -/
theorem implicitCrossingFun_mul_sub_pos {X : Type*} {Y : Set EReal} {Γ : X → EReal → EReal}
    {x : X} (hsign : IsSignMonotonicOn (Γ x) Y) {y : EReal}
    (hy : y ∈ Y \ {implicitCrossingFun Y Γ x}) :
    0 < Γ x y * (y - implicitCrossingFun Y Γ x) := by
  rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.mp hy.2) with hlt | hgt
  · exact EReal.mul_pos_iff.mpr (.inr ⟨neg_of_lt_implicitCrossingFun hy.1 hlt,
      (EReal.sub_neg (.inl hlt.ne_top) (.inr hlt.ne_bot)).mpr hlt⟩)
  · exact EReal.mul_pos_iff.mpr (.inl ⟨pos_of_implicitCrossingFun_lt hsign hy.1 hgt,
      EReal.sub_pos.mpr hgt⟩)

/-- Continuity of `implicitCrossingFun Y Γ` under sign-monotonicity in `y ∈ Y` and pointwise
continuity in `x : X` on a nonempty order-connected subset `Y : Set EReal`. -/
theorem continuous_implicitCrossingFun {X : Type*} [TopologicalSpace X] {Y : Set EReal}
    (hY_ne : Y.Nonempty) (hY_conn : Set.OrdConnected Y) {Γ : X → EReal → EReal}
    (hsign : ∀ x, IsSignMonotonicOn (Γ x) Y) (hcont : ∀ y ∈ Y, Continuous fun x ↦ Γ x y) :
    Continuous (implicitCrossingFun Y Γ) := by
  rw [continuous_iff_lower_upperSemicontinuous]
  refine ⟨fun x₀ a ha ↦ ?_, fun x₀ b hb ↦ ?_⟩
  · rcases lt_or_ge a (sInf Y) with ha_inf | ha_inf
    · exact Eventually.of_forall fun x ↦ ha_inf.trans_le (sInf_le_implicitCrossingFun hY_ne Γ x)
    · obtain ⟨m, ham, hmγ⟩ := exists_between ha
      obtain ⟨y₁, hy₁Y, hy₁m⟩ := sInf_lt_iff.mp (ha_inf.trans_lt ham)
      obtain ⟨y₂, hy₂Y, hmy₂⟩ :=
        lt_sSup_iff.mp (hmγ.trans_le (implicitCrossingFun_le_sSup Y Γ x₀))
      have hmY : m ∈ Y := hY_conn.out hy₁Y hy₂Y ⟨hy₁m.le, hmy₂.le⟩
      filter_upwards [(isOpen_lt (hcont m hmY) continuous_const).mem_nhds
        (neg_of_lt_implicitCrossingFun hmY hmγ)] with x hx
      refine ham.trans_le ?_
      by_cases hall : ∀ y ∈ Y, Γ x y < 0
      · exact implicitCrossingFun_of_forall_neg hall ▸ le_sSup hmY
      · push Not at hall
        rw [implicitCrossingFun_of_exists_nonneg hall]
        refine le_sInf fun y hy ↦ le_of_not_gt fun hlt ↦ ?_
        exact (hsign x hy.1 hmY hlt).elim (not_lt_of_ge hy.2) (fun hpos ↦ not_lt_of_ge hpos.le hx)
  · rcases lt_or_ge (sSup Y) b with hb_sup | hb_sup
    · exact Eventually.of_forall fun x ↦
        (implicitCrossingFun_le_sSup Y Γ x).trans_lt hb_sup
    · obtain ⟨m, hγm, hmb⟩ := exists_between hb
      have hnot_all : ¬ ∀ y ∈ Y, Γ x₀ y < 0 := fun hall ↦
        lt_irrefl _ (implicitCrossingFun_of_forall_neg hall ▸ hb.trans_le hb_sup)
      push Not at hnot_all
      have hinf_lt : sInf {z ∈ Y | 0 ≤ Γ x₀ z} < m := by
        rwa [← implicitCrossingFun_of_exists_nonneg hnot_all]
      obtain ⟨z, ⟨hzY, hz0⟩, hzm⟩ := sInf_lt_iff.mp hinf_lt
      have hγ_le_z : implicitCrossingFun Y Γ x₀ ≤ z :=
        implicitCrossingFun_of_exists_nonneg hnot_all ▸ sInf_le (Set.mem_sep hzY hz0)
      obtain ⟨y₀, hy₀Y, hγy₀, hy₀b⟩ :
          ∃ y₀ ∈ Y, implicitCrossingFun Y Γ x₀ < y₀ ∧ y₀ < b := by
        rcases hγ_le_z.eq_or_lt with _ | hγ_lt
        · obtain ⟨y₂, hy₂Y, hmy₂⟩ := lt_sSup_iff.mp (hmb.trans_le hb_sup)
          exact ⟨m, hY_conn.out hzY hy₂Y ⟨hzm.le, hmy₂.le⟩, hγm, hmb⟩
        · exact ⟨z, hzY, hγ_lt, hzm.trans hmb⟩
      filter_upwards [(isOpen_lt continuous_const (hcont y₀ hy₀Y)).mem_nhds
        (pos_of_implicitCrossingFun_lt (hsign x₀) hy₀Y hγy₀)] with x hx
      rw [implicitCrossingFun_of_exists_nonneg ⟨y₀, hy₀Y, hx.le⟩]
      exact (sInf_le (Set.mem_sep hy₀Y hx.le)).trans_lt hy₀b

/-- **Topological implicit crossing theorem**: for any topological space `X`, any nonempty
order-connected `Y : Set EReal`, and any `Γ : X → EReal → EReal` that is sign-monotonic in `y ∈ Y`
and continuous in `x : X`, `implicitCrossingFun Y Γ` is continuous (both into `EReal` and into
`closure Y`) and satisfies `0 < Γ x y * (y - implicitCrossingFun Y Γ x)` for all `x : X` and
`y ∈ Y \ {implicitCrossingFun Y Γ x}`. -/
theorem generalised_implicit_function_theorem {X : Type*} [TopologicalSpace X] {Y : Set EReal}
    (hY_ne : Y.Nonempty) (hY_conn : Set.OrdConnected Y) {Γ : X → EReal → EReal}
    (hsign : ∀ x, IsSignMonotonicOn (Γ x) Y) (hcont : ∀ y ∈ Y, Continuous fun x ↦ Γ x y) :
    Continuous (implicitCrossingFun Y Γ) ∧
      Continuous (fun x : X ↦
        (⟨implicitCrossingFun Y Γ x, implicitCrossingFun_mem_closure hY_ne Γ x⟩ :
          ↥(closure Y))) ∧
      ∀ (x : X), ∀ y ∈ Y \ {implicitCrossingFun Y Γ x},
        0 < Γ x y * (y - implicitCrossingFun Y Γ x) := by
  have hcont_γ := continuous_implicitCrossingFun hY_ne hY_conn hsign hcont
  exact ⟨hcont_γ, hcont_γ.subtype_mk _, fun x _ hy ↦ implicitCrossingFun_mul_sub_pos (hsign x) hy⟩

/-- Specialization of the topological implicit crossing theorem to Borel subsets
`X : Set (EuclideanSpace ℝ (Fin d))`: in addition to continuity into `closure Y` and strict sign
separation, Borel preimages under `implicitCrossingFun Y Γ` push forward to Borel subsets of
`EuclideanSpace ℝ (Fin d)`. -/
theorem generalised_implicit_function_theorem_borel {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : MeasurableSet X) {Y : Set EReal}
    (hY_ne : Y.Nonempty) (hY_conn : Set.OrdConnected Y) {Γ : X → EReal → EReal}
    (hsign : ∀ x, IsSignMonotonicOn (Γ x) Y) (hcont : ∀ y ∈ Y, Continuous fun x ↦ Γ x y) :
    Continuous (fun x : X ↦
      (⟨implicitCrossingFun Y Γ x, implicitCrossingFun_mem_closure hY_ne Γ x⟩ :
        ↥(closure Y))) ∧
      (∀ ⦃B : Set EReal⦄, MeasurableSet B →
        MeasurableSet (Subtype.val '' (implicitCrossingFun Y Γ ⁻¹' B))) ∧
      ∀ (x : X), ∀ y ∈ Y \ {implicitCrossingFun Y Γ x},
        0 < Γ x y * (y - implicitCrossingFun Y Γ x) := by
  obtain ⟨hcont_γ, hcont_cl, hpos⟩ :=
    generalised_implicit_function_theorem hY_ne hY_conn hsign hcont
  exact ⟨hcont_cl, fun _ hB ↦
    (MeasurableEmbedding.subtype_coe hX).measurableSet_image.mpr (hcont_γ.measurable hB), hpos⟩

end ImplicitCrossing

/-! ### 2. Scale Parameter, Shifted Binary KL Bijection, and Binary KL Modulus -/

section KLModulus

/-- Sample scale parameter `ε(n, δ) = log (1 / δ) / n` in the localized DKWM inequality. -/
noncomputable def dkwmEps (n : ℕ) (δ : ℝ) : ℝ :=
  Real.log (1 / δ) / (n : ℝ)

/-- Definitional formula for `dkwmEps`. -/
theorem dkwmEps_def (n : ℕ) (δ : ℝ) : dkwmEps n δ = Real.log (1 / δ) / (n : ℝ) := by rfl

/-- Nonnegativity of `dkwmEps n δ` for `δ ∈ (0, 1]`. -/
theorem dkwmEps_nonneg {n : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) : 0 ≤ dkwmEps n δ :=
  div_nonneg (Real.log_nonneg ((one_le_div hδ.1).mpr hδ.2)) (Nat.cast_nonneg n)

/-- Strict positivity of `dkwmEps n δ` for `0 < n` and `δ ∈ (0, 1)`. -/
theorem dkwmEps_pos {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : δ ∈ Set.Ioo 0 1) : 0 < dkwmEps n δ :=
  div_pos (Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)) (Nat.cast_pos.mpr hn)

/-- Exponential inversion identity `exp (-n * dkwmEps n δ) = δ` for `0 < n` and `0 < δ`. -/
theorem exp_neg_mul_dkwmEps {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ) :
    Real.exp (-(n : ℝ) * dkwmEps n δ) = δ := by
  rw [dkwmEps_def, neg_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), one_div,
    Real.log_inv, neg_neg, Real.exp_log hδ]

private lemma binaryKL_eq_ofReal_binaryKLDiv (a : unitInterval) {b : unitInterval}
    (hb : (b : ℝ) ∈ Set.Ioo 0 1) :
    InformationTheory.binaryKL a b =
      ENNReal.ofReal (InformationTheory.binaryKLDiv (a : ℝ) (b : ℝ)) := by
  rw [InformationTheory.binaryKL_of_pos_of_lt_one a hb.1 hb.2, ← InformationTheory.binaryKLDiv_def]

/-- For `p ∈ (0, 1)`, `η ↦ binaryKLDiv (p + η) p` is strictly increasing on `[0, 1 - p]`. -/
theorem strictMonoOn_binaryKLDiv_add {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun η ↦ InformationTheory.binaryKLDiv (p + η) p) (Set.Icc 0 (1 - p)) := by
  intro η₁ hη₁ η₂ hη₂ h12
  let u₁ : unitInterval := ⟨p + η₁, ⟨by linarith [hp.1, hη₁.1], by linarith [hη₁.2]⟩⟩
  let u₂ : unitInterval := ⟨p + η₂, ⟨by linarith [hp.1, hη₂.1], by linarith [hη₂.2]⟩⟩
  let q : unitInterval := ⟨p, ⟨hp.1.le, hp.2.le⟩⟩
  have hlt : InformationTheory.binaryKL u₁ q < InformationTheory.binaryKL u₂ q :=
    InformationTheory.binaryKL_strictMono_left hp.1
      (show (q : ℝ) ≤ u₁ by change p ≤ p + η₁; linarith [hη₁.1])
      (show (u₁ : ℝ) < u₂ by change p + η₁ < p + η₂; linarith)
  rw [binaryKL_eq_ofReal_binaryKLDiv u₁ hp, binaryKL_eq_ofReal_binaryKLDiv u₂ hp] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp (bot_le.trans_lt hlt))).mp hlt

/-- For `p ∈ (0, 1)`, `η ↦ binaryKLDiv (p + η) p` is continuous on `[0, 1 - p]`. -/
theorem continuousOn_binaryKLDiv_add {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ContinuousOn (fun η ↦ InformationTheory.binaryKLDiv (p + η) p) (Set.Icc 0 (1 - p)) :=
  InformationTheory.continuousOn_binaryKLDiv_prod.comp
    ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
    fun _ _ ↦ ⟨trivial, hp⟩

/-- For `p ∈ (0, 1)`, `η ↦ binaryKLDiv (p + η) p` is a bijection from `[0, 1 - p]` onto
`[0, log (1 / p)]`. -/
theorem bijOn_binaryKLDiv_add {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Set.BijOn (fun η ↦ InformationTheory.binaryKLDiv (p + η) p)
      (Set.Icc 0 (1 - p)) (Set.Icc 0 (Real.log (1 / p))) := by
  let f : ℝ → ℝ := fun η ↦ InformationTheory.binaryKLDiv (p + η) p
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f (1 - p) = Real.log (1 / p) := by simp [f, one_div, Real.log_inv]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
  have hmono := (strictMonoOn_binaryKLDiv_add hp).monotoneOn
  refine ⟨fun η hη ↦ ?_, (strictMonoOn_binaryKLDiv_add hp).injOn, ?_⟩
  · exact ⟨hf0 ▸ hmono ⟨le_rfl, h1p⟩ hη hη.1, hf1 ▸ hmono hη ⟨h1p, le_rfl⟩ hη.2⟩
  · have hivt : Set.Icc (f 0) (f (1 - p)) ⊆ f '' Set.Icc 0 (1 - p) :=
      intermediate_value_Icc h1p (continuousOn_binaryKLDiv_add hp)
    rwa [hf0, hf1] at hivt

/-- For `0 ≤ ε` and `p ∈ (0, exp (-ε)]`, there exists a unique `η ∈ [0, 1 - p]` with
`binaryKLDiv (p + η) p = ε`. -/
theorem existsUnique_binaryKLDiv_add_eq {p ε : ℝ} (hε : 0 ≤ ε)
    (hp : p ∈ Set.Ioc 0 (Real.exp (-ε))) :
    ∃! η, η ∈ Set.Icc 0 (1 - p) ∧ InformationTheory.binaryKLDiv (p + η) p = ε := by
  have hexp_le : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rcases (hp.2.trans hexp_le).eq_or_lt with hp1 | hp1
  · subst hp1
    have hε0 : ε = 0 := by linarith [Real.one_le_exp_iff.mp hp.2]
    subst hε0
    exact ⟨0, ⟨by simp, by simp⟩, fun η ⟨hη, _⟩ ↦ by linarith [hη.1, hη.2]⟩
  · have hlog : ε ≤ Real.log (1 / p) := by
      rw [one_div, Real.log_inv]
      linarith [show Real.log p ≤ -ε by simpa [Real.log_exp] using Real.log_le_log hp.1 hp.2]
    have hbij := bijOn_binaryKLDiv_add ⟨hp.1, hp1⟩
    obtain ⟨η₀, hη₀_mem, hη₀_eq⟩ := hbij.surjOn ⟨hε, hlog⟩
    exact ⟨η₀, ⟨hη₀_mem, hη₀_eq⟩, fun η ⟨hη_mem, hη_eq⟩ ↦
      hbij.injOn hη_mem hη₀_mem (hη_eq.trans hη₀_eq.symm)⟩

/-- Whenever `p ∈ (exp (-ε), 1]` and `η ∈ [0, 1 - p]`, `binaryKLDiv (p + η) p < ε`. -/
theorem binaryKLDiv_add_lt_of_exp_neg_lt {p ε η : ℝ} (hp : p ∈ Set.Ioc (Real.exp (-ε)) 1)
    (hη : η ∈ Set.Icc 0 (1 - p)) :
    InformationTheory.binaryKLDiv (p + η) p < ε := by
  have hp0 : 0 < p := (Real.exp_pos (-ε)).trans hp.1
  have hlog : Real.log (1 / p) < ε := by
    rw [one_div, Real.log_inv]
    linarith [show -ε < Real.log p by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (-ε)) hp.1]
  rcases hp.2.eq_or_lt with rfl | hp1
  · obtain rfl : η = 0 := by linarith [hη.1, hη.2]
    simpa using hlog
  · exact ((bijOn_binaryKLDiv_add ⟨hp0, hp1⟩).mapsTo hη).2.trans_lt hlog

/-- Binary Kullback–Leibler modulus of continuity `ω(p, ε)`: for `0 ≤ ε`, equal to the unique
`η ∈ [0, 1 - p]` satisfying `binaryKLDiv (p + η) p = ε` when `p ∈ (0, exp (-ε)]`, equal to
`1 - p` when `p ∈ (exp (-ε), 1]`, and `0` otherwise. -/
noncomputable def klModulus (p ε : ℝ) : ℝ :=
  if h : 0 ≤ ε ∧ p ∈ Set.Ioc 0 (Real.exp (-ε)) then
    (existsUnique_binaryKLDiv_add_eq h.1 h.2).choose
  else if 0 ≤ ε ∧ p ∈ Set.Ioc (Real.exp (-ε)) 1 then
    1 - p
  else
    0

/-- Definitional formula for `klModulus`. -/
theorem klModulus_def (p ε : ℝ) :
    klModulus p ε =
      if h : 0 ≤ ε ∧ p ∈ Set.Ioc 0 (Real.exp (-ε)) then
        (existsUnique_binaryKLDiv_add_eq h.1 h.2).choose
      else if 0 ≤ ε ∧ p ∈ Set.Ioc (Real.exp (-ε)) 1 then
        1 - p
      else
        0 := by rfl

private lemma klModulus_spec {p ε : ℝ} (hε : 0 ≤ ε) (hp : p ∈ Set.Ioc 0 (Real.exp (-ε))) :
    klModulus p ε ∈ Set.Icc 0 (1 - p) ∧
      InformationTheory.binaryKLDiv (p + klModulus p ε) p = ε := by
  have h : 0 ≤ ε ∧ p ∈ Set.Ioc 0 (Real.exp (-ε)) := ⟨hε, hp⟩
  rw [klModulus_def, dite_eq_left h]
  exact (existsUnique_binaryKLDiv_add_eq h.1 h.2).choose_spec.1

@[simp, grind =]
theorem klModulus_zero_left (ε : ℝ) : klModulus 0 ε = 0 := by
  rw [klModulus_def, dite_eq_right (fun h ↦ lt_irrefl 0 h.2.1),
    ite_eq_right (fun h ↦ not_le_of_gt h.2.1 (Real.exp_pos (-ε)).le)]

@[simp, grind =]
theorem klModulus_one_left (ε : ℝ) : klModulus 1 ε = 0 := by
  by_cases h1 : 0 ≤ ε ∧ (1 : ℝ) ∈ Set.Ioc 0 (Real.exp (-ε))
  · linarith [(klModulus_spec h1.1 h1.2).1.1, (klModulus_spec h1.1 h1.2).1.2]
  · rw [klModulus_def, dite_eq_right h1]; split_ifs <;> ring

@[simp, grind =]
theorem klModulus_zero_right (p : ℝ) : klModulus p 0 = 0 := by
  by_cases hp : p ∈ Set.Ioc 0 (Real.exp (-0))
  · obtain ⟨hmem, heq⟩ := klModulus_spec le_rfl hp
    simp only [neg_zero, Real.exp_zero] at hp
    rcases hp.2.eq_or_lt with rfl | hp1
    · linarith [hmem.1, hmem.2]
    · have hp_add : p + klModulus p 0 ∈ Set.Icc 0 1 :=
        ⟨by linarith [hp.1, hmem.1], by linarith [hmem.2]⟩
      linarith [(InformationTheory.binaryKLDiv_eq_zero_iff hp_add ⟨hp.1, hp1⟩).mp heq]
  · rw [klModulus_def, dite_eq_right fun h ↦ hp h.2, ite_eq_right]
    rintro ⟨_, hlt, hle⟩
    simp only [neg_zero, Real.exp_zero] at hlt
    linarith

/-- For `p ∈ (exp (-ε), 1]`, `klModulus p ε = 1 - p`. -/
theorem klModulus_of_gt_exp_neg {p ε : ℝ} (hp : p ∈ Set.Ioc (Real.exp (-ε)) 1) :
    klModulus p ε = 1 - p := by
  have hε : 0 ≤ ε := by
    have hexp : Real.exp (-ε) < Real.exp 0 := by simpa using hp.1.trans_le hp.2
    linarith [Real.exp_lt_exp.mp hexp]
  rw [klModulus_def, dite_eq_right fun h ↦ not_lt_of_ge h.2.2 hp.1, ite_eq_left ⟨hε, hp⟩]

/-- At the critical boundary `p = exp (-ε)` with `0 ≤ ε`,
`klModulus (exp (-ε)) ε = 1 - exp (-ε)`. -/
theorem klModulus_exp_neg {ε : ℝ} (hε : 0 ≤ ε) :
    klModulus (Real.exp (-ε)) ε = 1 - Real.exp (-ε) := by
  have hp : Real.exp (-ε) ∈ Set.Ioc 0 (Real.exp (-ε)) := ⟨Real.exp_pos (-ε), le_rfl⟩
  refine (existsUnique_binaryKLDiv_add_eq hε hp).unique (klModulus_spec hε hp) ⟨?_, ?_⟩
  · exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), le_rfl⟩
  · simp [Real.log_exp]

/-- For `p ∈ [exp (-ε), 1]`, `klModulus p ε = 1 - p`. -/
theorem klModulus_of_ge_exp_neg {p ε : ℝ} (hp : p ∈ Set.Icc (Real.exp (-ε)) 1) :
    klModulus p ε = 1 - p := by
  rcases hp.1.eq_or_lt with h_eq | h_lt
  · subst p
    exact klModulus_exp_neg
      (by linarith [Real.exp_le_exp.mp (show Real.exp (-ε) ≤ Real.exp 0 by simpa using hp.2)])
  · exact klModulus_of_gt_exp_neg ⟨h_lt, hp.2⟩

/-- Outside `(0, 1]` or for `ε < 0`, `klModulus p ε = 0`. -/
theorem klModulus_eq_zero_of_not_mem {p ε : ℝ} (h : ε < 0 ∨ p ≤ 0 ∨ 1 < p) :
    klModulus p ε = 0 := by
  rw [klModulus_def, dite_eq_right, ite_eq_right]
  · rintro ⟨hε, hgt, hle⟩
    rcases h with hlt | hle0 | hgt1 <;> linarith [Real.exp_pos (-ε)]
  · rintro ⟨hε, hp0, hple⟩
    have hexp1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rcases h with hlt | hle0 | hgt1 <;> linarith

/-- Nonnegativity `0 ≤ klModulus p ε` for all `p, ε : ℝ`. -/
theorem klModulus_nonneg (p ε : ℝ) : 0 ≤ klModulus p ε := by
  by_cases h1 : 0 ≤ ε ∧ p ∈ Set.Ioc 0 (Real.exp (-ε))
  · exact (klModulus_spec h1.1 h1.2).1.1
  · rw [klModulus_def, dite_eq_right h1]
    split_ifs with h2 <;> [linarith [h2.2.2]; exact le_rfl]

/-- Upper bound `klModulus p ε ≤ 1 - p` whenever `p ≤ 1`. -/
theorem klModulus_le_one_sub {p : ℝ} (hp : p ≤ 1) (ε : ℝ) : klModulus p ε ≤ 1 - p := by
  by_cases h1 : 0 ≤ ε ∧ p ∈ Set.Ioc 0 (Real.exp (-ε))
  · exact (klModulus_spec h1.1 h1.2).1.2
  · rw [klModulus_def, dite_eq_right h1]
    split_ifs <;> [exact le_rfl; linarith]

/-- Sum bound `p + klModulus p ε ≤ 1` whenever `p ≤ 1`. -/
theorem add_klModulus_le_one {p : ℝ} (hp : p ≤ 1) (ε : ℝ) : p + klModulus p ε ≤ 1 := by
  linarith [klModulus_le_one_sub hp ε]

/-- Range membership `klModulus p ε ∈ [0, 1 - p]` for `p ∈ [0, 1]`. -/
theorem klModulus_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ε : ℝ) :
    klModulus p ε ∈ Set.Icc 0 (1 - p) :=
  ⟨klModulus_nonneg p ε, klModulus_le_one_sub hp.2 ε⟩

/-- Exact attainment `binaryKLDiv (p + klModulus p ε) p = ε` for `0 ≤ ε` and
`p ∈ (0, exp (-ε)]`. -/
theorem binaryKLDiv_add_klModulus_eq {p ε : ℝ} (hε : 0 ≤ ε) (hp : p ∈ Set.Ioc 0 (Real.exp (-ε))) :
    InformationTheory.binaryKLDiv (p + klModulus p ε) p = ε :=
  (klModulus_spec hε hp).2

/-- Strict positivity `0 < klModulus p ε` for `0 < ε` and `p ∈ (0, 1)`. -/
theorem klModulus_pos {p ε : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 1) : 0 < klModulus p ε := by
  rcases le_or_gt p (Real.exp (-ε)) with hle | hgt
  · refine lt_of_le_of_ne (klModulus_nonneg p ε) fun h0 ↦ ?_
    have heq := binaryKLDiv_add_klModulus_eq hε.le ⟨hp.1, hle⟩
    rw [← h0, add_zero, InformationTheory.binaryKLDiv_self] at heq
    exact hε.ne heq
  · rw [klModulus_of_gt_exp_neg ⟨hgt, hp.2.le⟩]; linarith [hp.2]

/-- Strict upper bound `p + klModulus p ε < 1` for `0 ≤ ε` and `p ∈ (0, exp (-ε))`. -/
theorem add_klModulus_lt_one {p ε : ℝ} (hε : 0 ≤ ε) (hp : p ∈ Set.Ioo 0 (Real.exp (-ε))) :
    p + klModulus p ε < 1 := by
  have hexp1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine lt_of_le_of_ne (add_klModulus_le_one (hp.2.le.trans hexp1) ε) fun h1 ↦ ?_
  have heq := binaryKLDiv_add_klModulus_eq hε ⟨hp.1, hp.2.le⟩
  rw [h1, InformationTheory.binaryKLDiv_one_left] at heq
  exact hp.2.ne (by rw [← Real.exp_log hp.1]; congr 1; linarith)

/-- Strict sublevel bound: if `p ∈ (0, 1)`, `0 ≤ η`, and `η < klModulus p ε`, then
`binaryKLDiv (p + η) p < ε`. -/
theorem binaryKLDiv_add_lt_of_lt_klModulus {p ε η : ℝ} (hp : p ∈ Set.Ioo 0 1) (hη0 : 0 ≤ η)
    (hη : η < klModulus p ε) : InformationTheory.binaryKLDiv (p + η) p < ε := by
  have hε : 0 < ε := by
    by_contra! hle
    rcases hle.eq_or_lt with rfl | hneg
    · simp at hη; linarith
    · rw [klModulus_eq_zero_of_not_mem (.inl hneg)] at hη; linarith
  have hη_mem : η ∈ Set.Icc 0 (1 - p) :=
    ⟨hη0, hη.le.trans (klModulus_le_one_sub hp.2.le ε)⟩
  rcases le_or_gt p (Real.exp (-ε)) with hle | hgt
  · rw [← binaryKLDiv_add_klModulus_eq hε.le ⟨hp.1, hle⟩]
    exact strictMonoOn_binaryKLDiv_add hp hη_mem (klModulus_mem_Icc ⟨hp.1.le, hp.2.le⟩ ε) hη
  · exact binaryKLDiv_add_lt_of_exp_neg_lt ⟨hgt, hp.2.le⟩ hη_mem

/-- Exact equivalence on `[0, 1 - p)`: for `p ∈ (0, 1)` and `η ∈ [0, 1 - p)`,
`η < klModulus p ε ↔ binaryKLDiv (p + η) p < ε`. -/
theorem lt_klModulus_iff {p ε η : ℝ} (hp : p ∈ Set.Ioo 0 1) (hη : η ∈ Set.Ico 0 (1 - p)) :
    η < klModulus p ε ↔ InformationTheory.binaryKLDiv (p + η) p < ε := by
  refine ⟨binaryKLDiv_add_lt_of_lt_klModulus hp hη.1, fun hlt ↦ ?_⟩
  have hε : 0 ≤ ε :=
    (InformationTheory.binaryKLDiv_nonneg
      (p := p + η) ⟨by linarith [hp.1, hη.1], by linarith [hη.2]⟩ hp).trans hlt.le
  rcases le_or_gt p (Real.exp (-ε)) with hle | hgt
  · rw [← binaryKLDiv_add_klModulus_eq hε ⟨hp.1, hle⟩] at hlt
    exact (strictMonoOn_binaryKLDiv_add hp).lt_iff_lt ⟨hη.1, hη.2.le⟩
      (klModulus_mem_Icc ⟨hp.1.le, hp.2.le⟩ ε) |>.mp hlt
  · rw [klModulus_of_gt_exp_neg ⟨hgt, hp.2.le⟩]; exact hη.2

/-- Exact equivalence on `[0, 1 - p]`: for `p ∈ (0, 1)` and `η ∈ [0, 1 - p]`,
`η < klModulus p ε ↔ η < 1 - p ∧ binaryKLDiv (p + η) p < ε`. -/
theorem lt_klModulus_iff_of_mem_Icc {p ε η : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hη : η ∈ Set.Icc 0 (1 - p)) :
    η < klModulus p ε ↔ η < 1 - p ∧ InformationTheory.binaryKLDiv (p + η) p < ε :=
  ⟨fun h ↦ ⟨h.trans_le (klModulus_le_one_sub hp.2.le ε),
    binaryKLDiv_add_lt_of_lt_klModulus hp hη.1 h⟩,
   fun ⟨hlt1, hkl⟩ ↦ (lt_klModulus_iff hp ⟨hη.1, hlt1⟩).mpr hkl⟩

/-- Upper bound criterion for `klModulus`: if `0 ≤ η` and `ε ≤ binaryKLDiv (p + η) p` whenever
`p ∈ (0, 1)` and `η ≤ 1 - p`, then `klModulus p ε ≤ η`. -/
theorem klModulus_le_of_le_binaryKLDiv {p ε η : ℝ} (hη : 0 ≤ η)
    (hkl : p ∈ Set.Ioo 0 1 → η ≤ 1 - p → ε ≤ InformationTheory.binaryKLDiv (p + η) p) :
    klModulus p ε ≤ η := by
  by_cases hp : p ∈ Set.Ioo 0 1
  · rcases lt_or_ge (1 - p) η with hgt | hle
    · exact (klModulus_le_one_sub hp.2.le ε).trans hgt.le
    · exact le_of_not_gt fun hlt ↦
        not_lt_of_ge (hkl hp hle) (binaryKLDiv_add_lt_of_lt_klModulus hp hη hlt)
  · rcases le_or_gt p 0 with hp0 | hp0
    · rw [klModulus_eq_zero_of_not_mem (.inr (.inl hp0))]; exact hη
    · rcases (not_lt.mp fun hlt1 ↦ hp ⟨hp0, hlt1⟩).eq_or_lt with rfl | hgt1
      · simp [hη]
      · rw [klModulus_eq_zero_of_not_mem (.inr (.inr hgt1))]; exact hη

/-- Specialization of `klModulus_le_of_le_binaryKLDiv` for `η ∈ [0, 1 - p]` satisfying
`ε ≤ binaryKLDiv (p + η) p`. -/
theorem klModulus_le_of_mem_Icc_of_le_binaryKLDiv {p ε η : ℝ}
    (hη : η ∈ Set.Icc 0 (1 - p)) (hkl : ε ≤ InformationTheory.binaryKLDiv (p + η) p) :
    klModulus p ε ≤ η :=
  klModulus_le_of_le_binaryKLDiv hη.1 fun _ _ ↦ hkl

private lemma coe_projIcc_of_mem {a b x : ℝ} (hle : a ≤ b) (hx : x ∈ Set.Icc a b) :
    (Set.projIcc a b hle x : ℝ) = x := by
  rw [Set.coe_projIcc, min_eq_right hx.2, max_eq_right hx.1]

private noncomputable def gammaKL (ε : ℝ) (x : unitInterval) (y : EReal) : EReal :=
  if y.toReal ≤ (x : ℝ) then ((-ε : ℝ) : EReal)
  else (InformationTheory.binaryKL (Set.projIcc 0 1 zero_le_one y.toReal) x : EReal) - (ε : EReal)

private lemma mem_Icc_ereal_props {a b : ℝ} {y : EReal} (hy : y ∈ Set.Icc (a : EReal) (b : EReal)) :
    (y.toReal : EReal) = y ∧ y.toReal ∈ Set.Icc a b := by
  have hnb : y ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot a) hy.1
  have hnt : y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top b) hy.2
  exact ⟨EReal.coe_toReal hnt hnb,
    ⟨by simpa using EReal.toReal_le_toReal hy.1 (EReal.coe_ne_bot a) hnt,
     by simpa using EReal.toReal_le_toReal hy.2 hnb (EReal.coe_ne_top b)⟩⟩

private lemma gammaKL_eq_of_gt {ε : ℝ} (x : unitInterval) {y : EReal}
    (hy : y ∈ Set.Icc (0 : EReal) 1) (hlt : (x : ℝ) < y.toReal)
    (hx_ioo : (x : ℝ) ∈ Set.Ioo 0 1) :
    gammaKL ε x y = ((InformationTheory.binaryKLDiv y.toReal x - ε : ℝ) : EReal) := by
  have hy_mem : y.toReal ∈ Set.Icc (0 : ℝ) 1 :=
    (mem_Icc_ereal_props (a := 0) (b := 1) hy).2
  dsimp only [gammaKL]
  rw [ite_eq_right (not_le_of_gt hlt), binaryKL_eq_ofReal_binaryKLDiv _ hx_ioo,
    coe_projIcc_of_mem zero_le_one hy_mem, EReal.coe_ennreal_ofReal,
    max_eq_left (InformationTheory.binaryKLDiv_nonneg hy_mem hx_ioo), EReal.coe_sub]

private lemma isSignMonotonicOn_gammaKL {ε : ℝ} (hε : 0 < ε) (x : unitInterval) :
    IsSignMonotonicOn (gammaKL ε x) (Set.Icc 0 1) := by
  intro ya hya yb hyb hab
  obtain ⟨hya_coe, hya_mem⟩ := mem_Icc_ereal_props (a := 0) (b := 1) hya
  obtain ⟨hyb_coe, hyb_mem⟩ := mem_Icc_ereal_props (a := 0) (b := 1) hyb
  have hab_real : ya.toReal < yb.toReal := by rwa [← EReal.coe_lt_coe_iff, hya_coe, hyb_coe]
  by_cases hxa : ya.toReal ≤ (x : ℝ)
  · left; simp [gammaKL, ite_eq_left hxa, hε]
  · replace hxa : (x : ℝ) < ya.toReal := lt_of_not_ge hxa
    have hxb : (x : ℝ) < yb.toReal := hxa.trans hab_real
    rcases x.2.1.eq_or_lt with hx0 | hx0
    · right
      dsimp only [gammaKL]
      have hyb_ne0 : Set.projIcc 0 1 zero_le_one yb.toReal ≠ 0 := fun h0 ↦ by
        have hval : (Set.projIcc 0 1 zero_le_one yb.toReal : ℝ) = 0 := congrArg Subtype.val h0
        rw [coe_projIcc_of_mem zero_le_one hyb_mem] at hval; linarith
      rw [ite_eq_right (not_le_of_gt hxb), show x = 0 from Subtype.ext hx0.symm,
        InformationTheory.binaryKL_zero_right, ite_eq_right hyb_ne0]
      simp
    · have hx_ioo : (x : ℝ) ∈ Set.Ioo 0 1 := ⟨hx0, hxb.trans_le hyb_mem.2⟩
      rw [gammaKL_eq_of_gt x hya hxa hx_ioo, gammaKL_eq_of_gt x hyb hxb hx_ioo,
        EReal.coe_neg', EReal.coe_pos]
      by_contra! hnot
      have h1 := strictMonoOn_binaryKLDiv_add hx_ioo
        (a := ya.toReal - x) ⟨by linarith, by linarith [hya_mem.2]⟩
        (b := yb.toReal - x) ⟨by linarith, by linarith [hyb_mem.2]⟩ (by linarith)
      simp only [add_sub_cancel] at h1
      linarith

private lemma continuous_gammaKL_fst (ε : ℝ) {y : EReal} (hy : y ∈ Set.Icc (0 : EReal) 1) :
    Continuous fun x : unitInterval ↦ gammaKL ε x y := by
  have hy_mem : y.toReal ∈ Set.Icc (0 : ℝ) 1 := (mem_Icc_ereal_props (a := 0) (b := 1) hy).2
  let yu : unitInterval := Set.projIcc 0 1 zero_le_one y.toReal
  have hsub_cont : Continuous (fun z : EReal ↦ z - (ε : EReal)) := by
    rw [continuous_iff_continuousAt]; intro z; rw [ContinuousAt]
    have h1 := EReal.continuousAt_add (p := (z, ((-ε : ℝ) : EReal)))
      (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
    have h2 := (continuous_id.prodMk (continuous_const (y := ((-ε : ℝ) : EReal)))).tendsto z
    simpa only [sub_eq_add_neg, EReal.coe_neg, Function.comp_def, id_eq] using h1.tendsto.comp h2
  have hg : Continuous fun x : unitInterval ↦
      (InformationTheory.binaryKL yu x : EReal) - (ε : EReal) :=
    hsub_cont.comp (continuous_coe_ennreal_ereal.comp
      (InformationTheory.continuous_binaryKL_right yu))
  refine Continuous.if_le continuous_const hg continuous_const continuous_subtype_val fun x hx ↦ ?_
  have hx_eq : x = yu := Subtype.ext (hx.symm.trans (coe_projIcc_of_mem zero_le_one hy_mem).symm)
  rw [hx_eq, InformationTheory.binaryKL_self]
  simp

private lemma continuousOn_klModulus_of_pos {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p ↦ klModulus p ε) (Set.Icc 0 1) := by
  let Y : Set EReal := Set.Icc 0 1
  have hY_ne : Y.Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hγ_cont := continuous_implicitCrossingFun hY_ne Set.ordConnected_Icc
    (isSignMonotonicOn_gammaKL hε) (fun _ hy ↦ continuous_gammaKL_fst ε hy)
  have hsSup_Y : sSup Y = (1 : EReal) := csSup_Icc (show (0 : EReal) ≤ 1 by norm_num)
  have hγ_eq : ∀ x : unitInterval,
      implicitCrossingFun Y (gammaKL ε) x = (((x : ℝ) + klModulus x ε : ℝ) : EReal) := by
    intro x
    rcases x.2.1.eq_or_lt with hx0 | hx0
    · rw [show x = 0 from Subtype.ext hx0.symm]
      simp only [Set.Icc.coe_zero, klModulus_zero_left, add_zero, EReal.coe_zero]
      have hr_nn : ∀ {r : ℝ}, 0 < r → r ≤ 1 → 0 ≤ gammaKL ε 0 (r : EReal) := fun {r} hr0 hr1 ↦ by
        dsimp only [gammaKL]
        have hr_ne0 : Set.projIcc 0 1 zero_le_one r ≠ 0 := fun h0 ↦ by
          have hval : (Set.projIcc 0 1 zero_le_one r : ℝ) = 0 := congrArg Subtype.val h0
          rw [coe_projIcc_of_mem zero_le_one ⟨hr0.le, hr1⟩] at hval; exact hr0.ne' hval
        rw [EReal.toReal_coe, Set.Icc.coe_zero, ite_eq_right (not_le_of_gt hr0),
          InformationTheory.binaryKL_zero_right, ite_eq_right hr_ne0]
        simp
      have hex0 : ∃ y ∈ Y, 0 ≤ gammaKL ε 0 y :=
        ⟨(1 : EReal), ⟨zero_le_one, le_rfl⟩, by simpa using hr_nn zero_lt_one le_rfl⟩
      rw [implicitCrossingFun_of_exists_nonneg hex0]
      refine le_antisymm ?_ (le_sInf fun _ hy ↦ hy.1.1)
      refine EReal.le_of_forall_lt_iff_le.mp fun δ hδ_er ↦ ?_
      have hδ0 : 0 < min δ 1 := lt_min (EReal.coe_pos.mp hδ_er) zero_lt_one
      have hrY : ((min δ 1 : ℝ) : EReal) ∈ Y :=
        ⟨by exact_mod_cast hδ0.le, by exact_mod_cast min_le_right _ _⟩
      exact (sInf_le (Set.mem_sep hrY (hr_nn hδ0 (min_le_right _ _)))).trans
        (by exact_mod_cast min_le_left δ 1)
    · rcases x.2.2.eq_or_lt with hx1 | hx1
      · rw [show x = 1 from Subtype.ext hx1]
        simp only [Set.Icc.coe_one, klModulus_one_left, add_zero, EReal.coe_one]
        rw [implicitCrossingFun_of_forall_neg, hsSup_Y]
        intro y hy
        simp [gammaKL, ite_eq_left (mem_Icc_ereal_props (a := 0) (b := 1) hy).2.2, hε]
      · have hx_ioo : (x : ℝ) ∈ Set.Ioo 0 1 := ⟨hx0, hx1⟩
        rcases le_or_gt (x : ℝ) (Real.exp (-ε)) with hle | hgt
        · let y_star : ℝ := (x : ℝ) + klModulus x ε
          have hyY : (y_star : EReal) ∈ Y :=
            ⟨by exact_mod_cast (show 0 ≤ y_star by linarith [hx0.le, klModulus_nonneg x ε]),
             by exact_mod_cast add_klModulus_le_one hx1.le ε⟩
          have hΓ0 : gammaKL ε x (y_star : EReal) = 0 := by
            have hlt_y : (x : ℝ) < ((y_star : EReal)).toReal := by
              rw [EReal.toReal_coe]; linarith [klModulus_pos hε hx_ioo]
            rw [gammaKL_eq_of_gt x hyY hlt_y hx_ioo, EReal.toReal_coe]
            simp [y_star, binaryKLDiv_add_klModulus_eq hε.le ⟨hx0, hle⟩]
          exact implicitCrossingFun_eq_of_eq_zero (isSignMonotonicOn_gammaKL hε x) hyY hΓ0
        · rw [klModulus_of_gt_exp_neg ⟨hgt, hx1.le⟩, add_sub_cancel, EReal.coe_one,
            implicitCrossingFun_of_forall_neg, hsSup_Y]
          intro y hy
          by_cases hyx : y.toReal ≤ (x : ℝ)
          · simp [gammaKL, ite_eq_left hyx, hε]
          · rw [gammaKL_eq_of_gt x hy (lt_of_not_ge hyx) hx_ioo, EReal.coe_neg', sub_lt_zero]
            have hy1 := (mem_Icc_ereal_props (a := 0) (b := 1) hy).2.2
            simpa using binaryKLDiv_add_lt_of_exp_neg_lt (p := x) (ε := ε)
              (η := y.toReal - x) ⟨hgt, hx1.le⟩ ⟨by linarith, by linarith⟩
  have hsum_cont : Continuous (fun x : unitInterval ↦ (x : ℝ) + klModulus x ε) :=
    EReal.continuous_coe_iff.mp (by simpa only [← hγ_eq] using hγ_cont)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (hsum_cont.sub continuous_subtype_val).congr fun x ↦ by simp

/-- Continuity of `p ↦ klModulus p ε` on `ℝ` for every `ε : ℝ`. -/
@[fun_prop]
theorem continuous_klModulus (ε : ℝ) : Continuous (fun p ↦ klModulus p ε) := by
  rcases lt_trichotomy ε 0 with hneg | rfl | hpos
  · exact continuous_const.congr fun p ↦ (klModulus_eq_zero_of_not_mem (.inl hneg)).symm
  · simp only [klModulus_zero_right]; exact continuous_const
  · have hle1 : ContinuousOn (fun p ↦ klModulus p ε) (Set.Iic 1) := by
      have hunion : Set.Iic (1 : ℝ) = Set.Iic 0 ∪ Set.Icc 0 1 := by
        ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
        exact ⟨fun h ↦ (le_total x 0).imp_right fun h0 ↦ ⟨h0, h⟩,
          fun h ↦ h.elim (fun h0 ↦ h0.trans zero_le_one) And.right⟩
      rw [hunion, continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Icc]
      exact ⟨(continuousOn_const (c := (0 : ℝ))).congr fun _ hp ↦
        klModulus_eq_zero_of_not_mem (.inr (.inl hp)), continuousOn_klModulus_of_pos hpos⟩
    have huniv : (Set.univ : Set ℝ) = Set.Iic 1 ∪ Set.Ici 1 := by ext x; simp
    rw [← continuousOn_univ, huniv, continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Ici]
    refine ⟨hle1, (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ ?_⟩
    rcases (Set.mem_Ici.mp hp).eq_or_lt with rfl | hgt1
    · simp
    · exact klModulus_eq_zero_of_not_mem (.inr (.inr hgt1))

/-- Continuity of `p ↦ klModulus p ε` on `[0, 1]` for every `ε : ℝ`. -/
theorem continuousOn_klModulus (ε : ℝ) :
    ContinuousOn (fun p ↦ klModulus p ε) (Set.Icc 0 1) :=
  (continuous_klModulus ε).continuousOn

end KLModulus

/-! ### 3. Localized Error Function `dkwmDelta` and Saddle-Point Theorem -/

section DKWMDelta

/-- Localized martingale error function
`Δ_ε(r, λ) = (log (1 + λ) + ε) / log (1 + λ / r) - r`. -/
noncomputable def dkwmDelta (ε r lam : ℝ) : ℝ :=
  (Real.log (1 + lam) + ε) / Real.log (1 + lam / r) - r

/-- Definitional formula for `dkwmDelta`. -/
theorem dkwmDelta_def (ε r lam : ℝ) :
    dkwmDelta ε r lam = (Real.log (1 + lam) + ε) / Real.log (1 + lam / r) - r := by rfl

/-- Nonnegativity `0 ≤ dkwmDelta ε r lam` for `0 ≤ ε`, `r ∈ (0, 1]`, and `0 < lam`. -/
theorem dkwmDelta_nonneg {ε r lam : ℝ} (hε : 0 ≤ ε) (hr : r ∈ Set.Ioc 0 1) (hlam : 0 < lam) :
    0 ≤ dkwmDelta ε r lam := by
  have hr0 : 0 < r := hr.1
  have hlog_pos : 0 < Real.log (1 + lam / r) := Real.log_pos (by linarith [div_pos hlam hr0])
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2
    (show (0 : ℝ) < 1 + lam / r by positivity) zero_lt_one hr0.le (sub_nonneg.mpr hr.2) (by ring)
  have hcomb : r • (1 + lam / r) + (1 - r) • (1 : ℝ) = 1 + lam := by
    simp only [smul_eq_mul]; field_simp [hr0.ne']; ring
  rw [hcomb] at hconc
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconc
  rw [dkwmDelta_def, sub_nonneg, le_div_iff₀ hlog_pos]
  linarith

/-- Continuity of `r ↦ dkwmDelta ε r lam` on `(0, ∞)` when `0 < lam`. -/
theorem continuousOn_dkwmDelta_fst_Ioi (ε : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (fun r ↦ dkwmDelta ε r lam) (Set.Ioi 0) := by
  have hinner : ContinuousOn (fun r : ℝ ↦ 1 + lam / r) (Set.Ioi 0) :=
    continuousOn_const.add (continuousOn_const.div continuousOn_id fun r hr ↦ hr.out.ne')
  have hlog : ContinuousOn (fun r : ℝ ↦ Real.log (1 + lam / r)) (Set.Ioi 0) :=
    hinner.log fun r hr ↦ by linarith [div_pos hlam hr.out]
  exact (continuousOn_const.div hlog fun r hr ↦
    (Real.log_pos (by linarith [div_pos hlam hr.out])).ne').sub continuousOn_id

/-- Continuity of `r ↦ dkwmDelta ε r lam` on `(0, 1]` when `0 < lam`. -/
theorem continuousOn_dkwmDelta_fst (ε : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (fun r ↦ dkwmDelta ε r lam) (Set.Ioc 0 1) :=
  (continuousOn_dkwmDelta_fst_Ioi ε hlam).mono Set.Ioc_subset_Ioi_self

private lemma two_mul_lt_two_add_mul_log {z : ℝ} (hz : 0 < z) :
    2 * z < (2 + z) * Real.log (1 + z) := by
  let ψ : ℝ → ℝ := fun t ↦ (2 + t) * Real.log (1 + t) - 2 * t
  have hψ_cont : ContinuousOn ψ (Set.Ici 0) :=
    ((continuousOn_const.add continuousOn_id).mul
      ((continuousOn_const.add continuousOn_id).log fun t ht ↦ by
        change 1 + t ≠ 0; linarith [Set.mem_Ici.mp ht])).sub
      (continuousOn_const.mul continuousOn_id)
  have hψ_deriv : ∀ t > 0, HasDerivAt ψ (Real.log (1 + t) - t / (1 + t)) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun u ↦ 2 + u) 1 t := (hasDerivAt_id t).const_add 2
    have hd2 : HasDerivAt (fun u ↦ Real.log (1 + u)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log ht1
    have hd3 : HasDerivAt (fun u ↦ 2 * u) (2 * 1) t := (hasDerivAt_id t).const_mul 2
    have hval : 1 * Real.log (1 + t) + (2 + t) * (1 / (1 + t)) - 2 * 1 =
        Real.log (1 + t) - t / (1 + t) := by field_simp [ht1]; ring
    exact hval ▸ (hd1.fun_mul hd2).fun_sub hd3
  have hψ_mono : StrictMonoOn ψ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hψ_cont fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hψ_deriv t ht).deriv]
    have ht1 : 0 < 1 + t := by linarith [ht.out]
    have hlog_inv := Real.log_lt_sub_one_of_pos (inv_pos.mpr ht1)
      (inv_lt_one_of_one_lt₀ (by linarith [ht.out])).ne
    rw [Real.log_inv, show (1 + t)⁻¹ - 1 = -(t / (1 + t)) by field_simp [ht1.ne']; ring]
      at hlog_inv
    linarith
  have h0 : ψ 0 < ψ z := hψ_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hz.le hz
  dsimp [ψ] at h0
  simp only [add_zero, Real.log_one, mul_zero, sub_zero] at h0
  linarith

private lemma hasDerivAt_log_one_add_div {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) :
    HasDerivAt (fun x ↦ Real.log (1 + lam / x)) (-lam / (r * (r + lam))) r := by
  have hrl : 0 < r + lam := by positivity
  have hd : HasDerivAt (fun x ↦ Real.log (x + lam) - Real.log x)
      (1 / (r + lam) - 1 / r) r :=
    (((hasDerivAt_id r).add_const lam).log hrl.ne').sub_const 0 |> fun _ ↦
      (((hasDerivAt_id r).add_const lam).log hrl.ne').fun_sub ((hasDerivAt_id r).log hr.ne')
  refine (show 1 / (r + lam) - 1 / r = -lam / (r * (r + lam)) by
      field_simp [hr.ne', hrl.ne']; ring) ▸ hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hr] with x hx
  have hx0 : 0 < x := hx
  have hxl : 0 < x + lam := by linarith
  rw [show 1 + lam / x = (x + lam) / x by field_simp [hx0.ne'],
    Real.log_div hxl.ne' hx0.ne']

private lemma hasDerivAt_dkwmDelta_fst (ε : ℝ) {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) :
    HasDerivAt (fun x ↦ dkwmDelta ε x lam)
      (lam * (Real.log (1 + lam) + ε) /
        (r * (r + lam) * Real.log (1 + lam / r) ^ 2) - 1) r := by
  have hlog_pos : 0 < Real.log (1 + lam / r) := Real.log_pos (by linarith [div_pos hlam hr])
  have hrl : r * (r + lam) ≠ 0 := by positivity
  have hd : HasDerivAt (fun x ↦ dkwmDelta ε x lam)
      ((0 * Real.log (1 + lam / r) - (Real.log (1 + lam) + ε) * (-lam / (r * (r + lam)))) /
        Real.log (1 + lam / r) ^ 2 - 1) r :=
    (((hasDerivAt_const r (Real.log (1 + lam) + ε)).fun_div
      (hasDerivAt_log_one_add_div hr hlam) hlog_pos.ne').fun_sub (hasDerivAt_id r))
  have hval : (0 * Real.log (1 + lam / r) - (Real.log (1 + lam) + ε) * (-lam / (r * (r + lam)))) /
      Real.log (1 + lam / r) ^ 2 - 1 =
      lam * (Real.log (1 + lam) + ε) / (r * (r + lam) * Real.log (1 + lam / r) ^ 2) - 1 := by
    field_simp [hlog_pos.ne', hrl]; ring
  exact hval ▸ hd

private lemma strictAntiOn_deriv_dkwmDelta_fst {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam) :
    StrictAntiOn
      (fun r ↦ lam * (Real.log (1 + lam) + ε) /
        (r * (r + lam) * Real.log (1 + lam / r) ^ 2) - 1)
      (Set.Ioi 0) := by
  let D : ℝ → ℝ := fun r ↦ r * (r + lam) * Real.log (1 + lam / r) ^ 2
  have hD_cont : ContinuousOn D (Set.Ioi 0) := by
    have hinner : ContinuousOn (fun r : ℝ ↦ 1 + lam / r) (Set.Ioi 0) :=
      continuousOn_const.add (continuousOn_const.div continuousOn_id fun r hr ↦ hr.out.ne')
    exact (continuousOn_id.mul (continuousOn_id.add continuousOn_const)).mul
      ((hinner.log fun r hr ↦ by linarith [div_pos hlam hr.out]).pow 2)
  have hD_deriv : ∀ r > 0, HasDerivAt D
      (Real.log (1 + lam / r) * ((2 * r + lam) * Real.log (1 + lam / r) - 2 * lam)) r := by
    intro r hr
    let L : ℝ → ℝ := fun x ↦ Real.log (1 + lam / x)
    have hd_poly : HasDerivAt (fun x ↦ x * (x + lam)) (1 * (r + lam) + r * 1) r :=
      (hasDerivAt_id r).fun_mul ((hasDerivAt_id r).add_const lam)
    have hd_L : HasDerivAt L (-lam / (r * (r + lam))) r := hasDerivAt_log_one_add_div hr hlam
    have hd_L2 : HasDerivAt (fun x ↦ L x ^ 2)
        ((-lam / (r * (r + lam))) * L r + L r * (-lam / (r * (r + lam)))) r := by
      simpa only [sq] using hd_L.fun_mul hd_L
    have hd : HasDerivAt D
        ((1 * (r + lam) + r * 1) * L r ^ 2 +
          r * (r + lam) * ((-lam / (r * (r + lam))) * L r + L r * (-lam / (r * (r + lam))))) r :=
      hd_poly.fun_mul hd_L2
    have hrl : r * (r + lam) ≠ 0 := by positivity
    have hval : (1 * (r + lam) + r * 1) * L r ^ 2 +
        r * (r + lam) * ((-lam / (r * (r + lam))) * L r + L r * (-lam / (r * (r + lam)))) =
        L r * ((2 * r + lam) * L r - 2 * lam) := by
      field_simp [hrl]; ring
    exact hval ▸ hd
  have hD_mono : StrictMonoOn D (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hD_cont fun r hr ↦ ?_
    rw [interior_Ioi] at hr
    rw [(hD_deriv r hr).deriv]
    have hmul := mul_lt_mul_of_pos_left (two_mul_lt_two_add_mul_log (div_pos hlam hr.out)) hr.out
    rw [show r * (2 * (lam / r)) = 2 * lam by field_simp [hr.out.ne'],
      show r * ((2 + lam / r) * Real.log (1 + lam / r)) =
        (2 * r + lam) * Real.log (1 + lam / r) by
        rw [← mul_assoc]; congr 1; field_simp [hr.out.ne']] at hmul
    exact mul_pos (Real.log_pos (by linarith [div_pos hlam hr.out])) (sub_pos.mpr hmul)
  have hC_pos : 0 < lam * (Real.log (1 + lam) + ε) :=
    mul_pos hlam (add_pos_of_pos_of_nonneg (Real.log_pos (by linarith)) hε)
  intro r₁ hr₁ r₂ hr₂ h12
  have hlog1 : 0 < Real.log (1 + lam / r₁) := Real.log_pos (by linarith [div_pos hlam hr₁.out])
  have hr₁_pos : 0 < r₁ := hr₁.out
  have hD1_pos : 0 < D r₁ := mul_pos (mul_pos hr₁_pos (by linarith)) (sq_pos_of_pos hlog1)
  have hdiv_lt := div_lt_div_of_pos_left hC_pos hD1_pos (hD_mono hr₁ hr₂ h12)
  dsimp [D] at hdiv_lt
  linarith

/-- For `0 ≤ ε` and `0 < lam`, `r ↦ dkwmDelta ε r lam` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_dkwmDelta_fst {ε lam : ℝ} (hε : 0 ≤ ε) (hlam : 0 < lam) :
    StrictConcaveOn ℝ (Set.Ioi 0) (fun r ↦ dkwmDelta ε r lam) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
    (continuousOn_dkwmDelta_fst_Ioi ε hlam) ?_
  rw [interior_Ioi]
  exact (strictAntiOn_deriv_dkwmDelta_fst hε hlam).congr fun r hr ↦
    ((hasDerivAt_dkwmDelta_fst ε hr.out hlam).deriv).symm

private lemma le_of_hasDerivAt_mul_sub_nonpos {f f' : ℝ → ℝ} {r c : ℝ}
    (hd : ∀ x ∈ Set.Icc (min r c) (max r c), HasDerivAt f (f' x) x)
    (hsign : ∀ x ∈ Set.Ioo (min r c) (max r c), f' x * (x - c) ≤ 0) :
    f r ≤ f c := by
  have hcont : ContinuousOn f (Set.Icc (min r c) (max r c)) := fun x hx ↦
    (hd x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc (min r c) (max r c))) := fun x hx ↦ by
    rw [interior_Icc] at hx
    exact (hd x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
  rcases lt_trichotomy r c with hlt | rfl | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hcont hdiff hd hsign
    refine monotoneOn_of_deriv_nonneg (convex_Icc r c) hcont hdiff (fun x hx ↦ ?_)
      (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt.le
    rw [interior_Icc] at hx
    rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv]
    exact nonneg_of_mul_nonpos_left (hsign x hx) (sub_neg.mpr hx.2)
  · exact le_rfl
  · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hcont hdiff hd hsign
    refine antitoneOn_of_deriv_nonpos (convex_Icc c r) hcont hdiff (fun x hx ↦ ?_)
      (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt.le
    rw [interior_Icc] at hx
    rw [(hd x ⟨hx.1.le, hx.2.le⟩).deriv]
    exact nonpos_of_mul_nonpos_left (hsign x hx) (sub_pos.mpr hx.1)

private noncomputable def gammaOne (ε p lam : ℝ) : ℝ :=
  (p + lam) * Real.log (1 + lam / p) - (1 + lam) * (ε + Real.log (1 + lam))

private lemma hasDerivAt_dkwmDelta_snd (ε : ℝ) {p lam : ℝ} (hp : 0 < p) (hlam : 0 < lam) :
    HasDerivAt (dkwmDelta ε p)
      (gammaOne ε p lam / ((1 + lam) * (p + lam) * Real.log (1 + lam / p) ^ 2)) lam := by
  have h1l : 0 < 1 + lam := by linarith
  have hpl : 0 < p + lam := by linarith
  have hlog_pos : 0 < Real.log (1 + lam / p) := Real.log_pos (by linarith [div_pos hlam hp])
  have hd_num : HasDerivAt (fun t ↦ Real.log (1 + t) + ε) (1 / (1 + lam)) lam :=
    (((hasDerivAt_id lam).const_add 1).log h1l.ne').add_const ε
  have hd_den : HasDerivAt (fun t ↦ Real.log (1 + t / p)) (1 / (p + lam)) lam := by
    have hd1 : HasDerivAt (fun t ↦ Real.log (p + t) - Real.log p) (1 / (p + lam)) lam :=
      (((hasDerivAt_id lam).const_add p).log hpl.ne').sub_const (Real.log p)
    refine hd1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hlam] with t ht
    have hpt : 0 < p + t := by linarith [ht.out]
    rw [show 1 + t / p = (p + t) / p by field_simp [hp.ne'], Real.log_div hpt.ne' hp.ne']
  have hd : HasDerivAt (dkwmDelta ε p)
      ((1 / (1 + lam) * Real.log (1 + lam / p) - (Real.log (1 + lam) + ε) * (1 / (p + lam))) /
        Real.log (1 + lam / p) ^ 2) lam :=
    (hd_num.fun_div hd_den hlog_pos.ne').sub_const p
  have hval : (1 / (1 + lam) * Real.log (1 + lam / p) -
      (Real.log (1 + lam) + ε) * (1 / (p + lam))) / Real.log (1 + lam / p) ^ 2 =
      gammaOne ε p lam / ((1 + lam) * (p + lam) * Real.log (1 + lam / p) ^ 2) := by
    dsimp [gammaOne]; field_simp [h1l.ne', hpl.ne', hlog_pos.ne']; ring
  exact hval ▸ hd

private lemma hasDerivAt_gammaOne (ε : ℝ) {p lam : ℝ} (hp : 0 < p) (hlam : 0 ≤ lam) :
    HasDerivAt (gammaOne ε p)
      (Real.log (1 + lam / p) - (ε + Real.log (1 + lam))) lam := by
  have h1l : 0 < 1 + lam := by linarith
  have hpl : 0 < p + lam := by linarith
  have hd1 : HasDerivAt (fun t ↦ (p + t) * (Real.log (p + t) - Real.log p))
      (1 * (Real.log (p + lam) - Real.log p) + (p + lam) * (1 / (p + lam))) lam :=
    ((hasDerivAt_id lam).const_add p).fun_mul
      ((((hasDerivAt_id lam).const_add p).log hpl.ne').sub_const (Real.log p))
  have hd2 : HasDerivAt (fun t ↦ (1 + t) * (ε + Real.log (1 + t)))
      (1 * (ε + Real.log (1 + lam)) + (1 + lam) * (1 / (1 + lam))) lam :=
    ((hasDerivAt_id lam).const_add 1).fun_mul
      ((((hasDerivAt_id lam).const_add 1).log h1l.ne').const_add ε)
  have hval : (1 * (Real.log (p + lam) - Real.log p) + (p + lam) * (1 / (p + lam))) -
      (1 * (ε + Real.log (1 + lam)) + (1 + lam) * (1 / (1 + lam))) =
      Real.log (1 + lam / p) - (ε + Real.log (1 + lam)) := by
    rw [show 1 + lam / p = (p + lam) / p by field_simp [hp.ne'], Real.log_div hpl.ne' hp.ne']
    field_simp [hpl.ne', h1l.ne']; ring
  refine (hval ▸ (hd1.fun_sub hd2)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (show (-min p 1 / 2 : ℝ) < lam by
    linarith [lt_min hp zero_lt_one])] with t ht
  have hpt : 0 < p + t := by linarith [min_le_left p 1, ht.out, lt_min hp zero_lt_one]
  change gammaOne ε p t = (p + t) * (Real.log (p + t) - Real.log p) -
    (1 + t) * (ε + Real.log (1 + t))
  dsimp [gammaOne]
  rw [show 1 + t / p = (p + t) / p by field_simp [hp.ne'], Real.log_div hpt.ne' hp.ne']

private lemma convexOn_gammaOne {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 (Real.exp (-ε))) :
    ConvexOn ℝ (Set.Ici 0) (gammaOne ε p) := by
  have hp1 : p < 1 := hp.2.trans (Real.exp_lt_one_iff.mpr (by linarith))
  have hcont : ContinuousOn (gammaOne ε p) (Set.Ici 0) := fun _ hlam ↦
    (hasDerivAt_gammaOne ε hp.1 hlam).continuousAt.continuousWithinAt
  have hmono_deriv : StrictMonoOn (deriv (gammaOne ε p)) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    let g' : ℝ → ℝ := fun lam ↦ Real.log (1 + lam / p) - (ε + Real.log (1 + lam))
    have hg'_cont : ContinuousOn g' (Set.Ioi 0) :=
      ((continuousOn_const.add (continuousOn_id.div_const p)).log fun lam hlam ↦ by
          change 1 + lam / p ≠ 0; linarith [div_pos hlam.out hp.1]).sub
        (continuousOn_const.add ((continuousOn_const.add continuousOn_id).log fun lam hlam ↦ by
          change 1 + lam ≠ 0; linarith [hlam.out]))
    have hg'_mono : StrictMonoOn g' (Set.Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hg'_cont fun lam hlam ↦ ?_
      rw [interior_Ioi] at hlam
      have hpl : 0 < p + lam := by linarith [hp.1, hlam.out]
      have h1l : 0 < 1 + lam := by linarith [hlam.out]
      have hd1 : HasDerivAt (fun t ↦ Real.log (p + t) - Real.log p) (1 / (p + lam)) lam :=
        (((hasDerivAt_id lam).const_add p).log hpl.ne').sub_const (Real.log p)
      have hd_left : HasDerivAt (fun t ↦ Real.log (1 + t / p)) (1 / (p + lam)) lam := by
        refine hd1.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hlam.out] with t ht
        have hpt : 0 < p + t := by linarith [hp.1, ht.out]
        rw [show 1 + t / p = (p + t) / p by field_simp [hp.1.ne'], Real.log_div hpt.ne' hp.1.ne']
      have hd_right : HasDerivAt (fun t ↦ ε + Real.log (1 + t)) (1 / (1 + lam)) lam :=
        (((hasDerivAt_id lam).const_add 1).log h1l.ne').const_add ε
      have hd_g' : HasDerivAt g' (1 / (p + lam) - 1 / (1 + lam)) lam := hd_left.fun_sub hd_right
      rw [hd_g'.deriv,
        show 1 / (p + lam) - 1 / (1 + lam) = (1 - p) / ((p + lam) * (1 + lam)) by
          field_simp [hpl.ne', h1l.ne']; ring]
      exact div_pos (sub_pos.mpr hp1) (mul_pos hpl h1l)
    exact hg'_mono.congr fun _ hlam ↦ ((hasDerivAt_gammaOne ε hp.1 hlam.out.le).deriv).symm
  exact (StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hcont hmono_deriv).convexOn

private lemma exists_gammaOne_eq_zero {ε p : ℝ} (hε : 0 < ε) (hp : p ∈ Set.Ioo 0 (Real.exp (-ε))) :
    ∃ lam > 0, gammaOne ε p lam = 0 := by
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2.trans (Real.exp_lt_one_iff.mpr (by linarith))
  have hpe : p * Real.exp ε < 1 := by
    calc p * Real.exp ε < Real.exp (-ε) * Real.exp ε :=
          mul_lt_mul_of_pos_right hp.2 (Real.exp_pos ε)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1pe : 0 < 1 - p * Real.exp ε := sub_pos.mpr hpe
  let lam₁ : ℝ := (p * Real.exp ε + 1) / (1 - p * Real.exp ε)
  have hlam₁_pos : 0 < lam₁ := div_pos (by positivity) h1pe
  have h1lam₁ : 0 < 1 + lam₁ := by linarith
  let s : ℝ := Real.log (1 + lam₁ / p) - (ε + Real.log (1 + lam₁))
  have hs_pos : 0 < s := by
    have hgt : Real.exp ε * (1 + lam₁) < 1 + lam₁ / p := by
      have hcalc : (1 + lam₁ / p) - Real.exp ε * (1 + lam₁) = 1 / p + 1 := by
        dsimp [lam₁]; field_simp [hp0.ne', h1pe.ne']; ring
      linarith [div_pos zero_lt_one hp0]
    have hlog := Real.log_lt_log (mul_pos (Real.exp_pos ε) h1lam₁) hgt
    rw [Real.log_mul (Real.exp_pos ε).ne' h1lam₁.ne', Real.log_exp] at hlog
    dsimp [s]; linarith
  let lam₂ : ℝ := lam₁ + (|gammaOne ε p lam₁| + 1) / s
  have hlam₂_gt : lam₁ < lam₂ := by
    dsimp [lam₂]; linarith [div_pos (by positivity : 0 < |gammaOne ε p lam₁| + 1) hs_pos]
  have hcont_12 : ContinuousOn (gammaOne ε p) (Set.Icc lam₁ lam₂) := fun _ ht ↦
    (hasDerivAt_gammaOne ε hp0 (hlam₁_pos.trans_le ht.1).le).continuousAt.continuousWithinAt
  have hdiff_12 : DifferentiableOn ℝ (gammaOne ε p) (Set.Ioo lam₁ lam₂) := fun _ ht ↦
    (hasDerivAt_gammaOne ε hp0 (hlam₁_pos.trans ht.1).le).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, h_mvt⟩ := exists_deriv_eq_slope (gammaOne ε p) hlam₂_gt hcont_12 hdiff_12
  have hc_pos : 0 < c := hlam₁_pos.trans hc.1
  have h1c : 0 < 1 + c := by linarith
  have h1lam₁p : 0 < 1 + lam₁ / p := by linarith [div_pos hlam₁_pos hp0]
  have h1cp : 0 < 1 + c / p := by linarith [div_pos hc_pos hp0]
  have hderiv_c : s ≤ deriv (gammaOne ε p) c := by
    rw [(hasDerivAt_gammaOne ε hp0 hc_pos.le).deriv]; dsimp [s]
    have hratio : (1 + lam₁ / p) / (1 + lam₁) ≤ (1 + c / p) / (1 + c) := by
      have hdiff : (1 + c / p) / (1 + c) - (1 + lam₁ / p) / (1 + lam₁) =
          (c - lam₁) * (1 - p) / (p * (1 + c) * (1 + lam₁)) := by
        field_simp [hp0.ne', h1c.ne', h1lam₁.ne']; ring
      linarith [div_pos (mul_pos (sub_pos.mpr hc.1) (sub_pos.mpr hp1))
        (mul_pos (mul_pos hp0 h1c) h1lam₁)]
    have hlog_le := Real.log_le_log (div_pos h1lam₁p h1lam₁) hratio
    rw [Real.log_div h1lam₁p.ne' h1lam₁.ne', Real.log_div h1cp.ne' h1c.ne'] at hlog_le
    linarith
  have hlam₂_pos_val : 0 < gammaOne ε p lam₂ := by
    have hsub_pos : 0 < lam₂ - lam₁ := sub_pos.mpr hlam₂_gt
    rw [eq_div_iff hsub_pos.ne'] at h_mvt
    have hmul := mul_le_mul_of_nonneg_right hderiv_c hsub_pos.le
    have hs_eq : s * (lam₂ - lam₁) = |gammaOne ε p lam₁| + 1 := by
      dsimp [lam₂]; field_simp [hs_pos.ne']; ring
    linarith [neg_abs_le (gammaOne ε p lam₁)]
  have hg0 : gammaOne ε p 0 = -ε := by simp [gammaOne]
  obtain ⟨lam₀, hlam₀_mem, hlam₀_eq⟩ :=
    intermediate_value_Icc (hlam₁_pos.trans hlam₂_gt).le
      (fun _ ht ↦ (hasDerivAt_gammaOne ε hp0 ht.1).continuousAt.continuousWithinAt)
      ⟨by linarith, hlam₂_pos_val.le⟩
  exact ⟨lam₀, lt_of_le_of_ne hlam₀_mem.1 fun h0 ↦ by rw [← h0, hg0] at hlam₀_eq; linarith,
    hlam₀_eq⟩

private lemma dkwmDelta_eq_klModulus_of_gammaOne_eq_zero {ε p lam : ℝ} (hε : 0 < ε)
    (hp : p ∈ Set.Ioo 0 (Real.exp (-ε))) (hlam : 0 < lam) (h0 : gammaOne ε p lam = 0) :
    dkwmDelta ε p lam = klModulus p ε := by
  have hp1 : p < 1 := hp.2.trans (Real.exp_lt_one_iff.mpr (by linarith))
  have h1l : 0 < 1 + lam := by linarith
  have hlog_pos : 0 < Real.log (1 + lam / p) := Real.log_pos (by linarith [div_pos hlam hp.1])
  dsimp [gammaOne] at h0
  have hident := sub_eq_zero.mp h0
  have hq_eq : p + dkwmDelta ε p lam = (p + lam) / (1 + lam) := by
    rw [dkwmDelta_def]; field_simp [hlog_pos.ne', h1l.ne']; linarith
  have hη_mem : dkwmDelta ε p lam ∈ Set.Icc 0 (1 - p) := by
    refine ⟨dkwmDelta_nonneg hε.le ⟨hp.1, hp1.le⟩ hlam, ?_⟩
    have hdiff : 1 - (p + lam) / (1 + lam) = (1 - p) / (1 + lam) := by field_simp [h1l.ne']; ring
    linarith [div_pos (sub_pos.mpr hp1) h1l]
  have hkl : InformationTheory.binaryKLDiv (p + dkwmDelta ε p lam) p = ε := by
    rw [InformationTheory.binaryKLDiv_def, hq_eq,
      show (p + lam) / (1 + lam) / p = (1 + lam / p) / (1 + lam) by
        field_simp [hp.1.ne', h1l.ne'],
      show (1 - (p + lam) / (1 + lam)) / (1 - p) = 1 / (1 + lam) by
        field_simp [h1l.ne', (sub_pos.mpr hp1).ne']; ring,
      Real.log_div (by linarith [div_pos hlam hp.1]) h1l.ne', one_div, Real.log_inv]
    field_simp [h1l.ne']; linarith
  exact (existsUnique_binaryKLDiv_add_eq hε.le ⟨hp.1, hp.2.le⟩).unique
    ⟨hη_mem, hkl⟩ (klModulus_spec hε.le ⟨hp.1, hp.2.le⟩)

private lemma exists_continuous_pBar_maximizer {ε pMin pMax : ℝ} (hε : 0 < ε)
    (hpMin : 0 < pMin) (hle : pMin ≤ pMax) :
    ∃ pBar : Set.Ioi (0 : ℝ) → ℝ, Continuous pBar ∧
      (∀ lam, pBar lam ∈ Set.Icc pMin pMax) ∧
      ∀ (lam : Set.Ioi (0 : ℝ)) {r : ℝ}, r ∈ Set.Icc pMin pMax →
        dkwmDelta ε r lam.1 ≤ dkwmDelta ε (pBar lam) lam.1 := by
  let Y₀ : Set EReal := Set.Icc (pMin : EReal) (pMax : EReal)
  have hY₀_ne : Y₀.Nonempty := ⟨pMin, Set.left_mem_Icc.mpr (by exact_mod_cast hle)⟩
  let Γ₀_real : ℝ → ℝ → ℝ := fun lam r ↦
    1 - lam * (Real.log (1 + lam) + ε) / (r * (r + lam) * Real.log (1 + lam / r) ^ 2)
  let Γ₀ : Set.Ioi (0 : ℝ) → EReal → EReal := fun lam y ↦ (Γ₀_real lam.1 y.toReal : EReal)
  have hΓ₀_sign : ∀ lam : Set.Ioi (0 : ℝ), IsSignMonotonicOn (Γ₀ lam) Y₀ := fun lam ↦ by
    refine isSignMonotonicOn_of_strictMonoOn fun ya hya yb hyb hab ↦ ?_
    obtain ⟨hya_coe, hya_P⟩ := mem_Icc_ereal_props hya
    obtain ⟨hyb_coe, hyb_P⟩ := mem_Icc_ereal_props hyb
    have hab_r : ya.toReal < yb.toReal := by rwa [← EReal.coe_lt_coe_iff, hya_coe, hyb_coe]
    have hanti := strictAntiOn_deriv_dkwmDelta_fst hε.le lam.2
      (hpMin.trans_le hya_P.1) (hpMin.trans_le hyb_P.1) hab_r
    exact EReal.coe_lt_coe_iff.mpr (by dsimp [Γ₀_real] at hanti ⊢; linarith)
  have hΓ₀_cont : ∀ y ∈ Y₀, Continuous fun lam : Set.Ioi (0 : ℝ) ↦ Γ₀ lam y := fun y hy ↦ by
    have hr_pos : 0 < y.toReal := hpMin.trans_le (mem_Icc_ereal_props hy).2.1
    refine continuous_coe_real_ereal.comp ?_
    have hnum : Continuous fun lam : Set.Ioi (0 : ℝ) ↦ lam.1 * (Real.log (1 + lam.1) + ε) :=
      continuous_subtype_val.mul
        (((continuous_const.add continuous_subtype_val).log fun lam ↦ by
          change 1 + lam.1 ≠ 0; linarith [lam.2.out]).add continuous_const)
    have hlog : Continuous fun lam : Set.Ioi (0 : ℝ) ↦ Real.log (1 + lam.1 / y.toReal) :=
      (continuous_const.add (continuous_subtype_val.div_const y.toReal)).log fun lam ↦ by
        change 1 + lam.1 / y.toReal ≠ 0; linarith [div_pos lam.2.out hr_pos]
    have hden : Continuous fun lam : Set.Ioi (0 : ℝ) ↦
        y.toReal * (y.toReal + lam.1) * Real.log (1 + lam.1 / y.toReal) ^ 2 :=
      (continuous_const.mul (continuous_const.add continuous_subtype_val)).mul (hlog.pow 2)
    refine continuous_const.sub (hnum.div hden fun lam ↦ ?_)
    have : 0 < Real.log (1 + lam.1 / y.toReal) :=
      Real.log_pos (by linarith [div_pos lam.2.out hr_pos])
    have : 0 < y.toReal + lam.1 := by linarith [lam.2.out]
    positivity
  have hγ₀ := generalised_implicit_function_theorem hY₀_ne Set.ordConnected_Icc hΓ₀_sign hΓ₀_cont
  let pBar : Set.Ioi (0 : ℝ) → ℝ := fun lam ↦ (implicitCrossingFun Y₀ Γ₀ lam).toReal
  have hpBar_Y₀ : ∀ lam, implicitCrossingFun Y₀ Γ₀ lam ∈ Y₀ := fun lam ↦ by
    have hmem := implicitCrossingFun_mem_closure hY₀_ne Γ₀ lam
    rwa [show closure Y₀ = Y₀ from isClosed_Icc.closure_eq] at hmem
  have hpBar_coe : ∀ lam, (pBar lam : EReal) = implicitCrossingFun Y₀ Γ₀ lam :=
    fun lam ↦ (mem_Icc_ereal_props (hpBar_Y₀ lam)).1
  have hpBar_mem : ∀ lam, pBar lam ∈ Set.Icc pMin pMax :=
    fun lam ↦ (mem_Icc_ereal_props (hpBar_Y₀ lam)).2
  refine ⟨pBar, EReal.continuous_coe_iff.mp (by simpa only [hpBar_coe] using hγ₀.1),
    hpBar_mem, fun lam r hr ↦ ?_⟩
  refine le_of_hasDerivAt_mul_sub_nonpos (f := fun x ↦ dkwmDelta ε x lam.1)
    (f' := fun x ↦ -Γ₀_real lam.1 x) (r := r) (c := pBar lam) (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hx_pos : 0 < x := hpMin.trans_le ((le_min hr.1 (hpBar_mem lam).1).trans hx.1)
    have hval : lam.1 * (Real.log (1 + lam.1) + ε) /
        (x * (x + lam.1) * Real.log (1 + lam.1 / x) ^ 2) - 1 = -Γ₀_real lam.1 x := by
      dsimp [Γ₀_real]; ring
    exact hval ▸ hasDerivAt_dkwmDelta_fst ε hx_pos lam.2
  · have hx_P : x ∈ Set.Icc pMin pMax :=
      ⟨(le_min hr.1 (hpBar_mem lam).1).trans hx.1.le,
       hx.2.le.trans (max_le hr.2 (hpBar_mem lam).2)⟩
    have hx_ne : x ≠ pBar lam := fun h_eq ↦ by
      subst h_eq
      rcases le_total r (pBar lam) with hrc | hcr
      · exact hx.2.ne (max_eq_right hrc).symm
      · exact hx.1.ne' (min_eq_right hcr).symm
    have hmul := hγ₀.2.2 lam (x : EReal)
      ⟨⟨by exact_mod_cast hx_P.1, by exact_mod_cast hx_P.2⟩,
       Set.mem_singleton_iff.not.mpr (by rw [← hpBar_coe lam]; exact_mod_cast hx_ne)⟩
    rw [← hpBar_coe lam, ← EReal.coe_sub] at hmul
    change 0 < (Γ₀_real lam.1 ((x : EReal)).toReal : EReal) * ((x - pBar lam : ℝ) : EReal) at hmul
    rw [EReal.toReal_coe, ← EReal.coe_mul, EReal.coe_pos] at hmul
    linarith

private lemma exists_continuous_lamBar_minimizer {ε pMin pMax : ℝ} (hε : 0 < ε)
    (hpMin : 0 < pMin) (hpMax : pMax < Real.exp (-ε)) :
    ∃ lamBar : Set.Icc pMin pMax → Set.Ioi (0 : ℝ), Continuous lamBar ∧
      (∀ p, gammaOne ε p.1 (lamBar p).1 = 0) ∧
      ∀ (p : Set.Icc pMin pMax) {lam : ℝ}, 0 < lam →
        dkwmDelta ε p.1 (lamBar p).1 ≤ dkwmDelta ε p.1 lam := by
  let P : Set ℝ := Set.Icc pMin pMax
  have hP_sub : P ⊆ Set.Ioo 0 (Real.exp (-ε)) := fun p hp ↦
    ⟨hpMin.trans_le hp.1, hp.2.trans_lt hpMax⟩
  let Y₁ : Set EReal := Set.Ioo 0 ⊤
  have hY₁_ne : Y₁.Nonempty := ⟨1, ⟨by norm_num, EReal.coe_lt_top 1⟩⟩
  let Γ₁ : P → EReal → EReal := fun p y ↦ (gammaOne ε p.1 y.toReal : EReal)
  have hy₁_props : ∀ {y : EReal}, y ∈ Y₁ → (y.toReal : EReal) = y ∧ 0 < y.toReal := fun hy ↦
    ⟨EReal.coe_toReal hy.2.ne (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hy.1.le),
     EReal.toReal_pos hy.1 hy.2.ne⟩
  have hΓ₁_sign : ∀ p : P, IsSignMonotonicOn (Γ₁ p) Y₁ := fun p ya hya yb hyb hab ↦ by
    obtain ⟨hya_coe, hya_pos⟩ := hy₁_props hya
    obtain ⟨hyb_coe, hyb_pos⟩ := hy₁_props hyb
    have hab_r : ya.toReal < yb.toReal := by rwa [← EReal.coe_lt_coe_iff, hya_coe, hyb_coe]
    dsimp [Γ₁]; rw [EReal.coe_neg', EReal.coe_pos]
    by_contra! hnot
    let t : ℝ := ya.toReal / yb.toReal
    have ht0 : 0 < t := div_pos hya_pos hyb_pos
    have ht1 : t < 1 := (div_lt_one hyb_pos).mpr hab_r
    have hconv := (convexOn_gammaOne hε (hP_sub p.2)).2
      (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hyb_pos.le (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    rw [show (1 - t) • (0 : ℝ) + t • yb.toReal = ya.toReal by
      simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ _ hyb_pos.ne'] at hconv
    simp only [smul_eq_mul] at hconv
    have hg0 : gammaOne ε p.1 0 = -ε := by simp [gammaOne]
    rw [hg0] at hconv
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr ht1) (show -ε < 0 by linarith)]
  have hΓ₁_cont : ∀ y ∈ Y₁, Continuous fun p : P ↦ Γ₁ p y := fun y hy ↦ by
    refine continuous_coe_real_ereal.comp ?_
    have hlog : Continuous fun p : P ↦ Real.log (1 + y.toReal / p.1) :=
      (continuous_const.add (continuous_const.div continuous_subtype_val
        fun p ↦ (hP_sub p.2).1.ne')).log fun p ↦ by
        change 1 + y.toReal / p.1 ≠ 0; linarith [div_pos (hy₁_props hy).2 (hP_sub p.2).1]
    exact ((continuous_subtype_val.add continuous_const).mul hlog).sub continuous_const
  have hγ₁ := generalised_implicit_function_theorem hY₁_ne Set.ordConnected_Ioo hΓ₁_sign hΓ₁_cont
  have hγ₁_root : ∀ p : P, ∃ lam₀ : ℝ, 0 < lam₀ ∧
      implicitCrossingFun Y₁ Γ₁ p = (lam₀ : EReal) ∧ gammaOne ε p.1 lam₀ = 0 := fun p ↦ by
    obtain ⟨lam₀, hpos, heq⟩ := exists_gammaOne_eq_zero hε (hP_sub p.2)
    refine ⟨lam₀, hpos, implicitCrossingFun_eq_of_eq_zero (hΓ₁_sign p)
      ⟨by exact_mod_cast hpos, EReal.coe_lt_top lam₀⟩ ?_, heq⟩
    change (gammaOne ε p.1 ((lam₀ : EReal)).toReal : EReal) = 0
    rw [EReal.toReal_coe, heq, EReal.coe_zero]
  let lamBar_val : P → ℝ := fun p ↦ (implicitCrossingFun Y₁ Γ₁ p).toReal
  have hlamBar_pos : ∀ p : P, 0 < lamBar_val p := fun p ↦ by
    obtain ⟨lam₀, hpos, heq, _⟩ := hγ₁_root p; dsimp [lamBar_val]; rw [heq, EReal.toReal_coe]
    exact hpos
  have hlamBar_coe : ∀ p : P, (lamBar_val p : EReal) = implicitCrossingFun Y₁ Γ₁ p := fun p ↦ by
    obtain ⟨lam₀, _, heq, _⟩ := hγ₁_root p; dsimp [lamBar_val]; rw [heq, EReal.toReal_coe]
  have hlamBar_zero : ∀ p : P, gammaOne ε p.1 (lamBar_val p) = 0 := fun p ↦ by
    obtain ⟨lam₀, _, heq, h0⟩ := hγ₁_root p; dsimp [lamBar_val]; rw [heq, EReal.toReal_coe]
    exact h0
  let lamBar : P → Set.Ioi (0 : ℝ) := fun p ↦ ⟨lamBar_val p, hlamBar_pos p⟩
  have hcont : Continuous lamBar :=
    (EReal.continuous_coe_iff.mp (by simpa only [hlamBar_coe] using hγ₁.1)).subtype_mk _
  refine ⟨lamBar, hcont, hlamBar_zero, fun p lam hlam ↦ ?_⟩
  have hp_pos : 0 < p.1 := (hP_sub p.2).1
  have hneg_le := le_of_hasDerivAt_mul_sub_nonpos (f := fun x ↦ -dkwmDelta ε p.1 x)
    (f' := fun x ↦ -(gammaOne ε p.1 x / ((1 + x) * (p.1 + x) * Real.log (1 + x / p.1) ^ 2)))
    (r := lam) (c := lamBar_val p)
    (fun x hx ↦ (hasDerivAt_dkwmDelta_snd ε hp_pos
      ((lt_min hlam (hlamBar_pos p)).trans_le hx.1)).neg)
    fun x hx ↦ ?_
  · linarith
  · have hx_pos : 0 < x := (lt_min hlam (hlamBar_pos p)).trans hx.1
    have hx_ne : x ≠ lamBar_val p := fun h_eq ↦ by
      subst h_eq
      rcases le_total lam (lamBar_val p) with hrc | hcr
      · exact hx.2.ne (max_eq_right hrc).symm
      · exact hx.1.ne' (min_eq_right hcr).symm
    have hmul := hγ₁.2.2 p (x : EReal)
      ⟨⟨by exact_mod_cast hx_pos, EReal.coe_lt_top x⟩,
       Set.mem_singleton_iff.not.mpr (by rw [← hlamBar_coe p]; exact_mod_cast hx_ne)⟩
    rw [← hlamBar_coe p, ← EReal.coe_sub] at hmul
    change 0 < (gammaOne ε p.1 ((x : EReal)).toReal : EReal) * ((x - lamBar_val p : ℝ) : EReal)
      at hmul
    rw [EReal.toReal_coe, ← EReal.coe_mul, EReal.coe_pos] at hmul
    have hlog_pos : 0 < Real.log (1 + x / p.1) := Real.log_pos (by linarith [div_pos hx_pos hp_pos])
    have hden_pos : 0 < (1 + x) * (p.1 + x) * Real.log (1 + x / p.1) ^ 2 := by positivity
    have hdiv_pos : 0 < gammaOne ε p.1 x * (x - lamBar_val p) /
        ((1 + x) * (p.1 + x) * Real.log (1 + x / p.1) ^ 2) := div_pos hmul hden_pos
    rw [show -(gammaOne ε p.1 x / ((1 + x) * (p.1 + x) * Real.log (1 + x / p.1) ^ 2)) *
        (x - lamBar_val p) =
        -(gammaOne ε p.1 x * (x - lamBar_val p) /
          ((1 + x) * (p.1 + x) * Real.log (1 + x / p.1) ^ 2)) by ring]
    linarith

/-- **Minimax saddle-point theorem on closed intervals `[pMin, pMax] ⊆ (0, exp (-ε))`**:
for `0 < ε` and `0 < pMin ≤ pMax < exp (-ε)`, there exist `pStar ∈ [pMin, pMax]` and
`lamStar > 0` attaining `inf_{λ > 0} Δ_ε(pStar, λ) = sup_{p ∈ [pMin, pMax]} Δ_ε(p, lamStar) =
klModulus pStar ε`. -/
theorem exists_dkwmDelta_saddlePoint_Icc {ε pMin pMax : ℝ} (hε : 0 < ε)
    (hpMin : 0 < pMin) (hle : pMin ≤ pMax) (hpMax : pMax < Real.exp (-ε)) :
    ∃ pStar ∈ Set.Icc pMin pMax, ∃ lamStar ∈ Set.Ioi (0 : ℝ),
      dkwmDelta ε pStar lamStar = sInf (dkwmDelta ε pStar '' Set.Ioi 0) ∧
        dkwmDelta ε pStar lamStar =
          sSup ((fun p ↦ dkwmDelta ε p lamStar) '' Set.Icc pMin pMax) ∧
        dkwmDelta ε pStar lamStar = klModulus pStar ε := by
  let P : Set ℝ := Set.Icc pMin pMax
  have hP_sub : P ⊆ Set.Ioo 0 (Real.exp (-ε)) := fun p hp ↦
    ⟨hpMin.trans_le hp.1, hp.2.trans_lt hpMax⟩
  have hexp1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨pBar, hpBar_cont, hpBar_mem, hpBar_max⟩ :=
    exists_continuous_pBar_maximizer hε hpMin hle
  obtain ⟨lamBar, hlamBar_cont, hlamBar_zero, hlamBar_min⟩ :=
    exists_continuous_lamBar_minimizer hε hpMin hpMax
  let Φ : ℝ → ℝ := fun ρ ↦ pBar (lamBar (Set.projIcc pMin pMax hle ρ)) -
    (Set.projIcc pMin pMax hle ρ : ℝ)
  have hΦ_cont : ContinuousOn Φ P :=
    (((hpBar_cont.comp hlamBar_cont).sub continuous_subtype_val).comp
      continuous_projIcc).continuousOn
  have hΦ_min : 0 ≤ Φ pMin := by
    dsimp [Φ]
    have hp_coe := coe_projIcc_of_mem hle (Set.left_mem_Icc.mpr hle)
    linarith [(hpBar_mem (lamBar (Set.projIcc pMin pMax hle pMin))).1, hp_coe]
  have hΦ_max : Φ pMax ≤ 0 := by
    dsimp [Φ]
    have hp_coe := coe_projIcc_of_mem hle (Set.right_mem_Icc.mpr hle)
    linarith [(hpBar_mem (lamBar (Set.projIcc pMin pMax hle pMax))).2, hp_coe]
  obtain ⟨pStar, hpStar_P, hpStar_zero⟩ :=
    intermediate_value_Icc' hle hΦ_cont ⟨hΦ_max, hΦ_min⟩
  let pStar_sub : P := ⟨pStar, hpStar_P⟩
  have hproj_eq : Set.projIcc pMin pMax hle pStar = pStar_sub :=
    Subtype.ext (coe_projIcc_of_mem hle hpStar_P)
  have hfixed : pBar (lamBar pStar_sub) = pStar := by
    dsimp [Φ] at hpStar_zero; rw [hproj_eq] at hpStar_zero; exact sub_eq_zero.mp hpStar_zero
  let lamStar : ℝ := (lamBar pStar_sub).1
  have hlamStar_pos : lamStar ∈ Set.Ioi (0 : ℝ) := (lamBar pStar_sub).2
  refine ⟨pStar, hpStar_P, lamStar, hlamStar_pos, ?_, ?_, ?_⟩
  · have hbdd_inf : BddBelow (dkwmDelta ε pStar '' Set.Ioi 0) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨lam, hlam, rfl⟩
      exact dkwmDelta_nonneg hε.le
        ⟨(hP_sub hpStar_P).1, (hP_sub hpStar_P).2.le.trans hexp1.le⟩ hlam
    refine le_antisymm ?_ (csInf_le hbdd_inf ⟨lamStar, hlamStar_pos, rfl⟩)
    refine le_csInf ⟨dkwmDelta ε pStar lamStar, lamStar, hlamStar_pos, rfl⟩ ?_
    rintro _ ⟨lam, hlam, rfl⟩
    exact hlamBar_min pStar_sub hlam
  · have hbdd_sup : BddAbove ((fun p ↦ dkwmDelta ε p lamStar) '' Set.Icc pMin pMax) := by
      refine ⟨dkwmDelta ε (pBar ⟨lamStar, hlamStar_pos⟩) lamStar, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact hpBar_max ⟨lamStar, hlamStar_pos⟩ hp
    refine le_antisymm (le_csSup hbdd_sup ⟨pStar, hpStar_P, rfl⟩) ?_
    refine csSup_le ⟨dkwmDelta ε pStar lamStar, pStar, hpStar_P, rfl⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    simpa only [hfixed] using hpBar_max (lamBar pStar_sub) hp
  · exact dkwmDelta_eq_klModulus_of_gammaOne_eq_zero hε (hP_sub hpStar_P) hlamStar_pos
      (hlamBar_zero pStar_sub)

/-- **Minimax saddle-point theorem**: for `0 < ε` and any nonempty closed order-connected subset
`P ⊆ (0, exp (-ε))`, there exist `pStar ∈ P` and `lamStar > 0` such that `dkwmDelta ε pStar lamStar`
simultaneously equals `sInf (dkwmDelta ε pStar '' (0, ∞))`,
`sSup ((fun p ↦ dkwmDelta ε p lamStar) '' P)`, and `klModulus pStar ε`. -/
theorem exists_dkwmDelta_saddlePoint {ε : ℝ} (hε : 0 < ε) {P : Set ℝ}
    (hP_closed : IsClosed P) (hP_ne : P.Nonempty) (hP_conn : Set.OrdConnected P)
    (hP_sub : P ⊆ Set.Ioo 0 (Real.exp (-ε))) :
    ∃ pStar ∈ P, ∃ lamStar ∈ Set.Ioi (0 : ℝ),
      dkwmDelta ε pStar lamStar = sInf (dkwmDelta ε pStar '' Set.Ioi 0) ∧
        dkwmDelta ε pStar lamStar = sSup ((fun p ↦ dkwmDelta ε p lamStar) '' P) ∧
        dkwmDelta ε pStar lamStar = klModulus pStar ε := by
  have hexp1 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hP_bdd_below : BddBelow P := ⟨0, fun _ hx ↦ (hP_sub hx).1.le⟩
  have hP_bdd_above : BddAbove P := ⟨Real.exp (-ε), fun _ hx ↦ (hP_sub hx).2.le⟩
  have hP_compact : IsCompact P :=
    IsCompact.of_isClosed_subset isCompact_Icc hP_closed fun _ hx ↦
      ⟨(hP_sub hx).1.le, (hP_sub hx).2.le.trans hexp1⟩
  have hpMin_mem : sInf P ∈ P := hP_compact.sInf_mem hP_ne
  have hpMax_mem : sSup P ∈ P := hP_compact.sSup_mem hP_ne
  have hP_eq : P = Set.Icc (sInf P) (sSup P) :=
    Set.Subset.antisymm
      (fun _ hx ↦ ⟨csInf_le hP_bdd_below hx, le_csSup hP_bdd_above hx⟩)
      (hP_conn.out hpMin_mem hpMax_mem)
  rw [hP_eq]
  exact exists_dkwmDelta_saddlePoint_Icc hε (hP_sub hpMin_mem).1
    (csInf_le hP_bdd_below hpMax_mem) (hP_sub hpMax_mem).2

end DKWMDelta

end Papers.arxiv_2403_16651
