module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wang, Dexue Zhang, "The bounded ideal
   monad on the category of quasi-metric spaces and its algebras", arXiv:2410.04674,
   https://arxiv.org/abs/2410.04674v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Domain.LocalDcpo
public import Papers.arxiv_2410_04674.IdealMonad
public import Papers.arxiv_2410_04674.TClosedWeights

/-!
# The Bounded Ideal Monad on `QMet` and Its Algebras

This module formalizes Section 4 (lines 324–402) and the binary pointwise meet remark (line 414)
of Kai Wang and Dexue Zhang, *"The bounded ideal monad on the category of quasi-metric spaces and
its algebras"* (`arXiv:2410.04674`):

- **Bounded weights and bounded ideals** (`main.tex` lines 326–359): `IsBoundedWeight`,
  `IsBoundedIdeal`, saturation, and the monads
  `boundedWeightMonad` and `boundedIdealMonad` (`𝕁 = (𝒥, m, y)`).
- **`𝕁`-algebras and local Yoneda completeness** (`\label{J-algebra}`, `main.tex` lines 362–391):
  equivalence of `𝒥`-cocompleteness, `𝕁`-algebra existence, `IsStandard X` together with
  `Order.IsLocalDirectedComplete (FormalBall X)`, bounded forward Cauchy net completeness
  (`IsBoundedForwardCauchy`), and `IsLocalYonedaComplete`.
- **Free `𝕁`-cocompletion and `qMet^↑`** (`\label{free cocompletion}`, `main.tex` lines 394–401):
  `boundedIdealFreeAdjunction`, three-way preservation equivalence for bounded ideals, ideals, and
  Yoneda continuity, and the full faithful inclusion `boundedIdealAlgebraToQMetUp : 𝕁-Alg ⥤ QMetUp`.
- **Binary meet closure** (`main.tex` line 414): `Weight.pwMin` closure of `T`-closed weights for
  `idealWeightClass` and `boundedIdealWeightClass`.

## Main declarations

* Bounded weights (`main.tex` lines 326–345): `IsBoundedWeight`, `boundedWeightClass`,
  `boundedWeightClass_isSaturated`, `boundedWeightMonad`
* Bounded ideals (`main.tex` lines 347–359): `IsBoundedIdeal`, `boundedIdealWeightClass`,
  `boundedIdealWeightClass_isSaturated`, `boundedIdealMonad`
* `𝕁`-algebras & completeness (`main.tex` lines 362–391):
  `isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete`,
  `nonempty_boundedIdealAlgebra_iff`, `IsBoundedForwardCauchy`,
  `isBoundedForwardCauchy_iff_isBoundedWeight_idealOfForwardCauchy`,
  `isTCocomplete_boundedIdeal_iff_boundedForwardCauchy`, `IsLocalYonedaComplete`,
  `isLocalYonedaComplete_iff_isStandard_and_isLocalDirectedComplete`
* Free cocompletion, `qMet^↑`, & `pwMin` (`main.tex` lines 394–401, 414):
  `boundedIdealFreeAdjunction`, `isTCocomplete_boundedIdeal_space`,
  `preservesTColimits_boundedIdeal_iff_ideal`,
  `preservesTColimits_boundedIdeal_iff_isYonedaContinuous`,
  `exists_boundedIdealAlgebraHom_iff_isYonedaContinuous`, `QMetUp`,
  `boundedIdealAlgebraToQMetUp`, `isTClosedWeight_pwMin_ideal`,
  `isTClosedWeight_pwMin_boundedIdeal`

## Source correspondence

* `main.tex`, Section 4 (lines 324–402 and line 414).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal
open CategoryTheory Set

namespace Papers.arxiv_2410_04674

universe u v w

/-! ### Helper Lemmas on `ℝ≥0∞` Extrema and `WeightClass` Extensionality -/

private lemma exists_lt_of_iInf_lt_ennreal {ι : Type*} (f : ι → ℝ≥0∞) {b : ℝ≥0∞}
    (h : (⨅ i : ι, f i) < b) : ∃ i : ι, f i < b := by
  by_contra hnot
  push Not at hnot
  exact absurd (le_iInf hnot) (not_le_of_gt h)

private lemma qdist_rep_le_iff {X : Type u} [QuasiMetricSpace X] (φ : Weight X) (a : X)
    (r : ℝ≥0∞) : qdist φ (Weight.rep a) ≤ r ↔ ∀ x : X, qdist x a ≤ r + φ x := by
  rw [qdist_weight, iSup_le_iff]
  simp only [Weight.rep_apply, tsub_le_iff_right]

private lemma weightClass_ext {T₁ T₂ : WeightClass.{u}}
    (h : ∀ (X : Type u) [QuasiMetricSpace X], T₁.mem X = T₂.mem X) : T₁ = T₂ := by
  have hfun : T₁.mem = T₂.mem := by
    funext X _
    exact h X
  cases T₁
  cases T₂
  dsimp only at hfun
  subst hfun
  rfl

/-! ### Bounded Weights and Saturation (`\label{B is saturated}`, `main.tex` lines 326–345) -/

/-- A weight `φ : Weight X` is *bounded* if `⨅ x : X, qdist φ (Weight.rep x) < ⊤`
(`main.tex`, lines 326–328). -/
def IsBoundedWeight {X : Type u} [QuasiMetricSpace X] (φ : Weight X) : Prop :=
  (⨅ x : X, qdist φ (Weight.rep x)) < ⊤

@[simp, grind =]
theorem isBoundedWeight_iff {X : Type u} [QuasiMetricSpace X] {φ : Weight X} :
    IsBoundedWeight φ ↔ (⨅ x : X, qdist φ (Weight.rep x)) < ⊤ :=
  Iff.rfl

/-- A weight `φ : Weight X` is bounded if and only if there exist `a : X` and `r : ℝ≥0` such that
`qdist x a ≤ r + φ x` for all `x : X` (`main.tex`, line 330). -/
theorem isBoundedWeight_iff_exists_addConst_rep {X : Type u} [QuasiMetricSpace X] (φ : Weight X) :
    IsBoundedWeight φ ↔ ∃ (a : X) (r : ℝ≥0), ∀ x : X, qdist x a ≤ (r : ℝ≥0∞) + φ x := by
  rw [isBoundedWeight_iff]
  constructor
  · intro hlt
    obtain ⟨a, ha⟩ := exists_lt_of_iInf_lt_ennreal _ hlt
    refine ⟨a, (qdist φ (Weight.rep a)).toNNReal, ?_⟩
    rw [← qdist_rep_le_iff, ENNReal.coe_toNNReal ha.ne]
  · rintro ⟨a, r, ha⟩
    exact (iInf_le _ a).trans_lt (((qdist_rep_le_iff φ a r).mpr ha).trans_lt ENNReal.coe_lt_top)

/-- Every weight admitting a colimit is bounded (`main.tex`, line 331). -/
theorem IsBoundedWeight.of_isWeightColimit {X : Type u} [QuasiMetricSpace X]
    {φ : Weight X} {a : X} (ha : IsWeightColimit φ a) : IsBoundedWeight φ := by
  rw [isBoundedWeight_iff]
  have hzero : qdist φ (Weight.rep a) = 0 := by rw [← (isWeightColimit_iff.mp ha) a, qdist_self]
  exact (iInf_le _ a).trans_lt (hzero ▸ ENNReal.zero_lt_top)

/-- Every representable weight `Weight.rep x` is bounded (`main.tex`, lines 331 and 335). -/
theorem IsBoundedWeight.rep {X : Type u} [QuasiMetricSpace X] (x : X) :
    IsBoundedWeight (Weight.rep x) :=
  IsBoundedWeight.of_isWeightColimit (isWeightColimit_rep x)

/-- Pushforward along any non-expansive map `f : X → Y` preserves bounded weights (`main.tex`,
line 335). -/
theorem IsBoundedWeight.pushforward {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y)
    {φ : Weight X} (hφ : IsBoundedWeight φ) :
    IsBoundedWeight (Weight.pushforward f φ) := by
  obtain ⟨a, r, ha⟩ := (isBoundedWeight_iff_exists_addConst_rep φ).mp hφ
  refine (isBoundedWeight_iff_exists_addConst_rep _).mpr ⟨f a, r, fun y ↦ ?_⟩
  rw [Weight.pushforward_apply, ENNReal.add_iInf]
  refine le_iInf fun x ↦ (qdist_triangle y (f x) (f a)).trans ?_
  have hle := add_le_add (le_refl (qdist y (f x))) ((f.qdist_le x a).trans (ha x))
  simpa [add_left_comm] using hle

/-- The class of bounded weights `ℬ` (`main.tex`, line 337). -/
noncomputable def boundedWeightClass : WeightClass.{u} where
  mem _ _ := { φ | IsBoundedWeight φ }
  rep_mem _ _ x := IsBoundedWeight.rep x
  pushforward_mem f _ hφ := IsBoundedWeight.pushforward f hφ

@[simp]
theorem mem_boundedWeightClass_iff {X : Type u} [QuasiMetricSpace X] {φ : Weight X} :
    φ ∈ boundedWeightClass.mem X ↔ IsBoundedWeight φ :=
  Iff.rfl

/-- Bounded weights form a saturated class of weights (`\label{B is saturated}`, `main.tex`
lines 333–345). -/
theorem boundedWeightClass_isSaturated : boundedWeightClass.{u}.IsSaturated := by
  rw [WeightClass.isSaturated_iff]
  intro X _ Φ
  rw [mem_boundedWeightClass_iff]
  obtain ⟨ψ, r, hΦ⟩ := (isBoundedWeight_iff_exists_addConst_rep Φ.toWeight).mp Φ.mem
  obtain ⟨a, s, hψ⟩ := (isBoundedWeight_iff_exists_addConst_rep ψ.toWeight).mp ψ.mem
  refine (isBoundedWeight_iff_exists_addConst_rep _).mpr ⟨a, s + r, fun x ↦ ?_⟩
  rw [WeightClass.colimWeight_pushforward_incl_apply, ENNReal.coe_add, add_assoc, ENNReal.add_iInf]
  refine (hψ x).trans (add_le_add le_rfl (le_iInf fun φ ↦ ?_))
  have hψ_le : ψ.toWeight x ≤ qdist φ ψ + φ.toWeight x := by
    rw [WeightClass.qdist_space, qdist_weight]
    exact le_tsub_add.trans
      (add_le_add (le_iSup (fun y : X ↦ ψ.toWeight y - φ.toWeight y) x) le_rfl)
  exact hψ_le.trans ((add_le_add (hΦ φ) le_rfl).trans_eq (add_assoc _ _ _))

/-- The monad on `QMet` induced by the saturated class of bounded weights (`main.tex`,
lines 333–345). -/
@[expose] noncomputable def boundedWeightMonad : CategoryTheory.Monad QMet.{u} :=
  boundedWeightClass.toMonad boundedWeightClass_isSaturated

theorem boundedWeightMonad_def :
    boundedWeightMonad.{u} = boundedWeightClass.{u}.toMonad boundedWeightClass_isSaturated := by
  rfl

@[simp]
theorem boundedWeightMonad_obj_coe (X : QMet.{u}) :
    ((boundedWeightMonad : QMet.{u} ⥤ QMet.{u}).obj X : Type u) = boundedWeightClass.Space X := by
  rfl

@[simp]
theorem boundedWeightMonad_map_apply {X Y : QMet.{u}} (f : X ⟶ Y)
    (φ : boundedWeightClass.Space X) :
    QMet.homToMap ((boundedWeightMonad : QMet.{u} ⥤ QMet.{u}).map f) φ =
      boundedWeightClass.map (QMet.homToMap f) φ := by rfl

theorem boundedWeightMonad_eta_app_apply (X : QMet.{u}) (x : X) :
    QMet.homToMap (boundedWeightMonad.η.app X) x = boundedWeightClass.yonedaEmb X x := by rfl

theorem boundedWeightMonad_mu_app_apply (X : QMet.{u})
    (Φ : boundedWeightClass.Space (boundedWeightClass.Space X)) :
    QMet.homToMap (boundedWeightMonad.μ.app X) Φ =
      boundedWeightClass.mulMap boundedWeightClass_isSaturated X Φ := by rfl

/-! ### Bounded Ideals and the Bounded Ideal Monad `𝕁` (`\label{saturated}`, lines 347–359) -/

/-- A weight `φ : Weight X` is a *bounded ideal* if it is both an ideal weight and a bounded
weight (`main.tex`, lines 347–349). -/
def IsBoundedIdeal {X : Type u} [QuasiMetricSpace X] (φ : Weight X) : Prop :=
  IsIdealWeight φ ∧ IsBoundedWeight φ

@[simp, grind =]
theorem isBoundedIdeal_iff {X : Type u} [QuasiMetricSpace X] {φ : Weight X} :
    IsBoundedIdeal φ ↔ IsIdealWeight φ ∧ IsBoundedWeight φ := Iff.rfl

theorem IsBoundedIdeal.isIdealWeight {X : Type u} [QuasiMetricSpace X] {φ : Weight X}
    (hφ : IsBoundedIdeal φ) : IsIdealWeight φ := hφ.1

theorem IsBoundedIdeal.isBoundedWeight {X : Type u} [QuasiMetricSpace X] {φ : Weight X}
    (hφ : IsBoundedIdeal φ) : IsBoundedWeight φ := hφ.2

/-- Every representable weight `Weight.rep x` is a bounded ideal (`main.tex`, line 351). -/
theorem IsBoundedIdeal.rep {X : Type u} [QuasiMetricSpace X] (x : X) :
    IsBoundedIdeal (Weight.rep x) :=
  ⟨IsIdealWeight.rep x, IsBoundedWeight.rep x⟩

/-- Pushforward along any non-expansive map `f : X → Y` preserves bounded ideals (`main.tex`,
line 351). -/
theorem IsBoundedIdeal.pushforward {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y)
    {φ : Weight X} (hφ : IsBoundedIdeal φ) :
    IsBoundedIdeal (Weight.pushforward f φ) :=
  ⟨hφ.1.pushforward f, hφ.2.pushforward f⟩

/-- The class of bounded ideals `𝒥` (`main.tex`, line 351). -/
noncomputable def boundedIdealWeightClass : WeightClass.{u} where
  mem _ _ := { φ | IsBoundedIdeal φ }
  rep_mem _ _ x := IsBoundedIdeal.rep x
  pushforward_mem f _ hφ := hφ.pushforward f

@[simp]
theorem mem_boundedIdealWeightClass_iff {X : Type u} [QuasiMetricSpace X] {φ : Weight X} :
    φ ∈ boundedIdealWeightClass.mem X ↔ IsBoundedIdeal φ := Iff.rfl

/-- Bounded ideals form a saturated class of weights (`\label{saturated}`, `main.tex`
lines 353–358). -/
theorem boundedIdealWeightClass_isSaturated : boundedIdealWeightClass.{u}.IsSaturated := by
  have heq :
      ({ mem := fun X _ ↦ idealWeightClass.mem X ∩ boundedWeightClass.mem X
         rep_mem := fun X _ x ↦ ⟨idealWeightClass.rep_mem X x, boundedWeightClass.rep_mem X x⟩
         pushforward_mem := fun f _ hφ ↦ ⟨idealWeightClass.pushforward_mem f hφ.1,
           boundedWeightClass.pushforward_mem f hφ.2⟩ } : WeightClass.{u}) =
        boundedIdealWeightClass.{u} :=
    weightClass_ext fun X _ ↦ Set.ext fun φ ↦ by
      simp [mem_idealWeightClass_iff, mem_boundedWeightClass_iff, mem_boundedIdealWeightClass_iff,
        isBoundedIdeal_iff]
  exact heq ▸ WeightClass.IsSaturated.inter idealWeightClass_isSaturated
    boundedWeightClass_isSaturated

/-- The bounded ideal monad `𝕁 = (𝒥, m, y)` on `QMet` (`main.tex`, line 359). -/
@[expose] noncomputable def boundedIdealMonad : CategoryTheory.Monad QMet.{u} :=
  boundedIdealWeightClass.toMonad boundedIdealWeightClass_isSaturated

theorem boundedIdealMonad_def :
    boundedIdealMonad.{u} =
      boundedIdealWeightClass.{u}.toMonad boundedIdealWeightClass_isSaturated := by rfl

@[simp]
theorem boundedIdealMonad_obj_coe (X : QMet.{u}) :
    ((boundedIdealMonad : QMet.{u} ⥤ QMet.{u}).obj X : Type u) =
      boundedIdealWeightClass.Space X := by rfl

@[simp]
theorem boundedIdealMonad_map_apply {X Y : QMet.{u}} (f : X ⟶ Y)
    (φ : boundedIdealWeightClass.Space X) :
    QMet.homToMap ((boundedIdealMonad : QMet.{u} ⥤ QMet.{u}).map f) φ =
      boundedIdealWeightClass.map (QMet.homToMap f) φ := by rfl

theorem boundedIdealMonad_eta_app_apply (X : QMet.{u}) (x : X) :
    QMet.homToMap (boundedIdealMonad.η.app X) x = boundedIdealWeightClass.yonedaEmb X x := by rfl

theorem boundedIdealMonad_mu_app_apply (X : QMet.{u})
    (Φ : boundedIdealWeightClass.Space (boundedIdealWeightClass.Space X)) :
    QMet.homToMap (boundedIdealMonad.μ.app X) Φ =
      boundedIdealWeightClass.mulMap boundedIdealWeightClass_isSaturated X Φ := by rfl

/-! ### Characterization of `𝕁`-Algebras (`\label{J-algebra}`, `main.tex` lines 362–378) -/

private lemma isBoundedWeight_idealOfForwardCauchy_of_bddAbove {X : Type u} [QuasiMetricSpace X]
    {D : Set (FormalBall X)} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) (hbdd : BddAbove D) :
    IsBoundedWeight (idealOfForwardCauchy (fun i : D ↦ i.1.center)) := by
  rcases hne with ⟨p₀, hp₀⟩
  rcases hbdd with ⟨⟨a, t⟩, hb⟩
  refine (isBoundedWeight_iff_exists_addConst_rep _).mpr ⟨a, p₀.radius, fun z ↦ ?_⟩
  rw [idealOfForwardCauchy_apply, ENNReal.add_iInf]
  refine le_iInf fun i ↦ ?_
  obtain ⟨j₀, hj₀D, hp₀j, hij⟩ := hdir p₀ hp₀ i.1 i.2
  have hja : qdist j₀.center a ≤ (p₀.radius : ℝ≥0∞) :=
    (le_self_add.trans (FormalBall.le_iff.mp (hb hj₀D))).trans
      (ENNReal.coe_le_coe.mpr (FormalBall.radius_anti hp₀j))
  have hsup := le_iSup₂ (f := fun l (_ : i ≤ l) ↦ qdist z l.1.center) (⟨j₀, hj₀D⟩ : D) hij
  simpa [add_comm] using (qdist_triangle z j₀.center a).trans (add_le_add hsup hja)

private lemma eq_idealOfForwardCauchy_idealSet {X : Type u} [QuasiMetricSpace X]
    {φ : Weight X} (hinf : (⨅ x : X, φ x) = 0) (hdir : DirectedOn (· ≤ ·) (idealSet φ)) :
    φ = idealOfForwardCauchy (fun p : idealSet φ ↦ p.1.center) := by
  ext z
  rw [idealOfForwardCauchy_apply]
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun p ↦ ?_
    obtain ⟨y₀, hy₀⟩ := exists_lt_of_iInf_lt_ennreal _ (hinf ▸ ENNReal.coe_pos.mpr hε)
    obtain ⟨q, hqD, hpq, hq₀⟩ := hdir p.1 p.2 ⟨y₀, ε⟩ (mem_idealSet_iff.mpr hy₀)
    have hq_rad : φ q.center ≤ (ε : ℝ≥0∞) :=
      ((mem_idealSet_iff.mp hqD).trans_le (ENNReal.coe_le_coe.mpr (FormalBall.radius_anti hq₀))).le
    have hsup :=
      le_iSup₂ (f := fun q' (_ : p ≤ q') ↦ qdist z q'.1.center) (⟨q, hqD⟩ : idealSet φ) hpq
    simpa [add_comm] using (φ.le_add_qdist z q.center).trans (add_le_add hq_rad hsup)
  · by_cases hφz : φ z = ⊤
    · simp [hφz]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hr_eq : ((φ z).toNNReal + ε : ℝ≥0∞) = φ z + ε := by
        rw [ENNReal.coe_toNNReal hφz]
      have hz_mem : FormalBall.mk z ((φ z).toNNReal + ε) ∈ idealSet φ := by
        rw [mem_idealSet_iff, ENNReal.coe_add, hr_eq]
        exact ENNReal.lt_add_right hφz (ENNReal.coe_pos.mpr hε).ne'
      refine (iInf_le _ (⟨⟨z, (φ z).toNNReal + ε⟩, hz_mem⟩ : idealSet φ)).trans
        (iSup₂_le fun q hq ↦ ?_)
      exact (le_self_add.trans (FormalBall.le_iff.mp hq)).trans_eq (by simpa using hr_eq)

private lemma isYonedaLimit_image_iff {X : Type u} [QuasiMetricSpace X]
    {D : Set (FormalBall X)} (f : FormalBall X → FormalBall X)
    (hf_c : ∀ p ∈ D, (f p).center = p.center)
    (hf_iff : ∀ p ∈ D, ∀ q ∈ D, f p ≤ f q ↔ p ≤ q) (b : X) :
    IsYonedaLimit (fun i : (f '' D) ↦ i.1.center) b ↔
      IsYonedaLimit (fun i : D ↦ i.1.center) b := by
  have heq : ∀ y : X,
      (⨅ i : (f '' D), ⨆ (j : (f '' D)) (_ : i ≤ j), qdist j.1.center y) =
        ⨅ i : D, ⨆ (j : D) (_ : i ≤ j), qdist j.1.center y := fun y ↦ le_antisymm
    (le_iInf fun i ↦ (iInf_le _ (⟨f i.1, i.1, i.2, rfl⟩ : f '' D)).trans <|
      iSup₂_le fun j hij ↦ by
        rcases j with ⟨_, q, hq, rfl⟩
        rw [hf_c q hq]
        exact le_iSup₂ (f := fun l (_ : i ≤ l) ↦ qdist l.1.center y)
          ⟨q, hq⟩ ((hf_iff _ i.2 q hq).mp hij))
    (le_iInf fun i ↦ by
      rcases i with ⟨_, p, hp, rfl⟩
      refine (iInf_le _ (⟨p, hp⟩ : D)).trans (iSup₂_le fun j hpj ↦ ?_)
      have hjc : (f j.1).center = j.1.center := hf_c j.1 j.2
      rw [← hjc]
      exact le_iSup₂ (f := fun l (_ : (⟨f p, p, hp, rfl⟩ : f '' D) ≤ l) ↦ qdist l.1.center y)
        ⟨f j.1, j.1, j.2, rfl⟩ ((hf_iff p hp j.1 j.2).mpr hpj))
  simp only [isYonedaLimit_iff, heq]

/-- A quasi-metric space `(X, d)` is `𝒥`-cocomplete if and only if `(X, d)` is standard and
`(FormalBall X, ⊑)` is a local dcpo (`\label{J-algebra}`, `main.tex` lines 362–378). -/
theorem isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete
    (X : Type u) [QuasiMetricSpace X] :
    IsTCocomplete boundedIdealWeightClass.{u} X ↔
      IsStandard X ∧ Order.IsLocalDirectedComplete (FormalBall X) := by
  rw [isTCocomplete_iff_forall_weight]
  constructor
  · intro hcc
    have hexists_lim : ∀ ⦃D : Set (FormalBall X)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
        BddAbove D → ∃ b : X, IsYonedaLimit (fun i : D ↦ i.1.center) b := by
      intro D hne hdir hbdd
      have : IsDirectedIndex D := isDirectedIndex_of_directedOn hne hdir
      have hfc := isForwardCauchy_of_directed_formalBall hne hdir
      obtain ⟨b, hb⟩ := hcc ⟨idealOfForwardCauchy (fun i : D ↦ i.1.center),
        ⟨isIdealWeight_idealOfForwardCauchy hfc,
         isBoundedWeight_idealOfForwardCauchy_of_bddAbove hne hdir hbdd⟩⟩
      exact ⟨b, (isYonedaLimit_iff_isWeightColimit_idealOfForwardCauchy hfc b).mpr hb⟩
    refine ⟨?_, ?_⟩
    · rw [isStandard_iff]
      exact fun D hne hdir ⟨u, hu⟩ ↦ hexists_lim hne hdir ⟨u, hu.1⟩
    · rw [Order.isLocalDirectedComplete_iff]
      intro D hne hdir hbdd
      obtain ⟨b, hb⟩ := hexists_lim hne hdir hbdd
      exact ⟨_, isLUB_formalBall_of_isYonedaLimit hne hdir hb⟩
  · rintro ⟨hstd, hloc⟩ φ
    obtain ⟨a, t, ha⟩ := (isBoundedWeight_iff_exists_addConst_rep φ.toWeight).mp φ.mem.2
    obtain ⟨hinf, hne, hdir⟩ := (isIdealWeight_iff_directed_idealSet φ.toWeight).mp φ.mem.1
    have : IsDirectedIndex (idealSet φ.toWeight) := isDirectedIndex_of_directedOn hne hdir
    set Dt : Set (FormalBall X) := FormalBall.shift t '' idealSet φ.toWeight
    have hdir_t : DirectedOn (· ≤ ·) Dt :=
      directedOn_image.mpr (hdir.mono fun _ _ h ↦ (FormalBall.shift t).monotone h)
    have hbdd_t : BddAbove Dt := by
      refine ⟨⟨a, 0⟩, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      rw [FormalBall.shift_apply, FormalBall.le_iff, ENNReal.coe_zero, add_zero, ENNReal.coe_add]
      exact (ha p.center).trans (add_le_add le_rfl (mem_idealSet_iff.mp hp).le)
    obtain ⟨⟨b, s⟩, hbs⟩ := hloc.exists_isLUB_of_bddAbove (hne.image _) hdir_t hbdd_t
    obtain ⟨hb_lim_t, _⟩ := (isLUB_formalBall_iff_of_isStandard hstd (hne.image _) hdir_t).mp hbs
    have hb_lim : IsYonedaLimit (fun p : idealSet φ.toWeight ↦ p.1.center) b :=
      (isYonedaLimit_image_iff (FormalBall.shift t)
        (fun p _ ↦ by rw [FormalBall.shift_apply])
        (fun _ _ _ _ ↦ (FormalBall.shift t).le_iff_le) b).mp hb_lim_t
    refine ⟨b, ?_⟩
    rw [eq_idealOfForwardCauchy_idealSet hinf hdir]
    exact (isYonedaLimit_iff_isWeightColimit_idealOfForwardCauchy
      (isForwardCauchy_of_directed_formalBall hne hdir) b).mp hb_lim

/-- A quasi-metric space `(X, d)` admits a `𝕁`-algebra structure if and only if `(X, d)` is
standard and `(FormalBall X, ⊑)` is a local dcpo (`\label{J-algebra}`, `main.tex`
lines 362–378). -/
theorem nonempty_boundedIdealAlgebra_iff (X : Type u) [QuasiMetricSpace X] :
    (∃ A : boundedIdealMonad.{u}.Algebra, A.A = QMet.of X) ↔
      IsStandard X ∧ Order.IsLocalDirectedComplete (FormalBall X) :=
  (WeightClass.nonempty_algebra_on_iff_isTCocomplete
    boundedIdealWeightClass boundedIdealWeightClass_isSaturated X).trans
      (isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete X)

/-! ### Bounded Forward Cauchy Nets and Local Yoneda Completeness (`main.tex` lines 380–391) -/

/-- A net `x : D → X` is *bounded* (forward Cauchy boundedness condition) if there exist `a : X`
and `r : ℝ≥0` such that for every `z : X` and `i : D`, there exists `j ≥ i` with
`qdist z a ≤ r + qdist z (x j)` (`main.tex`, lines 380–381). -/
def IsBoundedForwardCauchy {X : Type u} [QuasiMetricSpace X] {D : Type v} [Preorder D]
    (x : D → X) : Prop :=
  ∃ (a : X) (r : ℝ≥0), ∀ (z : X) (i : D), ∃ j : D, i ≤ j ∧ qdist z a ≤ (r : ℝ≥0∞) + qdist z (x j)

@[simp, grind =]
theorem isBoundedForwardCauchy_iff {X : Type u} [QuasiMetricSpace X] {D : Type v} [Preorder D]
    {x : D → X} :
    IsBoundedForwardCauchy x ↔
      ∃ (a : X) (r : ℝ≥0),
        ∀ (z : X) (i : D), ∃ j : D, i ≤ j ∧ qdist z a ≤ (r : ℝ≥0∞) + qdist z (x j) :=
  Iff.rfl

private lemma idealOfForwardCauchy_tail_le_one {X : Type u} [QuasiMetricSpace X]
    {D : Type v} [Preorder D] {x : D → X} (hx : IsForwardCauchy x) :
    ∃ i₀ : D, ∀ j : D, i₀ ≤ j → idealOfForwardCauchy x (x j) ≤ 1 := by
  have hlt : (⨅ i : D, ⨆ (j : D) (_ : i ≤ j) (k : D) (_ : j ≤ k), qdist (x j) (x k)) < 1 := by
    rw [isForwardCauchy_iff.mp hx]; exact one_pos
  obtain ⟨i₀, hi₀⟩ := exists_lt_of_iInf_lt_ennreal _ hlt
  refine ⟨i₀, fun j hij ↦ ?_⟩
  rw [idealOfForwardCauchy_apply]
  exact (iInf_le _ j).trans ((le_iSup₂ (f := fun j' (_ : i₀ ≤ j') ↦
    ⨆ (k : D) (_ : j' ≤ k), qdist (x j') (x k)) j hij).trans_lt hi₀).le

/-- A forward Cauchy net `x : D → X` is bounded if and only if its generated ideal
`idealOfForwardCauchy x` is a bounded weight (`main.tex`, lines 380–381). -/
theorem isBoundedForwardCauchy_iff_isBoundedWeight_idealOfForwardCauchy {X : Type u}
    [QuasiMetricSpace X] {D : Type v} [Preorder D] {x : D → X} (hx : IsForwardCauchy x)
    [IsDirectedIndex D] :
    IsBoundedForwardCauchy x ↔ IsBoundedWeight (idealOfForwardCauchy x) := by
  rw [isBoundedForwardCauchy_iff, isBoundedWeight_iff_exists_addConst_rep]
  constructor
  · rintro ⟨a, r, ha⟩
    refine ⟨a, r, fun z ↦ ?_⟩
    rw [idealOfForwardCauchy_apply, ENNReal.add_iInf]
    refine le_iInf fun i ↦ ?_
    obtain ⟨j, hij, hj⟩ := ha z i
    exact hj.trans (add_le_add le_rfl (le_iSup₂ (f := fun l (_ : i ≤ l) ↦ qdist z (x l)) j hij))
  · rintro ⟨a, r₀, ha⟩
    obtain ⟨i₀, hi₀⟩ := idealOfForwardCauchy_tail_le_one hx
    refine ⟨a, r₀ + 1, fun z i ↦ ?_⟩
    obtain ⟨j, hij, hi₀j⟩ := IsDirectedIndex.directed i i₀
    refine ⟨j, hij, ?_⟩
    have h1 := (ha z).trans (add_le_add le_rfl ((idealOfForwardCauchy x).le_add_qdist z (x j)))
    have h2 := h1.trans (add_le_add le_rfl (add_le_add (hi₀ j hi₀j) le_rfl))
    simpa [ENNReal.coe_add, ENNReal.coe_one, add_assoc] using h2

/-- Arbitrary-universe existence of Yoneda limits of bounded forward Cauchy nets in a
`𝒥`-cocomplete space (`main.tex`, lines 380–382). -/
theorem exists_isYonedaLimit_of_isTCocomplete_boundedIdeal {X : Type u} [QuasiMetricSpace X]
    (hcc : IsTCocomplete boundedIdealWeightClass.{u} X) {D : Type v} [Preorder D]
    [IsDirectedIndex D] (x : D → X) (hx : IsForwardCauchy x) (hbdd : IsBoundedForwardCauchy x) :
    ∃ b : X, IsYonedaLimit x b := by
  obtain ⟨b, hb⟩ := (isTCocomplete_iff_forall_weight boundedIdealWeightClass X).mp hcc
    ⟨idealOfForwardCauchy x, ⟨isIdealWeight_idealOfForwardCauchy hx,
      (isBoundedForwardCauchy_iff_isBoundedWeight_idealOfForwardCauchy hx).mp hbdd⟩⟩
  exact ⟨b, (isYonedaLimit_iff_isWeightColimit_idealOfForwardCauchy hx b).mpr hb⟩

/-- A quasi-metric space is `𝒥`-cocomplete if and only if every bounded forward Cauchy net has a
Yoneda limit (`main.tex`, line 382). -/
theorem isTCocomplete_boundedIdeal_iff_boundedForwardCauchy (X : Type u) [QuasiMetricSpace X] :
    IsTCocomplete boundedIdealWeightClass.{u} X ↔
      ∀ ⦃D : Type u⦄ [Preorder D] [IsDirectedIndex D] (x : D → X),
        IsForwardCauchy x → IsBoundedForwardCauchy x → ∃ b : X, IsYonedaLimit x b := by
  constructor
  · exact fun hcc _ _ _ x hx hbdd ↦ exists_isYonedaLimit_of_isTCocomplete_boundedIdeal hcc x hx hbdd
  · intro h
    rw [isTCocomplete_iff_forall_weight]
    intro φ
    obtain ⟨D, _, _, x, hx, hφ⟩ := (isIdealWeight_iff_exists_forwardCauchy φ.toWeight).mp φ.mem.1
    obtain ⟨b, hb⟩ := h x hx
      ((isBoundedForwardCauchy_iff_isBoundedWeight_idealOfForwardCauchy hx).mpr (hφ ▸ φ.mem.2))
    exact ⟨b, hφ ▸ (isYonedaLimit_iff_isWeightColimit_idealOfForwardCauchy hx b).mp hb⟩

/-- A quasi-metric space carries a `𝕁`-algebra structure if and only if every bounded forward
Cauchy net has a Yoneda limit (`main.tex`, line 382). -/
theorem nonempty_boundedIdealAlgebra_iff_boundedForwardCauchy (X : Type u) [QuasiMetricSpace X] :
    (∃ A : boundedIdealMonad.{u}.Algebra, A.A = QMet.of X) ↔
      ∀ ⦃D : Type u⦄ [Preorder D] [IsDirectedIndex D] (x : D → X),
        IsForwardCauchy x → IsBoundedForwardCauchy x → ∃ b : X, IsYonedaLimit x b :=
  (WeightClass.nonempty_algebra_on_iff_isTCocomplete
    boundedIdealWeightClass boundedIdealWeightClass_isSaturated X).trans
      (isTCocomplete_boundedIdeal_iff_boundedForwardCauchy X)

/-- A quasi-metric space `(X, d)` is *local Yoneda complete* (in the sense of Lu and Zhao) if
`(i)` whenever `(x, r)` is a join of a nonempty directed set `D` of formal balls,
`r = ⨅ i : D, i.1.radius`, and `(ii)` `(FormalBall X, ⊑)` is a local dcpo (`main.tex`,
lines 384–388). -/
def IsLocalYonedaComplete (X : Type u) [QuasiMetricSpace X] : Prop :=
  (∀ ⦃D : Set (FormalBall X)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
    ∀ x r, IsLUB D ⟨x, r⟩ → r = ⨅ i : D, i.1.radius) ∧
    Order.IsLocalDirectedComplete (FormalBall X)

@[simp, grind =]
theorem isLocalYonedaComplete_iff {X : Type u} [QuasiMetricSpace X] :
    IsLocalYonedaComplete X ↔
      (∀ ⦃D : Set (FormalBall X)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
        ∀ x r, IsLUB D ⟨x, r⟩ → r = ⨅ i : D, i.1.radius) ∧
        Order.IsLocalDirectedComplete (FormalBall X) :=
  Iff.rfl

private lemma formalBall_retract_le_iff {X : Type u} [QuasiMetricSpace X] {s : ℝ≥0}
    {p q : FormalBall X} (hp : s ≤ p.radius) (hq : s ≤ q.radius) :
    FormalBall.mk p.center (p.radius - s) ≤ ⟨q.center, q.radius - s⟩ ↔ p ≤ q := by
  rw [FormalBall.le_iff, FormalBall.le_iff]
  have hq' : ((q.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = q.radius := by
    exact_mod_cast tsub_add_cancel_of_le hq
  have hp' : ((p.radius - s : ℝ≥0) : ℝ≥0∞) + (s : ℝ≥0∞) = p.radius := by
    exact_mod_cast tsub_add_cancel_of_le hp
  dsimp; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadd := add_le_add h (le_refl (s : ℝ≥0∞)); rwa [add_assoc, hq', hp'] at hadd
  · rw [← hp', ← hq', ← add_assoc] at h
    exact (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).mp h

/-- A quasi-metric space `(X, d)` is local Yoneda complete if and only if it is standard and
`(FormalBall X, ⊑)` is a local dcpo (`main.tex`, line 391). -/
theorem isLocalYonedaComplete_iff_isStandard_and_isLocalDirectedComplete
    (X : Type u) [QuasiMetricSpace X] :
    IsLocalYonedaComplete X ↔ IsStandard X ∧ Order.IsLocalDirectedComplete (FormalBall X) := by
  rw [isLocalYonedaComplete_iff]
  constructor
  · rintro ⟨hinf, hloc⟩
    refine ⟨?_, hloc⟩
    rw [isStandard_iff]
    intro D hne hdir ⟨⟨x, r⟩, hxr⟩
    have : Nonempty D := hne.to_subtype
    have hr_eq : r = ⨅ i : D, i.1.radius := hinf hne hdir x r hxr
    set s : ℝ≥0 := ⨅ i : D, i.1.radius
    let retract : FormalBall X → FormalBall X := fun p ↦ ⟨p.center, p.radius - s⟩
    set Dr : Set (FormalBall X) := retract '' D
    have hne_r : Dr.Nonempty := hne.image _
    have hiff_r : ∀ p ∈ D, ∀ q ∈ D, retract p ≤ retract q ↔ p ≤ q := fun p hp q hq ↦
      formalBall_retract_le_iff (ciInf_le (OrderBot.bddBelow _) (⟨p, hp⟩ : D))
        (ciInf_le (OrderBot.bddBelow _) (⟨q, hq⟩ : D))
    have hdir_r : DirectedOn (· ≤ ·) Dr := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      obtain ⟨k, hkD, hpk, hqk⟩ := hdir p hp q hq
      exact ⟨retract k, ⟨k, hkD, rfl⟩,
        (hiff_r p hp k hkD).mpr hpk, (hiff_r q hq k hkD).mpr hqk⟩
    have : Nonempty Dr := hne_r.to_subtype
    have hrInf_r : (⨅ i : Dr, i.1.radius) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) bot_le
      obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right s hε)
      refine (ciInf_le (OrderBot.bddBelow _) (⟨retract i.1, i.1, i.2, rfl⟩ : Dr)).trans ?_
      rw [zero_add]
      exact tsub_le_iff_left.mpr (by simpa [add_comm] using hi.le)
    have hbdd_r : BddAbove Dr := ⟨⟨x, 0⟩, by
      rintro _ ⟨p, hp, rfl⟩
      have hsub := formalBall_retract_le_iff (q := ⟨x, s⟩)
        (ciInf_le (OrderBot.bddBelow _) (⟨p, hp⟩ : D)) le_rfl
      rw [tsub_self] at hsub; exact hsub.mpr (hr_eq ▸ hxr.1 hp)⟩
    obtain ⟨⟨b, u⟩, hbu⟩ := hloc.exists_isLUB_of_bddAbove hne_r hdir_r hbdd_r
    have hu0 : u = 0 :=
      le_antisymm (hrInf_r ▸ le_ciInf fun j ↦ FormalBall.radius_anti (hbu.1 j.2)) bot_le
    subst hu0
    have h_shifts_Dr : ∀ t : ℝ≥0, ∃ w : FormalBall X, IsLUB (FormalBall.shift t '' Dr) w :=
      fun t ↦ hloc.exists_isLUB_of_bddAbove (hne_r.image _)
        (directedOn_image.mpr (hdir_r.mono fun _ _ h ↦ (FormalBall.shift t).monotone h))
        ⟨⟨b, t⟩, by
          rintro _ ⟨q, hq, rfl⟩
          rw [FormalBall.shift_apply, FormalBall.le_iff, ENNReal.coe_add, add_comm (t : ℝ≥0∞)]
          have hqb := FormalBall.le_iff.mp (hbu.1 hq); rw [ENNReal.coe_zero, add_zero] at hqb
          exact add_le_add hqb le_rfl⟩
    have hb_lim_r : IsYonedaLimit (fun i : Dr ↦ i.1.center) b :=
      isYonedaLimit_of_formalBall_shift hne_r hdir_r hrInf_r hbu h_shifts_Dr
    exact ⟨b, (isYonedaLimit_image_iff retract (fun _ _ ↦ rfl) hiff_r b).mp hb_lim_r⟩
  · rintro ⟨hstd, hloc⟩
    exact ⟨fun _ hne hdir _ _ hlub ↦
      ((isLUB_formalBall_iff_of_isStandard hstd hne hdir).mp hlub).2, hloc⟩

/-- A quasi-metric space `(X, d)` is `𝒥`-cocomplete if and only if it is local Yoneda complete
(`main.tex`, line 391). -/
theorem isTCocomplete_boundedIdeal_iff_isLocalYonedaComplete (X : Type u) [QuasiMetricSpace X] :
    IsTCocomplete boundedIdealWeightClass.{u} X ↔ IsLocalYonedaComplete X :=
  (isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete X).trans
    (isLocalYonedaComplete_iff_isStandard_and_isLocalDirectedComplete X).symm

/-- A quasi-metric space `(X, d)` admits a `𝕁`-algebra structure if and only if it is local
Yoneda complete (`main.tex`, line 391). -/
theorem nonempty_boundedIdealAlgebra_iff_isLocalYonedaComplete (X : Type u) [QuasiMetricSpace X] :
    (∃ A : boundedIdealMonad.{u}.Algebra, A.A = QMet.of X) ↔ IsLocalYonedaComplete X :=
  (nonempty_boundedIdealAlgebra_iff X).trans
    (isLocalYonedaComplete_iff_isStandard_and_isLocalDirectedComplete X).symm

/-! ### Free `𝕁`-Cocompletion, Preservation Equivalence, and `qMet^↑` (lines 394–401) -/

/-- The free `𝕁`-algebra functor `𝒥 : QMet ⥤ 𝕁-Alg` is left adjoint to the forgetful functor
`U : 𝕁-Alg ⥤ QMet` (`\label{free cocompletion}`, `main.tex` line 398). -/
noncomputable def boundedIdealFreeAdjunction :
    CategoryTheory.Monad.free boundedIdealMonad.{u} ⊣
      CategoryTheory.Monad.forget boundedIdealMonad.{u} :=
  CategoryTheory.Monad.adj boundedIdealMonad.{u}

theorem boundedIdealFreeAdjunction_def :
    boundedIdealFreeAdjunction.{u} = CategoryTheory.Monad.adj boundedIdealMonad.{u} := by rfl

/-- For every quasi-metric space `(X, d)`, `(𝒥 X, ρ_X)` is `𝒥`-cocomplete (`main.tex`,
line 396). -/
theorem isTCocomplete_boundedIdeal_space (X : Type u) [QuasiMetricSpace X] :
    IsTCocomplete boundedIdealWeightClass.{u} (boundedIdealWeightClass.Space X) :=
  WeightClass.algebra_isTCocomplete boundedIdealWeightClass
    boundedIdealWeightClass_isSaturated
    ((CategoryTheory.Monad.free boundedIdealMonad.{u}).obj (QMet.of X))

/-- Explicit universal extension property of the free `𝒥`-cocompletion `(𝒥 X, ρ_X)`
(`\label{free cocompletion}`, `main.tex` line 398): every non-expansive map `f : X → Y` into a
`𝒥`-cocomplete space `Y` extends uniquely along `boundedIdealWeightClass.yonedaEmb X` to a
`𝒥`-colimit-preserving non-expansive map `g : 𝒥 X → Y`. -/
theorem existsUnique_extension_boundedIdealSpace {X Y : Type u}
    [QuasiMetricSpace X] [QuasiMetricSpace Y]
    (hY : IsTCocomplete boundedIdealWeightClass.{u} Y) (f : NonExpansiveMap X Y) :
    ∃! g : NonExpansiveMap (boundedIdealWeightClass.Space X) Y,
      PreservesTColimits boundedIdealWeightClass.{u} g ∧
        g.comp (boundedIdealWeightClass.yonedaEmb X) = f := by
  let J := boundedIdealWeightClass.{u}
  have hJ := boundedIdealWeightClass_isSaturated.{u}
  obtain ⟨L, hL⟩ := (J.isTCocomplete_iff_exists_leftAdjoint Y).mp hY
  have hL' := isLeftAdjointMap_iff.mp hL
  let g : NonExpansiveMap (J.Space X) Y := L.comp (J.map f)
  have hLy : ∀ y : Y, L (J.yonedaEmb Y y) = y := fun y ↦ by
    refine eq_of_qdist_eq_zero ?_ ?_
    · rw [hL' (J.yonedaEmb Y y) y, qdist_self]
    · have h := hL' (J.yonedaEmb Y y) (L (J.yonedaEmb Y y))
      rw [qdist_self, isIsometric_iff.mp (J.yonedaEmb_isIsometric Y) y _] at h
      exact h.symm
  have hg_comp : g.comp (J.yonedaEmb X) = f := by
    ext x
    change L (J.map f (J.yonedaEmb X x)) = f x
    have hmap : J.map f (J.yonedaEmb X x) = J.yonedaEmb Y (f x) := by
      apply WeightClass.Space.ext
      rw [WeightClass.map_apply, WeightClass.yonedaEmb_apply, WeightClass.yonedaEmb_apply,
        Weight.pushforward_rep]
    rw [hmap, hLy]
  have hL_assoc : ∀ Ψ : J.Space (J.Space Y), L (J.mulMap hJ Y Ψ) = L (J.map L Ψ) := fun Ψ ↦ by
    have hm' := isLeftAdjointMap_iff.mp (J.mulMap_isLeftAdjoint hJ Y)
    have hpb : ∀ y : Y,
        qdist Ψ (J.yonedaEmb (J.Space Y) (J.yonedaEmb Y y)) =
          qdist (J.map L Ψ) (J.yonedaEmb Y y) := fun y ↦ by
      rw [WeightClass.qdist_space, WeightClass.qdist_space, WeightClass.map_apply,
        WeightClass.yonedaEmb_apply, WeightClass.yonedaEmb_apply,
        isLeftAdjointMap_iff.mp (Weight.pushforward_isLeftAdjoint L) Ψ.toWeight (Weight.rep y)]
      congr 1
      ext ψ
      rw [Weight.pullback_apply, Weight.rep_apply, Weight.rep_apply, hL' ψ y]
    refine eq_of_qdist_eq_zero ?_ ?_
    · rw [hL' (J.mulMap hJ Y Ψ) _, hm' Ψ _, hpb _, ← hL' (J.map L Ψ) _, qdist_self]
    · rw [hL' (J.map L Ψ) _, ← hpb _, ← hm' Ψ _, ← hL' (J.mulMap hJ Y Ψ) _, qdist_self]
  have hmul_col : ∀ Φ : J.Space (J.Space X), IsWeightColimit Φ.toWeight (J.mulMap hJ X Φ) :=
    fun Φ ↦ by
      have hsat := WeightClass.isWeightColimit_space_of_isSaturated hJ X Φ
      have heq : (⟨Weight.colimWeight (Weight.pushforward (J.inclMap X) Φ.toWeight),
          hJ.colim_mem X Φ⟩ : J.Space X) = J.mulMap hJ X Φ :=
        WeightClass.Space.ext (J.mulMap_apply hJ X Φ).symm
      exact heq ▸ hsat
  have hg_pres : PreservesTColimits J g := by
    rw [preservesTColimits_iff_forall_weight_colim]
    intro Φ b hb
    have hb_eq : b = J.mulMap hJ X Φ := IsWeightColimit.unique hb (hmul_col Φ)
    subst hb_eq
    refine (isWeightColimit_iff).mpr fun y ↦ ?_
    have hmap_g : J.map L (J.map (J.map f) Φ) = J.map g Φ := by
      rw [← NonExpansiveMap.comp_apply, ← J.map_comp]
    change qdist (L (J.map f (J.mulMap hJ X Φ))) y = _
    rw [← J.mulMap_naturality hJ f Φ, hL_assoc, hmap_g, hL' (J.map g Φ) y,
      WeightClass.qdist_space, WeightClass.map_apply, WeightClass.yonedaEmb_apply]
  refine ⟨g, ⟨hg_pres, hg_comp⟩, fun g' ⟨hg'_pres, hg'_comp⟩ ↦ ?_⟩
  ext φ
  let Φ_φ : J.Space (J.Space X) := J.map (J.yonedaEmb X) φ
  have hcol_φ : IsWeightColimit Φ_φ.toWeight φ :=
    J.mulMap_right_unit hJ X φ ▸ hmul_col Φ_φ
  have hcol_g' : IsWeightColimit (Weight.pushforward f φ.toWeight) (g' φ) := by
    have h := (preservesTColimits_iff_forall_weight_colim J g').mp hg'_pres Φ_φ φ hcol_φ
    rwa [WeightClass.map_apply, ← NonExpansiveMap.comp_apply, ← Weight.pushforward_comp,
      hg'_comp] at h
  have hdist_eq : ∀ y : Y, qdist (g' φ) y = qdist (g φ) y := fun y ↦ by
    rw [(isWeightColimit_iff.mp hcol_g') y]
    change _ = qdist (L (J.map f φ)) y
    rw [hL' (J.map f φ) y, WeightClass.qdist_space, WeightClass.map_apply,
      WeightClass.yonedaEmb_apply]
  refine eq_of_qdist_eq_zero ?_ ?_
  · rw [hdist_eq (g φ), qdist_self]
  · rw [← hdist_eq (g' φ), qdist_self]

/-- A non-expansive map `f : X → Y` preserves colimits of bounded ideals if and only if it
preserves colimits of all ideals (`main.tex`, line 401). -/
theorem preservesTColimits_boundedIdeal_iff_ideal {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) :
    PreservesTColimits boundedIdealWeightClass.{u} f ↔
      PreservesTColimits idealWeightClass.{u} f := by
  rw [preservesTColimits_iff_forall_weight_colim, preservesTColimits_iff_forall_weight_colim]
  refine ⟨fun h φ b hb ↦ h ⟨φ.toWeight, mem_boundedIdealWeightClass_iff.mpr
    ⟨mem_idealWeightClass_iff.mp φ.mem, IsBoundedWeight.of_isWeightColimit hb⟩⟩ b hb,
    fun h φ b hb ↦ h ⟨φ.toWeight, mem_idealWeightClass_iff.mpr
      (mem_boundedIdealWeightClass_iff.mp φ.mem).1⟩ b hb⟩

/-- A non-expansive map `f : X → Y` preserves colimits of bounded ideals if and only if it is
Yoneda continuous (`main.tex`, line 401). -/
theorem preservesTColimits_boundedIdeal_iff_isYonedaContinuous {X : Type u} {Y : Type v}
    [QuasiMetricSpace X] [QuasiMetricSpace Y] (f : NonExpansiveMap X Y) :
    PreservesTColimits boundedIdealWeightClass.{u} f ↔ IsYonedaContinuous f :=
  (preservesTColimits_boundedIdeal_iff_ideal f).trans
    (preservesTColimits_ideal_iff_isYonedaContinuous f)

/-- A morphism `f : A.A ⟶ B.A` between `𝕁`-algebras is a `𝕁`-algebra homomorphism if and only
if it is Yoneda continuous (`main.tex`, lines 394 and 401). -/
theorem exists_boundedIdealAlgebraHom_iff_isYonedaContinuous
    (A B : boundedIdealMonad.{u}.Algebra) (f : A.A ⟶ B.A) :
    (∃ h : A ⟶ B, h.f = f) ↔ IsYonedaContinuous (QMet.homToMap f) :=
  (WeightClass.exists_algebraHom_iff_preservesTColimits
    boundedIdealWeightClass boundedIdealWeightClass_isSaturated A B f).trans
      (preservesTColimits_boundedIdeal_iff_isYonedaContinuous (QMet.homToMap f))

/-- The category `qMet^↑` of quasi-metric spaces and Yoneda continuous non-expansive maps,
realized as `QMetT idealWeightClass` (`main.tex`, line 401). -/
abbrev QMetUp := QMetT idealWeightClass.{u}

/-- Every morphism in `QMetUp` is Yoneda continuous (`main.tex`, line 401). -/
theorem qMetUp_hom_isYonedaContinuous {X Y : QMetUp.{u}} (f : X ⟶ Y) :
    IsYonedaContinuous (QMetT.homToMap f) :=
  (preservesTColimits_ideal_iff_isYonedaContinuous (QMetT.homToMap f)).mp
    (QMetT.preservesTColimits f)

/-- Construct a morphism in `QMetUp` from a Yoneda continuous non-expansive map. -/
noncomputable def QMetUp.ofYonedaContinuous {X Y : QMetUp.{u}} (f : NonExpansiveMap X Y)
    (hf : IsYonedaContinuous f) : X ⟶ Y :=
  QMetT.ofHom f ((preservesTColimits_ideal_iff_isYonedaContinuous f).mpr hf)

@[simp]
theorem QMetUp.homToMap_ofYonedaContinuous {X Y : QMetUp.{u}} (f : NonExpansiveMap X Y)
    (hf : IsYonedaContinuous f) : QMetT.homToMap (QMetUp.ofYonedaContinuous f hf) = f := by rfl

/-- Inclusion functor from `𝕁-Alg` into `QMetT boundedIdealWeightClass` (`main.tex`,
line 401). -/
@[expose] noncomputable def boundedIdealAlgebraToQMetT :
    boundedIdealMonad.{u}.Algebra ⥤ QMetT boundedIdealWeightClass.{u} where
  obj A := QMetT.of boundedIdealWeightClass.{u} A.A
  map {A B} h := QMetT.ofHom (X := QMetT.of boundedIdealWeightClass.{u} A.A)
    (Y := QMetT.of boundedIdealWeightClass.{u} B.A) (QMet.homToMap h.f)
    ((WeightClass.exists_algebraHom_iff_preservesTColimits
      boundedIdealWeightClass boundedIdealWeightClass_isSaturated A B h.f).mp ⟨h, rfl⟩)
  map_id _ := QMetT.hom_ext fun _ ↦ rfl
  map_comp _ _ := QMetT.hom_ext fun _ ↦ rfl

@[simp]
theorem boundedIdealAlgebraToQMetT_obj_coe (A : boundedIdealMonad.{u}.Algebra) :
    (boundedIdealAlgebraToQMetT.obj A : Type u) = A.A := by rfl

@[simp]
theorem boundedIdealAlgebraToQMetT_map {A B : boundedIdealMonad.{u}.Algebra} (h : A ⟶ B) :
    QMetT.homToMap (boundedIdealAlgebraToQMetT.map h) = QMet.homToMap h.f := by rfl

/-- Comparison functor `QMetT boundedIdealWeightClass ⥤ QMetUp` (`main.tex`, line 401). -/
@[expose] noncomputable def qMetTBoundedIdealToQMetUp :
    QMetT boundedIdealWeightClass.{u} ⥤ QMetUp.{u} where
  obj X := QMetT.of idealWeightClass.{u} X.carrier
  map {X Y} f := QMetT.ofHom (X := QMetT.of idealWeightClass.{u} X.carrier)
    (Y := QMetT.of idealWeightClass.{u} Y.carrier)
    (QMetT.homToMap (T := boundedIdealWeightClass.{u}) f)
    ((preservesTColimits_boundedIdeal_iff_ideal
      (QMetT.homToMap (T := boundedIdealWeightClass.{u}) f)).mp (QMetT.preservesTColimits f))
  map_id _ := QMetT.hom_ext fun _ ↦ rfl
  map_comp _ _ := QMetT.hom_ext fun _ ↦ rfl

/-- Comparison functor `QMetUp ⥤ QMetT boundedIdealWeightClass` (`main.tex`, line 401). -/
@[expose] noncomputable def qMetUpToQMetTBoundedIdeal :
    QMetUp.{u} ⥤ QMetT boundedIdealWeightClass.{u} where
  obj X := QMetT.of boundedIdealWeightClass.{u} X.carrier
  map {X Y} f := QMetT.ofHom (X := QMetT.of boundedIdealWeightClass.{u} X.carrier)
    (Y := QMetT.of boundedIdealWeightClass.{u} Y.carrier)
    (QMetT.homToMap (T := idealWeightClass.{u}) f)
    ((preservesTColimits_boundedIdeal_iff_ideal
      (QMetT.homToMap (T := idealWeightClass.{u}) f)).mpr (QMetT.preservesTColimits f))
  map_id _ := QMetT.hom_ext fun _ ↦ rfl
  map_comp _ _ := QMetT.hom_ext fun _ ↦ rfl

/-- Inclusion functor from the category of `𝕁`-algebras into `QMetUp` (`main.tex`, line 401). -/
@[expose] noncomputable def boundedIdealAlgebraToQMetUp :
    boundedIdealMonad.{u}.Algebra ⥤ QMetUp.{u} where
  obj A := QMetT.of idealWeightClass.{u} A.A
  map {A B} h := QMetT.ofHom (X := QMetT.of idealWeightClass.{u} A.A)
    (Y := QMetT.of idealWeightClass.{u} B.A) (QMet.homToMap h.f)
    ((preservesTColimits_boundedIdeal_iff_ideal (QMet.homToMap h.f)).mp
      ((WeightClass.exists_algebraHom_iff_preservesTColimits
        boundedIdealWeightClass boundedIdealWeightClass_isSaturated A B h.f).mp ⟨h, rfl⟩))
  map_id _ := QMetT.hom_ext fun _ ↦ rfl
  map_comp _ _ := QMetT.hom_ext fun _ ↦ rfl

@[simp]
theorem boundedIdealAlgebraToQMetUp_obj_coe (A : boundedIdealMonad.{u}.Algebra) :
    (boundedIdealAlgebraToQMetUp.obj A : Type u) = A.A := by rfl

@[simp]
theorem boundedIdealAlgebraToQMetUp_map {A B : boundedIdealMonad.{u}.Algebra} (h : A ⟶ B) :
    QMetT.homToMap (boundedIdealAlgebraToQMetUp.map h) = QMet.homToMap h.f := by rfl

theorem boundedIdealAlgebraToQMetUp_eq_comp :
    boundedIdealAlgebraToQMetUp.{u} =
      boundedIdealAlgebraToQMetT.{u} ⋙ qMetTBoundedIdealToQMetUp.{u} :=
  CategoryTheory.Functor.ext (fun _ ↦ by rfl) fun _ _ _ ↦ QMetT.hom_ext fun _ ↦ rfl

theorem boundedIdealAlgebraToQMetUp_comp_forget :
    boundedIdealAlgebraToQMetUp.{u} ⋙ qMetTToQMet idealWeightClass.{u} =
      CategoryTheory.Monad.forget boundedIdealMonad.{u} :=
  CategoryTheory.Functor.ext (fun A ↦ by cases A.A; rfl) fun _ _ _ ↦ QMet.hom_ext fun _ ↦ rfl

instance instFaithfulBoundedIdealAlgebraToQMetT : boundedIdealAlgebraToQMetT.{u}.Faithful where
  map_injective {_ _} _ _ heq := by
    ext1; exact QMet.hom_ext fun x ↦ congrArg (fun m ↦ QMetT.homToMap m x) heq

instance instFullBoundedIdealAlgebraToQMetT : boundedIdealAlgebraToQMetT.{u}.Full where
  map_surjective {A B} g := by
    obtain ⟨h, hh⟩ := (WeightClass.exists_algebraHom_iff_preservesTColimits
      boundedIdealWeightClass boundedIdealWeightClass_isSaturated A B
        (QMet.ofHom (QMetT.homToMap g))).mpr (QMetT.preservesTColimits g)
    exact ⟨h, QMetT.hom_ext fun x ↦ congrArg (fun m ↦ QMet.homToMap m x) hh⟩

instance instFaithfulBoundedIdealAlgebraToQMetUp : boundedIdealAlgebraToQMetUp.{u}.Faithful where
  map_injective {_ _} _ _ heq := by
    ext1; exact QMet.hom_ext fun x ↦ congrArg (fun m ↦ QMetT.homToMap m x) heq

instance instFullBoundedIdealAlgebraToQMetUp : boundedIdealAlgebraToQMetUp.{u}.Full where
  map_surjective {A B} g := by
    obtain ⟨h, hh⟩ := (WeightClass.exists_algebraHom_iff_preservesTColimits
      boundedIdealWeightClass boundedIdealWeightClass_isSaturated A B
        (QMet.ofHom (QMetT.homToMap g))).mpr
          ((preservesTColimits_boundedIdeal_iff_ideal (QMetT.homToMap g)).mpr
            (QMetT.preservesTColimits g))
    exact ⟨h, QMetT.hom_ext fun x ↦ congrArg (fun m ↦ QMet.homToMap m x) hh⟩

/-! ### Binary Pointwise Meet Closure of `T`-Closed Weights (`main.tex` line 414) -/

/-- For the ideal weight class `ℐ`, the subspace of `ℐ`-closed weights is closed under binary
pointwise meets `Weight.pwMin` (`main.tex`, line 414). -/
theorem isTClosedWeight_pwMin_ideal {X : Type u} [QuasiMetricSpace X] {φ₁ φ₂ : Weight X}
    (h₁ : IsTClosedWeight idealWeightClass.{u} φ₁)
    (h₂ : IsTClosedWeight idealWeightClass.{u} φ₂) :
    IsTClosedWeight idealWeightClass.{u} (Weight.pwMin φ₁ φ₂) :=
  isTClosedWeight_pwMin_of_forall_pwMin
    (fun _ hψ μ₁ μ₂ ↦ (mem_idealWeightClass_iff.mp hψ).qdist_pwMin μ₁ μ₂) h₁ h₂

/-- For the bounded ideal weight class `𝒥`, the subspace of `𝒥`-closed weights is closed under
binary pointwise meets `Weight.pwMin` (`main.tex`, line 414). -/
theorem isTClosedWeight_pwMin_boundedIdeal {X : Type u} [QuasiMetricSpace X] {φ₁ φ₂ : Weight X}
    (h₁ : IsTClosedWeight boundedIdealWeightClass.{u} φ₁)
    (h₂ : IsTClosedWeight boundedIdealWeightClass.{u} φ₂) :
    IsTClosedWeight boundedIdealWeightClass.{u} (Weight.pwMin φ₁ φ₂) :=
  isTClosedWeight_pwMin_of_forall_pwMin
    (fun _ hψ μ₁ μ₂ ↦ (mem_boundedIdealWeightClass_iff.mp hψ).1.qdist_pwMin μ₁ μ₂) h₁ h₂

/-! ### Continuous Finite-Distance Separating & Non-Vacuity Witnesses -/

/-- `NonStandardQMet` has a local-dcpo formal-ball poset yet is not `𝒥`-cocomplete because it
fails `IsStandard`, witnessing that `IsStandard X` cannot be dropped from Theorem 4.5. -/
theorem not_isTCocomplete_boundedIdeal_nonStandardQMet :
    ¬ IsTCocomplete boundedIdealWeightClass.{0} NonStandardQMet := by
  intro hcc
  exact not_isStandard_nonStandardQMet
    ((isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete _).mp hcc).1

/-- Carrier `[0, ∞)` (`ℝ≥0`) equipped with the finite truncated-subtraction quasi-metric
`d_R(a, b) = a - b`, providing a continuous finite-distance `𝕁`-algebra that is not Yoneda
complete. -/
@[ext]
structure NNRealR : Type where
  /-- Underlying finite nonnegative real in `ℝ≥0`. -/
  val : ℝ≥0

instance instQuasiMetricSpaceNNRealR : QuasiMetricSpace NNRealR where
  qdist a b := ((a.val - b.val : ℝ≥0) : ℝ≥0∞)
  qdist_self a := by simp
  qdist_triangle a b c := by
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe]
    exact tsub_le_tsub_add_tsub
  eq_of_qdist_eq_zero {a b} hab hba := by
    have h₁ : a.val ≤ b.val := tsub_eq_zero_iff_le.mp (ENNReal.coe_eq_zero.mp hab)
    have h₂ : b.val ≤ a.val := tsub_eq_zero_iff_le.mp (ENNReal.coe_eq_zero.mp hba)
    exact NNRealR.ext (le_antisymm h₁ h₂)

@[simp, grind =]
theorem qdist_nnrealR (a b : NNRealR) :
    qdist a b = (a.val : ℝ≥0∞) - (b.val : ℝ≥0∞) :=
  ENNReal.coe_sub

instance instNontrivialNNRealR : Nontrivial NNRealR :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg NNRealR.val h)⟩⟩

/-- Every bounded weight (and hence every bounded ideal) on `NNRealR` admits a colimit in
`NNRealR`. -/
theorem isTCocomplete_boundedIdeal_nnrealR :
    IsTCocomplete boundedIdealWeightClass.{0} NNRealR := by
  rw [isTCocomplete_iff_forall_weight]
  intro φ
  obtain ⟨a, r, ha⟩ := (isBoundedWeight_iff_exists_addConst_rep φ.toWeight).mp φ.mem.2
  set M : ℝ≥0∞ := ⨆ x : NNRealR, ((x.val : ℝ≥0∞) - φ x)
  have hM_le : M ≤ ((a.val + r : ℝ≥0) : ℝ≥0∞) := by
    refine iSup_le fun x ↦ tsub_le_iff_right.mpr ?_
    have hxa := ha x
    rw [qdist_nnrealR] at hxa
    have hx_le : (x.val : ℝ≥0∞) ≤ ((r : ℝ≥0∞) + φ x) + (a.val : ℝ≥0∞) :=
      le_tsub_add.trans (add_le_add hxa le_rfl)
    calc
      (x.val : ℝ≥0∞) ≤ ((r : ℝ≥0∞) + φ x) + (a.val : ℝ≥0∞) := hx_le
      _ = ((a.val : ℝ≥0∞) + (r : ℝ≥0∞)) + φ x := by ac_rfl
      _ = ((a.val + r : ℝ≥0) : ℝ≥0∞) + φ x := by rw [ENNReal.coe_add]
  have hM_ne : M ≠ ⊤ := ne_top_of_lt (hM_le.trans_lt ENNReal.coe_lt_top)
  let b : NNRealR := ⟨M.toNNReal⟩
  have hb_coe : (b.val : ℝ≥0∞) = M := ENNReal.coe_toNNReal hM_ne
  refine ⟨b, (isWeightColimit_iff).mpr fun y ↦ ?_⟩
  rw [qdist_nnrealR, hb_coe, qdist_weight]
  refine le_antisymm ?_ ?_
  · rw [tsub_le_iff_right, iSup_le_iff]
    intro x
    rw [tsub_le_iff_right]
    have hsub : ((x.val : ℝ≥0∞) - (y.val : ℝ≥0∞)) - φ x ≤
        ⨆ z : NNRealR, (Weight.rep y z - φ z) := by
      have hrep : Weight.rep y x = (x.val : ℝ≥0∞) - (y.val : ℝ≥0∞) := by simp
      rw [← hrep]
      exact le_iSup (fun z : NNRealR ↦ Weight.rep y z - φ z) x
    have h1 : (x.val : ℝ≥0∞) - (y.val : ℝ≥0∞) ≤
        (⨆ z : NNRealR, (Weight.rep y z - φ z)) + φ x :=
      le_tsub_add.trans (add_le_add hsub le_rfl)
    calc
      (x.val : ℝ≥0∞) ≤ ((x.val : ℝ≥0∞) - (y.val : ℝ≥0∞)) + (y.val : ℝ≥0∞) := le_tsub_add
      _ ≤ ((⨆ z : NNRealR, (Weight.rep y z - φ z)) + φ x) + (y.val : ℝ≥0∞) :=
        add_le_add h1 le_rfl
      _ = ((⨆ z : NNRealR, (Weight.rep y z - φ z)) + (y.val : ℝ≥0∞)) + φ x := by ac_rfl
  · refine iSup_le fun x ↦ ?_
    rw [Weight.rep_apply, qdist_nnrealR]
    refine tsub_le_iff_right.mpr ?_
    rw [tsub_le_iff_right]
    have h1 : (x.val : ℝ≥0∞) ≤ ((x.val : ℝ≥0∞) - φ x) + φ x := le_tsub_add
    have h2 : (x.val : ℝ≥0∞) - φ x ≤ M :=
      le_iSup (fun z : NNRealR ↦ (z.val : ℝ≥0∞) - φ z) x
    have h3 : M ≤ (M - (y.val : ℝ≥0∞)) + (y.val : ℝ≥0∞) := le_tsub_add
    calc
      (x.val : ℝ≥0∞) ≤ ((M - (y.val : ℝ≥0∞)) + (y.val : ℝ≥0∞)) + φ x :=
        h1.trans (add_le_add (h2.trans h3) le_rfl)
      _ = ((M - (y.val : ℝ≥0∞)) + φ x) + (y.val : ℝ≥0∞) := by ac_rfl

/-- `NNRealR` (`([0, ∞), d_R)`) is not Yoneda complete (the forward Cauchy sequence `n ↦ ⟨n⟩` has
no Yoneda limit in `NNRealR`). -/
theorem not_isYonedaComplete_nnrealR : ¬ IsYonedaComplete NNRealR := by
  intro hyc
  rw [isYonedaComplete_iff] at hyc
  let : IsDirectedIndex ℕ := ⟨⟨0⟩, fun i j ↦ ⟨max i j, le_max_left i j, le_max_right i j⟩⟩
  let x : ℕ → NNRealR := fun n ↦ ⟨n⟩
  have hfc : IsForwardCauchy x := by
    rw [isForwardCauchy_iff, ← nonpos_iff_eq_zero]
    refine (iInf_le _ 0).trans (iSup₂_le fun j _ ↦ iSup₂_le fun k hjk ↦ ?_)
    have hjk_coe : (j : ℝ≥0∞) ≤ (k : ℝ≥0∞) := Nat.cast_le.mpr hjk
    simp [x, tsub_eq_zero_iff_le.mpr hjk_coe]
  obtain ⟨b, hb⟩ := hyc x hfc
  have hlim := hb.qdist_eq ⟨0⟩
  rw [qdist_nnrealR, ENNReal.coe_zero, tsub_zero] at hlim
  obtain ⟨n, hn⟩ := exists_nat_gt b.val
  have hn_le : ((n : ℝ≥0) : ℝ≥0∞) ≤ ⨅ i : ℕ, ⨆ (j : ℕ) (_ : i ≤ j), qdist (x j) ⟨0⟩ := by
    refine le_iInf fun i ↦ ?_
    let N := max i n
    have hiN : i ≤ N := le_max_left i n
    have hnN : ((n : ℝ≥0) : ℝ≥0∞) ≤ ((N : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr (le_max_right i n))
    have hqN : qdist (x N) ⟨0⟩ = ((N : ℝ≥0) : ℝ≥0∞) := by simp [x]
    exact hnN.trans (hqN ▸ le_iSup₂ (f := fun j (_ : i ≤ j) ↦ qdist (x j) ⟨0⟩) N hiN)
  rw [← hlim, ENNReal.coe_le_coe] at hn_le
  exact (not_le_of_gt hn) hn_le

/-- Concrete non-vacuity witness for Section 4 (`\label{J-algebra}` and Proposition 4.6):
`NNRealR` (`([0, ∞), d_R)`) has continuous finite non-zero distances, is standard, local Yoneda
complete, and carries a `𝕁`-algebra structure, yet is not Yoneda complete. -/
theorem nonvacuity_boundedIdealAlgebra_nnrealR :
    (qdist (⟨2⟩ : NNRealR) ⟨1⟩ = 1) ∧
      IsStandard NNRealR ∧
      Order.IsLocalDirectedComplete (FormalBall NNRealR) ∧
      IsLocalYonedaComplete NNRealR ∧
      (∃ A : boundedIdealMonad.{0}.Algebra, A.A = QMet.of NNRealR) ∧
      ¬ IsYonedaComplete NNRealR := by
  have hstd_loc := (isTCocomplete_boundedIdeal_iff_isStandard_and_isLocalDirectedComplete
    NNRealR).mp isTCocomplete_boundedIdeal_nnrealR
  refine ⟨?_, hstd_loc.1, hstd_loc.2,
    (isTCocomplete_boundedIdeal_iff_isLocalYonedaComplete NNRealR).mp
      isTCocomplete_boundedIdeal_nnrealR,
    (nonempty_boundedIdealAlgebra_iff NNRealR).mpr hstd_loc,
    not_isYonedaComplete_nnrealR⟩
  change (((2 : ℝ≥0) - 1 : ℝ≥0) : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞)
  congr 1
  exact tsub_eq_of_eq_add (by norm_num)

end Papers.arxiv_2410_04674
