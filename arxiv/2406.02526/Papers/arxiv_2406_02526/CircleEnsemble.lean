module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Homotopy.ReducedSuspension
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Papers.arxiv_2406_02526.AdmissibleCouple

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2406_02526.OpenCoverPerturbation
import TauCeti.Topology.Circle.Loop

/-!
# Managing Coherent Ensembles of Pointed Maps from the Circle

This module specializes the admissible-couple theory to the pointed circle `(Circle, 1)` and proves
the coherent ensemble decomposition into fundamental-group tuples under standard Lean axioms.

First, we construct the pointed homeomorphism
`circleHomeomorphReducedSuspension : Circle ≃ₜ ReducedSuspension Bool false` sending `1` to
`ReducedSuspension.basepoint false` with inverse mapping `mk false (t, true)` to
`Circle.exp (-2 * π * t)`. Transporting `AdmissibleCouple.instReducedSuspension` along this pointed
homeomorphism equips `(Circle, 1; Y, y₀)` with an `AdmissibleCouple` structure
(`instAdmissibleCoupleCircle`) and yields the canonical group isomorphism
`circleFundamentalGroupMulEquiv Y y₀ : PointedHomotopySet Circle 1 Y y₀ ≃* FundamentalGroup Y y₀`
sending `[a]` to the homotopy class of the counterclockwise loop `circleToLoop a`.

Second, we define the ordered tuple product `tupleProd : (Fin n → G) → G` and coordinate
projections `tupleProj K : (Fin n → G) → (K → G)` and `tupleProjEnsemble K`, and establish that any
`r`-coherent-to-zero ensemble of pointed maps `(Circle, 1) → (Y, y₀)` into a Hausdorff CW complex
`Y` lifts to a formal combination of `n`-tuples in `FundamentalGroup Y y₀` factoring each map's
homotopy class via `tupleProd` and vanishing under `tupleProjEnsemble K` whenever `K.card ≤ r`.

## Main declarations

* `Papers.arxiv_2406_02526.circleToLoop`: counterclockwise based loop `t ↦ a(exp(2πit))` in
  `Ω Y y₀` associated to `a : BasedMap Circle Y 1 y₀`.
* `Papers.arxiv_2406_02526.circleHomeomorphReducedSuspension`,
  `Papers.arxiv_2406_02526.circleHomeomorphReducedSuspension_one`: pointed homeomorphism
  `(Circle, 1) ≃ₜ (ReducedSuspension Bool false, basepoint false)`.
* `Papers.arxiv_2406_02526.instAdmissibleCoupleCircle`,
  `Papers.arxiv_2406_02526.circleFundamentalGroupMulEquiv`,
  `Papers.arxiv_2406_02526.circleFundamentalGroupMulEquiv_mk`: canonical admissible couple
  `AdmissibleCouple Circle 1 Y y₀` and group isomorphism `[Circle, Y]_* ≃* FundamentalGroup Y y₀`.
* `Papers.arxiv_2406_02526.tupleProd`, `Papers.arxiv_2406_02526.tupleProj`,
  `Papers.arxiv_2406_02526.tupleProjEnsemble`: ordered product `M : G^n → G` and coordinate
  projections `ω_K : G^n → G^K` and `⟨ω_K⟩ : ⟨G^n⟩ →+ ⟨G^K⟩`.
* `Papers.arxiv_2406_02526.exists_fundamentalGroupTuple_of_isCoherentZero_sum`,
  `Papers.arxiv_2406_02526.exists_fundamentalGroupTuple_of_isCoherentZero`: fundamental-group
  tuple decomposition of `r`-coherent-to-zero circle map ensembles into Hausdorff CW complexes.

## Source correspondence

* Source file: `sim-1.tex` (`arXiv:2406.02526`)
* §1 and Part III opening (`[S^1, Y] = π_1(Y)` with standard `μ` and `ν`): `circleToLoop`,
  `circleHomeomorphReducedSuspension`, `instAdmissibleCoupleCircle`,
  `circleFundamentalGroupMulEquiv`.
* §10 (`M : G^n → G`, `ω_K : G^n → G^K`, and Lemma 10.1): `tupleProd`, `tupleProj`,
  `tupleProjEnsemble`, `exists_fundamentalGroupTuple_of_isCoherentZero_sum`,
  `exists_fundamentalGroupTuple_of_isCoherentZero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy TauCeti unitInterval

namespace Papers.arxiv_2406_02526

/-! ### 1. Pointed homeomorphism `Circle ≃ₜ Σ S^0`, `AdmissibleCouple`, and `[S^1, Y]_* ≃* π_1(Y)`
-/

/-- Counterclockwise based loop `t ↦ a(exp(2πit))` in `Ω Y y₀` associated to a pointed continuous
map `a : BasedMap Circle Y 1 y₀`. -/
def circleToLoop {Y : Type*} [TopologicalSpace Y] {y₀ : Y} (a : BasedMap Circle Y 1 y₀) :
    Ω Y y₀ where
  toFun t := a.1 (Circle.exp (2 * Real.pi * (t : ℝ)))
  continuous_toFun := a.1.continuous.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))
  source' := by simp [a.2]
  target' := by simp [a.2]

/-- Definitional unfolding of `circleToLoop`. -/
theorem circleToLoop_def {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    (a : BasedMap Circle Y 1 y₀) :
    (circleToLoop a : I → Y) = fun t : I ↦ a.1 (Circle.exp (2 * Real.pi * (t : ℝ))) := by
  rw [circleToLoop]; rfl

@[simp, grind =]
theorem circleToLoop_apply {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    (a : BasedMap Circle Y 1 y₀) (t : I) :
    circleToLoop a t = a.1 (Circle.exp (2 * Real.pi * (t : ℝ))) := by
  rw [circleToLoop]; rfl

/-- Cylinder map `I × Bool → Circle` collapsing `false` to `1` and wrapping `I × {true}` clockwise
via `t ↦ Circle.exp (-2 * π * t)`. -/
def suspToCircleCyl : C(I × Bool, Circle) :=
  let coef : C(Bool, ℝ) := ⟨fun b ↦ if b then -2 * Real.pi else 0, continuous_of_discreteTopology⟩
  ⟨fun p ↦ Circle.exp (coef p.2 * (p.1 : ℝ)),
    Circle.exp.continuous.comp
      ((coef.continuous.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst))⟩

/-- Continuous bijection `ReducedSuspension Bool false → Circle` descended from
`suspToCircleCyl`. -/
def suspToCircleMap : C(ReducedSuspension Bool false, Circle) :=
  ReducedSuspension.lift (x₀ := false) suspToCircleCyl 1
    (fun b ↦ by simp [suspToCircleCyl])
    (fun b ↦ by
      cases b
      · simp [suspToCircleCyl]
      · simp [suspToCircleCyl, neg_mul])
    (fun t ↦ by simp [suspToCircleCyl])

private lemma suspToCircleMap_mk_false (t : I) :
    suspToCircleMap (ReducedSuspension.mk false (t, false)) = 1 := by
  simp [suspToCircleMap]

private lemma suspToCircleMap_mk_true (t : I) :
    suspToCircleMap (ReducedSuspension.mk false (t, true)) =
      Circle.exp (-2 * Real.pi * (t : ℝ)) := by
  simp [suspToCircleMap, suspToCircleCyl]

private lemma suspToCircleMap_basepoint :
    suspToCircleMap (ReducedSuspension.basepoint false) = 1 := by
  simp [suspToCircleMap]

private lemma suspToCircleMap_eq_one_iff (s : ReducedSuspension Bool false) :
    suspToCircleMap s = 1 ↔ s = ReducedSuspension.basepoint false := by
  induction s with
  | hmk p =>
    rcases p with ⟨t, b⟩
    rw [ReducedSuspension.mk_eq_basepoint_iff]
    cases b
    · simp [suspToCircleMap_basepoint]
    · simp only [suspToCircleMap_mk_true, reduceCtorEq, or_false]
      have hexp : Circle.exp (-2 * Real.pi * (t : ℝ)) = (TauCeti.unitToCircle t)⁻¹ := by
        rw [TauCeti.unitToCircle_apply, ← Circle.exp_neg]; ring_nf
      rw [hexp, inv_eq_one, TauCeti.unitToCircle_eq_one_iff]

private lemma suspToCircleMap_bijective : Bijective suspToCircleMap := by
  refine ⟨?_, ?_⟩
  · intro s₁ s₂ h
    by_cases h1 : suspToCircleMap s₁ = 1
    · have hs₁ := (suspToCircleMap_eq_one_iff s₁).mp h1
      have hs₂ := (suspToCircleMap_eq_one_iff s₂).mp (h.symm.trans h1)
      exact hs₁.trans hs₂.symm
    · induction s₁ with
      | hmk p₁ =>
        induction s₂ with
        | hmk p₂ =>
          rcases p₁ with ⟨t₁, b₁⟩
          rcases p₂ with ⟨t₂, b₂⟩
          have hne₁ : ¬(t₁ = 0 ∨ t₁ = 1 ∨ b₁ = false) := by
            rwa [← ReducedSuspension.mk_eq_basepoint_iff, ← suspToCircleMap_eq_one_iff]
          have hne₂ : ¬(t₂ = 0 ∨ t₂ = 1 ∨ b₂ = false) := by
            rw [← ReducedSuspension.mk_eq_basepoint_iff, ← suspToCircleMap_eq_one_iff, ← h]
            exact h1
          have hb₁ : b₁ = true := by
            cases b₁ with
            | false => exact (hne₁ (.inr (.inr rfl))).elim
            | true => rfl
          have hb₂ : b₂ = true := by
            cases b₂ with
            | false => exact (hne₂ (.inr (.inr rfl))).elim
            | true => rfl
          subst hb₁; subst hb₂
          rw [suspToCircleMap_mk_true, suspToCircleMap_mk_true] at h
          have hu : TauCeti.unitToCircle t₁ = TauCeti.unitToCircle t₂ := by
            apply inv_injective
            simpa [TauCeti.unitToCircle_apply, ← Circle.exp_neg, neg_mul] using h
          rcases TauCeti.eq_or_of_unitToCircle_eq hu with rfl | ⟨ht₁, _⟩ | ⟨ht₁, _⟩
          · rfl
          · exact (hne₁ (.inl ht₁)).elim
          · exact (hne₁ (.inr (.inl ht₁))).elim
  · intro z
    obtain ⟨t, ht⟩ := TauCeti.unitToCircle_surjective z⁻¹
    refine ⟨ReducedSuspension.mk false (t, true), ?_⟩
    rw [suspToCircleMap_mk_true]
    have hexp : Circle.exp (-2 * Real.pi * (t : ℝ)) = (TauCeti.unitToCircle t)⁻¹ := by
      rw [TauCeti.unitToCircle_apply, ← Circle.exp_neg]; ring_nf
    rw [hexp, ht, inv_inv]

/-- `ReducedSuspension Bool false` is compact as a quotient of `I × Bool`. -/
local instance instCompactSpaceReducedSuspensionBool :
    CompactSpace (ReducedSuspension Bool false) := by
  rw [← isCompact_univ_iff, ← (ReducedSuspension.mk_surjective false).range_eq]
  exact isCompact_range (ReducedSuspension.mk false).continuous

/-- Homeomorphism `ReducedSuspension Bool false ≃ₜ Circle` induced by `suspToCircleMap`. -/
def suspToCircleHomeomorph : ReducedSuspension Bool false ≃ₜ Circle :=
  let e : ReducedSuspension Bool false ≃ Circle :=
    Equiv.ofBijective suspToCircleMap (by exact suspToCircleMap_bijective)
  have he : Continuous e := by exact suspToCircleMap.continuous
  he.homeoOfEquivCompactToT2

/-- Pointed homeomorphism `Circle ≃ₜ ReducedSuspension Bool false` whose inverse sends
`ReducedSuspension.mk false (t, false)` to `1` and `ReducedSuspension.mk false (t, true)` to
`Circle.exp (-2 * π * t)`. -/
def circleHomeomorphReducedSuspension : Circle ≃ₜ ReducedSuspension Bool false :=
  suspToCircleHomeomorph.symm

/-- `circleHomeomorphReducedSuspension` preserves the basepoints `1` and `basepoint false`. -/
@[simp, grind =]
theorem circleHomeomorphReducedSuspension_one :
    circleHomeomorphReducedSuspension 1 = ReducedSuspension.basepoint false := by
  rw [circleHomeomorphReducedSuspension, Homeomorph.symm_apply_eq]
  exact suspToCircleMap_basepoint.symm

@[simp, grind =]
theorem circleHomeomorphReducedSuspension_symm_basepoint :
    circleHomeomorphReducedSuspension.symm (ReducedSuspension.basepoint false) = 1 := by
  rw [Homeomorph.symm_apply_eq, circleHomeomorphReducedSuspension_one]

@[grind =]
theorem circleHomeomorphReducedSuspension_symm_mk_false (t : I) :
    circleHomeomorphReducedSuspension.symm (ReducedSuspension.mk false (t, false)) = 1 := by
  rw [circleHomeomorphReducedSuspension, Homeomorph.symm_symm]
  exact suspToCircleMap_mk_false t

@[simp, grind =]
theorem circleHomeomorphReducedSuspension_symm_mk_true (t : I) :
    circleHomeomorphReducedSuspension.symm (ReducedSuspension.mk false (t, true)) =
      Circle.exp (-2 * Real.pi * (t : ℝ)) := by
  rw [circleHomeomorphReducedSuspension, Homeomorph.symm_symm]
  exact suspToCircleMap_mk_true t

/-- Canonical `AdmissibleCouple Circle 1 Y y₀` structure transported from
`ReducedSuspension Bool false` along `circleHomeomorphReducedSuspension`. -/
instance instAdmissibleCoupleCircle (Y : Type*) [TopologicalSpace Y] (y₀ : Y) :
    AdmissibleCouple Circle 1 Y y₀ :=
  AdmissibleCouple.ofPointedHomeomorphLeft
    circleHomeomorphReducedSuspension circleHomeomorphReducedSuspension_one

/-- Canonical group isomorphism `[Circle, Y]_* ≃* FundamentalGroup Y y₀` sending the pointed
homotopy class `[a]` to the fundamental-group element of `circleToLoop a`. -/
def circleFundamentalGroupMulEquiv (Y : Type*) [TopologicalSpace Y] (y₀ : Y) :
    PointedHomotopySet Circle 1 Y y₀ ≃* FundamentalGroup Y y₀ :=
  ((AdmissibleCouple.mulEquivOfPointedHomeomorphLeft (Y := Y) (y₀ := y₀)
      circleHomeomorphReducedSuspension circleHomeomorphReducedSuspension_one).symm.trans
    (PointedHomotopySet.suspensionLoopMulEquiv Bool false Y y₀)).trans
      (PointedHomotopySet.boolLoopMulEquivFundamentalGroup Y y₀)

/-- Definitional unfolding of `circleFundamentalGroupMulEquiv`. -/
theorem circleFundamentalGroupMulEquiv_def (Y : Type*) [TopologicalSpace Y] (y₀ : Y) :
    circleFundamentalGroupMulEquiv Y y₀ =
      ((AdmissibleCouple.mulEquivOfPointedHomeomorphLeft (Y := Y) (y₀ := y₀)
          circleHomeomorphReducedSuspension circleHomeomorphReducedSuspension_one).symm.trans
        (PointedHomotopySet.suspensionLoopMulEquiv Bool false Y y₀)).trans
          (PointedHomotopySet.boolLoopMulEquivFundamentalGroup Y y₀) := by
  rw [circleFundamentalGroupMulEquiv]

/-- Representative evaluation of `circleFundamentalGroupMulEquiv` on `PointedHomotopySet.mk a`. -/
@[simp, grind =]
theorem circleFundamentalGroupMulEquiv_mk {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    (a : BasedMap Circle Y 1 y₀) :
    circleFundamentalGroupMulEquiv Y y₀ (PointedHomotopySet.mk a) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleToLoop a)) := by
  let einv : BasedMap (ReducedSuspension Bool false) Circle (ReducedSuspension.basepoint false) 1 :=
    ⟨⟨circleHomeomorphReducedSuspension.symm, circleHomeomorphReducedSuspension.continuous_symm⟩,
      circleHomeomorphReducedSuspension_symm_basepoint⟩
  let Φ : BasedMap (ReducedSuspension Bool false) Y (ReducedSuspension.basepoint false) y₀ :=
    compBasedMap a einv
  have hsymm :
      (AdmissibleCouple.mulEquivOfPointedHomeomorphLeft (Y := Y) (y₀ := y₀)
        circleHomeomorphReducedSuspension circleHomeomorphReducedSuspension_one).symm
          (PointedHomotopySet.mk a) = PointedHomotopySet.mk Φ := by
    rw [MulEquiv.symm_apply_eq, AdmissibleCouple.mulEquivOfPointedHomeomorphLeft_apply,
      PointedHomotopySet.mapLeft_mk]
    congr 1; apply Subtype.ext; ext z
    simp [Φ, einv]
  rw [circleFundamentalGroupMulEquiv_def, MulEquiv.trans_apply, MulEquiv.trans_apply, hsymm,
    PointedHomotopySet.suspensionLoopMulEquiv_apply, ReducedSuspension.loopAdjunctionEquiv_mk,
    PointedHomotopySet.boolLoopMulEquivFundamentalGroup_mk]
  have hpath : ((ReducedSuspension.curry Φ).1 true).symm = circleToLoop a := by
    ext t
    rw [Path.symm_apply, Function.comp_apply, ReducedSuspension.curry_apply, circleToLoop_apply]
    simp only [Φ, einv, compBasedMap_apply, ContinuousMap.coe_mk,
      circleHomeomorphReducedSuspension_symm_mk_true, coe_symm_eq]
    congr 1
    have hangle : -2 * Real.pi * (1 - (t : ℝ)) = 2 * Real.pi * (t : ℝ) - 2 * Real.pi := by ring
    rw [hangle, Circle.exp_sub_two_pi]
  rw [hpath]

/-! ### 2. Tuple product `M : G^n → G` and coordinate projections `ω_K : G^n → G^K` -/

/-- Ordered product `(g_0, ..., g_{n - 1}) ↦ g_0 * ... * g_{n - 1}` on `n`-tuples in a monoid. -/
def tupleProd {G : Type*} [Monoid G] {n : ℕ} (z : Fin n → G) : G :=
  (List.ofFn z).prod

/-- Definitional unfolding of `tupleProd`. -/
theorem tupleProd_def {G : Type*} [Monoid G] {n : ℕ} (z : Fin n → G) :
    tupleProd z = (List.ofFn z).prod := by
  rw [tupleProd]

@[simp, grind =]
theorem tupleProd_zero {G : Type*} [Monoid G] (z : Fin 0 → G) :
    tupleProd z = 1 := by
  simp [tupleProd]

@[simp, grind =]
theorem tupleProd_succ {G : Type*} [Monoid G] {n : ℕ} (z : Fin (n + 1) → G) :
    tupleProd z = z 0 * tupleProd (fun i : Fin n ↦ z i.succ) := by
  simp [tupleProd, List.ofFn_succ]

/-- Monoid homomorphisms commute with `tupleProd`. -/
theorem map_tupleProd {G H : Type*} [Monoid G] [Monoid H] {F : Type*} [FunLike F G H]
    [MonoidHomClass F G H] (φ : F) {n : ℕ} (z : Fin n → G) :
    φ (tupleProd z) = tupleProd (fun k ↦ φ (z k)) := by
  induction n with
  | zero => simp
  | succ m ih => rw [tupleProd_succ, map_mul, ih, tupleProd_succ]

/-- Coordinate restriction `ω_K : (Fin n → G) → (K → G)` to a subset `K : Finset (Fin n)`. -/
def tupleProj {G : Type*} {n : ℕ} (K : Finset (Fin n)) (z : Fin n → G) : K → G :=
  fun k ↦ z k.1

/-- Definitional unfolding of `tupleProj`. -/
theorem tupleProj_def {G : Type*} {n : ℕ} (K : Finset (Fin n)) (z : Fin n → G) :
    tupleProj K z = fun k ↦ z k.1 := by
  ext k; rw [tupleProj]

@[simp, grind =]
theorem tupleProj_apply {G : Type*} {n : ℕ} (K : Finset (Fin n)) (z : Fin n → G) (k : K) :
    tupleProj K z k = z k.1 := by
  rw [tupleProj]

/-- Induced additive group homomorphism `⟨ω_K⟩ : ((Fin n → G) →₀ ℤ) →+ ((K → G) →₀ ℤ)` on formal
`ℤ`-linear combinations of tuples. -/
def tupleProjEnsemble {G : Type*} {n : ℕ} (K : Finset (Fin n)) :
    ((Fin n → G) →₀ ℤ) →+ ((K → G) →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (tupleProj K)

/-- Definitional unfolding of `tupleProjEnsemble`. -/
theorem tupleProjEnsemble_def {G : Type*} {n : ℕ} (K : Finset (Fin n))
    (Z : (Fin n → G) →₀ ℤ) :
    tupleProjEnsemble K Z = Finsupp.mapDomain (tupleProj K) Z := by
  rw [tupleProjEnsemble]; rfl

@[simp, grind =]
theorem tupleProjEnsemble_single {G : Type*} {n : ℕ} (K : Finset (Fin n))
    (z : Fin n → G) (c : ℤ) :
    tupleProjEnsemble K (Finsupp.single z c) = Finsupp.single (tupleProj K z) c := by
  simp [tupleProjEnsemble]

/-! ### 3. Fundamental-group tuple decomposition of coherent circle map ensembles -/

private lemma dist_circleExp_le (θ₁ θ₂ : ℝ) :
    dist (Circle.exp θ₁) (Circle.exp θ₂) ≤ |θ₁ - θ₂| := by
  let δ := θ₁ - θ₂
  have hexp : (Circle.exp θ₁ : ℂ) - (Circle.exp θ₂ : ℂ) =
      (Circle.exp θ₂ : ℂ) * ((Circle.exp δ : ℂ) - 1) := by
    have hsum : θ₁ = θ₂ + δ := by dsimp [δ]; ring
    rw [hsum, Circle.exp_add, Circle.coe_mul]
    ring
  have hd : dist (Circle.exp θ₁) (Circle.exp θ₂) = ‖(Circle.exp δ : ℂ) - 1‖ := by
    have hdist : dist (Circle.exp θ₁) (Circle.exp θ₂) =
        dist (Circle.exp θ₁ : ℂ) (Circle.exp θ₂ : ℂ) := rfl
    rw [hdist, dist_eq_norm, hexp, norm_mul, Circle.norm_coe, one_mul]
  rw [hd, ← sq_le_sq₀ (norm_nonneg _) (abs_nonneg δ), sq_abs, ← Complex.normSq_eq_norm_sq]
  have hnsq : Complex.normSq ((Circle.exp δ : ℂ) - 1) = 2 - 2 * Real.cos δ := by
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.sub_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
      mul_one, sub_zero, add_zero, Complex.one_re, Complex.add_im, Complex.sub_im,
      Complex.cos_ofReal_im, Complex.mul_im, zero_add, Complex.one_im]
    linear_combination Real.cos_sq_add_sin_sq δ
  rw [hnsq]
  linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]

private def basePath {Y : Type*} [TopologicalSpace Y] (y₀ y : Y) (hy : Joined y₀ y) :
    Path y₀ y := by
  classical
  exact if h : y = y₀ then (Path.refl y₀).cast rfl h else hy.somePath

private lemma basePath_eq_of_eq {Y : Type*} [TopologicalSpace Y] (y₀ y : Y) (hy : Joined y₀ y)
    (h : y = y₀) : basePath y₀ y hy = (Path.refl y₀).cast rfl h := by
  classical
  rw [basePath, dite_eq_left h]

private lemma basePath_self {Y : Type*} [TopologicalSpace Y] (y₀ : Y) (hy : Joined y₀ y₀) :
    basePath y₀ y₀ hy = Path.refl y₀ := by
  simpa using basePath_eq_of_eq y₀ y₀ hy rfl

private def pathPieceLoop {Y : Type*} [TopologicalSpace Y] (y₀ : Y) (f : I → Y) :
    FundamentalGroup Y y₀ := by
  classical
  exact if hf : Continuous f ∧ Joined y₀ (f 0) ∧ Joined y₀ (f 1) then
    let p : Path (f 0) (f 1) := ⟨⟨f, hf.1⟩, rfl, rfl⟩
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk
        (((basePath y₀ (f 0) hf.2.1).trans p).trans (basePath y₀ (f 1) hf.2.2).symm))
  else 1

private lemma pathPieceLoop_eq {Y : Type*} [TopologicalSpace Y] (y₀ : Y)
    (f : I → Y) (hf_cont : Continuous f) {y₁ y₂ : Y}
    (ha : f 0 = y₁) (hb : f 1 = y₂) (hy₁ : Joined y₀ y₁) (hy₂ : Joined y₀ y₂) :
    pathPieceLoop y₀ f =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk
          (((basePath y₀ y₁ hy₁).trans ⟨⟨f, hf_cont⟩, ha, hb⟩).trans
            (basePath y₀ y₂ hy₂).symm)) := by
  classical
  subst ha; subst hb
  have hf : Continuous f ∧ Joined y₀ (f 0) ∧ Joined y₀ (f 1) := ⟨hf_cont, hy₁, hy₂⟩
  rw [pathPieceLoop, dite_eq_left hf]

private def idSegPath (a b : ℝ) : Path a b where
  toFun s := a + (b - a) * (s : ℝ)
  continuous_toFun := continuous_const.add (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp

private def realSegPath {Y : Type*} [TopologicalSpace Y] (F : C(ℝ, Y)) (a b : ℝ) :
    Path (F a) (F b) :=
  (idSegPath a b).map F.continuous

private lemma realPath_homotopic (a c : ℝ) (p₁ p₂ : Path a c) :
    p₁.Homotopic p₂ :=
  ⟨{ toFun ts := (1 - (ts.1 : ℝ)) * p₁ ts.2 + (ts.1 : ℝ) * p₂ ts.2
     continuous_toFun := by fun_prop
     map_zero_left s := by simp
     map_one_left s := by simp
     prop' t s hs := by
       rcases hs with rfl | rfl
       · simp; ring
       · simp; ring }⟩

private lemma realSegPath_trans_homotopic {Y : Type*} [TopologicalSpace Y] (F : C(ℝ, Y))
    (a b c : ℝ) :
    ((realSegPath F a b).trans (realSegPath F b c)).Homotopic (realSegPath F a c) := by
  rw [realSegPath, realSegPath, realSegPath, ← Path.map_trans _ _ F.continuous]
  exact (realPath_homotopic a c _ _).map F

private lemma joined_of_realCurve {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    (F : C(ℝ, Y)) (hF0 : F 0 = y₀) (t : ℝ) : Joined y₀ (F t) :=
  ⟨(realSegPath F 0 t).cast hF0.symm rfl⟩

private lemma tupleProd_pathPieceLoop_eq {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    (F : C(ℝ, Y)) (hF0 : F 0 = y₀) (n m : ℕ) :
    tupleProd (fun k : Fin m ↦
        pathPieceLoop y₀ (fun s : I ↦ F ((((m - 1 - k.val : ℕ) : ℝ) + (s : ℝ)) / (n : ℝ)))) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk
          (((basePath y₀ (F 0) (joined_of_realCurve F hF0 0)).trans
              (realSegPath F 0 ((m : ℝ) / (n : ℝ)))).trans
            (basePath y₀ (F ((m : ℝ) / (n : ℝ)))
              (joined_of_realCurve F hF0 ((m : ℝ) / (n : ℝ)))).symm)) := by
  induction m with
  | zero =>
    rw [tupleProd_zero]
    generalize hz0 : (((0 : ℕ) : ℝ) / (n : ℝ)) = z0
    have hz0_eq : z0 = 0 := by rw [← hz0]; simp
    subst hz0_eq
    have hrefl : realSegPath F 0 0 = Path.refl (F 0) := by
      ext s; simp [realSegPath, idSegPath]
    rw [hrefl, FundamentalGroup.one_def]
    congr 1
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  | succ m ih =>
    rw [tupleProd_succ]
    have htail : (fun i : Fin m ↦
        pathPieceLoop y₀ (fun s : I ↦
          F ((((m + 1 - 1 - i.succ.val : ℕ) : ℝ) + (s : ℝ)) / (n : ℝ)))) =
        fun i : Fin m ↦
          pathPieceLoop y₀ (fun s : I ↦
            F ((((m - 1 - i.val : ℕ) : ℝ) + (s : ℝ)) / (n : ℝ))) := by
      ext i
      have hidx : m + 1 - 1 - i.succ.val = m - 1 - i.val := by
        rw [Fin.val_succ]; omega
      rw [hidx]
    rw [htail, ih]
    have h0idx : m + 1 - 1 - (0 : Fin (m + 1)).val = m := by simp
    rw [h0idx]
    let t_m : ℝ := (m : ℝ) / (n : ℝ)
    let t_succ : ℝ := ((m + 1 : ℕ) : ℝ) / (n : ℝ)
    let f_m : I → Y := fun s ↦ F (((m : ℝ) + (s : ℝ)) / (n : ℝ))
    have hf_cont : Continuous f_m :=
      F.continuous.comp ((continuous_const.add continuous_subtype_val).div_const _)
    have ha : f_m 0 = F t_m := by simp [f_m, t_m]
    have hb : f_m 1 = F t_succ := by simp [f_m, t_succ]
    rw [pathPieceLoop_eq y₀ f_m hf_cont ha hb
      (joined_of_realCurve F hF0 t_m) (joined_of_realCurve F hF0 t_succ)]
    have hp_eq : (⟨⟨f_m, hf_cont⟩, ha, hb⟩ : Path (F t_m) (F t_succ)) =
        realSegPath F t_m t_succ := by
      ext s
      simp only [Path.coe_mk_mk, f_m, realSegPath, Path.map_coe, Function.comp_apply, idSegPath,
        t_m, t_succ, Nat.cast_add, Nat.cast_one]
      congr 1; ring
    rw [hp_eq, FundamentalGroup.mul_def]
    congr 1
    let q₀ := Path.Homotopic.Quotient.mk (basePath y₀ (F 0) (joined_of_realCurve F hF0 0))
    let q_m := Path.Homotopic.Quotient.mk (basePath y₀ (F t_m) (joined_of_realCurve F hF0 t_m))
    let q_s := Path.Homotopic.Quotient.mk
      (basePath y₀ (F t_succ) (joined_of_realCurve F hF0 t_succ))
    let p₁ := Path.Homotopic.Quotient.mk (realSegPath F 0 t_m)
    let p₂ := Path.Homotopic.Quotient.mk (realSegPath F t_m t_succ)
    change (((q₀.trans p₁).trans q_m.symm).trans ((q_m.trans p₂).trans q_s.symm)) =
      (q₀.trans (Path.Homotopic.Quotient.mk (realSegPath F 0 t_succ))).trans q_s.symm
    have hp12 : p₁.trans p₂ = Path.Homotopic.Quotient.mk (realSegPath F 0 t_succ) := by
      rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
      exact realSegPath_trans_homotopic F 0 t_m t_succ
    rw [Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc q_m.symm (q_m.trans p₂) q_s.symm,
      ← Path.Homotopic.Quotient.trans_assoc q_m.symm q_m p₂,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (q₀.trans p₁) p₂ q_s.symm,
      Path.Homotopic.Quotient.trans_assoc q₀ p₁ p₂, hp12]

private lemma tupleProd_circleArcPieces_eq {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    (w : BasedMap Circle Y 1 y₀) {n : ℕ} (hn : 1 ≤ n) :
    tupleProd (fun k : Fin n ↦
        pathPieceLoop y₀ (fun s : I ↦
          w.1 (Circle.exp (2 * Real.pi * ((((n - 1 - k.val : ℕ) : ℝ) + (s : ℝ)) / (n : ℝ)))))) =
      circleFundamentalGroupMulEquiv Y y₀ (PointedHomotopySet.mk w) := by
  let F : C(ℝ, Y) :=
    w.1.comp (Circle.exp.comp ⟨fun t : ℝ ↦ 2 * Real.pi * t, continuous_const.mul continuous_id⟩)
  have hF0 : F 0 = y₀ := by simp [F, w.2]
  have hF1 : F 1 = y₀ := by simp [F, w.2]
  have hdiv : (n : ℝ) / (n : ℝ) = 1 := div_self (Nat.cast_ne_zero.mpr (by omega))
  have hprod := tupleProd_pathPieceLoop_eq F hF0 n n
  change tupleProd (fun k : Fin n ↦
      pathPieceLoop y₀ (fun s : I ↦ F ((((n - 1 - k.val : ℕ) : ℝ) + (s : ℝ)) / (n : ℝ)))) = _
  rw [hprod, circleFundamentalGroupMulEquiv_mk]
  congr 1
  have hy₀ : Joined y₀ y₀ := ⟨Path.refl y₀⟩
  have hcast :
      Path.Homotopic.Quotient.mk
          (((basePath y₀ (F 0) (joined_of_realCurve F hF0 0)).trans
              (realSegPath F 0 ((n : ℝ) / (n : ℝ)))).trans
            (basePath y₀ (F ((n : ℝ) / (n : ℝ)))
              (joined_of_realCurve F hF0 ((n : ℝ) / (n : ℝ)))).symm) =
        Path.Homotopic.Quotient.mk
          (((basePath y₀ y₀ hy₀).trans (circleToLoop w)).trans (basePath y₀ y₀ hy₀).symm) := by
    apply eq_of_heq
    refine Path.Homotopic.hpath_hext fun t ↦ ?_
    have h0 := basePath_eq_of_eq y₀ (F 0) (joined_of_realCurve F hF0 0) hF0
    have h1 := basePath_eq_of_eq y₀ (F ((n : ℝ) / (n : ℝ)))
      (joined_of_realCurve F hF0 ((n : ℝ) / (n : ℝ))) (by rw [hdiv, hF1])
    rw [h0, h1, basePath_self]
    simp only [Path.trans_apply]
    split_ifs with ht₁ ht₂
    · simp
    · simp [realSegPath, idSegPath, hdiv, F, circleToLoop]
    · simp
  have hrefl_symm : (Path.refl y₀).symm = Path.refl y₀ := by ext; rfl
  rw [hcast, basePath_self, hrefl_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]

/-- Indexed-sum form of the coherent circle-ensemble decomposition into fundamental-group tuples:
if `Y` is a Hausdorff CW complex and `∑ i : ι, u i • singleMap (a i)` is `r`-coherent to zero,
then for some `n ≥ 1` there exist tuples `z : ι → Fin n → FundamentalGroup Y y₀` factoring each
pointed homotopy class `[a i] = tupleProd (z i)` and satisfying
`tupleProjEnsemble K (∑ i, u i • single (z i) 1) = 0` whenever `K.card ≤ r`. -/
theorem exists_fundamentalGroupTuple_of_isCoherentZero_sum
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)]
    (y₀ : Y) {ι : Type*} [_root_.Finite ι] (u : ι → ℤ) (a : ι → BasedMap Circle Y 1 y₀) {r : ℕ}
    (hA : IsCoherentZero r (let _ := Fintype.ofFinite ι; ∑ i : ι, u i • singleMap (a i))) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (z : ι → Fin n → FundamentalGroup Y y₀),
      (∀ i : ι, circleFundamentalGroupMulEquiv Y y₀ (PointedHomotopySet.mk (a i)) =
        tupleProd (z i)) ∧
      (∀ K : Finset (Fin n), K.card ≤ r →
        tupleProjEnsemble K
          (let _ := Fintype.ofFinite ι; ∑ i : ι, u i • Finsupp.single (z i) 1) = 0) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨ρ, hρ, a', hhom, hvanish⟩ :=
    exists_openBall_coherent_perturbation (1 : Circle) y₀ u a hA
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / ρ)
  let n : ℕ := max N 1
  have hn : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hmesh : 2 * Real.pi / (n : ℝ) < ρ := by
    have hNn : 2 * Real.pi / ρ < (n : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
    rwa [div_lt_iff₀ hn_pos, mul_comm ρ, ← div_lt_iff₀ hρ]
  let z : ι → Fin n → FundamentalGroup Y y₀ := fun i k ↦
    pathPieceLoop y₀ (fun s : I ↦
      (a' i).1 (Circle.exp (2 * Real.pi * ((((n - 1 - k.val : ℕ) : ℝ) + (s : ℝ)) / (n : ℝ)))))
  let c : Fin n → Circle := fun k ↦
    Circle.exp (2 * Real.pi * ((((n - 1 - k.val : ℕ) : ℝ) + 2⁻¹) / (n : ℝ)))
  have harc_ball (k : Fin n) (s : I) :
      Circle.exp (2 * Real.pi * ((((n - 1 - k.val : ℕ) : ℝ) + (s : ℝ)) / (n : ℝ))) ∈
        Metric.ball (c k) ρ := by
    rw [Metric.mem_ball]
    have hd := dist_circleExp_le
      (2 * Real.pi * ((((n - 1 - k.val : ℕ) : ℝ) + (s : ℝ)) / (n : ℝ)))
      (2 * Real.pi * ((((n - 1 - k.val : ℕ) : ℝ) + 2⁻¹) / (n : ℝ)))
    have hdiff :
        2 * Real.pi * ((((n - 1 - k.val : ℕ) : ℝ) + (s : ℝ)) / (n : ℝ)) -
          2 * Real.pi * ((((n - 1 - k.val : ℕ) : ℝ) + 2⁻¹) / (n : ℝ)) =
        (2 * Real.pi / (n : ℝ)) * ((s : ℝ) - 2⁻¹) := by ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos Real.two_pi_pos hn_pos)] at hd
    have hs_abs : |(s : ℝ) - 2⁻¹| ≤ 2⁻¹ :=
      abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    have hmul : (2 * Real.pi / (n : ℝ)) * |(s : ℝ) - 2⁻¹| ≤ 2 * Real.pi / (n : ℝ) := by
      calc (2 * Real.pi / (n : ℝ)) * |(s : ℝ) - 2⁻¹|
          ≤ (2 * Real.pi / (n : ℝ)) * 2⁻¹ :=
            mul_le_mul_of_nonneg_left hs_abs (div_pos Real.two_pi_pos hn_pos).le
        _ ≤ 2 * Real.pi / (n : ℝ) := by
            linarith [div_pos Real.two_pi_pos hn_pos]
    exact (hd.trans hmul).trans_lt hmesh
  refine ⟨n, hn, z, fun i ↦ ?_, fun K hK ↦ ?_⟩
  · have hmk_eq : PointedHomotopySet.mk (a i) = PointedHomotopySet.mk (a' i) :=
      PointedHomotopySet.mk_eq_mk_iff.mpr (hhom i)
    rw [hmk_eq, ← tupleProd_circleArcPieces_eq (a' i) hn]
  · let S : Set Circle := ((K.image c : Finset Circle) : Set Circle)
    have hS_fin : S.Finite := (K.image c).finite_toSet
    have hS_card : S.ncard ≤ r := by
      rw [Set.ncard_coe_finset]
      exact Finset.card_image_le.trans hK
    let G : Set Circle := {1} ∪ ⋃ x ∈ S, Metric.ball x ρ
    have hx₀G : (1 : Circle) ∈ G := Set.mem_union_left _ (Set.mem_singleton 1)
    have hAG : restrictEnsemble hx₀G (∑ i : ι, u i • singleMap (a' i)) = 0 :=
      hvanish S hS_fin hS_card
    let f₁ : ι → BasedMap G Y ⟨1, hx₀G⟩ y₀ := fun i ↦ restrictBasedMap hx₀G (a' i)
    let f₂ : ι → (K → FundamentalGroup Y y₀) := fun i ↦ tupleProj K (z i)
    have hfactor (i j : ι) (hf₁ : f₁ i = f₁ j) : f₂ i = f₂ j := by
      funext k
      change z i k.1 = z j k.1
      dsimp only [z]
      congr 1
      funext s
      refine restrictBasedMap_eq_iff.mp hf₁ _ (Or.inr (Set.mem_iUnion₂.mpr ⟨c k.1, ?_, ?_⟩))
      · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem c k.2)
      · exact harc_ball k.1 s
    let g : BasedMap G Y ⟨1, hx₀G⟩ y₀ → (K → FundamentalGroup Y y₀) := fun m ↦
      dite (∃ i : ι, f₁ i = m) (fun hm ↦ f₂ (Classical.choose hm))
        (fun _ ↦ fun _ ↦ 1)
    have hg_comp (i : ι) : g (f₁ i) = f₂ i := by
      have hex : ∃ j : ι, f₁ j = f₁ i := ⟨i, rfl⟩
      change dite (∃ j : ι, f₁ j = f₁ i) (fun hm ↦ f₂ (Classical.choose hm))
        (fun _ ↦ fun _ ↦ 1) = f₂ i
      rw [dite_eq_left hex]
      exact hfactor (Classical.choose hex) i (Classical.choose_spec hex)
    have hpush := congrArg (Finsupp.mapDomain.addMonoidHom g) hAG
    rw [map_zero, map_sum, map_sum] at hpush
    rw [map_sum]
    refine Eq.trans ?_ hpush
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, map_zsmul, map_zsmul, tupleProjEnsemble_single, restrictEnsemble_singleMap,
      singleMap_def, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
    congr 2
    exact (hg_comp i).symm

/-- Direct ensemble form of the fundamental-group tuple decomposition: for any Hausdorff CW complex
`Y` and `A : Ensemble Circle Y 1 y₀` with `IsCoherentZero r A`, there exist `n ≥ 1` and tuples
`z : A.support → Fin n → FundamentalGroup Y y₀` factoring `[a] = tupleProd (z a)` for every
`a ∈ A.support` and satisfying `tupleProjEnsemble K (∑ a : A.support, A a • single (z a) 1) = 0`
whenever `K.card ≤ r`. -/
theorem exists_fundamentalGroupTuple_of_isCoherentZero
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)]
    (y₀ : Y) {r : ℕ} (A : Ensemble Circle Y 1 y₀) (hA : IsCoherentZero r A) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (z : A.support → Fin n → FundamentalGroup Y y₀),
      (∀ a : A.support, circleFundamentalGroupMulEquiv Y y₀ (PointedHomotopySet.mk a.1) =
        tupleProd (z a)) ∧
      (∀ K : Finset (Fin n), K.card ≤ r →
        tupleProjEnsemble K (∑ a : A.support, A a.1 • Finsupp.single (z a) 1) = 0) := by
  have hsum_eq : (∑ a : A.support, A a.1 • singleMap a.1) = A := by
    rw [Finset.sum_coe_sort A.support (fun b ↦ A b • singleMap b)]
    conv_rhs => rw [← A.sum_single]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [singleMap_def, Finsupp.smul_single_one]
  have hfin_eq : Fintype.ofFinite A.support = (inferInstance : Fintype A.support) :=
    Subsingleton.elim _ _
  have hA' : IsCoherentZero r
      (let _ := Fintype.ofFinite A.support; ∑ a : A.support, A a.1 • singleMap a.1) := by
    change IsCoherentZero r (@Finset.sum A.support _ _ (@Finset.univ A.support
      (Fintype.ofFinite A.support)) fun a ↦ A a.1 • singleMap a.1)
    rw [hfin_eq, hsum_eq]
    exact hA
  obtain ⟨n, hn, z, hz_prod, hz_proj⟩ :=
    exists_fundamentalGroupTuple_of_isCoherentZero_sum y₀ (fun a : A.support ↦ A a.1)
      (fun a : A.support ↦ a.1) hA'
  refine ⟨n, hn, z, hz_prod, fun K hK ↦ ?_⟩
  have hproj := hz_proj K hK
  change tupleProjEnsemble K (@Finset.sum A.support _ _ (@Finset.univ A.support
    (Fintype.ofFinite A.support)) fun a ↦ A a.1 • Finsupp.single (z a) 1) = 0 at hproj
  rwa [hfin_eq] at hproj

end Papers.arxiv_2406_02526
