module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Némethi, Willem Veys, "Filtrations
   associated with singularities", arXiv:2405.10898, https://arxiv.org/abs/2405.10898. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10898.PoincareSeries
public import TauCeti.AlgebraicGeometry.Scheme.Regular.LocalRing

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Regular

/-!
# Concrete Scheme-Theoretic Instantiation on $\mathbb{A}^2_{\mathbb{Q}}$

This module constructs `Papers.«arxiv-2405.10898».affinePlaneTower`, a concrete scheme-theoretic
`EmbeddedResolutionTower` modeling iterated point blowups of
$X = \mathbb{A}^2_{\mathbb{Q}} = \mathrm{Spec}(\mathbb{Q}[x, y])$ at the origin $o = (0, 0)$
along the smooth curve germ $S = \{y = 0\}$, establishing joint non-vacuity of all hypotheses of
Sections 2 and 3 of Némethi and Veys (`arXiv:2405.10898`).

## Main declarations

* `Papers.«arxiv-2405.10898».Poly2Q`, `Papers.«arxiv-2405.10898».affinePlaneSpec`,
  `Papers.«arxiv-2405.10898».affineOriginPt`, `Papers.«arxiv-2405.10898».affineExcCodimOne`:
  coordinate ring $\mathbb{Q}[x, y]$, affine plane $\mathbb{A}^2_{\mathbb{Q}}$, origin $o$, and
  exceptional divisor $\{x = 0\}$.
* `Papers.«arxiv-2405.10898».blowupPolyMap`, `Papers.«arxiv-2405.10898».stepPolyMap`:
  algebraic pullback maps $(x, y) \mapsto (x, x^{m+1} y)$ and $(x, y) \mapsto (x, x y)$ on the
  iterated blowup chart.
* `Papers.«arxiv-2405.10898».affinePlaneTower`: full `EmbeddedResolutionTower` instance on
  $\mathbb{A}^2_{\mathbb{Q}}$ under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_10898

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

/-- Coordinate ring $\mathbb{Q}[x, y]$ of the affine plane $\mathbb{A}^2_{\mathbb{Q}}$ as an
object of `CommRingCat.{0}`. -/
noncomputable abbrev Poly2Q : CommRingCat.{0} := CommRingCat.of (MvPolynomial (Fin 2) ℚ)

instance instIsRegularRingPoly2Q : IsRegularRing Poly2Q :=
  show IsRegularRing (MvPolynomial (Fin 2) ℚ) from inferInstance

/-- First coordinate variable $x \in \mathbb{Q}[x, y]$. -/
noncomputable def planeVarX : Poly2Q := MvPolynomial.X 0

/-- Second coordinate variable $y \in \mathbb{Q}[x, y]$. -/
noncomputable def planeVarY : Poly2Q := MvPolynomial.X 1

/-- Origin evaluation $\mathbb{Q}[x, y] \to+* \mathbb{Q}$, $(x, y) \mapsto (0, 0)$. -/
noncomputable def evalOrigin : Poly2Q →+* ℚ :=
  (MvPolynomial.aeval (fun _ : Fin 2 ↦ (0 : ℚ))).toRingHom

theorem evalOrigin_planeVarX : evalOrigin planeVarX = 0 := by simp [evalOrigin, planeVarX]
theorem evalOrigin_planeVarY : evalOrigin planeVarY = 0 := by simp [evalOrigin, planeVarY]

/-- Maximal ideal $\mathfrak{m}_{(0, 0)} = \ker(\mathrm{ev}_{(0, 0)}) \subset \mathbb{Q}[x, y]$. -/
noncomputable def originMaximalIdeal : Ideal Poly2Q :=
  RingHom.ker evalOrigin

instance instIsMaximalOrigin : originMaximalIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective evalOrigin fun q ↦ ⟨MvPolynomial.C q, by simp [evalOrigin]⟩

instance instIsPrimeOrigin : originMaximalIdeal.IsPrime :=
  instIsMaximalOrigin.isPrime

theorem planeVarX_mem_originMaximalIdeal : planeVarX ∈ originMaximalIdeal := evalOrigin_planeVarX

theorem planeVarY_mem_originMaximalIdeal : planeVarY ∈ originMaximalIdeal := evalOrigin_planeVarY

theorem sub_evalOrigin_mem_span (p : Poly2Q) :
    p - MvPolynomial.C (evalOrigin p) ∈ Ideal.span {planeVarX, planeVarY} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [evalOrigin]
  | add p q ihp ihq =>
    have hsplit : (p + q) - MvPolynomial.C (evalOrigin (p + q)) =
        (p - MvPolynomial.C (evalOrigin p)) + (q - MvPolynomial.C (evalOrigin q)) := by
      simp only [map_add]; ring
    rw [hsplit]
    exact Ideal.add_mem _ ihp ihq
  | mul_X p i _ =>
    fin_cases i
    · dsimp only
      have h0 : evalOrigin (p * MvPolynomial.X (0 : Fin 2)) = 0 := by
        rw [map_mul]
        change evalOrigin p * evalOrigin planeVarX = 0
        rw [evalOrigin_planeVarX, mul_zero]
      change p * MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (evalOrigin (p * MvPolynomial.X 0)) ∈
        Ideal.span {planeVarX, planeVarY}
      rw [h0, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span (by simp [planeVarX]))
    · dsimp only
      have h1 : evalOrigin (p * MvPolynomial.X (1 : Fin 2)) = 0 := by
        rw [map_mul]
        change evalOrigin p * evalOrigin planeVarY = 0
        rw [evalOrigin_planeVarY, mul_zero]
      change p * MvPolynomial.X (1 : Fin 2) - MvPolynomial.C (evalOrigin (p * MvPolynomial.X 1)) ∈
        Ideal.span {planeVarX, planeVarY}
      rw [h1, map_zero, sub_zero]
      exact Ideal.mul_mem_left _ p (Ideal.subset_span (by simp [planeVarY]))

theorem originMaximalIdeal_eq_span :
    originMaximalIdeal = Ideal.span {planeVarX, planeVarY} := by
  apply le_antisymm
  · intro p hp
    have hsub := sub_evalOrigin_mem_span p
    have hp0 : evalOrigin p = 0 := hp
    rw [hp0, map_zero, sub_zero] at hsub
    exact hsub
  · rw [Ideal.span_le]
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact planeVarX_mem_originMaximalIdeal
    · exact planeVarY_mem_originMaximalIdeal

/-- Prime ideal $(x) \subset \mathbb{Q}[x, y]$ of the exceptional divisor. -/
noncomputable def excIdeal : Ideal Poly2Q :=
  Ideal.span {planeVarX}

/-- Evaluation modulo $x$, sending $x \mapsto 0$ and $y \mapsto X \in \mathbb{Q}[X]$. -/
noncomputable def evalModVarX : Poly2Q →+* Polynomial ℚ :=
  (MvPolynomial.aeval
    (fun i : Fin 2 ↦ if i = 0 then (0 : Polynomial ℚ) else Polynomial.X)).toRingHom

theorem sub_lift_evalModVarX_mem_excIdeal (q : Poly2Q) :
    q - Polynomial.eval₂ MvPolynomial.C planeVarY (evalModVarX q) ∈ excIdeal := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [evalModVarX]
  | add q₁ q₂ ih₁ ih₂ =>
    have hsplit : (q₁ + q₂) - Polynomial.eval₂ MvPolynomial.C planeVarY (evalModVarX (q₁ + q₂)) =
        (q₁ - Polynomial.eval₂ MvPolynomial.C planeVarY (evalModVarX q₁)) +
          (q₂ - Polynomial.eval₂ MvPolynomial.C planeVarY (evalModVarX q₂)) := by
      simp only [map_add, Polynomial.eval₂_add]; ring
    rw [hsplit]
    exact Ideal.add_mem _ ih₁ ih₂
  | mul_X q i ih =>
    fin_cases i
    · dsimp only
      have h0 : evalModVarX (q * MvPolynomial.X ⟨0, by decide⟩) = 0 := by
        simp [evalModVarX]
      rw [h0, Polynomial.eval₂_zero, sub_zero]
      exact Ideal.mul_mem_left _ q (Ideal.subset_span (by simp [planeVarX]))
    · dsimp only
      have h1 : evalModVarX (q * MvPolynomial.X ⟨1, by decide⟩) =
          evalModVarX q * Polynomial.X := by
        simp [evalModVarX]
      rw [h1, Polynomial.eval₂_mul, Polynomial.eval₂_X]
      change q * planeVarY -
        Polynomial.eval₂ MvPolynomial.C planeVarY (evalModVarX q) * planeVarY ∈ excIdeal
      rw [← sub_mul]
      exact Ideal.mul_mem_right planeVarY _ ih

theorem ker_evalModVarX : RingHom.ker evalModVarX = excIdeal := by
  apply le_antisymm
  · intro p hp
    have hmem := sub_lift_evalModVarX_mem_excIdeal p
    have hp0 : evalModVarX p = 0 := hp
    rw [hp0, Polynomial.eval₂_zero, sub_zero] at hmem
    exact hmem
  · rw [excIdeal, Ideal.span_le]
    intro p hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    simp [evalModVarX, planeVarX, RingHom.mem_ker]

theorem evalModVarX_surjective : Function.Surjective evalModVarX := by
  intro f
  refine ⟨Polynomial.eval₂ MvPolynomial.C planeVarY f, ?_⟩
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg => simp [map_add, ihf, ihg]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow]
    simp [evalModVarX, planeVarY]

instance instIsPrimeExc : excIdeal.IsPrime := by
  rw [← ker_evalModVarX, ← Ideal.Quotient.isDomain_iff_prime]
  exact (RingHom.quotientKerEquivOfSurjective evalModVarX_surjective).injective.isDomain

theorem planeVarX_ne_zero : planeVarX ≠ 0 := MvPolynomial.X_ne_zero 0
theorem planeVarY_ne_zero : planeVarY ≠ 0 := MvPolynomial.X_ne_zero 1

theorem not_isUnit_planeVarX : ¬ IsUnit planeVarX := by
  intro hu
  have h0 := hu.map evalOrigin
  rw [evalOrigin_planeVarX] at h0
  exact not_isUnit_zero h0

theorem not_isUnit_planeVarY : ¬ IsUnit planeVarY := by
  intro hu
  have h0 := hu.map evalOrigin
  rw [evalOrigin_planeVarY] at h0
  exact not_isUnit_zero h0

theorem excIdeal_lt_originMaximalIdeal : excIdeal < originMaximalIdeal := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [excIdeal, Ideal.span_le]
    intro p hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    exact planeVarX_mem_originMaximalIdeal
  · intro heq
    have hy : planeVarY ∈ excIdeal := heq ▸ planeVarY_mem_originMaximalIdeal
    rw [← ker_evalModVarX, RingHom.mem_ker] at hy
    simp [evalModVarX, planeVarY] at hy

theorem coeff_originMaximalIdeal_sq_eq_zero {p : Poly2Q} (hp : p ∈ originMaximalIdeal ^ 2) :
    p.coeff (Finsupp.single 0 1) = 0 ∧ p.coeff (Finsupp.single 1 1) = 0 := by
  rw [originMaximalIdeal_eq_span, sq] at hp
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro a ha b hb
    rw [Ideal.mem_span_pair] at ha hb
    obtain ⟨a₁, a₂, rfl⟩ := ha
    obtain ⟨b₁, b₂, rfl⟩ := hb
    have expand : (a₁ * planeVarX + a₂ * planeVarY) * (b₁ * planeVarX + b₂ * planeVarY) =
        (a₁ * b₁) * (planeVarX * planeVarX) + (a₁ * b₂ + a₂ * b₁) * (planeVarX * planeVarY) +
          (a₂ * b₂) * (planeVarY * planeVarY) := by ring
    rw [expand]
    constructor
    · simp only [planeVarX, planeVarY]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      simp [MvPolynomial.coeff_mul_X']
    · simp only [planeVarX, planeVarY]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      simp [MvPolynomial.coeff_mul_X']
  · intro x y ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
    simp [hx0, hx1, hy0, hy1]

theorem coeff_zero_eq_evalOrigin (s : Poly2Q) :
    s.coeff 0 = evalOrigin s := by
  induction s using MvPolynomial.induction_on with
  | C a => simp [evalOrigin]
  | add s₁ s₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X s i _ =>
    fin_cases i
    · dsimp only
      simp [evalOrigin, MvPolynomial.coeff_mul_X']
    · dsimp only
      simp [evalOrigin, MvPolynomial.coeff_mul_X']

/-- The affine plane $\mathbb{A}^2_{\mathbb{Q}} = \mathrm{Spec}(\mathbb{Q}[x, y])$. -/
noncomputable abbrev affinePlaneSpec : Scheme.{0} :=
  Spec Poly2Q

/-- Origin prime point in `PrimeSpectrum Poly2Q`. -/
noncomputable def originPtPrime : PrimeSpectrum Poly2Q :=
  ⟨originMaximalIdeal, instIsPrimeOrigin⟩

/-- Exceptional prime point in `PrimeSpectrum Poly2Q`. -/
noncomputable def excPtPrime : PrimeSpectrum Poly2Q :=
  ⟨excIdeal, instIsPrimeExc⟩

/-- The origin $o = (0, 0) \in \mathbb{A}^2_{\mathbb{Q}}$. -/
noncomputable def affineOriginPt : affinePlaneSpec :=
  originPtPrime

/-- The generic point of the exceptional axis $\{x = 0\} \subset \mathbb{A}^2_{\mathbb{Q}}$. -/
noncomputable def affineExcPt : affinePlaneSpec :=
  excPtPrime

private lemma orderIso_dual_coheight_eq_height {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o βᵒᵈ) (a : α) :
    Order.coheight (OrderDual.ofDual (e a)) = Order.height a := by
  apply le_antisymm
  · refine Order.coheight_le fun p hp ↦ ?_
    let q' : LTSeries α :=
      { length := p.length
        toFun := fun i ↦ e.symm (OrderDual.toDual (p i.rev))
        step := fun i ↦ by
          change e.symm (OrderDual.toDual (p i.castSucc.rev)) <
            e.symm (OrderDual.toDual (p i.succ.rev))
          have hstep := p.step i.rev
          rw [Fin.rev_castSucc, Fin.rev_succ]
          exact e.symm.lt_iff_lt.mpr (OrderDual.toDual_lt_toDual.mpr hstep) }
    have hlast : RelSeries.last q' = a := by
      change e.symm (OrderDual.toDual (p (Fin.last p.length).rev)) = a
      have hp0 : p (Fin.last p.length).rev = OrderDual.ofDual (e a) := by
        rw [Fin.rev_last]
        exact hp
      rw [hp0, OrderDual.toDual_ofDual, e.symm_apply_apply]
    exact Order.length_le_height hlast.le
  · refine Order.height_le fun p hp ↦ ?_
    let q : LTSeries β :=
      { length := p.length
        toFun := fun i ↦ OrderDual.ofDual (e (p i.rev))
        step := fun i ↦ by
          change OrderDual.ofDual (e (p i.castSucc.rev)) <
            OrderDual.ofDual (e (p i.succ.rev))
          have hstep := p.step i.rev
          rw [Fin.rev_castSucc, Fin.rev_succ]
          exact OrderDual.ofDual_lt_ofDual.mpr (e.lt_iff_lt.mpr hstep) }
    have hhead : q.head = OrderDual.ofDual (e a) := by
      change OrderDual.ofDual (e (p (0 : Fin (p.length + 1)).rev)) = OrderDual.ofDual (e a)
      rw [Fin.rev_zero, show p (Fin.last p.length) = p.last from rfl, hp]
    exact Order.length_le_coheight hhead.ge

private lemma orderIso_height_eq {α β : Type*} [Preorder α] [Preorder β]
    (e : α ≃o β) (a : α) :
    Order.height (e a) = Order.height a := by
  apply le_antisymm
  · refine Order.height_le fun p hp ↦ ?_
    let q : LTSeries α :=
      { length := p.length
        toFun := fun i ↦ e.symm (p i)
        step := fun i ↦ e.symm.lt_iff_lt.mpr (p.step i) }
    have hlast : q.last = a := by
      change e.symm (p (Fin.last p.length)) = a
      rw [show p (Fin.last p.length) = p.last from rfl, hp, e.symm_apply_apply]
    exact Order.length_le_height hlast.le
  · refine Order.height_le fun p hp ↦ ?_
    let q : LTSeries β :=
      { length := p.length
        toFun := fun i ↦ e (p i)
        step := fun i ↦ e.lt_iff_lt.mpr (p.step i) }
    have hlast : q.last = e a := by
      change e (p (Fin.last p.length)) = e a
      rw [show p (Fin.last p.length) = p.last from rfl, hp]
    exact Order.length_le_height hlast.le

/-- The exceptional axis $\{x = 0\}$ as a `CodimensionOnePoint` of $\mathbb{A}^2_{\mathbb{Q}}$. -/
noncomputable def affineExcCodimOne : CodimensionOnePoint affinePlaneSpec :=
  ⟨affineExcPt, by
    have heq := orderIso_dual_coheight_eq_height
      (primeSpectrumOrderIsoSpec Poly2Q) excPtPrime
    change Order.coheight (OrderDual.ofDual
      ((primeSpectrumOrderIsoSpec Poly2Q) excPtPrime)) = 1
    rw [heq, ← PrimeSpectrum.height_eq_orderHeight]
    exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero planeVarX_ne_zero) not_isUnit_planeVarX⟩

/-- Stalk isomorphism
$\mathcal{O}_{\mathbb{A}^2_{\mathbb{Q}}, o} \simeq+* \mathbb{Q}[x, y]_{\mathfrak{m}_o}$. -/
noncomputable def originStalkEquiv :
    (affinePlaneSpec.presheaf.stalk affineOriginPt) ≃+*
      Localization.AtPrime originMaximalIdeal :=
  (Spec.stalkIso Poly2Q originPtPrime).commRingCatIsoToRingEquiv

/-- Canonical map $\mathbb{Q}[x, y] \to+* \mathcal{O}_{\mathbb{A}^2_{\mathbb{Q}}, o}$. -/
noncomputable def toOriginStalk : Poly2Q →+* affinePlaneSpec.presheaf.stalk affineOriginPt :=
  originStalkEquiv.symm.toRingHom.comp
    (algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal))

/-- Polynomial blowup pullback map $(x, y) \mapsto (x, x^{m+1} y)$. -/
noncomputable def blowupPolyMap (m : ℕ) : Poly2Q →+* Poly2Q :=
  (MvPolynomial.aeval
    (fun i : Fin 2 ↦ if i = 0 then planeVarX else planeVarX ^ (m + 1) * planeVarY)).toRingHom

/-- Single blowup step map $(x, y) \mapsto (x, x y)$. -/
noncomputable def stepPolyMap : Poly2Q →+* Poly2Q :=
  (MvPolynomial.aeval
    (fun i : Fin 2 ↦ if i = 0 then planeVarX else planeVarX * planeVarY)).toRingHom

theorem evalOrigin_comp_blowupPolyMap (m : ℕ) :
    evalOrigin.comp (blowupPolyMap m) = evalOrigin := by
  refine MvPolynomial.ringHom_ext (fun q ↦ by simp [evalOrigin, blowupPolyMap]) fun i ↦ ?_
  fin_cases i <;>
    simp [evalOrigin, blowupPolyMap, planeVarX, planeVarY]

theorem evalOrigin_comp_stepPolyMap :
    evalOrigin.comp stepPolyMap = evalOrigin := by
  refine MvPolynomial.ringHom_ext (fun q ↦ by simp [evalOrigin, stepPolyMap]) fun i ↦ ?_
  fin_cases i <;>
    simp [evalOrigin, stepPolyMap, planeVarX, planeVarY]

theorem stepPolyMap_comp_blowupPolyMap (k : ℕ) :
    stepPolyMap.comp (blowupPolyMap k) = blowupPolyMap (k + 1) := by
  refine MvPolynomial.ringHom_ext (fun q ↦ by simp [stepPolyMap, blowupPolyMap]) fun i ↦ ?_
  fin_cases i
  · simp [stepPolyMap, blowupPolyMap, planeVarX]
  · change stepPolyMap (blowupPolyMap k (MvPolynomial.X 1)) =
      blowupPolyMap (k + 1) (MvPolynomial.X 1)
    have h1 : blowupPolyMap k (MvPolynomial.X 1) = planeVarX ^ (k + 1) * planeVarY := by
      simp [blowupPolyMap]
    have h2 : blowupPolyMap (k + 1) (MvPolynomial.X 1) = planeVarX ^ (k + 2) * planeVarY := by
      simp [blowupPolyMap]
    have h3 : stepPolyMap planeVarX = planeVarX := by simp [stepPolyMap, planeVarX]
    have h4 : stepPolyMap planeVarY = planeVarX * planeVarY := by
      simp [stepPolyMap, planeVarX, planeVarY]
    rw [h1, h2, map_mul, map_pow, h3, h4]
    ring

theorem originMaximalIdeal_comap_eq (φ : Poly2Q →+* Poly2Q)
    (hφ : evalOrigin.comp φ = evalOrigin) :
    originMaximalIdeal.comap φ = originMaximalIdeal := by
  ext p
  simp only [Ideal.mem_comap, originMaximalIdeal, RingHom.mem_ker]
  rw [← RingHom.comp_apply, hφ]

theorem specMap_originPtPrime_eq (φ : Poly2Q →+* Poly2Q)
    (hφ : evalOrigin.comp φ = evalOrigin) :
    PrimeSpectrum.comap φ originPtPrime = originPtPrime := by
  apply PrimeSpectrum.ext
  exact originMaximalIdeal_comap_eq φ hφ

theorem specMap_affineOriginPt_eq (φ : Poly2Q →+* Poly2Q)
    (hφ : evalOrigin.comp φ = evalOrigin) :
    (Spec.map (CommRingCat.ofHom φ)) affineOriginPt = affineOriginPt :=
  specMap_originPtPrime_eq φ hφ

/-- Local ring endomorphism of $\mathcal{O}_{\mathbb{A}^2_{\mathbb{Q}}, o}$ induced by
$\varphi : \mathbb{Q}[x, y] \to+* \mathbb{Q}[x, y]$ fixing the origin. -/
noncomputable def originLocalEndo (φ : Poly2Q →+* Poly2Q)
    (hφ : evalOrigin.comp φ = evalOrigin) :
    affinePlaneSpec.presheaf.stalk affineOriginPt →+*
      affinePlaneSpec.presheaf.stalk affineOriginPt :=
  originStalkEquiv.symm.toRingHom.comp
    ((Localization.localRingHom originMaximalIdeal originMaximalIdeal φ
      (originMaximalIdeal_comap_eq φ hφ).symm).comp
      originStalkEquiv.toRingHom)

theorem originLocalEndo_toOriginStalk (φ : Poly2Q →+* Poly2Q)
    (hφ : evalOrigin.comp φ = evalOrigin) (p : Poly2Q) :
    originLocalEndo φ hφ (toOriginStalk p) = toOriginStalk (φ p) := by
  dsimp [originLocalEndo, toOriginStalk]
  rw [originStalkEquiv.apply_symm_apply, Localization.localRingHom_to_map]

private lemma spec_stalkCongr_comp_stalkIso (R : CommRingCat.{0}) {p q : PrimeSpectrum R}
    (hpq : p = q) :
    ((Spec R).presheaf.stalkCongr (Inseparable.of_eq hpq)).hom ≫
      (Spec.stalkIso R q).hom =
      (Spec.stalkIso R p).hom ≫
        CommRingCat.ofHom (Localization.localRingHom p.asIdeal q.asIdeal (RingHom.id R)
          (by rw [hpq]; rfl)) := by
  subst hpq
  have hid : Localization.localRingHom p.asIdeal p.asIdeal (RingHom.id R) rfl = RingHom.id _ := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext r
    simp
  rw [hid]
  have hsc : ((Spec R).presheaf.stalkCongr (Inseparable.of_eq (rfl : p = p))).hom = 𝟙 _ :=
    TopCat.Presheaf.stalk_hom_ext _ fun _ hxU ↦
      TopCat.Presheaf.germ_stalkSpecializes (Spec R).presheaf hxU
        (Inseparable.of_eq (rfl : p = p)).ge
  rw [hsc]
  simp

theorem stalkMap_SpecMap_eq_originLocalEndo (φ : Poly2Q →+* Poly2Q)
    (hφ : evalOrigin.comp φ = evalOrigin) :
    (((affinePlaneSpec.presheaf.stalkCongr
        (Inseparable.of_eq (specMap_affineOriginPt_eq φ hφ).symm)).hom ≫
      (Spec.map (CommRingCat.ofHom φ)).stalkMap affineOriginPt).hom) =
      originLocalEndo φ hφ := by
  set f : Poly2Q ⟶ Poly2Q := CommRingCat.ofHom φ
  set p₀ : PrimeSpectrum Poly2Q := originPtPrime
  have hpoint : PrimeSpectrum.comap f.hom p₀ = p₀ :=
    specMap_originPtPrime_eq φ hφ
  have hiso := Scheme.localRingHom_comp_stalkIso f p₀
  have hst := spec_stalkCongr_comp_stalkIso Poly2Q hpoint.symm
  have hmid :
      CommRingCat.ofHom (Localization.localRingHom p₀.asIdeal
        (PrimeSpectrum.comap f.hom p₀).asIdeal (RingHom.id Poly2Q)
        (by rw [hpoint]; rfl)) ≫
      CommRingCat.ofHom (Localization.localRingHom (PrimeSpectrum.comap f.hom p₀).asIdeal
        p₀.asIdeal f.hom (PrimeSpectrum.comap_asIdeal f.hom p₀)) =
      CommRingCat.ofHom (Localization.localRingHom originMaximalIdeal originMaximalIdeal φ
        (originMaximalIdeal_comap_eq φ hφ).symm) := by
    rw [← CommRingCat.ofHom_comp]
    congr 1
    apply IsLocalization.ringHom_ext p₀.asIdeal.primeCompl
    refine RingHom.ext fun r ↦ ?_
    simp only [RingHom.comp_apply, Localization.localRingHom_to_map, RingHom.id_apply]
    have hrhs : Localization.localRingHom originMaximalIdeal originMaximalIdeal φ
        (originMaximalIdeal_comap_eq φ hφ).symm
        (algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal) r) =
        algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal) (φ r) :=
      Localization.localRingHom_to_map _ _ _ _ r
    exact hrhs.symm
  have hfull : ((Spec Poly2Q).presheaf.stalkCongr (Inseparable.of_eq hpoint.symm)).hom ≫
      (Spec.map f).stalkMap p₀ =
      (Spec.stalkIso Poly2Q p₀).hom ≫
        CommRingCat.ofHom (Localization.localRingHom
          originMaximalIdeal originMaximalIdeal φ (originMaximalIdeal_comap_eq φ hφ).symm) ≫
        (Spec.stalkIso Poly2Q p₀).inv := by
    calc
      ((Spec Poly2Q).presheaf.stalkCongr (Inseparable.of_eq hpoint.symm)).hom ≫
          (Spec.map f).stalkMap p₀
        = ((Spec Poly2Q).presheaf.stalkCongr (Inseparable.of_eq hpoint.symm)).hom ≫
            (Spec.stalkIso Poly2Q (PrimeSpectrum.comap f.hom p₀)).hom ≫
            CommRingCat.ofHom (Localization.localRingHom (PrimeSpectrum.comap f.hom p₀).asIdeal
              p₀.asIdeal f.hom (PrimeSpectrum.comap_asIdeal f.hom p₀)) ≫
            (Spec.stalkIso Poly2Q p₀).inv := by rw [← hiso]
      _ = (((Spec Poly2Q).presheaf.stalkCongr (Inseparable.of_eq hpoint.symm)).hom ≫
            (Spec.stalkIso Poly2Q (PrimeSpectrum.comap f.hom p₀)).hom) ≫
            CommRingCat.ofHom (Localization.localRingHom (PrimeSpectrum.comap f.hom p₀).asIdeal
              p₀.asIdeal f.hom (PrimeSpectrum.comap_asIdeal f.hom p₀)) ≫
            (Spec.stalkIso Poly2Q p₀).inv := by simp only [Category.assoc]
      _ = (Spec.stalkIso Poly2Q p₀).hom ≫
            (CommRingCat.ofHom (Localization.localRingHom p₀.asIdeal
              (PrimeSpectrum.comap f.hom p₀).asIdeal (RingHom.id Poly2Q)
              (by rw [hpoint]; rfl)) ≫
            CommRingCat.ofHom (Localization.localRingHom (PrimeSpectrum.comap f.hom p₀).asIdeal
              p₀.asIdeal f.hom (PrimeSpectrum.comap_asIdeal f.hom p₀))) ≫
            (Spec.stalkIso Poly2Q p₀).inv := by rw [hst]; simp only [Category.assoc]
      _ = (Spec.stalkIso Poly2Q p₀).hom ≫
            CommRingCat.ofHom (Localization.localRingHom
              originMaximalIdeal originMaximalIdeal φ (originMaximalIdeal_comap_eq φ hφ).symm) ≫
            (Spec.stalkIso Poly2Q p₀).inv := by rw [hmid]; rfl
  exact congrArg CommRingCat.Hom.hom hfull

theorem affineExcPt_specializes_origin : affineExcPt ⤳ affineOriginPt := by
  exact Scheme.le_iff_specializes.mp (OrderDual.toDual_le_toDual.mp
    ((primeSpectrumOrderIsoSpec Poly2Q).le_iff_le.mpr (le_of_lt excIdeal_lt_originMaximalIdeal)))

theorem excDivisor_comap_origin_eq :
    (maximalIdeal (affinePlaneSpec.presheaf.stalk affineExcPt)).comap
      (affinePlaneSpec.presheaf.stalkSpecializes affineExcPt_specializes_origin).hom =
      Ideal.span {toOriginStalk planeVarX} := by
  have hspec := affineExcPt_specializes_origin
  have hprimeCompl : originMaximalIdeal.primeCompl ≤ excIdeal.primeCompl :=
    fun _ hx hmem ↦ hx (excIdeal_lt_originMaximalIdeal.le hmem)
  let toExc : Poly2Q →+* Localization.AtPrime excIdeal :=
    algebraMap Poly2Q (Localization.AtPrime excIdeal)
  have hunit : ∀ y : originMaximalIdeal.primeCompl, IsUnit (toExc y.1) :=
    fun y ↦ IsLocalization.map_units (Localization.AtPrime excIdeal) ⟨y.1, hprimeCompl y.2⟩
  let locMap : Localization.AtPrime originMaximalIdeal →+* Localization.AtPrime excIdeal :=
    IsLocalization.lift hunit
  have hcomm : (Spec.stalkIso Poly2Q originPtPrime).inv ≫
      (Spec Poly2Q).presheaf.stalkSpecializes (show excPtPrime ⤳ originPtPrime from hspec) ≫
      (Spec.stalkIso Poly2Q excPtPrime).hom =
      CommRingCat.ofHom locMap := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext originPtPrime.asIdeal.primeCompl
    refine RingHom.ext fun r ↦ ?_
    have h1 := congrArg CommRingCat.Hom.hom
      (Spec.algebraMap_stalkIso_inv originPtPrime)
    have h2 := congrArg CommRingCat.Hom.hom
      (Spec.germ_stalkMapIso_hom excPtPrime)
    have h1r := congr_arg (fun g ↦ g r) h1
    have h2r := congr_arg (fun g ↦ g ((Scheme.ΓSpecIso Poly2Q).inv.hom r)) h2
    have hΓ := congr_arg (fun g ↦ g r)
      (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso Poly2Q).inv_hom_id)
    have hgerm : ((Spec Poly2Q).presheaf.germ ⊤ originPtPrime trivial ≫
        (Spec Poly2Q).presheaf.stalkSpecializes
          (show excPtPrime ⤳ originPtPrime from hspec)) =
        (Spec Poly2Q).presheaf.germ ⊤ excPtPrime trivial :=
      TopCat.Presheaf.germ_stalkSpecializes (Spec Poly2Q).presheaf trivial
        (show excPtPrime ⤳ originPtPrime from hspec)
    have hg := congr_arg (fun g ↦ g ((Scheme.ΓSpecIso Poly2Q).inv.hom r))
      (congrArg CommRingCat.Hom.hom hgerm)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_id,
      RingHom.id_apply, RingHom.comp_apply] at h1r h2r hg hΓ ⊢
    rw [h1r, hg, h2r, hΓ]
    change algebraMap Poly2Q (Localization.AtPrime excIdeal) r =
      locMap (algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal) r)
    exact (IsLocalization.lift_eq hunit r).symm
  let eExc : (affinePlaneSpec.presheaf.stalk affineExcPt) ≃+* Localization.AtPrime excIdeal :=
    (Spec.stalkIso Poly2Q excPtPrime).commRingCatIsoToRingEquiv
  have : IsLocalRing (affinePlaneSpec.presheaf.stalk affineExcPt) :=
    (isRegularLocalRing_stalk_Spec Poly2Q excPtPrime).toIsLocalRing
  ext z
  obtain ⟨w, rfl⟩ := originStalkEquiv.symm.surjective z
  simp only [Ideal.mem_comap]
  have hmap_max : (maximalIdeal (affinePlaneSpec.presheaf.stalk affineExcPt)).map eExc.toRingHom =
      maximalIdeal (Localization.AtPrime excIdeal) :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv eExc)
  have hmem_iff : (affinePlaneSpec.presheaf.stalkSpecializes hspec).hom
      (originStalkEquiv.symm w) ∈
      maximalIdeal (affinePlaneSpec.presheaf.stalk affineExcPt) ↔
      eExc ((affinePlaneSpec.presheaf.stalkSpecializes hspec).hom
        (originStalkEquiv.symm w)) ∈
        maximalIdeal (Localization.AtPrime excIdeal) := by
    rw [← hmap_max, Ideal.mem_map_iff_of_surjective eExc.toRingHom eExc.surjective]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨y, hy, hyw⟩ ↦
      eExc.injective (show eExc y = eExc ((affinePlaneSpec.presheaf.stalkSpecializes hspec).hom
        (originStalkEquiv.symm w)) from hyw) ▸ hy⟩
  have happly : eExc ((affinePlaneSpec.presheaf.stalkSpecializes hspec).hom
      (originStalkEquiv.symm w)) = locMap w :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomm) w
  rw [hmem_iff, happly]
  let xLoc : Localization.AtPrime originMaximalIdeal :=
    algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal) planeVarX
  have hspan_iff : originStalkEquiv.symm w ∈ Ideal.span ({toOriginStalk planeVarX} : Set _) ↔
      w ∈ Ideal.span ({xLoc} : Set _) := by
    constructor
    · intro hw
      have hm := Ideal.mem_map_of_mem originStalkEquiv.toRingHom hw
      rw [Ideal.map_span, Set.image_singleton] at hm
      have hvar : originStalkEquiv.toRingHom (toOriginStalk planeVarX) = xLoc :=
        originStalkEquiv.apply_symm_apply _
      rw [hvar, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        originStalkEquiv.apply_symm_apply] at hm
      exact hm
    · intro hw
      have hm := Ideal.mem_map_of_mem originStalkEquiv.symm.toRingHom hw
      rw [Ideal.map_span, Set.image_singleton] at hm
      exact hm
  rw [hspan_iff]
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective originMaximalIdeal.primeCompl w
  dsimp only at hrs
  rw [← hrs]
  have hloc_mk : locMap (IsLocalization.mk' (Localization.AtPrime originMaximalIdeal) r s) =
      IsLocalization.mk' (Localization.AtPrime excIdeal) r ⟨s.1, hprimeCompl s.2⟩ :=
    IsLocalization.lift_mk' hunit r s
  have hsplit : IsLocalization.mk' (Localization.AtPrime originMaximalIdeal) r s =
      algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal) r *
        IsLocalization.mk' (Localization.AtPrime originMaximalIdeal) 1 s :=
    IsLocalization.mk'_eq_mul_mk'_one r s
  rw [hloc_mk,
    IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime excIdeal) excIdeal,
    hsplit]
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul, mul_right_comm]
    exact Ideal.mul_mem_right _ _
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton xLoc)))
  · intro h
    have hr_mem : algebraMap Poly2Q
        (Localization.AtPrime originMaximalIdeal) r ∈ Ideal.span ({xLoc} : Set _) := by
      have hmul := Ideal.mul_mem_right
        (algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal) (s : Poly2Q)) _ h
      rw [mul_assoc, mul_comm (IsLocalization.mk' (Localization.AtPrime originMaximalIdeal) 1 s),
        ← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.mk'_self, mul_one] at hmul
      exact hmul
    rw [Ideal.mem_span_singleton] at hr_mem
    obtain ⟨u, hu⟩ := hr_mem
    obtain ⟨⟨a, t⟩, hat⟩ := IsLocalization.mk'_surjective originMaximalIdeal.primeCompl u
    dsimp only at hat
    rw [← hat] at hu
    dsimp only [xLoc] at hu
    rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul] at hu
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists originMaximalIdeal.primeCompl _).mp hu
    have hprod : (c : Poly2Q) * (r * (t : Poly2Q)) ∈ excIdeal := by
      rw [hc]
      change (c : Poly2Q) * (planeVarX * a) ∈ Ideal.span {planeVarX}
      rw [← mul_assoc]
      exact Ideal.mul_mem_right a _
        (Ideal.mul_mem_left _ (c : Poly2Q) (Ideal.subset_span (Set.mem_singleton planeVarX)))
    have hct_not : (c : Poly2Q) * (t : Poly2Q) ∉ excIdeal := fun hmem ↦
      (Submonoid.mul_mem _ c.2 t.2) (excIdeal_lt_originMaximalIdeal.le hmem)
    rcases instIsPrimeExc.mem_or_mem hprod with h1 | h2
    · exfalso; exact hct_not (Ideal.mul_mem_right _ _ h1)
    · rcases instIsPrimeExc.mem_or_mem h2 with hr | ht
      · exact hr
      · exfalso; exact hct_not (Ideal.mul_mem_left _ _ ht)

theorem affineOriginStalk_dim_eq_two :
    ringKrullDim (affinePlaneSpec.presheaf.stalk affineOriginPt) = 2 := by
  rw [ringKrullDim_eq_of_ringEquiv originStalkEquiv]
  have hloc : ringKrullDim (Localization.AtPrime originMaximalIdeal) =
      (maximalIdeal (Localization.AtPrime originMaximalIdeal)).height :=
    (Ideal.height_eq_ringKrullDim_iff.mpr rfl).symm
  have hht : (maximalIdeal (Localization.AtPrime originMaximalIdeal)).height =
      originMaximalIdeal.height := by
    have ho := IsLocalization.AtPrime.primeSpectrumOrderIso
      (Localization.AtPrime originMaximalIdeal) originMaximalIdeal
    have h1 := PrimeSpectrum.height_eq_orderHeight
      (⟨maximalIdeal (Localization.AtPrime originMaximalIdeal), inferInstance⟩ :
        PrimeSpectrum (Localization.AtPrime originMaximalIdeal))
    have h2 : originMaximalIdeal.height = Order.height originPtPrime :=
      PrimeSpectrum.height_eq_orderHeight originPtPrime
    rw [h1, h2, ← orderIso_height_eq ho]
    set mLoc : PrimeSpectrum (Localization.AtPrime originMaximalIdeal) :=
      ⟨maximalIdeal (Localization.AtPrime originMaximalIdeal), inferInstance⟩
    have hle_loc : ho.symm ⟨originPtPrime, Set.mem_Iic.mpr le_rfl⟩ ≤ mLoc :=
      IsLocalRing.le_maximalIdeal
        (ho.symm ⟨originPtPrime, Set.mem_Iic.mpr le_rfl⟩).isPrime.ne_top
    have hge_sub : (⟨originPtPrime, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic originPtPrime) ≤ ho mLoc := by
      rw [← ho.symm_apply_apply mLoc] at hle_loc
      exact (ho.symm.le_iff_le).mp hle_loc
    have hge : originPtPrime ≤ (ho mLoc : PrimeSpectrum Poly2Q) := hge_sub
    have hval : (ho mLoc : PrimeSpectrum Poly2Q) = originPtPrime :=
      le_antisymm (ho mLoc).2 hge
    rw [← hval]
    apply le_antisymm
    · refine Order.height_le fun p hp ↦ ?_
      let q : LTSeries (PrimeSpectrum Poly2Q) :=
        { length := p.length
          toFun := fun i ↦ (p i).1
          step := fun i ↦ p.step i }
      have hlast : q.last = (ho mLoc).1 := congrArg Subtype.val hp
      exact Order.length_le_height hlast.le
    · refine Order.height_le fun p hp ↦ ?_
      let q : LTSeries (Set.Iic originPtPrime) :=
        { length := p.length
          toFun := fun i ↦ ⟨p i, le_trans (p.monotone (Fin.le_last i))
            (le_trans (le_of_eq hp) (ho mLoc).2)⟩
          step := fun i ↦ p.step i }
      have hlast : q.last = ho mLoc := Subtype.ext hp
      exact Order.length_le_height hlast.le
  rw [hloc, hht, MvPolynomial.height_eq_natCard_of_isMaximal (k := ℚ) originMaximalIdeal]
  simp

theorem span_toOriginStalk_eq_maximalIdeal :
    Ideal.span ({toOriginStalk planeVarX, toOriginStalk planeVarY} : Set _) =
      maximalIdeal (affinePlaneSpec.presheaf.stalk affineOriginPt) := by
  ext z
  obtain ⟨w, rfl⟩ := originStalkEquiv.symm.surjective z
  have hmap_max : (maximalIdeal (affinePlaneSpec.presheaf.stalk affineOriginPt)).map
      originStalkEquiv.toRingHom = maximalIdeal (Localization.AtPrime originMaximalIdeal) :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv originStalkEquiv)
  have hmem_max : originStalkEquiv.symm w ∈
      maximalIdeal (affinePlaneSpec.presheaf.stalk affineOriginPt) ↔
      w ∈ maximalIdeal (Localization.AtPrime originMaximalIdeal) := by
    rw [← hmap_max]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hm := Ideal.mem_map_of_mem originStalkEquiv.toRingHom h
      rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        originStalkEquiv.apply_symm_apply] at hm
    · rw [Ideal.mem_map_iff_of_surjective originStalkEquiv.toRingHom
        originStalkEquiv.surjective] at h
      rcases h with ⟨y, hy, hyw⟩
      have hyw' : originStalkEquiv y = originStalkEquiv (originStalkEquiv.symm w) :=
        hyw.trans (originStalkEquiv.apply_symm_apply w).symm
      exact originStalkEquiv.injective hyw' ▸ hy
  let xLoc : Localization.AtPrime originMaximalIdeal :=
    algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal) planeVarX
  let yLoc : Localization.AtPrime originMaximalIdeal :=
    algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal) planeVarY
  have hmem_span : originStalkEquiv.symm w ∈
      Ideal.span ({toOriginStalk planeVarX, toOriginStalk planeVarY} : Set _) ↔
      w ∈ Ideal.span ({xLoc, yLoc} : Set _) := by
    have hx : originStalkEquiv.toRingHom (toOriginStalk planeVarX) = xLoc :=
      originStalkEquiv.apply_symm_apply _
    have hy : originStalkEquiv.toRingHom (toOriginStalk planeVarY) = yLoc :=
      originStalkEquiv.apply_symm_apply _
    constructor
    · intro h
      have hm := Ideal.mem_map_of_mem originStalkEquiv.toRingHom h
      rw [Ideal.map_span, Set.image_pair, hx, hy] at hm
      rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        originStalkEquiv.apply_symm_apply] at hm
    · intro h
      have hm := Ideal.mem_map_of_mem originStalkEquiv.symm.toRingHom h
      rw [Ideal.map_span, Set.image_pair] at hm
      exact hm
  have hmax_span : maximalIdeal (Localization.AtPrime originMaximalIdeal) =
      Ideal.span ({xLoc, yLoc} : Set _) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := originMaximalIdeal)]
    have hmap : Ideal.map (algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal))
        originMaximalIdeal =
        Ideal.map (algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal))
          (Ideal.span {planeVarX, planeVarY}) := congrArg (Ideal.map _) originMaximalIdeal_eq_span
    rw [hmap, Ideal.map_span, Set.image_pair]
  rw [hmem_span, hmem_max, hmax_span]

theorem toOriginStalk_planeVarX_notMem_sq :
    toOriginStalk planeVarX ∉ maximalIdeal (affinePlaneSpec.presheaf.stalk affineOriginPt) ^ 2 := by
  intro hmem
  have hm := Ideal.mem_map_of_mem originStalkEquiv.toRingHom hmem
  have hmap_max : (maximalIdeal (affinePlaneSpec.presheaf.stalk affineOriginPt)).map
      originStalkEquiv.toRingHom = maximalIdeal (Localization.AtPrime originMaximalIdeal) :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv originStalkEquiv)
  rw [Ideal.map_pow, hmap_max,
    ← Localization.AtPrime.map_eq_maximalIdeal (I := originMaximalIdeal)] at hm
  have hx : originStalkEquiv.toRingHom (toOriginStalk planeVarX) =
      algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal) planeVarX :=
    originStalkEquiv.apply_symm_apply _
  rw [hx, ← Ideal.map_pow,
    ← IsLocalization.mk'_one (M := originMaximalIdeal.primeCompl)
      (Localization.AtPrime originMaximalIdeal) planeVarX,
    IsLocalization.mk'_mem_map_algebraMap_iff] at hm
  obtain ⟨s, hs_mem, hps⟩ := hm
  have hcoeff := (coeff_originMaximalIdeal_sq_eq_zero hps).1
  rw [planeVarX, ← zero_add (Finsupp.single 0 1), MvPolynomial.coeff_mul_X,
    coeff_zero_eq_evalOrigin] at hcoeff
  exact hs_mem hcoeff

theorem toOriginStalk_planeVarY_notMem_sq :
    toOriginStalk planeVarY ∉ maximalIdeal (affinePlaneSpec.presheaf.stalk affineOriginPt) ^ 2 := by
  intro hmem
  have hm := Ideal.mem_map_of_mem originStalkEquiv.toRingHom hmem
  have hmap_max : (maximalIdeal (affinePlaneSpec.presheaf.stalk affineOriginPt)).map
      originStalkEquiv.toRingHom = maximalIdeal (Localization.AtPrime originMaximalIdeal) :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv originStalkEquiv)
  rw [Ideal.map_pow, hmap_max,
    ← Localization.AtPrime.map_eq_maximalIdeal (I := originMaximalIdeal)] at hm
  have hy : originStalkEquiv.toRingHom (toOriginStalk planeVarY) =
      algebraMap Poly2Q (Localization.AtPrime originMaximalIdeal) planeVarY :=
    originStalkEquiv.apply_symm_apply _
  rw [hy, ← Ideal.map_pow,
    ← IsLocalization.mk'_one (M := originMaximalIdeal.primeCompl)
      (Localization.AtPrime originMaximalIdeal) planeVarY,
    IsLocalization.mk'_mem_map_algebraMap_iff] at hm
  obtain ⟨s, hs_mem, hps⟩ := hm
  have hcoeff := (coeff_originMaximalIdeal_sq_eq_zero hps).2
  rw [planeVarY, ← zero_add (Finsupp.single 1 1), MvPolynomial.coeff_mul_X,
    coeff_zero_eq_evalOrigin] at hcoeff
  exact hs_mem hcoeff

theorem affinePlane_pullback_ideal_le (m : ℕ) :
    (Ideal.span {toOriginStalk planeVarY}).map
      (((affinePlaneSpec.presheaf.stalkCongr (Inseparable.of_eq
          (specMap_affineOriginPt_eq (blowupPolyMap m)
            (evalOrigin_comp_blowupPolyMap m)).symm)).hom ≫
        (Spec.map (CommRingCat.ofHom (blowupPolyMap m))).stalkMap affineOriginPt).hom) ≤
      Ideal.span {toOriginStalk planeVarY} := by
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_le]
  intro z hz
  simp only [Set.mem_singleton_iff] at hz
  subst hz
  rw [stalkMap_SpecMap_eq_originLocalEndo (blowupPolyMap m) (evalOrigin_comp_blowupPolyMap m),
    originLocalEndo_toOriginStalk]
  have hby : blowupPolyMap m planeVarY = planeVarX ^ (m + 1) * planeVarY := by
    simp [blowupPolyMap, planeVarX, planeVarY]
  rw [hby, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

private lemma mk'_mul_toOriginStalk (r : Poly2Q) (s : originMaximalIdeal.primeCompl) :
    originStalkEquiv.symm
        (IsLocalization.mk' (Localization.AtPrime originMaximalIdeal) r s) *
      toOriginStalk (s : Poly2Q) = toOriginStalk r := by
  dsimp [toOriginStalk]
  rw [← map_mul, mul_comm, IsLocalization.mk'_spec']

private lemma exists_mul_toOriginStalk (p : affinePlaneSpec.presheaf.stalk affineOriginPt) :
    ∃ (r : Poly2Q) (s : originMaximalIdeal.primeCompl),
      p * toOriginStalk (s : Poly2Q) = toOriginStalk r := by
  obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective originMaximalIdeal.primeCompl
    (originStalkEquiv p)
  refine ⟨r, s, ?_⟩
  have hp : p = originStalkEquiv.symm
      (IsLocalization.mk' (Localization.AtPrime originMaximalIdeal) r s) := by
    have hrs' : IsLocalization.mk' (Localization.AtPrime originMaximalIdeal) r s =
        originStalkEquiv p := hrs
    rw [hrs', originStalkEquiv.symm_apply_apply]
  rw [hp]
  exact mk'_mul_toOriginStalk r s

theorem affinePlane_strictTransform_res_equiv_comp (m : ℕ) :
    (RingEquiv.refl
        ((affinePlaneSpec.presheaf.stalk affineOriginPt) ⧸
          Ideal.span {toOriginStalk planeVarY})).toRingHom.comp
      (Ideal.quotientMap (Ideal.span {toOriginStalk planeVarY})
        (((affinePlaneSpec.presheaf.stalkCongr (Inseparable.of_eq
            (specMap_affineOriginPt_eq (blowupPolyMap 0)
              (evalOrigin_comp_blowupPolyMap 0)).symm)).hom ≫
          (Spec.map (CommRingCat.ofHom (blowupPolyMap 0))).stalkMap affineOriginPt).hom)
        (Ideal.map_le_iff_le_comap.mp (affinePlane_pullback_ideal_le 0))) =
      Ideal.quotientMap (Ideal.span {toOriginStalk planeVarY})
        (((affinePlaneSpec.presheaf.stalkCongr (Inseparable.of_eq
            (specMap_affineOriginPt_eq (blowupPolyMap m)
              (evalOrigin_comp_blowupPolyMap m)).symm)).hom ≫
          (Spec.map (CommRingCat.ofHom (blowupPolyMap m))).stalkMap affineOriginPt).hom)
        (Ideal.map_le_iff_le_comap.mp (affinePlane_pullback_ideal_le m)) := by
  have hmod : ∀ q : Poly2Q, blowupPolyMap 0 q - blowupPolyMap m q ∈ Ideal.span {planeVarY} := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [blowupPolyMap]
    | add a b iha ihb =>
      have hsp : (blowupPolyMap 0 (a + b) - blowupPolyMap m (a + b)) =
          (blowupPolyMap 0 a - blowupPolyMap m a) + (blowupPolyMap 0 b - blowupPolyMap m b) := by
        simp only [map_add]; ring
      rw [hsp]
      exact Ideal.add_mem _ iha ihb
    | mul_X a i ih =>
      fin_cases i
      · dsimp only
        have hx0 : blowupPolyMap 0 (a * MvPolynomial.X ⟨0, by decide⟩) =
            blowupPolyMap 0 a * planeVarX := by simp [blowupPolyMap, planeVarX]
        have hxm : blowupPolyMap m (a * MvPolynomial.X ⟨0, by decide⟩) =
            blowupPolyMap m a * planeVarX := by simp [blowupPolyMap, planeVarX]
        rw [hx0, hxm, ← sub_mul]
        exact Ideal.mul_mem_right planeVarX _ ih
      · dsimp only
        have hy0 : blowupPolyMap 0 (a * MvPolynomial.X ⟨1, by decide⟩) =
            (blowupPolyMap 0 a * planeVarX) * planeVarY := by
          simp [blowupPolyMap, planeVarX, planeVarY]; ring
        have hym : blowupPolyMap m (a * MvPolynomial.X ⟨1, by decide⟩) =
            (blowupPolyMap m a * planeVarX ^ (m + 1)) * planeVarY := by
          simp [blowupPolyMap, planeVarX, planeVarY]; ring
        rw [hy0, hym]
        exact Ideal.sub_mem _
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have hquot_eq : ∀ q : Poly2Q,
      Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
        (toOriginStalk (blowupPolyMap 0 q)) =
      Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
        (toOriginStalk (blowupPolyMap m q)) := by
    intro q
    rw [Ideal.Quotient.eq]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hmod q)
    rw [← map_sub, hc, map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  ext p
  obtain ⟨r, s, hmul⟩ := exists_mul_toOriginStalk p
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
      (toOriginStalk (blowupPolyMap 0 (s : Poly2Q)))) := by
    refine IsUnit.map _ ?_
    have hs0 : blowupPolyMap 0 (s : Poly2Q) ∈ originMaximalIdeal.primeCompl := by
      change evalOrigin (blowupPolyMap 0 (s : Poly2Q)) ≠ 0
      rw [← RingHom.comp_apply, evalOrigin_comp_blowupPolyMap 0]
      exact s.2
    have hs : IsUnit (algebraMap Poly2Q
        (Localization.AtPrime originMaximalIdeal) (blowupPolyMap 0 (s : Poly2Q))) :=
      IsLocalization.map_units _ (⟨blowupPolyMap 0 (s : Poly2Q), hs0⟩ :
        originMaximalIdeal.primeCompl)
    exact hs.map originStalkEquiv.symm.toRingHom
  apply hu.mul_right_cancel
  simp only [RingHom.coe_comp, Function.comp_apply, Ideal.quotientMap_mk]
  rw [stalkMap_SpecMap_eq_originLocalEndo (blowupPolyMap 0) (evalOrigin_comp_blowupPolyMap 0),
    stalkMap_SpecMap_eq_originLocalEndo (blowupPolyMap m) (evalOrigin_comp_blowupPolyMap m)]
  change Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY}) _ *
      Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
        (toOriginStalk (blowupPolyMap 0 (s : Poly2Q))) =
    Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY}) _ *
      Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
        (toOriginStalk (blowupPolyMap 0 (s : Poly2Q)))
  conv_rhs => rw [hquot_eq s]
  rw [← (Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})).map_mul,
    ← (Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})).map_mul,
    ← originLocalEndo_toOriginStalk (blowupPolyMap 0) (evalOrigin_comp_blowupPolyMap 0)
      (s : Poly2Q),
    ← originLocalEndo_toOriginStalk (blowupPolyMap m) (evalOrigin_comp_blowupPolyMap m)
      (s : Poly2Q),
    ← (originLocalEndo (blowupPolyMap 0) (evalOrigin_comp_blowupPolyMap 0)).map_mul,
    ← (originLocalEndo (blowupPolyMap m) (evalOrigin_comp_blowupPolyMap m)).map_mul,
    hmul, originLocalEndo_toOriginStalk, originLocalEndo_toOriginStalk]
  exact hquot_eq r

theorem affinePlane_blowupTransition_comp (k : ℕ) :
    (originLocalEndo stepPolyMap evalOrigin_comp_stepPolyMap).comp
      (((affinePlaneSpec.presheaf.stalkCongr (Inseparable.of_eq
          (specMap_affineOriginPt_eq (blowupPolyMap k)
            (evalOrigin_comp_blowupPolyMap k)).symm)).hom ≫
        (Spec.map (CommRingCat.ofHom (blowupPolyMap k))).stalkMap affineOriginPt).hom) =
      (((affinePlaneSpec.presheaf.stalkCongr (Inseparable.of_eq
          (specMap_affineOriginPt_eq (blowupPolyMap (k + 1))
            (evalOrigin_comp_blowupPolyMap (k + 1))).symm)).hom ≫
        (Spec.map (CommRingCat.ofHom (blowupPolyMap (k + 1)))).stalkMap affineOriginPt).hom) := by
  rw [stalkMap_SpecMap_eq_originLocalEndo (blowupPolyMap k) (evalOrigin_comp_blowupPolyMap k),
    stalkMap_SpecMap_eq_originLocalEndo (blowupPolyMap (k + 1))
      (evalOrigin_comp_blowupPolyMap (k + 1))]
  ext p
  obtain ⟨r, s, hmul⟩ := exists_mul_toOriginStalk p
  have hu : IsUnit (toOriginStalk (blowupPolyMap (k + 1) (s : Poly2Q))) := by
    have hsk : blowupPolyMap (k + 1) (s : Poly2Q) ∈ originMaximalIdeal.primeCompl := by
      change evalOrigin (blowupPolyMap (k + 1) (s : Poly2Q)) ≠ 0
      rw [← RingHom.comp_apply, evalOrigin_comp_blowupPolyMap (k + 1)]
      exact s.2
    have hs : IsUnit (algebraMap Poly2Q
        (Localization.AtPrime originMaximalIdeal) (blowupPolyMap (k + 1) (s : Poly2Q))) :=
      IsLocalization.map_units _ (⟨blowupPolyMap (k + 1) (s : Poly2Q), hsk⟩ :
        originMaximalIdeal.primeCompl)
    exact hs.map originStalkEquiv.symm.toRingHom
  apply hu.mul_right_cancel
  simp only [RingHom.coe_comp, Function.comp_apply]
  have hstep_s : blowupPolyMap (k + 1) (s : Poly2Q) =
      stepPolyMap (blowupPolyMap k (s : Poly2Q)) := by
    have h := DFunLike.congr_fun (stepPolyMap_comp_blowupPolyMap k) (s : Poly2Q)
    simpa [RingHom.coe_comp, Function.comp_apply] using h.symm
  conv_lhs =>
    rw [hstep_s, ← originLocalEndo_toOriginStalk stepPolyMap evalOrigin_comp_stepPolyMap _,
      ← originLocalEndo_toOriginStalk (blowupPolyMap k)
        (evalOrigin_comp_blowupPolyMap k) (s : Poly2Q),
      ← (originLocalEndo stepPolyMap evalOrigin_comp_stepPolyMap).map_mul,
      ← (originLocalEndo (blowupPolyMap k) (evalOrigin_comp_blowupPolyMap k)).map_mul,
      hmul, originLocalEndo_toOriginStalk, originLocalEndo_toOriginStalk]
  conv_rhs =>
    rw [← originLocalEndo_toOriginStalk (blowupPolyMap (k + 1))
      (evalOrigin_comp_blowupPolyMap (k + 1)) (s : Poly2Q),
      ← (originLocalEndo (blowupPolyMap (k + 1)) (evalOrigin_comp_blowupPolyMap (k + 1))).map_mul,
      hmul, originLocalEndo_toOriginStalk]
  have hstep := DFunLike.congr_fun (stepPolyMap_comp_blowupPolyMap k) r
  simp only [RingHom.coe_comp, Function.comp_apply] at hstep
  rw [hstep]

/-- **Concrete scheme-theoretic instantiation** (`arXiv:2405.10898`, Sections 2–3):
iterated point blowups of $X = \mathbb{A}^2_{\mathbb{Q}} = \mathrm{Spec}(\mathbb{Q}[x, y])$
at the origin $o = (0, 0)$ along the coordinate axis $S = \{y = 0\}$, establishing joint
non-vacuity of `EmbeddedResolutionTower` and all theorems of Sections 2 and 3. -/
noncomputable def affinePlaneTower :
    EmbeddedResolutionTower (X := affinePlaneSpec)
      affineOriginPt (Ideal.span {toOriginStalk planeVarY}) Unit where
  model _ := affinePlaneSpec
  instIntegral _ := inferInstance
  instNoetherian _ := inferInstance
  proj m := Spec.map (CommRingCat.ofHom (blowupPolyMap m))
  centerPoint _ _ := affineOriginPt
  proj_centerPoint m _ := (Inseparable.of_eq
    (specMap_affineOriginPt_eq (blowupPolyMap m) (evalOrigin_comp_blowupPolyMap m))).le
  excDivisor _ _ := affineExcCodimOne
  excDivisor_specializes _ _ := affineExcPt_specializes_origin
  instRegularLocal _ _ := isRegularLocalRing_stalk_Spec Poly2Q originPtPrime
  dim_centerStalk_eq_two _ _ := affineOriginStalk_dim_eq_two
  excParam _ _ := toOriginStalk planeVarX
  strictParam _ _ := toOriginStalk planeVarY
  span_params_eq_maximalIdeal _ _ := span_toOriginStalk_eq_maximalIdeal
  excParam_notMem_sq _ _ := toOriginStalk_planeVarX_notMem_sq
  strictParam_notMem_sq _ _ := toOriginStalk_planeVarY_notMem_sq
  excDivisor_comap_eq _ _ := excDivisor_comap_origin_eq
  pullback_ideal_le m _ := affinePlane_pullback_ideal_le m
  strictTransformResEquiv _ _ := RingEquiv.refl _
  strictTransform_res_equiv_comp m _ := affinePlane_strictTransform_res_equiv_comp m
  blowupTransition _ _ := originLocalEndo stepPolyMap evalOrigin_comp_stepPolyMap
  blowupTransition_comp k _ := affinePlane_blowupTransition_comp k
  blowupTransition_excParam _ _ := by
    rw [originLocalEndo_toOriginStalk]
    simp [stepPolyMap, planeVarX]
  blowupTransition_strictParam _ _ := by
    rw [originLocalEndo_toOriginStalk]
    simp [stepPolyMap, planeVarX, planeVarY]

private lemma affinePlane_quotientBranchHom_eq_id (m : ℕ)
    (hmap : affinePlaneTower.pullbackHom m () (toOriginStalk planeVarY) ∈
      Ideal.span {affinePlaneTower.strictParam m ()}) :
    affinePlaneTower.quotientBranchHom m () hmap =
      RingHom.id ((affinePlaneSpec.presheaf.stalk affineOriginPt) ⧸
        Ideal.span {toOriginStalk planeVarY}) := by
  have hquot_eq : ∀ q : Poly2Q,
      Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
        (toOriginStalk (blowupPolyMap m q)) =
      Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY}) (toOriginStalk q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [blowupPolyMap]
    | add a b iha ihb => simp only [map_add, iha, ihb]
    | mul_X a i ih =>
      fin_cases i
      · dsimp only
        rw [map_mul, map_mul, map_mul, map_mul, ih]
        simp [blowupPolyMap, planeVarX]
      · dsimp only
        have hy0 : Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
            (toOriginStalk planeVarY) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
        have hby0 : Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
            (toOriginStalk (blowupPolyMap m (MvPolynomial.X ⟨1, by decide⟩))) = 0 := by
          have hb : blowupPolyMap m (MvPolynomial.X ⟨1, by decide⟩) =
              planeVarX ^ (m + 1) * planeVarY := by
            simp [blowupPolyMap, planeVarX, planeVarY]
          rw [hb, map_mul, map_mul, hy0, mul_zero]
        have hy1 : Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
            (toOriginStalk (MvPolynomial.X ⟨1, by decide⟩)) = 0 := hy0
        rw [map_mul, map_mul, map_mul, hby0, mul_zero, map_mul, map_mul, hy1, mul_zero]
  ext p
  obtain ⟨r, s, hmul⟩ := exists_mul_toOriginStalk p
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
      (toOriginStalk (s : Poly2Q))) := by
    refine IsUnit.map _ ?_
    have hs : IsUnit (algebraMap Poly2Q
        (Localization.AtPrime originMaximalIdeal) (s : Poly2Q)) :=
      IsLocalization.map_units _ s
    exact hs.map originStalkEquiv.symm.toRingHom
  let φ : ((affinePlaneSpec.presheaf.stalk affineOriginPt) ⧸
        Ideal.span {toOriginStalk planeVarY}) →+*
      ((affinePlaneSpec.presheaf.stalk affineOriginPt) ⧸
        Ideal.span {toOriginStalk planeVarY}) :=
    affinePlaneTower.quotientBranchHom m () hmap
  change φ (Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY}) p) =
    Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY}) p
  apply hu.mul_right_cancel
  have hs_pull : φ
      (Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY}) (toOriginStalk (s : Poly2Q))) =
      Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY}) (toOriginStalk (s : Poly2Q)) := by
    change Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
        (affinePlaneTower.pullbackHom m () (toOriginStalk (s : Poly2Q))) = _
    change Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
        ((((affinePlaneSpec.presheaf.stalkCongr (Inseparable.of_eq
            (specMap_affineOriginPt_eq (blowupPolyMap m)
              (evalOrigin_comp_blowupPolyMap m)).symm)).hom ≫
          (Spec.map (CommRingCat.ofHom (blowupPolyMap m))).stalkMap affineOriginPt).hom)
          (toOriginStalk (s : Poly2Q))) = _
    rw [stalkMap_SpecMap_eq_originLocalEndo (blowupPolyMap m) (evalOrigin_comp_blowupPolyMap m),
      originLocalEndo_toOriginStalk]
    exact hquot_eq s
  conv_lhs =>
    rw [← hs_pull, ← map_mul φ,
      ← map_mul (Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})), hmul]
  rw [← map_mul (Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})), hmul]
  change Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY})
      ((((affinePlaneSpec.presheaf.stalkCongr (Inseparable.of_eq
          (specMap_affineOriginPt_eq (blowupPolyMap m)
            (evalOrigin_comp_blowupPolyMap m)).symm)).hom ≫
        (Spec.map (CommRingCat.ofHom (blowupPolyMap m))).stalkMap affineOriginPt).hom)
        (toOriginStalk r)) = _
  rw [stalkMap_SpecMap_eq_originLocalEndo (blowupPolyMap m) (evalOrigin_comp_blowupPolyMap m),
    originLocalEndo_toOriginStalk]
  exact hquot_eq r

/-- Joint non-vacuity instantiation of `EmbeddedResolutionTower.curveVal_eq_centerVal` on
`affinePlaneTower` at the origin $o = (0, 0)$ along $S = \{y = 0\}$. -/
theorem affinePlane_curveVal_eq_centerVal (m : ℕ)
    (f : affinePlaneSpec.presheaf.stalk affineOriginPt) :
    intersectionMult (toOriginStalk planeVarY) f =
      affinePlaneTower.centerVal ()
        (Ideal.Quotient.mk (Ideal.span {toOriginStalk planeVarY}) f) := by
  let _ : IsRegularLocalRing (affinePlaneSpec.presheaf.stalk affineOriginPt) :=
    isRegularLocalRing_stalk_Spec Poly2Q originPtPrime
  have hg0 : toOriginStalk planeVarY ≠ 0 := affinePlaneTower.strictParam_ne_zero m ()
  have hgp : (Ideal.span {toOriginStalk planeVarY}).IsPrime :=
    TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq
      (affinePlaneTower.strictParam_mem_maximalIdeal 0 ()) toOriginStalk_planeVarY_notMem_sq
  have hmap : affinePlaneTower.pullbackHom m () (toOriginStalk planeVarY) ∈
      Ideal.span {affinePlaneTower.strictParam m ()} :=
    affinePlaneTower.pullback_ideal_le m ()
      (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
  have hid := affinePlane_quotientBranchHom_eq_id m hmap
  have hinj : Function.Injective (affinePlaneTower.quotientBranchHom m () hmap) := by
    rw [hid]
    exact Function.injective_id
  have hfin : let _ := (affinePlaneTower.quotientBranchHom m () hmap).toAlgebra;
      Module.Finite
        (affinePlaneSpec.presheaf.stalk affineOriginPt ⧸ Ideal.span {toOriginStalk planeVarY})
        ((affinePlaneTower.model m).presheaf.stalk (affinePlaneTower.centerPoint m ()) ⧸
          Ideal.span {affinePlaneTower.strictParam m ()}) := by
    let _ := (affinePlaneTower.quotientBranchHom m () hmap).toAlgebra
    refine Module.Finite.of_surjective
      ({ toFun := fun b ↦ affinePlaneTower.quotientBranchHom m () hmap b
         map_add' := fun b₁ b₂ ↦ map_add _ b₁ b₂
         map_smul' := fun r b ↦ by
           change affinePlaneTower.quotientBranchHom m () hmap (r * b) =
             affinePlaneTower.quotientBranchHom m () hmap r *
               affinePlaneTower.quotientBranchHom m () hmap b
           exact map_mul _ r b } :
        (affinePlaneSpec.presheaf.stalk affineOriginPt ⧸
            Ideal.span {toOriginStalk planeVarY}) →ₗ[_]
          ((affinePlaneTower.model m).presheaf.stalk (affinePlaneTower.centerPoint m ()) ⧸
            Ideal.span {affinePlaneTower.strictParam m ()}))
      (fun d ↦ ⟨d, by rw [hid]; rfl⟩)
  have hbirat : ∀ d, ∃ b₁ b₂, b₂ ≠ 0 ∧
      affinePlaneTower.quotientBranchHom m () hmap b₂ * d =
        affinePlaneTower.quotientBranchHom m () hmap b₁ :=
    fun d ↦ ⟨d, 1, one_ne_zero, by rw [hid]; change 1 * d = d; rw [one_mul]⟩
  have hres : ∀ d, ∃ b,
      ∃ x ∈ maximalIdeal ((affinePlaneTower.model m).presheaf.stalk
        (affinePlaneTower.centerPoint m ())),
      d - affinePlaneTower.quotientBranchHom m () hmap b = Ideal.Quotient.mk _ x :=
    fun d ↦ ⟨d, 0, zero_mem _, by rw [hid, map_zero]; change d - d = 0; rw [sub_self]⟩
  exact affinePlaneTower.curveVal_eq_centerVal affineOriginStalk_dim_eq_two m ()
    (specMap_affineOriginPt_eq (blowupPolyMap m) (evalOrigin_comp_blowupPolyMap m))
    hg0 hgp hmap hinj hfin hbirat hres f

end Papers.arxiv_2405_10898
