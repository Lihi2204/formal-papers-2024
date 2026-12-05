module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Apruzzi, Sakura Schafer-Nameki,
   Alison Warman, "Non-Invertible Symmetries in 6d from Green-Schwarz Automorphisms",
   arXiv:2411.09674 (v1), https://arxiv.org/abs/2411.09674v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Excision
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
public import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import PaperLib.AlgebraicTopology.Duality.LefschetzDuality
public import PaperLib.AlgebraicTopology.Duality.PoincareDuality

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.FieldTheory.Finiteness

/-!
# Mod-2 Cohomological Normalizations, Collar Suspension, and Quadratic Fourier Algebra

Formalization of Section 3.2–3.3 (`arXiv:2411.09674v1`) on $\mathbb{Z}_2$ gauging normalizations,
Poincaré–Lefschetz identities, the collar suspension isomorphism, closed-manifold mod-2 quadratic
refinement Fourier operators $(\sigma, \tau, \tau\sigma, \sigma\tau)$, and coset integration-out.

## Formalization Notes

* Footnote 5 (`main.tex` lines 813–818) equates $N_{(M_6^{\ge \epsilon}, M_{5|\epsilon};
  \mathbb{Z}_2)}^2 |H^3(M_6^{\ge \epsilon}, M_{5|\epsilon}; \mathbb{Z}_2)|$ with
  $\chi_{(M_6^{\ge \epsilon}, \mathbb{Z}_2)}^{-1}$; by Lefschetz duality on a compact 6-pair $P$,
  the exact identity acquires the boundary-to-bulk ratio
  $N_{(P; \mathbb{Z}_2)} / N_{(P.\mathrm{fst}; \mathbb{Z}_2)}$ (`relGaugingNorm6_sq_mul_mid`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology

namespace Papers.arxiv_2411_09674

universe w

/-! ## 1. Mod-2 Cohomological Normalizations and Poincaré–Lefschetz Identities -/

section Normalizations

/-- Cardinality of degree-`k` singular cohomology of `X` with $\mathbb{Z}_2$ coefficients. -/
def modTwoCohCard (X : TopCat.{w}) (k : ℕ) : ℕ :=
  Nat.card (X.singularCohomology (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)))
    (ZMod 2) (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) k)

/-- Cardinality of degree-`k` relative singular cohomology of `P` with $\mathbb{Z}_2$
coefficients. -/
def modTwoRelCohCard (P : TopPair.{w}) (k : ℕ) : ℕ :=
  Nat.card (P.singularCohomology (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)))
    (ZMod 2) (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) k)

/-- Five-dimensional $\mathbb{Z}_2$ gauging normalization $N_{(M_5, \mathbb{Z}_2)}$ (eq. (3.24)).
-/
def gaugingNorm5 (X : TopCat.{w}) : ℚ := (modTwoCohCard X 0 : ℚ) / (modTwoCohCard X 1 : ℚ)

/-- Six-dimensional $\mathbb{Z}_2$ gauging normalization $N_{(M_6, \mathbb{Z}_2)}$ (eq. (3.8)). -/
def gaugingNorm6 (X : TopCat.{w}) : ℚ :=
  (modTwoCohCard X 1 : ℚ) / ((modTwoCohCard X 2 : ℚ) * (modTwoCohCard X 0 : ℚ))

/-- Six-dimensional $\mathbb{Z}_2$ Euler counterterm $\chi_{(M_6, \mathbb{Z}_2)}$ (eq. (3.11)). -/
def eulerCounterterm6 (X : TopCat.{w}) : ℚ :=
  ((modTwoCohCard X 0 : ℚ) * (modTwoCohCard X 2 : ℚ) * (modTwoCohCard X 4 : ℚ) *
      (modTwoCohCard X 6 : ℚ)) /
    ((modTwoCohCard X 1 : ℚ) * (modTwoCohCard X 3 : ℚ) * (modTwoCohCard X 5 : ℚ))

/-- Relative 6d $\mathbb{Z}_2$ gauging normalization $N_{(M_6^{\ge 0}, M_{5|0}; \mathbb{Z}_2)}$.
-/
def relGaugingNorm6 (P : TopPair.{w}) : ℚ :=
  (modTwoRelCohCard P 1 : ℚ) / ((modTwoRelCohCard P 2 : ℚ) * (modTwoRelCohCard P 0 : ℚ))

private def topCatCohULiftIso (X : TopCat) (k : ℕ) :
    X.singularCohomology (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
      (ZMod 2) (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) k ≅
    X.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2))
      (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) k :=
  X.singularCohomologyChainCoefficientIso (ZMod 2)
      (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) ULift.moduleEquiv.symm.toModuleIso k ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℕ) k).mapIso
      (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).linearYonedaObjFunctor
        (ZMod 2) |>.mapIso ULift.moduleEquiv.toModuleIso)

private def topPairCohULiftIso (P : TopPair) (k : ℕ) :
    P.singularCohomology (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))
      (ZMod 2) (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) k ≅
    P.singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2))
      (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) k :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℕ) k).mapIso
      ((TauCeti.ChainComplex.linearYonedaFunctor (ZMod 2)
        (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2)))).mapIso
        (((SSetPair.chainComplexFunctor (ModuleCat.{0} (ZMod 2))).mapIso
          ULift.moduleEquiv.symm.toModuleIso).app (TopPair.toSSetPair.obj P)).op) ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} (ZMod 2)) (ComplexShape.up ℕ) k).mapIso
      (((P.singularChainComplex (ModuleCat.of (ZMod 2) (ZMod 2))).linearYonedaObjFunctor
        (ZMod 2)).mapIso ULift.moduleEquiv.toModuleIso)

/-- In universe `0`, `modTwoCohCard X k` agrees with `Nat.card` of `X.singularCohomology`. -/
theorem modTwoCohCard_eq_natCard (X : TopCat) (k : ℕ) :
    modTwoCohCard X k = Nat.card (X.singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) k) :=
  Nat.card_congr (topCatCohULiftIso X k).toLinearEquiv.toEquiv

/-- In universe `0`, `modTwoRelCohCard P k` agrees with `Nat.card` of `P.singularCohomology`. -/
theorem modTwoRelCohCard_eq_natCard (P : TopPair) (k : ℕ) :
    modTwoRelCohCard P k = Nat.card (P.singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) k) :=
  Nat.card_congr (topPairCohULiftIso P k).toLinearEquiv.toEquiv

/-- When `H^k(X; \mathbb{Z}_2)` is finite, its cardinality is strictly positive. -/
theorem modTwoCohCard_pos (X : TopCat.{w}) (k : ℕ)
    [Finite (X.singularCohomology (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)))
      (ZMod 2) (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) k)] :
    0 < modTwoCohCard X k := Nat.card_pos

/-- When `H^k(X; \mathbb{Z}_2)` (un-lifted) is finite on `X : TopCat`, `modTwoCohCard X k > 0`. -/
theorem modTwoCohCard_pos_of_finite (X : TopCat) (k : ℕ)
    (h : Finite (X.singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) k)) :
    0 < modTwoCohCard X k := by
  let _ := h; rw [modTwoCohCard_eq_natCard]; exact Nat.card_pos

/-- When `H^k(P; \mathbb{Z}_2)` is finite, its cardinality is strictly positive. -/
theorem modTwoRelCohCard_pos (P : TopPair.{w}) (k : ℕ)
    [Finite (P.singularCohomology (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)))
      (ZMod 2) (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) k)] :
    0 < modTwoRelCohCard P k := Nat.card_pos

private lemma natCard_dual_zmod_eq (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :
    Nat.card (Module.Dual (ZMod 2) V) = Nat.card V := by
  cases finite_or_infinite V with
  | inl _ =>
    let _ := Fintype.ofFinite V
    have : Finite (Module.Dual (ZMod 2) V) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let _ := Fintype.ofFinite (Module.Dual (ZMod 2) V)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) V),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := V), Subspace.dual_finrank_eq]
  | inr hinf =>
    have : Infinite (Module.Dual (ZMod 2) V) := by
      by_contra hnot; rw [not_infinite_iff_finite] at hnot; let _ := hnot
      have : Module.Finite (ZMod 2) V :=
        (Module.finite_dual_iff (ZMod 2)).1 Module.Finite.of_finite
      let b := Module.Free.chooseBasis (ZMod 2) V
      let _ := Module.Free.ChooseBasisIndex.fintype (ZMod 2) V
      have : Finite V := Finite.of_equiv _ b.equivFun.toEquiv.symm; exact hinf.false
    rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite]

/-- Poincaré duality cardinality symmetry $|H^k(M_6; \mathbb{Z}_2)| = |H^{6-k}(M_6; \mathbb{Z}_2)|$
for $k \le 6$ (Footnote 1). -/
theorem modTwoCohCard_poincare_symm (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆] (k : ℕ) (hk : k ≤ 6) :
    modTwoCohCard (TopCat.of M₆) k = modTwoCohCard (TopCat.of M₆) (6 - k) := by
  rw [modTwoCohCard_eq_natCard, modTwoCohCard_eq_natCard]
  have eDual := ((TopCat.of M₆).singularCohomologyDualEquiv (k := ZMod 2) (6 - k)).symm.toEquiv
  exact (Nat.card_congr (TopologicalSpace.poincareCapSubEquiv (ZMod 2) 6 M₆ hk).toEquiv).trans
    ((natCard_dual_zmod_eq _).symm.trans (Nat.card_congr eDual))

/-- Closed 6-space Poincaré normalization identity $N_{(M_6, \mathbb{Z}_2)}^2
|H^3(M_6; \mathbb{Z}_2)| = \chi_{(M_6, \mathbb{Z}_2)}^{-1}$ (Footnote 1, eqs. (3.10)–(3.12)). -/
theorem gaugingNorm6_sq_mul_mid (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆] :
    gaugingNorm6 (TopCat.of M₆) ^ 2 * (modTwoCohCard (TopCat.of M₆) 3 : ℚ) =
      (eulerCounterterm6 (TopCat.of M₆))⁻¹ := by
  simp only [gaugingNorm6, eulerCounterterm6, ← modTwoCohCard_poincare_symm M₆ 0 (by decide),
    ← modTwoCohCard_poincare_symm M₆ 1 (by decide), ← modTwoCohCard_poincare_symm M₆ 2 (by decide)]
  rw [div_pow, div_mul_eq_mul_div, inv_div]; congr 1 <;> ring

/-- Lefschetz duality cardinality symmetry $|H^k(P; \mathbb{Z}_2)| = |H^{6-k}(P.\mathrm{fst};
\mathbb{Z}_2)|$ for $k \le 6$. -/
theorem modTwoRelCohCard_lefschetz_symm (P : TopPair)
    (hP : TopPair.IsLefschetzDualityPair (ZMod 2) 6 P) (k : ℕ) (hk : k ≤ 6) :
    modTwoRelCohCard P k = modTwoCohCard P.fst (6 - k) := by
  rw [modTwoRelCohCard_eq_natCard, modTwoCohCard_eq_natCard]
  have eDual := (P.fst.singularCohomologyDualEquiv (k := ZMod 2) (6 - k)).symm.toEquiv
  exact (Nat.card_congr (hP.capRelToAbsEquiv (Nat.add_sub_of_le hk)).toEquiv).trans
    ((natCard_dual_zmod_eq _).symm.trans (Nat.card_congr eDual))

/-- Compact 6-pair Lefschetz normalization identity repairing Footnote 5:
$N_{(P; \mathbb{Z}_2)}^2 |H^3(P; \mathbb{Z}_2)| = \chi_{(P.\mathrm{fst}; \mathbb{Z}_2)}^{-1}
(N_{(P; \mathbb{Z}_2)} / N_{(P.\mathrm{fst}; \mathbb{Z}_2)})$. -/
theorem relGaugingNorm6_sq_mul_mid (P : TopPair)
    (hP : TopPair.IsLefschetzDualityPair (ZMod 2) 6 P)
    (hfin : ∀ k ≤ 6, Finite (P.fst.singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) k)) :
    relGaugingNorm6 P ^ 2 * (modTwoRelCohCard P 3 : ℚ) =
      (eulerCounterterm6 P.fst)⁻¹ * (relGaugingNorm6 P / gaugingNorm6 P.fst) := by
  have hb : ∀ k ≤ 6, (modTwoCohCard P.fst k : ℚ) ≠ 0 := fun k hk ↦
    Nat.cast_ne_zero.mpr (modTwoCohCard_pos_of_finite P.fst k (hfin k hk)).ne'
  have := hb 0 (by decide); have := hb 1 (by decide); have := hb 2 (by decide)
  have := hb 4 (by decide); have := hb 6 (by decide)
  simp only [relGaugingNorm6, gaugingNorm6, eulerCounterterm6,
    modTwoRelCohCard_lefschetz_symm P hP 0 (by decide),
    modTwoRelCohCard_lefschetz_symm P hP 1 (by decide),
    modTwoRelCohCard_lefschetz_symm P hP 2 (by decide),
    modTwoRelCohCard_lefschetz_symm P hP 3 (by decide)]
  field_simp

end Normalizations

/-! ## 2. Collar Suspension Isomorphism -/

section CollarSuspension

/-- The collar pair $([0,1] \times M, \{0,1\} \times M)$ for a topological space $M$ (eq. (3.19)).
-/
def collarPair (M : Type w) [TopologicalSpace M] : TopPair.{w} :=
  TopPair.ofSubset (X := TopCat.of (unitInterval × M)) {p : unitInterval × M | p.1 = 0 ∨ p.1 = 1}

private abbrev collarOpenSet (M : Type w) [TopologicalSpace M] :
    Set (TopCat.of (unitInterval × M)) :=
  {p : unitInterval × M | 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1}

private abbrev punctCollarSet (M : Type w) [TopologicalSpace M] :
    Set (TopCat.of (unitInterval × M)) :=
  {p : unitInterval × M | (p.1 : ℝ) ≠ 1 / 2}

private abbrev punctCollarPair (M : Type w) [TopologicalSpace M] : TopPair.{w} :=
  TopPair.ofSubset (punctCollarSet M)

private def ιCollar (M : Type w) [TopologicalSpace M] : collarPair M ⟶ punctCollarPair M :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun x ↦ ⟨x.1, x.2.elim (fun h ↦ by simp [h])
    (fun h ↦ by simp [h])⟩, by fun_prop⟩)

private def collarRetractCoord (t : ℝ) : ℝ := if t < 1 / 2 then 0 else 1

private lemma collarRetractCoord_mem_Icc (t : ℝ) : collarRetractCoord t ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [collarRetractCoord]; split_ifs <;> norm_num

private def collarRetractFun {M : Type w} [TopologicalSpace M]
    (x : (punctCollarPair M).snd) : (collarPair M).snd :=
  ⟨(⟨collarRetractCoord (x.1.1 : ℝ), collarRetractCoord_mem_Icc _⟩, x.1.2), by
    dsimp [collarRetractCoord]; split_ifs
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Subtype.ext rfl)⟩

private lemma continuous_collarRetractFun (M : Type w) [TopologicalSpace M] :
    Continuous (@collarRetractFun M _) := by
  rw [continuous_iff_continuousAt]; intro x
  let g0 : (punctCollarPair M).snd → (collarPair M).snd := fun y ↦ ⟨(0, y.1.2), Or.inl rfl⟩
  let g1 : (punctCollarPair M).snd → (collarPair M).snd := fun y ↦ ⟨(1, y.1.2), Or.inr rfl⟩
  have hc0 : Continuous g0 := Continuous.subtype_mk
    (Continuous.prodMk continuous_const (continuous_snd.comp continuous_subtype_val)) _
  have hc1 : Continuous g1 := Continuous.subtype_mk
    (Continuous.prodMk continuous_const (continuous_snd.comp continuous_subtype_val)) _
  by_cases hx : (x.1.1 : ℝ) < 1 / 2
  · have ho : IsOpen {y : (punctCollarPair M).snd | (y.1.1 : ℝ) < 1 / 2} :=
      isOpen_Iio.preimage (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    have hcon : ContinuousOn (@collarRetractFun M _)
        {y : (punctCollarPair M).snd | (y.1.1 : ℝ) < 1 / 2} :=
      hc0.continuousOn.congr fun y (hy : (y.1.1 : ℝ) < 1 / 2) ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          change collarRetractCoord (y.1.1 : ℝ) = 0
          simp [collarRetractCoord]; linarith
        · rfl
    exact hcon.continuousAt (ho.mem_nhds hx)
  · have ho : IsOpen {y : (punctCollarPair M).snd | 1 / 2 < (y.1.1 : ℝ)} :=
      isOpen_Ioi.preimage (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    have hcon : ContinuousOn (@collarRetractFun M _)
        {y : (punctCollarPair M).snd | 1 / 2 < (y.1.1 : ℝ)} :=
      hc1.continuousOn.congr fun y (hy : 1 / 2 < (y.1.1 : ℝ)) ↦ by
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          change collarRetractCoord (y.1.1 : ℝ) = 1
          simp [collarRetractCoord]; linarith
        · rfl
    exact hcon.continuousAt (ho.mem_nhds (lt_of_le_of_ne (not_lt.mp hx) x.2.symm))

private def collarHomotopyCoord (s t : unitInterval) : ℝ :=
  (1 - (s : ℝ)) * collarRetractCoord (t : ℝ) + (s : ℝ) * (t : ℝ)

private lemma collarHomotopyCoord_mem_Icc (s t : unitInterval) :
    collarHomotopyCoord s t ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [collarHomotopyCoord, collarRetractCoord]
  split_ifs <;> constructor <;> nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]

private lemma collarHomotopyCoord_ne_half (s t : unitInterval) (ht : (t : ℝ) ≠ 1 / 2) :
    collarHomotopyCoord s t ≠ 1 / 2 := by
  dsimp [collarHomotopyCoord, collarRetractCoord]
  split_ifs with h
  · have : (1 - (s : ℝ)) * 0 + (s : ℝ) * (t : ℝ) < 1 / 2 := by nlinarith [s.2.1, s.2.2, t.2.1]
    exact this.ne
  · have hgt : 1 / 2 < (t : ℝ) := lt_of_le_of_ne (not_lt.mp h) ht.symm
    have hge : 0 ≤ (s : ℝ) * ((t : ℝ) - 1 / 2) + (1 - (s : ℝ)) * (1 / 2) := by
      nlinarith [s.2.1, s.2.2]
    have hpos : (s : ℝ) * ((t : ℝ) - 1 / 2) + (1 - (s : ℝ)) * (1 / 2) > 0 := by
      by_cases hs : (s : ℝ) = 0
      · simp [hs]
      · have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm hs)
        nlinarith [s.2.2]
    linarith

private def collarSndHomotopyEquiv (M : Type w) [TopologicalSpace M] :
    ContinuousMap.HomotopyEquiv (collarPair M).snd (punctCollarPair M).snd where
  toFun := (TopPair.Hom.snd (ιCollar M)).hom
  invFun := ⟨collarRetractFun, continuous_collarRetractFun M⟩
  left_inv := ⟨{
    toFun := fun p ↦ p.2
    continuous_toFun := continuous_snd
    map_zero_left := fun x ↦ by
      rcases x with ⟨⟨t, m⟩, ht⟩; apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext
        rcases ht with h0 | h1
        · have h0' : (t : ℝ) = 0 := congrArg Subtype.val h0
          change (t : ℝ) = collarRetractCoord (t : ℝ)
          simp [collarRetractCoord, h0']
        · have h1' : (t : ℝ) = 1 := congrArg Subtype.val h1
          change (t : ℝ) = collarRetractCoord (t : ℝ)
          simp [collarRetractCoord, h1']; norm_num
      · rfl
    map_one_left := fun _ ↦ rfl }⟩
  right_inv := ⟨{
    toFun := fun p ↦ ⟨(⟨collarHomotopyCoord p.1 p.2.1.1,
      collarHomotopyCoord_mem_Icc p.1 p.2.1.1⟩, p.2.1.2),
      collarHomotopyCoord_ne_half p.1 p.2.1.1 p.2.2⟩
    continuous_toFun := by
      have hc0 : Continuous (fun p : unitInterval × (punctCollarPair M).snd ↦
          collarRetractCoord (p.2.1.1 : ℝ)) :=
        continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp ((continuous_collarRetractFun M).comp continuous_snd)))
      refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hc0).add
          ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
      · exact continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    map_zero_left := fun x ↦ by
      apply Subtype.ext; apply Prod.ext
      · apply Subtype.ext; simp [collarHomotopyCoord]; rfl
      · rfl
    map_one_left := fun x ↦ by
      apply Subtype.ext; apply Prod.ext <;> simp [collarHomotopyCoord] }⟩

private lemma isIso_singularCohomologyMap_ιCollar
    {k : Type*} [Ring k] (R M_coeff : ModuleCat.{w} k) [Linear k (ModuleCat.{w} k)]
    (M : Type w) [TopologicalSpace M] (m : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M_coeff) (ιCollar M) m) := by
  refine TopPair.isIso_singularCohomologyMap_of_forall_isIso (ιCollar M) (fun n ↦ ?_) (fun n ↦ ?_) m
  · have : IsIso (TopPair.Hom.fst (ιCollar M)) :=
      inferInstanceAs (IsIso (𝟙 (TopCat.of (unitInterval × M))))
    refine ⟨TopCat.singularCohomologyMap (inv (TopPair.Hom.fst (ιCollar M))) n, ?_, ?_⟩
    · rw [← TopCat.singularCohomologyMap_comp, IsIso.inv_hom_id, TopCat.singularCohomologyMap_id]
    · rw [← TopCat.singularCohomologyMap_comp, IsIso.hom_inv_id, TopCat.singularCohomologyMap_id]
  · exact (collarSndHomotopyEquiv M).isIso_singularCohomologyMap R k M_coeff n

private lemma isIso_singularCohomologyMap_excisionCollar
    {k : Type*} [Ring k] (R M_coeff : ModuleCat.{w} k) [Linear k (ModuleCat.{w} k)]
    (M : Type w) [TopologicalSpace M] (m : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M_coeff)
      (TopPair.excisionMap (collarOpenSet M) (punctCollarSet M)) m) := by
  refine TopPair.isIso_singularCohomologyMap_excisionMap R k M_coeff
    (collarOpenSet M) (punctCollarSet M) ?_ m
  have h1 : IsOpen (collarOpenSet M) :=
    isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst)
  have h2 : IsOpen (punctCollarSet M) :=
    isOpen_ne.preimage (continuous_subtype_val.comp continuous_fst)
  rw [h1.interior_eq, h2.interior_eq]; ext ⟨t, x⟩
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases h0 : (t : ℝ) = 0
  · exact Or.inr (by norm_num [h0])
  · by_cases h1 : (t : ℝ) = 1
    · exact Or.inr (by norm_num [h1])
    · exact Or.inl ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩

private def openCollarToReal (t : unitInterval) : ℝ :=
  ((t : ℝ) - 1 / 2) / ((t : ℝ) * (1 - (t : ℝ)))

private def realToOpenCollarVal (y : ℝ) : ℝ := 1 / 2 + y / (2 * (1 + √(1 + y ^ 2)))

private lemma realToOpenCollarVal_mem_Ioo (y : ℝ) :
    0 < realToOpenCollarVal y ∧ realToOpenCollarVal y < 1 := by
  dsimp [realToOpenCollarVal]
  have hs1 : 1 ≤ √(1 + y ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg y])
  have hden : 0 < 2 * (1 + √(1 + y ^ 2)) := by linarith
  have hy_lt : |y| < √(1 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg y) (lt_one_add (y ^ 2))
  rcases abs_lt.mp hy_lt with ⟨h1, h2⟩
  constructor
  · rw [show 1 / 2 + y / (2 * (1 + √(1 + y ^ 2))) =
        (1 + √(1 + y ^ 2) + y) / (2 * (1 + √(1 + y ^ 2))) by field_simp]
    exact div_pos (by linarith) hden
  · rw [← sub_pos, show 1 - (1 / 2 + y / (2 * (1 + √(1 + y ^ 2)))) =
        (1 + √(1 + y ^ 2) - y) / (2 * (1 + √(1 + y ^ 2))) by field_simp; ring]
    exact div_pos (by linarith) hden

private def openCollarHomeo (M : Type w) [TopologicalSpace M] :
    collarOpenSet M ≃ₜ M × ULift.{w} ℝ where
  toFun p := (p.1.2, ULift.up (openCollarToReal p.1.1))
  invFun q :=
    let y := q.2.down
    ⟨(⟨realToOpenCollarVal y,
        (realToOpenCollarVal_mem_Ioo y).1.le, (realToOpenCollarVal_mem_Ioo y).2.le⟩, q.1),
      realToOpenCollarVal_mem_Ioo y⟩
  left_inv p := by
    ext : 1
    · ext : 1
      · ext : 1
        rcases p with ⟨⟨⟨t, _⟩, m⟩, ht0, ht1⟩
        simp only [openCollarToReal, realToOpenCollarVal]
        set d : ℝ := t * (1 - t); have hd : 0 < d := mul_pos ht0 (sub_pos.mpr ht1)
        have hm : 0 < 1 / 2 - d := by dsimp [d]; nlinarith [sq_nonneg (t - 1 / 2)]
        have hsq : 1 + ((t - 1 / 2) / d) ^ 2 = ((1 / 2 - d) / d) ^ 2 := by
          field_simp; dsimp [d]; ring
        rw [hsq, Real.sqrt_sq (div_pos hm hd).le]; field_simp; dsimp [d]; ring
      · rfl
  right_inv q := by
    ext : 1
    · rfl
    · ext : 1; rcases q with ⟨m, ⟨y⟩⟩
      simp only [openCollarToReal, realToOpenCollarVal]
      set s : ℝ := √(1 + y ^ 2)
      have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith [sq_nonneg y])
      have h1s : (1 + s) ≠ 0 := by linarith
      have hssq : s ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
      have hprod : (1 / 2 + y / (2 * (1 + s))) * (1 - (1 / 2 + y / (2 * (1 + s)))) =
          1 / (2 * (1 + s)) := by
        have hnum : (1 + s + y) * (2 * (1 + s) - (1 + s + y)) = 2 * (1 + s) := by
          calc (1 + s + y) * (2 * (1 + s) - (1 + s + y)) = 1 + 2 * s + s ^ 2 - y ^ 2 := by ring
            _ = 2 * (1 + s) := by rw [hssq]; ring
        field_simp; exact hnum
      rw [hprod]; field_simp; ring
  continuous_toFun := by
    have ht : Continuous (fun p : collarOpenSet M ↦ (p.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    exact Continuous.prodMk (continuous_snd.comp continuous_subtype_val)
      (continuous_uliftUp.comp (Continuous.div (ht.sub continuous_const)
        (ht.mul (continuous_const.sub ht))
        fun p ↦ mul_ne_zero p.2.1.ne' (sub_pos.mpr p.2.2).ne'))
  continuous_invFun := by
    have hy : Continuous (fun q : M × ULift.{w} ℝ ↦ q.2.down) :=
      continuous_uliftDown.comp continuous_snd
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
      (continuous_const.add (Continuous.div hy (continuous_const.mul (continuous_const.add
        (Continuous.sqrt (continuous_const.add (hy.pow 2))))) fun q ↦ ?_)) _)
      continuous_fst) _
    change 2 * (1 + √(1 + q.2.down ^ 2)) ≠ 0
    have : 1 ≤ √(1 + q.2.down ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg q.2.down])
    linarith

private def openCollarPairIso (M : Type w) [TopologicalSpace M] :
    TopPair.interPair (collarOpenSet M) (punctCollarSet M) ≅
      TauCeti.prodThomPair M (ULift.{w} ℝ) :=
  TopPair.ofSubsetIso (openCollarHomeo M) fun p ↦ by
    change (p.1.1 : ℝ) ≠ 1 / 2 ↔ ULift.up (openCollarToReal p.1.1) ≠ 0
    have hd : (p.1.1 : ℝ) * (1 - (p.1.1 : ℝ)) ≠ 0 :=
      mul_ne_zero p.2.1.ne' (sub_pos.mpr p.2.2).ne'
    rw [show (0 : ULift.{w} ℝ) = ULift.up 0 from rfl, ULift.up_injective.ne_iff,
      openCollarToReal, div_ne_zero_iff, sub_ne_zero]
    exact ⟨fun h ↦ ⟨h, hd⟩, fun h ↦ h.1⟩

private def collarCohomologyProdThomIso
    {k : Type*} [Ring k] (R M_coeff : ModuleCat.{w} k) [Linear k (ModuleCat.{w} k)]
    (M : Type w) [TopologicalSpace M] (m : ℕ) :
    (collarPair M).singularCohomology R k M_coeff m ≅
      (TauCeti.prodThomPair M (ULift.{w} ℝ)).singularCohomology R k M_coeff m :=
  have := isIso_singularCohomologyMap_ιCollar R M_coeff M m
  have := isIso_singularCohomologyMap_excisionCollar R M_coeff M m
  (asIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M_coeff) (ιCollar M) m)).symm ≪≫
    asIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M_coeff)
      (TopPair.excisionMap (collarOpenSet M) (punctCollarSet M)) m) ≪≫
    (TopPair.singularCohomologyFunctor R k M_coeff m).mapIso (openCollarPairIso M).symm.op

private def uliftRealLinearEquiv : ULift.{w} ℝ ≃ₗ[ℝ] ℝ where
  toFun := ULift.down; invFun := ULift.up
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private theorem isZero_singularCohomology_collarPair_zero_aux
    {k : Type*} [CommRing k] (R M_coeff : ModuleCat.{w} k) [Linear k (ModuleCat.{w} k)]
    [Module.Projective k R] (M : Type w) [TopologicalSpace M] :
    IsZero ((collarPair M).singularCohomology R k M_coeff 0) := by
  have hdim : Module.finrank ℝ (ULift.{w} ℝ) = 1 :=
    uliftRealLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)
  exact (TauCeti.isZero_singularCohomology_prodThomPair R M_coeff M (ULift.{w} ℝ)
    (by omega : 0 < Module.finrank ℝ (ULift.{w} ℝ))).of_iso
    (collarCohomologyProdThomIso R M_coeff M 0)

/-- Degree-zero relative cohomology of the collar pair vanishes over any field `k`:
$H^0([0,1] \times M, \{0,1\} \times M; k) = 0$ (Footnote 6). -/
theorem isZero_singularCohomology_collarPair_zero (k : Type w) [Field k]
    (M : Type w) [TopologicalSpace M] :
    IsZero ((collarPair M).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 0) :=
  isZero_singularCohomology_collarPair_zero_aux (ModuleCat.of k k) (ModuleCat.of k k) M

private lemma moduleInjective_of_field (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    Module.Injective k V :=
  ⟨fun _ _ _ _ _ _ f hf g ↦
    let ⟨l, hl⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    ⟨g.comp l, fun x ↦ by simpa using congrArg g (LinearMap.congr_fun hl x)⟩⟩

private def collarSuspensionCohomologyEquivOfInjective
    {k : Type*} [Field k] (R M_coeff : ModuleCat.{w} k) [Injective M_coeff]
    (M : Type w) [TopologicalSpace M] (n : ℕ) :
    (collarPair M).singularCohomology R k M_coeff (n + 1) ≃ₗ[k]
      (TopCat.of M).singularCohomology R k M_coeff n :=
  have hdim : Module.finrank ℝ (ULift.{w} ℝ) = 1 :=
    uliftRealLinearEquiv.finrank_eq.trans (Module.finrank_self ℝ)
  (collarCohomologyProdThomIso R M_coeff M (n + 1)).toLinearEquiv.trans
    ((TauCeti.ChainComplex.kroneckerEquiv k
        ((TauCeti.prodThomPair M (ULift.{w} ℝ)).singularChainComplex R) M_coeff (n + 1)).trans
      ((Linear.homCongr k (TauCeti.prodThomPairSingularHomologyIso R M (ULift.{w} ℝ) n (n + 1)
          (by rw [hdim])) (Iso.refl M_coeff)).trans
        (TauCeti.ChainComplex.kroneckerEquiv k
          ((TopCat.toSSet.obj (TopCat.of M)).chainComplex R) M_coeff n).symm))

/-- **Collar suspension isomorphism** $H^{n+1}([0,1] \times M, \{0,1\} \times M; k) \simeq_k
H^n(M; k)$ over any field `k` and topological space `M` (eq. (3.19), Footnote 6). -/
@[no_expose]
def collarSuspensionCohomologyEquiv (k : Type w) [Field k]
    (M : Type w) [TopologicalSpace M] (n : ℕ) :
    (collarPair M).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (n + 1) ≃ₗ[k]
      (TopCat.of M).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  have : Module.Injective k k := moduleInjective_of_field k k
  have : Injective (ModuleCat.of k k) := Module.injective_object_of_injective_module k k
  collarSuspensionCohomologyEquivOfInjective (ModuleCat.of k k) (ModuleCat.of k k) M n

/-- $|H^0([0,1] \times M, \{0,1\} \times M; \mathbb{Z}_2)| = 1$ (Footnote 6). -/
@[simp]
theorem modTwoRelCohCard_collarPair_zero (M : Type w) [TopologicalSpace M] :
    modTwoRelCohCard (collarPair M) 0 = 1 := by
  have hid : (𝟙 ((collarPair M).singularCohomology
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) 0)) = 0 :=
    (isZero_singularCohomology_collarPair_zero_aux
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)))
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) M).eq_of_src _ _
  have : Subsingleton ((collarPair M).singularCohomology
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) 0) :=
    ⟨fun a b ↦ (ConcreteCategory.congr_hom hid a).trans (ConcreteCategory.congr_hom hid b).symm⟩
  exact Nat.card_unique

/-- $|H^{n+1}([0,1] \times M, \{0,1\} \times M; \mathbb{Z}_2)| = |H^n(M; \mathbb{Z}_2)|$
(Footnote 6). -/
@[simp]
theorem modTwoRelCohCard_collarPair_succ (M : Type w) [TopologicalSpace M] (n : ℕ) :
    modTwoRelCohCard (collarPair M) (n + 1) = modTwoCohCard (TopCat.of M) n := by
  have : Module.Injective (ZMod 2) (ULift.{w} (ZMod 2)) :=
    moduleInjective_of_field (ZMod 2) (ULift.{w} (ZMod 2))
  have : Injective (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) :=
    Module.injective_object_of_injective_module (ZMod 2) (ULift.{w} (ZMod 2))
  exact Nat.card_congr (collarSuspensionCohomologyEquivOfInjective
    (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2)))
    (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) M n).toEquiv

/-- On the collar pair $([0,1] \times M, \{0,1\} \times M)$, the relative 6d gauging normalization
reduces to the 5d gauging normalization $N_{(M, \mathbb{Z}_2)}$ (Footnote 6). -/
@[simp]
theorem relGaugingNorm6_collarPair (M : Type w) [TopologicalSpace M] :
    relGaugingNorm6 (collarPair M) = gaugingNorm5 (TopCat.of M) := by
  simp [relGaugingNorm6, gaugingNorm5]

end CollarSuspension

/-! ## 3. Closed-Manifold Mod-2 Quadratic Refinement Fourier Algebra & Coset Integration -/

section FourierAlgebra

/-- Multiplicative $\mathbb{Z}_2$ character $(-1)^x \in \mathbb{C}$ for $x \in \mathbb{Z}_2$. -/
def modTwoSign (x : ZMod 2) : ℂ := if x = 0 then 1 else -1

/-- `modTwoSign 0 = 1`. -/
@[simp] theorem modTwoSign_zero : modTwoSign 0 = 1 := rfl

/-- `modTwoSign 1 = -1`. -/
@[simp] theorem modTwoSign_one : modTwoSign 1 = -1 := rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · change n + 2 < 2 at hn; omega

/-- `modTwoSign (-x) = modTwoSign x` on $\mathbb{Z}_2$. -/
theorem modTwoSign_neg (x : ZMod 2) : modTwoSign (-x) = modTwoSign x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rfl

/-- `modTwoSign x ^ 2 = 1` on $\mathbb{Z}_2$. -/
@[simp] theorem modTwoSign_sq (x : ZMod 2) : modTwoSign x ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> norm_num

/-- `modTwoSign x * modTwoSign x = 1` on $\mathbb{Z}_2$. -/
@[simp] theorem modTwoSign_mul_self (x : ZMod 2) : modTwoSign x * modTwoSign x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> norm_num

/-- Multiplicativity of `modTwoSign`: $(-1)^{x + y} = (-1)^x (-1)^y$ on $\mathbb{Z}_2$. -/
theorem modTwoSign_add (x y : ZMod 2) : modTwoSign (x + y) = modTwoSign x * modTwoSign y := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> simp [h2]

private lemma sum_modTwoSign_addHom_ne_zero {A : Type*} [AddCommGroup A] [Fintype A]
    {φ : A →+ ZMod 2} (hφ : φ ≠ 0) : ∑ a : A, modTwoSign (φ a) = 0 := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : A, φ a₀ ≠ 0 := by
    by_contra h; push Not at h; exact hφ (AddMonoidHom.ext h)
  have ha₀1 : φ a₀ = 1 := (zmod2_eq_zero_or_one (φ a₀)).resolve_left ha₀
  have hshift : ∑ a : A, modTwoSign (φ a) = ∑ a : A, modTwoSign (φ (a + a₀)) :=
    (Fintype.sum_equiv (Equiv.addRight a₀) _ _ fun _ ↦ rfl).symm
  have hneg : ∑ a : A, modTwoSign (φ a) = - ∑ a : A, modTwoSign (φ a) := by
    conv_lhs => rw [hshift]
    simp only [map_add, ha₀1, modTwoSign_add, modTwoSign_one, mul_neg_one, Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * ∑ a : A, modTwoSign (φ a) = 0 := by rw [two_mul]; nth_rw 2 [hneg]; ring
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Character orthogonality for a nondegenerate bilinear form $B$ on a finite $\mathbb{Z}_2$-module:
$\sum_{y \in V} (-1)^{B(x, y)} = |V| \delta_{x, 0}$. -/
theorem sum_modTwoSign_bilin_eq_ite {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [DecidableEq V] {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.Nondegenerate) (x : V) :
    ∑ y : V, modTwoSign (B x y) = if x = 0 then (Fintype.card V : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [hx, ite_false]
    exact sum_modTwoSign_addHom_ne_zero (φ := (B x).toAddMonoidHom)
      fun h ↦ hx (hB.1 x fun y ↦ DFunLike.congr_fun h y)

section Operators

/-- SPT stacking operator $\tau$: $(\tau Z)(C) = Z(C) (-1)^{q(C)}$ (eq. (3.18)). -/
def stackSptOp {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C : V) : ℂ :=
  Z C * modTwoSign (q C)

/-- Stacking twice with the mod-2 quadratic SPT is the identity: $\tau^2 Z = Z$. -/
@[simp] theorem stackSptOp_comp_stackSptOp {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) : stackSptOp q (stackSptOp q Z) = Z := by
  ext C; simp [stackSptOp, mul_assoc]

private lemma stackSptOp_smul {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (q : QuadraticForm (ZMod 2) V) (a : ℂ) (Z : V → ℂ) :
    stackSptOp q (a • Z) = a • stackSptOp q Z := by
  ext C; simp [stackSptOp, mul_assoc]

private lemma polar_add_three_zmod {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (q : QuadraticForm (ZMod 2) V) {B : LinearMap.BilinForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (x y z : V) :
    q (x + y + z) = q x + q y + q z + B x y + B x z + B y z := by
  rw [QuadraticMap.map_add q (x + y) z, hq (x + y) z, QuadraticMap.map_add q x y, hq x y,
    map_add, LinearMap.add_apply]; ring

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- Topological gauging operator $\sigma$: $(\sigma Z)(C) = N \sum_{c \in V} Z(c) (-1)^{B(c, C)}$
(eq. (3.7)). -/
def gaugeOp (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ) (Z : V → ℂ) (C : V) : ℂ :=
  N * ∑ c : V, Z c * modTwoSign (B c C)

/-- Twisted gauging operator $\tau\sigma$: stack with $q$, then gauge with $(B, N)$ (eq. (3.19)). -/
def twistedGaugeOp (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C : V) : ℂ :=
  N * ∑ c : V, Z c * modTwoSign (q c + B c C)

/-- Gauge-then-stack operator $\sigma\tau$: gauge with $(B, N)$, then stack with $q$ (eq. (3.21)).
-/
def gaugeStackOp (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) (C : V) : ℂ :=
  N * ∑ c : V, Z c * modTwoSign (B c C + q C)

/-- Arf–Kervaire partition function $\mathcal{Z}_Y = N \sum_{c \in V} (-1)^{q(c)}$ (eq. (3.28)). -/
def arfKervairePartition (N : ℂ) (q : QuadraticForm (ZMod 2) V) : ℂ :=
  N * ∑ c : V, modTwoSign (q c)

/-- `twistedGaugeOp B N q Z` equals `gaugeOp B N (stackSptOp q Z)`. -/
@[simp] theorem twistedGaugeOp_eq_gaugeOp_stackSptOp (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) :
    twistedGaugeOp B N q Z = gaugeOp B N (stackSptOp q Z) := by
  ext C; simp only [twistedGaugeOp, gaugeOp, stackSptOp, modTwoSign_add, mul_assoc]

/-- `gaugeStackOp B N q Z` equals `stackSptOp q (gaugeOp B N Z)`. -/
@[simp] theorem gaugeStackOp_eq_stackSptOp_gaugeOp (B : LinearMap.BilinForm (ZMod 2) V) (N : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) :
    gaugeStackOp B N q Z = stackSptOp q (gaugeOp B N Z) := by
  ext C
  simp only [gaugeStackOp, stackSptOp, gaugeOp, modTwoSign_add, ← mul_assoc, ← Finset.sum_mul]

private lemma zmod_add_self_eq_zero (x : ZMod 2) : x + x = 0 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rfl

private lemma module_zmod_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x]; change (0 : ZMod 2) • x = 0; simp

/-- Squaring the gauging operator yields $\sigma^2 Z = N^2 |V| \cdot Z$ (eqs. (3.9)–(3.10)). -/
theorem gaugeOp_comp_gaugeOp {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (N : ℂ) (Z : V → ℂ) :
    gaugeOp B N (gaugeOp B N Z) = (N ^ 2 * (Fintype.card V : ℂ)) • Z := by
  classical
  ext C; simp only [gaugeOp, Pi.smul_apply, smul_eq_mul]
  have hsum : ∀ c₁ : V, ∑ c₂ : V, modTwoSign (B (c₁ + C) c₂) =
      if c₁ = C then (Fintype.card V : ℂ) else 0 := fun c₁ ↦ by
    rw [sum_modTwoSign_bilin_eq_ite hB (c₁ + C)]
    have hiff : c₁ + C = 0 ↔ c₁ = C := ⟨fun h ↦ by
      have : c₁ + C + C = 0 + C := congrArg (· + C) h
      rwa [add_assoc, module_zmod_add_self C, add_zero, zero_add] at this,
      fun h ↦ by subst h; exact module_zmod_add_self _⟩
    simp [hiff]
  calc
    N * ∑ c₂ : V, (N * ∑ c₁ : V, Z c₁ * modTwoSign (B c₁ c₂)) * modTwoSign (B c₂ C)
      = N ^ 2 * ∑ c₁ : V, Z c₁ * ∑ c₂ : V, modTwoSign (B (c₁ + C) c₂) := by
          simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
          rw [map_add, LinearMap.add_apply, hBsymm.eq C c₂, modTwoSign_add]; ring
    _ = (N ^ 2 * (Fintype.card V : ℂ)) * Z C := by
          simp_rw [hsum, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

private lemma card_coh3_eq (M₆ : Type) [TopologicalSpace M₆]
    [Fintype ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)] :
    (Fintype.card ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3) : ℂ) =
      (modTwoCohCard (TopCat.of M₆) 3 : ℂ) := by
  rw [← Nat.card_eq_fintype_card, ← modTwoCohCard_eq_natCard]

/-- Closed 6-manifold specialization of `gaugeOp_comp_gaugeOp`: gauging twice with
$N = N_{(M_6, \mathbb{Z}_2)}$ gives $\sigma^2 Z = \chi_{(M_6, \mathbb{Z}_2)}^{-1} \cdot Z$
(eq. (3.12)). -/
theorem gaugeOp_comp_gaugeOp_manifold6 (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆]
    [Fintype ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)]
    {B : LinearMap.BilinForm (ZMod 2) ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)}
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm)
    (Z : (TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3 → ℂ) :
    gaugeOp B (gaugingNorm6 (TopCat.of M₆) : ℂ)
        (gaugeOp B (gaugingNorm6 (TopCat.of M₆) : ℂ) Z) =
      (eulerCounterterm6 (TopCat.of M₆) : ℂ)⁻¹ • Z := by
  rw [gaugeOp_comp_gaugeOp hB hBsymm, card_coh3_eq]
  have hid : (gaugingNorm6 (TopCat.of M₆) : ℂ) ^ 2 * (modTwoCohCard (TopCat.of M₆) 3 : ℂ) =
      (eulerCounterterm6 (TopCat.of M₆) : ℂ)⁻¹ := by
    exact_mod_cast gaugingNorm6_sq_mul_mid M₆
  rw [hid]

/-- $(\sigma\tau)(\tau\sigma) Z = N^2 |V| \cdot Z$ (eq. (3.25)). -/
theorem gaugeStackOp_comp_twistedGaugeOp {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (N : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) :
    gaugeStackOp B N q (twistedGaugeOp B N q Z) = (N ^ 2 * (Fintype.card V : ℂ)) • Z := by
  rw [gaugeStackOp_eq_stackSptOp_gaugeOp, twistedGaugeOp_eq_gaugeOp_stackSptOp,
    gaugeOp_comp_gaugeOp hB hBsymm, stackSptOp_smul, stackSptOp_comp_stackSptOp]

/-- $(\tau\sigma)(\sigma\tau) Z = N^2 |V| \cdot Z$ (eq. (3.25)). -/
theorem twistedGaugeOp_comp_gaugeStackOp {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.Nondegenerate) (hBsymm : B.IsSymm) (N : ℂ)
    (q : QuadraticForm (ZMod 2) V) (Z : V → ℂ) :
    twistedGaugeOp B N q (gaugeStackOp B N q Z) = (N ^ 2 * (Fintype.card V : ℂ)) • Z := by
  rw [twistedGaugeOp_eq_gaugeOp_stackSptOp, gaugeStackOp_eq_stackSptOp_gaugeOp,
    stackSptOp_comp_stackSptOp, gaugeOp_comp_gaugeOp hB hBsymm]

private lemma sum_modTwoSign_quad_shift (q : QuadraticForm (ZMod 2) V) (c₁ C : V) :
    ∑ c₂ : V, modTwoSign (q (c₁ + c₂ + C)) = ∑ c : V, modTwoSign (q c) := by
  have heq : (fun c₂ : V ↦ modTwoSign (q (c₁ + c₂ + C))) =
      (fun c₂ : V ↦ modTwoSign (q ((c₁ + C) + c₂))) := by ext c₂; rw [add_right_comm]
  rw [heq]; exact Fintype.sum_equiv (Equiv.addLeft (c₁ + C)) _ _ fun _ ↦ rfl

/-- Squaring twisted gauging gives $(\tau\sigma)^2 Z = \mathcal{Z}_Y \cdot (\sigma\tau) Z$
(eq. (3.27)). -/
theorem twistedGaugeOp_comp_twistedGaugeOp {B : LinearMap.BilinForm (ZMod 2) V}
    {q : QuadraticForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y)
    (N : ℂ) (Z : V → ℂ) :
    twistedGaugeOp B N q (twistedGaugeOp B N q Z) =
      arfKervairePartition N q • gaugeStackOp B N q Z := by
  ext C; simp only [twistedGaugeOp, gaugeStackOp, arfKervairePartition, Pi.smul_apply, smul_eq_mul]
  calc
    N * ∑ c₂ : V, (N * ∑ c₁ : V, Z c₁ * modTwoSign (q c₁ + B c₁ c₂)) *
        modTwoSign (q c₂ + B c₂ C)
      = N ^ 2 * ∑ c₁ : V, Z c₁ * modTwoSign (B c₁ C + q C) *
          ∑ c₂ : V, modTwoSign (q (c₁ + c₂ + C)) := by
          simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
          have hexp : modTwoSign (B c₁ C + q C) * modTwoSign (q (c₁ + c₂ + C)) =
              modTwoSign (q c₁) * modTwoSign (B c₁ c₂) * modTwoSign (q c₂ + B c₂ C) := by
            rw [← modTwoSign_add (q c₁), ← modTwoSign_add, ← modTwoSign_add]; congr 1
            rw [polar_add_three_zmod q hq c₁ c₂ C]
            calc B c₁ C + q C + (q c₁ + q c₂ + q C + B c₁ c₂ + B c₁ C + B c₂ C)
                = q c₁ + B c₁ c₂ + (q c₂ + B c₂ C) + (B c₁ C + B c₁ C) + (q C + q C) := by ring
              _ = q c₁ + B c₁ c₂ + (q c₂ + B c₂ C) := by
                rw [zmod_add_self_eq_zero, zmod_add_self_eq_zero, add_zero, add_zero]
          rw [modTwoSign_add (q c₁), ← mul_assoc _ (modTwoSign (q c₁)),
            mul_assoc _ _ (modTwoSign (B c₁ c₂)),
            mul_assoc _ (modTwoSign (q c₁) * modTwoSign (B c₁ c₂)), ← hexp]; ring
    _ = (N * ∑ c : V, modTwoSign (q c)) * (N * ∑ c₁ : V, Z c₁ * modTwoSign (B c₁ C + q C)) := by
          simp_rw [sum_modTwoSign_quad_shift q _ C, ← Finset.sum_mul]
          rw [mul_comm (∑ c₁ : V, _)]; ring

/-- Squaring gauge-then-stack gives $(\sigma\tau)^2 Z = \mathcal{Z}_Y \cdot (\tau\sigma) Z$
(eq. (3.30)). -/
theorem gaugeStackOp_comp_gaugeStackOp {B : LinearMap.BilinForm (ZMod 2) V}
    {q : QuadraticForm (ZMod 2) V} (hq : ∀ x y, QuadraticMap.polar q x y = B x y)
    (N : ℂ) (Z : V → ℂ) :
    gaugeStackOp B N q (gaugeStackOp B N q Z) =
      arfKervairePartition N q • twistedGaugeOp B N q Z := by
  have h := congrArg (stackSptOp q) (twistedGaugeOp_comp_twistedGaugeOp hq N (stackSptOp q Z))
  simpa [stackSptOp_smul] using h

/-- Squaring the Arf–Kervaire partition function gives $\mathcal{Z}_Y^2 = N^2 |V|$. -/
theorem arfKervairePartition_sq {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.Nondegenerate) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ) :
    arfKervairePartition N q ^ 2 = N ^ 2 * (Fintype.card V : ℂ) := by
  classical
  simp only [arfKervairePartition]
  have hsum : ∀ y : V, ∑ x : V, modTwoSign (B x y) =
      if y = 0 then (Fintype.card V : ℂ) else 0 := fun y ↦ by
    by_cases hy : y = 0
    · subst hy; simp
    · simp only [hy, ite_false]
      exact sum_modTwoSign_addHom_ne_zero (φ := (B.flip y).toAddMonoidHom)
        fun h ↦ hy (hB.2 y fun x ↦ DFunLike.congr_fun h x)
  calc
    (N * ∑ x : V, modTwoSign (q x)) ^ 2
      = N ^ 2 * ∑ x : V, ∑ y : V, modTwoSign (q x + q (x + y)) := by
          rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum, ← Fintype.sum_equiv (Equiv.addLeft x)
            (fun y ↦ modTwoSign (q x) * modTwoSign (q (x + y)))
            (fun z ↦ modTwoSign (q x) * modTwoSign (q z)) fun _ ↦ rfl]
          exact Finset.sum_congr rfl fun y _ ↦ (modTwoSign_add _ _).symm
    _ = N ^ 2 * ∑ y : V, modTwoSign (q y) * ∑ x : V, modTwoSign (B x y) := by
          rw [Finset.sum_comm]; refine congr_arg (N ^ 2 * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hqxy : q x + q (x + y) = q y + B x y := by
            rw [QuadraticMap.map_add q x y, hq x y]
            calc q x + (q x + q y + B x y) = q y + B x y + (q x + q x) := by ring
              _ = q y + B x y := by rw [zmod_add_self_eq_zero, add_zero]
          rw [hqxy, modTwoSign_add]
    _ = N ^ 2 * (Fintype.card V : ℂ) := by simp [hsum]

/-- Closed 6-manifold specialization of `arfKervairePartition_sq`:
$\mathcal{Z}_{Y, M_6}^2 = \chi_{(M_6, \mathbb{Z}_2)}^{-1}$. -/
theorem arfKervairePartition_sq_manifold6 (M₆ : Type) [TopologicalSpace M₆]
    [TopologicalSpace.IsPoincareDualitySpace (ZMod 2) 6 M₆]
    [Fintype ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)]
    {B : LinearMap.BilinForm (ZMod 2) ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)}
    (hB : B.Nondegenerate)
    {q : QuadraticForm (ZMod 2) ((TopCat.of M₆).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) 3)}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) :
    arfKervairePartition (gaugingNorm6 (TopCat.of M₆) : ℂ) q ^ 2 =
      (eulerCounterterm6 (TopCat.of M₆) : ℂ)⁻¹ := by
  rw [arfKervairePartition_sq hB hq, card_coh3_eq]
  exact_mod_cast gaugingNorm6_sq_mul_mid M₆

/-- Triality order-3 identity $(\tau\sigma)^3 Z = N^2 |V| \mathcal{Z}_Y \cdot Z$ (eq. (3.32)). -/
theorem twistedGaugeOp_pow_three {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.Nondegenerate) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ) (Z : V → ℂ) :
    twistedGaugeOp B N q (twistedGaugeOp B N q (twistedGaugeOp B N q Z)) =
      (N ^ 2 * (Fintype.card V : ℂ) * arfKervairePartition N q) • Z := by
  have hBsymm : B.IsSymm := ⟨fun x y ↦ by rw [← hq x y, ← hq y x, QuadraticMap.polar_comm]⟩
  rw [twistedGaugeOp_comp_twistedGaugeOp hq, gaugeStackOp_comp_twistedGaugeOp hB hBsymm,
    smul_smul, mul_comm]

/-- Opposite triality order-3 identity $(\sigma\tau)^3 Z = N^2 |V| \mathcal{Z}_Y \cdot Z$
(eq. (3.32)). -/
theorem gaugeStackOp_pow_three {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.Nondegenerate) {q : QuadraticForm (ZMod 2) V}
    (hq : ∀ x y, QuadraticMap.polar q x y = B x y) (N : ℂ) (Z : V → ℂ) :
    gaugeStackOp B N q (gaugeStackOp B N q (gaugeStackOp B N q Z)) =
      (N ^ 2 * (Fintype.card V : ℂ) * arfKervairePartition N q) • Z := by
  have hBsymm : B.IsSymm := ⟨fun x y ↦ by rw [← hq x y, ← hq y x, QuadraticMap.polar_comm]⟩
  rw [gaugeStackOp_comp_gaugeStackOp hq, twistedGaugeOp_comp_gaugeStackOp hB hBsymm,
    smul_smul, mul_comm]

end Operators

/-- Coset integration-out identity: when $j : V \to U$ and $T : V \to W$ share the same kernel and
$B : W \to V \to \mathbb{Z}_2$ is left-separating ($\ker B = \perp$), integrating out $c_2 \in V$
forces $c_1 \in c_0 + \ker T$, producing $|V| \cdot |\ker T| \cdot f(j(c_0))$. -/
theorem sum_coset_integration_out
    {V U W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup W] [Module (ZMod 2) W]
    (j : V →ₗ[ZMod 2] U) (T : V →ₗ[ZMod 2] W)
    (hker : LinearMap.ker T = LinearMap.ker j)
    (B : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
    (hB : B.SeparatingLeft)
    (f : U → ℂ) (c₀ : V) :
    ∑ c₁ : V, ∑ c₂ : V,
      f (j c₁) * modTwoSign (B (T c₁) c₂ + B (T c₀) c₂) =
      (Fintype.card V : ℂ) * (Nat.card (LinearMap.ker T) : ℂ) * f (j c₀) := by
  classical
  have hinner : ∀ c₁ : V, ∑ c₂ : V, modTwoSign (B (T c₁) c₂ + B (T c₀) c₂) =
      if c₁ - c₀ ∈ LinearMap.ker T then (Fintype.card V : ℂ) else 0 := fun c₁ ↦ by
    have heq : ∀ c₂ : V, B (T c₁) c₂ + B (T c₀) c₂ = B (T (c₁ - c₀)) c₂ := fun c₂ ↦ by
      rw [map_sub, map_sub, LinearMap.sub_apply, sub_eq_add_neg]
      rcases zmod2_eq_zero_or_one (B (T c₀) c₂) with h | h <;> simp [h]
    simp_rw [heq]
    by_cases hc : c₁ - c₀ ∈ LinearMap.ker T
    · rw [LinearMap.mem_ker] at hc; simp [hc, LinearMap.mem_ker.mpr hc]
    · simp only [hc, ite_false]
      refine sum_modTwoSign_addHom_ne_zero (φ := (B (T (c₁ - c₀))).toAddMonoidHom) fun h ↦
        hc (LinearMap.mem_ker.mpr (hB (T (c₁ - c₀)) fun c₂ ↦ DFunLike.congr_fun h c₂))
  calc
    ∑ c₁ : V, ∑ c₂ : V, f (j c₁) * modTwoSign (B (T c₁) c₂ + B (T c₀) c₂)
      = ∑ c₁ : V, if c₁ - c₀ ∈ LinearMap.ker T then (Fintype.card V : ℂ) * f (j c₀) else 0 := by
          refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
          rw [← Finset.mul_sum, hinner c₁]
          split_ifs with hc
          · rw [hker, LinearMap.mem_ker, map_sub, sub_eq_zero] at hc; rw [hc, mul_comm]
          · simp
    _ = (Fintype.card V : ℂ) * (Nat.card (LinearMap.ker T) : ℂ) * f (j c₀) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun c₁ : V ↦ c₁ - c₀ ∈ LinearMap.ker T)).card =
              Nat.card (LinearMap.ker T) := by
            rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun ⟨c₁, hc⟩ ↦ ⟨c₁ - c₀, (Finset.mem_filter.mp hc).2⟩
                invFun := fun ⟨k, hk⟩ ↦
                  ⟨k + c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩⟩
                left_inv := fun ⟨c₁, _⟩ ↦ Subtype.ext (sub_add_cancel c₁ c₀)
                right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (add_sub_cancel_right k c₀) }
          rw [hcard]; ring

/-- Variant of `sum_coset_integration_out` for a pairing `B : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2`
with trivial right kernel (`B.SeparatingRight`). -/
theorem sum_coset_integration_out_right
    {V U W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup W] [Module (ZMod 2) W]
    (j : V →ₗ[ZMod 2] U) (T : V →ₗ[ZMod 2] W)
    (hker : LinearMap.ker T = LinearMap.ker j)
    (B : V →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2)
    (hB : B.SeparatingRight)
    (f : U → ℂ) (c₀ : V) :
    ∑ c₁ : V, ∑ c₂ : V,
      f (j c₁) * modTwoSign (B c₂ (T c₁) + B c₂ (T c₀)) =
      (Fintype.card V : ℂ) * (Nat.card (LinearMap.ker T) : ℂ) * f (j c₀) :=
  sum_coset_integration_out j T hker B.flip (fun w hw ↦ hB w hw) f c₀

end FourierAlgebra

end Papers.arxiv_2411_09674
