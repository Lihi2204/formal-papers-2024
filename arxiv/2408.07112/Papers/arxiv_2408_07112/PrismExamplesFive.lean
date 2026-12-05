module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Volume
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Voronoi
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Papers.arxiv_2408_07112.DiscreteLogMatrix
public import Papers.arxiv_2408_07112.PrimePowerFamily
public import Papers.arxiv_2408_07112.PrismDefs
public import Papers.arxiv_2408_07112.GeneralizedPrisms
public import Papers.arxiv_2408_07112.PrismExamplesFour
public import Papers.arxiv_2408_07112.PrismFivePolytope
public import Papers.arxiv_2408_07112.PrismFiveDecomp
public import Papers.arxiv_2408_07112.PrismCoverage

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Five-Dimensional Voronoi Cross-Section, Polytope Equivalence, Volume, and Coverage

Formalization of Example 4.2 ($n = 5$) from Section 4 ("Generalized prisms") of Jan Kristian
Haugland, *"A generalization of the hexastix arrangement to higher dimensions"*,
`arXiv:2408.07112v1`, verified under standard Lean axioms:

1. **Concrete `ZMod 5` primitive-root anchor family**: `finEquivZMod5`,
   `zmodFivePrimitiveRoot`, and `fiveDimAnchor`, with explicit coordinate identity
   `8 * u^{(i)}_j = (0, 1, 3, -1, -3)_{(j - i) mod 5}`.
2. **Cross-section = extended-cyclic polytope & Voronoi containment**:
   `unclippedPrismCrossSection_five_eq_polytope`, `prismFivePolytope_subset_voronoiCell`,
   `prismCrossSection_five_eq_polytope`, `prismCrossSection_five_eq_convexHull`, and
   `extremePoints_prismCrossSection_five_eq`.
3. **Hypervolume and 5-space coverage**: exact face-simplex volume `volume_prismFiveFaceSimplex`,
   polytope volume `volume_prismFivePolytope` (`(8093125 / 330355584) * Real.sqrt 5`),
   cross-section volume `volume_prismCrossSection_five_eq`, the coverage formula identity
   `coverageFormula_prismCrossSection_five_eq`, and the asymptotic ball coverage density theorem
   `hasAsymptoticBallDensity_five` (`40465625 / 55059264`).

## Main declarations

* `Papers.arxiv_2408_07112.finEquivZMod5`,
  `Papers.arxiv_2408_07112.zmodFivePrimitiveRoot`,
  `Papers.arxiv_2408_07112.zmodFivePrimitiveRoot_zpowers`,
  `Papers.arxiv_2408_07112.fiveDimAnchor`,
  `Papers.arxiv_2408_07112.coe_eight_mul_fiveDimAnchor_apply`
* `Papers.arxiv_2408_07112.unclippedPrismCrossSection_five_eq_polytope`,
  `Papers.arxiv_2408_07112.prismFivePolytope_subset_voronoiCell`,
  `Papers.arxiv_2408_07112.prismCrossSection_five_eq_polytope`,
  `Papers.arxiv_2408_07112.prismCrossSection_five_eq_convexHull`,
  `Papers.arxiv_2408_07112.extremePoints_prismCrossSection_five_eq`
* `Papers.arxiv_2408_07112.prismFiveSimplexMatInt`,
  `Papers.arxiv_2408_07112.prismFiveSimplexDetInt`,
  `Papers.arxiv_2408_07112.volume_prismFiveFaceSimplex`,
  `Papers.arxiv_2408_07112.volume_prismFivePolytope`,
  `Papers.arxiv_2408_07112.volume_prismCrossSection_five_eq`,
  `Papers.arxiv_2408_07112.coverageFormula_prismCrossSection_five_eq`,
  `Papers.arxiv_2408_07112.hasAsymptoticBallDensity_five`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`), Section 4 ("Generalized
  prisms"), Example 4.2 ($n = 5$):
  - Explicit `ZMod 5` primitive-root family and halfspace polytope equivalence:
    `fiveDimAnchor`, `unclippedPrismCrossSection_five_eq_polytope`,
    `prismFivePolytope_subset_voronoiCell`, `prismCrossSection_five_eq_polytope`.
  - Polytope hypervolume $\frac{8{,}093{,}125}{330{,}355{,}584}\sqrt{5}$ and 5-space coverage
    $\frac{40{,}465{,}625}{55{,}059{,}264}$: `volume_prismFivePolytope`,
    `volume_prismCrossSection_five_eq`, `coverageFormula_prismCrossSection_five_eq`,
    `hasAsymptoticBallDensity_five`.
-/

public section

namespace Papers.arxiv_2408_07112

open Finset MeasureTheory Module Submodule
open scoped EuclideanSpace Pointwise RealInnerProductSpace

/-! ### 1. Concrete `ZMod 5` primitive-root anchor family -/

section FiveDimAnchor

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Canonical enumeration `0 ↦ 0, …, 4 ↦ 4` of `ZMod 5`. -/
def finEquivZMod5 : Fin (Fintype.card (ZMod 5)) ≃ ZMod 5 := finCongr (ZMod.card 5)

/-- Definitional unfolding of `finEquivZMod5`. -/
theorem finEquivZMod5_def :
    (finEquivZMod5 : Fin (Fintype.card (ZMod 5)) → ZMod 5) =
      fun i : Fin (Fintype.card (ZMod 5)) ↦ ((i : ℕ) : ZMod 5) := by
  ext i; exact (ZMod.natCast_zmod_val (finEquivZMod5 i)).symm

/-- Evaluation of `finEquivZMod5` as a natural-number cast into `ZMod 5`. -/
@[simp, grind =]
theorem finEquivZMod5_apply (i : Fin (Fintype.card (ZMod 5))) :
    finEquivZMod5 i = ((i : ℕ) : ZMod 5) := congrFun finEquivZMod5_def i

/-- Primitive root `2 ∈ (ZMod 5)ˣ` generating `(ZMod 5)ˣ`. -/
def zmodFivePrimitiveRoot : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide)

/-- Definitional unfolding of `zmodFivePrimitiveRoot`. -/
theorem zmodFivePrimitiveRoot_def :
    zmodFivePrimitiveRoot = Units.mk0 (2 : ZMod 5) (by decide) := by rfl

/-- Underlying value of `zmodFivePrimitiveRoot` in `ZMod 5`. -/
@[simp, grind =]
theorem val_zmodFivePrimitiveRoot : (zmodFivePrimitiveRoot : ZMod 5) = 2 := by rfl

/-- `zmodFivePrimitiveRoot` generates `(ZMod 5)ˣ`. -/
theorem zmodFivePrimitiveRoot_zpowers : Subgroup.zpowers zmodFivePrimitiveRoot = ⊤ := by
  have hu : ∀ u : (ZMod 5)ˣ, ∃ k : Fin 4, zmodFivePrimitiveRoot ^ (k : ℕ) = u := by decide
  rw [eq_top_iff]; intro u _; obtain ⟨k, hk⟩ := hu u
  exact ⟨(k : ℕ), by simpa using hk⟩

/-- Concrete optimal anchor family in `H_5` over `ZMod 5` with primitive root `2`. -/
noncomputable def fiveDimAnchor (i : Fin 6) : Euclidean.zeroSumHyperplane 5 :=
  ⟨WithLp.toLp 2 fun j : Fin 6 ↦
      primePowerAnchorFun finEquivZMod5 zmodFivePrimitiveRoot zmodFivePrimitiveRoot_zpowers
        (i.cast (congrArg (· + 1) (ZMod.card 5).symm))
        (j.cast (congrArg (· + 1) (ZMod.card 5).symm)), by
    rw [Euclidean.mem_zeroSumHyperplane_iff]
    let e := finCongr (congrArg (· + 1) (ZMod.card 5).symm)
    change ∑ j : Fin 6, primePowerAnchorFun finEquivZMod5 zmodFivePrimitiveRoot
      zmodFivePrimitiveRoot_zpowers (e i) (e j) = 0
    rw [Equiv.sum_comp e (fun r ↦ primePowerAnchorFun finEquivZMod5 zmodFivePrimitiveRoot
      zmodFivePrimitiveRoot_zpowers (e i) r)]
    exact sum_primePowerAnchorFun_eq_zero finEquivZMod5 zmodFivePrimitiveRoot
      zmodFivePrimitiveRoot_zpowers (e i)⟩

/-- Definitional unfolding of `fiveDimAnchor`. -/
theorem fiveDimAnchor_def (i : Fin 6) :
    (fiveDimAnchor i : EuclideanSpace ℝ (Fin 6)) =
      WithLp.toLp 2 fun j : Fin 6 ↦
        primePowerAnchorFun finEquivZMod5 zmodFivePrimitiveRoot zmodFivePrimitiveRoot_zpowers
          (i.cast (congrArg (· + 1) (ZMod.card 5).symm))
          (j.cast (congrArg (· + 1) (ZMod.card 5).symm)) := by rfl

/-- Coordinate evaluation of `fiveDimAnchor`. -/
@[simp, grind =]
theorem coe_fiveDimAnchor_apply (i j : Fin 6) :
    (fiveDimAnchor i : EuclideanSpace ℝ (Fin 6)) j =
      primePowerAnchorFun finEquivZMod5 zmodFivePrimitiveRoot zmodFivePrimitiveRoot_zpowers
        (i.cast (congrArg (· + 1) (ZMod.card 5).symm))
        (j.cast (congrArg (· + 1) (ZMod.card 5).symm)) := by rfl

/-- Vanishing diagonal entries of `fiveDimAnchor`. -/
theorem fiveDimAnchor_diag_eq_zero (i : Fin 6) :
    (fiveDimAnchor i : EuclideanSpace ℝ (Fin 6)) i = 0 := by simp

/-- The sixth anchor vector `fiveDimAnchor (Fin.last 5)` is zero. -/
@[simp]
theorem fiveDimAnchor_last_eq_zero : fiveDimAnchor (Fin.last 5) = 0 := by
  ext j
  have hlast : (Fin.last 5).cast (congrArg (· + 1) (ZMod.card 5).symm) =
      Fin.last (Fintype.card (ZMod 5)) := by ext; simp [ZMod.card]
  rw [coe_fiveDimAnchor_apply, hlast, primePowerAnchorFun_last_left]; rfl

/-- The sixth coordinate of every `fiveDimAnchor i` is zero. -/
theorem coe_fiveDimAnchor_last_right (i : Fin 6) :
    (fiveDimAnchor i : EuclideanSpace ℝ (Fin 6)) (Fin.last 5) = 0 := by
  have hlast : (Fin.last 5).cast (congrArg (· + 1) (ZMod.card 5).symm) =
      Fin.last (Fintype.card (ZMod 5)) := by ext; simp [ZMod.card]
  rw [coe_fiveDimAnchor_apply, hlast, primePowerAnchorFun_last_right]

private lemma discreteLog_zmodFivePrimitiveRoot (x : ZMod 5) (hx : x ≠ 0) :
    discreteLog zmodFivePrimitiveRoot zmodFivePrimitiveRoot_zpowers x hx =
      if x = 1 then 0 else if x = 2 then 1 else if x = 4 then 2 else 3 := by
  symm; split_ifs with h1 h2 h4
  · subst h1; exact discreteLog_eq_of_pow_eq _ _ _ (by decide)
      (Units.ext (by
        simp only [Units.val_mk0, Units.val_pow_eq_pow_val, val_zmodFivePrimitiveRoot]; decide))
  · subst h2; exact discreteLog_eq_of_pow_eq _ _ _ (by decide)
      (Units.ext (by
        simp only [Units.val_mk0, Units.val_pow_eq_pow_val, val_zmodFivePrimitiveRoot]; decide))
  · subst h4; exact discreteLog_eq_of_pow_eq _ _ _ (by decide)
      (Units.ext (by
        simp only [Units.val_mk0, Units.val_pow_eq_pow_val, val_zmodFivePrimitiveRoot]; decide))
  · have : x = 3 := by revert x hx h1 h2 h4; decide
    subst this; exact discreteLog_eq_of_pow_eq _ _ _ (by decide)
      (Units.ext (by
        simp only [Units.val_mk0, Units.val_pow_eq_pow_val, val_zmodFivePrimitiveRoot]; decide))

/-- Scaled coordinates of `fiveDimAnchor`: for `i, j : Fin 5`, `8 * u^{(i)}_j` equals the cyclic
shift `(0, 1, 3, -1, -3)_{(j - i) mod 5}`. -/
theorem coe_eight_mul_fiveDimAnchor_apply (i j : Fin 5) :
    8 * (fiveDimAnchor i.castSucc : EuclideanSpace ℝ (Fin 6)) j.castSucc =
      (prismFiveBaseNormalInt (extendedCyclicPerm 5 1 (-(i : ℤ)) (by decide) j) : ℝ) := by
  rw [coe_fiveDimAnchor_apply, extendedCyclicPerm_apply]
  have hci : i.castSucc.cast (congrArg (· + 1) (ZMod.card 5).symm) =
      (i.cast (ZMod.card 5).symm).castSucc := by ext; rfl
  have hcj : j.castSucc.cast (congrArg (· + 1) (ZMod.card 5).symm) =
      (j.cast (ZMod.card 5).symm).castSucc := by ext; rfl
  rw [hci, hcj]
  by_cases hij : i = j
  · subst hij
    rw [primePowerAnchorFun_diag, mul_zero]
    have hidx : (⟨Int.natMod (1 * ((i : ℕ) + 1) + -(i : ℤ) - 1) ((5 : ℕ) : ℤ),
        Int.natMod_lt (by decide)⟩ : Fin 5) = 0 := by
      ext
      have h0 : (1 : ℤ) * ((i : ℕ) + 1) + -(i : ℤ) - 1 = 0 := by ring
      change Int.natMod (1 * ((i : ℕ) + 1) + -(i : ℤ) - 1) 5 = 0
      rw [h0]; rfl
    rw [hidx, show prismFiveBaseNormalInt 0 = 0 from by decide, Int.cast_zero]
  · have hij' : i.cast (ZMod.card 5).symm ≠ j.cast (ZMod.card 5).symm := fun h ↦
      hij (Fin.ext (by simpa using congrArg Fin.val h))
    have hcond : ¬ ((i.cast (ZMod.card 5).symm).castSucc = (j.cast (ZMod.card 5).symm).castSucc ∨
        (i.cast (ZMod.card 5).symm).castSucc = Fin.last (Fintype.card (ZMod 5)) ∨
        (j.cast (ZMod.card 5).symm).castSucc = Fin.last (Fintype.card (ZMod 5))) := by
      simp [hij', Fin.castSucc_ne_last]
    have hcardR : (Fintype.card (ZMod 5) : ℝ) = 5 := by exact_mod_cast ZMod.card 5
    rw [primePowerAnchorFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
      discreteLogMatrix_castSucc _ _ _ hij', hcardR, discreteLog_zmodFivePrimitiveRoot]
    simp only [finEquivZMod5_apply, Fin.val_cast]
    let d : Fin 5 := ⟨Int.natMod ((j : ℤ) - (i : ℤ)) 5, Int.natMod_lt (by decide)⟩
    have hd_eq : (⟨Int.natMod (1 * ((j : ℕ) + 1) + -(i : ℤ) - 1) ((5 : ℕ) : ℤ),
        Int.natMod_lt (by decide)⟩ : Fin 5) = d := by
      ext; dsimp [d]; congr 1; ring
    have hd_zmod : ((d : ℕ) : ZMod 5) = ((j : ℕ) : ZMod 5) - ((i : ℕ) : ZMod 5) := by
      have h0 : ((d : ℕ) : ℤ) = ((j : ℤ) - (i : ℤ)) % ((5 : ℕ) : ℤ) := by
        dsimp [d]; rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
      have hz := congrArg (Int.cast : ℤ → ZMod 5) h0
      rw [ZMod.intCast_mod, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast] at hz
      exact hz
    have hsub_eq : ((i : ℕ) : ZMod 5) - ((j : ℕ) : ZMod 5) = -((d : ℕ) : ZMod 5) := by
      rw [hd_zmod]; ring
    have hd_ne : d ≠ 0 := fun h0 ↦ hij (Fin.ext <| by
      have h0' : (((j : ℕ) : ZMod 5) - ((i : ℕ) : ZMod 5)) = 0 := by
        rw [← hd_zmod, h0]; simp
      have hijZ : ((i : ℕ) : ZMod 5) = ((j : ℕ) : ZMod 5) := (sub_eq_zero.1 h0').symm
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using
        congrArg ZMod.val hijZ)
    rw [hd_eq, hsub_eq]
    rcases (by decide : ∀ x : Fin 5, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) d hd_ne with
      h | h | h | h <;> rw [h]
    · simp only [Fin.val_one, Nat.cast_one]
      rw [show (if -(1 : ZMod 5) = 1 then (0 : ℕ) else if -(1 : ZMod 5) = 2 then 1
        else if -(1 : ZMod 5) = 4 then 2 else 3) = 2 from by decide,
        show prismFiveBaseNormalInt 1 = 1 from by decide]
      norm_num
    · simp only [Fin.isValue, Fin.val_two, Nat.cast_ofNat]
      rw [show (if -(2 : ZMod 5) = 1 then (0 : ℕ) else if -(2 : ZMod 5) = 2 then 1
        else if -(2 : ZMod 5) = 4 then 2 else 3) = 3 from by decide,
        show prismFiveBaseNormalInt 2 = 3 from by decide]
      norm_num
    · rw [show (if -(((3 : Fin 5) : ℕ) : ZMod 5) = 1 then (0 : ℕ)
          else if -(((3 : Fin 5) : ℕ) : ZMod 5) = 2 then 1
          else if -(((3 : Fin 5) : ℕ) : ZMod 5) = 4 then 2 else 3) = 1 from by decide,
        show prismFiveBaseNormalInt 3 = -1 from by decide]
      norm_num
    · rw [show (if -(((4 : Fin 5) : ℕ) : ZMod 5) = 1 then (0 : ℕ)
          else if -(((4 : Fin 5) : ℕ) : ZMod 5) = 2 then 1
          else if -(((4 : Fin 5) : ℕ) : ZMod 5) = 4 then 2 else 3) = 0 from by decide,
        show prismFiveBaseNormalInt 4 = -3 from by decide]
      norm_num

end FiveDimAnchor

/-! ### 2. Cross-section = extended-cyclic polytope & Voronoi containment -/

section FiveCrossSection

private lemma norm_le_norm_sub_iff_two_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) : ‖x‖ ≤ ‖x - y‖ ↔ 2 * ⟪x, y⟫ ≤ ‖y‖ ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - y)), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

private lemma doubleDeleteEmb_five_succ_last (i : Fin 5) (r : Fin 4) :
    doubleDeleteEmb 5 (by decide) i.castSucc (Fin.last 5)
      (Fin.ne_of_lt (Fin.castSucc_lt_last i)) r = (i.succAbove r).castSucc := by
  have hij : i.castSucc ≠ Fin.last 5 := Fin.ne_of_lt (Fin.castSucc_lt_last i)
  let f := doubleDeleteEmb 5 (by decide) i.castSucc (Fin.last 5) hij
  let g : Fin 4 → Fin 6 := fun s ↦ (i.succAbove s).castSucc
  have hg : StrictMono g := fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.2
    (Fin.strictMono_succAbove i h)
  have hrange : Set.range f = Set.range g := by
    ext k; simp only [Set.mem_range]; refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · subst hs
      obtain ⟨k₀, hk₀⟩ := Fin.exists_castSucc_eq.2 (doubleDeleteEmb_ne_right (by decide) hij s)
      have hk₀_ne : k₀ ≠ i := fun h ↦
        doubleDeleteEmb_ne_left (by decide) hij s (by rw [← hk₀, h])
      obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq hk₀_ne
      exact ⟨r₀, by dsimp [g]; rw [hr₀, hk₀]⟩
    · subst hs
      exact exists_doubleDeleteEmb_eq (by decide) hij
        (fun h ↦ Fin.succAbove_ne i _ (Fin.castSucc_injective _ h))
        (Fin.ne_of_lt (Fin.castSucc_lt_last _))
  exact congrFun ((f.strictMono.range_inj_of_wellFoundedLT hg).1 hrange) r

private def uFiveInt (i k : Fin 5) : ℤ := prismFivePermBaseInt (1, -(i : ℤ)) k

private lemma coe_eight_mul_fiveDimAnchor_eq_uFiveInt (i j : Fin 5) :
    8 * (fiveDimAnchor i.castSucc : EuclideanSpace ℝ (Fin 6)) j.castSucc =
      (uFiveInt i j : ℝ) := by
  rw [coe_eight_mul_fiveDimAnchor_apply, extendedCyclicPerm_apply]
  rfl

private def witnessIdxAB (a : Fin 4) (b : Fin 5) : Fin 5 :=
  ((List.finRange 5).find? fun k ↦ prismFivePermBaseInt (a.val + 1, b.val) k == 0).getD 0

private lemma skew_unitPerm_cert_list :
    (List.finRange 4).all (fun a ↦ (List.finRange 5).all fun b ↦
      let i := witnessIdxAB a b
      (prismFivePermBaseInt (a.val + 1, b.val) i == 0) &&
      ((List.finRange 4).all fun r₁ ↦ (List.finRange 4).all fun r₂ ↦
        let d₁ := prismFivePermBaseInt (a.val + 1, b.val) (i.succAbove r₁) -
          uFiveInt i (i.succAbove r₁)
        let d₂ := prismFivePermBaseInt (a.val + 1, b.val) (i.succAbove r₂) -
          uFiveInt i (i.succAbove r₂)
        (d₁ - d₂) % 8 == 0)) = true := by decide

private lemma unit_perm_div_eight_mem_skewCompetitorUnion (g : (ZMod 5)ˣ × ZMod 5) :
    (⟨WithLp.toLp 2 fun k : Fin 5 ↦
        prismFiveBaseNormal (prismFiveUnitPerm g k) / 8, by
      rw [Euclidean.mem_zeroSumHyperplane_iff]
      change ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g k) / 8 = 0
      rw [← Finset.sum_div, Equiv.sum_comp (prismFiveUnitPerm g) prismFiveBaseNormal]
      simp_rw [← coe_prismFiveBaseNormalInt]
      have h0 : ∑ k : Fin 5, prismFiveBaseNormalInt k = 0 := by decide
      have h0R : ∑ k : Fin 5, (prismFiveBaseNormalInt k : ℝ) = 0 := by exact_mod_cast h0
      rw [h0R, zero_div]⟩ : Euclidean.zeroSumHyperplane 4) ∈
      skewCompetitorUnion 5 (by decide) fiveDimAnchor := by
  have hpos : 1 ≤ g.1.val.val ∧ g.1.val.val < 5 := by
    have h0 : g.1.val.val ≠ 0 := fun hz ↦ by
      have hc := ZMod.val_coe_unit_coprime g.1; rw [hz] at hc; revert hc; decide
    exact ⟨Nat.pos_of_ne_zero h0, ZMod.val_lt g.1.val⟩
  let a : Fin 4 := ⟨g.1.val.val - 1, by omega⟩
  let b : Fin 5 := ⟨g.2.val, ZMod.val_lt g.2⟩
  have ha_eq : (a.val : ℤ) + 1 = (g.1.val.val : ℤ) := by dsimp [a]; omega
  have hb_eq : (b.val : ℤ) = (g.2.val : ℤ) := rfl
  have hcert := skew_unitPerm_cert_list
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
    beq_iff_eq] at hcert
  obtain ⟨hi0, hmod8⟩ := hcert a b
  let i := witnessIdxAB a b
  have hp_eq (k : Fin 5) : prismFiveBaseNormal (prismFiveUnitPerm g k) =
      (prismFivePermBaseInt (a.val + 1, b.val) k : ℝ) := by
    rw [← coe_prismFiveBaseNormalInt, prismFiveBaseNormalInt_unitPerm, ha_eq, hb_eq]
  have hu_sum : ∑ r : Fin 4, uFiveInt i (i.succAbove r) = 0 := by
    have hsum := Euclidean.sum_coe_zeroSumHyperplane (fiveDimAnchor i.castSucc)
    rw [Fin.sum_univ_castSucc, coe_fiveDimAnchor_last_right, add_zero,
      Fin.sum_univ_succAbove _ i, fiveDimAnchor_diag_eq_zero, zero_add] at hsum
    have hsum8 : (∑ r : Fin 4, (uFiveInt i (i.succAbove r) : ℝ)) = 0 := by
      simp_rw [← coe_eight_mul_fiveDimAnchor_eq_uFiveInt, ← Finset.mul_sum, hsum, mul_zero]
    have hsum8' : ((∑ r : Fin 4, uFiveInt i (i.succAbove r) : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
      push_cast; exact hsum8
    exact Int.cast_inj.1 hsum8'
  have hp_sum : ∑ r : Fin 4, prismFivePermBaseInt (a.val + 1, b.val) (i.succAbove r) = 0 := by
    have htot : ∑ k : Fin 5, prismFivePermBaseInt (a.val + 1, b.val) k = 0 := by
      have hp' : ∀ k, prismFivePermBaseInt (a.val + 1, b.val) k =
          prismFiveBaseNormalInt (prismFiveUnitPerm g k) := fun k ↦ by
        rw [prismFiveBaseNormalInt_unitPerm, ha_eq, hb_eq]
      simp_rw [hp']
      rw [Equiv.sum_comp (prismFiveUnitPerm g) prismFiveBaseNormalInt]
      decide
    rw [Fin.sum_univ_succAbove _ i, hi0, zero_add] at htot
    exact htot
  let d (r : Fin 4) : ℤ :=
    prismFivePermBaseInt (a.val + 1, b.val) (i.succAbove r) - uFiveInt i (i.succAbove r)
  have hd_sum : ∑ r : Fin 4, d r = 0 := by
    simp_rw [d, Finset.sum_sub_distrib, hp_sum, hu_sum, sub_zero]
  let P : Euclidean.zeroSumHyperplane 3 :=
    ⟨WithLp.toLp 2 fun r : Fin 4 ↦ (d r : ℝ) / 8, by
      rw [Euclidean.mem_zeroSumHyperplane_iff]
      change ∑ r : Fin 4, (d r : ℝ) / 8 = 0
      rw [← Finset.sum_div, ← Int.cast_sum, hd_sum, Int.cast_zero, zero_div]⟩
  have hP_mem : P ∈ Euclidean.permutohedralLattice 3 := by
    rw [Euclidean.mem_permutohedralLattice_iff]; intro r₁ r₂
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero (hmod8 r₁ r₂)
    refine ⟨m, ?_⟩
    change (d r₁ : ℝ) / 8 - (d r₂ : ℝ) / 8 = (m : ℝ)
    have hcast : (d r₁ : ℝ) - (d r₂ : ℝ) = 8 * (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [mem_skewCompetitorUnion_iff]
  refine ⟨i, mem_skewCompetitorSlice_iff_coords.2 ⟨?_, P, hP_mem, fun r ↦ ?_⟩⟩
  · change prismFiveBaseNormal (prismFiveUnitPerm g i) / 8 = 0
    rw [hp_eq i, hi0, Int.cast_zero, zero_div]
  · rw [Euclidean.deleteCoord_apply, doubleDelete_apply, doubleDeleteEmb_five_succ_last i r]
    change prismFiveBaseNormal (prismFiveUnitPerm g (i.succAbove r)) / 8 =
      (d r : ℝ) / 8 + (fiveDimAnchor i.castSucc : EuclideanSpace ℝ (Fin 6))
        (i.succAbove r).castSucc
    have hu := coe_eight_mul_fiveDimAnchor_eq_uFiveInt i (i.succAbove r)
    rw [hp_eq (i.succAbove r)]
    have hdR : (d r : ℝ) = (prismFivePermBaseInt (a.val + 1, b.val) (i.succAbove r) : ℝ) -
        (uFiveInt i (i.succAbove r) : ℝ) := by dsimp [d]; push_cast; rfl
    linarith

private lemma uFiveInt_props :
    ∀ (i : Fin 5) (r₁ r₂ : Fin 4),
      (uFiveInt i (i.succAbove r₁) % 2 = 1) ∧
      (r₁ ≠ r₂ → uFiveInt i (i.succAbove r₁) % 8 ≠ uFiveInt i (i.succAbove r₂) % 8) := by
  decide

private def repMod8 (z : ℤ) : ℤ := if z % 8 ≤ 3 then z % 8 else z % 8 - 8

private lemma int_odd_abs_le_three {a : ℤ} (ha : |a| ≤ 3) (ho : a % 2 = 1) :
    a = -3 ∨ a = -1 ∨ a = 1 ∨ a = 3 := by
  rcases le_or_gt 0 a with h0 | h0
  · rw [abs_of_nonneg h0] at ha; omega
  · rw [abs_of_neg h0] at ha; omega

private lemma repMod8_unique (a b : ℤ) (ha : |a| ≤ 3) (ha_odd : a % 2 = 1)
    (hab : a % 8 = b % 8) : a = repMod8 b := by
  dsimp [repMod8]; rw [← hab]
  rcases int_odd_abs_le_three ha ha_odd with rfl | rfl | rfl | rfl <;> decide

private lemma skew_small_rep_cert_list :
    (List.finRange 5).all (fun i ↦ (List.finRange 4).all fun s ↦
      (List.finRange 4).any fun a ↦ (List.finRange 5).any fun b ↦
        (List.finRange 5).all fun k ↦
          (if k == i then 0 else repMod8 (2 * (s : ℤ) + uFiveInt i k)) ==
            prismFivePermBaseInt (a.val + 1, b.val) k) = true := by decide

private lemma skew_small_rep_unit (i : Fin 5) (s : Fin 4) :
    ∃ g : (ZMod 5)ˣ × ZMod 5, ∀ k : Fin 5,
      (if k = i then (0 : ℤ) else repMod8 (2 * (s : ℤ) + uFiveInt i k)) =
        prismFivePermBaseInt ((g.1.val.val : ℤ), (g.2.val : ℤ)) k := by
  have hcert := skew_small_rep_cert_list
  simp only [List.all_eq_true, List.mem_finRange, true_implies, List.any_eq_true,
    beq_iff_eq] at hcert
  obtain ⟨a, -, b, -, hab⟩ := hcert i s
  have ha5 : a.val + 1 < 5 := by omega
  have hcop : Nat.Coprime (a.val + 1) 5 := by fin_cases a <;> decide
  let u : (ZMod 5)ˣ := ZMod.unitOfIsCoprime (a.val + 1 : ℕ) (Nat.isCoprime_iff_coprime.2 hcop)
  have hu : u.val.val = a.val + 1 := by
    have : (u.val : ZMod 5) = ((a.val + 1 : ℕ) : ZMod 5) := ZMod.coe_unitOfIsCoprime _ _
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt ha5]
  let bz : ZMod 5 := (b.val : ZMod 5)
  have hbz : bz.val = b.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt]
  refine ⟨(u, bz), fun k ↦ ?_⟩
  have hk := hab k
  simp only [hu, hbz, Nat.cast_add, Nat.cast_one] at hk ⊢
  by_cases hki : k = i
  · subst hki; simpa using hk
  · simpa [hki] using hk

private lemma sum_three_distinct_odd_le_three {a b c : ℤ}
    (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hc : |c| ≤ 3)
    (hao : a % 2 = 1) (hbo : b % 2 = 1) (hco : c % 2 = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    |a + b + c| ≤ 3 := by
  rcases int_odd_abs_le_three ha hao with rfl | rfl | rfl | rfl <;>
    rcases int_odd_abs_le_three hb hbo with rfl | rfl | rfl | rfl <;>
    rcases int_odd_abs_le_three hc hco with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | decide

private lemma skew_large_norm_sq {z : Fin 4 → ℤ} (hsum : ∑ r : Fin 4, z r = 0)
    (hodd : ∀ r : Fin 4, z r % 2 = 1)
    (hdist : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → z r₁ % 8 ≠ z r₂ % 8)
    (hbig : ∃ r₀ : Fin 4, 5 ≤ |z r₀|) :
    52 ≤ ∑ r : Fin 4, z r ^ 2 := by
  obtain ⟨r₀, hr₀⟩ := hbig
  have hsecond : ∃ r₁ : Fin 4, r₁ ≠ r₀ ∧ 5 ≤ |z r₁| := by
    by_contra! hsmall
    have hlt : ∀ r : Fin 4, r ≠ r₀ → |z r| ≤ 3 := fun r hr ↦ by
      have h1 := hsmall r hr; have h2 := hodd r
      rcases le_or_gt 0 (z r) with h0 | h0
      · rw [abs_of_nonneg h0] at h1 ⊢; omega
      · rw [abs_of_neg h0] at h1 ⊢; omega
    have hne : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → z r₁ ≠ z r₂ := fun r₁ r₂ h12 heq ↦
      hdist r₁ r₂ h12 (congrArg (· % 8) heq)
    have h3 : |∑ r ∈ Finset.univ.erase r₀, z r| ≤ 3 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four]
      fin_cases r₀
      · change |z 0 + z 1 + z 2 + z 3 - z 0| ≤ 3
        rw [show z 0 + z 1 + z 2 + z 3 - z 0 = z 1 + z 2 + z 3 by ring]
        exact sum_three_distinct_odd_le_three
          (hlt 1 (by decide)) (hlt 2 (by decide)) (hlt 3 (by decide))
          (hodd 1) (hodd 2) (hodd 3)
          (hne 1 2 (by decide)) (hne 1 3 (by decide)) (hne 2 3 (by decide))
      · change |z 0 + z 1 + z 2 + z 3 - z 1| ≤ 3
        rw [show z 0 + z 1 + z 2 + z 3 - z 1 = z 0 + z 2 + z 3 by ring]
        exact sum_three_distinct_odd_le_three
          (hlt 0 (by decide)) (hlt 2 (by decide)) (hlt 3 (by decide))
          (hodd 0) (hodd 2) (hodd 3)
          (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 2 3 (by decide))
      · change |z 0 + z 1 + z 2 + z 3 - z 2| ≤ 3
        rw [show z 0 + z 1 + z 2 + z 3 - z 2 = z 0 + z 1 + z 3 by ring]
        exact sum_three_distinct_odd_le_three
          (hlt 0 (by decide)) (hlt 1 (by decide)) (hlt 3 (by decide))
          (hodd 0) (hodd 1) (hodd 3)
          (hne 0 1 (by decide)) (hne 0 3 (by decide)) (hne 1 3 (by decide))
      · change |z 0 + z 1 + z 2 + z 3 - z 3| ≤ 3
        rw [show z 0 + z 1 + z 2 + z 3 - z 3 = z 0 + z 1 + z 2 by ring]
        exact sum_three_distinct_odd_le_three
          (hlt 0 (by decide)) (hlt 1 (by decide)) (hlt 2 (by decide))
          (hodd 0) (hodd 1) (hodd 2)
          (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
    have hsplit := Finset.add_sum_erase Finset.univ z (Finset.mem_univ r₀)
    rw [hsum] at hsplit
    have hzr : z r₀ = -∑ r ∈ Finset.univ.erase r₀, z r := eq_neg_of_add_eq_zero_left hsplit
    rw [hzr, abs_neg] at hr₀
    omega
  obtain ⟨r₁, hr₁₀, hr₁⟩ := hsecond
  have hsq : ∀ r : Fin 4, 1 ≤ z r ^ 2 := fun r ↦ by
    have h1 : 1 ≤ |z r| := by
      have h2 := hodd r
      rcases le_or_gt 0 (z r) with h0 | h0
      · rw [abs_of_nonneg h0]; omega
      · rw [abs_of_neg h0]; omega
    nlinarith [sq_abs (z r)]
  have hsq0 : 25 ≤ z r₀ ^ 2 := by nlinarith [sq_abs (z r₀)]
  have hsq1 : 25 ≤ z r₁ ^ 2 := by nlinarith [sq_abs (z r₁)]
  have hle_sum : ∀ r : Fin 4, (if r = r₀ ∨ r = r₁ then 25 else 1) ≤ z r ^ 2 := fun r ↦ by
    split_ifs with h
    · rcases h with rfl | rfl <;> assumption
    · exact hsq r
  have hconst : ∑ r : Fin 4, (if r = r₀ ∨ r = r₁ then (25 : ℤ) else 1) = 52 := by
    fin_cases r₀ <;> fin_cases r₁ <;> try exact absurd rfl hr₁₀
    all_goals decide
  calc (52 : ℤ) = ∑ r : Fin 4, (if r = r₀ ∨ r = r₁ then (25 : ℤ) else 1) := hconst.symm
    _ ≤ ∑ r : Fin 4, z r ^ 2 := Finset.sum_le_sum fun r _ ↦ hle_sum r

private lemma prismFiveGenInt_norm_sq_le :
    ∀ r : Fin 7, ∑ k : Fin 5, prismFiveGenInt r k ^ 2 ≤ 393405554880 := by decide

private lemma prismFivePolytope_norm_sq_le {x : Euclidean.zeroSumHyperplane 4}
    (hx : x ∈ prismFivePolytope) : ‖x‖ ^ 2 ≤ 11195 / 66564 := by
  let R : ℝ := Real.sqrt (11195 / 66564)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hv_mem : (prismFiveVertices : Set (Euclidean.zeroSumHyperplane 4)) ⊆
      Metric.closedBall (0 : Euclidean.zeroSumHyperplane 4) R := by
    intro v hv
    rw [Finset.mem_coe, mem_prismFiveVertices_iff] at hv
    rcases hv with ⟨r, a, b, ha, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    refine Real.le_sqrt_of_sq_le ?_
    change ‖(prismFiveVertexGen r : EuclideanSpace ℝ (Fin 5))‖ ^ 2 ≤ 11195 / 66564
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ k : Fin 5, (prismFiveVertexGen r : EuclideanSpace ℝ (Fin 5)) k ^ 2 =
        ((∑ k : Fin 5, prismFiveGenInt r k ^ 2 : ℤ) : ℝ) / (prismFiveScale : ℝ) ^ 2 := by
      simp_rw [coe_prismFiveVertexGen_eq_div, div_pow, ← Finset.sum_div, Int.cast_sum,
        Int.cast_pow]
    rw [hsum, prismFiveScale_def]
    have hint : ((∑ k : Fin 5, prismFiveGenInt r k ^ 2 : ℤ) : ℝ) ≤ 393405554880 := by
      exact_mod_cast prismFiveGenInt_norm_sq_le r
    have hnum : (393405554880 : ℝ) / ((1529424 : ℕ) : ℝ) ^ 2 = 11195 / 66564 := by norm_num
    linarith
  have hsub : prismFivePolytope ⊆ Metric.closedBall (0 : Euclidean.zeroSumHyperplane 4) R := by
    rw [prismFivePolytope_eq_convexHull_vertices]
    exact convexHull_min hv_mem (convex_closedBall (0 : Euclidean.zeroSumHyperplane 4) R)
  have hxR := hsub hx
  rw [Metric.mem_closedBall, dist_zero_right] at hxR
  exact (sq_le_sq₀ (norm_nonneg x) hR_nonneg).2 hxR |>.trans_eq (Real.sq_sqrt (by norm_num))

private lemma le_norm_sub_of_four_norm_sq_le_sq {x y : Euclidean.zeroSumHyperplane 4}
    (hxy : 4 * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2) : ‖x‖ ≤ ‖x - y‖ := by
  rw [norm_le_norm_sub_iff_two_inner_le]
  have h2x_le : 2 * ‖x‖ ≤ ‖y‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg y)).1 (by nlinarith)
  have hprod : 2 * ‖x‖ * ‖y‖ ≤ ‖y‖ ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_right h2x_le (norm_nonneg y)
  linarith [real_inner_le_norm x y]

/-- `unclippedPrismCrossSection` for `fiveDimAnchor` coincides with `prismFivePolytope`. -/
theorem unclippedPrismCrossSection_five_eq_polytope :
    unclippedPrismCrossSection 5 (by decide) fiveDimAnchor = prismFivePolytope := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [mem_unclippedPrismCrossSection_iff] at hx
    rw [mem_prismFivePolytope_iff_units]
    intro g
    let y : Euclidean.zeroSumHyperplane 4 :=
      ⟨WithLp.toLp 2 fun k : Fin 5 ↦ prismFiveBaseNormal (prismFiveUnitPerm g k) / 8, by
        rw [Euclidean.mem_zeroSumHyperplane_iff]
        change ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g k) / 8 = 0
        rw [← Finset.sum_div, Equiv.sum_comp (prismFiveUnitPerm g) prismFiveBaseNormal]
        simp_rw [← coe_prismFiveBaseNormalInt]
        have h0 : ∑ k : Fin 5, prismFiveBaseNormalInt k = 0 := by decide
        have h0R : ∑ k : Fin 5, (prismFiveBaseNormalInt k : ℝ) = 0 := by exact_mod_cast h0
        rw [h0R, zero_div]⟩
    have hy_mem : y ∈ skewCompetitorUnion 5 (by decide) fiveDimAnchor :=
      unit_perm_div_eight_mem_skewCompetitorUnion g
    have hb := (norm_le_norm_sub_iff_two_inner_le x y).1 (hx y hy_mem)
    have hny : ‖y‖ ^ 2 = 5 / 16 := by
      change ‖(y : EuclideanSpace ℝ (Fin 5))‖ ^ 2 = 5 / 16
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsq : ∑ k : Fin 5, (prismFiveBaseNormal (prismFiveUnitPerm g k) / 8) ^ 2 =
          ((∑ k : Fin 5, prismFiveBaseNormalInt k ^ 2 : ℤ) : ℝ) / 64 := by
        simp_rw [div_pow, ← Finset.sum_div, ← coe_prismFiveBaseNormalInt,
          ← Int.cast_pow, ← Int.cast_sum]
        rw [Equiv.sum_comp (prismFiveUnitPerm g) (fun k ↦ prismFiveBaseNormalInt k ^ 2)]
        norm_num
      change ∑ k : Fin 5, (prismFiveBaseNormal (prismFiveUnitPerm g k) / 8) ^ 2 = 5 / 16
      rw [hsq]
      have h20 : ∑ k : Fin 5, prismFiveBaseNormalInt k ^ 2 = 20 := by decide
      rw [h20]; norm_num
    have hin : ⟪x, y⟫ = (∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g k) *
        (x : EuclideanSpace ℝ (Fin 5)) k) / 8 := by
      change ⟪(x : EuclideanSpace ℝ (Fin 5)), (y : EuclideanSpace ℝ (Fin 5))⟫ = _
      rw [PiLp.inner_apply]
      simp only [y, RCLike.inner_apply, conj_trivial, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hny, hin] at hb
    linarith
  · intro x hx
    rw [mem_unclippedPrismCrossSection_iff]
    intro y hy
    rw [mem_skewCompetitorUnion_iff] at hy
    obtain ⟨i, hyi⟩ := hy
    rw [mem_skewCompetitorSlice_iff_coords] at hyi
    obtain ⟨hy0, P, hP, hyc⟩ := hyi
    obtain ⟨m, hm⟩ := Euclidean.exists_mem_permutohedralLattice_coords_eq hP
    let M : ℤ := ∑ j : Fin 4, m j
    let z : Fin 4 → ℤ := fun r ↦ 8 * m r - 2 * M + uFiveInt i (i.succAbove r)
    have hyz : ∀ r : Fin 4,
        8 * (y : EuclideanSpace ℝ (Fin 5)) (i.succAbove r) = (z r : ℝ) := fun r ↦ by
      have hc := hyc r
      rw [Euclidean.deleteCoord_apply, doubleDelete_apply,
        doubleDeleteEmb_five_succ_last i r] at hc
      have hm_r := hm r
      have hMR : (M : ℝ) = ∑ j : Fin 4, (m j : ℝ) := by dsimp [M]; push_cast; rfl
      have h8P : 8 * (P : EuclideanSpace ℝ (Fin 4)) r = ((8 * m r - 2 * M : ℤ) : ℝ) := by
        rw [hm_r, ← hMR]; push_cast; ring
      have hu := coe_eight_mul_fiveDimAnchor_eq_uFiveInt i (i.succAbove r)
      change (y : EuclideanSpace ℝ (Fin 5)) (i.succAbove r) =
        (P : EuclideanSpace ℝ (Fin 4)) r +
          (fiveDimAnchor i.castSucc : EuclideanSpace ℝ (Fin 6)) (i.succAbove r).castSucc at hc
      rw [hc, mul_add, h8P, hu]
      dsimp [z]; push_cast; ring
    have hz_sum : ∑ r : Fin 4, z r = 0 := by
      have hsum := Euclidean.sum_coe_zeroSumHyperplane y
      rw [Fin.sum_univ_succAbove _ i, show (y : EuclideanSpace ℝ (Fin 5)) i = 0 from hy0,
        zero_add] at hsum
      have hzR : (∑ r : Fin 4, (z r : ℝ)) = 0 := by
        simp_rw [← hyz, ← Finset.mul_sum, hsum, mul_zero]
      have hzR' : ((∑ r : Fin 4, z r : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by
        push_cast; exact hzR
      exact Int.cast_inj.1 hzR'
    have hz_odd : ∀ r : Fin 4, z r % 2 = 1 := fun r ↦ by
      have hodd := (uFiveInt_props i r r).1
      dsimp [z]; omega
    have hz_dist : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → z r₁ % 8 ≠ z r₂ % 8 := fun r₁ r₂ h12 heq ↦ by
      have hne := (uFiveInt_props i r₁ r₂).2 h12
      dsimp [z] at heq; omega
    by_cases hsmall : ∀ r : Fin 4, |z r| ≤ 3
    · let s : Fin 4 := ⟨Int.natMod (-M) 4, Int.natMod_lt (by decide)⟩
      have hs_mod : (2 * (-M)) % 8 = (2 * (s : ℤ)) % 8 := by
        have hs' : (s : ℤ) = (-M) % 4 := by
          dsimp [s]; rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
        omega
      have hz_rep (r : Fin 4) : z r = repMod8 (2 * (s : ℤ) + uFiveInt i (i.succAbove r)) := by
        refine repMod8_unique _ _ (hsmall r) (hz_odd r) ?_
        dsimp [z]; omega
      obtain ⟨g, hg⟩ := skew_small_rep_unit i s
      have hy_perm (k : Fin 5) : 8 * (y : EuclideanSpace ℝ (Fin 5)) k =
          (prismFivePermBaseInt ((g.1.val.val : ℤ), (g.2.val : ℤ)) k : ℝ) := by
        by_cases hki : k = i
        · subst hki
          have hyi0 : (y : EuclideanSpace ℝ (Fin 5)) k = 0 := hy0
          rw [hyi0, mul_zero, ← hg k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Int.cast_zero]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hki
          rw [hyz r, hz_rep r, ← hg (i.succAbove r),
            ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succAbove_ne i r)]
      have hny : ‖y‖ ^ 2 = 5 / 16 := by
        change ‖(y : EuclideanSpace ℝ (Fin 5))‖ ^ 2 = 5 / 16
        rw [EuclideanSpace.real_norm_sq_eq]
        have h64 : 64 * ∑ k : Fin 5, (y : EuclideanSpace ℝ (Fin 5)) k ^ 2 =
            ((∑ k : Fin 5, prismFiveBaseNormalInt k ^ 2 : ℤ) : ℝ) := by
          have hterm (k : Fin 5) : 64 * (y : EuclideanSpace ℝ (Fin 5)) k ^ 2 =
              ((prismFivePermBaseInt ((g.1.val.val : ℤ), (g.2.val : ℤ)) k : ℤ) ^ 2 : ℝ) := by
            rw [show 64 * (y : EuclideanSpace ℝ (Fin 5)) k ^ 2 =
                (8 * (y : EuclideanSpace ℝ (Fin 5)) k) ^ 2 by ring, hy_perm k]
          rw [Finset.mul_sum]
          simp_rw [hterm, ← prismFiveBaseNormalInt_unitPerm, ← Int.cast_pow, ← Int.cast_sum]
          rw [Equiv.sum_comp (prismFiveUnitPerm g) (fun k ↦ prismFiveBaseNormalInt k ^ 2)]
        have h20 : ∑ k : Fin 5, prismFiveBaseNormalInt k ^ 2 = 20 := by decide
        rw [h20] at h64; norm_num at h64; linarith
      have hin : 2 * ⟪x, y⟫ = (∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g k) *
          (x : EuclideanSpace ℝ (Fin 5)) k) / 4 := by
        have hin0 : 8 * ⟪x, y⟫ = ∑ k : Fin 5, prismFiveBaseNormal (prismFiveUnitPerm g k) *
            (x : EuclideanSpace ℝ (Fin 5)) k := by
          change 8 * ⟪(x : EuclideanSpace ℝ (Fin 5)), (y : EuclideanSpace ℝ (Fin 5))⟫ = _
          rw [PiLp.inner_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial]
          rw [← coe_prismFiveBaseNormalInt, prismFiveBaseNormalInt_unitPerm, ← hy_perm k]
          ring
        linarith
      rw [norm_le_norm_sub_iff_two_inner_le, hin, hny]
      have hfac := (mem_prismFivePolytope_iff_units.1 hx) g
      linarith
    · push Not at hsmall
      obtain ⟨r₀, hr₀⟩ := hsmall
      have hr₀5 : 5 ≤ |z r₀| := by
        have hodd0 := hz_odd r₀
        rcases le_or_gt 0 (z r₀) with h0 | h0
        · rw [abs_of_nonneg h0] at hr₀ ⊢; omega
        · rw [abs_of_neg h0] at hr₀ ⊢; omega
      have h52 := skew_large_norm_sq hz_sum hz_odd hz_dist ⟨r₀, hr₀5⟩
      have hny : 13 / 16 ≤ ‖y‖ ^ 2 := by
        have h64 : (64 : ℝ) * ‖y‖ ^ 2 = ∑ r : Fin 4, (z r : ℝ) ^ 2 := by
          change 64 * ‖(y : EuclideanSpace ℝ (Fin 5))‖ ^ 2 = _
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i,
            show (y : EuclideanSpace ℝ (Fin 5)) i = 0 from hy0, sq, mul_zero, zero_add,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [show 64 * (y : EuclideanSpace ℝ (Fin 5)) (i.succAbove r) ^ 2 =
              (8 * (y : EuclideanSpace ℝ (Fin 5)) (i.succAbove r)) ^ 2 by ring, hyz r]
        have h52R : (52 : ℝ) ≤ ∑ r : Fin 4, (z r : ℝ) ^ 2 := by
          exact_mod_cast h52
        linarith
      have hnx := prismFivePolytope_norm_sq_le hx
      exact le_norm_sub_of_four_norm_sq_le_sq (by linarith)

/-- `prismFivePolytope` is contained in the Voronoi cell of `A*_4`. -/
theorem prismFivePolytope_subset_voronoiCell :
    prismFivePolytope ⊆ ZLattice.voronoiCell (Euclidean.permutohedralLattice 4) := by
  intro x hx
  rw [ZLattice.mem_voronoiCell_iff]
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0; simp
  · have hny := Euclidean.norm_sq_ge_of_mem_permutohedralLattice hy hy0
    have hny4 : (4 / 5 : ℝ) ≤ ‖y‖ ^ 2 := by norm_num at hny; exact hny
    have hnx := prismFivePolytope_norm_sq_le hx
    exact le_norm_sub_of_four_norm_sq_le_sq (by linarith)

/-- For `fiveDimAnchor`, `prismCrossSection` equals `prismFivePolytope`. -/
theorem prismCrossSection_five_eq_polytope :
    prismCrossSection 5 (by decide) fiveDimAnchor = prismFivePolytope := by
  rw [prismCrossSection_eq_unclipped_of_subset
    (unclippedPrismCrossSection_five_eq_polytope.symm ▸ prismFivePolytope_subset_voronoiCell),
    unclippedPrismCrossSection_five_eq_polytope]

/-- For `fiveDimAnchor`, `prismCrossSection` equals the convex hull of `prismFiveVertices`. -/
theorem prismCrossSection_five_eq_convexHull :
    prismCrossSection 5 (by decide) fiveDimAnchor =
      convexHull ℝ (prismFiveVertices : Set (Euclidean.zeroSumHyperplane 4)) :=
  prismCrossSection_five_eq_polytope.trans prismFivePolytope_eq_convexHull_vertices

/-- The extreme points of `prismCrossSection` for `n = 5` are `prismFiveVertices`. -/
theorem extremePoints_prismCrossSection_five_eq :
    Set.extremePoints ℝ (prismCrossSection 5 (by decide) fiveDimAnchor) =
      (prismFiveVertices : Set (Euclidean.zeroSumHyperplane 4)) := by
  rw [prismCrossSection_five_eq_polytope]
  exact extremePoints_prismFivePolytope_eq

end FiveCrossSection

/-! ### 3. Simplex volumes, polytope hypervolume, and 5-space coverage -/

section FiveVolumeAndCoverage

private lemma sum_Iic_castSucc_eq_match (v : Fin 5 → ℤ) (i : Fin 4) :
    ∑ j ∈ Finset.Iic i.castSucc, v j = match i with
      | 0 => v 0
      | 1 => v 0 + v 1
      | 2 => v 0 + v 1 + v 2
      | 3 => v 0 + v 1 + v 2 + v 3 := by
  fin_cases i
  · change ∑ j ∈ Finset.Iic (0 : Fin 5), v j = v 0
    rw [show (Finset.Iic (0 : Fin 5)) = {0} by decide]
    simp
  · change ∑ j ∈ Finset.Iic (1 : Fin 5), v j = v 0 + v 1
    rw [show (Finset.Iic (1 : Fin 5)) = {0, 1} by decide]
    simp
  · change ∑ j ∈ Finset.Iic (2 : Fin 5), v j = v 0 + v 1 + v 2
    rw [show (Finset.Iic (2 : Fin 5)) = {0, 1, 2} by decide]
    simp; ring
  · change ∑ j ∈ Finset.Iic (3 : Fin 5), v j = v 0 + v 1 + v 2 + v 3
    rw [show (Finset.Iic (3 : Fin 5)) = {0, 1, 2, 3} by decide]
    simp; ring

/-- Partial-sum `4 × 4` integer matrix of the `s`-th face 4-simplex in the simple-root basis of
`A_4`. -/
@[expose]
def prismFiveSimplexMatInt (s : Fin 32) (k i : Fin 4) : ℤ :=
  let t := prismFiveTriSpec s
  let v : Fin 5 → ℤ := match k with
    | 0 => prismFiveFootInt
    | 1 => prismFiveFacet0Int t.2.1
    | 2 => prismFiveFacet0Int t.2.2.1
    | 3 => prismFiveFacet0Int t.2.2.2.1
  match i with
    | 0 => v 0
    | 1 => v 0 + v 1
    | 2 => v 0 + v 1 + v 2
    | 3 => v 0 + v 1 + v 2 + v 3

/-- Definitional unfolding of `prismFiveSimplexMatInt`. -/
theorem prismFiveSimplexMatInt_def (s : Fin 32) (k i : Fin 4) :
    prismFiveSimplexMatInt s k i =
      let t := prismFiveTriSpec s
      let v : Fin 5 → ℤ := match k with
        | 0 => prismFiveFootInt
        | 1 => prismFiveFacet0Int t.2.1
        | 2 => prismFiveFacet0Int t.2.2.1
        | 3 => prismFiveFacet0Int t.2.2.2.1
      match i with
        | 0 => v 0
        | 1 => v 0 + v 1
        | 2 => v 0 + v 1 + v 2
        | 3 => v 0 + v 1 + v 2 + v 3 := by rfl

/-- Integer `4 × 4` determinant of the `s`-th face 4-simplex `prismFiveFaceSimplex s`. -/
@[expose]
def prismFiveSimplexDetInt (s : Fin 32) : ℤ :=
  prismFiveDet4Int (prismFiveSimplexMatInt s)

/-- Definitional unfolding of `prismFiveSimplexDetInt`. -/
theorem prismFiveSimplexDetInt_def (s : Fin 32) :
    prismFiveSimplexDetInt s = prismFiveDet4Int (prismFiveSimplexMatInt s) := by rfl

private lemma prismFiveDet4Int_cast_eq_det (m : Fin 4 → Fin 4 → ℤ) :
    (prismFiveDet4Int m : ℝ) = (Matrix.of fun i j : Fin 4 ↦ (m i j : ℝ)).det := by
  have hZ : prismFiveDet4Int m =
      m 0 0 * (m 1 1 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) -
        m 1 2 * (m 2 1 * m 3 3 - m 2 3 * m 3 1) + m 1 3 * (m 2 1 * m 3 2 - m 2 2 * m 3 1)) -
      m 0 1 * (m 1 0 * (m 2 2 * m 3 3 - m 2 3 * m 3 2) -
        m 1 2 * (m 2 0 * m 3 3 - m 2 3 * m 3 0) + m 1 3 * (m 2 0 * m 3 2 - m 2 2 * m 3 0)) +
      m 0 2 * (m 1 0 * (m 2 1 * m 3 3 - m 2 3 * m 3 1) -
        m 1 1 * (m 2 0 * m 3 3 - m 2 3 * m 3 0) + m 1 3 * (m 2 0 * m 3 1 - m 2 1 * m 3 0)) -
      m 0 3 * (m 1 0 * (m 2 1 * m 3 2 - m 2 2 * m 3 1) -
        m 1 1 * (m 2 0 * m 3 2 - m 2 2 * m 3 0) + m 1 2 * (m 2 0 * m 3 1 - m 2 1 * m 3 0)) := rfl
  have hR := congrArg (Int.cast : ℤ → ℝ) hZ
  push_cast at hR
  rw [hR, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
  have hs0 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have hs1 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hs2 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have ht0 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have ht1 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have ht2 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hu0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hu1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hu2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have hv0 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hv1 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hv2 : (3 : Fin 4).succAbove 2 = 2 := rfl
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 from rfl, hs0, hs1, hs2, ht0, ht1, ht2, hu0, hu1, hu2,
    hv0, hv1, hv2]
  norm_num; ring

private noncomputable def faceSimplexNodes (s : Fin 32) :
    Fin 5 → Euclidean.zeroSumHyperplane 4 :=
  let t := prismFiveTriSpec s
  ![0, prismFiveFoot, prismFiveFacet0Vert t.2.1, prismFiveFacet0Vert t.2.2.1,
    prismFiveFacet0Vert t.2.2.2.1]

private lemma range_faceSimplexNodes (s : Fin 32) :
    Set.range (faceSimplexNodes s) =
      {0, prismFiveFoot, prismFiveFacet0Vert (prismFiveTriSpec s).2.1,
        prismFiveFacet0Vert (prismFiveTriSpec s).2.2.1,
        prismFiveFacet0Vert (prismFiveTriSpec s).2.2.2.1} := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [faceSimplexNodes]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩

private lemma isCompact_prismFiveFaceSimplex (s : Fin 32) :
    IsCompact (prismFiveFaceSimplex s) := by
  rw [prismFiveFaceSimplex_def, ← range_faceSimplexNodes]
  exact (Set.finite_range (faceSimplexNodes s)).isCompact_convexHull ℝ

/-- Exact `4`-dimensional Euclidean volume of the `s`-th face 4-simplex `prismFiveFaceSimplex s`. -/
theorem volume_prismFiveFaceSimplex (s : Fin 32) :
    volume.real (prismFiveFaceSimplex s) =
      Real.sqrt 5 * |(prismFiveSimplexDetInt s : ℝ)| / (24 * (1529424 : ℝ) ^ 4) := by
  let B := (Euclidean.rootLatticeABasis 4).ofZLatticeBasis ℝ
  let L_s : (Fin 4 → ℝ) →ₗ[ℝ] Euclidean.zeroSumHyperplane 4 :=
    { toFun := fun v ↦ ∑ k : Fin 4, v k • faceSimplexNodes s k.succ
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul, Finset.smul_sum] }
  let M_s : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := B.equivFun.toLinearMap.comp L_s
  have him_simp : prismFiveFaceSimplex s = L_s '' TauCeti.coordinateSimplex (Fin 4) := by
    rw [prismFiveFaceSimplex_def, ← range_faceSimplexNodes,
      ← Lagrange.image_simplexBarycenter_fullSimplex (faceSimplexNodes s)]
    ext x; simp only [Set.mem_image]
    refine ⟨fun ⟨u, hu, hux⟩ ↦ ⟨u.ofLp, ?_, ?_⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨WithLp.toLp 2 y, ?_, ?_⟩⟩
    · rw [TauCeti.mem_fullSimplex_iff] at hu
      exact (TauCeti.mem_coordinateSimplex _ _).2 ⟨hu.1, hu.2⟩
    · rw [← hux, Lagrange.simplexBarycenter_eq_add_sum_sub]
      simp [faceSimplexNodes, L_s]
    · rw [TauCeti.mem_coordinateSimplex] at hy
      exact TauCeti.mem_fullSimplex_iff.2 ⟨hy.1, hy.2⟩
    · rw [← hyx, Lagrange.simplexBarycenter_eq_add_sum_sub]
      simp [faceSimplexNodes, L_s]
  have him_B : B.equivFun '' prismFiveFaceSimplex s =
      M_s '' TauCeti.coordinateSimplex (Fin 4) := by
    rw [him_simp, ← Set.image_comp]; rfl
  have hvol_B := ZLattice.volume_image_eq_volume_div_covolume' (Euclidean.rootLatticeA 4)
    (Euclidean.rootLatticeABasis 4)
    (isCompact_prismFiveFaceSimplex s).measurableSet.nullMeasurableSet
  change volume (B.equivFun '' prismFiveFaceSimplex s) = _ at hvol_B
  rw [him_B, Measure.addHaar_image_linearMap volume M_s (TauCeti.coordinateSimplex (Fin 4)),
    TauCeti.volume_coordinateSimplex_fin 4, Euclidean.covolume_rootLatticeA 4,
    show ((4 : ℕ) : ℝ) + 1 = 5 by norm_num] at hvol_B
  have hsqrt_pos : 0 < Real.sqrt 5 := by positivity
  have hsqrt_ne0 : ENNReal.ofReal (Real.sqrt 5) ≠ 0 :=
    (ENNReal.ofReal_pos.2 hsqrt_pos).ne'
  have hsqrt_top : ENNReal.ofReal (Real.sqrt 5) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol_enn : volume (prismFiveFaceSimplex s) =
      ENNReal.ofReal (Real.sqrt 5 * (|LinearMap.det M_s| * (Nat.factorial 4 : ℝ)⁻¹)) := by
    have h1 := congrArg (· * ENNReal.ofReal (Real.sqrt 5)) hvol_B
    rw [ENNReal.div_mul_cancel hsqrt_ne0 hsqrt_top] at h1
    rw [← h1, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hvol_real : volume.real (prismFiveFaceSimplex s) =
      Real.sqrt 5 * |LinearMap.det M_s| / 24 := by
    rw [measureReal_def, hvol_enn, ENNReal.toReal_ofReal (by positivity)]
    norm_num [Nat.factorial]; ring
  have hB_equiv (x : Euclidean.zeroSumHyperplane 4) (i : Fin 4) :
      B.equivFun x i = ∑ j ∈ Finset.Iic i.castSucc, (x : EuclideanSpace ℝ (Fin 5)) j := by
    have hexp := Euclidean.sum_smul_rootLatticeASimpleRoot x
    have hB_eq (r : Fin 4) : (B r : Euclidean.zeroSumHyperplane 4) =
        Euclidean.rootLatticeASimpleRoot 4 r := by
      dsimp only [B]
      rw [Module.Basis.ofZLatticeBasis_apply, Euclidean.coe_rootLatticeABasis_apply]
    simp_rw [← hB_eq] at hexp
    have hfun := congrArg B.equivFun hexp
    have hcoord := congrFun hfun i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Basis.equivFun_self, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
    exact hcoord.symm
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun k i : Fin 4 ↦ (prismFiveSimplexMatInt s k i : ℝ)
  have hmat : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 4)) (Pi.basisFun ℝ (Fin 4)) M_s =
      (1529424 : ℝ)⁻¹ • A.transpose := by
    ext i k
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    let vInt : Fin 4 → Fin 5 → ℤ := fun r ↦ match r with
      | 0 => prismFiveFootInt
      | 1 => prismFiveFacet0Int (prismFiveTriSpec s).2.1
      | 2 => prismFiveFacet0Int (prismFiveTriSpec s).2.2.1
      | 3 => prismFiveFacet0Int (prismFiveTriSpec s).2.2.2.1
    have hLs : L_s (Pi.single k 1) = faceSimplexNodes s k.succ := by
      dsimp only [L_s]; simp
    change B.equivFun (L_s (Pi.single k 1)) i = (1529424 : ℝ)⁻¹ * A k i
    rw [hLs, hB_equiv]
    have hnode : ∀ j : Fin 5, ((faceSimplexNodes s k.succ : EuclideanSpace ℝ (Fin 5)) j) =
        (vInt k j : ℝ) / 1529424 := fun j ↦ by
      fin_cases k
      · simp [faceSimplexNodes, coe_prismFiveFoot_eq_div, prismFiveScale_def, vInt]
      · simp [faceSimplexNodes, coe_prismFiveFacet0Vert_eq_div, prismFiveScale_def, vInt]
      · simp [faceSimplexNodes, coe_prismFiveFacet0Vert_eq_div, prismFiveScale_def, vInt]
      · simp [faceSimplexNodes, coe_prismFiveFacet0Vert_eq_div, prismFiveScale_def, vInt]
    simp_rw [hnode, ← Finset.sum_div, ← Int.cast_sum, sum_Iic_castSucc_eq_match]
    dsimp only [A, Matrix.of_apply, vInt]
    rw [prismFiveSimplexMatInt_def, div_eq_inv_mul]; congr 2
  have hdet : LinearMap.det M_s = (1529424 : ℝ)⁻¹ ^ 4 * (prismFiveSimplexDetInt s : ℝ) := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 4)) M_s, hmat, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_transpose, prismFiveSimplexDetInt_def,
      prismFiveDet4Int_cast_eq_det]
  rw [hvol_real, hdet, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
  ring

private lemma sum_natAbs_prismFiveSimplexDetInt_list :
    ((List.finRange 32).map fun s ↦ (prismFiveSimplexDetInt s).natAbs).sum =
      160852363233225985152000 := by decide

private lemma sum_abs_prismFiveSimplexDetInt :
    ∑ s : Fin 32, |(prismFiveSimplexDetInt s)| = 160852363233225985152000 := by
  have hsum_nat : ∑ s : Fin 32, (prismFiveSimplexDetInt s).natAbs = 160852363233225985152000 := by
    have h : ∑ s : Fin 32, (prismFiveSimplexDetInt s).natAbs =
        ((List.finRange 32).map fun s ↦ (prismFiveSimplexDetInt s).natAbs).sum := by
      rw [← List.sum_toFinset _ (List.nodup_finRange 32), List.toFinset_finRange]
    exact h.trans sum_natAbs_prismFiveSimplexDetInt_list
  have hcast := congrArg (Nat.cast : ℕ → ℤ) hsum_nat
  rw [show ((160852363233225985152000 : ℕ) : ℤ) = (160852363233225985152000 : ℤ) from rfl]
    at hcast
  simpa only [Nat.cast_sum, ← Int.abs_eq_natAbs] using hcast

/-- Exact `4`-dimensional hypervolume of `prismFivePolytope`: `(8093125 / 330355584) * √5`. -/
theorem volume_prismFivePolytope :
    volume.real prismFivePolytope = (8093125 / 330355584) * Real.sqrt 5 := by
  let U (g : (ZMod 5)ˣ × ZMod 5) :=
    extendedCyclicIsometry (g.1.val.val : ℤ) (g.2.val : ℤ) (ZMod.val_coe_unit_coprime g.1)
  let F (p : ((ZMod 5)ˣ × ZMod 5) × Fin 32) : Set (Euclidean.zeroSumHyperplane 4) :=
    U p.1 '' prismFiveFaceSimplex p.2
  have hiU : prismFivePolytope = ⋃ p : ((ZMod 5)ˣ × ZMod 5) × Fin 32, F p := by
    rw [prismFivePolytope_eq_iUnion_faceSimplices]
    ext x; simp only [Set.mem_iUnion, Prod.exists, F, U]
  have hF_meas (p : ((ZMod 5)ˣ × ZMod 5) × Fin 32) : NullMeasurableSet (F p) volume :=
    ((isCompact_prismFiveFaceSimplex p.2).image (U p.1).continuous).measurableSet.nullMeasurableSet
  have hF_vol (p : ((ZMod 5)ˣ × ZMod 5) × Fin 32) :
      volume (F p) = volume (prismFiveFaceSimplex p.2) := by
    have him : F p = (U p.1).symm ⁻¹' prismFiveFaceSimplex p.2 := by
      ext x; simp only [F, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, (U p.1).symm_apply_apply],
        fun hx ↦ ⟨(U p.1).symm x, hx, (U p.1).apply_symm_apply x⟩⟩
    rw [him]
    exact (U p.1).symm.measurePreserving.measure_preimage_emb
      (U p.1).symm.toHomeomorph.measurableEmbedding _
  have hvol_iUnion : volume prismFivePolytope =
      ∑ p : ((ZMod 5)ˣ × ZMod 5) × Fin 32, volume (F p) := by
    rw [hiU, MeasureTheory.measure_iUnion₀ pairwise_aedisjoint_prismFiveFaceSimplex_orbits hF_meas,
      tsum_fintype]
  have hvol_real : volume.real prismFivePolytope =
      ∑ p : ((ZMod 5)ˣ × ZMod 5) × Fin 32, volume.real (prismFiveFaceSimplex p.2) := by
    rw [measureReal_def, hvol_iUnion,
      ENNReal.toReal_sum fun (p : ((ZMod 5)ˣ × ZMod 5) × Fin 32) _ ↦ by
        rw [hF_vol p]; exact (isCompact_prismFiveFaceSimplex p.2).measure_lt_top.ne]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [measureReal_def, hF_vol p]
  rw [hvol_real, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card ((ZMod 5)ˣ × ZMod 5) = 20 := by decide
  rw [hcard, nsmul_eq_mul]
  simp_rw [volume_prismFiveFaceSimplex, ← Finset.sum_div, ← Finset.mul_sum]
  have hsum_abs : ∑ s : Fin 32, |(prismFiveSimplexDetInt s : ℝ)| =
      (160852363233225985152000 : ℝ) := by
    have hZ : ∑ s : Fin 32, |prismFiveSimplexDetInt s| = 160852363233225985152000 :=
      sum_abs_prismFiveSimplexDetInt
    have hR := congrArg (Int.cast : ℤ → ℝ) hZ
    simpa only [Int.cast_sum, Int.cast_abs, Int.cast_ofNat] using hR
  rw [hsum_abs]
  norm_num; ring

/-- Exact `4`-dimensional hypervolume of `prismCrossSection 5 _ fiveDimAnchor`:
`(8093125 / 330355584) * √5`. -/
theorem volume_prismCrossSection_five_eq :
    volume.real (prismCrossSection 5 (by decide) fiveDimAnchor) =
      (8093125 / 330355584) * Real.sqrt 5 := by
  rw [prismCrossSection_five_eq_polytope]
  exact volume_prismFivePolytope

/-- Evaluating `(n + 1) √n λ(V)` at `n = 5` for `fiveDimAnchor` yields `40465625 / 55059264`. -/
theorem coverageFormula_prismCrossSection_five_eq :
    ((5 : ℝ) + 1) * Real.sqrt 5 *
      volume.real (prismCrossSection 5 (by decide) fiveDimAnchor) = 40465625 / 55059264 := by
  rw [volume_prismCrossSection_five_eq]
  nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private lemma hasAsymptoticBallDensity_prismArrangement_congr_five {n m : ℕ}
    (instN : NeZero n) (instM : NeZero m) (hnm : n = m)
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n}
    {v : Fin (m + 1) → Euclidean.zeroSumHyperplane m}
    (huv : ∀ i j,
      (u i : EuclideanSpace ℝ (Fin (n + 1))) j =
        (v (i.cast (congrArg (· + 1) hnm)) : EuclideanSpace ℝ (Fin (m + 1)))
          (j.cast (congrArg (· + 1) hnm)))
    {δ : ℝ} (h : @HasAsymptoticBallDensity (Euclidean.zeroSumHyperplane n) _ _ _ _ _
      (@prismArrangement n instN u) δ) :
    @HasAsymptoticBallDensity (Euclidean.zeroSumHyperplane m) _ _ _ _ _
      (@prismArrangement m instM v) δ := by
  subst hnm
  rcases Subsingleton.elim instN instM with rfl
  have heq : u = v := by ext i j; exact huv i j
  rwa [← heq]

/-- The concrete `5`-dimensional generalized prism arrangement `prismArrangement 5 fiveDimAnchor`
covers asymptotic Euclidean ball proportion `40465625 / 55059264` of `H_5`. -/
theorem hasAsymptoticBallDensity_five :
    HasAsymptoticBallDensity (prismArrangement 5 fiveDimAnchor) (40465625 / 55059264) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := hasAsymptoticBallDensity_prismArrangement_primePower (F := ZMod 5)
    (by rw [ZMod.card]; decide) finEquivZMod5 zmodFivePrimitiveRoot zmodFivePrimitiveRoot_zpowers
  have hcast : ∀ {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (hnm : n = m)
      (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n)
      (v : Fin (m + 1) → Euclidean.zeroSumHyperplane m),
      (∀ i j,
        (u i : EuclideanSpace ℝ (Fin (n + 1))) j =
          (v (i.cast (congrArg (· + 1) hnm)) : EuclideanSpace ℝ (Fin (m + 1)))
            (j.cast (congrArg (· + 1) hnm))) →
      volume.real (prismCrossSection n hn u) = volume.real (prismCrossSection m hm v) := by
    intro n m hn hm hnm u v huv; subst hnm
    have heq : u = v := by ext i j; exact huv i j
    rw [heq]
  have huv : ∀ i j,
      (primePowerAnchor finEquivZMod5 zmodFivePrimitiveRoot
        zmodFivePrimitiveRoot_zpowers i :
        EuclideanSpace ℝ (Fin (Fintype.card (ZMod 5) + 1))) j =
      (fiveDimAnchor (i.cast (congrArg (· + 1) (ZMod.card 5))) :
        EuclideanSpace ℝ (Fin 6)) (j.cast (congrArg (· + 1) (ZMod.card 5))) := by
    intro i j
    rw [coe_primePowerAnchor_apply, coe_fiveDimAnchor_apply]
    congr 2
  have h' := hasAsymptoticBallDensity_prismArrangement_congr_five
    (@instNeZeroCardFiniteField (ZMod 5) _ _) inferInstance (ZMod.card 5) huv h
  have hvol :
      ((Fintype.card (ZMod 5) : ℝ) + 1) * Real.sqrt (Fintype.card (ZMod 5)) *
        volume.real (prismCrossSection (Fintype.card (ZMod 5)) Fintype.one_lt_card
          (primePowerAnchor finEquivZMod5 zmodFivePrimitiveRoot
            zmodFivePrimitiveRoot_zpowers)) =
      40465625 / 55059264 := by
    rw [hcast Fintype.one_lt_card (by decide : 2 ≤ 5) (ZMod.card 5) _ fiveDimAnchor huv,
      ZMod.card 5]
    exact coverageFormula_prismCrossSection_five_eq
  rwa [hvol] at h'

end FiveVolumeAndCoverage

end Papers.arxiv_2408_07112

end
