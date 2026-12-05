module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19161.Defs
public import Papers.arxiv_2410_19161.Preliminaries
public import Papers.arxiv_2410_19161.GoodPaths

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Duality in Laurent Coefficients and Dual Local Similarity Classification

This module formalizes Section 2.2 of Falkowski and Lidgren (`arXiv:2410.19161v1`), establishing
the involution between a good path `z + t • e(t)` with inverse `t⁻¹ • c_{-1} + c(t)` and its dual
good path `c_{-1} + t • c(t)` with inverse `t⁻¹ • z + e(t)`, the structural properties of the
polar residue set `frakCInv z`, the dual image blow-up criterion and dual local classification
`frakSImg Z = frakSCDual C Z = frakSCupDual Z`, the finite-dimensional dimension formula for
`frakSImg Z`, the duality identity `frakSIdCup Z = frakSCupDual C`, invariant-subspace rigidity
on inner product spaces, and the exact kernel-image duality `range C = ker Z ∧ ker C = range Z`
for `C ∈ frakCInv Z`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.19161».GoodPath.dual`, `Papers.«arxiv-2410.19161».GoodPath.mulUnit`,
  `Papers.«arxiv-2410.19161».GoodPath.unitMul`: dual good path and left/right invertible
  multiples of a good path.
* `Papers.«arxiv-2410.19161».mem_frakCInv_comm`, `Papers.«arxiv-2410.19161».simStar`,
  `Papers.«arxiv-2410.19161».frakCInv_nonempty_iff`,
  `Papers.«arxiv-2410.19161».cInv_mul_and_mul_cInv_of_mem_frakCInv`,
  `Papers.«arxiv-2410.19161».frakCInv_mul_unit`, `Papers.«arxiv-2410.19161».frakCInv_unit_mul`:
  symmetry, nonemptiness, annihilation, and unit transformation laws of `frakCInv`.
* `Papers.«arxiv-2410.19161».frakSCDualSubmodule`,
  `Papers.«arxiv-2410.19161».frakSImgSubalgebra`: `ℂ`-submodule structure on `frakSCDual c z` and
  `ℂ`-subalgebra structure on `frakSImg Z`.
* `Papers.«arxiv-2410.19161».frakNCupDual_eq_top_of_not_mapsTo_range_of_isClosed`,
  `Papers.«arxiv-2410.19161».frakNCupDual_eq_top_of_not_mapsTo_range_hilbert`,
  `Papers.«arxiv-2410.19161».isClosed_range_of_mem_frakCInv`: dual image blow-up criteria under
  closed range or on Hilbert spaces, together with closedness of `range Z` whenever `frakCInv Z`
  is nonempty.
* `Papers.«arxiv-2410.19161».frakSImg_subset_frakSCDual`,
  `Papers.«arxiv-2410.19161».GoodPath.frakSCDual_subset_frakSCupDual`,
  `Papers.«arxiv-2410.19161».frakSImg_eq_frakSCDual_and_frakSCupDual_of_mem_frakCInv`,
  `Papers.«arxiv-2410.19161».finrank_frakSImgSubalgebra`: dual local classification on any
  complex normed/Banach space and dimension formula `n^2 - k * n + k^2` on `ℂ^n`.
* `Papers.«arxiv-2410.19161».frakSC_eq_frakSCDual`,
  `Papers.«arxiv-2410.19161».frakSIdCup_eq_frakSCupDual_of_mem_frakCInv`,
  `Papers.«arxiv-2410.19161».GoodPath.frakSIdCup_eq_frakSCupDual_cInv`: duality between primal
  and dual local inf-boundedness sets.
* `Papers.«arxiv-2410.19161».le_of_mapsTo_subset_of_ne_bot`,
  `Papers.«arxiv-2410.19161».mapsTo_eq_iff_trichotomy`,
  `Papers.«arxiv-2410.19161».frakSIdCup_eq_frakSCupDual_of_range_eq_ker`,
  `Papers.«arxiv-2410.19161».range_eq_ker_of_frakSIdCup_eq_frakSCupDual`,
  `Papers.«arxiv-2410.19161».range_eq_ker_and_ker_eq_range_of_mem_frakCInv`,
  `Papers.«arxiv-2410.19161».frakCInv_subset_frakCPrime`: invariant-subspace rigidity, converse
  duality characterization, and unconditional inclusion `frakCInv Z ⊆ frakCPrime Z`.

## Source correspondence

* `prop:general-good-path-duality` (`conjugating-by-singular-operators-v11.tex`, lines 543–551):
  `GoodPath.dual`, `GoodPath.dual_cInv`, `GoodPath.dual_e`, `GoodPath.dual_c`,
  `GoodPath.dual_eval`.
* `thm:properties-of-C1(Z)` and Remark (lines 563–582): `mem_frakCInv_comm`, `simStar`,
  `simStar_symm`, `frakCInv_nonempty_iff`, `cInv_mul_and_mul_cInv_of_mem_frakCInv`,
  `GoodPath.mulUnit`, `GoodPath.unitMul`, `frakCInv_mul_unit`, `frakCInv_unit_mul`.
* Dual definitions (lines 592–610): `frakSCDualSubmodule`, `frakSImgSubalgebra`,
  `frakSIdPwContDual`.
* `lemma:image-criterion` (lines 615–629): `mapsTo_range_closure_of_mem_frakSCupDual`,
  `frakNCupDual_eq_top_of_not_mapsTo_range_of_isClosed`,
  `frakSCupDual_subset_frakSImg_of_isClosed`,
  `frakNCupDual_eq_top_of_not_mapsTo_range_hilbert`,
  `frakSCupDual_subset_frakSImg_hilbert`, `isClosed_range_of_mem_frakCInv`.
* Proposition and Lemma (lines 633–654): `frakSImg_subset_frakSCDual_of_mul_eq_zero`,
  `frakSImg_subset_frakSCDual`, `GoodPath.frakSCDual_subset_frakSIdPwContDual`,
  `GoodPath.frakSCDual_subset_frakSCupDual`.
* `thm:dual-local-classification` (lines 655–663): `GoodPath.frakSImg_eq_chain`,
  `frakSImg_eq_frakSCDual_of_mem_frakCInv`, `frakSCupDual_eq_frakSCDual_of_mem_frakCInv`,
  `frakSCupDual_eq_frakSImg_of_mem_frakCInv`,
  `frakSImg_eq_frakSCDual_and_frakSCupDual_of_mem_frakCInv`,
  `frakSCupDual_eq_frakSImg_of_nonempty`.
* `prop:Simg-dimension-calculation` (lines 668–678): `finrank_frakSImgSubalgebra`.
* `lemma:S_C=S_Z*` (lines 682–689): `frakSC_eq_frakSCDual`,
  `frakSCSubmodule_eq_frakSCDualSubmodule`.
* `thm:good-paths-give-vee=vee*` (lines 691–700): `frakSIdCup_eq_frakSCupDual_of_mem_frakCInv`,
  `GoodPath.frakSIdCup_eq_frakSCupDual_cInv`.
* `lemma:same-invariant-matrices-imply-equal` (lines 707–719): `le_of_mapsTo_subset_of_ne_bot`,
  `mapsTo_eq_iff_trichotomy`, `eq_of_mapsTo_eq_of_not_bot_top`, `eq_of_mapsTo_eq_of_ne_bot`.
* `thm:vee=vee*-iff-img=ker` (lines 721–739): `frakSIdCup_eq_frakSCupDual_of_range_eq_ker`,
  `range_eq_ker_of_frakSIdCup_eq_frakSCupDual`,
  `range_eq_ker_of_frakSIdCup_eq_frakSCupDual_of_ne_zero_of_not_isUnit`.
* `corollary:C-in-C1Z-implies-imgC=kerZ` (lines 741–748):
  `range_eq_ker_of_mem_frakCInv`, `ker_eq_range_of_mem_frakCInv`,
  `range_eq_ker_and_ker_eq_range_of_mem_frakCInv`, `frakCInv_subset_frakCPrime`.

## Formalization notes

* In `lemma:image-criterion`, on non-reflexive Banach spaces when `range Z` is not closed (as
  witnessed by `1 - S_R` on `c₀(ℕ)` in `Errata.lean`), `frakNCupDual A Z` can be finite even when
  `¬ Set.MapsTo A (LinearMap.range Z) (LinearMap.range Z)`. Both clean sufficient conditions hold:
  (i) whenever `IsClosed (LinearMap.range Z : Set X)` on any complex normed/Banach space, and (ii)
  unconditionally on any complex Hilbert space. Because `C ∈ frakCInv Z` implies `range Z = ker C`
  is closed (`isClosed_range_of_mem_frakCInv`), all downstream classification theorems hold
  unconditionally on any complex normed/Banach space.
* In `lemma:same-invariant-matrices-imply-equal` and `thm:vee=vee*-iff-img=ker`(a), the trivial
  subspaces `⊥` and `⊤` share the same invariant-operator algebra `Set.univ` (so `Z = 0, C = 0` on
  `ℂ^n` for `n ≥ 1` has `frakSIdCup 0 = Set.univ = frakSCupDual 0` while `range 0 = ⊥ ≠ ⊤ =
  ker 0`; see `Errata.lean`). Including `U' ≠ ⊥` for inclusion and excluding `{U, U'} = {⊥, ⊤}`
  (for instance under `Z ≠ 0 ∧ ¬ IsUnit Z`) yields the sharp statements, and in `thm:vee=vee*-iff-
  img=ker`(a) on infinite-dimensional Hilbert spaces one also assumes `(frakCInv Z).Nonempty` and
  `(frakCInv C).Nonempty` so `frakSIdCup Z = frakSKer Z` and `frakSCupDual C = frakSImg C`.
  Notably, `corollary:C-in-C1Z-implies-imgC=kerZ` (`range C = ker Z ∧ ker C = range Z` for
  `C ∈ frakCInv Z`) holds unconditionally on every complex normed space via the constant-term
  Laurent identities.
-/

public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Good-Path Coefficient Duality and Properties of `frakCInv` -/

section GoodPathDuality

variable {V : Type*} [NormedRing V] [NormedAlgebra ℂ V]

private lemma real_smul_eq_complex_smul' (t : ℝ) (x : V) : t • x = (t : ℂ) • x :=
  (Complex.coe_smul t x).symm

private lemma smul_inv_mul_smul_cancel {t : ℝ} (ht : t ≠ 0) (x y : V) :
    (t • x) * (t⁻¹ • y) = x * y := by
  rw [real_smul_eq_complex_smul', real_smul_eq_complex_smul', smul_mul_assoc, mul_smul_comm,
    smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht, Complex.ofReal_one, one_smul]

/-- Dual good path `g.cInv + t • g.c t` converging to `g.cInv`, with simple-pole Laurent inverse
`t⁻¹ • z + g.e t`. -/
def GoodPath.dual {z : V} (g : GoodPath z) : GoodPath g.cInv :=
  GoodPath.mk' g.c g.cSeries g.c_hasFPowerSeriesAt z g.e g.series g.hasFPowerSeriesAt
    (by
      filter_upwards [g.inv_mul, self_mem_nhdsWithin] with t ht (hpos : 0 < t)
      have ht0 : t ≠ 0 := ne_of_gt hpos
      have h1 : g.cInv + t • g.c t = t • (t⁻¹ • g.cInv + g.c t) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul]
      have h2 : t⁻¹ • z + g.e t = t⁻¹ • (z + t • g.e t) := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ ht0, one_smul]
      rw [h1, h2, smul_inv_mul_smul_cancel ht0, ht])
    (by
      filter_upwards [g.mul_inv, self_mem_nhdsWithin] with t ht (hpos : 0 < t)
      have ht0 : t ≠ 0 := ne_of_gt hpos
      have h1 : t⁻¹ • z + g.e t = t⁻¹ • (z + t • g.e t) := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ ht0, one_smul]
      have h2 : g.cInv + t • g.c t = t • (t⁻¹ • g.cInv + g.c t) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ ht0, one_smul]
      have hcancel := smul_inv_mul_smul_cancel (inv_ne_zero ht0)
        (z + t • g.e t) (t⁻¹ • g.cInv + g.c t)
      simpa [h1, h2, inv_inv] using hcancel.trans ht)

@[simp, grind =]
theorem GoodPath.dual_cInv {z : V} (g : GoodPath z) : g.dual.cInv = z := by rfl

@[simp, grind =]
theorem GoodPath.dual_e {z : V} (g : GoodPath z) : g.dual.e = g.c := by rfl

@[simp, grind =]
theorem GoodPath.dual_c {z : V} (g : GoodPath z) : g.dual.c = g.e := by rfl

theorem GoodPath.dual_eval {z : V} (g : GoodPath z) (t : ℝ) :
    g.dual.eval t = g.cInv + t • g.c t := by rfl

/-- Symmetry of polar residue membership: `c ∈ frakCInv z` if and only if `z ∈ frakCInv c`. -/
theorem mem_frakCInv_comm {c z : V} : c ∈ frakCInv z ↔ z ∈ frakCInv c := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.dual, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.dual, rfl⟩

/-- The duality relation `c ∼* z` asserting that `c` is the `(-1)`st Laurent coefficient of the
inverse of a good path to `z`. -/
def simStar (c z : V) : Prop := c ∈ frakCInv z

theorem simStar_def (c z : V) : simStar c z = (c ∈ frakCInv z) := by rfl

@[simp, grind =]
theorem simStar_iff (c z : V) : simStar c z ↔ c ∈ frakCInv z := by rfl

/-- Symmetry of the coefficient duality relation `simStar`. -/
theorem simStar_symm {c z : V} (h : simStar c z) : simStar z c :=
  mem_frakCInv_comm.mp h

/-- Equivalence of `simStar c z` and `simStar z c`. -/
theorem simStar_comm {c z : V} : simStar c z ↔ simStar z c :=
  mem_frakCInv_comm

/-- The polar residue set `frakCInv z` is nonempty if and only if there exists a good path
converging to `z`. -/
theorem frakCInv_nonempty_iff (z : V) : (frakCInv z).Nonempty ↔ Nonempty (GoodPath z) := by
  constructor
  · rintro ⟨_, g, rfl⟩
    exact ⟨g⟩
  · rintro ⟨g⟩
    exact ⟨g.cInv, g, rfl⟩

/-- Left annihilation `c * z = 0` for any polar residue `c ∈ frakCInv z`. -/
theorem cInv_mul_of_mem_frakCInv {z c : V} (hc : c ∈ frakCInv z) : c * z = 0 := by
  obtain ⟨g, rfl⟩ := hc
  exact g.cInv_mul

/-- Right annihilation `z * c = 0` for any polar residue `c ∈ frakCInv z`. -/
theorem mul_cInv_of_mem_frakCInv {z c : V} (hc : c ∈ frakCInv z) : z * c = 0 := by
  obtain ⟨g, rfl⟩ := hc
  exact g.mul_cInv

/-- Two-sided annihilation `c * z = 0 ∧ z * c = 0` for any polar residue `c ∈ frakCInv z`. -/
theorem cInv_mul_and_mul_cInv_of_mem_frakCInv {z c : V} (hc : c ∈ frakCInv z) :
    c * z = 0 ∧ z * c = 0 :=
  ⟨cInv_mul_of_mem_frakCInv hc, mul_cInv_of_mem_frakCInv hc⟩

/-- Right-multiplying a good path `g` to `z` by a unit `p : Vˣ` yields a good path to `z * p`
with polar residue `p⁻¹ * g.cInv` and regular inverse term `p⁻¹ * g.c t`. -/
def GoodPath.mulUnit {z : V} (g : GoodPath z) (p : Vˣ) : GoodPath (z * (p : V)) :=
  let he : AnalyticAt ℝ (fun t : ℝ ↦ g.e t * (p : V)) 0 :=
    g.hasFPowerSeriesAt.analyticAt.mul analyticAt_const
  let hc : AnalyticAt ℝ (fun t : ℝ ↦ (↑p⁻¹ : V) * g.c t) 0 :=
    analyticAt_const.mul g.c_hasFPowerSeriesAt.analyticAt
  GoodPath.mk' (fun t ↦ g.e t * (p : V)) he.choose he.choose_spec
    ((↑p⁻¹ : V) * g.cInv) (fun t ↦ (↑p⁻¹ : V) * g.c t) hc.choose hc.choose_spec
    (by
      filter_upwards [g.mul_inv] with t ht
      have h1 : z * (p : V) + t • (g.e t * (p : V)) = (z + t • g.e t) * (p : V) := by
        rw [add_mul, real_smul_eq_complex_smul', real_smul_eq_complex_smul', smul_mul_assoc]
      have h2 : t⁻¹ • ((↑p⁻¹ : V) * g.cInv) + (↑p⁻¹ : V) * g.c t =
          (↑p⁻¹ : V) * (t⁻¹ • g.cInv + g.c t) := by
        rw [mul_add, real_smul_eq_complex_smul', real_smul_eq_complex_smul', mul_smul_comm]
      calc
        (z * (p : V) + t • (g.e t * (p : V))) *
            (t⁻¹ • ((↑p⁻¹ : V) * g.cInv) + (↑p⁻¹ : V) * g.c t)
            = (z + t • g.e t) * ((p : V) * (↑p⁻¹ : V)) * (t⁻¹ • g.cInv + g.c t) := by
          rw [h1, h2]; simp [mul_assoc]
        _ = 1 := by rw [Units.mul_inv, mul_one, ht])
    (by
      filter_upwards [g.inv_mul] with t ht
      have h1 : t⁻¹ • ((↑p⁻¹ : V) * g.cInv) + (↑p⁻¹ : V) * g.c t =
          (↑p⁻¹ : V) * (t⁻¹ • g.cInv + g.c t) := by
        rw [mul_add, real_smul_eq_complex_smul', real_smul_eq_complex_smul', mul_smul_comm]
      have h2 : z * (p : V) + t • (g.e t * (p : V)) = (z + t • g.e t) * (p : V) := by
        rw [add_mul, real_smul_eq_complex_smul', real_smul_eq_complex_smul', smul_mul_assoc]
      calc
        (t⁻¹ • ((↑p⁻¹ : V) * g.cInv) + (↑p⁻¹ : V) * g.c t) *
            (z * (p : V) + t • (g.e t * (p : V)))
            = (↑p⁻¹ : V) * ((t⁻¹ • g.cInv + g.c t) * (z + t • g.e t)) * (p : V) := by
          rw [h1, h2]; simp [mul_assoc]
        _ = 1 := by rw [ht, mul_one, Units.inv_mul])

@[simp, grind =]
theorem GoodPath.mulUnit_cInv {z : V} (g : GoodPath z) (p : Vˣ) :
    (g.mulUnit p).cInv = (↑p⁻¹ : V) * g.cInv := by rfl

@[simp, grind =]
theorem GoodPath.mulUnit_e_apply {z : V} (g : GoodPath z) (p : Vˣ) (t : ℝ) :
    (g.mulUnit p).e t = g.e t * (p : V) := by rfl

@[simp, grind =]
theorem GoodPath.mulUnit_c_apply {z : V} (g : GoodPath z) (p : Vˣ) (t : ℝ) :
    (g.mulUnit p).c t = (↑p⁻¹ : V) * g.c t := by rfl

theorem GoodPath.mulUnit_eval {z : V} (g : GoodPath z) (p : Vˣ) (t : ℝ) :
    (g.mulUnit p).eval t = z * (p : V) + t • (g.e t * (p : V)) := by rfl

/-- Left-multiplying a good path `g` to `z` by a unit `p : Vˣ` yields a good path to `p * z`
with polar residue `g.cInv * p⁻¹` and regular inverse term `g.c t * p⁻¹`. -/
def GoodPath.unitMul {z : V} (g : GoodPath z) (p : Vˣ) : GoodPath ((p : V) * z) :=
  let he : AnalyticAt ℝ (fun t : ℝ ↦ (p : V) * g.e t) 0 :=
    analyticAt_const.mul g.hasFPowerSeriesAt.analyticAt
  let hc : AnalyticAt ℝ (fun t : ℝ ↦ g.c t * (↑p⁻¹ : V)) 0 :=
    g.c_hasFPowerSeriesAt.analyticAt.mul analyticAt_const
  GoodPath.mk' (fun t ↦ (p : V) * g.e t) he.choose he.choose_spec
    (g.cInv * (↑p⁻¹ : V)) (fun t ↦ g.c t * (↑p⁻¹ : V)) hc.choose hc.choose_spec
    (by
      filter_upwards [g.mul_inv] with t ht
      have h1 : (p : V) * z + t • ((p : V) * g.e t) = (p : V) * (z + t • g.e t) := by
        rw [mul_add, real_smul_eq_complex_smul', real_smul_eq_complex_smul', mul_smul_comm]
      have h2 : t⁻¹ • (g.cInv * (↑p⁻¹ : V)) + g.c t * (↑p⁻¹ : V) =
          (t⁻¹ • g.cInv + g.c t) * (↑p⁻¹ : V) := by
        rw [add_mul, real_smul_eq_complex_smul', real_smul_eq_complex_smul', smul_mul_assoc]
      calc
        ((p : V) * z + t • ((p : V) * g.e t)) *
            (t⁻¹ • (g.cInv * (↑p⁻¹ : V)) + g.c t * (↑p⁻¹ : V))
            = (p : V) * ((z + t • g.e t) * (t⁻¹ • g.cInv + g.c t)) * (↑p⁻¹ : V) := by
          rw [h1, h2]; simp [mul_assoc]
        _ = 1 := by rw [ht, mul_one, Units.mul_inv])
    (by
      filter_upwards [g.inv_mul] with t ht
      have h1 : t⁻¹ • (g.cInv * (↑p⁻¹ : V)) + g.c t * (↑p⁻¹ : V) =
          (t⁻¹ • g.cInv + g.c t) * (↑p⁻¹ : V) := by
        rw [add_mul, real_smul_eq_complex_smul', real_smul_eq_complex_smul', smul_mul_assoc]
      have h2 : (p : V) * z + t • ((p : V) * g.e t) = (p : V) * (z + t • g.e t) := by
        rw [mul_add, real_smul_eq_complex_smul', real_smul_eq_complex_smul', mul_smul_comm]
      calc
        (t⁻¹ • (g.cInv * (↑p⁻¹ : V)) + g.c t * (↑p⁻¹ : V)) *
            ((p : V) * z + t • ((p : V) * g.e t))
            = (t⁻¹ • g.cInv + g.c t) * ((↑p⁻¹ : V) * (p : V)) * (z + t • g.e t) := by
          rw [h1, h2]; simp [mul_assoc]
        _ = 1 := by rw [Units.inv_mul, mul_one, ht])

@[simp, grind =]
theorem GoodPath.unitMul_cInv {z : V} (g : GoodPath z) (p : Vˣ) :
    (g.unitMul p).cInv = g.cInv * (↑p⁻¹ : V) := by rfl

@[simp, grind =]
theorem GoodPath.unitMul_e_apply {z : V} (g : GoodPath z) (p : Vˣ) (t : ℝ) :
    (g.unitMul p).e t = (p : V) * g.e t := by rfl

@[simp, grind =]
theorem GoodPath.unitMul_c_apply {z : V} (g : GoodPath z) (p : Vˣ) (t : ℝ) :
    (g.unitMul p).c t = g.c t * (↑p⁻¹ : V) := by rfl

theorem GoodPath.unitMul_eval {z : V} (g : GoodPath z) (p : Vˣ) (t : ℝ) :
    (g.unitMul p).eval t = (p : V) * z + t • ((p : V) * g.e t) := by rfl

/-- Right-multiplication transformation law for polar residues:
`frakCInv (z * p) = (p⁻¹ * ·) '' frakCInv z`. -/
theorem frakCInv_mul_unit (z : V) (p : Vˣ) :
    frakCInv (z * (p : V)) = (fun c ↦ (↑p⁻¹ : V) * c) '' frakCInv z := by
  ext d
  constructor
  · rintro ⟨g, rfl⟩
    have hz : z * (p : V) * (↑p⁻¹ : V) = z := by simp [mul_assoc]
    have hmem : (↑(p⁻¹)⁻¹ : V) * g.cInv ∈ frakCInv (z * (p : V) * (↑p⁻¹ : V)) :=
      ⟨g.mulUnit p⁻¹, rfl⟩
    refine ⟨(p : V) * g.cInv, ?_, by simp [← mul_assoc]⟩
    simpa [hz] using hmem
  · rintro ⟨c, ⟨g, rfl⟩, rfl⟩
    exact ⟨g.mulUnit p, rfl⟩

/-- Left-multiplication transformation law for polar residues:
`frakCInv (p * z) = (· * p⁻¹) '' frakCInv z`. -/
theorem frakCInv_unit_mul (z : V) (p : Vˣ) :
    frakCInv ((p : V) * z) = (fun c ↦ c * (↑p⁻¹ : V)) '' frakCInv z := by
  ext d
  constructor
  · rintro ⟨g, rfl⟩
    have hz : (↑p⁻¹ : V) * ((p : V) * z) = z := by simp [← mul_assoc]
    have hmem : g.cInv * (↑(p⁻¹)⁻¹ : V) ∈ frakCInv ((↑p⁻¹ : V) * ((p : V) * z)) :=
      ⟨g.unitMul p⁻¹, rfl⟩
    refine ⟨g.cInv * (p : V), ?_, by simp [mul_assoc]⟩
    simpa [hz] using hmem
  · rintro ⟨c, ⟨g, rfl⟩, rfl⟩
    exact ⟨g.unitMul p, rfl⟩

end GoodPathDuality

/-! ### Dual Annihilator Submodule, Image-Invariant Subalgebra, and Dual Pathwise Set -/

section DualAlgebraicStructures

variable {V X : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The dual two-sided annihilator set `frakSCDual c z = {a : V | c * a * z = 0}` as a
`ℂ`-submodule of `V`. -/
def frakSCDualSubmodule (c z : V) : Submodule ℂ V where
  carrier := frakSCDual c z
  zero_mem' := by simp [mem_frakSCDual_iff]
  add_mem' {a b} ha hb := by
    rw [mem_frakSCDual_iff] at ha hb ⊢
    rw [mul_add, add_mul, ha, hb, add_zero]
  smul_mem' r {a} ha := by
    rw [mem_frakSCDual_iff] at ha ⊢
    rw [mul_smul_comm, smul_mul_assoc, ha, smul_zero]

@[simp]
theorem coe_frakSCDualSubmodule (c z : V) :
    (frakSCDualSubmodule c z : Set V) = frakSCDual c z := by rfl

@[simp]
theorem mem_frakSCDualSubmodule (c z a : V) :
    a ∈ frakSCDualSubmodule c z ↔ a ∈ frakSCDual c z := by rfl

/-- The set `frakSImg Z` of bounded operators leaving `range Z` invariant forms a `ℂ`-subalgebra
of `X →L[ℂ] X`. -/
def frakSImgSubalgebra (Z : X →L[ℂ] X) : Subalgebra ℂ (X →L[ℂ] X) where
  carrier := frakSImg Z
  mul_mem' {A B} hA hB _ hx := hA (hB hx)
  one_mem' _ hx := hx
  add_mem' {A B} hA hB _ hx := (LinearMap.range (Z : X →ₗ[ℂ] X)).add_mem (hA hx) (hB hx)
  zero_mem' _ _ := (LinearMap.range (Z : X →ₗ[ℂ] X)).zero_mem
  algebraMap_mem' c _ hx := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (LinearMap.range (Z : X →ₗ[ℂ] X)).smul_mem c hx

@[simp]
theorem coe_frakSImgSubalgebra (Z : X →L[ℂ] X) :
    (frakSImgSubalgebra Z : Set (X →L[ℂ] X)) = frakSImg Z := by rfl

@[simp]
theorem mem_frakSImgSubalgebra (Z A : X →L[ℂ] X) :
    A ∈ frakSImgSubalgebra Z ↔ A ∈ frakSImg Z := by rfl

omit [NormedAlgebra ℂ V] in
/-- Dual continuous pathwise boundedness set of elements `a : V` for which
`‖Ring.inverse (u t) * a * u t‖₊` is eventually bounded as `t → 0⁺`. -/
def frakSIdPwContDual (u : ℝ → V) : Set V :=
  {a : V |
    Filter.limsup (fun t : ℝ ↦ (‖Ring.inverse (u t) * a * u t‖₊ : ℝ≥0∞))
      (nhdsWithin 0 (Set.Ioi 0)) < ⊤}

omit [NormedAlgebra ℂ V] in
theorem frakSIdPwContDual_def (u : ℝ → V) :
    frakSIdPwContDual u =
      {a : V |
        Filter.limsup (fun t : ℝ ↦ (‖Ring.inverse (u t) * a * u t‖₊ : ℝ≥0∞))
          (nhdsWithin 0 (Set.Ioi 0)) < ⊤} := by rfl

omit [NormedAlgebra ℂ V] in
/-- Eventual norm-bound characterization of membership in `frakSIdPwContDual`. -/
@[simp, grind =]
theorem mem_frakSIdPwContDual_iff (u : ℝ → V) (a : V) :
    a ∈ frakSIdPwContDual u ↔
      ∃ M : ℝ≥0, ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        ‖Ring.inverse (u t) * a * u t‖₊ ≤ M := by
  rw [frakSIdPwContDual_def, Set.mem_ofPred_eq, Filter.limsup_eq, sInf_lt_iff]
  constructor
  · rintro ⟨b, hb, hbt⟩
    refine ⟨b.toNNReal, ?_⟩
    rw [← ENNReal.coe_toNNReal hbt.ne] at hb
    exact hb.mono fun _ ht ↦ ENNReal.coe_le_coe.mp ht
  · rintro ⟨M, hM⟩
    exact ⟨M, hM.mono fun _ ht ↦ ENNReal.coe_le_coe.mpr ht, ENNReal.coe_lt_top⟩

/-- Any element dual-pathwise bounded along an eventually invertible continuous path `u(t) → z`
belongs to `frakSCupDual z`. -/
theorem frakSIdPwContDual_subset_frakSCupDual {z : V} {u : ℝ → V}
    (hu_lim : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (𝓝 z))
    (hu_unit : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (u t)) :
    frakSIdPwContDual u ⊆ frakSCupDual z := by
  intro a ha
  obtain ⟨M, hM⟩ := (mem_frakSIdPwContDual_iff u a).mp ha
  rw [mem_frakSCupDual_iff, frakNCupDual_lt_top_iff]
  refine ⟨M, fun r hr ↦ ?_⟩
  have hball : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ‖u t - z‖ < r := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hu_lim r hr
  obtain ⟨t, ht_r, hunit, ht_M⟩ := (hball.and (hu_unit.and hM)).exists
  let v : Vˣ := hunit.unit
  have hv : (v : V) = u t := IsUnit.unit_spec hunit
  refine ⟨v, by simpa [hv] using ht_r, ?_⟩
  simpa [← hv, Ring.inverse_unit] using ht_M

end DualAlgebraicStructures

/-! ### The Dual Image Criterion (Closed-Range and Hilbert-Space Versions) -/

section ImageCriterion

private lemma exists_bounded_tendsto_range_of_frakNCupDual_lt_top
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A Z : X →L[ℂ] X} (hfin : frakNCupDual A Z < ⊤)
    {x : X} (hx : x ∈ LinearMap.range (Z : X →ₗ[ℂ] X)) :
    ∃ (v : ℕ → X) (B : ℝ), 0 ≤ B ∧ (∀ k : ℕ, ‖v k‖ ≤ B) ∧
      Filter.Tendsto (fun k : ℕ ↦ Z (v k)) Filter.atTop (𝓝 (A x)) := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨M, hM⟩ := (frakNCupDual_lt_top_iff A Z).mp hfin
  have hex : ∀ k : ℕ, ∃ U : (X →L[ℂ] X)ˣ,
      ‖(U : X →L[ℂ] X) - Z‖ < 1 / ((k : ℝ) + 1) ∧
        ‖(↑U⁻¹ : X →L[ℂ] X) * A * (U : X →L[ℂ] X)‖₊ ≤ M :=
    fun k ↦ hM (1 / ((k : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos k))
  choose U hU_dist hU_bound using hex
  let v : ℕ → X := fun k ↦ ((↑(U k)⁻¹ : X →L[ℂ] X) * A * (U k : X →L[ℂ] X)) y
  let B : ℝ := (M : ℝ) * ‖y‖
  have hB : 0 ≤ B := by positivity
  have hv_norm : ∀ k : ℕ, ‖v k‖ ≤ B := fun k ↦ by
    have hb : ‖(↑(U k)⁻¹ : X →L[ℂ] X) * A * (U k : X →L[ℂ] X)‖ ≤ (M : ℝ) := by
      exact_mod_cast hU_bound k
    exact (ContinuousLinearMap.le_opNorm _ y).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg y))
  refine ⟨v, B, hB, hv_norm, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := B + ‖A‖ * ‖y‖ + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hC_pos)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have hUv : (U k : X →L[ℂ] X) (v k) = A ((U k : X →L[ℂ] X) y) := by
    change ((U k : X →L[ℂ] X) * ((↑(U k)⁻¹ : X →L[ℂ] X) * A * (U k : X →L[ℂ] X))) y =
      A ((U k : X →L[ℂ] X) y)
    have hmul : (U k : X →L[ℂ] X) * ((↑(U k)⁻¹ : X →L[ℂ] X) * A * (U k : X →L[ℂ] X)) =
        A * (U k : X →L[ℂ] X) := by
      calc
        (U k : X →L[ℂ] X) * ((↑(U k)⁻¹ : X →L[ℂ] X) * A * (U k : X →L[ℂ] X))
            = ((U k : X →L[ℂ] X) * ↑(U k)⁻¹) * A * (U k : X →L[ℂ] X) := by simp [mul_assoc]
        _ = A * (U k : X →L[ℂ] X) := by rw [Units.mul_inv, one_mul]
    rw [hmul]; rfl
  have hdiff : Z (v k) - A (Z y) =
      (Z - (U k : X →L[ℂ] X)) (v k) + A (((U k : X →L[ℂ] X) - Z) y) := by
    simp [map_sub, hUv]
  have hrk : ‖(U k : X →L[ℂ] X) - Z‖ ≤ 1 / ((N : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := Nat.cast_add_one_pos N
    have hle : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    exact (hU_dist k).le.trans (one_div_le_one_div_of_le hpos hle)
  have hnorm1 : ‖(Z - (U k : X →L[ℂ] X)) (v k)‖ ≤ (1 / ((N : ℝ) + 1)) * B := by
    calc
      ‖(Z - (U k : X →L[ℂ] X)) (v k)‖
          ≤ ‖Z - (U k : X →L[ℂ] X)‖ * ‖v k‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖(U k : X →L[ℂ] X) - Z‖ * ‖v k‖ := by rw [norm_sub_rev]
      _ ≤ (1 / ((N : ℝ) + 1)) * B :=
        mul_le_mul hrk (hv_norm k) (norm_nonneg _) (by positivity)
  have hnorm2 : ‖A (((U k : X →L[ℂ] X) - Z) y)‖ ≤ (1 / ((N : ℝ) + 1)) * (‖A‖ * ‖y‖) := by
    calc
      ‖A (((U k : X →L[ℂ] X) - Z) y)‖
          ≤ ‖A‖ * ‖((U k : X →L[ℂ] X) - Z) y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A‖ * (‖(U k : X →L[ℂ] X) - Z‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg A)
      _ = ‖(U k : X →L[ℂ] X) - Z‖ * (‖A‖ * ‖y‖) := by ring
      _ ≤ (1 / ((N : ℝ) + 1)) * (‖A‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_right hrk (by positivity)
  calc
    ‖Z (v k) - A (Z y)‖
        ≤ ‖(Z - (U k : X →L[ℂ] X)) (v k)‖ + ‖A (((U k : X →L[ℂ] X) - Z) y)‖ := by
      rw [hdiff]; exact norm_add_le _ _
    _ ≤ (1 / ((N : ℝ) + 1)) * (B + ‖A‖ * ‖y‖) := by linarith
    _ ≤ (1 / ((N : ℝ) + 1)) * C :=
      mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (by positivity)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hN hC_pos
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-- On any complex normed space `X`, every operator `A ∈ frakSCupDual Z` maps `range Z` into the
topological closure `closure (range Z)`. -/
theorem mapsTo_range_closure_of_mem_frakSCupDual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z A : X →L[ℂ] X} (hA : A ∈ frakSCupDual Z) :
    Set.MapsTo A (LinearMap.range (Z : X →ₗ[ℂ] X))
      (closure (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X)) := by
  intro x hx
  obtain ⟨v, _, _, _, hv_lim⟩ :=
    exists_bounded_tendsto_range_of_frakNCupDual_lt_top hA hx
  exact mem_closure_of_tendsto hv_lim
    (Filter.Eventually.of_forall fun k ↦ LinearMap.mem_range_self _ (v k))

/-- Closed-range dual image criterion: on any complex normed space `X`, if `range Z` is closed
and `A` fails to map `range Z` into `range Z`, then `frakNCupDual A Z = ⊤`. -/
theorem frakNCupDual_eq_top_of_not_mapsTo_range_of_isClosed
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A Z : X →L[ℂ] X} (hclosed : IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X))
    (hA : ¬ Set.MapsTo A (LinearMap.range (Z : X →ₗ[ℂ] X)) (LinearMap.range (Z : X →ₗ[ℂ] X))) :
    frakNCupDual A Z = ⊤ := by
  by_contra hne
  have hlt : frakNCupDual A Z < ⊤ := lt_top_iff_ne_top.mpr hne
  have hmaps := mapsTo_range_closure_of_mem_frakSCupDual hlt
  rw [hclosed.closure_eq] at hmaps
  exact hA hmaps

/-- If `range Z` is closed and `A` does not leave `range Z` invariant, then
`A ∉ frakSCupDual Z`. -/
theorem notMem_frakSCupDual_of_not_mapsTo_range_of_isClosed
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A Z : X →L[ℂ] X} (hclosed : IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X))
    (hA : ¬ Set.MapsTo A (LinearMap.range (Z : X →ₗ[ℂ] X)) (LinearMap.range (Z : X →ₗ[ℂ] X))) :
    A ∉ frakSCupDual Z := by
  rw [mem_frakSCupDual_iff, frakNCupDual_eq_top_of_not_mapsTo_range_of_isClosed hclosed hA]
  exact lt_irrefl ⊤

/-- When `range Z` is closed on a complex normed space `X`, `frakSCupDual Z ⊆ frakSImg Z`. -/
theorem frakSCupDual_subset_frakSImg_of_isClosed
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z : X →L[ℂ] X} (hclosed : IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X)) :
    frakSCupDual Z ⊆ frakSImg Z := by
  intro A hA
  rw [mem_frakSImg_iff]
  by_contra hnot
  exact notMem_frakSCupDual_of_not_mapsTo_range_of_isClosed hclosed hnot hA

/-- Hilbert-space dual image criterion: on any complex Hilbert space `X` (without assuming
`range Z` is closed), if `A` fails to map `range Z` into `range Z`, then `frakNCupDual A Z = ⊤`. -/
theorem frakNCupDual_eq_top_of_not_mapsTo_range_hilbert
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {A Z : X →L[ℂ] X}
    (hA : ¬ Set.MapsTo A (LinearMap.range (Z : X →ₗ[ℂ] X)) (LinearMap.range (Z : X →ₗ[ℂ] X))) :
    frakNCupDual A Z = ⊤ := by
  by_contra hne
  have hlt : frakNCupDual A Z < ⊤ := lt_top_iff_ne_top.mpr hne
  apply hA
  intro x hx
  obtain ⟨v, B, _, hv_norm, hv_lim⟩ :=
    exists_bounded_tendsto_range_of_frakNCupDual_lt_top hlt hx
  let 𝓕 : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have h𝓕_le : (𝓕 : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  have hex_lim : ∀ u : X, ∃ c ∈ Metric.closedBall (0 : ℂ) (B * ‖u‖),
      Filter.Tendsto (fun k : ℕ ↦ ⟪v k, u⟫_ℂ) (𝓕 : Filter ℕ) (𝓝 c) := by
    intro u
    have hmem : {k : ℕ | ⟪v k, u⟫_ℂ ∈ Metric.closedBall (0 : ℂ) (B * ‖u‖)} ∈ (𝓕 : Filter ℕ) :=
      Filter.univ_mem' fun k ↦ by
        simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
        exact (norm_inner_le_norm (v k) u).trans
          (mul_le_mul_of_nonneg_right (hv_norm k) (norm_nonneg u))
    have hmap : Ultrafilter.map (fun k : ℕ ↦ ⟪v k, u⟫_ℂ) 𝓕 ≤
        Filter.principal (Metric.closedBall (0 : ℂ) (B * ‖u‖)) :=
      Filter.le_principal_iff.mpr hmem
    obtain ⟨c, hc_mem, hc_lim⟩ :=
      isCompact_iff_ultrafilter_le_nhds.mp (isCompact_closedBall (0 : ℂ) (B * ‖u‖))
        (Ultrafilter.map (fun k : ℕ ↦ ⟪v k, u⟫_ℂ) 𝓕) hmap
    exact ⟨c, hc_mem, hc_lim⟩
  choose f₀ hf₀_ball hf₀_lim using hex_lim
  let fLin : X →ₗ[ℂ] ℂ :=
    { toFun := f₀
      map_add' := fun u₁ u₂ ↦ by
        have hsum : Filter.Tendsto (fun k : ℕ ↦ ⟪v k, u₁ + u₂⟫_ℂ) (𝓕 : Filter ℕ)
            (𝓝 (f₀ u₁ + f₀ u₂)) := by
          simpa [inner_add_right] using (hf₀_lim u₁).add (hf₀_lim u₂)
        exact tendsto_nhds_unique (hf₀_lim (u₁ + u₂)) hsum
      map_smul' := fun r u ↦ by
        have hsmul : Filter.Tendsto (fun k : ℕ ↦ ⟪v k, r • u⟫_ℂ) (𝓕 : Filter ℕ)
            (𝓝 (r • f₀ u)) := by
          simpa [inner_smul_right] using (hf₀_lim u).const_smul r
        exact tendsto_nhds_unique (hf₀_lim (r • u)) hsmul }
  let fCLM : StrongDual ℂ X :=
    fLin.mkContinuous B fun u ↦ by
      simpa [fLin, Metric.mem_closedBall, dist_zero_right] using hf₀_ball u
  let vLim : X := (InnerProductSpace.toDual ℂ X).symm fCLM
  have hvLim_inner : ∀ u : X, ⟪vLim, u⟫_ℂ = f₀ u := fun u ↦ by
    simp [vLim, fCLM, fLin]
  have hZ_eq : ∀ w : X, ⟪Z vLim, w⟫_ℂ = ⟪A x, w⟫_ℂ := fun w ↦ by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ ⟪Z (v k), w⟫_ℂ) (𝓕 : Filter ℕ)
        (𝓝 ⟪Z vLim, w⟫_ℂ) := by
      have hadj := hf₀_lim (ContinuousLinearMap.adjoint Z w)
      rw [← hvLim_inner, ContinuousLinearMap.adjoint_inner_right] at hadj
      simpa [ContinuousLinearMap.adjoint_inner_right] using hadj
    have h2 : Filter.Tendsto (fun k : ℕ ↦ ⟪Z (v k), w⟫_ℂ) (𝓕 : Filter ℕ)
        (𝓝 ⟪A x, w⟫_ℂ) := by
      have hcont : Continuous fun y : X ↦ ⟪y, w⟫_ℂ :=
        continuous_id.inner continuous_const
      exact (hcont.tendsto (A x)).comp (hv_lim.mono_left h𝓕_le)
    exact tendsto_nhds_unique h1 h2
  have hdiff_zero : ⟪Z vLim - A x, Z vLim - A x⟫_ℂ = 0 := by
    rw [inner_sub_left, hZ_eq (Z vLim - A x), sub_self]
  exact ⟨vLim, sub_eq_zero.mp (inner_self_eq_zero.mp hdiff_zero)⟩

/-- On any complex Hilbert space `X`, if `A` does not leave `range Z` invariant, then
`A ∉ frakSCupDual Z`. -/
theorem notMem_frakSCupDual_of_not_mapsTo_range_hilbert
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {A Z : X →L[ℂ] X}
    (hA : ¬ Set.MapsTo A (LinearMap.range (Z : X →ₗ[ℂ] X)) (LinearMap.range (Z : X →ₗ[ℂ] X))) :
    A ∉ frakSCupDual Z := by
  rw [mem_frakSCupDual_iff, frakNCupDual_eq_top_of_not_mapsTo_range_hilbert hA]
  exact lt_irrefl ⊤

/-- Unconditional inclusion `frakSCupDual Z ⊆ frakSImg Z` on any complex Hilbert space `X`. -/
theorem frakSCupDual_subset_frakSImg_hilbert
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (Z : X →L[ℂ] X) :
    frakSCupDual Z ⊆ frakSImg Z := by
  intro A hA
  rw [mem_frakSImg_iff]
  by_contra hnot
  exact notMem_frakSCupDual_of_not_mapsTo_range_hilbert hnot hA

/-- Whenever `Z : X →L[ℂ] X` on a complex normed space `X` admits a polar residue
`C ∈ frakCInv Z`, the range of `Z` equals the kernel of `1 - Z * g.c 0` and is therefore closed. -/
theorem isClosed_range_of_mem_frakCInv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z C : X →L[ℂ] X} (hC : C ∈ frakCInv Z) :
    IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) := by
  obtain ⟨g, rfl⟩ := hC
  have hset : (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) =
      (LinearMap.ker ((1 - Z * g.c 0 : X →L[ℂ] X) : X →ₗ[ℂ] X) : Set X) := by
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩
      have hid := congrArg (fun T : X →L[ℂ] X ↦ T (Z x)) g.mul_c_zero_add_e_zero_mul
      have hcz : g.cInv (Z x) = 0 := by
        change (g.cInv * Z) x = 0
        rw [g.cInv_mul, zero_apply]
      have hproj : Z (g.c 0 (Z x)) = Z x := by
        simpa [hcz] using hid
      change (1 - Z * g.c 0) (Z x) = 0
      simp [hproj]
    · intro hy
      refine ⟨g.c 0 y, ?_⟩
      have hsub : y - Z (g.c 0 y) = 0 := by
        simpa using hy
      exact (sub_eq_zero.mp hsub).symm
  rw [hset]
  exact ContinuousLinearMap.isClosed_ker (1 - Z * g.c 0)

end ImageCriterion

/-! ### Dual Local Classification and Dimension of `frakSImg` -/

section DualClassification

/-- If `C * Z = 0` in `X →L[ℂ] X`, every operator leaving `range Z` invariant satisfies
`C * A * Z = 0`, so `frakSImg Z ⊆ frakSCDual C Z`. -/
theorem frakSImg_subset_frakSCDual_of_mul_eq_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z C : X →L[ℂ] X} (hCZ : C * Z = 0) :
    frakSImg Z ⊆ frakSCDual C Z := by
  intro A hA
  rw [mem_frakSCDual_iff]
  ext x
  obtain ⟨y, hy⟩ := hA (LinearMap.mem_range_self (Z : X →ₗ[ℂ] X) x)
  simp only [ContinuousLinearMap.coe_coe] at hy
  change C (A (Z x)) = 0
  rw [← hy]
  change (C * Z) y = 0
  rw [hCZ, zero_apply]

/-- If `Z * C = 0` and `C * Z = 0` in `X →L[ℂ] X`, then `frakSImg Z ⊆ frakSCDual C Z`. -/
theorem frakSImg_subset_frakSCDual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z C : X →L[ℂ] X} (h : Z * C = 0 ∧ C * Z = 0) :
    frakSImg Z ⊆ frakSCDual C Z :=
  frakSImg_subset_frakSCDual_of_mul_eq_zero h.2

/-- Along any good path `g` to `z` in a complex normed algebra `V`, every element in
`frakSCDual g.cInv z` has bounded dual conjugates `Ring.inverse (g.eval t) * a * g.eval t` as
`t → 0⁺`. -/
theorem GoodPath.frakSCDual_subset_frakSIdPwContDual
    {V : Type*} [NormedRing V] [NormedAlgebra ℂ V] {z : V} (g : GoodPath z) :
    frakSCDual g.cInv z ⊆ frakSIdPwContDual g.eval := by
  intro a ha
  rw [mem_frakSCDual_iff] at ha
  rw [mem_frakSIdPwContDual_iff]
  let f : ℝ → V := fun t ↦ g.cInv * a * g.e t + g.c t * a * z + t • (g.c t * a * g.e t)
  let L : V := g.cInv * a * g.e 0 + g.c 0 * a * z
  have ht_id : Filter.Tendsto (fun t : ℝ ↦ t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hf_lim : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L) := by
    simpa [f, L] using
      ((tendsto_const_nhds.mul g.tendsto_e).add
        ((g.tendsto_c.mul tendsto_const_nhds).mul tendsto_const_nhds)).add
        (ht_id.smul ((g.tendsto_c.mul tendsto_const_nhds).mul g.tendsto_e))
  have heq : (fun t : ℝ ↦ Ring.inverse (g.eval t) * a * g.eval t) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      f := by
    filter_upwards [g.inverse_eval, self_mem_nhdsWithin] with t hinv (hpos : 0 < t)
    have ht0 : t ≠ 0 := ne_of_gt hpos
    rw [hinv, AdmissiblePath.eval_apply, add_mul, add_mul, mul_add, mul_add]
    have hc0 : (t⁻¹ • g.cInv) * a * z = 0 := by
      rw [real_smul_eq_complex_smul', smul_mul_assoc, smul_mul_assoc, ha, smul_zero]
    have hce : (t⁻¹ • g.cInv) * a * (t • g.e t) = g.cInv * a * g.e t := by
      have hsa : (t⁻¹ • g.cInv) * a = t⁻¹ • (g.cInv * a) := by
        rw [real_smul_eq_complex_smul', real_smul_eq_complex_smul', smul_mul_assoc]
      rw [hsa]
      simpa [inv_inv] using smul_inv_mul_smul_cancel (inv_ne_zero ht0) (g.cInv * a) (g.e t)
    have hct : g.c t * a * (t • g.e t) = t • (g.c t * a * g.e t) := by
      rw [real_smul_eq_complex_smul', real_smul_eq_complex_smul', mul_smul_comm]
    rw [hc0, zero_add, hce, hct]
    dsimp [f]; abel
  have hconv : Filter.Tendsto (fun t : ℝ ↦ ‖Ring.inverse (g.eval t) * a * g.eval t‖)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ‖L‖) :=
    (continuous_norm.continuousAt.tendsto.comp hf_lim).congr'
      (heq.symm.mono fun t ht ↦ congrArg norm ht)
  refine ⟨‖L‖₊ + 1, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hconv 1 zero_lt_one] with t ht
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.dist_eq] at ht
  linarith [(abs_lt.mp ht).2]

/-- Along any good path `g` to `z` in a complex normed algebra `V`,
`frakSCDual g.cInv z ⊆ frakSCupDual z`. -/
theorem GoodPath.frakSCDual_subset_frakSCupDual
    {V : Type*} [NormedRing V] [NormedAlgebra ℂ V] {z : V} (g : GoodPath z) :
    frakSCDual g.cInv z ⊆ frakSCupDual z :=
  g.frakSCDual_subset_frakSIdPwContDual.trans
    (frakSIdPwContDual_subset_frakSCupDual g.tendsto_eval g.eventually_isUnit_eval)

section OperatorDualChain

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- For any bounded operator `Z : X →L[ℂ] X` admitting a good path `g`, `frakSImg Z` coincides
with `frakSCDual g.cInv Z`. -/
theorem GoodPath.frakSImg_eq_frakSCDual {Z : X →L[ℂ] X} (g : GoodPath Z) :
    frakSImg Z = frakSCDual g.cInv Z :=
  Set.Subset.antisymm
    (frakSImg_subset_frakSCDual_of_mul_eq_zero g.cInv_mul)
    (g.frakSCDual_subset_frakSCupDual.trans
      (frakSCupDual_subset_frakSImg_of_isClosed (isClosed_range_of_mem_frakCInv ⟨g, rfl⟩)))

/-- For any bounded operator `Z : X →L[ℂ] X` admitting a good path `g`, `frakSCDual g.cInv Z`
coincides with `frakSIdPwContDual g.eval`. -/
theorem GoodPath.frakSCDual_eq_frakSIdPwContDual {Z : X →L[ℂ] X} (g : GoodPath Z) :
    frakSCDual g.cInv Z = frakSIdPwContDual g.eval :=
  Set.Subset.antisymm
    g.frakSCDual_subset_frakSIdPwContDual
    ((frakSIdPwContDual_subset_frakSCupDual g.tendsto_eval g.eventually_isUnit_eval).trans
      ((frakSCupDual_subset_frakSImg_of_isClosed
        (isClosed_range_of_mem_frakCInv ⟨g, rfl⟩)).trans
        (frakSImg_subset_frakSCDual_of_mul_eq_zero g.cInv_mul)))

/-- For any bounded operator `Z : X →L[ℂ] X` admitting a good path `g`, `frakSIdPwContDual g.eval`
coincides with `frakSCupDual Z`. -/
theorem GoodPath.frakSIdPwContDual_eq_frakSCupDual {Z : X →L[ℂ] X} (g : GoodPath Z) :
    frakSIdPwContDual g.eval = frakSCupDual Z :=
  Set.Subset.antisymm
    (frakSIdPwContDual_subset_frakSCupDual g.tendsto_eval g.eventually_isUnit_eval)
    ((frakSCupDual_subset_frakSImg_of_isClosed
      (isClosed_range_of_mem_frakCInv ⟨g, rfl⟩)).trans
      ((frakSImg_subset_frakSCDual_of_mul_eq_zero g.cInv_mul).trans
        g.frakSCDual_subset_frakSIdPwContDual))

/-- For any bounded operator `Z : X →L[ℂ] X` admitting a good path `g`, `frakSImg Z` coincides
with `frakSCupDual Z`. -/
theorem GoodPath.frakSImg_eq_frakSCupDual {Z : X →L[ℂ] X} (g : GoodPath Z) :
    frakSImg Z = frakSCupDual Z :=
  g.frakSImg_eq_frakSCDual.trans
    (g.frakSCDual_eq_frakSIdPwContDual.trans g.frakSIdPwContDual_eq_frakSCupDual)

/-- Full dual classification chain along a good path `g` to `Z : X →L[ℂ] X`:
`frakSImg Z = frakSCDual g.cInv Z = frakSIdPwContDual g.eval = frakSCupDual Z`. -/
theorem GoodPath.frakSImg_eq_chain {Z : X →L[ℂ] X} (g : GoodPath Z) :
    frakSImg Z = frakSCDual g.cInv Z ∧
      frakSCDual g.cInv Z = frakSIdPwContDual g.eval ∧
      frakSIdPwContDual g.eval = frakSCupDual Z :=
  ⟨g.frakSImg_eq_frakSCDual, g.frakSCDual_eq_frakSIdPwContDual,
    g.frakSIdPwContDual_eq_frakSCupDual⟩

/-- Dual local classification: for `C ∈ frakCInv Z` on any complex normed space `X`,
`frakSImg Z = frakSCDual C Z`. -/
theorem frakSImg_eq_frakSCDual_of_mem_frakCInv {Z C : X →L[ℂ] X} (hC : C ∈ frakCInv Z) :
    frakSImg Z = frakSCDual C Z := by
  obtain ⟨g, rfl⟩ := hC
  exact g.frakSImg_eq_frakSCDual

/-- Dual local classification: for `C ∈ frakCInv Z` on any complex normed space `X`,
`frakSCDual C Z = frakSCupDual Z`. -/
theorem frakSCDual_eq_frakSCupDual_of_mem_frakCInv {Z C : X →L[ℂ] X} (hC : C ∈ frakCInv Z) :
    frakSCDual C Z = frakSCupDual Z := by
  obtain ⟨g, rfl⟩ := hC
  exact g.frakSCDual_eq_frakSIdPwContDual.trans g.frakSIdPwContDual_eq_frakSCupDual

/-- Symmetric form `frakSCupDual Z = frakSCDual C Z` for `C ∈ frakCInv Z`. -/
theorem frakSCupDual_eq_frakSCDual_of_mem_frakCInv {Z C : X →L[ℂ] X} (hC : C ∈ frakCInv Z) :
    frakSCupDual Z = frakSCDual C Z :=
  (frakSCDual_eq_frakSCupDual_of_mem_frakCInv hC).symm

/-- Dual local classification: for `C ∈ frakCInv Z` on any complex normed space `X`,
`frakSCupDual Z = frakSImg Z`. -/
theorem frakSCupDual_eq_frakSImg_of_mem_frakCInv {Z C : X →L[ℂ] X} (hC : C ∈ frakCInv Z) :
    frakSCupDual Z = frakSImg Z := by
  obtain ⟨g, rfl⟩ := hC
  exact g.frakSImg_eq_frakSCupDual.symm

/-- Combined dual local classification chain `frakSImg Z = frakSCDual C Z = frakSCupDual Z` for
`C ∈ frakCInv Z` on any complex normed/Banach space `X`. -/
theorem frakSImg_eq_frakSCDual_and_frakSCupDual_of_mem_frakCInv
    {Z C : X →L[ℂ] X} (hC : C ∈ frakCInv Z) :
    frakSImg Z = frakSCDual C Z ∧ frakSCDual C Z = frakSCupDual Z :=
  ⟨frakSImg_eq_frakSCDual_of_mem_frakCInv hC, frakSCDual_eq_frakSCupDual_of_mem_frakCInv hC⟩

/-- Whenever `frakCInv Z` is nonempty, `frakSCupDual Z = frakSImg Z`. -/
theorem frakSCupDual_eq_frakSImg_of_nonempty {Z : X →L[ℂ] X} (h : (frakCInv Z).Nonempty) :
    frakSCupDual Z = frakSImg Z := by
  obtain ⟨C, hC⟩ := h
  exact frakSCupDual_eq_frakSImg_of_mem_frakCInv hC

end OperatorDualChain

/-- Dimension formula for the image-invariant subalgebra `frakSImgSubalgebra Z` on
`EuclideanSpace ℂ (Fin n)`: if `k = dim ker Z`, then `dim frakSImg(Z) = n^2 - k * n + k^2`. -/
theorem finrank_frakSImgSubalgebra {n : ℕ}
    (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    let k := Module.finrank ℂ
      (LinearMap.ker (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))
    Module.finrank ℂ (frakSImgSubalgebra Z) = n ^ 2 - k * n + k ^ 2 := by
  intro k
  let R : Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
    LinearMap.range (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
  let P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := Rᗮ.starProjection
  have hkerP : LinearMap.ker (P : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) = R := by
    change Rᗮ.starProjection.ker = R
    rw [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal]
  have hrangeP :
      LinearMap.range (P : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) = Rᗮ :=
    Submodule.range_starProjection Rᗮ
  have hsubalg : frakSImgSubalgebra Z = frakSKerSubalgebra P := by
    ext A
    simp only [mem_frakSImgSubalgebra, mem_frakSKerSubalgebra, mem_frakSImg_iff,
      mem_frakSKer_iff, hkerP, R]
  have hrankP : Module.finrank ℂ
      (LinearMap.range (P : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))) = k := by
    rw [hrangeP]
    have h1 := Submodule.finrank_add_finrank_orthogonal R
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
    dsimp only [R, k] at h1 h2 ⊢
    omega
  rw [hsubalg, finrank_frakSKerSubalgebra P, hrankP]

end DualClassification

/-! ### Duality Between Primal and Dual Similarity Sets -/

section PrimalDualEquivalence

/-- Tautological annihilator duality `frakSC c z = frakSCDual z c`. -/
theorem frakSC_eq_frakSCDual {V : Type*} [NormedRing V] (c z : V) :
    frakSC c z = frakSCDual z c := rfl

/-- Equality of the `ℂ`-submodules `frakSCSubmodule c z` and `frakSCDualSubmodule z c`. -/
theorem frakSCSubmodule_eq_frakSCDualSubmodule
    {V : Type*} [NormedRing V] [NormedAlgebra ℂ V] (c z : V) :
    frakSCSubmodule c z = frakSCDualSubmodule z c := by
  ext a
  simp

/-- For any bounded operator `Z : X →L[ℂ] X` on a complex normed/Banach space and any polar
residue `C ∈ frakCInv Z`, the primal inf-boundedness set at `Z` coincides with the dual
inf-boundedness set at `C`: `frakSIdCup Z = frakSCupDual C`. -/
theorem frakSIdCup_eq_frakSCupDual_of_mem_frakCInv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z C : X →L[ℂ] X} (hC : C ∈ frakCInv Z) :
    frakSIdCup Z = frakSCupDual C := by
  have hZ : Z ∈ frakCInv C := mem_frakCInv_comm.mp hC
  calc
    frakSIdCup Z = frakSKer Z := frakSIdCup_eq_frakSKer_of_nonempty ⟨C, hC⟩
    _ = frakSC C Z := (frakSC_eq_frakSKer_of_mem_frakCInv hC).symm
    _ = frakSCDual Z C := frakSC_eq_frakSCDual C Z
    _ = frakSCupDual C := frakSCDual_eq_frakSCupDual_of_mem_frakCInv hZ

/-- Along any good path `g` to `Z : X →L[ℂ] X`, `frakSIdCup Z = frakSCupDual g.cInv`. -/
theorem GoodPath.frakSIdCup_eq_frakSCupDual_cInv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z : X →L[ℂ] X} (g : GoodPath Z) :
    frakSIdCup Z = frakSCupDual g.cInv :=
  frakSIdCup_eq_frakSCupDual_of_mem_frakCInv ⟨g, rfl⟩

end PrimalDualEquivalence

/-! ### Invariant-Subspace Rigidity and Kernel-Image Characterization of Duality -/

section InvariantSubspaceRigidity

section InnerProduct

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

private lemma rankOne_normalized_apply_self {x : X} (hx : x ≠ 0) (y : X) :
    InnerProductSpace.rankOne ℂ y (((‖x‖ ^ 2)⁻¹ : ℝ) • x) x = y := by
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hx_sq : (‖x‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx_norm)
  rw [InnerProductSpace.rankOne_apply, ← Complex.coe_smul, inner_smul_left,
    inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
  simp [hx_sq]

/-- On a complex inner product space `X`, if every bounded operator leaving `U` invariant also
leaves `U'` invariant and `U' ≠ ⊥`, then `U ≤ U'`. -/
theorem le_of_mapsTo_subset_of_ne_bot {U U' : Submodule ℂ X}
    (hsub : {A : X →L[ℂ] X | Set.MapsTo A U U} ⊆ {A : X →L[ℂ] X | Set.MapsTo A U' U'})
    (hU' : U' ≠ ⊥) :
    U ≤ U' := by
  obtain ⟨x, hxU', hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU'
  intro y hyU
  let T : X →L[ℂ] X := InnerProductSpace.rankOne ℂ y (((‖x‖ ^ 2)⁻¹ : ℝ) • x)
  have hTU : Set.MapsTo T U U := by
    intro w _
    rw [SetLike.mem_coe, InnerProductSpace.rankOne_apply]
    exact U.smul_mem _ hyU
  have hTU' : Set.MapsTo T U' U' := hsub hTU
  have hTx : T x = y := rankOne_normalized_apply_self hx0 y
  exact hTx ▸ hTU' hxU'

/-- Characterization of subspaces left invariant by all bounded operators on a complex inner
product space: `{A | MapsTo A U U} = Set.univ` if and only if `U = ⊥ ∨ U = ⊤`. -/
theorem mapsTo_eq_univ_iff_bot_or_top (U : Submodule ℂ X) :
    {A : X →L[ℂ] X | Set.MapsTo A U U} = Set.univ ↔ U = ⊥ ∨ U = ⊤ := by
  constructor
  · intro huniv
    by_contra hnot
    push Not at hnot
    obtain ⟨hbot, htop⟩ := hnot
    obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hex_not : ∃ y : X, y ∉ U := by
      by_contra hall
      push Not at hall
      exact htop (eq_top_iff.mpr fun y _ ↦ hall y)
    obtain ⟨y, hyU⟩ := hex_not
    let T : X →L[ℂ] X := InnerProductSpace.rankOne ℂ y (((‖x‖ ^ 2)⁻¹ : ℝ) • x)
    have hT : Set.MapsTo T U U := by
      have hmem : T ∈ ({A : X →L[ℂ] X | Set.MapsTo A U U} : Set (X →L[ℂ] X)) := by
        rw [huniv]; trivial
      exact hmem
    exact hyU (rankOne_normalized_apply_self hx0 y ▸ hT hxU)
  · rintro (rfl | rfl)
    · ext A
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro x hx
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
    · ext A
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro _ _
      trivial

/-- Exact trichotomy for subspaces of a complex inner product space having the same algebra of
invariant bounded operators: `U = U'`, or `(U = ⊥ ∧ U' = ⊤)`, or `(U = ⊤ ∧ U' = ⊥)`. -/
theorem mapsTo_eq_iff_trichotomy (U U' : Submodule ℂ X) :
    {A : X →L[ℂ] X | Set.MapsTo A U U} = {A : X →L[ℂ] X | Set.MapsTo A U' U'} ↔
      U = U' ∨ (U = ⊥ ∧ U' = ⊤) ∨ (U = ⊤ ∧ U' = ⊥) := by
  constructor
  · intro heq
    by_cases hU : U = ⊥
    · subst hU
      have huniv : {A : X →L[ℂ] X | Set.MapsTo A U' U'} = Set.univ :=
        heq.symm.trans ((mapsTo_eq_univ_iff_bot_or_top ⊥).mpr (Or.inl rfl))
      rcases (mapsTo_eq_univ_iff_bot_or_top U').mp huniv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · by_cases hU' : U' = ⊥
      · subst hU'
        have huniv : {A : X →L[ℂ] X | Set.MapsTo A U U} = Set.univ :=
          heq.trans ((mapsTo_eq_univ_iff_bot_or_top ⊥).mpr (Or.inl rfl))
        rcases (mapsTo_eq_univ_iff_bot_or_top U).mp huniv with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl (le_antisymm
          (le_of_mapsTo_subset_of_ne_bot heq.le hU')
          (le_of_mapsTo_subset_of_ne_bot heq.ge hU))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact ((mapsTo_eq_univ_iff_bot_or_top ⊥).mpr (Or.inl rfl)).trans
        ((mapsTo_eq_univ_iff_bot_or_top ⊤).mpr (Or.inr rfl)).symm
    · exact ((mapsTo_eq_univ_iff_bot_or_top ⊤).mpr (Or.inr rfl)).trans
        ((mapsTo_eq_univ_iff_bot_or_top ⊥).mpr (Or.inl rfl)).symm

/-- Two subspaces of a complex inner product space with the same invariant bounded operators are
equal provided `{U, U'} ≠ {⊥, ⊤}`. -/
theorem eq_of_mapsTo_eq_of_not_bot_top {U U' : Submodule ℂ X}
    (heq : {A : X →L[ℂ] X | Set.MapsTo A U U} = {A : X →L[ℂ] X | Set.MapsTo A U' U'})
    (hne : ¬ ((U = ⊥ ∧ U' = ⊤) ∨ (U = ⊤ ∧ U' = ⊥))) :
    U = U' := by
  rcases (mapsTo_eq_iff_trichotomy U U').mp heq with h | hbt
  · exact h
  · exact absurd hbt hne

/-- Two nonzero subspaces of a complex inner product space with the same invariant bounded
operators coincide. -/
theorem eq_of_mapsTo_eq_of_ne_bot {U U' : Submodule ℂ X}
    (heq : {A : X →L[ℂ] X | Set.MapsTo A U U} = {A : X →L[ℂ] X | Set.MapsTo A U' U'})
    (hU : U ≠ ⊥) (hU' : U' ≠ ⊥) :
    U = U' :=
  eq_of_mapsTo_eq_of_not_bot_top heq (by rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction)

end InnerProduct

/-- Unconditional polar residue range identity: on any complex normed space `X`, if
`C ∈ frakCInv Z`, then `range C = ker Z`. -/
theorem range_eq_ker_of_mem_frakCInv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z C : X →L[ℂ] X} (hC : C ∈ frakCInv Z) :
    LinearMap.range (C : X →ₗ[ℂ] X) = LinearMap.ker (Z : X →ₗ[ℂ] X) := by
  obtain ⟨g, rfl⟩ := hC
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨x, rfl⟩
    change (Z * g.cInv) x = 0
    rw [g.mul_cInv, zero_apply]
  · intro hy
    refine ⟨g.e 0 y, ?_⟩
    have hid := congrArg (fun T : X →L[ℂ] X ↦ T y) g.c_zero_mul_add_mul_e_zero
    simpa [hy] using hid

/-- Unconditional polar residue kernel identity: on any complex normed space `X`, if
`C ∈ frakCInv Z`, then `ker C = range Z`. -/
theorem ker_eq_range_of_mem_frakCInv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z C : X →L[ℂ] X} (hC : C ∈ frakCInv Z) :
    LinearMap.ker (C : X →ₗ[ℂ] X) = LinearMap.range (Z : X →ₗ[ℂ] X) :=
  (range_eq_ker_of_mem_frakCInv (mem_frakCInv_comm.mp hC)).symm

/-- Every polar residue `C ∈ frakCInv Z` on any complex normed/Banach space `X` satisfies both
`range C = ker Z` and `ker C = range Z`. -/
theorem range_eq_ker_and_ker_eq_range_of_mem_frakCInv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z C : X →L[ℂ] X} (hC : C ∈ frakCInv Z) :
    LinearMap.range (C : X →ₗ[ℂ] X) = LinearMap.ker (Z : X →ₗ[ℂ] X) ∧
      LinearMap.ker (C : X →ₗ[ℂ] X) = LinearMap.range (Z : X →ₗ[ℂ] X) :=
  ⟨range_eq_ker_of_mem_frakCInv hC, ker_eq_range_of_mem_frakCInv hC⟩

/-- Unconditional inclusion `frakCInv Z ⊆ frakCPrime Z` on any complex normed/Banach space `X`. -/
theorem frakCInv_subset_frakCPrime
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (Z : X →L[ℂ] X) :
    frakCInv Z ⊆ frakCPrime Z :=
  fun _ hC ↦ range_eq_ker_and_ker_eq_range_of_mem_frakCInv hC

/-- Sufficiency of `range C = ker Z` for `frakSIdCup Z = frakSCupDual C`: on any complex
normed/Banach space `X`, if `frakCInv Z` and `frakCInv C` are nonempty and `range C = ker Z`,
then `frakSIdCup Z = frakSCupDual C`. -/
theorem frakSIdCup_eq_frakSCupDual_of_range_eq_ker
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {Z C : X →L[ℂ] X} (hZ : (frakCInv Z).Nonempty) (hC : (frakCInv C).Nonempty)
    (hrk : LinearMap.range (C : X →ₗ[ℂ] X) = LinearMap.ker (Z : X →ₗ[ℂ] X)) :
    frakSIdCup Z = frakSCupDual C := by
  have hker_img : frakSKer Z = frakSImg C := by
    simp only [frakSKer_def, frakSImg_def, hrk]
  calc
    frakSIdCup Z = frakSKer Z := frakSIdCup_eq_frakSKer_of_nonempty hZ
    _ = frakSImg C := hker_img
    _ = frakSCupDual C := (frakSCupDual_eq_frakSImg_of_nonempty hC).symm

/-- Necessity of `range C = ker Z` for `frakSIdCup Z = frakSCupDual C` on a complex inner product
/ Hilbert space `X`: when `frakCInv Z` and `frakCInv C` are nonempty and `{ker Z, range C} ≠
{⊥, ⊤}`, equality `frakSIdCup Z = frakSCupDual C` forces `range C = ker Z`. -/
theorem range_eq_ker_of_frakSIdCup_eq_frakSCupDual
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {Z C : X →L[ℂ] X} (hZ : (frakCInv Z).Nonempty) (hC : (frakCInv C).Nonempty)
    (hne :
      ¬ ((LinearMap.ker (Z : X →ₗ[ℂ] X) = ⊤ ∧ LinearMap.range (C : X →ₗ[ℂ] X) = ⊥) ∨
        (LinearMap.ker (Z : X →ₗ[ℂ] X) = ⊥ ∧ LinearMap.range (C : X →ₗ[ℂ] X) = ⊤)))
    (hEq : frakSIdCup Z = frakSCupDual C) :
    LinearMap.range (C : X →ₗ[ℂ] X) = LinearMap.ker (Z : X →ₗ[ℂ] X) := by
  have hker_img : frakSKer Z = frakSImg C :=
    (frakSIdCup_eq_frakSKer_of_nonempty hZ).symm.trans
      (hEq.trans (frakSCupDual_eq_frakSImg_of_nonempty hC))
  exact (eq_of_mapsTo_eq_of_not_bot_top (by simpa [frakSKer_def, frakSImg_def] using hker_img)
    (by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hne (Or.inr ⟨h1, h2⟩)
      · exact hne (Or.inl ⟨h1, h2⟩))).symm

/-- Specialization of `range_eq_ker_of_frakSIdCup_eq_frakSCupDual` to non-zero singular operators
(`Z ≠ 0` and `¬ IsUnit Z`): when `frakCInv Z` and `frakCInv C` are nonempty, `frakSIdCup Z =
frakSCupDual C` implies `range C = ker Z`. -/
theorem range_eq_ker_of_frakSIdCup_eq_frakSCupDual_of_ne_zero_of_not_isUnit
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {Z C : X →L[ℂ] X} (hZ : (frakCInv Z).Nonempty) (hC : (frakCInv C).Nonempty)
    (hZ0 : Z ≠ 0) (hZ_sing : ¬ IsUnit Z) (hEq : frakSIdCup Z = frakSCupDual C) :
    LinearMap.range (C : X →ₗ[ℂ] X) = LinearMap.ker (Z : X →ₗ[ℂ] X) := by
  refine range_eq_ker_of_frakSIdCup_eq_frakSCupDual hZ hC ?_ hEq
  rintro (⟨hker_top, _⟩ | ⟨hker_bot, _⟩)
  · apply hZ0
    ext x
    have hx : x ∈ LinearMap.ker (Z : X →ₗ[ℂ] X) := hker_top.symm ▸ Submodule.mem_top
    exact hx
  · apply hZ_sing
    obtain ⟨C₀, g, rfl⟩ := hZ
    have hrange0 : LinearMap.range (g.cInv : X →ₗ[ℂ] X) = ⊥ :=
      (range_eq_ker_of_mem_frakCInv ⟨g, rfl⟩).trans hker_bot
    have hcInv0 : g.cInv = 0 := by
      ext x
      have hx : g.cInv x ∈ (⊥ : Submodule ℂ X) := hrange0 ▸ LinearMap.mem_range_self _ x
      exact (Submodule.mem_bot ℂ).mp hx
    have h1 : Z * g.c 0 = 1 := by
      simpa [hcInv0] using g.mul_c_zero_add_e_zero_mul
    have h2 : g.c 0 * Z = 1 := by
      simpa [hcInv0] using g.c_zero_mul_add_mul_e_zero
    exact ⟨⟨Z, g.c 0, h1, h2⟩, rfl⟩

end InvariantSubspaceRigidity

end

end Papers.arxiv_2410_19161
