module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.Defs
public import Papers.arxiv_2412_06552.LinearZMod2
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Skew Measure, Random Partial Fixings, and Zero-Query Bound

Formalization of Section 4.2 (plus `claim:zero_query` from Appendix A.2) of `arXiv:2412.06552`:
random partial fixings `ℛ_μ`, the `0`-biased shift reduction, pruned parity trees `T_ρ`, the rank
characterization of `q(T_ρ, x)`, the skew average cost `sq(cT, μ)` and skew complexity
`S_ε(f, μ)`, comparison with `D̄_ε` (`claim:S_leq_avgD`), and the zero-query bound
(`claim:zero_query`).

## Main definitions

* `FixingVal`, `PartialFixing`, `fixSubcube`, `maskByFixing`: partial assignments in `{0, ★}^n`
  and coordinate masking.
* `uniformSubcubeDist`, `coordDelta`, `randPartialFixing`: `𝒰_ρ` and `ℛ_μ`.
* `flipVec`, `shiftFunc`, `shiftDist`, `ParityTree.shiftInput`: `0`-biased reduction.
* `pruneWithFixing`, `pathQuerySet`: pruned tree `T_ρ` and queries along a root-to-leaf path.
* `skewAvgCostZB`, `skewAvgCost`, `skewComplexity`: `sq(cT, μ)` and `S_ε(f, μ)`.

## Main results

* `bind_randPartialFixing_uniformSubcubeDist`: sampling `ρ ~ ℛ_μ` then `x ~ 𝒰_ρ` produces `μ`.
* `queriesMade_pruneWithFixing_eq_finrank`: `q(T_ρ, x) = dim(span(mask_ρ(pathQueries(T, x))))`.
* `skewComplexity_le_avgDistComplexity`, `skewComplexity_uniformDist_eq`: `S_ε(f, μ) ≤ D̄_ε(f, μ)`,
  with equality for `μ = 𝒰` (`claim:S_leq_avgD`).
* `zero_query`: `D_{ε + S_ε(f, μ)}(f, μ) = 0` (`claim:zero_query`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

/-! ### Partial Fixings and Random Partial Fixing Distribution `ℛ_μ` -/

/-- A coordinate entry of a partial fixing: either fixed to `0` or left free (`★`). -/
inductive FixingVal : Type
  | zero
  | star
  deriving DecidableEq

instance : Fintype FixingVal where
  elems := {FixingVal.zero, FixingVal.star}
  complete v := by cases v <;> simp

/-- Partial fixing assignment `ρ ∈ {0, ★}^ι`. -/
abbrev PartialFixing (ι : Type*) := ι → FixingVal

section PartialFixingBasic

variable {ι β : Type*}

/-- Subcube `C_ρ = {x : ι → ZMod 2 | ∀ i, ρ i = .zero → x i = 0}`. -/
@[expose] def fixSubcube (ρ : PartialFixing ι) : Set (ι → ZMod 2) :=
  {x | ∀ i, ρ i = .zero → x i = 0}

theorem mem_fixSubcube {ρ : PartialFixing ι} {x : ι → ZMod 2} :
    x ∈ fixSubcube ρ ↔ ∀ i, ρ i = .zero → x i = 0 := Iff.rfl

/-- Submodule of vectors supported on `{i | ρ i = .star}`. -/
@[expose] def fixSubcubeSubmodule (ρ : PartialFixing ι) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := fixSubcube ρ
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha i hi := by simp [ha i hi]

/-- The subcube `C_ρ` viewed as an affine subspace containing `0`. -/
@[expose] def fixSubcubeAffine (ρ : PartialFixing ι) :
    AffineSubspace (ZMod 2) (ι → ZMod 2) :=
  AffineSubspace.mk' 0 (fixSubcubeSubmodule ρ)

@[simp] theorem mem_fixSubcubeAffine (ρ : PartialFixing ι) (x : ι → ZMod 2) :
    x ∈ fixSubcubeAffine ρ ↔ x ∈ fixSubcube ρ := by
  simp only [fixSubcubeAffine, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
  exact Iff.rfl

theorem fixSubcubeAffine_direction (ρ : PartialFixing ι) :
    (fixSubcubeAffine ρ).direction = fixSubcubeSubmodule ρ :=
  AffineSubspace.direction_mk' 0 (fixSubcubeSubmodule ρ)

/-- Mask a vector `a` to the unfixed coordinates `{i | ρ i = .star}`. -/
@[expose] def maskByFixing (ρ : PartialFixing ι) (a : ι → ZMod 2) : ι → ZMod 2 :=
  fun i => if ρ i = .star then a i else 0

theorem maskByFixing_apply (ρ : PartialFixing ι) (a : ι → ZMod 2) (i : ι) :
    maskByFixing ρ a i = if ρ i = .star then a i else 0 := rfl

theorem maskByFixing_star (a : ι → ZMod 2) :
    maskByFixing (fun _ : ι => FixingVal.star) a = a := by
  ext i; simp [maskByFixing]

/-- Linear map version of `maskByFixing ρ`. -/
@[expose] def maskByFixingLinear (ρ : PartialFixing ι) :
    (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun := maskByFixing ρ
  map_add' a b := by
    ext i; simp only [maskByFixing, Pi.add_apply]; split_ifs <;> simp
  map_smul' c a := by
    ext i; simp only [maskByFixing, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem maskByFixingLinear_apply (ρ : PartialFixing ι) (a : ι → ZMod 2) :
    maskByFixingLinear ρ a = maskByFixing ρ a := rfl

/-- Marginal `δ_i = min(1, 2 · Pr_{x ~ μ}[x_i = 1]) ∈ [0, 1]`. For `0`-biased `μ`,
`δ_i = 2 · Pr_{x ~ μ}[x_i = 1]`. -/
noncomputable def coordDelta (μ : PMF (ι → ZMod 2)) (i : ι) : ℝ :=
  min 1 (2 * (μ.map (fun x => x i) 1).toReal)

theorem coordDelta_nonneg (μ : PMF (ι → ZMod 2)) (i : ι) : 0 ≤ coordDelta μ i := by
  simp only [coordDelta, le_min_iff]
  exact ⟨by norm_num, mul_nonneg (by norm_num) ENNReal.toReal_nonneg⟩

theorem coordDelta_le_one (μ : PMF (ι → ZMod 2)) (i : ι) : coordDelta μ i ≤ 1 :=
  min_le_left _ _

theorem coordDelta_eq_of_isZeroBiased {μ : PMF (ι → ZMod 2)} (hzb : IsZeroBiased μ) (i : ι) :
    coordDelta μ i = 2 * (μ.map (fun x => x i) 1).toReal := by
  have hsum : (μ.map (fun x => x i) 0).toReal + (μ.map (fun x => x i) 1).toReal = 1 := by
    have h := PMF.sum_toReal (μ.map fun x => x i)
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h
    exact h
  have h0 := hzb i
  simp only [coordDelta]
  exact min_eq_right (by linarith)

/-- Flip vector `s` making `shiftDist s μ` `0`-biased: `s_i = 1` iff `Pr_{x ~ μ}[x_i = 1] > 1/2`. -/
noncomputable def flipVec (μ : PMF (ι → ZMod 2)) : ι → ZMod 2 :=
  fun i => if (1 / 2 : ℝ) < (μ.map (fun x => x i) 1).toReal then 1 else 0

/-- Shift a function by `s`: `(shiftFunc s f)(x) = f(x + s)`. -/
@[expose] def shiftFunc (s : ι → ZMod 2) (f : (ι → ZMod 2) → β) : (ι → ZMod 2) → β :=
  fun x => f (x + s)

theorem shiftFunc_apply (s : ι → ZMod 2) (f : (ι → ZMod 2) → β) (x : ι → ZMod 2) :
    shiftFunc s f x = f (x + s) := rfl

/-- Shift a distribution by `s`: `(shiftDist s μ) = μ.map (· + s)`. -/
noncomputable def shiftDist (s : ι → ZMod 2) (μ : PMF (ι → ZMod 2)) : PMF (ι → ZMod 2) :=
  μ.map (· + s)

theorem shiftDist_apply (s : ι → ZMod 2) (μ : PMF (ι → ZMod 2)) (x : ι → ZMod 2) :
    shiftDist s μ x = μ (x + s) := by
  rw [shiftDist, PMF.map_apply, tsum_eq_single (x + s)]
  · simp [zmod2_add_add_self]
  · intro y hy
    have hne : x ≠ y + s := fun h => hy (by rw [h, zmod2_add_add_self])
    simp [hne]

theorem shiftDist_zero (μ : PMF (ι → ZMod 2)) : shiftDist 0 μ = μ := by
  ext x; simp [shiftDist_apply]

theorem shiftDist_shiftDist (s : ι → ZMod 2) (μ : PMF (ι → ZMod 2)) :
    shiftDist s (shiftDist s μ) = μ := by
  ext x; simp [shiftDist_apply, zmod2_add_add_self]

theorem shiftDist_map_coord (s : ι → ZMod 2) (μ : PMF (ι → ZMod 2)) (i : ι) (b : ZMod 2) :
    (shiftDist s μ).map (fun x => x i) b = μ.map (fun x => x i) (b + s i) := by
  rw [PMF.map_apply, PMF.map_apply]
  refine (Eq.trans ?_ ((Equiv.addRight s).tsum_eq
    (fun y => @ite _ (b + s i = y i) (Classical.propDecidable _) (μ y) 0)))
  congr 1
  ext x
  rw [shiftDist_apply]
  change (@ite _ (b = x i) (Classical.propDecidable _) (μ (x + s)) 0) =
    @ite _ (b + s i = (x + s) i) (Classical.propDecidable _) (μ (x + s)) 0
  by_cases h : b = x i
  · simp [h]
  · simp [h]

theorem isZeroBiased_shiftDist_flipVec (μ : PMF (ι → ZMod 2)) :
    IsZeroBiased (shiftDist (flipVec μ) μ) := by
  intro i
  rw [shiftDist_map_coord]
  have hsum : (μ.map (fun x => x i) 0).toReal + (μ.map (fun x => x i) 1).toReal = 1 := by
    have h := PMF.sum_toReal (μ.map fun x => x i)
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h
    exact h
  simp only [flipVec]
  split_ifs with hlt
  · rw [zero_add]; linarith
  · rw [add_zero]; linarith

theorem flipVec_eq_zero_of_isZeroBiased {μ : PMF (ι → ZMod 2)} (hzb : IsZeroBiased μ) :
    flipVec μ = 0 := by
  ext i
  have hsum : (μ.map (fun x => x i) 0).toReal + (μ.map (fun x => x i) 1).toReal = 1 := by
    have h := PMF.sum_toReal (μ.map fun x => x i)
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h
    exact h
  have h0 := hzb i
  have hnot : ¬((1 / 2 : ℝ) < (μ.map (fun x => x i) 1).toReal) := by linarith
  simp only [flipVec, hnot, ↓reduceIte]
  rfl

end PartialFixingBasic

section PartialFixingSection

variable {ι β : Type*} [Fintype ι]

theorem dotProduct_maskByFixing_of_mem {ρ : PartialFixing ι} {x : ι → ZMod 2}
    (hx : x ∈ fixSubcube ρ) (a : ι → ZMod 2) :
    dotProduct (maskByFixing ρ a) x = dotProduct a x := by
  simp only [dotProduct, maskByFixing]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hρ : ρ i
  · simp [hx i hρ]
  · simp

/-- Uniform distribution `𝒰_ρ` on the subcube `C_ρ`. -/
noncomputable def uniformSubcubeDist (ρ : PartialFixing ι) : PMF (ι → ZMod 2) :=
  PMF.pi fun i =>
    if ρ i = .star then PMF.uniformOfFintype (ZMod 2) else PMF.pure 0

theorem uniformSubcubeDist_apply (ρ : PartialFixing ι) (x : ι → ZMod 2) :
    uniformSubcubeDist ρ x =
      ∏ i : ι, (if ρ i = .star then (2 : ℝ≥0∞)⁻¹ else if x i = 0 then 1 else 0) := by
  rw [uniformSubcubeDist, PMF.pi_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hρ : ρ i = .star
  · simp [hρ, PMF.uniformOfFintype_apply, ZMod.card]
  · simp only [hρ, ↓reduceIte, PMF.pure_apply]
    split_ifs <;> rfl

theorem uniformSubcubeDist_eq_zero_of_not_mem {ρ : PartialFixing ι} {x : ι → ZMod 2}
    (hx : x ∉ fixSubcube ρ) : uniformSubcubeDist ρ x = 0 := by
  simp only [fixSubcube, Set.mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨i, hρi, hxi⟩ := hx
  rw [uniformSubcubeDist_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [hρi, hxi]

theorem uniformSubcubeDist_of_mem {ρ : PartialFixing ι} {x : ι → ZMod 2}
    (hx : x ∈ fixSubcube ρ) :
    uniformSubcubeDist ρ x =
      ((2 : ℝ≥0∞) ^ (Finset.univ.filter fun i : ι => ρ i = .star).card)⁻¹ := by
  rw [uniformSubcubeDist_apply, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : ι => ρ i = .star)]
  have h1 :
      (∏ i ∈ Finset.univ.filter (fun i : ι => ρ i = .star),
        if ρ i = .star then (2 : ℝ≥0∞)⁻¹ else if x i = 0 then 1 else 0) =
      ((2 : ℝ≥0∞) ^ (Finset.univ.filter fun i : ι => ρ i = .star).card)⁻¹ := by
    calc
      (∏ i ∈ Finset.univ.filter (fun i : ι => ρ i = .star),
          if ρ i = .star then (2 : ℝ≥0∞)⁻¹ else if x i = 0 then 1 else 0)
        = ∏ _i ∈ Finset.univ.filter (fun i : ι => ρ i = .star), (2 : ℝ≥0∞)⁻¹ :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      _ = ((2 : ℝ≥0∞)⁻¹) ^ (Finset.univ.filter fun i : ι => ρ i = .star).card :=
          Finset.prod_const _
      _ = ((2 : ℝ≥0∞) ^ (Finset.univ.filter fun i : ι => ρ i = .star).card)⁻¹ :=
          (ENNReal.inv_pow).symm
  have h2 :
      (∏ i ∈ Finset.univ.filter (fun i : ι => ¬ρ i = .star),
        if ρ i = .star then (2 : ℝ≥0∞)⁻¹ else if x i = 0 then 1 else 0) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hnot : ρ i ≠ .star := (Finset.mem_filter.mp hi).2
    have hzero : ρ i = .zero := by cases h : ρ i <;> simp_all
    simp [hnot, hx i hzero]
  rw [h1, h2, mul_one]

theorem uniformSubcubeDist_star :
    uniformSubcubeDist (fun _ : ι => FixingVal.star) = uniformDist ι := by
  ext x
  rw [uniformSubcubeDist_of_mem (fun _ h => by simp at h), uniformDist_apply]
  simp

/-- Random partial fixing distribution `ℛ_μ` over `{0, ★}^ι`: independently sets `ρ_i = ★` with
probability `δ_i` and `ρ_i = 0` with probability `1 - δ_i`. -/
noncomputable def randPartialFixing (μ : PMF (ι → ZMod 2)) : PMF (PartialFixing ι) :=
  PMF.pi fun i =>
    (bernoulliZMod2 (⟨coordDelta μ i, coordDelta_nonneg μ i⟩ : ℝ≥0) (by
      exact_mod_cast coordDelta_le_one μ i)).map fun b =>
        if b = 1 then FixingVal.star else FixingVal.zero

theorem randPartialFixing_apply_toReal (μ : PMF (ι → ZMod 2)) (ρ : PartialFixing ι) :
    (randPartialFixing μ ρ).toReal =
      ∏ i : ι, if ρ i = .star then coordDelta μ i else 1 - coordDelta μ i := by
  rw [randPartialFixing, PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PMF.map_apply, tsum_fintype,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte]
  cases hρ : ρ i
  · simp only [show FixingVal.zero ≠ FixingVal.star by decide, ↓reduceIte, add_zero]
    exact bernoulliZMod2_zero_toReal (⟨coordDelta μ i, coordDelta_nonneg μ i⟩ : ℝ≥0) _
  · simp only [show FixingVal.star ≠ FixingVal.zero by decide, ↓reduceIte, zero_add]
    exact bernoulliZMod2_one_toReal (⟨coordDelta μ i, coordDelta_nonneg μ i⟩ : ℝ≥0) _

theorem randPartialFixing_uniformDist :
    randPartialFixing (uniformDist ι) = PMF.pure (fun _ => FixingVal.star) := by
  classical
  have hδ : ∀ i : ι, coordDelta (uniformDist ι) i = 1 := by
    intro i
    have hm : ((uniformDist ι).map (fun x => x i) 1).toReal = 1 / 2 := by
      have hcard : (Finset.univ.filter fun x : ι → ZMod 2 => x i = 1).card * 2 =
          2 ^ Fintype.card ι := by
        let flip : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
          Equiv.addRight (Pi.single i (1 : ZMod 2))
        have hbij : (Finset.univ.filter fun x : ι → ZMod 2 => x i = 1).card =
            (Finset.univ.filter fun x : ι → ZMod 2 => x i = 0).card := by
          refine Finset.card_bij (fun x _ => flip x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            simp [flip, hx, h11]
          · intro a _ b _ hab
            exact flip.injective hab
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨flip y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp [flip, hy]
            · ext j
              have h11 : (1 : ZMod 2) + 1 = 0 := by decide
              by_cases hji : j = i
              · subst hji; rcases zmod2_eq_zero_or_one (y j) with h | h <;> simp [flip, h, h11]
              · simp [flip, Pi.single_eq_of_ne hji]
        have hpart : (Finset.univ.filter fun x : ι → ZMod 2 => x i = 1).card +
            (Finset.univ.filter fun x : ι → ZMod 2 => x i = 0).card = 2 ^ Fintype.card ι := by
          have hdisj : Disjoint
              (Finset.univ.filter fun x : ι → ZMod 2 => x i = 1)
              (Finset.univ.filter fun x : ι → ZMod 2 => x i = 0) := by
            rw [Finset.disjoint_left]
            intro x h1 h0
            have e1 := (Finset.mem_filter.mp h1).2
            have e0 := (Finset.mem_filter.mp h0).2
            rw [e1] at e0
            exact (by decide : (1 : ZMod 2) ≠ 0) e0
          have hunion : (Finset.univ.filter fun x : ι → ZMod 2 => x i = 1) ∪
              (Finset.univ.filter fun x : ι → ZMod 2 => x i = 0) = Finset.univ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact (zmod2_eq_zero_or_one (x i)).symm
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
          simp [ZMod.card]
        omega
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
      have hsum' :
          (∑ x : ι → ZMod 2, (if (1 : ZMod 2) = x i then uniformDist ι x else 0).toReal) =
            ∑ x ∈ Finset.univ.filter (fun x : ι → ZMod 2 => x i = 1),
              (2 : ℝ)⁻¹ ^ Fintype.card ι := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : x i = 1
        · simp [h, uniformDist_apply_toReal]
        · simp [h, Ne.symm h]
      have hsum_val :
          (∑ x : ι → ZMod 2, (if (1 : ZMod 2) = x i then uniformDist ι x else 0).toReal) =
            1 / 2 := by
        rw [hsum', Finset.sum_const, nsmul_eq_mul]
        have hcardR : ((Finset.univ.filter fun x : ι → ZMod 2 => x i = 1).card : ℝ) * 2 =
            (2 : ℝ) ^ Fintype.card ι := by exact_mod_cast hcard
        have hpow : (2 : ℝ) ^ Fintype.card ι * (2 : ℝ)⁻¹ ^ Fintype.card ι = 1 := by
          rw [← mul_pow]; norm_num
        calc
          ((Finset.univ.filter fun x : ι → ZMod 2 => x i = 1).card : ℝ) *
              (2 : ℝ)⁻¹ ^ Fintype.card ι
            = (((Finset.univ.filter fun x : ι → ZMod 2 => x i = 1).card : ℝ) * 2) *
                (2 : ℝ)⁻¹ ^ Fintype.card ι / 2 := by ring
          _ = (2 : ℝ) ^ Fintype.card ι * (2 : ℝ)⁻¹ ^ Fintype.card ι / 2 := by rw [hcardR]
          _ = 1 / 2 := by rw [hpow]
      convert hsum_val
    simp only [coordDelta, hm]
    norm_num
  ext ρ
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [randPartialFixing_apply_toReal, PMF.pure_apply]
  by_cases hρ : ρ = fun _ => FixingVal.star
  · subst hρ
    simp [hδ]
  · simp only [hρ, ↓reduceIte, ENNReal.toReal_zero]
    have hex : ∃ i, ρ i ≠ FixingVal.star := by
      by_contra! hall
      exact hρ (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀, hδ]

/-- Marginal coordinate of a product distribution `PMF.pi p` equals `p i`. -/
theorem map_eval_pi (p : ι → PMF (ZMod 2)) (i : ι) :
    (PMF.pi p).map (fun x => x i) = p i := by
  classical
  ext b
  rw [PMF.map_apply, tsum_fintype]
  have hsplit :
      (∑ x : ι → ZMod 2, if b = x i then PMF.pi p x else 0) =
        p i b * ∑ x : {j : ι // j ≠ i} → ZMod 2, ∏ j : {j : ι // j ≠ i}, p j.1 (x j) := by
    rw [Finset.mul_sum]
    let e : {x : ι → ZMod 2 // x i = b} ≃ ({j : ι // j ≠ i} → ZMod 2) :=
      { toFun := fun x j => x.1 j.1
        invFun := fun y => ⟨fun j => if h : j = i then b else y ⟨j, h⟩, by simp⟩
        left_inv := fun x => by
          apply Subtype.ext; ext j
          by_cases h : j = i
          · subst h; simp [x.2]
          · simp [h]
        right_inv := fun y => by ext ⟨j, hj⟩; simp [hj] }
    have hfilt :
        (∑ x : ι → ZMod 2, if b = x i then PMF.pi p x else 0) =
          ∑ x : {x : ι → ZMod 2 // x i = b}, PMF.pi p x.1 := by
      rw [← Finset.sum_filter,
        ← Finset.sum_subtype (Finset.univ.filter fun x : ι → ZMod 2 => x i = b)]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp [eq_comm]
      · intro x; simp
    rw [hfilt]
    refine Fintype.sum_equiv e _ _ fun x => ?_
    rw [PMF.pi_apply]
    have hmul := Finset.mul_prod_erase Finset.univ (fun j : ι => p j (x.1 j)) (Finset.mem_univ i)
    rw [← hmul, x.2]
    congr 1
    refine Finset.prod_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : ι // j ≠ i}))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congr_arg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ => rfl)
  have h1 : (∑ x : {j : ι // j ≠ i} → ZMod 2, ∏ j : {j : ι // j ≠ i}, p j.1 (x j)) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← (p j.1).tsum_coe]
    exact (tsum_fintype _).symm
  convert (by rw [hsplit, h1, mul_one] :
    (∑ x : ι → ZMod 2, if b = x i then PMF.pi p x else 0) = p i b)

/-- **Two-step sampling equivalence**: For any `0`-biased product distribution `μ`, sampling
`ρ ~ ℛ_μ` and then `x ~ 𝒰_ρ` reproduces `μ`. -/
theorem bind_randPartialFixing_uniformSubcubeDist {μ : PMF (ι → ZMod 2)}
    (hprod : IsProductDist μ) (hzb : IsZeroBiased μ) :
    (randPartialFixing μ).bind uniformSubcubeDist = μ := by
  classical
  obtain ⟨p, rfl⟩ := hprod
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
    PMF.pi_apply, ENNReal.toReal_prod]
  have hterm : ∀ ρ : PartialFixing ι,
      (randPartialFixing (PMF.pi p) ρ * uniformSubcubeDist ρ x).toReal =
        ∏ i : ι,
          ((if ρ i = .star then coordDelta (PMF.pi p) i else 1 - coordDelta (PMF.pi p) i) *
            if ρ i = .star then (2 : ℝ)⁻¹ else if x i = 0 then 1 else 0) := by
    intro ρ
    rw [ENNReal.toReal_mul, randPartialFixing_apply_toReal, uniformSubcubeDist_apply,
      ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun (i : ι) (v : FixingVal) =>
      (if v = .star then coordDelta (PMF.pi p) i else 1 - coordDelta (PMF.pi p) i) *
        if v = .star then (2 : ℝ)⁻¹ else if x i = 0 then 1 else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show (Finset.univ : Finset FixingVal) = {FixingVal.zero, FixingVal.star} by rfl,
    Finset.sum_pair (by decide : FixingVal.zero ≠ FixingVal.star)]
  have hδ := coordDelta_eq_of_isZeroBiased hzb i
  rw [map_eval_pi] at hδ
  have hp_sum : (p i 0).toReal + (p i 1).toReal = 1 := by
    have h := PMF.sum_toReal (p i)
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h
    exact h
  simp only [show FixingVal.zero ≠ FixingVal.star by decide, ↓reduceIte, hδ]
  rcases zmod2_eq_zero_or_one (x i) with h0 | h1
  · rw [h0]; simp only [↓reduceIte]; linarith
  · rw [h1]; simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]; linarith

/-- Expectation over `μ` splits as expectation over `ρ ~ ℛ_μ` of expectation over `x ~ 𝒰_ρ`. -/
theorem sum_mu_eq_sum_randPartialFixing [DecidableEq ι] {μ : PMF (ι → ZMod 2)}
    (hprod : IsProductDist μ) (hzb : IsZeroBiased μ) (g : (ι → ZMod 2) → ℝ) :
    ∑ x : ι → ZMod 2, (μ x).toReal * g x =
      ∑ ρ : PartialFixing ι, (randPartialFixing μ ρ).toReal *
        ∑ x : ι → ZMod 2, (uniformSubcubeDist ρ x).toReal * g x := by
  classical
  have hbind := bind_randPartialFixing_uniformSubcubeDist hprod hzb
  conv_lhs => rw [← hbind]
  have hpt : ∀ x : ι → ZMod 2, (((randPartialFixing μ).bind uniformSubcubeDist) x).toReal =
      ∑ ρ : PartialFixing ι, (randPartialFixing μ ρ).toReal * (uniformSubcubeDist ρ x).toReal := by
    intro x
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun ρ _ => ENNReal.toReal_mul
  simp_rw [hpt, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

private theorem prodPowDist_map_coord (k : ℕ) (μ : PMF (ι → ZMod 2)) (i : Fin k) (j : ι) :
    (prodPowDist k μ).map (fun x => x (i, j)) = μ.map (fun y => y j) := by
  classical
  ext b
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  have heq :
      (∑ x : Fin k × ι → ZMod 2, if b = x (i, j) then prodPowDist k μ x else 0) =
        ∑ xs : Fin k → (ι → ZMod 2),
          ∏ m : Fin k, (if m = i then (if b = xs m j then μ (xs m) else 0) else μ (xs m)) := by
    refine Fintype.sum_equiv (Equiv.curry (Fin k) ι (ZMod 2)) _ _ fun x => ?_
    rw [prodPowDist_apply]
    by_cases hbx : b = x (i, j)
    · simp only [hbx, ↓reduceIte]
      refine Finset.prod_congr rfl fun m _ => ?_
      by_cases hmi : m = i
      · subst hmi; simp [Equiv.curry]; rfl
      · simp [hmi]; rfl
    · simp only [hbx, ↓reduceIte]; symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      change (if i = i then (if b = x (i, j) then μ (fun j' => x (i, j')) else 0) else _) = 0
      simp [hbx]
  convert (by
    rw [heq, ← Fintype.prod_sum
      (fun (m : Fin k) (v : ι → ZMod 2) =>
        if m = i then (if b = v j then μ v else 0) else μ v)]
    rw [Finset.prod_eq_single i]
    · simp
    · intro m _ hmi
      simp only [hmi, ↓reduceIte]; rw [← μ.tsum_coe]; exact (tsum_fintype _).symm
    · intro hi; exact (hi (Finset.mem_univ i)).elim :
    (∑ x : Fin k × ι → ZMod 2, if b = x (i, j) then prodPowDist k μ x else 0) =
      ∑ v : ι → ZMod 2, if b = v j then μ v else 0)

/-- Factoring `randPartialFixing (prodPowDist k μ)` across the `k` copies. -/
theorem randPartialFixing_prodPowDist (k : ℕ) (μ : PMF (ι → ZMod 2))
    (ρ : PartialFixing (Fin k × ι)) :
    randPartialFixing (prodPowDist k μ) ρ =
      ∏ i : Fin k, randPartialFixing μ (fun j => ρ (i, j)) := by
  classical
  have hδ : ∀ (i : Fin k) (j : ι),
      coordDelta (prodPowDist k μ) (i, j) = coordDelta μ j := fun i j => by
    simp only [coordDelta, prodPowDist_map_coord]
  rw [randPartialFixing, PMF.pi_apply, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [randPartialFixing, PMF.pi_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [hδ i j]

theorem uniformSubcubeDist_prodPow (k : ℕ) (ρ : PartialFixing (Fin k × ι))
    (x : Fin k × ι → ZMod 2) :
    uniformSubcubeDist ρ x =
      ∏ i : Fin k, uniformSubcubeDist (fun j => ρ (i, j)) (fun j => x (i, j)) := by
  rw [uniformSubcubeDist_apply, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [uniformSubcubeDist_apply]

/-! ### `0`-Biased Shift Reduction (Section 4.2.1) -/

/-- Shift the input of a deterministic parity decision tree by `s` (swapping children whenever
`a ⬝ᵥ s = 1`). -/
@[expose] def ParityTree.shiftInput (s : ι → ZMod 2) : ParityTree ι β → ParityTree ι β
  | .leaf b => .leaf b
  | .node a t₀ t₁ =>
    if dotProduct a s = 0 then .node a (t₀.shiftInput s) (t₁.shiftInput s)
    else .node a (t₁.shiftInput s) (t₀.shiftInput s)

theorem ParityTree.eval_shiftInput (s : ι → ZMod 2) (T : ParityTree ι β) (x : ι → ZMod 2) :
    (T.shiftInput s).eval x = T.eval (x + s) := by
  induction T with
  | leaf b => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [shiftInput, eval_node, dotProduct_add]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one (dotProduct a s) with hs | hs <;>
      rcases zmod2_eq_zero_or_one (dotProduct a x) with hx | hx <;>
      simp_all

theorem ParityTree.queriesMade_shiftInput (s : ι → ZMod 2) (T : ParityTree ι β)
    (x : ι → ZMod 2) : (T.shiftInput s).queriesMade x = T.queriesMade (x + s) := by
  induction T with
  | leaf b => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [shiftInput, queriesMade_node, dotProduct_add]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one (dotProduct a s) with hs | hs <;>
      rcases zmod2_eq_zero_or_one (dotProduct a x) with hx | hx <;>
      simp_all

theorem ParityTree.depth_shiftInput (s : ι → ZMod 2) (T : ParityTree ι β) :
    (T.shiftInput s).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [shiftInput]
    split_ifs <;> simp [ih₀, ih₁, max_comm]

theorem ParityTree.shiftInput_zero (T : ParityTree ι β) : T.shiftInput 0 = T := by
  induction T with
  | leaf _ => rfl
  | node a t₀ t₁ ih₀ ih₁ => simp [shiftInput, ih₀, ih₁]

theorem ParityTree.shiftInput_shiftInput (s : ι → ZMod 2) (T : ParityTree ι β) :
    (T.shiftInput s).shiftInput s = T := by
  induction T with
  | leaf _ => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [shiftInput]
    split_ifs <;> simp_all [shiftInput]

theorem isProductDist_shiftDist (s : ι → ZMod 2) {μ : PMF (ι → ZMod 2)}
    (hμ : IsProductDist μ) : IsProductDist (shiftDist s μ) := by
  obtain ⟨p, rfl⟩ := hμ
  refine ⟨fun i => (p i).map (· + s i), ?_⟩
  ext x
  rw [shiftDist_apply, PMF.pi_apply, PMF.pi_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PMF.map_apply, tsum_eq_single (x i + s i)]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hadd : x i + s i + s i = x i := by
      rcases zmod2_eq_zero_or_one (x i) with h | h <;>
        rcases zmod2_eq_zero_or_one (s i) with hs | hs <;> simp [h, hs, h11]
    simp [hadd]
  · intro b hb
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hne : x i ≠ b + s i := by
      intro h; apply hb
      rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
        rcases zmod2_eq_zero_or_one (s i) with hs | hs <;>
        rcases zmod2_eq_zero_or_one b with hb' | hb' <;> simp_all
    simp [hne]

theorem flipVec_prodPowDist (k : ℕ) (μ : PMF (ι → ZMod 2)) :
    flipVec (prodPowDist k μ) = fun p => flipVec μ p.2 := by
  ext ⟨i, j⟩
  simp [flipVec, prodPowDist_map_coord]

theorem isLambdaBounded_shiftDist_iff (s : ι → ZMod 2) (lam : ℝ) (μ : PMF (ι → ZMod 2)) :
    IsLambdaBounded lam (shiftDist s μ) ↔ IsLambdaBounded lam μ := by
  have h1 : ∀ i : ι,
      (μ.map (fun x => x i) 0).toReal + (μ.map (fun x => x i) 1).toReal = 1 := fun i => by
    have h := PMF.sum_toReal (μ.map fun x => x i)
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h
    exact h
  have hprod_iff : IsProductDist (shiftDist s μ) ↔ IsProductDist μ :=
    ⟨fun h => shiftDist_shiftDist s μ ▸ isProductDist_shiftDist s h, isProductDist_shiftDist s⟩
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [isLambdaBounded_iff, hprod_iff, shiftDist_map_coord]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine forall_congr' fun i => ?_
  have hi := h1 i
  rcases zmod2_eq_zero_or_one (s i) with hs | hs
  · rw [hs, add_zero]
  · rw [hs, h11]
    constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith

theorem ParityTree.errProb_shiftInput (s : ι → ZMod 2) (T : ParityTree ι β)
    (μ : PMF (ι → ZMod 2)) (f : (ι → ZMod 2) → β) :
    (T.shiftInput s).errProb (shiftDist s μ) (shiftFunc s f) = T.errProb μ f := by
  classical
  rw [errProb_eq_sum, errProb_eq_sum]
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => ?_
  rw [shiftDist_apply, eval_shiftInput, shiftFunc]
  rfl

theorem ParityTree.avgQueries_shiftInput (s : ι → ZMod 2) (T : ParityTree ι β)
    (μ : PMF (ι → ZMod 2)) :
    (T.shiftInput s).avgQueries (shiftDist s μ) = T.avgQueries μ := by
  classical
  rw [avgQueries_eq_sum, avgQueries_eq_sum]
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => ?_
  rw [shiftDist_apply, queriesMade_shiftInput]
  rfl

theorem RandParityTree.errProb_shiftInput (s : ι → ZMod 2) (cT : RandParityTree ι β)
    (μ : PMF (ι → ZMod 2)) (f : (ι → ZMod 2) → β) :
    (cT.mapTree (ParityTree.shiftInput s)).errProb (shiftDist s μ) (shiftFunc s f) =
      cT.errProb μ f := by
  rw [errProb_mapTree, errProb_eq]
  refine Finset.sum_congr rfl fun T _ => by rw [ParityTree.errProb_shiftInput]

theorem RandParityTree.avgQueries_shiftInput (s : ι → ZMod 2) (cT : RandParityTree ι β)
    (μ : PMF (ι → ZMod 2)) :
    (cT.mapTree (ParityTree.shiftInput s)).avgQueries (shiftDist s μ) = cT.avgQueries μ := by
  rw [avgQueries_mapTree, avgQueries_eq]
  refine Finset.sum_congr rfl fun T _ => by rw [ParityTree.avgQueries_shiftInput]

theorem avgDistComplexity_shift (s : ι → ZMod 2) (ε : ℝ) (f : (ι → ZMod 2) → β)
    (μ : PMF (ι → ZMod 2)) :
    avgDistComplexity ε (shiftFunc s f) (shiftDist s μ) = avgDistComplexity ε f μ := by
  have hset :
      {c : ℝ | ∃ cT : RandParityTree ι β,
        cT.errProb (shiftDist s μ) (shiftFunc s f) ≤ ε ∧ cT.avgQueries (shiftDist s μ) = c} =
      {c : ℝ | ∃ cT : RandParityTree ι β, cT.errProb μ f ≤ ε ∧ cT.avgQueries μ = c} := by
    ext c
    constructor
    · rintro ⟨cT, herr, hq⟩
      refine ⟨cT.mapTree (ParityTree.shiftInput s), ?_, ?_⟩
      · have h := RandParityTree.errProb_shiftInput s cT (shiftDist s μ) (shiftFunc s f)
        have hsf : shiftFunc s (shiftFunc s f) = f := by
          ext x; simp [shiftFunc, zmod2_add_add_self]
        rw [shiftDist_shiftDist, hsf] at h
        rw [h]; exact herr
      · have h := RandParityTree.avgQueries_shiftInput s cT (shiftDist s μ)
        rw [shiftDist_shiftDist] at h
        rw [h]; exact hq
    · rintro ⟨cT, herr, hq⟩
      refine ⟨cT.mapTree (ParityTree.shiftInput s), ?_, ?_⟩
      · rw [RandParityTree.errProb_shiftInput]; exact herr
      · rw [RandParityTree.avgQueries_shiftInput]; exact hq
  rw [avgDistComplexity_eq, avgDistComplexity_eq, hset]

theorem distComplexity_shift (s : ι → ZMod 2) (ε : ℝ) (f : (ι → ZMod 2) → β)
    (μ : PMF (ι → ZMod 2)) :
    distComplexity ε (shiftFunc s f) (shiftDist s μ) = distComplexity ε f μ := by
  have hset :
      {d : ℕ | ∃ T : ParityTree ι β,
        T.errProb (shiftDist s μ) (shiftFunc s f) ≤ ε ∧ T.depth ≤ d} =
      {d : ℕ | ∃ T : ParityTree ι β, T.errProb μ f ≤ ε ∧ T.depth ≤ d} := by
    ext d
    constructor
    · rintro ⟨T, herr, hd⟩
      refine ⟨T.shiftInput s, ?_, by rw [ParityTree.depth_shiftInput]; exact hd⟩
      have h := ParityTree.errProb_shiftInput s T (shiftDist s μ) (shiftFunc s f)
      have hsf : shiftFunc s (shiftFunc s f) = f := by ext x; simp [shiftFunc, zmod2_add_add_self]
      rw [shiftDist_shiftDist, hsf] at h
      rw [h]; exact herr
    · rintro ⟨T, herr, hd⟩
      refine ⟨T.shiftInput s, ?_, by rw [ParityTree.depth_shiftInput]; exact hd⟩
      rw [ParityTree.errProb_shiftInput]; exact herr
  rw [distComplexity_eq, distComplexity_eq, hset]

/-! ### Pruned Parity Decision Trees `T_ρ` and Rank Characterization -/

/-- The set of query vectors queried by `T` along the root-to-leaf path on input `x`. -/
@[expose] def pathQuerySet : ParityTree ι β → (ι → ZMod 2) → Set (ι → ZMod 2)
  | .leaf _, _ => ∅
  | .node a t₀ t₁, x =>
    insert a (if dotProduct a x = 0 then pathQuerySet t₀ x else pathQuerySet t₁ x)

@[simp] theorem pathQuerySet_leaf (b : β) (x : ι → ZMod 2) :
    pathQuerySet (ParityTree.leaf b) x = ∅ := rfl

@[simp] theorem pathQuerySet_node (a : ι → ZMod 2) (t₀ t₁ : ParityTree ι β) (x : ι → ZMod 2) :
    pathQuerySet (ParityTree.node a t₀ t₁) x =
      insert a (if dotProduct a x = 0 then pathQuerySet t₀ x else pathQuerySet t₁ x) := rfl

/-- Auxiliary pruning of `T` relative to a partial fixing `ρ` and current consistent affine
subspace `S ≤ fixSubcubeAffine ρ`: fixes variables in `S(ρ, 0)` and drops queries whose masked
vector is constant on `S` (equivalently, linearly redundant given previous masked queries). -/
noncomputable def pruneWithFixingAux (ρ : PartialFixing ι) :
    AffineSubspace (ZMod 2) (ι → ZMod 2) → ParityTree ι β → ParityTree ι β
  | _, .leaf b => .leaf b
  | S, .node a t₀ t₁ =>
    let _ := Classical.propDecidable
    let a' := maskByFixing ρ a
    let S₀ := S ⊓ ParityTree.parityHyperplane a' 0
    let S₁ := S ⊓ ParityTree.parityHyperplane a' 1
    if ¬(S₀ : Set (ι → ZMod 2)).Nonempty then pruneWithFixingAux ρ S t₁
    else if ¬(S₁ : Set (ι → ZMod 2)).Nonempty then pruneWithFixingAux ρ S t₀
    else .node a' (pruneWithFixingAux ρ S₀ t₀) (pruneWithFixingAux ρ S₁ t₁)

/-- Pruned parity decision tree `T_ρ` obtained from `T` by fixing `ρ_i = 0` coordinates to `0` and
removing linearly redundant queries. -/
noncomputable def pruneWithFixing (ρ : PartialFixing ι) (T : ParityTree ι β) : ParityTree ι β :=
  pruneWithFixingAux ρ (fixSubcubeAffine ρ) T

private theorem eval_pruneWithFixingAux_of_mem {ρ : PartialFixing ι}
    {S : AffineSubspace (ZMod 2) (ι → ZMod 2)} (hS : S ≤ fixSubcubeAffine ρ)
    (T : ParityTree ι β) {x : ι → ZMod 2} (hxS : x ∈ S) :
    (pruneWithFixingAux ρ S T).eval x = T.eval x := by
  classical
  induction T generalizing S with
  | leaf b => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    have hxC : x ∈ fixSubcube ρ := (mem_fixSubcubeAffine ρ x).mp (hS hxS)
    have hdot : dotProduct (maskByFixing ρ a) x = dotProduct a x :=
      dotProduct_maskByFixing_of_mem hxC a
    simp only [pruneWithFixingAux, ParityTree.eval_node]
    set a' := maskByFixing ρ a
    by_cases h0 : ¬((S ⊓ ParityTree.parityHyperplane a' 0 :
        AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty
    · simp only [h0]
      have hax : dotProduct a x ≠ 0 := fun hz =>
        h0 ⟨x, hxS, (ParityTree.mem_parityHyperplane a' 0 x).mpr (hdot.trans hz)⟩
      simp only [hax, ↓reduceIte]
      exact ih₁ hS hxS
    · simp only [h0, ↓reduceIte]
      by_cases h1 : ¬((S ⊓ ParityTree.parityHyperplane a' 1 :
          AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty
      · simp only [h1]
        have hax : dotProduct a x = 0 := by
          rcases zmod2_eq_zero_or_one (dotProduct a x) with hz | h1'
          · exact hz
          · exfalso
            exact h1 ⟨x, hxS, (ParityTree.mem_parityHyperplane a' 1 x).mpr (hdot.trans h1')⟩
        simp only [hax, ↓reduceIte]
        exact ih₀ hS hxS
      · simp only [h1, ↓reduceIte, ParityTree.eval_node, hdot]
        by_cases hax : dotProduct a x = 0
        · simp only [hax, ↓reduceIte]
          exact ih₀ (inf_le_left.trans hS)
            ⟨hxS, (ParityTree.mem_parityHyperplane a' 0 x).mpr (hdot.trans hax)⟩
        · have hax1 : dotProduct a x = 1 := (zmod2_eq_zero_or_one _).resolve_left hax
          simp only [hax, ↓reduceIte]
          exact ih₁ (inf_le_left.trans hS)
            ⟨hxS, (ParityTree.mem_parityHyperplane a' 1 x).mpr (hdot.trans hax1)⟩

/-- On every input `x ∈ C_ρ`, the pruned tree `T_ρ` agrees with `T`. -/
theorem eval_pruneWithFixing_of_mem {ρ : PartialFixing ι} (T : ParityTree ι β)
    {x : ι → ZMod 2} (hx : x ∈ fixSubcube ρ) :
    (pruneWithFixing ρ T).eval x = T.eval x :=
  eval_pruneWithFixingAux_of_mem le_rfl T ((mem_fixSubcubeAffine ρ x).mpr hx)

/-- Helper: characterizing when `S ⊓ H(a', 0)` and `S ⊓ H(a', 1)` are both nonempty. -/
private theorem both_nonempty_iff_not_mem_span {ρ : PartialFixing ι}
    {S : AffineSubspace (ZMod 2) (ι → ZMod 2)} {Q : Set (ι → ZMod 2)}
    {x : ι → ZMod 2} (hxS : x ∈ S)
    (hdir : S.direction =
      fixSubcubeSubmodule ρ ⊓ orthSub (Submodule.span (ZMod 2) (maskByFixing ρ '' Q)))
    (a : ι → ZMod 2) :
    ((S ⊓ ParityTree.parityHyperplane (maskByFixing ρ a) 0 :
        AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty ∧
      ((S ⊓ ParityTree.parityHyperplane (maskByFixing ρ a) 1 :
        AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty ↔
      maskByFixing ρ a ∉ Submodule.span (ZMod 2) (maskByFixing ρ '' Q) := by
  classical
  set a' := maskByFixing ρ a
  set M := Submodule.span (ZMod 2) (maskByFixing ρ '' Q)
  have hM_supp : ∀ m ∈ M, m ∈ fixSubcubeSubmodule ρ := by
    intro m hm
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv => (fixSubcubeSubmodule ρ).add_mem hu hv)
      (fun c u _ hu => (fixSubcubeSubmodule ρ).smul_mem c hu) hm
    rintro _ ⟨q, _, rfl⟩ i hi
    simp [maskByFixing, hi]
  have horth_iff : a' ∈ orthSub S.direction ↔ a' ∈ M := by
    rw [hdir, orthSub_inf, orthSub_orthSub]
    constructor
    · intro hmem
      obtain ⟨u, hu, m, hm, hsum⟩ := Submodule.mem_sup.mp hmem
      have hu0 : u = 0 := by
        ext i
        cases hρ : ρ i
        · have hm0 : m i = 0 := hM_supp m hm i hρ
          have ha0 : a' i = 0 := by simp [a', maskByFixing, hρ]
          have heq : u i + m i = a' i := congr_fun hsum i
          rw [hm0, add_zero] at heq
          exact heq.trans ha0
        · have he : Pi.single i (1 : ZMod 2) ∈ fixSubcubeSubmodule ρ := fun j hj => by
            have hne : j ≠ i := fun h => by rw [h, hρ] at hj; exact FixingVal.noConfusion hj
            simp [Pi.single_eq_of_ne hne]
          simpa [dotProduct_single] using hu (Pi.single i 1) he
      rw [hu0, zero_add] at hsum
      exact hsum ▸ hm
    · intro hm
      exact Submodule.mem_sup_right hm
  have hne_iff :
      ((S ⊓ ParityTree.parityHyperplane a' 0 : AffineSubspace (ZMod 2) (ι → ZMod 2)) :
          Set (ι → ZMod 2)).Nonempty ∧
        ((S ⊓ ParityTree.parityHyperplane a' 1 : AffineSubspace (ZMod 2) (ι → ZMod 2)) :
          Set (ι → ZMod 2)).Nonempty ↔
      a' ∉ orthSub S.direction := by
    constructor
    · rintro ⟨⟨x₀, hx₀S, hx₀0⟩, ⟨x₁, hx₁S, hx₁1⟩⟩ horth
      have hv : x₁ - x₀ ∈ S.direction := AffineSubspace.vsub_mem_direction hx₁S hx₀S
      have h0 := horth (x₁ - x₀) hv
      rw [dotProduct_sub, (ParityTree.mem_parityHyperplane a' 1 x₁).mp hx₁1,
        (ParityTree.mem_parityHyperplane a' 0 x₀).mp hx₀0, sub_zero] at h0
      exact (by decide : (1 : ZMod 2) ≠ 0) h0
    · intro hnot
      rw [mem_orthSub] at hnot
      push Not at hnot
      obtain ⟨v, hv, hvne⟩ := hnot
      have hv1 : dotProduct a' v = 1 := (zmod2_eq_zero_or_one _).resolve_left hvne
      have hxvS : v + x ∈ S := AffineSubspace.vadd_mem_of_mem_direction hv hxS
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases zmod2_eq_zero_or_one (dotProduct a' x) with hx0 | hx1
      · refine ⟨⟨x, hxS, (ParityTree.mem_parityHyperplane a' 0 x).mpr hx0⟩,
          ⟨v + x, hxvS, (ParityTree.mem_parityHyperplane a' 1 (v + x)).mpr ?_⟩⟩
        rw [dotProduct_add, hv1, hx0, add_zero]
      · refine ⟨⟨v + x, hxvS, (ParityTree.mem_parityHyperplane a' 0 (v + x)).mpr ?_⟩,
          ⟨x, hxS, (ParityTree.mem_parityHyperplane a' 1 x).mpr hx1⟩⟩
        rw [dotProduct_add, hv1, hx1, h11]
  rw [hne_iff, horth_iff]

private theorem queriesMade_pruneWithFixingAux_add_finrank {ρ : PartialFixing ι}
    (T : ParityTree ι β) {x : ι → ZMod 2} (hxC : x ∈ fixSubcube ρ) :
    ∀ (S : AffineSubspace (ZMod 2) (ι → ZMod 2)) (Q : Set (ι → ZMod 2)),
      x ∈ S →
      S.direction =
        fixSubcubeSubmodule ρ ⊓ orthSub (Submodule.span (ZMod 2) (maskByFixing ρ '' Q)) →
      (pruneWithFixingAux ρ S T).queriesMade x +
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (maskByFixing ρ '' Q)) =
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (maskByFixing ρ '' (Q ∪ pathQuerySet T x))) := by
  classical
  induction T with
  | leaf b =>
    intro S Q _ _
    rw [pruneWithFixingAux, ParityTree.queriesMade_leaf, zero_add, pathQuerySet, Set.union_empty]
  | node a t₀ t₁ ih₀ ih₁ =>
    intro S Q hxS hdir
    simp only [pruneWithFixingAux]
    set a' := maskByFixing ρ a
    set M := Submodule.span (ZMod 2) (maskByFixing ρ '' Q)
    have hdot : dotProduct a' x = dotProduct a x := dotProduct_maskByFixing_of_mem hxC a
    have hboth := both_nonempty_iff_not_mem_span hxS hdir a
    have hset_ins : ∀ R : Set (ι → ZMod 2), Q ∪ insert a R = insert a Q ∪ R := fun R => by
      ext w; simp; tauto
    have hspan_a : Submodule.span (ZMod 2) (maskByFixing ρ '' insert a Q) =
        M ⊔ Submodule.span (ZMod 2) {a'} := by
      rw [Set.image_insert_eq, Submodule.span_insert, sup_comm]
    by_cases hmem : a' ∈ M
    · have hnotboth : ¬(((S ⊓ ParityTree.parityHyperplane a' 0 :
            AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty ∧
          ((S ⊓ ParityTree.parityHyperplane a' 1 :
            AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty) :=
        fun hb => hboth.mp hb hmem
      have hspan_eq : Submodule.span (ZMod 2) (maskByFixing ρ '' insert a Q) = M := by
        rw [hspan_a, sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))]
      have hdir' : S.direction =
          fixSubcubeSubmodule ρ ⊓
            orthSub (Submodule.span (ZMod 2) (maskByFixing ρ '' insert a Q)) := by
        rw [hspan_eq]; exact hdir
      by_cases h0 : ¬((S ⊓ ParityTree.parityHyperplane a' 0 :
          AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty
      · simp only [h0]
        have hax : dotProduct a x ≠ 0 := fun hz =>
          h0 ⟨x, hxS, (ParityTree.mem_parityHyperplane a' 0 x).mpr (hdot.trans hz)⟩
        have hset : Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x =
            insert a Q ∪ pathQuerySet t₁ x := by
          simp only [pathQuerySet, hax, ↓reduceIte, hset_ins]
        rw [hset]
        have hstep := ih₁ S (insert a Q) hxS hdir'
        rwa [hspan_eq] at hstep
      · simp only [h0, ↓reduceIte]
        by_cases h1 : ¬((S ⊓ ParityTree.parityHyperplane a' 1 :
            AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty
        · simp only [h1]
          have hax : dotProduct a x = 0 := by
            rcases zmod2_eq_zero_or_one (dotProduct a x) with hz | h1'
            · exact hz
            · exfalso
              exact h1 ⟨x, hxS, (ParityTree.mem_parityHyperplane a' 1 x).mpr (hdot.trans h1')⟩
          have hset : Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x =
              insert a Q ∪ pathQuerySet t₀ x := by
            simp only [pathQuerySet, hax, ↓reduceIte, hset_ins]
          rw [hset]
          have hstep := ih₀ S (insert a Q) hxS hdir'
          rwa [hspan_eq] at hstep
        · exact (hnotboth ⟨not_not.mp h0, not_not.mp h1⟩).elim
    · obtain ⟨hne0, hne1⟩ := hboth.mpr hmem
      have hn0 : ¬¬((S ⊓ ParityTree.parityHyperplane a' 0 :
          AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty :=
        not_not.mpr hne0
      have hn1 : ¬¬((S ⊓ ParityTree.parityHyperplane a' 1 :
          AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty :=
        not_not.mpr hne1
      simp only [hn0, hn1, ↓reduceIte, ParityTree.queriesMade_node, hdot]
      have hdim_inc : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (maskByFixing ρ '' insert a Q)) =
          Module.finrank (ZMod 2) M + 1 := by
        rw [hspan_a]
        exact finrank_span_insert_of_not_mem M hmem
      have hdir_branch : ∀ (b : ZMod 2) (hb : dotProduct a' x = b),
          (S ⊓ ParityTree.parityHyperplane a' b).direction =
            fixSubcubeSubmodule ρ ⊓
              orthSub (Submodule.span (ZMod 2) (maskByFixing ρ '' insert a Q)) := by
        intro b hb
        have hxH : x ∈ ParityTree.parityHyperplane a' b :=
          (ParityTree.mem_parityHyperplane a' b x).mpr hb
        rw [AffineSubspace.direction_inf_of_mem hxS hxH, hdir, direction_parityHyperplane hxH,
          hspan_a, orthSub_sup, inf_assoc]
      by_cases hax : dotProduct a x = 0
      · have hset : Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x =
            insert a Q ∪ pathQuerySet t₀ x := by
          simp only [pathQuerySet, hax, ↓reduceIte, hset_ins]
        simp only [hax, ↓reduceIte]
        rw [hset]
        have hstep := ih₀ (S ⊓ ParityTree.parityHyperplane a' 0) (insert a Q)
          ⟨hxS, (ParityTree.mem_parityHyperplane a' 0 x).mpr (hdot.trans hax)⟩
          (hdir_branch 0 (hdot.trans hax))
        omega
      · have hax1 : dotProduct a x = 1 := (zmod2_eq_zero_or_one _).resolve_left hax
        have hset : Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x =
            insert a Q ∪ pathQuerySet t₁ x := by
          simp only [pathQuerySet, hax, ↓reduceIte, hset_ins]
        simp only [hax, ↓reduceIte]
        rw [hset]
        have hstep := ih₁ (S ⊓ ParityTree.parityHyperplane a' 1) (insert a Q)
          ⟨hxS, (ParityTree.mem_parityHyperplane a' 1 x).mpr (hdot.trans hax1)⟩
          (hdir_branch 1 (hdot.trans hax1))
        omega

/-- **Rank characterization of `q(T_ρ, x)`**: For every `x ∈ C_ρ`, the number of queries made by
the pruned tree `T_ρ` on `x` equals the `ZMod 2`-rank of the masked root-to-leaf queries of `T` on
`x`. -/
theorem queriesMade_pruneWithFixing_eq_finrank {ρ : PartialFixing ι} (T : ParityTree ι β)
    {x : ι → ZMod 2} (hx : x ∈ fixSubcube ρ) :
    (pruneWithFixing ρ T).queriesMade x =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T x)) := by
  have h := queriesMade_pruneWithFixingAux_add_finrank T hx (fixSubcubeAffine ρ) ∅
    ((mem_fixSubcubeAffine ρ x).mpr hx) (by simp [fixSubcubeAffine])
  rw [Set.empty_union, Set.image_empty, Submodule.span_empty, finrank_bot, add_zero] at h
  exact h

/-- Pruning never increases the number of queries on any input `x ∈ C_ρ`. -/
theorem queriesMade_pruneWithFixing_le {ρ : PartialFixing ι} (T : ParityTree ι β)
    {x : ι → ZMod 2} (hx : x ∈ fixSubcube ρ) :
    (pruneWithFixing ρ T).queriesMade x ≤ T.queriesMade x := by
  classical
  have hcard : ∀ T : ParityTree ι β,
      ∃ F : Finset (ι → ZMod 2), (F : Set (ι → ZMod 2)) = pathQuerySet T x ∧
        F.card ≤ T.queriesMade x := by
    intro T'
    induction T' with
    | leaf _ => exact ⟨∅, by simp [pathQuerySet], by simp⟩
    | node a t₀ t₁ ih₀ ih₁ =>
      simp only [pathQuerySet, ParityTree.queriesMade_node]
      split_ifs
      · obtain ⟨F, hF, hFc⟩ := ih₀
        refine ⟨insert a F, by simp [hF], (Finset.card_insert_le a F).trans (by omega)⟩
      · obtain ⟨F, hF, hFc⟩ := ih₁
        refine ⟨insert a F, by simp [hF], (Finset.card_insert_le a F).trans (by omega)⟩
  obtain ⟨F, hF, hFc⟩ := hcard T
  rw [queriesMade_pruneWithFixing_eq_finrank T hx, ← hF]
  have himg : maskByFixing ρ '' (F : Set (ι → ZMod 2)) =
      ((F.image (maskByFixing ρ) : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)) :=
    (Finset.coe_image).symm
  rw [himg]
  have hle1 : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((F.image (maskByFixing ρ) : Finset _) : Set (ι → ZMod 2))) ≤
      (F.image (maskByFixing ρ)).card := by
    have h := finrank_span_le_card (R := ZMod 2)
      ((F.image (maskByFixing ρ) : Finset (ι → ZMod 2)) : Set (ι → ZMod 2))
    have htf : ((F.image (maskByFixing ρ) : Finset (ι → ZMod 2)) : Set (ι → ZMod 2)).toFinset =
        F.image (maskByFixing ρ) := by ext a; simp
    rwa [htf] at h
  exact hle1.trans (Finset.card_image_le.trans hFc)

/-- Under the all-`★` fixing, pruning is idempotent on query counts and preserves evaluation
everywhere. -/
theorem queriesMade_pruneWithFixing_star_eq (T : ParityTree ι β) (x : ι → ZMod 2) :
    (pruneWithFixing (fun _ => FixingVal.star)
      (pruneWithFixing (fun _ => FixingVal.star) T)).queriesMade x =
    (pruneWithFixing (fun _ => FixingVal.star) T).queriesMade x := by
  have hind : ∀ (T' : ParityTree ι β) (S : AffineSubspace (ZMod 2) (ι → ZMod 2))
      (Q : Set (ι → ZMod 2)),
      x ∈ S →
      S.direction =
        fixSubcubeSubmodule (fun _ => FixingVal.star) ⊓
          orthSub (Submodule.span (ZMod 2) (maskByFixing (fun _ => FixingVal.star) '' Q)) →
      (pruneWithFixingAux (fun _ => FixingVal.star) S
        (pruneWithFixingAux (fun _ => FixingVal.star) S T')).queriesMade x =
      (pruneWithFixingAux (fun _ => FixingVal.star) S T').queriesMade x := by
    classical
    intro T'
    induction T' with
    | leaf b => intros; rfl
    | node a t₀ t₁ ih₀ ih₁ =>
      intro S Q hxS hdir
      set ρs : PartialFixing ι := fun _ => FixingVal.star
      simp only [pruneWithFixingAux]
      set a' := maskByFixing ρs a
      by_cases h0 : ¬((S ⊓ ParityTree.parityHyperplane a' 0 :
          AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty
      · simp only [h0]; exact ih₁ S Q hxS hdir
      · simp only [h0, ↓reduceIte]
        by_cases h1 : ¬((S ⊓ ParityTree.parityHyperplane a' 1 :
            AffineSubspace (ZMod 2) (ι → ZMod 2)) : Set (ι → ZMod 2)).Nonempty
        · simp only [h1]; exact ih₀ S Q hxS hdir
        · simp only [h1, ↓reduceIte]
          have ha'' : maskByFixing ρs a' = a' := by simp [a', ρs, maskByFixing_star]
          simp only [pruneWithFixingAux, ha'', h0, h1, ↓reduceIte, ParityTree.queriesMade_node]
          have hdir_b : ∀ (b : ZMod 2) (hb : dotProduct a' x = b),
              (S ⊓ ParityTree.parityHyperplane a' b).direction =
                fixSubcubeSubmodule ρs ⊓
                  orthSub (Submodule.span (ZMod 2) (maskByFixing ρs '' insert a Q)) := by
            intro b hb
            have hxH : x ∈ ParityTree.parityHyperplane a' b :=
              (ParityTree.mem_parityHyperplane a' b x).mpr hb
            rw [AffineSubspace.direction_inf_of_mem hxS hxH, hdir, direction_parityHyperplane hxH,
              Set.image_insert_eq, Submodule.span_insert, sup_comm, orthSub_sup, inf_assoc]
          congr 1
          by_cases hax : dotProduct a' x = 0
          · simp only [hax, ↓reduceIte]
            exact ih₀ (S ⊓ ParityTree.parityHyperplane a' 0) (insert a Q)
              ⟨hxS, (ParityTree.mem_parityHyperplane a' 0 x).mpr hax⟩ (hdir_b 0 hax)
          · have hax1 : dotProduct a' x = 1 := (zmod2_eq_zero_or_one _).resolve_left hax
            simp only [hax, ↓reduceIte]
            exact ih₁ (S ⊓ ParityTree.parityHyperplane a' 1) (insert a Q)
              ⟨hxS, (ParityTree.mem_parityHyperplane a' 1 x).mpr hax1⟩ (hdir_b 1 hax1)
  exact hind T (fixSubcubeAffine fun _ => FixingVal.star) ∅
    ((mem_fixSubcubeAffine _ x).mpr fun _ h => by simp at h) (by simp [fixSubcubeAffine])

/-! ### The Skew Measure `sq(cT, μ)` and `S_ε(f, μ)` -/

/-- Skew average cost `sq(T, μ) = E_{ρ ~ ℛ_μ}[q̄(T_ρ, 𝒰_ρ)]` for a deterministic parity tree `T`
and a `0`-biased product distribution `μ`. -/
noncomputable def skewAvgCostZB (T : ParityTree ι β) (μ : PMF (ι → ZMod 2)) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  ∑ ρ : PartialFixing ι, (randPartialFixing μ ρ).toReal *
    (pruneWithFixing ρ T).avgQueries (uniformSubcubeDist ρ)

theorem skewAvgCostZB_eq [DecidableEq ι] (T : ParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    skewAvgCostZB T μ =
      ∑ ρ : PartialFixing ι, (randPartialFixing μ ρ).toReal *
        (pruneWithFixing ρ T).avgQueries (uniformSubcubeDist ρ) := by
  unfold skewAvgCostZB
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

/-- Skew average cost `sq(cT, μ)` for a randomized parity tree `cT` and a `0`-biased product
distribution `μ`. -/
noncomputable def skewAvgCostZBRand (cT : RandParityTree ι β) (μ : PMF (ι → ZMod 2)) : ℝ :=
  ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * skewAvgCostZB T μ

theorem skewAvgCostZBRand_eq (cT : RandParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    skewAvgCostZBRand cT μ =
      ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal * skewAvgCostZB T μ := by
  rw [skewAvgCostZBRand]

/-- Skew average cost `sq(cT, μ)` for an arbitrary product distribution `μ`, defined via the
`0`-biased shift reduction `flipVec μ`. When `μ` is `0`-biased, `flipVec μ = 0` so this coincides
literally with `skewAvgCostZBRand cT μ`. -/
noncomputable def skewAvgCost (cT : RandParityTree ι β) (μ : PMF (ι → ZMod 2)) : ℝ :=
  skewAvgCostZBRand (cT.mapTree (ParityTree.shiftInput (flipVec μ))) (shiftDist (flipVec μ) μ)

/-- Skew complexity `S_ε(f, μ) = inf { sq(cT, μ) | err_f(cT, μ) ≤ ε }`. -/
noncomputable def skewComplexity (ε : ℝ) (f : (ι → ZMod 2) → β) (μ : PMF (ι → ZMod 2)) : ℝ :=
  sInf {c : ℝ | ∃ cT : RandParityTree ι β, cT.errProb μ f ≤ ε ∧ skewAvgCost cT μ = c}

theorem skewAvgCostZB_nonneg (T : ParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    0 ≤ skewAvgCostZB T μ := by
  classical
  exact Finset.sum_nonneg fun ρ _ =>
    mul_nonneg ENNReal.toReal_nonneg ((pruneWithFixing ρ T).avgQueries_nonneg _)

theorem skewAvgCostZBRand_nonneg (cT : RandParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    0 ≤ skewAvgCostZBRand cT μ :=
  Finset.sum_nonneg fun T _ => mul_nonneg ENNReal.toReal_nonneg (skewAvgCostZB_nonneg T μ)

theorem skewAvgCost_nonneg (cT : RandParityTree ι β) (μ : PMF (ι → ZMod 2)) :
    0 ≤ skewAvgCost cT μ :=
  skewAvgCostZBRand_nonneg _ _

theorem skewAvgCost_eq_of_isZeroBiased (cT : RandParityTree ι β) {μ : PMF (ι → ZMod 2)}
    (hzb : IsZeroBiased μ) : skewAvgCost cT μ = skewAvgCostZBRand cT μ := by
  have h0 : flipVec μ = 0 := flipVec_eq_zero_of_isZeroBiased hzb
  simp only [skewAvgCost, h0, shiftDist_zero]
  have hid : ParityTree.shiftInput (0 : ι → ZMod 2) = (id : ParityTree ι β → ParityTree ι β) := by
    ext T; exact T.shiftInput_zero
  have hmap : cT.mapTree (ParityTree.shiftInput (0 : ι → ZMod 2)) = cT := by
    apply RandParityTree.ext
    rw [RandParityTree.toPMF_mapTree, hid, PMF.map_id]
  rw [hmap]

theorem skewAvgCostZB_le_avgQueries (T : ParityTree ι β) {μ : PMF (ι → ZMod 2)}
    (hprod : IsProductDist μ) (hzb : IsZeroBiased μ) :
    skewAvgCostZB T μ ≤ T.avgQueries μ := by
  classical
  rw [ParityTree.avgQueries_eq_sum, sum_mu_eq_sum_randPartialFixing hprod hzb]
  simp only [skewAvgCostZB]
  refine Finset.sum_le_sum fun ρ _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [ParityTree.avgQueries_eq_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ fixSubcube ρ
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (queriesMade_pruneWithFixing_le T hx))
      ENNReal.toReal_nonneg
  · rw [uniformSubcubeDist_eq_zero_of_not_mem hx]; simp

theorem skewAvgCost_le_avgQueries (cT : RandParityTree ι β) {μ : PMF (ι → ZMod 2)}
    (hprod : IsProductDist μ) :
    skewAvgCost cT μ ≤ cT.avgQueries μ := by
  rw [← RandParityTree.avgQueries_shiftInput (flipVec μ) cT μ]
  set cT' := cT.mapTree (ParityTree.shiftInput (flipVec μ))
  set μ' := shiftDist (flipVec μ) μ
  have hprod' : IsProductDist μ' := isProductDist_shiftDist (flipVec μ) hprod
  have hzb' : IsZeroBiased μ' := isZeroBiased_shiftDist_flipVec μ
  rw [skewAvgCost, skewAvgCostZBRand, RandParityTree.avgQueries_eq]
  exact Finset.sum_le_sum fun T _ =>
    mul_le_mul_of_nonneg_left (skewAvgCostZB_le_avgQueries T hprod' hzb') ENNReal.toReal_nonneg

theorem skewComplexity_nonneg (ε : ℝ) (f : (ι → ZMod 2) → β) (μ : PMF (ι → ZMod 2)) :
    0 ≤ skewComplexity ε f μ := by
  apply Real.sInf_nonneg
  rintro _ ⟨cT, _, rfl⟩
  exact skewAvgCost_nonneg cT μ

theorem skewComplexity_le_skewAvgCost {ε : ℝ} {f : (ι → ZMod 2) → β} {μ : PMF (ι → ZMod 2)}
    {cT : RandParityTree ι β} (hcT : cT.errProb μ f ≤ ε) :
    skewComplexity ε f μ ≤ skewAvgCost cT μ := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨T', _, rfl⟩; exact skewAvgCost_nonneg T' μ⟩
  · exact ⟨cT, hcT, rfl⟩

theorem le_skewComplexity_iff {ε : ℝ} (hε : 0 ≤ ε) {f : (ι → ZMod 2) → β}
    {μ : PMF (ι → ZMod 2)} {b : ℝ} :
    b ≤ skewComplexity ε f μ ↔
      ∀ cT : RandParityTree ι β, cT.errProb μ f ≤ ε → b ≤ skewAvgCost cT μ := by
  have hne : {c : ℝ | ∃ cT : RandParityTree ι β,
      cT.errProb μ f ≤ ε ∧ skewAvgCost cT μ = c}.Nonempty := by
    obtain ⟨T, hT, _⟩ := ParityTree.exists_computes_depth_le_card f
    exact ⟨skewAvgCost (RandParityTree.pure T) μ, RandParityTree.pure T,
      by rw [RandParityTree.errProb_pure, T.errProb_eq_zero_of_computes hT μ]; exact hε, rfl⟩
  constructor
  · intro hb cT hcT; exact hb.trans (skewComplexity_le_skewAvgCost hcT)
  · intro h; exact le_csInf hne (by rintro _ ⟨cT, hcT, rfl⟩; exact h cT hcT)

/-- Shifting `(f, μ)` by `flipVec μ` preserves `skewComplexity` while making the distribution
`0`-biased. -/
theorem skewComplexity_shift_flipVec (ε : ℝ) (f : (ι → ZMod 2) → β) (μ : PMF (ι → ZMod 2)) :
    skewComplexity ε (shiftFunc (flipVec μ) f) (shiftDist (flipVec μ) μ) =
      skewComplexity ε f μ := by
  set s := flipVec μ
  have hzb : IsZeroBiased (shiftDist s μ) := isZeroBiased_shiftDist_flipVec μ
  have hset :
      {c : ℝ | ∃ cT : RandParityTree ι β,
        cT.errProb (shiftDist s μ) (shiftFunc s f) ≤ ε ∧ skewAvgCost cT (shiftDist s μ) = c} =
      {c : ℝ | ∃ cT : RandParityTree ι β, cT.errProb μ f ≤ ε ∧ skewAvgCost cT μ = c} := by
    ext c
    constructor
    · rintro ⟨cT, herr, hq⟩
      refine ⟨cT.mapTree (ParityTree.shiftInput s), ?_, ?_⟩
      · have h := RandParityTree.errProb_shiftInput s cT (shiftDist s μ) (shiftFunc s f)
        have hsf : shiftFunc s (shiftFunc s f) = f := by
          ext x; simp [shiftFunc, zmod2_add_add_self]
        rw [shiftDist_shiftDist, hsf] at h
        rw [h]; exact herr
      · rw [skewAvgCost]
        have hmap_inv :
            (cT.mapTree (ParityTree.shiftInput s)).mapTree (ParityTree.shiftInput s) = cT := by
          apply RandParityTree.ext
          simp only [RandParityTree.toPMF_mapTree, PMF.map_comp]
          have hid : ParityTree.shiftInput s ∘ ParityTree.shiftInput s =
              (id : ParityTree ι β → ParityTree ι β) := by
            ext T; exact T.shiftInput_shiftInput s
          rw [hid, PMF.map_id]
        rw [hmap_inv, ← skewAvgCost_eq_of_isZeroBiased cT hzb]
        exact hq
    · rintro ⟨cT, herr, hq⟩
      refine ⟨cT.mapTree (ParityTree.shiftInput s), ?_, ?_⟩
      · rwa [RandParityTree.errProb_shiftInput]
      · rw [skewAvgCost_eq_of_isZeroBiased _ hzb]
        exact hq
  simp only [skewComplexity, hset]

/-- The uniform distribution is `0`-biased. -/
theorem isZeroBiased_uniformDist : IsZeroBiased (uniformDist ι) := by
  intro i
  have hprod : IsProductDist (uniformDist ι) := isProductDist_uniformDist ι
  obtain ⟨p, hp⟩ := hprod
  have hp0 : (uniformDist ι).map (fun x => x i) 0 = (2 : ℝ≥0∞)⁻¹ := by
    have h := randPartialFixing_uniformDist (ι := ι)
    -- Direct calculation using `isProductDist_uniformDist`
    classical
    have hpi : uniformDist ι = PMF.pi (fun _ : ι => PMF.uniformOfFintype (ZMod 2)) := by
      ext x
      rw [uniformDist_apply, PMF.pi_apply]
      simp only [PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, ZMod.card,
        Nat.cast_ofNat, ENNReal.inv_pow]
    rw [hpi, map_eval_pi, PMF.uniformOfFintype_apply, ZMod.card, Nat.cast_ofNat]
  rw [hp0, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- **Claim (`claim:S_leq_avgD`, inequality)**: For any function `f`, product distribution `μ`,
and `ε ≥ 0`, `S_ε(f, μ) ≤ D̄_ε(f, μ)`. -/
theorem skewComplexity_le_avgDistComplexity {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β)
    {μ : PMF (ι → ZMod 2)} (hprod : IsProductDist μ) :
    skewComplexity ε f μ ≤ avgDistComplexity ε f μ := by
  rw [le_avgDistComplexity_iff hε]
  intro cT hcT
  exact (skewComplexity_le_skewAvgCost hcT).trans (skewAvgCost_le_avgQueries cT hprod)

/-- **Claim (`claim:S_leq_avgD`, equality at uniform)**: Under the uniform distribution `𝒰`,
`S_ε(f, 𝒰) = D̄_ε(f, 𝒰)`. -/
theorem skewComplexity_uniformDist_eq {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β) :
    skewComplexity ε f (uniformDist ι) = avgDistComplexity ε f (uniformDist ι) := by
  classical
  apply le_antisymm (skewComplexity_le_avgDistComplexity hε f (isProductDist_uniformDist ι))
  rw [le_skewComplexity_iff hε]
  intro cT hcT
  let starρ : PartialFixing ι := fun _ => FixingVal.star
  let cT' := cT.mapTree (pruneWithFixing starρ)
  have herr' : cT'.errProb (uniformDist ι) f ≤ ε := by
    rw [RandParityTree.errProb_mapTree]
    have heq :
        (∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
            (pruneWithFixing starρ T).errProb (uniformDist ι) f) =
          cT.errProb (uniformDist ι) f := by
      rw [RandParityTree.errProb_eq]
      refine Finset.sum_congr rfl fun T _ => ?_
      congr 1
      rw [ParityTree.errProb_eq_sum, ParityTree.errProb_eq_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [eval_pruneWithFixing_of_mem T (fun _ h => by simp [starρ] at h)]
    rw [heq]
    exact hcT
  have hsq : skewAvgCost cT (uniformDist ι) = cT'.avgQueries (uniformDist ι) := by
    rw [skewAvgCost_eq_of_isZeroBiased cT isZeroBiased_uniformDist,
      skewAvgCostZBRand, RandParityTree.avgQueries_mapTree]
    refine Finset.sum_congr rfl fun T _ => ?_
    congr 1
    simp only [skewAvgCostZB, randPartialFixing_uniformDist]
    rw [Finset.sum_eq_single starρ]
    · simp [PMF.pure_apply, starρ, uniformSubcubeDist_star]
    · intro ρ _ hne
      have hne' : ρ ≠ fun _ : ι => FixingVal.star := hne
      simp only [PMF.pure_apply, hne', ↓reduceIte, ENNReal.toReal_zero, zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_univ starρ)).elim
  rw [hsq]
  exact avgDistComplexity_le_avgQueries herr'

/-- Helper for `claim:zero_query`: if `x ∈ C_ρ` and `q(T_ρ, x) = 0`, then `T.eval x = T.eval 0`. -/
private theorem eval_eq_eval_zero_of_queriesMade_prune_eq_zero {ρ : PartialFixing ι}
    (T : ParityTree ι β) {x : ι → ZMod 2} (hx : x ∈ fixSubcube ρ)
    (hq0 : (pruneWithFixing ρ T).queriesMade x = 0) : T.eval x = T.eval 0 := by
  rw [queriesMade_pruneWithFixing_eq_finrank T hx] at hq0
  have hbot : Submodule.span (ZMod 2) (maskByFixing ρ '' pathQuerySet T x) = ⊥ :=
    Submodule.finrank_eq_zero.mp hq0
  have hzero : ∀ a ∈ pathQuerySet T x, maskByFixing ρ a = 0 := fun a ha => by
    have hmem : maskByFixing ρ a ∈ (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) :=
      hbot ▸ Submodule.subset_span ⟨a, ha, rfl⟩
    exact (Submodule.mem_bot (R := ZMod 2)).mp hmem
  clear hq0 hbot
  induction T with
  | leaf b => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    have ha0 : maskByFixing ρ a = 0 := hzero a (Set.mem_insert a _)
    have hax : dotProduct a x = 0 := by
      rw [← dotProduct_maskByFixing_of_mem hx a, ha0, zero_dotProduct]
    simp only [ParityTree.eval_node, hax, dotProduct_zero, ↓reduceIte]
    exact ih₀ fun q hq => hzero q (Set.mem_insert_of_mem a (by simp [hax, hq]))

/-- **Claim (`claim:zero_query`)**: For any function `f`, product distribution `μ`, and `ε ≥ 0`,
`D_{ε + S_ε(f, μ)}(f, μ) = 0`. -/
theorem zero_query {ε : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β)
    {μ : PMF (ι → ZMod 2)} (hprod : IsProductDist μ) :
    distComplexity (ε + skewComplexity ε f μ) f μ = 0 := by
  classical
  -- Reduce to the `0`-biased shifted pair `(f', μ')`
  set s := flipVec μ
  rw [← distComplexity_shift s, ← skewComplexity_shift_flipVec]
  set f' := shiftFunc s f
  set μ' := shiftDist s μ
  have hprod' : IsProductDist μ' := isProductDist_shiftDist s hprod
  have hzb' : IsZeroBiased μ' := isZeroBiased_shiftDist_flipVec μ
  -- Pick `x* : ι → ZMod 2` minimizing the error of the constant tree `leaf (f' x*)`
  obtain ⟨x_star, _, hx_star⟩ := Finset.exists_min_image Finset.univ
    (fun x : ι → ZMod 2 => (ParityTree.leaf (f' x) : ParityTree ι β).errProb μ' f')
    Finset.univ_nonempty
  -- Show `(leaf (f' x_star)).errProb μ' f' ≤ ε + skewComplexity ε f' μ'`
  have herr_star : (ParityTree.leaf (f' x_star) : ParityTree ι β).errProb μ' f' ≤
      ε + skewComplexity ε f' μ' := by
    have hle_any : ∀ b : β,
        (ParityTree.leaf (f' x_star) : ParityTree ι β).errProb μ' f' ≤
          (ParityTree.leaf b : ParityTree ι β).errProb μ' f' := by
      intro b
      by_cases hmem : ∃ x : ι → ZMod 2, f' x = b
      · obtain ⟨x, rfl⟩ := hmem
        exact hx_star x (Finset.mem_univ x)
      · push Not at hmem
        have h1 : (ParityTree.leaf b : ParityTree ι β).errProb μ' f' = 1 := by
          rw [ParityTree.errProb_eq_sum]
          have heq :
              (∑ x : ι → ZMod 2,
                  (μ' x).toReal * if (ParityTree.leaf b : ParityTree ι β).eval x = f' x
                    then (0 : ℝ) else 1) =
                ∑ x : ι → ZMod 2, (μ' x).toReal := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hne : b ≠ f' x := fun h => hmem x h.symm
            simp [hne]
          rw [heq, PMF.sum_toReal]
        rw [h1]
        exact (ParityTree.leaf (f' x_star)).errProb_le_one μ' f'
    -- For every `cT` with `cT.errProb μ' f' ≤ ε`, show `err(leaf (f' x_star)) ≤ ε + sq(cT, μ')`
    have hle_cT : ∀ cT : RandParityTree ι β, cT.errProb μ' f' ≤ ε →
        (ParityTree.leaf (f' x_star) : ParityTree ι β).errProb μ' f' ≤ ε + skewAvgCost cT μ' := by
      intro cT hcT
      rw [skewAvgCost_eq_of_isZeroBiased cT hzb']
      -- Per-tree bound: `err(leaf (T.eval 0)) ≤ err(T) + skewAvgCostZB T μ'`
      have htree : ∀ T : ParityTree ι β,
          (ParityTree.leaf (T.eval 0) : ParityTree ι β).errProb μ' f' ≤
            T.errProb μ' f' + skewAvgCostZB T μ' := by
        intro T
        have htri :
            (ParityTree.leaf (T.eval 0) : ParityTree ι β).errProb μ' f' ≤
              T.errProb μ' f' +
                ∑ x : ι → ZMod 2, (μ' x).toReal * if T.eval x ≠ T.eval 0 then (1 : ℝ) else 0 := by
          rw [ParityTree.errProb_eq_sum, ParityTree.errProb_eq_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          simp only [ParityTree.eval_leaf]
          by_cases h1 : T.eval x = f' x <;>
            by_cases h2 : T.eval x = T.eval 0 <;>
            by_cases h3 : T.eval 0 = f' x <;>
            simp_all
        have hdiff :
            (∑ x : ι → ZMod 2, (μ' x).toReal * if T.eval x ≠ T.eval 0 then (1 : ℝ) else 0) ≤
              skewAvgCostZB T μ' := by
          rw [sum_mu_eq_sum_randPartialFixing hprod' hzb']
          simp only [skewAvgCostZB]
          refine Finset.sum_le_sum fun ρ _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [ParityTree.avgQueries_eq_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ fixSubcube ρ
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            split_ifs with hne
            · have hpos : 1 ≤ (pruneWithFixing ρ T).queriesMade x := by
                by_contra! h0
                have hz : (pruneWithFixing ρ T).queriesMade x = 0 := by omega
                exact hne (eval_eq_eval_zero_of_queriesMade_prune_eq_zero T hx hz)
              exact_mod_cast hpos
            · exact Nat.cast_nonneg _
          · rw [uniformSubcubeDist_eq_zero_of_not_mem hx]; simp
        linarith
      -- Average over `T ∈ cT.supportFinset`
      calc
        (ParityTree.leaf (f' x_star) : ParityTree ι β).errProb μ' f'
          = (∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal) *
              (ParityTree.leaf (f' x_star) : ParityTree ι β).errProb μ' f' := by
              rw [cT.sum_supportFinset_toReal, one_mul]
        _ = ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
              (ParityTree.leaf (f' x_star) : ParityTree ι β).errProb μ' f' := by
              rw [Finset.sum_mul]
        _ ≤ ∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
              (T.errProb μ' f' + skewAvgCostZB T μ') :=
              Finset.sum_le_sum fun T _ =>
                mul_le_mul_of_nonneg_left ((hle_any (T.eval 0)).trans (htree T))
                  ENNReal.toReal_nonneg
        _ = cT.errProb μ' f' + skewAvgCostZBRand cT μ' := by
              simp_rw [mul_add]
              rw [Finset.sum_add_distrib, RandParityTree.errProb_eq]
              rfl
        _ ≤ ε + skewAvgCostZBRand cT μ' := by linarith
    have hsub : (ParityTree.leaf (f' x_star) : ParityTree ι β).errProb μ' f' - ε ≤
        skewComplexity ε f' μ' := by
      rw [le_skewComplexity_iff hε]
      intro cT hcT
      linarith [hle_cT cT hcT]
    linarith
  apply Nat.eq_zero_of_le_zero
  exact (distComplexity_le_depth herr_star).trans (by simp)

end PartialFixingSection

end Papers.arxiv_2412_06552
