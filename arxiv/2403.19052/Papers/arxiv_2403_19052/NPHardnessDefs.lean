module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Partition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Papers.arxiv_2403_19052.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2.2: Binary-Encoded Decision Instances & Reduction Definitions

Definitions, binary encodings, genuine Euclidean `OrbitalInstance` semantics, polynomial-time
computability proofs, and structural helper lemmas for the NP-hardness reduction of Theorem 4.9 in
*Boundary Labeling in a Circular Orbit* (`arXiv:2403.19052`, `paper.md:194–212`).

## Main definitions

* `Papers.arxiv_2403_19052.OrbitalFeatureInput`,
  `Papers.arxiv_2403_19052.OrbitalDecisionInstance`,
  `Papers.arxiv_2403_19052.encOrbitalDecisionInstance`: binary-encoded orbital labeling decision
  instances for uniform anchor modes (`A_≡^free`, `A_≡^locked`).
* `Papers.arxiv_2403_19052.OrbitalLockedFeatureInput`,
  `Papers.arxiv_2403_19052.OrbitalDecisionLockedInstance`,
  `Papers.arxiv_2403_19052.encOrbitalDecisionLockedInstance`: binary-encoded instances with
  rational locked anchor ratios for `A_≢^locked`.
* `Papers.arxiv_2403_19052.OrbitalDecisionInstance.toOrbitalInstance`,
  `Papers.arxiv_2403_19052.OrbitalDecisionLockedInstance.toOrbitalInstance`: genuine Euclidean
  `OrbitalInstance` semantics placing each feature at its exact Cartesian point `(x, y) ∈ ℝ²`.
* `Papers.arxiv_2403_19052.OrbitalDecisionUniformFree`,
  `Papers.arxiv_2403_19052.OrbitalDecisionUniformLocked`,
  `Papers.arxiv_2403_19052.OrbitalDecisionNonUniformLocked`: the three decision languages.
* `Papers.arxiv_2403_19052.partitionToOrbital`,
  `Papers.arxiv_2403_19052.partitionToOrbitalLocked`: pure-integer reductions from
  `Cslib.Complexity.Partition`.

## Main results

* `Papers.arxiv_2403_19052.OrbitalDecisionInstance.feature_position_coords`: geometric fidelity
  that every feature sits at exact Euclidean Cartesian coordinates `(f.x, f.y) ∈ ℝ²`.
* `Papers.arxiv_2403_19052.computableInPolyTime_partitionToOrbital`,
  `Papers.arxiv_2403_19052.computableInPolyTime_partitionToOrbitalLocked`: polynomial-time
  computability under standard binary encodings.
-/

public section

namespace Papers.arxiv_2403_19052

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Binary-Encoded Decision Instances & Genuine Euclidean Semantics -/

/-- A single feature in a binary-encoded orbital labeling decision instance: Cartesian coordinates
`(x, y) ∈ ℤ²` inside the disk centered at the origin and positive integer label weight. -/
@[ext]
structure OrbitalFeatureInput where
  /-- Horizontal Cartesian coordinate. -/
  x : ℤ
  /-- Vertical Cartesian coordinate. -/
  y : ℤ
  /-- Relative label length weight (normalized to tile the circumference `2π R`). -/
  labelWeight : ℕ
  deriving DecidableEq, Repr

/-- Standard binary encoding of `OrbitalFeatureInput` as `(x, (y, labelWeight))`. -/
def encOrbitalFeature : OrbitalFeatureInput ↪ List Bool :=
  ⟨fun f => encPair encIntBin (encPair encIntBin encNat) (f.x, (f.y, f.labelWeight)), by
    intro a b h
    have h' := (encPair encIntBin (encPair encIntBin encNat)).injective h
    rcases a with ⟨ax, ay, aw⟩
    rcases b with ⟨bx, by_, bw⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩
    rfl⟩

/-- Binary-encoded decision instance for `C^free O^free S_≢` with uniform anchor mode
(`A_≡^free` or `A_≡^locked`): disk radius `radius`, feature list `features`, and total leader
length budget `budget`. -/
@[ext]
structure OrbitalDecisionInstance where
  /-- Disk radius `R ∈ ℕ`. -/
  radius : ℕ
  /-- Feature points and label weights. -/
  features : List OrbitalFeatureInput
  /-- Target upper bound `k ∈ ℕ` on total leader length. -/
  budget : ℕ
  deriving DecidableEq, Repr

/-- Standard binary encoding of `OrbitalDecisionInstance` as `(radius, (features, budget))`. -/
def encOrbitalDecisionInstance : OrbitalDecisionInstance ↪ List Bool :=
  ⟨fun I => encPair encNat (encPair (encList encOrbitalFeature) encNat)
      (I.radius, (I.features, I.budget)), by
    intro a b h
    have h' := (encPair encNat (encPair (encList encOrbitalFeature) encNat)).injective h
    rcases a with ⟨ar, af, ab⟩
    rcases b with ⟨br, bf, bb⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩
    rfl⟩

/-- A feature with an individual rational locked anchor ratio `anchorNum / anchorDen ∈ [0, 1]`
for `C^free O^free S_≢ A_≢^locked`. -/
@[ext]
structure OrbitalLockedFeatureInput where
  /-- Horizontal Cartesian coordinate. -/
  x : ℤ
  /-- Vertical Cartesian coordinate. -/
  y : ℤ
  /-- Relative label length weight. -/
  labelWeight : ℕ
  /-- Numerator of the locked anchor ratio. -/
  anchorNum : ℕ
  /-- Denominator of the locked anchor ratio. -/
  anchorDen : ℕ
  deriving DecidableEq, Repr

/-- Standard binary encoding of `OrbitalLockedFeatureInput`. -/
def encOrbitalLockedFeature : OrbitalLockedFeatureInput ↪ List Bool :=
  ⟨fun f => encPair encIntBin (encPair encIntBin (encPair encNat (encPair encNat encNat)))
      (f.x, (f.y, (f.labelWeight, (f.anchorNum, f.anchorDen)))), by
    intro a b h
    have h' := (encPair encIntBin (encPair encIntBin
      (encPair encNat (encPair encNat encNat)))).injective h
    rcases a with ⟨ax, ay, aw, an, ad⟩
    rcases b with ⟨bx, by_, bw, bn, bd⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl⟩

/-- Binary-encoded decision instance for `C^free O^free S_≢ A_≢^locked`. -/
@[ext]
structure OrbitalDecisionLockedInstance where
  /-- Disk radius `R ∈ ℕ`. -/
  radius : ℕ
  /-- Features with individual rational locked anchor ratios. -/
  features : List OrbitalLockedFeatureInput
  /-- Target upper bound `k ∈ ℕ` on total leader length. -/
  budget : ℕ
  deriving DecidableEq, Repr

/-- Standard binary encoding of `OrbitalDecisionLockedInstance`. -/
def encOrbitalDecisionLockedInstance : OrbitalDecisionLockedInstance ↪ List Bool :=
  ⟨fun I => encPair encNat (encPair (encList encOrbitalLockedFeature) encNat)
      (I.radius, (I.features, I.budget)), by
    intro a b h
    have h' := (encPair encNat (encPair (encList encOrbitalLockedFeature) encNat)).injective h
    rcases a with ⟨ar, af, ab⟩
    rcases b with ⟨br, bf, bb⟩
    simp only [Prod.mk.injEq] at h'
    rcases h' with ⟨rfl, rfl, rfl⟩
    rfl⟩

/-- Well-formedness predicate for `OrbitalDecisionInstance`: positive radius, at least one
feature, every label weight positive, and every feature `(x, y)` lies in the punctured closed disk
`0 < x² + y² ≤ R²`. -/
def OrbitalDecisionInstance.IsWellFormed (I : OrbitalDecisionInstance) : Prop :=
  0 < I.radius ∧ 0 < I.features.length ∧
  ∀ f ∈ I.features,
    0 < f.labelWeight ∧
    0 < (f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2 ∧
    (f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2 ≤ (I.radius : ℝ) ^ 2

/-- Well-formedness predicate for `OrbitalDecisionLockedInstance`: as above, plus valid rational
locked anchor ratios `0 ≤ anchorNum / anchorDen ≤ 1` (`anchorDen > 0`, `anchorNum ≤ anchorDen`). -/
def OrbitalDecisionLockedInstance.IsWellFormed (I : OrbitalDecisionLockedInstance) : Prop :=
  0 < I.radius ∧ 0 < I.features.length ∧
  ∀ f ∈ I.features,
    0 < f.labelWeight ∧
    0 < (f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2 ∧
    (f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2 ≤ (I.radius : ℝ) ^ 2 ∧
    0 < f.anchorDen ∧ f.anchorNum ≤ f.anchorDen

private lemma totalWeight_pos_of_wf {I : OrbitalDecisionInstance} (hwf : I.IsWellFormed) :
    0 < (I.features.map (·.labelWeight)).sum := by
  rcases hwf with ⟨_, hlen, hf⟩
  cases h : I.features with
  | nil => simp [h] at hlen
  | cons a rest =>
    have ha : 0 < a.labelWeight := (hf a (by simp [h])).1
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma totalWeightLocked_pos_of_wf {I : OrbitalDecisionLockedInstance}
    (hwf : I.IsWellFormed) : 0 < (I.features.map (·.labelWeight)).sum := by
  rcases hwf with ⟨_, hlen, hf⟩
  cases h : I.features with
  | nil => simp [h] at hlen
  | cons a rest =>
    have ha : 0 < a.labelWeight := (hf a (by simp [h])).1
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Genuine Euclidean `OrbitalInstance` associated to a well-formed `OrbitalDecisionInstance`
and anchor mode `anc`, placing each feature at its exact Cartesian point `(x, y)` in `ℝ²` on a
disk of radius `I.radius` (circumference `2π · I.radius`) and normalizing label lengths
proportionally to `labelWeight` so they tile `2π R`. -/
noncomputable def OrbitalDecisionInstance.toOrbitalInstance (I : OrbitalDecisionInstance)
    (hwf : I.IsWellFormed) (anc : AnchorMode I.features.length) :
    OrbitalInstance I.features.length where
  disk := ⟨0, twoPi * (I.radius : ℝ), mul_pos twoPi_pos (Nat.cast_pos.mpr hwf.1)⟩
  features := fun j =>
    let f := I.features[j]
    let hf := hwf.2.2 f (List.getElem_mem j.isLt)
    let W : ℕ := (I.features.map (·.labelWeight)).sum
    { radius := Real.sqrt ((f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2)
      angle := Complex.arg ((f.x : ℝ) + (f.y : ℝ) * Complex.I)
      labelLen := twoPi * (I.radius : ℝ) * (f.labelWeight : ℝ) / (W : ℝ)
      radius_pos := Real.sqrt_pos.mpr hf.2.1
      radius_le := by
        rw [Disk.radius_eq]
        change Real.sqrt ((f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2) ≤ twoPi * (I.radius : ℝ) / twoPi
        rw [mul_div_cancel_left₀ _ twoPi_ne_zero]
        calc
          Real.sqrt ((f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2)
            ≤ Real.sqrt ((I.radius : ℝ) ^ 2) := Real.sqrt_le_sqrt hf.2.2
          _ = (I.radius : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
      labelLen_pos := by
        have hR : (0 : ℝ) < (I.radius : ℝ) := Nat.cast_pos.mpr hwf.1
        have hW : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (totalWeight_pos_of_wf hwf)
        have hfw : (0 : ℝ) < (f.labelWeight : ℝ) := Nat.cast_pos.mpr hf.1
        exact div_pos (mul_pos (mul_pos twoPi_pos hR) hfw) hW }
  sum_labelLen := by
    let W := (I.features.map (·.labelWeight)).sum
    have hW : (0 : ℝ) < (W : ℝ) := by exact_mod_cast totalWeight_pos_of_wf hwf
    have hmap_ofFn : I.features.map (·.labelWeight) =
        List.ofFn fun j : Fin I.features.length => I.features[j].labelWeight := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    have hsum_nat : ∑ j : Fin I.features.length, I.features[j].labelWeight = W := by
      rw [← List.sum_ofFn, ← hmap_ofFn]
    have hsum_real : ∑ j : Fin I.features.length, (I.features[j].labelWeight : ℝ) = (W : ℝ) := by
      exact_mod_cast hsum_nat
    change ∑ j : Fin I.features.length,
        twoPi * (I.radius : ℝ) * (I.features[j].labelWeight : ℝ) / (W : ℝ) =
      twoPi * (I.radius : ℝ)
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum_real, mul_div_cancel_right₀ _ hW.ne']
  candMode := .free
  orderMode := .free
  sizeMode := .nonUniform
  size_compat := by simp
  anchorMode := anc

/-- Disk center of `I.toOrbitalInstance` is `0`. -/
theorem OrbitalDecisionInstance.toOrbitalInstance_disk_center (I : OrbitalDecisionInstance)
    (hwf : I.IsWellFormed) (anc : AnchorMode I.features.length) :
    (I.toOrbitalInstance hwf anc).disk.center = 0 := by
  unfold OrbitalDecisionInstance.toOrbitalInstance; rfl

/-- Disk circumference of `I.toOrbitalInstance` is `twoPi * I.radius`. -/
theorem OrbitalDecisionInstance.toOrbitalInstance_disk_circumference (I : OrbitalDecisionInstance)
    (hwf : I.IsWellFormed) (anc : AnchorMode I.features.length) :
    (I.toOrbitalInstance hwf anc).disk.circumference = twoPi * (I.radius : ℝ) := by
  unfold OrbitalDecisionInstance.toOrbitalInstance; rfl

/-- Disk radius of `I.toOrbitalInstance` equals `I.radius`. -/
theorem OrbitalDecisionInstance.toOrbitalInstance_disk_radius (I : OrbitalDecisionInstance)
    (hwf : I.IsWellFormed) (anc : AnchorMode I.features.length) :
    (I.toOrbitalInstance hwf anc).disk.radius = (I.radius : ℝ) := by
  rw [Disk.radius_eq, I.toOrbitalInstance_disk_circumference hwf anc,
    mul_div_cancel_left₀ _ twoPi_ne_zero]

/-- Feature radius formula for `I.toOrbitalInstance`. -/
theorem OrbitalDecisionInstance.toOrbitalInstance_features_radius (I : OrbitalDecisionInstance)
    (hwf : I.IsWellFormed) (anc : AnchorMode I.features.length) (j : Fin I.features.length) :
    ((I.toOrbitalInstance hwf anc).features j).radius =
      Real.sqrt ((I.features[j].x : ℝ) ^ 2 + (I.features[j].y : ℝ) ^ 2) := by
  unfold OrbitalDecisionInstance.toOrbitalInstance; rfl

/-- Feature angle formula for `I.toOrbitalInstance`. -/
theorem OrbitalDecisionInstance.toOrbitalInstance_features_angle (I : OrbitalDecisionInstance)
    (hwf : I.IsWellFormed) (anc : AnchorMode I.features.length) (j : Fin I.features.length) :
    ((I.toOrbitalInstance hwf anc).features j).angle =
      Complex.arg ((I.features[j].x : ℝ) + (I.features[j].y : ℝ) * Complex.I) := by
  unfold OrbitalDecisionInstance.toOrbitalInstance; rfl

/-- Feature label length formula for `I.toOrbitalInstance`. -/
theorem OrbitalDecisionInstance.toOrbitalInstance_features_labelLen (I : OrbitalDecisionInstance)
    (hwf : I.IsWellFormed) (anc : AnchorMode I.features.length) (j : Fin I.features.length) :
    ((I.toOrbitalInstance hwf anc).features j).labelLen =
      twoPi * (I.radius : ℝ) * (I.features[j].labelWeight : ℝ) /
        (((I.features.map (·.labelWeight)).sum : ℕ) : ℝ) := by
  unfold OrbitalDecisionInstance.toOrbitalInstance; rfl

/-- Candidate mode of `I.toOrbitalInstance` is `.free`. -/
theorem OrbitalDecisionInstance.toOrbitalInstance_candMode (I : OrbitalDecisionInstance)
    (hwf : I.IsWellFormed) (anc : AnchorMode I.features.length) :
    (I.toOrbitalInstance hwf anc).candMode = .free := by
  unfold OrbitalDecisionInstance.toOrbitalInstance; rfl

/-- Order mode of `I.toOrbitalInstance` is `.free`. -/
theorem OrbitalDecisionInstance.toOrbitalInstance_orderMode (I : OrbitalDecisionInstance)
    (hwf : I.IsWellFormed) (anc : AnchorMode I.features.length) :
    (I.toOrbitalInstance hwf anc).orderMode = .free := by
  unfold OrbitalDecisionInstance.toOrbitalInstance; rfl

/-- Anchor mode of `I.toOrbitalInstance` is `anc`. -/
theorem OrbitalDecisionInstance.toOrbitalInstance_anchorMode (I : OrbitalDecisionInstance)
    (hwf : I.IsWellFormed) (anc : AnchorMode I.features.length) :
    (I.toOrbitalInstance hwf anc).anchorMode = anc := by
  unfold OrbitalDecisionInstance.toOrbitalInstance; rfl

/-- Geometric fidelity: every feature of `I.toOrbitalInstance` has exact Euclidean Cartesian
coordinates `(f.x, f.y)` in `ℝ²`. -/
theorem OrbitalDecisionInstance.feature_position_coords (I : OrbitalDecisionInstance)
    (hwf : I.IsWellFormed) (anc : AnchorMode I.features.length) (j : Fin I.features.length) :
    ((I.toOrbitalInstance hwf anc).features j).point 0 = (I.features[j].x : ℝ) ∧
    ((I.toOrbitalInstance hwf anc).features j).point 1 = (I.features[j].y : ℝ) := by
  let f := I.features[j]
  let z : ℂ := (f.x : ℝ) + (f.y : ℝ) * Complex.I
  have hsq : (f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    ring
  have hrad : Real.sqrt ((f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2) = ‖z‖ := by
    rw [hsq, Real.sqrt_sq (norm_nonneg z)]
  have hre : z.re = (f.x : ℝ) := by simp [z]
  have him : z.im = (f.y : ℝ) := by simp [z]
  have hpos : 0 < ‖z‖ := by
    have h := (hwf.2.2 f (List.getElem_mem j.isLt)).2.1
    rw [← hrad]
    exact Real.sqrt_pos.mpr h
  have hcos : ‖z‖ * Real.cos z.arg = (f.x : ℝ) := by
    rw [Complex.cos_arg (norm_ne_zero_iff.mp hpos.ne'), hre, mul_div_cancel₀ _ hpos.ne']
  have hsin : ‖z‖ * Real.sin z.arg = (f.y : ℝ) := by
    rw [Complex.sin_arg, him, mul_div_cancel₀ _ hpos.ne']
  rw [Feature.point_eq, polarPoint_eq, I.toOrbitalInstance_disk_center hwf anc,
    I.toOrbitalInstance_features_radius hwf anc j, I.toOrbitalInstance_features_angle hwf anc j]
  simp only [zero_add, PiLp.smul_apply, smul_eq_mul, unitVec_apply_zero, unitVec_apply_one]
  exact ⟨by dsimp only [f, z] at hrad hcos; rw [hrad, hcos],
    by dsimp only [f, z] at hrad hsin; rw [hrad, hsin]⟩

/-- Genuine Euclidean `OrbitalInstance` associated to a well-formed
`OrbitalDecisionLockedInstance`, equipping each feature `j` with its locked anchor ratio
`anchorNum / anchorDen`. -/
noncomputable def OrbitalDecisionLockedInstance.toOrbitalInstance
    (I : OrbitalDecisionLockedInstance) (hwf : I.IsWellFormed) :
    OrbitalInstance I.features.length where
  disk := ⟨0, twoPi * (I.radius : ℝ), mul_pos twoPi_pos (Nat.cast_pos.mpr hwf.1)⟩
  features := fun j =>
    let f := I.features[j]
    let hf := hwf.2.2 f (List.getElem_mem j.isLt)
    let W : ℕ := (I.features.map (·.labelWeight)).sum
    { radius := Real.sqrt ((f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2)
      angle := Complex.arg ((f.x : ℝ) + (f.y : ℝ) * Complex.I)
      labelLen := twoPi * (I.radius : ℝ) * (f.labelWeight : ℝ) / (W : ℝ)
      radius_pos := Real.sqrt_pos.mpr hf.2.1
      radius_le := by
        rw [Disk.radius_eq]
        change Real.sqrt ((f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2) ≤ twoPi * (I.radius : ℝ) / twoPi
        rw [mul_div_cancel_left₀ _ twoPi_ne_zero]
        calc
          Real.sqrt ((f.x : ℝ) ^ 2 + (f.y : ℝ) ^ 2)
            ≤ Real.sqrt ((I.radius : ℝ) ^ 2) := Real.sqrt_le_sqrt hf.2.2.1
          _ = (I.radius : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)
      labelLen_pos := by
        have hR : (0 : ℝ) < (I.radius : ℝ) := Nat.cast_pos.mpr hwf.1
        have hW : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (totalWeightLocked_pos_of_wf hwf)
        have hfw : (0 : ℝ) < (f.labelWeight : ℝ) := Nat.cast_pos.mpr hf.1
        exact div_pos (mul_pos (mul_pos twoPi_pos hR) hfw) hW }
  sum_labelLen := by
    let W := (I.features.map (·.labelWeight)).sum
    have hW : (0 : ℝ) < (W : ℝ) := by exact_mod_cast totalWeightLocked_pos_of_wf hwf
    have hmap_ofFn : I.features.map (·.labelWeight) =
        List.ofFn fun j : Fin I.features.length => I.features[j].labelWeight := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    have hsum_nat : ∑ j : Fin I.features.length, I.features[j].labelWeight = W := by
      rw [← List.sum_ofFn, ← hmap_ofFn]
    have hsum_real : ∑ j : Fin I.features.length, (I.features[j].labelWeight : ℝ) = (W : ℝ) := by
      exact_mod_cast hsum_nat
    change ∑ j : Fin I.features.length,
        twoPi * (I.radius : ℝ) * (I.features[j].labelWeight : ℝ) / (W : ℝ) =
      twoPi * (I.radius : ℝ)
    rw [← Finset.sum_div, ← Finset.mul_sum, hsum_real, mul_div_cancel_right₀ _ hW.ne']
  candMode := .free
  orderMode := .free
  sizeMode := .nonUniform
  size_compat := by simp
  anchorMode := .nonUniformLocked
    (fun j => (I.features[j].anchorNum : ℝ) / (I.features[j].anchorDen : ℝ))
    (fun j => by positivity)
    (fun j => by
      have hf := hwf.2.2 I.features[j] (List.getElem_mem j.isLt)
      exact (div_le_one (Nat.cast_pos.mpr hf.2.2.2.1)).mpr (by exact_mod_cast hf.2.2.2.2))

/-- Disk center of `I.toOrbitalInstance` (locked) is `0`. -/
theorem OrbitalDecisionLockedInstance.toOrbitalInstance_disk_center
    (I : OrbitalDecisionLockedInstance) (hwf : I.IsWellFormed) :
    (I.toOrbitalInstance hwf).disk.center = 0 := by
  unfold OrbitalDecisionLockedInstance.toOrbitalInstance; rfl

/-- Disk circumference of `I.toOrbitalInstance` (locked) is `twoPi * I.radius`. -/
theorem OrbitalDecisionLockedInstance.toOrbitalInstance_disk_circumference
    (I : OrbitalDecisionLockedInstance) (hwf : I.IsWellFormed) :
    (I.toOrbitalInstance hwf).disk.circumference = twoPi * (I.radius : ℝ) := by
  unfold OrbitalDecisionLockedInstance.toOrbitalInstance; rfl

/-- Disk radius of `I.toOrbitalInstance` (locked) equals `I.radius`. -/
theorem OrbitalDecisionLockedInstance.toOrbitalInstance_disk_radius
    (I : OrbitalDecisionLockedInstance) (hwf : I.IsWellFormed) :
    (I.toOrbitalInstance hwf).disk.radius = (I.radius : ℝ) := by
  rw [Disk.radius_eq, I.toOrbitalInstance_disk_circumference hwf,
    mul_div_cancel_left₀ _ twoPi_ne_zero]

/-- Feature radius formula for `OrbitalDecisionLockedInstance.toOrbitalInstance`. -/
theorem OrbitalDecisionLockedInstance.toOrbitalInstance_features_radius
    (I : OrbitalDecisionLockedInstance) (hwf : I.IsWellFormed) (j : Fin I.features.length) :
    ((I.toOrbitalInstance hwf).features j).radius =
      Real.sqrt ((I.features[j].x : ℝ) ^ 2 + (I.features[j].y : ℝ) ^ 2) := by
  unfold OrbitalDecisionLockedInstance.toOrbitalInstance; rfl

/-- Feature angle formula for `OrbitalDecisionLockedInstance.toOrbitalInstance`. -/
theorem OrbitalDecisionLockedInstance.toOrbitalInstance_features_angle
    (I : OrbitalDecisionLockedInstance) (hwf : I.IsWellFormed) (j : Fin I.features.length) :
    ((I.toOrbitalInstance hwf).features j).angle =
      Complex.arg ((I.features[j].x : ℝ) + (I.features[j].y : ℝ) * Complex.I) := by
  unfold OrbitalDecisionLockedInstance.toOrbitalInstance; rfl

/-- Feature label length formula for `OrbitalDecisionLockedInstance.toOrbitalInstance`. -/
theorem OrbitalDecisionLockedInstance.toOrbitalInstance_features_labelLen
    (I : OrbitalDecisionLockedInstance) (hwf : I.IsWellFormed) (j : Fin I.features.length) :
    ((I.toOrbitalInstance hwf).features j).labelLen =
      twoPi * (I.radius : ℝ) * (I.features[j].labelWeight : ℝ) /
        (((I.features.map (·.labelWeight)).sum : ℕ) : ℝ) := by
  unfold OrbitalDecisionLockedInstance.toOrbitalInstance; rfl

/-- Candidate mode of `OrbitalDecisionLockedInstance.toOrbitalInstance` is `.free`. -/
theorem OrbitalDecisionLockedInstance.toOrbitalInstance_candMode
    (I : OrbitalDecisionLockedInstance) (hwf : I.IsWellFormed) :
    (I.toOrbitalInstance hwf).candMode = .free := by
  unfold OrbitalDecisionLockedInstance.toOrbitalInstance; rfl

/-- Order mode of `OrbitalDecisionLockedInstance.toOrbitalInstance` is `.free`. -/
theorem OrbitalDecisionLockedInstance.toOrbitalInstance_orderMode
    (I : OrbitalDecisionLockedInstance) (hwf : I.IsWellFormed) :
    (I.toOrbitalInstance hwf).orderMode = .free := by
  unfold OrbitalDecisionLockedInstance.toOrbitalInstance; rfl

/-- Anchor mode of `OrbitalDecisionLockedInstance.toOrbitalInstance`. -/
theorem OrbitalDecisionLockedInstance.toOrbitalInstance_anchorMode
    (I : OrbitalDecisionLockedInstance) (hwf : I.IsWellFormed) :
    (I.toOrbitalInstance hwf).anchorMode = .nonUniformLocked
      (fun j => (I.features[j].anchorNum : ℝ) / (I.features[j].anchorDen : ℝ))
      (fun j => by positivity)
      (fun j => by
        have hf := hwf.2.2 I.features[j] (List.getElem_mem j.isLt)
        exact (div_le_one (Nat.cast_pos.mpr hf.2.2.2.1)).mpr (by exact_mod_cast hf.2.2.2.2)) := by
  unfold OrbitalDecisionLockedInstance.toOrbitalInstance; rfl

/-- Decision language for `C^free O^free S_≢ A_≡^free`: well-formed instances admitting a
crossing-free orbital labeling of total leader length at most `budget`. -/
def OrbitalDecisionUniformFree : Set OrbitalDecisionInstance :=
  { I | ∃ hwf : I.IsWellFormed,
      ∃ L : RawLabeling (I.toOrbitalInstance hwf .uniformFree),
        IsValidLabeling (I.toOrbitalInstance hwf .uniformFree) L ∧
        L.totalLength ≤ (I.budget : ℝ) }

/-- Membership characterization for `OrbitalDecisionUniformFree`. -/
theorem mem_orbitalDecisionUniformFree_iff (I : OrbitalDecisionInstance) :
    I ∈ OrbitalDecisionUniformFree ↔
      ∃ hwf : I.IsWellFormed,
        ∃ L : RawLabeling (I.toOrbitalInstance hwf .uniformFree),
          IsValidLabeling (I.toOrbitalInstance hwf .uniformFree) L ∧
          L.totalLength ≤ (I.budget : ℝ) := by
  unfold OrbitalDecisionUniformFree; rfl

/-- Decision language for `C^free O^free S_≢ A_≡^locked` at any fixed uniform anchor ratio
`ρ ∈ [0, 1]`. -/
def OrbitalDecisionUniformLocked (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Set OrbitalDecisionInstance :=
  { I | ∃ hwf : I.IsWellFormed,
      ∃ L : RawLabeling (I.toOrbitalInstance hwf (.uniformLocked ρ hρ0 hρ1)),
        IsValidLabeling (I.toOrbitalInstance hwf (.uniformLocked ρ hρ0 hρ1)) L ∧
        L.totalLength ≤ (I.budget : ℝ) }

/-- Membership characterization for `OrbitalDecisionUniformLocked`. -/
theorem mem_orbitalDecisionUniformLocked_iff (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (I : OrbitalDecisionInstance) :
    I ∈ OrbitalDecisionUniformLocked ρ hρ0 hρ1 ↔
      ∃ hwf : I.IsWellFormed,
        ∃ L : RawLabeling (I.toOrbitalInstance hwf (.uniformLocked ρ hρ0 hρ1)),
          IsValidLabeling (I.toOrbitalInstance hwf (.uniformLocked ρ hρ0 hρ1)) L ∧
          L.totalLength ≤ (I.budget : ℝ) := by
  unfold OrbitalDecisionUniformLocked; rfl

/-- Decision language for `C^free O^free S_≢ A_≢^locked`. -/
def OrbitalDecisionNonUniformLocked : Set OrbitalDecisionLockedInstance :=
  { I | ∃ hwf : I.IsWellFormed,
      ∃ L : RawLabeling (I.toOrbitalInstance hwf),
        IsValidLabeling (I.toOrbitalInstance hwf) L ∧
        L.totalLength ≤ (I.budget : ℝ) }

/-- Membership characterization for `OrbitalDecisionNonUniformLocked`. -/
theorem mem_orbitalDecisionNonUniformLocked_iff (I : OrbitalDecisionLockedInstance) :
    I ∈ OrbitalDecisionNonUniformLocked ↔
      ∃ hwf : I.IsWellFormed,
        ∃ L : RawLabeling (I.toOrbitalInstance hwf),
          IsValidLabeling (I.toOrbitalInstance hwf) L ∧
          L.totalLength ≤ (I.budget : ℝ) := by
  unfold OrbitalDecisionNonUniformLocked; rfl

/-! ### Polynomial-Time Reductions from `Partition` -/

/-- Filter out zero entries (which do not affect `Partition` membership). -/
def nonzeroEntries (l : List ℕ) : List ℕ :=
  l.filter fun w => !decide (w ≤ 0)

/-- Formula for `nonzeroEntries`. -/
theorem nonzeroEntries_eq (l : List ℕ) :
    nonzeroEntries l = l.filter fun w => !decide (w ≤ 0) := by
  unfold nonzeroEntries; rfl

/-- Filtering zero entries preserves `Partition` membership. -/
theorem nonzeroEntries_mem_Partition_iff (l : List ℕ) :
    nonzeroEntries l ∈ Partition ↔ l ∈ Partition := by
  have hsum_filt : ∀ xs : List ℕ, (xs.filter fun w => !decide (w ≤ 0)).sum = xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons a rest ih =>
      by_cases ha : a = 0
      · subst ha
        simp only [List.filter_cons, Nat.le_refl, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, List.sum_cons, zero_add]
        exact ih
      · have hpos : ¬ a ≤ 0 := by omega
        simp only [List.filter_cons, hpos, decide_false, Bool.not_false, ↓reduceIte,
          List.sum_cons]
        omega
  rw [mem_Partition_iff_sublist, mem_Partition_iff_sublist]
  constructor
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s, hs.trans (List.filter_sublist), ?_⟩
    rwa [nonzeroEntries, hsum_filt l] at hsum
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s.filter fun w => !decide (w ≤ 0), hs.filter _, ?_⟩
    rw [nonzeroEntries, hsum_filt s, hsum_filt l]
    exact hsum

/-- Pure-integer polynomial-time reduction from `Cslib.Complexity.Partition` (`List ℕ`) to
`OrbitalDecisionInstance`:
for `l' := nonzeroEntries l`, `n := l'.length`, `S := l'.sum`, `N := n + 1`, `M := 8 N²`,
sets `R := M (S + 2)`, places `p_U = (0, 6 N² (S + 2))` (weight `1`),
`p_D = (0, -(6 N² (S + 2) + 1))` (weight `1`), and inner features `(0, i + 1)` (weight `l'[i]`),
with budget `L_radial + 2 M`. -/
def partitionToOrbital (l : List ℕ) : OrbitalDecisionInstance :=
  let l' := nonzeroEntries l
  let n := l'.length
  let S := l'.sum
  let N := n + 1
  let M := 8 * N * N
  let R := M * (S + 2)
  let rU := 6 * N * N * (S + 2)
  let rD := rU + 1
  let innerFeats := l'.zipIdx.map fun p =>
    OrbitalFeatureInput.mk 0 ((p.2 + 1 : ℕ) : ℤ) p.1
  let pU := OrbitalFeatureInput.mk 0 (rU : ℤ) 1
  let pD := OrbitalFeatureInput.mk 0 (-(rD : ℤ)) 1
  let sumInner := (l'.zipIdx.map fun p => p.2 + 1).sum
  let Lradial := (n + 2) * R - (rU + rD + sumInner)
  ⟨R, pU :: pD :: innerFeats, Lradial + 2 * M⟩

/-- Disk radius of `partitionToOrbital l`. -/
theorem partitionToOrbital_radius (l : List ℕ) :
    (partitionToOrbital l).radius =
      8 * ((nonzeroEntries l).length + 1) * ((nonzeroEntries l).length + 1) *
        ((nonzeroEntries l).sum + 2) := by
  unfold partitionToOrbital; rfl

/-- Feature list of `partitionToOrbital l`. -/
theorem partitionToOrbital_features (l : List ℕ) :
    (partitionToOrbital l).features =
      let l' := nonzeroEntries l
      let N := l'.length + 1
      let rU := 6 * N * N * (l'.sum + 2)
      OrbitalFeatureInput.mk 0 (rU : ℤ) 1 ::
      OrbitalFeatureInput.mk 0 (-((rU + 1 : ℕ) : ℤ)) 1 ::
      l'.zipIdx.map fun p => OrbitalFeatureInput.mk 0 ((p.2 + 1 : ℕ) : ℤ) p.1 := by
  unfold partitionToOrbital; rfl

/-- Feature count of `partitionToOrbital l`. -/
theorem partitionToOrbital_features_length (l : List ℕ) :
    (partitionToOrbital l).features.length = (nonzeroEntries l).length + 2 := by
  rw [partitionToOrbital_features]
  simp

/-- Length budget of `partitionToOrbital l`. -/
theorem partitionToOrbital_budget (l : List ℕ) :
    (partitionToOrbital l).budget =
      let l' := nonzeroEntries l
      let n := l'.length
      let S := l'.sum
      let N := n + 1
      let M := 8 * N * N
      let R := M * (S + 2)
      let rU := 6 * N * N * (S + 2)
      let rD := rU + 1
      let sumInner := (l'.zipIdx.map fun p => p.2 + 1).sum
      (n + 2) * R - (rU + rD + sumInner) + 2 * M := by
  unfold partitionToOrbital; rfl

/-- Pure-integer polynomial-time reduction from `Cslib.Complexity.Partition` to
`OrbitalDecisionLockedInstance`, assigning every feature the locked midpoint anchor `1 / 2`. -/
def partitionToOrbitalLocked (l : List ℕ) : OrbitalDecisionLockedInstance :=
  let I := partitionToOrbital l
  ⟨I.radius, I.features.map fun f =>
    OrbitalLockedFeatureInput.mk f.x f.y f.labelWeight 1 2, I.budget⟩

/-- Radius of `partitionToOrbitalLocked l`. -/
theorem partitionToOrbitalLocked_radius (l : List ℕ) :
    (partitionToOrbitalLocked l).radius = (partitionToOrbital l).radius := by
  unfold partitionToOrbitalLocked; rfl

/-- Feature list of `partitionToOrbitalLocked l`. -/
theorem partitionToOrbitalLocked_features (l : List ℕ) :
    (partitionToOrbitalLocked l).features =
      (partitionToOrbital l).features.map fun f =>
        OrbitalLockedFeatureInput.mk f.x f.y f.labelWeight 1 2 := by
  unfold partitionToOrbitalLocked; rfl

/-- Budget of `partitionToOrbitalLocked l`. -/
theorem partitionToOrbitalLocked_budget (l : List ℕ) :
    (partitionToOrbitalLocked l).budget = (partitionToOrbital l).budget := by
  unfold partitionToOrbitalLocked; rfl

private lemma computableInPolyTime_nonzeroEntries :
    ComputableInPolyTime nonzeroEntries (encList encNat) (encList encNat) := by
  unfold nonzeroEntries
  have hpred : ComputableInPolyTime (fun w : ℕ => !decide (w ≤ 0)) encNat encBool := by
    have hle : ComputableInPolyTime (fun w : ℕ => decide (w ≤ 0)) encNat encBool :=
      binary_le' id' (const 0)
    exact bool_not.comp hle
  exact filter hpred

private lemma computableInPolyTime_mkFeature {γ : Type} {encIn : γ ↪ List Bool}
    {fx fy : γ → ℤ} {fw : γ → ℕ}
    (hfx : ComputableInPolyTime fx encIn encIntBin)
    (hfy : ComputableInPolyTime fy encIn encIntBin)
    (hfw : ComputableInPolyTime fw encIn encNat) :
    ComputableInPolyTime (fun a => OrbitalFeatureInput.mk (fx a) (fy a) (fw a))
      encIn encOrbitalFeature :=
  (hfx.prod (hfy.prod hfw)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_mkDecision {γ : Type} {encIn : γ ↪ List Bool}
    {fR : γ → ℕ} {fF : γ → List OrbitalFeatureInput} {fB : γ → ℕ}
    (hR : ComputableInPolyTime fR encIn encNat)
    (hF : ComputableInPolyTime fF encIn (encList encOrbitalFeature))
    (hB : ComputableInPolyTime fB encIn encNat) :
    ComputableInPolyTime (fun a => OrbitalDecisionInstance.mk (fR a) (fF a) (fB a))
      encIn encOrbitalDecisionInstance :=
  (hR.prod (hF.prod hB)).of_enc_eq fun _ => rfl

/-- `partitionToOrbital` is computable in polynomial time under standard binary encodings. -/
theorem computableInPolyTime_partitionToOrbital :
    ComputableInPolyTime partitionToOrbital (encList encNat) encOrbitalDecisionInstance := by
  have hl' := computableInPolyTime_nonzeroEntries
  have hn := unary_to_binary.comp ((length encNat).comp hl')
  have hS := binary_sum.comp hl'
  have hN := binary_add' hn (const 1)
  have hM := binary_mul' (binary_mul' (const 8) hN) hN
  have hS2 := binary_add' hS (const 2)
  have hR := binary_mul' hM hS2
  have hrU := binary_mul' (binary_mul' (binary_mul' (const 6) hN) hN) hS2
  have hrD := binary_add' hrU (const 1)
  have hzip := (zipIdx encNat).comp hl'
  have hidx_bin : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 + 1)
      (encPair encNat encUnary) encNat :=
    binary_add' (unary_to_binary.comp (snd encNat encUnary)) (const 1)
  have hinner_step := computableInPolyTime_mkFeature (const 0)
    (intBin_natCast.comp hidx_bin) (fst encNat encUnary)
  have hinner := (map hinner_step).comp hzip
  have hpU := computableInPolyTime_mkFeature (const 0) (intBin_natCast.comp hrU) (const 1)
  have hpD := computableInPolyTime_mkFeature (const 0)
    (intBin_neg.comp (intBin_natCast.comp hrD)) (const 1)
  have hfeats := (cons encOrbitalFeature).comp
    (hpU.prod ((cons encOrbitalFeature).comp (hpD.prod hinner)))
  have hsumInner := binary_sum.comp ((map hidx_bin).comp hzip)
  have hLrad := binary_sub' (binary_mul' (binary_add' hn (const 2)) hR)
    (binary_add' (binary_add' hrU hrD) hsumInner)
  have hbud := binary_add' hLrad (binary_mul' (const 2) hM)
  exact (computableInPolyTime_mkDecision hR hfeats hbud).of_enc_eq fun l =>
    congrArg encOrbitalDecisionInstance (by unfold partitionToOrbital; rfl)

/-- `partitionToOrbitalLocked` is computable in polynomial time under standard binary encodings. -/
theorem computableInPolyTime_partitionToOrbitalLocked :
    ComputableInPolyTime partitionToOrbitalLocked
      (encList encNat) encOrbitalDecisionLockedInstance := by
  have hbase := computableInPolyTime_partitionToOrbital
  have hdecTuple : ComputableInPolyTime
      (fun I : OrbitalDecisionInstance => (I.radius, (I.features, I.budget)))
      encOrbitalDecisionInstance (encPair encNat (encPair (encList encOrbitalFeature) encNat)) :=
    (id' (encIn := encOrbitalDecisionInstance)).of_enc_eq fun _ => rfl
  have hdecR : ComputableInPolyTime OrbitalDecisionInstance.radius
      encOrbitalDecisionInstance encNat :=
    (fst encNat _).comp hdecTuple
  have hdecF : ComputableInPolyTime OrbitalDecisionInstance.features
      encOrbitalDecisionInstance (encList encOrbitalFeature) :=
    ((fst (encList encOrbitalFeature) encNat).comp (snd encNat _)).comp hdecTuple
  have hdecB : ComputableInPolyTime OrbitalDecisionInstance.budget
      encOrbitalDecisionInstance encNat :=
    ((snd (encList encOrbitalFeature) encNat).comp (snd encNat _)).comp hdecTuple
  have hfTuple : ComputableInPolyTime
      (fun f : OrbitalFeatureInput => (f.x, (f.y, f.labelWeight)))
      encOrbitalFeature (encPair encIntBin (encPair encIntBin encNat)) :=
    (id' (encIn := encOrbitalFeature)).of_enc_eq fun _ => rfl
  have hfx : ComputableInPolyTime OrbitalFeatureInput.x encOrbitalFeature encIntBin :=
    (fst encIntBin _).comp hfTuple
  have hfy : ComputableInPolyTime OrbitalFeatureInput.y encOrbitalFeature encIntBin :=
    ((fst encIntBin encNat).comp (snd encIntBin _)).comp hfTuple
  have hfw : ComputableInPolyTime OrbitalFeatureInput.labelWeight encOrbitalFeature encNat :=
    ((snd encIntBin encNat).comp (snd encIntBin _)).comp hfTuple
  have hmapf : ComputableInPolyTime
      (fun f : OrbitalFeatureInput =>
        OrbitalLockedFeatureInput.mk f.x f.y f.labelWeight 1 2)
      encOrbitalFeature encOrbitalLockedFeature :=
    (hfx.prod (hfy.prod (hfw.prod ((const 1).prod (const 2))))).of_enc_eq fun _ => rfl
  have hR := hdecR.comp hbase
  have hF := (map hmapf).comp (hdecF.comp hbase)
  have hB := hdecB.comp hbase
  exact (hR.prod (hF.prod hB)).of_enc_eq fun _ => rfl

/-! ### Well-Formedness & Shared Structural Lemmas for the Reduction -/

/-- `partitionToOrbital l` is well-formed for every input list `l : List ℕ`. -/
theorem partitionToOrbital_wellFormed (l : List ℕ) :
    (partitionToOrbital l).IsWellFormed := by
  set l' := nonzeroEntries l
  set n := l'.length
  set S := l'.sum
  set N := n + 1
  set M := 8 * N * N
  set R := M * (S + 2)
  set rU := 6 * N * N * (S + 2)
  set rD := rU + 1
  have hN : 1 ≤ N := by omega
  have hNN : 1 ≤ N * N := Nat.mul_pos hN hN
  have hP_ge : 2 ≤ N * N * (S + 2) := by
    have : 2 ≤ S + 2 := by omega
    calc
      2 = 1 * 2 := by ring
      _ ≤ (N * N) * (S + 2) := Nat.mul_le_mul hNN this
  have hR_eq : (partitionToOrbital l).radius = R := partitionToOrbital_radius l
  have hR_pos : 0 < R := by
    have : R = 8 * (N * N * (S + 2)) := by dsimp only [R, M]; ring
    omega
  refine ⟨by rw [hR_eq]; exact hR_pos, by rw [partitionToOrbital_features_length]; omega, ?_⟩
  intro f hf
  rw [hR_eq]
  rw [partitionToOrbital_features] at hf
  simp only [List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | rfl | ⟨p, hp, rfl⟩
  · have hrU_pos : 0 < rU := by
      have : rU = 6 * (N * N * (S + 2)) := by dsimp only [rU]; ring
      omega
    have hrU_le : rU ≤ R := by
      have h1 : rU = 6 * (N * N * (S + 2)) := by dsimp only [rU]; ring
      have h2 : R = 8 * (N * N * (S + 2)) := by dsimp only [R, M]; ring
      omega
    refine ⟨Nat.one_pos, ?_, ?_⟩
    · simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_natCast]
      positivity
    · simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_natCast]
      have h : (rU : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrU_le
      nlinarith
  · have hrD_pos : 0 < rD := by omega
    have hrD_le : rD ≤ R := by
      have h1 : rD = 6 * (N * N * (S + 2)) + 1 := by dsimp only [rD, rU]; ring
      have h2 : R = 8 * (N * N * (S + 2)) := by dsimp only [R, M]; ring
      omega
    refine ⟨Nat.one_pos, ?_, ?_⟩
    · simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_neg, Int.cast_natCast,
        neg_sq]
      positivity
    · simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_neg, Int.cast_natCast,
        neg_sq]
      have h : (rD : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrD_le
      nlinarith
  · obtain ⟨idx, hidx, hpeq⟩ := List.mem_iff_getElem.mp hp
    rw [List.length_zipIdx] at hidx
    rw [List.getElem_zipIdx] at hpeq
    have hp1 : p.1 = l'[idx] := by rw [← hpeq]
    have hp2 : p.2 = idx := by rw [← hpeq]; simp
    have hp_mem : p.1 ∈ l' := hp1 ▸ List.getElem_mem hidx
    have hp_w : 0 < p.1 := by
      have h1 := (List.mem_filter.mp hp_mem).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le] at h1
      exact h1
    have hp_idx : p.2 < n := hp2 ▸ hidx
    have hp_le : p.2 + 1 ≤ R := by
      have h1 : p.2 + 1 ≤ N := by omega
      have h2 : N ≤ N * N := Nat.le_mul_of_pos_right N hN
      have h3 : N * N ≤ N * N * (S + 2) := Nat.le_mul_of_pos_right _ (by omega)
      have h4 : R = 8 * (N * N * (S + 2)) := by dsimp only [R, M]; ring
      omega
    refine ⟨hp_w, ?_, ?_⟩
    · simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_natCast]
      positivity
    · simp only [Int.cast_zero, zero_pow two_ne_zero, zero_add, Int.cast_natCast]
      have h : ((p.2 + 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast hp_le
      nlinarith

/-- `partitionToOrbitalLocked l` is well-formed for every input list `l : List ℕ`. -/
theorem partitionToOrbitalLocked_wellFormed (l : List ℕ) :
    (partitionToOrbitalLocked l).IsWellFormed := by
  have hwf := partitionToOrbital_wellFormed l
  refine ⟨hwf.1, by simpa [partitionToOrbitalLocked] using hwf.2.1, ?_⟩
  intro f hf
  simp only [partitionToOrbitalLocked, List.mem_map] at hf
  rcases hf with ⟨g, hg, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hwf.2.2 g hg
  exact ⟨h1, h2, h3, by dsimp only; omega, by dsimp only; omega⟩

/-- Principal argument of `(0, y)` for `y > 0` is `π / 2`. -/
theorem arg_of_zero_pos (y : ℝ) (hy : 0 < y) :
    Complex.arg ((0 : ℝ) + (y : ℝ) * Complex.I) = Real.pi / 2 := by
  rw [Complex.arg_eq_pi_div_two_iff]
  simp [hy]

/-- Principal argument of `(0, y)` for `y < 0` is `-π / 2`. -/
theorem arg_of_zero_neg (y : ℝ) (hy : y < 0) :
    Complex.arg ((0 : ℝ) + (y : ℝ) * Complex.I) = -(Real.pi / 2) := by
  rw [Complex.arg_eq_neg_pi_div_two_iff]
  simp [hy]

/-- Sum of `1 + index` over `l'.zipIdx` equals `∑ i : Fin l'.length, (i.val + 1)`. -/
theorem sum_zipIdx_succ (l' : List ℕ) :
    (l'.zipIdx.map fun p => p.2 + 1).sum = ∑ i : Fin l'.length, (i.val + 1) := by
  have h1 : (l'.zipIdx.map fun p => p.2 + 1) = List.ofFn fun i : Fin l'.length => i.val + 1 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [List.getElem_zipIdx]
  rw [h1, List.sum_ofFn]

/-- Elementary bound `∑ i : Fin n, (i.val + 1) ≤ n * n`. -/
theorem sum_inner_le_sq (n : ℕ) : ∑ i : Fin n, (i.val + 1) ≤ n * n := by
  calc
    ∑ i : Fin n, (i.val + 1) ≤ ∑ _ : Fin n, n := Finset.sum_le_sum fun i _ => i.isLt
    _ = n * n := by simp

/-- Total label weight of `partitionToOrbital l` equals `(nonzeroEntries l).sum + 2`. -/
theorem orbital_totalWeight_eq (l : List ℕ) :
    ((partitionToOrbital l).features.map (·.labelWeight)).sum = (nonzeroEntries l).sum + 2 := by
  unfold partitionToOrbital
  simp only [List.map_cons, List.sum_cons, List.map_map]
  have hmap : ((nonzeroEntries l).zipIdx.map
      (OrbitalFeatureInput.labelWeight ∘ fun p =>
        OrbitalFeatureInput.mk 0 ((p.2 + 1 : ℕ) : ℤ) p.1)) = nonzeroEntries l := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [List.getElem_zipIdx]
  rw [hmap]
  omega

end Papers.arxiv_2403_19052
