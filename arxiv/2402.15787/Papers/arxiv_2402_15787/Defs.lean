module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Günter Rote, Moritz Rüber, Morteza
   Saghafian, "Grid Peeling of Parabolas", arXiv:2402.15787 (v1),
   https://arxiv.org/abs/2402.15787v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Inv
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.LiminfLimsup

import Mathlib.Basic.Real.Pointwise

/-!
# Grid Peeling Definitions, Monotonicity, Average Speeds, and Triangle Sums

Foundational carriers and structural lemmas for grid peeling of convex curves and parabolas on
`ℤ × ℤ` and refined `1 / n` grids, average vertical speeds, parabolic profiles, the scaling
constant `c_g`, and coprime triangle vector sums.

## Main declarations

* `Papers.arxiv_2402_15787.intCastPoint`, `Papers.arxiv_2402_15787.IsUpwardClosed`,
  `Papers.arxiv_2402_15787.IsHullSaturated`, `Papers.arxiv_2402_15787.peelStep`,
  `Papers.arxiv_2402_15787.peelIter`: lattice embedding, upward-closedness, hull saturation,
  grid-peeling operators, monotonicity, and affine lattice equivariance.
* `Papers.arxiv_2402_15787.gridEpigraph`, `Papers.arxiv_2402_15787.peelHull`,
  `Papers.arxiv_2402_15787.peelCurve`, `Papers.arxiv_2402_15787.peelCurveFine`,
  `Papers.arxiv_2402_15787.lowerAvgSpeed`, `Papers.arxiv_2402_15787.upperAvgSpeed`,
  `Papers.arxiv_2402_15787.HasAverageSpeed`: peeled lower-envelope curves, `1 / n`-grid
  rescaling, and average vertical speeds.
* `Papers.arxiv_2402_15787.parabola`, `Papers.arxiv_2402_15787.parabolaACSF`,
  `Papers.arxiv_2402_15787.gridPeelingConst`, `Papers.arxiv_2402_15787.triangleVecSum`,
  `Papers.arxiv_2402_15787.primTriangleVecSum`: parabolic profiles, scaling constant `c_g`,
  and coprime triangle vector sums `U_t^α`, `R^α(u)`.

## Source correspondence

* `arXiv:2402.15787v1`, Section 1, Section 3
  (, average-speed definition, `U_t^α`), and Appendix B.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_15787

open Set
open scoped Pointwise

/-! ### 1. Lattice Points, Upward-Closed & Hull-Saturated Sets, and Grid Peeling -/

/-- Canonical embedding of an integer lattice point `(x, y) : ℤ × ℤ` into `ℝ × ℝ`. -/
def intCastPoint (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

theorem intCastPoint_def (p : ℤ × ℤ) : intCastPoint p = ((p.1 : ℝ), (p.2 : ℝ)) := by rfl
@[simp] theorem intCastPoint_fst (p : ℤ × ℤ) : (intCastPoint p).1 = (p.1 : ℝ) := by rfl
@[simp] theorem intCastPoint_snd (p : ℤ × ℤ) : (intCastPoint p).2 = (p.2 : ℝ) := by rfl

/-- The lattice-to-plane cast `intCastPoint` is injective. -/
theorem intCastPoint_injective : Function.Injective intCastPoint := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  rw [intCastPoint_def, intCastPoint_def, Prod.mk.injEq] at h
  exact Prod.ext (Int.cast_injective h.1) (Int.cast_injective h.2)

@[simp] theorem intCastPoint_inj {p q : ℤ × ℤ} : intCastPoint p = intCastPoint q ↔ p = q :=
  intCastPoint_injective.eq_iff

@[simp] theorem intCastPoint_zero : intCastPoint 0 = 0 := by ext <;> simp

theorem intCastPoint_add (p q : ℤ × ℤ) :
    intCastPoint (p + q) = intCastPoint p + intCastPoint q := by ext <;> simp

theorem intCastPoint_sub (p q : ℤ × ℤ) :
    intCastPoint (p - q) = intCastPoint p - intCastPoint q := by ext <;> simp

theorem intCastPoint_neg (p : ℤ × ℤ) : intCastPoint (-p) = -intCastPoint p := by ext <;> simp

/-- A subset `U ⊆ ℤ × ℤ` is upward closed if `(x, y) ∈ U` implies `(x, y + 1) ∈ U`. -/
def IsUpwardClosed (U : Set (ℤ × ℤ)) : Prop := ∀ p ∈ U, (p.1, p.2 + 1) ∈ U

theorem isUpwardClosed_def (U : Set (ℤ × ℤ)) :
    IsUpwardClosed U = ∀ p ∈ U, (p.1, p.2 + 1) ∈ U := by rfl

@[simp] theorem isUpwardClosed_iff {U : Set (ℤ × ℤ)} :
    IsUpwardClosed U ↔ ∀ p ∈ U, (p.1, p.2 + 1) ∈ U := by rfl

/-- Adding any natural number `k` vertically preserves membership in an upward-closed set. -/
theorem IsUpwardClosed.add_nat {U : Set (ℤ × ℤ)} (hU : IsUpwardClosed U) {p : ℤ × ℤ}
    (hp : p ∈ U) (k : ℕ) : (p.1, p.2 + (k : ℤ)) ∈ U := by
  rw [isUpwardClosed_iff] at hU
  induction k with
  | zero => simpa using hp
  | succ k ih => simpa [Nat.cast_add, add_assoc] using hU (p.1, p.2 + (k : ℤ)) ih

/-- Increasing the vertical coordinate preserves membership in an upward-closed set. -/
theorem IsUpwardClosed.mono_snd {U : Set (ℤ × ℤ)} (hU : IsUpwardClosed U) {x y₁ y₂ : ℤ}
    (h : (x, y₁) ∈ U) (hy : y₁ ≤ y₂) : (x, y₂) ∈ U := by
  have hnat := IsUpwardClosed.add_nat hU h (y₂ - y₁).toNat
  rwa [show y₁ + ((y₂ - y₁).toNat : ℤ) = y₂ by omega] at hnat

/-- A subset `U ⊆ ℤ × ℤ` is hull saturated if it contains every lattice point in its real convex
hull. -/
def IsHullSaturated (U : Set (ℤ × ℤ)) : Prop :=
  ∀ p : ℤ × ℤ, intCastPoint p ∈ convexHull ℝ (intCastPoint '' U) → p ∈ U

theorem isHullSaturated_def (U : Set (ℤ × ℤ)) :
    IsHullSaturated U =
      ∀ p : ℤ × ℤ, intCastPoint p ∈ convexHull ℝ (intCastPoint '' U) → p ∈ U := by rfl

@[simp] theorem isHullSaturated_iff {U : Set (ℤ × ℤ)} :
    IsHullSaturated U ↔
      ∀ p : ℤ × ℤ, intCastPoint p ∈ convexHull ℝ (intCastPoint '' U) → p ∈ U := by rfl

/-- One step of grid peeling removes all extreme points of `convexHull ℝ (intCastPoint '' U)`. -/
def peelStep (U : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  { p ∈ U | intCastPoint p ∉ (convexHull ℝ (intCastPoint '' U)).extremePoints ℝ }

theorem peelStep_def (U : Set (ℤ × ℤ)) :
    peelStep U =
      { p ∈ U | intCastPoint p ∉ (convexHull ℝ (intCastPoint '' U)).extremePoints ℝ } := by rfl

@[simp] theorem mem_peelStep {U : Set (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ peelStep U ↔
      p ∈ U ∧ intCastPoint p ∉ (convexHull ℝ (intCastPoint '' U)).extremePoints ℝ := by rfl

/-- One grid-peeling step always produces a subset of the input set. -/
theorem peelStep_subset (U : Set (ℤ × ℤ)) : peelStep U ⊆ U := fun _ hp ↦ (mem_peelStep.mp hp).1

/-- Result of `m` iterated grid-peeling steps applied to `U ⊆ ℤ × ℤ`. -/
def peelIter (m : ℕ) (U : Set (ℤ × ℤ)) : Set (ℤ × ℤ) := peelStep^[m] U

theorem peelIter_def (m : ℕ) (U : Set (ℤ × ℤ)) : peelIter m U = peelStep^[m] U := by rfl
@[simp] theorem peelIter_zero (U : Set (ℤ × ℤ)) : peelIter 0 U = U := by rfl

@[simp] theorem peelIter_succ (m : ℕ) (U : Set (ℤ × ℤ)) :
    peelIter (m + 1) U = peelIter m (peelStep U) := by
  exact Function.iterate_succ_apply peelStep m U

theorem peelIter_succ_right (m : ℕ) (U : Set (ℤ × ℤ)) :
    peelIter (m + 1) U = peelStep (peelIter m U) := by
  exact Function.iterate_succ_apply' peelStep m U

theorem peelIter_add (m k : ℕ) (U : Set (ℤ × ℤ)) :
    peelIter (m + k) U = peelIter m (peelIter k U) := by
  exact Function.iterate_add_apply peelStep m k U

/-- Iterated grid peeling produces a subset of the initial lattice set. -/
theorem peelIter_subset (m : ℕ) (U : Set (ℤ × ℤ)) : peelIter m U ⊆ U := by
  induction m generalizing U with
  | zero => simp
  | succ m ih => simpa using (ih (peelStep U)).trans (peelStep_subset U)

/-- Inclusion monotonicity of a single grid-peeling step. -/
theorem peelStep_mono {U U' : Set (ℤ × ℤ)} (hUU' : U ⊆ U') : peelStep U ⊆ peelStep U' := by
  intro p hp
  obtain ⟨hpU, hpExt⟩ := mem_peelStep.mp hp
  refine mem_peelStep.mpr ⟨hUU' hpU, fun hpExt' ↦ hpExt ?_⟩
  exact inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono (image_mono hUU'))
    ⟨subset_convexHull ℝ _ ⟨p, hpU, rfl⟩, hpExt'⟩

/-- Inclusion monotonicity of `m` grid-peeling steps. -/
theorem peelIter_mono {U U' : Set (ℤ × ℤ)} (m : ℕ) (hUU' : U ⊆ U') :
    peelIter m U ⊆ peelIter m U' := by
  induction m generalizing U U' with
  | zero => simpa using hUU'
  | succ m ih => simpa using ih (peelStep_mono hUU')

/-- Shifting any `p ∈ U` vertically by `1` in an upward-closed set lands in `peelStep U`. -/
theorem IsUpwardClosed.add_one_mem_peelStep {U : Set (ℤ × ℤ)} (hU : IsUpwardClosed U)
    {p : ℤ × ℤ} (hp : p ∈ U) : (p.1, p.2 + 1) ∈ peelStep U := by
  have hp1 : (p.1, p.2 + 1) ∈ U := isUpwardClosed_iff.mp hU p hp
  have hp2 : (p.1, p.2 + 2) ∈ U := by
    simpa [add_assoc] using isUpwardClosed_iff.mp hU (p.1, p.2 + 1) hp1
  refine mem_peelStep.mpr ⟨hp1, fun hExt ↦ ?_⟩
  have h0 : intCastPoint p ∈ convexHull ℝ (intCastPoint '' U) :=
    subset_convexHull ℝ _ ⟨p, hp, rfl⟩
  have h2 : intCastPoint (p.1, p.2 + 2) ∈ convexHull ℝ (intCastPoint '' U) :=
    subset_convexHull ℝ _ ⟨(p.1, p.2 + 2), hp2, rfl⟩
  have hseg : intCastPoint (p.1, p.2 + 1) ∈
      openSegment ℝ (intCastPoint p) (intCastPoint (p.1, p.2 + 2)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> (simp; ring)
  have hsnd := congrArg Prod.snd ((mem_extremePoints_iff_left.mp hExt).2 _ h0 _ h2 hseg)
  simp at hsnd

/-- Upward-closedness is preserved by one grid-peeling step. -/
theorem isUpwardClosed_peelStep {U : Set (ℤ × ℤ)} (hU : IsUpwardClosed U) :
    IsUpwardClosed (peelStep U) := by
  rw [isUpwardClosed_iff]
  exact fun _ hp ↦ IsUpwardClosed.add_one_mem_peelStep hU (mem_peelStep.mp hp).1

/-- Upward-closed monotonicity of grid peeling: for upward-closed `U ⊆ U'`, one peeling step
preserves inclusion and upward-closedness of both sets. -/
theorem peelStep_mono_and_isUpwardClosed {U U' : Set (ℤ × ℤ)} (hU : IsUpwardClosed U)
    (hU' : IsUpwardClosed U') (hUU' : U ⊆ U') :
    peelStep U ⊆ peelStep U' ∧ IsUpwardClosed (peelStep U) ∧ IsUpwardClosed (peelStep U') :=
  ⟨peelStep_mono hUU', isUpwardClosed_peelStep hU, isUpwardClosed_peelStep hU'⟩

/-- Upward-closedness is preserved by `m` grid-peeling steps. -/
theorem isUpwardClosed_peelIter {U : Set (ℤ × ℤ)} (hU : IsUpwardClosed U) (m : ℕ) :
    IsUpwardClosed (peelIter m U) := by
  induction m generalizing U with
  | zero => simpa using hU
  | succ m ih => simpa using ih (isUpwardClosed_peelStep hU)

/-- Shifting `p ∈ U` vertically by `m` units lands in `peelIter m U` when `U` is upward closed. -/
theorem IsUpwardClosed.add_nat_mem_peelIter {U : Set (ℤ × ℤ)} (hU : IsUpwardClosed U)
    {p : ℤ × ℤ} (hp : p ∈ U) (m : ℕ) : (p.1, p.2 + (m : ℤ)) ∈ peelIter m U := by
  induction m generalizing p with
  | zero => simpa using hp
  | succ m ih =>
    rw [peelIter_succ_right]
    have hstep := IsUpwardClosed.add_one_mem_peelStep (isUpwardClosed_peelIter hU m) (ih hp)
    simpa [Nat.cast_add, add_assoc] using hstep

/-- Lattice convex-hull saturation is preserved by one grid-peeling step. -/
theorem isHullSaturated_peelStep {U : Set (ℤ × ℤ)} (hU : IsHullSaturated U) :
    IsHullSaturated (peelStep U) := by
  rw [isHullSaturated_iff] at hU ⊢
  intro q hq
  have hqHull : intCastPoint q ∈ convexHull ℝ (intCastPoint '' U) :=
    convexHull_mono (image_mono (peelStep_subset U)) hq
  refine mem_peelStep.mpr ⟨hU q hqHull, fun hqExt ↦ ?_⟩
  let C : Set (ℝ × ℝ) := convexHull ℝ (intCastPoint '' U)
  have hNotMem : intCastPoint q ∉ convexHull ℝ (C \ {intCastPoint q}) :=
    (((convex_convexHull ℝ (intCastPoint '' U)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff).mp
      hqExt).2
  have hSub : intCastPoint '' peelStep U ⊆ C \ {intCastPoint q} := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨subset_convexHull ℝ _ ⟨r, (mem_peelStep.mp hr).1, rfl⟩, ?_⟩
    rw [mem_singleton_iff, intCastPoint_inj]
    rintro rfl
    exact (mem_peelStep.mp hr).2 hqExt
  exact hNotMem (convexHull_mono hSub hq)

/-- Lattice convex-hull saturation is preserved by `m` grid-peeling steps. -/
theorem isHullSaturated_peelIter {U : Set (ℤ × ℤ)} (hU : IsHullSaturated U) (m : ℕ) :
    IsHullSaturated (peelIter m U) := by
  induction m generalizing U with
  | zero => simpa using hU
  | succ m ih => simpa using ih (isHullSaturated_peelStep hU)

private theorem affineEquiv_image_extremePoints (eℝ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ))
    (S : Set (ℝ × ℝ)) : eℝ '' S.extremePoints ℝ = (eℝ '' S).extremePoints ℝ := by
  have hcoe : (eℝ.toAffineMap : (ℝ × ℝ) → (ℝ × ℝ)) = eℝ := rfl
  have hseg (a b z : ℝ × ℝ) :
      eℝ z ∈ openSegment ℝ (eℝ a) (eℝ b) ↔ z ∈ openSegment ℝ a b := by
    rw [← hcoe, ← image_openSegment ℝ eℝ.toAffineMap, hcoe, eℝ.injective.mem_set_image]
  ext y
  obtain ⟨x, rfl⟩ := eℝ.surjective y
  rw [eℝ.injective.mem_set_image, mem_extremePoints_iff_left, mem_extremePoints_iff_left,
    eℝ.injective.mem_set_image]
  refine and_congr_right fun _ ↦ ⟨fun hx a ha b hb hab ↦ ?_, fun hx a ha b hb hab ↦ ?_⟩
  · obtain ⟨a₀, ha₀, rfl⟩ := ha
    obtain ⟨b₀, hb₀, rfl⟩ := hb
    exact congrArg eℝ (hx a₀ ha₀ b₀ hb₀ ((hseg a₀ b₀ x).mp hab))
  · exact eℝ.injective (hx (eℝ a) ⟨a, ha, rfl⟩ (eℝ b) ⟨b, hb, rfl⟩ ((hseg a b x).mpr hab))

/-- Equivariance of `peelStep` under a lattice bijection `e` extending to `eℝ`. -/
theorem peelStep_image_equiv {e : (ℤ × ℤ) ≃ (ℤ × ℤ)} {eℝ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)}
    (he : ∀ p : ℤ × ℤ, intCastPoint (e p) = eℝ (intCastPoint p)) (U : Set (ℤ × ℤ)) :
    peelStep (e '' U) = e '' peelStep U := by
  have hcoe : (eℝ.toAffineMap : (ℝ × ℝ) → (ℝ × ℝ)) = eℝ := rfl
  have himg : intCastPoint '' (e '' U) = eℝ '' (intCastPoint '' U) := by
    rw [← image_comp, ← image_comp]
    exact image_congr fun p _ ↦ he p
  have hhull : convexHull ℝ (intCastPoint '' (e '' U)) =
      eℝ '' convexHull ℝ (intCastPoint '' U) := by
    rw [himg, ← hcoe, ← eℝ.toAffineMap.image_convexHull]
  ext q
  obtain ⟨p, rfl⟩ := e.surjective q
  simp only [mem_peelStep, e.injective.mem_set_image, hhull, ← affineEquiv_image_extremePoints,
    he p, eℝ.injective.mem_set_image]

/-- Equivariance of `peelIter` under a lattice bijection `e` extending to `eℝ`. -/
theorem peelIter_image_equiv {e : (ℤ × ℤ) ≃ (ℤ × ℤ)} {eℝ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)}
    (he : ∀ p : ℤ × ℤ, intCastPoint (e p) = eℝ (intCastPoint p)) (m : ℕ) (U : Set (ℤ × ℤ)) :
    peelIter m (e '' U) = e '' peelIter m U := by
  induction m generalizing U with
  | zero => simp
  | succ m ih => rw [peelIter_succ, peelStep_image_equiv he, ih, ← peelIter_succ]

/-- Lattice translation equivariance of one grid-peeling step. -/
theorem peelStep_image_add_right (v : ℤ × ℤ) (U : Set (ℤ × ℤ)) :
    peelStep ((fun p ↦ p + v) '' U) = (fun p ↦ p + v) '' peelStep U := by
  refine peelStep_image_equiv (e := Equiv.addRight v)
    (eℝ := AffineEquiv.constVAdd ℝ (ℝ × ℝ) (intCastPoint v)) (fun p ↦ ?_) U
  simp [intCastPoint_add, add_comm]

/-- Lattice translation equivariance of `m` grid-peeling steps. -/
theorem peelIter_image_add_right (m : ℕ) (v : ℤ × ℤ) (U : Set (ℤ × ℤ)) :
    peelIter m ((fun p ↦ p + v) '' U) = (fun p ↦ p + v) '' peelIter m U := by
  refine peelIter_image_equiv (e := Equiv.addRight v)
    (eℝ := AffineEquiv.constVAdd ℝ (ℝ × ℝ) (intCastPoint v)) (fun p ↦ ?_) m U
  simp [intCastPoint_add, add_comm]

/-- Horizontal reflection equivariance of one grid-peeling step. -/
theorem peelStep_image_neg_fst (U : Set (ℤ × ℤ)) :
    peelStep ((fun p : ℤ × ℤ ↦ (-p.1, p.2)) '' U) =
      (fun p : ℤ × ℤ ↦ (-p.1, p.2)) '' peelStep U := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun p ↦ (-p.1, p.2), invFun := fun p ↦ (-p.1, p.2),
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q ↦ (-q.1, q.2), invFun := fun q ↦ (-q.1, q.2),
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext <;> simp; ring,
      map_smul' := fun c ⟨_, _⟩ ↦ by ext <;> simp,
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  refine peelStep_image_equiv (e := e) (eℝ := L.toAffineEquiv) (fun ⟨_, _⟩ ↦ ?_) U
  ext <;> simp [e, L]

/-- Horizontal reflection equivariance of `m` grid-peeling steps. -/
theorem peelIter_image_neg_fst (m : ℕ) (U : Set (ℤ × ℤ)) :
    peelIter m ((fun p : ℤ × ℤ ↦ (-p.1, p.2)) '' U) =
      (fun p : ℤ × ℤ ↦ (-p.1, p.2)) '' peelIter m U := by
  induction m generalizing U with
  | zero => simp
  | succ m ih => rw [peelIter_succ, peelStep_image_neg_fst, ih, ← peelIter_succ]

/-! ### 2. Convex Curves, Peeled Lower-Envelope Curves, `1 / n`-Grid Peeling & Average Speeds -/

/-- Integer lattice epigraph of a real function `g : ℝ → ℝ`. -/
def gridEpigraph (g : ℝ → ℝ) : Set (ℤ × ℤ) := { p : ℤ × ℤ | g (p.1 : ℝ) ≤ (p.2 : ℝ) }

theorem gridEpigraph_def (g : ℝ → ℝ) :
    gridEpigraph g = { p : ℤ × ℤ | g (p.1 : ℝ) ≤ (p.2 : ℝ) } := by rfl

@[simp] theorem mem_gridEpigraph {g : ℝ → ℝ} {p : ℤ × ℤ} :
    p ∈ gridEpigraph g ↔ g (p.1 : ℝ) ≤ (p.2 : ℝ) := by rfl

/-- The integer lattice epigraph of any `g : ℝ → ℝ` is upward closed. -/
theorem isUpwardClosed_gridEpigraph (g : ℝ → ℝ) : IsUpwardClosed (gridEpigraph g) := by
  rw [isUpwardClosed_iff]
  intro p hp
  rw [mem_gridEpigraph] at hp ⊢
  push_cast
  linarith

/-- If `g` is convex on `ℝ`, then `gridEpigraph g` is lattice convex-hull saturated. -/
theorem isHullSaturated_gridEpigraph {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) :
    IsHullSaturated (gridEpigraph g) := by
  rw [isHullSaturated_iff]
  intro p hp
  have hSub : intCastPoint '' gridEpigraph g ⊆
      { q : ℝ × ℝ | q.1 ∈ (univ : Set ℝ) ∧ g q.1 ≤ q.2 } := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨mem_univ _, mem_gridEpigraph.mp hr⟩
  exact mem_gridEpigraph.mpr (convexHull_min hSub hg.convex_epigraph hp).2

/-- Real convex hull of the `m`-th peeled integer epigraph of `g`. -/
def peelHull (m : ℕ) (g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (intCastPoint '' peelIter m (gridEpigraph g))

theorem peelHull_def (m : ℕ) (g : ℝ → ℝ) :
    peelHull m g = convexHull ℝ (intCastPoint '' peelIter m (gridEpigraph g)) := by rfl

/-- The `m`-th peeled hull `peelHull m g` is convex in `ℝ × ℝ`. -/
theorem convex_peelHull (m : ℕ) (g : ℝ → ℝ) : Convex ℝ (peelHull m g) := by
  rw [peelHull_def]
  exact convex_convexHull ℝ _

/-- For convex `g`, every point of `peelHull m g` lies in the real epigraph of `g`. -/
theorem peelHull_subset_epigraph {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (m : ℕ) :
    peelHull m g ⊆ { q : ℝ × ℝ | g q.1 ≤ q.2 } := by
  rw [peelHull_def]
  intro q hq
  have hSub : intCastPoint '' peelIter m (gridEpigraph g) ⊆
      { r : ℝ × ℝ | r.1 ∈ (univ : Set ℝ) ∧ g r.1 ≤ r.2 } := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_univ _, mem_gridEpigraph.mp (peelIter_subset m (gridEpigraph g) hp)⟩
  exact (convexHull_min hSub hg.convex_epigraph hq).2

/-- Every vertical line `X = x` meets `peelHull m g`. -/
theorem nonempty_fiber_peelHull (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    { y : ℝ | (x, y) ∈ peelHull m g }.Nonempty := by
  let k : ℤ := ⌊x⌋
  let y₀ : ℤ := max ⌈g (k : ℝ)⌉ ⌈g ((k + 1 : ℤ) : ℝ)⌉
  have hk0 : (k, y₀) ∈ gridEpigraph g :=
    mem_gridEpigraph.mpr ((Int.le_ceil _).trans (by exact_mod_cast le_max_left _ _))
  have hk1 : (k + 1, y₀) ∈ gridEpigraph g :=
    mem_gridEpigraph.mpr ((Int.le_ceil _).trans (by exact_mod_cast le_max_right _ _))
  have hm0 : intCastPoint (k, y₀ + (m : ℤ)) ∈ peelHull m g := by
    rw [peelHull_def]
    exact subset_convexHull ℝ _
      ⟨_, IsUpwardClosed.add_nat_mem_peelIter (isUpwardClosed_gridEpigraph g) hk0 m, rfl⟩
  have hm1 : intCastPoint (k + 1, y₀ + (m : ℤ)) ∈ peelHull m g := by
    rw [peelHull_def]
    exact subset_convexHull ℝ _
      ⟨_, IsUpwardClosed.add_nat_mem_peelIter (isUpwardClosed_gridEpigraph g) hk1 m, rfl⟩
  refine ⟨((y₀ + (m : ℤ) : ℤ) : ℝ), ?_⟩
  have hkx : (k : ℝ) ≤ x := Int.floor_le x
  have hxk1 : x ≤ (k : ℝ) + 1 := (Int.lt_floor_add_one x).le
  have hconv := (convex_peelHull m g) hm0 hm1 (a := (k : ℝ) + 1 - x) (b := x - (k : ℝ))
    (by linarith) (by linarith) (by ring)
  have heq : ((k : ℝ) + 1 - x) • intCastPoint (k, y₀ + (m : ℤ)) +
      (x - (k : ℝ)) • intCastPoint (k + 1, y₀ + (m : ℤ)) =
      (x, ((y₀ + (m : ℤ) : ℤ) : ℝ)) := by ext <;> simp <;> ring
  rwa [heq] at hconv

/-- For convex `g`, every vertical fiber of `peelHull m g` is bounded below by `g x`. -/
theorem bddBelow_fiber_peelHull {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (m : ℕ) (x : ℝ) :
    BddBelow { y : ℝ | (x, y) ∈ peelHull m g } :=
  ⟨g x, fun _ hy ↦ peelHull_subset_epigraph hg m hy⟩

/-- Lower-envelope convex curve obtained after `m` unit-grid peeling steps applied to `g`. -/
noncomputable def peelCurve (m : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf { y : ℝ | (x, y) ∈ peelHull m g }

theorem peelCurve_def (m : ℕ) (g : ℝ → ℝ) :
    peelCurve m g = fun x : ℝ ↦ sInf { y : ℝ | (x, y) ∈ peelHull m g } := by rfl

theorem peelCurve_apply (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    peelCurve m g x = sInf { y : ℝ | (x, y) ∈ peelHull m g } := by rfl

/-- For convex `g`, the peeled curve `peelCurve m g` lies everywhere on or above `g`. -/
theorem le_peelCurve {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (m : ℕ) (x : ℝ) :
    g x ≤ peelCurve m g x := by
  rw [peelCurve_apply]
  exact le_csInf (nonempty_fiber_peelHull m g x) fun _ hy ↦ peelHull_subset_epigraph hg m hy

/-- Pointwise dominance `g ≤ h` (with `g` convex) is preserved by `m` steps of grid peeling. -/
theorem peelCurve_mono {g h : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (hgh : ∀ x, g x ≤ h x)
    (m : ℕ) (x : ℝ) : peelCurve m g x ≤ peelCurve m h x := by
  rw [peelCurve_apply, peelCurve_apply]
  have hEpi : gridEpigraph h ⊆ gridEpigraph g := fun p hp ↦
    mem_gridEpigraph.mpr ((hgh p.1).trans (mem_gridEpigraph.mp hp))
  have hHull : peelHull m h ⊆ peelHull m g := by
    rw [peelHull_def, peelHull_def]
    exact convexHull_mono (image_mono (peelIter_mono m hEpi))
  exact csInf_le_csInf (bddBelow_fiber_peelHull hg m x) (nonempty_fiber_peelHull m h x)
    fun _ hy ↦ hHull hy

/-- For convex `g`, the peeled curve `peelCurve m g` is convex on `ℝ`. -/
theorem convexOn_peelCurve {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (m : ℕ) :
    ConvexOn ℝ univ (peelCurve m g) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨y₁, hy₁, hy₁lt⟩ := exists_lt_of_csInf_lt (nonempty_fiber_peelHull m g x₁)
    (by rw [← peelCurve_apply]; exact lt_add_of_pos_right (peelCurve m g x₁) hε)
  obtain ⟨y₂, hy₂, hy₂lt⟩ := exists_lt_of_csInf_lt (nonempty_fiber_peelHull m g x₂)
    (by rw [← peelCurve_apply]; exact lt_add_of_pos_right (peelCurve m g x₂) hε)
  have hcomb : (a • x₁ + b • x₂, a * y₁ + b * y₂) ∈ peelHull m g := by
    simpa [Prod.smul_mk, smul_eq_mul] using (convex_peelHull m g) hy₁ hy₂ ha hb hab
  have hle : peelCurve m g (a • x₁ + b • x₂) ≤ a * y₁ + b * y₂ := by
    rw [peelCurve_apply]
    exact csInf_le (bddBelow_fiber_peelHull hg m _) hcomb
  refine hle.trans ?_
  simp only [smul_eq_mul]
  calc
    a * y₁ + b * y₂ ≤ a * (peelCurve m g x₁ + ε) + b * (peelCurve m g x₂ + ε) := by gcongr
    _ = a * peelCurve m g x₁ + b * peelCurve m g x₂ + (a + b) * ε := by ring
    _ = a * peelCurve m g x₁ + b * peelCurve m g x₂ + ε := by rw [hab, one_mul]

/-- Rescaling of a curve `g` from the `1 / n`-grid to the unit integer grid `ℤ × ℤ`. -/
noncomputable def scaleToUnitGrid (n : ℕ) (g : ℝ → ℝ) (u : ℝ) : ℝ := (n : ℝ) * g (u / (n : ℝ))

theorem scaleToUnitGrid_def (n : ℕ) (g : ℝ → ℝ) :
    scaleToUnitGrid n g = fun u : ℝ ↦ (n : ℝ) * g (u / (n : ℝ)) := by rfl

@[simp] theorem scaleToUnitGrid_apply (n : ℕ) (g : ℝ → ℝ) (u : ℝ) :
    scaleToUnitGrid n g u = (n : ℝ) * g (u / (n : ℝ)) := by rfl

/-- Integer index set of `1 / n`-grid points `(p.1 / n, p.2 / n)` lying on or above `g`. -/
def fineGridEpigraph (n : ℕ) (g : ℝ → ℝ) : Set (ℤ × ℤ) :=
  { p : ℤ × ℤ | g ((p.1 : ℝ) / (n : ℝ)) ≤ (p.2 : ℝ) / (n : ℝ) }

theorem fineGridEpigraph_def (n : ℕ) (g : ℝ → ℝ) :
    fineGridEpigraph n g =
      { p : ℤ × ℤ | g ((p.1 : ℝ) / (n : ℝ)) ≤ (p.2 : ℝ) / (n : ℝ) } := by rfl

@[simp] theorem mem_fineGridEpigraph {n : ℕ} {g : ℝ → ℝ} {p : ℤ × ℤ} :
    p ∈ fineGridEpigraph n g ↔ g ((p.1 : ℝ) / (n : ℝ)) ≤ (p.2 : ℝ) / (n : ℝ) := by rfl

/-- Lower-envelope peeled curve after `m` steps of `1 / n`-grid peeling on `g`. -/
noncomputable def peelCurveFine (n m : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf { y : ℝ |
    (x, y) ∈ convexHull ℝ
      ((fun p : ℤ × ℤ ↦ ((p.1 : ℝ) / (n : ℝ), (p.2 : ℝ) / (n : ℝ))) ''
        peelIter m (fineGridEpigraph n g)) }

theorem peelCurveFine_def (n m : ℕ) (g : ℝ → ℝ) :
    peelCurveFine n m g = fun x : ℝ ↦
      sInf { y : ℝ |
        (x, y) ∈ convexHull ℝ
          ((fun p : ℤ × ℤ ↦ ((p.1 : ℝ) / (n : ℝ), (p.2 : ℝ) / (n : ℝ))) ''
            peelIter m (fineGridEpigraph n g)) } := by rfl

theorem peelCurveFine_apply (n m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    peelCurveFine n m g x =
      sInf { y : ℝ |
        (x, y) ∈ convexHull ℝ
          ((fun p : ℤ × ℤ ↦ ((p.1 : ℝ) / (n : ℝ), (p.2 : ℝ) / (n : ℝ))) ''
            peelIter m (fineGridEpigraph n g)) } := by rfl

/-- For `1 ≤ n`, `fineGridEpigraph n g` equals the unit-grid epigraph of `scaleToUnitGrid n g`. -/
theorem fineGridEpigraph_eq_gridEpigraph_scale {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    fineGridEpigraph n g = gridEpigraph (scaleToUnitGrid n g) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  ext p
  simp only [mem_fineGridEpigraph, mem_gridEpigraph, scaleToUnitGrid_apply, le_div_iff₀' hn0]

/-- Rescaling identity expressing `1 / n`-grid peeling via unit-grid peeling. -/
theorem peelCurveFine_eq_scale {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    peelCurveFine n m g x =
      peelCurve m (scaleToUnitGrid n g) ((n : ℝ) * x) / (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn0.ne'
  rw [peelCurveFine_apply, fineGridEpigraph_eq_gridEpigraph_scale hn, peelCurve_apply]
  have himg : (fun p : ℤ × ℤ ↦ ((p.1 : ℝ) / (n : ℝ), (p.2 : ℝ) / (n : ℝ))) ''
      peelIter m (gridEpigraph (scaleToUnitGrid n g)) =
      (n : ℝ)⁻¹ • (intCastPoint '' peelIter m (gridEpigraph (scaleToUnitGrid n g))) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨intCastPoint p, ⟨p, hp, rfl⟩, by ext <;> simp [div_eq_inv_mul]⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, by ext <;> simp [div_eq_inv_mul]⟩
  have hset : { y : ℝ | (x, y) ∈ convexHull ℝ
      ((fun p : ℤ × ℤ ↦ ((p.1 : ℝ) / (n : ℝ), (p.2 : ℝ) / (n : ℝ))) ''
        peelIter m (gridEpigraph (scaleToUnitGrid n g))) } =
      (n : ℝ)⁻¹ • { u : ℝ | ((n : ℝ) * x, u) ∈ peelHull m (scaleToUnitGrid n g) } := by
    rw [himg, convexHull_smul, peelHull_def]
    ext y
    constructor
    · rintro ⟨⟨u₁, u₂⟩, hu, hxy⟩
      change ((n : ℝ)⁻¹ * u₁, (n : ℝ)⁻¹ * u₂) = (x, y) at hxy
      rw [Prod.mk.injEq] at hxy
      have hu₁ : u₁ = (n : ℝ) * x := by
        calc
          u₁ = (n : ℝ) * ((n : ℝ)⁻¹ * u₁) := by field_simp
          _ = (n : ℝ) * x := by rw [hxy.1]
      subst hu₁
      exact ⟨u₂, hu, hxy.2⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨((n : ℝ) * x, u), hu, by ext <;> simp [hn_ne]⟩
  rw [hset, Real.sInf_smul_of_nonneg (inv_nonneg.mpr hn0.le), smul_eq_mul, div_eq_inv_mul]

/-- Vertical translation of a real function `g` by `γ`. -/
def vShift (g : ℝ → ℝ) (γ : ℝ) (x : ℝ) : ℝ := g x + γ

theorem vShift_def (g : ℝ → ℝ) (γ : ℝ) : vShift g γ = fun x : ℝ ↦ g x + γ := by rfl
@[simp] theorem vShift_apply (g : ℝ → ℝ) (γ x : ℝ) : vShift g γ x = g x + γ := by rfl

/-- Set of extended-real shifts `(γ : EReal)` such that `g + γ ≤ peelCurve m g` everywhere. -/
def lowerShiftSet (m : ℕ) (g : ℝ → ℝ) : Set EReal :=
  { z : EReal | ∃ γ : ℝ, z = (γ : EReal) ∧ ∀ x : ℝ, g x + γ ≤ peelCurve m g x }

theorem lowerShiftSet_def (m : ℕ) (g : ℝ → ℝ) :
    lowerShiftSet m g =
      { z : EReal | ∃ γ : ℝ, z = (γ : EReal) ∧ ∀ x : ℝ, g x + γ ≤ peelCurve m g x } := by rfl

@[simp] theorem mem_lowerShiftSet {m : ℕ} {g : ℝ → ℝ} {z : EReal} :
    z ∈ lowerShiftSet m g ↔ ∃ γ : ℝ, z = (γ : EReal) ∧ ∀ x : ℝ, g x + γ ≤ peelCurve m g x := by rfl

/-- Set of extended-real shifts `(γ : EReal)` such that `peelCurve m g ≤ g + γ` everywhere. -/
def upperShiftSet (m : ℕ) (g : ℝ → ℝ) : Set EReal :=
  { z : EReal | ∃ γ : ℝ, z = (γ : EReal) ∧ ∀ x : ℝ, peelCurve m g x ≤ g x + γ }

theorem upperShiftSet_def (m : ℕ) (g : ℝ → ℝ) :
    upperShiftSet m g =
      { z : EReal | ∃ γ : ℝ, z = (γ : EReal) ∧ ∀ x : ℝ, peelCurve m g x ≤ g x + γ } := by rfl

@[simp] theorem mem_upperShiftSet {m : ℕ} {g : ℝ → ℝ} {z : EReal} :
    z ∈ upperShiftSet m g ↔ ∃ γ : ℝ, z = (γ : EReal) ∧ ∀ x : ℝ, peelCurve m g x ≤ g x + γ := by rfl

/-- Lower average vertical speed `v_-(g)` of grid peeling on `g` in `EReal`. -/
noncomputable def lowerAvgSpeed (g : ℝ → ℝ) : EReal :=
  Filter.liminf (fun m : ℕ ↦ sSup (lowerShiftSet m g) / (m : EReal)) Filter.atTop

theorem lowerAvgSpeed_def (g : ℝ → ℝ) :
    lowerAvgSpeed g =
      Filter.liminf (fun m : ℕ ↦ sSup (lowerShiftSet m g) / (m : EReal)) Filter.atTop := by rfl

/-- Upper average vertical speed `v_+(g)` of grid peeling on `g` in `EReal`. -/
noncomputable def upperAvgSpeed (g : ℝ → ℝ) : EReal :=
  Filter.limsup (fun m : ℕ ↦ sInf (upperShiftSet m g) / (m : EReal)) Filter.atTop

theorem upperAvgSpeed_def (g : ℝ → ℝ) :
    upperAvgSpeed g =
      Filter.limsup (fun m : ℕ ↦ sInf (upperShiftSet m g) / (m : EReal)) Filter.atTop := by rfl

/-- Predicate stating that `g` has common finite average vertical speed `v : ℝ`. -/
def HasAverageSpeed (g : ℝ → ℝ) (v : ℝ) : Prop :=
  lowerAvgSpeed g = (v : EReal) ∧ upperAvgSpeed g = (v : EReal)

theorem hasAverageSpeed_def (g : ℝ → ℝ) (v : ℝ) :
    HasAverageSpeed g v = (lowerAvgSpeed g = (v : EReal) ∧ upperAvgSpeed g = (v : EReal)) := by rfl

@[simp] theorem hasAverageSpeed_iff {g : ℝ → ℝ} {v : ℝ} :
    HasAverageSpeed g v ↔ lowerAvgSpeed g = (v : EReal) ∧ upperAvgSpeed g = (v : EReal) := by rfl


/-! ### 3. Parabolic Profiles, Scaling Constant `c_g`, and Triangle Sums -/

/-- General vertical-axis parabola `Π(x) = a x² / 2 + b x + c`. -/
noncomputable def parabola (a b c x : ℝ) : ℝ := a * x ^ 2 / 2 + b * x + c

theorem parabola_def (a b c : ℝ) : parabola a b c = fun x : ℝ ↦ a * x ^ 2 / 2 + b * x + c := by rfl
@[simp] theorem parabola_apply (a b c x : ℝ) : parabola a b c x = a * x ^ 2 / 2 + b * x + c := by
  rfl

/-- Affine curve-shortening flow profile `Π^T(x) = a x² / 2 + b x + c + T a^{1/3}` at time `T`. -/
noncomputable def parabolaACSF (a b c T x : ℝ) : ℝ :=
  a * x ^ 2 / 2 + b * x + c + T * a ^ (1 / 3 : ℝ)

theorem parabolaACSF_def (a b c T : ℝ) :
    parabolaACSF a b c T = fun x : ℝ ↦ a * x ^ 2 / 2 + b * x + c + T * a ^ (1 / 3 : ℝ) := by rfl

@[simp] theorem parabolaACSF_apply (a b c T x : ℝ) :
    parabolaACSF a b c T x = a * x ^ 2 / 2 + b * x + c + T * a ^ (1 / 3 : ℝ) := by rfl

/-- Universal grid-peeling scaling constant `c_g = (π² / (2 ζ(3)))^{1/3}`. -/
noncomputable def gridPeelingConst : ℝ :=
  (Real.pi ^ 2 / (2 * (riemannZeta 3).re)) ^ (1 / 3 : ℝ)

theorem gridPeelingConst_def :
    gridPeelingConst = (Real.pi ^ 2 / (2 * (riemannZeta 3).re)) ^ (1 / 3 : ℝ) := by rfl

/-- Exact membership characterization for `Finset.Icc 1 ⌊z⌋₊` valid for all `z : ℝ`. -/
theorem mem_Icc_one_natFloor_iff {y : ℕ} {z : ℝ} :
    y ∈ Finset.Icc 1 ⌊z⌋₊ ↔ 1 ≤ y ∧ (y : ℝ) ≤ z := by
  rw [Finset.mem_Icc]
  rcases lt_or_ge z 0 with hz | hz
  · rw [Nat.floor_of_nonpos hz.le]
    exact ⟨fun ⟨h1, h0⟩ ↦ by omega,
      fun ⟨h1, hyz⟩ ↦ by linarith [show (1 : ℝ) ≤ y by exact_mod_cast h1]⟩
  · rw [Nat.le_floor_iff hz]

/-- Weighted coprime triangle vector sum `U_t^α = ∑_{1≤x≤t, 1≤y≤αx, gcd(x,y)=1} ⌊t/x⌋ (x, y)`. -/
noncomputable def triangleVecSum (t : ℕ) (α : ℝ) : ℝ × ℝ :=
  (∑ x ∈ Finset.Icc 1 t,
      ∑ _ ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y),
        ((t / x : ℕ) : ℝ) * (x : ℝ),
   ∑ x ∈ Finset.Icc 1 t,
      ∑ y ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y),
        ((t / x : ℕ) : ℝ) * (y : ℝ))

theorem triangleVecSum_def (t : ℕ) (α : ℝ) :
    triangleVecSum t α =
      (∑ x ∈ Finset.Icc 1 t,
          ∑ _ ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y),
            ((t / x : ℕ) : ℝ) * (x : ℝ),
       ∑ x ∈ Finset.Icc 1 t,
          ∑ y ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y),
            ((t / x : ℕ) : ℝ) * (y : ℝ)) := by rfl

@[simp] theorem triangleVecSum_fst (t : ℕ) (α : ℝ) :
    (triangleVecSum t α).1 =
      ∑ x ∈ Finset.Icc 1 t,
        ∑ _ ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y),
          ((t / x : ℕ) : ℝ) * (x : ℝ) := by rfl

@[simp] theorem triangleVecSum_snd (t : ℕ) (α : ℝ) :
    (triangleVecSum t α).2 =
      ∑ x ∈ Finset.Icc 1 t,
        ∑ y ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y),
          ((t / x : ℕ) : ℝ) * (y : ℝ) := by rfl

@[simp] theorem triangleVecSum_zero_left (α : ℝ) : triangleVecSum 0 α = (0, 0) := by ext <;> simp

theorem triangleVecSum_of_nonpos (t : ℕ) {α : ℝ} (hα : α ≤ 0) :
    triangleVecSum t α = (0, 0) := by
  have hempty (x : ℕ) : ⌊α * (x : ℝ)⌋₊ = 0 :=
    Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hα (Nat.cast_nonneg x))
  ext <;> simp [hempty]

/-- Primitive coprime triangle vector sum `R^α(u) = ∑_{1≤x≤u, 1≤y≤αx, gcd(x,y)=1} (x, y)`. -/
noncomputable def primTriangleVecSum (α u : ℝ) : ℝ × ℝ :=
  if u < 1 then (0, 0)
  else
    (∑ x ∈ Finset.Icc 1 ⌊u⌋₊,
        ∑ _ ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y), (x : ℝ),
     ∑ x ∈ Finset.Icc 1 ⌊u⌋₊,
        ∑ y ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y), (y : ℝ))

theorem primTriangleVecSum_def (α u : ℝ) :
    primTriangleVecSum α u =
      if u < 1 then (0, 0)
      else
        (∑ x ∈ Finset.Icc 1 ⌊u⌋₊,
            ∑ _ ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y), (x : ℝ),
         ∑ x ∈ Finset.Icc 1 ⌊u⌋₊,
            ∑ y ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y), (y : ℝ)) := by
  rfl

theorem primTriangleVecSum_of_lt_one (α : ℝ) {u : ℝ} (hu : u < 1) :
    primTriangleVecSum α u = (0, 0) := by simp [primTriangleVecSum_def, hu]

theorem primTriangleVecSum_of_one_le (α : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    primTriangleVecSum α u =
      (∑ x ∈ Finset.Icc 1 ⌊u⌋₊,
          ∑ _ ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y), (x : ℝ),
       ∑ x ∈ Finset.Icc 1 ⌊u⌋₊,
          ∑ y ∈ (Finset.Icc 1 ⌊α * (x : ℝ)⌋₊).filter (fun y ↦ Nat.Coprime x y), (y : ℝ)) := by
  simp [primTriangleVecSum_def, not_lt.mpr hu]

theorem primTriangleVecSum_of_nonpos {α : ℝ} (hα : α ≤ 0) (u : ℝ) :
    primTriangleVecSum α u = (0, 0) := by
  rw [primTriangleVecSum_def]
  split_ifs
  · rfl
  · have hempty (x : ℕ) : ⌊α * (x : ℝ)⌋₊ = 0 :=
      Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hα (Nat.cast_nonneg x))
    ext <;> simp [hempty]

end Papers.arxiv_2402_15787
