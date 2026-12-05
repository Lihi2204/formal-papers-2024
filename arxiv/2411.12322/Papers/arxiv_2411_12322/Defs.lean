module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "On Sharp Anisotropic
   Hardy Inequalities", arXiv:2411.12322, https://arxiv.org/abs/2411.12322, DOI:
   https://doi.org/10.1093/imrn/rnaf110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import PaperLib.MeasureTheory.Integral.CylindricalSpherical
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Anisotropic Coordinate Splitting, Cylindrical-Spherical Transfer, and Local Integrability

This module defines the canonical orthogonal coordinate projections `projSub`, `projOrth`, and
`projPrime` on `EuclideanSpace ℝ (Fin n)`, constructs the measure-preserving splitting
equivalence `splitEquiv` from `EuclideanSpace ℝ (Fin n)` to
`EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))`, transfers cylindrical-spherical
integration formulas to `EuclideanSpace ℝ (Fin n)`, proves the sharp local $L^p$-integrability
characterizations of anisotropic power weights (corresponding to equations `\label{cond1.1}`,
and `\label{mn0}` in `main.tex`), and establishes
the equivalence between integral and `eLpNorm` formulations of anisotropic Hardy inequalities.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2411_12322

/-! ### 1. Orthogonal Coordinate Projections on `EuclideanSpace ℝ (Fin n)` -/

section Projections

/-- Continuous orthogonal projection onto the coordinate subspace spanned by the first `k`
coordinates of `EuclideanSpace ℝ (Fin n)`. -/
def projSub (n k : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin n ↦ if i.val < k then x i else 0
      map_add' := fun x y ↦ by
        ext i
        simp only [PiLp.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

/-- Continuous orthogonal projection onto the complementary subspace spanned by coordinates
`i ≥ k` of `EuclideanSpace ℝ (Fin n)`. -/
def projOrth (n k : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) - projSub n k

/-- Codimension-one orthogonal projection `x ↦ x' = (x₁, ..., x_{n-1}, 0)` onto the first
`n - 1` coordinates of `EuclideanSpace ℝ (Fin n)`. -/
def projPrime (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  projSub n (n - 1)

/-- Definitional unfolding of `projPrime`. -/
theorem projPrime_def (n : ℕ) : projPrime n = projSub n (n - 1) :=
  rfl

/-- Coordinate formula for `projSub n k x`. -/
@[simp]
theorem projSub_apply (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projSub n k x i = if i.val < k then x i else 0 :=
  rfl

/-- Coordinate formula for `projOrth n k x`. -/
@[simp]
theorem projOrth_apply (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projOrth n k x i = if i.val < k then 0 else x i := by
  simp only [projOrth, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
    PiLp.sub_apply, projSub_apply]
  split_ifs <;> ring

/-- Coordinate formula for `projPrime n x`. -/
@[simp]
theorem projPrime_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projPrime n x i = if i.val < n - 1 then x i else 0 :=
  rfl

/-- Orthogonal decomposition `projSub n k x + projOrth n k x = x`. -/
@[simp]
theorem projSub_add_projOrth (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    projSub n k x + projOrth n k x = x := by
  ext i
  simp only [PiLp.add_apply, projSub_apply, projOrth_apply]
  split_ifs <;> ring

/-- `projSub n k` is idempotent. -/
@[simp]
theorem projSub_projSub (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    projSub n k (projSub n k x) = projSub n k x := by
  ext i
  simp only [projSub_apply]
  split_ifs <;> rfl

/-- Orthogonality of `projSub n k x` and `projOrth n k x`. -/
@[simp]
theorem inner_projSub_projOrth (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪projSub n k x, projOrth n k x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [projSub_apply, projOrth_apply, RCLike.inner_apply, conj_trivial]
  split_ifs <;> ring

/-- Self-adjointness of `projSub n k`: `⟪projSub n k x, y⟫_ℝ = ⟪x, projSub n k y⟫_ℝ`. -/
theorem inner_projSub_left (n k : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪projSub n k x, y⟫_ℝ = ⟪x, projSub n k y⟫_ℝ := by
  simp only [PiLp.inner_apply, projSub_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- `⟪projSub n k x, x⟫_ℝ = ‖projSub n k x‖ ^ 2`. -/
@[simp]
theorem inner_projSub_self (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪projSub n k x, x⟫_ℝ = ‖projSub n k x‖ ^ 2 := by
  calc ⟪projSub n k x, x⟫_ℝ
      = ⟪projSub n k x, projSub n k x + projOrth n k x⟫_ℝ := by rw [projSub_add_projOrth]
    _ = ⟪projSub n k x, projSub n k x⟫_ℝ + ⟪projSub n k x, projOrth n k x⟫_ℝ :=
        inner_add_right _ _ _
    _ = ‖projSub n k x‖ ^ 2 := by
        rw [inner_projSub_projOrth, add_zero, real_inner_self_eq_norm_sq]

/-- `⟪x, projSub n k x⟫_ℝ = ‖projSub n k x‖ ^ 2`. -/
@[simp]
theorem inner_self_projSub (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, projSub n k x⟫_ℝ = ‖projSub n k x‖ ^ 2 := by
  rw [real_inner_comm, inner_projSub_self]

/-- Pythagorean decomposition `‖x‖ ^ 2 = ‖projSub n k x‖ ^ 2 + ‖projOrth n k x‖ ^ 2`. -/
theorem norm_sq_eq_projSub_sq_add_projOrth_sq (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ‖projSub n k x‖ ^ 2 + ‖projOrth n k x‖ ^ 2 := by
  calc ‖x‖ ^ 2 = ‖projSub n k x + projOrth n k x‖ ^ 2 := by rw [projSub_add_projOrth]
    _ = ‖projSub n k x‖ ^ 2 + 2 * ⟪projSub n k x, projOrth n k x⟫_ℝ + ‖projOrth n k x‖ ^ 2 :=
        norm_add_sq_real _ _
    _ = ‖projSub n k x‖ ^ 2 + ‖projOrth n k x‖ ^ 2 := by
        rw [inner_projSub_projOrth]
        ring

/-- Contraction bound `‖projSub n k x‖ ≤ ‖x‖`. -/
theorem norm_projSub_le (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖projSub n k x‖ ≤ ‖x‖ := by
  have hsq : ‖projSub n k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_projSub_sq_add_projOrth_sq n k x]
    linarith [sq_nonneg ‖projOrth n k x‖]
  nlinarith [norm_nonneg (projSub n k x), norm_nonneg x]

/-- Contraction bound `‖projOrth n k x‖ ≤ ‖x‖`. -/
theorem norm_projOrth_le (n k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖projOrth n k x‖ ≤ ‖x‖ := by
  have hsq : ‖projOrth n k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_projSub_sq_add_projOrth_sq n k x]
    linarith [sq_nonneg ‖projSub n k x‖]
  nlinarith [norm_nonneg (projOrth n k x), norm_nonneg x]

/-- If `projSub n k x ≠ 0`, then `0 < ‖x‖`. -/
theorem norm_pos_of_projSub_ne_zero {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : projSub n k x ≠ 0) : 0 < ‖x‖ :=
  lt_of_lt_of_le (norm_pos_iff.mpr hx) (norm_projSub_le n k x)

/-- For `1 ≤ n`, the orthogonal complement norm `‖projOrth n (n - 1) x‖` equals the absolute value
of the last coordinate `|x ⟨n - 1, _⟩|`. -/
theorem norm_projOrth_sub_one_eq_abs {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖projOrth n (n - 1) x‖ = |x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩| := by
  have hsq : ‖projOrth n (n - 1) x‖ ^ 2 = |x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [Finset.sum_eq_single last]
    · simp only [projOrth_apply, last, lt_self_iff_false, ↓reduceIte, Real.norm_eq_abs, sq_abs]
    · intro i _ hi
      have hlt : i.val < n - 1 := by
        have hne : i.val ≠ n - 1 := fun h ↦ hi (Fin.ext h)
        omega
      simp [projOrth_apply, hlt]
    · intro h
      exact absurd (Finset.mem_univ last) h
  nlinarith [norm_nonneg (projOrth n (n - 1) x), abs_nonneg (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)]

end Projections

/-! ### 2. Measure-Preserving Coordinate Splitting and Cylindrical-Spherical Transfer -/

section SplitEquiv

/-- Index equivalence between `{i : Fin n // i.val < k}` and `Fin k` for `k ≤ n`. -/
def finLtEquiv (n k : ℕ) (hk : k ≤ n) : {i : Fin n // i.val < k} ≃ Fin k where
  toFun i := ⟨i.1.1, i.2⟩
  invFun j := ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Index equivalence between `{i : Fin n // ¬ i.val < k}` and `Fin (n - k)` for `k ≤ n`. -/
def finGeEquiv (n k : ℕ) (hk : k ≤ n) : {i : Fin n // ¬i.val < k} ≃ Fin (n - k) where
  toFun i := ⟨i.1.1 - k, Nat.sub_lt_left_of_lt_add (not_lt.mp i.2) (by omega)⟩
  invFun j := ⟨⟨k + j.1, by omega⟩, by dsimp only; omega⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hge : k ≤ i.1.1 := not_lt.mp i.2
    dsimp only
    omega
  right_inv j := by
    apply Fin.ext
    dsimp only
    omega

/-- Measurable equivalence splitting `EuclideanSpace ℝ (Fin n)` into
`EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))` for `k ≤ n`. -/
def splitEquiv (n k : ℕ) (hk : k ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.trans <|
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (fun i : Fin n ↦ i.val < k)).trans <|
      MeasurableEquiv.prodCongr
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) (finLtEquiv n k hk)).trans
          (MeasurableEquiv.toLp 2 (Fin k → ℝ)))
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n - k) ↦ ℝ) (finGeEquiv n k hk)).trans
          (MeasurableEquiv.toLp 2 (Fin (n - k) → ℝ)))

/-- First-component coordinates of `splitEquiv n k hk x`. -/
@[simp]
theorem splitEquiv_fst_apply {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    (splitEquiv n k hk x).1 j = x ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
  change (Equiv.piCongrLeft (fun _ : Fin k ↦ ℝ) (finLtEquiv n k hk)
    (fun i : {i : Fin n // i.val < k} ↦ x i.1)) j = _
  rw [← (finLtEquiv n k hk).apply_symm_apply j, Equiv.piCongrLeft_apply_apply]
  rfl

/-- Second-component coordinates of `splitEquiv n k hk x`. -/
@[simp]
theorem splitEquiv_snd_apply {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin (n - k)) :
    (splitEquiv n k hk x).2 j = x ⟨k + j.1, by omega⟩ := by
  change (Equiv.piCongrLeft (fun _ : Fin (n - k) ↦ ℝ) (finGeEquiv n k hk)
    (fun i : {i : Fin n // ¬i.val < k} ↦ x i.1)) j = _
  conv_lhs => rw [← (finGeEquiv n k hk).apply_symm_apply j]
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

/-- The norm of the first component of `splitEquiv n k hk x` equals `‖projSub n k x‖`. -/
@[simp]
theorem norm_splitEquiv_fst {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(splitEquiv n k hk x).1‖ = ‖projSub n k x‖ := by
  have hsq : ‖(splitEquiv n k hk x).1‖ ^ 2 = ‖projSub n k x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < k), ‖projSub n k x i‖ ^ 2 =
        0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : ¬i.val < k := (Finset.mem_filter.mp hi).2
      simp [projSub_apply, hnot]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun i hi ↦ ?_)
    have hlt : i.val < k := (Finset.mem_filter.mp hi).2
    simp [projSub_apply, hlt]
  nlinarith [norm_nonneg (splitEquiv n k hk x).1, norm_nonneg (projSub n k x)]

/-- The norm of the second component of `splitEquiv n k hk x` equals `‖projOrth n k x‖`. -/
@[simp]
theorem norm_splitEquiv_snd {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ‖(splitEquiv n k hk x).2‖ = ‖projOrth n k x‖ := by
  have hsq : ‖(splitEquiv n k hk x).2‖ ^ 2 = ‖projOrth n k x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), ‖projOrth n k x i‖ ^ 2 =
        0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hlt : i.val < k := (Finset.mem_filter.mp hi).2
      simp [projOrth_apply, hlt]
    rw [hzero, zero_add]
    refine Finset.sum_bij
      (fun i hi ↦ (⟨i.1 - k, by
        have hge : k ≤ i.1 := not_lt.mp (Finset.mem_filter.mp hi).2
        omega⟩ : Fin (n - k)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have h1 : k ≤ i₁.1 := not_lt.mp (Finset.mem_filter.mp hi₁).2
        have h2 : k ≤ i₂.1 := not_lt.mp (Finset.mem_filter.mp hi₂).2
        have hv : i₁.1 - k = i₂.1 - k := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨k + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by
          apply Fin.ext; dsimp only; omega⟩)
      (fun i hi ↦ ?_)
    have hnot : ¬i.val < k := (Finset.mem_filter.mp hi).2
    have hge : k ≤ i.val := not_lt.mp hnot
    have hidx : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
    simp only [projOrth_apply, hnot, ↓reduceIte, splitEquiv_snd_apply, hidx]
  nlinarith [norm_nonneg (splitEquiv n k hk x).2, norm_nonneg (projOrth n k x)]

/-- Combined Euclidean norm identity `√(‖p.1‖² + ‖p.2‖²) = ‖x‖` for `p = splitEquiv n k hk x`. -/
theorem sqrt_norm_splitEquiv_sq {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    Real.sqrt (‖(splitEquiv n k hk x).1‖ ^ 2 + ‖(splitEquiv n k hk x).2‖ ^ 2) = ‖x‖ := by
  rw [norm_splitEquiv_fst, norm_splitEquiv_snd, ← norm_sq_eq_projSub_sq_add_projOrth_sq n k x,
    Real.sqrt_sq (norm_nonneg x)]

/-- `splitEquiv n k hk` preserves Lebesgue volume. -/
theorem measurePreserving_splitEquiv {n k : ℕ} (hk : k ≤ n) :
    MeasurePreserving (splitEquiv n k hk) volume volume := by
  unfold splitEquiv
  have h1 : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ) (finLtEquiv n k hk)).trans
        (MeasurableEquiv.toLp 2 (Fin k → ℝ))) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm.comp
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin k ↦ ℝ) (finLtEquiv n k hk))
  have h2 : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n - k) ↦ ℝ) (finGeEquiv n k hk)).trans
        (MeasurableEquiv.toLp 2 (Fin (n - k) → ℝ))) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n - k))).symm.comp
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin (n - k) ↦ ℝ)
        (finGeEquiv n k hk))
  exact (h1.prod h2).comp
    ((MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ)
      (fun i : Fin n ↦ i.val < k)).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)))

/-- Cylindrical-spherical Lebesgue integral formula on `EuclideanSpace ℝ (Fin n)` for
`1 ≤ k < n`. -/
theorem lintegral_anisotropic_spherical {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {g : ℝ → ℝ → ℝ≥0∞} (hg : Measurable (Function.uncurry g)) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n), g ‖projSub n k x‖ ‖x‖ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (k - 1) *
        TauCeti.roundSphereVolume (n - k - 1)) *
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        ENNReal.ofReal (r ^ (n - 1) * Real.sin φ ^ (k - 1) * Real.cos φ ^ (n - k - 1)) *
          g (r * Real.sin φ) r := by
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt hkn⟩⟩
  let G : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → ℝ≥0∞ :=
    fun p ↦ g ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
  have heq : (∫⁻ x : EuclideanSpace ℝ (Fin n), g ‖projSub n k x‖ ‖x‖) =
      ∫⁻ x : EuclideanSpace ℝ (Fin n), G (splitEquiv n k hkn.le x) := by
    refine lintegral_congr fun x ↦ ?_
    dsimp only [G]
    rw [sqrt_norm_splitEquiv_sq, norm_splitEquiv_fst]
  rw [heq, (measurePreserving_splitEquiv hkn.le).lintegral_comp_emb
    (splitEquiv n k hkn.le).measurableEmbedding G]
  have h := MeasureTheory.lintegral_prod_norm_spherical
    (E₁ := EuclideanSpace ℝ (Fin k)) (E₂ := EuclideanSpace ℝ (Fin (n - k))) hg
  simpa only [G, finrank_euclideanSpace_fin, Nat.add_sub_of_le hkn.le] using h

/-- Cylindrical-spherical integrability characterization on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_anisotropic_spherical_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖projSub n k x‖ ‖x‖) ↔
      IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ (n - 1) * Real.sin q.2 ^ (k - 1) * Real.cos q.2 ^ (n - k - 1) *
          f (q.1 * Real.sin q.2) q.1)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt hkn⟩⟩
  let F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → ℝ :=
    fun p ↦ f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖projSub n k x‖ ‖x‖) =
      F ∘ splitEquiv n k hkn.le := by
    ext x
    dsimp only [F, Function.comp_apply]
    rw [sqrt_norm_splitEquiv_sq, norm_splitEquiv_fst]
  rw [hfun, (measurePreserving_splitEquiv hkn.le).integrable_comp_emb
    (splitEquiv n k hkn.le).measurableEmbedding]
  have h := MeasureTheory.integrable_prod_norm_spherical_iff
    (E₁ := EuclideanSpace ℝ (Fin k)) (E₂ := EuclideanSpace ℝ (Fin (n - k))) hf
  simpa only [F, finrank_euclideanSpace_fin, Nat.add_sub_of_le hkn.le] using h

/-- Radial-shell cylindrical-spherical integrability characterization on
`EuclideanSpace ℝ (Fin n)`. -/
theorem integrableOn_anisotropic_spherical_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖projSub n k x‖ ‖x‖)
        {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ S} ↔
      IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ (n - 1) * Real.sin q.2 ^ (k - 1) * Real.cos q.2 ^ (n - k - 1) *
          f (q.1 * Real.sin q.2) q.1)
        ((Set.Ioi (0 : ℝ) ∩ S) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt hkn⟩⟩
  let F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → ℝ :=
    fun p ↦ f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ S} =
      (splitEquiv n k hkn.le) ⁻¹'
        {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) |
          Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, sqrt_norm_splitEquiv_sq]
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ f ‖projSub n k x‖ ‖x‖) =
      F ∘ splitEquiv n k hkn.le := by
    ext x
    dsimp only [F, Function.comp_apply]
    rw [sqrt_norm_splitEquiv_sq, norm_splitEquiv_fst]
  rw [hpre, hfun, (measurePreserving_splitEquiv hkn.le).integrableOn_comp_preimage
    (splitEquiv n k hkn.le).measurableEmbedding]
  have h := MeasureTheory.integrableOn_prod_norm_spherical_iff
    (E₁ := EuclideanSpace ℝ (Fin k)) (E₂ := EuclideanSpace ℝ (Fin (n - k))) hS hf
  simpa only [F, finrank_euclideanSpace_fin, Nat.add_sub_of_le hkn.le] using h

/-- Cylindrical-spherical Bochner integral formula on `EuclideanSpace ℝ (Fin n)`. -/
theorem integral_anisotropic_spherical {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hf_int : IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ (n - 1) * Real.sin q.2 ^ (k - 1) * Real.cos q.2 ^ (n - k - 1) *
          f (q.1 * Real.sin q.2) q.1)
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2))) :
    ∫ x : EuclideanSpace ℝ (Fin n), f ‖projSub n k x‖ ‖x‖ =
      TauCeti.roundSphereVolume (k - 1) * TauCeti.roundSphereVolume (n - k - 1) *
      ∫ r in Set.Ioi (0 : ℝ), ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        r ^ (n - 1) * Real.sin φ ^ (k - 1) * Real.cos φ ^ (n - k - 1) *
          f (r * Real.sin φ) r := by
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt hkn⟩⟩
  let F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → ℝ :=
    fun p ↦ f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
  have heq : (∫ x : EuclideanSpace ℝ (Fin n), f ‖projSub n k x‖ ‖x‖) =
      ∫ x : EuclideanSpace ℝ (Fin n), F (splitEquiv n k hkn.le x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [sqrt_norm_splitEquiv_sq, norm_splitEquiv_fst]
  rw [heq, (measurePreserving_splitEquiv hkn.le).integral_comp' (g := F)]
  have h := MeasureTheory.integral_prod_norm_spherical
    (E₁ := EuclideanSpace ℝ (Fin k)) (E₂ := EuclideanSpace ℝ (Fin (n - k))) hf
  simpa only [F, finrank_euclideanSpace_fin, Nat.add_sub_of_le hkn.le] using h (by
    simpa only [finrank_euclideanSpace_fin, Nat.add_sub_of_le hkn.le] using hf_int)

/-- Radial-shell cylindrical-spherical Bochner integral formula on `EuclideanSpace ℝ (Fin n)`. -/
theorem setIntegral_anisotropic_spherical {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {S : Set ℝ} (hS : MeasurableSet S) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    (hf_int : IntegrableOn (fun q : ℝ × ℝ ↦
        q.1 ^ (n - 1) * Real.sin q.2 ^ (k - 1) * Real.cos q.2 ^ (n - k - 1) *
          f (q.1 * Real.sin q.2) q.1)
        ((Set.Ioi (0 : ℝ) ∩ S) ×ˢ Set.Ioo (0 : ℝ) (Real.pi / 2))) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ S}, f ‖projSub n k x‖ ‖x‖ =
      TauCeti.roundSphereVolume (k - 1) * TauCeti.roundSphereVolume (n - k - 1) *
      ∫ r in Set.Ioi (0 : ℝ) ∩ S, ∫ φ in Set.Ioo (0 : ℝ) (Real.pi / 2),
        r ^ (n - 1) * Real.sin φ ^ (k - 1) * Real.cos φ ^ (n - k - 1) *
          f (r * Real.sin φ) r := by
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt hkn⟩⟩
  let F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → ℝ :=
    fun p ↦ f ‖p.1‖ (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
  let T : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) :=
    {p | Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ∈ S}
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ S} = (splitEquiv n k hkn.le) ⁻¹' T := by
    ext x
    simp only [T, Set.mem_ofPred_eq, Set.mem_preimage, sqrt_norm_splitEquiv_sq]
  have heq : (∫ x in {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ∈ S}, f ‖projSub n k x‖ ‖x‖) =
      ∫ x in (splitEquiv n k hkn.le) ⁻¹' T, F (splitEquiv n k hkn.le x) := by
    rw [hpre]
    refine setIntegral_congr_ae ?_ (Filter.Eventually.of_forall fun x _ ↦ ?_)
    · exact (hS.preimage (by fun_prop)).preimage (splitEquiv n k hkn.le).measurable
    · dsimp only [F]
      rw [sqrt_norm_splitEquiv_sq, norm_splitEquiv_fst]
  rw [heq, (measurePreserving_splitEquiv hkn.le).setIntegral_preimage_emb
    (splitEquiv n k hkn.le).measurableEmbedding F T]
  have h := MeasureTheory.setIntegral_prod_norm_spherical
    (E₁ := EuclideanSpace ℝ (Fin k)) (E₂ := EuclideanSpace ℝ (Fin (n - k))) hS hf
  simpa only [F, T, finrank_euclideanSpace_fin, Nat.add_sub_of_le hkn.le] using h (by
    simpa only [finrank_euclideanSpace_fin, Nat.add_sub_of_le hkn.le] using hf_int)

end SplitEquiv

/-! ### 3. Sharp Local Integrability of Anisotropic Power Weights -/

section LocalIntegrability

/-- Sharp ball integrability of the anisotropic weight `‖projSub n k x‖ ^ a * ‖x‖ ^ b` on
`Metric.ball 0 R` for `1 ≤ k < n` and `0 < R`. -/
theorem integrableOn_anisotropic_weight_ball_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {a b R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ a * ‖x‖ ^ b)
        (Metric.ball 0 R) ↔ -(k : ℝ) < a ∧ -(n : ℝ) < a + b := by
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have : Nonempty (Fin (n - k)) := ⟨⟨0, Nat.sub_pos_of_lt hkn⟩⟩
  let F : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) → ℝ :=
    fun p ↦ ‖p.1‖ ^ a * Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ b
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R =
      (splitEquiv n k hkn.le) ⁻¹'
        {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) |
          Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) < R} := by
    ext x
    simp only [Metric.mem_ball, dist_zero_right, Set.mem_preimage, Set.mem_ofPred_eq,
      sqrt_norm_splitEquiv_sq]
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ a * ‖x‖ ^ b) =
      F ∘ splitEquiv n k hkn.le := by
    ext x
    dsimp only [F, Function.comp_apply]
    rw [sqrt_norm_splitEquiv_sq, norm_splitEquiv_fst]
  rw [hball, hfun, (measurePreserving_splitEquiv hkn.le).integrableOn_comp_preimage
    (splitEquiv n k hkn.le).measurableEmbedding]
  have h := MeasureTheory.integrableOn_prod_norm_rpow_ball_iff
    (E₁ := EuclideanSpace ℝ (Fin k)) (E₂ := EuclideanSpace ℝ (Fin (n - k))) (a := a) (b := b) hR
  have hcast : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
    rw [Nat.cast_sub hkn.le]
    ring
  simpa only [F, finrank_euclideanSpace_fin, hcast] using h

/-- Sharp local integrability characterization of `‖projSub n k x‖ ^ a * ‖x‖ ^ b` on
`EuclideanSpace ℝ (Fin n)` for `1 ≤ k < n`. -/
theorem locallyIntegrable_anisotropic_weight_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {a b : ℝ} :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖projSub n k x‖ ^ a * ‖x‖ ^ b) ↔
      -(k : ℝ) < a ∧ -(n : ℝ) < a + b := by
  constructor
  · intro hloc
    exact (integrableOn_anisotropic_weight_ball_iff hk1 hkn zero_lt_one).mp
      ((hloc.integrableOn_isCompact (isCompact_closedBall 0 1)).mono_set
        Metric.ball_subset_closedBall)
  · intro hcond x
    have hR : 0 < ‖x‖ + 1 := by positivity
    refine ⟨Metric.ball 0 (‖x‖ + 1),
      Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, dist_zero_right]),
      (integrableOn_anisotropic_weight_ball_iff hk1 hkn hR).mpr hcond⟩

/-- Sharp local $L^p$-integrability characterization of `|‖x‖^β * ‖projSub n k x‖^α|^p` for a
general splitting `1 ≤ k < n`. -/
theorem locallyIntegrable_anisotropic_weight_rpow_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α β : ℝ} :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        |‖x‖ ^ β * ‖projSub n k x‖ ^ α| ^ p) ↔
      0 < (k : ℝ) + p * α ∧ -(n : ℝ) < p * (α + β) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin n) ↦ |‖x‖ ^ β * ‖projSub n k x‖ ^ α| ^ p) =
      fun x ↦ ‖projSub n k x‖ ^ (p * α) * ‖x‖ ^ (p * β) := by
    ext x
    have h1 : 0 ≤ ‖x‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
    have h2 : 0 ≤ ‖projSub n k x‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    rw [abs_of_nonneg (mul_nonneg h1 h2), Real.mul_rpow h1 h2,
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_comm β p, mul_comm α p, mul_comm]
  rw [hfun, locallyIntegrable_anisotropic_weight_iff hk1 hkn]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Sharp local $L^p$-integrability characterization of `|‖x‖^β * ‖projPrime n x‖^α|^p` in the
codimension-one setting `k = n - 1`. -/
theorem locallyIntegrable_anisotropic_prime_rpow_iff {n : ℕ} (hn : 2 ≤ n)
    {p α β : ℝ} :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        |‖x‖ ^ β * ‖projPrime n x‖ ^ α| ^ p) ↔
      1 - (n : ℝ) < p * α ∧ -(n : ℝ) < p * (α + β) := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  rw [projPrime_def, locallyIntegrable_anisotropic_weight_rpow_iff hk1 hkn]
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩

/-- Simultaneous local $L^p$-integrability characterization of the three anisotropic power weights
`|‖x‖^γ₁ * ‖projPrime n x‖^α|^p`, `|‖x‖^γ₂ * ‖projPrime n x‖^μ|^p`, and
`|‖x‖^γ₃ * ‖projPrime n x‖^β|^p`. -/
theorem locallyIntegrable_ckn_weights_iff {n : ℕ} (hn : 2 ≤ n)
    {p α β μ γ₁ γ₂ γ₃ : ℝ} (hp : 0 < p) :
    (LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        |‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α| ^ p) ∧
      LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        |‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ μ| ^ p) ∧
      LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        |‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ β| ^ p)) ↔
      (1 - (n : ℝ)) / p < min α (min β μ) ∧
        -(n : ℝ) / p < min (α + γ₁) (min (μ + γ₂) (β + γ₃)) := by
  rw [locallyIntegrable_anisotropic_prime_rpow_iff hn,
    locallyIntegrable_anisotropic_prime_rpow_iff hn,
    locallyIntegrable_anisotropic_prime_rpow_iff hn,
    lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff]
  simp only [div_lt_iff₀' hp]
  tauto

end LocalIntegrability

/-! ### 4. Equivalence Between Bochner Integral and `eLpNorm` Forms -/

section ELpNormEquivalence

/-- For `0 < p` and a measurable function `f` with `Integrable (fun x ↦ ‖f x‖ ^ p) μ`,
`eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p))`. -/
theorem eLpNorm_rpow_eq_ofReal_integral {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {F : Type*} [NormedAddCommGroup F] {f : E → F} {p : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun x ↦ ‖f x‖ ^ p) μ) :
    eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p)) := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hf, ENNReal.toReal_ofReal hp.le]
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]

/-- Equivalence between a $p$-th power integral inequality and its `eLpNorm` formulation. -/
theorem eLpNorm_le_iff_integral_rpow_le {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedAddCommGroup F₂]
    {f : E → F₁} {g : E → F₂} {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf_int : Integrable (fun x ↦ ‖f x‖ ^ p) μ) (hg_int : Integrable (fun x ↦ ‖g x‖ ^ p) μ) :
    ENNReal.ofReal (C ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) μ ≤
        eLpNorm g (ENNReal.ofReal p) μ ↔
      C * (∫ x, ‖f x‖ ^ p ∂μ) ≤ ∫ x, ‖g x‖ ^ p ∂μ := by
  have hIf : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hIg : 0 ≤ ∫ x, ‖g x‖ ^ p ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [eLpNorm_rpow_eq_ofReal_integral hp hf hf_int, eLpNorm_rpow_eq_ofReal_integral hp hg hg_int,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _),
    ← Real.mul_rpow hC hIf,
    ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hIg _)]
  exact Real.rpow_le_rpow_iff (mul_nonneg hC hIf) hIg (one_div_pos.mpr hp)

end ELpNormEquivalence

end Papers.arxiv_2411_12322
