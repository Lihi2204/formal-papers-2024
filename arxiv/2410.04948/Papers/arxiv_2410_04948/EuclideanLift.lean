module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté Matolcsi,
   Gábor Somlai, "A lonely weak tile", arXiv:2410.04948v2, https://arxiv.org/abs/2410.04948v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.LatticeFuglede.Basic
public import Papers.arxiv_2410_04948.DiscreteLift

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euclidean Cube-Union Lifting of Non-Tiling and Non-Spectrality

This module formalizes the geometric lifting from $\mathbb{Z}^d$ to $\mathbb{R}^d$ used in
Section 3 (`main.tex:180, 409`) of Kiss, Londner, Matolcsi, and Somlai, *A lonely weak tile*
(`arXiv:2410.04948`), under standard Lean axioms:

1. **Unit-Cube Unions on `EuclideanSpace ℝ (Fin d)`**: `cubeUnion` ($Q + [0, 1)^d$),
   `openCubeUnion` ($Q + (0, 1)^d$), and `closedCubeUnion` ($Q + [0, 1]^d$), with measurability,
   boundedness, volume $|Q|$, and a.e. equivalence across half-open, open, and closed variants.
2. **Continuous Non-Tiling Lift (`isTileZ_of_isTranslationalTile_cubeUnion`)**: if
   $Q + [0, 1)^d$ tiles $\mathbb{R}^d$ by translations, then $Q$ tiles $\mathbb{Z}^d$ (exact
   floor-slice proof).
3. **Continuous Non-Spectrality Lift (`isSpectralZ_of_isSpectralSet_cubeUnion`)**: if
   $Q + [0, 1)^d$ is a spectral set in $\mathbb{R}^d$, then $Q$ is spectral in $\mathbb{Z}^d$,
   via the cube-union Fourier factorization and uniform density of exponential spectra.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Pointwise

namespace Papers.arxiv_2410_04948

/-! ### 1. Unit-Cube Unions on `EuclideanSpace ℝ (Fin d)` -/

section CubeUnion

variable {d : ℕ}

/-- The open unit cube $(0, 1)^d \subset \mathbb{R}^d$. -/
def unitCubeIoo (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1}

theorem unitCubeIoo_def (d : ℕ) :
    unitCubeIoo d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_unitCubeIoo_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCubeIoo d ↔ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by rfl

theorem isOpen_unitCubeIoo (d : ℕ) : IsOpen (unitCubeIoo d) := by
  have hpre : unitCubeIoo d =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp only [mem_unitCubeIoo_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous

theorem measurableSet_unitCubeIoo (d : ℕ) : MeasurableSet (unitCubeIoo d) :=
  (isOpen_unitCubeIoo d).measurableSet

theorem unitCubeIoo_subset_unitCubeIco (d : ℕ) : unitCubeIoo d ⊆ unitCubeIco d :=
  fun _ hx i ↦ Ioo_subset_Ico_self (hx i)

theorem volume_unitCubeIoo (d : ℕ) : volume (unitCubeIoo d) = 1 := by
  have hpre : unitCubeIoo d =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp only [mem_unitCubeIoo_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp [Real.volume_Ioo]

theorem unitCubeIoo_ae_eq_unitCubeIco (d : ℕ) : unitCubeIoo d =ᵐ[volume] unitCubeIco d := by
  rw [ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr (unitCubeIoo_subset_unitCubeIco d)], ?_⟩
  rw [measure_sdiff (unitCubeIoo_subset_unitCubeIco d)
    (measurableSet_unitCubeIoo d).nullMeasurableSet (by simp [volume_unitCubeIoo]),
    volume_unitCubeIco, volume_unitCubeIoo, tsub_self]

/-- Coordinatewise floor vector $\lfloor x \rfloor \in \mathbb{Z}^d$ of $x \in \mathbb{R}^d$. -/
noncomputable def floorVec (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊x i⌋

theorem floorVec_def : floorVec (d := d) = fun x i ↦ ⌊x i⌋ := by rfl

@[simp]
theorem floorVec_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    floorVec x i = ⌊x i⌋ := by rfl

theorem mem_vadd_unitCubeIco_iff_floorVec {q : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ zLatticeVec q +ᵥ unitCubeIco d ↔ floorVec x = q := by
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_unitCubeIco_iff, PiLp.add_apply,
    PiLp.neg_apply, zLatticeVec_apply, Set.mem_Ico, funext_iff, floorVec_apply]
  refine forall_congr' fun i ↦ ?_
  rw [Int.floor_eq_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem floorVec_sub_zLatticeVec (x : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ) :
    floorVec (x - zLatticeVec z) = floorVec x - z := by
  ext i
  simp only [floorVec_apply, Pi.sub_apply, PiLp.sub_apply, zLatticeVec_apply]
  rw [show x i - (z i : ℝ) = x i + ((-z i : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]
  omega

theorem floorVec_add_zLatticeVec (x : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ) :
    floorVec (x + zLatticeVec z) = floorVec x + z := by
  ext i
  simp only [floorVec_apply, Pi.add_apply, PiLp.add_apply, zLatticeVec_apply]
  exact Int.floor_add_intCast (x i) (z i)

/-- The half-open cube union $Q + [0, 1)^d \subset \mathbb{R}^d$ associated to $Q \subseteq
\mathbb{Z}^d$ (`main.tex:409`). -/
def cubeUnion (Q : Set (Fin d → ℤ)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ q ∈ Q, zLatticeVec q +ᵥ unitCubeIco d

theorem cubeUnion_def (Q : Set (Fin d → ℤ)) :
    cubeUnion Q = ⋃ q ∈ Q, zLatticeVec q +ᵥ unitCubeIco d := by rfl

@[simp]
theorem mem_cubeUnion_iff (Q : Set (Fin d → ℤ)) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ cubeUnion Q ↔ floorVec x ∈ Q := by
  simp only [cubeUnion, Set.mem_iUnion, exists_prop, mem_vadd_unitCubeIco_iff_floorVec]
  exact ⟨fun ⟨q, hq, hEq⟩ ↦ hEq ▸ hq, fun hx ↦ ⟨floorVec x, hx, rfl⟩⟩

/-- The open cube union $Q + (0, 1)^d \subset \mathbb{R}^d$ (`main.tex:180`). -/
def openCubeUnion (Q : Set (Fin d → ℤ)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ q ∈ Q, zLatticeVec q +ᵥ unitCubeIoo d

theorem openCubeUnion_def (Q : Set (Fin d → ℤ)) :
    openCubeUnion Q = ⋃ q ∈ Q, zLatticeVec q +ᵥ unitCubeIoo d := by rfl

/-- The closed cube union $Q + [0, 1]^d \subset \mathbb{R}^d$ (`main.tex:180`). -/
def closedCubeUnion (Q : Set (Fin d → ℤ)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ q ∈ Q, zLatticeVec q +ᵥ unitCube d

theorem closedCubeUnion_def (Q : Set (Fin d → ℤ)) :
    closedCubeUnion Q = ⋃ q ∈ Q, zLatticeVec q +ᵥ unitCube d := by rfl

theorem pairwiseDisjoint_vadd_unitCubeIco (Q : Set (Fin d → ℤ)) :
    Q.PairwiseDisjoint fun q ↦ zLatticeVec q +ᵥ unitCubeIco d := by
  intro q₁ _ q₂ _ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rw [mem_vadd_unitCubeIco_iff_floorVec] at hx₁ hx₂
  exact hx₁.symm.trans hx₂

theorem measurableSet_cubeUnion (Q : Set (Fin d → ℤ)) : MeasurableSet (cubeUnion Q) :=
  MeasurableSet.biUnion (Set.to_countable Q) fun q _ ↦
    (measurableSet_unitCubeIco d).const_vadd (zLatticeVec q)

theorem isOpen_openCubeUnion (Q : Set (Fin d → ℤ)) : IsOpen (openCubeUnion Q) :=
  isOpen_biUnion fun q _ ↦ (isOpen_unitCubeIoo d).vadd (zLatticeVec q)

theorem measurableSet_openCubeUnion (Q : Set (Fin d → ℤ)) : MeasurableSet (openCubeUnion Q) :=
  (isOpen_openCubeUnion Q).measurableSet

theorem isCompact_closedCubeUnion {Q : Set (Fin d → ℤ)} (hQ : Q.Finite) :
    IsCompact (closedCubeUnion Q) :=
  hQ.isCompact_biUnion fun q _ ↦ (isCompact_unitCube d).vadd (zLatticeVec q)

theorem isClosed_closedCubeUnion {Q : Set (Fin d → ℤ)} (hQ : Q.Finite) :
    IsClosed (closedCubeUnion Q) :=
  (isCompact_closedCubeUnion hQ).isClosed

theorem measurableSet_closedCubeUnion (Q : Set (Fin d → ℤ)) : MeasurableSet (closedCubeUnion Q) :=
  MeasurableSet.biUnion (Set.to_countable Q) fun q _ ↦
    (measurableSet_unitCube d).const_vadd (zLatticeVec q)

theorem isBounded_cubeUnion {Q : Set (Fin d → ℤ)} (hQ : Q.Finite) :
    Bornology.IsBounded (cubeUnion Q) :=
  (isCompact_closedCubeUnion hQ).isBounded.subset <|
    Set.iUnion₂_mono fun q _ _ hx ↦ by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hx ⊢
      exact unitCubeIco_subset_unitCube d hx

theorem isBounded_openCubeUnion {Q : Set (Fin d → ℤ)} (hQ : Q.Finite) :
    Bornology.IsBounded (openCubeUnion Q) :=
  (isBounded_cubeUnion hQ).subset <|
    Set.iUnion₂_mono fun q _ _ hx ↦ by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hx ⊢
      exact unitCubeIoo_subset_unitCubeIco d hx

theorem isBounded_closedCubeUnion {Q : Set (Fin d → ℤ)} (hQ : Q.Finite) :
    Bornology.IsBounded (closedCubeUnion Q) :=
  (isCompact_closedCubeUnion hQ).isBounded

theorem volume_cubeUnion_finset (Qf : Finset (Fin d → ℤ)) :
    volume (cubeUnion (Qf : Set (Fin d → ℤ))) = (Qf.card : ℝ≥0∞) := by
  have hEq : cubeUnion (Qf : Set (Fin d → ℤ)) = ⋃ q ∈ Qf, zLatticeVec q +ᵥ unitCubeIco d := by
    simp [cubeUnion_def]
  rw [hEq, measure_biUnion_finset (pairwiseDisjoint_vadd_unitCubeIco (Qf : Set (Fin d → ℤ)))
    (fun q _ ↦ (measurableSet_unitCubeIco d).const_vadd (zLatticeVec q))]
  simp [measure_vadd, volume_unitCubeIco]

private theorem vadd_ae_eq_vadd_of_ae_eq {s₁ s₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hae : s₁ =ᵐ[volume] s₂) (a : EuclideanSpace ℝ (Fin d)) :
    (a +ᵥ s₁ : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] (a +ᵥ s₂) := by
  have hs : ∀ u v : Set (EuclideanSpace ℝ (Fin d)), (a +ᵥ u) \ (a +ᵥ v) = a +ᵥ (u \ v) :=
    fun _ _ ↦ by ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]
  exact ae_eq_set.mp hae

private theorem biUnion_ae_eq_of_ae_eq {Q : Set (Fin d → ℤ)}
    {f g : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ q ∈ Q, f q =ᵐ[volume] g q) :
    (⋃ q ∈ Q, f q) =ᵐ[volume] (⋃ q ∈ Q, g q) := by
  rw [ae_eq_set]
  constructor
  · refine measure_mono_null (t := ⋃ q ∈ Q, f q \ g q) ?_ ?_
    · intro x ⟨hx1, hx2⟩
      rcases Set.mem_iUnion₂.mp hx1 with ⟨q, hq, hxq⟩
      exact Set.mem_iUnion₂.mpr ⟨q, hq, hxq, fun hxg ↦ hx2 (Set.mem_iUnion₂.mpr ⟨q, hq, hxg⟩)⟩
    · exact (measure_biUnion_null_iff (Set.to_countable Q)).mpr fun q hq ↦ (ae_eq_set.mp (h q hq)).1
  · refine measure_mono_null (t := ⋃ q ∈ Q, g q \ f q) ?_ ?_
    · intro x ⟨hx1, hx2⟩
      rcases Set.mem_iUnion₂.mp hx1 with ⟨q, hq, hxq⟩
      exact Set.mem_iUnion₂.mpr ⟨q, hq, hxq, fun hxf ↦ hx2 (Set.mem_iUnion₂.mpr ⟨q, hq, hxf⟩)⟩
    · exact (measure_biUnion_null_iff (Set.to_countable Q)).mpr fun q hq ↦ (ae_eq_set.mp (h q hq)).2

theorem openCubeUnion_ae_eq_cubeUnion (Q : Set (Fin d → ℤ)) :
    openCubeUnion Q =ᵐ[volume] cubeUnion Q :=
  biUnion_ae_eq_of_ae_eq fun q _ ↦
    vadd_ae_eq_vadd_of_ae_eq (unitCubeIoo_ae_eq_unitCubeIco d) (zLatticeVec q)

theorem cubeUnion_ae_eq_closedCubeUnion (Q : Set (Fin d → ℤ)) :
    cubeUnion Q =ᵐ[volume] closedCubeUnion Q :=
  biUnion_ae_eq_of_ae_eq fun q _ ↦
    vadd_ae_eq_vadd_of_ae_eq (unitCubeIco_ae_eq_unitCube d) (zLatticeVec q)

end CubeUnion

/-! ### 2. Continuous Non-Tiling Lift (`IsTranslationalTile (cubeUnion Q) → IsTileZ Q`) -/

section ContinuousNonTiling

variable {d : ℕ}

private theorem mem_vadd_cubeUnion_add_zLatticeVec_iff {Q : Set (Fin d → ℤ)}
    (x₀ t : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    x₀ + zLatticeVec n ∈ t +ᵥ cubeUnion Q ↔ n + floorVec (x₀ - t) ∈ Q := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_cubeUnion_iff]
  have hrew : -t + (x₀ + zLatticeVec n) = (x₀ - t) + zLatticeVec n := by abel
  rw [hrew, floorVec_add_zLatticeVec, add_comm]

/-- **Continuous non-tiling lift** (`[tao]`, `[tnos]`, `main.tex:409`): if $Q \subseteq
\mathbb{Z}^d$ is a subset such that $Q + [0, 1)^d$ is a translational tile of $\mathbb{R}^d$, then
$Q$ tiles $\mathbb{Z}^d$ by translations. -/
theorem isTileZ_of_isTranslationalTile_cubeUnion {Q : Set (Fin d → ℤ)}
    (htile : IsTranslationalTile (cubeUnion Q)) : IsTileZ Q := by
  obtain ⟨_, hpos, _, T, hae⟩ := isTranslationalTile_iff_exists_ae_unique.mp htile
  have hQ_ne : Q.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    simp [cubeUnion_def] at hpos
  let bad : Set (EuclideanSpace ℝ (Fin d)) := {x | ¬ ∃! t, t ∈ T ∧ x ∈ t +ᵥ cubeUnion Q}
  have hbad_null : volume bad = 0 := mem_ae_iff.mp hae
  let shiftedBad : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n : Fin d → ℤ, (-zLatticeVec n) +ᵥ bad
  have hshifted_null : volume shiftedBad = 0 :=
    measure_iUnion_null fun n ↦ by rw [measure_vadd, hbad_null]
  have hex_good : ∃ x₀ : EuclideanSpace ℝ (Fin d), x₀ ∉ shiftedBad := by
    by_contra hall
    push Not at hall
    have huniv : shiftedBad = Set.univ := Set.eq_univ_of_forall hall
    have hvol0 : volume (unitCubeIco d) = 0 :=
      measure_mono_null (Set.subset_univ _) (huniv ▸ hshifted_null)
    rw [volume_unitCubeIco] at hvol0
    exact one_ne_zero hvol0
  obtain ⟨x₀, hx₀⟩ := hex_good
  have hgood (n : Fin d → ℤ) : ∃! t, t ∈ T ∧ x₀ + zLatticeVec n ∈ t +ᵥ cubeUnion Q := by
    by_contra hnot
    apply hx₀
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg, add_comm]
    exact hnot
  let m : EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) := fun t ↦ -floorVec (x₀ - t)
  have hm_iff (t : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
      x₀ + zLatticeVec n ∈ t +ᵥ cubeUnion Q ↔ n - m t ∈ Q := by
    rw [mem_vadd_cubeUnion_add_zLatticeVec_iff]
    simp [m, sub_eq_add_neg]
  rw [isTileZ_iff]
  refine ⟨m '' T, (isTileWithZ_iff Q (m '' T)).mpr ⟨hQ_ne, fun n ↦ ?_⟩⟩
  rcases hgood n with ⟨t₀, ⟨ht₀T, ht₀_mem⟩, ht₀_uniq⟩
  refine ⟨m t₀, ⟨⟨t₀, ht₀T, rfl⟩, (hm_iff t₀ n).mp ht₀_mem⟩, ?_⟩
  rintro l ⟨⟨t₁, ht₁T, rfl⟩, hn_mem⟩
  exact congrArg m (ht₀_uniq t₁ ⟨ht₁T, (hm_iff t₁ n).mpr hn_mem⟩)

theorem not_isTranslationalTile_cubeUnion_of_not_isTileZ {Q : Set (Fin d → ℤ)}
    (hnot : ¬ IsTileZ Q) : ¬ IsTranslationalTile (cubeUnion Q) :=
  fun h ↦ hnot (isTileZ_of_isTranslationalTile_cubeUnion h)

end ContinuousNonTiling

/-! ### 3. Continuous Non-Spectrality Lift (`IsSpectralSet (cubeUnion Q) → IsSpectralZ Q`) -/

section ContinuousNonSpectrality

variable {d : ℕ}

private theorem unitIntervalFourier_ne_zero {u : ℝ} (hu : |u| < 1) :
    (∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I)) ≠ 0 := by
  by_cases h0 : u = 0
  · subst h0
    simp
  · set c : ℂ := -((2 * Real.pi * u : ℝ) : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := by
      have hru : (2 * Real.pi * u : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) h0
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hru)) Complex.I_ne_zero
    have hderiv (t : ℝ) :
        HasDerivAt (fun s : ℝ ↦ c⁻¹ * Complex.exp (c * (s : ℂ)))
          (Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t :=
        (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1
      have h3 : HasDerivAt (fun s : ℝ ↦ c⁻¹ * Complex.exp (c * (s : ℂ)))
          (c⁻¹ * (Complex.exp (c * (t : ℂ)) * c)) t :=
        h2.const_mul c⁻¹
      have hval : c⁻¹ * (Complex.exp (c * (t : ℂ)) * c) =
          Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I) := by
        rw [mul_comm (Complex.exp _) c, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
        congr 1
        dsimp [c]
        push_cast
        ring
      rwa [hval] at h3
    have hint :
        (∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * u * t : ℝ) * Complex.I)) =
          c⁻¹ * (Complex.exp c - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
      ring
    rw [hint]
    intro heq
    have hexp1 : Complex.exp c = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (inv_ne_zero hc_ne))
    rcases Complex.exp_eq_one_iff.mp hexp1 with ⟨m, hm⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hC : (-u : ℂ) = (m : ℂ) := by
      refine mul_right_cancel₀ h2piI ?_
      calc
        (-u : ℂ) * (2 * Real.pi * Complex.I) = c := by dsimp [c]; push_cast; ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    have hR : -u = (m : ℝ) := by exact_mod_cast hC
    have hm_abs : |(m : ℝ)| < 1 := by rw [← hR, abs_neg]; exact hu
    have hm_lt : m < 1 := by exact_mod_cast (abs_lt.mp hm_abs).2
    have hm_gt : (-1 : ℤ) < m := by exact_mod_cast (abs_lt.mp hm_abs).1
    have hm0 : m = 0 := by omega
    rw [hm0, Int.cast_zero] at hR
    exact h0 (by linarith)

private theorem fourierMeasure_restrict_vadd_unitCubeIco (q : Fin d → ℤ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierMeasure (volume.restrict (zLatticeVec q +ᵥ unitCubeIco d)) ξ =
      star (expZ (fun i ↦ ξ i) q) *
        ∏ i : Fin d, ∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * ξ i * t : ℝ) * Complex.I) := by
  have hbox : zLatticeVec q +ᵥ unitCubeIco d =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (q i : ℝ) ((q i : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_unitCubeIco_iff, PiLp.add_apply,
      PiLp.neg_apply, zLatticeVec_apply, Set.mem_Ico, Set.mem_ofPred_eq]
    refine forall_congr' fun i ↦ ?_
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hbox, fourierMeasure_restrict_pi_Ico (fun i ↦ (q i : ℝ)) (fun i ↦ (q i : ℝ) + 1)
    (fun i ↦ by linarith)]
  have hshift (i : Fin d) :
      (∫ t in (q i : ℝ)..((q i : ℝ) + 1),
        Complex.exp (-(2 * Real.pi * ξ i * t : ℝ) * Complex.I)) =
        Complex.exp (-(2 * Real.pi * ((q i : ℝ) * ξ i) : ℝ) * Complex.I) *
          ∫ s in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * ξ i * s : ℝ) * Complex.I) := by
    have hcomp := intervalIntegral.integral_comp_add_right
      (f := fun t : ℝ ↦ Complex.exp (-(2 * Real.pi * ξ i * t : ℝ) * Complex.I))
      (a := (0 : ℝ)) (b := (1 : ℝ)) (q i : ℝ)
    rw [zero_add, add_comm (1 : ℝ) (q i : ℝ)] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hshift, Finset.prod_mul_distrib]
  congr 1
  rw [← Complex.exp_sum, expZ_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

private theorem fourier_indicator_cubeUnion (Qf : Finset (Fin d → ℤ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 ((cubeUnion (Qf : Set (Fin d → ℤ))).indicator (fun _ ↦ (1 : ℂ))) ξ =
      star (fourierFinsetZ Qf (fun i ↦ ξ i)) *
        ∏ i : Fin d, ∫ t in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * ξ i * t : ℝ) * Complex.I) := by
  rw [fourier_indicator_eq_fourierMeasure (measurableSet_cubeUnion _), fourierMeasure_def]
  have hEq : cubeUnion (Qf : Set (Fin d → ℤ)) = ⋃ q ∈ Qf, zLatticeVec q +ᵥ unitCubeIco d := by
    simp [cubeUnion_def]
  have hdisj : (Qf : Set (Fin d → ℤ)).PairwiseDisjoint fun q ↦ zLatticeVec q +ᵥ unitCubeIco d :=
    pairwiseDisjoint_vadd_unitCubeIco _
  have hint (q : Fin d → ℤ) (_ : q ∈ Qf) :
      IntegrableOn (expChar ξ) (zLatticeVec q +ᵥ unitCubeIco d) volume := by
    have hfin : volume.restrict (zLatticeVec q +ᵥ unitCubeIco d) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ, measure_vadd, volume_unitCubeIco]
      exact ENNReal.one_lt_top
    have : IsFiniteMeasure (volume.restrict (zLatticeVec q +ᵥ unitCubeIco d)) := ⟨hfin⟩
    exact Integrable.of_bound (continuous_expChar ξ).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by rw [norm_expChar])
  rw [hEq, integral_biUnion_finset Qf
    (fun q _ ↦ (measurableSet_unitCubeIco d).const_vadd (zLatticeVec q)) hdisj hint]
  simp_rw [← fourierMeasure_def, fourierMeasure_restrict_vadd_unitCubeIco, ← Finset.sum_mul,
    fourierFinsetZ_apply, star_sum]

private theorem card_le_of_pairwise_fourierFinsetZ {Qf : Finset (Fin d → ℤ)} (hQf : Qf.Nonempty)
    {F : Finset (EuclideanSpace ℝ (Fin d))}
    (horth : (F : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun ξ₁ ξ₂ ↦
      fourierFinsetZ Qf (fun i ↦ (ξ₁ - ξ₂) i) = 0) :
    F.card ≤ Qf.card := by
  have hQpos : (Qf.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hQf).ne'
  let v : F → (Qf → ℂ) := fun ξ q ↦ expZ (fun i ↦ ξ.1 i) q.1
  have hlin : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ξ₀
    have hsum : ∑ q ∈ Qf, (∑ ξ : F, c ξ * expZ (fun i ↦ ξ.1 i) q) *
        star (expZ (fun i ↦ ξ₀.1 i) q) = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have h0 := congr_fun hc ⟨q, hq⟩
      have h0' : (∑ ξ : F, c ξ * expZ (fun i ↦ ξ.1 i) q) = 0 := by
        simpa [v, smul_eq_mul] using h0
      rw [h0', zero_mul]
    have hswap :
        (∑ q ∈ Qf, (∑ ξ : F, c ξ * expZ (fun i ↦ ξ.1 i) q) * star (expZ (fun i ↦ ξ₀.1 i) q)) =
          ∑ ξ : F, c ξ * fourierFinsetZ Qf (fun i ↦ (ξ.1 - ξ₀.1) i) := by
      have hterm (q : Fin d → ℤ) :
          (∑ ξ : F, c ξ * expZ (fun i ↦ ξ.1 i) q) * star (expZ (fun i ↦ ξ₀.1 i) q) =
            ∑ ξ : F, c ξ * expZ (fun i ↦ (ξ.1 - ξ₀.1) i) q := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [mul_assoc, expZ_apply, expZ_apply, expZ_apply, Complex.star_def, ← Complex.exp_conj,
          ← Complex.exp_add]
        congr 2
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, PiLp.sub_apply]
        rw [Complex.ofReal_sum, Complex.ofReal_sum, Complex.ofReal_sum,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        push_cast
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [← Finset.mul_sum, fourierFinsetZ_apply]
    rw [hswap] at hsum
    have hsingle :
        (∑ ξ : F, c ξ * fourierFinsetZ Qf (fun i ↦ (ξ.1 - ξ₀.1) i)) = c ξ₀ * (Qf.card : ℂ) := by
      rw [Finset.sum_eq_single ξ₀]
      · simp [fourierFinsetZ_apply, expZ_apply]
      · intro ξ _ hne
        have h0 := horth ξ.2 ξ₀.2 (Subtype.coe_ne_coe.mpr hne)
        dsimp only at h0
        rw [h0, mul_zero]
      · intro habs; exact (habs (Finset.mem_univ ξ₀)).elim
    rw [hsingle] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hQpos
  have hcard := hlin.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

/-- **Continuous non-spectrality lift** (`[tao]`, `[tnos]`, `main.tex:409`): if $Q \subseteq
\mathbb{Z}^d$ is finite and $Q + [0, 1)^d$ is a spectral set in $\mathbb{R}^d$, then $Q$ is
spectral in $\mathbb{Z}^d$. -/
theorem isSpectralZ_of_isSpectralSet_cubeUnion {Q : Set (Fin d → ℤ)} (hQ_fin : Q.Finite)
    (hspec : IsSpectralSet (cubeUnion Q)) : IsSpectralZ Q := by
  classical
  let Qf : Finset (Fin d → ℤ) := hQ_fin.toFinset
  have hQf_coe : (Qf : Set (Fin d → ℤ)) = Q := hQ_fin.coe_toFinset
  have hvol : volume (cubeUnion Q) = (Qf.card : ℝ≥0∞) := by
    rw [← hQf_coe, volume_cubeUnion_finset]
  have hQf_ne : Qf.Nonempty := by
    have hpos := hspec.volume_pos
    rw [hvol] at hpos
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨Λ, hΛ⟩ := exists_isExponentialOrthogonalBasis_iff_isSpectralSet.mpr hspec
  have hdens : HasUniformDensity Λ (Qf.card : ℝ) := by
    have hd := hasUniformDensity_of_isExponentialOrthogonalBasis hΛ
    rwa [hvol, ENNReal.toReal_natCast] at hd
  have horth_all : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ →
      𝓕 ((cubeUnion Q).indicator (fun _ ↦ (1 : ℂ))) (l₁ - l₂) = 0 :=
    (isExponentialOrthogonal_iff_fourier_sub_eq_zero (measurableSet_cubeUnion Q)
      hΛ.volume_ne_top).mp hΛ.isExponentialOrthogonal
  have hcube_orth (ξ₀ : EuclideanSpace ℝ (Fin d)) :
      (Λ ∩ (ξ₀ +ᵥ unitCubeIco d)).Pairwise fun l₁ l₂ ↦
        fourierFinsetZ Qf (fun i ↦ (l₁ - l₂) i) = 0 := by
    intro l₁ hl₁ l₂ hl₂ hne
    have h0 := horth_all l₁ hl₁.1 l₂ hl₂.1 hne
    rw [← hQf_coe, fourier_indicator_cubeUnion] at h0
    have hprod_ne :
        (∏ i : Fin d, ∫ t in (0 : ℝ)..1,
          Complex.exp (-(2 * Real.pi * (l₁ - l₂) i * t : ℝ) * Complex.I)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ unitIntervalFourier_ne_zero ?_
      have h1 := (mem_unitCubeIco_iff.mp (Set.mem_vadd_set_iff_neg_vadd_mem.mp hl₁.2)) i
      have h2 := (mem_unitCubeIco_iff.mp (Set.mem_vadd_set_iff_neg_vadd_mem.mp hl₂.2)) i
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, Set.mem_Ico] at h1 h2
      rw [PiLp.sub_apply, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hstar0 : star (fourierFinsetZ Qf (fun i ↦ (l₁ - l₂) i)) = 0 :=
      (mul_eq_zero.mp h0).resolve_right hprod_ne
    simpa using congrArg star hstar0
  have hcube_fin_le (ξ₀ : EuclideanSpace ℝ (Fin d)) :
      (Λ ∩ (ξ₀ +ᵥ unitCubeIco d)).Finite ∧ (Λ ∩ (ξ₀ +ᵥ unitCubeIco d)).ncard ≤ Qf.card := by
    have hfin : (Λ ∩ (ξ₀ +ᵥ unitCubeIco d)).Finite := by
      obtain ⟨R, _, hR'⟩ := hdens 1 one_pos
      refine (hR' (max R 1) (le_max_left R 1) ξ₀).1.subset (Set.inter_subset_inter_right Λ ?_)
      intro y hy
      rw [Set.mem_vadd_set_iff_neg_vadd_mem] at hy ⊢
      intro i
      have hi := (mem_unitCubeIco_iff.mp hy) i
      exact ⟨hi.1, le_trans hi.2.le (le_max_right R 1)⟩
    refine ⟨hfin, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ hfin]
    refine card_le_of_pairwise_fourierFinsetZ hQf_ne ?_
    simpa [Set.Finite.coe_toFinset] using hcube_orth ξ₀
  have hex_full : ∃ ξ₀ : EuclideanSpace ℝ (Fin d),
      (Λ ∩ (ξ₀ +ᵥ unitCubeIco d)).ncard = Qf.card := by
    by_contra hno
    push Not at hno
    have hle_sub (ξ₀ : EuclideanSpace ℝ (Fin d)) :
        (Λ ∩ (ξ₀ +ᵥ unitCubeIco d)).ncard ≤ Qf.card - 1 := by
      have h1 := (hcube_fin_le ξ₀).2
      have h2 := hno ξ₀
      omega
    obtain ⟨R, _, hR'⟩ := hdens (1 / 2) (by norm_num)
    have htend : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) / (m : ℝ)) ^ d) atTop (nhds 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + (m : ℝ)⁻¹) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      have h2 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) / (m : ℝ))) atTop (nhds 1) :=
        h1.congr' <| (Filter.eventually_ge_atTop 1).mono fun m hm ↦ by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hm0]
      simpa using h2.pow d
    have hev_ratio : ∀ᶠ m : ℕ in atTop,
        ((Qf.card - 1 : ℕ) : ℝ) * (((m + 1 : ℝ) / (m : ℝ)) ^ d) < (Qf.card : ℝ) - 1 / 2 := by
      have hlim : Tendsto (fun m : ℕ ↦ ((Qf.card - 1 : ℕ) : ℝ) * (((m + 1 : ℝ) / (m : ℝ)) ^ d))
          atTop (nhds (((Qf.card - 1 : ℕ) : ℝ) * 1)) :=
        tendsto_const_nhds.mul htend
      have hlt : ((Qf.card - 1 : ℕ) : ℝ) * 1 < (Qf.card : ℝ) - 1 / 2 := by
        have hpos : 1 ≤ Qf.card := Finset.card_pos.mpr hQf_ne
        rw [mul_one, Nat.cast_sub hpos, Nat.cast_one]
        linarith
      exact (tendsto_order.mp hlim).2 _ hlt
    have hev_big : ∀ᶠ m : ℕ in atTop, R ≤ (m : ℝ) ∧ 1 ≤ m :=
      (tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop R)).and
        (Filter.eventually_ge_atTop 1)
    obtain ⟨m, hratio, hRm, hm1⟩ := (hev_ratio.and hev_big).exists
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcov : Λ ∩ ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ closedCube d (m : ℝ)) ⊆
        ⋃ n ∈ (Finset.univ : Finset (Fin d → Fin (m + 1))),
          Λ ∩ (zLatticeVec (fun i ↦ (n i : ℤ)) +ᵥ unitCubeIco d) := by
      intro x ⟨hxΛ, hxC⟩
      rw [zero_vadd, mem_closedCube_iff] at hxC
      have hfl_lt (i : Fin d) : Int.toNat ⌊x i⌋ < m + 1 := by
        have h1 : (0 : ℝ) ≤ x i := (hxC i).1
        have h2 : x i ≤ (m : ℝ) := (hxC i).2
        have hfl0 : 0 ≤ ⌊x i⌋ := Int.floor_nonneg.mpr h1
        have hflm : ⌊x i⌋ ≤ (m : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
        omega
      let n : Fin d → Fin (m + 1) := fun i ↦ ⟨Int.toNat ⌊x i⌋, hfl_lt i⟩
      refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_univ n, hxΛ, ?_⟩
      rw [mem_vadd_unitCubeIco_iff_floorVec]
      ext i
      have h1 : (0 : ℝ) ≤ x i := (hxC i).1
      simpa [n, floorVec_apply] using (Int.toNat_of_nonneg (Int.floor_nonneg.mpr h1)).symm
    have hfin_u : (⋃ n ∈ (Finset.univ : Finset (Fin d → Fin (m + 1))),
        Λ ∩ (zLatticeVec (fun i ↦ (n i : ℤ)) +ᵥ unitCubeIco d)).Finite :=
      (Finset.finite_toSet _).biUnion fun n _ ↦ (hcube_fin_le _).1
    have hcard_le :
        (Λ ∩ ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ closedCube d (m : ℝ))).ncard ≤
          (m + 1) ^ d * (Qf.card - 1) := by
      calc
        (Λ ∩ ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ closedCube d (m : ℝ))).ncard
            ≤ (⋃ n ∈ (Finset.univ : Finset (Fin d → Fin (m + 1))),
                Λ ∩ (zLatticeVec (fun i ↦ (n i : ℤ)) +ᵥ unitCubeIco d)).ncard :=
              Set.ncard_le_ncard hcov hfin_u
        _ ≤ ∑ n ∈ (Finset.univ : Finset (Fin d → Fin (m + 1))),
              (Λ ∩ (zLatticeVec (fun i ↦ (n i : ℤ)) +ᵥ unitCubeIco d)).ncard := by
              have hfin_each : ∀ n ∈ (Finset.univ : Finset (Fin d → Fin (m + 1))),
                  (Λ ∩ (zLatticeVec (fun i ↦ (n i : ℤ)) +ᵥ unitCubeIco d)).Finite :=
                fun n _ ↦ (hcube_fin_le _).1
              have hEq :
                  (⋃ n ∈ (Finset.univ : Finset (Fin d → Fin (m + 1))),
                    Λ ∩ (zLatticeVec (fun i ↦ (n i : ℤ)) +ᵥ unitCubeIco d)) =
                  (((Finset.univ : Finset (Fin d → Fin (m + 1))).biUnion fun n ↦
                    (hfin_each n (Finset.mem_univ n)).toFinset) : Set _) := by
                ext y; simp
              rw [hEq, Set.ncard_coe_finset]
              refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun n _ ↦ ?_)
              rw [Set.ncard_eq_toFinset_card _ (hfin_each n (Finset.mem_univ n))]
        _ ≤ ∑ _n ∈ (Finset.univ : Finset (Fin d → Fin (m + 1))), (Qf.card - 1) :=
              Finset.sum_le_sum fun n _ ↦ hle_sub _
        _ = (m + 1) ^ d * (Qf.card - 1) := by simp [Fintype.card_fin]
    have hdens_m := (hR' (m : ℝ) hRm 0).2
    have hdiv_le :
        ((Λ ∩ ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ closedCube d (m : ℝ))).ncard : ℝ) / (m : ℝ) ^ d ≤
          ((Qf.card - 1 : ℕ) : ℝ) * (((m + 1 : ℝ) / (m : ℝ)) ^ d) := by
      have hcast :
          ((Λ ∩ ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ closedCube d (m : ℝ))).ncard : ℝ) ≤
            ((m + 1 : ℝ) ^ d) * ((Qf.card - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard_le
      rw [div_le_iff₀ (pow_pos hm_pos d), div_pow]
      have hm_pow : (m : ℝ) ^ d ≠ 0 := (pow_pos hm_pos d).ne'
      calc
        ((Λ ∩ ((0 : EuclideanSpace ℝ (Fin d)) +ᵥ closedCube d (m : ℝ))).ncard : ℝ)
            ≤ ((m + 1 : ℝ) ^ d) * ((Qf.card - 1 : ℕ) : ℝ) := hcast
        _ = ((Qf.card - 1 : ℕ) : ℝ) * ((m + 1 : ℝ) ^ d / (m : ℝ) ^ d) * (m : ℝ) ^ d := by
            field_simp [hm_pow]
    have habs := (abs_lt.mp hdens_m).1
    linarith
  obtain ⟨ξ₀, hξ₀_card⟩ := hex_full
  let S : Set (Fin d → ℝ) := (fun x : EuclideanSpace ℝ (Fin d) ↦ fun i ↦ x i) ''
    (Λ ∩ (ξ₀ +ᵥ unitCubeIco d))
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin d) ↦ fun i ↦ x i) :=
    fun x y h ↦ (EuclideanSpace.equiv (Fin d) ℝ).injective h
  rw [isSpectralZ_iff]
  refine ⟨S, (isSpectrumZ_iff Q S).mpr ⟨Qf, hQf_coe, hQf_ne, (hcube_fin_le ξ₀).1.image _, ?_, ?_⟩⟩
  · rw [Set.ncard_image_of_injective _ hinj, hξ₀_card]
  · rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ hne
    have hne' : l₁ ≠ l₂ := fun h ↦ hne (by rw [h])
    exact hcube_orth ξ₀ hl₁ hl₂ hne'

theorem not_isSpectralSet_cubeUnion_of_not_isSpectralZ {Q : Set (Fin d → ℤ)} (hQ_fin : Q.Finite)
    (hnot : ¬ IsSpectralZ Q) : ¬ IsSpectralSet (cubeUnion Q) :=
  fun h ↦ hnot (isSpectralZ_of_isSpectralSet_cubeUnion hQ_fin h)

end ContinuousNonSpectrality

end Papers.arxiv_2410_04948
