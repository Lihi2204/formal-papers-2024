module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Burkart, Alastair N. Fletcher, Daniel
   A. Nicks, "Interpolating quasiregular power mappings", arXiv:2411.10190,
   https://arxiv.org/abs/2411.10190, DOI: https://doi.org/10.1090/tran/9529. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quasiregular.Zorich
public import Papers.arxiv_2411_10190.PiecewiseLinear

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Slab Extension of the Piecewise-Linear Interpolation Map

This module formalizes the reflection extension equation and Lemma 4 of Burkart, Fletcher, and
Nicks (*Interpolating quasiregular power mappings*,
`arXiv:2411.10190`), extending `alphaPrime` from $U = [-1, 1]^2 \times [0, 1]$ by odd-plane
reflections to `alphaSlab` on $(\mathbb{R}^2 \times [0, 1]) \setminus F$, and establishing its
boundary formulas, `zorichGroup`-equivariance, one-sided flap limits, continuity, local Lipschitz
regularity, and `(36, 36)`-quasiregularity on the interior of the slab domain.

## Main declarations

- `Papers.arxiv_2411_10190.flapsGridF`, `slabDomain`, `beamPrism`, `targetBeamPrism`,
  `beamLinearIso`, `beamToUnit`, `unitToTargetBeam`: flap grid $F$, slab domain
  $(\mathbb{R}^2 \times [0, 1]) \setminus F$, closed beam prisms, and beam affine isometries.
- `Papers.arxiv_2411_10190.alphaBeam`, `alphaSlab`: beam-wise and global reflection extension
  $\alpha : (\mathbb{R}^2 \times [0, 1]) \setminus F \to \mathbb{R}^2 \times [0, 3]$.
- `Papers.arxiv_2411_10190.alphaSlab_reflect_odd`, `alphaSlab_top`, `alphaSlab_base`,
  `exists_alphaBeam_zorichGroup`, `alphaSlab_zorichGroup`, `alphaSlab_flap_limits_single`,
  `alphaSlab_flap_limits_corner`, `alphaSlab_zaxis`: reflection identity
  and Lemma 4 parts (i)–(iv).
- `Papers.arxiv_2411_10190.lipschitzOnWith_alphaSlab_upper`, `continuousOn_alphaSlab`,
  `locallyLipschitzOn_alphaSlab`, `isQuasiregularOn_alphaBeam`, `isQuasiregularOn_alphaSlab`:
  continuity, local Lipschitz regularity, and `(36, 36)`-quasiregularity.

## Source correspondence

- `BFN_interp.tex`:
  - Flap grid $F$ and domain $(\mathbb{R}^2 \times [0, 1]) \setminus F$: `flapsGridF`, `slabDomain`.
  - `\label{defn_alpha}`: `alphaBeam_reflect_odd`, `alphaSlab_reflect_odd`.
  - `\label{lem:2}` (i)–(iv): `alphaSlab_top`, `alphaSlab_base`, `alphaSlab_zorichGroup`,
    `exists_alphaBeam_zorichGroup`, `alphaSlab_flap_limits_single`,
    `alphaSlab_flap_limits_corner`, `continuousOn_alphaSlab`, `isQuasiregularOn_alphaSlab`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_10190

section PrivateHelpers

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma neg_one_zpow_mul_self (k : ℤ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]; exact Even.neg_one_zpow ⟨k, rfl⟩

private lemma abs_neg_one_zpow (k : ℤ) : |(-1 : ℝ) ^ k| = 1 := by
  rw [abs_zpow, abs_neg, abs_one, one_zpow]

private lemma neg_one_zpow_odd_sub {k : ℤ} (hk : Odd k) (n : ℤ) :
    (-1 : ℝ) ^ (k - n) = -((-1 : ℝ) ^ n) := by
  obtain ⟨q, rfl⟩ := hk
  rw [show (2 * q + 1 - n : ℤ) = (2 * (q - n) + 1) + n by ring,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), Odd.neg_one_zpow ⟨q - n, rfl⟩, neg_one_mul]

private lemma zorichBeamIdx_eq_of_mem_Ico {k : ℤ} {t : ℝ}
    (h1 : 2 * (k : ℝ) - 1 ≤ t) (h2 : t < 2 * (k : ℝ) + 1) : zorichBeamIdx t = k :=
  Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma int_eq_of_two_mul_mem_Icc {a b : ℤ}
    (h1 : 2 * (b : ℝ) - 1 ≤ 2 * (a : ℝ)) (h2 : 2 * (a : ℝ) ≤ 2 * (b : ℝ) + 1) : a = b := by
  have h1' : 2 * b - 1 ≤ 2 * a := by exact_mod_cast h1
  have h2' : 2 * a ≤ 2 * b + 1 := by exact_mod_cast h2
  omega

private lemma zorichReflect_zero_zero (a : ℝ) (x : E3) : zorichReflect 0 a x 0 = 2 * a - x 0 := by
  simp [zorichReflect_apply]
private lemma zorichReflect_zero_one (a : ℝ) (x : E3) : zorichReflect 0 a x 1 = x 1 := by
  simp [zorichReflect_apply]
private lemma zorichReflect_one_zero (a : ℝ) (x : E3) : zorichReflect 1 a x 0 = x 0 := by
  simp [zorichReflect_apply]
private lemma zorichReflect_one_one (a : ℝ) (x : E3) : zorichReflect 1 a x 1 = 2 * a - x 1 := by
  simp [zorichReflect_apply]

private lemma norm_coord_vec (j : Fin 3) (s : ℝ) :
    ‖(WithLp.toLp 2 fun k : Fin 3 ↦ if k = j then s else 0 : E3)‖ = |s| := by
  have hsq : ‖(WithLp.toLp 2 fun k : Fin 3 ↦ if k = j then s else 0 : E3)‖ ^ 2 = |s| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; fin_cases j <;> simp
  nlinarith [norm_nonneg (WithLp.toLp 2 fun k : Fin 3 ↦ if k = j then s else 0 : E3), abs_nonneg s]

private lemma minNorm_conj_iso (O : E3 ≃ₗᵢ[ℝ] E3) (T : E3 →L[ℝ] E3) :
    ((O : E3 →L[ℝ] E3).comp (T.comp (O : E3 →L[ℝ] E3))).minNorm = T.minNorm := by
  rw [ContinuousLinearMap.minNorm_def, ContinuousLinearMap.minNorm_def]
  congr 1; ext r; simp only [mem_image, ContinuousLinearMap.comp_apply]
  exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨O x, by rwa [mem_sphere_zero_iff_norm, O.norm_map,
      ← mem_sphere_zero_iff_norm], by simpa [O.norm_map] using hr⟩,
    fun ⟨y, hy, hr⟩ ↦ ⟨O.symm y, by rwa [mem_sphere_zero_iff_norm, O.symm.norm_map,
      ← mem_sphere_zero_iff_norm], by simpa [O.norm_map] using hr⟩⟩

private lemma volume_coord_eq_zero (j : Fin 3) (c : ℝ) : volume {x : E3 | x j = c} = 0 := by
  let φ : E3 →ₗ[ℝ] ℝ := ⟨⟨fun x ↦ x j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let x₀ : E3 := WithLp.toLp 2 fun k : Fin 3 ↦ if k = j then c else 0
  have hker : LinearMap.ker φ ≠ ⊤ := fun htop ↦ by
    have h0 : φ (WithLp.toLp 2 fun k : Fin 3 ↦ if k = j then 1 else 0) = 0 :=
      LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)
    change (if j = j then (1 : ℝ) else 0) = 0 at h0; simp at h0
  have heq : {x : E3 | x j = c} = (fun y ↦ y + x₀) '' (LinearMap.ker φ : Set E3) := by
    ext x; refine ⟨fun hx ↦ ⟨x - x₀, ?_, sub_add_cancel x x₀⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
    · change x j - (if j = j then c else 0) = 0; simp [sub_eq_zero.mpr hx]
    · rw [← hxy]; have hy0 : y j = 0 := hy; simp [x₀, hy0]
  rw [heq, image_add_right, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume (LinearMap.ker φ) hker

private lemma alphaPrime_coord2 (u : E3) :
    (alphaPrime u) 2 = (alphaPrimeSector (min |u 0| |u 1|) (max |u 0| |u 1|) (u 2)).2.2 := by
  rw [alphaPrime_def]; dsimp only; split_ifs <;> rfl

private lemma alphaPrime_max_abs (u : E3) :
    max |(alphaPrime u) 0| |(alphaPrime u) 1| =
      max |(alphaPrimeSector (min |u 0| |u 1|) (max |u 0| |u 1|) (u 2)).1|
        |(alphaPrimeSector (min |u 0| |u 1|) (max |u 0| |u 1|) (u 2)).2.1| := by
  have hs : ∀ t : ℝ, |(if 0 ≤ t then (1 : ℝ) else -1)| = 1 := fun t ↦ by split_ifs <;> norm_num
  rw [alphaPrime_def]; dsimp only; by_cases h : |u 0| ≤ |u 1|
  · simp only [h, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, hs, one_mul]
  · simp only [h, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul, hs, one_mul,
      max_comm]

private lemma alphaPrime_z_eq_zero_iff {u : E3} (hu : u ∈ unitPrismU) :
    (alphaPrime u) 2 = 0 ↔ u 2 = 0 ∨ ((|u 0| = 1 ∨ |u 1| = 1) ∧ u 2 ≤ 1 / 2) := by
  have hb1 : max |u 0| |u 1| ≤ 1 := max_le (abs_le.mpr hu.1) (abs_le.mpr hu.2.1)
  have hz0 : 0 ≤ u 2 := hu.2.2.1; have hz1 : u 2 ≤ 1 := hu.2.2.2
  have hb_eq : max |u 0| |u 1| = 1 ↔ |u 0| = 1 ∨ |u 1| = 1 :=
    ⟨fun h ↦ (max_choice |u 0| |u 1|).imp (·.symm.trans h) (·.symm.trans h),
      fun h ↦ h.elim (fun h0 ↦ le_antisymm hb1 (h0 ▸ le_max_left _ _))
        (fun h1 ↦ le_antisymm hb1 (h1 ▸ le_max_right _ _))⟩
  rw [alphaPrime_coord2, ← hb_eq, alphaPrimeSector_def]
  split_ifs <;> constructor <;>
    first
    | (intro h; exact Or.inl (by linarith))
    | (intro h; exact Or.inr ⟨by linarith, by linarith⟩)
    | (rintro (h | ⟨hb, hz⟩) <;> linarith)

private lemma alphaPrime_z_lt_three {u : E3} (hu : u ∈ unitPrismU) (hz : u 2 < 1) :
    (alphaPrime u) 2 < 3 := by
  have hb0 : 0 ≤ max |u 0| |u 1| := le_max_of_le_left (abs_nonneg _)
  have hb1 : max |u 0| |u 1| ≤ 1 := max_le (abs_le.mpr hu.1) (abs_le.mpr hu.2.1)
  have hz0 : 0 ≤ u 2 := hu.2.2.1
  rw [alphaPrime_coord2, alphaPrimeSector_def]; split_ifs <;> linarith

private lemma alphaPrime_flap_max {u : E3} (hu : u ∈ unitPrismU)
    (hface : |u 0| = 1 ∨ |u 1| = 1) (hz : u 2 ≤ 1 / 2) :
    max |(alphaPrime u) 0| |(alphaPrime u) 1| = 1 + 4 * u 2 := by
  have ha0 : 0 ≤ min |u 0| |u 1| := le_min (abs_nonneg _) (abs_nonneg _)
  have hb1 : max |u 0| |u 1| ≤ 1 := max_le (abs_le.mpr hu.1) (abs_le.mpr hu.2.1)
  have hb : max |u 0| |u 1| = 1 := hface.elim (fun h ↦ le_antisymm hb1 (h ▸ le_max_left _ _))
    (fun h ↦ le_antisymm hb1 (h ▸ le_max_right _ _))
  have ha1 : min |u 0| |u 1| ≤ 1 := hb ▸ min_le_max; have hz0 : 0 ≤ u 2 := hu.2.2.1
  rw [alphaPrime_max_abs, hb, alphaPrimeSector_def]; set a := min |u 0| |u 1|
  split_ifs with h1 h2 h3
  · rw [abs_of_nonneg ha0, abs_one, max_eq_right ha1, show u 2 = 0 by linarith]; ring
  · rw [abs_of_nonneg ha0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 5 * 1 + 4 * u 2 - 4),
      max_eq_right (by linarith)]; ring
  · have h2' : 2 < a + 1 + 2 * u 2 := lt_of_not_ge fun h ↦ h2 ⟨h3, h⟩
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * a + 2 * 1 + 4 * u 2 - 4),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 5 * 1 + 4 * u 2 - 4),
      max_eq_right (by linarith)]; ring
  · linarith

end PrivateHelpers

section DomainsAndBeams

/-- Grid of flaps
$F = \bigcup_{j \in \mathbb{Z}} \{2j - 1\} \times \mathbb{R} \times [0, 1/2) \cup
\bigcup_{i \in \mathbb{Z}} \mathbb{R} \times \{2i - 1\} \times [0, 1/2)$. -/
def flapsGridF : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (∃ j : ℤ, x 0 = 2 * (j : ℝ) - 1) ∨ (∃ i : ℤ, x 1 = 2 * (i : ℝ) - 1)} ∩
    {x | x 2 ∈ Ico (0 : ℝ) (1 / 2)}

/-- Definitional equation for `flapsGridF`. -/
lemma flapsGridF_def :
    flapsGridF =
      {x : EuclideanSpace ℝ (Fin 3) |
        (∃ j : ℤ, x 0 = 2 * (j : ℝ) - 1) ∨ (∃ i : ℤ, x 1 = 2 * (i : ℝ) - 1)} ∩
      {x | x 2 ∈ Ico (0 : ℝ) (1 / 2)} := rfl

/-- Membership characterization for `flapsGridF`. -/
@[simp, grind =] lemma mem_flapsGridF_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ flapsGridF ↔
      ((∃ j : ℤ, x 0 = 2 * (j : ℝ) - 1) ∨ (∃ i : ℤ, x 1 = 2 * (i : ℝ) - 1)) ∧
        x 2 ∈ Ico (0 : ℝ) (1 / 2) := Iff.rfl

/-- Domain $(\mathbb{R}^2 \times [0, 1]) \setminus F$ of the slab extension $\alpha$. -/
def slabDomain : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 ∈ Icc (0 : ℝ) 1} \ flapsGridF

/-- Definitional equation for `slabDomain`. -/
lemma slabDomain_def :
    slabDomain = {x : EuclideanSpace ℝ (Fin 3) | x 2 ∈ Icc (0 : ℝ) 1} \ flapsGridF := rfl

/-- Membership characterization for `slabDomain`. -/
@[simp, grind =] lemma mem_slabDomain_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ slabDomain ↔ x 2 ∈ Icc (0 : ℝ) 1 ∧ x ∉ flapsGridF := Iff.rfl

/-- Closed $(n, m)$-beam prism $[2n - 1, 2n + 1] \times [2m - 1, 2m + 1] \times [0, 1]$. -/
def beamPrism (n m : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc (2 * (n : ℝ) - 1) (2 * (n : ℝ) + 1) ∧
    x 1 ∈ Icc (2 * (m : ℝ) - 1) (2 * (m : ℝ) + 1) ∧ x 2 ∈ Icc (0 : ℝ) 1}

/-- Definitional equation for `beamPrism`. -/
lemma beamPrism_def (n m : ℤ) :
    beamPrism n m =
      {x : EuclideanSpace ℝ (Fin 3) |
        x 0 ∈ Icc (2 * (n : ℝ) - 1) (2 * (n : ℝ) + 1) ∧
        x 1 ∈ Icc (2 * (m : ℝ) - 1) (2 * (m : ℝ) + 1) ∧ x 2 ∈ Icc (0 : ℝ) 1} := rfl

/-- Membership characterization for `beamPrism`. -/
@[simp, grind =] lemma mem_beamPrism_iff {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ beamPrism n m ↔
      x 0 ∈ Icc (2 * (n : ℝ) - 1) (2 * (n : ℝ) + 1) ∧
      x 1 ∈ Icc (2 * (m : ℝ) - 1) (2 * (m : ℝ) + 1) ∧ x 2 ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- The $(0, 0)$-beam prism coincides with `unitPrismU`. -/
@[simp] lemma beamPrism_zero_zero : beamPrism 0 0 = unitPrismU := by
  ext x; simp

/-- Explicit characterization of the interior of `beamPrism n m`. -/
lemma interior_beamPrism (n m : ℤ) :
    interior (beamPrism n m) =
      {x : EuclideanSpace ℝ (Fin 3) |
        x 0 ∈ Ioo (2 * (n : ℝ) - 1) (2 * (n : ℝ) + 1) ∧
        x 1 ∈ Ioo (2 * (m : ℝ) - 1) (2 * (m : ℝ) + 1) ∧ x 2 ∈ Ioo (0 : ℝ) 1} := by
  refine Subset.antisymm ?_ (interior_maximal
    (fun _ h ↦ ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, Ioo_subset_Icc_self h.2.2⟩)
    ((isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 3)).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous))))
  intro x hx; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hmem : ∀ (j : Fin 3) (s : ℝ), |s| < r →
      x + WithLp.toLp 2 (fun k : Fin 3 ↦ if k = j then s else 0) ∈ beamPrism n m := fun j s hs ↦
    interior_subset (hball (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_coord_vec]))
  have hrp : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; linarith
  have hrm : |-(r / 2)| < r := by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith
  have h0p := (hmem 0 (r / 2) hrp).1.2; have h0m := (hmem 0 (-(r / 2)) hrm).1.1
  have h1p := (hmem 1 (r / 2) hrp).2.1.2; have h1m := (hmem 1 (-(r / 2)) hrm).2.1.1
  have h2p := (hmem 2 (r / 2) hrp).2.2.2; have h2m := (hmem 2 (-(r / 2)) hrm).2.2.1
  simp only [PiLp.add_apply, ite_true] at h0p h0m h1p h1m h2p h2m
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Closed target $(n, m)$-beam prism $[6n - 3, 6n + 3] \times [6m - 3, 6m + 3] \times [0, 3]$. -/
def targetBeamPrism (n m : ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 0 ∈ Icc (6 * (n : ℝ) - 3) (6 * (n : ℝ) + 3) ∧
    y 1 ∈ Icc (6 * (m : ℝ) - 3) (6 * (m : ℝ) + 3) ∧ y 2 ∈ Icc (0 : ℝ) 3}

/-- Definitional equation for `targetBeamPrism`. -/
lemma targetBeamPrism_def (n m : ℤ) :
    targetBeamPrism n m =
      {y : EuclideanSpace ℝ (Fin 3) |
        y 0 ∈ Icc (6 * (n : ℝ) - 3) (6 * (n : ℝ) + 3) ∧
        y 1 ∈ Icc (6 * (m : ℝ) - 3) (6 * (m : ℝ) + 3) ∧ y 2 ∈ Icc (0 : ℝ) 3} := rfl

/-- Membership characterization for `targetBeamPrism`. -/
@[simp, grind =] lemma mem_targetBeamPrism_iff {n m : ℤ} {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ targetBeamPrism n m ↔
      y 0 ∈ Icc (6 * (n : ℝ) - 3) (6 * (n : ℝ) + 3) ∧
      y 1 ∈ Icc (6 * (m : ℝ) - 3) (6 * (m : ℝ) + 3) ∧ y 2 ∈ Icc (0 : ℝ) 3 := Iff.rfl

/-- The $(0, 0)$-target beam prism coincides with `targetPrismV`. -/
@[simp] lemma targetBeamPrism_zero_zero : targetBeamPrism 0 0 = targetPrismV := by
  ext y; simp

/-- Involutive sign-flip linear isometry $x \mapsto ((-1)^n x_0, (-1)^m x_1, x_2)$ underlying
`beamToUnit n m` and `unitToTargetBeam n m`. -/
noncomputable def beamLinearIso (n m : ℤ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![(-1 : ℝ) ^ n * x 0, (-1 : ℝ) ^ m * x 1, x 2]
  invFun x := WithLp.toLp 2 ![(-1 : ℝ) ^ n * x 0, (-1 : ℝ) ^ m * x 1, x 2]
  left_inv x := by ext j; fin_cases j <;> simp [← mul_assoc, neg_one_zpow_mul_self]
  right_inv x := by ext j; fin_cases j <;> simp [← mul_assoc, neg_one_zpow_mul_self]
  map_add' x y := by ext j; fin_cases j <;> simp [mul_add]
  map_smul' c x := by ext j; fin_cases j <;> simp [mul_left_comm]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; simp only [Fin.sum_univ_three, Real.norm_eq_abs]
    change |(-1 : ℝ) ^ n * x 0| ^ 2 + |(-1 : ℝ) ^ m * x 1| ^ 2 + |x 2| ^ 2 = _
    simp [abs_mul]

/-- Affine isometry mapping `beamPrism n m` bijectively onto `unitPrismU` via
$x \mapsto ((-1)^n (x_0 - 2n), (-1)^m (x_1 - 2m), x_2)$. -/
noncomputable def beamToUnit (n m : ℤ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  AffineIsometryEquiv.mk'
    (fun x ↦ WithLp.toLp 2 ![(-1 : ℝ) ^ n * (x 0 - 2 * (n : ℝ)),
      (-1 : ℝ) ^ m * (x 1 - 2 * (m : ℝ)), x 2])
    (beamLinearIso n m) 0 fun x ↦ by ext j; fin_cases j <;> simp [beamLinearIso] <;> ring

/-- Coordinate formula for `beamToUnit`. -/
@[simp] lemma beamToUnit_apply (n m : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    beamToUnit n m x =
      WithLp.toLp 2 ![(-1 : ℝ) ^ n * (x 0 - 2 * (n : ℝ)),
        (-1 : ℝ) ^ m * (x 1 - 2 * (m : ℝ)), x 2] := rfl

/-- `beamToUnit 0 0` is the identity affine isometry. -/
lemma beamToUnit_zero_zero (x : EuclideanSpace ℝ (Fin 3)) : beamToUnit 0 0 x = x := by
  ext j; fin_cases j <;> simp

/-- `beamToUnit n m` maps $x$ into `unitPrismU` iff $x \in \mathrm{beamPrism}\; n\; m$. -/
lemma beamToUnit_mem_unitPrismU_iff (n m : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    beamToUnit n m x ∈ unitPrismU ↔ x ∈ beamPrism n m := by
  have hc : ∀ (k : ℤ) (t : ℝ), (-1 : ℝ) ^ k * (t - 2 * (k : ℝ)) ∈ Icc (-1 : ℝ) 1 ↔
      t ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) := fun k t ↦ by
    rw [mem_Icc, ← abs_le, abs_mul, abs_neg_one_zpow, one_mul, abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  simp only [mem_unitPrismU_iff, mem_beamPrism_iff, beamToUnit_apply]
  exact and_congr (hc n (x 0)) (and_congr (hc m (x 1)) Iff.rfl)

/-- `beamToUnit n m` maps `beamPrism n m` bijectively onto `unitPrismU`. -/
theorem beamToUnit_bijOn (n m : ℤ) : BijOn (beamToUnit n m) (beamPrism n m) unitPrismU :=
  ⟨fun x hx ↦ (beamToUnit_mem_unitPrismU_iff n m x).mpr hx, (beamToUnit n m).injective.injOn,
    fun y hy ↦ ⟨(beamToUnit n m).symm y,
      by rwa [← beamToUnit_mem_unitPrismU_iff, (beamToUnit n m).apply_symm_apply],
      (beamToUnit n m).apply_symm_apply y⟩⟩

/-- Affine isometry mapping `targetPrismV` bijectively onto `targetBeamPrism n m` via
$y \mapsto (6n + (-1)^n y_0, 6m + (-1)^m y_1, y_2)$. -/
noncomputable def unitToTargetBeam (n m : ℤ) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  AffineIsometryEquiv.mk'
    (fun y ↦ WithLp.toLp 2 ![6 * (n : ℝ) + (-1 : ℝ) ^ n * y 0,
      6 * (m : ℝ) + (-1 : ℝ) ^ m * y 1, y 2])
    (beamLinearIso n m) 0 fun y ↦ by ext j; fin_cases j <;> simp [beamLinearIso] <;> ring

/-- Coordinate formula for `unitToTargetBeam`. -/
@[simp] lemma unitToTargetBeam_apply (n m : ℤ) (y : EuclideanSpace ℝ (Fin 3)) :
    unitToTargetBeam n m y =
      WithLp.toLp 2 ![6 * (n : ℝ) + (-1 : ℝ) ^ n * y 0,
        6 * (m : ℝ) + (-1 : ℝ) ^ m * y 1, y 2] := rfl

/-- `unitToTargetBeam 0 0` is the identity affine isometry. -/
lemma unitToTargetBeam_zero_zero (y : EuclideanSpace ℝ (Fin 3)) : unitToTargetBeam 0 0 y = y := by
  ext j; fin_cases j <;> simp

/-- `unitToTargetBeam n m` maps $y$ into `targetBeamPrism n m` iff $y \in \mathrm{targetPrismV}$. -/
lemma unitToTargetBeam_mem_targetBeamPrism_iff (n m : ℤ) (y : EuclideanSpace ℝ (Fin 3)) :
    unitToTargetBeam n m y ∈ targetBeamPrism n m ↔ y ∈ targetPrismV := by
  have hc : ∀ (k : ℤ) (t : ℝ),
      6 * (k : ℝ) + (-1 : ℝ) ^ k * t ∈ Icc (6 * (k : ℝ) - 3) (6 * (k : ℝ) + 3) ↔
        t ∈ Icc (-3 : ℝ) 3 := fun k t ↦ by
    have h1 : 6 * (k : ℝ) + (-1 : ℝ) ^ k * t ∈ Icc (6 * (k : ℝ) - 3) (6 * (k : ℝ) + 3) ↔
        |(-1 : ℝ) ^ k * t| ≤ 3 := by
      rw [mem_Icc, abs_le]; constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [h1, abs_mul, abs_neg_one_zpow, one_mul, abs_le, ← mem_Icc]
  simp only [mem_targetBeamPrism_iff, mem_targetPrismV_iff, unitToTargetBeam_apply]
  exact and_congr (hc n (y 0)) (and_congr (hc m (y 1)) Iff.rfl)

/-- `unitToTargetBeam n m` maps `targetPrismV` bijectively onto `targetBeamPrism n m`. -/
theorem unitToTargetBeam_bijOn (n m : ℤ) :
    BijOn (unitToTargetBeam n m) targetPrismV (targetBeamPrism n m) :=
  ⟨fun y hy ↦ (unitToTargetBeam_mem_targetBeamPrism_iff n m y).mpr hy,
    (unitToTargetBeam n m).injective.injOn, fun z hz ↦ ⟨(unitToTargetBeam n m).symm z,
      by rwa [← unitToTargetBeam_mem_targetBeamPrism_iff, (unitToTargetBeam n m).apply_symm_apply],
      (unitToTargetBeam n m).apply_symm_apply z⟩⟩

/-- Explicit characterization of `interior slabDomain`: the open slab $\mathbb{R}^2 \times (0, 1)$
minus the closed flaps. -/
lemma interior_slabDomain :
    interior slabDomain =
      {x : EuclideanSpace ℝ (Fin 3) | x 2 ∈ Ioo (0 : ℝ) 1} \
        ({x | (∃ j : ℤ, x 0 = 2 * (j : ℝ) - 1) ∨ (∃ i : ℤ, x 1 = 2 * (i : ℝ) - 1)} ∩
          {x | x 2 ∈ Icc (0 : ℝ) (1 / 2)}) := by
  let oddSet : Set ℝ := {t | ∃ k : ℤ, t = 2 * (k : ℝ) - 1}
  have hodd_closed : IsClosed oddSet := by
    rw [← isOpen_compl_iff]
    have hcompl : oddSetᶜ = ⋃ k : ℤ, Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) := by
      ext t; simp only [mem_compl_iff, mem_ofPred_eq, oddSet, mem_iUnion, mem_Ioo]
      refine ⟨fun h ↦ ⟨zorichBeamIdx t, lt_of_le_of_ne (zorichBeamIdx_bounds t).1
        fun heq ↦ h ⟨zorichBeamIdx t, heq.symm⟩, (zorichBeamIdx_bounds t).2⟩,
        fun ⟨k, h1, h2⟩ ⟨j, hj⟩ ↦ ?_⟩
      have hk1 : k < j := by exact_mod_cast (by linarith : (k : ℝ) < (j : ℝ))
      have hk2 : j < k + 1 := by exact_mod_cast (by linarith : (j : ℝ) < (k : ℝ) + 1)
      omega
    rw [hcompl]; exact isOpen_iUnion fun _ ↦ isOpen_Ioo
  have hcf_closed : IsClosed ({x : E3 | (∃ j : ℤ, x 0 = 2 * (j : ℝ) - 1) ∨
      (∃ i : ℤ, x 1 = 2 * (i : ℝ) - 1)} ∩ {x | x 2 ∈ Icc (0 : ℝ) (1 / 2)}) :=
    ((hodd_closed.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous).union
      (hodd_closed.preimage (EuclideanSpace.proj (1 : Fin 3)).continuous)).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous)
  refine Subset.antisymm ?_ (interior_maximal
    (fun x hx ↦ ⟨Ioo_subset_Icc_self hx.1, fun hF ↦ hx.2 ⟨hF.1, Ico_subset_Icc_self hF.2⟩⟩)
    ((isOpen_Ioo.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous).sdiff hcf_closed))
  intro x hx; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hmem : ∀ s : ℝ, |s| < r →
      x + WithLp.toLp 2 (fun k : Fin 3 ↦ if k = 2 then s else 0) ∈ slabDomain := fun s hs ↦
    interior_subset (hball (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_coord_vec]))
  have h2p : x 2 + r / 2 ≤ 1 := by
    simpa using (hmem (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith)).1.2
  have h2m : 0 ≤ x 2 - r / 2 := by
    simpa [sub_eq_add_neg] using
      (hmem (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith)).1.1
  have hx2 : x 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  refine ⟨hx2, fun hcf ↦ ?_⟩
  let t : ℝ := min (x 2 / 2) (r / 2)
  have ht_pos : 0 < t := lt_min (half_pos hx2.1) (half_pos hr)
  have htm : |(-t)| < r := by
    rw [abs_neg, abs_of_pos ht_pos]; linarith [min_le_right (x 2 / 2) (r / 2)]
  refine (hmem (-t) htm).2 ⟨?_, ?_, ?_⟩
  · rcases hcf.1 with ⟨j, hj⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨j, by simpa using hj⟩
    · exact Or.inr ⟨i, by simpa using hi⟩
  · change 0 ≤ x 2 + -t; linarith [min_le_left (x 2 / 2) (r / 2), hx2.1]
  · change x 2 + -t < 1 / 2; linarith [hcf.2.2]

end DomainsAndBeams

section AlphaBeamAndSlab

/-- Beam-wise reflection extension of `alphaPrime` to the closed beam `beamPrism n m`. -/
noncomputable def alphaBeam (n m : ℤ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  unitToTargetBeam n m (alphaPrime (beamToUnit n m x))

/-- Definitional equation for `alphaBeam`. -/
lemma alphaBeam_def (n m : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    alphaBeam n m x = unitToTargetBeam n m (alphaPrime (beamToUnit n m x)) := rfl

/-- Global reflection extension $\alpha : (\mathbb{R}^2 \times [0, 1]) \setminus F \to
\mathbb{R}^2 \times [0, 3]$ defined beam-wise by `alphaBeam`. -/
noncomputable def alphaSlab (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  alphaBeam (zorichBeamIdx (x 0)) (zorichBeamIdx (x 1)) x

/-- Definitional equation for `alphaSlab`. -/
lemma alphaSlab_def (x : EuclideanSpace ℝ (Fin 3)) :
    alphaSlab x = alphaBeam (zorichBeamIdx (x 0)) (zorichBeamIdx (x 1)) x := rfl

/-- On the $(0, 0)$-beam, `alphaBeam 0 0` coincides with `alphaPrime`. -/
@[simp] theorem alphaBeam_zero_zero : alphaBeam 0 0 = alphaPrime := by
  funext x; rw [alphaBeam, beamToUnit_zero_zero, unitToTargetBeam_zero_zero]

/-- `alphaBeam n m` maps `beamPrism n m` into `targetBeamPrism n m`. -/
theorem alphaBeam_mapsTo (n m : ℤ) :
    MapsTo (alphaBeam n m) (beamPrism n m) (targetBeamPrism n m) := fun x hx ↦
  (unitToTargetBeam_mem_targetBeamPrism_iff n m _).mpr
    (alphaPrime_mapsTo ((beamToUnit_mem_unitPrismU_iff n m x).mpr hx))

/-- `alphaBeam n m` maps `beamPrism n m` bijectively onto `targetBeamPrism n m`. -/
theorem alphaBeam_bijOn (n m : ℤ) :
    BijOn (alphaBeam n m) (beamPrism n m) (targetBeamPrism n m) :=
  (unitToTargetBeam_bijOn n m).comp (alphaPrime_bijOn.comp (beamToUnit_bijOn n m))

/-- `alphaBeam n m` is $9$-Lipschitz on `beamPrism n m`. -/
theorem lipschitzOnWith_alphaBeam (n m : ℤ) :
    LipschitzOnWith 9 (alphaBeam n m) (beamPrism n m) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  simp only [alphaBeam, (unitToTargetBeam n m).isometry.dist_eq]
  have h := (lipschitzOnWith_iff_dist_le_mul.mp lipschitzOnWith_alphaPrime)
    (beamToUnit n m x) ((beamToUnit_mem_unitPrismU_iff n m x).mpr hx)
    (beamToUnit n m y) ((beamToUnit_mem_unitPrismU_iff n m y).mpr hy)
  rwa [(beamToUnit n m).isometry.dist_eq] at h

/-- `alphaBeam n m` is continuous on `beamPrism n m`. -/
theorem continuousOn_alphaBeam (n m : ℤ) : ContinuousOn (alphaBeam n m) (beamPrism n m) :=
  (lipschitzOnWith_alphaBeam n m).continuousOn

/-- On the base $\{x_2 = 0\}$ of `beamPrism n m`,
$\alpha_{n,m}(x) = (x_0 + 4n, x_1 + 4m, 0)$. -/
theorem alphaBeam_base {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m) (hz : x 2 = 0) :
    alphaBeam n m x = WithLp.toLp 2 ![x 0 + 4 * (n : ℝ), x 1 + 4 * (m : ℝ), 0] := by
  rw [alphaBeam, alphaPrime_base ((beamToUnit_mem_unitPrismU_iff n m x).mpr hx) hz]
  ext j; fin_cases j
  · simp [← mul_assoc, neg_one_zpow_mul_self]; ring
  · simp [← mul_assoc, neg_one_zpow_mul_self]; ring
  · simp [hz]

/-- On the top $\{x_2 = 1\}$ of `beamPrism n m`, $\alpha_{n,m}(x) = 3 x$. -/
theorem alphaBeam_top {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m) (hz : x 2 = 1) : alphaBeam n m x = (3 : ℝ) • x := by
  rw [alphaBeam, alphaPrime_top ((beamToUnit_mem_unitPrismU_iff n m x).mpr hx) hz]
  ext j; fin_cases j
  · change 6 * (n : ℝ) + (-1 : ℝ) ^ n * (3 * ((-1 : ℝ) ^ n * (x 0 - 2 * (n : ℝ)))) = 3 * x 0
    linear_combination 3 * (x 0 - 2 * (n : ℝ)) * neg_one_zpow_mul_self n
  · change 6 * (m : ℝ) + (-1 : ℝ) ^ m * (3 * ((-1 : ℝ) ^ m * (x 1 - 2 * (m : ℝ)))) = 3 * x 1
    linear_combination 3 * (x 1 - 2 * (m : ℝ)) * neg_one_zpow_mul_self m
  · rfl

/-- On the upper vertical faces ($x_2 \ge 1/2$) of `beamPrism n m`,
$\alpha_{n,m}(x) = (3 x_0, 3 x_1, 6 x_2 - 3)$ independently of $(n, m)$. -/
theorem alphaBeam_upperFace_eq {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m)
    (hface : |x 0 - 2 * (n : ℝ)| = 1 ∨ |x 1 - 2 * (m : ℝ)| = 1) (hz : 1 / 2 ≤ x 2) :
    alphaBeam n m x = WithLp.toLp 2 ![3 * x 0, 3 * x 1, 6 * x 2 - 3] := by
  have hu : beamToUnit n m x ∈ upperFacesU :=
    ⟨(beamToUnit_mem_unitPrismU_iff n m x).mpr hx,
      by simpa [abs_mul, abs_neg_one_zpow] using hface, hz⟩
  rw [alphaBeam, alphaPrime_upperFacesU_eq hu]
  ext j; fin_cases j
  · change 6 * (n : ℝ) + (-1 : ℝ) ^ n * (3 * ((-1 : ℝ) ^ n * (x 0 - 2 * (n : ℝ)))) = 3 * x 0
    linear_combination 3 * (x 0 - 2 * (n : ℝ)) * neg_one_zpow_mul_self n
  · change 6 * (m : ℝ) + (-1 : ℝ) ^ m * (3 * ((-1 : ℝ) ^ m * (x 1 - 2 * (m : ℝ)))) = 3 * x 1
    linear_combination 3 * (x 1 - 2 * (m : ℝ)) * neg_one_zpow_mul_self m
  · rfl

/-- Beam compatibility on upper faces: if $x$ belongs to two beams and $x_2 \ge 1/2$, the two
beam maps agree at $x$. -/
theorem alphaBeam_eq_of_mem_both_upper {n₁ m₁ n₂ m₂ : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (h₁ : x ∈ beamPrism n₁ m₁) (h₂ : x ∈ beamPrism n₂ m₂) (hz : 1 / 2 ≤ x 2) :
    alphaBeam n₁ m₁ x = alphaBeam n₂ m₂ x := by
  have hface_ne : ∀ {a b : ℤ} {t : ℝ},
      t ∈ Icc (2 * (a : ℝ) - 1) (2 * (a : ℝ) + 1) →
      t ∈ Icc (2 * (b : ℝ) - 1) (2 * (b : ℝ) + 1) → a ≠ b →
      |t - 2 * (a : ℝ)| = 1 ∧ |t - 2 * (b : ℝ)| = 1 := fun {a b t} ha hb hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hab : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      exact ⟨by rw [show t - 2 * (a : ℝ) = 1 by linarith [ha.2, hb.1]]; norm_num,
        by rw [show t - 2 * (b : ℝ) = -1 by linarith [ha.2, hb.1]]; norm_num⟩
    · have hba : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      exact ⟨by rw [show t - 2 * (a : ℝ) = -1 by linarith [hb.2, ha.1]]; norm_num,
        by rw [show t - 2 * (b : ℝ) = 1 by linarith [hb.2, ha.1]]; norm_num⟩
  by_cases hn : n₁ = n₂
  · by_cases hm : m₁ = m₂
    · subst hn; subst hm; rfl
    · obtain ⟨hf₁, hf₂⟩ := hface_ne h₁.2.1 h₂.2.1 hm
      rw [alphaBeam_upperFace_eq h₁ (Or.inr hf₁) hz, alphaBeam_upperFace_eq h₂ (Or.inr hf₂) hz]
  · obtain ⟨hf₁, hf₂⟩ := hface_ne h₁.1 h₂.1 hn
    rw [alphaBeam_upperFace_eq h₁ (Or.inl hf₁) hz, alphaBeam_upperFace_eq h₂ (Or.inl hf₂) hz]

/-- Reflection equivariance of `alphaBeam` across any odd vertical coordinate plane
$\{x_i = k\}$. -/
theorem alphaBeam_reflect_odd (n m : ℤ) (i : Fin 2) {k : ℤ} (hk : Odd k)
    (x : EuclideanSpace ℝ (Fin 3)) :
    alphaBeam (if i = 0 then k - n else n) (if i = 1 then k - m else m)
      (zorichReflect i k x) =
      zorichReflect i (3 * k : ℤ) (alphaBeam n m x) := by
  have h1 : ∀ (q : ℤ) (t : ℝ), (-1 : ℝ) ^ (k - q) * (2 * (k : ℝ) - t - 2 * ((k : ℝ) - (q : ℝ))) =
      (-1 : ℝ) ^ q * (t - 2 * (q : ℝ)) := fun q t ↦ by rw [neg_one_zpow_odd_sub hk q]; ring
  have h2 : ∀ (q : ℤ) (t : ℝ), 6 * ((k : ℝ) - (q : ℝ)) + (-1 : ℝ) ^ (k - q) * t =
      2 * (3 * (k : ℝ)) - (6 * (q : ℝ) + (-1 : ℝ) ^ q * t) := fun q t ↦ by
    rw [neg_one_zpow_odd_sub hk q]; ring
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · have hbu : beamToUnit (k - n) m (zorichReflect 0 k x) = beamToUnit n m x := by
      ext j; fin_cases j <;> simp [h1]
    have hut : ∀ y : E3, unitToTargetBeam (k - n) m y =
        zorichReflect 0 (3 * k : ℤ) (unitToTargetBeam n m y) := fun y ↦ by
      ext j; fin_cases j <;> simp [h2]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, alphaBeam, hbu, hut]
  · have hbu : beamToUnit n (k - m) (zorichReflect 1 k x) = beamToUnit n m x := by
      ext j; fin_cases j <;> simp [h1]
    have hut : ∀ y : E3, unitToTargetBeam n (k - m) y =
        zorichReflect 1 (3 * k : ℤ) (unitToTargetBeam n m y) := fun y ↦ by
      ext j; fin_cases j <;> simp [h2]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, alphaBeam, hbu, hut]

/-- On the lower vertical faces ($x_2 \le 1/2$) of `beamPrism n m`, `alphaBeam n m` lands in
$\{y_2 = 0\}$. -/
theorem alphaBeam_flap_z_eq_zero {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m)
    (hface : |x 0 - 2 * (n : ℝ)| = 1 ∨ |x 1 - 2 * (m : ℝ)| = 1) (hz : x 2 ≤ 1 / 2) :
    (alphaBeam n m x) 2 = 0 :=
  alphaPrime_flapsF0 ⟨(beamToUnit_mem_unitPrismU_iff n m x).mpr hx,
    by simpa [abs_mul, abs_neg_one_zpow] using hface, hz⟩

/-- Exact horizontal distance formula on the lower vertical faces ($x_2 \le 1/2$) of
`beamPrism n m`: $\max(|y_0 - 6n|, |y_1 - 6m|) = 1 + 4 x_2$. -/
lemma alphaBeam_flap_max {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m)
    (hface : |x 0 - 2 * (n : ℝ)| = 1 ∨ |x 1 - 2 * (m : ℝ)| = 1) (hz : x 2 ≤ 1 / 2) :
    max |(alphaBeam n m x) 0 - 6 * (n : ℝ)| |(alphaBeam n m x) 1 - 6 * (m : ℝ)| =
      1 + 4 * x 2 := by
  rw [show |(alphaBeam n m x) 0 - 6 * (n : ℝ)| = |(alphaPrime (beamToUnit n m x)) 0| by
      simp [alphaBeam, abs_mul],
    show |(alphaBeam n m x) 1 - 6 * (m : ℝ)| = |(alphaPrime (beamToUnit n m x)) 1| by
      simp [alphaBeam, abs_mul]]
  exact alphaPrime_flap_max ((beamToUnit_mem_unitPrismU_iff n m x).mpr hx)
    (by simpa [abs_mul, abs_neg_one_zpow] using hface) hz

/-- On the open flap strip $0 < x_2 < 1/2$ of `beamPrism n m`, `alphaBeam n m x` lies strictly
outside $[6n - 1, 6n + 1] \times [6m - 1, 6m + 1]$ and strictly inside
$[6n - 3, 6n + 3] \times [6m - 3, 6m + 3]$. -/
theorem alphaBeam_flap_outer {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m)
    (hface : |x 0 - 2 * (n : ℝ)| = 1 ∨ |x 1 - 2 * (m : ℝ)| = 1)
    (hz0 : 0 < x 2) (hz1 : x 2 < 1 / 2) :
    1 < max |(alphaBeam n m x) 0 - 6 * (n : ℝ)| |(alphaBeam n m x) 1 - 6 * (m : ℝ)| ∧
      max |(alphaBeam n m x) 0 - 6 * (n : ℝ)| |(alphaBeam n m x) 1 - 6 * (m : ℝ)| < 3 := by
  rw [alphaBeam_flap_max hx hface hz1.le]; exact ⟨by linarith, by linarith⟩

/-- On the open flap strip $0 < x_2 < 1/2$ of `beamPrism n m`, the horizontal Zorich beam indices
of `alphaBeam n m x` cannot both be divisible by $3$. -/
theorem alphaBeam_flap_not_dvd_three {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m)
    (hface : |x 0 - 2 * (n : ℝ)| = 1 ∨ |x 1 - 2 * (m : ℝ)| = 1)
    (hz0 : 0 < x 2) (hz1 : x 2 < 1 / 2) :
    ¬ (3 ∣ zorichBeamIdx ((alphaBeam n m x) 0) ∧ 3 ∣ zorichBeamIdx ((alphaBeam n m x) 1)) := by
  have hnot3 : ∀ (k : ℤ) (t : ℝ), 1 < |t - 6 * (k : ℝ)| → |t - 6 * (k : ℝ)| < 3 →
      ¬ (3 ∣ zorichBeamIdx t) := fun k t hlt1 hlt3 ↦ by
    rcases lt_or_ge (t - 6 * (k : ℝ)) 0 with hneg | hpos
    · rw [abs_of_neg hneg] at hlt1 hlt3
      rw [zorichBeamIdx_eq_of_mem_Ico (k := 3 * k - 1) (by push_cast; linarith)
        (by push_cast; linarith)]; omega
    · rw [abs_of_nonneg hpos] at hlt1 hlt3
      rw [zorichBeamIdx_eq_of_mem_Ico (k := 3 * k + 1) (by push_cast; linarith)
        (by push_cast; linarith)]; omega
  obtain ⟨hgt, hlt⟩ := alphaBeam_flap_outer hx hface hz0 hz1
  rintro ⟨hd0, hd1⟩
  rcases max_choice |(alphaBeam n m x) 0 - 6 * (n : ℝ)| |(alphaBeam n m x) 1 - 6 * (m : ℝ)|
    with hm | hm
  · rw [hm] at hgt hlt; exact hnot3 n _ hgt hlt hd0
  · rw [hm] at hgt hlt; exact hnot3 m _ hgt hlt hd1

/-- On the base $\{x_2 = 0\}$ of `beamPrism n m`, `alphaBeam n m x` lies in the center square
$[6n - 1, 6n + 1] \times [6m - 1, 6m + 1]$. -/
theorem alphaBeam_z_zero_in_center {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m) (hz : x 2 = 0) :
    |(alphaBeam n m x) 0 - 6 * (n : ℝ)| ≤ 1 ∧ |(alphaBeam n m x) 1 - 6 * (m : ℝ)| ≤ 1 := by
  rw [alphaBeam_base hx hz]
  exact ⟨abs_le.mpr ⟨by simp; linarith [hx.1.1], by simp; linarith [hx.1.2]⟩,
    abs_le.mpr ⟨by simp; linarith [hx.2.1.1], by simp; linarith [hx.2.1.2]⟩⟩

/-- On the open base of `beamPrism n m`, the horizontal Zorich beam indices of `alphaBeam n m x`
are $(3n, 3m)$. -/
theorem alphaBeam_base_beamIdx {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m) (hx0 : |x 0 - 2 * (n : ℝ)| < 1)
    (hx1 : |x 1 - 2 * (m : ℝ)| < 1) (hz : x 2 = 0) :
    zorichBeamIdx ((alphaBeam n m x) 0) = 3 * n ∧
      zorichBeamIdx ((alphaBeam n m x) 1) = 3 * m := by
  rw [alphaBeam_base hx hz]; rw [abs_lt] at hx0 hx1
  exact ⟨zorichBeamIdx_eq_of_mem_Ico (by change _ ≤ x 0 + 4 * (n : ℝ); push_cast; linarith)
      (by change x 0 + 4 * (n : ℝ) < _; push_cast; linarith),
    zorichBeamIdx_eq_of_mem_Ico (by change _ ≤ x 1 + 4 * (m : ℝ); push_cast; linarith)
      (by change x 1 + 4 * (m : ℝ) < _; push_cast; linarith)⟩

/-- Exact characterization of the zero-height locus of `alphaBeam n m` on `beamPrism n m`. -/
theorem alphaBeam_z_eq_zero_iff {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m) :
    (alphaBeam n m x) 2 = 0 ↔
      x 2 = 0 ∨ ((|x 0 - 2 * (n : ℝ)| = 1 ∨ |x 1 - 2 * (m : ℝ)| = 1) ∧ x 2 ≤ 1 / 2) := by
  change (alphaPrime (beamToUnit n m x)) 2 = 0 ↔ _
  simpa [abs_mul] using alphaPrime_z_eq_zero_iff ((beamToUnit_mem_unitPrismU_iff n m x).mpr hx)

/-- Among points of `beamPrism n m` mapped to $\{y_2 = 0\}$, the image lies in the open center
square $(6n - 1, 6n + 1) \times (6m - 1, 6m + 1)$ iff $x$ lies in the open base of the beam. -/
theorem alphaBeam_center_iff_base {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m) (hz : (alphaBeam n m x) 2 = 0) :
    (|(alphaBeam n m x) 0 - 6 * (n : ℝ)| < 1 ∧ |(alphaBeam n m x) 1 - 6 * (m : ℝ)| < 1) ↔
      |x 0 - 2 * (n : ℝ)| < 1 ∧ |x 1 - 2 * (m : ℝ)| < 1 ∧ x 2 = 0 := by
  constructor
  · rintro ⟨h0, h1⟩
    rcases (alphaBeam_z_eq_zero_iff hx).mp hz with hx2 | ⟨hface, hx2⟩
    · rw [alphaBeam_base hx hx2] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact ⟨by rwa [show x 0 + 4 * (n : ℝ) - 6 * (n : ℝ) = x 0 - 2 * (n : ℝ) by ring] at h0,
        by rwa [show x 1 + 4 * (m : ℝ) - 6 * (m : ℝ) = x 1 - 2 * (m : ℝ) by ring] at h1, hx2⟩
    · have := alphaBeam_flap_max hx hface hx2; linarith [max_lt h0 h1, hx.2.2.1]
  · rintro ⟨h0, h1, hx2⟩
    rw [alphaBeam_base hx hx2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by rwa [show x 0 + 4 * (n : ℝ) - 6 * (n : ℝ) = x 0 - 2 * (n : ℝ) by ring],
      by rwa [show x 1 + 4 * (m : ℝ) - 6 * (m : ℝ) = x 1 - 2 * (m : ℝ) by ring]⟩

/-- On the open interior of `beamPrism n m`, `alphaBeam n m` has strictly positive height. -/
theorem alphaBeam_z_pos_of_open {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ interior (beamPrism n m)) : 0 < (alphaBeam n m x) 2 := by
  have hx_mem : x ∈ beamPrism n m := interior_subset hx; rw [interior_beamPrism] at hx
  refine lt_of_le_of_ne (alphaBeam_mapsTo n m hx_mem).2.2.1 fun heq ↦ ?_
  rcases (alphaBeam_z_eq_zero_iff hx_mem).mp heq.symm with hz | ⟨h0 | h1, _⟩
  · linarith [hx.2.2.1]
  · linarith [abs_lt.mpr (⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩ :
      -1 < x 0 - 2 * (n : ℝ) ∧ x 0 - 2 * (n : ℝ) < 1)]
  · linarith [abs_lt.mpr (⟨by linarith [hx.2.1.1], by linarith [hx.2.1.2]⟩ :
      -1 < x 1 - 2 * (m : ℝ) ∧ x 1 - 2 * (m : ℝ) < 1)]

/-- Whenever $x \in \mathrm{beamPrism}\; n\; m$ has $x_2 < 1$, `(alphaBeam n m x) 2 < 3`. -/
theorem alphaBeam_z_lt_three {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m) (hz : x 2 < 1) : (alphaBeam n m x) 2 < 3 :=
  alphaPrime_z_lt_three ((beamToUnit_mem_unitPrismU_iff n m x).mpr hx) hz

end AlphaBeamAndSlab

section AlphaSlabProperties

/-- `alphaSlab` agrees with `alphaBeam n m` on `beamPrism n m` whenever $x$ avoids the upper
horizontal edges $x_0 = 2n + 1$ and $x_1 = 2m + 1$, or satisfies $x_2 \ge 1/2$. -/
theorem alphaSlab_eq_alphaBeam_of_mem {n m : ℤ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ beamPrism n m)
    (h : (x 0 < 2 * (n : ℝ) + 1 ∧ x 1 < 2 * (m : ℝ) + 1) ∨ 1 / 2 ≤ x 2) :
    alphaSlab x = alphaBeam n m x := by
  rcases h with ⟨h0, h1⟩ | hz
  · rw [alphaSlab, zorichBeamIdx_eq_of_mem_Ico hx.1.1 h0, zorichBeamIdx_eq_of_mem_Ico hx.2.1.1 h1]
  · exact alphaBeam_eq_of_mem_both_upper
      ⟨⟨(zorichBeamIdx_bounds (x 0)).1, (zorichBeamIdx_bounds (x 0)).2.le⟩,
        ⟨(zorichBeamIdx_bounds (x 1)).1, (zorichBeamIdx_bounds (x 1)).2.le⟩, hx.2.2⟩ hx hz

/-- On $U \setminus F$, `alphaSlab` agrees with `alphaPrime`. -/
theorem alphaSlab_eq_alphaPrime {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ unitPrismU) (hF : x ∉ flapsGridF) : alphaSlab x = alphaPrime x := by
  rw [← alphaBeam_zero_zero]
  refine alphaSlab_eq_alphaBeam_of_mem (by simpa using hx) ?_
  by_cases hz : 1 / 2 ≤ x 2
  · exact Or.inr hz
  · push Not at hz
    have h0 : x 0 < 1 := lt_of_le_of_ne hx.1.2 fun heq ↦
      hF ⟨Or.inl ⟨1, by norm_num; exact heq⟩, hx.2.2.1, hz⟩
    have h1 : x 1 < 1 := lt_of_le_of_ne hx.2.1.2 fun heq ↦
      hF ⟨Or.inr ⟨1, by norm_num; exact heq⟩, hx.2.2.1, hz⟩
    exact Or.inl ⟨by simpa using h0, by simpa using h1⟩

/-- `alphaSlab` maps `slabDomain` into $\mathbb{R}^2 \times [0, 3]$. -/
theorem alphaSlab_mapsTo : MapsTo alphaSlab slabDomain {y | y 2 ∈ Icc (0 : ℝ) 3} := fun x hx ↦
  (alphaBeam_mapsTo _ _ ⟨⟨(zorichBeamIdx_bounds (x 0)).1, (zorichBeamIdx_bounds (x 0)).2.le⟩,
    ⟨(zorichBeamIdx_bounds (x 1)).1, (zorichBeamIdx_bounds (x 1)).2.le⟩, hx.1⟩).2.2

/-- On `interior slabDomain`, `alphaSlab` has strictly positive third coordinate. -/
theorem alphaSlab_z_pos_of_interior {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ interior slabDomain) : 0 < (alphaSlab x) 2 := by
  rw [interior_slabDomain] at hx
  set n := zorichBeamIdx (x 0); set m := zorichBeamIdx (x 1)
  have hxm : x ∈ beamPrism n m :=
    ⟨⟨(zorichBeamIdx_bounds (x 0)).1, (zorichBeamIdx_bounds (x 0)).2.le⟩,
      ⟨(zorichBeamIdx_bounds (x 1)).1, (zorichBeamIdx_bounds (x 1)).2.le⟩,
      Ioo_subset_Icc_self hx.1⟩
  refine lt_of_le_of_ne (alphaBeam_mapsTo n m hxm).2.2.1 fun heq ↦ ?_
  rcases (alphaBeam_z_eq_zero_iff hxm).mp heq.symm with hz | ⟨hface, hz⟩
  · linarith [hx.1.1]
  · refine hx.2 ⟨?_, hx.1.1.le, hz⟩
    rcases hface with h0 | h1
    · exact Or.inl ((abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h0 |>.elim
        (fun h ↦ ⟨n + 1, by push_cast; linarith⟩) (fun h ↦ ⟨n, by linarith⟩))
    · exact Or.inr ((abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h1 |>.elim
        (fun h ↦ ⟨m + 1, by push_cast; linarith⟩) (fun h ↦ ⟨m, by linarith⟩))

/-- On `interior slabDomain`, `(alphaSlab x) 2 < 3`. -/
theorem alphaSlab_z_lt_three_of_interior {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ interior slabDomain) : (alphaSlab x) 2 < 3 := by
  rw [interior_slabDomain] at hx
  exact alphaBeam_z_lt_three
    ⟨⟨(zorichBeamIdx_bounds (x 0)).1, (zorichBeamIdx_bounds (x 0)).2.le⟩,
      ⟨(zorichBeamIdx_bounds (x 1)).1, (zorichBeamIdx_bounds (x 1)).2.le⟩,
      Ioo_subset_Icc_self hx.1⟩ hx.1.2

private lemma reflect_int_mem_odd_iff (k : ℤ) (t : ℝ) :
    (∃ j : ℤ, 2 * (k : ℝ) - t = 2 * (j : ℝ) - 1) ↔ ∃ j : ℤ, t = 2 * (j : ℝ) - 1 :=
  ⟨fun ⟨j, hj⟩ ↦ ⟨k - j + 1, by push_cast; linarith⟩,
    fun ⟨j, hj⟩ ↦ ⟨k - j + 1, by push_cast; linarith⟩⟩

/-- Odd-plane reflection leaves `slabDomain` invariant. -/
lemma zorichReflect_mem_slabDomain_iff (i : Fin 2) (n : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    zorichReflect i n x ∈ slabDomain ↔ x ∈ slabDomain := by
  simp only [mem_slabDomain_iff, mem_flapsGridF_iff, zorichReflect_z]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [zorichReflect_zero_zero, zorichReflect_zero_one, reflect_int_mem_odd_iff]
  · simp only [zorichReflect_one_zero, zorichReflect_one_one, reflect_int_mem_odd_iff]

/-- Every element of `zorichGroup` preserves `slabDomain`. -/
lemma zorichGroup_mem_slabDomain_iff {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : R ∈ zorichGroup) (x : EuclideanSpace ℝ (Fin 3)) :
    R x ∈ slabDomain ↔ x ∈ slabDomain := by
  induction hR using Subgroup.closure_induction generalizing x with
  | mem _ h =>
    rcases h with ⟨i, j, a, b, _, _, rfl⟩
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, zorichReflect_mem_slabDomain_iff]
  | one => rfl
  | mul _ _ _ _ ih₁ ih₂ => simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, ih₁, ih₂]
  | inv R _ ih => simpa using (ih (R⁻¹ x)).symm

/-- Odd-plane reflection identity: for $i \in \{0, 1\}$, $n \in \mathbb{Z}$ odd, and
$x \in (\mathbb{R}^2 \times [0, 1]) \setminus F$,
$\alpha(R_{\{x_i = n\}}(x)) = R_{\{x_i = 3n\}}(\alpha(x))$. -/
theorem alphaSlab_reflect_odd (i : Fin 2) {n : ℤ} (hn : Odd n)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ slabDomain) :
    alphaSlab (zorichReflect i n x) = zorichReflect i (3 * n : ℤ) (alphaSlab x) := by
  set n₀ := zorichBeamIdx (x 0); set m₀ := zorichBeamIdx (x 1)
  have hxm : x ∈ beamPrism n₀ m₀ :=
    ⟨⟨(zorichBeamIdx_bounds (x 0)).1, (zorichBeamIdx_bounds (x 0)).2.le⟩,
      ⟨(zorichBeamIdx_bounds (x 1)).1, (zorichBeamIdx_bounds (x 1)).2.le⟩, hx.1⟩
  set n' := if i = 0 then n - n₀ else n₀; set m' := if i = 1 then n - m₀ else m₀
  have hrm : zorichReflect i n x ∈ beamPrism n' m' := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · refine ⟨?_, by simpa [m', zorichReflect_zero_one] using hxm.2.1, hxm.2.2⟩
      simp only [n', ↓reduceIte, zorichReflect_zero_zero, mem_Icc]; push_cast
      exact ⟨by linarith [hxm.1.2], by linarith [hxm.1.1]⟩
    · refine ⟨by simpa [n', zorichReflect_one_zero] using hxm.1, ?_, hxm.2.2⟩
      simp only [m', ↓reduceIte, zorichReflect_one_one, mem_Icc]; push_cast
      exact ⟨by linarith [hxm.2.1.2], by linarith [hxm.2.1.1]⟩
  have hslab : alphaSlab (zorichReflect i n x) = alphaBeam n' m' (zorichReflect i n x) := by
    refine alphaSlab_eq_alphaBeam_of_mem hrm ?_
    by_cases hz : 1 / 2 ≤ x 2
    · exact Or.inr (by rw [zorichReflect_z]; exact hz)
    · left; push Not at hz
      have hlt0 : 2 * (n₀ : ℝ) - 1 < x 0 := lt_of_le_of_ne (zorichBeamIdx_bounds (x 0)).1
        fun heq ↦ hx.2 ⟨Or.inl ⟨n₀, heq.symm⟩, hx.1.1, hz⟩
      have hlt1 : 2 * (m₀ : ℝ) - 1 < x 1 := lt_of_le_of_ne (zorichBeamIdx_bounds (x 1)).1
        fun heq ↦ hx.2 ⟨Or.inr ⟨m₀, heq.symm⟩, hx.1.1, hz⟩
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp only [n', m', ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, zorichReflect_zero_zero,
          zorichReflect_zero_one]
        exact ⟨by push_cast; linarith, (zorichBeamIdx_bounds (x 1)).2⟩
      · simp only [n', m', show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, zorichReflect_one_zero,
          zorichReflect_one_one]
        exact ⟨(zorichBeamIdx_bounds (x 0)).2, by push_cast; linarith⟩
  rw [hslab]; exact alphaBeam_reflect_odd n₀ m₀ i hn x

/-- On the top plane $\{x_2 = 1\}$, $\alpha(u, v, 1) = (3u, 3v, 3)$. -/
theorem alphaSlab_top (u v : ℝ) :
    alphaSlab (WithLp.toLp 2 ![u, v, 1]) = WithLp.toLp 2 ![3 * u, 3 * v, 3] := by
  let x : E3 := WithLp.toLp 2 ![u, v, 1]
  have hx : x ∈ beamPrism (zorichBeamIdx (x 0)) (zorichBeamIdx (x 1)) :=
    ⟨⟨(zorichBeamIdx_bounds (x 0)).1, (zorichBeamIdx_bounds (x 0)).2.le⟩,
      ⟨(zorichBeamIdx_bounds (x 1)).1, (zorichBeamIdx_bounds (x 1)).2.le⟩, ⟨zero_le_one, le_rfl⟩⟩
  rw [alphaSlab, alphaBeam_top hx rfl]; ext j; fin_cases j <;> simp [x]

/-- On each open base square $(2n - 1, 2n + 1) \times (2m - 1, 2m + 1) \times \{0\}$,
$\alpha(u, v, 0) = (u + 4n, v + 4m, 0)$. -/
theorem alphaSlab_base (n m : ℤ) {u v : ℝ}
    (hu : |u - 2 * (n : ℝ)| < 1) (hv : |v - 2 * (m : ℝ)| < 1) :
    alphaSlab (WithLp.toLp 2 ![u, v, 0]) =
      WithLp.toLp 2 ![u + 4 * (n : ℝ), v + 4 * (m : ℝ), 0] := by
  rw [abs_lt] at hu hv; let x : E3 := WithLp.toLp 2 ![u, v, 0]
  have hx : x ∈ beamPrism n m :=
    ⟨⟨by simp [x]; linarith, by simp [x]; linarith⟩,
      ⟨by simp [x]; linarith, by simp [x]; linarith⟩, ⟨le_rfl, zero_le_one⟩⟩
  rw [alphaSlab_eq_alphaBeam_of_mem hx (Or.inl ⟨by simp [x]; linarith, by simp [x]; linarith⟩),
    alphaBeam_base hx rfl]; rfl

/-- On the vertical segment $\{(0, 0, t) : t \in [0, 1]\}$, $\alpha(0, 0, t) = (0, 0, 3t)$. -/
theorem alphaSlab_zaxis {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    alphaSlab (WithLp.toLp 2 ![0, 0, t]) = WithLp.toLp 2 ![0, 0, 3 * t] := by
  have hx : (WithLp.toLp 2 ![0, 0, t] : E3) ∈ unitPrismU :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ht⟩
  have hF : (WithLp.toLp 2 ![0, 0, t] : E3) ∉ flapsGridF := fun h ↦ by
    rcases h.1 with ⟨j, hj⟩ | ⟨i, hi⟩
    · have : 2 * j - 1 = 0 := by exact_mod_cast (by simpa using hj.symm : 2 * (j : ℝ) - 1 = 0)
      omega
    · have : 2 * i - 1 = 0 := by exact_mod_cast (by simpa using hi.symm : 2 * (i : ℝ) - 1 = 0)
      omega
  rw [alphaSlab_eq_alphaPrime hx hF, alphaPrime_zaxis ht]

private lemma zorichReflect_ne_odd_iff (i : Fin 2) (a : ℤ) (z : E3) :
    (∀ k : ℤ, (zorichReflect i a z) 0 ≠ 2 * (k : ℝ) - 1 ∧
      (zorichReflect i a z) 1 ≠ 2 * (k : ℝ) - 1) ↔
    (∀ k : ℤ, z 0 ≠ 2 * (k : ℝ) - 1 ∧ z 1 ≠ 2 * (k : ℝ) - 1) := by
  have hstep : ∀ t : ℝ, (∀ k : ℤ, 2 * (a : ℝ) - t ≠ 2 * (k : ℝ) - 1) ↔
      ∀ k : ℤ, t ≠ 2 * (k : ℝ) - 1 := fun t ↦ by
    simp only [← not_exists, reflect_int_mem_odd_iff]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp only [zorichReflect_zero_zero, zorichReflect_zero_one, forall_and, hstep]
  · simp only [zorichReflect_one_zero, zorichReflect_one_one, forall_and, hstep]

private lemma zorichGroup_ne_odd_iff {R : E3 ≃ᵃⁱ[ℝ] E3} (hR : R ∈ zorichGroup) (y : E3) :
    (∀ k : ℤ, (R y) 0 ≠ 2 * (k : ℝ) - 1 ∧ (R y) 1 ≠ 2 * (k : ℝ) - 1) ↔
      (∀ k : ℤ, y 0 ≠ 2 * (k : ℝ) - 1 ∧ y 1 ≠ 2 * (k : ℝ) - 1) := by
  induction hR using Subgroup.closure_induction generalizing y with
  | mem _ h =>
    rcases h with ⟨i, j, a, b, _, _, rfl⟩
    simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, zorichReflect_ne_odd_iff]
  | one => rfl
  | mul _ _ _ _ ih₁ ih₂ => simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, ih₁, ih₂]
  | inv R _ ih => simpa using (ih (R⁻¹ y)).symm

private lemma zorichReflect_three_mul_dvd_three {k : ℤ} {t : ℝ}
    (ht : ∀ l : ℤ, t ≠ 2 * (l : ℝ) - 1) :
    3 ∣ zorichBeamIdx (2 * ((3 * k : ℤ) : ℝ) - t) ↔ 3 ∣ zorichBeamIdx t := by
  set q := zorichBeamIdx t
  have h1 : 2 * (q : ℝ) - 1 < t := lt_of_le_of_ne (zorichBeamIdx_bounds t).1 (ht q).symm
  have h2 : t < 2 * (q : ℝ) + 1 := (zorichBeamIdx_bounds t).2
  rw [zorichBeamIdx_eq_of_mem_Ico (k := 3 * k - q) (by push_cast; linarith)
    (by push_cast; linarith)]
  omega

/-- For every $R \in G$, there exists $R' \in G$ satisfying `alphaSlab`-equivariance, preservation
of the divisibility-by-$3$ beam condition off odd planes, and beam-by-beam equivariance of
`alphaBeam`. -/
theorem exists_alphaBeam_zorichGroup
    {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)} (hR : R ∈ zorichGroup) :
    ∃ R' ∈ zorichGroup,
      (∀ x ∈ slabDomain, alphaSlab (R x) = R' (alphaSlab x)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        (∀ k : ℤ, y 0 ≠ 2 * (k : ℝ) - 1 ∧ y 1 ≠ 2 * (k : ℝ) - 1) →
        ((3 ∣ zorichBeamIdx ((R' y) 0) ∧ 3 ∣ zorichBeamIdx ((R' y) 1)) ↔
          (3 ∣ zorichBeamIdx (y 0) ∧ 3 ∣ zorichBeamIdx (y 1)))) ∧
      (∀ n m : ℤ, ∃ n' m' : ℤ,
        (∀ x, x ∈ beamPrism n m ↔ R x ∈ beamPrism n' m') ∧
        (∀ x, alphaBeam n' m' (R x) = R' (alphaBeam n m x))) := by
  have hrefl_beam : ∀ (i : Fin 2) {a : ℤ}, Odd a → ∀ (n m : ℤ),
      (∀ x, x ∈ beamPrism n m ↔
        zorichReflect i a x ∈ beamPrism (if i = 0 then a - n else n)
          (if i = 1 then a - m else m)) ∧
      (∀ x, alphaBeam (if i = 0 then a - n else n) (if i = 1 then a - m else m)
        (zorichReflect i a x) = zorichReflect i (3 * a : ℤ) (alphaBeam n m x)) :=
    fun i {a} ha n m ↦ ⟨fun x ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, mem_beamPrism_iff,
          zorichReflect_zero_zero, zorichReflect_zero_one, zorichReflect_z, mem_Icc]; push_cast
        constructor <;> rintro ⟨⟨h0a, h0b⟩, h1, h2⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
      · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mem_beamPrism_iff,
          zorichReflect_one_zero, zorichReflect_one_one, zorichReflect_z, mem_Icc]; push_cast
        constructor <;> rintro ⟨h0, ⟨h1a, h1b⟩, h2⟩ <;> exact ⟨h0, ⟨by linarith, by linarith⟩, h2⟩,
      fun x ↦ alphaBeam_reflect_odd n m i ha x⟩
  have hrefl_dvd : ∀ (i : Fin 2) (a : ℤ) (y : E3),
      (∀ k : ℤ, y 0 ≠ 2 * (k : ℝ) - 1 ∧ y 1 ≠ 2 * (k : ℝ) - 1) →
      ((3 ∣ zorichBeamIdx ((zorichReflect i (3 * a : ℤ) y) 0) ∧
        3 ∣ zorichBeamIdx ((zorichReflect i (3 * a : ℤ) y) 1)) ↔
        (3 ∣ zorichBeamIdx (y 0) ∧ 3 ∣ zorichBeamIdx (y 1))) := fun i a y hy ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [zorichReflect_zero_zero, zorichReflect_zero_one,
        zorichReflect_three_mul_dvd_three (fun k ↦ (hy k).1)]
    · simp only [zorichReflect_one_zero, zorichReflect_one_one,
        zorichReflect_three_mul_dvd_three (fun k ↦ (hy k).2)]
  induction hR using Subgroup.closure_induction with
  | mem _ h =>
    rcases h with ⟨i, j, a, b, ha, hb, rfl⟩
    have h3 : Odd (3 : ℤ) := ⟨1, by ring⟩
    refine ⟨zorichReflect i (3 * a : ℤ) * zorichReflect j (3 * b : ℤ),
      mem_zorichGroup_mul_reflect (h3.mul ha) (h3.mul hb),
      fun x hx ↦ by
        simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply]
        rw [alphaSlab_reflect_odd i ha ((zorichReflect_mem_slabDomain_iff j b x).mpr hx),
          alphaSlab_reflect_odd j hb hx],
      fun y hy ↦ by
        simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply]
        rw [hrefl_dvd i a _ ((zorichReflect_ne_odd_iff j (3 * b) y).mpr hy), hrefl_dvd j b y hy],
      fun n m ↦ ?_⟩
    obtain ⟨hb1, ha1⟩ := hrefl_beam j hb n m
    obtain ⟨hb2, ha2⟩ := hrefl_beam i ha (if j = 0 then b - n else n) (if j = 1 then b - m else m)
    exact ⟨_, _, fun x ↦ (hb1 x).trans (hb2 _),
      fun x ↦ by simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, ha2, ha1]⟩
  | one =>
    exact ⟨1, one_mem _, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl,
      fun n m ↦ ⟨n, m, fun _ ↦ Iff.rfl, fun _ ↦ rfl⟩⟩
  | mul R₁ R₂ hR₁ hR₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨R₁', hR₁', hs₁, hd₁, hb₁⟩
    rcases ih₂ with ⟨R₂', hR₂', hs₂, hd₂, hb₂⟩
    refine ⟨R₁' * R₂', mul_mem hR₁' hR₂',
      fun x hx ↦ by simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply,
        hs₁ _ ((zorichGroup_mem_slabDomain_iff hR₂ x).mpr hx), hs₂ x hx],
      fun y hy ↦ by simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply,
        hd₁ _ ((zorichGroup_ne_odd_iff hR₂' y).mpr hy), hd₂ y hy],
      fun n m ↦ ?_⟩
    obtain ⟨n₁, m₁, hm₁, ha₁⟩ := hb₂ n m; obtain ⟨n₂, m₂, hm₂, ha₂⟩ := hb₁ n₁ m₁
    exact ⟨n₂, m₂, fun x ↦ (hm₁ x).trans (hm₂ _),
      fun x ↦ by simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, ha₂, ha₁]⟩
  | inv R hR ih =>
    rcases ih with ⟨R', hR', hs, hd, hb⟩
    refine ⟨R'⁻¹, inv_mem hR',
      fun x hx ↦ R'.injective (by simpa using
        (hs (R⁻¹ x) ((zorichGroup_mem_slabDomain_iff (inv_mem hR) x).mpr hx)).symm),
      fun y hy ↦ by
        simpa using (hd (R'⁻¹ y) ((zorichGroup_ne_odd_iff (inv_mem hR') y).mpr hy)).symm,
      fun n m ↦ ?_⟩
    let c : E3 := WithLp.toLp 2 ![2 * (n : ℝ), 2 * (m : ℝ), 0]; let z : E3 := R⁻¹ c
    set n' := zorichBeamIdx (z 0); set m' := zorichBeamIdx (z 1)
    have hz_mem : z ∈ beamPrism n' m' :=
      ⟨⟨(zorichBeamIdx_bounds (z 0)).1, (zorichBeamIdx_bounds (z 0)).2.le⟩,
        ⟨(zorichBeamIdx_bounds (z 1)).1, (zorichBeamIdx_bounds (z 1)).2.le⟩,
        by have hz2 : z 2 = 0 := by simpa [z, c] using zorichGroup_third_eq (inv_mem hR) c
           rw [hz2]; exact ⟨le_rfl, zero_le_one⟩⟩
    obtain ⟨n'', m'', hbm, hba⟩ := hb n' m'
    have hc_mem : c ∈ beamPrism n'' m'' := by simpa [z] using (hbm z).mp hz_mem
    have hn'' : n = n'' := int_eq_of_two_mul_mem_Icc hc_mem.1.1 hc_mem.1.2
    have hm'' : m = m'' := int_eq_of_two_mul_mem_Icc hc_mem.2.1.1 hc_mem.2.1.2
    subst hn''; subst hm''
    exact ⟨n', m', fun x ↦ by simpa using (hbm (R⁻¹ x)).symm,
      fun x ↦ R'.injective (by simpa using (hba (R⁻¹ x)).symm)⟩

/-- For every $R \in G$, there exists $R' \in G$ such that $\alpha(R(x)) = R'(\alpha(x))$ on
`slabDomain`, and $R'$ preserves the divisibility-by-$3$ beam condition off odd vertical planes. -/
theorem alphaSlab_zorichGroup
    {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)} (hR : R ∈ zorichGroup) :
    ∃ R' ∈ zorichGroup,
      (∀ x ∈ slabDomain, alphaSlab (R x) = R' (alphaSlab x)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        (∀ k : ℤ, y 0 ≠ 2 * (k : ℝ) - 1 ∧ y 1 ≠ 2 * (k : ℝ) - 1) →
        ((3 ∣ zorichBeamIdx ((R' y) 0) ∧ 3 ∣ zorichBeamIdx ((R' y) 1)) ↔
          (3 ∣ zorichBeamIdx (y 0) ∧ 3 ∣ zorichBeamIdx (y 1)))) := by
  obtain ⟨R', hR', hs, hd, _⟩ := exists_alphaBeam_zorichGroup hR; exact ⟨R', hR', hs, hd⟩

/-- Along the horizontal interior of any beam $(n, m)$ containing $\zeta$, `alphaSlab` converges
to `alphaBeam n m ζ`. -/
theorem tendsto_alphaSlab_of_mem_beam {n m : ℤ} {ζ : EuclideanSpace ℝ (Fin 3)}
    (hζ : ζ ∈ beamPrism n m) :
    Tendsto alphaSlab
      (𝓝[slabDomain ∩ {x | x 0 ∈ Ioo (2 * (n : ℝ) - 1) (2 * (n : ℝ) + 1) ∧
        x 1 ∈ Ioo (2 * (m : ℝ) - 1) (2 * (m : ℝ) + 1)}] ζ)
      (𝓝 (alphaBeam n m ζ)) := by
  let S : Set E3 := slabDomain ∩ {x | x 0 ∈ Ioo (2 * (n : ℝ) - 1) (2 * (n : ℝ) + 1) ∧
    x 1 ∈ Ioo (2 * (m : ℝ) - 1) (2 * (m : ℝ) + 1)}
  have hS_sub : S ⊆ beamPrism n m := fun x hx ↦
    ⟨Ioo_subset_Icc_self hx.2.1, Ioo_subset_Icc_self hx.2.2, hx.1.1⟩
  exact ((continuousOn_alphaBeam n m ζ hζ).mono hS_sub).congr'
    (eventually_nhdsWithin_of_forall fun _ hx ↦
      (alphaSlab_eq_alphaBeam_of_mem (hS_sub hx) (Or.inl ⟨hx.2.1.2, hx.2.2.2⟩)).symm)

private lemma tendsto_alphaSlab_of_open_nhds {n m : ℤ} {ζ : EuclideanSpace ℝ (Fin 3)}
    {S W : Set E3} (hζ : ζ ∈ beamPrism n m) (hW_open : IsOpen W) (hζW : ζ ∈ W)
    (hsub : ∀ x ∈ W ∩ S, x ∈ slabDomain ∧
      x 0 ∈ Ioo (2 * (n : ℝ) - 1) (2 * (n : ℝ) + 1) ∧
      x 1 ∈ Ioo (2 * (m : ℝ) - 1) (2 * (m : ℝ) + 1)) :
    Tendsto alphaSlab (𝓝[S] ζ) (𝓝 (alphaBeam n m ζ)) :=
  (tendsto_alphaSlab_of_mem_beam hζ).mono_left (nhdsWithin_le_iff.mpr
    (mem_nhdsWithin.mpr ⟨W, hW_open, hζW, fun x hx ↦ ⟨(hsub x hx).1, (hsub x hx).2⟩⟩))

private lemma zorichReflect_fix_of_eq (i : Fin 2) {a : ℝ} {ζ : E3} (h : ζ i.castSucc = a) :
    zorichReflect i a ζ = ζ := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> ext j <;> fin_cases j <;>
    simp [zorichReflect_apply]
  · have : ζ 0 = a := h; linarith
  · have : ζ 1 = a := h; linarith

private lemma isOpen_horizBox (a b c d : ℝ) :
    IsOpen {x : E3 | x 0 ∈ Ioo a b ∧ x 1 ∈ Ioo c d} :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 3)).continuous)

private lemma abs_odd_sub_two_pred {k : ℤ} {t : ℝ} (h : t = 2 * (k : ℝ) - 1) :
    |t - 2 * (k : ℝ)| = 1 ∧ |t - 2 * ((k - 1 : ℤ) : ℝ)| = 1 :=
  ⟨by rw [h]; norm_num,
   by rw [h]; push_cast; rw [show 2 * (k : ℝ) - 1 - 2 * ((k : ℝ) - 1) = 1 by ring]; norm_num⟩

/-- Single-flap boundary limits: if $\zeta \in F$ lies on exactly one flap, then there exist
$\zeta^+, \zeta^- \in \{y_2 = 0\}$, $i \in \{0, 1\}$, and odd $n \in \mathbb{Z}$ with
$\zeta^+ = R_{\{y_i = n\}}(\zeta^-)$ such that $\alpha(x) \to \zeta^\pm$ as $x \to \zeta$ from
the two sides of the flap. -/
theorem alphaSlab_flap_limits_single {ζ : EuclideanSpace ℝ (Fin 3)} (hζ : ζ ∈ flapsGridF)
    (hone : ((∃ k : ℤ, ζ 0 = 2 * (k : ℝ) - 1) ∧ (∀ l : ℤ, ζ 1 ≠ 2 * (l : ℝ) - 1)) ∨
      ((∀ k : ℤ, ζ 0 ≠ 2 * (k : ℝ) - 1) ∧ (∃ l : ℤ, ζ 1 = 2 * (l : ℝ) - 1))) :
    ∃ (ζPos ζNeg : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) (n : ℤ),
      Odd n ∧ ζPos 2 = 0 ∧ ζNeg 2 = 0 ∧ ζPos = zorichReflect i n ζNeg ∧
      Tendsto alphaSlab (𝓝[slabDomain ∩ {x | ζ i.castSucc < x i.castSucc}] ζ) (𝓝 ζPos) ∧
      Tendsto alphaSlab (𝓝[slabDomain ∩ {x | x i.castSucc < ζ i.castSucc}] ζ) (𝓝 ζNeg) := by
  have hz_mem : ζ 2 ∈ Icc (0 : ℝ) 1 := ⟨hζ.2.1, by linarith [hζ.2.2]⟩
  have h3 : Odd (3 : ℤ) := ⟨1, by ring⟩
  rcases hone with ⟨⟨k, hk⟩, hne1⟩ | ⟨hne0, ⟨l, hl⟩⟩
  · set m := zorichBeamIdx (ζ 1)
    have h1a : 2 * (m : ℝ) - 1 < ζ 1 :=
      lt_of_le_of_ne (zorichBeamIdx_bounds (ζ 1)).1 (hne1 m).symm
    have h1b : ζ 1 < 2 * (m : ℝ) + 1 := (zorichBeamIdx_bounds (ζ 1)).2
    have hζp : ζ ∈ beamPrism k m := ⟨⟨by linarith, by linarith⟩, ⟨h1a.le, h1b.le⟩, hz_mem⟩
    have hζm : ζ ∈ beamPrism (k - 1) m :=
      ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨h1a.le, h1b.le⟩, hz_mem⟩
    have hp : Odd (2 * k - 1 : ℤ) := ⟨k - 1, by ring⟩
    obtain ⟨hfk, hfkm⟩ := abs_odd_sub_two_pred hk
    have hW := isOpen_horizBox (2 * (k : ℝ) - 3) (2 * (k : ℝ) + 1)
      (2 * (m : ℝ) - 1) (2 * (m : ℝ) + 1)
    have hζW : ζ ∈ {x : E3 | x 0 ∈ Ioo (2 * (k : ℝ) - 3) (2 * (k : ℝ) + 1) ∧
        x 1 ∈ Ioo (2 * (m : ℝ) - 1) (2 * (m : ℝ) + 1)} := ⟨⟨by linarith, by linarith⟩, h1a, h1b⟩
    refine ⟨alphaBeam k m ζ, alphaBeam (k - 1) m ζ, 0, 3 * (2 * k - 1), h3.mul hp,
      alphaBeam_flap_z_eq_zero hζp (Or.inl hfk) hζ.2.2.le,
      alphaBeam_flap_z_eq_zero hζm (Or.inl hfkm) hζ.2.2.le,
      by simpa [show 2 * k - 1 - (k - 1) = k by omega, zorichReflect_fix_of_eq 0 hk] using
        alphaBeam_reflect_odd (k - 1) m 0 hp ζ,
      tendsto_alphaSlab_of_open_nhds hζp hW hζW fun x ⟨hxW, hxS⟩ ↦
        ⟨hxS.1, ⟨by linarith [show ζ 0 < x 0 from hxS.2], hxW.1.2⟩, hxW.2⟩,
      tendsto_alphaSlab_of_open_nhds hζm hW hζW fun x ⟨hxW, hxS⟩ ↦
        ⟨hxS.1, ⟨by push_cast; linarith [hxW.1.1],
          by push_cast; linarith [show x 0 < ζ 0 from hxS.2]⟩, hxW.2⟩⟩
  · set k := zorichBeamIdx (ζ 0)
    have h0a : 2 * (k : ℝ) - 1 < ζ 0 :=
      lt_of_le_of_ne (zorichBeamIdx_bounds (ζ 0)).1 (hne0 k).symm
    have h0b : ζ 0 < 2 * (k : ℝ) + 1 := (zorichBeamIdx_bounds (ζ 0)).2
    have hζp : ζ ∈ beamPrism k l := ⟨⟨h0a.le, h0b.le⟩, ⟨by linarith, by linarith⟩, hz_mem⟩
    have hζm : ζ ∈ beamPrism k (l - 1) :=
      ⟨⟨h0a.le, h0b.le⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩, hz_mem⟩
    have hp : Odd (2 * l - 1 : ℤ) := ⟨l - 1, by ring⟩
    obtain ⟨hfl, hflm⟩ := abs_odd_sub_two_pred hl
    have hW := isOpen_horizBox (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1)
      (2 * (l : ℝ) - 3) (2 * (l : ℝ) + 1)
    have hζW : ζ ∈ {x : E3 | x 0 ∈ Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) ∧
        x 1 ∈ Ioo (2 * (l : ℝ) - 3) (2 * (l : ℝ) + 1)} := ⟨⟨h0a, h0b⟩, by linarith, by linarith⟩
    refine ⟨alphaBeam k l ζ, alphaBeam k (l - 1) ζ, 1, 3 * (2 * l - 1), h3.mul hp,
      alphaBeam_flap_z_eq_zero hζp (Or.inr hfl) hζ.2.2.le,
      alphaBeam_flap_z_eq_zero hζm (Or.inr hflm) hζ.2.2.le,
      by simpa [show 2 * l - 1 - (l - 1) = l by omega, zorichReflect_fix_of_eq 1 hl] using
        alphaBeam_reflect_odd k (l - 1) 1 hp ζ,
      tendsto_alphaSlab_of_open_nhds hζp hW hζW fun x ⟨hxW, hxS⟩ ↦
        ⟨hxS.1, hxW.1, ⟨by linarith [show ζ 1 < x 1 from hxS.2], hxW.2.2⟩⟩,
      tendsto_alphaSlab_of_open_nhds hζm hW hζW fun x ⟨hxW, hxS⟩ ↦
        ⟨hxS.1, hxW.1, ⟨by push_cast; linarith [hxW.2.1],
          by push_cast; linarith [show x 1 < ζ 1 from hxS.2]⟩⟩⟩

/-- Two-flap corner boundary limits: if $\zeta \in F$ lies on both $\{x_0 = 2k - 1\}$ and
$\{x_1 = 2l - 1\}$, then there exist odd integers $n_1, n_2$ and four points
$\zeta_{00}, \zeta_{10}, \zeta_{01}, \zeta_{11} \in \{y_2 = 0\}$, symmetric across
$\{y_0 = n_1\}$ and $\{y_1 = n_2\}$, such that $\alpha(x)$ converges to each point as $x \to \zeta$
from the corresponding open beam around $\zeta$. -/
theorem alphaSlab_flap_limits_corner {ζ : EuclideanSpace ℝ (Fin 3)} {k l : ℤ}
    (hζ : ζ ∈ flapsGridF) (h0 : ζ 0 = 2 * (k : ℝ) - 1) (h1 : ζ 1 = 2 * (l : ℝ) - 1) :
    ∃ (n₁ n₂ : ℤ) (ζ₀₀ ζ₁₀ ζ₀₁ ζ₁₁ : EuclideanSpace ℝ (Fin 3)),
      Odd n₁ ∧ Odd n₂ ∧
      ζ₀₀ 2 = 0 ∧ ζ₁₀ 2 = 0 ∧ ζ₀₁ 2 = 0 ∧ ζ₁₁ 2 = 0 ∧
      ζ₁₀ = zorichReflect 0 n₁ ζ₀₀ ∧ ζ₁₁ = zorichReflect 0 n₁ ζ₀₁ ∧
      ζ₀₁ = zorichReflect 1 n₂ ζ₀₀ ∧ ζ₁₁ = zorichReflect 1 n₂ ζ₁₀ ∧
      Tendsto alphaSlab (𝓝[slabDomain ∩ {x | x 0 < ζ 0 ∧ x 1 < ζ 1}] ζ) (𝓝 ζ₀₀) ∧
      Tendsto alphaSlab (𝓝[slabDomain ∩ {x | ζ 0 < x 0 ∧ x 1 < ζ 1}] ζ) (𝓝 ζ₁₀) ∧
      Tendsto alphaSlab (𝓝[slabDomain ∩ {x | x 0 < ζ 0 ∧ ζ 1 < x 1}] ζ) (𝓝 ζ₀₁) ∧
      Tendsto alphaSlab (𝓝[slabDomain ∩ {x | ζ 0 < x 0 ∧ ζ 1 < x 1}] ζ) (𝓝 ζ₁₁) := by
  have hz_mem : ζ 2 ∈ Icc (0 : ℝ) 1 := ⟨hζ.2.1, by linarith [hζ.2.2]⟩
  have h3 : Odd (3 : ℤ) := ⟨1, by ring⟩
  have hp₁ : Odd (2 * k - 1 : ℤ) := ⟨k - 1, by ring⟩
  have hp₂ : Odd (2 * l - 1 : ℤ) := ⟨l - 1, by ring⟩
  have hζ₀₀ : ζ ∈ beamPrism (k - 1) (l - 1) :=
    ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
      ⟨by push_cast; linarith, by push_cast; linarith⟩, hz_mem⟩
  have hζ₁₀ : ζ ∈ beamPrism k (l - 1) :=
    ⟨⟨by linarith, by linarith⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩, hz_mem⟩
  have hζ₀₁ : ζ ∈ beamPrism (k - 1) l :=
    ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨by linarith, by linarith⟩, hz_mem⟩
  have hζ₁₁ : ζ ∈ beamPrism k l := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hz_mem⟩
  have hW := isOpen_horizBox (2 * (k : ℝ) - 3) (2 * (k : ℝ) + 1)
    (2 * (l : ℝ) - 3) (2 * (l : ℝ) + 1)
  have hζW : ζ ∈ {x : E3 | x 0 ∈ Ioo (2 * (k : ℝ) - 3) (2 * (k : ℝ) + 1) ∧
      x 1 ∈ Ioo (2 * (l : ℝ) - 3) (2 * (l : ℝ) + 1)} :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨hf_k, hf_km⟩ := abs_odd_sub_two_pred h0
  refine ⟨3 * (2 * k - 1), 3 * (2 * l - 1), alphaBeam (k - 1) (l - 1) ζ, alphaBeam k (l - 1) ζ,
    alphaBeam (k - 1) l ζ, alphaBeam k l ζ, h3.mul hp₁, h3.mul hp₂,
    alphaBeam_flap_z_eq_zero hζ₀₀ (Or.inl hf_km) hζ.2.2.le,
    alphaBeam_flap_z_eq_zero hζ₁₀ (Or.inl hf_k) hζ.2.2.le,
    alphaBeam_flap_z_eq_zero hζ₀₁ (Or.inl hf_km) hζ.2.2.le,
    alphaBeam_flap_z_eq_zero hζ₁₁ (Or.inl hf_k) hζ.2.2.le,
    by simpa [show 2 * k - 1 - (k - 1) = k by omega, zorichReflect_fix_of_eq 0 h0] using
      alphaBeam_reflect_odd (k - 1) (l - 1) 0 hp₁ ζ,
    by simpa [show 2 * k - 1 - (k - 1) = k by omega, zorichReflect_fix_of_eq 0 h0] using
      alphaBeam_reflect_odd (k - 1) l 0 hp₁ ζ,
    by simpa [show 2 * l - 1 - (l - 1) = l by omega, zorichReflect_fix_of_eq 1 h1] using
      alphaBeam_reflect_odd (k - 1) (l - 1) 1 hp₂ ζ,
    by simpa [show 2 * l - 1 - (l - 1) = l by omega, zorichReflect_fix_of_eq 1 h1] using
      alphaBeam_reflect_odd k (l - 1) 1 hp₂ ζ,
    tendsto_alphaSlab_of_open_nhds hζ₀₀ hW hζW fun x ⟨hxW, hxS⟩ ↦
      ⟨hxS.1, ⟨by push_cast; linarith [hxW.1.1], by push_cast; linarith [hxS.2.1]⟩,
        ⟨by push_cast; linarith [hxW.2.1], by push_cast; linarith [hxS.2.2]⟩⟩,
    tendsto_alphaSlab_of_open_nhds hζ₁₀ hW hζW fun x ⟨hxW, hxS⟩ ↦
      ⟨hxS.1, ⟨by linarith [hxS.2.1], hxW.1.2⟩,
        ⟨by push_cast; linarith [hxW.2.1], by push_cast; linarith [hxS.2.2]⟩⟩,
    tendsto_alphaSlab_of_open_nhds hζ₀₁ hW hζW fun x ⟨hxW, hxS⟩ ↦
      ⟨hxS.1, ⟨by push_cast; linarith [hxW.1.1], by push_cast; linarith [hxS.2.1]⟩,
        ⟨by linarith [hxS.2.2], hxW.2.2⟩⟩,
    tendsto_alphaSlab_of_open_nhds hζ₁₁ hW hζW fun x ⟨hxW, hxS⟩ ↦
      ⟨hxS.1, ⟨by linarith [hxS.2.1], hxW.1.2⟩, ⟨by linarith [hxS.2.2], hxW.2.2⟩⟩⟩

end AlphaSlabProperties

section RegularityAndQuasiregularity

/-- `alphaSlab` is globally $9$-Lipschitz on the upper half-slab $\mathbb{R}^2 \times [1/2, 1]$. -/
theorem lipschitzOnWith_alphaSlab_upper :
    LipschitzOnWith 9 alphaSlab {x | x 2 ∈ Icc (1 / 2 : ℝ) 1} := by
  classical
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  let γ : ℝ → E3 := fun t ↦ (1 - t) • x + t • y
  have hγ_c : ∀ (j : Fin 3) (t : ℝ), (γ t) j = x j + t * (y j - x j) := fun j t ↦ by
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hγ_z : ∀ t ∈ Icc (0 : ℝ) 1, (γ t) 2 ∈ Icc (1 / 2 : ℝ) 1 := fun t ht ↦ by
    rw [hγ_c]; exact ⟨by nlinarith [hx.1, hy.1, ht.1, ht.2], by nlinarith [hx.2, hy.2, ht.1, ht.2]⟩
  have hγ_d : ∀ s t : ℝ, s ≤ t → dist (γ s) (γ t) = (t - s) * dist x y := fun s t hst ↦ by
    have hsub : γ s - γ t = (s - t) • (y - x) := by dsimp only [γ]; module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hst), ← dist_eq_norm, dist_comm y x]
  have hstep : ∀ (N : ℕ) (F : Finset ℝ), F.card ≤ N → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      (∀ r ∈ Ioo s t,
        (y 0 ≠ x 0 ∧ ∃ k : ℤ, (γ r) 0 = 2 * (k : ℝ) - 1) ∨
        (y 1 ≠ x 1 ∧ ∃ l : ℤ, (γ r) 1 = 2 * (l : ℝ) - 1) → r ∈ F) →
      dist (alphaSlab (γ s)) (alphaSlab (γ t)) ≤ 9 * ((t - s) * dist x y) := by
    intro N; induction N with
    | zero =>
      intro F hF s t hs hst ht hcov
      have hFe : F = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hF)
      rcases hst.eq_or_lt with rfl | hlt
      · simp
      · let u : ℝ := (s + t) / 2
        have hus : s < u := by dsimp [u]; linarith
        have hut : u < t := by dsimp [u]; linarith
        have hseg : ∀ j : Fin 2, let q := zorichBeamIdx ((γ u) j.castSucc)
            (γ s) j.castSucc ∈ Icc (2 * (q : ℝ) - 1) (2 * (q : ℝ) + 1) ∧
            (γ t) j.castSucc ∈ Icc (2 * (q : ℝ) - 1) (2 * (q : ℝ) + 1) := fun j ↦ by
          set q := zorichBeamIdx ((γ u) j.castSucc)
          have hu_b := zorichBeamIdx_bounds ((γ u) j.castSucc)
          by_cases hconst : y j.castSucc = x j.castSucc
          · have hce : ∀ a, (γ a) j.castSucc = (γ u) j.castSucc := fun a ↦ by
              rw [hγ_c, hγ_c, hconst]; ring
            rw [hce s, hce t]; exact ⟨⟨hu_b.1, hu_b.2.le⟩, ⟨hu_b.1, hu_b.2.le⟩⟩
          · have hno : ∀ r ∈ Ioo s t, ∀ k : ℤ, (γ r) j.castSucc ≠ 2 * (k : ℝ) - 1 :=
              fun r hr k hk ↦ by
                have hrF : r ∈ F := hcov r hr (by
                  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
                  · exact Or.inl ⟨hconst, k, hk⟩
                  · exact Or.inr ⟨hconst, k, hk⟩)
                simp [hFe] at hrF
            have hu1 : 2 * (q : ℝ) - 1 < (γ u) j.castSucc :=
              lt_of_le_of_ne hu_b.1 (hno u ⟨hus, hut⟩ q).symm
            have hnb : ∀ (a b : ℝ) (c : ℤ), s ≤ a → a ≤ t → s ≤ b → b ≤ t →
                ¬ ((γ a) j.castSucc < 2 * (c : ℝ) - 1 ∧ 2 * (c : ℝ) - 1 < (γ b) j.castSucc) := by
              intro a b c hsa hat hsb hbt ⟨ha, hb⟩
              let d : ℝ := y j.castSucc - x j.castSucc
              have hd : d ≠ 0 := sub_ne_zero.mpr hconst
              let r : ℝ := (2 * (c : ℝ) - 1 - x j.castSucc) / d
              have hγr : (γ r) j.castSucc = 2 * (c : ℝ) - 1 := by
                rw [hγ_c]; change x j.castSucc + ((2 * (c : ℝ) - 1 - x j.castSucc) / d) * d = _
                rw [div_mul_cancel₀ _ hd]; ring
              rw [hγ_c] at ha hb
              rcases lt_or_gt_of_ne hd with hdn | hdp
              · exact hno r ⟨lt_of_le_of_lt hsb ((lt_div_iff_of_neg hdn).mpr (by linarith)),
                  lt_of_lt_of_le ((div_lt_iff_of_neg hdn).mpr (by linarith)) hat⟩ c hγr
              · exact hno r ⟨lt_of_le_of_lt hsa ((lt_div_iff₀ hdp).mpr (by linarith)),
                  lt_of_lt_of_le ((div_lt_iff₀ hdp).mpr (by linarith)) hbt⟩ c hγr
            have hbd : ∀ a : ℝ, s ≤ a → a ≤ t →
                (γ a) j.castSucc ∈ Icc (2 * (q : ℝ) - 1) (2 * (q : ℝ) + 1) := fun a hsa hat ↦
              ⟨by by_contra h; push Not at h; exact hnb a u q hsa hat hus.le hut.le ⟨h, hu1⟩,
               by by_contra h; push Not at h
                  exact hnb u a (q + 1) hus.le hut.le hsa hat
                    ⟨by push_cast; linarith [hu_b.2], by push_cast; linarith⟩⟩
            exact ⟨hbd s le_rfl hst, hbd t hst le_rfl⟩
        have hzs := hγ_z s ⟨hs, hst.trans ht⟩; have hzt := hγ_z t ⟨hs.trans hst, ht⟩
        have hms : γ s ∈ beamPrism (zorichBeamIdx ((γ u) 0)) (zorichBeamIdx ((γ u) 1)) :=
          ⟨(hseg 0).1, (hseg 1).1, by linarith [hzs.1], hzs.2⟩
        have hmt : γ t ∈ beamPrism (zorichBeamIdx ((γ u) 0)) (zorichBeamIdx ((γ u) 1)) :=
          ⟨(hseg 0).2, (hseg 1).2, by linarith [hzt.1], hzt.2⟩
        rw [alphaSlab_eq_alphaBeam_of_mem hms (Or.inr hzs.1),
          alphaSlab_eq_alphaBeam_of_mem hmt (Or.inr hzt.1), ← hγ_d s t hst]
        exact (lipschitzOnWith_iff_dist_le_mul.mp (lipschitzOnWith_alphaBeam _ _)) _ hms _ hmt
    | succ N ih =>
      intro F hF s t hs hst ht hcov
      by_cases hex : ∃ r ∈ F, r ∈ Ioo s t
      · obtain ⟨r, hrF, hrs, hrt⟩ := hex
        have hcard : (F.erase r).card ≤ N := by have := Finset.card_erase_lt_of_mem hrF; omega
        have h1 := ih (F.erase r) hcard s r hs hrs.le (hrt.le.trans ht) fun q hq hc ↦
          Finset.mem_erase.mpr ⟨hq.2.ne, hcov q ⟨hq.1, hq.2.trans hrt⟩ hc⟩
        have h2 := ih (F.erase r) hcard r t (hs.trans hrs.le) hrt.le ht fun q hq hc ↦
          Finset.mem_erase.mpr ⟨hq.1.ne', hcov q ⟨hrs.trans hq.1, hq.2⟩ hc⟩
        calc dist (alphaSlab (γ s)) (alphaSlab (γ t))
            ≤ dist (alphaSlab (γ s)) (alphaSlab (γ r)) +
                dist (alphaSlab (γ r)) (alphaSlab (γ t)) := dist_triangle _ _ _
          _ ≤ 9 * ((r - s) * dist x y) + 9 * ((t - r) * dist x y) := add_le_add h1 h2
          _ = 9 * ((t - s) * dist x y) := by ring
      · push Not at hex
        exact ih ∅ (Nat.zero_le N) s t hs hst ht fun r hr hc ↦ (hex r (hcov r hr hc) hr).elim
  let Fset : Fin 3 → Finset ℝ := fun j ↦
    (Finset.Icc ⌊(min (x j) (y j) + 1) / 2⌋ ⌈(max (x j) (y j) + 1) / 2⌉).image
      fun m : ℤ ↦ (2 * (m : ℝ) - 1 - x j) / (y j - x j)
  have hcm : ∀ (j : Fin 3) {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → y j ≠ x j →
      ∀ k : ℤ, (γ r) j = 2 * (k : ℝ) - 1 → r ∈ Fset j := fun j r hr hne k hk ↦ by
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have hmin : min (x j) (y j) ≤ (γ r) j := by
        rw [hγ_c]; rcases le_total (x j) (y j) with hle | hle
        · rw [min_eq_left hle]; nlinarith [hr.1]
        · rw [min_eq_right hle]; nlinarith [hr.2]
      exact_mod_cast (Int.floor_le _).trans (by linarith : (min (x j) (y j) + 1) / 2 ≤ (k : ℝ))
    · have hmax : (γ r) j ≤ max (x j) (y j) := by
        rw [hγ_c]; rcases le_total (x j) (y j) with hle | hle
        · rw [max_eq_right hle]; nlinarith [hr.2]
        · rw [max_eq_left hle]; nlinarith [hr.1]
      exact_mod_cast (by linarith : (k : ℝ) ≤ (max (x j) (y j) + 1) / 2).trans (Int.le_ceil _)
    · rw [hγ_c] at hk; rw [div_eq_iff (sub_ne_zero.mpr hne)]; linarith
  have hres := hstep (Fset 0 ∪ Fset 1).card (Fset 0 ∪ Fset 1) le_rfl 0 1 le_rfl zero_le_one le_rfl
    fun r hr hc ↦ hc.elim (fun ⟨hne, k, hk⟩ ↦ Finset.mem_union_left _ (hcm 0 hr hne k hk))
      (fun ⟨hne, l, hl⟩ ↦ Finset.mem_union_right _ (hcm 1 hr hne l hl))
  simpa only [γ, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add, one_mul,
    NNReal.coe_ofNat] using hres

/-- `alphaSlab` is continuous on the entire domain `slabDomain`
$(\mathbb{R}^2 \times [0, 1]) \setminus F$. -/
theorem continuousOn_alphaSlab : ContinuousOn alphaSlab slabDomain := by
  have h1D : ∀ t : ℝ, ∃ r > 0, ∀ s : ℝ, |s - t| < r →
      ∃ k : ℤ, t ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) ∧
        s ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) ∧
        ((∀ j : ℤ, s ≠ 2 * (j : ℝ) - 1) → s < 2 * (k : ℝ) + 1) := fun t ↦ by
    by_cases hodd : ∃ k : ℤ, t = 2 * (k : ℝ) - 1
    · obtain ⟨k, rfl⟩ := hodd
      refine ⟨1, zero_lt_one, fun s hs ↦ ?_⟩; rw [abs_lt] at hs
      by_cases hle : 2 * (k : ℝ) - 1 ≤ s
      · exact ⟨k, ⟨le_rfl, by linarith⟩, ⟨hle, by linarith⟩, fun _ ↦ by linarith⟩
      · exact ⟨k - 1, ⟨by push_cast; linarith, by push_cast; linarith⟩,
          ⟨by push_cast; linarith, by push_cast; linarith⟩, fun _ ↦ by push_cast; linarith⟩
    · set k := zorichBeamIdx t
      have hta : 2 * (k : ℝ) - 1 < t :=
        lt_of_le_of_ne (zorichBeamIdx_bounds t).1 fun heq ↦ hodd ⟨k, heq.symm⟩
      have htb : t < 2 * (k : ℝ) + 1 := (zorichBeamIdx_bounds t).2
      let r : ℝ := min (t - (2 * (k : ℝ) - 1)) ((2 * (k : ℝ) + 1) - t)
      have hr1 : r ≤ t - (2 * (k : ℝ) - 1) := min_le_left _ _
      have hr2 : r ≤ (2 * (k : ℝ) + 1) - t := min_le_right _ _
      refine ⟨r, lt_min (sub_pos.mpr hta) (sub_pos.mpr htb), fun s hs ↦ ?_⟩
      rw [abs_lt] at hs
      exact ⟨k, ⟨hta.le, htb.le⟩, ⟨by linarith, by linarith⟩, fun _ ↦ by linarith⟩
  intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨r₀, hr₀, h0⟩ := h1D (x 0); obtain ⟨r₁, hr₁, h1⟩ := h1D (x 1)
  refine ⟨min (min r₀ r₁) (ε / 9), lt_min (lt_min hr₀ hr₁) (by linarith), fun y hy hdist ↦ ?_⟩
  have hdx : ∀ j : Fin 3, |y j - x j| ≤ dist y x := fun j ↦ by
    rw [dist_eq_norm]; simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - x) j
  obtain ⟨n, hxn, hyn, hyn_lt⟩ := h0 (y 0)
    (lt_of_le_of_lt (hdx 0) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨m, hxm, hym, hym_lt⟩ := h1 (y 1)
    (lt_of_le_of_lt (hdx 1) (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _))))
  have hxb : x ∈ beamPrism n m := ⟨hxn, hxm, hx.1⟩; have hyb : y ∈ beamPrism n m := ⟨hyn, hym, hy.1⟩
  have hxe : alphaSlab x = alphaBeam n m x := alphaSlab_eq_alphaBeam_of_mem hxb (by
    by_cases hz : 1 / 2 ≤ x 2
    · exact Or.inr hz
    · push Not at hz
      exact Or.inl ⟨lt_of_le_of_ne hxn.2 fun heq ↦ hx.2 ⟨Or.inl ⟨n + 1, by push_cast; linarith⟩,
          hx.1.1, hz⟩,
        lt_of_le_of_ne hxm.2 fun heq ↦ hx.2 ⟨Or.inr ⟨m + 1, by push_cast; linarith⟩, hx.1.1, hz⟩⟩)
  have hye : alphaSlab y = alphaBeam n m y := alphaSlab_eq_alphaBeam_of_mem hyb (by
    by_cases hz : 1 / 2 ≤ y 2
    · exact Or.inr hz
    · push Not at hz
      exact Or.inl ⟨hyn_lt fun j hj ↦ hy.2 ⟨Or.inl ⟨j, hj⟩, hy.1.1, hz⟩,
        hym_lt fun i hi ↦ hy.2 ⟨Or.inr ⟨i, hi⟩, hy.1.1, hz⟩⟩)
  rw [hxe, hye]
  have hlip := (lipschitzOnWith_iff_dist_le_mul.mp (lipschitzOnWith_alphaBeam n m)) y hyb x hxb
  have hlt_eps : dist y x < ε / 9 := lt_of_lt_of_le hdist (min_le_right _ _)
  calc dist (alphaBeam n m y) (alphaBeam n m x) ≤ 9 * dist y x := by simpa using hlip
    _ < ε := by linarith

/-- `alphaSlab` is locally Lipschitz on `interior slabDomain`. -/
theorem locallyLipschitzOn_alphaSlab : LocallyLipschitzOn (interior slabDomain) alphaSlab := by
  intro x hx; have hx' := hx; rw [interior_slabDomain] at hx'
  by_cases hz : 1 / 2 < x 2
  · refine ⟨9, {z | z 2 ∈ Ioo (1 / 2 : ℝ) 1}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds ⟨hz, hx'.1.2⟩),
      lipschitzOnWith_alphaSlab_upper.mono fun _ h ↦ Ioo_subset_Icc_self h⟩
  · push Not at hz; set n := zorichBeamIdx (x 0); set m := zorichBeamIdx (x 1)
    have hxi : x ∈ interior (beamPrism n m) := by
      rw [interior_beamPrism]
      exact ⟨⟨lt_of_le_of_ne (zorichBeamIdx_bounds (x 0)).1 fun heq ↦
          hx'.2 ⟨Or.inl ⟨n, heq.symm⟩, hx'.1.1.le, hz⟩, (zorichBeamIdx_bounds (x 0)).2⟩,
        ⟨lt_of_le_of_ne (zorichBeamIdx_bounds (x 1)).1 fun heq ↦
          hx'.2 ⟨Or.inr ⟨m, heq.symm⟩, hx'.1.1.le, hz⟩, (zorichBeamIdx_bounds (x 1)).2⟩, hx'.1⟩
    refine ⟨9, interior (beamPrism n m), mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hxi),
      lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb ↦ ?_⟩
    have ha' := ha; rw [interior_beamPrism] at ha'
    have hb' := hb; rw [interior_beamPrism] at hb'
    rw [alphaSlab_eq_alphaBeam_of_mem (interior_subset ha) (Or.inl ⟨ha'.1.2, ha'.2.1.2⟩),
      alphaSlab_eq_alphaBeam_of_mem (interior_subset hb) (Or.inl ⟨hb'.1.2, hb'.2.1.2⟩)]
    exact (lipschitzOnWith_iff_dist_le_mul.mp (lipschitzOnWith_alphaBeam n m))
      a (interior_subset ha) b (interior_subset hb)

private lemma alphaPrime_ae_fderiv_distortion :
    ∀ᵐ u ∂(volume : Measure E3), u ∈ interior unitPrismU →
      DifferentiableAt ℝ alphaPrime u ∧
      ‖fderiv ℝ alphaPrime u‖ ^ 3 ≤ alphaDilatation * (fderiv ℝ alphaPrime u).toLinearMap.det ∧
      (fderiv ℝ alphaPrime u).toLinearMap.det ≤
        alphaDilatation * (fderiv ℝ alphaPrime u).minNorm ^ 3 := by
  have hlip : LocallyLipschitzOn (interior unitPrismU) alphaPrime := fun _ hx ↦
    ⟨9, interior unitPrismU, mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx),
      lipschitzOnWith_alphaPrime.mono interior_subset⟩
  have hdiff := hlip.ae_differentiableAt_of_mem (μ := volume) isOpen_interior
  rcases isQuasiregularOn_alphaPrime with ⟨_, _, _, _, D, hD, _, hout, hin⟩
  have hae_eq : ∀ᵐ u ∂(volume.restrict (interior unitPrismU)), D u = fderiv ℝ alphaPrime u :=
    hD.ae_eq hlip.hasWeakFDerivOn_fderiv
  rw [ae_restrict_iff' isOpen_interior.measurableSet] at hout hin hae_eq
  filter_upwards [hdiff, hout, hin, hae_eq] with u hdu ho hi heq hu
  exact ⟨hdu hu, by simpa [heq hu] using ho hu, by simpa [heq hu] using hi hu⟩

private lemma alphaBeam_ae_fderiv_distortion (n m : ℤ) :
    ∀ᵐ x ∂(volume : Measure E3), x ∈ interior (beamPrism n m) →
      ‖fderiv ℝ (alphaBeam n m) x‖ ^ 3 ≤
        alphaDilatation * (fderiv ℝ (alphaBeam n m) x).toLinearMap.det ∧
      (fderiv ℝ (alphaBeam n m) x).toLinearMap.det ≤
        alphaDilatation * (fderiv ℝ (alphaBeam n m) x).minNorm ^ 3 := by
  let L : E3 ≃ₗᵢ[ℝ] E3 := beamLinearIso n m
  let c₁ : E3 := WithLp.toLp 2 ![-((-1 : ℝ) ^ n * (2 * (n : ℝ))),
    -((-1 : ℝ) ^ m * (2 * (m : ℝ))), 0]
  let c₂ : E3 := WithLp.toLp 2 ![6 * (n : ℝ), 6 * (m : ℝ), 0]
  have hbu_eq : (beamToUnit n m : E3 → E3) = fun x ↦ L x + c₁ := by
    funext x; ext j; fin_cases j <;> simp [L, c₁, beamLinearIso] <;> ring
  have hut_eq : (unitToTargetBeam n m : E3 → E3) = fun y ↦ L y + c₂ := by
    funext y; ext j; fin_cases j <;> simp [L, c₂, beamLinearIso] <;> ring
  have hmp : MeasurePreserving (beamToUnit n m) volume volume := by
    rw [hbu_eq]; exact (measurePreserving_add_right volume c₁).comp L.measurePreserving
  have hpre_int : ∀ x : E3, x ∈ interior (beamPrism n m) →
      beamToUnit n m x ∈ interior unitPrismU := fun x hx ↦ by
    rw [← beamPrism_zero_zero, interior_beamPrism]; rw [interior_beamPrism] at hx
    simp only [Int.cast_zero, mul_zero, zero_sub, zero_add]
    have hc : ∀ (k : ℤ) (t : ℝ), t ∈ Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) →
        (-1 : ℝ) ^ k * (t - 2 * (k : ℝ)) ∈ Ioo (-1 : ℝ) 1 := fun k t ht ↦ by
      rw [mem_Ioo, ← abs_lt, abs_mul, abs_neg_one_zpow, one_mul, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨hc n (x 0) hx.1, hc m (x 1) hx.2.1, hx.2.2⟩
  have hL_det_sq :
      ((L : E3 →L[ℝ] E3).toLinearMap).det * ((L : E3 →L[ℝ] E3).toLinearMap).det = 1 := by
    rw [← LinearMap.det_comp, show (L : E3 →L[ℝ] E3).toLinearMap.comp (L : E3 →L[ℝ] E3).toLinearMap
      = LinearMap.id from LinearMap.ext fun v ↦ L.left_inv v, LinearMap.det_id]
  filter_upwards [hmp.quasiMeasurePreserving.ae alphaPrime_ae_fderiv_distortion] with x hx_ae hx_int
  obtain ⟨hdiff, ho, hi⟩ := hx_ae (hpre_int x hx_int)
  set T : E3 →L[ℝ] E3 := fderiv ℝ alphaPrime (beamToUnit n m x)
  have hbu_fd : HasFDerivAt (beamToUnit n m) (L : E3 →L[ℝ] E3) x := by
    rw [hbu_eq]; exact ((L : E3 →L[ℝ] E3).hasFDerivAt (x := x)).add_const c₁
  have hut_fd : HasFDerivAt (unitToTargetBeam n m) (L : E3 →L[ℝ] E3)
      (alphaPrime (beamToUnit n m x)) := by
    rw [hut_eq]
    exact ((L : E3 →L[ℝ] E3).hasFDerivAt (x := alphaPrime (beamToUnit n m x))).add_const c₂
  have hfd_eq : fderiv ℝ (alphaBeam n m) x =
      (L : E3 →L[ℝ] E3).comp (T.comp (L : E3 →L[ℝ] E3)) :=
    (hut_fd.comp x (hdiff.hasFDerivAt.comp x hbu_fd)).fderiv
  have hnorm : ‖(L : E3 →L[ℝ] E3).comp (T.comp (L : E3 →L[ℝ] E3))‖ = ‖T‖ := by
    rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
      ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  have hdet : ((L : E3 →L[ℝ] E3).comp (T.comp (L : E3 →L[ℝ] E3))).toLinearMap.det =
      T.toLinearMap.det := by
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    linear_combination T.toLinearMap.det * hL_det_sq
  rw [hfd_eq, hnorm, minNorm_conj_iso L T, hdet]
  exact ⟨ho, hi⟩

/-- Each beam map `alphaBeam n m` is $(36, 36)$-quasiregular on `interior (beamPrism n m)`. -/
theorem isQuasiregularOn_alphaBeam (n m : ℤ) :
    IsQuasiregularOn alphaDilatation alphaDilatation (alphaBeam n m)
      (interior (beamPrism n m)) := by
  have hlip : LocallyLipschitzOn (interior (beamPrism n m)) (alphaBeam n m) := fun _ hx ↦
    ⟨9, interior (beamPrism n m), mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx),
      (lipschitzOnWith_alphaBeam n m).mono interior_subset⟩
  refine isQuasiregularOn_of_locallyLipschitzOn one_le_alphaDilatation one_le_alphaDilatation
    isOpen_interior hlip ?_ ?_
  · rw [ae_restrict_iff' isOpen_interior.measurableSet]
    filter_upwards [alphaBeam_ae_fderiv_distortion n m] with x hx hmem; exact (hx hmem).1
  · rw [ae_restrict_iff' isOpen_interior.measurableSet]
    filter_upwards [alphaBeam_ae_fderiv_distortion n m] with x hx hmem; exact (hx hmem).2

/-- The global slab extension `alphaSlab` is $(36, 36)$-quasiregular on `interior slabDomain`. -/
theorem isQuasiregularOn_alphaSlab :
    IsQuasiregularOn alphaDilatation alphaDilatation alphaSlab (interior slabDomain) := by
  let Z : Set E3 :=
    (⋃ j : ℤ, {x | x 0 = 2 * (j : ℝ) - 1}) ∪ (⋃ i : ℤ, {x | x 1 = 2 * (i : ℝ) - 1})
  have hZ_null : volume Z = 0 :=
    measure_union_null (measure_iUnion_null fun _ ↦ volume_coord_eq_zero 0 _)
      (measure_iUnion_null fun _ ↦ volume_coord_eq_zero 1 _)
  have hae : ∀ᵐ x ∂(volume : Measure E3), x ∈ interior slabDomain →
      ‖fderiv ℝ alphaSlab x‖ ^ 3 ≤
        alphaDilatation * (fderiv ℝ alphaSlab x).toLinearMap.det ∧
      (fderiv ℝ alphaSlab x).toLinearMap.det ≤
        alphaDilatation * (fderiv ℝ alphaSlab x).minNorm ^ 3 := by
    filter_upwards [compl_mem_ae_iff.mpr hZ_null,
      ae_all_iff.mpr fun p : ℤ × ℤ ↦ alphaBeam_ae_fderiv_distortion p.1 p.2] with x hxZ hx_all hxi
    rw [interior_slabDomain] at hxi
    set n := zorichBeamIdx (x 0); set m := zorichBeamIdx (x 1)
    have hxm : x ∈ interior (beamPrism n m) := by
      rw [interior_beamPrism]
      exact ⟨⟨lt_of_le_of_ne (zorichBeamIdx_bounds (x 0)).1 fun heq ↦
          hxZ (Or.inl (mem_iUnion.mpr ⟨n, heq.symm⟩)), (zorichBeamIdx_bounds (x 0)).2⟩,
        ⟨lt_of_le_of_ne (zorichBeamIdx_bounds (x 1)).1 fun heq ↦
          hxZ (Or.inr (mem_iUnion.mpr ⟨m, heq.symm⟩)), (zorichBeamIdx_bounds (x 1)).2⟩, hxi.1⟩
    have hev : alphaSlab =ᶠ[𝓝 x] alphaBeam n m :=
      eventually_of_mem (isOpen_interior.mem_nhds hxm) fun y hy ↦ by
        have hy' := hy; rw [interior_beamPrism] at hy'
        exact alphaSlab_eq_alphaBeam_of_mem (interior_subset hy) (Or.inl ⟨hy'.1.2, hy'.2.1.2⟩)
    rw [hev.fderiv_eq]; exact hx_all (n, m) hxm
  refine isQuasiregularOn_of_locallyLipschitzOn one_le_alphaDilatation one_le_alphaDilatation
    isOpen_interior locallyLipschitzOn_alphaSlab ?_ ?_
  · rw [ae_restrict_iff' isOpen_interior.measurableSet]
    filter_upwards [hae] with x hx hmem; exact (hx hmem).1
  · rw [ae_restrict_iff' isOpen_interior.measurableSet]
    filter_upwards [hae] with x hx hmem; exact (hx hmem).2

end RegularityAndQuasiregularity

end Papers.arxiv_2411_10190
