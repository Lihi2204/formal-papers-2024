module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import Papers.arxiv_2404_01586.DomainCalculus

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Space-Time Tensor-Product Meshes and Finite Element Spaces ($V_h^k, W_h^{k-1}, M_h^{k-1}$)

This module formalizes the uniform temporal and tensor-product spatial box meshes and the
conforming and discontinuous high-order finite element spaces of Section 3.1 (eqs.
`(3.1a)`–`(3.1c)`) for multi-species reaction-diffusion mean-field control (MFC) barycenters on
Euclidean rectangular box domains:

1. **Spacetime tensor-product meshes**: uniform temporal subdivisions `I_m = [t_m, t_{m+1}]` of
   `[0, T]` with `N_T` cells (`timeStep`, `timeGridPoint`, `timeCell`, `openTimeCell`,
   `partCoordCell`) and axis-aligned tensor-product spatial box subdivisions `S_n` of
   `boxDomain a b` with `N_S = ∏ r, M r` cells (`spaceStep`, `spaceCell`, `openSpaceCell`,
   `partSpaceCell`), disjoint half-open/closed cell partitions, measure-zero cell-interface lemmas,
   cellwise integral additivity, and concrete 3D instantiations `meshGrid16Cube3D` (`4096` cells)
   and `meshGrid32Cube3D` (`32768` cells) on `unitCube3D = [0, 1]^3`.
2. **Tensor-product coordinate-degree polynomial spaces**: `spacetimeCoordPolySubmodule`, closure
   under univariate/multivariate polynomial products, spatial slicing, temporal differentiation,
   and spatial gradient components.
3. **Conforming and discontinuous finite element spaces**:
   * `spacetimeFESpaceV` (`V_h^k`): continuous piecewise `Q^k(I_m) ⊗ Q^k(S_n)` functions on
     `[0, T] × boxDomain a b`, proved weakly differentiable on `openSpacetimeDomain T a b`
     (`hasWeakFDerivOn_of_mem_spacetimeFESpaceV`) and embedded linearly into the genuine Sobolev
     space `TauCeti.W1p volume (openSpacetimeDomain T a b) 2` (`spacetimeFEToW1p`, `H^1(\Omega_t)`).
   * `spacetimeFESpaceW` (`W_h^{k-1}`) and `spatialFESpaceM` (`M_h^{k-1}`): discontinuous cellwise
     tensor-product polynomial spaces with genuine `L^2(\Omega_t)` and `L^2(\Omega)` membership
     (`memLp_two_of_mem_spacetimeFESpaceW`, `memLp_two_of_mem_spatialFESpaceM`).

## Main declarations

* `partCoordCell`, `timeStep`, `timeGridPoint`, `timeCell`, `openTimeCell`: uniform temporal mesh
  intervals and disjoint partition.
* `numSpaceCells`, `spaceStep`, `spaceCellLower`, `spaceCellUpper`, `spaceCell`, `openSpaceCell`,
  `partSpaceCell`, `meshGrid16Cube3D`, `meshGrid32Cube3D`: tensor-product spatial box subdivisions
  and 3D grids.
* `setIntegral_Icc_eq_sum_timeCell`, `setIntegral_boxDomain_eq_sum_spaceCell`: cellwise integral
  additivity.
* `spacetimeCoordPolySubmodule`: tensor-product polynomial submodule
  `Q^{k_t}(\mathbb{R}) \otimes Q^{k_x}(\mathbb{R}^d)` and algebraic/differential closure lemmas.
* `spacetimeFESpaceV`, `openSpacetimeDomain`, `spacetimeGrad`,
  `hasWeakFDerivOn_of_mem_spacetimeFESpaceV`, `spacetimeFEToW1p`, `value_spacetimeFEToW1p_ae`,
  `gradient_spacetimeFEToW1p_ae`: conforming space `V_h^k` and genuine `H^1(\Omega_t)`
  (`TauCeti.W1p`, `p = 2`) Sobolev conformance.
* `spacetimeFESpaceW`, `spatialFESpaceM`, `memLp_two_of_mem_spacetimeFESpaceW`,
  `memLp_two_of_mem_spatialFESpaceM`: discontinuous spaces `W_h^{k-1}`, `M_h^{k-1}` and `L^2`
  membership.

## Source correspondence

* `arXiv:2404.01586v1`, Section 3.1, eqs. `(3.1a)`–`(3.1c)`: `timeStep`, `timeCell`, `spaceCell`,
  `numSpaceCells`, `spacetimeCoordPolySubmodule`, `spacetimeFESpaceV`,
  `hasWeakFDerivOn_of_mem_spacetimeFESpaceV`, `spacetimeFEToW1p`, `spacetimeFESpaceW`,
  `spatialFESpaceM`, `memLp_two_of_mem_spacetimeFESpaceW`, `memLp_two_of_mem_spatialFESpaceM`.
* `arXiv:2404.01586v1`, Sections 4.1–4.2 (`16 × 16 × 16` and `32 × 32 × 32` spatial grids on
  `[0, 1]^3`): `meshGrid16Cube3D`, `numSpaceCells_meshGrid16Cube3D`,
  `iUnion_spaceCell_meshGrid16Cube3D`, `meshGrid32Cube3D`, `numSpaceCells_meshGrid32Cube3D`,
  `iUnion_spaceCell_meshGrid32Cube3D`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Polynomial Topology

/-! ### 1. Uniform Temporal and Tensor-Product Spatial Box Meshes -/

section UniformCoordGrid

/-- Partitioned 1D uniform sub-cell (`Ico` on interior cells, `Icc` on the final cell) of `[a₀, b₀]`
with `m₀` subdivisions. -/
def partCoordCell (a₀ b₀ : ℝ) (m₀ : ℕ) (m : Fin m₀) : Set ℝ :=
  let h := (b₀ - a₀) / m₀
  if m.val + 1 = m₀ then Set.Icc (a₀ + m.val * h) (a₀ + (m.val + 1 : ℕ) * h)
  else Set.Ico (a₀ + m.val * h) (a₀ + (m.val + 1 : ℕ) * h)

theorem partCoordCell_def (a₀ b₀ : ℝ) (m₀ : ℕ) (m : Fin m₀) :
    partCoordCell a₀ b₀ m₀ m =
      let h := (b₀ - a₀) / m₀
      if m.val + 1 = m₀ then Set.Icc (a₀ + m.val * h) (a₀ + (m.val + 1 : ℕ) * h)
      else Set.Ico (a₀ + m.val * h) (a₀ + (m.val + 1 : ℕ) * h) := by rfl

private lemma coordGrid_last (a₀ b₀ : ℝ) {m₀ : ℕ} (hm : 1 ≤ m₀) :
    a₀ + (m₀ : ℝ) * ((b₀ - a₀) / m₀) = b₀ := by
  have hm0 : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel₀ _ hm0, add_sub_cancel]

private lemma coordGrid_mono {a₀ b₀ : ℝ} {m₀ : ℕ} (hab : a₀ ≤ b₀) :
    Monotone (fun j : ℕ ↦ a₀ + (j : ℝ) * ((b₀ - a₀) / m₀)) := fun _ _ hij ↦
  add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
    (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg m₀))) _

/-- Every open uniform coordinate cell is contained in `partCoordCell a₀ b₀ m₀ m`. -/
theorem open_subset_partCoordCell (a₀ b₀ : ℝ) (m₀ : ℕ) (m : Fin m₀) :
    Set.Ioo (a₀ + m.val * ((b₀ - a₀) / m₀)) (a₀ + (m.val + 1 : ℕ) * ((b₀ - a₀) / m₀)) ⊆
      partCoordCell a₀ b₀ m₀ m := by
  dsimp only [partCoordCell]; split_ifs <;> [exact Ioo_subset_Icc_self; exact Ioo_subset_Ico_self]

/-- Every partitioned uniform coordinate cell is contained in the closed cell `Icc`. -/
theorem partCoordCell_subset_closed (a₀ b₀ : ℝ) (m₀ : ℕ) (m : Fin m₀) :
    partCoordCell a₀ b₀ m₀ m ⊆
      Set.Icc (a₀ + m.val * ((b₀ - a₀) / m₀)) (a₀ + (m.val + 1 : ℕ) * ((b₀ - a₀) / m₀)) := by
  dsimp only [partCoordCell]; split_ifs <;> [exact Subset.rfl; exact Ico_subset_Icc_self]

/-- Measurability of `partCoordCell a₀ b₀ m₀ m`. -/
theorem measurableSet_partCoordCell (a₀ b₀ : ℝ) (m₀ : ℕ) (m : Fin m₀) :
    MeasurableSet (partCoordCell a₀ b₀ m₀ m) := by
  dsimp only [partCoordCell]; split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]

/-- Restriction of Lebesgue measure to `partCoordCell` coincides with restriction to `Icc`. -/
theorem restrict_partCoordCell_eq_Icc (a₀ b₀ : ℝ) (m₀ : ℕ) (m : Fin m₀) :
    volume.restrict (partCoordCell a₀ b₀ m₀ m) = volume.restrict
      (Set.Icc (a₀ + m.val * ((b₀ - a₀) / m₀)) (a₀ + (m.val + 1 : ℕ) * ((b₀ - a₀) / m₀))) := by
  dsimp only [partCoordCell]; split_ifs <;> [rfl; exact Measure.restrict_congr_set Ico_ae_eq_Icc]

/-- Pairwise disjointness of `partCoordCell a₀ b₀ m₀` when `a₀ ≤ b₀`. -/
theorem pairwise_disjoint_partCoordCell {a₀ b₀ : ℝ} {m₀ : ℕ} (hab : a₀ ≤ b₀) :
    Pairwise fun i j : Fin m₀ ↦ Disjoint (partCoordCell a₀ b₀ m₀ i) (partCoordCell a₀ b₀ m₀ j) := by
  have aux : ∀ {i j : Fin m₀}, i < j →
      Disjoint (partCoordCell a₀ b₀ m₀ i) (partCoordCell a₀ b₀ m₀ j) := fun {i j} hlt ↦ by
    rw [Set.disjoint_left]; intro t hti htj
    have hi_ne : i.val + 1 ≠ m₀ := by have := j.isLt; omega
    dsimp only [partCoordCell] at hti
    split_ifs at hti with hlast
    · exact hi_ne hlast
    · exact not_lt_of_ge ((coordGrid_mono hab (Nat.succ_le_of_lt hlt)).trans
        (partCoordCell_subset_closed a₀ b₀ m₀ j htj).1) hti.2
  exact fun i j hij ↦ (lt_or_gt_of_ne hij).elim aux fun hgt ↦ (aux hgt).symm

/-- For `a₀ ≤ b₀` and `1 ≤ m₀`, the partitioned cells `partCoordCell a₀ b₀ m₀ m` cover
`[a₀, b₀]`. -/
theorem iUnion_partCoordCell_eq_Icc {a₀ b₀ : ℝ} {m₀ : ℕ} (hab : a₀ ≤ b₀) (hm : 1 ≤ m₀) :
    (⋃ m : Fin m₀, partCoordCell a₀ b₀ m₀ m) = Set.Icc a₀ b₀ := by
  let h := (b₀ - a₀) / m₀
  ext t; constructor
  · rintro ⟨_, ⟨m, rfl⟩, htm⟩
    have hc := partCoordCell_subset_closed a₀ b₀ m₀ m htm
    refine ⟨by simpa using (coordGrid_mono (m₀ := m₀) hab (Nat.zero_le m.val)).trans hc.1, ?_⟩
    rw [← coordGrid_last a₀ b₀ hm]; exact hc.2.trans (coordGrid_mono hab (Nat.succ_le_of_lt m.isLt))
  · intro ht; rw [Set.mem_iUnion]
    by_cases hstep : h = 0
    · refine ⟨⟨m₀ - 1, by omega⟩, ?_⟩
      have hab_eq : a₀ = b₀ := by
        have hm0 : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        linarith [(div_eq_zero_iff.mp hstep).resolve_right hm0]
      subst hab_eq; dsimp only [partCoordCell]
      split_ifs with hlast <;> [simp [le_antisymm ht.2 ht.1]; omega]
    · have hpos : 0 < h :=
        lt_of_le_of_ne (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg m₀)) (Ne.symm hstep)
      by_cases htb : t = b₀
      · refine ⟨⟨m₀ - 1, by omega⟩, ?_⟩; dsimp only [partCoordCell]
        split_ifs with hlast
        · rw [show m₀ - 1 + 1 = m₀ by omega, coordGrid_last a₀ b₀ hm, htb]
          have hle := coordGrid_mono (m₀ := m₀) hab (by omega : m₀ - 1 ≤ m₀)
          dsimp only at hle; rw [coordGrid_last a₀ b₀ hm] at hle; exact ⟨hle, le_rfl⟩
        · omega
      · have hlt_b : t < b₀ := lt_of_le_of_ne ht.2 htb
        let k : ℕ := ⌊(t - a₀) / h⌋₊
        have hk_lt : k < m₀ := (Nat.floor_lt (div_nonneg (sub_nonneg.mpr ht.1) hpos.le)).mpr
          ((div_lt_iff₀ hpos).mpr (by linarith [coordGrid_last a₀ b₀ hm]))
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        have hlo : a₀ + (k : ℝ) * h ≤ t := by
          linarith [(le_div_iff₀ hpos).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hpos.le))]
        have hhi : t < a₀ + ((k + 1 : ℕ) : ℝ) * h := by
          have := (div_lt_iff₀ hpos).mp (Nat.lt_floor_add_one ((t - a₀) / h))
          push_cast; linarith
        dsimp only [partCoordCell]; split_ifs <;> [exact ⟨hlo, hhi.le⟩; exact ⟨hlo, hhi⟩]

private lemma iUnion_closedCoordCell_eq_Icc {a₀ b₀ : ℝ} {m₀ : ℕ} (hab : a₀ ≤ b₀) (hm : 1 ≤ m₀) :
    (⋃ m : Fin m₀,
      Set.Icc (a₀ + m.val * ((b₀ - a₀) / m₀)) (a₀ + (m.val + 1 : ℕ) * ((b₀ - a₀) / m₀))) =
      Set.Icc a₀ b₀ := by
  refine Subset.antisymm (fun t ⟨_, ⟨m, rfl⟩, hc⟩ ↦ ?_) ?_
  · refine ⟨by simpa using (coordGrid_mono (m₀ := m₀) hab (Nat.zero_le m.val)).trans hc.1, ?_⟩
    rw [← coordGrid_last a₀ b₀ hm]; exact hc.2.trans (coordGrid_mono hab (Nat.succ_le_of_lt m.isLt))
  · rw [← iUnion_partCoordCell_eq_Icc hab hm]
    exact Set.iUnion_mono (partCoordCell_subset_closed a₀ b₀ m₀)

end UniformCoordGrid

section SpacetimeMeshes

variable {d : ℕ}

/-- Uniform temporal step size `Δt = T / N_T` on `[0, T]`. -/
def timeStep (T : ℝ) (N_T : ℕ) : ℝ := T / N_T
theorem timeStep_def (T : ℝ) (N_T : ℕ) : timeStep T N_T = T / N_T := by rfl
@[simp, grind =] theorem timeStep_apply (T : ℝ) (N_T : ℕ) : timeStep T N_T = T / N_T := by rfl

/-- Strict positivity of `timeStep T N_T` when `0 < T` and `1 ≤ N_T`. -/
theorem timeStep_pos {T : ℝ} {N_T : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) : 0 < timeStep T N_T :=
  div_pos hT (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hNT))

/-- Uniform temporal grid point `t_m = m * Δt`. -/
def timeGridPoint (T : ℝ) (N_T m : ℕ) : ℝ := m * timeStep T N_T
theorem timeGridPoint_def (T : ℝ) (N_T m : ℕ) : timeGridPoint T N_T m = m * timeStep T N_T := by rfl
@[simp, grind =] theorem timeGridPoint_zero (T : ℝ) (N_T : ℕ) : timeGridPoint T N_T 0 = 0 := by
  simp [timeGridPoint]

/-- For `1 ≤ N_T`, the final temporal grid point `t_{N_T}` equals `T`. -/
theorem timeGridPoint_last {T : ℝ} {N_T : ℕ} (hNT : 1 ≤ N_T) : timeGridPoint T N_T N_T = T := by
  have h0 : (N_T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [timeGridPoint, timeStep, mul_div_cancel₀ _ h0]

/-- Closed `m`-th temporal mesh interval `I_m = [t_m, t_{m+1}]`. -/
def timeCell (T : ℝ) (N_T : ℕ) (m : Fin N_T) : Set ℝ :=
  Set.Icc (timeGridPoint T N_T m.val) (timeGridPoint T N_T (m.val + 1))
theorem timeCell_def (T : ℝ) (N_T : ℕ) (m : Fin N_T) :
    timeCell T N_T m = Set.Icc (timeGridPoint T N_T m.val) (timeGridPoint T N_T (m.val + 1)) := by
  rfl
@[simp, grind =] theorem mem_timeCell_iff {T : ℝ} {N_T : ℕ} {m : Fin N_T} {t : ℝ} :
    t ∈ timeCell T N_T m ↔
      timeGridPoint T N_T m.val ≤ t ∧ t ≤ timeGridPoint T N_T (m.val + 1) := by rfl

/-- Open `m`-th temporal mesh interval `(t_m, t_{m+1})`. -/
def openTimeCell (T : ℝ) (N_T : ℕ) (m : Fin N_T) : Set ℝ :=
  Set.Ioo (timeGridPoint T N_T m.val) (timeGridPoint T N_T (m.val + 1))
theorem openTimeCell_def (T : ℝ) (N_T : ℕ) (m : Fin N_T) :
    openTimeCell T N_T m =
      Set.Ioo (timeGridPoint T N_T m.val) (timeGridPoint T N_T (m.val + 1)) := by rfl
@[simp, grind =] theorem mem_openTimeCell_iff {T : ℝ} {N_T : ℕ} {m : Fin N_T} {t : ℝ} :
    t ∈ openTimeCell T N_T m ↔
      timeGridPoint T N_T m.val < t ∧ t < timeGridPoint T N_T (m.val + 1) := by rfl

/-- For `0 ≤ T` and `1 ≤ N_T`, the closed temporal cells `timeCell T N_T m` cover `[0, T]`. -/
theorem iUnion_timeCell_eq_Icc {T : ℝ} {N_T : ℕ} (hT : 0 ≤ T) (hNT : 1 ≤ N_T) :
    (⋃ m : Fin N_T, timeCell T N_T m) = Set.Icc 0 T := by
  simpa [timeCell, timeGridPoint, timeStep] using iUnion_closedCoordCell_eq_Icc hT hNT

/-- Almost every `t ∈ [0, T]` belongs to an open temporal mesh cell `openTimeCell T N_T m`. -/
theorem ae_mem_openTimeCell {T : ℝ} {N_T : ℕ} (hT : 0 ≤ T) (hNT : 1 ≤ N_T) :
    ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → ∃ m : Fin N_T, t ∈ openTimeCell T N_T m := by
  let Ut : Set ℝ := ⋃ m : Fin N_T, openTimeCell T N_T m
  suffices h0 : volume (Set.Icc 0 T \ Ut) = 0 by
    rw [ae_iff]; refine measure_mono_null (fun t ht ↦ ?_) h0
    simp only [Set.mem_ofPred_eq, not_imp, not_exists] at ht
    exact ⟨ht.1, fun ⟨_, ⟨m, rfl⟩, hm⟩ ↦ ht.2 m hm⟩
  have hcov : Set.Icc 0 T \ Ut ⊆ ⋃ m : Fin N_T, (timeCell T N_T m \ openTimeCell T N_T m) := by
    intro t ⟨ht, htU⟩
    rw [← iUnion_timeCell_eq_Icc hT hNT, Set.mem_iUnion] at ht
    obtain ⟨m, hm⟩ := ht
    exact Set.mem_iUnion.mpr ⟨m, hm, fun h ↦ htU (Set.mem_iUnion.mpr ⟨m, h⟩)⟩
  exact measure_mono_null hcov (measure_iUnion_null fun m : Fin N_T ↦
    (ae_eq_set.mp (Ioo_ae_eq_Icc (a := timeGridPoint T N_T m.val)
      (b := timeGridPoint T N_T (m.val + 1)))).2)

/-- Total number of spatial sub-boxes `N_S = ∏ r, M r` in an axis-aligned `M`-subdivision. -/
def numSpaceCells (M : Fin d → ℕ) : ℕ := ∏ r : Fin d, M r
theorem numSpaceCells_def (M : Fin d → ℕ) : numSpaceCells M = ∏ r : Fin d, M r := by rfl
/-- The spatial cell index type `(r : Fin d) → Fin (M r)` has cardinality `numSpaceCells M`. -/
theorem card_spaceCellIdx (M : Fin d → ℕ) :
    Fintype.card ((r : Fin d) → Fin (M r)) = numSpaceCells M := by simp [numSpaceCells]

/-- Uniform spatial step size `Δx_r = (b_r - a_r) / M_r` along coordinate `r`. -/
def spaceStep (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : Fin d) : ℝ := (b r - a r) / M r
theorem spaceStep_def (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : Fin d) :
    spaceStep a b M r = (b r - a r) / M r := by rfl
@[simp, grind =] theorem spaceStep_apply (a b : Fin d → ℝ) (M : Fin d → ℕ) (r : Fin d) :
    spaceStep a b M r = (b r - a r) / M r := by rfl

/-- Strict positivity of `spaceStep a b M r` when `a r < b r` and `1 ≤ M r`. -/
theorem spaceStep_pos {a b : Fin d → ℝ} {M : Fin d → ℕ} (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (r : Fin d) : 0 < spaceStep a b M r :=
  div_pos (sub_pos.mpr (hab r)) (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hM r)))

/-- Lower corner coordinate vector of spatial sub-box `n : (r : Fin d) → Fin (M r)`. -/
def spaceCellLower (a b : Fin d → ℝ) (M : Fin d → ℕ) (n : (r : Fin d) → Fin (M r)) : Fin d → ℝ :=
  fun r ↦ a r + (n r).val * spaceStep a b M r
theorem spaceCellLower_def (a b : Fin d → ℝ) (M : Fin d → ℕ) (n : (r : Fin d) → Fin (M r)) :
    spaceCellLower a b M n = fun r ↦ a r + (n r).val * spaceStep a b M r := by rfl
@[simp, grind =] theorem spaceCellLower_apply (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (n : (r : Fin d) → Fin (M r)) (r : Fin d) :
    spaceCellLower a b M n r = a r + (n r).val * spaceStep a b M r := by rfl

/-- Upper corner coordinate vector of spatial sub-box `n : (r : Fin d) → Fin (M r)`. -/
def spaceCellUpper (a b : Fin d → ℝ) (M : Fin d → ℕ) (n : (r : Fin d) → Fin (M r)) : Fin d → ℝ :=
  fun r ↦ a r + ((n r).val + 1 : ℕ) * spaceStep a b M r
theorem spaceCellUpper_def (a b : Fin d → ℝ) (M : Fin d → ℕ) (n : (r : Fin d) → Fin (M r)) :
    spaceCellUpper a b M n = fun r ↦ a r + ((n r).val + 1 : ℕ) * spaceStep a b M r := by rfl
@[simp, grind =] theorem spaceCellUpper_apply (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (n : (r : Fin d) → Fin (M r)) (r : Fin d) :
    spaceCellUpper a b M n r = a r + ((n r).val + 1 : ℕ) * spaceStep a b M r := by rfl

/-- Each spatial cell has side length `spaceStep a b M r` along coordinate `r`. -/
theorem spaceCellUpper_sub_spaceCellLower (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (n : (r : Fin d) → Fin (M r)) (r : Fin d) :
    spaceCellUpper a b M n r - spaceCellLower a b M n r = spaceStep a b M r := by
  simp only [spaceCellUpper_apply, spaceCellLower_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Closed spatial mesh cell `S_n = boxDomain (spaceCellLower a b M n) (spaceCellUpper a b M n)`. -/
def spaceCell (a b : Fin d → ℝ) (M : Fin d → ℕ) (n : (r : Fin d) → Fin (M r)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  boxDomain (spaceCellLower a b M n) (spaceCellUpper a b M n)
theorem spaceCell_def (a b : Fin d → ℝ) (M : Fin d → ℕ) (n : (r : Fin d) → Fin (M r)) :
    spaceCell a b M n = boxDomain (spaceCellLower a b M n) (spaceCellUpper a b M n) := by rfl
@[simp, grind =] theorem mem_spaceCell_iff {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {n : (r : Fin d) → Fin (M r)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ spaceCell a b M n ↔
      ∀ r, x r ∈ Set.Icc (spaceCellLower a b M n r) (spaceCellUpper a b M n r) := by
  rw [spaceCell_def, mem_boxDomain_iff]

/-- Open spatial mesh cell `openBoxDomain (spaceCellLower a b M n) (spaceCellUpper a b M n)`. -/
def openSpaceCell (a b : Fin d → ℝ) (M : Fin d → ℕ) (n : (r : Fin d) → Fin (M r)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  openBoxDomain (spaceCellLower a b M n) (spaceCellUpper a b M n)
theorem openSpaceCell_def (a b : Fin d → ℝ) (M : Fin d → ℕ) (n : (r : Fin d) → Fin (M r)) :
    openSpaceCell a b M n = openBoxDomain (spaceCellLower a b M n) (spaceCellUpper a b M n) := by
  rfl
@[simp, grind =] theorem mem_openSpaceCell_iff {a b : Fin d → ℝ} {M : Fin d → ℕ}
    {n : (r : Fin d) → Fin (M r)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openSpaceCell a b M n ↔
      ∀ r, x r ∈ Set.Ioo (spaceCellLower a b M n r) (spaceCellUpper a b M n r) := by
  rw [openSpaceCell_def, mem_openBoxDomain_iff]

/-- Disjoint partitioned spatial mesh cell covering `boxDomain a b`. -/
def partSpaceCell (a b : Fin d → ℝ) (M : Fin d → ℕ) (n : (r : Fin d) → Fin (M r)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ r, x r ∈ partCoordCell (a r) (b r) (M r) (n r)}
theorem partSpaceCell_def (a b : Fin d → ℝ) (M : Fin d → ℕ) (n : (r : Fin d) → Fin (M r)) :
    partSpaceCell a b M n = {x | ∀ r, x r ∈ partCoordCell (a r) (b r) (M r) (n r)} := by rfl

/-- Every open spatial cell is contained in the corresponding partitioned cell `partSpaceCell`. -/
theorem openSpaceCell_subset_partSpaceCell (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (n : (r : Fin d) → Fin (M r)) : openSpaceCell a b M n ⊆ partSpaceCell a b M n :=
  fun _ hx r ↦ open_subset_partCoordCell (a r) (b r) (M r) (n r) (mem_openSpaceCell_iff.mp hx r)

/-- Every partitioned spatial cell `partSpaceCell` is contained in the closed cell `spaceCell`. -/
theorem partSpaceCell_subset_spaceCell (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (n : (r : Fin d) → Fin (M r)) : partSpaceCell a b M n ⊆ spaceCell a b M n :=
  fun _ hx ↦ mem_spaceCell_iff.mpr fun r ↦
    partCoordCell_subset_closed (a r) (b r) (M r) (n r) (hx r)

/-- Measurability of `partSpaceCell a b M n`. -/
theorem measurableSet_partSpaceCell (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (n : (r : Fin d) → Fin (M r)) : MeasurableSet (partSpaceCell a b M n) := by
  have hEq : partSpaceCell a b M n =
      ⋂ r : Fin d, (EuclideanSpace.proj r) ⁻¹' partCoordCell (a r) (b r) (M r) (n r) := by
    ext x; simp [partSpaceCell]
  rw [hEq]
  exact MeasurableSet.iInter fun r ↦ (measurableSet_partCoordCell (a r) (b r) (M r) (n r)).preimage
    (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable

/-- Restriction of Lebesgue measure to `partSpaceCell` coincides with restriction to `spaceCell`. -/
theorem restrict_partSpaceCell_eq_spaceCell (a b : Fin d → ℝ) (M : Fin d → ℕ)
    (n : (r : Fin d) → Fin (M r)) :
    volume.restrict (partSpaceCell a b M n) = volume.restrict (spaceCell a b M n) := by
  refine le_antisymm (Measure.restrict_mono (partSpaceCell_subset_spaceCell a b M n) le_rfl) ?_
  rw [spaceCell_def, ← restrict_openBoxDomain_eq_restrict_boxDomain, ← openSpaceCell_def]
  exact Measure.restrict_mono (openSpaceCell_subset_partSpaceCell a b M n) le_rfl

/-- Pairwise disjointness of `partSpaceCell a b M` when `a ≤ b`. -/
theorem pairwise_disjoint_partSpaceCell {a b : Fin d → ℝ} {M : Fin d → ℕ} (hab : ∀ r, a r ≤ b r) :
    Pairwise fun n₁ n₂ : (r : Fin d) → Fin (M r) ↦
      Disjoint (partSpaceCell a b M n₁) (partSpaceCell a b M n₂) := by
  intro n₁ n₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
  exact Set.disjoint_left.mp (pairwise_disjoint_partCoordCell (hab r) hr) (hx₁ r) (hx₂ r)

/-- For `a ≤ b` and `∀ r, 1 ≤ M r`, the partitioned spatial cells cover `boxDomain a b`. -/
theorem iUnion_partSpaceCell_eq_boxDomain {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) :
    (⋃ n : (r : Fin d) → Fin (M r), partSpaceCell a b M n) = boxDomain a b := by
  ext x; simp only [Set.mem_iUnion, partSpaceCell_def, Set.mem_ofPred_eq, mem_boxDomain_iff]
  refine ⟨fun ⟨n, hn⟩ r ↦ ?_, fun hx ↦ ?_⟩
  · rw [← iUnion_partCoordCell_eq_Icc (hab r) (hM r), Set.mem_iUnion]; exact ⟨n r, hn r⟩
  · have hex : ∀ r : Fin d, ∃ mr : Fin (M r), x r ∈ partCoordCell (a r) (b r) (M r) mr := fun r ↦ by
      have hmr := hx r; rwa [← iUnion_partCoordCell_eq_Icc (hab r) (hM r), Set.mem_iUnion] at hmr
    choose n hn using hex; exact ⟨n, hn⟩

/-- For `a ≤ b` and `∀ r, 1 ≤ M r`, the closed spatial cells cover `boxDomain a b`. -/
theorem iUnion_spaceCell_eq_boxDomain {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) :
    (⋃ n : (r : Fin d) → Fin (M r), spaceCell a b M n) = boxDomain a b := by
  refine Subset.antisymm (fun x ⟨_, ⟨n, rfl⟩, hxn⟩ ↦ mem_boxDomain_iff.mpr fun r ↦ ?_) ?_
  · rw [← iUnion_closedCoordCell_eq_Icc (hab r) (hM r), Set.mem_iUnion]
    exact ⟨n r, mem_spaceCell_iff.mp hxn r⟩
  · rw [← iUnion_partSpaceCell_eq_boxDomain hab hM]
    exact Set.iUnion_mono (partSpaceCell_subset_spaceCell a b M)

/-- Almost every `x ∈ boxDomain a b` belongs to an open spatial cell `openSpaceCell a b M n`. -/
theorem ae_mem_openSpaceCell {a b : Fin d → ℝ} {M : Fin d → ℕ}
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) :
    ∀ᵐ x ∂volume, x ∈ boxDomain a b → ∃ n : (r : Fin d) → Fin (M r), x ∈ openSpaceCell a b M n := by
  let Ux : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n : (r : Fin d) → Fin (M r), openSpaceCell a b M n
  suffices h0 : volume (boxDomain a b \ Ux) = 0 by
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) h0
    simp only [Set.mem_ofPred_eq, not_imp, not_exists] at hx
    exact ⟨hx.1, fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ hx.2 n hn⟩
  have hcov : boxDomain a b \ Ux ⊆
      ⋃ n : (r : Fin d) → Fin (M r), (spaceCell a b M n \ openSpaceCell a b M n) := by
    intro x ⟨hx, hxU⟩
    rw [← iUnion_spaceCell_eq_boxDomain hab hM, Set.mem_iUnion] at hx
    obtain ⟨n, hn⟩ := hx
    exact Set.mem_iUnion.mpr ⟨n, hn, fun h ↦ hxU (Set.mem_iUnion.mpr ⟨n, h⟩)⟩
  refine measure_mono_null hcov (measure_iUnion_null fun n : (r : Fin d) → Fin (M r) ↦ ?_)
  let c₀ := spaceCellLower a b M n; let c₁ := spaceCellUpper a b M n
  have hm := (measurableSet_boxDomain c₀ c₁).diff (isOpen_openBoxDomain c₀ c₁).measurableSet
  have h1 : (volume.restrict (boxDomain c₀ c₁)) (boxDomain c₀ c₁ \ openBoxDomain c₀ c₁) = 0 := by
    rw [← restrict_openBoxDomain_eq_restrict_boxDomain c₀ c₁, Measure.restrict_apply hm]; simp
  rw [Measure.restrict_apply hm, Set.inter_eq_left.mpr sdiff_subset] at h1
  simpa [spaceCell_def, openSpaceCell_def, c₀, c₁] using h1

/-- Additivity of temporal integrals across `timeCell T N_T m` for `0 ≤ T` and `1 ≤ N_T`. -/
theorem setIntegral_Icc_eq_sum_timeCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {N_T : ℕ} (hT : 0 ≤ T) (hNT : 1 ≤ N_T) {g : ℝ → E}
    (hg : IntegrableOn g (Set.Icc 0 T)) :
    (∫ t in Set.Icc 0 T, g t) = ∑ m : Fin N_T, ∫ t in timeCell T N_T m, g t := by
  have hunion : Set.Icc 0 T = ⋃ m ∈ (Finset.univ : Finset (Fin N_T)), partCoordCell 0 T N_T m := by
    simpa using (iUnion_partCoordCell_eq_Icc hT hNT).symm
  rw [hunion, integral_biUnion_finset Finset.univ (fun m _ ↦ measurableSet_partCoordCell 0 T N_T m)
    (fun i _ j _ hij ↦ pairwise_disjoint_partCoordCell hT hij)
    (fun m _ ↦ hg.mono_set (by
      rw [← iUnion_partCoordCell_eq_Icc hT hNT]; exact Set.subset_iUnion _ m))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simpa [timeCell, timeGridPoint, timeStep] using
    congrArg (fun μ ↦ ∫ t, g t ∂μ) (restrict_partCoordCell_eq_Icc 0 T N_T m)

/-- Additivity of spatial integrals across `spaceCell a b M n` for `a ≤ b` and `∀ r, 1 ≤ M r`. -/
theorem setIntegral_boxDomain_eq_sum_spaceCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : Fin d → ℝ} {M : Fin d → ℕ} (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r)
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : IntegrableOn f (boxDomain a b)) :
    (∫ x in boxDomain a b, f x) =
      ∑ n : (r : Fin d) → Fin (M r), ∫ x in spaceCell a b M n, f x := by
  have hunion : boxDomain a b =
      ⋃ n ∈ (Finset.univ : Finset ((r : Fin d) → Fin (M r))), partSpaceCell a b M n := by
    simpa using (iUnion_partSpaceCell_eq_boxDomain hab hM).symm
  rw [hunion, integral_biUnion_finset Finset.univ (fun n _ ↦ measurableSet_partSpaceCell a b M n)
    (fun i _ j _ hij ↦ pairwise_disjoint_partSpaceCell hab hij)
    (fun n _ ↦ hf.mono_set (by
      rw [← iUnion_partSpaceCell_eq_boxDomain hab hM]; exact Set.subset_iUnion _ n))]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [restrict_partSpaceCell_eq_spaceCell]

end SpacetimeMeshes

section Concrete3DMeshes

/-- Uniform `16 × 16 × 16` spatial mesh subdivision sizes on `unitCube3D`. -/
def meshGrid16Cube3D : Fin 3 → ℕ := fun _ ↦ 16
theorem meshGrid16Cube3D_def : meshGrid16Cube3D = fun _ : Fin 3 ↦ 16 := by rfl
@[simp, grind =] theorem meshGrid16Cube3D_apply (r : Fin 3) : meshGrid16Cube3D r = 16 := by rfl
/-- `meshGrid16Cube3D` partitions `unitCube3D` into `16^3 = 4096` uniform cubic cells. -/
theorem numSpaceCells_meshGrid16Cube3D : numSpaceCells meshGrid16Cube3D = 4096 := by
  simp [numSpaceCells]
/-- The `4096` cells of `meshGrid16Cube3D` cover `unitCube3D = [0, 1]^3`. -/
theorem iUnion_spaceCell_meshGrid16Cube3D :
    (⋃ n : (r : Fin 3) → Fin (meshGrid16Cube3D r), spaceCell 0 1 meshGrid16Cube3D n) =
      unitCube3D := by
  rw [unitCube3D_def]; exact iUnion_spaceCell_eq_boxDomain (fun _ ↦ zero_le_one) (fun _ ↦ by simp)

/-- Uniform `32 × 32 × 32` spatial mesh subdivision sizes on `unitCube3D`. -/
def meshGrid32Cube3D : Fin 3 → ℕ := fun _ ↦ 32
theorem meshGrid32Cube3D_def : meshGrid32Cube3D = fun _ : Fin 3 ↦ 32 := by rfl
@[simp, grind =] theorem meshGrid32Cube3D_apply (r : Fin 3) : meshGrid32Cube3D r = 32 := by rfl
/-- `meshGrid32Cube3D` partitions `unitCube3D` into `32^3 = 32768` uniform cubic cells. -/
theorem numSpaceCells_meshGrid32Cube3D : numSpaceCells meshGrid32Cube3D = 32768 := by
  simp [numSpaceCells]
/-- The `32768` cells of `meshGrid32Cube3D` cover `unitCube3D = [0, 1]^3`. -/
theorem iUnion_spaceCell_meshGrid32Cube3D :
    (⋃ n : (r : Fin 3) → Fin (meshGrid32Cube3D r), spaceCell 0 1 meshGrid32Cube3D n) =
      unitCube3D := by
  rw [unitCube3D_def]; exact iUnion_spaceCell_eq_boxDomain (fun _ ↦ zero_le_one) (fun _ ↦ by simp)

end Concrete3DMeshes

/-! ### 2. Tensor-Product Polynomials and Finite Element Spaces $V_h^k, W_h^{k-1}, M_h^{k-1}$ -/

section PolynomialSpaces

variable {d : ℕ}

/-- Tensor-product spacetime polynomial submodule
`Q^{k_t}(\mathbb{R}) \otimes Q^{k_x}(\mathbb{R}^d)` spanned by
`(t, x) ↦ t ^ α₀ * FiniteElement.monomialFun α x` with `α₀ ≤ k_t` and `∀ r, α r ≤ k_x r`. -/
def spacetimeCoordPolySubmodule (k_t : ℕ) (k_x : Fin d → ℕ) :
    Submodule ℝ (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :=
  Submodule.span ℝ {f | ∃ (α₀ : ℕ) (α : Fin d → ℕ), α₀ ≤ k_t ∧ (∀ r, α r ≤ k_x r) ∧
    f = fun t x ↦ t ^ α₀ * FiniteElement.monomialFun α x}

theorem spacetimeCoordPolySubmodule_def (k_t : ℕ) (k_x : Fin d → ℕ) :
    spacetimeCoordPolySubmodule k_t k_x = Submodule.span ℝ
      {f | ∃ (α₀ : ℕ) (α : Fin d → ℕ), α₀ ≤ k_t ∧ (∀ r, α r ≤ k_x r) ∧
        f = fun t x ↦ t ^ α₀ * FiniteElement.monomialFun α x} := by rfl

/-- Monomial generator `(t, x) ↦ t ^ α₀ * FiniteElement.monomialFun α x` belongs to
`spacetimeCoordPolySubmodule k_t k_x` when `α₀ ≤ k_t` and `∀ r, α r ≤ k_x r`. -/
theorem monomial_mem_spacetimeCoordPolySubmodule {k_t α₀ : ℕ} {k_x α : Fin d → ℕ}
    (h₀ : α₀ ≤ k_t) (hα : ∀ r, α r ≤ k_x r) :
    (fun t x ↦ t ^ α₀ * FiniteElement.monomialFun α x) ∈ spacetimeCoordPolySubmodule k_t k_x :=
  Submodule.subset_span ⟨α₀, α, h₀, hα, rfl⟩

/-- Monotonicity of `FiniteElement.coordPolySubmodule` in the coordinate-degree bound. -/
theorem coordPolySubmodule_mono {p₁ p₂ : Fin d → ℕ} (hp : ∀ r, p₁ r ≤ p₂ r) :
    FiniteElement.coordPolySubmodule p₁ ≤ FiniteElement.coordPolySubmodule p₂ := by
  rw [FiniteElement.coordPolySubmodule_def]
  exact Submodule.span_le.mpr fun _ ⟨α, hα, h⟩ ↦
    h ▸ FiniteElement.monomialFun_mem_coordPolySubmodule fun r ↦ (hα r).trans (hp r)

/-- Monotonicity of `spacetimeCoordPolySubmodule` in the temporal and spatial degree bounds. -/
theorem spacetimeCoordPolySubmodule_mono {kt₁ kt₂ : ℕ} {kx₁ kx₂ : Fin d → ℕ}
    (ht : kt₁ ≤ kt₂) (hx : ∀ r, kx₁ r ≤ kx₂ r) :
    spacetimeCoordPolySubmodule kt₁ kx₁ ≤ spacetimeCoordPolySubmodule kt₂ kx₂ := by
  rw [spacetimeCoordPolySubmodule_def]
  exact Submodule.span_le.mpr fun _ ⟨α₀, α, h₀, hα, h⟩ ↦
    h ▸ monomial_mem_spacetimeCoordPolySubmodule (h₀.trans ht) (fun r ↦ (hα r).trans (hx r))

/-- Every `p ∈ spacetimeCoordPolySubmodule k_t k_x` is jointly smooth (`C^\infty`). -/
theorem contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule {k_t : ℕ} {k_x : Fin d → ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ spacetimeCoordPolySubmodule k_t k_x) :
    ContDiff ℝ ∞ (Function.uncurry p) := by
  rw [spacetimeCoordPolySubmodule_def] at hp
  refine Submodule.span_induction ?_ contDiff_const
    (fun _ _ _ _ hf hg ↦ hf.add hg) (fun c _ _ hf ↦ hf.const_smul c) hp
  rintro _ ⟨α₀, α, _, _, rfl⟩
  have hmono : ContDiff ℝ ∞ (FiniteElement.monomialFun α) := by
    have hEq : FiniteElement.monomialFun α = fun x ↦ ∏ r : Fin d, (EuclideanSpace.proj r x) ^ α r :=
      funext (FiniteElement.monomialFun_def α)
    exact hEq ▸ contDiff_prod fun r _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.pow (α r)
  exact (contDiff_fst.pow α₀).mul (hmono.comp contDiff_snd)

/-- Tensor product of univariate polynomials `x ↦ ∏ r, (P r).eval (x r)` belongs to
`FiniteElement.coordPolySubmodule k_x` when `∀ r, (P r).natDegree ≤ k_x r`. -/
theorem prod_eval_mem_coordPolySubmodule {k_x : Fin d → ℕ} {P : Fin d → ℝ[X]}
    (hP : ∀ r, (P r).natDegree ≤ k_x r) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ r : Fin d, (P r).eval (x r)) ∈
      FiniteElement.coordPolySubmodule k_x := by
  have hev : ∀ (r : Fin d) (s : ℝ), (P r).eval s =
      ∑ j : Fin (k_x r + 1), (P r).coeff j.val * s ^ j.val := fun r s ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hP r)) s, ← Fin.sum_univ_eq_sum_range]
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ r : Fin d, (P r).eval (x r)) =
      ∑ idx : (r : Fin d) → Fin (k_x r + 1), (∏ r : Fin d, (P r).coeff (idx r).val) •
        FiniteElement.monomialFun (fun r ↦ (idx r).val) := by
    ext x; simp_rw [hev _ (x _), Fintype.prod_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib, FiniteElement.monomialFun_def]
  rw [hfun]
  exact Submodule.sum_mem _ fun idx _ ↦ Submodule.smul_mem _ _
    (FiniteElement.monomialFun_mem_coordPolySubmodule fun r ↦ Nat.le_of_lt_succ (idx r).isLt)

/-- Product `(t, x) ↦ P.eval t * q x` belongs to `spacetimeCoordPolySubmodule k_t k_x` when
`P.natDegree ≤ k_t` and `q ∈ FiniteElement.coordPolySubmodule k_x`. -/
theorem mul_eval_mem_spacetimeCoordPolySubmodule {k_t : ℕ} {k_x : Fin d → ℕ} {P : ℝ[X]}
    (hP : P.natDegree ≤ k_t) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ FiniteElement.coordPolySubmodule k_x) :
    (fun t x ↦ P.eval t * q x) ∈ spacetimeCoordPolySubmodule k_t k_x := by
  have hev : ∀ t : ℝ, P.eval t = ∑ i : Fin (k_t + 1), P.coeff i.val * t ^ i.val := fun t ↦ by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP) t, ← Fin.sum_univ_eq_sum_range]
  rw [FiniteElement.coordPolySubmodule_def] at hq
  refine Submodule.span_induction ?_
    (by convert Submodule.zero_mem (spacetimeCoordPolySubmodule k_t k_x); simp)
    (fun f₁ f₂ _ _ h₁ h₂ ↦ by convert Submodule.add_mem _ h₁ h₂ using 1; ext t x; simp [mul_add])
    (fun c f _ hf ↦ by
      convert Submodule.smul_mem _ c hf using 1; ext t x; simp [mul_left_comm]) hq
  rintro _ ⟨α, hα, rfl⟩
  have hsum : (fun t x ↦ P.eval t * FiniteElement.monomialFun α x) =
      ∑ i : Fin (k_t + 1), P.coeff i.val • (fun t x ↦ t ^ i.val * FiniteElement.monomialFun α x) :=
    by ext t x; simp [hev t, Finset.sum_mul, mul_assoc]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (monomial_mem_spacetimeCoordPolySubmodule (Nat.le_of_lt_succ i.isLt) hα)

/-- Pointwise multiplication maps `coordPolySubmodule p₁ × coordPolySubmodule p₂` into
`coordPolySubmodule (p₁ + p₂)`. -/
theorem mul_mem_coordPolySubmodule {p₁ p₂ : Fin d → ℕ} {q₁ q₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq₁ : q₁ ∈ FiniteElement.coordPolySubmodule p₁)
    (hq₂ : q₂ ∈ FiniteElement.coordPolySubmodule p₂) :
    (fun x ↦ q₁ x * q₂ x) ∈ FiniteElement.coordPolySubmodule (p₁ + p₂) := by
  rw [FiniteElement.coordPolySubmodule_def] at hq₁
  refine Submodule.span_induction ?_
    (by convert Submodule.zero_mem (FiniteElement.coordPolySubmodule (p₁ + p₂)); simp)
    (fun f₁ f₂ _ _ h₁ h₂ ↦ by convert Submodule.add_mem _ h₁ h₂ using 1; ext x; simp [add_mul])
    (fun c f _ hf ↦ by convert Submodule.smul_mem _ c hf using 1; ext x; simp [mul_assoc]) hq₁
  rintro _ ⟨α, hα, rfl⟩; rw [FiniteElement.coordPolySubmodule_def] at hq₂
  refine Submodule.span_induction ?_
    (by convert Submodule.zero_mem (FiniteElement.coordPolySubmodule (p₁ + p₂)); simp)
    (fun g₁ g₂ _ _ h₁ h₂ ↦ by convert Submodule.add_mem _ h₁ h₂ using 1; ext x; simp [mul_add])
    (fun c g _ hg ↦ by convert Submodule.smul_mem _ c hg using 1; ext x; simp [mul_left_comm]) hq₂
  rintro _ ⟨β, hβ, rfl⟩
  have hprod : (fun x ↦ FiniteElement.monomialFun α x * FiniteElement.monomialFun β x) =
      FiniteElement.monomialFun (α + β) := by
    ext x; simp [FiniteElement.monomialFun_def, ← Finset.prod_mul_distrib, pow_add]
  exact hprod ▸ FiniteElement.monomialFun_mem_coordPolySubmodule fun r ↦ add_le_add (hα r) (hβ r)

/-- Pointwise multiplication maps `spacetimeCoordPolySubmodule kt₁ kx₁ ×
spacetimeCoordPolySubmodule kt₂ kx₂` into `spacetimeCoordPolySubmodule (kt₁ + kt₂) (kx₁ + kx₂)`. -/
theorem mul_mem_spacetimeCoordPolySubmodule {kt₁ kt₂ : ℕ} {kx₁ kx₂ : Fin d → ℕ}
    {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁ : f₁ ∈ spacetimeCoordPolySubmodule kt₁ kx₁)
    (hf₂ : f₂ ∈ spacetimeCoordPolySubmodule kt₂ kx₂) :
    (fun t x ↦ f₁ t x * f₂ t x) ∈ spacetimeCoordPolySubmodule (kt₁ + kt₂) (kx₁ + kx₂) := by
  rw [spacetimeCoordPolySubmodule_def] at hf₁
  refine Submodule.span_induction ?_
    (by convert Submodule.zero_mem (spacetimeCoordPolySubmodule (kt₁ + kt₂) (kx₁ + kx₂)); simp)
    (fun g₁ g₂ _ _ h₁ h₂ ↦ by convert Submodule.add_mem _ h₁ h₂ using 1; ext t x; simp [add_mul])
    (fun c g _ hg ↦ by convert Submodule.smul_mem _ c hg using 1; ext t x; simp [mul_assoc]) hf₁
  rintro _ ⟨α₀, α, h₀, hα, rfl⟩; rw [spacetimeCoordPolySubmodule_def] at hf₂
  refine Submodule.span_induction ?_
    (by convert Submodule.zero_mem (spacetimeCoordPolySubmodule (kt₁ + kt₂) (kx₁ + kx₂)); simp)
    (fun g₁ g₂ _ _ h₁ h₂ ↦ by convert Submodule.add_mem _ h₁ h₂ using 1; ext t x; simp [mul_add])
    (fun c g _ hg ↦ by
      convert Submodule.smul_mem _ c hg using 1; ext t x; simp [mul_left_comm]) hf₂
  rintro _ ⟨β₀, β, hb₀, hβ, rfl⟩
  have hprod : (fun t x ↦ (t ^ α₀ * FiniteElement.monomialFun α x) *
      (t ^ β₀ * FiniteElement.monomialFun β x)) =
      fun t x ↦ t ^ (α₀ + β₀) * FiniteElement.monomialFun (α + β) x := by
    ext t x
    have hm : FiniteElement.monomialFun α x * FiniteElement.monomialFun β x =
        FiniteElement.monomialFun (α + β) x := by
      simp [FiniteElement.monomialFun_def, ← Finset.prod_mul_distrib, pow_add]
    calc (t ^ α₀ * FiniteElement.monomialFun α x) * (t ^ β₀ * FiniteElement.monomialFun β x)
        = (t ^ α₀ * t ^ β₀) * (FiniteElement.monomialFun α x * FiniteElement.monomialFun β x) := by
          ring
      _ = t ^ (α₀ + β₀) * FiniteElement.monomialFun (α + β) x := by rw [← pow_add, hm]
  exact hprod ▸ monomial_mem_spacetimeCoordPolySubmodule (add_le_add h₀ hb₀)
    fun r ↦ add_le_add (hα r) (hβ r)

/-- Evaluating `p ∈ spacetimeCoordPolySubmodule k_t k_x` at a fixed time `t₀` yields a spatial
polynomial in `FiniteElement.coordPolySubmodule k_x`. -/
theorem slice_mem_coordPolySubmodule {k_t : ℕ} {k_x : Fin d → ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ spacetimeCoordPolySubmodule k_t k_x)
    (t₀ : ℝ) : (fun x ↦ p t₀ x) ∈ FiniteElement.coordPolySubmodule k_x := by
  rw [spacetimeCoordPolySubmodule_def] at hp
  refine Submodule.span_induction (fun _ ⟨α₀, α, _, hα, h⟩ ↦ h ▸
    Submodule.smul_mem _ (t₀ ^ α₀) (FiniteElement.monomialFun_mem_coordPolySubmodule hα))
    (Submodule.zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂)
    (fun c _ _ hf ↦ Submodule.smul_mem _ c hf) hp

/-- Temporal differentiation lowers the temporal coordinate degree by `1`, mapping
`spacetimeCoordPolySubmodule k_t k_x` into `spacetimeCoordPolySubmodule (k_t - 1) k_x`. -/
theorem deriv_time_mem_spacetimeCoordPolySubmodule {k_t : ℕ} {k_x : Fin d → ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ spacetimeCoordPolySubmodule k_t k_x) :
    (fun t x ↦ deriv (fun s ↦ p s x) t) ∈ spacetimeCoordPolySubmodule (k_t - 1) k_x := by
  rw [spacetimeCoordPolySubmodule_def] at hp
  refine Submodule.span_induction ?_
    (by convert Submodule.zero_mem (spacetimeCoordPolySubmodule (k_t - 1) k_x); simp)
    (fun f₁ f₂ hf₁ hf₂ h₁ h₂ ↦ ?_) (fun c f _ hf ↦ ?_) hp
  · rintro _ ⟨α₀, α, h₀, hα, rfl⟩
    have hd : (fun t x ↦ deriv (fun s : ℝ ↦ s ^ α₀ * FiniteElement.monomialFun α x) t) =
        (α₀ : ℝ) • fun t x ↦ t ^ (α₀ - 1) * FiniteElement.monomialFun α x := by
      ext t x; rw [((hasDerivAt_pow α₀ t).mul_const (FiniteElement.monomialFun α x)).deriv]
      simp [mul_assoc]
    exact hd ▸ Submodule.smul_mem _ _ (monomial_mem_spacetimeCoordPolySubmodule (by omega) hα)
  · have hadd : (fun t x ↦ deriv (fun s ↦ (f₁ + f₂) s x) t) =
        (fun t x ↦ deriv (fun s ↦ f₁ s x) t) + (fun t x ↦ deriv (fun s ↦ f₂ s x) t) := by
      ext t x; exact deriv_add
        (((contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule hf₁).comp
          (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t)
        (((contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule hf₂).comp
          (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t)
    exact hadd ▸ Submodule.add_mem _ h₁ h₂
  · have hsmul : (fun t x ↦ deriv (fun s ↦ (c • f) s x) t) =
        c • (fun t x ↦ deriv (fun s ↦ f s x) t) := by
      ext t x; exact deriv_const_mul_field c
    exact hsmul ▸ Submodule.smul_mem _ c hf

private lemma euclidGrad_monomialFun_apply (α : Fin d → ℕ) (x : EuclideanSpace ℝ (Fin d))
    (r : Fin d) :
    euclidGrad (FiniteElement.monomialFun α) x r =
      (α r : ℝ) * FiniteElement.monomialFun (Function.update α r (α r - 1)) x := by
  rw [euclidGrad_apply]
  let c : ℝ := ∏ j ∈ Finset.univ.erase r, (x j) ^ (α j)
  have hcurve : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single r (1 : ℝ))
      (EuclideanSpace.single r 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single r (1 : ℝ))).const_add x
  have hmono : ContDiff ℝ 1 (FiniteElement.monomialFun α) := by
    have hEq : FiniteElement.monomialFun α = fun y ↦ ∏ j : Fin d, (EuclideanSpace.proj j y) ^ α j :=
      funext (FiniteElement.monomialFun_def α)
    exact hEq ▸ contDiff_prod fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.pow (α j)
  have hm_fd : HasFDerivAt (FiniteElement.monomialFun α)
      (fderiv ℝ (FiniteElement.monomialFun α) x) (x + (0 : ℝ) • EuclideanSpace.single r 1) := by
    simpa using (hmono.differentiable one_ne_zero x).hasFDerivAt
  have hd₁ := hm_fd.comp_hasDerivAt 0 hcurve
  have heq : ((FiniteElement.monomialFun α) ∘ fun s : ℝ ↦
      x + s • EuclideanSpace.single r (1 : ℝ)) = fun s : ℝ ↦ (x r + s) ^ (α r) * c := by
    ext s; dsimp only [Function.comp_apply]
    rw [FiniteElement.monomialFun_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    congr 1
    · simp [PiLp.add_apply, PiLp.smul_apply]
    · exact Finset.prod_congr rfl fun j hj ↦ by
        simp [PiLp.add_apply, PiLp.smul_apply, Finset.ne_of_mem_erase hj]
  have hd₂ : HasDerivAt (fun s : ℝ ↦ (x r + s) ^ (α r) * c)
      ((α r : ℝ) * (x r) ^ (α r - 1) * c) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x r)).pow (α r)).mul_const c
  rw [heq] at hd₁
  rw [hd₁.unique hd₂, mul_assoc, FiniteElement.monomialFun_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self]
  congr 2; exact (Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]).symm

/-- Spatial partial derivative along coordinate `r` lowers the `r`-th degree by `1`, mapping
`spacetimeCoordPolySubmodule k_t k_x` into
`spacetimeCoordPolySubmodule k_t (Function.update k_x r (k_x r - 1))`. -/
theorem euclidGrad_mem_spacetimeCoordPolySubmodule {k_t : ℕ} {k_x : Fin d → ℕ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ spacetimeCoordPolySubmodule k_t k_x)
    (r : Fin d) :
    (fun t x ↦ euclidGrad (p t) x r) ∈
      spacetimeCoordPolySubmodule k_t (Function.update k_x r (k_x r - 1)) := by
  rw [spacetimeCoordPolySubmodule_def] at hp
  refine Submodule.span_induction ?_ ?_ (fun f₁ f₂ hf₁ hf₂ h₁ h₂ ↦ ?_) (fun c f _ hf ↦ ?_) hp
  · rintro _ ⟨α₀, α, h₀, hα, rfl⟩
    have hg : (fun t x ↦ euclidGrad (fun y ↦ t ^ α₀ * FiniteElement.monomialFun α y) x r) =
        (α r : ℝ) • fun t x ↦
          t ^ α₀ * FiniteElement.monomialFun (Function.update α r (α r - 1)) x := by
      ext t x
      rw [euclidGrad_smul_const, PiLp.smul_apply, smul_eq_mul, euclidGrad_monomialFun_apply]
      simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hg]
    refine Submodule.smul_mem _ _ (monomial_mem_spacetimeCoordPolySubmodule h₀ fun j ↦ ?_)
    by_cases hj : j = r
    · subst hj; rw [Function.update_self, Function.update_self]; exact Nat.sub_le_sub_right (hα j) 1
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact hα j
  · have hz : (fun t x ↦ euclidGrad ((0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) t) x r) = 0 := by
      ext t x; change euclidGrad (fun _ ↦ (0 : ℝ)) x r = 0
      rw [euclidGrad_const, PiLp.zero_apply]
    rw [hz]; exact Submodule.zero_mem _
  · have hadd : (fun t x ↦ euclidGrad ((f₁ + f₂) t) x r) =
        (fun t x ↦ euclidGrad (f₁ t) x r) + (fun t x ↦ euclidGrad (f₂ t) x r) := by
      ext t x
      have hd₁ : DifferentiableAt ℝ (f₁ t) x :=
        ((contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule hf₁).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
      have hd₂ : DifferentiableAt ℝ (f₂ t) x :=
        ((contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule hf₂).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
      change euclidGrad (fun y ↦ f₁ t y + f₂ t y) x r = _
      rw [euclidGrad_add hd₁ hd₂, PiLp.add_apply, Pi.add_apply, Pi.add_apply]
    exact hadd ▸ Submodule.add_mem _ h₁ h₂
  · have hsmul : (fun t x ↦ euclidGrad ((c • f) t) x r) =
        c • (fun t x ↦ euclidGrad (f t) x r) := by
      ext t x; change euclidGrad (fun y ↦ c * f t y) x r = _
      rw [euclidGrad_smul_const, PiLp.smul_apply, smul_eq_mul]; rfl
    exact hsmul ▸ Submodule.smul_mem _ c hf

end PolynomialSpaces

section FiniteElementSpaces

private lemma abs_sub_le_of_closed_cover_Icc {ι : Type*} (m : ℕ) (S : Finset ι) {J : ι → Set ℝ}
    {g : ℝ → ℝ} {K a₀ b₀ : ℝ} (hcard : S.card ≤ m) (hab : a₀ ≤ b₀)
    (hclosed : ∀ α ∈ S, IsClosed (J α)) (hcov : Set.Icc a₀ b₀ ⊆ ⋃ α ∈ S, J α)
    (hlip : ∀ α ∈ S, ∀ x ∈ J α, ∀ y ∈ J α, |g x - g y| ≤ K * |x - y|) :
    |g b₀ - g a₀| ≤ K * (b₀ - a₀) := by
  classical
  induction m generalizing S a₀ with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    exfalso; simpa [hS] using hcov (Set.left_mem_Icc.mpr hab)
  | succ m ih =>
    obtain ⟨α₀, hα₀, haJ⟩ := Set.mem_iUnion₂.mp (hcov (Set.left_mem_Icc.mpr hab))
    have hA_bdd : BddAbove (J α₀ ∩ Set.Icc a₀ b₀) := ⟨b₀, fun _ hx ↦ hx.2.2⟩
    have hc_mem : sSup (J α₀ ∩ Set.Icc a₀ b₀) ∈ J α₀ ∩ Set.Icc a₀ b₀ :=
      ((hclosed α₀ hα₀).inter isClosed_Icc).csSup_mem ⟨a₀, haJ, Set.left_mem_Icc.mpr hab⟩ hA_bdd
    set c := sSup (J α₀ ∩ Set.Icc a₀ b₀)
    have hgc : |g c - g a₀| ≤ K * (c - a₀) := by
      simpa [abs_of_nonneg (sub_nonneg.mpr hc_mem.2.1)] using hlip α₀ hα₀ c hc_mem.1 a₀ haJ
    rcases le_iff_eq_or_lt.mp hc_mem.2.2 with hcb_eq | hcb
    · rwa [← hcb_eq]
    · have hIoc_sub : Set.Ioc c b₀ ⊆ ⋃ α ∈ S.erase α₀, J α := fun t ht ↦ by
        have ht_Icc : t ∈ Set.Icc a₀ b₀ := ⟨hc_mem.2.1.trans ht.1.le, ht.2⟩
        obtain ⟨α, hαS, htJ⟩ := Set.mem_iUnion₂.mp (hcov ht_Icc)
        refine Set.mem_iUnion₂.mpr ⟨α, Finset.mem_erase.mpr ⟨?_, hαS⟩, htJ⟩
        rintro rfl; exact not_le_of_gt ht.1 (le_csSup hA_bdd ⟨htJ, ht_Icc⟩)
      have hIcc_sub : Set.Icc c b₀ ⊆ ⋃ α ∈ S.erase α₀, J α := by
        rw [← closure_Ioc hcb.ne]
        exact closure_minimal hIoc_sub ((S.erase α₀).finite_toSet.isClosed_biUnion fun α hα ↦
          hclosed α (Finset.mem_of_mem_erase hα))
      have hgb := ih (S.erase α₀) (by have := Finset.card_erase_of_mem hα₀; omega) hcb.le
        (fun α hα ↦ hclosed α (Finset.mem_of_mem_erase hα)) hIcc_sub
        (fun α hα ↦ hlip α (Finset.mem_of_mem_erase hα))
      calc |g b₀ - g a₀| = |(g b₀ - g c) + (g c - g a₀)| := by ring_nf
        _ ≤ |g b₀ - g c| + |g c - g a₀| := abs_add_le _ _
        _ ≤ K * (b₀ - c) + K * (c - a₀) := add_le_add hgb hgc
        _ = K * (b₀ - a₀) := by ring

variable {d : ℕ}

/-- Conforming spacetime finite element space `V_h^k` of functions continuous on
`[0, T] × boxDomain a b` whose restriction to every closed spacetime cell `I_m × S_n` belongs to
`Q^k(I_m) ⊗ Q^k(S_n)`. -/
def spacetimeFESpaceV (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (k : ℕ) :
    Submodule ℝ (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {v | ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ boxDomain a b) ∧
    ∀ (m : Fin N_T) (n : (r : Fin d) → Fin (M r)),
      ∃ p ∈ spacetimeCoordPolySubmodule k (fun _ ↦ k),
        ∀ t ∈ timeCell T N_T m, ∀ x ∈ spaceCell a b M n, v t x = p t x}
  zero_mem' := ⟨continuousOn_const, fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ _ _ ↦ rfl⟩⟩
  add_mem' {v₁ v₂} hv₁ hv₂ := ⟨hv₁.1.add hv₂.1, fun m n ↦ by
    obtain ⟨p₁, hp₁, heq₁⟩ := hv₁.2 m n; obtain ⟨p₂, hp₂, heq₂⟩ := hv₂.2 m n
    exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂,
      fun t ht x hx ↦ by simp [heq₁ t ht x hx, heq₂ t ht x hx]⟩⟩
  smul_mem' c {v} hv := ⟨hv.1.const_smul c, fun m n ↦ by
    obtain ⟨p, hp, heq⟩ := hv.2 m n
    exact ⟨c • p, Submodule.smul_mem _ c hp, fun t ht x hx ↦ by simp [heq t ht x hx]⟩⟩

@[simp, grind =] theorem mem_spacetimeFESpaceV_iff {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ}
    {M : Fin d → ℕ} {k : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    v ∈ spacetimeFESpaceV T a b N_T M k ↔
      ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ boxDomain a b) ∧
      ∀ (m : Fin N_T) (n : (r : Fin d) → Fin (M r)),
        ∃ p ∈ spacetimeCoordPolySubmodule k (fun _ ↦ k),
          ∀ t ∈ timeCell T N_T m, ∀ x ∈ spaceCell a b M n, v t x = p t x := by rfl

/-- Every global polynomial in `spacetimeCoordPolySubmodule k (fun _ ↦ k)` belongs to
`spacetimeFESpaceV T a b N_T M k`. -/
theorem mem_spacetimeFESpaceV_of_mem_spacetimeCoordPolySubmodule (T : ℝ) (a b : Fin d → ℝ)
    (N_T : ℕ) (M : Fin d → ℕ) {k : ℕ} {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ spacetimeCoordPolySubmodule k (fun _ ↦ k)) :
    p ∈ spacetimeFESpaceV T a b N_T M k :=
  ⟨(contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule hp).continuous.continuousOn,
    fun _ _ ↦ ⟨p, hp, fun _ _ _ _ ↦ rfl⟩⟩

/-- Every `v ∈ spacetimeFESpaceV T a b N_T M k` is `C^\infty` at every point in the open interior
`openTimeCell T N_T m ×ˢ openSpaceCell a b M n` of any spacetime cell. -/
theorem contDiffAt_of_mem_spacetimeFESpaceV {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ}
    {k : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ spacetimeFESpaceV T a b N_T M k)
    (m : Fin N_T) (n : (r : Fin d) → Fin (M r)) {t : ℝ} (ht : t ∈ openTimeCell T N_T m)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openSpaceCell a b M n) :
    ContDiffAt ℝ ∞ (Function.uncurry v) (t, x) := by
  obtain ⟨p, hp, heq⟩ := hv.2 m n
  have hopen : IsOpen (openTimeCell T N_T m ×ˢ openSpaceCell a b M n) :=
    isOpen_Ioo.prod (isOpen_openBoxDomain _ _)
  exact ((contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule hp).contDiffAt).congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨openTimeCell T N_T m ×ˢ openSpaceCell a b M n,
      hopen.mem_nhds ⟨ht, hx⟩, fun ⟨s, y⟩ ⟨hs, hy⟩ ↦
        heq s (Set.Ioo_subset_Icc_self hs) y (openBoxDomain_subset_boxDomain _ _ hy)⟩)

/-- Open Euclidean spacetime cylinder `(0, T) × openBoxDomain a b` in the `L^2` product space
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
def openSpacetimeDomain (T : ℝ) (a b : Fin d → ℝ) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) where
  carrier := {p | p.fst ∈ Set.Ioo 0 T ∧ p.snd ∈ openBoxDomain a b}
  is_open' := (isOpen_Ioo.preimage (WithLp.fstL 2 ℝ ℝ _).continuous).inter
    ((isOpen_openBoxDomain a b).preimage (WithLp.sndL 2 ℝ ℝ _).continuous)

theorem openSpacetimeDomain_def (T : ℝ) (a b : Fin d → ℝ) :
    (openSpacetimeDomain T a b : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) =
      {p | p.fst ∈ Set.Ioo 0 T ∧ p.snd ∈ openBoxDomain a b} := by rfl

@[simp, grind =] theorem mem_openSpacetimeDomain_iff {T : ℝ} {a b : Fin d → ℝ}
    {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))} :
    p ∈ openSpacetimeDomain T a b ↔ p.fst ∈ Set.Ioo 0 T ∧ p.snd ∈ openBoxDomain a b := by rfl

/-- Classical spacetime gradient `(∂_t v(t, x), \nabla_\Omega v(t, x))` in
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))`. -/
def spacetimeGrad (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (deriv (fun s ↦ v s p.snd) p.fst, euclidGrad (v p.fst) p.snd)

theorem spacetimeGrad_def (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    spacetimeGrad v p =
      WithLp.toLp 2 (deriv (fun s ↦ v s p.snd) p.fst, euclidGrad (v p.fst) p.snd) := by rfl
@[simp, grind =] theorem spacetimeGrad_fst (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    (spacetimeGrad v p).fst = deriv (fun s ↦ v s p.snd) p.fst := by rfl
@[simp, grind =] theorem spacetimeGrad_snd (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    (spacetimeGrad v p).snd = euclidGrad (v p.fst) p.snd := by rfl

section ConformanceW1p

variable {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} {k : ℕ}

private lemma isCompact_closedSpacetimeBox :
    IsCompact {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
      p.fst ∈ Set.Icc 0 T ∧ p.snd ∈ boxDomain a b} := by
  have himg : (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).symm ''
      (Set.Icc 0 T ×ˢ boxDomain a b) = {p | p.fst ∈ Set.Icc 0 T ∧ p.snd ∈ boxDomain a b} := by
    ext p; exact ⟨fun ⟨_, hq, hp⟩ ↦ hp ▸ hq, fun hp ↦ ⟨(p.fst, p.snd), hp, rfl⟩⟩
  exact himg ▸ (isCompact_Icc.prod (isCompact_boxDomain a b)).image
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).symm.continuous

private lemma exists_lipschitzOnWith_of_mem_spacetimeFESpaceV (hT : 0 ≤ T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ spacetimeFESpaceV T a b N_T M k) :
    ∃ K : NNReal, LipschitzOnWith K (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦
      v p.fst p.snd) {p | p.fst ∈ Set.Icc 0 T ∧ p.snd ∈ boxDomain a b} := by
  let CellIdx := Fin N_T × ((r : Fin d) → Fin (M r))
  let C : CellIdx → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
    fun idx ↦ {p | p.fst ∈ timeCell T N_T idx.1 ∧ p.snd ∈ spaceCell a b M idx.2}
  have hC_closed : ∀ idx, IsClosed (C idx) := fun idx ↦
    (isClosed_Icc.preimage (WithLp.fstL 2 ℝ ℝ _).continuous).inter
      ((isClosed_boxDomain _ _).preimage (WithLp.sndL 2 ℝ ℝ _).continuous)
  have hcell_lip : ∀ idx : CellIdx,
      ∃ K_i : NNReal, LipschitzOnWith K_i
        (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ v p.fst p.snd) (C idx) := fun idx ↦ by
    obtain ⟨P, hP, heq⟩ := hv.2 idx.1 idx.2
    have hfP : ContDiff ℝ 1 (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ P p.fst p.snd) :=
      ((contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule hP).of_le (by simp)).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))).contDiff
    obtain ⟨K_i, hKi⟩ := hfP.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedSpacetimeBox.of_isClosed_subset (hC_closed idx) fun p hp ↦ ⟨by
        rw [← iUnion_timeCell_eq_Icc hT hNT]; exact Set.mem_iUnion.mpr ⟨idx.1, hp.1⟩, by
        rw [← iUnion_spaceCell_eq_boxDomain hab hM]; exact Set.mem_iUnion.mpr ⟨idx.2, hp.2⟩⟩)
    refine ⟨K_i, lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_⟩
    rw [heq p.fst hp.1 p.snd hp.2, heq q.fst hq.1 q.snd hq.2]
    exact lipschitzOnWith_iff_dist_le_mul.mp hKi p hp q hq
  choose K_cell hK_cell using hcell_lip
  let K : NNReal := Finset.univ.sup K_cell
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_⟩
  let γ : ℝ → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) := fun s ↦ (1 - s) • p + s • q
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hbox_conv : Convex ℝ {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
      z.fst ∈ Set.Icc 0 T ∧ z.snd ∈ boxDomain a b} :=
    ((convex_Icc 0 T).prod (convex_boxDomain a b)).linear_preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).toLinearMap
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ idx ∈ (Finset.univ : Finset CellIdx), γ ⁻¹' C idx := by
    intro s hs
    have hγs : γ s ∈ {z | z.fst ∈ Set.Icc 0 T ∧ z.snd ∈ boxDomain a b} := by
      simpa [γ] using hbox_conv hp hq (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have ht := hγs.1; rw [← iUnion_timeCell_eq_Icc hT hNT, Set.mem_iUnion] at ht
    have hx := hγs.2; rw [← iUnion_spaceCell_eq_boxDomain hab hM, Set.mem_iUnion] at hx
    obtain ⟨m, hm⟩ := ht; obtain ⟨n, hn⟩ := hx
    exact Set.mem_biUnion (Finset.mem_univ (m, n)) ⟨hm, hn⟩
  have hseg_lip : ∀ idx ∈ (Finset.univ : Finset CellIdx), ∀ x ∈ γ ⁻¹' C idx, ∀ y ∈ γ ⁻¹' C idx,
      |v (γ x).fst (γ x).snd - v (γ y).fst (γ y).snd| ≤ ((K : ℝ) * dist q p) * |x - y| := by
    intro idx _ x hx y hy
    have h1 := lipschitzOnWith_iff_dist_le_mul.mp
      ((hK_cell idx).weaken (Finset.le_sup (Finset.mem_univ idx))) (γ x) hx (γ y) hy
    have hdist_γ : dist (γ x) (γ y) = |x - y| * dist q p := by
      have hsub : γ x - γ y = (x - y) • (q - p) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).injective (by ext <;> simp [γ] <;> ring)
      rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs]
    rw [Real.dist_eq, hdist_γ] at h1; linarith
  have hres := abs_sub_le_of_closed_cover_Icc (Finset.univ : Finset CellIdx).card
    Finset.univ le_rfl zero_le_one (fun idx _ ↦ (hC_closed idx).preimage hγ_cont) hcov hseg_lip
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ1 : γ 1 = q := by simp [γ]
  rw [hγ0, hγ1, sub_zero, mul_one, dist_comm q p, ← Real.dist_eq, dist_comm] at hres
  exact hres

private lemma ae_mem_openCell_of_openSpacetimeDomain (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) :
    ∀ᵐ p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ∂volume,
      p ∈ openSpacetimeDomain T a b →
        ∃ (m : Fin N_T) (n : (r : Fin d) → Fin (M r)),
          p.fst ∈ openTimeCell T N_T m ∧ p.snd ∈ openSpaceCell a b M n := by
  let U : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
    ⋃ (m : Fin N_T) (n : (r : Fin d) → Fin (M r)),
      {p | p.fst ∈ openTimeCell T N_T m ∧ p.snd ∈ openSpaceCell a b M n}
  suffices hnull : volume ((openSpacetimeDomain T a b : Set _) \ U) = 0 by
    rw [ae_iff]; refine measure_mono_null (fun p hp ↦ ?_) hnull
    simp only [Set.mem_ofPred_eq, not_imp, not_exists] at hp
    exact ⟨hp.1, fun ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, hm, hn⟩ ↦ hp.2 m n ⟨hm, hn⟩⟩
  have hmeas_diff : MeasurableSet ((openSpacetimeDomain T a b : Set _) \ U) :=
    (openSpacetimeDomain T a b).isOpen.measurableSet.diff
      (isOpen_iUnion fun m ↦ isOpen_iUnion fun n ↦
        (isOpen_Ioo.preimage (WithLp.fstL 2 ℝ ℝ _).continuous).inter
          ((isOpen_openBoxDomain _ _).preimage (WithLp.sndL 2 ℝ ℝ _).continuous)).measurableSet
  rw [← (WithLp.volume_preserving_toLp (U := ℝ) (V := EuclideanSpace ℝ (Fin d))
    ).measure_preimage hmeas_diff.nullMeasurableSet]
  let Ut : Set ℝ := ⋃ m : Fin N_T, openTimeCell T N_T m
  let Ux : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n : (r : Fin d) → Fin (M r), openSpaceCell a b M n
  have hsub : (@WithLp.toLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) ⁻¹'
      ((openSpacetimeDomain T a b : Set _) \ U) ⊆
      ((Set.Icc 0 T \ Ut) ×ˢ boxDomain a b) ∪ (Set.Icc 0 T ×ˢ (boxDomain a b \ Ux)) := by
    rintro ⟨t, x⟩ ⟨⟨ht, hx⟩, hnot⟩
    by_cases htU : t ∈ Ut
    · right; refine ⟨Set.Ioo_subset_Icc_self ht, openBoxDomain_subset_boxDomain a b hx,
        fun hxU ↦ hnot ?_⟩
      obtain ⟨_, ⟨m, rfl⟩, hm⟩ := htU; obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hxU
      exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨n, hm, hn⟩⟩
    · left; exact ⟨⟨Set.Ioo_subset_Icc_self ht, htU⟩, openBoxDomain_subset_boxDomain a b hx⟩
  have hUt_null : volume (Set.Icc 0 T \ Ut) = 0 := by
    have hcov : Set.Icc 0 T \ Ut ⊆ ⋃ m : Fin N_T, (timeCell T N_T m \ openTimeCell T N_T m) := by
      intro t ⟨ht, htU⟩
      rw [← iUnion_timeCell_eq_Icc hT.le hNT, Set.mem_iUnion] at ht
      obtain ⟨m, hm⟩ := ht
      exact Set.mem_iUnion.mpr ⟨m, hm, fun h ↦ htU (Set.mem_iUnion.mpr ⟨m, h⟩)⟩
    exact measure_mono_null hcov (measure_iUnion_null fun m : Fin N_T ↦
      (ae_eq_set.mp (Ioo_ae_eq_Icc (a := timeGridPoint T N_T m.val)
        (b := timeGridPoint T N_T (m.val + 1)))).2)
  have hUx_null : volume (boxDomain a b \ Ux) = 0 := by
    have hcov : boxDomain a b \ Ux ⊆
        ⋃ n : (r : Fin d) → Fin (M r), (spaceCell a b M n \ openSpaceCell a b M n) := by
      intro x ⟨hx, hxU⟩
      rw [← iUnion_spaceCell_eq_boxDomain (fun r ↦ (hab r).le) hM, Set.mem_iUnion] at hx
      obtain ⟨n, hn⟩ := hx
      exact Set.mem_iUnion.mpr ⟨n, hn, fun h ↦ hxU (Set.mem_iUnion.mpr ⟨n, h⟩)⟩
    refine measure_mono_null hcov (measure_iUnion_null fun n : (r : Fin d) → Fin (M r) ↦ ?_)
    let c₀ := spaceCellLower a b M n; let c₁ := spaceCellUpper a b M n
    have hm_sdiff : MeasurableSet (boxDomain c₀ c₁ \ openBoxDomain c₀ c₁) :=
      (measurableSet_boxDomain c₀ c₁).diff (isOpen_openBoxDomain c₀ c₁).measurableSet
    have h0 : (volume.restrict (boxDomain c₀ c₁)) (boxDomain c₀ c₁ \ openBoxDomain c₀ c₁) = 0 :=
      by rw [← restrict_openBoxDomain_eq_restrict_boxDomain c₀ c₁,
           Measure.restrict_apply hm_sdiff]; simp
    have hinter : (boxDomain c₀ c₁ \ openBoxDomain c₀ c₁) ∩ boxDomain c₀ c₁ =
        boxDomain c₀ c₁ \ openBoxDomain c₀ c₁ := Set.inter_eq_left.mpr sdiff_subset
    rw [Measure.restrict_apply hm_sdiff, hinter] at h0
    simpa [spaceCell_def, openSpaceCell_def, c₀, c₁] using h0
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.volume_eq_prod, Measure.prod_prod, hUt_null, zero_mul]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, hUx_null, mul_zero]

private lemma hasFDerivAt_on_openCell_of_mem_spacetimeFESpaceV
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hv : v ∈ spacetimeFESpaceV T a b N_T M k)
    (m : Fin N_T) (n : (r : Fin d) → Fin (M r)) {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))}
    (ht : p.fst ∈ openTimeCell T N_T m) (hx : p.snd ∈ openSpaceCell a b M n) :
    HasFDerivAt (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ v q.fst q.snd)
      (innerSL ℝ (spacetimeGrad v p)) p := by
  let eL := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin d))
  have hcd := contDiffAt_of_mem_spacetimeFESpaceV hv m n ht hx
  refine ((hcd.differentiableAt (by simp)).hasFDerivAt.comp p eL.hasFDerivAt).congr_fderiv ?_
  ext w; rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, WithLp.prod_inner_apply]
  change (fderiv ℝ (Function.uncurry v) (p.fst, p.snd)) (eL.toContinuousLinearMap w) =
    ⟪(spacetimeGrad v p).fst, w.fst⟫_ℝ + ⟪(spacetimeGrad v p).snd, w.snd⟫_ℝ
  rw [spacetimeGrad_fst, spacetimeGrad_snd, RCLike.inner_apply, conj_trivial,
    real_inner_comm, inner_euclidGrad_eq_fderiv]
  have hcurve_t : HasDerivAt (fun s : ℝ ↦ (s, p.snd)) (1, 0) p.fst := by
    simpa using ((hasFDerivAt_id p.fst).prodMk (hasFDerivAt_const p.snd p.fst)).hasDerivAt
  have hdt : deriv (fun s ↦ v s p.snd) p.fst =
      fderiv ℝ (Function.uncurry v) (p.fst, p.snd) (1, 0) := by
    simpa [Function.comp_def] using
      (((hcd.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt p.fst hcurve_t).deriv
  have hdx : fderiv ℝ (v p.fst) p.snd w.snd =
      fderiv ℝ (Function.uncurry v) (p.fst, p.snd) (0, w.snd) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L w.snd)
      (((hcd.differentiableAt (by simp)).hasFDerivAt.comp p.snd
        ((hasFDerivAt_const p.fst p.snd).prodMk (hasFDerivAt_id p.snd))).fderiv)
  have hdecomp : (eL.toContinuousLinearMap w : ℝ × EuclideanSpace ℝ (Fin d)) =
      w.fst • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))) + (0, w.snd) := by ext <;> simp [eL]
  rw [hdt, hdx, hdecomp, map_add, ContinuousLinearMap.map_smul, smul_eq_mul]

/-- **Genuine `H^1(\Omega_t)` weak differentiability of `spacetimeFESpaceV`**: for `0 < T`,
`1 ≤ N_T`, `∀ r, a r < b r`, and `∀ r, 1 ≤ M r`, every `v ∈ spacetimeFESpaceV T a b N_T M k` has
weak Fréchet derivative on `openSpacetimeDomain T a b` given by `spacetimeGrad v`. -/
theorem hasWeakFDerivOn_of_mem_spacetimeFESpaceV (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ spacetimeFESpaceV T a b N_T M k) :
    TauCeti.HasWeakFDerivOn volume (openSpacetimeDomain T a b)
      (fun p ↦ v p.fst p.snd) (fun p ↦ innerSL ℝ (spacetimeGrad v p)) := by
  obtain ⟨K, hlip⟩ := exists_lipschitzOnWith_of_mem_spacetimeFESpaceV hT.le hNT
    (fun r ↦ (hab r).le) hM hv
  have hlip_open : LipschitzOnWith K
      (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ v p.fst p.snd)
      (openSpacetimeDomain T a b : Set _) :=
    hlip.mono fun _ hp ↦ ⟨Set.Ioo_subset_Icc_self (mem_openSpacetimeDomain_iff.mp hp).1,
      openBoxDomain_subset_boxDomain a b (mem_openSpacetimeDomain_iff.mp hp).2⟩
  have hloc : LocallyLipschitzOn (openSpacetimeDomain T a b : Set _)
      (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ v p.fst p.snd) :=
    fun _ _ ↦ ⟨K, (openSpacetimeDomain T a b : Set _), self_mem_nhdsWithin, hlip_open⟩
  refine LocallyLipschitzOn.hasWeakFDerivOn (Ω := openSpacetimeDomain T a b) hloc ?_
  filter_upwards [ae_mem_openCell_of_openSpacetimeDomain hT hNT hab hM] with p hp hp_mem
  obtain ⟨m, n, hm, hn⟩ := hp hp_mem
  exact hasFDerivAt_on_openCell_of_mem_spacetimeFESpaceV hv m n hm hn

private lemma exists_w1p_of_mem_spacetimeFESpaceV (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ spacetimeFESpaceV T a b N_T M k) :
    ∃ U : TauCeti.W1p volume (openSpacetimeDomain T a b) 2,
      (TauCeti.W1p.value U : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) → ℝ) =ᵐ[
        volume.restrict (openSpacetimeDomain T a b : Set _)] (fun p ↦ v p.fst p.snd) ∧
      (TauCeti.W1p.gradient U : _ → _) =ᵐ[
        volume.restrict (openSpacetimeDomain T a b : Set _)] spacetimeGrad v := by
  let Ω : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := openSpacetimeDomain T a b
  have hfin :
      IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ,
      ← (WithLp.volume_preserving_toLp (U := ℝ) (V := EuclideanSpace ℝ (Fin d))
        ).measure_preimage Ω.isOpen.measurableSet.nullMeasurableSet]
    have hpre : (@WithLp.toLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) ⁻¹' (Ω : Set _) =
        Set.Ioo 0 T ×ˢ openBoxDomain a b := rfl
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp [Real.volume_Ioo])
      ((measure_mono (openBoxDomain_subset_boxDomain a b)).trans_lt
        (by rw [volume_boxDomain fun r ↦ (hab r).le]; exact ENNReal.ofReal_lt_top))
  have hweak := hasWeakFDerivOn_of_mem_spacetimeFESpaceV hT hNT hab hM hv
  have hu_cont : ContinuousOn (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ v p.fst p.snd)
      {p | p.fst ∈ Set.Icc 0 T ∧ p.snd ∈ boxDomain a b} :=
    hv.1.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _).continuous.continuousOn fun _ hp ↦ hp
  obtain ⟨Cu, hCu⟩ := isCompact_closedSpacetimeBox.exists_bound_of_continuousOn hu_cont
  have hu_sub : ∀ p ∈ (Ω : Set _),
      p ∈ {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) |
        p.fst ∈ Set.Icc 0 T ∧ p.snd ∈ boxDomain a b} :=
    fun _ hp ↦ ⟨Set.Ioo_subset_Icc_self (mem_openSpacetimeDomain_iff.mp hp).1,
      openBoxDomain_subset_boxDomain a b (mem_openSpacetimeDomain_iff.mp hp).2⟩
  have hu_lp : MemLp (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) ↦ v p.fst p.snd) 2
      (volume.restrict (Ω : Set _)) :=
    MemLp.of_bound ((hu_cont.mono hu_sub).aestronglyMeasurable Ω.isOpen.measurableSet) Cu
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun p hp ↦ hCu p (hu_sub p hp))
  obtain ⟨Klip, hlip⟩ := exists_lipschitzOnWith_of_mem_spacetimeFESpaceV hT.le hNT
    (fun r ↦ (hab r).le) hM hv
  have hD_ae_bdd : ∀ᵐ p ∂volume.restrict (Ω : Set _),
      ‖innerSL ℝ (spacetimeGrad v p)‖ ≤ (Klip : ℝ) := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [ae_mem_openCell_of_openSpacetimeDomain hT hNT hab hM] with p hp hp_mem
    obtain ⟨m, n, hm, hn⟩ := hp hp_mem
    rw [← (hasFDerivAt_on_openCell_of_mem_spacetimeFESpaceV hv m n hm hn).fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ
      (Filter.mem_of_superset (Ω.isOpen.mem_nhds hp_mem) hu_sub) hlip
  have hD_lp : MemLp (fun p ↦ innerSL ℝ (spacetimeGrad v p)) 2 (volume.restrict (Ω : Set _)) :=
    MemLp.of_bound (hweak.locallyIntegrableOn_deriv.aestronglyMeasurable) (Klip : ℝ) hD_ae_bdd
  obtain ⟨U, hval, hgrad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn (Omega := Ω) hu_lp hD_lp hweak
  refine ⟨U, hval, hgrad.trans (Filter.Eventually.of_forall fun p ↦ ?_)⟩
  apply (innerSL_inj (𝕜 := ℝ)).mp
  ext w; rw [innerSL_apply_apply, InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

end ConformanceW1p

/-- Canonical linear embedding of `spacetimeFESpaceV T a b N_T M k` into
`TauCeti.W1p volume (openSpacetimeDomain T a b) 2` (`H^1(\Omega_t)`). -/
def spacetimeFEToW1p {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} (k : ℕ)
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) :
    spacetimeFESpaceV T a b N_T M k →ₗ[ℝ]
      TauCeti.W1p volume (openSpacetimeDomain T a b) 2 where
  toFun v := (exists_w1p_of_mem_spacetimeFESpaceV hT hNT hab hM v.2).choose
  map_add' v₁ v₂ := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    filter_upwards [(exists_w1p_of_mem_spacetimeFESpaceV hT hNT hab hM (v₁ + v₂).2).choose_spec.1,
      (exists_w1p_of_mem_spacetimeFESpaceV hT hNT hab hM v₁.2).choose_spec.1,
      (exists_w1p_of_mem_spacetimeFESpaceV hT hNT hab hM v₂.2).choose_spec.1,
      TauCeti.W1p.value_add_ae
        (exists_w1p_of_mem_spacetimeFESpaceV hT hNT hab hM v₁.2).choose
        (exists_w1p_of_mem_spacetimeFESpaceV hT hNT hab hM v₂.2).choose] with p h12 h1 h2 hadd
    rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
  map_smul' c v := by
    apply TauCeti.W1p.ext_value; apply Lp.ext
    filter_upwards [(exists_w1p_of_mem_spacetimeFESpaceV hT hNT hab hM (c • v).2).choose_spec.1,
      (exists_w1p_of_mem_spacetimeFESpaceV hT hNT hab hM v.2).choose_spec.1,
      TauCeti.W1p.value_smul_ae c
        (exists_w1p_of_mem_spacetimeFESpaceV hT hNT hab hM v.2).choose] with p hcv hv hsmul
    rw [hcv, RingHom.id_apply, hsmul, Pi.smul_apply, hv]; rfl

/-- The `W^{1, 2}` value of `spacetimeFEToW1p k hT hNT hab hM v` agrees almost everywhere on
`openSpacetimeDomain T a b` with `p ↦ v.1 p.fst p.snd`. -/
theorem value_spacetimeFEToW1p_ae {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} {k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    (v : spacetimeFESpaceV T a b N_T M k) :
    (TauCeti.W1p.value (spacetimeFEToW1p k hT hNT hab hM v) : _ → ℝ) =ᵐ[
      volume.restrict (openSpacetimeDomain T a b : Set _)] fun p ↦ v.1 p.fst p.snd :=
  (exists_w1p_of_mem_spacetimeFESpaceV hT hNT hab hM v.2).choose_spec.1

/-- The `W^{1, 2}` weak gradient of `spacetimeFEToW1p k hT hNT hab hM v` agrees almost everywhere
on `openSpacetimeDomain T a b` with the cellwise classical gradient `spacetimeGrad v.1`. -/
theorem gradient_spacetimeFEToW1p_ae {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} {k : ℕ}
    (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r)
    (v : spacetimeFESpaceV T a b N_T M k) :
    (TauCeti.W1p.gradient (spacetimeFEToW1p k hT hNT hab hM v) : _ → _) =ᵐ[
      volume.restrict (openSpacetimeDomain T a b : Set _)] spacetimeGrad v.1 :=
  (exists_w1p_of_mem_spacetimeFESpaceV hT hNT hab hM v.2).choose_spec.2

private lemma memLp_of_disjoint_cover {α ι : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [Finite ι] {μ : Measure α} {D : Set α} (hD_cpt : IsCompact D)
    (hD_meas : MeasurableSet D) [IsFiniteMeasure (μ.restrict D)] {S : ι → Set α}
    (hS_meas : ∀ i, MeasurableSet (S i)) (hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hS_cov : (⋃ i, S i) = D) {u : α → ℝ} (hu_out : ∀ x ∉ D, u x = 0)
    {P : ι → α → ℝ} (hP_cont : ∀ i, Continuous (P i)) (hP_eq : ∀ i, ∀ x ∈ S i, u x = P i x) :
    MemLp u 2 (μ.restrict D) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hsum : u = fun x ↦ ∑ i : ι, Set.indicator (S i) (P i) x := by
    ext x; by_cases hx : x ∈ D
    · rw [← hS_cov, Set.mem_iUnion] at hx; obtain ⟨i₀, hi₀⟩ := hx
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (hS_disj hne.symm) hi₀) _) (fun h ↦ absurd (Finset.mem_univ i₀) h),
        Set.indicator_of_mem hi₀, hP_eq i₀ x hi₀]
    · rw [hu_out x hx, Finset.sum_eq_zero fun i _ ↦
        Set.indicator_of_notMem (fun hi ↦ hx (hS_cov ▸ Set.mem_iUnion.mpr ⟨i, hi⟩)) _]
  rw [hsum]
  have aux : ∀ s : Finset ι, MemLp (fun x ↦ ∑ i ∈ s, Set.indicator (S i) (P i) x) 2
      (μ.restrict D) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨C, hC⟩ := hD_cpt.exists_bound_of_continuousOn (hP_cont a).continuousOn
      have ha_lp : MemLp (Set.indicator (S a) (P a)) 2 (μ.restrict D) :=
        MemLp.of_bound ((hP_cont a).aestronglyMeasurable.indicator (hS_meas a)) C
          ((ae_restrict_mem hD_meas).mono fun x hx ↦ by
            by_cases hxa : x ∈ S a
            · simpa [Set.indicator_of_mem hxa] using hC x hx
            · simpa [Set.indicator_of_notMem hxa] using (norm_nonneg _).trans (hC x hx))
      simpa [Finset.sum_insert ha, Pi.add_def] using ha_lp.add ih
  exact aux Finset.univ

/-- Integrability on `boxDomain a b` of any function agreeing cellwise on `partSpaceCell a b M n`
with a coordinate-degree polynomial. -/
theorem integrableOn_boxDomain_of_cellwise_poly {a b : Fin d → ℝ} {M : Fin d → ℕ} {deg : ℕ}
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {P : ((r : Fin d) → Fin (M r)) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ n, P n ∈ FiniteElement.coordPolySubmodule (fun _ ↦ deg))
    (heq : ∀ n, ∀ x ∈ partSpaceCell a b M n, f x = P n x) : IntegrableOn f (boxDomain a b) := by
  have : IsFiniteMeasure (volume.restrict (boxDomain a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_boxDomain hab]; exact ENNReal.ofReal_lt_top⟩
  have hlp : MemLp (Set.indicator (boxDomain a b) f) 2 (volume.restrict (boxDomain a b)) :=
    memLp_of_disjoint_cover (μ := volume) (isCompact_boxDomain a b) (measurableSet_boxDomain a b)
      (measurableSet_partSpaceCell a b M) (pairwise_disjoint_partSpaceCell hab)
      (iUnion_partSpaceCell_eq_boxDomain hab hM) (fun _ hx ↦ Set.indicator_of_notMem hx f)
      (fun n ↦ (FiniteElement.contDiff_of_mem_coordPolySubmodule (hP n)).continuous)
      fun n x hx ↦ by
        have hmem : x ∈ boxDomain a b := by
          rw [← iUnion_partSpaceCell_eq_boxDomain hab hM]; exact Set.mem_iUnion.mpr ⟨n, hx⟩
        rw [Set.indicator_of_mem hmem, heq n x hx]
  exact (hlp.integrable one_le_two).congr
    ((ae_restrict_mem (measurableSet_boxDomain a b)).mono fun x hx ↦ Set.indicator_of_mem hx f)

/-- Integrability on `Set.Icc 0 T ×ˢ boxDomain a b` of any function agreeing cellwise on
`partCoordCell 0 T N_T m ×ˢ partSpaceCell a b M n` with a spacetime polynomial. -/
theorem integrableOn_spacetimeBox_of_cellwise_poly {T : ℝ} {a b : Fin d → ℝ}
    {N_T : ℕ} {M : Fin d → ℕ} {deg : ℕ} (hT : 0 ≤ T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) {F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Fin N_T × ((r : Fin d) → Fin (M r)) → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hP : ∀ idx, P idx ∈ spacetimeCoordPolySubmodule deg (fun _ ↦ deg))
    (heq : ∀ idx, ∀ t ∈ partCoordCell 0 T N_T idx.1, ∀ x ∈ partSpaceCell a b M idx.2,
      F t x = P idx t x) :
    IntegrableOn (Function.uncurry F) (Set.Icc 0 T ×ˢ boxDomain a b) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T ×ˢ boxDomain a b)) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, volume_boxDomain hab]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  let CellIdx := Fin N_T × ((r : Fin d) → Fin (M r))
  have hlp : MemLp (Set.indicator (Set.Icc 0 T ×ˢ boxDomain a b) (Function.uncurry F)) 2
      (volume.restrict (Set.Icc 0 T ×ˢ boxDomain a b)) :=
    memLp_of_disjoint_cover (μ := volume) (isCompact_Icc.prod (isCompact_boxDomain a b))
      (measurableSet_Icc.prod (measurableSet_boxDomain a b))
      (fun idx : CellIdx ↦ (measurableSet_partCoordCell 0 T N_T idx.1).prod
        (measurableSet_partSpaceCell a b M idx.2))
      (fun i j hij ↦ by
        dsimp only; rw [Set.disjoint_left]; rintro ⟨t, x⟩ ⟨hti, hxi⟩ ⟨htj, hxj⟩
        by_cases h1 : i.1 = j.1
        · exact Set.disjoint_left.mp
            (pairwise_disjoint_partSpaceCell hab fun h2 ↦ hij (Prod.ext h1 h2)) hxi hxj
        · exact Set.disjoint_left.mp (pairwise_disjoint_partCoordCell hT h1) hti htj)
      (by
        ext ⟨t, x⟩; simp only [Set.mem_iUnion, Set.mem_prod]
        rw [← iUnion_partCoordCell_eq_Icc hT hNT, ← iUnion_partSpaceCell_eq_boxDomain hab hM,
          Set.mem_iUnion, Set.mem_iUnion]
        exact ⟨fun ⟨idx, h1, h2⟩ ↦ ⟨⟨idx.1, h1⟩, ⟨idx.2, h2⟩⟩,
          fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨(m, n), hm, hn⟩⟩)
      (fun _ hp ↦ Set.indicator_of_notMem hp _)
      (fun idx ↦ (contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule (hP idx)).continuous)
      fun idx ⟨t, x⟩ ⟨ht, hx⟩ ↦ by
        have ht_in : t ∈ Set.Icc 0 T := by
          rw [← iUnion_partCoordCell_eq_Icc hT hNT]; exact Set.mem_iUnion.mpr ⟨idx.1, ht⟩
        have hx_in : x ∈ boxDomain a b := by
          rw [← iUnion_partSpaceCell_eq_boxDomain hab hM]; exact Set.mem_iUnion.mpr ⟨idx.2, hx⟩
        rw [Set.indicator_of_mem (Set.mk_mem_prod ht_in hx_in)]; exact heq idx t ht x hx
  exact (hlp.integrable one_le_two).congr
    ((ae_restrict_mem (measurableSet_Icc.prod (measurableSet_boxDomain a b))).mono
      fun p hp ↦ Set.indicator_of_mem hp _)

/-- Discontinuous spacetime finite element space `W_h^{\mathrm{deg}}` of functions vanishing
outside `[0, T] × boxDomain a b` whose restriction to every partitioned spacetime cell
`partCoordCell 0 T N_T m ×ˢ partSpaceCell a b M n` belongs to
`Q^{\mathrm{deg}}(I_m) ⊗ Q^{\mathrm{deg}}(S_n)`. -/
def spacetimeFESpaceW (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ) :
    Submodule ℝ (ℝ → EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {w | (∀ t x, (t ∉ Set.Icc 0 T ∨ x ∉ boxDomain a b) → w t x = 0) ∧
    ∀ (m : Fin N_T) (n : (r : Fin d) → Fin (M r)),
      ∃ p ∈ spacetimeCoordPolySubmodule deg (fun _ ↦ deg),
        ∀ t ∈ partCoordCell 0 T N_T m, ∀ x ∈ partSpaceCell a b M n, w t x = p t x}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ _ _ ↦ rfl⟩⟩
  add_mem' {w₁ w₂} hw₁ hw₂ := ⟨fun t x h ↦ by simp [hw₁.1 t x h, hw₂.1 t x h], fun m n ↦ by
    obtain ⟨p₁, hp₁, heq₁⟩ := hw₁.2 m n; obtain ⟨p₂, hp₂, heq₂⟩ := hw₂.2 m n
    exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂,
      fun t ht x hx ↦ by simp [heq₁ t ht x hx, heq₂ t ht x hx]⟩⟩
  smul_mem' c {w} hw := ⟨fun t x h ↦ by simp [hw.1 t x h], fun m n ↦ by
    obtain ⟨p, hp, heq⟩ := hw.2 m n
    exact ⟨c • p, Submodule.smul_mem _ c hp, fun t ht x hx ↦ by simp [heq t ht x hx]⟩⟩

@[simp, grind =] theorem mem_spacetimeFESpaceW_iff {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ}
    {M : Fin d → ℕ} {deg : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    w ∈ spacetimeFESpaceW T a b N_T M deg ↔
      (∀ t x, (t ∉ Set.Icc 0 T ∨ x ∉ boxDomain a b) → w t x = 0) ∧
      ∀ (m : Fin N_T) (n : (r : Fin d) → Fin (M r)),
        ∃ p ∈ spacetimeCoordPolySubmodule deg (fun _ ↦ deg),
          ∀ t ∈ partCoordCell 0 T N_T m, ∀ x ∈ partSpaceCell a b M n, w t x = p t x := by rfl

/-- Discontinuous spatial finite element space `M_h^{\mathrm{deg}}` of functions vanishing outside
`boxDomain a b` whose restriction to every partitioned spatial cell `partSpaceCell a b M n` belongs
to `Q^{\mathrm{deg}}(S_n)`. -/
def spatialFESpaceM (a b : Fin d → ℝ) (M : Fin d → ℕ) (deg : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {μ | (∀ x ∉ boxDomain a b, μ x = 0) ∧
    ∀ n : (r : Fin d) → Fin (M r),
      ∃ p ∈ FiniteElement.coordPolySubmodule (fun _ ↦ deg),
        ∀ x ∈ partSpaceCell a b M n, μ x = p x}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' {μ₁ μ₂} h₁ h₂ := ⟨fun x hx ↦ by simp [h₁.1 x hx, h₂.1 x hx], fun n ↦ by
    obtain ⟨p₁, hp₁, heq₁⟩ := h₁.2 n; obtain ⟨p₂, hp₂, heq₂⟩ := h₂.2 n
    exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁ hp₂, fun x hx ↦ by simp [heq₁ x hx, heq₂ x hx]⟩⟩
  smul_mem' c {μ} h := ⟨fun x hx ↦ by simp [h.1 x hx], fun n ↦ by
    obtain ⟨p, hp, heq⟩ := h.2 n
    exact ⟨c • p, Submodule.smul_mem _ c hp, fun x hx ↦ by simp [heq x hx]⟩⟩

@[simp, grind =] theorem mem_spatialFESpaceM_iff {a b : Fin d → ℝ} {M : Fin d → ℕ} {deg : ℕ}
    {μ : EuclideanSpace ℝ (Fin d) → ℝ} :
    μ ∈ spatialFESpaceM a b M deg ↔
      (∀ x ∉ boxDomain a b, μ x = 0) ∧
      ∀ n : (r : Fin d) → Fin (M r),
        ∃ p ∈ FiniteElement.coordPolySubmodule (fun _ ↦ deg),
          ∀ x ∈ partSpaceCell a b M n, μ x = p x := by rfl

/-- Every `μ ∈ spatialFESpaceM a b M deg` belongs to `L^2(\mathrm{boxDomain}(a, b))` when `a ≤ b`
and `∀ r, 1 ≤ M r`. -/
theorem memLp_two_of_mem_spatialFESpaceM {a b : Fin d → ℝ} {M : Fin d → ℕ} {deg : ℕ}
    (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r) {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ : μ ∈ spatialFESpaceM a b M deg) :
    MemLp μ 2 (volume.restrict (boxDomain a b)) := by
  have : IsFiniteMeasure (volume.restrict (boxDomain a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_boxDomain hab]; exact ENNReal.ofReal_lt_top⟩
  choose P hP heqP using hμ.2
  exact memLp_of_disjoint_cover (isCompact_boxDomain a b) (measurableSet_boxDomain a b)
    (measurableSet_partSpaceCell a b M) (pairwise_disjoint_partSpaceCell hab)
    (iUnion_partSpaceCell_eq_boxDomain hab hM) hμ.1
    (fun n ↦ (FiniteElement.contDiff_of_mem_coordPolySubmodule (hP n)).continuous) heqP

/-- Every `w ∈ spacetimeFESpaceW T a b N_T M deg` belongs to
`L^2([0, T] × \mathrm{boxDomain}(a, b))` when `0 ≤ T`, `1 ≤ N_T`, `a ≤ b`, and `∀ r, 1 ≤ M r`. -/
theorem memLp_two_of_mem_spacetimeFESpaceW {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ}
    {deg : ℕ} (hT : 0 ≤ T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r ≤ b r) (hM : ∀ r, 1 ≤ M r)
    {w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hw : w ∈ spacetimeFESpaceW T a b N_T M deg) :
    MemLp (Function.uncurry w) 2 (volume.restrict (Set.Icc 0 T ×ˢ boxDomain a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T ×ˢ boxDomain a b)) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, volume_boxDomain hab]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  let CellIdx := Fin N_T × ((r : Fin d) → Fin (M r))
  choose P hP heqP using fun idx : CellIdx ↦ hw.2 idx.1 idx.2
  refine memLp_of_disjoint_cover (isCompact_Icc.prod (isCompact_boxDomain a b))
    (measurableSet_Icc.prod (measurableSet_boxDomain a b))
    (fun idx : CellIdx ↦ (measurableSet_partCoordCell 0 T N_T idx.1).prod
      (measurableSet_partSpaceCell a b M idx.2))
    (fun i j hij ↦ ?_) ?_
    (fun ⟨t, x⟩ hmem ↦ hw.1 t x (by rwa [Set.mem_prod, not_and_or] at hmem))
    (fun idx ↦ (contDiff_uncurry_of_mem_spacetimeCoordPolySubmodule (hP idx)).continuous)
    (fun idx ⟨t, x⟩ ⟨ht, hx⟩ ↦ heqP idx t ht x hx)
  · dsimp only; rw [Set.disjoint_left]; rintro ⟨t, x⟩ ⟨hti, hxi⟩ ⟨htj, hxj⟩
    by_cases h1 : i.1 = j.1
    · exact Set.disjoint_left.mp
        (pairwise_disjoint_partSpaceCell hab fun h2 ↦ hij (Prod.ext h1 h2)) hxi hxj
    · exact Set.disjoint_left.mp (pairwise_disjoint_partCoordCell hT h1) hti htj
  · ext ⟨t, x⟩; simp only [Set.mem_iUnion, Set.mem_prod]
    rw [← iUnion_partCoordCell_eq_Icc hT hNT, ← iUnion_partSpaceCell_eq_boxDomain hab hM,
      Set.mem_iUnion, Set.mem_iUnion]
    exact ⟨fun ⟨idx, h1, h2⟩ ↦ ⟨⟨idx.1, h1⟩, ⟨idx.2, h2⟩⟩,
      fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨(m, n), hm, hn⟩⟩

end FiniteElementSpaces

end Papers.arxiv_2404_01586
