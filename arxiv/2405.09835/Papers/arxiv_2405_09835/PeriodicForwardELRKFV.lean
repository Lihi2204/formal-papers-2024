module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Chen, Joseph Nakao, Jing-Mei Qiu,
   Yang Yang, "A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for
   scalar nonlinear conservation laws", arXiv:2405.09835, https://arxiv.org/abs/2405.09835.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09835.ForwardELRKFV

import Mathlib.Topology.Algebra.Polynomial

/-!
# End-to-End Periodic Forward EL-RK-FV Algorithms, 2D Splitting, and Non-Vacuity

Formalization of the end-to-end 1D periodic forward Eulerian–Lagrangian Runge–Kutta finite volume
(EL-RK-FV) algorithms (`RK1`, `SSP-RK2` with WENO-AO3/ENO3, `SSP-RK3` with WENO-AO3/ENO3),
intended-domain post-merging exactness (`periodicPostMergingBlocks_eq_raw`), periodic conservation
and constant-state preservation in 1D and 2D Strang splitting, and a 12-cell periodic Burgers
shock–rarefaction non-vacuity witness for Jiajie Chen, Joseph Nakao, Jing-Mei Qiu, and Yang Yang,
*A high-order Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for scalar nonlinear
conservation laws* (`arXiv:2405.09835`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2405_09835`:

- **Periodic block extensions & operators**: `periodicize1D`, `isPeriodicMergedWith`,
  `periodicRawBlocks`, `blockMovingWidth`, `periodicPostMergingBlocks`, `periodicBlockAt`,
  `movingBlockNode`, `polyInterfaceFlux`, `blockInitMass`, `projectCellPoly`,
  `forwardELRKFVStepWith`, `forwardELRKFV1Step`, `forwardELRKFV2WenoStep`,
  `forwardELRKFV2EnoStep`, `forwardELRKFV3WenoStep`, `forwardELRKFV3EnoStep`.
- **Intended-domain post-merging exactness**: `periodicPostMergingBlocks_eq_raw`.
- **1D & 2D conservation, periodicity, and constant-state preservation**:
  `forwardELRKFV1Step_properties`, `forwardELRKFV2WenoStep_properties`,
  `forwardELRKFV2EnoStep_properties`, `forwardELRKFV3WenoStep_properties`,
  `forwardELRKFV3EnoStep_properties`, `fv2DStrangStep_forwardELRKFV_conservation_and_const`.
- **Shock–rarefaction non-vacuity witness**: `burgersPeriodic12ShockProfile`,
  `burgersPeriodic12Shock_nonvacuity`.

## Source correspondence

- `sec_ELRKFV_forward.tex` (Algorithms 1 & 2, Section 3.3):
  `periodicize1D`–`forwardELRKFV3EnoStep`, `periodicPostMergingBlocks_eq_raw`,
  `forwardELRKFV1Step_properties`–`forwardELRKFV3EnoStep_properties`,
  `fv2DStrangStep_forwardELRKFV_conservation_and_const`.
- `sec_numerics.tex` (Examples 4.2 & 4.3):
  `burgersPeriodic12ShockProfile`, `burgersPeriodic12Shock_nonvacuity`.

## Formalization notes

See `README.md#formalization-notes` for notes on source repairs proved in earlier modules.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2405_09835

open NumericalAnalysis NumericalAnalysis.FiniteVolume

section PeriodicForwardELRKFV
/-- Periodic extension `u (1 + (i - 1) % N)` of a uniform finite-volume profile on `1 .. N`. -/
def periodicize1D (N : ℕ) (u : ℤ → ℝ) (i : ℤ) : ℝ := u (1 + (i - 1) % (N : ℤ))
theorem periodicize1D_def (N : ℕ) (u : ℤ → ℝ) (i : ℤ) :
    periodicize1D N u i = u (1 + (i - 1) % (N : ℤ)) := rfl
theorem periodicize1D_const (N : ℕ) (c : ℝ) : periodicize1D N (fun _ ↦ c) = fun _ ↦ c := rfl
private lemma periodicize1D_periodic (N : ℕ) (u : ℤ → ℝ) (i : ℤ) :
    periodicize1D N u (i + (N : ℤ)) = periodicize1D N u i := by
  rw [periodicize1D_def, periodicize1D_def, show i + (N : ℤ) - 1 = (i - 1) + (N : ℤ) by ring,
    Int.add_emod_right]
private lemma periodicize1D_eq_on_Icc {N : ℕ} {i : ℤ} (hi : i ∈ Finset.Icc 1 (N : ℤ))
    (u : ℤ → ℝ) : periodicize1D N u i = u i := by
  rw [Finset.mem_Icc] at hi
  rw [periodicize1D_def, Int.emod_eq_of_lt (by omega) (by omega), show 1 + (i - 1) = i by ring]
private lemma periodicize1D_of_periodic {N : ℕ} {u : ℤ → ℝ}
    (hu : ∀ i, u (i + (N : ℤ)) = u i) : periodicize1D N u = u := by
  have hz : ∀ k q : ℤ, u (k + q * (N : ℤ)) = u k := fun k q ↦ by
    simpa using xStar_add_zsmul (L := 0) (by simpa using hu) k q
  ext i; rw [periodicize1D_def]
  have hdiv := Int.emod_add_mul_ediv (i - 1) (N : ℤ)
  have hidx : (1 + (i - 1) % (N : ℤ)) + ((i - 1) / (N : ℤ)) * (N : ℤ) = i := by
    linarith [mul_comm (N : ℤ) ((i - 1) / (N : ℤ))]
  have h := hz (1 + (i - 1) % (N : ℤ)) ((i - 1) / (N : ℤ)); rw [hidx] at h; exact h.symm
private lemma sum_Icc_periodic_int {N : ℕ} {g : ℤ → ℝ} (hN : 1 ≤ N)
    (hg : ∀ i, g (i + (N : ℤ)) = g i) (l₀ : ℤ) :
    ∑ i ∈ Finset.Icc l₀ (l₀ + (N : ℤ) - 1), g i = ∑ i ∈ Finset.Icc 1 (N : ℤ), g i := by
  have hstep : ∀ a : ℤ,
      ∑ i ∈ Finset.Icc (a + 1) (a + (N : ℤ)), g i = ∑ i ∈ Finset.Icc a (a + (N : ℤ) - 1), g i := by
    intro a
    have hs1 : ∑ i ∈ Finset.Icc a (a + (N : ℤ)), g i =
        g a + ∑ i ∈ Finset.Icc (a + 1) (a + (N : ℤ)), g i := by
      rw [show Finset.Icc a (a + (N : ℤ)) = insert a (Finset.Icc (a + 1) (a + (N : ℤ))) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hs2 : ∑ i ∈ Finset.Icc a (a + (N : ℤ)), g i =
        g (a + (N : ℤ)) + ∑ i ∈ Finset.Icc a (a + (N : ℤ) - 1), g i := by
      rw [show Finset.Icc a (a + (N : ℤ)) =
          insert (a + (N : ℤ)) (Finset.Icc a (a + (N : ℤ) - 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    linarith [hg a]
  suffices hd : ∀ d : ℤ, ∑ i ∈ Finset.Icc (1 + d) (1 + d + (N : ℤ) - 1), g i =
      ∑ i ∈ Finset.Icc 1 (N : ℤ), g i by
    rw [← hd (l₀ - 1)]; congr 1; ext x; simp only [Finset.mem_Icc]; omega
  intro d; induction d using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show 1 + ((n : ℤ) + 1) = (1 + (n : ℤ)) + 1 by ring,
      show (1 + (n : ℤ)) + 1 + (N : ℤ) - 1 = (1 + (n : ℤ)) + (N : ℤ) by ring, hstep, ih]
  | pred n ih =>
    rw [← ih, ← hstep (1 + (-(n : ℤ) - 1))]; congr 1; ext x; simp only [Finset.mem_Icc]; omega
/-- Periodic merged-interface predicate induced by `+ q * N` extension of
`effectiveTroubledCellsWith (periodicize1D N u) θ 1 N`. -/
def isPeriodicMergedWith (N : ℕ) (a b θ : ℝ) (u : ℤ → ℝ) (k : ℤ) : Prop :=
  ∃ j ∈ Finset.Icc (k - 2) (k + 3),
    (1 + (j - 1) % (N : ℤ)) ∈ effectiveTroubledCellsWith (periodicize1D N u) θ 1 N ∧
    k ∈ influenceRegionWith (periodicize1D N u) θ a b j ∧
    (k + 1) ∈ influenceRegionWith (periodicize1D N u) θ a b j
theorem isPeriodicMergedWith_def (N : ℕ) (a b θ : ℝ) (u : ℤ → ℝ) (k : ℤ) :
    isPeriodicMergedWith N a b θ u k = (∃ j ∈ Finset.Icc (k - 2) (k + 3),
      (1 + (j - 1) % (N : ℤ)) ∈ effectiveTroubledCellsWith (periodicize1D N u) θ 1 N ∧
      k ∈ influenceRegionWith (periodicize1D N u) θ a b j ∧
      (k + 1) ∈ influenceRegionWith (periodicize1D N u) θ a b j) := rfl
/-- Raw post-merging periodic block partition of one `N`-cell period. -/
noncomputable def periodicRawBlocks (N : ℕ) (a b θ : ℝ) (u : ℤ → ℝ) : List (ℤ × ℤ) := by
  classical
  let S := (Finset.Icc 0 ((N : ℤ) - 1)).filter (fun k ↦ ¬ isPeriodicMergedWith N a b θ u k)
  exact if h : S.Nonempty then
    partitionByMergedInterfaces (isPeriodicMergedWith N a b θ u) (S.min' h + 1) (N - 1)
  else [(1, (N : ℤ))]
theorem periodicRawBlocks_def (N : ℕ) (a b θ : ℝ) (u : ℤ → ℝ) :
    periodicRawBlocks N a b θ u = by
      classical
      let S := (Finset.Icc 0 ((N : ℤ) - 1)).filter (fun k ↦ ¬ isPeriodicMergedWith N a b θ u k)
      exact if h : S.Nonempty then
        partitionByMergedInterfaces (isPeriodicMergedWith N a b θ u) (S.min' h + 1) (N - 1)
      else [(1, (N : ℤ))] := rfl
/-- Moving block width `(x_{r+1/2} + ν_{r+1/2} τ) - (x_{l-1/2} + ν_{l-1/2} τ)` for Burgers' flux. -/
noncomputable def blockMovingWidth (dx τ : ℝ) (v : ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (cellRightEdge dx p.2 + (v p.2 + v (p.2 + 1)) / 2 * τ) -
    (cellLeftEdge dx p.1 + (v (p.1 - 1) + v p.1) / 2 * τ)
theorem blockMovingWidth_def (dx τ : ℝ) (v : ℤ → ℝ) (p : ℤ × ℤ) :
    blockMovingWidth dx τ v p = (cellRightEdge dx p.2 + (v p.2 + v (p.2 + 1)) / 2 * τ) -
      (cellLeftEdge dx p.1 + (v (p.1 - 1) + v p.1) / 2 * τ) := rfl
/-- Post-merging periodic block partition, merging into `[(1, N)]` only if an out-of-domain input
violates positive moving width at `dt / 2` or `dt`. -/
noncomputable def periodicPostMergingBlocks (N : ℕ) (a b θ dx dt : ℝ) (u : ℤ → ℝ) :
    List (ℤ × ℤ) := by
  classical
  let v := periodicize1D N u; let raw := periodicRawBlocks N a b θ u
  exact if ∀ p ∈ raw, 0 < blockMovingWidth dx (dt / 2) v p ∧ 0 < blockMovingWidth dx dt v p
    then raw else [(1, (N : ℤ))]
theorem periodicPostMergingBlocks_def (N : ℕ) (a b θ dx dt : ℝ) (u : ℤ → ℝ) :
    periodicPostMergingBlocks N a b θ dx dt u = by
      classical
      let v := periodicize1D N u; let raw := periodicRawBlocks N a b θ u
      exact if ∀ p ∈ raw, 0 < blockMovingWidth dx (dt / 2) v p ∧ 0 < blockMovingWidth dx dt v p
        then raw else [(1, (N : ℤ))] := rfl
/-- Doubly-infinite `ℤ`-indexed extension of a single-period block list `blocks`. -/
def periodicBlockAt (N : ℕ) (blocks : List (ℤ × ℤ)) (k : ℤ) : ℤ × ℤ :=
  let M : ℤ := blocks.length; let p := blocks.getD (k % M).toNat (1, 1)
  (p.1 + (k / M) * (N : ℤ), p.2 + (k / M) * (N : ℤ))
theorem periodicBlockAt_def (N : ℕ) (blocks : List (ℤ × ℤ)) (k : ℤ) :
    periodicBlockAt N blocks k = (let M : ℤ := blocks.length
      let p := blocks.getD (k % M).toNat (1, 1)
      (p.1 + (k / M) * (N : ℤ), p.2 + (k / M) * (N : ℤ))) := rfl
/-- Moving left interface position $x_{l_k - 1/2} + \nu_{l_k - 1/2}\tau$ of periodic block `k`. -/
noncomputable def movingBlockNode (N : ℕ) (dx τ : ℝ) (v : ℤ → ℝ) (blocks : List (ℤ × ℤ))
    (k : ℤ) : ℝ :=
  let l := (periodicBlockAt N blocks k).1; cellLeftEdge dx l + (v (l - 1) + v l) / 2 * τ
theorem movingBlockNode_def (N : ℕ) (dx τ : ℝ) (v : ℤ → ℝ) (blocks : List (ℤ × ℤ)) (k : ℤ) :
    movingBlockNode N dx τ v blocks k = (let l := (periodicBlockAt N blocks k).1
      cellLeftEdge dx l + (v (l - 1) + v l) / 2 * τ) := rfl
/-- Modified Lax–Friedrichs Burgers interface flux from cell-polynomial traces at $\pm 1/2$. -/
noncomputable def polyInterfaceFlux (poly : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → Polynomial ℝ)
    (α : ℝ) (νR xG uG : ℤ → ℝ) (k : ℤ) : ℝ :=
  modifiedLaxFriedrichsFlux α burgersFlux (νR k)
    ((poly xG uG k).eval (1 / 2)) ((poly xG uG (k + 1)).eval (-1 / 2))
theorem polyInterfaceFlux_def (poly : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → Polynomial ℝ)
    (α : ℝ) (νR xG uG : ℤ → ℝ) (k : ℤ) :
    polyInterfaceFlux poly α νR xG uG k = modifiedLaxFriedrichsFlux α burgersFlux (νR k)
      ((poly xG uG k).eval (1 / 2)) ((poly xG uG (k + 1)).eval (-1 / 2)) := rfl
/-- Initial discrete mass on periodic post-merging block `k`. -/
noncomputable def blockInitMass (N : ℕ) (dx : ℝ) (v : ℤ → ℝ) (blks : List (ℤ × ℤ)) (k : ℤ) : ℝ :=
  let p := periodicBlockAt N blks k; ((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg v p.1 p.2
theorem blockInitMass_def (N : ℕ) (dx : ℝ) (v : ℤ → ℝ) (blks : List (ℤ × ℤ)) (k : ℤ) :
    blockInitMass N dx v blks k = (let p := periodicBlockAt N blks k
      ((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg v p.1 p.2) := rfl
/-- Periodic $L^2$ projection of local-coordinate cell polynomials `poly xStar uFinal` onto
`I_j`. -/
noncomputable def projectCellPoly (poly : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → Polynomial ℝ)
    (M N : ℕ) (dx : ℝ) (xStar uFinal : ℤ → ℝ) (j : ℤ) : ℝ :=
  periodicMeshProj M N dx xStar
    (fun k x ↦ evalCellPoly ((xStar k + xStar (k + 1)) / 2) (meshCellWidth xStar k)
      (poly xStar uFinal k) x) j
theorem projectCellPoly_def (poly : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → Polynomial ℝ)
    (M N : ℕ) (dx : ℝ) (xStar uFinal : ℤ → ℝ) (j : ℤ) :
    projectCellPoly poly M N dx xStar uFinal j = periodicMeshProj M N dx xStar
      (fun k x ↦ evalCellPoly ((xStar k + xStar (k + 1)) / 2) (meshCellWidth xStar k)
        (poly xStar uFinal k) x) j := rfl
/-- Unified periodic forward EL-RK-FV step operator of temporal stage index `rkOrder : Fin 3`
(`0` = RK1, `1` = SSP-RK2, `2` = SSP-RK3) and spatial polynomial reconstructor `poly`. -/
noncomputable def forwardELRKFVStepWith (rkOrder : Fin 3)
    (poly : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → Polynomial ℝ)
    (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  let v := periodicize1D N u
  let θ := if rkOrder = 0 then 2 / elGlobalLambda a b else 1 / elGlobalLambda a b
  let blks := periodicPostMergingBlocks N a b θ dx dt u
  let F0B := fun k ↦ polyInterfaceFlux poly α (fun i ↦ (v i + v (i + 1)) / 2) (cellLeftEdge dx) v
    (periodicBlockAt N blks k).2
  let xStar := movingBlockNode N dx dt v blks
  let xHalf := movingBlockNode N dx (dt / 2) v blks
  let νBlk := fun k ↦ let r := (periodicBlockAt N blks k).2; (v r + v (r + 1)) / 2
  let m0 := blockInitMass N dx v blks
  let u1 := fun k ↦ forwardEulerCellMass (m0 k) dt F0B k k / meshCellWidth xStar k
  let F1B := polyInterfaceFlux poly α νBlk xStar u1
  let u2 := fun k ↦ sspRK2CellMassShuOsher (m0 k) dt F0B F1B k k / meshCellWidth xStar k
  let u2St := fun k ↦ sspRK3Stage2CellMassShuOsher (m0 k) dt F0B F1B k k / meshCellWidth xHalf k
  let F2B := polyInterfaceFlux poly α νBlk xHalf u2St
  let u3 := fun k ↦ sspRK3CellMassShuOsher (m0 k) dt F0B F1B F2B k k / meshCellWidth xStar k
  let uOut := match rkOrder with | ⟨0, _⟩ => u1 | ⟨1, _⟩ => u2 | ⟨2, _⟩ => u3
  projectCellPoly poly blks.length N dx xStar uOut j
theorem forwardELRKFVStepWith_def (rkOrder : Fin 3)
    (poly : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → Polynomial ℝ)
    (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    forwardELRKFVStepWith rkOrder poly N a b α dx dt u j = (let v := periodicize1D N u
      let θ := if rkOrder = 0 then 2 / elGlobalLambda a b else 1 / elGlobalLambda a b
      let blks := periodicPostMergingBlocks N a b θ dx dt u
      let F0B := fun k ↦ polyInterfaceFlux poly α (fun i ↦ (v i + v (i + 1)) / 2)
        (cellLeftEdge dx) v (periodicBlockAt N blks k).2
      let xStar := movingBlockNode N dx dt v blks
      let xHalf := movingBlockNode N dx (dt / 2) v blks
      let νBlk := fun k ↦ let r := (periodicBlockAt N blks k).2; (v r + v (r + 1)) / 2
      let m0 := blockInitMass N dx v blks
      let u1 := fun k ↦ forwardEulerCellMass (m0 k) dt F0B k k / meshCellWidth xStar k
      let F1B := polyInterfaceFlux poly α νBlk xStar u1
      let u2 := fun k ↦ sspRK2CellMassShuOsher (m0 k) dt F0B F1B k k / meshCellWidth xStar k
      let u2St := fun k ↦ sspRK3Stage2CellMassShuOsher (m0 k) dt F0B F1B k k / meshCellWidth xHalf k
      let F2B := polyInterfaceFlux poly α νBlk xHalf u2St
      let u3 := fun k ↦ sspRK3CellMassShuOsher (m0 k) dt F0B F1B F2B k k / meshCellWidth xStar k
      let uOut := match rkOrder with | ⟨0, _⟩ => u1 | ⟨1, _⟩ => u2 | ⟨2, _⟩ => u3
      projectCellPoly poly blks.length N dx xStar uOut j) := rfl
/-- First-order periodic forward EL-RK-FV step operator for 1D Burgers' equation. -/
noncomputable def forwardELRKFV1Step (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) : ℤ → ℝ :=
  forwardELRKFVStepWith 0 (fun _ w k ↦ Polynomial.C (w k)) N a b α dx dt u
/-- Second-order SSP-RK2 periodic forward EL-RK-FV step operator with WENO-AO3 reconstruction. -/
noncomputable def forwardELRKFV2WenoStep (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) : ℤ → ℝ :=
  forwardELRKFVStepWith 1 (wenoAO3MeshPoly wenoAO3DefaultEps) N a b α dx dt u
/-- Second-order SSP-RK2 periodic forward EL-RK-FV step operator with ENO3 reconstruction. -/
noncomputable def forwardELRKFV2EnoStep (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) : ℤ → ℝ :=
  forwardELRKFVStepWith 1 eno3MeshPoly N a b α dx dt u
/-- Third-order SSP-RK3 periodic forward EL-RK-FV step operator with WENO-AO3 reconstruction. -/
noncomputable def forwardELRKFV3WenoStep (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) : ℤ → ℝ :=
  forwardELRKFVStepWith 2 (wenoAO3MeshPoly wenoAO3DefaultEps) N a b α dx dt u
/-- Third-order SSP-RK3 periodic forward EL-RK-FV step operator with ENO3 reconstruction. -/
noncomputable def forwardELRKFV3EnoStep (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) : ℤ → ℝ :=
  forwardELRKFVStepWith 2 eno3MeshPoly N a b α dx dt u
theorem forwardELRKFV1Step_def (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) :
    forwardELRKFV1Step N a b α dx dt u =
      forwardELRKFVStepWith 0 (fun _ w k ↦ Polynomial.C (w k)) N a b α dx dt u := rfl
theorem forwardELRKFV2WenoStep_def (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) :
    forwardELRKFV2WenoStep N a b α dx dt u =
      forwardELRKFVStepWith 1 (wenoAO3MeshPoly wenoAO3DefaultEps) N a b α dx dt u := rfl
theorem forwardELRKFV2EnoStep_def (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) :
    forwardELRKFV2EnoStep N a b α dx dt u =
      forwardELRKFVStepWith 1 eno3MeshPoly N a b α dx dt u := rfl
theorem forwardELRKFV3WenoStep_def (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) :
    forwardELRKFV3WenoStep N a b α dx dt u =
      forwardELRKFVStepWith 2 (wenoAO3MeshPoly wenoAO3DefaultEps) N a b α dx dt u := rfl
theorem forwardELRKFV3EnoStep_def (N : ℕ) (a b α dx dt : ℝ) (u : ℤ → ℝ) :
    forwardELRKFV3EnoStep N a b α dx dt u =
      forwardELRKFVStepWith 2 eno3MeshPoly N a b α dx dt u := rfl

private lemma list_getD_eq_getElem_of_lt {α : Type*} (L : List α) {n : ℕ} (hn : n < L.length)
    (d : α) : L.getD n d = L[n] := by
  induction L generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ m => simpa using ih (by simpa using hn)
private lemma partition_last_snd (isM : ℤ → Prop) [DecidablePred isM] (a : ℤ) (n : ℕ) :
    ((partitionByMergedInterfaces isM a n).getD
      ((partitionByMergedInterfaces isM a n).length - 1) (1, 1)).2 = a + (n : ℤ) := by
  induction n generalizing a with
  | zero => simp [partitionByMergedInterfaces_zero]
  | succ m ih =>
    obtain ⟨r₁, rest, htail, _, _⟩ := exists_cons_partitionByMergedInterfaces isM (a + 1) m
    have hih := ih (a + 1); rw [htail] at hih
    rw [partitionByMergedInterfaces_def]; dsimp only; rw [htail]
    by_cases hm : isM a
    · rw [ite_eq_left hm]
      cases rest with
      | nil => simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero] at hih ⊢; omega
      | cons q qs =>
        simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ] at hih ⊢
        omega
    · rw [ite_eq_right hm]
      simp only [List.length_cons, Nat.add_sub_cancel, List.getD_cons_succ] at hih ⊢
      omega
private def IsPeriodicBlockPartition (N : ℕ) (v : ℤ → ℝ) (dx : ℝ) (blks : List (ℤ × ℤ)) : Prop :=
  1 ≤ blks.length ∧ (∀ p ∈ blks, p.1 ≤ p.2) ∧
    (∃ l₀ : ℤ, (blks.getD 0 (1, 1)).1 = l₀ ∧
      (blks.getD (blks.length - 1) (1, 1)).2 = l₀ + (N : ℤ) - 1) ∧
    (∀ r : ℕ, r + 1 < blks.length → (blks.getD r (1, 1)).2 + 1 = (blks.getD (r + 1) (1, 1)).1) ∧
    (blks.map (fun p ↦ ((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg v p.1 p.2)).sum =
      ∑ i ∈ Finset.Icc 1 (N : ℤ), dx * v i
private lemma isPeriodicBlockPartition_singleton {N : ℕ} (hN : 1 ≤ N) (v : ℤ → ℝ) (dx : ℝ) :
    IsPeriodicBlockPartition N v dx [(1, (N : ℤ))] := by
  have h1N : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  refine ⟨by simp, fun p hp ↦ ?_, ⟨1, by simp, by simp⟩, fun r hr ↦ by simp at hr, ?_⟩
  · rw [List.mem_singleton] at hp; subst hp; exact h1N
  · simp only [List.map_singleton, List.sum_singleton]; exact mergedCellMass_eq_sum v dx h1N
private lemma isPeriodicBlockPartition_partition (isM : ℤ → Prop) [DecidablePred isM]
    {N : ℕ} (hN : 1 ≤ N) {v : ℤ → ℝ} (hv : ∀ i, v (i + (N : ℤ)) = v i) (dx : ℝ) (l₀ : ℤ) :
    IsPeriodicBlockPartition N v dx (partitionByMergedInterfaces isM l₀ (N - 1)) := by
  obtain ⟨r₁, rest, hcons, _⟩ := exists_cons_partitionByMergedInterfaces isM l₀ (N - 1)
  obtain ⟨hmem, hchain⟩ := partitionByMergedInterfaces_invariants isM l₀ (N - 1)
  refine ⟨by rw [hcons]; simp, fun p hp ↦ (hmem p hp).1, ⟨l₀, by rw [hcons]; simp, ?_⟩,
    fun r hr ↦ ?_, ?_⟩
  · have hlast := partition_last_snd isM l₀ (N - 1)
    have hcast : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    rwa [hcast, ← add_sub_assoc] at hlast
  · have hc := List.isChain_iff_getElem.mp hchain r hr
    rw [list_getD_eq_getElem_of_lt _ (by omega), list_getD_eq_getElem_of_lt _ hr]; exact hc.1
  · rw [sum_partitionByMergedInterfaces_mass, show l₀ + ((N - 1 : ℕ) : ℤ) = l₀ + (N : ℤ) - 1
      by omega]
    exact sum_Icc_periodic_int hN (fun i ↦ by rw [hv]) l₀
private lemma isPeriodicBlockPartition_raw {N : ℕ} (hN : 1 ≤ N) (a b θ dx : ℝ) (u : ℤ → ℝ) :
    IsPeriodicBlockPartition N (periodicize1D N u) dx (periodicRawBlocks N a b θ u) := by
  classical
  rw [periodicRawBlocks_def]; dsimp only
  split_ifs with h
  · exact isPeriodicBlockPartition_partition _ hN (periodicize1D_periodic N u) dx _
  · exact isPeriodicBlockPartition_singleton hN _ dx
private lemma blockMovingWidth_full_period {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx)
    (τ : ℝ) {v : ℤ → ℝ} (hv : ∀ i, v (i + (N : ℤ)) = v i) :
    blockMovingWidth dx τ v (1, (N : ℤ)) = (N : ℝ) * dx ∧
      0 < blockMovingWidth dx τ v (1, (N : ℤ)) := by
  have hv0 : v (N : ℤ) = v 0 := by simpa using hv 0
  have hv1 : v ((N : ℤ) + 1) = v 1 := by rw [add_comm]; exact hv 1
  have heq : blockMovingWidth dx τ v (1, (N : ℤ)) = (N : ℝ) * dx := by
    rw [blockMovingWidth_def]; dsimp only
    rw [hv0, hv1, cellRightEdge_def, cellLeftEdge_def]; push_cast; ring
  exact ⟨heq, heq ▸ mul_pos (by exact_mod_cast hN) hdx⟩
private lemma periodicPostMergingBlocks_props {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx)
    (a b θ dt : ℝ) (u : ℤ → ℝ) :
    let v := periodicize1D N u
    let blks := periodicPostMergingBlocks N a b θ dx dt u
    IsPeriodicBlockPartition N v dx blks ∧
      ∀ p ∈ blks, 0 < blockMovingWidth dx (dt / 2) v p ∧ 0 < blockMovingWidth dx dt v p := by
  intro v blks; have hv := periodicize1D_periodic N u
  dsimp only [blks]; rw [periodicPostMergingBlocks_def]; dsimp only
  split_ifs with hok
  · exact ⟨isPeriodicBlockPartition_raw hN a b θ dx u, hok⟩
  · refine ⟨isPeriodicBlockPartition_singleton hN v dx, fun p hp ↦ ?_⟩
    rw [List.mem_singleton] at hp; subst hp
    exact ⟨(blockMovingWidth_full_period hN hdx (dt / 2) hv).2,
      (blockMovingWidth_full_period hN hdx dt hv).2⟩
private lemma shift_troubled_and_influence {v : ℤ → ℝ} {s : ℤ} (hv : ∀ i, v (i + s) = v i)
    (θ a b : ℝ) (j k : ℤ) :
    (IsTroubledCellWith v θ (j + s) ↔ IsTroubledCellWith v θ j) ∧
      ((k + s) ∈ influenceRegionWith v θ a b (j + s) ↔ k ∈ influenceRegionWith v θ a b j) := by
  have hs : ∀ m : ℤ, v (j + s + m) = v (j + m) := fun m ↦ by
    rw [show j + s + m = (j + m) + s by ring, hv]
  have hs' : ∀ m : ℤ, v (j + s - m) = v (j - m) := fun m ↦ by
    rw [show j + s - m = (j - m) + s by ring, hv]
  have h1 : IsTroubledTypeIWith v θ (j + s) ↔ IsTroubledTypeIWith v θ j := by
    rw [isTroubledTypeIWith_iff, isTroubledTypeIWith_iff, hs' 1, hs 1]
  have h2 : IsTroubledTypeIIWith v θ (j + s) ↔ IsTroubledTypeIIWith v θ j := by
    rw [isTroubledTypeIIWith_iff, isTroubledTypeIIWith_iff, h1, hs' 1, hv, hs 1]
  have h4 : IsTroubledTypeIVWith v θ (j + s) ↔ IsTroubledTypeIVWith v θ j := by
    rw [isTroubledTypeIVWith_iff, isTroubledTypeIVWith_iff, h1, h2, hs' 1, hv]
  have hc2 : IsInfluenceCase2 v a b (j + s) ↔ IsInfluenceCase2 v a b j := by
    rw [isInfluenceCase2_iff, isInfluenceCase2_iff, hs' 1, hv, hs 1, hs 2, hs 3]
  have hc3 : IsInfluenceCase3 v a b (j + s) ↔ IsInfluenceCase3 v a b j := by
    rw [isInfluenceCase3_iff, isInfluenceCase3_iff, hs' 1, hv, hs 1, hs' 2, hs' 3]
  have htr : IsTroubledCellWith v θ (j + s) ↔ IsTroubledCellWith v θ j := by
    rw [isTroubledCellWith_iff_jump, isTroubledCellWith_iff_jump, hs' 1, hs 1, hv]
  have hL : influenceLeftWith v θ a b (j + s) = influenceLeftWith v θ a b j + s := by
    rw [influenceLeftWith_def, influenceLeftWith_def]
    by_cases p4 : IsTroubledTypeIVWith v θ j
    · simp only [h4.mpr p4, p4, ↓reduceIte]; ring
    · by_cases p2 : IsInfluenceCase2 v a b j
      · simp only [mt h4.mp p4, p4, hc2.mpr p2, p2, ↓reduceIte]; ring
      · by_cases p3 : IsInfluenceCase3 v a b j
        · simp only [mt h4.mp p4, p4, mt hc2.mp p2, p2, hc3.mpr p3, p3, ↓reduceIte]; ring
        · simp only [mt h4.mp p4, p4, mt hc2.mp p2, p2, mt hc3.mp p3, p3, ↓reduceIte]; ring
  have hR : influenceRightWith v θ a b (j + s) = influenceRightWith v θ a b j + s := by
    rw [influenceRightWith_def, influenceRightWith_def]
    by_cases p4 : IsTroubledTypeIVWith v θ j
    · simp only [h4.mpr p4, p4, ↓reduceIte]; ring
    · by_cases p2 : IsInfluenceCase2 v a b j
      · simp only [mt h4.mp p4, p4, hc2.mpr p2, p2, ↓reduceIte]; ring
      · by_cases p3 : IsInfluenceCase3 v a b j
        · simp only [mt h4.mp p4, p4, mt hc2.mp p2, p2, hc3.mpr p3, p3, ↓reduceIte]; ring
        · simp only [mt h4.mp p4, p4, mt hc2.mp p2, p2, mt hc3.mp p3, p3, ↓reduceIte]; ring
  refine ⟨htr, ?_⟩
  rw [mem_influenceRegionWith_iff, mem_influenceRegionWith_iff, hL, hR]
  exact ⟨fun ⟨hl, hr⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hl, hr⟩ ↦ ⟨by omega, by omega⟩⟩
/-- Intended-domain post-merging exactness: when `1 ≤ N`, `b < a`, `∀ i, b ≤ u i ∧ u i ≤ a`,
`0 < dx`, `0 ≤ dt < elGlobalLambda a b * dx`, and `θ ≤ 2 / elGlobalLambda a b`, every block of
`periodicRawBlocks N a b θ u` already has strictly positive moving width at `dt / 2` and `dt`, so
`periodicPostMergingBlocks N a b θ dx dt u = periodicRawBlocks N a b θ u`. -/
theorem periodicPostMergingBlocks_eq_raw {N : ℕ} (hN : 1 ≤ N) {a b θ dx dt : ℝ} {u : ℤ → ℝ}
    (hab : b < a) (hu : ∀ i, b ≤ u i ∧ u i ≤ a) (hdx : 0 < dx) (hdt0 : 0 ≤ dt)
    (hdt : dt < elGlobalLambda a b * dx) (hθ : θ ≤ 2 / elGlobalLambda a b) :
    (∀ p ∈ periodicRawBlocks N a b θ u,
        0 < blockMovingWidth dx (dt / 2) (periodicize1D N u) p ∧
          0 < blockMovingWidth dx dt (periodicize1D N u) p) ∧
      periodicPostMergingBlocks N a b θ dx dt u = periodicRawBlocks N a b θ u := by
  classical
  set v := periodicize1D N u
  have hv_per := periodicize1D_periodic N u
  have hv_bd : ∀ i, b ≤ v i ∧ v i ≤ a := fun i ↦ hu _
  have hraw_pos : ∀ {τ : ℝ}, 0 ≤ τ → τ < elGlobalLambda a b * dx →
      ∀ p ∈ periodicRawBlocks N a b θ u, 0 < blockMovingWidth dx τ v p := by
    intro τ hτ0 hτ p hp
    rw [periodicRawBlocks_def] at hp; dsimp only at hp
    split_ifs at hp with hS
    · set S := (Finset.Icc 0 ((N : ℤ) - 1)).filter (fun k ↦ ¬ isPeriodicMergedWith N a b θ u k)
      set k₀ := S.min' hS
      have hk₀_not : ¬ isPeriodicMergedWith N a b θ u k₀ := (Finset.mem_filter.mp (S.min'_mem hS)).2
      have hm_per : ∀ k : ℤ, isPeriodicMergedWith N a b θ u (k + (N : ℤ)) ↔
          isPeriodicMergedWith N a b θ u k := fun k ↦ by
        rw [isPeriodicMergedWith_def, isPeriodicMergedWith_def]
        refine ⟨fun ⟨j', hj', hetc, hk1, hk2⟩ ↦ ⟨j' - (N : ℤ), ?_, ?_, ?_, ?_⟩,
          fun ⟨j, hj, hetc, hk1, hk2⟩ ↦ ⟨j + (N : ℤ), ?_, ?_, ?_, ?_⟩⟩
        · rw [Finset.mem_Icc] at hj' ⊢; omega
        · rwa [show j' - (N : ℤ) - 1 = (j' - 1) - (N : ℤ) by ring, Int.sub_emod_right]
        · have hj_eq : j' = (j' - (N : ℤ)) + (N : ℤ) := by ring
          rw [hj_eq] at hk1; exact ((shift_troubled_and_influence hv_per θ a b _ k).2).mp hk1
        · have hj_eq : j' = (j' - (N : ℤ)) + (N : ℤ) := by ring
          have hk_eq : k + (N : ℤ) + 1 = (k + 1) + (N : ℤ) := by ring
          rw [hj_eq, hk_eq] at hk2
          exact ((shift_troubled_and_influence hv_per θ a b _ (k + 1)).2).mp hk2
        · rw [Finset.mem_Icc] at hj ⊢; omega
        · rwa [show j + (N : ℤ) - 1 = (j - 1) + (N : ℤ) by ring, Int.add_emod_right]
        · exact ((shift_troubled_and_influence hv_per θ a b j k).2).mpr hk1
        · rw [show k + (N : ℤ) + 1 = (k + 1) + (N : ℤ) by ring]
          exact ((shift_troubled_and_influence hv_per θ a b j (k + 1)).2).mpr hk2
      have hR_not : ¬ isPeriodicMergedWith N a b θ u ((k₀ + 1) + ((N - 1 : ℕ) : ℤ)) := by
        rw [show (k₀ + 1) + ((N - 1 : ℕ) : ℤ) = k₀ + (N : ℤ) by omega]
        exact mt (hm_per k₀).mp hk₀_not
      have hL_not : ¬ isPeriodicMergedWith N a b θ u ((k₀ + 1) - 1) := by simpa using hk₀_not
      obtain ⟨hmem, _⟩ := partitionByMergedInterfaces_invariants
        (isPeriodicMergedWith N a b θ u) (k₀ + 1) (N - 1)
      have hout := partitionByMergedInterfaces_outer_unmerged
        (isPeriodicMergedWith N a b θ u) hL_not hR_not p hp
      obtain ⟨hlr, _, _, hint⟩ := hmem p hp
      let etcW := (Finset.Icc (p.1 - 3) (p.2 + 3)).filter
        (fun j ↦ (1 + (j - 1) % (N : ℤ)) ∈ effectiveTroubledCellsWith v θ 1 N)
      have hiff : ∀ k ∈ Finset.Icc (p.1 - 1) p.2,
          isPeriodicMergedWith N a b θ u k ↔ isMergedInterface etcW v θ a b k := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [isPeriodicMergedWith_def, isMergedInterface_iff]
        refine ⟨fun ⟨j, hj, hetc, h1, h2⟩ ↦ ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hj).1],
            by linarith [(Finset.mem_Icc.mp hj).2]⟩, hetc⟩, h1, h2⟩,
          fun ⟨j, hj, h1, h2⟩ ↦ ⟨j, ?_, (Finset.mem_filter.mp hj).2, h1, h2⟩⟩
        obtain ⟨⟨hLj, _⟩, ⟨_, hRj⟩, _⟩ := influenceEndpoints_bounds v θ a b j
        rw [mem_influenceRegionWith_iff] at h1 h2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcov : ∀ i ∈ Finset.Icc p.1 p.2, IsTroubledCellWith v θ i →
          i ∈ etcW ∨ (i - 1) ∈ etcW := fun i hi htr ↦ by
        rw [Finset.mem_Icc] at hi
        set i₀ := 1 + (i - 1) % (N : ℤ); set q := (i - 1) / (N : ℤ)
        have hi_eq : i = i₀ + q * (N : ℤ) := by
          have := Int.emod_add_mul_ediv (i - 1) (N : ℤ)
          dsimp only [i₀, q]; linarith [mul_comm (N : ℤ) ((i - 1) / (N : ℤ))]
        have hvq : ∀ m : ℤ, v (m + q * (N : ℤ)) = v m := fun m ↦ by
          simpa using xStar_add_zsmul (L := 0) (by simpa using hv_per) m q
        have htr₀ : IsTroubledCellWith v θ i₀ :=
          ((shift_troubled_and_influence hvq θ a b i₀ 0).1).mp (hi_eq ▸ htr)
        have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
        have hi₀_lo : 1 ≤ i₀ := by dsimp only [i₀]; linarith [Int.emod_nonneg (i - 1) hN0.ne']
        have hi₀_hi : i₀ < 1 + (N : ℤ) := by
          dsimp only [i₀]; linarith [Int.emod_lt_of_pos (i - 1) hN0]
        rcases mem_or_pred_mem_effectiveTroubledCellsWith hi₀_lo hi₀_hi htr₀ with hm0 | hm1
        · have hmod0 : (i - 1) % (N : ℤ) = i₀ - 1 := by simp [i₀]
          exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩,
            by rw [hmod0, show 1 + (i₀ - 1) = i₀ by ring]; exact hm0⟩)
        · have hge2 : 1 ≤ i₀ - 1 := (mem_effectiveTroubledCellsWith hm1).1.1
          have hmod1 : (i - 1 - 1) % (N : ℤ) = i₀ - 2 := by
            rw [show i - 1 - 1 = (i₀ - 2) + q * (N : ℤ) by linarith, Int.add_mul_emod_self_right,
              Int.emod_eq_of_lt (by linarith) (by linarith)]
          exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩,
            by rw [hmod1, show 1 + (i₀ - 2) = i₀ - 1 by ring]; exact hm1⟩)
      rw [blockMovingWidth_def]
      exact postMerging_burgers_downstream_width_pos hab hv_bd hdx hτ0 hτ hθ hlr
        (mt (hiff (p.1 - 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).mpr hout.1)
        (mt (hiff p.2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).mpr hout.2)
        (fun k hk ↦ (hiff k (Finset.mem_Icc.mpr
          ⟨by linarith [(Finset.mem_Ico.mp hk).1], (Finset.mem_Ico.mp hk).2.le⟩)).mp (hint k hk))
        hcov
    · rw [List.mem_singleton] at hp; subst hp
      exact (blockMovingWidth_full_period hN hdx τ hv_per).2
  have hall : ∀ p ∈ periodicRawBlocks N a b θ u,
      0 < blockMovingWidth dx (dt / 2) v p ∧ 0 < blockMovingWidth dx dt v p := fun p hp ↦
    ⟨hraw_pos (by linarith) (by linarith) p hp, hraw_pos hdt0 hdt p hp⟩
  refine ⟨hall, ?_⟩
  rw [periodicPostMergingBlocks_def]; dsimp only
  exact ite_eq_left hall
private lemma list_sum_getD_eq {α : Type*} (L : List α) (d : α) (f : α → ℝ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) (L.length : ℤ), f (L.getD k.toNat d) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    have hsplit : (∑ k ∈ Finset.Ico (0 : ℤ) ((a :: as).length : ℤ), f ((a :: as).getD k.toNat d)) =
        f ((a :: as).getD (0 : ℤ).toNat d) +
          ∑ k ∈ Finset.Ico (1 : ℤ) ((a :: as).length : ℤ), f ((a :: as).getD k.toNat d) := by
      rw [show Finset.Ico (0 : ℤ) ((a :: as).length : ℤ) =
          insert 0 (Finset.Ico (1 : ℤ) ((a :: as).length : ℤ)) by
        ext k; simp only [List.length_cons, Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
    rw [hsplit, Int.toNat_zero, List.getD_cons_zero, List.map_cons, List.sum_cons, ← ih]
    congr 1
    refine Finset.sum_nbij (fun k ↦ k - 1)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨by linarith [(Finset.mem_Ico.mp hk).1],
        by rw [List.length_cons] at hk; push_cast at hk; linarith [(Finset.mem_Ico.mp hk).2]⟩)
      (fun x _ y _ h ↦ by linarith)
      (fun m hm ↦ ⟨m + 1, Finset.mem_Ico.mpr ⟨by linarith [(Finset.mem_Ico.mp hm).1],
        by rw [List.length_cons]; push_cast; linarith [(Finset.mem_Ico.mp hm).2]⟩,
        add_sub_cancel_right m 1⟩)
      fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [show k.toNat = (k - 1).toNat + 1 by omega, List.getD_cons_succ]
private lemma periodicBlockAt_props {N : ℕ} {v : ℤ → ℝ} {dx : ℝ} {blks : List (ℤ × ℤ)}
    (hpart : IsPeriodicBlockPartition N v dx blks) (hv : ∀ i, v (i + (N : ℤ)) = v i) :
    let M : ℤ := blks.length
    (∀ k : ℤ, periodicBlockAt N blks (k + M) =
      ((periodicBlockAt N blks k).1 + (N : ℤ), (periodicBlockAt N blks k).2 + (N : ℤ))) ∧
    (∀ k : ℤ, (periodicBlockAt N blks k).1 ≤ (periodicBlockAt N blks k).2) ∧
    (∀ k : ℤ, (periodicBlockAt N blks k).2 + 1 = (periodicBlockAt N blks (k + 1)).1) ∧
    (∀ τ k, meshCellWidth (movingBlockNode N dx τ v blks) k =
      blockMovingWidth dx τ v (blks.getD (k % M).toNat (1, 1))) ∧
    (∀ τ k, movingBlockNode N dx τ v blks (k + M) =
      movingBlockNode N dx τ v blks k + (N : ℝ) * dx) ∧
    (∑ k ∈ Finset.Ico 0 M, blockInitMass N dx v blks k =
      ∑ i ∈ Finset.Icc 1 (N : ℤ), dx * v i) := by
  intro M
  obtain ⟨hM1, hle_mem, ⟨l₀, hfirst, hlast⟩, hadj_getD, hmass_sum⟩ := hpart
  have hM_pos : (0 : ℤ) < M := by dsimp [M]; exact_mod_cast hM1
  have hvq : ∀ m q : ℤ, v (m + q * (N : ℤ)) = v m := fun m q ↦ by
    simpa using xStar_add_zsmul (L := 0) (by simpa using hv) m q
  have hget_mem : ∀ k : ℤ, blks.getD (k % M).toNat (1, 1) ∈ blks := fun k ↦ by
    have hr : (k % M).toNat < blks.length := by
      have := Int.emod_nonneg k hM_pos.ne'; have := Int.emod_lt_of_pos k hM_pos; omega
    rw [list_getD_eq_getElem_of_lt _ hr]; exact List.getElem_mem hr
  have hshift : ∀ k : ℤ, periodicBlockAt N blks (k + M) =
      ((periodicBlockAt N blks k).1 + (N : ℤ), (periodicBlockAt N blks k).2 + (N : ℤ)) := fun k ↦ by
    rw [periodicBlockAt_def, periodicBlockAt_def]; dsimp only
    change ((blks.getD ((k + M) % M).toNat (1, 1)).1 + (k + M) / M * (N : ℤ),
        (blks.getD ((k + M) % M).toNat (1, 1)).2 + (k + M) / M * (N : ℤ)) =
      ((blks.getD (k % M).toNat (1, 1)).1 + (k / M) * (N : ℤ) + (N : ℤ),
        (blks.getD (k % M).toNat (1, 1)).2 + (k / M) * (N : ℤ) + (N : ℤ))
    rw [Int.add_emod_right, Int.add_ediv_of_dvd_right (dvd_refl M), Int.ediv_self hM_pos.ne']
    ext <;> dsimp <;> ring
  have hle_k : ∀ k : ℤ, (periodicBlockAt N blks k).1 ≤ (periodicBlockAt N blks k).2 := fun k ↦ by
    rw [periodicBlockAt_def]; dsimp only; linarith [hle_mem _ (hget_mem k)]
  have hadj : ∀ k : ℤ, (periodicBlockAt N blks k).2 + 1 = (periodicBlockAt N blks (k + 1)).1 := by
    intro k; set q := k / M; set r := k % M
    have hr0 : 0 ≤ r := Int.emod_nonneg k hM_pos.ne'
    have hrM : r < M := Int.emod_lt_of_pos k hM_pos
    have hk_eq : k = r + q * M := by
      have := Int.emod_add_mul_ediv k M; dsimp only [r, q]; linarith [mul_comm M (k / M)]
    rw [periodicBlockAt_def, periodicBlockAt_def]; dsimp only
    change (blks.getD r.toNat (1, 1)).2 + q * (N : ℤ) + 1 =
      (blks.getD ((k + 1) % M).toNat (1, 1)).1 + ((k + 1) / M) * (N : ℤ)
    rcases lt_or_eq_of_le (by omega : r + 1 ≤ M) with hlt | heq
    · have hk1 : k + 1 = (r + 1) + q * M := by linarith
      have hmod : (k + 1) % M = r + 1 := by
        rw [hk1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) hlt]
      have hdiv : (k + 1) / M = q := by
        rw [hk1, Int.add_mul_ediv_right _ _ hM_pos.ne', Int.ediv_eq_zero_of_lt (by omega) hlt,
          zero_add]
      rw [hmod, hdiv, show (r + 1).toNat = r.toNat + 1 by omega, ← hadj_getD r.toNat (by omega)]
      ring
    · have hk1 : k + 1 = (q + 1) * M := by linarith
      rw [hk1, Int.mul_emod_left, Int.mul_ediv_cancel _ hM_pos.ne',
        show r.toNat = blks.length - 1 by omega, hlast, Int.toNat_zero, hfirst]; ring
  have hw_eq : ∀ τ k, meshCellWidth (movingBlockNode N dx τ v blks) k =
      blockMovingWidth dx τ v (blks.getD (k % M).toNat (1, 1)) := fun τ k ↦ by
    rw [meshCellWidth_def, movingBlockNode_def, movingBlockNode_def]; dsimp only
    rw [← hadj k, periodicBlockAt_def]; dsimp only
    set p := blks.getD (k % M).toNat (1, 1); set q := k / M
    rw [show p.2 + q * (N : ℤ) + 1 - 1 = p.2 + q * (N : ℤ) by ring,
      show p.2 + q * (N : ℤ) + 1 = (p.2 + 1) + q * (N : ℤ) by ring,
      show p.1 + q * (N : ℤ) - 1 = (p.1 - 1) + q * (N : ℤ) by ring,
      hvq p.2 q, hvq (p.2 + 1) q, hvq (p.1 - 1) q, hvq p.1 q,
      blockMovingWidth_def, cellLeftEdge_def, cellLeftEdge_def, cellRightEdge_def, cellLeftEdge_def]
    push_cast; ring
  have hnode_shift : ∀ τ k, movingBlockNode N dx τ v blks (k + M) =
      movingBlockNode N dx τ v blks k + (N : ℝ) * dx := fun τ k ↦ by
    rw [movingBlockNode_def, movingBlockNode_def, hshift k]; dsimp only
    set l := (periodicBlockAt N blks k).1
    rw [show l + (N : ℤ) - 1 = (l - 1) + (N : ℤ) by ring, hv (l - 1), hv l,
      cellLeftEdge_def, cellLeftEdge_def]; push_cast; ring
  have hsum_init : ∑ k ∈ Finset.Ico 0 M, blockInitMass N dx v blks k =
      ∑ i ∈ Finset.Icc 1 (N : ℤ), dx * v i := by
    rw [← hmass_sum, ← list_sum_getD_eq blks (1, 1)
      fun p ↦ ((p.2 - p.1 + 1 : ℤ) : ℝ) * dx * mergedCellAvg v p.1 p.2]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk; rw [blockInitMass_def, periodicBlockAt_def]; dsimp only
    change ((_ : ℤ) : ℝ) * dx * mergedCellAvg v
      ((blks.getD (k % M).toNat (1, 1)).1 + (k / M) * (N : ℤ))
      ((blks.getD (k % M).toNat (1, 1)).2 + (k / M) * (N : ℤ)) = _
    rw [Int.ediv_eq_zero_of_lt hk.1 hk.2, Int.emod_eq_of_lt hk.1 hk.2, zero_mul, add_zero, add_zero]
  exact ⟨hshift, hle_k, hadj, hw_eq, hnode_shift, hsum_init⟩
private lemma movingBlockNode_strictMono {N : ℕ} {dx τ : ℝ} {v : ℤ → ℝ} {blks : List (ℤ × ℤ)}
    (hM : 1 ≤ blks.length)
    (hw_eq : ∀ k, meshCellWidth (movingBlockNode N dx τ v blks) k =
      blockMovingWidth dx τ v (blks.getD (k % (blks.length : ℤ)).toNat (1, 1)))
    (hw_pos : ∀ p ∈ blks, 0 < blockMovingWidth dx τ v p) :
    StrictMono (movingBlockNode N dx τ v blks) := strictMono_int_of_lt_succ fun k ↦ by
  have hM_pos : (0 : ℤ) < (blks.length : ℤ) := by exact_mod_cast hM
  have hr : (k % (blks.length : ℤ)).toNat < blks.length := by
    have := Int.emod_nonneg k hM_pos.ne'; have := Int.emod_lt_of_pos k hM_pos; omega
  have hmem : blks.getD (k % (blks.length : ℤ)).toNat (1, 1) ∈ blks := by
    rw [list_getD_eq_getElem_of_lt _ hr]; exact List.getElem_mem hr
  linarith [hw_eq k, hw_pos _ hmem, meshCellWidth_def (movingBlockNode N dx τ v blks) k]
private lemma sum_Ico_periodic_sub_pred {M : ℕ} (hM : 1 ≤ M) {FB : ℤ → ℝ}
    (hFB : ∀ k, FB (k + (M : ℤ)) = FB k) :
    ∑ k ∈ Finset.Ico 0 (M : ℤ), (FB k - FB (k - 1)) = 0 := by
  have hIco : Finset.Ico 0 (M : ℤ) = Finset.Icc 0 ((M : ℤ) - 1) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco, sum_Icc_sub_pred_int FB (by omega), zero_sub,
    show (M : ℤ) - 1 = -1 + (M : ℤ) by ring, hFB (-1), sub_self]
private lemma periodic_polyInterfaceFlux {poly : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → Polynomial ℝ}
    (hpoly_per : ∀ (M : ℕ) (xG uG : ℤ → ℝ),
      (∀ k, meshCellWidth xG (k + (M : ℤ)) = meshCellWidth xG k) →
      (∀ k, uG (k + (M : ℤ)) = uG k) → ∀ k, poly xG uG (k + (M : ℤ)) = poly xG uG k)
    {M : ℕ} {α : ℝ} {νR xG uG : ℤ → ℝ} (hν : ∀ k, νR (k + (M : ℤ)) = νR k)
    (hx : ∀ k, meshCellWidth xG (k + (M : ℤ)) = meshCellWidth xG k)
    (hu : ∀ k, uG (k + (M : ℤ)) = uG k) (k : ℤ) :
    polyInterfaceFlux poly α νR xG uG (k + (M : ℤ)) = polyInterfaceFlux poly α νR xG uG k := by
  have hp := hpoly_per M xG uG hx hu
  rw [polyInterfaceFlux_def, polyInterfaceFlux_def, hν k, hp k,
    show k + (M : ℤ) + 1 = (k + 1) + (M : ℤ) by ring, hp (k + 1)]
private lemma mergedCellAvg_periodic {N : ℕ} {v : ℤ → ℝ} (hv : ∀ i, v (i + (N : ℤ)) = v i)
    {blks : List (ℤ × ℤ)}
    (hblk_sh : ∀ k, periodicBlockAt N blks (k + (blks.length : ℤ)) =
      ((periodicBlockAt N blks k).1 + (N : ℤ), (periodicBlockAt N blks k).2 + (N : ℤ)))
    (dx : ℝ) (k : ℤ) :
    blockInitMass N dx v blks (k + (blks.length : ℤ)) = blockInitMass N dx v blks k := by
  rw [blockInitMass_def, blockInitMass_def, hblk_sh k]; dsimp only
  set l := (periodicBlockAt N blks k).1; set r := (periodicBlockAt N blks k).2
  rw [show r + (N : ℤ) - (l + (N : ℤ)) = r - l by ring]; congr 1
  rw [mergedCellAvg_def, mergedCellAvg_def, show r + (N : ℤ) - (l + (N : ℤ)) = r - l by ring]
  congr 1
  refine Finset.sum_nbij (fun i ↦ i - (N : ℤ))
    (fun i hi ↦ Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hi).1],
      by linarith [(Finset.mem_Icc.mp hi).2]⟩)
    (fun x _ y _ h ↦ by linarith)
    (fun i hi ↦ ⟨i + (N : ℤ), Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hi).1],
      by linarith [(Finset.mem_Icc.mp hi).2]⟩, add_sub_cancel_right i _⟩)
    fun i _ ↦ by
      have hi_eq : i = (i - (N : ℤ)) + (N : ℤ) := by ring
      conv_lhs => rw [hi_eq, hv]
private lemma forwardELRKFVStepWith_core {rkOrder : Fin 3}
    {poly : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → Polynomial ℝ}
    (hpoly_per : ∀ (M : ℕ) (xG uG : ℤ → ℝ),
      (∀ k, meshCellWidth xG (k + (M : ℤ)) = meshCellWidth xG k) →
      (∀ k, uG (k + (M : ℤ)) = uG k) → ∀ k, poly xG uG (k + (M : ℤ)) = poly xG uG k)
    (hpoly_avg : ∀ {xG : ℤ → ℝ}, StrictMono xG → ∀ (uG : ℤ → ℝ) (k : ℤ),
      polyScaledAvg (-1 / 2) (1 / 2) (poly xG uG k) = uG k)
    {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx) (a b α dt : ℝ) (u : ℤ → ℝ) :
    (∀ j : ℤ, forwardELRKFVStepWith rkOrder poly N a b α dx dt u (j + (N : ℤ)) =
      forwardELRKFVStepWith rkOrder poly N a b α dx dt u j) ∧
    (∑ j ∈ Finset.Icc 1 (N : ℤ), dx * forwardELRKFVStepWith rkOrder poly N a b α dx dt u j =
      ∑ i ∈ Finset.Icc 1 (N : ℤ), dx * u i) := by
  set v := periodicize1D N u; have hv : ∀ i, v (i + (N : ℤ)) = v i := periodicize1D_periodic N u
  set θ := if rkOrder = 0 then 2 / elGlobalLambda a b else 1 / elGlobalLambda a b
  set blks := periodicPostMergingBlocks N a b θ dx dt u; set M := blks.length
  obtain ⟨hpart, hw_pos⟩ := periodicPostMergingBlocks_props hN hdx a b θ dt u
  obtain ⟨hblk_sh, _, _, hw_eq, hnode_sh, hsum_m0⟩ := periodicBlockAt_props hpart hv
  have hM1 : 1 ≤ M := hpart.1
  set xStar := movingBlockNode N dx dt v blks; set xHalf := movingBlockNode N dx (dt / 2) v blks
  have hxStar_mono := movingBlockNode_strictMono hM1 (hw_eq dt) fun p hp ↦ (hw_pos p hp).2
  have hxHalf_mono := movingBlockNode_strictMono hM1 (hw_eq (dt / 2)) fun p hp ↦ (hw_pos p hp).1
  have hx_w_per : ∀ τ k, meshCellWidth (movingBlockNode N dx τ v blks) (k + (M : ℤ)) =
      meshCellWidth (movingBlockNode N dx τ v blks) k := fun τ k ↦ by
    rw [meshCellWidth_def, meshCellWidth_def, show k + (M : ℤ) + 1 = (k + 1) + (M : ℤ) by ring,
      hnode_sh τ (k + 1), hnode_sh τ k]; ring
  set m0 := blockInitMass N dx v blks
  have hm0_per : ∀ k, m0 (k + (M : ℤ)) = m0 k := mergedCellAvg_periodic hv hblk_sh dx
  have hunif_w : ∀ k, meshCellWidth (cellLeftEdge dx) (k + (N : ℤ)) =
      meshCellWidth (cellLeftEdge dx) k := fun k ↦ by
    rw [meshCellWidth_def, meshCellWidth_def, ← cellRightEdge_eq_succ_cellLeftEdge,
      ← cellRightEdge_eq_succ_cellLeftEdge, cellRightEdge_sub_cellLeftEdge,
      cellRightEdge_sub_cellLeftEdge]
  set F0 := polyInterfaceFlux poly α (fun i ↦ (v i + v (i + 1)) / 2) (cellLeftEdge dx) v
  have hF0_per : ∀ i, F0 (i + (N : ℤ)) = F0 i := periodic_polyInterfaceFlux hpoly_per
    (fun i ↦ by rw [show i + (N : ℤ) + 1 = (i + 1) + (N : ℤ) by ring, hv i, hv (i + 1)])
    hunif_w hv
  set F0B := fun k ↦ F0 (periodicBlockAt N blks k).2
  have hF0B_per : ∀ k, F0B (k + (M : ℤ)) = F0B k := fun k ↦ by
    dsimp only [F0B]; rw [hblk_sh k]; exact hF0_per _
  set νBlk := fun k ↦ let r := (periodicBlockAt N blks k).2; (v r + v (r + 1)) / 2
  have hν_per : ∀ k, νBlk (k + (M : ℤ)) = νBlk k := fun k ↦ by
    dsimp only [νBlk]; rw [hblk_sh k]; dsimp only
    rw [show (periodicBlockAt N blks k).2 + (N : ℤ) + 1 =
      ((periodicBlockAt N blks k).2 + 1) + (N : ℤ) by ring, hv, hv]
  set u1 := fun k ↦ forwardEulerCellMass (m0 k) dt F0B k k / meshCellWidth xStar k
  have hu1_per : ∀ k, u1 (k + (M : ℤ)) = u1 k := fun k ↦ by
    dsimp only [u1]; rw [forwardEulerCellMass_def, forwardEulerCellMass_def, hm0_per, hF0B_per,
      show k + (M : ℤ) - 1 = (k - 1) + (M : ℤ) by ring, hF0B_per, hx_w_per dt k]
  set F1B := polyInterfaceFlux poly α νBlk xStar u1
  have hF1B_per : ∀ k, F1B (k + (M : ℤ)) = F1B k :=
    periodic_polyInterfaceFlux hpoly_per hν_per (hx_w_per dt) hu1_per
  set u2 := fun k ↦ sspRK2CellMassShuOsher (m0 k) dt F0B F1B k k / meshCellWidth xStar k
  have hu2_per : ∀ k, u2 (k + (M : ℤ)) = u2 k := fun k ↦ by
    dsimp only [u2]; rw [sspRK2CellMassShuOsher_eq_butcher, sspRK2CellMassShuOsher_eq_butcher,
      sspRK2CellMassButcher_def, sspRK2CellMassButcher_def, hm0_per, hF0B_per, hF1B_per,
      show k + (M : ℤ) - 1 = (k - 1) + (M : ℤ) by ring, hF0B_per, hF1B_per, hx_w_per dt k]
  set u2St := fun k ↦ sspRK3Stage2CellMassShuOsher (m0 k) dt F0B F1B k k / meshCellWidth xHalf k
  have hu2St_per : ∀ k, u2St (k + (M : ℤ)) = u2St k := fun k ↦ by
    dsimp only [u2St]; rw [sspRK3Stage2CellMassShuOsher_eq_butcher,
      sspRK3Stage2CellMassShuOsher_eq_butcher, sspRK3Stage2CellMassButcher_def,
      sspRK3Stage2CellMassButcher_def, hm0_per, hF0B_per, hF1B_per,
      show k + (M : ℤ) - 1 = (k - 1) + (M : ℤ) by ring, hF0B_per, hF1B_per, hx_w_per (dt / 2) k]
  set F2B := polyInterfaceFlux poly α νBlk xHalf u2St
  have hF2B_per : ∀ k, F2B (k + (M : ℤ)) = F2B k :=
    periodic_polyInterfaceFlux hpoly_per hν_per (hx_w_per (dt / 2)) hu2St_per
  set u3 := fun k ↦ sspRK3CellMassShuOsher (m0 k) dt F0B F1B F2B k k / meshCellWidth xStar k
  have hu3_per : ∀ k, u3 (k + (M : ℤ)) = u3 k := fun k ↦ by
    dsimp only [u3]; rw [sspRK3CellMassShuOsher_eq_butcher, sspRK3CellMassShuOsher_eq_butcher,
      sspRK3CellMassButcher_def, sspRK3CellMassButcher_def, hm0_per, hF0B_per, hF1B_per, hF2B_per,
      show k + (M : ℤ) - 1 = (k - 1) + (M : ℤ) by ring, hF0B_per, hF1B_per, hF2B_per,
      hx_w_per dt k]
  let uOut : ℤ → ℝ := match rkOrder with | ⟨0, _⟩ => u1 | ⟨1, _⟩ => u2 | ⟨2, _⟩ => u3
  have huOut_per : ∀ k, uOut (k + (M : ℤ)) = uOut k := by
    fin_cases rkOrder <;> [exact hu1_per; exact hu2_per; exact hu3_per]
  let P : ℤ → ℝ → ℝ := fun k x ↦ evalCellPoly ((xStar k + xStar (k + 1)) / 2)
    (meshCellWidth xStar k) (poly xStar uOut k) x
  have hP_per : ∀ k x, P (k + (M : ℤ)) (x + (N : ℝ) * dx) = P k x := fun k x ↦ by
    have hp := hpoly_per M xStar uOut (hx_w_per dt) huOut_per k
    have hx0 : xStar (k + (M : ℤ)) = xStar k + (N : ℝ) * dx := hnode_sh dt k
    have hx1 : xStar (k + (M : ℤ) + 1) = xStar (k + 1) + (N : ℝ) * dx := by
      rw [show k + (M : ℤ) + 1 = (k + 1) + (M : ℤ) by ring]; exact hnode_sh dt (k + 1)
    have hxw : meshCellWidth xStar (k + (M : ℤ)) = meshCellWidth xStar k := hx_w_per dt k
    dsimp only [P]; rw [evalCellPoly_def, evalCellPoly_def, cellLocalCoord_def,
      cellLocalCoord_def, hp, hxw, hx0, hx1]; congr 1; ring
  have hP_cont : ∀ k, ContinuousOn (P k) (Icc (xStar k) (xStar (k + 1))) := fun k ↦ by
    dsimp only [P]; simp_rw [evalCellPoly_def, cellLocalCoord_def]
    exact ((Polynomial.continuous _).comp (by fun_prop)).continuousOn
  have hstep_eq : ∀ j, forwardELRKFVStepWith rkOrder poly N a b α dx dt u j =
      periodicMeshProj M N dx xStar P j := fun j ↦
    forwardELRKFVStepWith_def rkOrder poly N a b α dx dt u j
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [hstep_eq, hstep_eq]
    exact periodicMeshProj_periodic hM1 hN hdx hxStar_mono.monotone (hnode_sh dt) hP_per hP_cont j
  · simp_rw [hstep_eq]
    rw [sum_periodicMeshProj_mass hM1 hN hdx hxStar_mono.monotone (hnode_sh dt) hP_per hP_cont]
    have hcell : ∀ k, (∫ x in xStar k..xStar (k + 1), P k x) = meshCellWidth xStar k * uOut k :=
      fun k ↦ by dsimp only [P]; rw [integral_evalCellPoly_meshCell hxStar_mono k,
        hpoly_avg hxStar_mono uOut k, ← meshCellWidth_def]
    have hmc : ∀ (f : ℤ → ℝ) (k : ℤ), meshCellWidth xStar k * (f k / meshCellWidth xStar k) = f k :=
      fun f k ↦ mul_div_cancel₀ _ (meshCellWidth_pos hxStar_mono k).ne'
    have hsum_out : ∑ k ∈ Finset.Ico 0 (M : ℤ), (∫ x in xStar k..xStar (k + 1), P k x) =
        ∑ k ∈ Finset.Ico 0 (M : ℤ), m0 k := by
      simp_rw [hcell]
      fin_cases rkOrder
      · simp_rw [uOut, u1, hmc, forwardEulerCellMass_def, Finset.sum_sub_distrib,
          ← Finset.mul_sum, sum_Ico_periodic_sub_pred hM1 hF0B_per, mul_zero, sub_zero]
      · simp_rw [uOut, u2, hmc, sspRK2CellMassShuOsher_eq_butcher, sspRK2CellMassButcher_def,
          Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Ico_periodic_sub_pred hM1 hF0B_per,
          sum_Ico_periodic_sub_pred hM1 hF1B_per, mul_zero, sub_zero]
      · simp_rw [uOut, u3, hmc, sspRK3CellMassShuOsher_eq_butcher, sspRK3CellMassButcher_def,
          Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Ico_periodic_sub_pred hM1 hF0B_per,
          sum_Ico_periodic_sub_pred hM1 hF1B_per, sum_Ico_periodic_sub_pred hM1 hF2B_per,
          mul_zero, sub_zero]
    rw [hsum_out, hsum_m0]
    exact Finset.sum_congr rfl fun i hi ↦ congrArg (dx * ·) (periodicize1D_eq_on_Icc hi u)
private lemma forwardELRKFVStepWith_const {rkOrder : Fin 3}
    {poly : (ℤ → ℝ) → (ℤ → ℝ) → ℤ → Polynomial ℝ}
    (hpoly_const : ∀ {xG : ℤ → ℝ}, StrictMono xG → ∀ (c : ℝ) (k : ℤ),
      poly xG (fun _ ↦ c) k = Polynomial.C c)
    {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx) (a b α dt c : ℝ) :
    forwardELRKFVStepWith rkOrder poly N a b α dx dt (fun _ ↦ c) = fun _ ↦ c := by
  have hunif_mono : StrictMono (cellLeftEdge dx) := fun i₁ i₂ hi ↦ by
    rw [cellLeftEdge_def, cellLeftEdge_def]
    exact mul_lt_mul_of_pos_right
      (by linarith [show (i₁ : ℝ) < (i₂ : ℝ) from Int.cast_lt.mpr hi]) hdx
  ext j
  set θ := if rkOrder = 0 then 2 / elGlobalLambda a b else 1 / elGlobalLambda a b
  set blks := periodicPostMergingBlocks N a b θ dx dt (fun _ ↦ c)
  obtain ⟨hpart, hw_pos⟩ := periodicPostMergingBlocks_props hN hdx a b θ dt (fun _ ↦ c)
  rw [periodicize1D_const] at hpart hw_pos
  obtain ⟨_, hle_k, hadj, hw_eq, hnode_sh, _⟩ := periodicBlockAt_props hpart (fun _ ↦ rfl)
  set xStar := movingBlockNode N dx dt (fun _ ↦ c) blks
  set xHalf := movingBlockNode N dx (dt / 2) (fun _ ↦ c) blks
  have hxStar_mono := movingBlockNode_strictMono hpart.1 (hw_eq dt) fun p hp ↦ (hw_pos p hp).2
  have hxHalf_mono := movingBlockNode_strictMono hpart.1 (hw_eq (dt / 2)) fun p hp ↦ (hw_pos p hp).1
  have hm0_eq : ∀ k, blockInitMass N dx (fun _ ↦ c) blks k = meshCellWidth xStar k * c := fun k ↦ by
    rw [blockInitMass_def]; dsimp only
    rw [mergedCellAvg_const (hle_k k) c, meshCellWidth_def]
    dsimp only [xStar]; rw [movingBlockNode_def, movingBlockNode_def]; dsimp only
    rw [← hadj k, cellLeftEdge_def, cellLeftEdge_def]; push_cast; ring
  have hflux_c : ∀ {xG : ℤ → ℝ}, StrictMono xG →
      polyInterfaceFlux poly α (fun _ ↦ (c + c) / 2) xG (fun _ ↦ c) =
        fun _ ↦ modifiedFlux burgersFlux c c := fun {xG} hxG ↦ by
    ext k; rw [polyInterfaceFlux_def, hpoly_const hxG c k, hpoly_const hxG c (k + 1),
      Polynomial.eval_C, Polynomial.eval_C, show (c + c) / 2 = c by ring,
      modifiedLaxFriedrichsFlux_self]
  rw [forwardELRKFVStepWith_def, periodicize1D_const]; dsimp only
  have hF0B : (fun k ↦ polyInterfaceFlux poly α (fun _ ↦ (c + c) / 2) (cellLeftEdge dx)
      (fun _ ↦ c) (periodicBlockAt N blks k).2) = fun _ ↦ modifiedFlux burgersFlux c c := by
    rw [hflux_c hunif_mono]
  have hu1 : (fun k ↦ forwardEulerCellMass (blockInitMass N dx (fun _ ↦ c) blks k) dt
      (fun _ ↦ modifiedFlux burgersFlux c c) k k / meshCellWidth xStar k) = fun _ ↦ c := by
    ext k; rw [forwardEulerCellMass_def, sub_self, mul_zero, sub_zero, hm0_eq k,
      mul_div_cancel_left₀ _ (meshCellWidth_pos hxStar_mono k).ne']
  have hu2 : (fun k ↦ sspRK2CellMassShuOsher (blockInitMass N dx (fun _ ↦ c) blks k) dt
      (fun _ ↦ modifiedFlux burgersFlux c c) (fun _ ↦ modifiedFlux burgersFlux c c) k k /
        meshCellWidth xStar k) = fun _ ↦ c := by
    ext k; rw [sspRK2CellMassShuOsher_eq_butcher, sspRK2CellMassButcher_def, sub_self, mul_zero,
      sub_zero, sub_zero, hm0_eq k, mul_div_cancel_left₀ _ (meshCellWidth_pos hxStar_mono k).ne']
  have hu2St : (fun k ↦ sspRK3Stage2CellMassShuOsher (blockInitMass N dx (fun _ ↦ c) blks k) dt
      (fun _ ↦ modifiedFlux burgersFlux c c) (fun _ ↦ modifiedFlux burgersFlux c c) k k /
        meshCellWidth xHalf k) = fun _ ↦ c := by
    ext k
    have hwh : meshCellWidth xHalf k = meshCellWidth xStar k := by
      rw [meshCellWidth_def, meshCellWidth_def]; dsimp only [xHalf, xStar]
      rw [movingBlockNode_def, movingBlockNode_def, movingBlockNode_def, movingBlockNode_def]
      dsimp only; ring
    rw [sspRK3Stage2CellMassShuOsher_eq_butcher, sspRK3Stage2CellMassButcher_def, sub_self,
      mul_zero, sub_zero, sub_zero, hm0_eq k, ← hwh,
      mul_div_cancel_left₀ _ (meshCellWidth_pos hxHalf_mono k).ne']
  have hu3 : (fun k ↦ sspRK3CellMassShuOsher (blockInitMass N dx (fun _ ↦ c) blks k) dt
      (fun _ ↦ modifiedFlux burgersFlux c c) (fun _ ↦ modifiedFlux burgersFlux c c)
      (fun _ ↦ modifiedFlux burgersFlux c c) k k / meshCellWidth xStar k) = fun _ ↦ c := by
    ext k; rw [sspRK3CellMassShuOsher_eq_butcher, sspRK3CellMassButcher_def, sub_self, mul_zero,
      sub_zero, mul_zero, sub_zero, sub_zero, hm0_eq k,
      mul_div_cancel_left₀ _ (meshCellWidth_pos hxStar_mono k).ne']
  rw [hF0B, hu1, hflux_c hxStar_mono, hu2, hu2St, hflux_c hxHalf_mono, hu3]
  have hout_c : (match rkOrder with
      | ⟨0, _⟩ => (fun _ : ℤ ↦ c) | ⟨1, _⟩ => (fun _ ↦ c) | ⟨2, _⟩ => (fun _ ↦ c)) =
      fun _ ↦ c := by fin_cases rkOrder <;> rfl
  rw [hout_c, projectCellPoly_def]
  have hpc : (fun k x ↦ evalCellPoly ((xStar k + xStar (k + 1)) / 2) (meshCellWidth xStar k)
      (poly xStar (fun _ ↦ c) k) x) = fun _ _ ↦ c := by
    ext k x; rw [hpoly_const hxStar_mono c k, evalCellPoly_C]
  rw [hpc]
  exact periodicMeshProj_const c hpart.1 hN hdx hxStar_mono.monotone (hnode_sh dt) j
private lemma wenoPoly_props :
    (∀ (M : ℕ) (xG uG : ℤ → ℝ),
      (∀ k, meshCellWidth xG (k + (M : ℤ)) = meshCellWidth xG k) →
      (∀ k, uG (k + (M : ℤ)) = uG k) →
      ∀ k, wenoAO3MeshPoly wenoAO3DefaultEps xG uG (k + (M : ℤ)) =
        wenoAO3MeshPoly wenoAO3DefaultEps xG uG k) ∧
    (∀ {xG : ℤ → ℝ}, StrictMono xG → ∀ (uG : ℤ → ℝ) (k : ℤ),
      polyScaledAvg (-1 / 2) (1 / 2) (wenoAO3MeshPoly wenoAO3DefaultEps xG uG k) = uG k) ∧
    (∀ {xG : ℤ → ℝ}, StrictMono xG → ∀ (c : ℝ) (k : ℤ),
      wenoAO3MeshPoly wenoAO3DefaultEps xG (fun _ ↦ c) k = Polynomial.C c) := by
  refine ⟨fun M xG uG hw hu k ↦ ?_, fun hxG uG k ↦ ?_, fun hxG c k ↦ ?_⟩
  · rw [wenoAO3MeshPoly_def, wenoAO3MeshPoly_def,
      show k + (M : ℤ) - 1 = (k - 1) + (M : ℤ) by ring,
      show k + (M : ℤ) + 1 = (k + 1) + (M : ℤ) by ring,
      hw (k - 1), hw k, hw (k + 1), hu (k - 1), hu k, hu (k + 1)]
  · rw [wenoAO3MeshPoly_def]
    exact wenoAO3ReconPoly_cellAvg_center wenoAO3DefaultEps_pos (meshCellWidth_pos hxG _)
      (meshCellWidth_pos hxG _) (meshCellWidth_pos hxG _) _ _ _
  · rw [wenoAO3MeshPoly_def]
    exact wenoAO3ReconPoly_const wenoAO3DefaultEps (meshCellWidth_pos hxG _)
      (meshCellWidth_pos hxG _) (meshCellWidth_pos hxG _) c
private lemma enoPoly_props :
    (∀ (M : ℕ) (xG uG : ℤ → ℝ),
      (∀ k, meshCellWidth xG (k + (M : ℤ)) = meshCellWidth xG k) →
      (∀ k, uG (k + (M : ℤ)) = uG k) →
      ∀ k, eno3MeshPoly xG uG (k + (M : ℤ)) = eno3MeshPoly xG uG k) ∧
    (∀ {xG : ℤ → ℝ}, StrictMono xG → ∀ (uG : ℤ → ℝ) (k : ℤ),
      polyScaledAvg (-1 / 2) (1 / 2) (eno3MeshPoly xG uG k) = uG k) ∧
    (∀ {xG : ℤ → ℝ}, StrictMono xG → ∀ (c : ℝ) (k : ℤ),
      eno3MeshPoly xG (fun _ ↦ c) k = Polynomial.C c) := by
  refine ⟨fun M xG uG hw hu k ↦ ?_, fun hxG uG k ↦ ?_, fun {xG} hxG c k ↦ ?_⟩
  · rw [eno3MeshPoly_def, eno3MeshPoly_def,
      show k + (M : ℤ) - 2 = (k - 2) + (M : ℤ) by ring,
      show k + (M : ℤ) - 1 = (k - 1) + (M : ℤ) by ring,
      show k + (M : ℤ) + 1 = (k + 1) + (M : ℤ) by ring,
      show k + (M : ℤ) + 2 = (k + 2) + (M : ℤ) by ring,
      hw (k - 2), hw (k - 1), hw k, hw (k + 1), hw (k + 2),
      hu (k - 2), hu (k - 1), hu k, hu (k + 1), hu (k + 2)]
  · rw [eno3MeshPoly_def]
    exact eno3ReconPoly_cellAvg_center (meshCellWidth_pos hxG _) (meshCellWidth_pos hxG _)
      (meshCellWidth_pos hxG _) (meshCellWidth_pos hxG _) (meshCellWidth_pos hxG _) _ _ _ _ _
  · rw [eno3MeshPoly_def]
    have h0 := meshCellWidth_pos hxG k; have hM2 := meshCellWidth_pos hxG (k - 2)
    have hM1 := meshCellWidth_pos hxG (k - 1); have hP1 := meshCellWidth_pos hxG (k + 1)
    have hP2 := meshCellWidth_pos hxG (k + 2)
    have hrep := eno3ReconPoly_reproduces_deg_le_two hM2 hM1 h0 hP1 hP2
      (q := Polynomial.C c) (by simp)
    have h1 : -1 / 2 - (meshCellWidth xG (k - 1) + meshCellWidth xG (k - 2)) / meshCellWidth xG k <
        -1 / 2 - meshCellWidth xG (k - 1) / meshCellWidth xG k := by
      have : meshCellWidth xG (k - 1) / meshCellWidth xG k <
          (meshCellWidth xG (k - 1) + meshCellWidth xG (k - 2)) / meshCellWidth xG k :=
        div_lt_div_of_pos_right (by linarith) h0
      linarith
    have h2 : -1 / 2 - meshCellWidth xG (k - 1) / meshCellWidth xG k < -1 / 2 := by
      linarith [div_pos hM1 h0]
    have h3 : (1 / 2 : ℝ) < 1 / 2 + meshCellWidth xG (k + 1) / meshCellWidth xG k := by
      linarith [div_pos hP1 h0]
    have h4 : 1 / 2 + meshCellWidth xG (k + 1) / meshCellWidth xG k <
        1 / 2 + (meshCellWidth xG (k + 1) + meshCellWidth xG (k + 2)) / meshCellWidth xG k := by
      have : meshCellWidth xG (k + 1) / meshCellWidth xG k <
          (meshCellWidth xG (k + 1) + meshCellWidth xG (k + 2)) / meshCellWidth xG k :=
        div_lt_div_of_pos_right (by linarith) h0
      linarith
    rwa [polyScaledAvg_C h1, polyScaledAvg_C h2,
      polyScaledAvg_C (by norm_num : (-1 / 2 : ℝ) < 1 / 2), polyScaledAvg_C h3,
      polyScaledAvg_C h4] at hrep

/-- Output `N`-periodicity, unconditional discrete mass conservation, and constant-state
preservation for `forwardELRKFV1Step`. -/
theorem forwardELRKFV1Step_properties {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx)
    (a b α dt : ℝ) :
    (∀ u j, forwardELRKFV1Step N a b α dx dt u (j + (N : ℤ)) =
      forwardELRKFV1Step N a b α dx dt u j) ∧
    (∀ u, ∑ j ∈ Finset.Icc 1 (N : ℤ), dx * forwardELRKFV1Step N a b α dx dt u j =
      ∑ i ∈ Finset.Icc 1 (N : ℤ), dx * u i) ∧
    (∀ c, forwardELRKFV1Step N a b α dx dt (fun _ ↦ c) = fun _ ↦ c) :=
  ⟨fun u j ↦ (forwardELRKFVStepWith_core (fun _ _ _ _ hu k ↦ by rw [hu])
      (fun _ _ _ ↦ polyScaledAvg_C (by norm_num) _) hN hdx a b α dt u).1 j,
    fun u ↦ (forwardELRKFVStepWith_core (fun _ _ _ _ hu k ↦ by rw [hu])
      (fun _ _ _ ↦ polyScaledAvg_C (by norm_num) _) hN hdx a b α dt u).2,
    fun c ↦ forwardELRKFVStepWith_const (fun _ _ _ ↦ rfl) hN hdx a b α dt c⟩

/-- Output `N`-periodicity, unconditional discrete mass conservation, and constant-state
preservation for `forwardELRKFV2WenoStep`. -/
theorem forwardELRKFV2WenoStep_properties {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx)
    (a b α dt : ℝ) :
    (∀ u j, forwardELRKFV2WenoStep N a b α dx dt u (j + (N : ℤ)) =
      forwardELRKFV2WenoStep N a b α dx dt u j) ∧
    (∀ u, ∑ j ∈ Finset.Icc 1 (N : ℤ), dx * forwardELRKFV2WenoStep N a b α dx dt u j =
      ∑ i ∈ Finset.Icc 1 (N : ℤ), dx * u i) ∧
    (∀ c, forwardELRKFV2WenoStep N a b α dx dt (fun _ ↦ c) = fun _ ↦ c) :=
  ⟨fun u j ↦ (forwardELRKFVStepWith_core wenoPoly_props.1 wenoPoly_props.2.1 hN hdx a b α dt u).1 j,
    fun u ↦ (forwardELRKFVStepWith_core wenoPoly_props.1 wenoPoly_props.2.1 hN hdx a b α dt u).2,
    fun c ↦ forwardELRKFVStepWith_const wenoPoly_props.2.2 hN hdx a b α dt c⟩

/-- Output `N`-periodicity, unconditional discrete mass conservation, and constant-state
preservation for `forwardELRKFV2EnoStep`. -/
theorem forwardELRKFV2EnoStep_properties {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx)
    (a b α dt : ℝ) :
    (∀ u j, forwardELRKFV2EnoStep N a b α dx dt u (j + (N : ℤ)) =
      forwardELRKFV2EnoStep N a b α dx dt u j) ∧
    (∀ u, ∑ j ∈ Finset.Icc 1 (N : ℤ), dx * forwardELRKFV2EnoStep N a b α dx dt u j =
      ∑ i ∈ Finset.Icc 1 (N : ℤ), dx * u i) ∧
    (∀ c, forwardELRKFV2EnoStep N a b α dx dt (fun _ ↦ c) = fun _ ↦ c) :=
  ⟨fun u j ↦ (forwardELRKFVStepWith_core enoPoly_props.1 enoPoly_props.2.1 hN hdx a b α dt u).1 j,
    fun u ↦ (forwardELRKFVStepWith_core enoPoly_props.1 enoPoly_props.2.1 hN hdx a b α dt u).2,
    fun c ↦ forwardELRKFVStepWith_const enoPoly_props.2.2 hN hdx a b α dt c⟩

/-- Output `N`-periodicity, unconditional discrete mass conservation, and constant-state
preservation for `forwardELRKFV3WenoStep`. -/
theorem forwardELRKFV3WenoStep_properties {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx)
    (a b α dt : ℝ) :
    (∀ u j, forwardELRKFV3WenoStep N a b α dx dt u (j + (N : ℤ)) =
      forwardELRKFV3WenoStep N a b α dx dt u j) ∧
    (∀ u, ∑ j ∈ Finset.Icc 1 (N : ℤ), dx * forwardELRKFV3WenoStep N a b α dx dt u j =
      ∑ i ∈ Finset.Icc 1 (N : ℤ), dx * u i) ∧
    (∀ c, forwardELRKFV3WenoStep N a b α dx dt (fun _ ↦ c) = fun _ ↦ c) :=
  ⟨fun u j ↦ (forwardELRKFVStepWith_core wenoPoly_props.1 wenoPoly_props.2.1 hN hdx a b α dt u).1 j,
    fun u ↦ (forwardELRKFVStepWith_core wenoPoly_props.1 wenoPoly_props.2.1 hN hdx a b α dt u).2,
    fun c ↦ forwardELRKFVStepWith_const wenoPoly_props.2.2 hN hdx a b α dt c⟩

/-- Output `N`-periodicity, unconditional discrete mass conservation, and constant-state
preservation for `forwardELRKFV3EnoStep`. -/
theorem forwardELRKFV3EnoStep_properties {N : ℕ} (hN : 1 ≤ N) {dx : ℝ} (hdx : 0 < dx)
    (a b α dt : ℝ) :
    (∀ u j, forwardELRKFV3EnoStep N a b α dx dt u (j + (N : ℤ)) =
      forwardELRKFV3EnoStep N a b α dx dt u j) ∧
    (∀ u, ∑ j ∈ Finset.Icc 1 (N : ℤ), dx * forwardELRKFV3EnoStep N a b α dx dt u j =
      ∑ i ∈ Finset.Icc 1 (N : ℤ), dx * u i) ∧
    (∀ c, forwardELRKFV3EnoStep N a b α dx dt (fun _ ↦ c) = fun _ ↦ c) :=
  ⟨fun u j ↦ (forwardELRKFVStepWith_core enoPoly_props.1 enoPoly_props.2.1 hN hdx a b α dt u).1 j,
    fun u ↦ (forwardELRKFVStepWith_core enoPoly_props.1 enoPoly_props.2.1 hN hdx a b α dt u).2,
    fun c ↦ forwardELRKFVStepWith_const enoPoly_props.2.2 hN hdx a b α dt c⟩

/-- Single-sweep and full-step 2D Strang-splitting periodic mass conservation and constant-state
preservation for all five forward EL-RK-FV 1D Burgers solvers (`forwardELRKFV1Step`,
`forwardELRKFV2WenoStep`, `forwardELRKFV2EnoStep`, `forwardELRKFV3WenoStep`, and
`forwardELRKFV3EnoStep`). -/
theorem fv2DStrangStep_forwardELRKFV_conservation_and_const {M Nx Ny : ℕ} (hM : 1 ≤ M)
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (a b α dt c : ℝ) (u : ℤ → ℤ → ℝ) :
    let sum2D := fun w : ℤ → ℤ → ℝ ↦
      ∑ i ∈ Finset.Icc 1 (Nx : ℤ), ∑ j ∈ Finset.Icc 1 (Ny : ℤ), dx * dy * w i j
    sum2D (fv2DSweepX M (piecewiseConstNodalRecon M) (forwardELRKFV1Step Nx a b α dx) dt u) =
        sum2D u ∧
      sum2D (fv2DSweepY M (piecewiseConstNodalRecon M) (forwardELRKFV1Step Ny a b α dy) dt u) =
        sum2D u ∧
      sum2D (fv2DStrangStep M (piecewiseConstNodalRecon M) (forwardELRKFV1Step Nx a b α dx)
        (forwardELRKFV1Step Ny a b α dy) dt u) = sum2D u ∧
      sum2D (fv2DStrangStep M (wenoAO3NodalRecon M wenoAO3DefaultEps dy)
        (forwardELRKFV2WenoStep Nx a b α dx) (forwardELRKFV2WenoStep Ny a b α dy) dt u) = sum2D u ∧
      sum2D (fv2DStrangStep M (eno3NodalRecon M dy)
        (forwardELRKFV2EnoStep Nx a b α dx) (forwardELRKFV2EnoStep Ny a b α dy) dt u) = sum2D u ∧
      sum2D (fv2DStrangStep M (wenoAO3NodalRecon M wenoAO3DefaultEps dy)
        (forwardELRKFV3WenoStep Nx a b α dx) (forwardELRKFV3WenoStep Ny a b α dy) dt u) = sum2D u ∧
      sum2D (fv2DStrangStep M (eno3NodalRecon M dy)
        (forwardELRKFV3EnoStep Nx a b α dx) (forwardELRKFV3EnoStep Ny a b α dy) dt u) = sum2D u ∧
      fv2DStrangStep M (wenoAO3NodalRecon M wenoAO3DefaultEps dy)
        (forwardELRKFV3WenoStep Nx a b α dx) (forwardELRKFV3WenoStep Ny a b α dy) dt
        (fun _ _ ↦ c) = (fun _ _ ↦ c) ∧
      fv2DStrangStep M (eno3NodalRecon M dy)
        (forwardELRKFV3EnoStep Nx a b α dx) (forwardELRKFV3EnoStep Ny a b α dy) dt
        (fun _ _ ↦ c) = (fun _ _ ↦ c) := by
  intro sum2D
  have hcancel_x : ∀ {s : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {τ : ℝ},
      (∀ w, ∑ i ∈ Finset.Icc 1 (Nx : ℤ), dx * s τ w i = ∑ i ∈ Finset.Icc 1 (Nx : ℤ), dx * w i) →
      ∀ w, ∑ i ∈ Finset.Icc 1 (Nx : ℤ), s τ w i = ∑ i ∈ Finset.Icc 1 (Nx : ℤ), w i := by
    intro s τ hs w; have h := hs w; rw [← Finset.mul_sum, ← Finset.mul_sum] at h
    exact mul_left_cancel₀ hdx.ne' h
  have hcancel_y : ∀ {s : ℝ → (ℤ → ℝ) → (ℤ → ℝ)} {τ : ℝ},
      (∀ w, ∑ j ∈ Finset.Icc 1 (Ny : ℤ), dy * s τ w j = ∑ j ∈ Finset.Icc 1 (Ny : ℤ), dy * w j) →
      ∀ w, ∑ j ∈ Finset.Icc 1 (Ny : ℤ), s τ w j = ∑ j ∈ Finset.Icc 1 (Ny : ℤ), w j := by
    intro s τ hs w; have h := hs w; rw [← Finset.mul_sum, ← Finset.mul_sum] at h
    exact mul_left_cancel₀ hdy.ne' h
  have hpc_avg : ∀ (v : ℤ → ℝ) (k : ℤ),
      (1 / 2 : ℝ) * ∑ l : Fin (M + 1), gaussLegendreRefWeight M l *
        piecewiseConstNodalRecon M v k l = v k := fun v k ↦ by
    simp_rw [piecewiseConstNodalRecon_def, ← Finset.sum_mul, ← mul_assoc,
      half_mul_sum_gaussLegendreRefWeight, one_mul]
  refine ⟨fv2DSweepX_mass_conservation dx dy hpc_avg
      (hcancel_x (forwardELRKFV1Step_properties hNx hdx a b α dt).2.1) u,
    fv2DSweepY_mass_conservation dx dy hpc_avg
      (hcancel_y (forwardELRKFV1Step_properties hNy hdy a b α dt).2.1) u,
    fv2DStrangStep_mass_conservation dx dy hpc_avg
      (hcancel_x (forwardELRKFV1Step_properties hNx hdx a b α (dt / 2)).2.1)
      (hcancel_y (forwardELRKFV1Step_properties hNy hdy a b α dt).2.1) u,
    fv2DStrangStep_wenoAO3_mass_conservation hM wenoAO3DefaultEps_pos hdy dx dy
      (hcancel_x (forwardELRKFV2WenoStep_properties hNx hdx a b α (dt / 2)).2.1)
      (hcancel_y (forwardELRKFV2WenoStep_properties hNy hdy a b α dt).2.1) u,
    fv2DStrangStep_eno3_mass_conservation hM hdy dx dy
      (hcancel_x (forwardELRKFV2EnoStep_properties hNx hdx a b α (dt / 2)).2.1)
      (hcancel_y (forwardELRKFV2EnoStep_properties hNy hdy a b α dt).2.1) u,
    fv2DStrangStep_wenoAO3_mass_conservation hM wenoAO3DefaultEps_pos hdy dx dy
      (hcancel_x (forwardELRKFV3WenoStep_properties hNx hdx a b α (dt / 2)).2.1)
      (hcancel_y (forwardELRKFV3WenoStep_properties hNy hdy a b α dt).2.1) u,
    fv2DStrangStep_eno3_mass_conservation hM hdy dx dy
      (hcancel_x (forwardELRKFV3EnoStep_properties hNx hdx a b α (dt / 2)).2.1)
      (hcancel_y (forwardELRKFV3EnoStep_properties hNy hdy a b α dt).2.1) u,
    fv2DStrangStep_const (fun k l ↦ by
      rw [wenoAO3NodalRecon_def, wenoAO3ReconPoly_const wenoAO3DefaultEps hdy hdy hdy c,
        Polynomial.eval_C])
      ((forwardELRKFV3WenoStep_properties hNx hdx a b α (dt / 2)).2.2 c)
      ((forwardELRKFV3WenoStep_properties hNy hdy a b α dt).2.2 c),
    fv2DStrangStep_const (fun k l ↦ ?_)
      ((forwardELRKFV3EnoStep_properties hNx hdx a b α (dt / 2)).2.2 c)
      ((forwardELRKFV3EnoStep_properties hNy hdy a b α dt).2.2 c)⟩
  have hrep := eno3ReconPoly_reproduces_deg_le_two hdy hdy hdy hdy hdy
    (q := Polynomial.C c) (by simp)
  have hs1 : -1 / 2 - (dy + dy) / dy < -1 / 2 - dy / dy := by
    rw [div_self hdy.ne', show (dy + dy) / dy = 2 by field_simp [hdy.ne']; ring]; norm_num
  have hs2 : -1 / 2 - dy / dy < -1 / 2 := by rw [div_self hdy.ne']; norm_num
  have hs3 : (1 / 2 : ℝ) < 1 / 2 + dy / dy := by rw [div_self hdy.ne']; norm_num
  have hs4 : 1 / 2 + dy / dy < 1 / 2 + (dy + dy) / dy := by
    rw [div_self hdy.ne', show (dy + dy) / dy = 2 by field_simp [hdy.ne']; ring]; norm_num
  rw [polyScaledAvg_C hs1, polyScaledAvg_C hs2, polyScaledAvg_C (by norm_num),
    polyScaledAvg_C hs3, polyScaledAvg_C hs4] at hrep
  rw [eno3NodalRecon_def, hrep, Polynomial.eval_C]
/-- 12-cell periodic Burgers shock–rarefaction profile jumping between `-1` and `3`. -/
def burgersPeriodic12ShockProfile (i : ℤ) : ℝ :=
  if 1 + (i - 1) % 12 ≤ 6 then (3 : ℝ) else (-1 : ℝ)
theorem burgersPeriodic12ShockProfile_def (i : ℤ) :
    burgersPeriodic12ShockProfile i = if 1 + (i - 1) % 12 ≤ 6 then (3 : ℝ) else (-1 : ℝ) := rfl
private lemma nonvacuity_raw_partition_lt {isM : ℤ → Prop} [DecidablePred isM] {l₀ k : ℤ}
    (hL : ¬ isM (l₀ - 1)) (hk : isM k) (hR : ¬ isM (l₀ + 11))
    (hk_in : k ∈ Finset.Icc l₀ (l₀ + 11)) :
    let P := partitionByMergedInterfaces isM l₀ 11
    (∃ p ∈ P, p.1 < p.2) ∧ P.length < 12 := by
  intro P
  obtain ⟨hmem, _⟩ := partitionByMergedInterfaces_invariants isM l₀ 11
  have hk_cov : ∃ p ∈ P, k ∈ Finset.Icc p.1 p.2 := by
    have htot := sum_map_Icc_partitionByMergedInterfaces isM
      (fun i ↦ if i = k then (1 : ℝ) else 0) l₀ 11
    have hsum1 : (∑ i ∈ Finset.Icc l₀ (l₀ + (11 : ℕ)), if i = k then (1 : ℝ) else 0) = 1 := by
      simp [Finset.mem_Icc.mp hk_in]
    rw [hsum1] at htot
    by_contra hnone; push Not at hnone
    have hzero : ∀ p ∈ P, (∑ i ∈ Finset.Icc p.1 p.2, if i = k then (1 : ℝ) else 0) = 0 :=
      fun p hp ↦ Finset.sum_eq_zero fun i hi ↦
        ite_eq_right fun (hEq : i = k) ↦ hnone p hp (hEq ▸ hi)
    have hmap0 : (P.map fun p ↦ ∑ i ∈ Finset.Icc p.1 p.2, if i = k then (1 : ℝ) else 0).sum = 0 :=
      List.sum_eq_zero fun x hx ↦ by
        rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx; exact hzero p hp
    change (P.map fun p ↦ ∑ i ∈ Finset.Icc p.1 p.2, if i = k then (1 : ℝ) else 0).sum = 1 at htot
    linarith
  obtain ⟨p, hp_mem, hp_in⟩ := hk_cov
  have h_unm := partitionByMergedInterfaces_outer_unmerged isM hL hR p hp_mem
  have hp_lt : p.1 < p.2 := by
    have hp_le := (hmem p hp_mem).1; rw [Finset.mem_Icc] at hp_in
    by_contra hge; have hEq : p.1 = p.2 := le_antisymm hp_le (not_lt.mp hge)
    have hp_r : p.2 = k := by omega
    exact h_unm.2 (hp_r ▸ hk)
  refine ⟨⟨p, hp_mem, hp_lt⟩, ?_⟩
  have hsum_card := sum_map_Icc_partitionByMergedInterfaces isM (fun _ ↦ (1 : ℝ)) l₀ 11
  simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one] at hsum_card
  have hlist_lb : ∀ (L : List (ℤ × ℤ)), p ∈ L → (∀ q ∈ L, q.1 ≤ q.2) → p.1 < p.2 →
      ((L.length : ℝ) + 1) ≤ (L.map fun q ↦ ((q.2 + 1 - q.1).toNat : ℝ)).sum := by
    intro L hmemL hleL hlt
    have hge1 : ∀ (K : List (ℤ × ℤ)), (∀ q ∈ K, q.1 ≤ q.2) →
        (K.length : ℝ) ≤ (K.map fun q ↦ ((q.2 + 1 - q.1).toNat : ℝ)).sum := fun K hK ↦ by
      induction K with
      | nil => simp
      | cons y ys ihy =>
        rw [List.map_cons, List.sum_cons, List.length_cons]; push_cast
        have hy : (1 : ℝ) ≤ ((y.2 + 1 - y.1).toNat : ℝ) := by
          have := hK y List.mem_cons_self; norm_cast; omega
        linarith [ihy fun q hq ↦ hK q (List.mem_cons_of_mem y hq)]
    induction L with
    | nil => simp at hmemL
    | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have hx_le := hleL x List.mem_cons_self
      rw [List.mem_cons] at hmemL
      rcases hmemL with rfl | hmem_qs
      · have hx2 : (2 : ℝ) ≤ ((p.2 + 1 - p.1).toNat : ℝ) := by norm_cast; omega
        have hxs := hge1 xs fun q hq ↦ hleL q (List.mem_cons_of_mem p hq)
        push_cast; linarith
      · have ih' := ih hmem_qs fun q hq ↦ hleL q (List.mem_cons_of_mem x hq)
        have hx1 : (1 : ℝ) ≤ ((x.2 + 1 - x.1).toNat : ℝ) := by norm_cast; omega
        push_cast; linarith
  have hcard_le := hlist_lb P hp_mem (fun q hq ↦ (hmem q hq).1) hp_lt
  have hsum12 : (P.map fun q ↦ ((q.2 + 1 - q.1).toNat : ℝ)).sum = 12 := by
    convert hsum_card using 2
    rw [show l₀ + ((11 : ℕ) : ℤ) + 1 - l₀ = 12 by ring]; norm_num
  have hlt_real : (P.length : ℝ) < 12 := by linarith
  exact_mod_cast hlt_real

private lemma burgersPeriodic12ShockProfile_interfaces :
    let u := burgersPeriodic12ShockProfile
    (∀ i, u (i + 12) = u i) ∧
      isPeriodicMergedWith 12 3 (-1) 1 u 6 ∧
      ¬ isPeriodicMergedWith 12 3 (-1) 1 u 9 ∧
      ∑ i ∈ Finset.Icc 1 (12 : ℤ), (1 : ℝ) * u i = 12 := by
  intro u
  have hu_per : ∀ i, u (i + 12) = u i := fun i ↦ by
    dsimp only [u]; rw [burgersPeriodic12ShockProfile_def, burgersPeriodic12ShockProfile_def,
      show i + 12 - 1 = (i - 1) + 12 by ring, Int.add_emod_right]
  have hv_eq : periodicize1D 12 u = u := periodicize1D_of_periodic hu_per
  have hval : ∀ k : ℤ,
      ((1 + (k - 1) % 12 ≤ 6 → u k = 3) ∧ (¬ (1 + (k - 1) % 12 ≤ 6) → u k = -1)) := fun k ↦ by
    dsimp only [u]; rw [burgersPeriodic12ShockProfile_def]
    exact ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩
  have hvals : u 1 = 3 ∧ u 2 = 3 ∧ u 3 = 3 ∧ u 4 = 3 ∧ u 5 = 3 ∧ u 6 = 3 ∧
      u 7 = -1 ∧ u 8 = -1 ∧ u 9 = -1 ∧ u 10 = -1 ∧ u 11 = -1 ∧ u 12 = -1 ∧
      u 13 = 3 ∧ u 14 = 3 ∧ u 15 = 3 :=
    ⟨(hval 1).1 (by omega), (hval 2).1 (by omega), (hval 3).1 (by omega),
      (hval 4).1 (by omega), (hval 5).1 (by omega), (hval 6).1 (by omega),
      (hval 7).2 (by omega), (hval 8).2 (by omega), (hval 9).2 (by omega),
      (hval 10).2 (by omega), (hval 11).2 (by omega), (hval 12).2 (by omega),
      (hval 13).1 (by omega), (hval 14).1 (by omega), (hval 15).1 (by omega)⟩
  have h6 : IsTroubledCellWith u 1 6 := by
    rw [isTroubledCellWith_iff_jump]; left; norm_num [hvals]
  have h6_etc_eq : effectiveTroubledCellsWith u 1 1 12 =
      6 :: effectiveTroubledCellsWith u 1 8 5 := by
    have hnt : ∀ k ∈ ({1, 2, 3, 4, 5} : Finset ℤ), ¬ IsTroubledCellWith u 1 k := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · have h0v : u 0 = -1 := (hval 0).2 (by omega)
        rw [isTroubledCellWith_iff_jump]; norm_num [hvals, h0v]
      · rw [isTroubledCellWith_iff_jump]; norm_num [hvals]
      · rw [isTroubledCellWith_iff_jump]; norm_num [hvals]
      · rw [isTroubledCellWith_iff_jump]; norm_num [hvals]
      · rw [isTroubledCellWith_iff_jump]; norm_num [hvals]
    rw [show (12 : ℕ) = 11 + 1 by rfl, effectiveTroubledCellsWith_succ_of_neg (hnt 1 (by simp)),
      show (1 : ℤ) + 1 = 2 by ring, show (11 : ℕ) = 10 + 1 by rfl,
      effectiveTroubledCellsWith_succ_of_neg (hnt 2 (by simp)), show (2 : ℤ) + 1 = 3 by ring,
      show (10 : ℕ) = 9 + 1 by rfl, effectiveTroubledCellsWith_succ_of_neg (hnt 3 (by simp)),
      show (3 : ℤ) + 1 = 4 by ring, show (9 : ℕ) = 8 + 1 by rfl,
      effectiveTroubledCellsWith_succ_of_neg (hnt 4 (by simp)), show (4 : ℤ) + 1 = 5 by ring,
      show (8 : ℕ) = 7 + 1 by rfl, effectiveTroubledCellsWith_succ_of_neg (hnt 5 (by simp)),
      show (5 : ℤ) + 1 = 6 by ring, show (7 : ℕ) = 5 + 2 by rfl,
      effectiveTroubledCellsWith_add_two_of_pos h6, show (6 : ℤ) + 2 = 8 by norm_num]
  have hm6 : isPeriodicMergedWith 12 3 (-1) 1 u 6 := by
    have h6_inf : 6 ∈ influenceRegionWith u 1 3 (-1) 6 ∧ 7 ∈ influenceRegionWith u 1 3 (-1) 6 := by
      obtain ⟨⟨_, hL⟩, ⟨hR, _⟩, _⟩ := influenceEndpoints_bounds u 1 3 (-1) 6
      rw [mem_influenceRegionWith_iff, mem_influenceRegionWith_iff]; exact ⟨by omega, by omega⟩
    refine ⟨6, by simp, ?_, ?_, ?_⟩
    · rw [hv_eq, show 1 + ((6 : ℤ) - 1) % ((12 : ℕ) : ℤ) = 6 by norm_num, h6_etc_eq]
      exact List.mem_cons_self
    · rw [hv_eq]; exact h6_inf.1
    · rw [hv_eq]; exact h6_inf.2
  have h9_not : ¬ isPeriodicMergedWith 12 3 (-1) 1 u 9 := by
    rintro ⟨j, hj, hetc, h1, h2⟩
    rw [hv_eq] at hetc h1 h2
    have hj_tr : IsTroubledCellWith u 1 j := by
      have hm := (mem_effectiveTroubledCellsWith hetc).2
      have hj_eq : j = (1 + (j - 1) % 12) + ((j - 1) / 12) * 12 := by
        have := Int.emod_add_mul_ediv (j - 1) 12; linarith [mul_comm (12 : ℤ) ((j - 1) / 12)]
      have hsh : ∀ m : ℤ, u (m + ((j - 1) / 12) * 12) = u m := fun m ↦
        xStar_add_zsmul (L := (0 : ℝ)) (by simpa using hu_per) m ((j - 1) / 12) |>.trans (by simp)
      exact hj_eq ▸ ((shift_troubled_and_influence hsh 1 3 (-1) (1 + (j - 1) % 12) 0).1).mpr hm
    rw [Finset.mem_Icc] at hj
    have hj7_not : j ≠ 7 := by
      rintro rfl
      have h7_etc : (7 : ℤ) ∈ effectiveTroubledCellsWith u 1 1 12 := by simpa using hetc
      rw [h6_etc_eq, List.mem_cons] at h7_etc
      rcases h7_etc with h76 | h7_tail
      · omega
      · have := (mem_effectiveTroubledCellsWith h7_tail).1.1; omega
    have hj12 : j = 12 := by
      have hnt : ∀ k ∈ ({8, 9, 10, 11} : Finset ℤ), ¬ IsTroubledCellWith u 1 k := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl
        · rw [isTroubledCellWith_iff_jump, show (8 : ℤ) - 1 = 7 by norm_num,
            show (8 : ℤ) + 1 = 9 by norm_num]; norm_num [hvals]
        · rw [isTroubledCellWith_iff_jump, show (9 : ℤ) - 1 = 8 by norm_num,
            show (9 : ℤ) + 1 = 10 by norm_num]; norm_num [hvals]
        · rw [isTroubledCellWith_iff_jump, show (10 : ℤ) - 1 = 9 by norm_num,
            show (10 : ℤ) + 1 = 11 by norm_num]; norm_num [hvals]
        · rw [isTroubledCellWith_iff_jump, show (11 : ℤ) - 1 = 10 by norm_num,
            show (11 : ℤ) + 1 = 12 by norm_num]; norm_num [hvals]
      by_contra hne
      exact hnt j (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) hj_tr
    subst hj12
    have h12_IV : ¬ IsTroubledTypeIVWith u 1 12 := by
      rintro ⟨_, _, hjump⟩
      rw [show (12 : ℤ) - 1 = 11 by norm_num] at hjump
      linarith [hvals.2.2.2.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.2.2.2.1]
    have hc2 : ¬ IsInfluenceCase2 u 3 (-1) 12 := by
      rw [isInfluenceCase2_iff, show (12 : ℤ) - 1 = 11 by norm_num,
        show (12 : ℤ) + 1 = 13 by norm_num,
        show (12 : ℤ) + 2 = 14 by norm_num, show (12 : ℤ) + 3 = 15 by norm_num]
      intro ⟨havg, _⟩; linarith [hvals.2.2.2.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.2.2.2.1,
        hvals.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hc3 : ¬ IsInfluenceCase3 u 3 (-1) 12 := by
      rw [isInfluenceCase3_iff, show (12 : ℤ) - 1 = 11 by norm_num,
        show (12 : ℤ) + 1 = 13 by norm_num,
        show (12 : ℤ) - 2 = 10 by norm_num, show (12 : ℤ) - 3 = 9 by norm_num]
      intro ⟨havg, _⟩; linarith [hvals.2.2.2.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.2.2.2.1,
        hvals.2.2.2.2.2.2.2.2.2.2.2.2.1]
    rw [mem_influenceRegionWith_iff] at h1
    have hL12 : influenceLeftWith u 1 3 (-1) 12 = 10 := by
      rw [influenceLeftWith_def, ite_eq_right h12_IV, ite_eq_right hc2, ite_eq_right hc3]; norm_num
    linarith [h1.1]
  have hsum_u : ∑ i ∈ Finset.Icc 1 (12 : ℤ), (1 : ℝ) * u i = 12 := by
    have hs : Finset.Icc (1 : ℤ) 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
    rw [hs]; simp only [one_mul]; norm_num [Finset.sum_insert, hvals]
  exact ⟨hu_per, hm6, h9_not, hsum_u⟩

/-- Non-vacuity witness on `N = 12`, `a = 3`, `b = -1`, `dx = 1`, `dt = 99 / 100`: the 12-cell
periodic shock–rarefaction profile satisfies all intended-domain hypotheses, exhibits genuine
troubled-cell merging (`periodicPostMergingBlocks = periodicRawBlocks` with strictly merged
multi-cell shock block and nontrivial cell count `M < 12`), exceeds the Eulerian CFL `1/3`, and
preserves exact mass conservation under `forwardELRKFV3WenoStep` and `forwardELRKFV3EnoStep`. -/
theorem burgersPeriodic12Shock_nonvacuity :
    let u := burgersPeriodic12ShockProfile
    let θ := 1 / elGlobalLambda 3 (-1)
    let raw := periodicRawBlocks 12 3 (-1) θ u
    let post := periodicPostMergingBlocks 12 3 (-1) θ 1 (99 / 100) u
    (∀ i, (-1 : ℝ) ≤ u i ∧ u i ≤ 3) ∧ (0 : ℝ) ≤ 99 / 100 ∧
      (99 / 100 : ℝ) < elGlobalLambda 3 (-1) * 1 ∧
      eulerian1DCFLStep 1 1 3 < (99 / 100 : ℝ) ∧ post = raw ∧
      (∃ p ∈ post, p.1 < p.2) ∧ post.length < 12 ∧
      (∑ j ∈ Finset.Icc 1 (12 : ℤ),
          (1 : ℝ) * forwardELRKFV3WenoStep 12 3 (-1) 3 1 (99 / 100) u j = 12) ∧
      (∑ j ∈ Finset.Icc 1 (12 : ℤ),
          (1 : ℝ) * forwardELRKFV3EnoStep 12 3 (-1) 3 1 (99 / 100) u j = 12) := by
  intro u θ raw post
  classical
  obtain ⟨hu_per, hm6, h9_not, hsum_u⟩ := burgersPeriodic12ShockProfile_interfaces
  have hv_eq : periodicize1D 12 u = u := periodicize1D_of_periodic hu_per
  have hbd : ∀ i, (-1 : ℝ) ≤ u i ∧ u i ≤ 3 := fun i ↦ by
    dsimp only [u]; rw [burgersPeriodic12ShockProfile_def]; split_ifs <;> norm_num
  have hlam : elGlobalLambda 3 (-1) = 1 := by rw [elGlobalLambda_def]; norm_num
  have hθ : θ = 1 := by dsimp only [θ]; rw [hlam, div_one]
  have heq := periodicPostMergingBlocks_eq_raw (by norm_num : 1 ≤ 12) (by norm_num : (-1 : ℝ) < 3)
    hbd one_pos (dt := 99 / 100) (by norm_num) (by rw [hlam]; norm_num)
    (θ := θ) (by rw [hθ, hlam]; norm_num)
  have hm18 : isPeriodicMergedWith 12 3 (-1) 1 u 18 := by
    obtain ⟨j, hj, hetc, h1, h2⟩ := hm6
    refine ⟨j + 12, ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_Icc] at hj ⊢; omega
    · have hmod : (j + 12 - 1) % (12 : ℤ) = (j - 1) % (12 : ℤ) := by
        rw [show j + 12 - 1 = (j - 1) + 12 by ring, Int.add_emod_right]
      simpa [hmod] using hetc
    · rw [hv_eq] at h1 ⊢
      exact ((shift_troubled_and_influence hu_per 1 3 (-1) j 6).2).mpr h1
    · rw [hv_eq] at h2 ⊢; rw [show (18 : ℤ) + 1 = (6 + 1) + 12 by ring]
      exact ((shift_troubled_and_influence hu_per 1 3 (-1) j 7).2).mpr h2
  set S := (Finset.Icc 0 ((12 : ℤ) - 1)).filter (fun k ↦ ¬ isPeriodicMergedWith 12 3 (-1) 1 u k)
  have hS_ne : S.Nonempty := ⟨9, Finset.mem_filter.mpr ⟨by simp, h9_not⟩⟩
  set k₀ := S.min' hS_ne
  have hk₀_mem := S.min'_mem hS_ne
  have hk₀_lo : 0 ≤ k₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₀_mem).1).1
  have hk₀_le9 : k₀ ≤ 9 := S.min'_le 9 (Finset.mem_filter.mpr ⟨by simp, h9_not⟩)
  have hk₀_not : ¬ isPeriodicMergedWith 12 3 (-1) 1 u k₀ := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_R : ¬ isPeriodicMergedWith 12 3 (-1) 1 u ((k₀ + 1) + 11) := by
    intro ⟨j, hj, hetc, h1, h2⟩
    refine hk₀_not ⟨j - 12, ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_Icc] at hj ⊢; omega
    · have h12m : (j - 12 - 1) % (12 : ℤ) = (j - 1) % (12 : ℤ) := by
        rw [show j - 12 - 1 = (j - 1) + (-1 : ℤ) * 12 by ring, Int.add_mul_emod_self_right]
      simpa [h12m] using hetc
    · have hj_eq : j = (j - 12) + 12 := by ring
      rw [hj_eq, show (k₀ + 1) + 11 = k₀ + 12 by ring] at h1; rw [hv_eq] at h1 ⊢
      exact ((shift_troubled_and_influence hu_per 1 3 (-1) (j - 12) k₀).2).mp h1
    · have hj_eq : j = (j - 12) + 12 := by ring
      rw [hj_eq, show (k₀ + 1) + 11 + 1 = (k₀ + 1) + 12 by ring] at h2; rw [hv_eq] at h2 ⊢
      exact ((shift_troubled_and_influence hu_per 1 3 (-1) (j - 12) (k₀ + 1)).2).mp h2
  have hraw_eq : raw = partitionByMergedInterfaces (isPeriodicMergedWith 12 3 (-1) 1 u)
      (k₀ + 1) 11 := by
    dsimp only [raw]; rw [hθ, periodicRawBlocks_def]; dsimp only
    change (if h : S.Nonempty then
        partitionByMergedInterfaces (isPeriodicMergedWith 12 3 (-1) 1 u) (S.min' h + 1) (12 - 1)
      else [(1, 12)]) = _
    rw [dite_eq_left hS_ne]
  have hkL : ¬ isPeriodicMergedWith 12 3 (-1) 1 u (k₀ + 1 - 1) := by simpa using hk₀_not
  have hpart_props : (∃ p ∈ raw, p.1 < p.2) ∧ raw.length < 12 := by
    rw [hraw_eq]
    by_cases h6_in : (6 : ℤ) ∈ Finset.Icc (k₀ + 1) ((k₀ + 1) + 11)
    · exact nonvacuity_raw_partition_lt (l₀ := k₀ + 1) (k := 6) hkL hm6 hk₀_R h6_in
    · have h18_in : (18 : ℤ) ∈ Finset.Icc (k₀ + 1) ((k₀ + 1) + 11) := by
        rw [Finset.mem_Icc] at h6_in ⊢; omega
      exact nonvacuity_raw_partition_lt (l₀ := k₀ + 1) (k := 18) hkL hm18 hk₀_R h18_in
  refine ⟨hbd, by norm_num, by rw [hlam]; norm_num, by rw [eulerian1DCFLStep_def]; norm_num,
    heq.2, ?_, ?_, ?_, ?_⟩
  · rw [show post = raw from heq.2]; exact hpart_props.1
  · rw [show post = raw from heq.2]; exact hpart_props.2
  · change ∑ j ∈ Finset.Icc 1 ((12 : ℕ) : ℤ),
        (1 : ℝ) * forwardELRKFV3WenoStep 12 3 (-1) 3 1 (99 / 100) u j = 12
    rw [(forwardELRKFV3WenoStep_properties (N := 12) (by norm_num) one_pos 3 (-1) 3 (99 / 100)).2.1]
    simpa using hsum_u
  · change ∑ j ∈ Finset.Icc 1 ((12 : ℕ) : ℤ),
        (1 : ℝ) * forwardELRKFV3EnoStep 12 3 (-1) 3 1 (99 / 100) u j = 12
    rw [(forwardELRKFV3EnoStep_properties (N := 12) (by norm_num) one_pos 3 (-1) 3 (99 / 100)).2.1]
    simpa using hsum_u
end PeriodicForwardELRKFV

end Papers.arxiv_2405_09835
