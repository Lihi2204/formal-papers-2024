module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19380.IterativeRegistration

/-!
# FFT-Accelerated Iterative Closed-Curve Elastic Registration (`Procedure 3`)

Formalization under standard Lean axioms of the FFT-accelerated iterative alternating registration
algorithm (`Procedure 3`) for closed curves discretized on uniform `(L + 1)`-node partitions of
`[0, 1]` in `d`-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`:

1. **Closed-curve discretized mismatch energy (`discrClosedMismatchEnergy`)**: the uniform `L`-panel
   closed-curve objective `(1 / L) * ∑_{l=0}^{L-1} ‖R q₁^{m ⊕ l} - √(γ̇_l) q₂(γ_l)‖^2`, its exact
   equality with the `(L + 1)`-node trapezoidal quadrature sum whenever `q₂` is closed and `γ`
   fixes `{0, 1}` (`discrClosedMismatchEnergy_eq_sum_trapWeight`), and its exact agreement with
   `discrMismatchEnergy₂` for `1`-periodic profiles
   (`discrClosedMismatchEnergy_eq_discrMismatchEnergy₂`).
2. **FFT-accelerated screening and iterative DP refinement (`procedure3RefineCouple`,
   `procedure3FirstIter`, `procedure3Step`, `procedure3Loop`, `procedure3`)**: replacing the
   `O(N^2)` sequential Kabsch–Umeyama sweep of `Procedure 2` by the `O(N log N)` `KU2` routine
   `kabschUmeyamaFFT`, refining the top `itop` shift-rotation couples `(m_i, R_i)` via
   general-grid multiresolution `adapt-DP` (`adaptDPGen`, default `lstrp = 30`), and iterating
   with stopping tolerance `tol` and iteration cap `iten`.
3. **Structural invariants, `Procedure 2` equivalence, zero-energy recovery, and 3D witness**:
   iteration bounds `1 ≤ out.iters ≤ iten + 1`, monotonic best energy, `SO(d)` and `d = 1`
   rotation guarantees, closed-curve endpoint periodicity of `β₁Reg`, `q₁Reg`, and `q₂Reg`,
   first-iteration selected-shift equivalence between `kabschUmeyamaFFT` and
   `procedure2ScreenCouples`, exact zero-energy recovery (`procedure3_energy_eq_zero_of_exact`),
   and a non-coplanar 3D closed-polygon registration witness
   (`procedure3_closedPolygon3D_energy_eq_zero`).

## Main declarations

* `discrClosedMismatchEnergy`, `discrClosedMismatchEnergy_def`, `discrClosedMismatchEnergy_nonneg`,
  `discrClosedMismatchEnergy_eq_sum_trapWeight`,
  `discrClosedMismatchEnergy_eq_discrMismatchEnergy₂`, `eq_of_discrShiftedRotEnergy_eq_zero`
* `Procedure3State`, `Procedure3Output`, `procedure3RefineCouple`, `procedure3RefineCouple_def`,
  `procedure3FirstIter`, `procedure3FirstIter_def`, `procedure3Step`, `procedure3Step_def`,
  `procedure3Loop`, `procedure3`, `procedure3_def`
* `procedure3Step_energy_le`, `procedure3_iters_bounds`, `procedure3_energy_le_firstIter`,
  `procedure3_shiftIdx_mem`, `procedure3_t₀_eq`, `procedure3_rot_mem_so`, `procedure3_rot_fin_one`,
  `procedure3_γ_zero`, `procedure3_γ_last`, `procedure3_γ_strictMono`, `procedure3_γ_mem_Icc`,
  `procedure3_β₁Reg`, `procedure3_q₁Reg`, `procedure3_β₂Reg`, `procedure3_q₂Reg`,
  `procedure3_energy_eq`, `procedure3_energy_nonneg`, `procedure3_β₁Reg_closed`,
  `procedure3_q₁Reg_closed`, `procedure3_q₂Reg_closed`
* `procedure3_firstIter_shifts_eq_sequential_ku`,
  `procedure3_firstIter_t₀_eq_procedure2ScreenCouples`, `procedure3_energy_eq_zero_of_exact`,
  `procedure3_closedPolygon3D_energy_eq_zero`

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 5, Procedure 3 (lines 1396–1453): `discrClosedMismatchEnergy`,
    `discrClosedMismatchEnergy_eq_sum_trapWeight`,
    `discrClosedMismatchEnergy_eq_discrMismatchEnergy₂`, `Procedure3State`, `Procedure3Output`,
    `procedure3RefineCouple`, `procedure3FirstIter`, `procedure3Step`, `procedure3Loop`,
    `procedure3`, `procedure3_iters_bounds`, `procedure3_q₂Reg_closed`,
    `procedure3_firstIter_shifts_eq_sequential_ku`,
    `procedure3_firstIter_t₀_eq_procedure2ScreenCouples`, `procedure3_energy_eq_zero_of_exact`,
    `procedure3_closedPolygon3D_energy_eq_zero`.

## Formalization Notes

None.
-/

public section

open Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2409_19380

/-! ### 1. Closed-Curve Discretized Mismatch Energy and Trapezoidal Equivalence -/

/-- Closed-curve discretized mismatch energy on the uniform `(L + 1)`-node partition:
`(1 / L) * ∑_{l=0}^{L-1} ‖R q₁^{m ⊕ l} - √(γ̇_l) • cubicSplineInterp P q₂ (γ_l)‖^2`. -/
@[expose] noncomputable def discrClosedMismatchEnergy {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (m : Fin L) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin (L + 1) → ℝ) : ℝ :=
  let P := uniformUnitPartition (Nat.succ_le_succ (NeZero.one_le : 1 ≤ L))
  (1 / (L : ℝ)) * ∑ l : Fin L,
    ‖Matrix.toEuclideanLin R (shiftedClosedNodes q₁ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩) -
      Real.sqrt (P.discreteDeriv γ ⟨l.1, Nat.lt_succ_of_lt l.2⟩) •
        cubicSplineInterp P q₂ (γ ⟨l.1, Nat.lt_succ_of_lt l.2⟩)‖ ^ 2

/-- Definitional unfolding of `discrClosedMismatchEnergy`. -/
theorem discrClosedMismatchEnergy_def {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (m : Fin L) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin (L + 1) → ℝ) :
    discrClosedMismatchEnergy q₁ q₂ m R γ =
      let P := uniformUnitPartition (Nat.succ_le_succ (NeZero.one_le : 1 ≤ L))
      (1 / (L : ℝ)) * ∑ l : Fin L,
        ‖Matrix.toEuclideanLin R (shiftedClosedNodes q₁ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩) -
          Real.sqrt (P.discreteDeriv γ ⟨l.1, Nat.lt_succ_of_lt l.2⟩) •
            cubicSplineInterp P q₂ (γ ⟨l.1, Nat.lt_succ_of_lt l.2⟩)‖ ^ 2 := rfl

/-- Nonnegativity of `discrClosedMismatchEnergy`. -/
theorem discrClosedMismatchEnergy_nonneg {d L : ℕ} [NeZero L]
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (m : Fin L) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin (L + 1) → ℝ) :
    0 ≤ discrClosedMismatchEnergy q₁ q₂ m R γ := by
  rw [discrClosedMismatchEnergy_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Closed-curve trapezoidal reduction: whenever `q₂` is closed (`q₂ ⟨L, _⟩ = q₂ ⟨0, _⟩`) and `γ`
fixes `0` and `1`, `discrClosedMismatchEnergy` equals the full `(L + 1)`-node uniform trapezoidal
sum. -/
theorem discrClosedMismatchEnergy_eq_sum_trapWeight {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    (q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    {q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₂ : q₂ ⟨L, Nat.lt_succ_self L⟩ = q₂ ⟨0, Nat.zero_lt_succ L⟩)
    (m : Fin L) (R : Matrix (Fin d) (Fin d) ℝ)
    {γ : Fin (L + 1) → ℝ}
    (hγ0 : γ ⟨0, Nat.zero_lt_succ L⟩ = 0)
    (hγL : γ ⟨L, Nat.lt_succ_self L⟩ = 1) :
    let P := uniformUnitPartition hN
    discrClosedMismatchEnergy q₁ q₂ m R γ =
      ∑ l : Fin (L + 1), P.trapWeight l *
        ‖Matrix.toEuclideanLin R (shiftedClosedNodes q₁ m l) -
          Real.sqrt (P.discreteDeriv γ l) • cubicSplineInterp P q₂ (γ l)‖ ^ 2 := by
  intro P
  let f : Fin (L + 1) → ℝ := fun l ↦
    ‖Matrix.toEuclideanLin R (shiftedClosedNodes q₁ m l) -
      Real.sqrt (P.discreteDeriv γ l) • cubicSplineInterp P q₂ (γ l)‖ ^ 2
  have hγL_pts : γ ⟨L, Nat.lt_succ_self L⟩ = P.pts ⟨L, Nat.lt_succ_self L⟩ :=
    hγL.trans P.pts_last.symm
  have hγ0_pts : γ ⟨0, Nat.zero_lt_succ L⟩ = P.pts ⟨0, Nat.zero_lt_succ L⟩ :=
    hγ0.trans P.pts_zero.symm
  have hderiv : P.discreteDeriv γ ⟨L, Nat.lt_succ_self L⟩ =
      P.discreteDeriv γ ⟨0, Nat.zero_lt_succ L⟩ := P.discreteDeriv_last γ
  have hf : f ⟨L, Nat.lt_succ_self L⟩ = f ⟨0, Nat.zero_lt_succ L⟩ := by
    dsimp only [f]
    rw [shiftedClosedNodes_closed_endpoints, hderiv, hγL_pts, hγ0_pts,
      cubicSplineInterp_pts, cubicSplineInterp_pts, hq₂]
  have htrap := sum_uniform_trapWeight_of_closed hN hf
  simp only [Nat.add_sub_cancel] at htrap
  exact htrap.symm

/-- Exact agreement of `discrClosedMismatchEnergy` with `discrMismatchEnergy₂` when `q₁` samples a
`1`-periodic profile `Q₁` on `uniformUnitPartition hN`, `q₂` is closed, and `γ` fixes `0` and
`1`. -/
theorem discrClosedMismatchEnergy_eq_discrMismatchEnergy₂ {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    {Q₁ : ℝ → EuclideanSpace ℝ (Fin d)} (hQ₁ : Function.Periodic Q₁ 1)
    {q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : ∀ j : Fin (L + 1), q₁ j = Q₁ ((uniformUnitPartition hN).pts j))
    (hq₂ : q₂ ⟨L, Nat.lt_succ_self L⟩ = q₂ ⟨0, Nat.zero_lt_succ L⟩)
    (m : Fin L) (R : Matrix (Fin d) (Fin d) ℝ)
    {γ : Fin (L + 1) → ℝ}
    (hγ0 : γ ⟨0, Nat.zero_lt_succ L⟩ = 0)
    (hγL : γ ⟨L, Nat.lt_succ_self L⟩ = 1) :
    let P := uniformUnitPartition hN
    discrClosedMismatchEnergy q₁ q₂ m R γ =
      discrMismatchEnergy₂ P Q₁ (cubicSplineInterp P q₂)
        (P.pts ⟨m.1, Nat.lt_succ_of_lt m.2⟩) R γ := by
  intro P
  rw [discrClosedMismatchEnergy_eq_sum_trapWeight hN q₁ hq₂ m R hγ0 hγL, discrMismatchEnergy₂_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [shiftedClosedNodes_eq_periodic_sample hN hQ₁ hq₁ m l]

/-- Nodal alignment characterization of zero `discrShiftedRotEnergy`:
`discrShiftedRotEnergy q₁ q₂ m R = 0` implies `R (shiftedClosedNodes q₂ m l) = q₁ l` on all `L`
distinct uniform-partition panels `0 ≤ l < L`. -/
theorem eq_of_discrShiftedRotEnergy_eq_zero {d L : ℕ} [NeZero L]
    {q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    {m : Fin L} {R : Matrix (Fin d) (Fin d) ℝ}
    (h0 : discrShiftedRotEnergy q₁ q₂ m R = 0) (l : Fin L) :
    Matrix.toEuclideanLin R (shiftedClosedNodes q₂ m ⟨l.1, Nat.lt_succ_of_lt l.2⟩) =
      q₁ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ := by
  have hL_pos : (0 : ℝ) < 1 / (L : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos L))
  rw [discrShiftedRotEnergy_def] at h0
  rcases mul_eq_zero.mp h0 with hdiv | hsum
  · exact absurd hdiv hL_pos.ne'
  · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum l
      (Finset.mem_univ l)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hterm))).symm

/-! ### 2. FFT-Accelerated Screening, Top-`itop` Refinement, and Iterative Loop -/

/-- Tracked candidate state `(m, R, γ, E^{curr}, q̂₁, q̂₂)` across iterations of FFT-accelerated
closed-curve registration. -/
@[ext]
structure Procedure3State (d L : ℕ) where
  /-- Candidate starting-point index `m : Fin L`. -/
  shiftIdx : Fin L
  /-- Candidate rotation matrix `R ∈ SO(d)`. -/
  rot : Matrix (Fin d) (Fin d) ℝ
  /-- Candidate discretized diffeomorphism `γ : Fin (L + 1) → ℝ`. -/
  γ : Fin (L + 1) → ℝ
  /-- Candidate discrete energy `E^{curr}`. -/
  energy : ℝ
  /-- Rotated-and-shifted first SRVF samples `q̂₁(t_l) = R q₁^{m ⊕ l}`. -/
  q₁Reg : Fin (L + 1) → EuclideanSpace ℝ (Fin d)
  /-- Warped second SRVF samples `q̂₂(t_l) = √(γ̇_l) • cubicSplineInterp P q₂ (γ_l)`. -/
  q₂Reg : Fin (L + 1) → EuclideanSpace ℝ (Fin d)

/-- Full output record of FFT-accelerated iterative closed-curve elastic registration. -/
@[ext]
structure Procedure3Output (d L : ℕ) where
  /-- Selected starting-point shift index `m ∈ K_idx`. -/
  shiftIdx : Fin L
  /-- Selected starting-point parameter `t_m = m / L`. -/
  t₀ : ℝ
  /-- Selected rotation matrix `R ∈ SO(d)`. -/
  rot : Matrix (Fin d) (Fin d) ℝ
  /-- Selected discretized warping diffeomorphism `γ : Fin (L + 1) → ℝ`. -/
  γ : Fin (L + 1) → ℝ
  /-- Final discretized closed-curve mismatch energy `E^{discr}(t_m, R, γ)`. -/
  energy : ℝ
  /-- Number of executed loop iterations (`1 ≤ iters ≤ iten + 1`). -/
  iters : ℕ
  /-- Registered first curve samples `β̂₁(t_l) = R β₁^{m ⊕ l}`. -/
  β₁Reg : Fin (L + 1) → EuclideanSpace ℝ (Fin d)
  /-- Registered first SRVF samples `q̂₁(t_l) = R q₁^{m ⊕ l}`. -/
  q₁Reg : Fin (L + 1) → EuclideanSpace ℝ (Fin d)
  /-- Registered second curve samples `β̂₂(t_l) = cubicSplineInterp P β₂ (γ_l)`. -/
  β₂Reg : Fin (L + 1) → EuclideanSpace ℝ (Fin d)
  /-- Registered second SRVF samples `q̂₂(t_l) = √(γ̇_l) • cubicSplineInterp P q₂ (γ_l)`. -/
  q₂Reg : Fin (L + 1) → EuclideanSpace ℝ (Fin d)

/-- Dynamic-programming refinement of a shift-rotation couple `(m, R)` on the uniform `(L + 1)`-node
closed-curve partition using general-grid multiresolution `adapt-DP` (`adaptDPGen`) with strip
half-width `lstrp` (default `30`). -/
@[expose] noncomputable def procedure3RefineCouple {d L : ℕ} [NeZero L]
    (ω : ℕ) (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (c : Fin L × Matrix (Fin d) (Fin d) ℝ) (lstrp : ℕ := 30) : Procedure3State d L :=
  let P := uniformUnitPartition (Nat.succ_le_succ (NeZero.one_le : 1 ≤ L))
  let q₂Interp := cubicSplineInterp P q₂
  let q₁Reg : Fin (L + 1) → EuclideanSpace ℝ (Fin d) :=
    fun l ↦ Matrix.toEuclideanLin c.2 (shiftedClosedNodes q₁ c.1 l)
  let γ := adaptDPGen P P q₁Reg q₂Interp ω lstrp
  let q₂Reg : Fin (L + 1) → EuclideanSpace ℝ (Fin d) :=
    fun l ↦ Real.sqrt (P.discreteDeriv γ l) • q₂Interp (γ l)
  { shiftIdx := c.1
    rot := c.2
    γ := γ
    energy := discrClosedMismatchEnergy q₁ q₂ c.1 c.2 γ
    q₁Reg := q₁Reg
    q₂Reg := q₂Reg }

/-- Definitional unfolding of `procedure3RefineCouple`. -/
theorem procedure3RefineCouple_def {d L : ℕ} [NeZero L]
    (ω : ℕ) (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (c : Fin L × Matrix (Fin d) (Fin d) ℝ) (lstrp : ℕ := 30) :
    procedure3RefineCouple ω q₁ q₂ c lstrp =
      let P := uniformUnitPartition (Nat.succ_le_succ (NeZero.one_le : 1 ≤ L))
      let q₂Interp := cubicSplineInterp P q₂
      let q₁Reg := fun l ↦ Matrix.toEuclideanLin c.2 (shiftedClosedNodes q₁ c.1 l)
      let γ := adaptDPGen P P q₁Reg q₂Interp ω lstrp
      { shiftIdx := c.1
        rot := c.2
        γ := γ
        energy := discrClosedMismatchEnergy q₁ q₂ c.1 c.2 γ
        q₁Reg := q₁Reg
        q₂Reg := fun l ↦ Real.sqrt (P.discreteDeriv γ l) • q₂Interp (γ l) } := rfl

/-- First-iteration body (`iter = 1`) of `procedure3`: executes `kabschUmeyamaFFT K_idx itop q₂ q₁`
and refines all selected couples, falling back to `(K_idx.min' hK, 1)` only if `itop = 0`. -/
@[expose] noncomputable def procedure3FirstIter {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty) (itop ω : ℕ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) : Procedure3State d L :=
  match kabschUmeyamaFFT K_idx itop q₂ q₁ with
  | [] => procedure3RefineCouple ω q₁ q₂ (K_idx.min' hK, 1) lstrp
  | c₀ :: cs =>
    selectMinBy Procedure3State.energy
      (procedure3RefineCouple ω q₁ q₂ c₀ lstrp)
      (cs.map fun c ↦ procedure3RefineCouple ω q₁ q₂ c lstrp)

/-- Definitional unfolding of `procedure3FirstIter`. -/
theorem procedure3FirstIter_def {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty) (itop ω : ℕ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    procedure3FirstIter K_idx hK itop ω q₁ q₂ lstrp =
      match kabschUmeyamaFFT K_idx itop q₂ q₁ with
      | [] => procedure3RefineCouple ω q₁ q₂ (K_idx.min' hK, 1) lstrp
      | c₀ :: cs =>
        selectMinBy Procedure3State.energy
          (procedure3RefineCouple ω q₁ q₂ c₀ lstrp)
          (cs.map fun c ↦ procedure3RefineCouple ω q₁ q₂ c lstrp) := rfl

/-- Subsequent iteration step of `procedure3`: runs `kabschUmeyamaFFT K_idx itop st.q₂Reg q₁`,
refines each returned couple via dynamic programming, and updates the best state `st`. -/
@[expose] noncomputable def procedure3Step {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (itop ω : ℕ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (st : Procedure3State d L) (lstrp : ℕ := 30) : Procedure3State d L :=
  let couples := kabschUmeyamaFFT K_idx itop st.q₂Reg q₁
  selectMinBy Procedure3State.energy st
    (couples.map fun c ↦ procedure3RefineCouple ω q₁ q₂ c lstrp)

/-- Definitional unfolding of `procedure3Step`. -/
theorem procedure3Step_def {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (itop ω : ℕ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (st : Procedure3State d L) (lstrp : ℕ := 30) :
    procedure3Step K_idx itop ω q₁ q₂ st lstrp =
      selectMinBy Procedure3State.energy st
        ((kabschUmeyamaFFT K_idx itop st.q₂Reg q₁).map
          fun c ↦ procedure3RefineCouple ω q₁ q₂ c lstrp) := rfl

/-- Tail-recursive repeat-until loop (`iter ≥ 2`) for `procedure3`, terminating as soon as
`|st'.energy - st.energy| < tol` or `iten < iter`. -/
noncomputable def procedure3Loop {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (itop ω iten : ℕ) (tol : ℝ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (iter : ℕ) (st : Procedure3State d L) (lstrp : ℕ := 30) : Procedure3State d L × ℕ :=
  let st' := procedure3Step K_idx itop ω q₁ q₂ st lstrp
  if |st'.energy - st.energy| < tol ∨ iten < iter then
    (st', iter)
  else
    procedure3Loop K_idx itop ω iten tol q₁ q₂ (iter + 1) st' lstrp
termination_by (iten + 1) - iter
decreasing_by
  have : ¬ iten < iter := fun h ↦ ‹¬ (_ ∨ iten < iter)› (Or.inr h)
  omega

/-- Unfolding equation for `procedure3Loop`. -/
theorem procedure3Loop_def {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (itop ω iten : ℕ) (tol : ℝ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (iter : ℕ) (st : Procedure3State d L) (lstrp : ℕ := 30) :
    procedure3Loop K_idx itop ω iten tol q₁ q₂ iter st lstrp =
      let st' := procedure3Step K_idx itop ω q₁ q₂ st lstrp
      if |st'.energy - st.energy| < tol ∨ iten < iter then
        (st', iter)
      else
        procedure3Loop K_idx itop ω iten tol q₁ q₂ (iter + 1) st' lstrp := by
  rw [procedure3Loop]

/-- FFT-accelerated iterative closed-curve elastic registration on the uniform `(L + 1)`-node
partition with iteration cap `iten` (default `10`), stopping tolerance `tol` (default `10^{-6}`),
and adapting-strip half-width `lstrp` (default `30`). -/
@[expose] noncomputable def procedure3 {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω : ℕ) (iten : ℕ := 10) (tol : ℝ := (10 : ℝ) ^ (-6 : ℤ))
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (lstrp : ℕ := 30) : Procedure3Output d L :=
  let P := uniformUnitPartition (Nat.succ_le_succ (NeZero.one_le : 1 ≤ L))
  let st₁ := procedure3FirstIter K_idx hK itop ω q₁ q₂ lstrp
  let final : Procedure3State d L × ℕ :=
    if |st₁.energy - procInitialEnergy| < tol ∨ iten < 1 then
      (st₁, 1)
    else
      procedure3Loop K_idx itop ω iten tol q₁ q₂ 2 st₁ lstrp
  let best := final.1
  { shiftIdx := best.shiftIdx
    t₀ := P.pts ⟨best.shiftIdx.1, Nat.lt_succ_of_lt best.shiftIdx.2⟩
    rot := best.rot
    γ := best.γ
    energy := best.energy
    iters := final.2
    β₁Reg := fun l ↦ Matrix.toEuclideanLin best.rot (shiftedClosedNodes β₁ best.shiftIdx l)
    q₁Reg := best.q₁Reg
    β₂Reg := fun l ↦ cubicSplineInterp P β₂ (best.γ l)
    q₂Reg := best.q₂Reg }

/-- Definitional unfolding of `procedure3`. -/
theorem procedure3_def {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (lstrp : ℕ := 30) :
    procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp =
      let P := uniformUnitPartition (Nat.succ_le_succ (NeZero.one_le : 1 ≤ L))
      let st₁ := procedure3FirstIter K_idx hK itop ω q₁ q₂ lstrp
      let final :=
        if |st₁.energy - procInitialEnergy| < tol ∨ iten < 1 then
          (st₁, 1)
        else
          procedure3Loop K_idx itop ω iten tol q₁ q₂ 2 st₁ lstrp
      { shiftIdx := final.1.shiftIdx
        t₀ := P.pts ⟨final.1.shiftIdx.1, Nat.lt_succ_of_lt final.1.shiftIdx.2⟩
        rot := final.1.rot
        γ := final.1.γ
        energy := final.1.energy
        iters := final.2
        β₁Reg := fun l ↦
          Matrix.toEuclideanLin final.1.rot (shiftedClosedNodes β₁ final.1.shiftIdx l)
        q₁Reg := final.1.q₁Reg
        β₂Reg := fun l ↦ cubicSplineInterp P β₂ (final.1.γ l)
        q₂Reg := final.1.q₂Reg } := rfl

/-! ### 3. Termination, Periodicity, `Procedure 2` Agreement, and Zero-Energy Recovery -/

/-- Best-energy monotonicity of `procedure3Step`: each iteration never increases the tracked best
energy. -/
theorem procedure3Step_energy_le {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (itop ω : ℕ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (st : Procedure3State d L) (lstrp : ℕ := 30) :
    (procedure3Step K_idx itop ω q₁ q₂ st lstrp).energy ≤ st.energy :=
  selectMinBy_le_init Procedure3State.energy st _

private def IsValidProc3State {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (ω : ℕ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (lstrp : ℕ) (st : Procedure3State d L) : Prop :=
  ∃ c : Fin L × Matrix (Fin d) (Fin d) ℝ,
    c.1 ∈ K_idx ∧ c.2 ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ ∧
      st = procedure3RefineCouple ω q₁ q₂ c lstrp

private lemma isValidProc3State_firstIter {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty) (itop ω : ℕ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ) :
    IsValidProc3State K_idx ω q₁ q₂ lstrp (procedure3FirstIter K_idx hK itop ω q₁ q₂ lstrp) := by
  rw [procedure3FirstIter_def K_idx hK itop ω q₁ q₂ lstrp]
  split
  · exact ⟨(K_idx.min' hK, 1), Finset.min'_mem K_idx hK, OneMemClass.one_mem _, rfl⟩
  · next c₀ cs hscr =>
    have hmem := selectMinBy_mem Procedure3State.energy
      (procedure3RefineCouple ω q₁ q₂ c₀ lstrp)
      (cs.map fun c ↦ procedure3RefineCouple ω q₁ q₂ c lstrp)
    rw [← List.map_cons (f := fun c ↦ procedure3RefineCouple ω q₁ q₂ c lstrp)] at hmem
    rcases List.mem_map.mp hmem with ⟨c, hc_list, heq⟩
    have hc_fft : c ∈ kabschUmeyamaFFT K_idx itop q₂ q₁ := hscr ▸ hc_list
    rcases mem_kabschUmeyamaFFT hc_fft with ⟨hcK, -, hcSO⟩
    exact ⟨c, hcK, hcSO, heq.symm⟩

private lemma isValidProc3State_step {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (itop ω : ℕ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ)
    {st : Procedure3State d L} (hst : IsValidProc3State K_idx ω q₁ q₂ lstrp st) :
    IsValidProc3State K_idx ω q₁ q₂ lstrp (procedure3Step K_idx itop ω q₁ q₂ st lstrp) := by
  rw [procedure3Step_def K_idx itop ω q₁ q₂ st lstrp]
  have hmem := selectMinBy_mem Procedure3State.energy st
    ((kabschUmeyamaFFT K_idx itop st.q₂Reg q₁).map
      fun c ↦ procedure3RefineCouple ω q₁ q₂ c lstrp)
  rcases List.mem_cons.mp hmem with heq | hmap
  · rwa [heq]
  · rcases List.mem_map.mp hmap with ⟨c, hc_fft, heq⟩
    rcases mem_kabschUmeyamaFFT hc_fft with ⟨hcK, -, hcSO⟩
    exact ⟨c, hcK, hcSO, heq.symm⟩

private lemma procedure3Loop_props {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (itop ω iten : ℕ) (tol : ℝ)
    (q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ) :
    ∀ (iter : ℕ) (st : Procedure3State d L),
      iter ≤ iten + 1 →
      IsValidProc3State K_idx ω q₁ q₂ lstrp st →
      let res := procedure3Loop K_idx itop ω iten tol q₁ q₂ iter st lstrp
      iter ≤ res.2 ∧ res.2 ≤ iten + 1 ∧ res.1.energy ≤ st.energy ∧
        IsValidProc3State K_idx ω q₁ q₂ lstrp res.1 := by
  intro iter st hiter hst
  suffices haux : ∀ (fuel iter : ℕ) (st : Procedure3State d L),
      (iten + 1) - iter ≤ fuel →
      iter ≤ iten + 1 →
      IsValidProc3State K_idx ω q₁ q₂ lstrp st →
      let res := procedure3Loop K_idx itop ω iten tol q₁ q₂ iter st lstrp
      iter ≤ res.2 ∧ res.2 ≤ iten + 1 ∧ res.1.energy ≤ st.energy ∧
        IsValidProc3State K_idx ω q₁ q₂ lstrp res.1 from
    haux ((iten + 1) - iter) iter st le_rfl hiter hst
  intro fuel
  induction fuel with
  | zero =>
    intro iter st hfuel hiter hst
    dsimp only
    rw [procedure3Loop]
    split_ifs with hstop
    · exact ⟨le_rfl, hiter, procedure3Step_energy_le K_idx itop ω q₁ q₂ st lstrp,
        isValidProc3State_step K_idx itop ω q₁ q₂ lstrp hst⟩
    · have hnot : ¬ iten < iter := fun h ↦ hstop (Or.inr h)
      omega
  | succ fuel ih =>
    intro iter st hfuel hiter hst
    dsimp only
    rw [procedure3Loop]
    split_ifs with hstop
    · exact ⟨le_rfl, hiter, procedure3Step_energy_le K_idx itop ω q₁ q₂ st lstrp,
        isValidProc3State_step K_idx itop ω q₁ q₂ lstrp hst⟩
    · have hnot : ¬ iten < iter := fun h ↦ hstop (Or.inr h)
      have hnext : iter + 1 ≤ iten + 1 := by omega
      have hfuel' : (iten + 1) - (iter + 1) ≤ fuel := by omega
      have hst' : IsValidProc3State K_idx ω q₁ q₂ lstrp
          (procedure3Step K_idx itop ω q₁ q₂ st lstrp) :=
        isValidProc3State_step K_idx itop ω q₁ q₂ lstrp hst
      rcases ih (iter + 1) (procedure3Step K_idx itop ω q₁ q₂ st lstrp) hfuel' hnext hst' with
        ⟨hlo, hhi, hE, hval⟩
      exact ⟨by omega, hhi,
        hE.trans (procedure3Step_energy_le K_idx itop ω q₁ q₂ st lstrp), hval⟩

private lemma procedure3_valid_and_bounds {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ) :
    let out := procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    let st₁ := procedure3FirstIter K_idx hK itop ω q₁ q₂ lstrp
    1 ≤ out.iters ∧ out.iters ≤ iten + 1 ∧ out.energy ≤ st₁.energy ∧
      ∃ c : Fin L × Matrix (Fin d) (Fin d) ℝ,
        c.1 ∈ K_idx ∧ c.2 ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ ∧
        out.shiftIdx = c.1 ∧ out.rot = c.2 ∧
        out.γ = (procedure3RefineCouple ω q₁ q₂ c lstrp).γ ∧
        out.energy = (procedure3RefineCouple ω q₁ q₂ c lstrp).energy ∧
        out.q₁Reg = (procedure3RefineCouple ω q₁ q₂ c lstrp).q₁Reg ∧
        out.q₂Reg = (procedure3RefineCouple ω q₁ q₂ c lstrp).q₂Reg := by
  intro out st₁
  have hst₁ := isValidProc3State_firstIter K_idx hK itop ω q₁ q₂ lstrp
  dsimp only [out, st₁, procedure3]
  split_ifs with hstop
  · rcases hst₁ with ⟨c, hcK, hcSO, hceq⟩
    refine ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le iten), le_rfl, c, hcK, hcSO, ?_⟩
    rw [hceq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hnot : ¬ iten < 1 := fun h ↦ hstop (Or.inr h)
    have h2 : 2 ≤ iten + 1 := by omega
    rcases procedure3Loop_props K_idx itop ω iten tol q₁ q₂ lstrp 2
        (procedure3FirstIter K_idx hK itop ω q₁ q₂ lstrp) h2 hst₁ with
      ⟨hlo, hhi, hE, c, hcK, hcSO, hceq⟩
    refine ⟨by omega, hhi, hE, c, hcK, hcSO, ?_⟩
    rw [hceq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Termination and iteration-count bounds `1 ≤ out.iters ≤ iten + 1` for `procedure3`. -/
theorem procedure3_iters_bounds {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    let out := procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    1 ≤ out.iters ∧ out.iters ≤ iten + 1 := by
  rcases procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp with ⟨h1, h2, -⟩
  exact ⟨h1, h2⟩

/-- Final energy of `procedure3` is at most the best energy obtained in iteration `1`. -/
theorem procedure3_energy_le_firstIter {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).energy ≤
      (procedure3FirstIter K_idx hK itop ω q₁ q₂ lstrp).energy :=
  (procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.1

/-- Selected shift index `(procedure3 ...).shiftIdx` belongs to `K_idx`. -/
theorem procedure3_shiftIdx_mem {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).shiftIdx ∈ K_idx := by
  rcases (procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, hcK, -, hidx, -⟩
  rwa [hidx]

/-- Selected parameter shift `(procedure3 ...).t₀` equals `t_m = m / L` on the uniform partition. -/
theorem procedure3_t₀_eq {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    let out := procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.t₀ = (uniformUnitPartition hN).pts ⟨out.shiftIdx.1, Nat.lt_succ_of_lt out.shiftIdx.2⟩ :=
  rfl

/-- Selected rotation `(procedure3 ...).rot` belongs to `SO(d)`. -/
theorem procedure3_rot_mem_so {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).rot ∈
      Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  rcases (procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, hcSO, -, hrot, -⟩
  rwa [hrot]

/-- In dimension `d = 1`, `(procedure3 ...).rot = 1`. -/
@[simp, grind =]
theorem procedure3_rot_fin_one {L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    (procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).rot = 1 :=
  (specialOrthogonalGroup_fin_one_eq_singleton_one _).mp
    (procedure3_rot_mem_so K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp)

/-- Initial boundary value `(procedure3 ...).γ 0 = 0`. -/
@[simp, grind =]
theorem procedure3_γ_zero {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).γ 0 = 0 := by
  rcases (procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, -, -, hγ, -⟩
  rw [hγ]
  exact adaptDPGen_zero _ _ _ _ ω lstrp

/-- Terminal boundary value `(procedure3 ...).γ ⟨L, _⟩ = 1`. -/
@[simp, grind =]
theorem procedure3_γ_last {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).γ
      ⟨L, Nat.lt_succ_self L⟩ = 1 := by
  rcases (procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, -, -, hγ, -⟩
  rw [hγ]
  exact adaptDPGen_last _ _ _ _ ω lstrp

/-- Strict monotonicity of `(procedure3 ...).γ`. -/
theorem procedure3_γ_strictMono {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    StrictMono (procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).γ := by
  rcases (procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, -, -, hγ, -⟩
  rw [hγ]
  exact adaptDPGen_strictMono _ _ _ _ ω lstrp

/-- Range containment `(procedure3 ...).γ m ∈ [0, 1]`. -/
theorem procedure3_γ_mem_Icc {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (m : Fin (L + 1))
    (lstrp : ℕ := 30) :
    (procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).γ m ∈ Icc (0 : ℝ) 1 := by
  rcases (procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, -, -, hγ, -⟩
  rw [hγ]
  exact adaptDPGen_mem_Icc _ _ _ _ ω lstrp m

/-- Registered first curve formula `(procedure3 ...).β₁Reg l = R (shiftedClosedNodes β₁ m l)`. -/
theorem procedure3_β₁Reg {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (l : Fin (L + 1))
    (lstrp : ℕ := 30) :
    let out := procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.β₁Reg l = Matrix.toEuclideanLin out.rot (shiftedClosedNodes β₁ out.shiftIdx l) := rfl

/-- Registered first SRVF formula `(procedure3 ...).q₁Reg l = R (shiftedClosedNodes q₁ m l)`. -/
theorem procedure3_q₁Reg {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (l : Fin (L + 1))
    (lstrp : ℕ := 30) :
    let out := procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.q₁Reg l = Matrix.toEuclideanLin out.rot (shiftedClosedNodes q₁ out.shiftIdx l) := by
  rcases (procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, hidx, hrot, -, -, hq₁, -⟩
  dsimp only
  rw [hq₁, hidx, hrot]
  rfl

/-- Registered second curve formula `(procedure3 ...).β₂Reg l = cubicSplineInterp P β₂ (γ_l)`. -/
theorem procedure3_β₂Reg {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (l : Fin (L + 1))
    (lstrp : ℕ := 30) :
    let out := procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.β₂Reg l = cubicSplineInterp (uniformUnitPartition hN) β₂ (out.γ l) := rfl

/-- Registered second SRVF formula
`(procedure3 ...).q₂Reg l = √(γ̇_l) • cubicSplineInterp P q₂ (γ_l)`. -/
theorem procedure3_q₂Reg {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (l : Fin (L + 1))
    (lstrp : ℕ := 30) :
    let P := uniformUnitPartition hN
    let out := procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.q₂Reg l = Real.sqrt (P.discreteDeriv out.γ l) • cubicSplineInterp P q₂ (out.γ l) := by
  rcases (procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, -, -, hγ, -, -, hq₂⟩
  dsimp only
  rw [hq₂, hγ]
  rfl

/-- Exact energy formula `(procedure3 ...).energy = discrClosedMismatchEnergy ...` and nodal
residual identity. -/
theorem procedure3_energy_eq {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    let out := procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.energy = discrClosedMismatchEnergy q₁ q₂ out.shiftIdx out.rot out.γ ∧
      out.energy = (1 / (L : ℝ)) * ∑ l : Fin L,
        ‖out.q₁Reg ⟨l.1, Nat.lt_succ_of_lt l.2⟩ -
          out.q₂Reg ⟨l.1, Nat.lt_succ_of_lt l.2⟩‖ ^ 2 := by
  rcases (procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, hidx, hrot, hγ, hE, hq₁, hq₂⟩
  dsimp only
  rw [hidx, hrot, hγ, hE, hq₁, hq₂]
  exact ⟨rfl, rfl⟩

/-- Nonnegativity of `(procedure3 ...).energy`. -/
theorem procedure3_energy_nonneg {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    0 ≤ (procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).energy := by
  rw [(procedure3_energy_eq K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).1]
  exact discrClosedMismatchEnergy_nonneg _ _ _ _ _

/-- Closed-curve endpoint equality `out.β₁Reg ⟨L, _⟩ = out.β₁Reg ⟨0, _⟩` of the registered first
curve in `procedure3`. -/
theorem procedure3_β₁Reg_closed {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    let out := procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.β₁Reg ⟨L, Nat.lt_succ_self L⟩ = out.β₁Reg ⟨0, Nat.zero_lt_succ L⟩ := by
  dsimp only
  rw [procedure3_β₁Reg K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ _ lstrp,
    procedure3_β₁Reg K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ _ lstrp,
    shiftedClosedNodes_closed_endpoints]

/-- Closed-curve endpoint equality `out.q₁Reg ⟨L, _⟩ = out.q₁Reg ⟨0, _⟩` of the registered first
SRVF in `procedure3`. -/
theorem procedure3_q₁Reg_closed {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    let out := procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.q₁Reg ⟨L, Nat.lt_succ_self L⟩ = out.q₁Reg ⟨0, Nat.zero_lt_succ L⟩ := by
  dsimp only
  rw [procedure3_q₁Reg K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ _ lstrp,
    procedure3_q₁Reg K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ _ lstrp,
    shiftedClosedNodes_closed_endpoints]

/-- Periodic terminal-derivative wrap-around `γ̇_L = γ̇_0` preserves closed-curve endpoint equality
`q₂Reg ⟨L, _⟩ = q₂Reg ⟨0, _⟩` whenever `q₂ ⟨L, _⟩ = q₂ ⟨0, _⟩`. -/
theorem procedure3_q₂Reg_closed {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    {q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₂ : q₂ ⟨L, Nat.lt_succ_self L⟩ = q₂ ⟨0, Nat.zero_lt_succ L⟩) (lstrp : ℕ := 30) :
    let out := procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.q₂Reg ⟨L, Nat.lt_succ_self L⟩ = out.q₂Reg ⟨0, Nat.zero_lt_succ L⟩ := by
  let P := uniformUnitPartition (Nat.succ_le_succ (NeZero.one_le : 1 ≤ L))
  rcases (procedure3_valid_and_bounds K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨c, -, -, -, -, _, -, -, hq₂Reg⟩
  dsimp only
  rw [hq₂Reg]
  let γ := (procedure3RefineCouple ω q₁ q₂ c lstrp).γ
  have hγ0 : γ ⟨0, Nat.zero_lt_succ L⟩ = P.pts ⟨0, Nat.zero_lt_succ L⟩ :=
    (adaptDPGen_zero P P _ _ ω lstrp).trans P.pts_zero.symm
  have hγL : γ ⟨L, Nat.lt_succ_self L⟩ = P.pts ⟨L, Nat.lt_succ_self L⟩ :=
    (adaptDPGen_last P P _ _ ω lstrp).trans P.pts_last.symm
  have hderiv : P.discreteDeriv γ ⟨L, Nat.lt_succ_self L⟩ =
      P.discreteDeriv γ ⟨0, Nat.zero_lt_succ L⟩ := P.discreteDeriv_last γ
  change Real.sqrt (P.discreteDeriv γ ⟨L, Nat.lt_succ_self L⟩) •
      cubicSplineInterp P q₂ (γ ⟨L, Nat.lt_succ_self L⟩) =
    Real.sqrt (P.discreteDeriv γ ⟨0, Nat.zero_lt_succ L⟩) •
      cubicSplineInterp P q₂ (γ ⟨0, Nat.zero_lt_succ L⟩)
  rw [hderiv, hγL, hγ0, cubicSplineInterp_pts, cubicSplineInterp_pts, hq₂]

/-- First-iteration shift-index agreement between `procedure3` (`kabschUmeyamaFFT`) and sequential
`kabschUmeyama` with uniform trapezoidal weights whenever `q₂` is closed. -/
theorem procedure3_firstIter_shifts_eq_sequential_ku {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    (K_idx : Finset (Fin L)) (itop : ℕ)
    (q₁ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    {q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₂ : q₂ ⟨L, Nat.lt_succ_self L⟩ = q₂ ⟨0, Nat.zero_lt_succ L⟩) :
    (kabschUmeyamaFFT K_idx itop q₂ q₁).map Prod.fst =
      (selectTopCouples itop
        ((K_idx.sort (· ≤ ·)).map fun m ↦
          let res := kabschUmeyama (uniformUnitPartition hN).trapWeight q₂
            (shiftedClosedNodes q₁ m)
          (m, res.1, res.2))).map Prod.fst :=
  kabschUmeyamaFFT_shifts_eq_sequential_kabschUmeyama hN K_idx itop hq₂ q₁

/-- First-iteration real starting-point shift agreement between `kabschUmeyamaFFT` in `procedure3`
and `procedure2ScreenCouples` in `procedure2` when `q₁` samples a `1`-periodic profile `Q₁` and `q₂`
is closed. -/
theorem procedure3_firstIter_t₀_eq_procedure2ScreenCouples {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    (K_idx : Finset (Fin L)) (itop : ℕ)
    {Q₁ : ℝ → EuclideanSpace ℝ (Fin d)} (hQ₁ : Function.Periodic Q₁ 1)
    {q₁ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₁ : ∀ j : Fin (L + 1), q₁ j = Q₁ ((uniformUnitPartition hN).pts j))
    (hq₂ : q₂ ⟨L, Nat.lt_succ_self L⟩ = q₂ ⟨0, Nat.zero_lt_succ L⟩) :
    let P := uniformUnitPartition hN
    let ϕ : Fin L → ℝ := fun m ↦ P.pts ⟨m.1, Nat.lt_succ_of_lt m.2⟩
    ((kabschUmeyamaFFT K_idx itop q₂ q₁).map Prod.fst).map ϕ =
      (procedure2ScreenCouples P (K_idx.image ϕ) itop q₂ Q₁).map Prod.fst := by
  intro P ϕ
  have hϕ : StrictMono ϕ := fun a b hab ↦ P.strictMono (Fin.lt_def.mpr hab)
  have hsort_eq : (K_idx.image ϕ).sort (· ≤ ·) = (K_idx.sort (· ≤ ·)).map ϕ := by
    have hperm : ((K_idx.image ϕ).sort (· ≤ ·)).Perm ((K_idx.sort (· ≤ ·)).map ϕ) := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        ((Finset.sort_nodup _ _).map hϕ.injective)]
      intro x
      simp [Finset.mem_sort]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
      ((K_idx.image ϕ).pairwise_sort (· ≤ ·))
      (List.pairwise_map.mpr ((K_idx.pairwise_sort (· ≤ ·)).imp fun h ↦ hϕ.monotone h))
  rw [procedure3_firstIter_shifts_eq_sequential_ku hN K_idx itop q₁ hq₂,
    procedure2ScreenCouples_def, hsort_eq]
  let f : Fin L × Matrix (Fin d) (Fin d) ℝ × ℝ → ℝ × Matrix (Fin d) (Fin d) ℝ × ℝ :=
    fun x ↦ (ϕ x.1, x.2.1, x.2.2)
  let cs₁ := (K_idx.sort (· ≤ ·)).map fun m ↦
    let res := kabschUmeyama P.trapWeight q₂ (shiftedClosedNodes q₁ m)
    (m, res.1, res.2)
  have hmap_cs : (((K_idx.sort (· ≤ ·)).map ϕ).map (fun t₀ ↦
      let res := kabschUmeyama P.trapWeight q₂ (fun l ↦ Q₁ (t₀ + P.pts l))
      (t₀, res.1, res.2))) = cs₁.map f := by
    simp only [cs₁, f, List.map_map, Function.comp_def]
    refine List.map_congr_left fun m _ ↦ ?_
    have hshift : (fun l ↦ Q₁ (ϕ m + P.pts l)) = shiftedClosedNodes q₁ m :=
      funext fun l ↦ (shiftedClosedNodes_eq_periodic_sample hN hQ₁ hq₁ m l).symm
    rw [hshift]
  have hf_iff : ∀ x ∈ cs₁, ∀ y ∈ cs₁, topCoupleLE x y ↔ topCoupleLE (f x) (f y) := by
    rintro ⟨a₁, b₁, s₁⟩ _ ⟨a₂, b₂, s₂⟩ _
    simp only [f, topCoupleLE_iff, hϕ.le_iff_le]
  let _ : DecidableRel (topCoupleLE (α := Fin L) (β := Matrix (Fin d) (Fin d) ℝ)) :=
    Classical.decRel _
  let _ : DecidableRel (topCoupleLE (α := ℝ) (β := Matrix (Fin d) (Fin d) ℝ)) :=
    Classical.decRel _
  have hcomm : selectTopCouples itop (cs₁.map f) = (selectTopCouples itop cs₁).map f := by
    rw [selectTopCouples_def, selectTopCouples_def, List.map_take, sortTopCouples_def,
      sortTopCouples_def, List.map_insertionSort topCoupleLE topCoupleLE f cs₁ hf_iff]
  change ((selectTopCouples itop cs₁).map Prod.fst).map ϕ = _
  rw [hmap_cs, hcomm]
  simp [f, List.map_map, Function.comp_def]

/-- Exact zero-energy recovery theorem for `procedure3`: when `q₂` is closed, `1 ≤ itop`, `1 ≤ ω`,
and there exist `m₀ ∈ K_idx` and `R₀ ∈ SO(d)` aligning `shiftedClosedNodes q₁ m₀` with `q₂`,
`procedure3` achieves exact zero mismatch energy. -/
theorem procedure3_energy_eq_zero_of_exact {d L : ℕ} [NeZero L]
    (K_idx : Finset (Fin L)) (hK : K_idx.Nonempty)
    {itop ω : ℕ} (hitop : 1 ≤ itop) (hω : 1 ≤ ω) (iten : ℕ) (tol : ℝ)
    (β₁ q₁ β₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    {q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d)}
    (hq₂ : q₂ ⟨L, Nat.lt_succ_self L⟩ = q₂ ⟨0, Nat.zero_lt_succ L⟩)
    (hexact : ∃ m₀ ∈ K_idx, ∃ R₀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      ∀ l : Fin (L + 1), Matrix.toEuclideanLin R₀ (shiftedClosedNodes q₁ m₀ l) = q₂ l)
    (lstrp : ℕ := 30) :
    (procedure3 K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).energy = 0 := by
  rcases hexact with ⟨m₀, hm₀, R₀, hR₀, hall⟩
  refine le_antisymm ?_ (procedure3_energy_nonneg K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp)
  refine (procedure3_energy_le_firstIter K_idx hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).trans ?_
  have hne := kabschUmeyamaFFT_ne_nil hK hitop q₂ q₁
  obtain ⟨_, _, hhead_min⟩ :=
    kabschUmeyamaFFT_head_minimizes_discrShiftedRotEnergy hK hitop hq₂ q₁
  obtain ⟨c₀, cs, hfft_eq⟩ := List.exists_cons_of_ne_nil hne
  have hhead_eq : (kabschUmeyamaFFT K_idx itop q₂ q₁).head hne = c₀ := by
    simp only [hfft_eq, List.head_cons]
  rw [hhead_eq] at hhead_min
  have hfirst_le : (procedure3FirstIter K_idx hK itop ω q₁ q₂ lstrp).energy ≤
      (procedure3RefineCouple ω q₁ q₂ c₀ lstrp).energy := by
    rw [procedure3FirstIter_def K_idx hK itop ω q₁ q₂ lstrp, hfft_eq]
    exact selectMinBy_le_init Procedure3State.energy _ _
  refine hfirst_le.trans ?_
  have hsh0 : discrShiftedRotEnergy q₂ q₁ m₀ R₀ = 0 := by
    rw [discrShiftedRotEnergy_def]
    suffices hsum0 : (∑ l : Fin L,
        ‖q₂ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ -
          Matrix.toEuclideanLin R₀
            (shiftedClosedNodes q₁ m₀ ⟨l.1, Nat.lt_succ_of_lt l.2⟩)‖ ^ 2) = 0 by
      rw [hsum0, mul_zero]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hall _, sub_self, norm_zero, sq, mul_zero]
  have hsh_c0 : discrShiftedRotEnergy q₂ q₁ c₀.1 c₀.2 = 0 :=
    le_antisymm ((hhead_min m₀ hm₀ R₀ hR₀).trans hsh0.le)
      (discrShiftedRotEnergy_nonneg q₂ q₁ c₀.1 c₀.2)
  have hall_lt : ∀ l : Fin L,
      Matrix.toEuclideanLin c₀.2 (shiftedClosedNodes q₁ c₀.1 ⟨l.1, Nat.lt_succ_of_lt l.2⟩) =
        q₂ ⟨l.1, Nat.lt_succ_of_lt l.2⟩ :=
    eq_of_discrShiftedRotEnergy_eq_zero hsh_c0
  have hall_c0 : ∀ l : Fin (L + 1),
      Matrix.toEuclideanLin c₀.2 (shiftedClosedNodes q₁ c₀.1 l) = q₂ l := by
    intro l
    by_cases hl : l.1 < L
    · exact hall_lt ⟨l.1, hl⟩
    · have hl_eq : l = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext (by have := l.2; dsimp; omega)
      rw [hl_eq, shiftedClosedNodes_closed_endpoints, hall_lt ⟨0, NeZero.pos L⟩, hq₂]
  let P := uniformUnitPartition (Nat.succ_le_succ (NeZero.one_le : 1 ≤ L))
  have hself : ∀ l : Fin (L + 1),
      Matrix.toEuclideanLin c₀.2 (shiftedClosedNodes q₁ c₀.1 l) =
        cubicSplineInterp P q₂ (P.pts l) := fun l ↦ by
    rw [hall_c0 l, cubicSplineInterp_pts]
  have hγ : (procedure3RefineCouple ω q₁ q₂ c₀ lstrp).γ = P.pts :=
    adaptDPGen_self P hω hself lstrp
  change discrClosedMismatchEnergy q₁ q₂ c₀.1 c₀.2
    (procedure3RefineCouple ω q₁ q₂ c₀ lstrp).γ ≤ 0
  rw [hγ, discrClosedMismatchEnergy_def]
  suffices h0 : (∑ l : Fin L,
      ‖Matrix.toEuclideanLin c₀.2 (shiftedClosedNodes q₁ c₀.1 ⟨l.1, Nat.lt_succ_of_lt l.2⟩) -
        Real.sqrt (P.discreteDeriv P.pts ⟨l.1, Nat.lt_succ_of_lt l.2⟩) •
          cubicSplineInterp P q₂ (P.pts ⟨l.1, Nat.lt_succ_of_lt l.2⟩)‖ ^ 2) = 0 by
    dsimp only
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [P.discreteDeriv_pts, Real.sqrt_one, one_smul, cubicSplineInterp_pts, hall_c0 _, sub_self,
    norm_zero, sq, mul_zero]

/-- Non-degenerate 3D closed-polygon registration witness (`d = 3`, `L = 4`, `N = 5`): on the
non-coplanar closed curve `closedPolygon3DQ₂` and its cyclically shifted, `SO(3)`-rotated image
`closedPolygon3DQ₁`, `procedure3` terminates in `1 ≤ iters ≤ 11` iterations with `rot ∈ SO(3)`,
strictly monotone diffeomorphism `γ`, closed registered SRVF `q₂Reg`, and exact zero elastic
mismatch energy. -/
theorem procedure3_closedPolygon3D_energy_eq_zero
    (β₁ β₂ : Fin 5 → EuclideanSpace ℝ (Fin 3)) :
    let out := procedure3 (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty 2 3 10
      procDefaultTol β₁ closedPolygon3DQ₂ β₂ closedPolygon3DQ₁
    1 ≤ out.iters ∧ out.iters ≤ 11 ∧
      out.rot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      StrictMono out.γ ∧
      out.q₂Reg ⟨4, by omega⟩ = out.q₂Reg ⟨0, by omega⟩ ∧
      out.energy = 0 := by
  intro out
  have hiters := procedure3_iters_bounds (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty 2 3 10
    procDefaultTol β₁ closedPolygon3DQ₂ β₂ closedPolygon3DQ₁
  have hrot := procedure3_rot_mem_so (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty 2 3 10
    procDefaultTol β₁ closedPolygon3DQ₂ β₂ closedPolygon3DQ₁
  have hmono := procedure3_γ_strictMono (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty 2 3 10
    procDefaultTol β₁ closedPolygon3DQ₂ β₂ closedPolygon3DQ₁
  have hR_so3 : closedPolygon3DRot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    kabschUmeyamaFFT_recovers_closedPolygon3D.2.2.1
  have hq₁_closed : closedPolygon3DQ₁ ⟨4, by omega⟩ = closedPolygon3DQ₁ ⟨0, by omega⟩ :=
    kabschUmeyamaFFT_recovers_closedPolygon3D.1
  have hclosed := procedure3_q₂Reg_closed (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    2 3 10 procDefaultTol β₁ closedPolygon3DQ₂ β₂ hq₁_closed
  have hE : out.energy = 0 :=
    procedure3_energy_eq_zero_of_exact (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
      (by omega) (by omega) 10 procDefaultTol β₁ closedPolygon3DQ₂ β₂ hq₁_closed
      ⟨⟨2, by omega⟩, Finset.mem_univ _, closedPolygon3DRot, hR_so3,
        fun l ↦ (closedPolygon3DQ₁_def l).symm⟩
  exact ⟨hiters.1, hiters.2, hrot, hmono, hclosed, hE⟩

end Papers.arxiv_2409_19380
