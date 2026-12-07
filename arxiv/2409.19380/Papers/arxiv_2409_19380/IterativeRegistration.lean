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

public import Papers.arxiv_2409_19380.DirectRegistration

/-!
# Iterative Alternating Top-`itop` Elastic Curve Registration (`Procedure 2`)

Formalization under standard Lean axioms of the iterative alternating elastic registration
algorithm (`Procedure 2`) for curves in `d`-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)`:

1. **Stopping parameters and second mismatch energy (`procDefaultMaxIters`, `procDefaultTol`,
   `procInitialEnergy`, `discrMismatchEnergy₂_nonneg`)**: default iteration cap `iten = 10`,
   stopping tolerance `tol = 10^{-6}`, initial sentinel energy `E^{curr} = 10^6`, and nonnegativity
   of the second discrete mismatch energy `discrMismatchEnergy₂`.
2. **Sequential Kabsch–Umeyama screening and top-`itop` DP refinement (`procedure2ScreenCouples`,
   `procedure2RefineCouple`, `procedure2FirstIter`, `procedure2Step`, `procedure2Loop`,
   `procedure2`)**: screening all candidate starting points `t₀ ∈ K` via `kabschUmeyama`, keeping
   the top `itop` shift-rotation couples `(t_{0,i}, R_i)` ordered by `maxtrace`, refining each
   selected couple via general-grid multiresolution `adapt-DP` (`adaptDPGen`, default
   `lstrp = 30`) on the second curve, and iterating until `|E^{curr} - E^{prev}| < tol` or
   `iter > iten`.
3. **Termination, monotonicity, boundary invariants, and zero-energy recovery**: iteration bounds
   `1 ≤ out.iters ≤ iten + 1`, monotonic best energy across iterations (`procedure2Step_energy_le`,
   `procedure2_energy_le_firstIter`), `SO(d)` and `d = 1` rotation guarantees, diffeomorphism
   endpoint and strict-monotonicity invariants, registered curve/SRVF reconstruction formulas, and
   exact zero-energy recovery in the open-curve / full-screening regime (`K.card ≤ itop`), the
   shift-dominated norm regime, and the closed-curve uniform-partition regime.

## Main declarations

* `procDefaultMaxIters`, `procDefaultMaxIters_def`, `procDefaultTol`, `procDefaultTol_def`,
  `procDefaultTol_eq_inv_pow`, `procInitialEnergy`, `procInitialEnergy_def`,
  `discrMismatchEnergy₂_nonneg`
* `Procedure2State`, `Procedure2Output`, `procedure2ScreenCouples`, `procedure2ScreenCouples_def`,
  `procedure2RefineCouple`, `procedure2RefineCouple_def`, `procedure2FirstIter`,
  `procedure2FirstIter_def`, `procedure2Step`, `procedure2Step_def`, `procedure2Loop`,
  `procedure2`, `procedure2_def`
* `procedure2Step_energy_le`, `procedure2_iters_bounds`, `procedure2_energy_le_firstIter`,
  `procedure2_t₀_mem`, `procedure2_rot_mem_so`, `procedure2_rot_fin_one`, `procedure2_γ_zero`,
  `procedure2_γ_last`, `procedure2_γ_strictMono`, `procedure2_γ_mem_Icc`, `procedure2_β₁Reg`,
  `procedure2_q₁Reg`, `procedure2_β₂Reg`, `procedure2_q₂Reg`, `procedure2_energy_eq`,
  `procedure2_energy_nonneg`
* `procedure2_energy_eq_zero_of_card_le_itop`, `procedure2_energy_eq_zero_of_shift_norm_le`,
  `procedure2_energy_eq_zero_of_closed_uniform`

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 4, Equation (11) and Procedure 2 (lines 997–1011, 1131–1229):
    `Procedure2State`, `Procedure2Output`, `procedure2ScreenCouples`, `procedure2RefineCouple`,
    `procedure2FirstIter`, `procedure2Step`, `procedure2Loop`, `procedure2`,
    `procedure2_iters_bounds`, `procedure2Step_energy_le`, `procedure2_energy_le_firstIter`,
    `procedure2_energy_eq_zero_of_card_le_itop`, `procedure2_energy_eq_zero_of_shift_norm_le`,
    `procedure2_energy_eq_zero_of_closed_uniform`.

## Formalization Notes

None for `Procedure 2` itself (the extra factor of `R` in the standalone display equation
Equation (11) on line 1136, which is absent inside `Procedure 2` on line 1204, is
documented in `Papers/arxiv_2409_19380/Discretization.lean` and
`README.md#formalization-notes`).
-/

public section

open Set
open scoped BigOperators Matrix

namespace Papers.arxiv_2409_19380

/-! ### 1. Stopping Parameters, Candidate State, and Output Records -/

/-- Default iteration cap `iten = 10` for iterative alternating registration. -/
@[expose] def procDefaultMaxIters : ℕ := 10

/-- Definitional unfolding of `procDefaultMaxIters`. -/
theorem procDefaultMaxIters_def : procDefaultMaxIters = 10 := rfl

/-- Default stopping tolerance `tol = 10^{-6}` for iterative alternating registration. -/
@[expose] noncomputable def procDefaultTol : ℝ := (10 : ℝ) ^ (-6 : ℤ)

/-- Definitional unfolding of `procDefaultTol`. -/
theorem procDefaultTol_def : procDefaultTol = (10 : ℝ) ^ (-6 : ℤ) := rfl

/-- Equivalence of `procDefaultTol` with `10⁻¹ ^ 6`. -/
theorem procDefaultTol_eq_inv_pow : procDefaultTol = (10 : ℝ)⁻¹ ^ 6 := by
  rw [procDefaultTol_def]
  norm_num

/-- Initial sentinel energy `E^{curr} = 10^6` prior to the first iteration. -/
@[expose] def procInitialEnergy : ℝ := (10 : ℝ) ^ 6

/-- Definitional unfolding of `procInitialEnergy`. -/
theorem procInitialEnergy_def : procInitialEnergy = (10 : ℝ) ^ 6 := rfl

/-- Nonnegativity of the second discrete mismatch energy `discrMismatchEnergy₂`. -/
theorem discrMismatchEnergy₂_nonneg {d N : ℕ} (P : UnitPartition N)
    (q₁ q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (γ : Fin N → ℝ) :
    0 ≤ discrMismatchEnergy₂ P q₁ q₂Interp t₀ R γ := by
  rw [discrMismatchEnergy₂_def]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.trapWeight_pos l).le (sq_nonneg _)

/-- Tracked candidate state `(t₀, R, γ, E^{curr}, q̂₁, q̂₂)` across iterative registration steps. -/
@[ext]
structure Procedure2State (d N : ℕ) where
  /-- Candidate starting-point shift `t₀`. -/
  t₀ : ℝ
  /-- Candidate rotation matrix `R ∈ SO(d)`. -/
  rot : Matrix (Fin d) (Fin d) ℝ
  /-- Candidate discretized diffeomorphism `γ : Fin N → ℝ`. -/
  γ : Fin N → ℝ
  /-- Candidate discrete energy `E^{curr}`. -/
  energy : ℝ
  /-- Rotated-and-shifted first SRVF samples `q̂₁(t_l) = R q₁(t₀ + t_l)`. -/
  q₁Reg : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Warped second SRVF samples `q̂₂(t_l) = √(γ̇_l) • q₂Interp(γ_l)`. -/
  q₂Reg : Fin N → EuclideanSpace ℝ (Fin d)

/-- Full output record of iterative alternating top-`itop` elastic registration. -/
@[ext]
structure Procedure2Output (d N : ℕ) where
  /-- Selected starting-point shift `t₀`. -/
  t₀ : ℝ
  /-- Selected rotation matrix `R ∈ SO(d)`. -/
  rot : Matrix (Fin d) (Fin d) ℝ
  /-- Selected discretized warping diffeomorphism `γ : Fin N → ℝ`. -/
  γ : Fin N → ℝ
  /-- Final discretized mismatch energy `E^{discr}(t₀, R, γ)`. -/
  energy : ℝ
  /-- Number of executed loop iterations (`1 ≤ iters ≤ iten + 1`). -/
  iters : ℕ
  /-- Registered first curve samples `β̂₁(t_l) = R β₁(t₀ + t_l)`. -/
  β₁Reg : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Registered first SRVF samples `q̂₁(t_l) = R q₁(t₀ + t_l)`. -/
  q₁Reg : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Registered second curve samples `β̂₂(t_l) = cubicSplineInterp P β₂ (γ_l)`. -/
  β₂Reg : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Registered second SRVF samples `q̂₂(t_l) = √(γ̇_l) • cubicSplineInterp P q₂ (γ_l)`. -/
  q₂Reg : Fin N → EuclideanSpace ℝ (Fin d)

/-! ### 2. Sequential Kabsch–Umeyama Screening, Top-`itop` Refinement, and Loop -/

/-- Sequential Kabsch–Umeyama screening step over `K.sort (· ≤ ·)`: evaluates
`kabschUmeyama P.trapWeight q₂Curr (fun l ↦ q₁ (t₀ + P.pts l))` for each `t₀ ∈ K` and returns the
top `itop` shift-rotation couples `(t_{0,i}, R_i)` ordered by `maxtrace`. -/
@[expose] noncomputable def procedure2ScreenCouples {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (itop : ℕ)
    (q₂Curr : Fin N → EuclideanSpace ℝ (Fin d))
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d)) : List (ℝ × Matrix (Fin d) (Fin d) ℝ) :=
  (selectTopCouples itop
    ((K.sort (· ≤ ·)).map fun t₀ ↦
      let res := kabschUmeyama P.trapWeight q₂Curr (fun l ↦ q₁ (t₀ + P.pts l))
      (t₀, res.1, res.2))).map fun x ↦ (x.1, x.2.1)

/-- Definitional unfolding of `procedure2ScreenCouples`. -/
theorem procedure2ScreenCouples_def {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (itop : ℕ)
    (q₂Curr : Fin N → EuclideanSpace ℝ (Fin d))
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d)) :
    procedure2ScreenCouples P K itop q₂Curr q₁ =
      (selectTopCouples itop
        ((K.sort (· ≤ ·)).map fun t₀ ↦
          let res := kabschUmeyama P.trapWeight q₂Curr (fun l ↦ q₁ (t₀ + P.pts l))
          (t₀, res.1, res.2))).map fun x ↦ (x.1, x.2.1) := rfl

private lemma mem_procedure2ScreenCouples {d N : ℕ}
    {P : UnitPartition N} {K : Finset ℝ} {itop : ℕ}
    {q₂Curr : Fin N → EuclideanSpace ℝ (Fin d)}
    {q₁ : ℝ → EuclideanSpace ℝ (Fin d)}
    {c : ℝ × Matrix (Fin d) (Fin d) ℝ}
    (hc : c ∈ procedure2ScreenCouples P K itop q₂Curr q₁) :
    c.1 ∈ K ∧
      c.2 = (kabschUmeyama P.trapWeight q₂Curr (fun l ↦ q₁ (c.1 + P.pts l))).1 ∧
      c.2 ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  rw [procedure2ScreenCouples_def, List.mem_map] at hc
  rcases hc with ⟨x, hx_sel, rfl⟩
  have hx_cand := mem_of_mem_selectTopCouples hx_sel
  rw [List.mem_map] at hx_cand
  rcases hx_cand with ⟨t₀, ht₀_sort, rfl⟩
  exact ⟨(Finset.mem_sort (· ≤ ·)).mp ht₀_sort, rfl,
    kabschUmeyama_fst_mem_specialOrthogonalGroup _ _ _⟩

/-- Dynamic-programming refinement of a single shift-rotation couple `(t₀, R)`: computes
`q̂₁(t_l) = R q₁(t₀ + t_l)`, runs general-grid multiresolution `adapt-DP` (`adaptDPGen`) against
`cubicSplineInterp P q₂` with strip half-width `lstrp` (default `30`), and evaluates
`discrMismatchEnergy₂`. -/
@[expose] noncomputable def procedure2RefineCouple {d N : ℕ}
    (P : UnitPartition N) (ω : ℕ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (c : ℝ × Matrix (Fin d) (Fin d) ℝ) (lstrp : ℕ := 30) : Procedure2State d N :=
  let q₂Interp := cubicSplineInterp P q₂
  let q₁Reg : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun l ↦ Matrix.toEuclideanLin c.2 (q₁ (c.1 + P.pts l))
  let γ := adaptDPGen P P q₁Reg q₂Interp ω lstrp
  let q₂Reg : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun l ↦ Real.sqrt (P.discreteDeriv γ l) • q₂Interp (γ l)
  { t₀ := c.1
    rot := c.2
    γ := γ
    energy := discrMismatchEnergy₂ P q₁ q₂Interp c.1 c.2 γ
    q₁Reg := q₁Reg
    q₂Reg := q₂Reg }

/-- Definitional unfolding of `procedure2RefineCouple`. -/
theorem procedure2RefineCouple_def {d N : ℕ}
    (P : UnitPartition N) (ω : ℕ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (c : ℝ × Matrix (Fin d) (Fin d) ℝ) (lstrp : ℕ := 30) :
    procedure2RefineCouple P ω q₁ q₂ c lstrp =
      let q₂Interp := cubicSplineInterp P q₂
      let q₁Reg := fun l ↦ Matrix.toEuclideanLin c.2 (q₁ (c.1 + P.pts l))
      let γ := adaptDPGen P P q₁Reg q₂Interp ω lstrp
      { t₀ := c.1
        rot := c.2
        γ := γ
        energy := discrMismatchEnergy₂ P q₁ q₂Interp c.1 c.2 γ
        q₁Reg := q₁Reg
        q₂Reg := fun l ↦ Real.sqrt (P.discreteDeriv γ l) • q₂Interp (γ l) } := rfl

/-- First-iteration body (`iter = 1`) of iterative top-`itop` registration: screens `K` against the
initial target `q₂` and refines the selected top `itop` couples, falling back to `(K.min' hK, 1)`
only if `itop = 0`. -/
@[expose] noncomputable def procedure2FirstIter {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (itop ω : ℕ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) : Procedure2State d N :=
  match procedure2ScreenCouples P K itop q₂ q₁ with
  | [] => procedure2RefineCouple P ω q₁ q₂ (K.min' hK, 1) lstrp
  | c₀ :: cs =>
    selectMinBy Procedure2State.energy
      (procedure2RefineCouple P ω q₁ q₂ c₀ lstrp)
      (cs.map fun c ↦ procedure2RefineCouple P ω q₁ q₂ c lstrp)

/-- Definitional unfolding of `procedure2FirstIter`. -/
theorem procedure2FirstIter_def {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (itop ω : ℕ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    procedure2FirstIter P K hK itop ω q₁ q₂ lstrp =
      match procedure2ScreenCouples P K itop q₂ q₁ with
      | [] => procedure2RefineCouple P ω q₁ q₂ (K.min' hK, 1) lstrp
      | c₀ :: cs =>
        selectMinBy Procedure2State.energy
          (procedure2RefineCouple P ω q₁ q₂ c₀ lstrp)
          (cs.map fun c ↦ procedure2RefineCouple P ω q₁ q₂ c lstrp) := rfl

/-- Subsequent iteration step of `procedure2`: screens `K` against `st.q₂Reg`, refines the top
`itop` couples, and updates the tracked minimum-energy state `st`. -/
@[expose] noncomputable def procedure2Step {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (itop ω : ℕ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (st : Procedure2State d N) (lstrp : ℕ := 30) : Procedure2State d N :=
  let couples := procedure2ScreenCouples P K itop st.q₂Reg q₁
  selectMinBy Procedure2State.energy st
    (couples.map fun c ↦ procedure2RefineCouple P ω q₁ q₂ c lstrp)

/-- Definitional unfolding of `procedure2Step`. -/
theorem procedure2Step_def {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (itop ω : ℕ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (st : Procedure2State d N) (lstrp : ℕ := 30) :
    procedure2Step P K itop ω q₁ q₂ st lstrp =
      selectMinBy Procedure2State.energy st
        ((procedure2ScreenCouples P K itop st.q₂Reg q₁).map
          fun c ↦ procedure2RefineCouple P ω q₁ q₂ c lstrp) := rfl

/-- Tail-recursive repeat-until loop (`iter ≥ 2`) for `procedure2`, terminating as soon as
`|st'.energy - st.energy| < tol` or `iten < iter`. -/
noncomputable def procedure2Loop {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (itop ω iten : ℕ) (tol : ℝ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (iter : ℕ) (st : Procedure2State d N) (lstrp : ℕ := 30) : Procedure2State d N × ℕ :=
  let st' := procedure2Step P K itop ω q₁ q₂ st lstrp
  if |st'.energy - st.energy| < tol ∨ iten < iter then
    (st', iter)
  else
    procedure2Loop P K itop ω iten tol q₁ q₂ (iter + 1) st' lstrp
termination_by (iten + 1) - iter
decreasing_by
  have : ¬ iten < iter := fun h ↦ ‹¬ (_ ∨ iten < iter)› (Or.inr h)
  omega

/-- Unfolding equation for `procedure2Loop`. -/
theorem procedure2Loop_def {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (itop ω iten : ℕ) (tol : ℝ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (iter : ℕ) (st : Procedure2State d N) (lstrp : ℕ := 30) :
    procedure2Loop P K itop ω iten tol q₁ q₂ iter st lstrp =
      let st' := procedure2Step P K itop ω q₁ q₂ st lstrp
      if |st'.energy - st.energy| < tol ∨ iten < iter then
        (st', iter)
      else
        procedure2Loop P K itop ω iten tol q₁ q₂ (iter + 1) st' lstrp := by
  rw [procedure2Loop]

/-- Iterative alternating top-`itop` elastic registration with iteration cap `iten` (default `10`),
stopping tolerance `tol` (default `10^{-6}`), and adapting-strip half-width `lstrp` (default
`30`). -/
@[expose] noncomputable def procedure2 {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω : ℕ) (iten : ℕ := 10) (tol : ℝ := (10 : ℝ) ^ (-6 : ℤ))
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) : Procedure2Output d N :=
  let st₁ := procedure2FirstIter P K hK itop ω q₁ q₂ lstrp
  let final : Procedure2State d N × ℕ :=
    if |st₁.energy - procInitialEnergy| < tol ∨ iten < 1 then
      (st₁, 1)
    else
      procedure2Loop P K itop ω iten tol q₁ q₂ 2 st₁ lstrp
  let best := final.1
  { t₀ := best.t₀
    rot := best.rot
    γ := best.γ
    energy := best.energy
    iters := final.2
    β₁Reg := fun l ↦ Matrix.toEuclideanLin best.rot (β₁ (best.t₀ + P.pts l))
    q₁Reg := best.q₁Reg
    β₂Reg := fun l ↦ cubicSplineInterp P β₂ (best.γ l)
    q₂Reg := best.q₂Reg }

/-- Definitional unfolding of `procedure2`. -/
theorem procedure2_def {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp =
      let st₁ := procedure2FirstIter P K hK itop ω q₁ q₂ lstrp
      let final :=
        if |st₁.energy - procInitialEnergy| < tol ∨ iten < 1 then
          (st₁, 1)
        else
          procedure2Loop P K itop ω iten tol q₁ q₂ 2 st₁ lstrp
      { t₀ := final.1.t₀
        rot := final.1.rot
        γ := final.1.γ
        energy := final.1.energy
        iters := final.2
        β₁Reg := fun l ↦ Matrix.toEuclideanLin final.1.rot (β₁ (final.1.t₀ + P.pts l))
        q₁Reg := final.1.q₁Reg
        β₂Reg := fun l ↦ cubicSplineInterp P β₂ (final.1.γ l)
        q₂Reg := final.1.q₂Reg } := rfl

/-! ### 3. Monotonicity, Termination Bounds, Structural Invariants, and Zero-Energy Recovery -/

/-- Best-energy monotonicity of `procedure2Step`: each iteration never increases the tracked best
energy. -/
theorem procedure2Step_energy_le {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (itop ω : ℕ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (st : Procedure2State d N) (lstrp : ℕ := 30) :
    (procedure2Step P K itop ω q₁ q₂ st lstrp).energy ≤ st.energy :=
  selectMinBy_le_init Procedure2State.energy st _

private def IsValidProc2State {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (ω : ℕ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (lstrp : ℕ) (st : Procedure2State d N) : Prop :=
  ∃ c : ℝ × Matrix (Fin d) (Fin d) ℝ,
    c.1 ∈ K ∧ c.2 ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ ∧
      st = procedure2RefineCouple P ω q₁ q₂ c lstrp

private lemma isValidProc2State_firstIter {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty) (itop ω : ℕ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ) :
    IsValidProc2State P K ω q₁ q₂ lstrp (procedure2FirstIter P K hK itop ω q₁ q₂ lstrp) := by
  rw [procedure2FirstIter_def P K hK itop ω q₁ q₂ lstrp]
  split
  · exact ⟨(K.min' hK, 1), Finset.min'_mem K hK, OneMemClass.one_mem _, rfl⟩
  · next c₀ cs hscr =>
    have hmem := selectMinBy_mem Procedure2State.energy
      (procedure2RefineCouple P ω q₁ q₂ c₀ lstrp)
      (cs.map fun c ↦ procedure2RefineCouple P ω q₁ q₂ c lstrp)
    rw [← List.map_cons (f := fun c ↦ procedure2RefineCouple P ω q₁ q₂ c lstrp)] at hmem
    rcases List.mem_map.mp hmem with ⟨c, hc_list, heq⟩
    have hc_scr : c ∈ procedure2ScreenCouples P K itop q₂ q₁ := hscr ▸ hc_list
    rcases mem_procedure2ScreenCouples hc_scr with ⟨hcK, -, hcSO⟩
    exact ⟨c, hcK, hcSO, heq.symm⟩

private lemma isValidProc2State_step {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (itop ω : ℕ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ)
    {st : Procedure2State d N} (hst : IsValidProc2State P K ω q₁ q₂ lstrp st) :
    IsValidProc2State P K ω q₁ q₂ lstrp (procedure2Step P K itop ω q₁ q₂ st lstrp) := by
  rw [procedure2Step_def P K itop ω q₁ q₂ st lstrp]
  have hmem := selectMinBy_mem Procedure2State.energy st
    ((procedure2ScreenCouples P K itop st.q₂Reg q₁).map
      fun c ↦ procedure2RefineCouple P ω q₁ q₂ c lstrp)
  rcases List.mem_cons.mp hmem with heq | hmap
  · rwa [heq]
  · rcases List.mem_map.mp hmap with ⟨c, hc_scr, heq⟩
    rcases mem_procedure2ScreenCouples hc_scr with ⟨hcK, -, hcSO⟩
    exact ⟨c, hcK, hcSO, heq.symm⟩

private lemma procedure2Loop_props {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (itop ω iten : ℕ) (tol : ℝ)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ) :
    ∀ (iter : ℕ) (st : Procedure2State d N),
      iter ≤ iten + 1 →
      IsValidProc2State P K ω q₁ q₂ lstrp st →
      let res := procedure2Loop P K itop ω iten tol q₁ q₂ iter st lstrp
      iter ≤ res.2 ∧ res.2 ≤ iten + 1 ∧ res.1.energy ≤ st.energy ∧
        IsValidProc2State P K ω q₁ q₂ lstrp res.1 := by
  intro iter st hiter hst
  suffices haux : ∀ (fuel iter : ℕ) (st : Procedure2State d N),
      (iten + 1) - iter ≤ fuel →
      iter ≤ iten + 1 →
      IsValidProc2State P K ω q₁ q₂ lstrp st →
      let res := procedure2Loop P K itop ω iten tol q₁ q₂ iter st lstrp
      iter ≤ res.2 ∧ res.2 ≤ iten + 1 ∧ res.1.energy ≤ st.energy ∧
        IsValidProc2State P K ω q₁ q₂ lstrp res.1 from
    haux ((iten + 1) - iter) iter st le_rfl hiter hst
  intro fuel
  induction fuel with
  | zero =>
    intro iter st hfuel hiter hst
    dsimp only
    rw [procedure2Loop]
    split_ifs with hstop
    · exact ⟨le_rfl, hiter, procedure2Step_energy_le P K itop ω q₁ q₂ st lstrp,
        isValidProc2State_step P K itop ω q₁ q₂ lstrp hst⟩
    · have hnot : ¬ iten < iter := fun h ↦ hstop (Or.inr h)
      omega
  | succ fuel ih =>
    intro iter st hfuel hiter hst
    dsimp only
    rw [procedure2Loop]
    split_ifs with hstop
    · exact ⟨le_rfl, hiter, procedure2Step_energy_le P K itop ω q₁ q₂ st lstrp,
        isValidProc2State_step P K itop ω q₁ q₂ lstrp hst⟩
    · have hnot : ¬ iten < iter := fun h ↦ hstop (Or.inr h)
      have hnext : iter + 1 ≤ iten + 1 := by omega
      have hfuel' : (iten + 1) - (iter + 1) ≤ fuel := by omega
      have hst' : IsValidProc2State P K ω q₁ q₂ lstrp
          (procedure2Step P K itop ω q₁ q₂ st lstrp) :=
        isValidProc2State_step P K itop ω q₁ q₂ lstrp hst
      rcases ih (iter + 1) (procedure2Step P K itop ω q₁ q₂ st lstrp) hfuel' hnext hst' with
        ⟨hlo, hhi, hE, hval⟩
      exact ⟨by omega, hhi,
        hE.trans (procedure2Step_energy_le P K itop ω q₁ q₂ st lstrp), hval⟩

private lemma procedure2_valid_and_bounds {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ) :
    let out := procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    let st₁ := procedure2FirstIter P K hK itop ω q₁ q₂ lstrp
    1 ≤ out.iters ∧ out.iters ≤ iten + 1 ∧ out.energy ≤ st₁.energy ∧
      ∃ c : ℝ × Matrix (Fin d) (Fin d) ℝ,
        c.1 ∈ K ∧ c.2 ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ ∧
        out.t₀ = c.1 ∧ out.rot = c.2 ∧
        out.γ = (procedure2RefineCouple P ω q₁ q₂ c lstrp).γ ∧
        out.energy = (procedure2RefineCouple P ω q₁ q₂ c lstrp).energy ∧
        out.q₁Reg = (procedure2RefineCouple P ω q₁ q₂ c lstrp).q₁Reg ∧
        out.q₂Reg = (procedure2RefineCouple P ω q₁ q₂ c lstrp).q₂Reg := by
  intro out st₁
  have hst₁ := isValidProc2State_firstIter P K hK itop ω q₁ q₂ lstrp
  dsimp only [out, st₁, procedure2]
  split_ifs with hstop
  · rcases hst₁ with ⟨c, hcK, hcSO, hceq⟩
    refine ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le iten), le_rfl, c, hcK, hcSO, ?_⟩
    rw [hceq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hnot : ¬ iten < 1 := fun h ↦ hstop (Or.inr h)
    have h2 : 2 ≤ iten + 1 := by omega
    rcases procedure2Loop_props P K itop ω iten tol q₁ q₂ lstrp 2
        (procedure2FirstIter P K hK itop ω q₁ q₂ lstrp) h2 hst₁ with
      ⟨hlo, hhi, hE, c, hcK, hcSO, hceq⟩
    refine ⟨by omega, hhi, hE, c, hcK, hcSO, ?_⟩
    rw [hceq]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Termination and iteration-count bounds `1 ≤ out.iters ≤ iten + 1` for `procedure2`. -/
theorem procedure2_iters_bounds {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    let out := procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    1 ≤ out.iters ∧ out.iters ≤ iten + 1 := by
  rcases procedure2_valid_and_bounds P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp with ⟨h1, h2, -⟩
  exact ⟨h1, h2⟩

/-- Final energy of `procedure2` is at most the best energy obtained in iteration `1`. -/
theorem procedure2_energy_le_firstIter {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).energy ≤
      (procedure2FirstIter P K hK itop ω q₁ q₂ lstrp).energy :=
  (procedure2_valid_and_bounds P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.1

/-- Selected starting-point shift `(procedure2 ...).t₀` belongs to `K`. -/
theorem procedure2_t₀_mem {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).t₀ ∈ K := by
  rcases (procedure2_valid_and_bounds P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, hcK, -, ht₀, -⟩
  rwa [ht₀]

/-- Selected rotation `(procedure2 ...).rot` belongs to `SO(d)`. -/
theorem procedure2_rot_mem_so {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).rot ∈
      Matrix.specialOrthogonalGroup (Fin d) ℝ := by
  rcases (procedure2_valid_and_bounds P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, hcSO, -, hrot, -⟩
  rwa [hrot]

/-- In dimension `d = 1`, `(procedure2 ...).rot = 1`. -/
@[simp, grind =]
theorem procedure2_rot_fin_one {N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin 1))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin 1)) (lstrp : ℕ := 30) :
    (procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).rot = 1 :=
  (specialOrthogonalGroup_fin_one_eq_singleton_one _).mp
    (procedure2_rot_mem_so P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp)

/-- Initial boundary value `(procedure2 ...).γ ⟨0, _⟩ = 0`. -/
@[simp, grind =]
theorem procedure2_γ_zero {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).γ ⟨0, by have := P.hN; omega⟩ = 0 := by
  rcases (procedure2_valid_and_bounds P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, -, -, hγ, -⟩
  rw [hγ]
  exact adaptDPGen_zero P P _ _ ω lstrp

/-- Terminal boundary value `(procedure2 ...).γ ⟨N - 1, _⟩ = 1`. -/
@[simp, grind =]
theorem procedure2_γ_last {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    (procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).γ
      ⟨N - 1, by have := P.hN; omega⟩ = 1 := by
  rcases (procedure2_valid_and_bounds P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, -, -, hγ, -⟩
  rw [hγ]
  exact adaptDPGen_last P P _ _ ω lstrp

/-- Strict monotonicity of `(procedure2 ...).γ`. -/
theorem procedure2_γ_strictMono {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    StrictMono (procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).γ := by
  rcases (procedure2_valid_and_bounds P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, -, -, hγ, -⟩
  rw [hγ]
  exact adaptDPGen_strictMono P P _ _ ω lstrp

/-- Range containment `(procedure2 ...).γ m ∈ [0, 1]`. -/
theorem procedure2_γ_mem_Icc {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (m : Fin N) (lstrp : ℕ := 30) :
    (procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).γ m ∈ Icc (0 : ℝ) 1 := by
  rcases (procedure2_valid_and_bounds P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, -, -, hγ, -⟩
  rw [hγ]
  exact adaptDPGen_mem_Icc P P _ _ ω lstrp m

/-- Registered first curve formula `(procedure2 ...).β₁Reg l = R β₁(t₀ + t_l)`. -/
theorem procedure2_β₁Reg {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) (lstrp : ℕ := 30) :
    let out := procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.β₁Reg l = Matrix.toEuclideanLin out.rot (β₁ (out.t₀ + P.pts l)) := rfl

/-- Registered first SRVF formula `(procedure2 ...).q₁Reg l = R q₁(t₀ + t_l)`. -/
theorem procedure2_q₁Reg {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) (lstrp : ℕ := 30) :
    let out := procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.q₁Reg l = Matrix.toEuclideanLin out.rot (q₁ (out.t₀ + P.pts l)) := by
  rcases (procedure2_valid_and_bounds P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨c, -, -, ht₀, hrot, -, -, hq₁, -⟩
  dsimp only
  rw [hq₁, ht₀, hrot]
  rfl

/-- Registered second curve formula `(procedure2 ...).β₂Reg l = cubicSplineInterp P β₂ (γ_l)`. -/
theorem procedure2_β₂Reg {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) (lstrp : ℕ := 30) :
    let out := procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.β₂Reg l = cubicSplineInterp P β₂ (out.γ l) := rfl

/-- Registered second SRVF formula
`(procedure2 ...).q₂Reg l = √(γ̇_l) • cubicSplineInterp P q₂ (γ_l)`. -/
theorem procedure2_q₂Reg {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (l : Fin N) (lstrp : ℕ := 30) :
    let out := procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.q₂Reg l = Real.sqrt (P.discreteDeriv out.γ l) • cubicSplineInterp P q₂ (out.γ l) := by
  rcases (procedure2_valid_and_bounds P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨c, -, -, -, -, hγ, -, -, hq₂⟩
  dsimp only
  rw [hq₂, hγ]
  rfl

/-- Exact energy formula `(procedure2 ...).energy = discrMismatchEnergy₂ ...` and nodal residual
identity. -/
theorem procedure2_energy_eq {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    let out := procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp
    out.energy = discrMismatchEnergy₂ P q₁ (cubicSplineInterp P q₂) out.t₀ out.rot out.γ ∧
      out.energy = ∑ l : Fin N, P.trapWeight l * ‖out.q₁Reg l - out.q₂Reg l‖ ^ 2 := by
  rcases (procedure2_valid_and_bounds P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).2.2.2 with
    ⟨_, -, -, ht₀, hrot, hγ, hE, hq₁, hq₂⟩
  dsimp only
  rw [ht₀, hrot, hγ, hE, hq₁, hq₂]
  exact ⟨rfl, rfl⟩

/-- Nonnegativity of `(procedure2 ...).energy`. -/
theorem procedure2_energy_nonneg {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    (itop ω iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d)) (lstrp : ℕ := 30) :
    0 ≤ (procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).energy := by
  rw [(procedure2_energy_eq P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).1]
  exact discrMismatchEnergy₂_nonneg _ _ _ _ _ _

private lemma procedure2RefineCouple_energy_eq_zero {d N : ℕ}
    (P : UnitPartition N) {ω : ℕ} (hω : 1 ≤ ω)
    (q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    {t₀ : ℝ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hall : ∀ l : Fin N, Matrix.toEuclideanLin R (q₁ (t₀ + P.pts l)) = q₂ l)
    (lstrp : ℕ) :
    (procedure2RefineCouple P ω q₁ q₂ (t₀, R) lstrp).energy = 0 := by
  have hself : ∀ m : Fin N,
      Matrix.toEuclideanLin R (q₁ (t₀ + P.pts m)) = cubicSplineInterp P q₂ (P.pts m) := fun m ↦ by
    rw [hall m, cubicSplineInterp_pts]
  have hγ : adaptDPGen P P
      (fun l ↦ Matrix.toEuclideanLin R (q₁ (t₀ + P.pts l))) (cubicSplineInterp P q₂) ω lstrp =
      P.pts :=
    adaptDPGen_self P hω hself lstrp
  change discrMismatchEnergy₂ P q₁ (cubicSplineInterp P q₂) t₀ R
    (adaptDPGen P P (fun l ↦ Matrix.toEuclideanLin R (q₁ (t₀ + P.pts l)))
      (cubicSplineInterp P q₂) ω lstrp) = 0
  rw [hγ, discrMismatchEnergy₂_def]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [P.discreteDeriv_pts, Real.sqrt_one, one_smul, cubicSplineInterp_pts, hall l, sub_self,
    norm_zero, sq, mul_zero, mul_zero]

/-- Exact zero-energy recovery for `procedure2` when `K.card ≤ itop` (including the open-curve
fixed-starting-point regime `K = {0}` with `1 ≤ itop` on arbitrary non-uniform partitions). -/
theorem procedure2_energy_eq_zero_of_card_le_itop {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    {itop ω : ℕ} (hcard : K.card ≤ itop) (hω : 1 ≤ ω) (iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    (hexact : ∃ t₀ ∈ K, ∃ R₀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      ∀ l : Fin N, Matrix.toEuclideanLin R₀ (q₁ (t₀ + P.pts l)) = q₂ l)
    (lstrp : ℕ := 30) :
    (procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).energy = 0 := by
  rcases hexact with ⟨t₀, ht₀, R₀, hR₀, hall⟩
  refine le_antisymm ?_ (procedure2_energy_nonneg P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp)
  refine (procedure2_energy_le_firstIter P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).trans ?_
  let y₀ : Fin N → EuclideanSpace ℝ (Fin d) := fun l ↦ q₁ (t₀ + P.pts l)
  let R_ku := (kabschUmeyama P.trapWeight q₂ y₀).1
  have hrot0 : discrRotEnergy P.trapWeight q₂ y₀ R₀ = 0 := by
    rw [discrRotEnergy_def]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hall l, sub_self, norm_zero, sq, mul_zero, mul_zero]
  have hrot_ku0 : discrRotEnergy P.trapWeight q₂ y₀ R_ku = 0 :=
    le_antisymm (hrot0 ▸ kabschUmeyama_minimizes_discrRotEnergy P.trapWeight q₂ y₀ R₀ hR₀)
      (discrRotEnergy_nonneg (fun l ↦ (P.trapWeight_pos l).le) q₂ y₀ R_ku)
  have hall_ku : ∀ l : Fin N, Matrix.toEuclideanLin R_ku (q₁ (t₀ + P.pts l)) = q₂ l :=
    eq_of_discrRotEnergy_eq_zero P.trapWeight_pos hrot_ku0
  let cs := (K.sort (· ≤ ·)).map fun s ↦
    let res := kabschUmeyama P.trapWeight q₂ (fun l ↦ q₁ (s + P.pts l))
    (s, res.1, res.2)
  have hlen_le : (sortTopCouples cs).length ≤ itop := by
    rw [length_sortTopCouples, List.length_map, Finset.length_sort]
    exact hcard
  have hmem_sel : (t₀, R_ku, (kabschUmeyama P.trapWeight q₂ y₀).2) ∈ selectTopCouples itop cs := by
    rw [selectTopCouples_def, List.take_of_length_le hlen_le]
    exact (perm_sortTopCouples cs).mem_iff.mpr
      (List.mem_map.mpr ⟨t₀, (Finset.mem_sort (· ≤ ·)).mpr ht₀, rfl⟩)
  have hmem_scr : (t₀, R_ku) ∈ procedure2ScreenCouples P K itop q₂ q₁ :=
    List.mem_map.mpr ⟨(t₀, R_ku, (kabschUmeyama P.trapWeight q₂ y₀).2), hmem_sel, rfl⟩
  rw [procedure2FirstIter_def P K hK itop ω q₁ q₂ lstrp]
  split
  · next hemp => rw [hemp] at hmem_scr; cases hmem_scr
  · next c₀ cs' hscr =>
    have hmem_cons : (t₀, R_ku) ∈ c₀ :: cs' := hscr ▸ hmem_scr
    have hmem_map : procedure2RefineCouple P ω q₁ q₂ (t₀, R_ku) lstrp ∈
        procedure2RefineCouple P ω q₁ q₂ c₀ lstrp ::
          cs'.map (fun c ↦ procedure2RefineCouple P ω q₁ q₂ c lstrp) := by
      rw [← List.map_cons (f := fun c ↦ procedure2RefineCouple P ω q₁ q₂ c lstrp)]
      exact List.mem_map_of_mem hmem_cons
    exact (selectMinBy_le Procedure2State.energy _ _ _ hmem_map).trans
      (procedure2RefineCouple_energy_eq_zero P hω q₁ q₂ hall_ku lstrp).le

/-- Exact zero-energy recovery for `procedure2` when `1 ≤ itop`, `1 ≤ ω`, and the weighted shifted
`L^2` norm of `q₁` at `t₀` dominates candidate shifts in `K` (including arc-length constant-norm
SRVFs and closed curves on uniform partitions). -/
theorem procedure2_energy_eq_zero_of_shift_norm_le {d N : ℕ}
    (P : UnitPartition N) (K : Finset ℝ) (hK : K.Nonempty)
    {itop ω : ℕ} (hitop : 1 ≤ itop) (hω : 1 ≤ ω) (iten : ℕ) (tol : ℝ)
    (β₁ q₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (β₂ q₂ : Fin N → EuclideanSpace ℝ (Fin d))
    {t₀ : ℝ} (ht₀ : t₀ ∈ K)
    {R₀ : Matrix (Fin d) (Fin d) ℝ} (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (hall : ∀ l : Fin N, Matrix.toEuclideanLin R₀ (q₁ (t₀ + P.pts l)) = q₂ l)
    (hnorm : ∀ s ∈ K, (∑ l : Fin N, P.trapWeight l * ‖q₁ (s + P.pts l)‖ ^ 2) ≤
      ∑ l : Fin N, P.trapWeight l * ‖q₁ (t₀ + P.pts l)‖ ^ 2)
    (lstrp : ℕ := 30) :
    (procedure2 P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).energy = 0 := by
  refine le_antisymm ?_ (procedure2_energy_nonneg P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp)
  refine (procedure2_energy_le_firstIter P K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).trans ?_
  let cs := (K.sort (· ≤ ·)).map fun s ↦
    let res := kabschUmeyama P.trapWeight q₂ (fun l ↦ q₁ (s + P.pts l))
    (s, res.1, res.2)
  have hcs_ne : cs ≠ [] := fun h0 ↦ by
    have hlen := congrArg List.length h0
    simp only [cs, List.length_map, Finset.length_sort, List.length_nil] at hlen
    exact (Finset.card_pos.mpr hK).ne' hlen
  have hsel_ne := selectTopCouples_ne_nil hitop hcs_ne
  obtain ⟨htop_mem, htop_max⟩ := head_selectTopCouples_maximizes_score hitop hcs_ne
  obtain ⟨x, xs, hsel_eq⟩ := List.exists_cons_of_ne_nil hsel_ne
  have hx_eq : (selectTopCouples itop cs).head hsel_ne = x := by
    simp only [hsel_eq, List.head_cons]
  rw [hx_eq] at htop_mem htop_max
  rcases List.mem_map.mp htop_mem with ⟨t₁, ht₁_sort, ht₁_eq⟩
  dsimp only at ht₁_eq
  subst ht₁_eq
  have ht₁K : t₁ ∈ K := (Finset.mem_sort (· ≤ ·)).mp ht₁_sort
  let y₀ : Fin N → EuclideanSpace ℝ (Fin d) := fun l ↦ q₁ (t₀ + P.pts l)
  let y₁ : Fin N → EuclideanSpace ℝ (Fin d) := fun l ↦ q₁ (t₁ + P.pts l)
  let R₁ := (kabschUmeyama P.trapWeight q₂ y₁).1
  have hscr_eq : procedure2ScreenCouples P K itop q₂ q₁ =
      (t₁, R₁) :: xs.map (fun z ↦ (z.1, z.2.1)) := by
    rw [procedure2ScreenCouples_def]
    change (selectTopCouples itop cs).map (fun z ↦ (z.1, z.2.1)) = _
    rw [hsel_eq, List.map_cons]
  have hfirst_le : (procedure2FirstIter P K hK itop ω q₁ q₂ lstrp).energy ≤
      (procedure2RefineCouple P ω q₁ q₂ (t₁, R₁) lstrp).energy := by
    rw [procedure2FirstIter_def P K hK itop ω q₁ q₂ lstrp, hscr_eq]
    exact selectMinBy_le_init Procedure2State.energy _ _
  refine hfirst_le.trans ?_
  have hc₀_mem : (t₀, (kabschUmeyama P.trapWeight q₂ y₀).1,
      (kabschUmeyama P.trapWeight q₂ y₀).2) ∈ cs :=
    List.mem_map.mpr ⟨t₀, (Finset.mem_sort (· ≤ ·)).mpr ht₀, rfl⟩
  have htr_le : (kabschUmeyama P.trapWeight q₂ y₀).2 ≤ (kabschUmeyama P.trapWeight q₂ y₁).2 :=
    htop_max _ hc₀_mem
  have hrot0 : discrRotEnergy P.trapWeight q₂ y₀ R₀ = 0 := by
    rw [discrRotEnergy_def]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [hall l, sub_self, norm_zero, sq, mul_zero, mul_zero]
  have hexp0 := discrRotEnergy_eq_sum_sub_two_trace P.trapWeight q₂ y₀
    (Matrix.mem_specialOrthogonalGroup_iff.mp hR₀).1
  have hexp1 := discrRotEnergy_eq_sum_sub_two_trace P.trapWeight q₂ y₁
    (Matrix.mem_specialOrthogonalGroup_iff.mp
      (kabschUmeyama_fst_mem_specialOrthogonalGroup P.trapWeight q₂ y₁)).1
  have htr0_le : (R₀ * (discrCrossCov P.trapWeight q₂ y₀)ᵀ).trace ≤
      ((kabschUmeyama P.trapWeight q₂ y₀).1 * (discrCrossCov P.trapWeight q₂ y₀)ᵀ).trace :=
    kabschUmeyama_maximizes_trace P.trapWeight q₂ y₀ R₀ hR₀
  rw [kabschUmeyama_snd, kabschUmeyama_snd] at htr_le
  have hsum_split : ∀ y : Fin N → EuclideanSpace ℝ (Fin d),
      (∑ l : Fin N, P.trapWeight l * (‖q₂ l‖ ^ 2 + ‖y l‖ ^ 2)) =
        (∑ l : Fin N, P.trapWeight l * ‖q₂ l‖ ^ 2) +
          ∑ l : Fin N, P.trapWeight l * ‖y l‖ ^ 2 := fun y ↦ by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hrot0, hsum_split y₀] at hexp0
  rw [hsum_split y₁] at hexp1
  have hn_le : (∑ l : Fin N, P.trapWeight l * ‖y₁ l‖ ^ 2) ≤
      ∑ l : Fin N, P.trapWeight l * ‖y₀ l‖ ^ 2 := hnorm t₁ ht₁K
  have hrot1_le0 : discrRotEnergy P.trapWeight q₂ y₁ R₁ ≤ 0 := by
    dsimp only [R₁]
    linarith
  have hrot1_0 : discrRotEnergy P.trapWeight q₂ y₁ R₁ = 0 :=
    le_antisymm hrot1_le0 (discrRotEnergy_nonneg (fun l ↦ (P.trapWeight_pos l).le) q₂ y₁ R₁)
  have hall₁ : ∀ l : Fin N, Matrix.toEuclideanLin R₁ (q₁ (t₁ + P.pts l)) = q₂ l :=
    eq_of_discrRotEnergy_eq_zero P.trapWeight_pos hrot1_0
  exact (procedure2RefineCouple_energy_eq_zero P hω q₁ q₂ hall₁ lstrp).le

/-- Exact zero-energy recovery for `procedure2` in the closed-curve uniform-partition setting:
when `P = uniformUnitPartition hN`, `q₁` is `1`-periodic, every shift in `K` is a partition node
`t_m` (`0 ≤ m < L`), `1 ≤ itop`, and `1 ≤ ω`, exact rigid-and-shift alignment yields zero energy. -/
theorem procedure2_energy_eq_zero_of_closed_uniform {d L : ℕ} [NeZero L] (hN : 2 ≤ L + 1)
    (K : Finset ℝ) (hK : K.Nonempty)
    {itop ω : ℕ} (hitop : 1 ≤ itop) (hω : 1 ≤ ω) (iten : ℕ) (tol : ℝ)
    (β₁ : ℝ → EuclideanSpace ℝ (Fin d))
    {q₁ : ℝ → EuclideanSpace ℝ (Fin d)} (hq₁ : Function.Periodic q₁ 1)
    (hK_grid : ∀ s ∈ K, ∃ m : Fin L,
      s = (uniformUnitPartition hN).pts ⟨m.1, Nat.lt_succ_of_lt m.2⟩)
    (β₂ q₂ : Fin (L + 1) → EuclideanSpace ℝ (Fin d))
    (hexact : ∃ t₀ ∈ K, ∃ R₀ ∈ Matrix.specialOrthogonalGroup (Fin d) ℝ,
      ∀ l : Fin (L + 1),
        Matrix.toEuclideanLin R₀ (q₁ (t₀ + (uniformUnitPartition hN).pts l)) = q₂ l)
    (lstrp : ℕ := 30) :
    (procedure2 (uniformUnitPartition hN) K hK itop ω iten tol β₁ q₁ β₂ q₂ lstrp).energy = 0 := by
  let P := uniformUnitPartition hN
  let q₁Nodes : Fin (L + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ q₁ (P.pts j)
  have hnorm_const : ∀ s ∈ K,
      (∑ l : Fin (L + 1), P.trapWeight l * ‖q₁ (s + P.pts l)‖ ^ 2) =
        (1 / (L : ℝ)) * ∑ l : Fin L, ‖q₁Nodes ⟨l.1, Nat.lt_succ_of_lt l.2⟩‖ ^ 2 := by
    intro s hs
    rcases hK_grid s hs with ⟨m, rfl⟩
    let f : Fin (L + 1) → ℝ := fun l ↦ ‖shiftedClosedNodes q₁Nodes m l‖ ^ 2
    have hsum_eq :
        (∑ l : Fin (L + 1), P.trapWeight l *
          ‖q₁ (P.pts ⟨m.1, Nat.lt_succ_of_lt m.2⟩ + P.pts l)‖ ^ 2) =
          ∑ l : Fin (L + 1), P.trapWeight l * f l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [f]
      rw [← shiftedClosedNodes_eq_periodic_sample hN hq₁ (fun _ ↦ rfl) m l]
    have hf : f ⟨L, Nat.lt_succ_self L⟩ = f ⟨0, Nat.zero_lt_succ L⟩ := by
      dsimp only [f]
      rw [shiftedClosedNodes_closed_endpoints]
    rw [hsum_eq, sum_uniform_trapWeight_of_closed hN hf]
    simp only [Nat.add_sub_cancel]
    exact congrArg ((1 / (L : ℝ)) * ·) (sum_shiftedClosedNodes_eq q₁Nodes m fun v ↦ ‖v‖ ^ 2)
  rcases hexact with ⟨t₀, ht₀, R₀, hR₀, hall⟩
  exact procedure2_energy_eq_zero_of_shift_norm_le P K hK hitop hω iten tol β₁ q₁ β₂ q₂ ht₀ hR₀
    hall (fun s hs ↦ by rw [hnorm_const s hs, hnorm_const t₀ ht₀]) lstrp

end Papers.arxiv_2409_19380
