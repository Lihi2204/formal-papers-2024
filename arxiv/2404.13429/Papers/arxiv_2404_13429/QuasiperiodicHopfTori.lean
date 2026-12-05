module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.QuasiperiodicAdjoint

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.Irrational

/-!
# Decoupled Hopf Tori and Lemma 3.3 Homogeneous-Resonance Counterexample

This module constructs the explicit `(m + 1)`-torus family `hopfTorus m ρ :
NormallyHyperbolicTorus (2 * (m + 1)) m` of `m + 1` decoupled planar Hopf limit cycles with
frequencies `(1, ρ_0, …, ρ_{m-1})` and radial Floquet exponent `-4π`, proves exact bijectivity of
`Γ_0` on `transversalSections` via a closed-form Neumann-series inverse, and instantiates:

- `hopfNonResonantTorus` (`m = 1`, `ρ = ![√2]`): satisfies `UnitAddTorus.IsNonResonantModZ` and
  jointly instantiates Lemma 3.3 (`existsUnique_adjointTime_bvp`) on a genuine quasiperiodic torus.
- `hopfResonantTorus` (`m = 2`, `ρ = ![√2, √2]`): satisfies `rᵀ ρ ≠ 1` for all `r : Fin 2 → ℚ`
  (line 674 of `arXiv:2404.13429v1`) while admitting a second distinct smooth `ℤ²`-periodic
  solution `μ(φ, t) = (1 + cos(2π(φ₀ - φ₁))) λ_t(φ, t)` of Lemma 3.3's adjoint BVP
  (`exists_ne_adjointTime_bvp_hopfResonantTorus`).

## Source correspondence

- `arXiv:2404.13429v1`, Section 3.1 (line 674) and Lemma 3.3 (`\label{lem:adjbvpquasi}`,
  `\label{eq:covardifftorus}`, lines 759–802 of `AhsanDankowiczKuehn.tex`).

## Formalization notes

- **Section 3.1, line 674 & Lemma 3.3 (`\label{lem:adjbvpquasi}`, `arXiv:2404.13429v1`)**: Line 674
  requires `rᵀ ρ ≠ 1` for all `r ∈ ℚ^m`. For `m ≥ 2`, this rules out inhomogeneous resonances
  `kᵀ ρ = q` (`q ≠ 0`) while permitting homogeneous resonances `kᵀ ρ = 0` (`k ∈ ℤ^m \ {0}`),
  invalidating Lemma 3.3's uniqueness claim on `hopfResonantTorus`. Lemma 3.3 holds sharply under
  `UnitAddTorus.IsNonResonantModZ o.ρ`.
-/

public section

open Filter Set MeasureTheory intervalIntegral ContinuousLinearMap
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2404_13429

section HopfToriHelpers

private noncomputable def euclidPiCLE (N : ℕ) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).toContinuousLinearEquiv

private noncomputable def matrixPiCLE' (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ ≃L[ℝ] (Fin a → Fin b → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M i j ↦ M i j
      invFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem hasDerivAt_matrix_mul' {a b c : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ}
    {M' : Matrix (Fin a) (Fin b) ℝ} {N : ℝ → Matrix (Fin b) (Fin c) ℝ}
    {N' : Matrix (Fin b) (Fin c) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) (hN : HasDerivAt N N' t) :
    HasDerivAt (fun s ↦ M s * N s) (M' * N t + M t * N') t := by
  have hm_ij : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t := fun i j ↦ by
    have h1 := (matrixPiCLE' a b).hasFDerivAt.comp_hasDerivAt t hM
    exact (_root_.hasDerivAt_pi.mp ((_root_.hasDerivAt_pi.mp h1) i)) j
  have hn_jk : ∀ j k, HasDerivAt (fun s ↦ N s j k) (N' j k) t := fun j k ↦ by
    have h1 := (matrixPiCLE' b c).hasFDerivAt.comp_hasDerivAt t hN
    exact (_root_.hasDerivAt_pi.mp ((_root_.hasDerivAt_pi.mp h1) j)) k
  have hpi : HasDerivAt (fun s (i : Fin a) (k : Fin c) ↦ (M s * N s) i k)
      (fun i k ↦ (M' * N t + M t * N') i k) t :=
    _root_.hasDerivAt_pi.mpr fun i ↦ _root_.hasDerivAt_pi.mpr fun k ↦ by
      simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
        (hm_ij i j).mul (hn_jk j k)).congr_of_eventuallyEq (.of_forall fun s ↦ by simp)
  exact ((matrixPiCLE' a c).symm.hasFDerivAt.comp_hasDerivAt t hpi).congr_deriv rfl

private theorem hasDerivAt_toLp {N : ℕ} {g : ℝ → Fin N → ℝ} {g' : Fin N → ℝ} {t : ℝ}
    (h : ∀ r, HasDerivAt (fun s ↦ g s r) (g' r) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (g s)) (WithLp.toLp 2 g') t := by
  have heq : (fun s ↦ WithLp.toLp 2 (g s)) = (euclidPiCLE N).symm ∘ g := rfl
  rw [heq]
  exact ((euclidPiCLE N).symm.hasFDerivAt.comp_hasDerivAt t
    (_root_.hasDerivAt_pi.mpr h)).congr_deriv rfl

private def finBlockEquiv (m : ℕ) : Fin (m + 1) × Fin 2 ≃ Fin (2 * (m + 1)) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun r := (⟨r.1 / 2, by omega⟩, ⟨r.1 % 2, by omega⟩)
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> dsimp <;> omega
  right_inv r := by ext; dsimp; omega

private noncomputable def erVec (θ : ℝ) : Fin 2 → ℝ :=
  ![Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ)]

private noncomputable def ethVec (θ : ℝ) : Fin 2 → ℝ :=
  ![-Real.sin (2 * Real.pi * θ), Real.cos (2 * Real.pi * θ)]

private theorem erVec_dot_self (θ : ℝ) : (∑ p : Fin 2, erVec θ p * erVec θ p) = 1 := by
  rw [Fin.sum_univ_two]; dsimp [erVec]; linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * θ)

private theorem ethVec_dot_self (θ : ℝ) : (∑ p : Fin 2, ethVec θ p * ethVec θ p) = 1 := by
  rw [Fin.sum_univ_two]; dsimp [ethVec]; linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * θ)

private theorem erVec_dot_ethVec (θ : ℝ) : (∑ p : Fin 2, erVec θ p * ethVec θ p) = 0 := by
  rw [Fin.sum_univ_two]; dsimp [erVec, ethVec]; ring

private theorem erVec_outer_add_ethVec_outer (θ : ℝ) (p q : Fin 2) :
    erVec θ p * erVec θ q + ethVec θ p * ethVec θ q = if p = q then 1 else 0 := by
  fin_cases p <;> fin_cases q <;> dsimp [erVec, ethVec]
  · linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
  · ring
  · ring
  · linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * θ)

private theorem erVec_add_int (θ : ℝ) (z : ℤ) : erVec (θ + z) = erVec θ := by
  have h : 2 * Real.pi * (θ + z) = 2 * Real.pi * θ + z * (2 * Real.pi) := by ring
  ext p; fin_cases p <;> dsimp [erVec] <;>
    rw [h] <;> [exact Real.cos_add_int_mul_two_pi _ z; exact Real.sin_add_int_mul_two_pi _ z]

private theorem ethVec_add_int (θ : ℝ) (z : ℤ) : ethVec (θ + z) = ethVec θ := by
  have h : 2 * Real.pi * (θ + z) = 2 * Real.pi * θ + z * (2 * Real.pi) := by ring
  ext p; fin_cases p <;> dsimp [ethVec] <;> rw [h]
  · rw [Real.sin_add_int_mul_two_pi]
  · exact Real.cos_add_int_mul_two_pi _ z

private theorem hasDerivAt_erVec (θ₀ ν t : ℝ) (p : Fin 2) :
    HasDerivAt (fun s ↦ erVec (θ₀ + ν * s) p) (2 * Real.pi * ν * ethVec (θ₀ + ν * t) p) t := by
  have ha : HasDerivAt (fun s ↦ 2 * Real.pi * (θ₀ + ν * s)) (2 * Real.pi * ν) t :=
    (((hasDerivAt_const t θ₀).add ((hasDerivAt_id t).const_mul ν)).const_mul
      (2 * Real.pi)).congr_deriv (by ring)
  fin_cases p <;> dsimp [erVec, ethVec]
  · exact (ha.cos).congr_deriv (by ring)
  · exact (ha.sin).congr_deriv (by ring)

private theorem hasDerivAt_ethVec (θ₀ ν t : ℝ) (p : Fin 2) :
    HasDerivAt (fun s ↦ ethVec (θ₀ + ν * s) p) (-2 * Real.pi * ν * erVec (θ₀ + ν * t) p) t := by
  have ha : HasDerivAt (fun s ↦ 2 * Real.pi * (θ₀ + ν * s)) (2 * Real.pi * ν) t :=
    (((hasDerivAt_const t θ₀).add ((hasDerivAt_id t).const_mul ν)).const_mul
      (2 * Real.pi)).congr_deriv (by ring)
  fin_cases p <;> dsimp [erVec, ethVec]
  · exact (ha.sin.neg).congr_deriv (by ring)
  · exact (ha.cos).congr_deriv (by ring)

private def hopfFreq {m : ℕ} (ρ : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.cases 1 ρ

private def hopfAngle {m : ℕ} (ρ : Fin m → ℝ) (φ : Fin m → ℝ) (t : ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases t fun i ↦ φ i + ρ i * t

private theorem hopfAngle_eq_zero_add {m : ℕ} (ρ φ : Fin m → ℝ) (t : ℝ) (k : Fin (m + 1)) :
    hopfAngle ρ φ t k = hopfAngle ρ φ 0 k + hopfFreq ρ k * t := by
  refine Fin.cases ?_ ?_ k <;> simp [hopfAngle, hopfFreq]

/-- Autonomous vector field of `m + 1` decoupled planar Hopf oscillators on `ℝ^{2(m+1)}` with
angular frequencies `(1, ρ_0, …, ρ_{m-1})` and radial Floquet exponent `-4π`. -/
noncomputable def hopfTorusVecField (m : ℕ) (ρ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * (m + 1)))) : EuclideanSpace ℝ (Fin (2 * (m + 1))) :=
  WithLp.toLp 2 fun r ↦
    let k := ((finBlockEquiv m).symm r).1; let p := ((finBlockEquiv m).symm r).2
    let u := x.ofLp (finBlockEquiv m (k, 0)); let v := x.ofLp (finBlockEquiv m (k, 1))
    let ν := hopfFreq ρ k
    if p = 0 then -2 * Real.pi * ν * v - 2 * Real.pi * u * (u ^ 2 + v ^ 2 - 1)
    else 2 * Real.pi * ν * u - 2 * Real.pi * v * (u ^ 2 + v ^ 2 - 1)

/-- Explicit parametrization `γ(φ, t)` of the invariant `(m + 1)`-torus of
`hopfTorusVecField m ρ`. -/
noncomputable def hopfTorusGamma (m : ℕ) (ρ : Fin m → ℝ) (φ : Fin m → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (2 * (m + 1))) :=
  WithLp.toLp 2 fun r ↦
    erVec (hopfAngle ρ φ t ((finBlockEquiv m).symm r).1) ((finBlockEquiv m).symm r).2

private theorem contDiff_hopfVecField (m : ℕ) (ρ : Fin m → ℝ) :
    ContDiff ℝ 2 (hopfTorusVecField m ρ) := by
  refine (euclidPiCLE (2 * (m + 1))).symm.contDiff.comp (contDiff_pi.mpr fun r ↦ ?_)
  have hu : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin (2 * (m + 1))) ↦
      x.ofLp (finBlockEquiv m (((finBlockEquiv m).symm r).1, 0)) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * (m + 1)) ↦ ℝ) _).contDiff
  have hv : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin (2 * (m + 1))) ↦
      x.ofLp (finBlockEquiv m (((finBlockEquiv m).symm r).1, 1)) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * (m + 1)) ↦ ℝ) _).contDiff
  dsimp only [hopfTorusVecField]
  split_ifs
  · exact ((contDiff_const.mul hv).sub
      ((contDiff_const.mul hu).mul ((hu.pow 2).add (hv.pow 2) |>.sub contDiff_const)))
  · exact ((contDiff_const.mul hu).sub
      ((contDiff_const.mul hv).mul ((hu.pow 2).add (hv.pow 2) |>.sub contDiff_const)))

private theorem contDiff_hopfGamma (m : ℕ) (ρ : Fin m → ℝ) :
    ContDiff ℝ 2 (Function.uncurry (hopfTorusGamma m ρ)) := by
  refine (euclidPiCLE (2 * (m + 1))).symm.contDiff.comp (contDiff_pi.mpr fun r ↦ ?_)
  have ha : ContDiff ℝ 2 fun z : (Fin m → ℝ) × ℝ ↦
      2 * Real.pi * hopfAngle ρ z.1 z.2 ((finBlockEquiv m).symm r).1 := by
    refine contDiff_const.mul (Fin.cases ?_ ?_ ((finBlockEquiv m).symm r).1)
    · exact contDiff_snd
    · intro i
      exact ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp contDiff_fst).add
        (contDiff_const.mul contDiff_snd)
  rcases hp : ((finBlockEquiv m).symm r).2 with ⟨_ | _ | _, hp'⟩
  · change ContDiff ℝ 2 (fun z : (Fin m → ℝ) × ℝ ↦
      Real.cos (2 * Real.pi * hopfAngle ρ z.1 z.2 ((finBlockEquiv m).symm r).1))
    exact Real.contDiff_cos.comp ha
  · change ContDiff ℝ 2 (fun z : (Fin m → ℝ) × ℝ ↦
      Real.sin (2 * Real.pi * hopfAngle ρ z.1 z.2 ((finBlockEquiv m).symm r).1))
    exact Real.contDiff_sin.comp ha
  · omega

private theorem hasDerivAt_hopfGamma (m : ℕ) (ρ φ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (hopfTorusGamma m ρ φ)
      ((1 : ℝ) • hopfTorusVecField m ρ (hopfTorusGamma m ρ φ t)) t := by
  refine (hasDerivAt_toLp fun r ↦ ?_).congr_deriv (one_smul ℝ _).symm
  set k := ((finBlockEquiv m).symm r).1; set p := ((finBlockEquiv m).symm r).2
  have hsq : (erVec (hopfAngle ρ φ t k) 0) ^ 2 + (erVec (hopfAngle ρ φ t k) 1) ^ 2 - 1 = 0 := by
    dsimp [erVec]; linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * hopfAngle ρ φ t k)
  have hd : HasDerivAt (fun s ↦ erVec (hopfAngle ρ φ s k) p)
      (2 * Real.pi * hopfFreq ρ k * ethVec (hopfAngle ρ φ t k) p) t := by
    simpa only [← hopfAngle_eq_zero_add] using
      hasDerivAt_erVec (hopfAngle ρ φ 0 k) (hopfFreq ρ k) t p
  refine hd.congr_deriv ?_
  dsimp only [hopfTorusVecField]
  simp only [hopfTorusGamma, WithLp.ofLp_toLp, Equiv.symm_apply_apply, hsq, mul_zero, sub_zero]
  rcases p with ⟨_ | _ | _, hp'⟩
  · simp [erVec, ethVec, k]
  · simp [erVec, ethVec, k]
  · omega

private theorem deriv_hopfGamma_zero (m : ℕ) (ρ φ : Fin m → ℝ) :
    deriv (hopfTorusGamma m ρ φ) 0 = WithLp.toLp 2 fun r ↦
      2 * Real.pi * hopfFreq ρ ((finBlockEquiv m).symm r).1 *
        ethVec (hopfAngle ρ φ 0 ((finBlockEquiv m).symm r).1) ((finBlockEquiv m).symm r).2 := by
  refine (hasDerivAt_toLp fun q ↦ ?_).deriv
  simpa only [← hopfAngle_eq_zero_add, mul_zero, add_zero] using
    hasDerivAt_erVec (hopfAngle ρ φ 0 ((finBlockEquiv m).symm q).1)
      (hopfFreq ρ ((finBlockEquiv m).symm q).1) 0 ((finBlockEquiv m).symm q).2

private theorem fderiv_hopfGamma_zero (m : ℕ) (ρ : Fin m → ℝ) (i : Fin m) (φ : Fin m → ℝ) :
    fderiv ℝ (fun ψ ↦ hopfTorusGamma m ρ ψ 0) φ (Pi.single i (1 : ℝ)) =
      WithLp.toLp 2 fun r ↦
        if ((finBlockEquiv m).symm r).1 = i.succ then
          2 * Real.pi * ethVec (φ i) ((finBlockEquiv m).symm r).2
        else 0 := by
  let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
  let Lr : Fin (2 * (m + 1)) → (Fin m → ℝ) →L[ℝ] ℝ := fun r ↦
    Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
      (fun j ↦ (2 * Real.pi * ethVec (φ j) ((finBlockEquiv m).symm r).2) • P j)
      ((finBlockEquiv m).symm r).1
  have hpi : HasFDerivAt (fun ψ r ↦ erVec (hopfAngle ρ ψ 0 ((finBlockEquiv m).symm r).1)
      ((finBlockEquiv m).symm r).2) (ContinuousLinearMap.pi Lr) φ :=
    hasFDerivAt_pi.mpr fun r ↦ by
      dsimp only [Lr]
      refine Fin.cases (motive := fun k ↦ HasFDerivAt
          (fun ψ : Fin m → ℝ ↦ erVec (hopfAngle ρ ψ 0 k) ((finBlockEquiv m).symm r).2)
          (Fin.cases (0 : (Fin m → ℝ) →L[ℝ] ℝ)
            (fun j ↦ (2 * Real.pi * ethVec (φ j) ((finBlockEquiv m).symm r).2) • P j) k) φ)
          ?_ ?_ ((finBlockEquiv m).symm r).1
      · simpa [hopfAngle] using hasFDerivAt_const _ φ
      · intro j
        have ha : HasFDerivAt (fun ψ : Fin m → ℝ ↦ 2 * Real.pi * ψ j)
            ((2 * Real.pi) • P j) φ := (P j).hasFDerivAt.const_mul (2 * Real.pi)
        have hcos : HasFDerivAt (fun ψ : Fin m → ℝ ↦ Real.cos (2 * Real.pi * ψ j))
            ((2 * Real.pi * (-Real.sin (2 * Real.pi * φ j))) • P j) φ := by
          have hc : HasFDerivAt (Real.cos ∘ fun ψ : Fin m → ℝ ↦ 2 * Real.pi * ψ j)
              ((-Real.sin (2 * Real.pi * φ j)) • ((2 * Real.pi) • P j)) φ :=
            (Real.hasDerivAt_cos (2 * Real.pi * φ j)).comp_hasFDerivAt φ ha
          exact hc.congr_fderiv (by ext dψ; simp [smul_eq_mul]; ring)
        have hsin : HasFDerivAt (fun ψ : Fin m → ℝ ↦ Real.sin (2 * Real.pi * ψ j))
            ((2 * Real.pi * Real.cos (2 * Real.pi * φ j)) • P j) φ := by
          have hs : HasFDerivAt (Real.sin ∘ fun ψ : Fin m → ℝ ↦ 2 * Real.pi * ψ j)
              ((Real.cos (2 * Real.pi * φ j)) • ((2 * Real.pi) • P j)) φ :=
            (Real.hasDerivAt_sin (2 * Real.pi * φ j)).comp_hasFDerivAt φ ha
          exact hs.congr_fderiv (by ext dψ; simp [smul_eq_mul]; ring)
        by_cases hp0 : ((finBlockEquiv m).symm r).2 = 0
        · rw [hp0]; simpa [hopfAngle, erVec, ethVec] using hcos
        · have hp1 : ((finBlockEquiv m).symm r).2 = 1 := Fin.eq_one_of_ne_zero _ hp0
          rw [hp1]; simpa [hopfAngle, erVec, ethVec] using hsin
  have hfd : HasFDerivAt (fun ψ ↦ hopfTorusGamma m ρ ψ 0)
      ((euclidPiCLE (2 * (m + 1))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi Lr)) φ :=
    (euclidPiCLE (2 * (m + 1))).symm.hasFDerivAt.comp φ hpi
  rw [hfd.fderiv]; ext r
  change Lr r (Pi.single i 1) = _
  dsimp only [Lr]
  by_cases hk0 : ((finBlockEquiv m).symm r).1 = 0
  · rw [hk0]; simp [(Fin.succ_ne_zero i).symm]
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hk0
    rw [← hj]
    simp only [Fin.cases_succ, smul_apply, proj_apply, P, smul_eq_mul, Fin.succ_inj]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

private theorem linearIndependent_hopfGamma (m : ℕ) (ρ φ : Fin m → ℝ) :
    LinearIndependent ℝ (Fin.cases (deriv (hopfTorusGamma m ρ φ) 0)
      (fun i : Fin m ↦ fderiv ℝ (fun ψ ↦ hopfTorusGamma m ρ ψ 0) φ (Pi.single i (1 : ℝ)))) := by
  have hdt := deriv_hopfGamma_zero m ρ φ
  have hdp := fderiv_hopfGamma_zero m ρ
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  have hc0 : c 0 = 0 := by
    have h01 := congrArg (fun v : EuclideanSpace ℝ _ ↦ v.ofLp (finBlockEquiv m (0, 1))) hc
    simp only [Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, hdt, hdp, PiLp.add_apply,
      PiLp.smul_apply, PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Equiv.symm_apply_apply, (Fin.succ_ne_zero _).symm, ↓reduceIte, mul_zero, smul_eq_mul,
      Finset.sum_const_zero, add_zero, hopfFreq, hopfAngle, ethVec, Real.cos_zero, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h01
    exact (mul_eq_zero.mp h01).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  intro idx; refine Fin.cases hc0 (fun i ↦ ?_) idx
  have hp_eq : ∀ p : Fin 2, c i.succ * (2 * Real.pi * ethVec (φ i) p) = 0 := fun p ↦ by
    have hp := congrArg (fun v : EuclideanSpace ℝ _ ↦ v.ofLp (finBlockEquiv m (i.succ, p))) hc
    simpa only [Fin.sum_univ_succ, hc0, zero_smul, zero_add, Fin.cases_succ, hdp,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Equiv.symm_apply_apply, Fin.succ_inj,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      PiLp.zero_apply] using hp
  have hsum : c i.succ * (2 * Real.pi) = 0 := by
    calc c i.succ * (2 * Real.pi)
        = c i.succ * (2 * Real.pi) * (ethVec (φ i) 0 * ethVec (φ i) 0 +
            ethVec (φ i) 1 * ethVec (φ i) 1) := by
          have h1 := ethVec_dot_self (φ i); rw [Fin.sum_univ_two] at h1; rw [h1, mul_one]
      _ = (c i.succ * (2 * Real.pi * ethVec (φ i) 0)) * ethVec (φ i) 0 +
            (c i.succ * (2 * Real.pi * ethVec (φ i) 1)) * ethVec (φ i) 1 := by ring
      _ = 0 := by rw [hp_eq 0, hp_eq 1]; ring
  exact (mul_eq_zero.mp hsum).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)

private theorem isZPeriodic_hopfGamma (m : ℕ) (ρ : Fin m → ℝ) (t : ℝ) :
    IsZPeriodic (fun φ ↦ hopfTorusGamma m ρ φ t) := fun z φ ↦ by
  ext r; dsimp [hopfTorusGamma]
  refine Fin.cases (motive := fun k ↦ erVec (hopfAngle ρ (φ + fun j ↦ (z j : ℝ)) t k) _ =
      erVec (hopfAngle ρ φ t k) _) rfl (fun i ↦ ?_) ((finBlockEquiv m).symm r).1
  have hang : hopfAngle ρ (φ + fun j ↦ (z j : ℝ)) t i.succ =
      hopfAngle ρ φ t i.succ + (z i : ℝ) := by simp [hopfAngle]; ring
  rw [hang, congrFun (erVec_add_int _ (z i))]

private theorem hopfGamma_qper (m : ℕ) (ρ φ : Fin m → ℝ) (t : ℝ) :
    hopfTorusGamma m ρ φ (t + 1) = hopfTorusGamma m ρ (φ + ρ) t := by
  ext r; dsimp [hopfTorusGamma]
  refine Fin.cases (motive := fun k ↦ erVec (hopfAngle ρ φ (t + 1) k) _ =
      erVec (hopfAngle ρ (φ + ρ) t k) _) ?_ ?_ ((finBlockEquiv m).symm r).1
  · simpa [hopfAngle] using congrFun (erVec_add_int t (1 : ℤ)) ((finBlockEquiv m).symm r).2
  · intro i; exact congrArg (fun θ ↦ erVec θ _) (by simp [hopfAngle]; ring)

/-- Quasiperiodic `(m + 1)`-torus structure for `m + 1` decoupled planar Hopf oscillators. -/
noncomputable def hopfQuasiperiodicTorus (m : ℕ) (ρ : Fin m → ℝ) :
    QuasiperiodicTorus (2 * (m + 1)) m where
  f := hopfTorusVecField m ρ
  T := 1
  ρ := ρ
  γ := hopfTorusGamma m ρ
  hT := zero_lt_one
  hf := contDiff_hopfVecField m ρ
  hγ_smooth := contDiff_hopfGamma m ρ
  hγ_per := isZPeriodic_hopfGamma m ρ
  hγ_qper := hopfGamma_qper m ρ
  hγ_ode := hasDerivAt_hopfGamma m ρ
  hγ_indep := linearIndependent_hopfGamma m ρ

private noncomputable def hopfWTime (m : ℕ) (_ : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (2 * (m + 1))) :=
  WithLp.toLp 2 fun r ↦ if r = finBlockEquiv m (0, 1) then (2 * Real.pi)⁻¹ else 0

private noncomputable def hopfWPhase (m : ℕ) (ρ : Fin m → ℝ) (i : Fin m) (φ : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (2 * (m + 1))) :=
  (WithLp.toLp 2 fun r ↦
    if ((finBlockEquiv m).symm r).1 = i.succ then
      (2 * Real.pi)⁻¹ * ethVec (φ i) ((finBlockEquiv m).symm r).2
    else 0) - ρ i • hopfWTime m φ

/-- Block-diagonal radial outer-product kernel `R(φ₁, φ₂)` for `hopfQuasiperiodicTorus m ρ`. -/
noncomputable def hopfRadMat (m : ℕ) (ρ φ₁ φ₂ : Fin m → ℝ) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  Matrix.of fun r s ↦
    if ((finBlockEquiv m).symm r).1 = ((finBlockEquiv m).symm s).1 then
      erVec (hopfAngle ρ φ₁ 0 ((finBlockEquiv m).symm r).1) ((finBlockEquiv m).symm r).2 *
        erVec (hopfAngle ρ φ₂ 0 ((finBlockEquiv m).symm s).1) ((finBlockEquiv m).symm s).2
    else 0

private noncomputable def hopfTanMat (m : ℕ) (ρ φ₁ φ₂ : Fin m → ℝ) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  Matrix.of fun r s ↦
    if ((finBlockEquiv m).symm r).1 = ((finBlockEquiv m).symm s).1 then
      ethVec (hopfAngle ρ φ₁ 0 ((finBlockEquiv m).symm r).1) ((finBlockEquiv m).symm r).2 *
        ethVec (hopfAngle ρ φ₂ 0 ((finBlockEquiv m).symm s).1) ((finBlockEquiv m).symm s).2
    else 0

private theorem hopfRadMat_mul (m : ℕ) (ρ φ₁ φ₂ φ₃ : Fin m → ℝ) :
    hopfRadMat m ρ φ₁ φ₂ * hopfRadMat m ρ φ₂ φ₃ = hopfRadMat m ρ φ₁ φ₃ := by
  ext r s
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finBlockEquiv m), Fintype.sum_prod_type]
  simp only [hopfRadMat, Matrix.of_apply, Equiv.symm_apply_apply]
  by_cases hks : ((finBlockEquiv m).symm r).1 = ((finBlockEquiv m).symm s).1
  · simp only [hks, ↓reduceIte]
    rw [Finset.sum_eq_single ((finBlockEquiv m).symm s).1]
    · simp only [↓reduceIte]
      calc (∑ b : Fin 2, erVec (hopfAngle ρ φ₁ 0 ((finBlockEquiv m).symm s).1)
              ((finBlockEquiv m).symm r).2 * erVec (hopfAngle ρ φ₂ 0 _) b *
              (erVec (hopfAngle ρ φ₂ 0 _) b *
                erVec (hopfAngle ρ φ₃ 0 _) ((finBlockEquiv m).symm s).2))
          = (erVec (hopfAngle ρ φ₁ 0 _) ((finBlockEquiv m).symm r).2 *
              erVec (hopfAngle ρ φ₃ 0 _) ((finBlockEquiv m).symm s).2) *
              ∑ b : Fin 2, erVec (hopfAngle ρ φ₂ 0 ((finBlockEquiv m).symm s).1) b *
                erVec (hopfAngle ρ φ₂ 0 ((finBlockEquiv m).symm s).1) b := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [erVec_dot_self, mul_one]
    · intro k _ hkr
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [Ne.symm hkr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hks, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hrk : ((finBlockEquiv m).symm r).1 = k
    · subst hrk; simp [hks]
    · simp [hrk]

private theorem hopf_nabla_mul_omega_transpose (m : ℕ) (ρ φ₁ φ₂ : Fin m → ℝ) :
    (hopfQuasiperiodicTorus m ρ).nablaMat φ₁ 0 *
      (Matrix.of fun s idx ↦
        (Fin.cases (motive := fun _ ↦ EuclideanSpace ℝ (Fin (2 * (m + 1))))
          (hopfWTime m φ₂) (fun i ↦ hopfWPhase m ρ i φ₂) idx).ofLp s)ᵀ =
      hopfTanMat m ρ φ₁ φ₂ := by
  have hdt : (hopfQuasiperiodicTorus m ρ).derivTime φ₁ 0 = deriv (hopfTorusGamma m ρ φ₁) 0 :=
    (hopfQuasiperiodicTorus m ρ).derivTime_def φ₁ 0
  have hdp : ∀ i, (hopfQuasiperiodicTorus m ρ).derivPhase i φ₁ 0 =
      fderiv ℝ (fun ψ ↦ hopfTorusGamma m ρ ψ 0) φ₁ (Pi.single i 1) := fun i ↦
    (hopfQuasiperiodicTorus m ρ).derivPhase_def i φ₁ 0
  ext r s
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [QuasiperiodicTorus.nablaMat_apply, QuasiperiodicTorus.tangentVec_zero,
    QuasiperiodicTorus.tangentVec_succ, hdt, hdp, deriv_hopfGamma_zero, fderiv_hopfGamma_zero,
    Matrix.transpose_apply, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hopfTanMat]
  have hpi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  refine Fin.cases (motive := fun k ↦
      (2 * Real.pi * hopfFreq ρ k * ethVec (hopfAngle ρ φ₁ 0 k) ((finBlockEquiv m).symm r).2) *
        (hopfWTime m φ₂).ofLp s +
        ∑ i : Fin m, (if k = i.succ then 2 * Real.pi * ethVec (φ₁ i) ((finBlockEquiv m).symm r).2
          else 0) * (hopfWPhase m ρ i φ₂).ofLp s =
      if k = ((finBlockEquiv m).symm s).1 then
        ethVec (hopfAngle ρ φ₁ 0 k) ((finBlockEquiv m).symm r).2 *
          ethVec (hopfAngle ρ φ₂ 0 ((finBlockEquiv m).symm s).1) ((finBlockEquiv m).symm s).2
      else 0) ?_ ?_ ((finBlockEquiv m).symm r).1
  · simp only [(Fin.succ_ne_zero _).symm, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero,
      hopfFreq, Fin.cases_zero, mul_one, hopfAngle, hopfWTime, WithLp.ofLp_toLp]
    by_cases h0s : (0 : Fin (m + 1)) = ((finBlockEquiv m).symm s).1
    · simp only [h0s, ↓reduceIte]
      have hs_eq : (s = finBlockEquiv m (0, 1)) ↔ ((finBlockEquiv m).symm s).2 = 1 := by
        constructor
        · rintro rfl; simp
        · intro hq; apply (finBlockEquiv m).symm.injective; ext <;> simp [← h0s, hq]
      by_cases hq0 : ((finBlockEquiv m).symm s).2 = 0
      · have hne : s ≠ finBlockEquiv m (0, 1) := fun hs ↦ by
          have : (0 : Fin 2) = 1 := hq0.symm.trans (hs_eq.mp hs)
          omega
        have hk0 : ((finBlockEquiv m).symm s).1 = 0 := h0s.symm
        simp [hq0, hk0, ethVec, hne]
      · have hq1 : ((finBlockEquiv m).symm s).2 = 1 := Fin.eq_one_of_ne_zero _ hq0
        have heq : s = finBlockEquiv m (0, 1) := hs_eq.mpr hq1
        subst heq
        simp only [Equiv.symm_apply_apply, ↓reduceIte, ethVec, Fin.cases_zero, mul_zero, add_zero,
          Real.cos_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hpi_ne]
    · have hne : s ≠ finBlockEquiv m (0, 1) := fun hs ↦ h0s (by rw [hs]; simp)
      simp [h0s, hne]
  · intro j
    simp only [Fin.succ_inj, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      hopfFreq, hopfAngle, Fin.cases_succ, hopfWPhase, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, mul_zero, add_zero]
    by_cases hjs : j.succ = ((finBlockEquiv m).symm s).1
    · have hjs' : ((finBlockEquiv m).symm s).1 = j.succ := hjs.symm
      rw [← hjs]
      simp only [↓reduceIte, Fin.cases_succ]
      calc 2 * Real.pi * ρ j * ethVec (φ₁ j) ((finBlockEquiv m).symm r).2 *
            (hopfWTime m φ₂).ofLp s +
            2 * Real.pi * ethVec (φ₁ j) ((finBlockEquiv m).symm r).2 *
              ((2 * Real.pi)⁻¹ * ethVec (φ₂ j) ((finBlockEquiv m).symm s).2 -
                ρ j * (hopfWTime m φ₂).ofLp s)
          = (2 * Real.pi * (2 * Real.pi)⁻¹) *
              (ethVec (φ₁ j) ((finBlockEquiv m).symm r).2 *
                ethVec (φ₂ j) ((finBlockEquiv m).symm s).2) := by ring
        _ = ethVec (φ₁ j) ((finBlockEquiv m).symm r).2 *
              ethVec (φ₂ j) ((finBlockEquiv m).symm s).2 := by
            rw [mul_inv_cancel₀ hpi_ne, one_mul]
    · have hne' : ((finBlockEquiv m).symm s).1 ≠ j.succ := Ne.symm hjs
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjs), ite_eq_right_iff.mpr (fun h ↦ absurd h hne')]
      ring

private noncomputable def hopfVarMat (m : ℕ) (ρ φ : Fin m → ℝ) (t : ℝ) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  Matrix.of fun r s ↦
    let k := ((finBlockEquiv m).symm r).1
    let p := ((finBlockEquiv m).symm r).2
    let q := ((finBlockEquiv m).symm s).2
    let θ := hopfAngle ρ φ t k
    if k = ((finBlockEquiv m).symm s).1 then
      2 * Real.pi * hopfFreq ρ k * (ethVec θ p * erVec θ q - erVec θ p * ethVec θ q) -
        4 * Real.pi * erVec θ p * erVec θ q
    else 0

private theorem varCoeff_hopf_eq (m : ℕ) (ρ φ : Fin m → ℝ) (t : ℝ) :
    (hopfQuasiperiodicTorus m ρ).varCoeff φ t = hopfVarMat m ρ φ t := by
  refine eq_of_toEuclideanCLM fun dx ↦ ?_
  rw [(hopfQuasiperiodicTorus m ρ).toEuclideanCLM_varCoeff]
  have hT1 : (hopfQuasiperiodicTorus m ρ).T = 1 := rfl
  have hf_eq : (hopfQuasiperiodicTorus m ρ).f = hopfTorusVecField m ρ := rfl
  have hγ_eq : (hopfQuasiperiodicTorus m ρ).γ = hopfTorusGamma m ρ := rfl
  rw [hT1, one_smul, hf_eq, hγ_eq]
  suffices hfd : HasFDerivAt (hopfTorusVecField m ρ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfVarMat m ρ φ t)) (hopfTorusGamma m ρ φ t) by
    rw [hfd.fderiv]
  set x₀ := hopfTorusGamma m ρ φ t
  have hpi : HasFDerivAt (fun x r ↦ (hopfTorusVecField m ρ x).ofLp r)
      (ContinuousLinearMap.pi fun r ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (m + 1)) ↦ ℝ) r).comp
          ((euclidPiCLE (2 * (m + 1))).toContinuousLinearMap.comp
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfVarMat m ρ φ t)))) x₀ :=
    hasFDerivAt_pi.mpr fun r ↦ by
      set k := ((finBlockEquiv m).symm r).1
      set p := ((finBlockEquiv m).symm r).2
      let π₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * (m + 1)) ↦ ℝ) (finBlockEquiv m (k, 0))
      let π₁ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * (m + 1)) ↦ ℝ) (finBlockEquiv m (k, 1))
      have h0 : HasFDerivAt π₀ π₀ x₀ := π₀.hasFDerivAt
      have h1 : HasFDerivAt π₁ π₁ x₀ := π₁.hasFDerivAt
      have hr2 : HasFDerivAt (fun x ↦ (π₀ x) ^ 2 + (π₁ x) ^ 2 - 1)
          ((2 * π₀ x₀) • π₀ + (2 * π₁ x₀) • π₁) x₀ :=
        (((h0.pow 2).add (h1.pow 2)).sub (hasFDerivAt_const (1 : ℝ) x₀)).congr_fderiv
          (by ext v; simp)
      have hsq0 : (π₀ x₀) ^ 2 + (π₁ x₀) ^ 2 - 1 = 0 := by
        dsimp [π₀, π₁, x₀, hopfTorusGamma, erVec]
        simp only [Equiv.symm_apply_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * hopfAngle ρ φ t k)
      have hj01 : ethVec (hopfAngle ρ φ t k) 0 * erVec (hopfAngle ρ φ t k) 1 -
          erVec (hopfAngle ρ φ t k) 0 * ethVec (hopfAngle ρ φ t k) 1 = -1 := by
        dsimp [erVec, ethVec]
        linear_combination -(Real.cos_sq_add_sin_sq (2 * Real.pi * hopfAngle ρ φ t k))
      have hj10 : ethVec (hopfAngle ρ φ t k) 1 * erVec (hopfAngle ρ φ t k) 0 -
          erVec (hopfAngle ρ φ t k) 1 * ethVec (hopfAngle ρ φ t k) 0 = 1 := by
        dsimp [erVec, ethVec]
        linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * hopfAngle ρ φ t k)
      rcases hp : p with ⟨pv, hp'⟩
      rcases pv with _ | _ | _
      · have hp0 : ((finBlockEquiv m).symm r).2 = 0 := hp
        have h_even : HasFDerivAt
            (fun x ↦ -2 * Real.pi * hopfFreq ρ k * π₁ x -
              2 * Real.pi * π₀ x * ((π₀ x) ^ 2 + (π₁ x) ^ 2 - 1))
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).comp
              ((euclidPiCLE _).toContinuousLinearMap.comp
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfVarMat m ρ φ t)))) x₀ := by
          refine ((h1.const_mul (-2 * Real.pi * hopfFreq ρ k)).sub
            ((h0.const_mul (2 * Real.pi)).mul hr2)).congr_fderiv ?_
          ext v
          simp only [comp_apply, proj_apply, sub_apply, smul_apply, add_apply, smul_eq_mul, hsq0]
          change -2 * Real.pi * hopfFreq ρ k * v.ofLp (finBlockEquiv m (k, 1)) -
              (2 * Real.pi * π₀ x₀ * (2 * π₀ x₀ * v.ofLp (finBlockEquiv m (k, 0)) +
                2 * π₁ x₀ * v.ofLp (finBlockEquiv m (k, 1))) + 0 * (2 * Real.pi * _)) =
            (hopfVarMat m ρ φ t *ᵥ v.ofLp) r
          simp only [Matrix.mulVec, dotProduct]
          rw [← Equiv.sum_comp (finBlockEquiv m), Fintype.sum_prod_type, Finset.sum_eq_single k]
          · simp only [hopfVarMat, Matrix.of_apply, Equiv.symm_apply_apply,
              show ((finBlockEquiv m).symm r).1 = k from rfl, ↓reduceIte, Fin.sum_univ_two, hp0,
              hj01]
            dsimp [π₀, π₁, x₀, hopfTorusGamma]
            simp only [Equiv.symm_apply_apply]
            have hz : ethVec (hopfAngle ρ φ t k) 0 * erVec (hopfAngle ρ φ t k) 0 -
                erVec (hopfAngle ρ φ t k) 0 * ethVec (hopfAngle ρ φ t k) 0 = 0 := by ring
            rw [hz]; ring
          · intro a _ hak
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [hopfVarMat, show ((finBlockEquiv m).symm r).1 = k from rfl, Ne.symm hak]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hfn_eq : (fun x ↦ (hopfTorusVecField m ρ x).ofLp r) =
            fun x ↦ -2 * Real.pi * hopfFreq ρ k * π₁ x -
              2 * Real.pi * π₀ x * ((π₀ x) ^ 2 + (π₁ x) ^ 2 - 1) := by
          ext x
          change (if ((finBlockEquiv m).symm r).2 = 0 then _ else _) = _
          rw [hp0]; simp [π₀, π₁, k]
        rw [hfn_eq]; exact h_even
      · have hp1 : ((finBlockEquiv m).symm r).2 = 1 := hp
        have h_odd : HasFDerivAt
            (fun x ↦ 2 * Real.pi * hopfFreq ρ k * π₀ x -
              2 * Real.pi * π₁ x * ((π₀ x) ^ 2 + (π₁ x) ^ 2 - 1))
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) r).comp
              ((euclidPiCLE _).toContinuousLinearMap.comp
                (Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfVarMat m ρ φ t)))) x₀ := by
          refine ((h0.const_mul (2 * Real.pi * hopfFreq ρ k)).sub
            ((h1.const_mul (2 * Real.pi)).mul hr2)).congr_fderiv ?_
          ext v
          simp only [comp_apply, proj_apply, sub_apply, smul_apply, add_apply, smul_eq_mul, hsq0]
          change 2 * Real.pi * hopfFreq ρ k * v.ofLp (finBlockEquiv m (k, 0)) -
              (2 * Real.pi * π₁ x₀ * (2 * π₀ x₀ * v.ofLp (finBlockEquiv m (k, 0)) +
                2 * π₁ x₀ * v.ofLp (finBlockEquiv m (k, 1))) + 0 * (2 * Real.pi * _)) =
            (hopfVarMat m ρ φ t *ᵥ v.ofLp) r
          simp only [Matrix.mulVec, dotProduct]
          rw [← Equiv.sum_comp (finBlockEquiv m), Fintype.sum_prod_type, Finset.sum_eq_single k]
          · simp only [hopfVarMat, Matrix.of_apply, Equiv.symm_apply_apply,
              show ((finBlockEquiv m).symm r).1 = k from rfl, ↓reduceIte, Fin.sum_univ_two, hp1,
              hj10]
            dsimp [π₀, π₁, x₀, hopfTorusGamma]
            simp only [Equiv.symm_apply_apply]
            have hz : ethVec (hopfAngle ρ φ t k) 1 * erVec (hopfAngle ρ φ t k) 1 -
                erVec (hopfAngle ρ φ t k) 1 * ethVec (hopfAngle ρ φ t k) 1 = 0 := by ring
            rw [hz]; ring
          · intro a _ hak
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            simp [hopfVarMat, show ((finBlockEquiv m).symm r).1 = k from rfl, Ne.symm hak]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hp0' : ((finBlockEquiv m).symm r).2 ≠ 0 := by rw [hp1]; decide
        have hfn_eq : (fun x ↦ (hopfTorusVecField m ρ x).ofLp r) =
            fun x ↦ 2 * Real.pi * hopfFreq ρ k * π₀ x -
              2 * Real.pi * π₁ x * ((π₀ x) ^ 2 + (π₁ x) ^ 2 - 1) := by
          ext x
          change (if ((finBlockEquiv m).symm r).2 = 0 then _ else _) = _
          simp only [hp0', ↓reduceIte]; rfl
        rw [hfn_eq]; exact h_odd
      · omega
  exact ((euclidPiCLE (2 * (m + 1))).symm.hasFDerivAt.comp x₀ hpi).congr_fderiv rfl

private noncomputable def hopfFundMat (m : ℕ) (ρ φ : Fin m → ℝ) (t : ℝ) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  Matrix.of fun r s ↦
    let k := ((finBlockEquiv m).symm r).1
    if k = ((finBlockEquiv m).symm s).1 then
      Real.exp (-4 * Real.pi * t) * erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 *
          erVec (hopfAngle ρ φ 0 k) ((finBlockEquiv m).symm s).2 +
        ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 *
          ethVec (hopfAngle ρ φ 0 k) ((finBlockEquiv m).symm s).2
    else 0

private noncomputable def hopfFundMatInv (m : ℕ) (ρ φ : Fin m → ℝ) (t : ℝ) :
    Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ :=
  Matrix.of fun r s ↦
    let k := ((finBlockEquiv m).symm r).1
    if k = ((finBlockEquiv m).symm s).1 then
      Real.exp (4 * Real.pi * t) * erVec (hopfAngle ρ φ 0 k) ((finBlockEquiv m).symm r).2 *
          erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2 +
        ethVec (hopfAngle ρ φ 0 k) ((finBlockEquiv m).symm r).2 *
          ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2
    else 0

private theorem fundMat_hopf_eq (m : ℕ) (ρ φ : Fin m → ℝ) (t : ℝ) :
    (hopfQuasiperiodicTorus m ρ).fundMat φ t = hopfFundMat m ρ φ t := by
  have h0 : hopfFundMat m ρ φ 0 = 1 := by
    ext r s; simp only [hopfFundMat, Matrix.of_apply, Matrix.one_apply, mul_zero, Real.exp_zero,
      one_mul]
    by_cases hks : ((finBlockEquiv m).symm r).1 = ((finBlockEquiv m).symm s).1
    · simp only [hks, ↓reduceIte, erVec_outer_add_ethVec_outer]
      have hrs : (r = s) ↔ ((finBlockEquiv m).symm r).2 = ((finBlockEquiv m).symm s).2 :=
        ⟨fun h ↦ by rw [h], fun hq ↦ (finBlockEquiv m).symm.injective (Prod.ext hks hq)⟩
      by_cases hpq : ((finBlockEquiv m).symm r).2 = ((finBlockEquiv m).symm s).2
      · simp [hrs.mpr hpq]
      · simp [mt hrs.mp hpq, hpq]
    · have hne : r ≠ s := fun h ↦ hks (by rw [h])
      simp [hks, hne]
  have hode : ∀ u, HasDerivAt (hopfFundMat m ρ φ)
      ((hopfQuasiperiodicTorus m ρ).varCoeff φ u * hopfFundMat m ρ φ u) u := fun u ↦ by
    rw [varCoeff_hopf_eq]
    have hpi : HasDerivAt (fun s r q ↦ hopfFundMat m ρ φ s r q)
        (fun r q ↦ (hopfVarMat m ρ φ u * hopfFundMat m ρ φ u) r q) u :=
      _root_.hasDerivAt_pi.mpr fun r ↦ _root_.hasDerivAt_pi.mpr fun s ↦ by
        set k := ((finBlockEquiv m).symm r).1
        set p := ((finBlockEquiv m).symm r).2
        set q := ((finBlockEquiv m).symm s).2
        by_cases hks : k = ((finBlockEquiv m).symm s).1
        · have hexp : HasDerivAt (fun τ ↦ Real.exp (-4 * Real.pi * τ))
              (-4 * Real.pi * Real.exp (-4 * Real.pi * u)) u := by
            have ha : HasDerivAt (fun τ : ℝ ↦ -4 * Real.pi * τ) (-4 * Real.pi) u := by
              simpa using (hasDerivAt_id u).const_mul (-4 * Real.pi)
            exact (Real.hasDerivAt_exp _ |>.comp u ha).congr_deriv (by simp; ring)
          have her : HasDerivAt (fun τ ↦ erVec (hopfAngle ρ φ τ k) p)
              (2 * Real.pi * hopfFreq ρ k * ethVec (hopfAngle ρ φ u k) p) u := by
            simpa only [← hopfAngle_eq_zero_add] using
              hasDerivAt_erVec (hopfAngle ρ φ 0 k) (hopfFreq ρ k) u p
          have heth : HasDerivAt (fun τ ↦ ethVec (hopfAngle ρ φ τ k) p)
              (-2 * Real.pi * hopfFreq ρ k * erVec (hopfAngle ρ φ u k) p) u := by
            simpa only [← hopfAngle_eq_zero_add] using
              hasDerivAt_ethVec (hopfAngle ρ φ 0 k) (hopfFreq ρ k) u p
          have hmul_entry : (hopfVarMat m ρ φ u * hopfFundMat m ρ φ u) r s =
              ((-4 * Real.pi * Real.exp (-4 * Real.pi * u)) * erVec (hopfAngle ρ φ u k) p +
                Real.exp (-4 * Real.pi * u) *
                  (2 * Real.pi * hopfFreq ρ k * ethVec (hopfAngle ρ φ u k) p)) *
                erVec (hopfAngle ρ φ 0 k) q +
              (-2 * Real.pi * hopfFreq ρ k * erVec (hopfAngle ρ φ u k) p) *
                ethVec (hopfAngle ρ φ 0 k) q := by
            rw [Matrix.mul_apply, ← Equiv.sum_comp (finBlockEquiv m), Fintype.sum_prod_type]
            simp only [hopfVarMat, hopfFundMat, Matrix.of_apply, Equiv.symm_apply_apply]
            rw [Finset.sum_eq_single k]
            · simp only [show ((finBlockEquiv m).symm r).1 = k from rfl, ← hks, ↓reduceIte]
              have hr_self := erVec_dot_self (hopfAngle ρ φ u k)
              have ht_self := ethVec_dot_self (hopfAngle ρ φ u k)
              have hrt := erVec_dot_ethVec (hopfAngle ρ φ u k)
              rw [Fin.sum_univ_two] at hr_self ht_self hrt ⊢
              linear_combination
                (2 * Real.pi * hopfFreq ρ k * Real.exp (-4 * Real.pi * u) *
                  ethVec (hopfAngle ρ φ u k) p * erVec (hopfAngle ρ φ 0 k) q -
                  4 * Real.pi * Real.exp (-4 * Real.pi * u) *
                  erVec (hopfAngle ρ φ u k) p * erVec (hopfAngle ρ φ 0 k) q) * hr_self +
                (-2 * Real.pi * hopfFreq ρ k * erVec (hopfAngle ρ φ u k) p *
                  ethVec (hopfAngle ρ φ 0 k) q) * ht_self +
                ((2 * Real.pi * hopfFreq ρ k * ethVec (hopfAngle ρ φ u k) p -
                  4 * Real.pi * erVec (hopfAngle ρ φ u k) p) * ethVec (hopfAngle ρ φ 0 k) q -
                  2 * Real.pi * hopfFreq ρ k * Real.exp (-4 * Real.pi * u) *
                  erVec (hopfAngle ρ φ u k) p * erVec (hopfAngle ρ φ 0 k) q) * hrt
            · intro a _ hak
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              have hka' : ((finBlockEquiv m).symm r).1 ≠ a := Ne.symm hak
              simp [hka']
            · intro h; exact absurd (Finset.mem_univ _) h
          have hfun_eq : (fun τ ↦ hopfFundMat m ρ φ τ r s) =
              fun τ ↦ (Real.exp (-4 * Real.pi * τ) * erVec (hopfAngle ρ φ τ k) p) *
                erVec (hopfAngle ρ φ 0 k) q +
                ethVec (hopfAngle ρ φ τ k) p * ethVec (hopfAngle ρ φ 0 k) q := by
            ext τ; dsimp only [hopfFundMat, Matrix.of_apply]
            have hk_eq : k = ((finBlockEquiv m).symm s).1 := hks
            simp only [k, hk_eq, ↓reduceIte]
            ring
          rw [hfun_eq]
          exact (((hexp.mul her).mul_const _).add (heth.mul_const _)).congr_deriv hmul_entry.symm
        · have h0_mul : (hopfVarMat m ρ φ u * hopfFundMat m ρ φ u) r s = 0 := by
            rw [Matrix.mul_apply, ← Equiv.sum_comp (finBlockEquiv m), Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
            simp only [hopfVarMat, hopfFundMat, Matrix.of_apply, Equiv.symm_apply_apply]
            by_cases hka : k = a
            · have has : a ≠ ((finBlockEquiv m).symm s).1 := by rwa [← hka]
              simp [has]
            · have hra : ((finBlockEquiv m).symm r).1 ≠ a := hka
              simp [hra]
          have hfun_eq : (fun τ ↦ hopfFundMat m ρ φ τ r s) = fun _ ↦ (0 : ℝ) := by
            ext τ; dsimp [hopfFundMat]
            have hrs' : ((finBlockEquiv m).symm r).1 ≠ ((finBlockEquiv m).symm s).1 := hks
            simp [hrs']
          rw [hfun_eq, h0_mul]
          exact hasDerivAt_const u (0 : ℝ)
    exact ((matrixPiCLE' _ _).symm.hasFDerivAt.comp_hasDerivAt u hpi).congr_deriv rfl
  have hconst : ∀ u, HasDerivAt
      (fun τ ↦ (hopfQuasiperiodicTorus m ρ).fundMatInv φ τ * hopfFundMat m ρ φ τ) 0 u := fun u ↦
    (hasDerivAt_matrix_mul' ((hopfQuasiperiodicTorus m ρ).hasDerivAt_fundMatInv φ u)
      (hode u)).congr_deriv (by simp [Matrix.mul_assoc])
  have heq1 : (hopfQuasiperiodicTorus m ρ).fundMatInv φ t * hopfFundMat m ρ φ t = 1 := by
    have hc := is_const_of_deriv_eq_zero (fun u ↦ (hconst u).differentiableAt)
      (fun u ↦ (hconst u).deriv) t 0
    simpa [h0] using hc
  calc (hopfQuasiperiodicTorus m ρ).fundMat φ t
      = (hopfQuasiperiodicTorus m ρ).fundMat φ t *
          ((hopfQuasiperiodicTorus m ρ).fundMatInv φ t * hopfFundMat m ρ φ t) := by
        rw [heq1, Matrix.mul_one]
    _ = hopfFundMat m ρ φ t := by
        rw [← Matrix.mul_assoc, (hopfQuasiperiodicTorus m ρ).fundMat_mul_inv, Matrix.one_mul]

private theorem fundMatInv_hopf_eq (m : ℕ) (ρ φ : Fin m → ℝ) (t : ℝ) :
    (hopfQuasiperiodicTorus m ρ).fundMatInv φ t = hopfFundMatInv m ρ φ t := by
  have hmul : hopfFundMat m ρ φ t * hopfFundMatInv m ρ φ t = 1 := by
    ext r s
    rw [Matrix.mul_apply, ← Equiv.sum_comp (finBlockEquiv m), Fintype.sum_prod_type]
    simp only [hopfFundMat, hopfFundMatInv, Matrix.of_apply, Equiv.symm_apply_apply,
      Matrix.one_apply]
    by_cases hks : ((finBlockEquiv m).symm r).1 = ((finBlockEquiv m).symm s).1
    · rw [Finset.sum_eq_single ((finBlockEquiv m).symm r).1]
      · simp only [↓reduceIte, hks]
        set k := ((finBlockEquiv m).symm s).1
        have hr0 := erVec_dot_self (hopfAngle ρ φ 0 k)
        have ht0 := ethVec_dot_self (hopfAngle ρ φ 0 k)
        have hrt0 := erVec_dot_ethVec (hopfAngle ρ φ 0 k)
        have hexp : Real.exp (-4 * Real.pi * t) * Real.exp (4 * Real.pi * t) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have hid := erVec_outer_add_ethVec_outer (hopfAngle ρ φ t k)
          ((finBlockEquiv m).symm r).2 ((finBlockEquiv m).symm s).2
        have hrs : (r = s) ↔ ((finBlockEquiv m).symm r).2 = ((finBlockEquiv m).symm s).2 :=
          ⟨fun h ↦ by rw [h], fun hq ↦ (finBlockEquiv m).symm.injective (Prod.ext hks hq)⟩
        rw [Fin.sum_univ_two] at hr0 ht0 hrt0 ⊢
        have hval : (Real.exp (-4 * Real.pi * t) *
              erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 * erVec (hopfAngle ρ φ 0 k) 0 +
            ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 *
              ethVec (hopfAngle ρ φ 0 k) 0) *
            (Real.exp (4 * Real.pi * t) * erVec (hopfAngle ρ φ 0 k) 0 *
              erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2 +
            ethVec (hopfAngle ρ φ 0 k) 0 *
              ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2) +
          (Real.exp (-4 * Real.pi * t) *
              erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 * erVec (hopfAngle ρ φ 0 k) 1 +
            ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 *
              ethVec (hopfAngle ρ φ 0 k) 1) *
            (Real.exp (4 * Real.pi * t) * erVec (hopfAngle ρ φ 0 k) 1 *
              erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2 +
            ethVec (hopfAngle ρ φ 0 k) 1 *
              ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2) =
          erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 *
            erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2 +
          ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 *
            ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2 := by
          linear_combination
            (erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 *
              erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2) *
              ((erVec (hopfAngle ρ φ 0 k) 0 ^ 2 + erVec (hopfAngle ρ φ 0 k) 1 ^ 2) * hexp + hr0) +
            (ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 *
              ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2) * ht0 +
            (Real.exp (-4 * Real.pi * t) * erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 *
              ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2 +
              Real.exp (4 * Real.pi * t) * ethVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm r).2 *
              erVec (hopfAngle ρ φ t k) ((finBlockEquiv m).symm s).2) * hrt0
        rw [hval, hid]
        by_cases hpq : ((finBlockEquiv m).symm r).2 = ((finBlockEquiv m).symm s).2
        · simp [hrs.mpr hpq]
        · simp [mt hrs.mp hpq, hpq]
      · intro a _ har
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Ne.symm har]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hne : r ≠ s := fun h ↦ hks (by rw [h])
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hra : ((finBlockEquiv m).symm r).1 = a
      · simp [← hra, hks]
      · simp [hra]
  calc (hopfQuasiperiodicTorus m ρ).fundMatInv φ t
      = (hopfQuasiperiodicTorus m ρ).fundMatInv φ t *
          ((hopfQuasiperiodicTorus m ρ).fundMat φ t * hopfFundMatInv m ρ φ t) := by
        rw [fundMat_hopf_eq, hmul, Matrix.mul_one]
    _ = hopfFundMatInv m ρ φ t := by
        rw [← Matrix.mul_assoc, (hopfQuasiperiodicTorus m ρ).inv_mul_fundMat, Matrix.one_mul]

private theorem hopfFundMat_natCast_eq (m : ℕ) (ρ φ : Fin m → ℝ) (j : ℕ) :
    hopfFundMat m ρ φ j =
      Real.exp (-4 * Real.pi * j) • hopfRadMat m ρ (φ + (j : ℝ) • ρ) φ +
        hopfTanMat m ρ (φ + (j : ℝ) • ρ) φ := by
  ext r s
  simp only [hopfFundMat, hopfRadMat, hopfTanMat, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  by_cases hks : ((finBlockEquiv m).symm r).1 = ((finBlockEquiv m).symm s).1
  · simp only [hks, ↓reduceIte]
    have h_er : erVec (hopfAngle ρ φ j ((finBlockEquiv m).symm s).1) =
        erVec (hopfAngle ρ (φ + (j : ℝ) • ρ) 0 ((finBlockEquiv m).symm s).1) := by
      refine Fin.cases ?_ ?_ ((finBlockEquiv m).symm s).1
      · simpa [hopfAngle] using erVec_add_int 0 (j : ℤ)
      · intro i; congr 1; simp [hopfAngle]; ring
    have h_eth : ethVec (hopfAngle ρ φ j ((finBlockEquiv m).symm s).1) =
        ethVec (hopfAngle ρ (φ + (j : ℝ) • ρ) 0 ((finBlockEquiv m).symm s).1) := by
      refine Fin.cases ?_ ?_ ((finBlockEquiv m).symm s).1
      · simpa [hopfAngle] using ethVec_add_int 0 (j : ℤ)
      · intro i; congr 1; simp [hopfAngle]; ring
    rw [h_er, h_eth]; ring
  · simp [hks]

private theorem hopfRadMat_eq_one_sub_nablaMat_mul (m : ℕ) (ρ φ : Fin m → ℝ) :
    1 - (hopfQuasiperiodicTorus m ρ).nablaMat φ 0 *
        (Matrix.of fun r (idx : Fin (m + 1)) ↦
          (Fin.cases (motive := fun _ ↦ EuclideanSpace ℝ (Fin (2 * (m + 1))))
            (hopfWTime m φ) (fun i ↦ hopfWPhase m ρ i φ) idx).ofLp r)ᵀ =
      hopfRadMat m ρ φ φ := by
  rw [hopf_nabla_mul_omega_transpose]
  ext r s
  simp only [Matrix.sub_apply, Matrix.one_apply, hopfTanMat, hopfRadMat, Matrix.of_apply]
  by_cases hks : ((finBlockEquiv m).symm r).1 = ((finBlockEquiv m).symm s).1
  · simp only [hks, ↓reduceIte]
    have hrs : (r = s) ↔ ((finBlockEquiv m).symm r).2 = ((finBlockEquiv m).symm s).2 :=
      ⟨fun h ↦ by rw [h], fun hq ↦ (finBlockEquiv m).symm.injective (Prod.ext hks hq)⟩
    have hid := erVec_outer_add_ethVec_outer (hopfAngle ρ φ 0 ((finBlockEquiv m).symm s).1)
      ((finBlockEquiv m).symm r).2 ((finBlockEquiv m).symm s).2
    by_cases hpq : ((finBlockEquiv m).symm r).2 = ((finBlockEquiv m).symm s).2
    · simp only [hpq, ↓reduceIte] at hid; simp only [hrs.mpr hpq, ↓reduceIte]; linarith
    · simp only [hpq, ↓reduceIte] at hid; simp only [mt hrs.mp hpq, ↓reduceIte]; linarith
  · have hne : r ≠ s := fun h ↦ hks (by rw [h])
    simp [hks, hne]

private theorem hopfFundMat_one_eq (m : ℕ) (ρ φ : Fin m → ℝ) :
    (hopfQuasiperiodicTorus m ρ).fundMat φ 1 =
      Real.exp (-4 * Real.pi) • hopfRadMat m ρ (φ + ρ) φ + hopfTanMat m ρ (φ + ρ) φ := by
  rw [fundMat_hopf_eq]
  simpa using hopfFundMat_natCast_eq m ρ φ 1

private theorem hopfRadMat_isZPeriodic_fst (m : ℕ) (ρ : Fin m → ℝ) (φ₂ : Fin m → ℝ)
    (k : Fin m → ℤ) (φ₁ : Fin m → ℝ) :
    hopfRadMat m ρ (φ₁ + fun i ↦ (k i : ℝ)) φ₂ = hopfRadMat m ρ φ₁ φ₂ := by
  ext r s; simp only [hopfRadMat, Matrix.of_apply]
  split_ifs with hks
  · congr 1
    by_cases hk0 : ((finBlockEquiv m).symm r).1 = 0
    · rw [hk0]; rfl
    · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hk0
      rw [← hi]
      have h : hopfAngle ρ (φ₁ + fun j ↦ (k j : ℝ)) 0 i.succ =
          hopfAngle ρ φ₁ 0 i.succ + (k i : ℝ) := by simp [hopfAngle]
      exact (congrArg (fun x ↦ erVec x ((finBlockEquiv m).symm r).2) h).trans
        (congrFun (erVec_add_int (hopfAngle ρ φ₁ 0 i.succ) (k i)) ((finBlockEquiv m).symm r).2)
  · rfl

private theorem hopfRadMat_isZPeriodic_snd (m : ℕ) (ρ : Fin m → ℝ) (φ₁ : Fin m → ℝ)
    (k : Fin m → ℤ) (φ₂ : Fin m → ℝ) :
    hopfRadMat m ρ φ₁ (φ₂ + fun i ↦ (k i : ℝ)) = hopfRadMat m ρ φ₁ φ₂ := by
  ext r s; simp only [hopfRadMat, Matrix.of_apply]
  split_ifs with hks
  · congr 1
    by_cases hk0 : ((finBlockEquiv m).symm s).1 = 0
    · rw [hk0]; rfl
    · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hk0
      rw [← hi]
      have h : hopfAngle ρ (φ₂ + fun j ↦ (k j : ℝ)) 0 i.succ =
          hopfAngle ρ φ₂ 0 i.succ + (k i : ℝ) := by simp [hopfAngle]
      exact (congrArg (fun x ↦ erVec x ((finBlockEquiv m).symm s).2) h).trans
        (congrFun (erVec_add_int (hopfAngle ρ φ₂ 0 i.succ) (k i)) ((finBlockEquiv m).symm s).2)
  · rfl

private theorem continuous_matrix_iff' {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {M : X → Matrix (Fin a) (Fin b) ℝ} :
    Continuous M ↔ ∀ i j, Continuous (fun x ↦ M x i j) :=
  ⟨fun hM i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
      ((matrixPiCLE' a b).continuous.comp hM)),
    fun h ↦ (matrixPiCLE' a b).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_pi fun j ↦ h i j)⟩

private theorem continuous_erVec_hopfAngle {m : ℕ} (ρ : Fin m → ℝ)
    (k : Fin (m + 1)) (p : Fin 2) :
    Continuous (fun ψ : Fin m → ℝ ↦ erVec (hopfAngle ρ ψ 0 k) p) := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · simpa [hopfAngle] using continuous_const
  · simp only [hopfAngle, Fin.cases_succ, mul_zero, add_zero]
    by_cases hp0 : p = 0
    · rw [hp0]; simp only [erVec, Matrix.cons_val_zero]
      exact Real.continuous_cos.comp (continuous_const.mul (continuous_apply i))
    · have hp1 : p = 1 := Fin.eq_one_of_ne_zero _ hp0
      rw [hp1]; simp only [erVec, Matrix.cons_val_one]
      exact Real.continuous_sin.comp (continuous_const.mul (continuous_apply i))

private theorem continuous_hopfRadMat_pair (m : ℕ) (ρ : Fin m → ℝ)
    {g₁ g₂ : (Fin m → ℝ) → (Fin m → ℝ)} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    Continuous (fun φ ↦ hopfRadMat m ρ (g₁ φ) (g₂ φ)) := by
  rw [continuous_matrix_iff']
  intro r s
  by_cases hks : ((finBlockEquiv m).symm r).1 = ((finBlockEquiv m).symm s).1
  · simp only [hopfRadMat, Matrix.of_apply, hks, ↓reduceIte]
    have hc₁ := (continuous_erVec_hopfAngle ρ ((finBlockEquiv m).symm r).1
      ((finBlockEquiv m).symm r).2).comp hg₁
    have hc₂ := (continuous_erVec_hopfAngle ρ ((finBlockEquiv m).symm s).1
      ((finBlockEquiv m).symm s).2).comp hg₂
    rw [hks] at hc₁
    exact hc₁.mul hc₂
  · simp only [hopfRadMat, Matrix.of_apply, hks, ↓reduceIte]
    exact continuous_const

private theorem hopfTanMat_mul_hopfRadMat (m : ℕ) (ρ φ₁ φ₂ φ₃ : Fin m → ℝ) :
    hopfTanMat m ρ φ₁ φ₂ * hopfRadMat m ρ φ₂ φ₃ = 0 := by
  ext r s
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finBlockEquiv m), Fintype.sum_prod_type]
  simp only [hopfTanMat, hopfRadMat, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : ((finBlockEquiv m).symm r).1 = k
  · by_cases h2 : k = ((finBlockEquiv m).symm s).1
    · simp only [h1, ↓reduceIte, h2]
      have hperp := erVec_dot_ethVec (hopfAngle ρ φ₂ 0 ((finBlockEquiv m).symm s).1)
      rw [Fin.sum_univ_two] at hperp ⊢
      linear_combination (ethVec (hopfAngle ρ φ₁ 0 ((finBlockEquiv m).symm s).1)
          ((finBlockEquiv m).symm r).2 *
        erVec (hopfAngle ρ φ₃ 0 ((finBlockEquiv m).symm s).1)
          ((finBlockEquiv m).symm s).2) * hperp
    · exact Finset.sum_eq_zero fun b _ ↦ by
        simp only [h1, h2, ↓reduceIte, mul_zero]
  · exact Finset.sum_eq_zero fun b _ ↦ by simp only [h1, ↓reduceIte, zero_mul]

private theorem hopfRadMat_mul_hopfTanMat (m : ℕ) (ρ φ₁ φ₂ φ₃ : Fin m → ℝ) :
    hopfRadMat m ρ φ₁ φ₂ * hopfTanMat m ρ φ₂ φ₃ = 0 := by
  ext r s
  rw [Matrix.mul_apply, ← Equiv.sum_comp (finBlockEquiv m), Fintype.sum_prod_type]
  simp only [hopfRadMat, hopfTanMat, Matrix.of_apply, Equiv.symm_apply_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases h1 : ((finBlockEquiv m).symm r).1 = k
  · by_cases h2 : k = ((finBlockEquiv m).symm s).1
    · simp only [h1, ↓reduceIte, h2]
      have hperp := erVec_dot_ethVec (hopfAngle ρ φ₂ 0 ((finBlockEquiv m).symm s).1)
      rw [Fin.sum_univ_two] at hperp ⊢
      linear_combination (erVec (hopfAngle ρ φ₁ 0 ((finBlockEquiv m).symm s).1)
          ((finBlockEquiv m).symm r).2 *
        ethVec (hopfAngle ρ φ₃ 0 ((finBlockEquiv m).symm s).1)
          ((finBlockEquiv m).symm s).2) * hperp
    · exact Finset.sum_eq_zero fun b _ ↦ by
        simp only [h1, h2, ↓reduceIte, mul_zero]
  · exact Finset.sum_eq_zero fun b _ ↦ by simp only [h1, ↓reduceIte, zero_mul]

private theorem hopfRadMat_add_hopfTanMat_self (m : ℕ) (ρ φ : Fin m → ℝ) :
    hopfRadMat m ρ φ φ + hopfTanMat m ρ φ φ = 1 := by
  ext r s
  simp only [hopfRadMat, hopfTanMat, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases hks : ((finBlockEquiv m).symm r).1 = ((finBlockEquiv m).symm s).1
  · simp only [hks, ↓reduceIte, erVec_outer_add_ethVec_outer]
    have hrs : (r = s) ↔ ((finBlockEquiv m).symm r).2 = ((finBlockEquiv m).symm s).2 :=
      ⟨fun h ↦ by rw [h], fun hq ↦ (finBlockEquiv m).symm.injective (Prod.ext hks hq)⟩
    by_cases hpq : ((finBlockEquiv m).symm r).2 = ((finBlockEquiv m).symm s).2
    · simp [hrs.mpr hpq]
    · simp [mt hrs.mp hpq, hpq]
  · have hne : r ≠ s := fun h ↦ hks (by rw [h])
    simp [hks, hne]

private theorem hopfRadMat_proj_qper (m : ℕ) (ρ φ : Fin m → ℝ) :
    (hopfQuasiperiodicTorus m ρ).fundMat φ 1 * hopfRadMat m ρ φ φ *
        (hopfQuasiperiodicTorus m ρ).fundMatInv φ 1 =
      hopfRadMat m ρ (φ + ρ) (φ + ρ) := by
  have hL : (hopfQuasiperiodicTorus m ρ).fundMat φ 1 * hopfRadMat m ρ φ φ =
      Real.exp (-4 * Real.pi) • hopfRadMat m ρ (φ + ρ) φ := by
    rw [hopfFundMat_one_eq, Matrix.add_mul, Matrix.smul_mul, hopfRadMat_mul,
      hopfTanMat_mul_hopfRadMat, add_zero]
  have hR : Real.exp (-4 * Real.pi) • hopfRadMat m ρ (φ + ρ) φ *
      (hopfQuasiperiodicTorus m ρ).fundMatInv φ 1 = hopfRadMat m ρ (φ + ρ) (φ + ρ) := by
    have hinv_eq : (hopfQuasiperiodicTorus m ρ).fundMatInv φ 1 =
        Real.exp (4 * Real.pi) • hopfRadMat m ρ φ (φ + ρ) + hopfTanMat m ρ φ (φ + ρ) := by
      rw [fundMatInv_hopf_eq]
      ext r s
      simp only [hopfFundMatInv, hopfRadMat, hopfTanMat, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      by_cases hks : ((finBlockEquiv m).symm r).1 = ((finBlockEquiv m).symm s).1
      · simp only [hks, ↓reduceIte]
        have h_er : erVec (hopfAngle ρ φ 1 ((finBlockEquiv m).symm s).1) =
            erVec (hopfAngle ρ (φ + ρ) 0 ((finBlockEquiv m).symm s).1) := by
          rcases Fin.eq_zero_or_eq_succ ((finBlockEquiv m).symm s).1 with h0 | ⟨i, hi⟩
          · rw [h0]
            simpa [hopfAngle] using erVec_add_int 0 1
          · rw [hi]; congr 1; simp [hopfAngle]
        have h_eth : ethVec (hopfAngle ρ φ 1 ((finBlockEquiv m).symm s).1) =
            ethVec (hopfAngle ρ (φ + ρ) 0 ((finBlockEquiv m).symm s).1) := by
          rcases Fin.eq_zero_or_eq_succ ((finBlockEquiv m).symm s).1 with h0 | ⟨i, hi⟩
          · rw [h0]
            simpa [hopfAngle] using ethVec_add_int 0 1
          · rw [hi]; congr 1; simp [hopfAngle]
        rw [h_er, h_eth, mul_one]; ring
      · simp [hks]
    rw [hinv_eq, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hopfRadMat_mul, smul_smul,
      ← Real.exp_add, show -4 * Real.pi + 4 * Real.pi = 0 by ring, Real.exp_zero, one_smul,
      Matrix.smul_mul, hopfRadMat_mul_hopfTanMat, smul_zero, add_zero]
  rw [hL, hR]

private theorem hopfGammaZeroOp_on_rad (m : ℕ) (ρ : Fin m → ℝ)
    (v : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * (m + 1))))
    (hv_fix : ∀ φ, Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ φ) (v φ) = v φ)
    (φ : Fin m → ℝ) :
    (hopfQuasiperiodicTorus m ρ).gammaZeroOp v φ =
      Real.exp (-4 * Real.pi) •
        Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ (φ - ρ)) (v (φ - ρ)) - v φ := by
  have hρ_eq : (hopfQuasiperiodicTorus m ρ).ρ = ρ := rfl
  rw [(hopfQuasiperiodicTorus m ρ).gammaZeroOp_def, hρ_eq, hopfFundMat_one_eq, map_add, map_smul,
    add_apply, FunLike.coe_smul, Pi.smul_apply, sub_add_cancel]
  have htan : Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfTanMat m ρ φ (φ - ρ)) (v (φ - ρ)) = 0 := by
    rw [← hv_fix (φ - ρ), ← mul_apply_eq_comp, ← map_mul, hopfTanMat_mul_hopfRadMat, map_zero]
    rfl
  rw [htan, add_zero]

private theorem norm_toEuclideanCLM_hopfRadMat_le (m : ℕ) (ρ φ₁ φ₂ : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * (m + 1)))) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ₁ φ₂) x‖ ≤ ‖x‖ := by
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ₁ φ₂) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (finBlockEquiv m), Fintype.sum_prod_type]
    conv_rhs => rw [← Equiv.sum_comp (finBlockEquiv m), Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_term (p : Fin 2) :
        (∑ s, hopfRadMat m ρ φ₁ φ₂ (finBlockEquiv m (k, p)) s * x.ofLp s) =
          erVec (hopfAngle ρ φ₁ 0 k) p *
            ∑ b : Fin 2, erVec (hopfAngle ρ φ₂ 0 k) b * x.ofLp (finBlockEquiv m (k, b)) := by
      rw [← Equiv.sum_comp (finBlockEquiv m), Fintype.sum_prod_type, Finset.sum_eq_single k]
      · simp only [hopfRadMat, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ by ring
      · intro a _ hak
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hka : k ≠ a := Ne.symm hak
        simp only [hopfRadMat, Matrix.of_apply, Equiv.symm_apply_apply, hka, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hk_term]
    set S := ∑ b : Fin 2, erVec (hopfAngle ρ φ₂ 0 k) b * x.ofLp (finBlockEquiv m (k, b))
    have hsum_er := erVec_dot_self (hopfAngle ρ φ₁ 0 k)
    rw [Fin.sum_univ_two] at hsum_er ⊢
    have hL : (erVec (hopfAngle ρ φ₁ 0 k) 0 * S) ^ 2 +
        (erVec (hopfAngle ρ φ₁ 0 k) 1 * S) ^ 2 = S ^ 2 := by
      linear_combination S ^ 2 * hsum_er
    rw [hL]
    have hcs : S ^ 2 ≤
        (erVec (hopfAngle ρ φ₂ 0 k) 0 ^ 2 + erVec (hopfAngle ρ φ₂ 0 k) 1 ^ 2) *
          (x.ofLp (finBlockEquiv m (k, 0)) ^ 2 + x.ofLp (finBlockEquiv m (k, 1)) ^ 2) := by
      simp only [S, Fin.sum_univ_two]
      nlinarith [sq_nonneg (erVec (hopfAngle ρ φ₂ 0 k) 0 * x.ofLp (finBlockEquiv m (k, 1)) -
        erVec (hopfAngle ρ φ₂ 0 k) 1 * x.ofLp (finBlockEquiv m (k, 0)))]
    have hsum_er₂ := erVec_dot_self (hopfAngle ρ φ₂ 0 k)
    rw [Fin.sum_univ_two] at hsum_er₂
    have hsum1 : erVec (hopfAngle ρ φ₂ 0 k) 0 ^ 2 + erVec (hopfAngle ρ φ₂ 0 k) 1 ^ 2 = 1 := by
      linear_combination hsum_er₂
    rw [hsum1, one_mul] at hcs
    rw [Fin.sum_univ_two]
    exact hcs
  exact le_of_sq_le_sq h1 (norm_nonneg _)

private theorem norm_bounded_of_continuous_isZPeriodic {m n : ℕ}
    {v : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)} (hv_cont : Continuous v)
    (hv_per : IsZPeriodic v) : ∃ B ≥ 0, ∀ φ, ‖v φ‖ ≤ B := by
  let K : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_univ_pi fun _ : Fin m ↦ isCompact_Icc
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hv_cont.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun φ ↦ ?_⟩
  let k : Fin m → ℤ := fun i ↦ ⌊φ i⌋
  let ψ : Fin m → ℝ := φ - fun i ↦ (k i : ℝ)
  have hψ_mem : ψ ∈ K := fun i _ ↦
    ⟨Int.fract_nonneg (φ i), (Int.fract_lt_one (φ i)).le⟩
  have hv_eq : v φ = v ψ := (hv_per.sub_int k φ).symm
  rw [hv_eq]
  exact (hB₀ ψ hψ_mem).trans (le_max_left _ _)

private theorem hopf_term_norm_le (m : ℕ) (ρ : Fin m → ℝ)
    {v : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * (m + 1)))}
    {B : ℝ} (hB : ∀ φ, ‖v φ‖ ≤ B) (k : ℕ) (φ : Fin m → ℝ) :
    ‖(-(Real.exp (-4 * Real.pi * k))) • Matrix.toEuclideanCLM (𝕜 := ℝ)
        (hopfRadMat m ρ φ (φ - (k : ℝ) • ρ)) (v (φ - (k : ℝ) • ρ))‖ ≤
      B * (Real.exp (-4 * Real.pi)) ^ k := by
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Real.exp_pos _).le,
    show Real.exp (-4 * Real.pi * (k : ℝ)) = (Real.exp (-4 * Real.pi)) ^ k by
      rw [← Real.exp_nat_mul]; congr 1; ring]
  have hr : 0 ≤ (Real.exp (-4 * Real.pi)) ^ k := pow_nonneg (Real.exp_pos _).le _
  calc (Real.exp (-4 * Real.pi)) ^ k * ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
          (hopfRadMat m ρ φ (φ - (k : ℝ) • ρ)) (v (φ - (k : ℝ) • ρ))‖
      ≤ (Real.exp (-4 * Real.pi)) ^ k * ‖v (φ - (k : ℝ) • ρ)‖ :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_hopfRadMat_le m ρ _ _ _) hr
    _ ≤ (Real.exp (-4 * Real.pi)) ^ k * B := mul_le_mul_of_nonneg_left (hB _) hr
    _ = B * (Real.exp (-4 * Real.pi)) ^ k := mul_comm _ _

private theorem hopf_transversal_inv_series (m : ℕ) (ρ : Fin m → ℝ)
    {v : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * (m + 1)))}
    (hv_cont : Continuous v) (hv_per : IsZPeriodic v)
    (hv_fix : ∀ φ, Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ φ) (v φ) = v φ) :
    ∃ u : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * (m + 1))),
      Continuous u ∧ IsZPeriodic u ∧
        (∀ φ, Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ φ) (u φ) = u φ) ∧
        (∀ φ, (hopfQuasiperiodicTorus m ρ).gammaZeroOp u φ = v φ) := by
  obtain ⟨B, _, hB⟩ := norm_bounded_of_continuous_isZPeriodic hv_cont hv_per
  let r : ℝ := Real.exp (-4 * Real.pi)
  let toCLM : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin (2 * (m + 1))) →L[ℝ] EuclideanSpace ℝ (Fin (2 * (m + 1)))) :=
    (Matrix.toEuclideanCLM (n := Fin (2 * (m + 1)))
      (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv
  let term : ℕ → (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * (m + 1))) := fun k φ ↦
    (-(Real.exp (-4 * Real.pi * k))) •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ (φ - (k : ℝ) • ρ)) (v (φ - (k : ℝ) • ρ))
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hterm_bd : ∀ k φ, ‖term k φ‖ ≤ B * r ^ k := fun k φ ↦ hopf_term_norm_le m ρ hB k φ
  have hterm_cont : ∀ k, Continuous (term k) := fun k ↦ by
    have hR : Continuous (fun φ ↦ toCLM (hopfRadMat m ρ φ (φ - (k : ℝ) • ρ))) :=
      toCLM.continuous.comp
        (continuous_hopfRadMat_pair m ρ continuous_id (continuous_id.sub continuous_const))
    have hV : Continuous (fun φ ↦ toCLM (hopfRadMat m ρ φ (φ - (k : ℝ) • ρ))
        (v (φ - (k : ℝ) • ρ))) :=
      hR.clm_apply (hv_cont.comp (continuous_id.sub continuous_const))
    exact Continuous.smul (continuous_const (y := -(Real.exp (-4 * Real.pi * k)))) hV
  have hsumm_geom : Summable (fun k : ℕ ↦ B * r ^ k) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left B
  let u : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * (m + 1))) := fun φ ↦ ∑' k : ℕ, term k φ
  have hu_cont : Continuous u := continuous_tsum hterm_cont hsumm_geom hterm_bd
  have hu_per : IsZPeriodic u := fun z φ ↦ by
    dsimp [u]; refine tsum_congr fun k ↦ ?_
    dsimp [term]
    have hsh : φ + (fun i ↦ (z i : ℝ)) - (k : ℝ) • ρ =
        (φ - (k : ℝ) • ρ) + fun i ↦ (z i : ℝ) := by ext i; simp; ring
    rw [hopfRadMat_isZPeriodic_fst, hsh, hopfRadMat_isZPeriodic_snd, hv_per z (φ - (k : ℝ) • ρ)]
  have hu_fix : ∀ φ, Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ φ) (u φ) = u φ :=
    fun φ ↦ by
      let Q := Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ φ)
      have hsumm : Summable (fun k ↦ term k φ) :=
        Summable.of_norm_bounded hsumm_geom (fun k ↦ hterm_bd k φ)
      rw [show Q (u φ) = ∑' k, Q (term k φ) from Q.map_tsum hsumm]
      refine tsum_congr fun k ↦ ?_
      dsimp [Q, term]; rw [map_smul, ← mul_apply_eq_comp, ← map_mul, hopfRadMat_mul]
  have hsum_term : ∀ φ, Summable (fun k ↦ term k φ) := fun φ ↦
    Summable.of_norm_bounded hsumm_geom (fun k ↦ hterm_bd k φ)
  have hu_eq : ∀ φ, (hopfQuasiperiodicTorus m ρ).gammaZeroOp u φ = v φ := fun φ ↦ by
    rw [hopfGammaZeroOp_on_rad m ρ u hu_fix φ]
    let L := r • Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ (φ - ρ))
    have hL_apply : L (u (φ - ρ)) = ∑' k : ℕ, L (term k (φ - ρ)) :=
      L.map_tsum (hsum_term (φ - ρ))
    have hshift_term : ∀ k : ℕ, L (term k (φ - ρ)) = term (k + 1) φ := fun k ↦ by
      dsimp [L, term, r]
      have hsh : (φ - ρ) - (k : ℝ) • ρ = φ - ((k + 1 : ℕ) : ℝ) • ρ := by
        ext i; simp [add_smul]; ring
      rw [smul_apply, map_smul, ← mul_apply_eq_comp, ← map_mul, hsh, hopfRadMat_mul, smul_smul,
        mul_neg, ← Real.exp_add]
      congr 2; congr 1; push_cast; ring
    have ht0 : term 0 φ = -v φ := by
      dsimp [term]; simp [hv_fix φ]
    have hsplit : u φ = term 0 φ + ∑' k : ℕ, term (k + 1) φ := (hsum_term φ).tsum_eq_zero_add
    change L (u (φ - ρ)) - u φ = v φ
    rw [hL_apply]
    simp_rw [hshift_term]
    rw [hsplit, ht0, sub_add_eq_sub_sub, sub_neg_eq_add, add_sub_cancel_left]
  exact ⟨u, hu_cont, hu_per, hu_fix, hu_eq⟩

private theorem hopf_gammaZeroOp_injOn (m : ℕ) (ρ : Fin m → ℝ)
    {u₁ u₂ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (2 * (m + 1)))}
    (hu₁_cont : Continuous u₁) (hu₁_per : IsZPeriodic u₁)
    (hu₁_fix : ∀ φ, Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ φ) (u₁ φ) = u₁ φ)
    (hu₂_cont : Continuous u₂) (hu₂_per : IsZPeriodic u₂)
    (hu₂_fix : ∀ φ, Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ φ) (u₂ φ) = u₂ φ)
    (heq : (hopfQuasiperiodicTorus m ρ).gammaZeroOp u₁ =
      (hopfQuasiperiodicTorus m ρ).gammaZeroOp u₂) : u₁ = u₂ := by
  let d := u₁ - u₂
  have hd_cont : Continuous d := hu₁_cont.sub hu₂_cont
  have hd_per : IsZPeriodic d := fun z φ ↦ by simp [d, hu₁_per z φ, hu₂_per z φ]
  have hd_fix : ∀ φ, Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ φ) (d φ) = d φ :=
    fun φ ↦ by simp [d, map_sub, hu₁_fix φ, hu₂_fix φ]
  have hd_zero : ∀ φ, (hopfQuasiperiodicTorus m ρ).gammaZeroOp d φ = 0 := fun φ ↦ by
    rw [(hopfQuasiperiodicTorus m ρ).gammaZeroOp_def]
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) ((hopfQuasiperiodicTorus m ρ).fundMat (φ - ρ) 1)
          (u₁ (φ - ρ)) - u₁ φ =
        Matrix.toEuclideanCLM (𝕜 := ℝ) ((hopfQuasiperiodicTorus m ρ).fundMat (φ - ρ) 1)
          (u₂ (φ - ρ)) - u₂ φ := by
      have h1' := congrFun heq φ
      rwa [(hopfQuasiperiodicTorus m ρ).gammaZeroOp_def,
        (hopfQuasiperiodicTorus m ρ).gammaZeroOp_def] at h1'
    simp only [d, Pi.sub_apply, map_sub]
    have hρ' : (hopfQuasiperiodicTorus m ρ).ρ = ρ := rfl
    rw [hρ', sub_sub_sub_comm, h1, sub_self]
  obtain ⟨B, _, hB⟩ := norm_bounded_of_continuous_isZPeriodic hd_cont hd_per
  have hstep : ∀ φ, d φ = Real.exp (-4 * Real.pi) •
      Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ (φ - ρ)) (d (φ - ρ)) := fun φ ↦ by
    have h0 := hd_zero φ
    rw [hopfGammaZeroOp_on_rad m ρ d hd_fix φ, sub_eq_zero] at h0
    exact h0.symm
  have hbd_step : ∀ (k : ℕ) φ, ‖d φ‖ ≤ Real.exp (-4 * Real.pi) ^ k * B := fun k ↦ by
    induction k with
    | zero => intro φ; simpa using hB φ
    | succ k ih =>
      intro φ; rw [hstep φ, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (-4 * Real.pi) *
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hopfRadMat m ρ φ (φ - ρ)) (d (φ - ρ))‖
          ≤ Real.exp (-4 * Real.pi) * ‖d (φ - ρ)‖ :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanCLM_hopfRadMat_le m ρ _ _ _)
              (Real.exp_pos _).le
        _ ≤ Real.exp (-4 * Real.pi) * (Real.exp (-4 * Real.pi) ^ k * B) :=
            mul_le_mul_of_nonneg_left (ih (φ - ρ)) (Real.exp_pos _).le
        _ = Real.exp (-4 * Real.pi) ^ (k + 1) * B := by rw [pow_succ']; ring
  have hlim : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-4 * Real.pi) ^ k * B)
      Filter.atTop (𝓝 0) := by
    have hlt : Real.exp (-4 * Real.pi) < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt).mul_const B
  ext φ r
  have hd0 : ‖d φ‖ = 0 := le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun k ↦ hbd_step k φ))
    (norm_nonneg _)
  have hdφ : d φ = 0 := norm_eq_zero.mp hd0
  exact sub_eq_zero.mp (congrArg (fun v : EuclideanSpace ℝ (Fin (2 * (m + 1))) ↦ v.ofLp r) hdφ)

private theorem isNonResonantModZ_sqrt_two_singleton :
    UnitAddTorus.IsNonResonantModZ ![Real.sqrt 2] := by
  have heq : (![Real.sqrt 2] : Fin 1 → ℝ) = fun _ ↦ Real.sqrt 2 := by
    ext i; fin_cases i; rfl
  rw [heq]
  exact UnitAddTorus.isNonResonantModZ_of_linearIndependent_cons_one
    UnitAddTorus.linearIndependent_cons_one_sqrt_two_fin_one

private theorem rat_dot_sqrt_two_pair_ne_one (r : Fin 2 → ℚ) :
    ∑ i : Fin 2, (r i : ℝ) * ![Real.sqrt 2, Real.sqrt 2] i ≠ 1 := by
  intro heq
  rw [Fin.sum_univ_two] at heq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at heq
  have h1 : ((r 0 + r 1 : ℚ) : ℝ) * Real.sqrt 2 = 1 := by push_cast; linarith
  have hne : (r 0 + r 1 : ℚ) ≠ 0 := by
    intro hz
    rw [hz, Rat.cast_zero, zero_mul] at h1
    exact zero_ne_one h1
  have hsq : Real.sqrt 2 = ((r 0 + r 1)⁻¹ : ℚ) := by
    rw [Rat.cast_inv]
    exact eq_inv_of_mul_eq_one_right h1
  exact irrational_sqrt_two.ne_rat ((r 0 + r 1)⁻¹) hsq

private theorem torusIntegral_cos_two_pi_diff :
    torusIntegral (fun φ : Fin 2 → ℝ ↦ Real.cos (2 * Real.pi * (φ 0 - φ 1))) = 0 := by
  have hc : Continuous (fun φ : Fin 2 → ℝ ↦ Real.cos (2 * Real.pi * (φ 0 - φ 1))) := by
    fun_prop
  rw [torusIntegral_succ hc]
  have hinner : ∀ φ₀ : ℝ,
      torusIntegral (fun θ : Fin 1 → ℝ ↦ Real.cos (2 * Real.pi * (φ₀ - θ 0))) = 0 := by
    intro φ₀
    have hc1 : Continuous (fun θ : Fin 1 → ℝ ↦ Real.cos (2 * Real.pi * (φ₀ - θ 0))) := by
      fun_prop
    rw [torusIntegral_succ hc1]
    simp only [torusIntegral_zero, Fin.cons_zero]
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * (φ₀ - t)))
          (Real.cos (2 * Real.pi * (φ₀ - s))) s := fun s _ ↦ by
      have ha : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (φ₀ - t)) (-2 * Real.pi) s := by
        have hs : HasDerivAt (fun t : ℝ ↦ φ₀ - t) (-1) s :=
          ((hasDerivAt_const s φ₀).fun_sub (hasDerivAt_id s)).congr_deriv (by ring)
        exact (hs.const_mul (2 * Real.pi)).congr_deriv (by ring)
      refine ((ha.sin).const_mul (-(2 * Real.pi)⁻¹)).congr_deriv ?_
      field_simp [hpi]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).intervalIntegrable 0 1)]
    have hsh : 2 * Real.pi * (φ₀ - 1) = 2 * Real.pi * (φ₀ - 0) + (-1 : ℤ) * (2 * Real.pi) := by
      ring
    rw [hsh, Real.sin_add_int_mul_two_pi]
    ring
  simp [hinner]

private theorem contDiff_hopfWTime (m : ℕ) : ContDiff ℝ 1 (hopfWTime m) :=
  contDiff_const

private theorem contDiff_hopfWPhase (m : ℕ) (ρ : Fin m → ℝ) (i : Fin m) :
    ContDiff ℝ 1 (hopfWPhase m ρ i) := by
  have h1 : ContDiff ℝ 1 fun φ : Fin m → ℝ ↦ WithLp.toLp 2 fun r : Fin (2 * (m + 1)) ↦
      if ((finBlockEquiv m).symm r).1 = i.succ then
        (2 * Real.pi)⁻¹ * ethVec (φ i) ((finBlockEquiv m).symm r).2
      else 0 := by
    refine (euclidPiCLE (2 * (m + 1))).symm.contDiff.comp (contDiff_pi.mpr fun r ↦ ?_)
    by_cases hk : ((finBlockEquiv m).symm r).1 = i.succ
    · simp only [hk, ↓reduceIte]
      have hcoord : ContDiff ℝ 1 fun φ : Fin m → ℝ ↦ 2 * Real.pi * φ i :=
        contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i)
      by_cases hp0 : ((finBlockEquiv m).symm r).2 = 0
      · simp only [hp0, ethVec, Matrix.cons_val_zero]
        exact contDiff_const.mul (Real.contDiff_sin.comp hcoord).neg
      · have hp1 : ((finBlockEquiv m).symm r).2 = 1 := Fin.eq_one_of_ne_zero _ hp0
        simp only [hp1, ethVec, Matrix.cons_val_one]
        exact contDiff_const.mul (Real.contDiff_cos.comp hcoord)
    · simp only [hk, ↓reduceIte]; exact contDiff_const
  exact h1.sub (ContDiff.smul (contDiff_const (c := ρ i)) (contDiff_hopfWTime m))

private theorem isZPeriodic_hopfWTime (m : ℕ) : IsZPeriodic (hopfWTime m) := fun _ _ ↦ rfl

private theorem isZPeriodic_hopfWPhase (m : ℕ) (ρ : Fin m → ℝ) (i : Fin m) :
    IsZPeriodic (hopfWPhase m ρ i) := fun z φ ↦ by
  ext r; simp only [hopfWPhase, PiLp.sub_apply, hopfWTime, PiLp.smul_apply, smul_eq_mul]
  by_cases hk : ((finBlockEquiv m).symm r).1 = i.succ
  · simp only [hk, ↓reduceIte, Pi.add_apply, congrFun (ethVec_add_int (φ i) (z i))]
  · simp only [hk, ↓reduceIte]

private theorem hopf_projZero_eq (m : ℕ) (ρ φ : Fin m → ℝ) :
    torusProjZeroMat (hopfQuasiperiodicTorus m ρ) (hopfWTime m) (hopfWPhase m ρ) φ =
      hopfRadMat m ρ φ φ := by
  rw [torusProjZeroMat_def]
  exact hopfRadMat_eq_one_sub_nablaMat_mul m ρ φ

private theorem hopf_gammaZeroOp_bijOn (m : ℕ) (ρ : Fin m → ℝ) :
    Set.BijOn (hopfQuasiperiodicTorus m ρ).gammaZeroOp
      {v | Continuous v ∧ IsZPeriodic v ∧ ∀ φ,
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (torusProjZeroMat (hopfQuasiperiodicTorus m ρ) (hopfWTime m) (hopfWPhase m ρ) φ)
          (v φ) = v φ}
      {v | Continuous v ∧ IsZPeriodic v ∧ ∀ φ,
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (torusProjZeroMat (hopfQuasiperiodicTorus m ρ) (hopfWTime m) (hopfWPhase m ρ) φ)
          (v φ) = v φ} := by
  simp_rw [hopf_projZero_eq]
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨hv_cont, hv_per, hv_fix⟩
    refine ⟨?_, ?_, fun φ ↦ ?_⟩
    · rw [show (hopfQuasiperiodicTorus m ρ).gammaZeroOp v = fun φ ↦
          Real.exp (-4 * Real.pi) • Matrix.toEuclideanCLM (𝕜 := ℝ)
            (hopfRadMat m ρ φ (φ - ρ)) (v (φ - ρ)) - v φ from
        funext fun φ ↦ hopfGammaZeroOp_on_rad m ρ v hv_fix φ]
      let toCLM : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℝ →L[ℝ]
          (EuclideanSpace ℝ (Fin (2 * (m + 1))) →L[ℝ] EuclideanSpace ℝ (Fin (2 * (m + 1)))) :=
        (Matrix.toEuclideanCLM (n := Fin (2 * (m + 1)))
          (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv
      have hR : Continuous (fun φ ↦ toCLM (hopfRadMat m ρ φ (φ - ρ))) :=
        toCLM.continuous.comp
          (continuous_hopfRadMat_pair m ρ continuous_id (continuous_id.sub continuous_const))
      exact (Continuous.smul (continuous_const (y := Real.exp (-4 * Real.pi)))
        (hR.clm_apply (hv_cont.comp (continuous_id.sub continuous_const)))).sub hv_cont
    · intro z φ
      have hsh : φ + (fun i ↦ (z i : ℝ)) - ρ = (φ - ρ) + fun i ↦ (z i : ℝ) := by
        ext i; simp; ring
      rw [hopfGammaZeroOp_on_rad m ρ v hv_fix, hopfGammaZeroOp_on_rad m ρ v hv_fix,
        hopfRadMat_isZPeriodic_fst, hsh, hopfRadMat_isZPeriodic_snd,
        hv_per z (φ - ρ), hv_per z φ]
    · rw [hopfGammaZeroOp_on_rad m ρ v hv_fix φ, map_sub, map_smul, ← mul_apply_eq_comp,
        ← map_mul, hopfRadMat_mul, hv_fix φ]
  · rintro u₁ ⟨h1c, h1p, h1f⟩ u₂ ⟨h2c, h2p, h2f⟩ heq
    exact hopf_gammaZeroOp_injOn m ρ h1c h1p h1f h2c h2p h2f heq
  · rintro v ⟨hvc, hvp, hvf⟩
    obtain ⟨u, huc, hup, huf, hueq⟩ := hopf_transversal_inv_series m ρ hvc hvp hvf
    exact ⟨u, ⟨huc, hup, huf⟩, funext hueq⟩

end HopfToriHelpers

/-- Explicit normally hyperbolic `(m + 1)`-torus of `m + 1` decoupled planar Hopf oscillators with
frequency vector `(1, ρ_0, …, ρ_{m-1})` and radial Floquet multiplier `e^{-4π} < 1`. -/
noncomputable def hopfTorus (m : ℕ) (ρ : Fin m → ℝ) :
    NormallyHyperbolicTorus (2 * (m + 1)) m where
  toQuasiperiodicTorus := hopfQuasiperiodicTorus m ρ
  wTime := hopfWTime m
  wPhase := hopfWPhase m ρ
  hwTime_smooth := contDiff_hopfWTime m
  hwPhase_smooth := contDiff_hopfWPhase m ρ
  hwTime_per := isZPeriodic_hopfWTime m
  hwPhase_per := isZPeriodic_hopfWPhase m ρ
  projZero_idemp φ := by rw [hopf_projZero_eq, hopfRadMat_mul]
  proj_qper φ := by rw [hopf_projZero_eq, hopf_projZero_eq]; exact hopfRadMat_proj_qper m ρ φ
  gammaZeroOp_bijOn := hopf_gammaZeroOp_bijOn m ρ

/-- Explicit `2`-torus (`m = 1`, `ρ = ![√2]`) satisfying `UnitAddTorus.IsNonResonantModZ`. -/
noncomputable def hopfNonResonantTorus : NormallyHyperbolicTorus 4 1 :=
  hopfTorus 1 ![Real.sqrt 2]

/-- `hopfNonResonantTorus` satisfies `UnitAddTorus.IsNonResonantModZ`, jointly realizing Lemma 3.3
(`existsUnique_adjointTime_bvp`, `existsUnique_adjointPhase_bvp`) on a genuine invariant torus. -/
theorem hopfNonResonantTorus_isNonResonantModZ :
    UnitAddTorus.IsNonResonantModZ hopfNonResonantTorus.ρ :=
  isNonResonantModZ_sqrt_two_singleton

/-- Explicit `3`-torus (`m = 2`, `ρ = ![√2, √2]`) satisfying the paper's stated condition
`rᵀ ρ ≠ 1` (`r ∈ ℚ^2`, line 674 of `arXiv:2404.13429v1`) while possessing the homogeneous resonance
`ρ₀ - ρ₁ = 0 ∈ ℤ`. -/
noncomputable def hopfResonantTorus : NormallyHyperbolicTorus 6 2 :=
  hopfTorus 2 ![Real.sqrt 2, Real.sqrt 2]

/-- `hopfResonantTorus` satisfies `rᵀ ρ ≠ 1` for every rational vector `r : Fin 2 → ℚ` (line 674
of `arXiv:2404.13429v1`). -/
theorem hopfResonantTorus_rat_dot_ne_one (r : Fin 2 → ℚ) :
    ∑ i : Fin 2, (r i : ℝ) * hopfResonantTorus.ρ i ≠ 1 :=
  rat_dot_sqrt_two_pair_ne_one r

/-- **Lemma 3.3 (`\label{lem:adjbvpquasi}`) counterexample under homogeneous resonance (`m = 2`)**:
on `hopfResonantTorus` (which satisfies `rᵀ ρ ≠ 1` for all `r : Fin 2 → ℚ`), there exists a
second smooth `ℤ²`-periodic solution `μ(φ, t) = (1 + cos(2π(φ₀ - φ₁))) • λ_t(φ, t) ≠ λ_t`
satisfying every equation and integral normalization of Lemma 3.3's time-adjoint BVP. -/
theorem exists_ne_adjointTime_bvp_hopfResonantTorus :
    ∃ μ : (Fin 2 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 6),
      hopfResonantTorus.IsAdjointBVPSolution μ ∧
      ContDiff ℝ 1 (Function.uncurry μ) ∧
      torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1,
        ⟪μ φ t, hopfResonantTorus.derivTime φ t⟫) = 1 ∧
      (∀ j : Fin 2, torusIntegral (fun φ ↦
        ⟪μ φ 1, hopfResonantTorus.derivPhase j φ 1⟫) = 0) ∧
      μ ≠ hopfResonantTorus.adjointTime := by
  let c : (Fin 2 → ℝ) → ℝ := fun φ ↦ 1 + Real.cos (2 * Real.pi * (φ 0 - φ 1))
  let μ : (Fin 2 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 6) :=
    fun φ t ↦ c φ • hopfResonantTorus.adjointTime φ t
  have hc_contDiff : ContDiff ℝ 1 c := by
    have ha : ContDiff ℝ 1 fun φ : Fin 2 → ℝ ↦ 2 * Real.pi * (φ 0 - φ 1) :=
      contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).sub
        (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1))
    exact contDiff_const.add (Real.contDiff_cos.comp ha)
  have hc_cont : Continuous c := hc_contDiff.continuous
  have hc_per : IsZPeriodic c := fun k φ ↦ by
    have harg : 2 * Real.pi * ((φ 0 + (k 0 : ℝ)) - (φ 1 + (k 1 : ℝ))) =
        2 * Real.pi * (φ 0 - φ 1) + ((k 0 - k 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    change 1 + Real.cos (2 * Real.pi * ((φ 0 + (k 0 : ℝ)) - (φ 1 + (k 1 : ℝ)))) = _
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hc_shift : ∀ φ, c (φ + hopfResonantTorus.ρ) = c φ := fun φ ↦ by
    have hρ0 : hopfResonantTorus.ρ 0 = Real.sqrt 2 := rfl
    have hρ1 : hopfResonantTorus.ρ 1 = Real.sqrt 2 := rfl
    simp [c, hρ0, hρ1]
  have hc_int : torusIntegral c = 1 := by
    have hcos_c : Continuous fun φ : Fin 2 → ℝ ↦ Real.cos (2 * Real.pi * (φ 0 - φ 1)) := by
      fun_prop
    rw [show c = fun φ ↦ (1 : ℝ) + Real.cos (2 * Real.pi * (φ 0 - φ 1)) from rfl,
      torusIntegral_add continuous_const hcos_c, torusIntegral_const, torusIntegral_cos_two_pi_diff,
      add_zero]
  have hsol : hopfResonantTorus.IsAdjointBVPSolution μ := by
    rw [hopfResonantTorus.isAdjointBVPSolution_def]
    refine ⟨(hc_cont.comp continuous_fst).smul
        hopfResonantTorus.contDiff_adjointTime_uncurry.continuous,
      fun t k φ ↦ by
        dsimp [μ]; rw [hc_per k φ]
        exact congrArg (c φ • ·) (hopfResonantTorus.isZPeriodic_adjointTime t k φ),
      fun φ t ↦ ((hopfResonantTorus.hasDerivAt_adjointTime φ t).const_smul (c φ)).congr_deriv
        (by simp only [μ, map_smul, smul_neg]),
      fun φ ↦ by
        dsimp [μ]
        rw [hc_shift φ, show hopfResonantTorus.adjointTime (φ + hopfResonantTorus.ρ) 0 =
          hopfResonantTorus.adjointTime φ 1 from by
            simpa using (hopfResonantTorus.adjointTime_add_one φ 0).symm]⟩
  refine ⟨μ, hsol, (hc_contDiff.comp contDiff_fst).smul
      hopfResonantTorus.contDiff_adjointTime_uncurry, ?_, fun j ↦ by
    simp only [μ, real_inner_smul_left, hopfResonantTorus.inner_adjointTime_derivPhase, mul_zero,
      torusIntegral_const], fun heq ↦ ?_⟩
  · have ht_int : ∀ φ, (∫ t in (0 : ℝ)..1, ⟪μ φ t, hopfResonantTorus.derivTime φ t⟫) = c φ :=
      fun φ ↦ by simp only [μ, real_inner_smul_left, hopfResonantTorus.inner_adjointTime_derivTime,
        mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    simp_rw [ht_int]; exact hc_int
  · have h00 := congrArg (fun u ↦ ⟪u 0 0, hopfResonantTorus.derivTime 0 0⟫) heq
    have hc0 : c 0 = 2 := by norm_num [c]
    simp only [μ, real_inner_smul_left, hopfResonantTorus.inner_adjointTime_derivTime, mul_one,
      hc0] at h00
    linarith

end Papers.arxiv_2404_13429
