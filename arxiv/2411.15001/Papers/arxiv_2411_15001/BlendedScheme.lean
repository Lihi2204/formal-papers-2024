module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Yongle Liu, Rémi Abgrall,
   "A Positive- And Bound-Preserving Vectorial Lattice Boltzmann Method in Two Dimensions",
   arXiv:2411.15001, https://arxiv.org/abs/2411.15001, DOI: https://doi.org/10.1137/24m1712412.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.15001/README.md.
-/

public import Papers.arxiv_2411_15001.SecondOrderScheme

/-!
# Flux-Limited Blended D2Q5 Vectorial LBM and Convex Decomposition

Formalizes Sections 3.1 and 3.2 (and lines 524–555) of Wissocq, Liu, and Abgrall
(*A positive- and bound-preserving vectorial lattice Boltzmann method in two dimensions*), built on
`Papers.«arxiv-2411.15001».SecondOrderScheme`:

1. **Cell-centered ("naive") blending** (Sec. 3.1, `\label{eq:naive_blending}`): conservation,
   periodic conservation, literal source-typo non-conservation witness, and FV impossibility.
2. **Moment-space blended scheme** (Sec. 3.2, `\label{eq:blending_u1}`–`\label{eq:blending_u}`):
   general inverse-moment zeroth-moment recovery, blended fluxes, prescribed moments, kinetic and
   `u_5`-free updates, moment bijection, finite-volume equivalence, and 2D discrete conservation.
3. **Convex decomposition** (`\label{eq:convex_decomposition_blending}`): effective wave speed
   `d2q5Kappa`, 1D intermediate states, flux-limited sub-states `u^{(1)}`–`u^{(4)}`, exact
   decomposition, and general invariant-domain preservation (`d2q5BlendedMacroStep_mem_convex`).
4. **2D compressible Euler witness** (`d2q5Blended_euler_admissible_witness`).

## Main declarations

- Sec. 3.1: `VectorialLBM.d2q5NaiveBlendedCollision`, `VectorialLBM.sum_d2q5NaiveBlendedCollision`,
  `VectorialLBM.d2q5NaiveBlendedStep`, `VectorialLBM.d2q5NaiveBlendedMacroStep`,
  `VectorialLBM.sum_Icc_d2q5NaiveBlendedMacroStep`,
  `VectorialLBM.sum_Icc_d2q5NaiveBlendedMacroStep_periodic`,
  `VectorialLBM.d2q5NaiveBlendedStepPaperTypo`,
  `VectorialLBM.not_conserved_d2q5NaiveBlendedStepPaperTypo`,
  `VectorialLBM.not_exists_fluxLimiter_of_d2q5NaiveBlendedMacroStep`.
- Sec. 3.2: `VectorialLBM.sum_inv_mulVec_eq_zero_moment`, `VectorialLBM.d2q5BlendedFluxX`,
  `VectorialLBM.d2q5BlendedFluxY`, `VectorialLBM.d2q5BlendedMoments`,
  `VectorialLBM.d2q5BlendedStep`, `VectorialLBM.d2q5BlendedMacroStep`,
  `VectorialLBM.d2q5MomEquiv_blendedStep`, `VectorialLBM.d2q5MomEquiv_symm_blendedMoments`,
  `VectorialLBM.d2q5BlendedMacroStepReduced`, `VectorialLBM.d2q5BlendedMacroStep_eq_reduced`,
  `VectorialLBM.d2q5BlendedMacroStep_eq_fv_inv`, `VectorialLBM.d2q5BlendedMacroStep_eq_fv`,
  `VectorialLBM.sum_Icc_d2q5BlendedMacroStep`.
- Convex decomposition & witness: `VectorialLBM.d2q5Kappa`, `VectorialLBM.d2q5StarStateX`,
  `VectorialLBM.d2q5StarStateY`, `VectorialLBM.d2q5BlendedSubStateX1`–`d2q5BlendedSubStateY4`,
  `VectorialLBM.d2q5BlendedMacroStep_eq_convex_decomposition`,
  `VectorialLBM.d2q5BlendedMacroStep_mem_convex`,
  `VectorialLBM.d2q5Blended_euler_admissible_witness`.

## Source correspondence

Corresponds to `main.tex` lines 437–555: Sec. 3.1
(`\label{eq:naive_blending}`), Sec. 3.2 (`\label{eq:blending_u1}`–`\label{eq:blending_u}`), and
lines 524–555 (`\label{eq:convex_decomposition_blending}`). See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators CompressibleEuler Matrix

noncomputable section

namespace Papers.arxiv_2411_15001.VectorialLBM

/-! ### 1. Cell-Centered ("Naive") Collide-and-Stream Blending (Sec. 3.1) -/

section NaiveBlending

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Cell-centered ("naive") blended post-collision D2Q5 population
$M_k(u_{i,j}) + \theta_{i,j}(M_k(u_{i,j}) - u_{k,i,j})$ (`\label{eq:naive_blending}`). -/
def d2q5NaiveBlendedCollision (f g : E → E) (α a : ℝ) (θ : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) : E :=
  d2q5Maxwellian f g α a k (d2q5MacroOfDist uDist (i, j)) +
    θ (i, j) • (d2q5Maxwellian f g α a k (d2q5MacroOfDist uDist (i, j)) - uDist k (i, j))

theorem d2q5NaiveBlendedCollision_def (f g : E → E) (α a : ℝ) (θ : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5NaiveBlendedCollision f g α a θ uDist k i j =
      d2q5Maxwellian f g α a k (d2q5MacroOfDist uDist (i, j)) +
        θ (i, j) • (d2q5Maxwellian f g α a k (d2q5MacroOfDist uDist (i, j)) - uDist k (i, j)) := rfl

@[simp, grind =] theorem d2q5NaiveBlendedCollision_zero_theta (f g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5NaiveBlendedCollision f g α a 0 uDist k i j =
      d2q5Maxwellian f g α a k (d2q5MacroOfDist uDist (i, j)) := by
  simp [d2q5NaiveBlendedCollision_def]

@[simp, grind =] theorem d2q5NaiveBlendedCollision_one_theta (f g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5NaiveBlendedCollision f g α a 1 uDist k i j =
      (2 : ℝ) • d2q5Maxwellian f g α a k (d2q5MacroOfDist uDist (i, j)) - uDist k (i, j) := by
  simp only [d2q5NaiveBlendedCollision_def, Pi.one_apply, one_smul]; module

/-- Local zeroth-moment preservation under `d2q5NaiveBlendedCollision` for arbitrary `θ`. -/
@[simp] theorem sum_d2q5NaiveBlendedCollision (f g : E → E) (α a : ℝ) (θ : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    ∑ k : Fin 5, d2q5NaiveBlendedCollision f g α a θ uDist k i j =
      d2q5MacroOfDist uDist (i, j) := by
  simp_rw [d2q5NaiveBlendedCollision_def]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, d2q5Maxwellian_sum,
    ← d2q5MacroOfDist_def, sub_self, smul_zero, add_zero]

/-- Intended exact-transport cell-centered ("naive") blended D2Q5 step (`\label{eq:naive_blending}`
with corrected `j - β_k` subscript in the non-equilibrium term). -/
def d2q5NaiveBlendedStep (f g : E → E) (α a : ℝ) (θ : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (k : Fin 5) (i j : ℤ) : E :=
  d2q5NaiveBlendedCollision f g α a θ uDist k (i - d2q5ShiftX k) (j - d2q5ShiftY k)

theorem d2q5NaiveBlendedStep_def (f g : E → E) (α a : ℝ) (θ : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5NaiveBlendedStep f g α a θ uDist k i j =
      d2q5NaiveBlendedCollision f g α a θ uDist k (i - d2q5ShiftX k) (j - d2q5ShiftY k) := rfl

@[simp, grind =] theorem d2q5NaiveBlendedStep_zero_theta (f g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5NaiveBlendedStep f g α a 0 uDist k i j =
      d2q5FirstOrderStep f g α a (d2q5MacroOfDist uDist) k i j := by
  rw [d2q5NaiveBlendedStep_def, d2q5NaiveBlendedCollision_zero_theta, d2q5FirstOrderStep_def]

@[simp, grind =] theorem d2q5NaiveBlendedStep_one_theta (f g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5NaiveBlendedStep f g α a 1 uDist k i j = d2q5SecondOrderStep f g α a uDist k i j := by
  rw [d2q5NaiveBlendedStep_def, d2q5NaiveBlendedCollision_one_theta, d2q5SecondOrderStep_def]

/-- Macroscopic conserved-variable update of `d2q5NaiveBlendedStep`. -/
def d2q5NaiveBlendedMacroStep (f g : E → E) (α a : ℝ) (θ : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : E :=
  ∑ k : Fin 5, d2q5NaiveBlendedStep f g α a θ uDist k i j

theorem d2q5NaiveBlendedMacroStep_def (f g : E → E) (α a : ℝ) (θ : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5NaiveBlendedMacroStep f g α a θ uDist i j =
      ∑ k : Fin 5, d2q5NaiveBlendedStep f g α a θ uDist k i j := rfl

@[simp] theorem d2q5NaiveBlendedMacroStep_zero_theta (f g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5NaiveBlendedMacroStep f g α a 0 uDist i j =
      d2q5FirstOrderMacroStep f g α a (d2q5MacroOfDist uDist) i j := by
  simp [d2q5NaiveBlendedMacroStep_def, d2q5FirstOrderMacroStep_def]

@[simp] theorem d2q5NaiveBlendedMacroStep_one_theta (f g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5NaiveBlendedMacroStep f g α a 1 uDist i j =
      d2q5SecondOrderMacroStep f g α a uDist i j := by
  simp [d2q5NaiveBlendedMacroStep_def, d2q5SecondOrderMacroStep_def]

omit [Module ℝ E] in
private theorem sum_Icc_sub_one_int (F : ℤ → E) {a b : ℤ} (h : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, F (i - 1) = (∑ i ∈ Finset.Icc a b, F i) + (F (a - 1) - F b) := by
  have ht := NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int F h
  rw [Finset.sum_sub_distrib] at ht; rw [eq_add_of_sub_eq ht]; abel

omit [Module ℝ E] in
private theorem sum_Icc_add_one_int (F : ℤ → E) {a b : ℤ} (h : a ≤ b) :
    ∑ i ∈ Finset.Icc a b, F (i + 1) = (∑ i ∈ Finset.Icc a b, F i) + (F (b + 1) - F a) := by
  have ht := NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int (fun i ↦ F (i + 1)) h
  simp only [sub_add_cancel, Finset.sum_sub_distrib] at ht; rw [eq_add_of_sub_eq ht]; abel

/-- **Discrete rectangle conservation for `d2q5NaiveBlendedMacroStep`**: for any `θ : ℤ × ℤ → ℝ`,
the sum over `Icc iMin iMax ×ˢ Icc jMin jMax` equals initial mass plus boundary collision flux. -/
theorem sum_Icc_d2q5NaiveBlendedMacroStep (f g : E → E) (α a : ℝ) (θ : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax)
    (hj : jMin ≤ jMax) :
    ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        d2q5NaiveBlendedMacroStep f g α a θ uDist i j =
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, d2q5MacroOfDist uDist (i, j)) +
        ((∑ j ∈ Finset.Icc jMin jMax,
            (d2q5NaiveBlendedCollision f g α a θ uDist 0 (iMin - 1) j -
              d2q5NaiveBlendedCollision f g α a θ uDist 0 iMax j +
              (d2q5NaiveBlendedCollision f g α a θ uDist 1 (iMax + 1) j -
                d2q5NaiveBlendedCollision f g α a θ uDist 1 iMin j))) +
          (∑ i ∈ Finset.Icc iMin iMax,
            (d2q5NaiveBlendedCollision f g α a θ uDist 2 i (jMin - 1) -
              d2q5NaiveBlendedCollision f g α a θ uDist 2 i jMax +
              (d2q5NaiveBlendedCollision f g α a θ uDist 3 i (jMax + 1) -
                d2q5NaiveBlendedCollision f g α a θ uDist 3 i jMin)))) := by
  let C := d2q5NaiveBlendedCollision f g α a θ uDist
  simp_rw [d2q5NaiveBlendedMacroStep_def, Fin.sum_univ_five, d2q5NaiveBlendedStep_def,
    d2q5ShiftX_zero, d2q5ShiftY_zero, d2q5ShiftX_one, d2q5ShiftY_one, d2q5ShiftX_two,
    d2q5ShiftY_two, d2q5ShiftX_three, d2q5ShiftY_three, d2q5ShiftX_four, d2q5ShiftY_four,
    sub_zero, sub_neg_eq_add, Finset.sum_add_distrib]
  have h0 : ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 0 (i - 1) j =
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 0 i j) +
        ∑ j ∈ Finset.Icc jMin jMax, (C 0 (iMin - 1) j - C 0 iMax j) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc iMin iMax), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ sum_Icc_sub_one_int (fun i ↦ C 0 i j) hi
  have h1 : ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 1 (i + 1) j =
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 1 i j) +
        ∑ j ∈ Finset.Icc jMin jMax, (C 1 (iMax + 1) j - C 1 iMin j) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc iMin iMax), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ sum_Icc_add_one_int (fun i ↦ C 1 i j) hi
  have h2 : ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 2 i (j - 1) =
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 2 i j) +
        ∑ i ∈ Finset.Icc iMin iMax, (C 2 i (jMin - 1) - C 2 i jMax) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sum_Icc_sub_one_int (fun j ↦ C 2 i j) hj
  have h3 : ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 3 i (j + 1) =
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 3 i j) +
        ∑ i ∈ Finset.Icc iMin iMax, (C 3 i (jMax + 1) - C 3 i jMin) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sum_Icc_add_one_int (fun j ↦ C 3 i j) hj
  have htot : (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 0 i j) +
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 1 i j) +
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 2 i j) +
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 3 i j) +
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, C 4 i j) =
      ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, d2q5MacroOfDist uDist (i, j) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Fin.sum_univ_five (f := fun k ↦ C k i j)]
    exact sum_d2q5NaiveBlendedCollision f g α a θ uDist i j
  rw [h0, h1, h2, h3, ← htot]; abel

/-- **Exact periodic lattice mass conservation** for `d2q5NaiveBlendedMacroStep`: on any lattice
periodic with periods `(iMax - iMin + 1, jMax - jMin + 1)`, total mass is conserved identically. -/
theorem sum_Icc_d2q5NaiveBlendedMacroStep_periodic (f g : E → E) (α a : ℝ) (θ : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax)
    (hj : jMin ≤ jMax) (hθx : ∀ i j, θ (i + (iMax - iMin + 1), j) = θ (i, j))
    (hθy : ∀ i j, θ (i, j + (jMax - jMin + 1)) = θ (i, j))
    (hux : ∀ k i j, uDist k (i + (iMax - iMin + 1), j) = uDist k (i, j))
    (huy : ∀ k i j, uDist k (i, j + (jMax - jMin + 1)) = uDist k (i, j)) :
    ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        d2q5NaiveBlendedMacroStep f g α a θ uDist i j =
      ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, d2q5MacroOfDist uDist (i, j) := by
  have hCx : ∀ k i j, d2q5NaiveBlendedCollision f g α a θ uDist k (i + (iMax - iMin + 1)) j =
      d2q5NaiveBlendedCollision f g α a θ uDist k i j := fun k i j ↦ by
    have hm : d2q5MacroOfDist uDist (i + (iMax - iMin + 1), j) = d2q5MacroOfDist uDist (i, j) := by
      simp [d2q5MacroOfDist_def, hux]
    simp [d2q5NaiveBlendedCollision_def, hθx, hux, hm]
  have hCy : ∀ k i j, d2q5NaiveBlendedCollision f g α a θ uDist k i (j + (jMax - jMin + 1)) =
      d2q5NaiveBlendedCollision f g α a θ uDist k i j := fun k i j ↦ by
    have hm : d2q5MacroOfDist uDist (i, j + (jMax - jMin + 1)) = d2q5MacroOfDist uDist (i, j) := by
      simp [d2q5MacroOfDist_def, huy]
    simp [d2q5NaiveBlendedCollision_def, hθy, huy, hm]
  rw [sum_Icc_d2q5NaiveBlendedMacroStep f g α a θ uDist hi hj]
  have hx0 : ∀ j, d2q5NaiveBlendedCollision f g α a θ uDist 0 (iMin - 1) j =
      d2q5NaiveBlendedCollision f g α a θ uDist 0 iMax j := fun j ↦ by
    have ht := (hCx 0 (iMin - 1) j).symm
    rwa [show iMin - 1 + (iMax - iMin + 1) = iMax by ring] at ht
  have hx1 : ∀ j, d2q5NaiveBlendedCollision f g α a θ uDist 1 (iMax + 1) j =
      d2q5NaiveBlendedCollision f g α a θ uDist 1 iMin j := fun j ↦ by
    have ht := hCx 1 iMin j; rwa [show iMin + (iMax - iMin + 1) = iMax + 1 by ring] at ht
  have hy2 : ∀ i, d2q5NaiveBlendedCollision f g α a θ uDist 2 i (jMin - 1) =
      d2q5NaiveBlendedCollision f g α a θ uDist 2 i jMax := fun i ↦ by
    have ht := (hCy 2 i (jMin - 1)).symm
    rwa [show jMin - 1 + (jMax - jMin + 1) = jMax by ring] at ht
  have hy3 : ∀ i, d2q5NaiveBlendedCollision f g α a θ uDist 3 i (jMax + 1) =
      d2q5NaiveBlendedCollision f g α a θ uDist 3 i jMin := fun i ↦ by
    have ht := hCy 3 i jMin; rwa [show jMin + (jMax - jMin + 1) = jMax + 1 by ring] at ht
  simp [hx0, hx1, hy2, hy3]

/-- **Literal Eq. (`\label{eq:naive_blending}`) with source subscript typo**: line 444 writes
`u_{k, i - \alpha_k, j - \alpha_k}` (`j - d2q5ShiftX k`) instead of `j - d2q5ShiftY k`. -/
def d2q5NaiveBlendedStepPaperTypo (f g : E → E) (α a : ℝ) (θ : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) : E :=
  d2q5Maxwellian f g α a k (d2q5MacroOfDist uDist (i - d2q5ShiftX k, j - d2q5ShiftY k)) +
    θ (i - d2q5ShiftX k, j - d2q5ShiftY k) •
      (d2q5Maxwellian f g α a k (d2q5MacroOfDist uDist (i - d2q5ShiftX k, j - d2q5ShiftY k)) -
        uDist k (i - d2q5ShiftX k, j - d2q5ShiftX k))

theorem d2q5NaiveBlendedStepPaperTypo_def (f g : E → E) (α a : ℝ) (θ : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5NaiveBlendedStepPaperTypo f g α a θ uDist k i j =
      d2q5Maxwellian f g α a k (d2q5MacroOfDist uDist (i - d2q5ShiftX k, j - d2q5ShiftY k)) +
        θ (i - d2q5ShiftX k, j - d2q5ShiftY k) •
          (d2q5Maxwellian f g α a k (d2q5MacroOfDist uDist (i - d2q5ShiftX k, j - d2q5ShiftY k)) -
            uDist k (i - d2q5ShiftX k, j - d2q5ShiftX k)) := rfl

private def typoTestMask (p : ℤ × ℤ) : ℝ := if p.1 % 2 = 0 ∧ p.2 % 2 = 0 then 1 else 0
private def typoTestDist (k : Fin 5) (p : ℤ × ℤ) : ℝ := if k = 0 then typoTestMask p else 0

/-- **Erratum witness for Eq. (`\label{eq:naive_blending}`)**: the literal `j - \alpha_k` subscript
in line 444 breaks global/periodic mass conservation even for a `(2, 2)`-periodic scalar linear
distribution (`f = g = 0`, `α = 0`, `a = 1`, `θ ∈ {0, 1}`). -/
theorem not_conserved_d2q5NaiveBlendedStepPaperTypo :
    let θ : ℤ × ℤ → ℝ := fun p ↦ if p.1 % 2 = 0 ∧ p.2 % 2 = 0 then 1 else 0
    let uDist : Fin 5 → ℤ × ℤ → ℝ := fun k p ↦ if k = 0 then θ p else 0
    (∀ i j, θ (i + 2, j) = θ (i, j) ∧ θ (i, j + 2) = θ (i, j)) ∧
      (∀ k i j, uDist k (i + 2, j) = uDist k (i, j) ∧ uDist k (i, j + 2) = uDist k (i, j)) ∧
      (∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1, d2q5MacroOfDist uDist (i, j) = 1) ∧
      (∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1,
        ∑ k : Fin 5, d2q5NaiveBlendedStepPaperTypo (0 : ℝ → ℝ) 0 0 1 θ uDist k i j = 2) ∧
      (∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1,
        ∑ k : Fin 5, d2q5NaiveBlendedStepPaperTypo (0 : ℝ → ℝ) 0 0 1 θ uDist k i j ≠
          ∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1,
            d2q5MacroOfDist uDist (i, j)) := by
  dsimp only
  change (∀ i j, typoTestMask (i + 2, j) = typoTestMask (i, j) ∧
      typoTestMask (i, j + 2) = typoTestMask (i, j)) ∧
    (∀ k i j, typoTestDist k (i + 2, j) = typoTestDist k (i, j) ∧
      typoTestDist k (i, j + 2) = typoTestDist k (i, j)) ∧
    (∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1,
      d2q5MacroOfDist typoTestDist (i, j) = 1) ∧
    (∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1,
      ∑ k : Fin 5,
        d2q5NaiveBlendedStepPaperTypo (0 : ℝ → ℝ) 0 0 1 typoTestMask typoTestDist k i j = 2) ∧
    (∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1,
      ∑ k : Fin 5, d2q5NaiveBlendedStepPaperTypo (0 : ℝ → ℝ) 0 0 1 typoTestMask typoTestDist k i j ≠
      ∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1, d2q5MacroOfDist typoTestDist (i, j))
  have hθp : ∀ i j : ℤ, typoTestMask (i + 2, j) = typoTestMask (i, j) ∧
      typoTestMask (i, j + 2) = typoTestMask (i, j) := fun i j ↦ by simp [typoTestMask]
  have hup : ∀ k i j, typoTestDist k (i + 2, j) = typoTestDist k (i, j) ∧
      typoTestDist k (i, j + 2) = typoTestDist k (i, j) := fun k i j ↦ by
    simp only [typoTestDist]; split_ifs <;> simp [hθp i j]
  have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
  have hinit : ∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1,
      d2q5MacroOfDist typoTestDist (i, j) = 1 := by
    rw [hIcc]; simp [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), d2q5MacroOfDist_def,
      typoTestDist, typoTestMask]
  have hnext : ∑ i ∈ Finset.Icc (0 : ℤ) 1, ∑ j ∈ Finset.Icc (0 : ℤ) 1,
      ∑ k : Fin 5, d2q5NaiveBlendedStepPaperTypo (0 : ℝ → ℝ) 0 0 1 typoTestMask typoTestDist k i j =
      2 := by
    rw [hIcc]; simp [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), d2q5NaiveBlendedStepPaperTypo_def,
      d2q5MacroOfDist_def, Fin.sum_univ_five, d2q5Maxwellian_zero, d2q5Maxwellian_one,
      d2q5Maxwellian_two, d2q5Maxwellian_three, d2q5Maxwellian_four, typoTestDist, typoTestMask]
    norm_num
  refine ⟨hθp, hup, hinit, hnext, by rw [hinit, hnext]; norm_num⟩

private def nonFVDist (k : Fin 5) (p : ℤ × ℤ) : ℝ :=
  if p = (0, 0) then ![1, 2, 2, 2, 9] k
  else if p = (1, 0) then ![2, 1, 2, 2, 9] k else ![2, 2, 2, 2, 8] k

private def nonFVTheta (p : ℤ × ℤ) : ℝ := if p = (0, 0) then 1 else 0

/-- **Structural impossibility theorem (Section 3.1, line 448)**: there exist strictly positive
distributions `uDist` and cell-wise blending parameters `θ : ℤ × ℤ → ℝ` in `[0, 1]` for which
`d2q5NaiveBlendedMacroStep` cannot be written as an interface flux-limited FV update with fluxes
`F^{(1)} + θ_face • ΔF` (for any choice of interface parameters `θx, θy : ℤ × ℤ → ℝ`). -/
theorem not_exists_fluxLimiter_of_d2q5NaiveBlendedMacroStep :
    ∃ (f g : ℝ → ℝ) (α a : ℝ) (θ : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ),
      0 ≤ α ∧ α < 1 ∧ 0 < a ∧ (∀ p, 0 ≤ θ p ∧ θ p ≤ 1) ∧ (∀ k p, 0 < uDist k p) ∧
      ¬ ∃ (θx θy : ℤ × ℤ → ℝ), ∀ i j : ℤ,
        d2q5NaiveBlendedMacroStep f g α a θ uDist i j =
          d2q5MacroOfDist uDist (i, j) - a⁻¹ •
            (((d2q5FirstOrderFlux f α a
                  (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i + 1, j)) +
                θx (i, j) • d2q5SecondOrderDeltaFluxX f α a uDist i j) -
              (d2q5FirstOrderFlux f α a
                  (d2q5MacroOfDist uDist (i - 1, j)) (d2q5MacroOfDist uDist (i, j)) +
                θx (i - 1, j) • d2q5SecondOrderDeltaFluxX f α a uDist (i - 1) j)) +
             ((d2q5FirstOrderFlux g α a
                  (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i, j + 1)) +
                θy (i, j) • d2q5SecondOrderDeltaFluxY g α a uDist i j) -
              (d2q5FirstOrderFlux g α a
                  (d2q5MacroOfDist uDist (i, j - 1)) (d2q5MacroOfDist uDist (i, j)) +
                θy (i, j - 1) • d2q5SecondOrderDeltaFluxY g α a uDist i (j - 1)))) := by
  refine ⟨0, 0, 1 / 2, 1, nonFVTheta, nonFVDist, by norm_num, by norm_num, one_pos, ?_, ?_, ?_⟩
  · intro p; dsimp only [nonFVTheta]; split_ifs <;> norm_num
  · intro k p; dsimp only [nonFVDist]; split_ifs <;> fin_cases k <;> norm_num
  · rintro ⟨θx, θy, h⟩
    have hmacro : ∀ p : ℤ × ℤ, d2q5MacroOfDist nonFVDist p = 16 := fun p ↦ by
      rw [d2q5MacroOfDist_def, Fin.sum_univ_five]; dsimp only [nonFVDist]; split_ifs <;> norm_num
    have h00 := h 0 0
    have hd : d2q5SecondOrderDeltaFluxX (0 : ℝ → ℝ) (1 / 2) 1 nonFVDist 0 0 = 0 ∧
        d2q5SecondOrderDeltaFluxX (0 : ℝ → ℝ) (1 / 2) 1 nonFVDist (-1) 0 = 0 ∧
        d2q5SecondOrderDeltaFluxY (0 : ℝ → ℝ) (1 / 2) 1 nonFVDist 0 0 = 0 ∧
        d2q5SecondOrderDeltaFluxY (0 : ℝ → ℝ) (1 / 2) 1 nonFVDist 0 (-1) = 0 := by
      simp [d2q5SecondOrderDeltaFluxX_def, d2q5SecondOrderDeltaFluxY_def, hmacro,
        d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two, d2q5Maxwellian_three,
        nonFVDist]
    have hlhs :
        d2q5NaiveBlendedMacroStep (0 : ℝ → ℝ) 0 (1 / 2) 1 nonFVTheta nonFVDist 0 0 = 15 := by
      simp [d2q5NaiveBlendedMacroStep_def, Fin.sum_univ_five, d2q5NaiveBlendedStep_def,
        d2q5NaiveBlendedCollision_def, hmacro, d2q5Maxwellian_zero, d2q5Maxwellian_one,
        d2q5Maxwellian_two, d2q5Maxwellian_three, d2q5Maxwellian_four, nonFVTheta, nonFVDist]
      norm_num
    rw [hlhs, show (0 : ℤ) - 1 = -1 by norm_num, hmacro, hmacro, hmacro, hmacro, hmacro,
      hd.1, hd.2.1, hd.2.2.1, hd.2.2.2] at h00
    simp only [d2q5FirstOrderFlux_self, Pi.zero_apply, smul_zero, add_zero, sub_self] at h00
    norm_num at h00

end NaiveBlending

/-! ### 2. Moment-Space Construction and Flux-Limited Blended VLBM (Sec. 3.2) -/

section MomentSpaceBlendedScheme

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **General inverse-moment zeroth-moment recovery** (Section 3.2, line 458): for any
invertible `5 × 5` matrix `Qtilde` (`IsUnit Qtilde.det`) whose first row sums all populations
(`∀ l, Qtilde 0 l = 1`), reconstructing `v k = ∑ r, Qtilde⁻¹ k r • m r` recovers `∑ k, v k = m 0`.
-/
theorem sum_inv_mulVec_eq_zero_moment (Qtilde : Matrix (Fin 5) (Fin 5) ℝ) (hQ : IsUnit Qtilde.det)
    (hrow : ∀ l : Fin 5, Qtilde 0 l = 1) (m : Fin 5 → E) :
    ∑ k : Fin 5, (∑ r : Fin 5, Qtilde⁻¹ k r • m r) = m 0 := by
  calc ∑ k : Fin 5, ∑ r : Fin 5, Qtilde⁻¹ k r • m r
      = ∑ r : Fin 5, ∑ k : Fin 5, (Qtilde 0 k * Qtilde⁻¹ k r) • m r := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [hrow k, one_mul]
    _ = ∑ r : Fin 5, (∑ k : Fin 5, Qtilde 0 k * Qtilde⁻¹ k r) • m r :=
          Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.sum_smul]
    _ = ∑ r : Fin 5, (Qtilde * Qtilde⁻¹) 0 r • m r := by simp [Matrix.mul_apply]
    _ = ∑ r : Fin 5, (1 : Matrix (Fin 5) (Fin 5) ℝ) 0 r • m r := by
          rw [Matrix.mul_nonsing_inv Qtilde hQ]
    _ = m 0 := by simp [Matrix.one_apply]

/-- Blended $x$-interface numerical flux (`\theta_{i+1/2,j}^n` represented by `θx (i, j)`):
$F_{i+1/2,j}^n = F_{i+1/2,j}^{(1),n} + \theta_{i+1/2,j}^n \Delta F_{i+1/2,j}^n$. -/
def d2q5BlendedFluxX (f : E → E) (α a : ℝ) (θx : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (i j : ℤ) : E :=
  d2q5FirstOrderFlux f α a (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i + 1, j)) +
    θx (i, j) • d2q5SecondOrderDeltaFluxX f α a uDist i j

/-- Blended $y$-interface numerical flux (`\theta_{i,j+1/2}^n` represented by `θy (i, j)`):
$G_{i,j+1/2}^n = G_{i,j+1/2}^{(1),n} + \theta_{i,j+1/2}^n \Delta G_{i,j+1/2}^n$. -/
def d2q5BlendedFluxY (g : E → E) (α a : ℝ) (θy : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (i j : ℤ) : E :=
  d2q5FirstOrderFlux g α a (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i, j + 1)) +
    θy (i, j) • d2q5SecondOrderDeltaFluxY g α a uDist i j

theorem d2q5BlendedFluxX_def (f : E → E) (α a : ℝ) (θx : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (i j : ℤ) : d2q5BlendedFluxX f α a θx uDist i j =
    d2q5FirstOrderFlux f α a (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i + 1, j)) +
      θx (i, j) • d2q5SecondOrderDeltaFluxX f α a uDist i j := rfl

theorem d2q5BlendedFluxY_def (g : E → E) (α a : ℝ) (θy : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (i j : ℤ) : d2q5BlendedFluxY g α a θy uDist i j =
    d2q5FirstOrderFlux g α a (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i, j + 1)) +
      θy (i, j) • d2q5SecondOrderDeltaFluxY g α a uDist i j := rfl

@[simp, grind =] theorem d2q5BlendedFluxX_zero_limiter (f : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedFluxX f α a 0 uDist i j =
    d2q5FirstOrderFlux f α a (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i + 1, j)) := by
  simp [d2q5BlendedFluxX_def]

@[simp, grind =] theorem d2q5BlendedFluxX_one_limiter (f : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5BlendedFluxX f α a 1 uDist i j = d2q5SecondOrderFluxX f α a uDist i j := by
  simp [d2q5BlendedFluxX_def, d2q5SecondOrderFluxX_def]

@[simp, grind =] theorem d2q5BlendedFluxY_zero_limiter (g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedFluxY g α a 0 uDist i j =
    d2q5FirstOrderFlux g α a (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i, j + 1)) := by
  simp [d2q5BlendedFluxY_def]

@[simp, grind =] theorem d2q5BlendedFluxY_one_limiter (g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5BlendedFluxY g α a 1 uDist i j = d2q5SecondOrderFluxY g α a uDist i j := by
  simp [d2q5BlendedFluxY_def, d2q5SecondOrderFluxY_def]

theorem d2q5BlendedFluxX_of_eq_maxwellian (f g : E → E) (α a : ℝ) (θx : ℤ × ℤ → ℝ)
    (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5BlendedFluxX f α a θx (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j =
      d2q5FirstOrderFlux f α a (u (i, j)) (u (i + 1, j)) := by
  rw [d2q5BlendedFluxX_def, d2q5SecondOrderDeltaFluxX_of_eq_maxwellian, smul_zero, add_zero,
    d2q5MacroOfDist_maxwellian, d2q5MacroOfDist_maxwellian]

theorem d2q5BlendedFluxY_of_eq_maxwellian (f g : E → E) (α a : ℝ) (θy : ℤ × ℤ → ℝ)
    (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5BlendedFluxY g α a θy (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j =
      d2q5FirstOrderFlux g α a (u (i, j)) (u (i, j + 1)) := by
  rw [d2q5BlendedFluxY_def, d2q5SecondOrderDeltaFluxY_of_eq_maxwellian, smul_zero, add_zero,
    d2q5MacroOfDist_maxwellian, d2q5MacroOfDist_maxwellian]

/-- Prescribed moment vector `[u_{i,j}^{n+1}, v_1^{n+1}, v_2^{n+1}, w_1^{n+1}, w_2^{n+1}]` of
the flux-limited blended scheme (Section 3.2, lines 480–494). -/
def d2q5BlendedMoments (f g : E → E) (α a dt dx : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : Fin 5 → E :=
  let u := d2q5MacroOfDist uDist; let M := d2q5Maxwellian f g α a
  ![u (i, j) - (dt / dx) •
      ((d2q5BlendedFluxX f α a θx uDist i j - d2q5BlendedFluxX f α a θx uDist (i - 1) j) +
        (d2q5BlendedFluxY g α a θy uDist i j - d2q5BlendedFluxY g α a θy uDist i (j - 1))),
    M 0 (u (i - 1, j)) - M 1 (u (i + 1, j)) + θx (i - 1, j) •
      (M 0 (u (i - 1, j)) - uDist 0 (i - 1, j)) - θx (i, j) •
      (M 1 (u (i + 1, j)) - uDist 1 (i + 1, j)),
    M 2 (u (i, j - 1)) - M 3 (u (i, j + 1)) + θy (i, j - 1) •
      (M 2 (u (i, j - 1)) - uDist 2 (i, j - 1)) - θy (i, j) •
      (M 3 (u (i, j + 1)) - uDist 3 (i, j + 1)),
    M 0 (u (i - 1, j)) + M 1 (u (i + 1, j)) + θx (i - 1, j) •
      (M 0 (u (i - 1, j)) - uDist 0 (i - 1, j)) + θx (i, j) •
      (M 1 (u (i + 1, j)) - uDist 1 (i + 1, j)),
    M 2 (u (i, j - 1)) + M 3 (u (i, j + 1)) + θy (i, j - 1) •
      (M 2 (u (i, j - 1)) - uDist 2 (i, j - 1)) + θy (i, j) •
      (M 3 (u (i, j + 1)) - uDist 3 (i, j + 1))]

theorem d2q5BlendedMoments_def (f g : E → E) (α a dt dx : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    let u := d2q5MacroOfDist uDist; let M := d2q5Maxwellian f g α a
    d2q5BlendedMoments f g α a dt dx θx θy uDist i j =
      ![u (i, j) - (dt / dx) •
          ((d2q5BlendedFluxX f α a θx uDist i j - d2q5BlendedFluxX f α a θx uDist (i - 1) j) +
            (d2q5BlendedFluxY g α a θy uDist i j - d2q5BlendedFluxY g α a θy uDist i (j - 1))),
        M 0 (u (i - 1, j)) - M 1 (u (i + 1, j)) + θx (i - 1, j) •
          (M 0 (u (i - 1, j)) - uDist 0 (i - 1, j)) - θx (i, j) •
          (M 1 (u (i + 1, j)) - uDist 1 (i + 1, j)),
        M 2 (u (i, j - 1)) - M 3 (u (i, j + 1)) + θy (i, j - 1) •
          (M 2 (u (i, j - 1)) - uDist 2 (i, j - 1)) - θy (i, j) •
          (M 3 (u (i, j + 1)) - uDist 3 (i, j + 1)),
        M 0 (u (i - 1, j)) + M 1 (u (i + 1, j)) + θx (i - 1, j) •
          (M 0 (u (i - 1, j)) - uDist 0 (i - 1, j)) + θx (i, j) •
          (M 1 (u (i + 1, j)) - uDist 1 (i + 1, j)),
        M 2 (u (i, j - 1)) + M 3 (u (i, j + 1)) + θy (i, j - 1) •
          (M 2 (u (i, j - 1)) - uDist 2 (i, j - 1)) + θy (i, j) •
          (M 3 (u (i, j + 1)) - uDist 3 (i, j + 1))] := rfl

/-- Flux-limited blended D2Q5 kinetic distribution update
(`\label{eq:blending_u1}`–`\label{eq:blending_u5}`). -/
def d2q5BlendedStep (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (k : Fin 5) (i j : ℤ) : E :=
  let u := d2q5MacroOfDist uDist; let M := d2q5Maxwellian f g α a
  match k with
  | 0 => M 0 (u (i - 1, j)) + θx (i - 1, j) • (M 0 (u (i - 1, j)) - uDist 0 (i - 1, j))
  | 1 => M 1 (u (i + 1, j)) + θx (i, j) • (M 1 (u (i + 1, j)) - uDist 1 (i + 1, j))
  | 2 => M 2 (u (i, j - 1)) + θy (i, j - 1) • (M 2 (u (i, j - 1)) - uDist 2 (i, j - 1))
  | 3 => M 3 (u (i, j + 1)) + θy (i, j) • (M 3 (u (i, j + 1)) - uDist 3 (i, j + 1))
  | 4 => M 4 (u (i, j)) - θx (i - 1, j) • (M 1 (u (i, j)) - uDist 1 (i, j)) -
      θx (i, j) • (M 0 (u (i, j)) - uDist 0 (i, j)) - θy (i, j - 1) •
      (M 3 (u (i, j)) - uDist 3 (i, j)) - θy (i, j) • (M 2 (u (i, j)) - uDist 2 (i, j))

theorem d2q5BlendedStep_def (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    let u := d2q5MacroOfDist uDist; let M := d2q5Maxwellian f g α a
    d2q5BlendedStep f g α a θx θy uDist k i j =
      match k with
      | 0 => M 0 (u (i - 1, j)) + θx (i - 1, j) • (M 0 (u (i - 1, j)) - uDist 0 (i - 1, j))
      | 1 => M 1 (u (i + 1, j)) + θx (i, j) • (M 1 (u (i + 1, j)) - uDist 1 (i + 1, j))
      | 2 => M 2 (u (i, j - 1)) + θy (i, j - 1) • (M 2 (u (i, j - 1)) - uDist 2 (i, j - 1))
      | 3 => M 3 (u (i, j + 1)) + θy (i, j) • (M 3 (u (i, j + 1)) - uDist 3 (i, j + 1))
      | 4 => M 4 (u (i, j)) - θx (i - 1, j) • (M 1 (u (i, j)) - uDist 1 (i, j)) -
          θx (i, j) • (M 0 (u (i, j)) - uDist 0 (i, j)) - θy (i, j - 1) •
          (M 3 (u (i, j)) - uDist 3 (i, j)) - θy (i, j) • (M 2 (u (i, j)) - uDist 2 (i, j)) := rfl

@[simp, grind =] theorem d2q5BlendedStep_zero (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedStep f g α a θx θy uDist 0 i j =
    d2q5Maxwellian f g α a 0 (d2q5MacroOfDist uDist (i - 1, j)) + θx (i - 1, j) •
      (d2q5Maxwellian f g α a 0 (d2q5MacroOfDist uDist (i - 1, j)) - uDist 0 (i - 1, j)) := rfl

@[simp, grind =] theorem d2q5BlendedStep_one (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedStep f g α a θx θy uDist 1 i j =
    d2q5Maxwellian f g α a 1 (d2q5MacroOfDist uDist (i + 1, j)) + θx (i, j) •
      (d2q5Maxwellian f g α a 1 (d2q5MacroOfDist uDist (i + 1, j)) - uDist 1 (i + 1, j)) := rfl

@[simp, grind =] theorem d2q5BlendedStep_two (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedStep f g α a θx θy uDist 2 i j =
    d2q5Maxwellian f g α a 2 (d2q5MacroOfDist uDist (i, j - 1)) + θy (i, j - 1) •
      (d2q5Maxwellian f g α a 2 (d2q5MacroOfDist uDist (i, j - 1)) - uDist 2 (i, j - 1)) := rfl

@[simp, grind =] theorem d2q5BlendedStep_three (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedStep f g α a θx θy uDist 3 i j =
    d2q5Maxwellian f g α a 3 (d2q5MacroOfDist uDist (i, j + 1)) + θy (i, j) •
      (d2q5Maxwellian f g α a 3 (d2q5MacroOfDist uDist (i, j + 1)) - uDist 3 (i, j + 1)) := rfl

@[simp, grind =] theorem d2q5BlendedStep_four (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedStep f g α a θx θy uDist 4 i j =
    d2q5Maxwellian f g α a 4 (d2q5MacroOfDist uDist (i, j)) -
      θx (i - 1, j) • (d2q5Maxwellian f g α a 1 (d2q5MacroOfDist uDist (i, j)) - uDist 1 (i, j)) -
      θx (i, j) • (d2q5Maxwellian f g α a 0 (d2q5MacroOfDist uDist (i, j)) - uDist 0 (i, j)) -
      θy (i, j - 1) • (d2q5Maxwellian f g α a 3 (d2q5MacroOfDist uDist (i, j)) - uDist 3 (i, j)) -
      θy (i, j) • (d2q5Maxwellian f g α a 2 (d2q5MacroOfDist uDist (i, j)) - uDist 2 (i, j)) := rfl

@[simp] theorem d2q5BlendedStep_zero_limiter (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (k : Fin 5) (i j : ℤ) :
    d2q5BlendedStep f g α a 0 0 uDist k i j =
      d2q5FirstOrderStep f g α a (d2q5MacroOfDist uDist) k i j := by fin_cases k <;> simp

@[simp] theorem d2q5BlendedStep_one_limiter (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (k : Fin 5) (i j : ℤ) :
    d2q5BlendedStep f g α a 1 1 uDist k i j = d2q5SecondOrderStep f g α a uDist k i j := by
  have h4 : uDist 4 (i, j) = d2q5MacroOfDist uDist (i, j) -
      (uDist 0 (i, j) + uDist 1 (i, j) + uDist 2 (i, j) + uDist 3 (i, j)) := by
    rw [d2q5MacroOfDist_def, Fin.sum_univ_five]; module
  fin_cases k
  · simp [d2q5BlendedStep_zero, d2q5SecondOrderStep_zero]; module
  · simp [d2q5BlendedStep_one, d2q5SecondOrderStep_one]; module
  · simp [d2q5BlendedStep_two, d2q5SecondOrderStep_two]; module
  · simp [d2q5BlendedStep_three, d2q5SecondOrderStep_three]; module
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5BlendedStep_four, d2q5SecondOrderStep_four,
      d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two, d2q5Maxwellian_three,
      d2q5Maxwellian_four, Pi.one_apply, one_smul]
    rw [h4]; module

theorem d2q5BlendedStep_of_eq_maxwellian (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (u : ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5BlendedStep f g α a θx θy (fun l p ↦ d2q5Maxwellian f g α a l (u p)) k i j =
      d2q5FirstOrderStep f g α a u k i j := by
  fin_cases k <;> simp [d2q5MacroOfDist_maxwellian]

/-- Macroscopic conserved-variable update of the flux-limited blended D2Q5 scheme. -/
def d2q5BlendedMacroStep (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : E :=
  ∑ k : Fin 5, d2q5BlendedStep f g α a θx θy uDist k i j

theorem d2q5BlendedMacroStep_def (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedMacroStep f g α a θx θy uDist i j =
    ∑ k : Fin 5, d2q5BlendedStep f g α a θx θy uDist k i j := rfl

theorem d2q5BlendedMacroStep_eq_sum (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5BlendedMacroStep f g α a θx θy uDist i j =
      d2q5BlendedStep f g α a θx θy uDist 0 i j + d2q5BlendedStep f g α a θx θy uDist 1 i j +
        d2q5BlendedStep f g α a θx θy uDist 2 i j + d2q5BlendedStep f g α a θx θy uDist 3 i j +
        d2q5BlendedStep f g α a θx θy uDist 4 i j := by
  rw [d2q5BlendedMacroStep_def, Fin.sum_univ_five]

@[simp] theorem d2q5BlendedMacroStep_zero_limiter (f g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5BlendedMacroStep f g α a 0 0 uDist i j =
      d2q5FirstOrderMacroStep f g α a (d2q5MacroOfDist uDist) i j := by
  simp [d2q5BlendedMacroStep_def, d2q5FirstOrderMacroStep_def]

@[simp] theorem d2q5BlendedMacroStep_one_limiter (f g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5BlendedMacroStep f g α a 1 1 uDist i j = d2q5SecondOrderMacroStep f g α a uDist i j := by
  simp [d2q5BlendedMacroStep_def, d2q5SecondOrderMacroStep_def]

theorem d2q5BlendedMacroStep_of_eq_maxwellian (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5BlendedMacroStep f g α a θx θy (fun l p ↦ d2q5Maxwellian f g α a l (u p)) i j =
      d2q5FirstOrderMacroStep f g α a u i j := by
  rw [d2q5BlendedMacroStep_def, d2q5FirstOrderMacroStep_def]
  simp_rw [d2q5BlendedStep_of_eq_maxwellian]

@[simp] theorem d2q5BlendedMacroStep_const_maxwellian (f g : E → E) (α a : ℝ)
    (θx θy : ℤ × ℤ → ℝ) (c : E) (i j : ℤ) :
    d2q5BlendedMacroStep f g α a θx θy (fun l _ ↦ d2q5Maxwellian f g α a l c) i j = c := by
  rw [d2q5BlendedMacroStep_of_eq_maxwellian, d2q5FirstOrderMacroStep_const]

/-- Memory-saving $u_5$-free macroscopic update (`\label{eq:blending_u}`), referencing only
`u` and the four streaming populations `uDistFour : Fin 4 → ℤ × ℤ → E` (zero dependence on
`u_5` or `M_5`). -/
def d2q5BlendedMacroStepReduced (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ) (u : ℤ × ℤ → E)
    (uDistFour : Fin 4 → ℤ × ℤ → E) (i j : ℤ) : E :=
  let M := d2q5Maxwellian f g α a
  (M 0 (u (i - 1, j)) + θx (i - 1, j) • (M 0 (u (i - 1, j)) - uDistFour 0 (i - 1, j))) +
    (M 1 (u (i + 1, j)) + θx (i, j) • (M 1 (u (i + 1, j)) - uDistFour 1 (i + 1, j))) +
    (M 2 (u (i, j - 1)) + θy (i, j - 1) • (M 2 (u (i, j - 1)) - uDistFour 2 (i, j - 1))) +
    (M 3 (u (i, j + 1)) + θy (i, j) • (M 3 (u (i, j + 1)) - uDistFour 3 (i, j + 1))) +
    α • u (i, j) - θx (i - 1, j) • (M 1 (u (i, j)) - uDistFour 1 (i, j)) -
    θx (i, j) • (M 0 (u (i, j)) - uDistFour 0 (i, j)) -
    θy (i, j - 1) • (M 3 (u (i, j)) - uDistFour 3 (i, j)) -
    θy (i, j) • (M 2 (u (i, j)) - uDistFour 2 (i, j))

theorem d2q5BlendedMacroStepReduced_def (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (u : ℤ × ℤ → E) (uDistFour : Fin 4 → ℤ × ℤ → E) (i j : ℤ) :
    let M := d2q5Maxwellian f g α a
    d2q5BlendedMacroStepReduced f g α a θx θy u uDistFour i j =
      (M 0 (u (i - 1, j)) + θx (i - 1, j) • (M 0 (u (i - 1, j)) - uDistFour 0 (i - 1, j))) +
        (M 1 (u (i + 1, j)) + θx (i, j) • (M 1 (u (i + 1, j)) - uDistFour 1 (i + 1, j))) +
        (M 2 (u (i, j - 1)) + θy (i, j - 1) • (M 2 (u (i, j - 1)) - uDistFour 2 (i, j - 1))) +
        (M 3 (u (i, j + 1)) + θy (i, j) • (M 3 (u (i, j + 1)) - uDistFour 3 (i, j + 1))) +
        α • u (i, j) - θx (i - 1, j) • (M 1 (u (i, j)) - uDistFour 1 (i, j)) -
        θx (i, j) • (M 0 (u (i, j)) - uDistFour 0 (i, j)) -
        θy (i, j - 1) • (M 3 (u (i, j)) - uDistFour 3 (i, j)) -
        θy (i, j) • (M 2 (u (i, j)) - uDistFour 2 (i, j)) := rfl

/-- Exact equivalence between `d2q5BlendedMacroStep` and the $u_5$-free form
`d2q5BlendedMacroStepReduced` (`\label{eq:blending_u}`). -/
theorem d2q5BlendedMacroStep_eq_reduced (f g : E → E) (α a : ℝ) (θx θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedMacroStep f g α a θx θy uDist i j =
    d2q5BlendedMacroStepReduced f g α a θx θy (d2q5MacroOfDist uDist)
      (fun k ↦ uDist k.castSucc) i j := by
  rw [d2q5BlendedMacroStep_eq_sum, d2q5BlendedMacroStepReduced_def]
  simp only [d2q5BlendedStep_zero, d2q5BlendedStep_one, d2q5BlendedStep_two,
    d2q5BlendedStep_three, d2q5BlendedStep_four, d2q5Maxwellian_four]
  have h0 : (0 : Fin 4).castSucc = 0 := rfl; have h1 : (1 : Fin 4).castSucc = 1 := rfl
  have h2 : (2 : Fin 4).castSucc = 2 := rfl; have h3 : (3 : Fin 4).castSucc = 3 := rfl
  simp only [h0, h1, h2, h3]; module

/-- **Direct `a⁻¹` finite-volume form** of `d2q5BlendedMacroStep` for any `a ≠ 0`. -/
theorem d2q5BlendedMacroStep_eq_fv_inv (f g : E → E) (α : ℝ) {a : ℝ} (ha : a ≠ 0)
    (θx θy : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5BlendedMacroStep f g α a θx θy uDist i j =
      d2q5MacroOfDist uDist (i, j) - a⁻¹ •
        ((d2q5BlendedFluxX f α a θx uDist i j - d2q5BlendedFluxX f α a θx uDist (i - 1) j) +
          (d2q5BlendedFluxY g α a θy uDist i j - d2q5BlendedFluxY g α a θy uDist i (j - 1))) := by
  have h1 := d2q5FirstOrderMacroStep_eq_fv f g α ha ha (one_mul a) (d2q5MacroOfDist uDist) i j
  rw [one_div] at h1
  have hinv : ∀ (θ : ℝ) (v : E), a⁻¹ • (θ • (a • v)) = θ • v := fun θ v ↦ by
    rw [smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ ha, one_mul]
  have hdiff : d2q5BlendedMacroStep f g α a θx θy uDist i j =
      d2q5FirstOrderMacroStep f g α a (d2q5MacroOfDist uDist) i j - a⁻¹ •
        ((θx (i, j) • d2q5SecondOrderDeltaFluxX f α a uDist i j -
            θx (i - 1, j) • d2q5SecondOrderDeltaFluxX f α a uDist (i - 1) j) +
          (θy (i, j) • d2q5SecondOrderDeltaFluxY g α a uDist i j -
            θy (i, j - 1) • d2q5SecondOrderDeltaFluxY g α a uDist i (j - 1))) := by
    rw [d2q5BlendedMacroStep_eq_sum, d2q5FirstOrderMacroStep_eq_sum, d2q5SecondOrderDeltaFluxX_def,
      d2q5SecondOrderDeltaFluxX_def, d2q5SecondOrderDeltaFluxY_def, d2q5SecondOrderDeltaFluxY_def]
    simp only [d2q5BlendedStep_zero, d2q5BlendedStep_one, d2q5BlendedStep_two,
      d2q5BlendedStep_three, d2q5BlendedStep_four, d2q5Maxwellian_zero, d2q5Maxwellian_one,
      d2q5Maxwellian_two, d2q5Maxwellian_three, d2q5Maxwellian_four, sub_add_cancel, smul_add,
      smul_sub, hinv]
    module
  rw [hdiff, h1, d2q5BlendedFluxX_def, d2q5BlendedFluxX_def, d2q5BlendedFluxY_def,
    d2q5BlendedFluxY_def]
  simp only [sub_add_cancel]; module

/-- **Finite-volume equivalence** of `d2q5BlendedMacroStep` under exact streaming
`dt * a = dx` (`a ≠ 0`, `dx ≠ 0`). -/
theorem d2q5BlendedMacroStep_eq_fv (f g : E → E) (α : ℝ) {a dt dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0)
    (hstream : dt * a = dx) (θx θy : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5BlendedMacroStep f g α a θx θy uDist i j =
      d2q5MacroOfDist uDist (i, j) - (dt / dx) •
        ((d2q5BlendedFluxX f α a θx uDist i j - d2q5BlendedFluxX f α a θx uDist (i - 1) j) +
          (d2q5BlendedFluxY g α a θy uDist i j - d2q5BlendedFluxY g α a θy uDist i (j - 1))) := by
  have hdt_dx : dt / dx = a⁻¹ := by
    rw [← hstream, div_mul_cancel_left₀]
    intro h0; rw [h0, zero_mul] at hstream; exact hdx hstream.symm
  rw [hdt_dx]; exact d2q5BlendedMacroStep_eq_fv_inv f g α ha θx θy uDist i j

/-- **Exact 2D discrete conservation law** over any finite rectangle
`Icc iMin iMax ×ˢ Icc jMin jMax` (`iMin ≤ iMax`, `jMin ≤ jMax`) for the flux-limited blended
scheme with arbitrary interface limiters `θx, θy`. -/
theorem sum_Icc_d2q5BlendedMacroStep (f g : E → E) (α : ℝ) {a dt dx : ℝ} (ha : a ≠ 0)
    (hdx : dx ≠ 0) (hstream : dt * a = dx) (θx θy : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax) (hj : jMin ≤ jMax) :
    ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        d2q5BlendedMacroStep f g α a θx θy uDist i j =
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, d2q5MacroOfDist uDist (i, j)) -
        (dt / dx) •
          ((∑ j ∈ Finset.Icc jMin jMax, (d2q5BlendedFluxX f α a θx uDist iMax j -
              d2q5BlendedFluxX f α a θx uDist (iMin - 1) j)) +
            (∑ i ∈ Finset.Icc iMin iMax, (d2q5BlendedFluxY g α a θy uDist i jMax -
              d2q5BlendedFluxY g α a θy uDist i (jMin - 1)))) := by
  simp_rw [d2q5BlendedMacroStep_eq_fv f g α ha hdx hstream θx θy uDist, Finset.sum_sub_distrib,
    ← Finset.smul_sum, Finset.sum_add_distrib]
  have hx : ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        (d2q5BlendedFluxX f α a θx uDist i j - d2q5BlendedFluxX f α a θx uDist (i - 1) j) =
      ∑ j ∈ Finset.Icc jMin jMax, (d2q5BlendedFluxX f α a θx uDist iMax j -
          d2q5BlendedFluxX f α a θx uDist (iMin - 1) j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int
      (fun i ↦ d2q5BlendedFluxX f α a θx uDist i j) hi
  have hy : ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        (d2q5BlendedFluxY g α a θy uDist i j - d2q5BlendedFluxY g α a θy uDist i (j - 1)) =
      ∑ i ∈ Finset.Icc iMin iMax, (d2q5BlendedFluxY g α a θy uDist i jMax -
          d2q5BlendedFluxY g α a θy uDist i (jMin - 1)) :=
    Finset.sum_congr rfl fun i _ ↦ NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int
      (fun j ↦ d2q5BlendedFluxY g α a θy uDist i j) hj
  rw [hx, hy]; simp only [Finset.sum_sub_distrib]

/-- **Moment-space equivalence (forward)** (Section 3.2): under exact streaming `dt * a = dx`
(`a ≠ 0`, `dx ≠ 0`), applying `d2q5MomEquiv E` to `d2q5BlendedStep` yields `d2q5BlendedMoments`. -/
theorem d2q5MomEquiv_blendedStep (f g : E → E) (α : ℝ) {a dt dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0)
    (hstream : dt * a = dx) (θx θy : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5MomEquiv E (fun k ↦ d2q5BlendedStep f g α a θx θy uDist k i j) =
      d2q5BlendedMoments f g α a dt dx θx θy uDist i j := by
  rw [d2q5MomEquiv_apply, d2q5BlendedMoments_def]; ext k; fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, d2q5MomApply_zero, Matrix.cons_val_zero]
    rw [← Fin.sum_univ_five (f := fun l ↦ d2q5BlendedStep f g α a θx θy uDist l i j),
      ← d2q5BlendedMacroStep_def, d2q5BlendedMacroStep_eq_fv f g α ha hdx hstream]
  · simp only [Fin.mk_one, Fin.isValue, d2q5MomApply_one, d2q5BlendedStep_zero,
      d2q5BlendedStep_one, Matrix.cons_val_one, Matrix.cons_val_zero]; module
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5MomApply_two, d2q5BlendedStep_two,
      d2q5BlendedStep_three, Matrix.cons_val]; module
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5MomApply_three, d2q5BlendedStep_zero,
      d2q5BlendedStep_one, Matrix.cons_val]; module
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5MomApply_four, d2q5BlendedStep_two,
      d2q5BlendedStep_three, Matrix.cons_val]; module

/-- **Moment-space equivalence (inverse)** (Section 3.2, `\label{eq:blending_u1}`–
`\label{eq:blending_u5}`): under `dt * a = dx` (`a ≠ 0`, `dx ≠ 0`), applying
`(d2q5MomEquiv E).symm` to `d2q5BlendedMoments` recovers `d2q5BlendedStep`. -/
theorem d2q5MomEquiv_symm_blendedMoments (f g : E → E) (α : ℝ) {a dt dx : ℝ} (ha : a ≠ 0)
    (hdx : dx ≠ 0) (hstream : dt * a = dx) (θx θy : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (i j : ℤ) : (d2q5MomEquiv E).symm (d2q5BlendedMoments f g α a dt dx θx θy uDist i j) =
      fun k ↦ d2q5BlendedStep f g α a θx θy uDist k i j :=
  ((d2q5MomEquiv E).symm_apply_eq).mpr
    (d2q5MomEquiv_blendedStep f g α ha hdx hstream θx θy uDist i j).symm

end MomentSpaceBlendedScheme

/-! ### 3. Convex Decomposition (`\label{eq:convex_decomposition_blending}`) -/

section ConvexDecompositionBlended

/-- Effective interface wave speed $\kappa = a (1 - \alpha) / 2$ appearing in the D2Q5
intermediate states (`\label{eq:convex_decomposition_blending}`). -/
def d2q5Kappa (α a : ℝ) : ℝ := a * (1 - α) / 2

theorem d2q5Kappa_def (α a : ℝ) : d2q5Kappa α a = a * (1 - α) / 2 := rfl

theorem d2q5Kappa_pos {α a : ℝ} (ha : 0 < a) (hα : α < 1) : 0 < d2q5Kappa α a := by
  rw [d2q5Kappa_def]; have h1α : 0 < 1 - α := sub_pos.mpr hα; positivity

theorem d2q5Kappa_ne_zero {α a : ℝ} (ha : a ≠ 0) (hα : α ≠ 1) : d2q5Kappa α a ≠ 0 := by
  rw [d2q5Kappa_def]; exact div_ne_zero (mul_ne_zero ha (sub_ne_zero.mpr hα.symm)) two_ne_zero

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Horizontal 1D intermediate state
$\mathbf{u}^*_{i+1/2,j} = \frac{1}{2}(\mathbf{u}_{i+1,j} + \mathbf{u}_{i,j}) -
\frac{1}{a(1-\alpha)}(\mathbf{f}(\mathbf{u}_{i+1,j}) - \mathbf{f}(\mathbf{u}_{i,j}))$. -/
def d2q5StarStateX (f : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) : E :=
  (1 / 2 : ℝ) • (u (i + 1, j) + u (i, j)) - (1 / (a * (1 - α))) • (f (u (i + 1, j)) - f (u (i, j)))

/-- Vertical 1D intermediate state
$\mathbf{u}^*_{i,j+1/2} = \frac{1}{2}(\mathbf{u}_{i,j+1} + \mathbf{u}_{i,j}) -
\frac{1}{a(1-\alpha)}(\mathbf{g}(\mathbf{u}_{i,j+1}) - \mathbf{g}(\mathbf{u}_{i,j}))$. -/
def d2q5StarStateY (g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) : E :=
  (1 / 2 : ℝ) • (u (i, j + 1) + u (i, j)) - (1 / (a * (1 - α))) • (g (u (i, j + 1)) - g (u (i, j)))

theorem d2q5StarStateX_def (f : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5StarStateX f α a u i j = (1 / 2 : ℝ) • (u (i + 1, j) + u (i, j)) -
      (1 / (a * (1 - α))) • (f (u (i + 1, j)) - f (u (i, j))) := rfl

theorem d2q5StarStateY_def (g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5StarStateY g α a u i j = (1 / 2 : ℝ) • (u (i, j + 1) + u (i, j)) -
      (1 / (a * (1 - α))) • (g (u (i, j + 1)) - g (u (i, j))) := rfl

@[simp] theorem d2q5StarStateX_eq_d2q5IntermState (f : E → E) (α a : ℝ) (u : ℤ × ℤ → E)
    (i j : ℤ) :
    d2q5StarStateX f α a u i j = d2q5IntermState f (d2q5Kappa α a) (u (i, j)) (u (i + 1, j)) := by
  rw [d2q5StarStateX_def, d2q5IntermState_def, d2q5Kappa_def,
    show 2 * (a * (1 - α) / 2) = a * (1 - α) by ring, add_comm (u (i + 1, j)) (u (i, j))]

@[simp] theorem d2q5StarStateY_eq_d2q5IntermState (g : E → E) (α a : ℝ) (u : ℤ × ℤ → E)
    (i j : ℤ) :
    d2q5StarStateY g α a u i j = d2q5IntermState g (d2q5Kappa α a) (u (i, j)) (u (i, j + 1)) := by
  rw [d2q5StarStateY_def, d2q5IntermState_def, d2q5Kappa_def,
    show 2 * (a * (1 - α) / 2) = a * (1 - α) by ring, add_comm (u (i, j + 1)) (u (i, j))]

theorem d2q5StarStateX_self (f : E → E) (α a : ℝ) (c : E) (i j : ℤ) :
    d2q5StarStateX f α a (fun _ ↦ c) i j = c := by simp

theorem d2q5StarStateY_self (g : E → E) (α a : ℝ) (c : E) (i j : ℤ) :
    d2q5StarStateY g α a (fun _ ↦ c) i j = c := by simp

theorem d2q5StarStateX_eulerFlux_eq_eulerRusanovState {d : ℕ} (γ α a : ℝ)
    (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (i j : ℤ) (h : Fin d) :
    d2q5StarStateX (CompressibleEuler.eulerFlux γ h) α a u i j =
      CompressibleEuler.eulerRusanovState γ (d2q5Kappa α a) h (u (i, j)) (u (i + 1, j)) := by simp

theorem d2q5StarStateY_eulerFlux_eq_eulerRusanovState {d : ℕ} (γ α a : ℝ)
    (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin d) × ℝ) (i j : ℤ) (h : Fin d) :
    d2q5StarStateY (CompressibleEuler.eulerFlux γ h) α a u i j =
      CompressibleEuler.eulerRusanovState γ (d2q5Kappa α a) h (u (i, j)) (u (i, j + 1)) := by simp

/-- Right-interface flux-limited sub-state $\mathbf{u}^{(1)}_{i+1/2,j}$. -/
def d2q5BlendedSubStateX1 (f : E → E) (α a : ℝ) (θx : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (i j : ℤ) : E :=
  d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j -
    (θx (i, j) / d2q5Kappa α a) • d2q5SecondOrderDeltaFluxX f α a uDist i j

/-- Left-interface flux-limited sub-state $\mathbf{u}^{(2)}_{i+1/2,j}$ (evaluated at
`(i - 1, j)` in cell `(i, j)`'s convex decomposition). -/
def d2q5BlendedSubStateX2 (f : E → E) (α a : ℝ) (θx : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (i j : ℤ) : E :=
  d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j +
    (θx (i, j) / d2q5Kappa α a) • d2q5SecondOrderDeltaFluxX f α a uDist i j

/-- Top-interface flux-limited sub-state $\mathbf{u}^{(3)}_{i,j+1/2}$. -/
def d2q5BlendedSubStateY3 (g : E → E) (α a : ℝ) (θy : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (i j : ℤ) : E :=
  d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j -
    (θy (i, j) / d2q5Kappa α a) • d2q5SecondOrderDeltaFluxY g α a uDist i j

/-- Bottom-interface flux-limited sub-state $\mathbf{u}^{(4)}_{i,j+1/2}$ (evaluated at
`(i, j - 1)` in cell `(i, j)`'s convex decomposition; line 542 typo writes `(3)` twice). -/
def d2q5BlendedSubStateY4 (g : E → E) (α a : ℝ) (θy : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E)
    (i j : ℤ) : E :=
  d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j +
    (θy (i, j) / d2q5Kappa α a) • d2q5SecondOrderDeltaFluxY g α a uDist i j

theorem d2q5BlendedSubStateX1_def (f : E → E) (α a : ℝ) (θx : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedSubStateX1 f α a θx uDist i j =
    d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j -
      (θx (i, j) / d2q5Kappa α a) • d2q5SecondOrderDeltaFluxX f α a uDist i j := rfl

theorem d2q5BlendedSubStateX2_def (f : E → E) (α a : ℝ) (θx : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedSubStateX2 f α a θx uDist i j =
    d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j +
      (θx (i, j) / d2q5Kappa α a) • d2q5SecondOrderDeltaFluxX f α a uDist i j := rfl

theorem d2q5BlendedSubStateY3_def (g : E → E) (α a : ℝ) (θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedSubStateY3 g α a θy uDist i j =
    d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j -
      (θy (i, j) / d2q5Kappa α a) • d2q5SecondOrderDeltaFluxY g α a uDist i j := rfl

theorem d2q5BlendedSubStateY4_def (g : E → E) (α a : ℝ) (θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedSubStateY4 g α a θy uDist i j =
    d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j +
      (θy (i, j) / d2q5Kappa α a) • d2q5SecondOrderDeltaFluxY g α a uDist i j := rfl

@[simp, grind =] theorem d2q5BlendedSubStateX1_zero_limiter (f : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedSubStateX1 f α a 0 uDist i j =
    d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j := by simp [d2q5BlendedSubStateX1_def]

@[simp, grind =] theorem d2q5BlendedSubStateX2_zero_limiter (f : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedSubStateX2 f α a 0 uDist i j =
    d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j := by simp [d2q5BlendedSubStateX2_def]

@[simp, grind =] theorem d2q5BlendedSubStateY3_zero_limiter (g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedSubStateY3 g α a 0 uDist i j =
    d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j := by simp [d2q5BlendedSubStateY3_def]

@[simp, grind =] theorem d2q5BlendedSubStateY4_zero_limiter (g : E → E) (α a : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : d2q5BlendedSubStateY4 g α a 0 uDist i j =
    d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j := by simp [d2q5BlendedSubStateY4_def]

theorem half_add_d2q5BlendedSubStateX1_X2 (f : E → E) (α a : ℝ) (θx : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    (1 / 2 : ℝ) • (d2q5BlendedSubStateX1 f α a θx uDist i j +
      d2q5BlendedSubStateX2 f α a θx uDist i j) =
    d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j := by
  rw [d2q5BlendedSubStateX1_def, d2q5BlendedSubStateX2_def]; module

theorem half_add_d2q5BlendedSubStateY3_Y4 (g : E → E) (α a : ℝ) (θy : ℤ × ℤ → ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    (1 / 2 : ℝ) • (d2q5BlendedSubStateY3 g α a θy uDist i j +
      d2q5BlendedSubStateY4 g α a θy uDist i j) =
    d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j := by
  rw [d2q5BlendedSubStateY3_def, d2q5BlendedSubStateY4_def]; module

/-- **Exact convex-type decomposition of the blended D2Q5 update**
(`\label{eq:convex_decomposition_blending}`): for `α ≠ 1` and `a ≠ 0`, `d2q5BlendedMacroStep`
decomposes as `(2 * α - 1) • u_{i,j} + ((1 - α) / 2) • (u^{(1)} + u^{(2)} + u^{(3)} + u^{(4)})`.
-/
theorem d2q5BlendedMacroStep_eq_convex_decomposition (f g : E → E) {α a : ℝ} (hα1 : α ≠ 1)
    (ha : a ≠ 0) (θx θy : ℤ × ℤ → ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5BlendedMacroStep f g α a θx θy uDist i j =
      (2 * α - 1) • d2q5MacroOfDist uDist (i, j) + ((1 - α) / 2 : ℝ) •
        (d2q5BlendedSubStateX1 f α a θx uDist i j + d2q5BlendedSubStateX2 f α a θx uDist (i - 1) j +
          d2q5BlendedSubStateY3 g α a θy uDist i j +
          d2q5BlendedSubStateY4 g α a θy uDist i (j - 1)) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hscal : ∀ (θ : ℝ) (v : E),
      ((1 - α) / 2 : ℝ) • ((θ / d2q5Kappa α a) • v) = a⁻¹ • (θ • v) := fun θ v ↦ by
    rw [smul_smul, smul_smul, d2q5Kappa_def]; congr 1; field_simp [ha, h1α]
  have hfv := d2q5BlendedMacroStep_eq_fv_inv f g α ha θx θy uDist i j
  have h1 := d2q5FirstOrderMacroStep_eq_fv f g α ha ha (one_mul a) (d2q5MacroOfDist uDist) i j
  rw [one_div] at h1
  have hconv := d2q5FirstOrderMacroStep_eq_interm_convex f g hα1 ha (d2q5MacroOfDist uDist) i j
  dsimp only at hconv; have h1fv := h1.symm.trans hconv
  rw [d2q5BlendedFluxX_def, d2q5BlendedFluxX_def, d2q5BlendedFluxY_def, d2q5BlendedFluxY_def,
    sub_add_cancel, sub_add_cancel] at hfv
  rw [d2q5BlendedSubStateX1_def, d2q5BlendedSubStateX2_def, d2q5BlendedSubStateY3_def,
    d2q5BlendedSubStateY4_def, d2q5StarStateX_eq_d2q5IntermState, d2q5StarStateX_eq_d2q5IntermState,
    d2q5StarStateY_eq_d2q5IntermState, d2q5StarStateY_eq_d2q5IntermState, sub_add_cancel,
    sub_add_cancel]
  simp only [smul_add, smul_sub]; rw [hscal, hscal, hscal, hscal, hfv]
  let u := d2q5MacroOfDist uDist
  let Fx := d2q5FirstOrderFlux f α a; let Gy := d2q5FirstOrderFlux g α a
  have hsplit : u (i, j) - a⁻¹ •
        (((Fx (u (i, j)) (u (i + 1, j)) + θx (i, j) • d2q5SecondOrderDeltaFluxX f α a uDist i j) -
          (Fx (u (i - 1, j)) (u (i, j)) +
            θx (i - 1, j) • d2q5SecondOrderDeltaFluxX f α a uDist (i - 1) j)) +
         ((Gy (u (i, j)) (u (i, j + 1)) + θy (i, j) • d2q5SecondOrderDeltaFluxY g α a uDist i j) -
          (Gy (u (i, j - 1)) (u (i, j)) +
            θy (i, j - 1) • d2q5SecondOrderDeltaFluxY g α a uDist i (j - 1)))) =
      (u (i, j) - a⁻¹ • ((Fx (u (i, j)) (u (i + 1, j)) - Fx (u (i - 1, j)) (u (i, j))) +
          (Gy (u (i, j)) (u (i, j + 1)) - Gy (u (i, j - 1)) (u (i, j))))) -
        a⁻¹ • ((θx (i, j) • d2q5SecondOrderDeltaFluxX f α a uDist i j -
            θx (i - 1, j) • d2q5SecondOrderDeltaFluxX f α a uDist (i - 1) j) +
          (θy (i, j) • d2q5SecondOrderDeltaFluxY g α a uDist i j -
            θy (i, j - 1) • d2q5SecondOrderDeltaFluxY g α a uDist i (j - 1))) := by module
  dsimp only [u, Fx, Gy] at hsplit; rw [hsplit, h1fv, d2q5Kappa_def]; module

/-- **General invariant-domain theorem for the flux-limited blended scheme**: for any convex set
`C`, `1 / 2 ≤ α < 1`, and `a ≠ 0`, if `u_{i,j} ∈ C` and all four flux-limited sub-states
`u^{(1)}_{i+1/2,j}`, `u^{(2)}_{i-1/2,j}`, `u^{(3)}_{i,j+1/2}`, `u^{(4)}_{i,j-1/2}` belong to `C`,
then `d2q5BlendedMacroStep f g α a θx θy uDist i j ∈ C`. -/
theorem d2q5BlendedMacroStep_mem_convex {C : Set E} (hC : Convex ℝ C) (f g : E → E) {α a : ℝ}
    (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (ha : a ≠ 0) (θx θy : ℤ × ℤ → ℝ)
    {uDist : Fin 5 → ℤ × ℤ → E} {i j : ℤ} (hc : d2q5MacroOfDist uDist (i, j) ∈ C)
    (hxR : d2q5BlendedSubStateX1 f α a θx uDist i j ∈ C)
    (hxL : d2q5BlendedSubStateX2 f α a θx uDist (i - 1) j ∈ C)
    (hyU : d2q5BlendedSubStateY3 g α a θy uDist i j ∈ C)
    (hyD : d2q5BlendedSubStateY4 g α a θy uDist i (j - 1) ∈ C) :
    d2q5BlendedMacroStep f g α a θx θy uDist i j ∈ C := by
  rw [d2q5BlendedMacroStep_eq_convex_decomposition f g hαhi.ne ha θx θy uDist i j]
  have h12 : (1 / 2 : ℝ) • d2q5BlendedSubStateX1 f α a θx uDist i j +
      (1 / 2 : ℝ) • d2q5BlendedSubStateX2 f α a θx uDist (i - 1) j ∈ C :=
    hC hxR hxL (by norm_num) (by norm_num) (by norm_num)
  have h34 : (1 / 2 : ℝ) • d2q5BlendedSubStateY3 g α a θy uDist i j +
      (1 / 2 : ℝ) • d2q5BlendedSubStateY4 g α a θy uDist i (j - 1) ∈ C :=
    hC hyU hyD (by norm_num) (by norm_num) (by norm_num)
  have havg : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • d2q5BlendedSubStateX1 f α a θx uDist i j +
        (1 / 2 : ℝ) • d2q5BlendedSubStateX2 f α a θx uDist (i - 1) j) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • d2q5BlendedSubStateY3 g α a θy uDist i j +
        (1 / 2 : ℝ) • d2q5BlendedSubStateY4 g α a θy uDist i (j - 1)) ∈ C :=
    hC h12 h34 (by norm_num) (by norm_num) (by norm_num)
  have hcomb := hC hc havg (by linarith : 0 ≤ 2 * α - 1) (by linarith : 0 ≤ 2 * (1 - α)) (by ring)
  convert hcomb using 1; module

end ConvexDecompositionBlended

/-! ### 4. Active Non-Vacuity Witness on 2D Compressible Euler -/

section EulerNonVacuityWitness

private def witnessCoeff (p : ℤ × ℤ) (k : Fin 5) : ℝ :=
  if p = (-1, 0) then ![9 / 10, 1 / 40, 1 / 40, 1 / 40, 1 / 40] k
  else if p = (1, 0) then ![1 / 40, 9 / 10, 1 / 40, 1 / 40, 1 / 40] k
  else if p = (0, -1) then ![1 / 40, 1 / 40, 9 / 10, 1 / 40, 1 / 40] k
  else if p = (0, 1) then ![1 / 40, 1 / 40, 1 / 40, 9 / 10, 1 / 40] k
  else if p = (0, 0) then ![1 / 40, 1 / 40, 1 / 40, 1 / 40, 9 / 10] k else 1 / 5

private lemma mem_eulerAdmissibleSet_sub_witness (j : Fin 2) {c : ℝ} (hc : c ^ 2 = 1 / 324) :
    ((1 / 8 : ℝ), c • EuclideanSpace.single j (1 : ℝ), (1 / 8 : ℝ)) ∈
      CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]
  have hnorm : ‖c • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 / 324 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; fin_cases j <;> simp [PiLp.smul_apply, hc]
  rw [hnorm]; norm_num

private lemma mem_eulerAdmissibleSet_blendedSub_calc (j : Fin 2)
    (u0 : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (hu0 : u0 = (1, 0, 1)) (s c1 c2 : ℝ)
    (hs : s = 1 ∨ s = -1) (hc : s * (c2 - c1) = -7 / 8) :
    u0 + s • (((1 / 4 : ℝ) / 3) • ((12 : ℝ) • ((((1 - 1 / 2 : ℝ) / 4) • u0 +
        (2 * 12 : ℝ)⁻¹ • (0, (2 / 3 : ℝ) • EuclideanSpace.single j (1 : ℝ), 0) - c1 • u0) -
      (((1 - 1 / 2 : ℝ) / 4) • u0 -
        (2 * 12 : ℝ)⁻¹ • (0, (2 / 3 : ℝ) • EuclideanSpace.single j (1 : ℝ), 0)) + c2 • u0))) ∈
      CompressibleEuler.eulerAdmissibleSet 2 := by
  subst hu0
  have heq : ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) +
      s • (((1 / 4 : ℝ) / 3) • ((12 : ℝ) • ((((1 - 1 / 2 : ℝ) / 4) •
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) +
        (2 * 12 : ℝ)⁻¹ • (0, (2 / 3 : ℝ) • EuclideanSpace.single j (1 : ℝ), 0) -
        c1 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))) -
      (((1 - 1 / 2 : ℝ) / 4) • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) -
        (2 * 12 : ℝ)⁻¹ • (0, (2 / 3 : ℝ) • EuclideanSpace.single j (1 : ℝ), 0)) +
      c2 • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))))) =
      ((1 / 8 : ℝ), (s / 18 : ℝ) • EuclideanSpace.single j (1 : ℝ), (1 / 8 : ℝ)) := by
    refine Prod.ext (by simp; linarith) (Prod.ext ?_ (by simp; linarith))
    ext i; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [heq]; apply mem_eulerAdmissibleSet_sub_witness j; rcases hs with rfl | rfl <;> norm_num

/-- **Active 2D Euler non-vacuity witness**: on the oscillatory 2D Euler configuration of
`d2q5SecondOrder_nonAdmissible_witness` (`γ = 5 / 3`, `α = 1 / 2`, `a = 12`), the unblended
second-order choice `θ = 1` exits `eulerAdmissibleSet 2` with density `-5 / 2`, whereas the
active strictly positive blending parameter `θ = 1 / 4` (`0 < 1 / 4 < 1`) keeps all four
flux-limited sub-states and `d2q5BlendedMacroStep` inside `eulerAdmissibleSet 2`. -/
theorem d2q5Blended_euler_admissible_witness :
    let γ : ℝ := 5 / 3
    let u0 : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, 0, 1)
    let uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := fun k p ↦
      (if p = (-1, 0) then ![9 / 10, 1 / 40, 1 / 40, 1 / 40, 1 / 40] k
        else if p = (1, 0) then ![1 / 40, 9 / 10, 1 / 40, 1 / 40, 1 / 40] k
        else if p = (0, -1) then ![1 / 40, 1 / 40, 9 / 10, 1 / 40, 1 / 40] k
        else if p = (0, 1) then ![1 / 40, 1 / 40, 1 / 40, 9 / 10, 1 / 40] k
        else if p = (0, 0) then ![1 / 40, 1 / 40, 1 / 40, 1 / 40, 9 / 10] k
        else (1 / 5 : ℝ)) • u0
    let θx : ℤ × ℤ → ℝ := fun _ ↦ 1 / 4
    let θy : ℤ × ℤ → ℝ := fun _ ↦ 1 / 4
    (d2q5BlendedMacroStep (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) (1 / 2) 12 1 1 uDist 0 0).1 = -5 / 2 ∧
      d2q5BlendedMacroStep (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) (1 / 2) 12 1 1 uDist 0 0 ∉
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      (∀ p, 0 < θx p ∧ θx p < 1 ∧ 0 < θy p ∧ θy p < 1) ∧
      d2q5BlendedSubStateX1 (CompressibleEuler.eulerFlux γ 0) (1 / 2) 12 θx uDist 0 0 ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5BlendedSubStateX2 (CompressibleEuler.eulerFlux γ 0) (1 / 2) 12 θx uDist (-1) 0 ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5BlendedSubStateY3 (CompressibleEuler.eulerFlux γ 1) (1 / 2) 12 θy uDist 0 0 ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5BlendedSubStateY4 (CompressibleEuler.eulerFlux γ 1) (1 / 2) 12 θy uDist 0 (-1) ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5BlendedMacroStep (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) (1 / 2) 12 θx θy uDist 0 0 ∈
        CompressibleEuler.eulerAdmissibleSet 2 := by
  dsimp only
  let u0 : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, 0, 1)
  let uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := fun k q ↦ witnessCoeff q k • u0
  let θx : ℤ × ℤ → ℝ := fun _ ↦ 1 / 4; let θy : ℤ × ℤ → ℝ := fun _ ↦ 1 / 4
  let F0 := CompressibleEuler.eulerFlux (5 / 3) (0 : Fin 2)
  let F1 := CompressibleEuler.eulerFlux (5 / 3) (1 : Fin 2)
  let S := CompressibleEuler.eulerAdmissibleSet 2
  change (d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 uDist 0 0).1 = -5 / 2 ∧
    d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 uDist 0 0 ∉ S ∧
    (∀ p, 0 < θx p ∧ θx p < 1 ∧ 0 < θy p ∧ θy p < 1) ∧
    d2q5BlendedSubStateX1 F0 (1 / 2) 12 θx uDist 0 0 ∈ S ∧
    d2q5BlendedSubStateX2 F0 (1 / 2) 12 θx uDist (-1) 0 ∈ S ∧
    d2q5BlendedSubStateY3 F1 (1 / 2) 12 θy uDist 0 0 ∈ S ∧
    d2q5BlendedSubStateY4 F1 (1 / 2) 12 θy uDist 0 (-1) ∈ S ∧
    d2q5BlendedMacroStep F0 F1 (1 / 2) 12 θx θy uDist 0 0 ∈ S
  have hw := d2q5SecondOrder_nonAdmissible_witness
  have h1rho : (d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 uDist 0 0).1 = -5 / 2 := by
    rw [d2q5BlendedMacroStep_one_limiter]; exact hw.2.2.1
  have h1not : d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 uDist 0 0 ∉ S := by
    rw [d2q5BlendedMacroStep_one_limiter]; exact hw.2.2.2
  have hθ : ∀ p : ℤ × ℤ, 0 < θx p ∧ θx p < 1 ∧ 0 < θy p ∧ θy p < 1 := fun _ ↦ by
    dsimp only [θx, θy]; norm_num
  have hcoeff_sum : ∀ p : ℤ × ℤ, ∑ k : Fin 5, witnessCoeff p k = 1 := fun p ↦ by
    rw [Fin.sum_univ_five]; dsimp only [witnessCoeff]; split_ifs <;> norm_num
  have hmacro : ∀ p : ℤ × ℤ, d2q5MacroOfDist uDist p = u0 := fun p ↦ by
    rw [d2q5MacroOfDist_def]; simp only [uDist, ← Finset.sum_smul, hcoeff_sum p, one_smul]
  have hu0 : u0 ∈ S := by rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]; simp [u0]
  have hκ : d2q5Kappa (1 / 2) 12 = 3 := by rw [d2q5Kappa_def]; norm_num
  have heul : ∀ j : Fin 2, CompressibleEuler.eulerFlux (5 / 3) j u0 =
      (0, (2 / 3 : ℝ) • EuclideanSpace.single j (1 : ℝ), 0) := fun j ↦ by
    ext
    · simp [CompressibleEuler.eulerFlux_fst, u0]
    · simp [CompressibleEuler.eulerFlux_momentum, CompressibleEuler.eulerPressureOfCons_def, u0]
      norm_num
    · simp [CompressibleEuler.eulerFlux_energy, u0]
  have hm1 : d2q5BlendedSubStateX1 F0 (1 / 2) 12 θx uDist 0 0 ∈ S := by
    dsimp only [F0]
    rw [d2q5BlendedSubStateX1_def, funext hmacro, d2q5StarStateX_self,
      d2q5SecondOrderDeltaFluxX_def, hmacro, hmacro, d2q5Maxwellian_zero, d2q5Maxwellian_one,
      heul 0, hκ, show (0 : ℤ) + 1 = 1 by norm_num,
      show uDist 0 (0, 0) = (1 / 40 : ℝ) • u0 by simp [uDist, witnessCoeff],
      show uDist 1 (1, 0) = (9 / 10 : ℝ) • u0 by simp [uDist, witnessCoeff],
      sub_eq_add_neg, ← neg_one_smul ℝ ((θx (0, 0) / 3) • _)]
    dsimp only [θx]
    exact mem_eulerAdmissibleSet_blendedSub_calc 0 u0 rfl (-1) (1 / 40) (9 / 10) (Or.inr rfl)
      (by norm_num)
  have hm2 : d2q5BlendedSubStateX2 F0 (1 / 2) 12 θx uDist (-1) 0 ∈ S := by
    dsimp only [F0]
    rw [d2q5BlendedSubStateX2_def, funext hmacro, d2q5StarStateX_self,
      d2q5SecondOrderDeltaFluxX_def, hmacro, hmacro, d2q5Maxwellian_zero, d2q5Maxwellian_one,
      heul 0, hκ, show (-1 : ℤ) + 1 = 0 by norm_num,
      show uDist 0 (-1, 0) = (9 / 10 : ℝ) • u0 by simp [uDist, witnessCoeff],
      show uDist 1 (0, 0) = (1 / 40 : ℝ) • u0 by simp [uDist, witnessCoeff],
      ← one_smul ℝ ((θx (-1, 0) / 3) • _)]
    dsimp only [θx]
    exact mem_eulerAdmissibleSet_blendedSub_calc 0 u0 rfl 1 (9 / 10) (1 / 40) (Or.inl rfl)
      (by norm_num)
  have hm3 : d2q5BlendedSubStateY3 F1 (1 / 2) 12 θy uDist 0 0 ∈ S := by
    dsimp only [F1]
    rw [d2q5BlendedSubStateY3_def, funext hmacro, d2q5StarStateY_self,
      d2q5SecondOrderDeltaFluxY_def, hmacro, hmacro, d2q5Maxwellian_two, d2q5Maxwellian_three,
      heul 1, hκ, show (0 : ℤ) + 1 = 1 by norm_num,
      show uDist 2 (0, 0) = (1 / 40 : ℝ) • u0 by simp [uDist, witnessCoeff],
      show uDist 3 (0, 1) = (9 / 10 : ℝ) • u0 by simp [uDist, witnessCoeff],
      sub_eq_add_neg, ← neg_one_smul ℝ ((θy (0, 0) / 3) • _)]
    dsimp only [θy]
    exact mem_eulerAdmissibleSet_blendedSub_calc 1 u0 rfl (-1) (1 / 40) (9 / 10) (Or.inr rfl)
      (by norm_num)
  have hm4 : d2q5BlendedSubStateY4 F1 (1 / 2) 12 θy uDist 0 (-1) ∈ S := by
    dsimp only [F1]
    rw [d2q5BlendedSubStateY4_def, funext hmacro, d2q5StarStateY_self,
      d2q5SecondOrderDeltaFluxY_def, hmacro, hmacro, d2q5Maxwellian_two, d2q5Maxwellian_three,
      heul 1, hκ, show (-1 : ℤ) + 1 = 0 by norm_num,
      show uDist 2 (0, -1) = (9 / 10 : ℝ) • u0 by simp [uDist, witnessCoeff],
      show uDist 3 (0, 0) = (1 / 40 : ℝ) • u0 by simp [uDist, witnessCoeff],
      ← one_smul ℝ ((θy (0, -1) / 3) • _)]
    dsimp only [θy]
    exact mem_eulerAdmissibleSet_blendedSub_calc 1 u0 rfl 1 (9 / 10) (1 / 40) (Or.inl rfl)
      (by norm_num)
  have hmain := d2q5BlendedMacroStep_mem_convex (CompressibleEuler.convex_eulerAdmissibleSet 2) _ _
    (le_refl _) (by norm_num) (by norm_num) θx θy (by rw [hmacro]; exact hu0) hm1 hm2 hm3 hm4
  exact ⟨h1rho, h1not, hθ, hm1, hm2, hm3, hm4, hmain⟩

end EulerNonVacuityWitness

end Papers.arxiv_2411_15001.VectorialLBM
