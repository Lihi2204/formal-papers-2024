module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md and
   README.md#formalization-notes.
-/

public import Papers.arxiv_2403_12270.DiagonalMassShellBridge
public import Papers.arxiv_2403_12270.FLRWAndSchwarzschild
public import Papers.arxiv_2403_12270.GlobalCauchyFluxTheorem

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Lorentzian Manifold Instances & Relativistic Fokker–Planck Bridges (FLRW & Schwarzschild)

Specializes the general 4D diagonal Lorentzian metric and mass-shell coordinate engine
(`DiagonalSpacetimeMetrics.lean` and `DiagonalMassShellBridge.lean`) to the Flat FLRW and Exterior
Schwarzschild spacetimes studied in Sections 4.1–4.2 (Eqs. (22)–(23)) of Basquens, Lasanta, Mompó,
Varo, and Villaseñor (`arXiv:2403.12270v2`), equipping each with genuine
`ContMDiffNondegenerateMetric`, `IsLorentzianMetric 3`, `TimeOrientation`, `Orientation`, and
`RestrictedFrameFiber` structures and proving bidirectional bridges between the intrinsic geometric
`SatisfiesMassShellFokkerPlanck` PDE and the Section 4 coordinate / symmetry-reduced PDEs.
(Section 4.3 Nariai and Bertotti–Kasner instances reside in
`ExactNariaiBertottiKasnerMetrics.lean`.)

1. **Flat FLRW (`flrwMetric`, Section 4.1, Eq. (22))**:
   - `flrw_geometricFP_to_coordinateFP_at`, `flrw_geometricFP_to_coordinateFP`,
     `flrw_geometricFP_to_reduced` (yielding both `SatisfiesFLRWReducedVelocityFPOf` and
     `SatisfiesFLRWReducedMomentumFPOf`), and `flrw_coordinateFP_to_geometricFP`.
2. **Exterior Schwarzschild (`schwarzschildMetric`, Section 4.2, Eq. (23))**:
   - `schwarzschild_geometricFP_to_coordinateFP_at`, `schwarzschild_geometricFP_to_coordinateFP`,
     `schwarzschild_geometricFP_to_reduced` (yielding `SatisfiesSchwarzschildReducedFPOf`), and
     `schwarzschild_coordinateFP_to_geometricFP`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Set
open Topology TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal Manifold Matrix Papers.arxiv_2403_12270

namespace Papers.arxiv_2403_12270

/-! ### 1. Coordinate Derivative, Mass-Shell Fiber & Curried-Function Bridge Helpers -/

section ExactSpacetimeHelpers

/-- Lift a 7-variable coordinate function `f₇(t, x₁, x₂, x₃, v₁, v₂, v₃)` to
`(Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ`. -/
@[expose] def coord4From7 (f₇ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) : ℝ :=
  f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)

/-- Restrict a coordinate function `f_coord : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ` to a 7-variable
curried function `t, x₁, x₂, x₃, v₁, v₂, v₃ ↦ f_coord ![t, x₁, x₂, x₃] ![v₁, v₂, v₃]`. -/
@[expose] def coord7From4 (f_coord : (Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (t x₁ x₂ x₃ v₁ v₂ v₃ : ℝ) : ℝ :=
  f_coord ![t, x₁, x₂, x₃] ![v₁, v₂, v₃]

/-- First entry of a 3-vector literal `![a, b, c]`. -/
lemma vec3_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl

/-- Second entry of a 3-vector literal `![a, b, c]`. -/
lemma vec3_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl

/-- Third entry of a 3-vector literal `![a, b, c]`. -/
lemma vec3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-- First entry of a 4-vector literal `![a, b, c, d]`. -/
lemma vec4_0 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 0 = a := rfl

/-- Second entry of a 4-vector literal `![a, b, c, d]`. -/
lemma vec4_1 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 1 = b := rfl

/-- Third entry of a 4-vector literal `![a, b, c, d]`. -/
lemma vec4_2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl

/-- Fourth entry of a 4-vector literal `![a, b, c, d]`. -/
lemma vec4_3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

/-- Extensional expansion `![w 0, w 1, w 2] = w` for `w : Fin 3 → ℝ`. -/
lemma fin3_vec3_eq (w : Fin 3 → ℝ) : ![w 0, w 1, w 2] = w := by
  ext i; fin_cases i <;> rfl

/-- Extensional expansion `![x 0, x 1, x 2, x 3] = x` for `x : Fin 4 → ℝ`. -/
lemma fin4_vec4_eq (x : Fin 4 → ℝ) : ![x 0, x 1, x 2, x 3] = x := by
  ext K; fin_cases K <;> rfl

private lemma update_fin4_0 (x : Fin 4 → ℝ) (s : ℝ) :
    Function.update x 0 s = ![s, x 1, x 2, x 3] := by
  ext K; fin_cases K <;> simp

private lemma update_fin4_1 (x : Fin 4 → ℝ) (s : ℝ) :
    Function.update x 1 s = ![x 0, s, x 2, x 3] := by
  ext K; fin_cases K <;> simp

private lemma update_fin4_2 (x : Fin 4 → ℝ) (s : ℝ) :
    Function.update x 2 s = ![x 0, x 1, s, x 3] := by
  ext K; fin_cases K <;> simp

private lemma update_fin4_3 (x : Fin 4 → ℝ) (s : ℝ) :
    Function.update x 3 s = ![x 0, x 1, x 2, s] := by
  ext K; fin_cases K <;> simp

private lemma update_fin3_0 (w : Fin 3 → ℝ) (s : ℝ) :
    Function.update w 0 s = ![s, w 1, w 2] := by
  ext k; fin_cases k <;> simp

private lemma update_fin3_1 (w : Fin 3 → ℝ) (s : ℝ) :
    Function.update w 1 s = ![w 0, s, w 2] := by
  ext k; fin_cases k <;> simp

private lemma update_fin3_2 (w : Fin 3 → ℝ) (s : ℝ) :
    Function.update w 2 s = ![w 0, w 1, s] := by
  ext k; fin_cases k <;> simp

private lemma update_fin3_01 (w : Fin 3 → ℝ) (s t : ℝ) :
    Function.update (Function.update w 0 s) 1 t = ![s, t, w 2] := by
  ext k; fin_cases k <;> simp

private lemma update_fin3_02 (w : Fin 3 → ℝ) (s t : ℝ) :
    Function.update (Function.update w 0 s) 2 t = ![s, w 1, t] := by
  ext k; fin_cases k <;> simp

private lemma update_fin3_12 (w : Fin 3 → ℝ) (s t : ℝ) :
    Function.update (Function.update w 1 s) 2 t = ![w 0, s, t] := by
  ext k; fin_cases k <;> simp

private lemma hasFDerivAt_comp_coord4 {φ : ℝ → ℝ} {φ' : ℝ} (L : Fin 4) (x : Fin 4 → ℝ)
    (hφ : HasDerivAt φ φ' (x L)) :
    HasFDerivAt (fun y : Fin 4 → ℝ ↦ φ (y L)) (φ' • diagProj L) x :=
  hφ.comp_hasFDerivAt x (diagProj L).hasFDerivAt

/-- Chain rule evaluation of `fderiv ℝ (fun y ↦ φ (y L)) x a` from a 1D derivative. -/
lemma fderiv_comp_coord4_apply {φ : ℝ → ℝ} {φ' : ℝ} (L : Fin 4) (x a : Fin 4 → ℝ)
    (hφ : HasDerivAt φ φ' (x L)) :
    fderiv ℝ (fun y : Fin 4 → ℝ ↦ φ (y L)) x a = φ' * a L := by
  rw [(hasFDerivAt_comp_coord4 L x hφ).fderiv, smul_apply, smul_eq_mul, diagProj_apply]

/-- Product-rule evaluation of `fderiv ℝ (fun y ↦ φ₁ (y 1) * φ₂ (y 2)) x a`. -/
lemma fderiv_mul_coord12 {φ₁ φ₂ : ℝ → ℝ} {φ₁' φ₂' : ℝ} (x a : Fin 4 → ℝ)
    (h1 : HasDerivAt φ₁ φ₁' (x 1)) (h2 : HasDerivAt φ₂ φ₂' (x 2)) :
    fderiv ℝ (fun y : Fin 4 → ℝ ↦ φ₁ (y 1) * φ₂ (y 2)) x a =
      φ₁' * a 1 * φ₂ (x 2) + φ₁ (x 1) * (φ₂' * a 2) := by
  have hd := (hasFDerivAt_comp_coord4 1 x h1).mul (hasFDerivAt_comp_coord4 2 x h2)
  change fderiv ℝ ((fun y : Fin 4 → ℝ ↦ φ₁ (y 1)) * fun y ↦ φ₂ (y 2)) x a = _
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, diagProj_apply]
  ring

private lemma fderiv2_single_fin3_comm
    {h : (Fin 3 → ℝ) → ℝ} {w : Fin 3 → ℝ} (hc2 : ContDiffAt ℝ 2 h w) (i j : Fin 3) :
    fderiv ℝ (fun w' ↦ fderiv ℝ h w' (Pi.single j 1)) w (Pi.single i 1) =
      fderiv ℝ (fun w' ↦ fderiv ℝ h w' (Pi.single i 1)) w (Pi.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ h) w :=
    (hc2.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have h1 : fderiv ℝ (fun w' ↦ fderiv ℝ h w' (Pi.single j 1)) w (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ h) w (Pi.single i 1) (Pi.single j 1) := by
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single j 1) w)).fderiv]
    simp
  have h2 : fderiv ℝ (fun w' ↦ fderiv ℝ h w' (Pi.single i 1)) w (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ h) w (Pi.single j 1) (Pi.single i 1) := by
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i 1) w)).fderiv]
    simp
  rw [h1, h2]
  exact (hc2.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private lemma fderiv2_single_fin3_eq_deriv
    {h : (Fin 3 → ℝ) → ℝ} {w : Fin 3 → ℝ} (hc2 : ContDiffAt ℝ 2 h w) (i j : Fin 3) :
    fderiv ℝ (fun w' ↦ fderiv ℝ h w' (Pi.single j 1)) w (Pi.single i 1) =
      deriv (fun s ↦ deriv (fun t ↦ h (Function.update (Function.update w i s) j t))
        (if j = i then s else w j)) (w i) := by
  have hd_outer : DifferentiableAt ℝ (fun w' ↦ fderiv ℝ h w' (Pi.single j 1)) w :=
    ((hc2.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const).differentiableAt
      (by decide)
  rw [fderiv_single_fin3_eq_deriv i hd_outer]
  obtain ⟨U, hU, _, hU_ft⟩ := hc2 1 (by decide)
  rw [insert_eq_of_mem (mem_univ w), nhdsWithin_univ] at hU
  have hU_diff := hU_ft.differentiableOn one_ne_zero
  have hcont : Continuous (fun s : ℝ ↦ Function.update w i s) := by
    refine continuous_pi fun k ↦ ?_
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; exact continuous_id
    · simpa [hk] using continuous_const
  have hmem_upd : ∀ᶠ s in 𝓝 (w i), Function.update w i s ∈ interior U := by
    have h0 : Function.update w i (w i) = w := Function.update_eq_self i w
    have hca : ContinuousAt (fun s : ℝ ↦ Function.update w i s) (w i) := hcont.continuousAt
    have hmem_int : U ∈ 𝓝 (Function.update w i (w i)) := by rwa [h0]
    exact hca.eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hmem_int))
  have hev : (fun s ↦ fderiv ℝ h (Function.update w i s) (Pi.single j 1)) =ᶠ[𝓝 (w i)]
      fun s ↦ deriv (fun t ↦ h (Function.update (Function.update w i s) j t))
        (if j = i then s else w j) := by
    filter_upwards [hmem_upd] with s hsU
    have hds := hU_diff.differentiableAt
      (mem_of_superset (isOpen_interior.mem_nhds hsU) interior_subset)
    rw [fderiv_single_fin3_eq_deriv j hds, Function.update_apply]
  exact hev.deriv_eq

private lemma fderiv2_single_fin3_same
    {h : (Fin 3 → ℝ) → ℝ} {w : Fin 3 → ℝ} (hc2 : ContDiffAt ℝ 2 h w) (i : Fin 3) :
    fderiv ℝ (fun w' ↦ fderiv ℝ h w' (Pi.single i 1)) w (Pi.single i 1) =
      deriv (fun s ↦ deriv (fun t ↦ h (Function.update w i t)) s) (w i) := by
  rw [fderiv2_single_fin3_eq_deriv hc2 i i]
  simp only [ite_true]
  congr 1; funext s; congr 1; funext t
  rw [Function.update_idem]

private lemma fderiv2_single_fin3_ne
    {h : (Fin 3 → ℝ) → ℝ} {w : Fin 3 → ℝ} (hc2 : ContDiffAt ℝ 2 h w)
    {i j : Fin 3} (hij : j ≠ i) :
    fderiv ℝ (fun w' ↦ fderiv ℝ h w' (Pi.single j 1)) w (Pi.single i 1) =
      deriv (fun s ↦ deriv (fun t ↦ h (Function.update (Function.update w i s) j t)) (w j))
        (w i) := by
  rw [fderiv2_single_fin3_eq_deriv hc2 i j]
  congr 1; funext s
  rw [ite_eq_right (fun h ↦ absurd h hij)]

/-- Expand the `Fin 3` Fréchet vertical Laplacian of a curried function `G : ℝ → ℝ → ℝ → ℝ`
into explicit iterated 1D `deriv` expressions. -/
lemma diagVerticalLaplacian_fin3_eq_curried
    {m A₁ A₂ A₃ invA₁ invA₂ invA₃ : ℝ}
    (h1 : 1 / A₁ = invA₁) (h2 : 1 / A₂ = invA₂) (h3 : 1 / A₃ = invA₃)
    (G : ℝ → ℝ → ℝ → ℝ) (w : Fin 3 → ℝ)
    (hg : ContDiffAt ℝ 2 (fun w' : Fin 3 → ℝ ↦ G (w' 0) (w' 1) (w' 2)) w) :
    let g : (Fin 3 → ℝ) → ℝ := fun w' ↦ G (w' 0) (w' 1) (w' 2)
    let Afun : Fin 3 → ℝ := ![A₁, A₂, A₃]
    (∑ i : Fin 3, ∑ j : Fin 3,
      ((if i = j then (1 : ℝ) else 0) / Afun i + w i * w j / m ^ 2) *
        fderiv ℝ (fun w' ↦ fderiv ℝ g w' (Pi.single j 1)) w (Pi.single i 1)) +
      ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ g w (Pi.single i 1) =
    (invA₁ + w 0 ^ 2 / m ^ 2) *
        deriv (fun u ↦ deriv (fun z ↦ G z (w 1) (w 2)) u) (w 0) +
      (invA₂ + w 1 ^ 2 / m ^ 2) *
        deriv (fun u ↦ deriv (fun z ↦ G (w 0) z (w 2)) u) (w 1) +
      (invA₃ + w 2 ^ 2 / m ^ 2) *
        deriv (fun u ↦ deriv (fun z ↦ G (w 0) (w 1) z) u) (w 2) +
      (2 * w 0 * w 1 / m ^ 2) *
        deriv (fun u ↦ deriv (fun z ↦ G u z (w 2)) (w 1)) (w 0) +
      (2 * w 0 * w 2 / m ^ 2) *
        deriv (fun u ↦ deriv (fun z ↦ G u (w 1) z) (w 2)) (w 0) +
      (2 * w 1 * w 2 / m ^ 2) *
        deriv (fun u ↦ deriv (fun z ↦ G (w 0) u z) (w 2)) (w 1) +
      (3 * w 0 / m ^ 2) * deriv (fun z ↦ G z (w 1) (w 2)) (w 0) +
      (3 * w 1 / m ^ 2) * deriv (fun z ↦ G (w 0) z (w 2)) (w 1) +
      (3 * w 2 / m ^ 2) * deriv (fun z ↦ G (w 0) (w 1) z) (w 2) := by
  intro g Afun
  have hg1 : DifferentiableAt ℝ g w := hg.differentiableAt (by decide)
  have hd0 : fderiv ℝ g w (Pi.single 0 1) = deriv (fun z ↦ G z (w 1) (w 2)) (w 0) := by
    rw [fderiv_single_fin3_eq_deriv 0 hg1]
    dsimp only [g]; simp only [update_fin3_0, vec3_0, vec3_1, vec3_2]
  have hd1 : fderiv ℝ g w (Pi.single 1 1) = deriv (fun z ↦ G (w 0) z (w 2)) (w 1) := by
    rw [fderiv_single_fin3_eq_deriv 1 hg1]
    dsimp only [g]; simp only [update_fin3_1, vec3_0, vec3_1, vec3_2]
  have hd2 : fderiv ℝ g w (Pi.single 2 1) = deriv (fun z ↦ G (w 0) (w 1) z) (w 2) := by
    rw [fderiv_single_fin3_eq_deriv 2 hg1]
    dsimp only [g]; simp only [update_fin3_2, vec3_0, vec3_1, vec3_2]
  have hd00 : fderiv ℝ (fun w' ↦ fderiv ℝ g w' (Pi.single 0 1)) w (Pi.single 0 1) =
      deriv (fun u ↦ deriv (fun z ↦ G z (w 1) (w 2)) u) (w 0) := by
    rw [fderiv2_single_fin3_same hg 0]; simp only [update_fin3_0, vec3_0, vec3_1, vec3_2]
  have hd11 : fderiv ℝ (fun w' ↦ fderiv ℝ g w' (Pi.single 1 1)) w (Pi.single 1 1) =
      deriv (fun u ↦ deriv (fun z ↦ G (w 0) z (w 2)) u) (w 1) := by
    rw [fderiv2_single_fin3_same hg 1]; simp only [update_fin3_1, vec3_0, vec3_1, vec3_2]
  have hd22 : fderiv ℝ (fun w' ↦ fderiv ℝ g w' (Pi.single 2 1)) w (Pi.single 2 1) =
      deriv (fun u ↦ deriv (fun z ↦ G (w 0) (w 1) z) u) (w 2) := by
    rw [fderiv2_single_fin3_same hg 2]; simp only [update_fin3_2, vec3_0, vec3_1, vec3_2]
  have hd01 : fderiv ℝ (fun w' ↦ fderiv ℝ g w' (Pi.single 1 1)) w (Pi.single 0 1) =
      deriv (fun u ↦ deriv (fun z ↦ G u z (w 2)) (w 1)) (w 0) := by
    rw [fderiv2_single_fin3_ne hg (by decide)]
    simp only [update_fin3_01, vec3_0, vec3_1, vec3_2]
  have hd10 : fderiv ℝ (fun w' ↦ fderiv ℝ g w' (Pi.single 0 1)) w (Pi.single 1 1) =
      deriv (fun u ↦ deriv (fun z ↦ G u z (w 2)) (w 1)) (w 0) := by
    rw [fderiv2_single_fin3_comm hg 1 0, hd01]
  have hd02 : fderiv ℝ (fun w' ↦ fderiv ℝ g w' (Pi.single 2 1)) w (Pi.single 0 1) =
      deriv (fun u ↦ deriv (fun z ↦ G u (w 1) z) (w 2)) (w 0) := by
    rw [fderiv2_single_fin3_ne hg (by decide)]
    simp only [update_fin3_02, vec3_0, vec3_1, vec3_2]
  have hd20 : fderiv ℝ (fun w' ↦ fderiv ℝ g w' (Pi.single 0 1)) w (Pi.single 2 1) =
      deriv (fun u ↦ deriv (fun z ↦ G u (w 1) z) (w 2)) (w 0) := by
    rw [fderiv2_single_fin3_comm hg 2 0, hd02]
  have hd12 : fderiv ℝ (fun w' ↦ fderiv ℝ g w' (Pi.single 2 1)) w (Pi.single 1 1) =
      deriv (fun u ↦ deriv (fun z ↦ G (w 0) u z) (w 2)) (w 1) := by
    rw [fderiv2_single_fin3_ne hg (by decide)]
    simp only [update_fin3_12, vec3_0, vec3_1, vec3_2]
  have hd21 : fderiv ℝ (fun w' ↦ fderiv ℝ g w' (Pi.single 1 1)) w (Pi.single 2 1) =
      deriv (fun u ↦ deriv (fun z ↦ G (w 0) u z) (w 2)) (w 1) := by
    rw [fderiv2_single_fin3_comm hg 2 1, hd12]
  have h1' : A₁⁻¹ = invA₁ := by simpa [one_div] using h1
  have h2' : A₂⁻¹ = invA₂ := by simpa [one_div] using h2
  have h3' : A₃⁻¹ = invA₃ := by simpa [one_div] using h3
  simp only [Fin.sum_univ_three, Afun, vec3_0, vec3_1, vec3_2, ite_true, Fin.isValue]
  norm_num [hd0, hd1, hd2, hd00, hd11, hd22, hd01, hd10, hd02, hd20, hd12, hd21, h1', h2', h3']
  ring

/-- Expand the 4D+3D Fréchet geodesic spray of `coord4From7 f₇` into explicit 1D `deriv`s. -/
lemma diagCoord7_spray_eq
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ} {m : ℝ} {x : Fin 4 → ℝ} {w : Fin 3 → ℝ}
    {f₇ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hx_diff : DifferentiableAt ℝ (fun y ↦ coord4From7 f₇ y w) x)
    (hw_diff : DifferentiableAt ℝ (fun w' ↦ coord4From7 f₇ x w') w) :
    let v0 := diagMassShellTimeVel A m x w
    (v0 * fderiv ℝ (fun y ↦ coord4From7 f₇ y w) x (diagStdVec 0) +
        ∑ i : Fin 3, w i * fderiv ℝ (fun y ↦ coord4From7 f₇ y w) x (diagStdVec (Fin.natAdd 1 i))) -
        ∑ i : Fin 3, diagChristoffel A x (diagFullVel A m x w) (diagFullVel A m x w)
          (Fin.natAdd 1 i) * fderiv ℝ (fun w' ↦ coord4From7 f₇ x w') w (Pi.single i 1) =
      (v0 * deriv (fun s ↦ f₇ s (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) (x 0) +
        w 0 * deriv (fun r' ↦ f₇ (x 0) r' (x 2) (x 3) (w 0) (w 1) (w 2)) (x 1) +
        w 1 * deriv (fun θ' ↦ f₇ (x 0) (x 1) θ' (x 3) (w 0) (w 1) (w 2)) (x 2) +
        w 2 * deriv (fun φ' ↦ f₇ (x 0) (x 1) (x 2) φ' (w 0) (w 1) (w 2)) (x 3)) -
      (diagChristoffel A x (diagFullVel A m x w) (diagFullVel A m x w) 1 *
          deriv (fun u₀ ↦ f₇ (x 0) (x 1) (x 2) (x 3) u₀ (w 1) (w 2)) (w 0) +
        diagChristoffel A x (diagFullVel A m x w) (diagFullVel A m x w) 2 *
          deriv (fun u₁ ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) u₁ (w 2)) (w 1) +
        diagChristoffel A x (diagFullVel A m x w) (diagFullVel A m x w) 3 *
          deriv (fun u₂ ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) u₂) (w 2)) := by
  have hx0 : fderiv ℝ (fun y ↦ coord4From7 f₇ y w) x (diagStdVec 0) =
      deriv (fun s ↦ f₇ s (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) (x 0) := by
    rw [fderiv_diagStdVec_eq_deriv 0 hx_diff]
    simp only [coord4From7, update_fin4_0, vec4_0, vec4_1, vec4_2, vec4_3]
  have hx1 : fderiv ℝ (fun y ↦ coord4From7 f₇ y w) x (diagStdVec 1) =
      deriv (fun r' ↦ f₇ (x 0) r' (x 2) (x 3) (w 0) (w 1) (w 2)) (x 1) := by
    rw [fderiv_diagStdVec_eq_deriv 1 hx_diff]
    simp only [coord4From7, update_fin4_1, vec4_0, vec4_1, vec4_2, vec4_3]
  have hx2 : fderiv ℝ (fun y ↦ coord4From7 f₇ y w) x (diagStdVec 2) =
      deriv (fun θ' ↦ f₇ (x 0) (x 1) θ' (x 3) (w 0) (w 1) (w 2)) (x 2) := by
    rw [fderiv_diagStdVec_eq_deriv 2 hx_diff]
    simp only [coord4From7, update_fin4_2, vec4_0, vec4_1, vec4_2, vec4_3]
  have hx3 : fderiv ℝ (fun y ↦ coord4From7 f₇ y w) x (diagStdVec 3) =
      deriv (fun φ' ↦ f₇ (x 0) (x 1) (x 2) φ' (w 0) (w 1) (w 2)) (x 3) := by
    rw [fderiv_diagStdVec_eq_deriv 3 hx_diff]
    simp only [coord4From7, update_fin4_3, vec4_0, vec4_1, vec4_2, vec4_3]
  have hw0 : fderiv ℝ (fun w' ↦ coord4From7 f₇ x w') w (Pi.single 0 1) =
      deriv (fun u₀ ↦ f₇ (x 0) (x 1) (x 2) (x 3) u₀ (w 1) (w 2)) (w 0) := by
    rw [fderiv_single_fin3_eq_deriv 0 hw_diff]
    simp only [coord4From7, update_fin3_0, vec3_0, vec3_1, vec3_2]
  have hw1 : fderiv ℝ (fun w' ↦ coord4From7 f₇ x w') w (Pi.single 1 1) =
      deriv (fun u₁ ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) u₁ (w 2)) (w 1) := by
    rw [fderiv_single_fin3_eq_deriv 1 hw_diff]
    simp only [coord4From7, update_fin3_1, vec3_0, vec3_1, vec3_2]
  have hw2 : fderiv ℝ (fun w' ↦ coord4From7 f₇ x w') w (Pi.single 2 1) =
      deriv (fun u₂ ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) u₂) (w 2) := by
    rw [fderiv_single_fin3_eq_deriv 2 hw_diff]
    simp only [coord4From7, update_fin3_2, vec3_0, vec3_1, vec3_2]
  simp only [Fin.sum_univ_three, Fin.isValue]
  have ha0 : (Fin.natAdd 1 (0 : Fin 3) : Fin 4) = 1 := rfl
  have ha1 : (Fin.natAdd 1 (1 : Fin 3) : Fin 4) = 2 := rfl
  have ha2 : (Fin.natAdd 1 (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [ha0, ha1, ha2, hx0, hx1, hx2, hx3, hw0, hw1, hw2]
  ring

/-- Pointwise bridge from `SatisfiesMassShellFokkerPlanck` on `diagLorentzMetric` to the
coordinate Fokker–Planck PDE at any single `C²` point `(x₀, w₀)`. -/
lemma diagLorentz_massShell_pde_at
    {U : TopologicalSpace.Opens (Fin 4 → ℝ)}
    {A : Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA_sm : ∀ K : Fin 4, ContDiffOn ℝ ∞ (A K) U)
    (hA_pos : ∀ K : Fin 4, ∀ x ∈ U, 0 < A K x)
    {m σ : ℝ} (hm : 0 < m)
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := U)) → ℝ}
    (x₀ : U) (w₀ : Fin 3 → ℝ)
    (hf_c2 : ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2)
      (x₀.1, diagFullVel A m x₀.1 w₀))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
      (τ_or := diagLorentzTimeOrientation U A hA_sm hA_pos)
      (o := diagLorentzOrientation U)
      (diagLorentzMetric U A hA_sm hA_pos) m σ f) :
    let v := diagFullVel A m x₀.1 w₀
    let f_coord := fun y w' ↦ diagFlat U f y (diagFullVel A m y w')
    (diagMassShellTimeVel A m x₀.1 w₀ *
        fderiv ℝ (fun y ↦ f_coord y w₀) x₀.1 (diagStdVec 0) +
        ∑ i : Fin 3, w₀ i *
          fderiv ℝ (fun y ↦ f_coord y w₀) x₀.1 (diagStdVec (Fin.natAdd 1 i))) -
        ∑ i : Fin 3, diagChristoffel A x₀.1 v v (Fin.natAdd 1 i) *
          fderiv ℝ (fun w' ↦ f_coord x₀.1 w') w₀ (Pi.single i 1) =
      (σ ^ 2 / 2) *
        ((∑ i : Fin 3, ∑ j : Fin 3,
          ((if i = j then (1 : ℝ) else 0) / A (Fin.natAdd 1 i) x₀.1 +
            w₀ i * w₀ j / m ^ 2) *
            fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x₀.1) w' (Pi.single j 1)) w₀
              (Pi.single i 1)) +
          ∑ i : Fin 3, (3 * w₀ i / m ^ 2) * fderiv ℝ (f_coord x₀.1) w₀ (Pi.single i 1)) := by
  let u₀ := diagLorentzRestrictedFrame U A hA_sm hA_pos x₀
  let w_on : Fin 3 → ℝ := fun i ↦ Real.sqrt (A (Fin.natAdd 1 i) x₀.1) * w₀ i
  let v₀ := massShellCoordHomeomorph (isLorentzianMetric_diagLorentzMetric U A hA_sm hA_pos)
    (diagFrameRaw_isOrthochronousFrame U A hA_sm hA_pos x₀) hm w_on
  let u := boostToMassShellFrame hm u₀ v₀
  have hu_base : u.1 = x₀ := boostToMassShellFrame_fst hm u₀ v₀
  have hvel : (m • frameBasisVec u 0 : Fin 4 → ℝ) = diagFullVel A m x₀.1 w₀ := by
    rw [boostToMassShellFrame_vel hm u₀ v₀]
    exact diagFullVel_eq_massShellCoordHomeomorph hA_sm hA_pos hm x₀ w₀
  have hf_diff : DifferentiableAt ℝ
      (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat U f p.1 p.2)
      (x₀.1, diagFullVel A m x₀.1 w₀) :=
    hf_c2.differentiableAt (by decide)
  have hspray := massShellGeodesicSprayDeriv_diagLorentzMetric hA_sm hA_pos hm f x₀ w₀ hf_diff
  have hf_c2_vel : ContDiffAt ℝ 2 (fun z : Fin 4 → ℝ ↦ diagFlat U f u.1.1 z)
      (diagFullVel A m u.1.1 w₀) := by
    rw [hu_base]
    exact hf_c2.comp (diagFullVel A m x₀.1 w₀) (contDiffAt_const.prodMk contDiffAt_id)
  have hvel' : (m • frameBasisVec u 0 : Fin 4 → ℝ) = diagFullVel A m u.1.1 w₀ := by
    rw [hu_base]; exact hvel
  have hlap := massShellVerticalLaplacian_diagLorentzMetric hA_sm hA_pos hm f u w₀ hvel' hf_c2_vel
  have hu_pde := hfp u
  have hcongr_v : (⟨u.1, m • frameBasisVec u 0⟩ :
      TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := U))) =
      ⟨x₀, diagFullVel A m x₀.1 w₀⟩ :=
    TotalSpace.ext hu_base (heq_of_eq hvel)
  rw [hcongr_v, hspray, hlap, hu_base] at hu_pde
  exact hu_pde

end ExactSpacetimeHelpers

/-! ### 2. Flat FLRW Cosmology (Section 4.1, Eq. (22)) -/

section ExactFLRW

/-- Coordinate domain `ℝ × ℝ³` of the flat FLRW chart. -/
@[expose] def flrwDomain : TopologicalSpace.Opens (Fin 4 → ℝ) := ⊤

/-- Diagonal metric coefficients `(1, a(x⁰)², a(x⁰)², a(x⁰)²)` of flat FLRW spacetime
`ds² = -(dx⁰)² + a(x⁰)² δ_{ij} dx^i dx^j`. -/
@[expose] def flrwCoeffs (a : ℝ → ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  fun K x ↦ if K = 0 then 1 else (a (x 0)) ^ 2

private lemma flrwCoeffs_smooth {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a) (K : Fin 4) :
    ContDiffOn ℝ ∞ (flrwCoeffs a K) flrwDomain := by
  unfold flrwCoeffs
  by_cases hK : K = 0
  · simp [hK, contDiffOn_const]
  · have ha4 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ (a (x 0)) ^ 2) :=
      (ha_sm.comp (diagProj 0).contDiff).pow 2
    simpa [hK] using ha4.contDiffOn (s := flrwDomain)

private lemma flrwCoeffs_pos {a : ℝ → ℝ} (ha_pos : ∀ t, 0 < a t)
    (K : Fin 4) (x : Fin 4 → ℝ) (_hx : x ∈ flrwDomain) :
    0 < flrwCoeffs a K x := by
  by_cases hK : K = 0
  · simp [flrwCoeffs, hK]
  · simp [flrwCoeffs, hK, sq_pos_of_pos (ha_pos (x 0))]

/-- Smooth nondegenerate Lorentzian metric `ds² = -(dx⁰)² + a(x⁰)² δ_{ij} dx^i dx^j` on
`flrwDomain`. -/
def flrwMetric {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := flrwDomain) :=
  diagLorentzMetric flrwDomain (flrwCoeffs a) (flrwCoeffs_smooth ha_sm) (flrwCoeffs_pos ha_pos)

/-- Lorentzian signature `IsLorentzianMetric 3` of `flrwMetric`. -/
theorem isLorentzianMetric_flrwMetric {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) :
    IsLorentzianMetric 3 (flrwMetric ha_sm ha_pos) :=
  isLorentzianMetric_diagLorentzMetric flrwDomain (flrwCoeffs a) (flrwCoeffs_smooth ha_sm)
    (flrwCoeffs_pos ha_pos)

/-- Future time orientation `∂_t` of `flrwMetric`. -/
def flrwTimeOrientation {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t) :
    TimeOrientation (flrwMetric ha_sm ha_pos) :=
  diagLorentzTimeOrientation flrwDomain (flrwCoeffs a) (flrwCoeffs_smooth ha_sm)
    (flrwCoeffs_pos ha_pos)

/-- Coordinate orientation of `flrwDomain`. -/
def flrwOrientation :
    TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 4 → ℝ) flrwDomain (Fin 4) :=
  diagLorentzOrientation flrwDomain

/-- Normalized coordinate restricted frame at `x ∈ flrwDomain`. -/
def flrwRestrictedFrame {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (x : flrwDomain) :
    RestrictedFrameFiber (isLorentzianMetric_flrwMetric ha_sm ha_pos)
      (flrwTimeOrientation ha_sm ha_pos) flrwOrientation x :=
  diagLorentzRestrictedFrame flrwDomain (flrwCoeffs a) (flrwCoeffs_smooth ha_sm)
    (flrwCoeffs_pos ha_pos) x

/-- Identification of `diagMassShellTimeVel` with `flrwTimeVel`. -/
theorem flrw_diagTimeVel_eq {a : ℝ → ℝ} (m : ℝ) (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) :
    diagMassShellTimeVel (flrwCoeffs a) m x w = flrwTimeVel m (a (x 0)) w := by
  have hsum : (∑ i : Fin 3, flrwCoeffs a (Fin.natAdd 1 i) x * w i ^ 2) =
      a (x 0) ^ 2 * ∑ i : Fin 3, w i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : Fin.natAdd 1 i ≠ (0 : Fin 4) := by
      intro h; have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega
    simp [flrwCoeffs, hne]
  have h0 : flrwCoeffs a 0 x = 1 := rfl
  have hflrw_tv : flrwTimeVel m (a (x 0)) w =
      Real.sqrt (m ^ 2 + a (x 0) ^ 2 * ∑ i : Fin 3, w i ^ 2) := rfl
  rw [diagMassShellTimeVel_def, hflrw_tv, h0, div_one, hsum]

/-- Spatial Christoffel quadratic contraction `Γ^k_{μν} v^μ v^ν = 2 a' a⁻¹ v⁰ v^k` (`k = 1, 2, 3`)
for flat FLRW spacetime. -/
theorem flrw_diagChristoffel_spatial {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a)
    (ha_pos : ∀ t, 0 < a t) (x v : Fin 4 → ℝ) (i : Fin 3) :
    diagChristoffel (flrwCoeffs a) x v v (Fin.natAdd 1 i) =
      2 * deriv a (x 0) * (a (x 0))⁻¹ * v 0 * v (Fin.natAdd 1 i) := by
  have ha_diff : DifferentiableAt ℝ a (x 0) := ha_sm.contDiffAt.differentiableAt (by simp)
  have hsq : HasDerivAt (fun t ↦ (a t) ^ 2) (2 * a (x 0) * deriv a (x 0)) (x 0) := by
    convert (ha_diff.hasDerivAt).pow 2 using 1; ring
  have hne : Fin.natAdd 1 i ≠ (0 : Fin 4) := by
    intro h; have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega
  have hstd0 : diagStdVec (Fin.natAdd 1 i) 0 = 0 := by
    rw [diagStdVec_apply, Pi.single_eq_of_ne hne.symm]
  have hfK : ∀ L : Fin 4, fderiv ℝ (flrwCoeffs a L) x (diagStdVec (Fin.natAdd 1 i)) = 0 := by
    intro L
    by_cases hL : L = 0
    · have hcon : flrwCoeffs a L = fun _ ↦ 1 := by funext y; simp [flrwCoeffs, hL]
      rw [hcon, show (fun _ : Fin 4 → ℝ ↦ (1 : ℝ)) = Function.const (Fin 4 → ℝ) 1 from rfl,
        fderiv_const]; rfl
    · have hfun : flrwCoeffs a L = fun y ↦ (a (y 0)) ^ 2 := by funext y; simp [flrwCoeffs, hL]
      rw [hfun, fderiv_comp_coord4_apply 0 x _ hsq, hstd0, mul_zero]
  have hfv : fderiv ℝ (flrwCoeffs a (Fin.natAdd 1 i)) x v =
      2 * a (x 0) * deriv a (x 0) * v 0 := by
    have hfun : flrwCoeffs a (Fin.natAdd 1 i) = fun y ↦ (a (y 0)) ^ 2 := by
      funext y; simp [flrwCoeffs, hne]
    rw [hfun, fderiv_comp_coord4_apply 0 x v hsq]
  rw [diagChristoffel_apply]
  have hsum0 : (∑ L : Fin 4, minkowskiSign 3 L *
      fderiv ℝ (flrwCoeffs a L) x (diagStdVec (Fin.natAdd 1 i)) * v L * v L) = 0 :=
    Finset.sum_eq_zero fun L _ ↦ by rw [hfK L, mul_zero, zero_mul, zero_mul]
  rw [hsum0, mul_zero, sub_zero, hfv]
  have ha_ne : a (x 0) ≠ 0 := (ha_pos (x 0)).ne'
  simp only [flrwCoeffs, hne, ite_false]
  field_simp [ha_ne]
  ring

/-- Convert a FLRW coordinate function `f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ` to a 4-vector
coordinate function `(Fin 4 → ℝ) → (Fin 3 → ℝ) → ℝ`. -/
@[expose] def flrwToCoord (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) (w : Fin 3 → ℝ) : ℝ :=
  f (x 0) (fun i ↦ x (Fin.natAdd 1 i)) w

private lemma flrw_fderiv_base_zero {f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} {w : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ (fun y ↦ flrwToCoord f y w) x) :
    fderiv ℝ (fun y ↦ flrwToCoord f y w) x (diagStdVec 0) =
      deriv (fun s ↦ f s (fun j ↦ x (Fin.natAdd 1 j)) w) (x 0) := by
  rw [fderiv_diagStdVec_eq_deriv 0 hf]
  congr 1; funext s
  simp only [flrwToCoord, Function.update_self]
  congr 1; funext j
  have hne : Fin.natAdd 1 j ≠ (0 : Fin 4) := by
    intro h; have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega
  rw [Function.update_of_ne hne]

private lemma flrw_fderiv_base_spatial {f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} {w : Fin 3 → ℝ} (i : Fin 3)
    (hf : DifferentiableAt ℝ (fun y ↦ flrwToCoord f y w) x) :
    fderiv ℝ (fun y ↦ flrwToCoord f y w) x (diagStdVec (Fin.natAdd 1 i)) =
      fderiv ℝ (fun y3 ↦ f (x 0) y3 w) (fun j ↦ x (Fin.natAdd 1 j)) (Pi.single i 1) := by
  let x3 : Fin 3 → ℝ := fun j ↦ x (Fin.natAdd 1 j)
  have hL : DifferentiableAt ℝ (fun y3 : Fin 3 → ℝ ↦ f (x 0) y3 w) x3 := by
    let incl : (Fin 3 → ℝ) → Fin 4 → ℝ := fun y3 K ↦ Fin.cases (x 0) y3 K
    have hincl : HasFDerivAt incl
        (ContinuousLinearMap.pi (Fin.cases (0 : (Fin 3 → ℝ) →L[ℝ] ℝ)
          (fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j))) x3 := by
      rw [hasFDerivAt_pi]
      refine Fin.cases ?_ ?_
      · simpa using hasFDerivAt_const (𝕜 := ℝ) (x 0) x3
      · intro j
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hx_eq : incl x3 = x := by
      ext K; refine Fin.cases rfl (fun j ↦ ?_) K
      have hsj : Fin.succ j = Fin.natAdd 1 j := Fin.ext (Nat.add_comm j.1 1)
      dsimp only [incl, x3]
      rw [Fin.cases_succ, ← hsj]
    have hcomp : (fun y3 : Fin 3 → ℝ ↦ f (x 0) y3 w) =
        (fun y ↦ flrwToCoord f y w) ∘ incl := by
      funext y3; simp only [comp_apply, flrwToCoord, incl, Fin.cases_zero]
      congr 1; funext j
      have hsj : Fin.succ j = Fin.natAdd 1 j := Fin.ext (Nat.add_comm j.1 1)
      rw [← hsj, Fin.cases_succ]
    rw [hcomp]
    exact (hx_eq ▸ hf).comp x3 hincl.differentiableAt
  rw [fderiv_diagStdVec_eq_deriv (Fin.natAdd 1 i) hf, fderiv_single_fin3_eq_deriv i hL]
  congr 1; funext s
  have hne : (0 : Fin 4) ≠ Fin.natAdd 1 i := by
    intro h; have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega
  simp only [flrwToCoord, Function.update_of_ne hne]
  congr 1; funext j
  by_cases hj : j = i
  · subst hj; simp
  · have hnej : Fin.natAdd 1 j ≠ Fin.natAdd 1 i := fun h ↦ hj (Fin.natAdd_injective 3 1 h)
    simp [hj, hnej, x3]

private lemma flrw_diagCoord_pointwise_iff
    {m σ : ℝ} {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} (x : Fin 4 → ℝ) (w : Fin 3 → ℝ)
    (hdx : DifferentiableAt ℝ (fun y ↦ flrwToCoord f y w) x) :
    let t := x 0
    let x3 : Fin 3 → ℝ := fun i ↦ x (Fin.natAdd 1 i)
    let f_coord := flrwToCoord f
    let v := diagFullVel (flrwCoeffs a) m x w
    ((diagMassShellTimeVel (flrwCoeffs a) m x w *
        fderiv ℝ (fun y ↦ f_coord y w) x (diagStdVec 0) +
        ∑ i : Fin 3, w i * fderiv ℝ (fun y ↦ f_coord y w) x (diagStdVec (Fin.natAdd 1 i))) -
        ∑ i : Fin 3, diagChristoffel (flrwCoeffs a) x v v (Fin.natAdd 1 i) *
          fderiv ℝ (fun w' ↦ f_coord x w') w (Pi.single i 1) =
      (σ ^ 2 / 2) *
        ((∑ i : Fin 3, ∑ j : Fin 3,
          ((if i = j then (1 : ℝ) else 0) / flrwCoeffs a (Fin.natAdd 1 i) x +
            w i * w j / m ^ 2) *
            fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
          ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1))) ↔
    (flrwGeodesicSprayOf m a f t x3 w = (σ ^ 2 / 2) * flrwVerticalLaplacianOf m a f t x3 w) := by
  intro t x3 f_coord v
  rw [flrw_diagTimeVel_eq, flrw_fderiv_base_zero hdx]
  have hsp : (∑ i : Fin 3, w i *
      fderiv ℝ (fun y ↦ f_coord y w) x (diagStdVec (Fin.natAdd 1 i))) =
      ∑ i : Fin 3, w i * fderiv ℝ (fun y' ↦ f t y' w) x3 (Pi.single i 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [flrw_fderiv_base_spatial i hdx]
  have hchr : (∑ i : Fin 3, diagChristoffel (flrwCoeffs a) x v v (Fin.natAdd 1 i) *
      fderiv ℝ (fun w' ↦ f_coord x w') w (Pi.single i 1)) =
      flrwTimeVel m (a t) w * (2 * deriv a t * (a t)⁻¹ *
        ∑ i : Fin 3, w i * fderiv ℝ (fun w' ↦ f t x3 w') w (Pi.single i 1)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [flrw_diagChristoffel_spatial ha_sm ha_pos x v i]
    have hv0 : v 0 = flrwTimeVel m (a t) w := by
      simp only [v, diagFullVel_zero, flrw_diagTimeVel_eq]; rfl
    have hvi : v (Fin.natAdd 1 i) = w i := diagFullVel_natAdd _ _ _ _ i
    rw [hv0, hvi]
    dsimp only [f_coord, flrwToCoord, t, x3]
    ring
  have hlap : (∑ i : Fin 3, ∑ j : Fin 3,
        ((if i = j then (1 : ℝ) else 0) / flrwCoeffs a (Fin.natAdd 1 i) x +
          w i * w j / m ^ 2) *
          fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
        ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1) =
      flrwVerticalLaplacianOf m a f t x3 w := by
    have hfun : f_coord x = fun w' ↦ f t x3 w' := funext fun _ ↦ rfl
    have hflrw_lap : flrwVerticalLaplacianOf m a f t x3 w =
        (∑ i : Fin 3, ∑ j : Fin 3,
          ((if i = j then (1 : ℝ) else 0) / (a t) ^ 2 + w i * w j / m ^ 2) *
            fderiv ℝ (fun u ↦ fderiv ℝ (fun w' ↦ f t x3 w') u (Pi.single j 1)) w
              (Pi.single i 1)) +
          ∑ i : Fin 3, (3 * w i / m ^ 2) *
            fderiv ℝ (fun w' ↦ f t x3 w') w (Pi.single i 1) := rfl
    rw [hflrw_lap, hfun]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_) rfl
    have hne : Fin.natAdd 1 i ≠ (0 : Fin 4) := by
      intro h; have := congrArg Fin.val h; dsimp [Fin.natAdd] at this; omega
    simp [flrwCoeffs, hne, x3, t]
  have hflrw_sp : flrwGeodesicSprayOf m a f t x3 w =
      flrwTimeVel m (a t) w * (deriv (fun s ↦ f s x3 w) t -
        2 * deriv a t * (a t)⁻¹ *
          ∑ i : Fin 3, w i * fderiv ℝ (fun w' ↦ f t x3 w') w (Pi.single i 1)) +
        ∑ i : Fin 3, w i * fderiv ℝ (fun y' ↦ f t y' w) x3 (Pi.single i 1) := rfl
  rw [hsp, hchr, hlap, hflrw_sp]
  have hlhs : flrwTimeVel m (a t) w * deriv (fun s ↦ f s x3 w) t +
        ∑ i : Fin 3, w i * fderiv ℝ (fun y' ↦ f t y' w) x3 (Pi.single i 1) -
        flrwTimeVel m (a t) w * (2 * deriv a t * (a t)⁻¹ *
          ∑ i : Fin 3, w i * fderiv ℝ (fun w' ↦ f t x3 w') w (Pi.single i 1)) =
      flrwTimeVel m (a t) w * (deriv (fun s ↦ f s x3 w) t -
        2 * deriv a t * (a t)⁻¹ *
          ∑ i : Fin 3, w i * fderiv ℝ (fun w' ↦ f t x3 w') w (Pi.single i 1)) +
        ∑ i : Fin 3, w i * fderiv ℝ (fun y' ↦ f t y' w) x3 (Pi.single i 1) := by ring
  rw [hlhs]

/-- Equivalence between `DiagFokkerPlanckCoord` and `SatisfiesFLRWFokkerPlanckOf`. -/
theorem flrw_diagCoord_iff_coordinateFP
    {m σ : ℝ} {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hf_diff : ∀ t x w,
      DifferentiableAt ℝ (fun y ↦ flrwToCoord f y w) (prependCoord (n := 3) t x)) :
    DiagFokkerPlanckCoord flrwDomain (flrwCoeffs a) m σ (flrwToCoord f) ↔
      SatisfiesFLRWFokkerPlanckOf m σ a f := by
  constructor
  · intro h t x3 w
    have h1 := (flrw_diagCoord_pointwise_iff ha_sm ha_pos (prependCoord (n := 3) t x3) w
      (hf_diff t x3 w)).mp (h (prependCoord (n := 3) t x3) trivial w)
    have ht0 : (prependCoord (n := 3) t x3) 0 = t := rfl
    have hx3 : (fun i : Fin 3 ↦ (prependCoord (n := 3) t x3) (Fin.natAdd 1 i)) = x3 :=
      funext fun i ↦ prependCoord_natAdd t x3 i
    simpa only [ht0, hx3] using h1
  · intro h x _ w
    have hpx : prependCoord (n := 3) (x 0) (fun i ↦ x (Fin.natAdd 1 i)) = x := by
      ext K; refine Fin.cases rfl (fun j ↦ ?_) K
      have hsj : Fin.succ j = Fin.natAdd 1 j := Fin.ext (Nat.add_comm j.1 1)
      rw [hsj, prependCoord_natAdd]
    have hdx : DifferentiableAt ℝ (fun y ↦ flrwToCoord f y w) x :=
      hpx ▸ hf_diff (x 0) (fun i ↦ x (Fin.natAdd 1 i)) w
    exact (flrw_diagCoord_pointwise_iff ha_sm ha_pos x w hdx).mpr
      (h (x 0) (fun i ↦ x (Fin.natAdd 1 i)) w)

/-- Pointwise flat FLRW forward bridge at a regular `C²` point `(prependCoord t x, w)`. -/
theorem flrw_geometricFP_to_coordinateFP_at
    {m σ : ℝ} (hm : 0 < m) {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := flrwDomain)) → ℝ}
    (t : ℝ) (x w : Fin 3 → ℝ)
    (hf_c2 : ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat flrwDomain f p.1 p.2)
      (prependCoord (n := 3) t x, diagFullVel (flrwCoeffs a) m (prependCoord (n := 3) t x) w))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_flrwMetric ha_sm ha_pos)
      (τ_or := flrwTimeOrientation ha_sm ha_pos) (o := flrwOrientation)
      (flrwMetric ha_sm ha_pos) m σ f) :
    let f₇ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun t' x' w' ↦
      diagFlat flrwDomain f (prependCoord (n := 3) t' x')
        (diagFullVel (flrwCoeffs a) m (prependCoord (n := 3) t' x') w')
    flrwGeodesicSprayOf m a f₇ t x w = (σ ^ 2 / 2) * flrwVerticalLaplacianOf m a f₇ t x w := by
  intro f₇
  let y₀ : Fin 4 → ℝ := prependCoord (n := 3) t x
  let x₀ : flrwDomain := ⟨y₀, trivial⟩
  have hu_pde := diagLorentz_massShell_pde_at (flrwCoeffs_smooth ha_sm) (flrwCoeffs_pos ha_pos) hm
    x₀ w hf_c2 hfp
  have hfl : flrwToCoord f₇ =
      fun y w' ↦ diagFlat flrwDomain f y (diagFullVel (flrwCoeffs a) m y w') := by
    funext y w'
    have hpx : prependCoord (n := 3) (y 0) (fun i ↦ y (Fin.natAdd 1 i)) = y := by
      ext K; refine Fin.cases rfl (fun j ↦ ?_) K
      have hsj : Fin.succ j = Fin.natAdd 1 j := Fin.ext (Nat.add_comm j.1 1)
      rw [hsj, prependCoord_natAdd]
    simp only [flrwToCoord, f₇, hpx]
  have hdx : DifferentiableAt ℝ (fun y ↦ flrwToCoord f₇ y w) y₀ := by
    rw [hfl]
    have hfull : DifferentiableAt ℝ (fun y ↦ diagFullVel (flrwCoeffs a) m y w) y₀ :=
      (contDiffAt_diagFullVel_base (flrwCoeffs_smooth ha_sm) (flrwCoeffs_pos ha_pos) hm
        x₀ w).differentiableAt (by simp)
    exact (hf_c2.differentiableAt (by decide)).comp y₀ (differentiableAt_id.prodMk hfull)
  rw [← hfl] at hu_pde
  have hpt := (flrw_diagCoord_pointwise_iff ha_sm ha_pos y₀ w hdx).mp hu_pde
  have hy0 : y₀ 0 = t := rfl
  have hy3 : (fun i : Fin 3 ↦ y₀ (Fin.natAdd 1 i)) = x :=
    funext fun i ↦ prependCoord_natAdd t x i
  simpa only [y₀, hy0, hy3] using hpt

/-- **Flat FLRW forward bridge**: any `C²` intrinsic geometric solution `f : T(flrwDomain) → ℝ` of
`SatisfiesMassShellFokkerPlanck` for `flrwMetric` restricts to a solution of
`SatisfiesFLRWFokkerPlanckOf` (Eq. (22)). -/
theorem flrw_geometricFP_to_coordinateFP
    {m σ : ℝ} (hm : 0 < m) {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := flrwDomain)) → ℝ}
    (hf_c2 : ∀ x ∈ flrwDomain, ∀ w : Fin 3 → ℝ,
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat flrwDomain f p.1 p.2)
        (x, diagFullVel (flrwCoeffs a) m x w))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_flrwMetric ha_sm ha_pos)
      (τ_or := flrwTimeOrientation ha_sm ha_pos) (o := flrwOrientation)
      (flrwMetric ha_sm ha_pos) m σ f) :
    SatisfiesFLRWFokkerPlanckOf m σ a
      (fun t x w ↦
        diagFlat flrwDomain f (prependCoord (n := 3) t x)
          (diagFullVel (flrwCoeffs a) m (prependCoord (n := 3) t x) w)) := by
  intro t x w
  exact flrw_geometricFP_to_coordinateFP_at hm ha_sm ha_pos t x w
    (hf_c2 (prependCoord (n := 3) t x) trivial w) hfp

/-- **Flat FLRW geometric symmetry reduction**: an `E(3)`-invariant `C²` intrinsic solution of
`SatisfiesMassShellFokkerPlanck` on `flrwMetric` solves both the `(x⁰, v)` and `(x⁰, p)` reduced
FLRW PDEs `SatisfiesFLRWReducedVelocityFPOf` and `SatisfiesFLRWReducedMomentumFPOf`. -/
theorem flrw_geometricFP_to_reduced
    {m σ : ℝ} (hm : 0 < m) {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 (Function.uncurry F))
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (M := flrwDomain)) → ℝ}
    (hf_c2 : ∀ x ∈ flrwDomain, ∀ w : Fin 3 → ℝ,
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ diagFlat flrwDomain f p.1 p.2)
        (x, diagFullVel (flrwCoeffs a) m x w))
    (hf_symm : ∀ t x w,
      diagFlat flrwDomain f (prependCoord (n := 3) t x)
          (diagFullVel (flrwCoeffs a) m (prependCoord (n := 3) t x) w) =
        F t ((a t) ^ 2 * flrwSpatialNorm w))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_flrwMetric ha_sm ha_pos)
      (τ_or := flrwTimeOrientation ha_sm ha_pos) (o := flrwOrientation)
      (flrwMetric ha_sm ha_pos) m σ f) :
    SatisfiesFLRWReducedVelocityFPOf m σ a (fun t v_norm ↦ F t ((a t) ^ 2 * v_norm)) ∧
      SatisfiesFLRWReducedMomentumFPOf m σ a F := by
  have hcoord : SatisfiesFLRWFokkerPlanckOf m σ a
      (fun t _ w ↦ F t ((a t) ^ 2 * flrwSpatialNorm w)) := by
    have h0 := flrw_geometricFP_to_coordinateFP hm ha_sm ha_pos hf_c2 hfp
    have hfun : (fun t x w ↦ diagFlat flrwDomain f (prependCoord (n := 3) t x)
        (diagFullVel (flrwCoeffs a) m (prependCoord (n := 3) t x) w)) =
        fun t _ w ↦ F t ((a t) ^ 2 * flrwSpatialNorm w) := by
      funext t x w; exact hf_symm t x w
    rwa [hfun] at h0
  refine ⟨?_, flrw_symmetric_fp_p_reduction hm a (ha_sm.differentiable (by simp)) ha_pos F hF
    hcoord⟩
  refine flrw_symmetric_fp_v_reduction hm a ha_pos _ (fun t ↦ ?_) hcoord
  exact (hF.comp (contDiff_const.prodMk contDiff_id)).comp (contDiff_const.mul contDiff_id)

/-- **Flat FLRW converse bridge**: any `C²` coordinate solution `f₇` of
`SatisfiesFLRWFokkerPlanckOf` lifts via `diagCoordExtension` to an intrinsic solution of
`SatisfiesMassShellFokkerPlanck` on `(flrwDomain, flrwMetric)`. -/
theorem flrw_coordinateFP_to_geometricFP
    {m σ : ℝ} (hm : 0 < m) {a : ℝ → ℝ} (ha_sm : ContDiff ℝ ∞ a) (ha_pos : ∀ t, 0 < a t)
    {f₇ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hf_c2 : ContDiff ℝ 2 (fun q : (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦ flrwToCoord f₇ q.1 q.2))
    (hfp : SatisfiesFLRWFokkerPlanckOf m σ a f₇) :
    SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_flrwMetric ha_sm ha_pos)
      (τ_or := flrwTimeOrientation ha_sm ha_pos) (o := flrwOrientation)
      (flrwMetric ha_sm ha_pos) m σ (diagCoordExtension flrwDomain (flrwToCoord f₇)) := by
  have hf_diff : ∀ t x w,
      DifferentiableAt ℝ (fun y ↦ flrwToCoord f₇ y w) (prependCoord (n := 3) t x) := by
    intro t x w
    have hg : (fun y : Fin 4 → ℝ ↦ flrwToCoord f₇ y w) =
        (fun q : (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦ flrwToCoord f₇ q.1 q.2) ∘ fun y ↦ (y, w) := rfl
    rw [hg]
    exact (hf_c2.differentiable (by decide) (prependCoord (n := 3) t x, w)).comp
      (prependCoord (n := 3) t x) (differentiableAt_id.prodMk (differentiableAt_const w))
  exact diagCoord_to_satisfiesMassShellFokkerPlanck (flrwCoeffs_smooth ha_sm)
    (flrwCoeffs_pos ha_pos) hm hf_c2.contDiffOn
    ((flrw_diagCoord_iff_coordinateFP ha_sm ha_pos hf_diff).mpr hfp)

end ExactFLRW

/-! ### 3. Exterior Schwarzschild Spacetime (Section 4.2, Eq. (23)) -/

section ExactSchwarzschild

/-- Coordinate domain `{x | r_s < x₁ ∧ 0 < x₁ ∧ sin x₂ ≠ 0}` of the exterior Schwarzschild
chart `(t, r, θ, φ)`. -/
@[expose] def schwarzschildDomain (r_s : ℝ) : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {x | r_s < x 1 ∧ 0 < x 1 ∧ Real.sin (x 2) ≠ 0}
  is_open' := (isOpen_lt continuous_const (continuous_apply 1)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 2)) continuous_const))

/-- Diagonal metric coefficients `(1 - r_s/r, (1 - r_s/r)⁻¹, r², r² sin²θ)` of exterior
Schwarzschild spacetime. -/
@[expose] def schwarzschildCoeffs (r_s : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun x ↦ 1 - r_s / x 1, fun x ↦ (1 - r_s / x 1)⁻¹, fun x ↦ (x 1) ^ 2,
    fun x ↦ (x 1) ^ 2 * (Real.sin (x 2)) ^ 2]

private lemma schwarzschildCoeffs_0 (r_s : ℝ) (x : Fin 4 → ℝ) :
    schwarzschildCoeffs r_s 0 x = 1 - r_s / x 1 := rfl
private lemma schwarzschildCoeffs_1 (r_s : ℝ) (x : Fin 4 → ℝ) :
    schwarzschildCoeffs r_s 1 x = (1 - r_s / x 1)⁻¹ := rfl
private lemma schwarzschildCoeffs_2 (r_s : ℝ) (x : Fin 4 → ℝ) :
    schwarzschildCoeffs r_s 2 x = (x 1) ^ 2 := rfl
private lemma schwarzschildCoeffs_3 (r_s : ℝ) (x : Fin 4 → ℝ) :
    schwarzschildCoeffs r_s 3 x = (x 1) ^ 2 * (Real.sin (x 2)) ^ 2 := rfl

private lemma schwarzschild_factor_pos {r_s r : ℝ} (hgt : r_s < r) (hr : 0 < r) :
    0 < 1 - r_s / r := by
  have : 1 - r_s / r = (r - r_s) / r := by field_simp [hr.ne']
  rw [this]
  exact div_pos (sub_pos.mpr hgt) hr

private lemma schwarzschildCoeffs_smooth (r_s : ℝ) (K : Fin 4) :
    ContDiffOn ℝ ∞ (schwarzschildCoeffs r_s K) (schwarzschildDomain r_s) := by
  fin_cases K
  · refine contDiffOn_const.sub (contDiffOn_const.div (diagProj 1).contDiff.contDiffOn ?_)
    intro x hx; change r_s < x 1 ∧ 0 < x 1 ∧ Real.sin (x 2) ≠ 0 at hx; exact hx.2.1.ne'
  · refine ContDiffOn.inv ?_ ?_
    · refine contDiffOn_const.sub (contDiffOn_const.div (diagProj 1).contDiff.contDiffOn ?_)
      intro x hx; change r_s < x 1 ∧ 0 < x 1 ∧ Real.sin (x 2) ≠ 0 at hx; exact hx.2.1.ne'
    · intro x hx
      change r_s < x 1 ∧ 0 < x 1 ∧ Real.sin (x 2) ≠ 0 at hx
      exact (schwarzschild_factor_pos hx.1 hx.2.1).ne'
  · exact ((diagProj 1).contDiff.pow 2).contDiffOn
  · refine (((diagProj 1).contDiff.pow 2).mul ?_).contDiffOn
    exact (Real.contDiff_sin.comp (diagProj 2).contDiff).pow 2

private lemma schwarzschildCoeffs_pos (r_s : ℝ) (K : Fin 4) (x : Fin 4 → ℝ)
    (hx : x ∈ schwarzschildDomain r_s) :
    0 < schwarzschildCoeffs r_s K x := by
  change r_s < x 1 ∧ 0 < x 1 ∧ Real.sin (x 2) ≠ 0 at hx
  fin_cases K
  · exact schwarzschild_factor_pos hx.1 hx.2.1
  · exact inv_pos.mpr (schwarzschild_factor_pos hx.1 hx.2.1)
  · exact sq_pos_of_pos hx.2.1
  · exact mul_pos (sq_pos_of_pos hx.2.1) (sq_pos_of_ne_zero hx.2.2)

/-- Smooth nondegenerate exterior Schwarzschild Lorentzian metric on `schwarzschildDomain r_s`. -/
def schwarzschildMetric (r_s : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := schwarzschildDomain r_s) :=
  diagLorentzMetric (schwarzschildDomain r_s) (schwarzschildCoeffs r_s)
    (schwarzschildCoeffs_smooth r_s) (schwarzschildCoeffs_pos r_s)

/-- Lorentzian signature `IsLorentzianMetric 3` of `schwarzschildMetric`. -/
theorem isLorentzianMetric_schwarzschildMetric (r_s : ℝ) :
    IsLorentzianMetric 3 (schwarzschildMetric r_s) :=
  isLorentzianMetric_diagLorentzMetric (schwarzschildDomain r_s) (schwarzschildCoeffs r_s)
    (schwarzschildCoeffs_smooth r_s) (schwarzschildCoeffs_pos r_s)

/-- Future time orientation `∂_t` of `schwarzschildMetric`. -/
def schwarzschildTimeOrientation (r_s : ℝ) :
    TimeOrientation (schwarzschildMetric r_s) :=
  diagLorentzTimeOrientation (schwarzschildDomain r_s) (schwarzschildCoeffs r_s)
    (schwarzschildCoeffs_smooth r_s) (schwarzschildCoeffs_pos r_s)

/-- Coordinate orientation of `schwarzschildDomain r_s`. -/
def schwarzschildOrientation (r_s : ℝ) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, Fin 4 → ℝ) (schwarzschildDomain r_s) (Fin 4) :=
  diagLorentzOrientation (schwarzschildDomain r_s)

/-- Normalized coordinate restricted frame at `x ∈ schwarzschildDomain r_s`. -/
def schwarzschildRestrictedFrame (r_s : ℝ) (x : schwarzschildDomain r_s) :
    RestrictedFrameFiber (isLorentzianMetric_schwarzschildMetric r_s)
      (schwarzschildTimeOrientation r_s) (schwarzschildOrientation r_s) x :=
  diagLorentzRestrictedFrame (schwarzschildDomain r_s) (schwarzschildCoeffs r_s)
    (schwarzschildCoeffs_smooth r_s) (schwarzschildCoeffs_pos r_s) x

/-- Identification of `diagMassShellTimeVel` with `schwarzschildTimeVel`. -/
theorem schwarzschild_diagTimeVel_eq {r_s m : ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain r_s) (w : Fin 3 → ℝ) :
    diagMassShellTimeVel (schwarzschildCoeffs r_s) m x w =
      schwarzschildTimeVel m r_s (x 1) (x 2) (w 0) (w 1) (w 2) := by
  change r_s < x 1 ∧ 0 < x 1 ∧ Real.sin (x 2) ≠ 0 at hx
  have hr : x 1 ≠ 0 := hx.2.1.ne'
  have hrs : x 1 - r_s ≠ 0 := (sub_pos.mpr hx.1).ne'
  have hsch_tv : schwarzschildTimeVel m r_s (x 1) (x 2) (w 0) (w 1) (w 2) =
      Real.sqrt ((x 1 / (x 1 - r_s)) * (m ^ 2 +
        ((x 1 / (x 1 - r_s)) * w 0 ^ 2 + (x 1) ^ 2 * (w 1 ^ 2 + Real.sin (x 2) ^ 2 * w 2 ^ 2)))) :=
    rfl
  rw [diagMassShellTimeVel_def, hsch_tv]
  simp only [Fin.sum_univ_three, Fin.isValue]
  rw [show Fin.natAdd 1 (0 : Fin 3) = 1 from rfl, show Fin.natAdd 1 (1 : Fin 3) = 2 from rfl,
    show Fin.natAdd 1 (2 : Fin 3) = 3 from rfl,
    schwarzschildCoeffs_0, schwarzschildCoeffs_1, schwarzschildCoeffs_2, schwarzschildCoeffs_3]
  congr 1; field_simp [hr, hrs]; ring

/-- Spatial Christoffel quadratic contractions `Γ^k_{μν} v^μ v^ν` (`k = 1, 2, 3`) of exterior
Schwarzschild spacetime. -/
theorem schwarzschild_diagChristoffel_spatial {r_s m : ℝ} (hm : 0 < m) {x : Fin 4 → ℝ}
    (hx : x ∈ schwarzschildDomain r_s) (w : Fin 3 → ℝ) :
    let v := diagFullVel (schwarzschildCoeffs r_s) m x w
    let r := x 1
    let θ := x 2
    diagChristoffel (schwarzschildCoeffs r_s) x v v 1 =
        (1 / (2 * r ^ 2)) *
          (r_s * m ^ 2 + (3 * r_s - 2 * r) * r ^ 2 * (w 1 ^ 2 + Real.sin θ ^ 2 * w 2 ^ 2)) ∧
      diagChristoffel (schwarzschildCoeffs r_s) x v v 2 =
        (1 / r) * (2 * w 0 * w 1 - r * Real.sin θ * Real.cos θ * w 2 ^ 2) ∧
      diagChristoffel (schwarzschildCoeffs r_s) x v v 3 =
        (1 / r) * (2 * w 0 * w 2 + 2 * r * w 1 * w 2 * (Real.cos θ / Real.sin θ)) := by
  intro v r θ
  have hx' : r_s < r ∧ 0 < r ∧ Real.sin θ ≠ 0 := hx
  have hr : r ≠ 0 := hx'.2.1.ne'
  have hrs : r - r_s ≠ 0 := (sub_pos.mpr hx'.1).ne'
  have hfac : 1 - r_s / r ≠ 0 := (schwarzschild_factor_pos hx'.1 hx'.2.1).ne'
  have hsin : Real.sin θ ≠ 0 := hx'.2.2
  have hd0 : HasDerivAt (fun s : ℝ ↦ 1 - r_s / s) (r_s / r ^ 2) r := by
    have hfun : (fun s : ℝ ↦ 1 - r_s / s) = fun s ↦ 1 - r_s * s⁻¹ := by
      funext s; rw [div_eq_mul_inv]
    rw [hfun]
    convert ((hasDerivAt_inv hr).const_mul r_s).const_sub (1 : ℝ) using 1
    ring
  have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - r_s / s)⁻¹) (-(r_s / r ^ 2) / (1 - r_s / r) ^ 2) r :=
    hd0.inv hfac
  have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    convert hasDerivAt_pow 2 r using 1; ring
  have hdsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    convert (Real.hasDerivAt_sin θ).pow 2 using 1; ring
  have hA0 : ∀ a, fderiv ℝ (schwarzschildCoeffs r_s 0) x a = (r_s / r ^ 2) * a 1 := fun a ↦ by
    change fderiv ℝ (fun y : Fin 4 → ℝ ↦ 1 - r_s / y 1) x a = _
    exact fderiv_comp_coord4_apply 1 x a hd0
  have hA1 : ∀ a, fderiv ℝ (schwarzschildCoeffs r_s 1) x a =
      (-(r_s / r ^ 2) / (1 - r_s / r) ^ 2) * a 1 := fun a ↦ by
    change fderiv ℝ (fun y : Fin 4 → ℝ ↦ (1 - r_s / y 1)⁻¹) x a = _
    exact fderiv_comp_coord4_apply 1 x a hd1
  have hA2 : ∀ a, fderiv ℝ (schwarzschildCoeffs r_s 2) x a = (2 * r) * a 1 := fun a ↦ by
    change fderiv ℝ (fun y : Fin 4 → ℝ ↦ (y 1) ^ 2) x a = _
    exact fderiv_comp_coord4_apply 1 x a hd2
  have hA3 : ∀ a, fderiv ℝ (schwarzschildCoeffs r_s 3) x a =
      (2 * r) * a 1 * Real.sin θ ^ 2 + r ^ 2 * (2 * Real.sin θ * Real.cos θ * a 2) := fun a ↦ by
    change fderiv ℝ (fun y : Fin 4 → ℝ ↦ (y 1) ^ 2 * Real.sin (y 2) ^ 2) x a = _
    exact fderiv_mul_coord12 x a hd2 hdsin2
  have hv0sq : (1 - r_s / r) * v 0 ^ 2 =
      m ^ 2 + (1 - r_s / r)⁻¹ * w 0 ^ 2 + r ^ 2 * (w 1 ^ 2 + Real.sin θ ^ 2 * w 2 ^ 2) := by
    have harg := diagMassShellTimeVel_arg_pos (A := schwarzschildCoeffs r_s) (m := m) hm
      (schwarzschildCoeffs_pos r_s · x hx) w
    have hsq := Real.sq_sqrt harg.le
    have hv0e : v 0 = diagMassShellTimeVel (schwarzschildCoeffs r_s) m x w := rfl
    rw [hv0e, diagMassShellTimeVel_def, hsq]
    simp only [Fin.sum_univ_three, Fin.isValue]
    rw [show Fin.natAdd 1 (0 : Fin 3) = 1 from rfl, show Fin.natAdd 1 (1 : Fin 3) = 2 from rfl,
      show Fin.natAdd 1 (2 : Fin 3) = 3 from rfl,
      schwarzschildCoeffs_0, schwarzschildCoeffs_1, schwarzschildCoeffs_2, schwarzschildCoeffs_3]
    change (1 - r_s / r) * ((m ^ 2 + ((1 - r_s / r)⁻¹ * w 0 ^ 2 + r ^ 2 * w 1 ^ 2 +
      r ^ 2 * Real.sin θ ^ 2 * w 2 ^ 2)) / (1 - r_s / r)) = _
    field_simp [hfac, hr]
    ring
  have hv1 : v 1 = w 0 := diagFullVel_natAdd _ _ _ _ 0
  have hv2 : v 2 = w 1 := diagFullVel_natAdd _ _ _ _ 1
  have hv3 : v 3 = w 2 := diagFullVel_natAdd _ _ _ _ 2
  refine ⟨?_, ?_, ?_⟩
  · rw [diagChristoffel_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, hA0, hA1, hA2, hA3, diagStdVec_apply, Pi.single_apply,
      minkowskiSign_def, Fin.reduceEq, ite_true, ite_false]
    rw [schwarzschildCoeffs_1, show x 1 = r from rfl, hv1, hv2, hv3]
    have hv0' : v 0 * v 0 = (1 - r_s / r)⁻¹ *
        (m ^ 2 + (1 - r_s / r)⁻¹ * w 0 ^ 2 + r ^ 2 * (w 1 ^ 2 + Real.sin θ ^ 2 * w 2 ^ 2)) := by
      calc v 0 * v 0 = v 0 ^ 2 := (sq _).symm
        _ = (1 - r_s / r)⁻¹ * ((1 - r_s / r) * v 0 ^ 2) := by field_simp [hfac]
        _ = _ := by rw [hv0sq]
    rw [show -1 * (r_s / r ^ 2 * 1) * v 0 * v 0 = -(r_s / r ^ 2) * (v 0 * v 0) by ring, hv0']
    field_simp [hr, hrs, hfac]
    ring
  · rw [diagChristoffel_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, hA0, hA1, hA2, hA3, diagStdVec_apply, Pi.single_apply,
      minkowskiSign_def, Fin.reduceEq, ite_true, ite_false]
    rw [schwarzschildCoeffs_2, show x 1 = r from rfl, hv1, hv2, hv3]
    field_simp [hr]
    ring
  · rw [diagChristoffel_apply, Fin.sum_univ_four]
    simp only [Fin.isValue, hA0, hA1, hA2, hA3, diagStdVec_apply, Pi.single_apply,
      minkowskiSign_def, Fin.reduceEq, ite_true, ite_false]
    rw [schwarzschildCoeffs_3, show x 1 = r from rfl, show x 2 = θ from rfl, hv1, hv2, hv3]
    field_simp [hr, hsin]
    ring

private lemma schwarzschild_diagCoord_pointwise_iff
    {m σ r_s : ℝ} (hm : 0 < m) {x : Fin 4 → ℝ} (hx : x ∈ schwarzschildDomain r_s)
    (w : Fin 3 → ℝ) {f₇ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hx_diff : DifferentiableAt ℝ (fun y ↦ coord4From7 f₇ y w) x)
    (hw_c2 : ContDiffAt ℝ 2 (fun w' ↦ coord4From7 f₇ x w') w) :
    let v := diagFullVel (schwarzschildCoeffs r_s) m x w
    let f_coord := coord4From7 f₇
    ((diagMassShellTimeVel (schwarzschildCoeffs r_s) m x w *
        fderiv ℝ (fun y ↦ f_coord y w) x (diagStdVec 0) +
        ∑ i : Fin 3, w i * fderiv ℝ (fun y ↦ f_coord y w) x (diagStdVec (Fin.natAdd 1 i))) -
        ∑ i : Fin 3, diagChristoffel (schwarzschildCoeffs r_s) x v v (Fin.natAdd 1 i) *
          fderiv ℝ (fun w' ↦ f_coord x w') w (Pi.single i 1) =
      (σ ^ 2 / 2) *
        ((∑ i : Fin 3, ∑ j : Fin 3,
          ((if i = j then (1 : ℝ) else 0) / schwarzschildCoeffs r_s (Fin.natAdd 1 i) x +
            w i * w j / m ^ 2) *
            fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
          ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1))) ↔
    (schwarzschildGeodesicSprayOf m r_s f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) =
      (σ ^ 2 / 2) *
        schwarzschildVerticalLaplacianOf m r_s f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) := by
  intro v f_coord
  have h1 : 1 / schwarzschildCoeffs r_s 1 x = 1 - r_s / x 1 := by
    rw [schwarzschildCoeffs_1, one_div, inv_inv]
  have h2 : 1 / schwarzschildCoeffs r_s 2 x = 1 / (x 1) ^ 2 := by rw [schwarzschildCoeffs_2]
  have h3 : 1 / schwarzschildCoeffs r_s 3 x = 1 / ((x 1) ^ 2 * Real.sin (x 2) ^ 2) := by
    rw [schwarzschildCoeffs_3]
  have hlap := diagVerticalLaplacian_fin3_eq_curried (m := m) h1 h2 h3
    (f₇ (x 0) (x 1) (x 2) (x 3)) w hw_c2
  have hlap' :
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((if i = j then (1 : ℝ) else 0) / schwarzschildCoeffs r_s (Fin.natAdd 1 i) x +
          w i * w j / m ^ 2) *
          fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
        ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1) =
      schwarzschildVerticalLaplacianOf m r_s f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) := by
    have heqA : (fun i : Fin 3 ↦ schwarzschildCoeffs r_s (Fin.natAdd 1 i) x) =
        ![schwarzschildCoeffs r_s 1 x, schwarzschildCoeffs r_s 2 x,
          schwarzschildCoeffs r_s 3 x] := by ext i; fin_cases i <;> rfl
    have hhlap :
        (∑ i : Fin 3, ∑ j : Fin 3,
          ((if i = j then (1 : ℝ) else 0) / schwarzschildCoeffs r_s (Fin.natAdd 1 i) x +
            w i * w j / m ^ 2) *
            fderiv ℝ (fun w' ↦ fderiv ℝ (f_coord x) w' (Pi.single j 1)) w (Pi.single i 1)) +
          ∑ i : Fin 3, (3 * w i / m ^ 2) * fderiv ℝ (f_coord x) w (Pi.single i 1) =
        (1 - r_s / x 1 + w 0 ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) z (w 1) (w 2)) u) (w 0) +
          (1 / (x 1) ^ 2 + w 1 ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) z (w 2)) u) (w 1) +
          (1 / ((x 1) ^ 2 * Real.sin (x 2) ^ 2) + w 2 ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) z) u) (w 2) +
          (2 * w 0 * w 1 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) u z (w 2)) (w 1)) (w 0) +
          (2 * w 0 * w 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) u (w 1) z) (w 2)) (w 0) +
          (2 * w 1 * w 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) u z) (w 2)) (w 1) +
          (3 * w 0 / m ^ 2) * deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) z (w 1) (w 2)) (w 0) +
          (3 * w 1 / m ^ 2) * deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) z (w 2)) (w 1) +
          (3 * w 2 / m ^ 2) * deriv (fun z ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) z) (w 2) := by
      have hcongr : ∀ i : Fin 3, schwarzschildCoeffs r_s (Fin.natAdd 1 i) x =
          ![schwarzschildCoeffs r_s 1 x, schwarzschildCoeffs r_s 2 x,
            schwarzschildCoeffs r_s 3 x] i := fun i ↦ congrFun heqA i
      simp_rw [hcongr]
      exact hlap
    exact hhlap
  have hsp := diagCoord7_spray_eq (A := schwarzschildCoeffs r_s) (m := m) hx_diff
    (hw_c2.differentiableAt (by decide))
  obtain ⟨hG1, hG2, hG3⟩ := schwarzschild_diagChristoffel_spatial hm hx w
  have hsch_sp :
      schwarzschildGeodesicSprayOf m r_s f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) =
        schwarzschildTimeVel m r_s (x 1) (x 2) (w 0) (w 1) (w 2) *
            deriv (fun s ↦ f₇ s (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) (x 0) +
          w 0 * deriv (fun r' ↦ f₇ (x 0) r' (x 2) (x 3) (w 0) (w 1) (w 2)) (x 1) +
          w 1 * deriv (fun θ' ↦ f₇ (x 0) (x 1) θ' (x 3) (w 0) (w 1) (w 2)) (x 2) +
          w 2 * deriv (fun φ' ↦ f₇ (x 0) (x 1) (x 2) φ' (w 0) (w 1) (w 2)) (x 3) -
          (1 / (2 * (x 1) ^ 2)) *
            (r_s * m ^ 2 +
              (3 * r_s - 2 * x 1) * (x 1) ^ 2 * (w 1 ^ 2 + Real.sin (x 2) ^ 2 * w 2 ^ 2)) *
            deriv (fun vr' ↦ f₇ (x 0) (x 1) (x 2) (x 3) vr' (w 1) (w 2)) (w 0) -
          (1 / x 1) * (2 * w 0 * w 1 - x 1 * Real.sin (x 2) * Real.cos (x 2) * w 2 ^ 2) *
            deriv (fun vθ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) vθ' (w 2)) (w 1) -
          (1 / x 1) *
            (2 * w 0 * w 2 + 2 * x 1 * w 1 * w 2 * (Real.cos (x 2) / Real.sin (x 2))) *
            deriv (fun vφ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) vφ') (w 2) := rfl
  rw [hlap', hsp, schwarzschild_diagTimeVel_eq hx, hG1, hG2, hG3, hsch_sp]
  have hs_eq : (schwarzschildTimeVel m r_s (x 1) (x 2) (w 0) (w 1) (w 2) *
        deriv (fun s ↦ f₇ s (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) (x 0) +
      w 0 * deriv (fun r' ↦ f₇ (x 0) r' (x 2) (x 3) (w 0) (w 1) (w 2)) (x 1) +
      w 1 * deriv (fun θ' ↦ f₇ (x 0) (x 1) θ' (x 3) (w 0) (w 1) (w 2)) (x 2) +
      w 2 * deriv (fun φ' ↦ f₇ (x 0) (x 1) (x 2) φ' (w 0) (w 1) (w 2)) (x 3)) -
    (1 / (2 * x 1 ^ 2) *
        (r_s * m ^ 2 + (3 * r_s - 2 * x 1) * x 1 ^ 2 * (w 1 ^ 2 + Real.sin (x 2) ^ 2 * w 2 ^ 2)) *
        deriv (fun u₀ ↦ f₇ (x 0) (x 1) (x 2) (x 3) u₀ (w 1) (w 2)) (w 0) +
      1 / x 1 * (2 * w 0 * w 1 - x 1 * Real.sin (x 2) * Real.cos (x 2) * w 2 ^ 2) *
        deriv (fun u₁ ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) u₁ (w 2)) (w 1) +
      1 / x 1 * (2 * w 0 * w 2 + 2 * x 1 * w 1 * w 2 * (Real.cos (x 2) / Real.sin (x 2))) *
        deriv (fun u₂ ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) u₂) (w 2)) =
    schwarzschildTimeVel m r_s (x 1) (x 2) (w 0) (w 1) (w 2) *
        deriv (fun s ↦ f₇ s (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)) (x 0) +
      w 0 * deriv (fun r' ↦ f₇ (x 0) r' (x 2) (x 3) (w 0) (w 1) (w 2)) (x 1) +
      w 1 * deriv (fun θ' ↦ f₇ (x 0) (x 1) θ' (x 3) (w 0) (w 1) (w 2)) (x 2) +
      w 2 * deriv (fun φ' ↦ f₇ (x 0) (x 1) (x 2) φ' (w 0) (w 1) (w 2)) (x 3) -
      1 / (2 * x 1 ^ 2) *
        (r_s * m ^ 2 + (3 * r_s - 2 * x 1) * x 1 ^ 2 * (w 1 ^ 2 + Real.sin (x 2) ^ 2 * w 2 ^ 2)) *
        deriv (fun vr' ↦ f₇ (x 0) (x 1) (x 2) (x 3) vr' (w 1) (w 2)) (w 0) -
      1 / x 1 * (2 * w 0 * w 1 - x 1 * Real.sin (x 2) * Real.cos (x 2) * w 2 ^ 2) *
        deriv (fun vθ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) vθ' (w 2)) (w 1) -
      1 / x 1 * (2 * w 0 * w 2 + 2 * x 1 * w 1 * w 2 * (Real.cos (x 2) / Real.sin (x 2))) *
        deriv (fun vφ' ↦ f₇ (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) vφ') (w 2) := by ring
  rw [hs_eq]

/-- Pointwise exterior Schwarzschild forward bridge at any `C²` point. -/
theorem schwarzschild_geometricFP_to_coordinateFP_at
    {m σ r_s : ℝ} (hm : 0 < m)
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
      (M := schwarzschildDomain r_s)) → ℝ}
    (t r θ φ vr vθ vφ : ℝ) (hr_gt : r_s < r) (hr_pos : 0 < r) (hsin : Real.sin θ ≠ 0)
    (hf_c2 : ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        diagFlat (schwarzschildDomain r_s) f p.1 p.2)
      (![t, r, θ, φ], diagFullVel (schwarzschildCoeffs r_s) m ![t, r, θ, φ] ![vr, vθ, vφ]))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_schwarzschildMetric r_s)
      (τ_or := schwarzschildTimeOrientation r_s) (o := schwarzschildOrientation r_s)
      (schwarzschildMetric r_s) m σ f) :
    let f₇ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := coord7From4
      (fun y w' ↦ diagFlat (schwarzschildDomain r_s) f y
        (diagFullVel (schwarzschildCoeffs r_s) m y w'))
    schwarzschildGeodesicSprayOf m r_s f₇ t r θ φ vr vθ vφ =
      (σ ^ 2 / 2) * schwarzschildVerticalLaplacianOf m r_s f₇ t r θ φ vr vθ vφ := by
  intro f₇
  let y₀ : Fin 4 → ℝ := ![t, r, θ, φ]
  let w₀ : Fin 3 → ℝ := ![vr, vθ, vφ]
  have hy_mem : y₀ ∈ schwarzschildDomain r_s := ⟨hr_gt, hr_pos, hsin⟩
  let x₀ : schwarzschildDomain r_s := ⟨y₀, hy_mem⟩
  have hu_pde := diagLorentz_massShell_pde_at (schwarzschildCoeffs_smooth r_s)
    (schwarzschildCoeffs_pos r_s) hm x₀ w₀ hf_c2 hfp
  have hf_coord : coord4From7 f₇ = fun y w' ↦ diagFlat (schwarzschildDomain r_s) f y
      (diagFullVel (schwarzschildCoeffs r_s) m y w') := by
    funext y w'
    change diagFlat (schwarzschildDomain r_s) f ![y 0, y 1, y 2, y 3]
        (diagFullVel (schwarzschildCoeffs r_s) m ![y 0, y 1, y 2, y 3] ![w' 0, w' 1, w' 2]) = _
    rw [fin4_vec4_eq, fin3_vec3_eq]
  have hfull_b : ContDiffAt ℝ 2 (fun y ↦ diagFullVel (schwarzschildCoeffs r_s) m y w₀) y₀ :=
    (contDiffAt_diagFullVel_base (schwarzschildCoeffs_smooth r_s) (schwarzschildCoeffs_pos r_s) hm
      x₀ w₀).of_le (by simp)
  have hfull_v : ContDiffAt ℝ 2 (fun w' ↦ diagFullVel (schwarzschildCoeffs r_s) m y₀ w') w₀ :=
    (contDiff_diagFullVel_vel (schwarzschildCoeffs_pos r_s) hm x₀).contDiffAt.of_le (by simp)
  have hdx : DifferentiableAt ℝ (fun y ↦ coord4From7 f₇ y w₀) y₀ := by
    rw [hf_coord]
    exact (hf_c2.differentiableAt (by decide)).comp y₀
      (differentiableAt_id.prodMk (hfull_b.differentiableAt (by decide)))
  have hwc2 : ContDiffAt ℝ 2 (fun w' ↦ coord4From7 f₇ y₀ w') w₀ := by
    rw [hf_coord]; exact hf_c2.comp w₀ (contDiffAt_const.prodMk hfull_v)
  rw [← hf_coord] at hu_pde
  have hpt := (schwarzschild_diagCoord_pointwise_iff hm hy_mem w₀ hdx hwc2).mp hu_pde
  simpa only [y₀, w₀, vec4_0, vec4_1, vec4_2, vec4_3, vec3_0, vec3_1, vec3_2] using hpt

/-- **Exterior Schwarzschild forward bridge** (`r_s ≥ 0`): any `C²` intrinsic geometric solution
`f` of `SatisfiesMassShellFokkerPlanck` on `schwarzschildMetric` restricts to a solution of
`SatisfiesSchwarzschildFokkerPlanckOf`. -/
theorem schwarzschild_geometricFP_to_coordinateFP
    {m σ r_s : ℝ} (hm : 0 < m) (hr_s : 0 ≤ r_s)
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
      (M := schwarzschildDomain r_s)) → ℝ}
    (hf_c2 : ∀ x ∈ schwarzschildDomain r_s, ∀ w : Fin 3 → ℝ,
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        diagFlat (schwarzschildDomain r_s) f p.1 p.2)
        (x, diagFullVel (schwarzschildCoeffs r_s) m x w))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_schwarzschildMetric r_s)
      (τ_or := schwarzschildTimeOrientation r_s) (o := schwarzschildOrientation r_s)
      (schwarzschildMetric r_s) m σ f) :
    SatisfiesSchwarzschildFokkerPlanckOf m σ r_s
      (coord7From4 (fun y w' ↦ diagFlat (schwarzschildDomain r_s) f y
        (diagFullVel (schwarzschildCoeffs r_s) m y w'))) := by
  intro t r θ φ vr vθ vφ hr_gt hsin
  have hr_pos : 0 < r := lt_of_le_of_lt hr_s hr_gt
  exact schwarzschild_geometricFP_to_coordinateFP_at hm t r θ φ vr vθ vφ hr_gt hr_pos hsin
    (hf_c2 ![t, r, θ, φ] ⟨hr_gt, hr_pos, hsin⟩ ![vr, vθ, vφ]) hfp

/-- **Exterior Schwarzschild geometric symmetry reduction (Eq. (23))**:
Any `(ℝ ⊕ 𝔰𝔬(3))`-invariant `C²` intrinsic solution `f` on `schwarzschildMetric` (`r_s ≥ 0`)
solves `SatisfiesSchwarzschildReducedFPOf m σ r_s F`. -/
theorem schwarzschild_geometricFP_to_reduced
    {m σ r_s : ℝ} (hm : 0 < m) (hr_s : 0 ≤ r_s)
    (F : ℝ → ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2))
    {f : TotalSpace (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)
      (M := schwarzschildDomain r_s)) → ℝ}
    (hf_c2 : ∀ x ∈ schwarzschildDomain r_s, ∀ w : Fin 3 → ℝ,
      ContDiffAt ℝ 2 (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        diagFlat (schwarzschildDomain r_s) f p.1 p.2)
        (x, diagFullVel (schwarzschildCoeffs r_s) m x w))
    (hf_symm : ∀ t r θ φ vr vθ vφ, r_s < r → Real.sin θ ≠ 0 →
      diagFlat (schwarzschildDomain r_s) f ![t, r, θ, φ]
          (diagFullVel (schwarzschildCoeffs r_s) m ![t, r, θ, φ] ![vr, vθ, vφ]) =
        F r vr (schwarzschildAngMom r θ vθ vφ))
    (hfp : SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_schwarzschildMetric r_s)
      (τ_or := schwarzschildTimeOrientation r_s) (o := schwarzschildOrientation r_s)
      (schwarzschildMetric r_s) m σ f) :
    SatisfiesSchwarzschildReducedFPOf m σ r_s F := by
  refine schwarzschild_symmetric_fp_reduction hm F hF ?_
  intro t r θ φ vr vθ vφ hr_gt hsin
  have h0 := schwarzschild_geometricFP_to_coordinateFP hm hr_s hf_c2 hfp t r θ φ vr vθ vφ hr_gt hsin
  let g₇ := coord7From4 (fun y w' ↦ diagFlat (schwarzschildDomain r_s) f y
    (diagFullVel (schwarzschildCoeffs r_s) m y w'))
  have hev_r : (fun r' ↦ g₇ t r' θ φ vr vθ vφ) =ᶠ[𝓝 r]
      fun r' ↦ F r' vr (schwarzschildAngMom r' θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ioi r_s, isOpen_Ioi.mem_nhds hr_gt, fun r' hr' ↦ hf_symm t r' θ φ vr vθ vφ hr' hsin⟩
  have hU_sin : {θ' : ℝ | Real.sin θ' ≠ 0} ∈ 𝓝 θ :=
    (isOpen_ne_fun Real.continuous_sin continuous_const).mem_nhds hsin
  have hev_θ : (fun θ' ↦ g₇ t r θ' φ vr vθ vφ) =ᶠ[𝓝 θ]
      fun θ' ↦ F r vr (schwarzschildAngMom r θ' vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨_, hU_sin, fun θ' hθ' ↦ hf_symm t r θ' φ vr vθ vφ hr_gt hθ'⟩
  have hev_t : (fun s ↦ g₇ s r θ φ vr vθ vφ) =ᶠ[𝓝 t]
      fun _ ↦ F r vr (schwarzschildAngMom r θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun s _ ↦ hf_symm s r θ φ vr vθ vφ hr_gt hsin⟩
  have hev_φ : (fun φ' ↦ g₇ t r θ φ' vr vθ vφ) =ᶠ[𝓝 φ]
      fun _ ↦ F r vr (schwarzschildAngMom r θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun φ' _ ↦ hf_symm t r θ φ' vr vθ vφ hr_gt hsin⟩
  have hev_vr : (fun vr' ↦ g₇ t r θ φ vr' vθ vφ) =ᶠ[𝓝 vr]
      fun vr' ↦ F r vr' (schwarzschildAngMom r θ vθ vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun vr' _ ↦ hf_symm t r θ φ vr' vθ vφ hr_gt hsin⟩
  have hev_vθ : (fun vθ' ↦ g₇ t r θ φ vr vθ' vφ) =ᶠ[𝓝 vθ]
      fun vθ' ↦ F r vr (schwarzschildAngMom r θ vθ' vφ) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun vθ' _ ↦ hf_symm t r θ φ vr vθ' vφ hr_gt hsin⟩
  have hev_vφ : (fun vφ' ↦ g₇ t r θ φ vr vθ vφ') =ᶠ[𝓝 vφ]
      fun vφ' ↦ F r vr (schwarzschildAngMom r θ vθ vφ') :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.univ, Filter.univ_mem, fun vφ' _ ↦ hf_symm t r θ φ vr vθ vφ' hr_gt hsin⟩
  have hdv_vr : (fun u ↦ deriv (fun vr' ↦ g₇ t r θ φ vr' vθ vφ) u) =
      fun u ↦ deriv (fun vr' ↦ F r vr' (schwarzschildAngMom r θ vθ vφ)) u := by
    funext u; congr 1; funext vr'; exact hf_symm t r θ φ vr' vθ vφ hr_gt hsin
  have hdv_vθ : (fun u ↦ deriv (fun vθ' ↦ g₇ t r θ φ vr vθ' vφ) u) =
      fun u ↦ deriv (fun vθ' ↦ F r vr (schwarzschildAngMom r θ vθ' vφ)) u := by
    funext u; congr 1; funext vθ'; exact hf_symm t r θ φ vr vθ' vφ hr_gt hsin
  have hdv_vφ : (fun u ↦ deriv (fun vφ' ↦ g₇ t r θ φ vr vθ vφ') u) =
      fun u ↦ deriv (fun vφ' ↦ F r vr (schwarzschildAngMom r θ vθ vφ')) u := by
    funext u; congr 1; funext vφ'; exact hf_symm t r θ φ vr vθ vφ' hr_gt hsin
  have hdv_vr_vθ : (fun u ↦ deriv (fun vθ' ↦ g₇ t r θ φ u vθ' vφ) vθ) =
      fun u ↦ deriv (fun vθ' ↦ F r u (schwarzschildAngMom r θ vθ' vφ)) vθ := by
    funext u; congr 1; funext vθ'; exact hf_symm t r θ φ u vθ' vφ hr_gt hsin
  have hdv_vr_vφ : (fun u ↦ deriv (fun vφ' ↦ g₇ t r θ φ u vθ vφ') vφ) =
      fun u ↦ deriv (fun vφ' ↦ F r u (schwarzschildAngMom r θ vθ vφ')) vφ := by
    funext u; congr 1; funext vφ'; exact hf_symm t r θ φ u vθ vφ' hr_gt hsin
  have hdv_vθ_vφ : (fun u ↦ deriv (fun vφ' ↦ g₇ t r θ φ vr u vφ') vφ) =
      fun u ↦ deriv (fun vφ' ↦ F r vr (schwarzschildAngMom r θ u vφ')) vφ := by
    funext u; congr 1; funext vφ'; exact hf_symm t r θ φ vr u vφ' hr_gt hsin
  have hsp_eq (A : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
      schwarzschildGeodesicSprayOf m r_s A t r θ φ vr vθ vφ =
        schwarzschildTimeVel m r_s r θ vr vθ vφ * deriv (fun s ↦ A s r θ φ vr vθ vφ) t +
          vr * deriv (fun y ↦ A t y θ φ vr vθ vφ) r +
          vθ * deriv (fun θ' ↦ A t r θ' φ vr vθ vφ) θ +
          vφ * deriv (fun φ' ↦ A t r θ φ' vr vθ vφ) φ -
          (1 / (2 * r ^ 2)) *
            (r_s * m ^ 2 +
              (3 * r_s - 2 * r) * r ^ 2 * (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2)) *
            deriv (fun vr' ↦ A t r θ φ vr' vθ vφ) vr -
          (1 / r) * (2 * vr * vθ - r * Real.sin θ * Real.cos θ * vφ ^ 2) *
            deriv (fun vθ' ↦ A t r θ φ vr vθ' vφ) vθ -
          (1 / r) * (2 * vr * vφ + 2 * r * vθ * vφ * (Real.cos θ / Real.sin θ)) *
            deriv (fun vφ' ↦ A t r θ φ vr vθ vφ') vφ := rfl
  have hlap_eq (A : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
      schwarzschildVerticalLaplacianOf m r_s A t r θ φ vr vθ vφ =
        (1 - r_s / r + vr ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ w vθ vφ) u) vr +
          (1 / r ^ 2 + vθ ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ vr w vφ) u) vθ +
          (1 / (r ^ 2 * Real.sin θ ^ 2) + vφ ^ 2 / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ vr vθ w) u) vφ +
          (2 * vr * vθ / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ u w vφ) vθ) vr +
          (2 * vr * vφ / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ u vθ w) vφ) vr +
          (2 * vθ * vφ / m ^ 2) *
            deriv (fun u ↦ deriv (fun w ↦ A t r θ φ vr u w) vφ) vθ +
          (3 * vr / m ^ 2) * deriv (fun w ↦ A t r θ φ w vθ vφ) vr +
          (3 * vθ / m ^ 2) * deriv (fun w ↦ A t r θ φ vr w vφ) vθ +
          (3 * vφ / m ^ 2) * deriv (fun w ↦ A t r θ φ vr vθ w) vφ := rfl
  simpa only [hsp_eq, hlap_eq, g₇, hev_t.deriv_eq, hev_r.deriv_eq, hev_θ.deriv_eq, hev_φ.deriv_eq,
    hev_vr.deriv_eq, hev_vθ.deriv_eq, hev_vφ.deriv_eq, hdv_vr, hdv_vθ, hdv_vφ, hdv_vr_vθ,
    hdv_vr_vφ, hdv_vθ_vφ] using h0

/-- **Exterior Schwarzschild converse bridge**: any `C²` coordinate solution `f₇` of
`SatisfiesSchwarzschildFokkerPlanckOf` lifts via `diagCoordExtension` to an intrinsic solution of
`SatisfiesMassShellFokkerPlanck` on `schwarzschildMetric`. -/
theorem schwarzschild_coordinateFP_to_geometricFP
    {m σ r_s : ℝ} (hm : 0 < m)
    {f₇ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hf_c2 : ContDiffOn ℝ 2
      (fun q : (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦ coord4From7 f₇ q.1 q.2)
      ((schwarzschildDomain r_s : Set (Fin 4 → ℝ)) ×ˢ Set.univ))
    (hfp : SatisfiesSchwarzschildFokkerPlanckOf m σ r_s f₇) :
    SatisfiesMassShellFokkerPlanck
      (hg := isLorentzianMetric_schwarzschildMetric r_s)
      (τ_or := schwarzschildTimeOrientation r_s) (o := schwarzschildOrientation r_s)
      (schwarzschildMetric r_s) m σ
      (diagCoordExtension (schwarzschildDomain r_s) (coord4From7 f₇)) := by
  refine diagCoord_to_satisfiesMassShellFokkerPlanck
    (schwarzschildCoeffs_smooth r_s) (schwarzschildCoeffs_pos r_s) hm hf_c2 ?_
  intro x hx w
  have hmem : (x, w) ∈
      (schwarzschildDomain r_s : Set (Fin 4 → ℝ)) ×ˢ (Set.univ : Set (Fin 3 → ℝ)) :=
    ⟨hx, trivial⟩
  have hopen : IsOpen
      ((schwarzschildDomain r_s : Set (Fin 4 → ℝ)) ×ˢ (Set.univ : Set (Fin 3 → ℝ))) :=
    (schwarzschildDomain r_s).isOpen.prod isOpen_univ
  have hc2_pt : ContDiffAt ℝ 2 (fun q : (Fin 4 → ℝ) × (Fin 3 → ℝ) ↦ coord4From7 f₇ q.1 q.2)
      (x, w) := hf_c2.contDiffAt (hopen.mem_nhds hmem)
  have hx_diff : DifferentiableAt ℝ (fun y ↦ coord4From7 f₇ y w) x :=
    ((hc2_pt.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by decide))
  have hw_c2 : ContDiffAt ℝ 2 (fun w' ↦ coord4From7 f₇ x w') w :=
    hc2_pt.comp w (contDiffAt_const.prodMk contDiffAt_id)
  have hx' : r_s < x 1 ∧ 0 < x 1 ∧ Real.sin (x 2) ≠ 0 := hx
  exact (schwarzschild_diagCoord_pointwise_iff hm hx w hx_diff hw_c2).mpr
    (hfp (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2) hx'.1 hx'.2.2)

end ExactSchwarzschild


end Papers.arxiv_2403_12270
