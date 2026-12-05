module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19499.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Moving Frame, Gauss, and Codazzi Equations for Intrinsic Rotational Surfaces

Formalization of Section 2 (Lemmas 2.1–2.3) of Kaya and López, covering the orthonormal moving
frame and Levi-Civita connection (Lemma 2.1), the Gauss and Weingarten equations, the intrinsic
Gauss equation (Lemma 2.2), the coordinate and principal Codazzi equations (Lemma 2.3), and the
self-adjointness off-diagonal symmetry relation (`shapeOp_offDiag_relation`). Theorem 1.4,
Corollary 2.5, and Theorem 2.7 (crossed-twist analysis and
flat isoparametric generalized cylinders) build directly on these equations in
`Papers.arxiv_2411_19499.TwistTheorem`.

## Main declarations

- **Unitary frame, Levi-Civita connection & Gauss–Weingarten equations**: `unitFrameU`,
  `unitFrameV`, `tangProj`, `covDerivU`, `covDerivV`, `covDerivU_unitFrameU`,
  `covDerivU_unitFrameV`, `covDerivV_unitFrameU`, `covDerivV_unitFrameV`,
  `secondPartial_eq_gauss`, `coordPartial_zero_normal`, `coordPartial_one_normal`.
- **Gauss equation**: `intrinsicRotational_det_shapeOp`, `intrinsicRotational_gaussCurv`,
  `HasTwistOn.gauss_eq`, `intrinsic_curvature_UVV`.
- **Codazzi equations & off-diagonal symmetry**: `SatisfiesCodazziCoord`,
  `intrinsicRotational_satisfiesCodazziCoord`, `satisfiesCodazziCoord_spacelike_iff`,
  `satisfiesCodazziCoord_timelike_iff`, `HasTwistOn.codazzi_spacelike`,
  `HasTwistOn.codazzi_timelike`, `shapeOp_offDiag_relation`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Section 2 (Lemmas 2.1–2.3: `\label{le1}`).
-/

public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2411_19499

/-! ### 0. Calculus & Slice Helpers -/

section CalculusHelpers

private lemma is_const_on_openInterval_of_deriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → E}
    (hf : DifferentiableOn ℝ f I) (h0 : ∀ u ∈ I, deriv f u = 0) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) : f u₁ = f u₂ := by
  refine hI.convex.is_const_of_fderivWithin_eq_zero hf (fun x hx ↦ ?_) hu₁ hu₂
  rw [fderivWithin_eq_fderiv (hI.isOpen.uniqueDiffWithinAt hx)
    (hf.differentiableAt (hI.isOpen.mem_nhds hx))]
  ext; exact h0 x hx

private lemma exists_int_mul_pi_div_two_of_sin_two_mul_eq_zero {U : Set ℝ} (hU : IsOpenInterval U)
    {α : ℝ → ℝ} (hα : ContinuousOn α U) (hsin : ∀ t ∈ U, Real.sin (2 * α t) = 0) :
    ∃ k : ℤ, ∀ t ∈ U, α t = k * (Real.pi / 2) := by
  have hpi : Real.pi / 2 ≠ 0 := div_ne_zero Real.pi_ne_zero two_ne_zero
  have himg : ∀ t ∈ U, ∃ k : ℤ, α t / (Real.pi / 2) = k := fun t ht ↦ by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (hsin t ht)
    exact ⟨k, by field_simp [Real.pi_ne_zero]; linarith⟩
  obtain ⟨v₀, hv₀⟩ := hU.nonempty; obtain ⟨k₀, hk₀⟩ := himg v₀ hv₀
  refine ⟨k₀, fun t ht ↦ (div_eq_iff hpi).mp ?_⟩
  by_contra hneq
  have hord := isPreconnected_iff_ordConnected.mp
    (hU.isPreconnected.image _ (hα.div_const (Real.pi / 2)))
  obtain ⟨k₁, hk₁⟩ := himg t ht
  have hhalf : ∀ a b : ℤ, a < b → ((a : ℝ) ∈ (fun s ↦ α s / (Real.pi / 2)) '' U) →
      ((b : ℝ) ∈ (fun s ↦ α s / (Real.pi / 2)) '' U) → False := fun a b hab ha hb ↦ by
    have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hab
    have hmid : ((a : ℝ) + 1 / 2) ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨by linarith, by linarith⟩
    obtain ⟨w, hwU, hw⟩ := hord.out ha hb hmid
    obtain ⟨kw, hkw⟩ := himg w hwU
    have h2 : (2 * kw : ℤ) = 2 * a + 1 := by
      exact_mod_cast (by linarith [hkw.symm.trans hw] : (2 : ℝ) * kw = 2 * a + 1)
    omega
  have hk_ne : k₁ ≠ k₀ := fun hkk ↦ hneq (hk₁.trans (by rw [hkk]))
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · exact hhalf k₁ k₀ hlt ⟨t, ht, hk₁⟩ ⟨v₀, hv₀, hk₀⟩
  · exact hhalf k₀ k₁ hgt ⟨v₀, hv₀, hk₀⟩ ⟨t, ht, hk₁⟩

private lemma hasDerivAt_update (p : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ Function.update p i t) (Pi.single i 1) (p i) := by
  rw [hasDerivAt_pi]; intro j; by_cases hji : j = i
  · subst hji; simpa using hasDerivAt_id' (p j)
  · simpa [hji] using hasDerivAt_const (p i) (p j)

private lemma hasDerivAt_update_slice {m : ℕ} {f : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (i : Fin 2) (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t ↦ f (Function.update p i t)) (fderiv ℝ f p (Pi.single i 1)) (p i) :=
  (by simpa [Function.update_eq_self] using hf.hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f p) (Function.update p i (p i))).comp_hasDerivAt (p i)
    (hasDerivAt_update p i)

private lemma coordPartial_eq_fderiv {m : ℕ} {f : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (i : Fin 2) (hf : DifferentiableAt ℝ f p) :
    PseudoEuclidean.coordPartial i f p = fderiv ℝ f p (Pi.single i 1) :=
  (hasDerivAt_update_slice i hf).coordPartial_eq

private lemma secondPartial_comm_of_contDiffOn {m : ℕ} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {f : (Fin 2 → ℝ) → Fin m → ℝ} (hf : ContDiffOn ℝ 2 f U) {p : Fin 2 → ℝ} (hp : p ∈ U)
    (i j : Fin 2) :
    PseudoEuclidean.secondPartial i j f p = PseudoEuclidean.secondPartial j i f p := by
  have hca : ContDiffAt ℝ 2 f p := hf.contDiffAt (hU.mem_nhds hp)
  have h_eq : ∀ a b : Fin 2, PseudoEuclidean.secondPartial a b f p =
      fderiv ℝ (fderiv ℝ f) p (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
    have hev : (fun q ↦ PseudoEuclidean.coordPartial b f q) =ᶠ[nhds p]
        fun q ↦ fderiv ℝ f q (Pi.single b 1) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact coordPartial_eq_fderiv b
        ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
    rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_congr_of_nhds hev]
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) p :=
      (hca.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
    let ev : ((Fin 2 → ℝ) →L[ℝ] Fin m → ℝ) →L[ℝ] Fin m → ℝ :=
      ContinuousLinearMap.apply ℝ (Fin m → ℝ) (Pi.single b 1)
    have hclm : HasFDerivAt (fun q ↦ ev (fderiv ℝ f q))
        (ev.comp (fderiv ℝ (fderiv ℝ f) p)) p := ev.hasFDerivAt.comp p hfd.hasFDerivAt
    have h1 := coordPartial_eq_fderiv a hclm.differentiableAt
    rw [hclm.fderiv] at h1; simpa [ev] using h1
  rw [h_eq i j, h_eq j i, (hca.isSymmSndFDerivAt (by simp)).eq]

private lemma slice_differentiableAt_of_contDiffOn {m : ℕ} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {f : (Fin 2 → ℝ) → Fin m → ℝ} {n : ℕ∞ω} (hn : n ≠ 0) (hf : ContDiffOn ℝ n f U)
    {p : Fin 2 → ℝ} (hp : p ∈ U) (i : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ f (Function.update p i t)) (p i) :=
  (hasDerivAt_update_slice i
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt hn)).differentiableAt

private lemma hasDerivAt_update_slice_coord {m : ℕ} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {f : (Fin 2 → ℝ) → Fin m → ℝ} {n : ℕ∞ω} (hn : n ≠ 0) (hf : ContDiffOn ℝ n f U)
    {p : Fin 2 → ℝ} (hp : p ∈ U) (i : Fin 2) :
    HasDerivAt (fun t ↦ f (Function.update p i t)) (PseudoEuclidean.coordPartial i f p) (p i) := by
  rw [PseudoEuclidean.coordPartial_def]
  exact (slice_differentiableAt_of_contDiffOn hU hn hf hp i).hasDerivAt

private lemma hasDerivAt_update_slice_scalar {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {f : (Fin 2 → ℝ) → ℝ} {n : ℕ∞ω} (hn : n ≠ 0) (hf : ContDiffOn ℝ n f U)
    {p : Fin 2 → ℝ} (hp : p ∈ U) (i : Fin 2) :
    HasDerivAt (fun t ↦ f (Function.update p i t))
      (PseudoEuclidean.coordPartialScalar i f p) (p i) := by
  have hf' : HasFDerivAt f (fderiv ℝ f p) (Function.update p i (p i)) := by
    simpa [Function.update_eq_self] using
      ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt hn).hasFDerivAt
  have hslice := hf'.comp_hasDerivAt (p i) (hasDerivAt_update p i)
  rwa [hslice.coordPartialScalar_eq]

private lemma coordPartial_smul_fun {m : ℕ} {c : (Fin 2 → ℝ) → ℝ}
    {f : (Fin 2 → ℝ) → Fin m → ℝ} {p : Fin 2 → ℝ} (i : Fin 2)
    (hc : DifferentiableAt ℝ (fun t ↦ c (Function.update p i t)) (p i))
    (hf : DifferentiableAt ℝ (fun t ↦ f (Function.update p i t)) (p i)) :
    PseudoEuclidean.coordPartial i (fun q ↦ c q • f q) p =
      PseudoEuclidean.coordPartialScalar i c p • f p +
        c p • PseudoEuclidean.coordPartial i f p := by
  have h : HasDerivAt (fun t ↦ c (Function.update p i t) • f (Function.update p i t))
      (c (Function.update p i (p i)) • deriv (fun t ↦ f (Function.update p i t)) (p i) +
        deriv (fun t ↦ c (Function.update p i t)) (p i) • f (Function.update p i (p i))) (p i) :=
    hc.hasDerivAt.smul hf.hasDerivAt
  rw [PseudoEuclidean.coordPartial_def, h.deriv, Function.update_eq_self,
    ← PseudoEuclidean.coordPartial_def, ← PseudoEuclidean.coordPartialScalar_def, add_comm]

private lemma coordPartialScalar_of_first_coord (g : ℝ → ℝ) (p : Fin 2 → ℝ) :
    PseudoEuclidean.coordPartialScalar 0 (fun q : Fin 2 → ℝ ↦ g (q 0)) p = deriv g (p 0) ∧
      PseudoEuclidean.coordPartialScalar 1 (fun q : Fin 2 → ℝ ↦ g (q 0)) p = 0 := by
  refine ⟨?_, ?_⟩
  · rw [PseudoEuclidean.coordPartialScalar_def,
      show (fun t : ℝ ↦ g (Function.update p 0 t 0)) = g by ext t; simp]
  · rw [PseudoEuclidean.coordPartialScalar_def,
      show (fun t : ℝ ↦ g (Function.update p 1 t 0)) = fun _ ↦ g (p 0) by ext t; simp, deriv_const]

private lemma tendsto_update_rectDomain {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) (i : Fin 2) :
    ∀ᶠ t in nhds (p i), Function.update p i t ∈ rectDomain I J := by
  have hcont : Continuous (fun t : ℝ ↦ Function.update p i t) := continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using continuous_id'
    · simpa [hji] using continuous_const
  exact (by simpa [Function.update_eq_self] using hcont.tendsto (p i) :
    Filter.Tendsto _ _ (nhds p)).eventually ((isOpen_rectDomain hI hJ).mem_nhds hp)

private lemma lorentzInner_slice_deriv {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {f g : (Fin 2 → ℝ) → Fin 3 → ℝ} (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    {p : Fin 2 → ℝ} (hp : p ∈ U) (i : Fin 2) {hfun : ℝ → ℝ} {d : ℝ}
    (heq : hfun =ᶠ[nhds (p i)] fun t ↦ lorentzInner (f (Function.update p i t))
      (g (Function.update p i t))) (hd : HasDerivAt hfun d (p i)) :
    lorentzInner (PseudoEuclidean.coordPartial i f p) (g p) +
      lorentzInner (f p) (PseudoEuclidean.coordPartial i g p) = d := by
  have hL := hasDerivAt_lorentzInner (hasDerivAt_update_slice_coord hU (by decide) hf hp i)
    (hasDerivAt_update_slice_coord hU (by decide) hg hp i)
  simpa [Function.update_eq_self] using (hL.congr_of_eventuallyEq heq).unique hd

end CalculusHelpers

/-! ### 1. Orthonormal Frame, Levi-Civita Connection & Gauss–Weingarten Equations (Lemma 2.1) -/

section FrameAndConnection

/-- First unitary tangent frame vector `U(p) = (1 / ρ(u)) ∂_u X(p)`. -/
noncomputable def unitFrameU (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  (1 / ρ (p 0)) • PseudoEuclidean.coordPartial 0 X p

/-- Definitional unfolding of `unitFrameU`. -/
theorem unitFrameU_def (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    unitFrameU X ρ p = (1 / ρ (p 0)) • PseudoEuclidean.coordPartial 0 X p := by rw [unitFrameU]

/-- Second unitary tangent frame vector `V(p) = (1 / ρ(u)) ∂_v X(p)`. -/
noncomputable def unitFrameV (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  (1 / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p

/-- Definitional unfolding of `unitFrameV`. -/
theorem unitFrameV_def (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    unitFrameV X ρ p = (1 / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p := by rw [unitFrameV]

/-- Tangential projection onto `span {U(p), V(p)}` with metric signs `(δ, ε)`. -/
noncomputable def tangProj (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (δ ε : ℝ)
    (p : Fin 2 → ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (δ * lorentzInner w (unitFrameU X ρ p)) • unitFrameU X ρ p +
    (ε * lorentzInner w (unitFrameV X ρ p)) • unitFrameV X ρ p

/-- Definitional unfolding of `tangProj`. -/
theorem tangProj_def (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (δ ε : ℝ)
    (p : Fin 2 → ℝ) (w : Fin 3 → ℝ) :
    tangProj X ρ δ ε p w =
      (δ * lorentzInner w (unitFrameU X ρ p)) • unitFrameU X ρ p +
        (ε * lorentzInner w (unitFrameV X ρ p)) • unitFrameV X ρ p := by rw [tangProj]

/-- Induced Levi-Civita covariant derivative `∇_U W = (1 / ρ(u)) (∂_u W)^⊤`. -/
noncomputable def covDerivU (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (δ ε : ℝ)
    (W : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (1 / ρ (p 0)) • tangProj X ρ δ ε p (PseudoEuclidean.coordPartial 0 W p)

/-- Definitional unfolding of `covDerivU`. -/
theorem covDerivU_def (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (δ ε : ℝ)
    (W : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    covDerivU X ρ δ ε W p =
      (1 / ρ (p 0)) • tangProj X ρ δ ε p (PseudoEuclidean.coordPartial 0 W p) := by rw [covDerivU]

/-- Induced Levi-Civita covariant derivative `∇_V W = (1 / ρ(u)) (∂_v W)^⊤`. -/
noncomputable def covDerivV (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (δ ε : ℝ)
    (W : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (1 / ρ (p 0)) • tangProj X ρ δ ε p (PseudoEuclidean.coordPartial 1 W p)

/-- Definitional unfolding of `covDerivV`. -/
theorem covDerivV_def (X : (Fin 2 → ℝ) → Fin 3 → ℝ) (ρ : ℝ → ℝ) (δ ε : ℝ)
    (W : (Fin 2 → ℝ) → Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    covDerivV X ρ δ ε W p =
      (1 / ρ (p 0)) • tangProj X ρ δ ε p (PseudoEuclidean.coordPartial 1 W p) := by rw [covDerivV]

variable {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ}

/-- Symmetry of mixed second partials `∂_0 ∂_1 X = ∂_1 ∂_0 X` on `rectDomain I J`. -/
theorem IsIntrinsicRotationalOn.secondPartial_comm (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) (i j : Fin 2) :
    PseudoEuclidean.secondPartial i j X p = PseudoEuclidean.secondPartial j i X p :=
  secondPartial_comm_of_contDiffOn h.isOpen_rectDomain (h.contDiffOn_X.of_le (by decide)) hp i j

/-- Coordinate inner products `⟨X_u, X_u⟩ = δ ρ²`, `⟨X_u, X_v⟩ = 0`, `⟨X_v, X_v⟩ = ε ρ²`. -/
theorem IsIntrinsicRotationalOn.coordPartial_inner (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    lorentzInner (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 0 X p) =
        δ * (ρ (p 0)) ^ 2 ∧
      lorentzInner (PseudoEuclidean.coordPartial 0 X p) (PseudoEuclidean.coordPartial 1 X p) = 0 ∧
      lorentzInner (PseudoEuclidean.coordPartial 1 X p) (PseudoEuclidean.coordPartial 1 X p) =
        ε * (ρ (p 0)) ^ 2 := by
  have hg := h.firstFundForm_eq hp
  refine ⟨?_, ?_, ?_⟩
  · have h0 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hg
    rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def] at h0; simpa [mul_comm] using h0
  · have h1 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hg
    rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def] at h1; simpa using h1
  · have h2 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hg
    rw [PseudoEuclidean.firstFundForm_apply, ← lorentzInner_def] at h2; simpa [mul_comm] using h2

/-- Orthonormality of the unitary tangent frame `{unitFrameU, unitFrameV}`. -/
theorem IsIntrinsicRotationalOn.unitFrame_inner (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    lorentzInner (unitFrameU X ρ p) (unitFrameU X ρ p) = δ ∧
      lorentzInner (unitFrameU X ρ p) (unitFrameV X ρ p) = 0 ∧
      lorentzInner (unitFrameV X ρ p) (unitFrameV X ρ p) = ε := by
  obtain ⟨h00, h01, h11⟩ := h.coordPartial_inner hp
  have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [unitFrameU_def, lorentzInner_smul_left, lorentzInner_smul_right, h00]; field_simp [hρ]
  · rw [unitFrameU_def, unitFrameV_def, lorentzInner_smul_left, lorentzInner_smul_right, h01]; ring
  · rw [unitFrameV_def, lorentzInner_smul_left, lorentzInner_smul_right, h11]; field_simp [hρ]

/-- Any ambient vector decomposes uniquely in the pseudo-orthonormal frame `{U, V, N}`. -/
theorem IsIntrinsicRotationalOn.vec_eq_tangProj_add_normal
    (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J)
    (hN : PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p) (w : Fin 3 → ℝ) :
    w = tangProj X ρ δ ε p w - ((δ * ε) * lorentzInner w (N p)) • N p := by
  set e : Fin 3 → Fin 3 → ℝ := ![unitFrameU X ρ p, unitFrameV X ρ p, N p]
  set η : Fin 3 → ℝ := ![δ, ε, -(δ * ε)]
  have hη : PseudoEuclidean.IsCausalSignVec η := fun i ↦ by
    fin_cases i <;> simp [η, h.delta_sq_eq_one, h.eps_sq_eq_one, h.sigma_sq_eq_one]
  obtain ⟨hU, hUV, hV⟩ := h.unitFrame_inner hp
  have hNN := h.isUnitNormalAt_lorentzInner_self hp hN
  have hUN : lorentzInner (unitFrameU X ρ p) (N p) = 0 := by
    rw [unitFrameU_def, lorentzInner_smul_left, lorentzInner_def, hN.orthogonal 0, mul_zero]
  have hVN : lorentzInner (unitFrameV X ρ p) (N p) = 0 := by
    rw [unitFrameV_def, lorentzInner_smul_left, lorentzInner_def, hN.orthogonal 1, mul_zero]
  have he : PseudoEuclidean.IsPseudoOrthonormalFrame minkowski3Sign η e := by
    refine ⟨hη, fun a b ↦ ?_⟩; rw [← lorentzInner_def]
    fin_cases a <;> fin_cases b <;>
      simp only [e, η, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> (first | assumption | rwa [lorentzInner_comm])
  have hexp := PseudoEuclidean.eq_sum_dualOneForm_smul isCausalSignVec_minkowski3Sign he w
  rw [Fin.sum_univ_three] at hexp
  simp only [PseudoEuclidean.dualOneForm_apply, ← lorentzInner_def, e, η, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at hexp
  rw [tangProj_def, sub_eq_add_neg, ← neg_smul, ← neg_mul]; exact hexp

/-- All six tangential inner products `⟨X_{ij}, X_k⟩` on `rectDomain I J`. -/
theorem IsIntrinsicRotationalOn.secondPartial_inner_coordPartial
    (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    lorentzInner (PseudoEuclidean.secondPartial 0 0 X p) (PseudoEuclidean.coordPartial 0 X p) =
        δ * ρ (p 0) * deriv ρ (p 0) ∧
      lorentzInner (PseudoEuclidean.secondPartial 0 0 X p) (PseudoEuclidean.coordPartial 1 X p) =
        0 ∧
      lorentzInner (PseudoEuclidean.secondPartial 0 1 X p) (PseudoEuclidean.coordPartial 0 X p) =
        0 ∧
      lorentzInner (PseudoEuclidean.secondPartial 0 1 X p) (PseudoEuclidean.coordPartial 1 X p) =
        ε * ρ (p 0) * deriv ρ (p 0) ∧
      lorentzInner (PseudoEuclidean.secondPartial 1 1 X p) (PseudoEuclidean.coordPartial 0 X p) =
        -(ε * ρ (p 0) * deriv ρ (p 0)) ∧
      lorentzInner (PseudoEuclidean.secondPartial 1 1 X p) (PseudoEuclidean.coordPartial 1 X p) =
        0 := by
  have hU := h.isOpen_rectDomain
  have hρd : HasDerivAt ρ (deriv ρ (p 0)) (p 0) :=
    ((h.contDiffOn_rho.contDiffAt (h.isOpenInterval_left.isOpen.mem_nhds hp.1)).differentiableAt
      (by simp)).hasDerivAt
  have hX0 := h.coordPartial_contDiffOn 0; have hX1 := h.coordPartial_contDiffOn 1
  have hev : ∀ k : Fin 2, ∀ᶠ t in nhds (p k), Function.update p k t ∈ rectDomain I J := fun k ↦
    tendsto_update_rectDomain h.isOpenInterval_left.isOpen h.isOpenInterval_right.isOpen hp k
  have h00 : lorentzInner (PseudoEuclidean.secondPartial 0 0 X p)
      (PseudoEuclidean.coordPartial 0 X p) = δ * ρ (p 0) * deriv ρ (p 0) := by
    have hR : HasDerivAt (fun t ↦ δ * ρ t ^ 2) (2 * δ * ρ (p 0) * deriv ρ (p 0)) (p 0) := by
      convert (hρd.pow 2).const_mul δ using 1; ring
    have hu := lorentzInner_slice_deriv hU hX0 hX0 hp 0
      ((hev 0).mono fun t ht ↦ by simpa using (h.coordPartial_inner ht).1.symm) hR
    rw [← PseudoEuclidean.secondPartial_def, lorentzInner_comm (PseudoEuclidean.coordPartial 0 X p)]
      at hu; linarith
  have h010 : lorentzInner (PseudoEuclidean.secondPartial 0 1 X p)
      (PseudoEuclidean.coordPartial 0 X p) = 0 := by
    have hu := lorentzInner_slice_deriv hU hX0 hX0 hp 1
      ((hev 1).mono fun t ht ↦ by simpa using (h.coordPartial_inner ht).1.symm)
      (hasDerivAt_const (p 1) _)
    rw [← PseudoEuclidean.secondPartial_def, h.secondPartial_comm hp 1 0,
      lorentzInner_comm (PseudoEuclidean.coordPartial 0 X p)] at hu; linarith
  have h001 : lorentzInner (PseudoEuclidean.secondPartial 0 0 X p)
      (PseudoEuclidean.coordPartial 1 X p) = 0 := by
    have hu := lorentzInner_slice_deriv hU hX0 hX1 hp 0
      ((hev 0).mono fun t ht ↦ (h.coordPartial_inner ht).2.1.symm) (hasDerivAt_const (p 0) 0)
    rw [← PseudoEuclidean.secondPartial_def, ← PseudoEuclidean.secondPartial_def,
      lorentzInner_comm (PseudoEuclidean.coordPartial 0 X p), h010, add_zero] at hu; exact hu
  have h011 : lorentzInner (PseudoEuclidean.secondPartial 0 1 X p)
      (PseudoEuclidean.coordPartial 1 X p) = ε * ρ (p 0) * deriv ρ (p 0) := by
    have hR : HasDerivAt (fun t ↦ ε * ρ t ^ 2) (2 * ε * ρ (p 0) * deriv ρ (p 0)) (p 0) := by
      convert (hρd.pow 2).const_mul ε using 1; ring
    have hu := lorentzInner_slice_deriv hU hX1 hX1 hp 0
      ((hev 0).mono fun t ht ↦ by simpa using (h.coordPartial_inner ht).2.2.symm) hR
    rw [← PseudoEuclidean.secondPartial_def, lorentzInner_comm (PseudoEuclidean.coordPartial 1 X p)]
      at hu; linarith
  have h110 : lorentzInner (PseudoEuclidean.secondPartial 1 1 X p)
      (PseudoEuclidean.coordPartial 0 X p) = -(ε * ρ (p 0) * deriv ρ (p 0)) := by
    have hu := lorentzInner_slice_deriv hU hX0 hX1 hp 1
      ((hev 1).mono fun t ht ↦ (h.coordPartial_inner ht).2.1.symm) (hasDerivAt_const (p 1) 0)
    rw [← PseudoEuclidean.secondPartial_def, ← PseudoEuclidean.secondPartial_def,
      h.secondPartial_comm hp 1 0, h011, lorentzInner_comm (PseudoEuclidean.coordPartial 0 X p)]
      at hu; linarith
  have h111 : lorentzInner (PseudoEuclidean.secondPartial 1 1 X p)
      (PseudoEuclidean.coordPartial 1 X p) = 0 := by
    have hu := lorentzInner_slice_deriv hU hX1 hX1 hp 1
      ((hev 1).mono fun t ht ↦ by simpa using (h.coordPartial_inner ht).2.2.symm)
      (hasDerivAt_const (p 1) _)
    rw [← PseudoEuclidean.secondPartial_def, lorentzInner_comm (PseudoEuclidean.coordPartial 1 X p)]
      at hu; linarith
  exact ⟨h00, h001, h010, h011, h110, h111⟩

/-- Tangential projections of all coordinate second partials `X_{ij}` on `rectDomain I J`. -/
theorem IsIntrinsicRotationalOn.tangProj_secondPartial (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    tangProj X ρ δ ε p (PseudoEuclidean.secondPartial 0 0 X p) =
        (deriv ρ (p 0) / ρ (p 0)) • PseudoEuclidean.coordPartial 0 X p ∧
      tangProj X ρ δ ε p (PseudoEuclidean.secondPartial 0 1 X p) =
        (deriv ρ (p 0) / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p ∧
      tangProj X ρ δ ε p (PseudoEuclidean.secondPartial 1 0 X p) =
        (deriv ρ (p 0) / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p ∧
      tangProj X ρ δ ε p (PseudoEuclidean.secondPartial 1 1 X p) =
        (-(δ * ε) * (deriv ρ (p 0) / ρ (p 0))) • PseudoEuclidean.coordPartial 0 X p := by
  obtain ⟨h000, h001, h010, h011, h110, h111⟩ := h.secondPartial_inner_coordPartial hp
  have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  have h01 : tangProj X ρ δ ε p (PseudoEuclidean.secondPartial 0 1 X p) =
      (deriv ρ (p 0) / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p := by
    rw [tangProj_def, unitFrameU_def, unitFrameV_def, lorentzInner_smul_right,
      lorentzInner_smul_right, h010, h011, mul_zero, mul_zero, zero_smul, zero_add, smul_smul]
    congr 1; field_simp [hρ]; linear_combination deriv ρ (p 0) * h.eps_sq_eq_one
  refine ⟨?_, h01, by rwa [h.secondPartial_comm hp 1 0], ?_⟩
  · rw [tangProj_def, unitFrameU_def, unitFrameV_def, lorentzInner_smul_right,
      lorentzInner_smul_right, h000, h001, mul_zero, mul_zero, zero_smul, add_zero, smul_smul]
    congr 1; field_simp [hρ]; linear_combination deriv ρ (p 0) * h.delta_sq_eq_one
  · rw [tangProj_def, unitFrameU_def, unitFrameV_def, lorentzInner_smul_right,
      lorentzInner_smul_right, h110, h111, mul_zero, mul_zero, zero_smul, add_zero, smul_smul]
    congr 1; field_simp [hρ]

/-- Coordinate derivatives of `unitFrameU` and `unitFrameV`. -/
theorem IsIntrinsicRotationalOn.coordPartial_unitFrame (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.coordPartial 0 (unitFrameU X ρ) p =
        -(deriv ρ (p 0) / ρ (p 0) ^ 2) • PseudoEuclidean.coordPartial 0 X p +
          (1 / ρ (p 0)) • PseudoEuclidean.secondPartial 0 0 X p ∧
      PseudoEuclidean.coordPartial 0 (unitFrameV X ρ) p =
        -(deriv ρ (p 0) / ρ (p 0) ^ 2) • PseudoEuclidean.coordPartial 1 X p +
          (1 / ρ (p 0)) • PseudoEuclidean.secondPartial 0 1 X p ∧
      PseudoEuclidean.coordPartial 1 (unitFrameU X ρ) p =
        (1 / ρ (p 0)) • PseudoEuclidean.secondPartial 1 0 X p ∧
      PseudoEuclidean.coordPartial 1 (unitFrameV X ρ) p =
        (1 / ρ (p 0)) • PseudoEuclidean.secondPartial 1 1 X p := by
  have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  have hinv_d : HasDerivAt (fun t ↦ 1 / ρ t) (-(deriv ρ (p 0) / ρ (p 0) ^ 2)) (p 0) := by
    convert (hasDerivAt_const (p 0) (1 : ℝ)).div
      ((h.contDiffOn_rho.contDiffAt (h.isOpenInterval_left.isOpen.mem_nhds hp.1)).differentiableAt
        (by simp)).hasDerivAt hρ using 1; ring
  have hc0 : DifferentiableAt ℝ (fun t ↦ 1 / ρ (Function.update p 0 t 0)) (p 0) := by
    simpa using hinv_d.differentiableAt
  have hc0_v : PseudoEuclidean.coordPartialScalar 0 (fun q : Fin 2 → ℝ ↦ 1 / ρ (q 0)) p =
      -(deriv ρ (p 0) / ρ (p 0) ^ 2) := by
    rw [(coordPartialScalar_of_first_coord (fun t ↦ 1 / ρ t) p).1, hinv_d.deriv]
  have hc1 : DifferentiableAt ℝ (fun t ↦ 1 / ρ (Function.update p 1 t 0)) (p 1) := by
    rw [show (fun t : ℝ ↦ 1 / ρ (Function.update p 1 t 0)) = fun _ ↦ 1 / ρ (p 0) by ext t; simp]
    exact differentiableAt_const _
  have hc1_v := (coordPartialScalar_of_first_coord (fun t ↦ 1 / ρ t) p).2
  have hd : ∀ i k : Fin 2, DifferentiableAt ℝ
      (fun t ↦ PseudoEuclidean.coordPartial i X (Function.update p k t)) (p k) := fun i k ↦
    slice_differentiableAt_of_contDiffOn h.isOpen_rectDomain (n := 2) (by decide)
      (h.coordPartial_contDiffOn i) hp k
  have hU_eq : unitFrameU X ρ = fun q ↦ (1 / ρ (q 0)) • PseudoEuclidean.coordPartial 0 X q := rfl
  have hV_eq : unitFrameV X ρ = fun q ↦ (1 / ρ (q 0)) • PseudoEuclidean.coordPartial 1 X q := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hU_eq, coordPartial_smul_fun 0 hc0 (hd 0 0), hc0_v, ← PseudoEuclidean.secondPartial_def]
  · rw [hV_eq, coordPartial_smul_fun 0 hc0 (hd 1 0), hc0_v, ← PseudoEuclidean.secondPartial_def]
  · rw [hU_eq, coordPartial_smul_fun 1 hc1 (hd 0 1), hc1_v, zero_smul, zero_add,
      ← PseudoEuclidean.secondPartial_def]
  · rw [hV_eq, coordPartial_smul_fun 1 hc1 (hd 1 1), hc1_v, zero_smul, zero_add,
      ← PseudoEuclidean.secondPartial_def]

private lemma tangProj_add (w₁ w₂ : Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    tangProj X ρ δ ε p (w₁ + w₂) = tangProj X ρ δ ε p w₁ + tangProj X ρ δ ε p w₂ := by
  simp only [tangProj_def, lorentzInner_add_left, mul_add, add_smul]; abel

private lemma tangProj_smul (c : ℝ) (w : Fin 3 → ℝ) (p : Fin 2 → ℝ) :
    tangProj X ρ δ ε p (c • w) = c • tangProj X ρ δ ε p w := by
  simp only [tangProj_def, lorentzInner_smul_left, smul_add, smul_smul]; ring_nf

private lemma tangProj_unitFrameU (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) : tangProj X ρ δ ε p (unitFrameU X ρ p) = unitFrameU X ρ p := by
  obtain ⟨hU, hUV, _⟩ := h.unitFrame_inner hp
  rw [tangProj_def, hU, hUV, mul_zero, zero_smul, add_zero, ← sq, h.delta_sq_eq_one, one_smul]

private lemma tangProj_unitFrameV (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) : tangProj X ρ δ ε p (unitFrameV X ρ p) = unitFrameV X ρ p := by
  obtain ⟨_, hUV, hV⟩ := h.unitFrame_inner hp
  rw [tangProj_def, lorentzInner_comm, hUV, hV, mul_zero, zero_smul, zero_add, ← sq,
    h.eps_sq_eq_one, one_smul]

/-- Lemma 2.1(a): `∇_U U = 0` on `rectDomain I J`. -/
theorem covDerivU_unitFrameU (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) : covDerivU X ρ δ ε (unitFrameU X ρ) p = 0 := by
  have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  have hX0 : PseudoEuclidean.coordPartial 0 X p = ρ (p 0) • unitFrameU X ρ p := by
    rw [unitFrameU_def, smul_smul, mul_one_div_cancel hρ, one_smul]
  rw [covDerivU_def, (h.coordPartial_unitFrame hp).1, tangProj_add, tangProj_smul, tangProj_smul,
    (h.tangProj_secondPartial hp).1, hX0, tangProj_smul, tangProj_unitFrameU h hp, smul_smul,
    smul_smul, smul_smul, ← add_smul, show -(deriv ρ (p 0) / ρ (p 0) ^ 2) * ρ (p 0) +
      1 / ρ (p 0) * (deriv ρ (p 0) / ρ (p 0)) * ρ (p 0) = 0 by field_simp [hρ]; ring,
    zero_smul, smul_zero]

/-- Lemma 2.1(b): `∇_U V = 0` on `rectDomain I J`. -/
theorem covDerivU_unitFrameV (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) : covDerivU X ρ δ ε (unitFrameV X ρ) p = 0 := by
  have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  have hX1 : PseudoEuclidean.coordPartial 1 X p = ρ (p 0) • unitFrameV X ρ p := by
    rw [unitFrameV_def, smul_smul, mul_one_div_cancel hρ, one_smul]
  rw [covDerivU_def, (h.coordPartial_unitFrame hp).2.1, tangProj_add, tangProj_smul, tangProj_smul,
    (h.tangProj_secondPartial hp).2.1, hX1, tangProj_smul, tangProj_unitFrameV h hp, smul_smul,
    smul_smul, smul_smul, ← add_smul, show -(deriv ρ (p 0) / ρ (p 0) ^ 2) * ρ (p 0) +
      1 / ρ (p 0) * (deriv ρ (p 0) / ρ (p 0)) * ρ (p 0) = 0 by field_simp [hρ]; ring,
    zero_smul, smul_zero]

/-- Lemma 2.1(c): `∇_V U = (ρ' / ρ²) • V` on `rectDomain I J`. -/
theorem covDerivV_unitFrameU (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    covDerivV X ρ δ ε (unitFrameU X ρ) p = (deriv ρ (p 0) / ρ (p 0) ^ 2) • unitFrameV X ρ p := by
  have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  rw [covDerivV_def, (h.coordPartial_unitFrame hp).2.2.1, tangProj_smul,
    (h.tangProj_secondPartial hp).2.2.1, unitFrameV_def, smul_smul, smul_smul, smul_smul]
  congr 1; field_simp [hρ]

/-- Lemma 2.1(d): `∇_V V = -(δ * ε) * (ρ' / ρ²) • U` on `rectDomain I J`. -/
theorem covDerivV_unitFrameV (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    covDerivV X ρ δ ε (unitFrameV X ρ) p =
      (-(δ * ε) * (deriv ρ (p 0) / ρ (p 0) ^ 2)) • unitFrameU X ρ p := by
  have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  rw [covDerivV_def, (h.coordPartial_unitFrame hp).2.2.2, tangProj_smul,
    (h.tangProj_secondPartial hp).2.2.2, unitFrameU_def, smul_smul, smul_smul, smul_smul]
  congr 1; field_simp [hρ]

/-- Full coordinate Gauss equations for `secondPartial i j X` on `rectDomain I J`. -/
theorem secondPartial_eq_gauss (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) (hN : PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p) :
    PseudoEuclidean.secondPartial 0 0 X p =
        (deriv ρ (p 0) / ρ (p 0)) • PseudoEuclidean.coordPartial 0 X p -
          ((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 0) • N p ∧
      PseudoEuclidean.secondPartial 0 1 X p =
        (deriv ρ (p 0) / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p -
          ((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 1) • N p ∧
      PseudoEuclidean.secondPartial 1 0 X p =
        (deriv ρ (p 0) / ρ (p 0)) • PseudoEuclidean.coordPartial 1 X p -
          ((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N p 1 0) • N p ∧
      PseudoEuclidean.secondPartial 1 1 X p =
        (-(δ * ε) * (deriv ρ (p 0) / ρ (p 0))) • PseudoEuclidean.coordPartial 0 X p -
          ((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N p 1 1) • N p := by
  obtain ⟨ht00, ht01, ht10, ht11⟩ := h.tangProj_secondPartial hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := h.vec_eq_tangProj_add_normal hp hN (PseudoEuclidean.secondPartial 0 0 X p)
    rwa [ht00, lorentzInner_def, ← PseudoEuclidean.secondFundForm_apply] at h1
  · have h1 := h.vec_eq_tangProj_add_normal hp hN (PseudoEuclidean.secondPartial 0 1 X p)
    rwa [ht01, lorentzInner_def, ← PseudoEuclidean.secondFundForm_apply] at h1
  · have h1 := h.vec_eq_tangProj_add_normal hp hN (PseudoEuclidean.secondPartial 1 0 X p)
    rwa [ht10, lorentzInner_def, ← PseudoEuclidean.secondFundForm_apply] at h1
  · have h1 := h.vec_eq_tangProj_add_normal hp hN (PseudoEuclidean.secondPartial 1 1 X p)
    rwa [ht11, lorentzInner_def, ← PseudoEuclidean.secondFundForm_apply] at h1

/-- Symmetry `h_{01} = h_{10}` and off-diagonal shape-operator relation
`S_{10} = (δ * ε) S_{01}`. -/
theorem shapeOp_offDiag_relation (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.secondFundForm minkowski3Sign X N p 1 0 =
        PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 1 ∧
      PseudoEuclidean.shapeOp minkowski3Sign X N p 1 0 =
        (δ * ε) * PseudoEuclidean.shapeOp minkowski3Sign X N p 0 1 := by
  have hh : PseudoEuclidean.secondFundForm minkowski3Sign X N p 1 0 =
      PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 1 := by
    simp only [PseudoEuclidean.secondFundForm_apply, h.secondPartial_comm hp 1 0]
  refine ⟨hh, ?_⟩
  rw [PseudoEuclidean.shapeOp_def, h.firstFundForm_inv hp, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, zero_mul, mul_zero, zero_add,
    add_zero, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, Nat.reduceEqDiff, hh]
  linear_combination
    (ρ (p 0) ^ 2)⁻¹ * ε * PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 1 *
      h.delta_sq_eq_one.symm

/-- Entrywise formulas relating `shapeOp` and `secondFundForm` on `rectDomain I J`. -/
theorem IsIntrinsicRotationalOn.shapeOp_entries (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.shapeOp minkowski3Sign X N p 0 0 =
        δ / ρ (p 0) ^ 2 * PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 0 ∧
      PseudoEuclidean.shapeOp minkowski3Sign X N p 0 1 =
        δ / ρ (p 0) ^ 2 * PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 1 ∧
      PseudoEuclidean.shapeOp minkowski3Sign X N p 1 0 =
        ε / ρ (p 0) ^ 2 * PseudoEuclidean.secondFundForm minkowski3Sign X N p 1 0 ∧
      PseudoEuclidean.shapeOp minkowski3Sign X N p 1 1 =
        ε / ρ (p 0) ^ 2 * PseudoEuclidean.secondFundForm minkowski3Sign X N p 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [PseudoEuclidean.shapeOp_def, h.firstFundForm_inv hp, Matrix.mul_apply, Fin.sum_univ_two]
    simp [div_eq_mul_inv, mul_comm]

private lemma coordPartial_normal_aux (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ q ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N q)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J)) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J)
    (i : Fin 2) :
    PseudoEuclidean.coordPartial i N p =
      -(PseudoEuclidean.shapeOp minkowski3Sign X N p 0 i • PseudoEuclidean.coordPartial 0 X p +
        PseudoEuclidean.shapeOp minkowski3Sign X N p 1 i • PseudoEuclidean.coordPartial 1 X p) := by
  have hU := h.isOpen_rectDomain; have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  have hNi_orth : lorentzInner (PseudoEuclidean.coordPartial i N p) (N p) = 0 := by
    have hu := lorentzInner_slice_deriv hU hNdiff hNdiff hp i
      ((tendsto_update_rectDomain h.isOpenInterval_left.isOpen
        h.isOpenInterval_right.isOpen hp i).mono fun t ht ↦
          (h.isUnitNormalAt_lorentzInner_self ht (hN _ ht)).symm) (hasDerivAt_const (p i) _)
    rw [lorentzInner_comm (N p)] at hu; linarith
  have hWj : ∀ j : Fin 2, lorentzInner (PseudoEuclidean.coordPartial i N p)
      (PseudoEuclidean.coordPartial j X p) =
      -PseudoEuclidean.secondFundForm minkowski3Sign X N p i j := fun j ↦ by
    have h1 := PseudoEuclidean.secondFundForm_eq_neg_of_isUnitNormalAt_nhds
      (by filter_upwards [hU.mem_nhds hp] with q hq; exact hN q hq)
      (slice_differentiableAt_of_contDiffOn hU (n := 2) (by decide)
        (h.coordPartial_contDiffOn j) hp i)
      (slice_differentiableAt_of_contDiffOn hU (n := 2) (by decide) hNdiff hp i)
    rw [lorentzInner_comm, lorentzInner_def]; linarith
  have hsym := (shapeOp_offDiag_relation (N := N) h hp).1
  obtain ⟨hS00, hS01, hS10, hS11⟩ := h.shapeOp_entries (N := N) hp
  have hexp := h.vec_eq_tangProj_add_normal hp (hN p hp) (PseudoEuclidean.coordPartial i N p)
  rw [hNi_orth, mul_zero, zero_smul, sub_zero, tangProj_def, unitFrameU_def, unitFrameV_def,
    lorentzInner_smul_right, lorentzInner_smul_right, hWj 0, hWj 1, smul_smul, smul_smul] at hexp
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [hexp, hS00, hS10, hsym, neg_add, ← neg_smul, ← neg_smul]
    congr 1 <;> congr 1 <;> field_simp [hρ]
  · rw [hexp, hS01, hS11, hsym, neg_add, ← neg_smul, ← neg_smul]
    congr 1 <;> congr 1 <;> field_simp [hρ]

/-- First Weingarten equation: `∂_0 N = -(S_{00} X_u + S_{10} X_v)` on `rectDomain I J`. -/
theorem coordPartial_zero_normal (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ q ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N q)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J)) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.coordPartial 0 N p =
      -(PseudoEuclidean.shapeOp minkowski3Sign X N p 0 0 • PseudoEuclidean.coordPartial 0 X p +
        PseudoEuclidean.shapeOp minkowski3Sign X N p 1 0 • PseudoEuclidean.coordPartial 1 X p) :=
  coordPartial_normal_aux h hN hNdiff hp 0

/-- Second Weingarten equation: `∂_1 N = -(S_{01} X_u + S_{11} X_v)` on `rectDomain I J`. -/
theorem coordPartial_one_normal (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ q ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N q)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J)) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.coordPartial 1 N p =
      -(PseudoEuclidean.shapeOp minkowski3Sign X N p 0 1 • PseudoEuclidean.coordPartial 0 X p +
        PseudoEuclidean.shapeOp minkowski3Sign X N p 1 1 • PseudoEuclidean.coordPartial 1 X p) :=
  coordPartial_normal_aux h hN hNdiff hp 1

/-- Frame derivatives `∂_0 U, ∂_0 V, ∂_1 U, ∂_1 V` expressed in the basis `{U, V, N}`. -/
theorem IsIntrinsicRotationalOn.coordPartial_unitFrame_gauss
    (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J)
    (hN : PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p) :
    PseudoEuclidean.coordPartial 0 (unitFrameU X ρ) p =
        -((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 0 / ρ (p 0)) • N p ∧
      PseudoEuclidean.coordPartial 0 (unitFrameV X ρ) p =
        -((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 1 / ρ (p 0)) • N p ∧
      PseudoEuclidean.coordPartial 1 (unitFrameU X ρ) p =
        (deriv ρ (p 0) / ρ (p 0)) • unitFrameV X ρ p -
          ((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N p 1 0 / ρ (p 0)) • N p ∧
      PseudoEuclidean.coordPartial 1 (unitFrameV X ρ) p =
        (-(δ * ε) * (deriv ρ (p 0) / ρ (p 0))) • unitFrameU X ρ p -
          ((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N p 1 1 / ρ (p 0)) • N p := by
  have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  obtain ⟨hf00, hf01, hf10, hf11⟩ := h.coordPartial_unitFrame hp
  obtain ⟨hg00, hg01, hg10, hg11⟩ := secondPartial_eq_gauss h hp hN
  have h0 : -(deriv ρ (p 0) / ρ (p 0) ^ 2) + 1 / ρ (p 0) * (deriv ρ (p 0) / ρ (p 0)) = 0 := by
    field_simp [hρ]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf00, hg00, smul_sub, smul_smul, smul_smul, ← add_sub_assoc, ← add_smul, h0, zero_smul,
      zero_sub, ← neg_smul]; congr 1; ring
  · rw [hf01, hg01, smul_sub, smul_smul, smul_smul, ← add_sub_assoc, ← add_smul, h0, zero_smul,
      zero_sub, ← neg_smul]; congr 1; ring
  · rw [hf10, hg10, smul_sub, unitFrameV_def, smul_smul, smul_smul, smul_smul]
    congr 1 <;> (congr 1; ring)
  · rw [hf11, hg11, smul_sub, unitFrameU_def, smul_smul, smul_smul, smul_smul]
    congr 1 <;> (congr 1; ring)

end FrameAndConnection

/-! ### 2. Intrinsic Curvature Tensor & Gauss Equation (Lemma 2.2) -/

section GaussEquation

variable {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ}

private lemma contDiffOn_unitFrame (h : IsIntrinsicRotationalOn X I J ρ δ ε) :
    ContDiffOn ℝ 2 (unitFrameU X ρ) (rectDomain I J) ∧
      ContDiffOn ℝ 2 (unitFrameV X ρ) (rectDomain I J) := by
  have hinv : ContDiffOn ℝ 2 (fun p : Fin 2 → ℝ ↦ 1 / ρ (p 0)) (rectDomain I J) :=
    contDiffOn_const.div (h.contDiffOn_rho.comp (contDiff_fin2_proj 0).contDiffOn fun _ hp ↦ hp.1)
      fun _ hp ↦ (h.rho_pos hp.1).ne'
  exact ⟨(hinv.smul (h.coordPartial_contDiffOn 0)).congr fun _ _ ↦ (unitFrameU_def _ _ _).symm,
    (hinv.smul (h.coordPartial_contDiffOn 1)).congr fun _ _ ↦ (unitFrameV_def _ _ _).symm⟩

private lemma contDiffOn_secondFundForm (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J)) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun p ↦ PseudoEuclidean.secondFundForm minkowski3Sign X N p i j)
      (rectDomain I J) := by
  have hN1 : ContDiffOn ℝ 1 N (rectDomain I J) := hNdiff.of_le (by decide)
  have hN1' := contDiffOn_pi.mp hN1
  have hs := contDiffOn_pi.mp (h.secondPartial_contDiffOn i j)
  exact (((hs 0).mul (hN1' 0)).add ((hs 1).mul (hN1' 1))).sub ((hs 2).mul (hN1' 2)) |>.congr
    fun p _ ↦ by rw [PseudoEuclidean.secondFundForm_apply, ← lorentzInner_def, lorentzInner_apply]

private lemma contDiffOn_shapeOp_of_normal (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J)) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun p ↦ PseudoEuclidean.shapeOp minkowski3Sign X N p i j)
      (rectDomain I J) := by
  have hρp : ContDiffOn ℝ 1 (fun p : Fin 2 → ℝ ↦ ρ (p 0)) (rectDomain I J) :=
    (h.contDiffOn_rho.of_le (by decide)).comp (contDiff_fin2_proj 0).contDiffOn fun _ hp ↦ hp.1
  have hinvρ2 : ContDiffOn ℝ 1 (fun p : Fin 2 → ℝ ↦ ((ρ (p 0)) ^ 2)⁻¹) (rectDomain I J) :=
    (hρp.pow 2).inv fun _ hp ↦ pow_ne_zero 2 (h.rho_pos hp.1).ne'
  exact ((hinvρ2.mul (contDiffOn_const (c := if i = 0 then δ else ε))).mul
    (contDiffOn_secondFundForm h hNdiff i j)).congr fun p hp ↦ by
      rw [PseudoEuclidean.shapeOp_def, h.firstFundForm_inv hp, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp

/-- Intrinsic curvature tensor formula `R(U, V) V = -(δ * ε) * (ρ ρ'' - (ρ')²) / ρ⁴ • U`. -/
theorem intrinsic_curvature_UVV (h : IsIntrinsicRotationalOn X I J ρ δ ε) {p : Fin 2 → ℝ}
    (hp : p ∈ rectDomain I J) :
    covDerivU X ρ δ ε (covDerivV X ρ δ ε (unitFrameV X ρ)) p -
        covDerivV X ρ δ ε (covDerivU X ρ δ ε (unitFrameV X ρ)) p -
        (-(deriv ρ (p 0) / ρ (p 0) ^ 2)) • covDerivV X ρ δ ε (unitFrameV X ρ) p =
      (-(δ * ε) * (ρ (p 0) * deriv (deriv ρ) (p 0) - deriv ρ (p 0) ^ 2) / ρ (p 0) ^ 4) •
        unitFrameU X ρ p := by
  have hU := h.isOpen_rectDomain; have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  have hρd := (h.contDiffOn_rho.contDiffAt
    (h.isOpenInterval_left.isOpen.mem_nhds hp.1)).differentiableAt (by simp)
  have hρ'd := ((h.contDiffOn_rho.deriv_of_isOpen h.isOpenInterval_left.isOpen (m := 1)
    (by decide)).contDiffAt (h.isOpenInterval_left.isOpen.mem_nhds hp.1)).differentiableAt (by simp)
  set cfun : ℝ → ℝ := fun u ↦ -(δ * ε) * (deriv ρ u / ρ u ^ 2)
  have hpow : HasDerivAt (fun u ↦ ρ u ^ 2) (2 * ρ (p 0) * deriv ρ (p 0)) (p 0) := by
    convert hρd.hasDerivAt.pow 2 using 1; ring
  have hcfun : HasDerivAt cfun (-(δ * ε) * ((deriv (deriv ρ) (p 0) * ρ (p 0) ^ 2 -
      deriv ρ (p 0) * (2 * ρ (p 0) * deriv ρ (p 0))) / (ρ (p 0) ^ 2) ^ 2)) (p 0) :=
    (hρ'd.hasDerivAt.div hpow (pow_ne_zero 2 hρ)).const_mul (-(δ * ε))
  have hterm2 : covDerivV X ρ δ ε (covDerivU X ρ δ ε (unitFrameV X ρ)) p = 0 := by
    have hevU : covDerivU X ρ δ ε (unitFrameV X ρ) =ᶠ[nhds p] fun _ ↦ (0 : Fin 3 → ℝ) := by
      filter_upwards [hU.mem_nhds hp] with q hq; exact covDerivU_unitFrameV h hq
    rw [covDerivV_def, PseudoEuclidean.coordPartial_congr_of_nhds hevU,
      PseudoEuclidean.coordPartial_const, tangProj_def, lorentzInner_zero_left,
      lorentzInner_zero_left, mul_zero, mul_zero, zero_smul, zero_smul, add_zero, smul_zero]
  have hevV : covDerivV X ρ δ ε (unitFrameV X ρ) =ᶠ[nhds p]
      fun q ↦ cfun (q 0) • unitFrameU X ρ q := by
    filter_upwards [hU.mem_nhds hp] with q hq; exact covDerivV_unitFrameV h hq
  have hU_tang : tangProj X ρ δ ε p (PseudoEuclidean.coordPartial 0 (unitFrameU X ρ) p) = 0 := by
    have h1 := covDerivU_unitFrameU h hp; rw [covDerivU_def] at h1
    exact (smul_eq_zero.mp h1).resolve_left (one_div_ne_zero hρ)
  rw [covDerivU_def, PseudoEuclidean.coordPartial_congr_of_nhds hevV,
    coordPartial_smul_fun 0 (by simpa using hcfun.differentiableAt)
      (slice_differentiableAt_of_contDiffOn hU (n := 2) (by decide) (contDiffOn_unitFrame h).1
        hp 0),
    tangProj_add, tangProj_smul, tangProj_smul, (coordPartialScalar_of_first_coord cfun p).1,
    hcfun.deriv, tangProj_unitFrameU h hp, hU_tang, smul_zero, add_zero, smul_smul,
    hterm2, sub_zero, covDerivV_unitFrameV h hp, smul_smul, ← sub_smul]
  congr 1; field_simp [hρ]; ring

/-- Lemma 2.2 (shape-operator determinant):
`det (shapeOp) = ε * (ρ ρ'' - (ρ')²) / ρ⁴` on `rectDomain I J`. -/
theorem intrinsicRotational_det_shapeOp (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ q ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N q)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J)) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    (PseudoEuclidean.shapeOp minkowski3Sign X N p).det =
      ε * (ρ (p 0) * deriv (deriv ρ) (p 0) - deriv ρ (p 0) ^ 2) / ρ (p 0) ^ 4 := by
  have hU := h.isOpen_rectDomain; have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  have hρd := (h.contDiffOn_rho.contDiffAt
    (h.isOpenInterval_left.isOpen.mem_nhds hp.1)).differentiableAt (by simp)
  have hρ'd := ((h.contDiffOn_rho.deriv_of_isOpen h.isOpenInterval_left.isOpen (m := 1)
    (by decide)).contDiffAt (h.isOpenInterval_left.isOpen.mem_nhds hp.1)).differentiableAt (by simp)
  have hρ_c1 : ContDiffOn ℝ 1 (fun q : Fin 2 → ℝ ↦ 1 / ρ (q 0)) (rectDomain I J) :=
    contDiffOn_const.div ((h.contDiffOn_rho.of_le (by decide)).comp
      (contDiff_fin2_proj 0).contDiffOn fun _ hq ↦ hq.1) fun _ hq ↦ (h.rho_pos hq.1).ne'
  set c00 : (Fin 2 → ℝ) → ℝ :=
    fun q ↦ -((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N q 0 0 / ρ (q 0))
  set d10 : (Fin 2 → ℝ) → ℝ := fun q ↦ deriv ρ (q 0) / ρ (q 0)
  set e10 : (Fin 2 → ℝ) → ℝ :=
    fun q ↦ -((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N q 1 0 / ρ (q 0))
  have hc_diff : ∀ a b k : Fin 2, DifferentiableAt ℝ (fun t ↦
      (-((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N
        (Function.update p k t) a b / ρ (Function.update p k t 0)))) (p k) := fun a b k ↦ by
    have hcd : ContDiffOn ℝ 1 (fun q : Fin 2 → ℝ ↦
        -((δ * ε) * PseudoEuclidean.secondFundForm minkowski3Sign X N q a b / ρ (q 0)))
        (rectDomain I J) :=
      (((contDiffOn_const (c := δ * ε)).mul (contDiffOn_secondFundForm h hNdiff a b)).mul
        hρ_c1).neg.congr fun q _ ↦ by ring
    exact (hasDerivAt_update_slice_scalar hU (n := 1) (by decide) hcd hp k).differentiableAt
  have hd10_has : HasDerivAt (fun t ↦ deriv ρ t / ρ t)
      ((deriv (deriv ρ) (p 0) * ρ (p 0) - deriv ρ (p 0) * deriv ρ (p 0)) / ρ (p 0) ^ 2) (p 0) :=
    hρ'd.hasDerivAt.div hρd.hasDerivAt hρ
  have h10_eq : PseudoEuclidean.secondPartial 1 0 (unitFrameU X ρ) p =
      PseudoEuclidean.coordPartialScalar 1 c00 p • N p +
        c00 p • PseudoEuclidean.coordPartial 1 N p := by
    have hev : PseudoEuclidean.coordPartial 0 (unitFrameU X ρ) =ᶠ[nhds p] fun q ↦ c00 q • N q := by
      filter_upwards [hU.mem_nhds hp] with q hq
      simpa [c00, neg_smul] using (h.coordPartial_unitFrame_gauss hq (hN q hq)).1
    rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_congr_of_nhds hev]
    exact coordPartial_smul_fun 1 (hc_diff 0 0 1)
      (slice_differentiableAt_of_contDiffOn hU (n := 2) (by decide) hNdiff hp 1)
  have h01_eq : PseudoEuclidean.secondPartial 0 1 (unitFrameU X ρ) p =
      (PseudoEuclidean.coordPartialScalar 0 d10 p • unitFrameV X ρ p +
          d10 p • PseudoEuclidean.coordPartial 0 (unitFrameV X ρ) p) +
        (PseudoEuclidean.coordPartialScalar 0 e10 p • N p +
          e10 p • PseudoEuclidean.coordPartial 0 N p) := by
    have hev : PseudoEuclidean.coordPartial 1 (unitFrameU X ρ) =ᶠ[nhds p]
        fun q ↦ d10 q • unitFrameV X ρ q + e10 q • N q := by
      filter_upwards [hU.mem_nhds hp] with q hq
      simpa [d10, e10, sub_eq_add_neg, neg_smul] using
        (h.coordPartial_unitFrame_gauss hq (hN q hq)).2.2.1
    have hVd := slice_differentiableAt_of_contDiffOn hU (n := 2) (by decide)
      (contDiffOn_unitFrame h).2 hp 0
    have hNd := slice_differentiableAt_of_contDiffOn hU (n := 2) (by decide) hNdiff hp 0
    have hd10d : DifferentiableAt ℝ (fun t ↦ d10 (Function.update p 0 t)) (p 0) := by
      simpa [d10] using hd10_has.differentiableAt
    rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_congr_of_nhds hev,
      PseudoEuclidean.coordPartial_add (hd10d.smul hVd) ((hc_diff 1 0 0).smul hNd),
      coordPartial_smul_fun 0 hd10d hVd, coordPartial_smul_fun 0 (hc_diff 1 0 0) hNd]
  have hproj := congr_arg (fun w ↦ lorentzInner w (unitFrameV X ρ p))
    (secondPartial_comm_of_contDiffOn hU (contDiffOn_unitFrame h).1 hp 0 1)
  rw [h01_eq, h10_eq] at hproj
  obtain ⟨_, hUV, hVV⟩ := h.unitFrame_inner hp
  have hVN : lorentzInner (N p) (unitFrameV X ρ p) = 0 := by
    rw [unitFrameV_def, lorentzInner_smul_right, lorentzInner_comm, lorentzInner_def,
      (hN p hp).orthogonal 1, mul_zero]
  have hV0_V : lorentzInner (PseudoEuclidean.coordPartial 0 (unitFrameV X ρ) p)
      (unitFrameV X ρ p) = 0 := by
    rw [(h.coordPartial_unitFrame_gauss hp (hN p hp)).2.1, lorentzInner_smul_left, hVN, mul_zero]
  have hNi_V : ∀ i : Fin 2, lorentzInner (PseudoEuclidean.coordPartial i N p)
      (unitFrameV X ρ p) = -(ε * ρ (p 0) * PseudoEuclidean.shapeOp minkowski3Sign X N p 1 i) :=
    fun i ↦ by
      rw [coordPartial_normal_aux h hN hNdiff hp i, lorentzInner_neg_left, lorentzInner_add_left,
        lorentzInner_smul_left, lorentzInner_smul_left,
        show PseudoEuclidean.coordPartial 0 X p = ρ (p 0) • unitFrameU X ρ p by
          rw [unitFrameU_def, smul_smul, mul_one_div_cancel hρ, one_smul],
        show PseudoEuclidean.coordPartial 1 X p = ρ (p 0) • unitFrameV X ρ p by
          rw [unitFrameV_def, smul_smul, mul_one_div_cancel hρ, one_smul],
        lorentzInner_smul_left, lorentzInner_smul_left, hUV, hVV]; ring
  have hd10_v : PseudoEuclidean.coordPartialScalar 0 d10 p =
      (deriv (deriv ρ) (p 0) * ρ (p 0) - deriv ρ (p 0) * deriv ρ (p 0)) / ρ (p 0) ^ 2 := by
    rw [show d10 = fun q : Fin 2 → ℝ ↦ deriv ρ (q 0) / ρ (q 0) from rfl,
      (coordPartialScalar_of_first_coord (fun u ↦ deriv ρ u / ρ u) p).1, hd10_has.deriv]
  simp only [lorentzInner_add_left, lorentzInner_smul_left, hVV, hVN, hV0_V, hNi_V 0, hNi_V 1,
    mul_zero, add_zero, zero_add, hd10_v] at hproj
  obtain ⟨hS00, hS01, _, _⟩ := h.shapeOp_entries (N := N) hp
  have h00' : PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 0 =
      δ * ρ (p 0) ^ 2 * PseudoEuclidean.shapeOp minkowski3Sign X N p 0 0 := by
    rw [hS00]; field_simp [hρ]; linear_combination
      -(PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 0) * h.delta_sq_eq_one
  have h10' : PseudoEuclidean.secondFundForm minkowski3Sign X N p 1 0 =
      δ * ρ (p 0) ^ 2 * PseudoEuclidean.shapeOp minkowski3Sign X N p 0 1 := by
    rw [hS01, (shapeOp_offDiag_relation (N := N) h hp).1]; field_simp [hρ]; linear_combination
      -(PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 1) * h.delta_sq_eq_one
  simp only [c00, e10, h00', h10'] at hproj
  have hde : δ ^ 2 * ε ^ 2 = 1 := by rw [h.delta_sq_eq_one, h.eps_sq_eq_one, mul_one]
  rw [Matrix.det_fin_two]; field_simp [hρ] at hproj ⊢
  linear_combination -hproj - ρ (p 0) ^ 4 *
    (PseudoEuclidean.shapeOp minkowski3Sign X N p 0 0 *
      PseudoEuclidean.shapeOp minkowski3Sign X N p 1 1 -
      PseudoEuclidean.shapeOp minkowski3Sign X N p 0 1 *
      PseudoEuclidean.shapeOp minkowski3Sign X N p 1 0) * hde

/-- Lemma 2.2 (Gaussian curvature):
`gaussCurv = -δ * (ρ ρ'' - (ρ')²) / ρ⁴` on `rectDomain I J`. -/
theorem intrinsicRotational_gaussCurv (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ q ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N q)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J)) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    PseudoEuclidean.gaussCurv minkowski3Sign X N p =
      -δ * (ρ (p 0) * deriv (deriv ρ) (p 0) - deriv ρ (p 0) ^ 2) / ρ (p 0) ^ 4 := by
  rw [PseudoEuclidean.gaussCurv_eq_det_shapeOp (h.isNonDegenerateAt hp), ← lorentzInner_def,
    h.isUnitNormalAt_lorentzInner_self hp (hN p hp), intrinsicRotational_det_shapeOp h hN hNdiff hp]
  have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  field_simp [hρ]
  linear_combination -(δ * (ρ (p 0) * deriv (deriv ρ) (p 0) - deriv ρ (p 0) ^ 2)) * h.eps_sq_eq_one

/-- Lemma 2.2 for surfaces with twist:
`λ₁(u) λ₂(u) = ε * (ρ(u) ρ''(u) - ρ'(u)²) / ρ(u)⁴` for all `u ∈ I`. -/
theorem HasTwistOn.gauss_eq {α lam1 lam2 : ℝ → ℝ} (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    {u : ℝ} (hu : u ∈ I) :
    lam1 u * lam2 u = ε * (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) / ρ u ^ 4 := by
  obtain ⟨v₀, hv₀⟩ := h.isIntrinsicRotational.isOpenInterval_right.nonempty
  have hp : uvVec u v₀ ∈ rectDomain I J := by simp [hu, hv₀]
  simpa [uvVec_zero] using (h.det_shapeOp hp).symm.trans
    (intrinsicRotational_det_shapeOp h.isIntrinsicRotational
      (fun _ hq ↦ h.isUnitNormalAt hq) h.contDiffOn_N hp)

end GaussEquation

/-! ### 3. Codazzi Equations (Lemma 2.3) -/

section CodazziEquations

variable {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ}

/-- Coordinate Codazzi system `\eqref{wor}` for a `2 × 2` matrix field `a` on `rectDomain I J`. -/
def SatisfiesCodazziCoord (ρ : ℝ → ℝ) (δ ε : ℝ)
    (a : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (I J : Set ℝ) : Prop :=
  ∀ p ∈ rectDomain I J,
    ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 0 1) p -
          PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 0 0) p) +
        deriv ρ (p 0) * (δ * ε * a p 1 0 + a p 0 1) = 0 ∧
      ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 1 1) p -
          PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 1 0) p) -
        deriv ρ (p 0) * (a p 0 0 - a p 1 1) = 0

/-- Definitional unfolding of `SatisfiesCodazziCoord`. -/
theorem satisfiesCodazziCoord_def (ρ : ℝ → ℝ) (δ ε : ℝ)
    (a : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (I J : Set ℝ) :
    SatisfiesCodazziCoord ρ δ ε a I J =
      ∀ p ∈ rectDomain I J,
        ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 0 1) p -
              PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 0 0) p) +
            deriv ρ (p 0) * (δ * ε * a p 1 0 + a p 0 1) = 0 ∧
          ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 1 1) p -
              PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 1 0) p) -
            deriv ρ (p 0) * (a p 0 0 - a p 1 1) = 0 := by rw [SatisfiesCodazziCoord]

@[simp, grind =] theorem satisfiesCodazziCoord_iff {ρ : ℝ → ℝ} {δ ε : ℝ}
    {a : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {I J : Set ℝ} :
    SatisfiesCodazziCoord ρ δ ε a I J ↔
      ∀ p ∈ rectDomain I J,
        ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 0 1) p -
              PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 0 0) p) +
            deriv ρ (p 0) * (δ * ε * a p 1 0 + a p 0 1) = 0 ∧
          ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 1 1) p -
              PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 1 0) p) -
            deriv ρ (p 0) * (a p 0 0 - a p 1 1) = 0 := Iff.rfl

/-- Coordinate Codazzi equations `\eqref{wor}` hold for the shape operator of any intrinsic
rotational surface `(X, N)` on `rectDomain I J`. -/
theorem intrinsicRotational_satisfiesCodazziCoord (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ q ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N q)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J)) :
    SatisfiesCodazziCoord ρ δ ε (PseudoEuclidean.shapeOp minkowski3Sign X N) I J := by
  intro p hp
  have hU := h.isOpen_rectDomain; have hρ : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
  set S := PseudoEuclidean.shapeOp minkowski3Sign X N
  have hSd : ∀ i j k : Fin 2, DifferentiableAt ℝ (fun t ↦ S (Function.update p k t) i j) (p k) :=
    fun i j k ↦ (hasDerivAt_update_slice_scalar hU (n := 1) (by decide)
      (contDiffOn_shapeOp_of_normal h hNdiff i j) hp k).differentiableAt
  have hXd : ∀ i k : Fin 2, DifferentiableAt ℝ
      (fun t ↦ PseudoEuclidean.coordPartial i X (Function.update p k t)) (p k) := fun i k ↦
    slice_differentiableAt_of_contDiffOn hU (n := 2) (by decide) (h.coordPartial_contDiffOn i) hp k
  have hNij : ∀ i j : Fin 2, PseudoEuclidean.secondPartial i j N p =
      -((PseudoEuclidean.coordPartialScalar i (fun q ↦ S q 0 j) p •
            PseudoEuclidean.coordPartial 0 X p +
          S p 0 j • PseudoEuclidean.secondPartial i 0 X p) +
        (PseudoEuclidean.coordPartialScalar i (fun q ↦ S q 1 j) p •
            PseudoEuclidean.coordPartial 1 X p +
          S p 1 j • PseudoEuclidean.secondPartial i 1 X p)) := fun i j ↦ by
    have hev : PseudoEuclidean.coordPartial j N =ᶠ[nhds p]
        fun q ↦ -(S q 0 j • PseudoEuclidean.coordPartial 0 X q +
          S q 1 j • PseudoEuclidean.coordPartial 1 X q) := by
      filter_upwards [hU.mem_nhds hp] with q hq; exact coordPartial_normal_aux h hN hNdiff hq j
    rw [PseudoEuclidean.secondPartial_def, PseudoEuclidean.coordPartial_congr_of_nhds hev,
      PseudoEuclidean.coordPartial_neg,
      PseudoEuclidean.coordPartial_add ((hSd 0 j i).smul (hXd 0 i)) ((hSd 1 j i).smul (hXd 1 i)),
      coordPartial_smul_fun i (hSd 0 j i) (hXd 0 i), coordPartial_smul_fun i (hSd 1 j i) (hXd 1 i),
      ← PseudoEuclidean.secondPartial_def, ← PseudoEuclidean.secondPartial_def]
  have hcomm := secondPartial_comm_of_contDiffOn hU hNdiff hp 0 1
  obtain ⟨hg00, hg01, hg11⟩ := h.coordPartial_inner hp
  obtain ⟨h000, h001, h010, h011, h110, h111⟩ := h.secondPartial_inner_coordPartial hp
  have h100 : lorentzInner (PseudoEuclidean.secondPartial 1 0 X p)
      (PseudoEuclidean.coordPartial 0 X p) = 0 := by rwa [h.secondPartial_comm hp 1 0]
  have h101 : lorentzInner (PseudoEuclidean.secondPartial 1 0 X p)
      (PseudoEuclidean.coordPartial 1 X p) = ε * ρ (p 0) * deriv ρ (p 0) := by
    rwa [h.secondPartial_comm hp 1 0]
  have hδ0 : δ ≠ 0 := fun h0 ↦ by have := h.delta_sq_eq_one; rw [h0] at this; norm_num at this
  have hε0 : ε ≠ 0 := fun h0 ↦ by have := h.eps_sq_eq_one; rw [h0] at this; norm_num at this
  refine ⟨?_, ?_⟩
  · have hproj := congr_arg (fun w ↦ lorentzInner w (PseudoEuclidean.coordPartial 0 X p)) hcomm
    rw [hNij 0 1, hNij 1 0] at hproj
    simp only [lorentzInner_neg_left, lorentzInner_add_left, lorentzInner_smul_left,
      hg00, lorentzInner_comm (PseudoEuclidean.coordPartial 1 X p), hg01,
      h000, h010, h100, h110, mul_zero, add_zero, zero_add] at hproj
    exact (mul_eq_zero.mp (show δ * ρ (p 0) *
      (ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ S q 0 1) p -
        PseudoEuclidean.coordPartialScalar 1 (fun q ↦ S q 0 0) p) +
        deriv ρ (p 0) * (δ * ε * S p 1 0 + S p 0 1)) = 0 by
      linear_combination -hproj + deriv ρ (p 0) * ρ (p 0) * ε * S p 1 0 *
        h.delta_sq_eq_one)).resolve_left (mul_ne_zero hδ0 hρ)
  · have hproj := congr_arg (fun w ↦ lorentzInner w (PseudoEuclidean.coordPartial 1 X p)) hcomm
    rw [hNij 0 1, hNij 1 0] at hproj
    simp only [lorentzInner_neg_left, lorentzInner_add_left, lorentzInner_smul_left,
      hg01, hg11, h001, h011, h101, h111, mul_zero, add_zero, zero_add] at hproj
    exact (mul_eq_zero.mp (show ε * ρ (p 0) *
      (ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ S q 1 1) p -
        PseudoEuclidean.coordPartialScalar 1 (fun q ↦ S q 1 0) p) -
        deriv ρ (p 0) * (S p 0 0 - S p 1 1)) = 0 by linear_combination -hproj)).resolve_left
      (mul_ne_zero hε0 hρ)

private lemma coordPartialScalar_rotConj {I J : Set ℝ} (hI : IsOpen I)
    {α lam1 lam2 : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hl1 : ContDiffOn ℝ 1 lam1 I)
    (hl2 : ContDiffOn ℝ 1 lam2 I) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    let a : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
      rotMatrix (-α (q 1)) * Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * rotMatrix (α (q 1))
    PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 0 1) p =
        Real.sin (α (p 1)) * Real.cos (α (p 1)) * (deriv lam2 (p 0) - deriv lam1 (p 0)) ∧
      PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 0 0) p =
        2 * Real.sin (α (p 1)) * Real.cos (α (p 1)) * deriv α (p 1) *
          (lam2 (p 0) - lam1 (p 0)) ∧
      PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 1 1) p =
        Real.cos (α (p 1)) ^ 2 * deriv lam2 (p 0) + Real.sin (α (p 1)) ^ 2 * deriv lam1 (p 0) ∧
      PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 1 0) p =
        Real.cos (2 * α (p 1)) * deriv α (p 1) * (lam2 (p 0) - lam1 (p 0)) := by
  intro a
  have hd1 := ((hl1.contDiffAt (hI.mem_nhds hp.1)).differentiableAt (by simp)).hasDerivAt
  have hd2 := ((hl2.contDiffAt (hI.mem_nhds hp.1)).differentiableAt (by simp)).hasDerivAt
  have hdα := ((hα.contDiffAt (x := p 1)).differentiableAt (by simp)).hasDerivAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact HasDerivAt.coordPartialScalar_eq (by
      convert ((hd2.sub hd1).const_mul (Real.sin (2 * α (p 1)))).div_const 2 using 1
      · ext t; simp [a, rotMatrix_conj_diag]
      · rw [Real.sin_two_mul]; ring)
  · exact HasDerivAt.coordPartialScalar_eq (by
      convert ((hdα.cos.pow 2).mul_const (lam1 (p 0))).add
        ((hdα.sin.pow 2).mul_const (lam2 (p 0))) using 1
      · ext t; simp [a, rotMatrix_conj_diag]
      · ring)
  · exact HasDerivAt.coordPartialScalar_eq (by
      convert (hd2.const_mul (Real.cos (α (p 1)) ^ 2)).add
        (hd1.const_mul (Real.sin (α (p 1)) ^ 2)) using 1
      · ext t; simp [a, rotMatrix_conj_diag])
  · exact HasDerivAt.coordPartialScalar_eq (by
      convert (((hdα.const_mul 2).sin).mul_const (lam2 (p 0) - lam1 (p 0))).div_const 2 using 1
      · ext t; simp [a, rotMatrix_conj_diag]
      · ring)

private lemma coordPartialScalar_hypRotConj {I J : Set ℝ} (hI : IsOpen I)
    {α lam1 lam2 : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hl1 : ContDiffOn ℝ 1 lam1 I)
    (hl2 : ContDiffOn ℝ 1 lam2 I) {p : Fin 2 → ℝ} (hp : p ∈ rectDomain I J) :
    let a : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
      hypRotMatrix (-α (q 1)) * Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * hypRotMatrix (α (q 1))
    PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 0 1) p =
        -(Real.sinh (α (p 1)) * Real.cosh (α (p 1)) * (deriv lam2 (p 0) - deriv lam1 (p 0))) ∧
      PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 0 0) p =
        2 * Real.sinh (α (p 1)) * Real.cosh (α (p 1)) * deriv α (p 1) *
          (lam1 (p 0) - lam2 (p 0)) ∧
      PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 1 1) p =
        Real.cosh (α (p 1)) ^ 2 * deriv lam2 (p 0) - Real.sinh (α (p 1)) ^ 2 * deriv lam1 (p 0) ∧
      PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 1 0) p =
        Real.cosh (2 * α (p 1)) * deriv α (p 1) * (lam2 (p 0) - lam1 (p 0)) := by
  intro a
  have hd1 := ((hl1.contDiffAt (hI.mem_nhds hp.1)).differentiableAt (by simp)).hasDerivAt
  have hd2 := ((hl2.contDiffAt (hI.mem_nhds hp.1)).differentiableAt (by simp)).hasDerivAt
  have hdα := ((hα.contDiffAt (x := p 1)).differentiableAt (by simp)).hasDerivAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact HasDerivAt.coordPartialScalar_eq (by
      convert ((hd2.sub hd1).const_mul (-Real.sinh (2 * α (p 1)))).div_const 2 using 1
      · ext t; simp [a, hypRotMatrix_conj_diag]
      · rw [Real.sinh_two_mul]; ring)
  · exact HasDerivAt.coordPartialScalar_eq (by
      convert ((hdα.cosh.pow 2).mul_const (lam1 (p 0))).sub
        ((hdα.sinh.pow 2).mul_const (lam2 (p 0))) using 1
      · ext t; simp [a, hypRotMatrix_conj_diag]
      · ring)
  · exact HasDerivAt.coordPartialScalar_eq (by
      convert (hd2.const_mul (Real.cosh (α (p 1)) ^ 2)).sub
        (hd1.const_mul (Real.sinh (α (p 1)) ^ 2)) using 1
      · ext t; simp [a, hypRotMatrix_conj_diag])
  · exact HasDerivAt.coordPartialScalar_eq (by
      convert (((hdα.const_mul 2).sinh).mul_const (lam2 (p 0) - lam1 (p 0))).div_const 2 using 1
      · ext t; simp [a, hypRotMatrix_conj_diag]
      · ring)

private lemma mul_inv_add_iff_clear_den {r A B : ℝ} (hr : r ≠ 0) :
    (A + 1 / r * B = 0) ↔ r * A + B = 0 := by
  constructor <;> intro h
  · have h' := congr_arg (fun x ↦ r * x) h; field_simp [hr] at h'; linear_combination h'
  · suffices r * (A + 1 / r * B) = 0 from (mul_eq_zero.mp this).resolve_left hr
    field_simp [hr]; linear_combination h

private lemma codazzi_spacelike_alg {s c r r' l₁ l₂ l₁' l₂' α' : ℝ}
    (hr : r ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) :
    (r * (s * c * (l₂' - l₁') - 2 * s * c * α' * (l₂ - l₁)) +
        r' * (2 * s * c * (l₂ - l₁) / 2 + 2 * s * c * (l₂ - l₁) / 2) = 0 ∧
      r * (c ^ 2 * l₂' + s ^ 2 * l₁' - (c ^ 2 - s ^ 2) * α' * (l₂ - l₁)) -
        r' * (c ^ 2 * l₁ + s ^ 2 * l₂ - (c ^ 2 * l₂ + s ^ 2 * l₁)) = 0) ↔
    (2 * s * c * r * (l₁' + l₂') = 0 ∧
      -l₁' * s ^ 2 + l₂' * c ^ 2 + 1 / r * (l₁ - l₂) * (r * α' - r') = 0) := by
  set E1 := r * (s * c * (l₂' - l₁') - 2 * s * c * α' * (l₂ - l₁)) +
    r' * (2 * s * c * (l₂ - l₁) / 2 + 2 * s * c * (l₂ - l₁) / 2)
  set E2 := r * (c ^ 2 * l₂' + s ^ 2 * l₁' - (c ^ 2 - s ^ 2) * α' * (l₂ - l₁)) -
    r' * (c ^ 2 * l₁ + s ^ 2 * l₂ - (c ^ 2 * l₂ + s ^ 2 * l₁))
  set C1 := 2 * s * c * r * (l₁' + l₂')
  set C2 := r * (-l₁' * s ^ 2 + l₂' * c ^ 2) + (l₁ - l₂) * (r * α' - r')
  have hC2 : (-l₁' * s ^ 2 + l₂' * c ^ 2 + 1 / r * (l₁ - l₂) * (r * α' - r') = 0) ↔
      C2 = 0 := by
    have h0 := mul_inv_add_iff_clear_den
      (A := -l₁' * s ^ 2 + l₂' * c ^ 2) (B := (l₁ - l₂) * (r * α' - r')) hr
    simpa [C2, mul_assoc] using h0
  rw [hC2]
  set S := r * (l₁' + l₂')
  set M := 2 * (l₁ - l₂) * (r * α' - r') + r * (l₂' - l₁')
  have hE1 : E1 = s * c * M := by dsimp [E1, M]; ring
  have hE2 : E2 = S / 2 + (c ^ 2 - s ^ 2) * M / 2 := by
    dsimp [E2, S, M]; linear_combination r * (l₁' + l₂') / 2 * hcs
  have hC2e : C2 = (c ^ 2 - s ^ 2) * S / 2 + M / 2 := by
    dsimp [C2, S, M]; linear_combination r * (l₂' - l₁') / 2 * hcs
  have hsq : (c ^ 2 - s ^ 2) ^ 2 + (2 * s * c) ^ 2 = 1 := by
    linear_combination (c ^ 2 + s ^ 2 + 1) * hcs
  have h1 : 4 * s * c * E2 - 2 * (c ^ 2 - s ^ 2) * E1 = C1 := by
    rw [hE1, hE2]; dsimp [C1, S]; ring
  have h2 : (c ^ 2 - s ^ 2) * E2 + 2 * s * c * E1 = C2 := by
    rw [hE1, hE2, hC2e]; linear_combination M / 2 * hsq
  have h3 : 2 * s * c * C2 - (c ^ 2 - s ^ 2) * C1 / 2 = E1 := by
    rw [← h1, ← h2]; linear_combination E1 * hsq
  have h4 : (c ^ 2 - s ^ 2) * C2 + s * c * C1 = E2 := by
    rw [← h1, ← h2]; linear_combination E2 * hsq
  exact ⟨fun ⟨a, b⟩ ↦ ⟨by rw [← h1, a, b]; ring, by rw [← h2, a, b]; ring⟩,
    fun ⟨a, b⟩ ↦ ⟨by rw [← h3, a, b]; ring, by rw [← h4, a, b]; ring⟩⟩

private lemma codazzi_timelike_alg {s c r r' l₁ l₂ l₁' l₂' α' : ℝ}
    (hr : r ≠ 0) (hcs : c ^ 2 - s ^ 2 = 1) :
    (r * (-(s * c * (l₂' - l₁')) - 2 * s * c * α' * (l₁ - l₂)) +
        r' * (-(2 * s * c * (l₂ - l₁) / 2) + -(2 * s * c) * (l₂ - l₁) / 2) = 0 ∧
      r * (c ^ 2 * l₂' - s ^ 2 * l₁' - (c ^ 2 + s ^ 2) * α' * (l₂ - l₁)) -
        r' * (c ^ 2 * l₁ - s ^ 2 * l₂ - (c ^ 2 * l₂ - s ^ 2 * l₁)) = 0) ↔
    (2 * s * c * r * (l₁' + l₂') = 0 ∧
      s ^ 2 * l₁' + c ^ 2 * l₂' + 1 / r * (l₁ - l₂) * (r * α' - r') = 0) := by
  set E1 := r * (-(s * c * (l₂' - l₁')) - 2 * s * c * α' * (l₁ - l₂)) +
    r' * (-(2 * s * c * (l₂ - l₁) / 2) + -(2 * s * c) * (l₂ - l₁) / 2)
  set E2 := r * (c ^ 2 * l₂' - s ^ 2 * l₁' - (c ^ 2 + s ^ 2) * α' * (l₂ - l₁)) -
    r' * (c ^ 2 * l₁ - s ^ 2 * l₂ - (c ^ 2 * l₂ - s ^ 2 * l₁))
  set C1 := 2 * s * c * r * (l₁' + l₂')
  set C2 := r * (s ^ 2 * l₁' + c ^ 2 * l₂') + (l₁ - l₂) * (r * α' - r')
  have hC2 : (s ^ 2 * l₁' + c ^ 2 * l₂' + 1 / r * (l₁ - l₂) * (r * α' - r') = 0) ↔
      C2 = 0 := by
    have h0 := mul_inv_add_iff_clear_den
      (A := s ^ 2 * l₁' + c ^ 2 * l₂') (B := (l₁ - l₂) * (r * α' - r')) hr
    simpa [C2, mul_assoc] using h0
  rw [hC2]
  set S := r * (l₁' + l₂')
  set M := 2 * (l₁ - l₂) * (r * α' - r') + r * (l₂' - l₁')
  have hE1 : E1 = -(s * c * M) := by dsimp [E1, M]; ring
  have hE2 : E2 = S / 2 + (c ^ 2 + s ^ 2) * M / 2 := by
    dsimp [E2, S, M]; linear_combination r * (l₁' + l₂') / 2 * hcs
  have hC2e : C2 = (c ^ 2 + s ^ 2) * S / 2 + M / 2 := by
    dsimp [C2, S, M]; linear_combination r * (l₂' - l₁') / 2 * hcs
  have hsq : (c ^ 2 + s ^ 2) ^ 2 - (2 * s * c) ^ 2 = 1 := by
    linear_combination (c ^ 2 - s ^ 2 + 1) * hcs
  have h1 : 4 * s * c * E2 + 2 * (c ^ 2 + s ^ 2) * E1 = C1 := by
    rw [hE1, hE2]; dsimp [C1, S]; ring
  have h2 : (c ^ 2 + s ^ 2) * E2 + 2 * s * c * E1 = C2 := by
    rw [hE1, hE2, hC2e]; linear_combination M / 2 * hsq
  have h3 : (c ^ 2 + s ^ 2) * C1 / 2 - 2 * s * c * C2 = E1 := by
    rw [← h1, ← h2]; linear_combination E1 * hsq
  have h4 : (c ^ 2 + s ^ 2) * C2 - s * c * C1 = E2 := by
    rw [← h1, ← h2]; linear_combination E2 * hsq
  exact ⟨fun ⟨a, b⟩ ↦ ⟨by rw [← h1, a, b]; ring, by rw [← h2, a, b]; ring⟩,
    fun ⟨a, b⟩ ↦ ⟨by rw [← h3, a, b]; ring, by rw [← h4, a, b]; ring⟩⟩

/-- Lemma 2.3(1): in the spacelike case (`δ * ε = 1`), the coordinate Codazzi equations
`\eqref{wor}` for `R_{-α} diag(λ₁, λ₂) R_α` are equivalent to `\eqref{cod11}`. -/
theorem satisfiesCodazziCoord_spacelike_iff {α lam1 lam2 : ℝ → ℝ}
    (hI : IsOpen I) (hρpos : ∀ u ∈ I, 0 < ρ u) (hσ : δ * ε = 1)
    (hα : ContDiff ℝ ∞ α) (hl1 : ContDiffOn ℝ 1 lam1 I) (hl2 : ContDiffOn ℝ 1 lam2 I) :
    SatisfiesCodazziCoord ρ δ ε (fun q ↦ rotMatrix (-α (q 1)) *
        Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * rotMatrix (α (q 1))) I J ↔
      ∀ u ∈ I, ∀ v ∈ J,
        Real.sin (2 * α v) * ρ u * (deriv lam1 u + deriv lam2 u) = 0 ∧
          -deriv lam1 u * Real.sin (α v) ^ 2 + deriv lam2 u * Real.cos (α v) ^ 2 +
            (1 / ρ u) * (lam1 u - lam2 u) * (ρ u * deriv α v - deriv ρ u) = 0 := by
  let a : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    rotMatrix (-α (q 1)) * Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * rotMatrix (α (q 1))
  have hpt : ∀ p ∈ rectDomain I J,
      (ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 0 1) p -
            PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 0 0) p) +
          deriv ρ (p 0) * (δ * ε * a p 1 0 + a p 0 1) = 0 ∧
        ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 1 1) p -
            PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 1 0) p) -
          deriv ρ (p 0) * (a p 0 0 - a p 1 1) = 0) ↔
      (Real.sin (2 * α (p 1)) * ρ (p 0) * (deriv lam1 (p 0) + deriv lam2 (p 0)) = 0 ∧
        -deriv lam1 (p 0) * Real.sin (α (p 1)) ^ 2 + deriv lam2 (p 0) * Real.cos (α (p 1)) ^ 2 +
          (1 / ρ (p 0)) * (lam1 (p 0) - lam2 (p 0)) *
            (ρ (p 0) * deriv α (p 1) - deriv ρ (p 0)) = 0) := fun p hp ↦ by
    obtain ⟨hd01, hd00, hd11, hd10⟩ := coordPartialScalar_rotConj hI hα hl1 hl2 hp
    dsimp only [a] at hd01 hd00 hd11 hd10 ⊢
    rw [hd01, hd00, hd11, hd10, hσ, one_mul, rotMatrix_conj_diag]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sin_two_mul, Real.cos_two_mul']
    exact codazzi_spacelike_alg (r := ρ (p 0)) (r' := deriv ρ (p 0))
      (l₁ := lam1 (p 0)) (l₂ := lam2 (p 0)) (l₁' := deriv lam1 (p 0))
      (l₂' := deriv lam2 (p 0)) (α' := deriv α (p 1))
      (hρpos (p 0) hp.1).ne' (Real.cos_sq_add_sin_sq (α (p 1)))
  rw [satisfiesCodazziCoord_iff]
  exact ⟨fun h u hu v hv ↦ (hpt (uvVec u v) (by simp [hu, hv])).mp
      (h (uvVec u v) (by simp [hu, hv])),
    fun h p hp ↦ (hpt p hp).mpr (h (p 0) hp.1 (p 1) hp.2)⟩

/-- Lemma 2.3(2): in the timelike case (`δ * ε = -1`), the coordinate Codazzi equations
`\eqref{wor}` for `G_{-α} diag(λ₁, λ₂) G_α` are equivalent to `\eqref{cod12}`. -/
theorem satisfiesCodazziCoord_timelike_iff {α lam1 lam2 : ℝ → ℝ}
    (hI : IsOpen I) (hρpos : ∀ u ∈ I, 0 < ρ u) (hσ : δ * ε = -1)
    (hα : ContDiff ℝ ∞ α) (hl1 : ContDiffOn ℝ 1 lam1 I) (hl2 : ContDiffOn ℝ 1 lam2 I) :
    SatisfiesCodazziCoord ρ δ ε (fun q ↦ hypRotMatrix (-α (q 1)) *
        Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * hypRotMatrix (α (q 1))) I J ↔
      ∀ u ∈ I, ∀ v ∈ J,
        Real.sinh (2 * α v) * ρ u * (deriv lam1 u + deriv lam2 u) = 0 ∧
          Real.sinh (α v) ^ 2 * deriv lam1 u + Real.cosh (α v) ^ 2 * deriv lam2 u +
            (1 / ρ u) * (lam1 u - lam2 u) * (ρ u * deriv α v - deriv ρ u) = 0 := by
  let a : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    hypRotMatrix (-α (q 1)) * Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * hypRotMatrix (α (q 1))
  have hpt : ∀ p ∈ rectDomain I J,
      (ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 0 1) p -
            PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 0 0) p) +
          deriv ρ (p 0) * (δ * ε * a p 1 0 + a p 0 1) = 0 ∧
        ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 1 1) p -
            PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 1 0) p) -
          deriv ρ (p 0) * (a p 0 0 - a p 1 1) = 0) ↔
      (Real.sinh (2 * α (p 1)) * ρ (p 0) * (deriv lam1 (p 0) + deriv lam2 (p 0)) = 0 ∧
        Real.sinh (α (p 1)) ^ 2 * deriv lam1 (p 0) + Real.cosh (α (p 1)) ^ 2 * deriv lam2 (p 0) +
          (1 / ρ (p 0)) * (lam1 (p 0) - lam2 (p 0)) *
            (ρ (p 0) * deriv α (p 1) - deriv ρ (p 0)) = 0) := fun p hp ↦ by
    obtain ⟨hd01, hd00, hd11, hd10⟩ := coordPartialScalar_hypRotConj hI hα hl1 hl2 hp
    dsimp only [a] at hd01 hd00 hd11 hd10 ⊢
    rw [hd01, hd00, hd11, hd10, hσ, hypRotMatrix_conj_diag]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sinh_two_mul, Real.cosh_two_mul, neg_one_mul]
    exact codazzi_timelike_alg (r := ρ (p 0)) (r' := deriv ρ (p 0))
      (l₁ := lam1 (p 0)) (l₂ := lam2 (p 0)) (l₁' := deriv lam1 (p 0))
      (l₂' := deriv lam2 (p 0)) (α' := deriv α (p 1))
      (hρpos (p 0) hp.1).ne' (Real.cosh_sq_sub_sinh_sq (α (p 1)))
  rw [satisfiesCodazziCoord_iff]
  exact ⟨fun h u hu v hv ↦ (hpt (uvVec u v) (by simp [hu, hv])).mp
      (h (uvVec u v) (by simp [hu, hv])),
    fun h p hp ↦ (hpt p hp).mpr (h (p 0) hp.1 (p 1) hp.2)⟩

private lemma satisfiesCodazziCoord_of_shapeOp_eq {a : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ q ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N q)
    (hNdiff : ContDiffOn ℝ 2 N (rectDomain I J))
    (ha : ∀ q ∈ rectDomain I J, PseudoEuclidean.shapeOp minkowski3Sign X N q = a q) :
    SatisfiesCodazziCoord ρ δ ε a I J := by
  have hcod := intrinsicRotational_satisfiesCodazziCoord h hN hNdiff
  rw [satisfiesCodazziCoord_iff] at hcod ⊢
  intro p hp
  have hev : PseudoEuclidean.shapeOp minkowski3Sign X N =ᶠ[nhds p] a := by
    filter_upwards [h.isOpen_rectDomain.mem_nhds hp] with q hq; exact ha q hq
  have hc : ∀ i j k : Fin 2, PseudoEuclidean.coordPartialScalar k
      (fun q ↦ PseudoEuclidean.shapeOp minkowski3Sign X N q i j) p =
      PseudoEuclidean.coordPartialScalar k (fun q ↦ a q i j) p := fun i j k ↦
    PseudoEuclidean.coordPartialScalar_congr_of_nhds
      (hev.mono fun q hq ↦ congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) hq)
  have hp0 := hcod p hp
  rwa [hc 0 1 0, hc 0 0 1, hc 1 1 0, hc 1 0 1, ha p hp] at hp0

/-- Lemma 2.3(1) for a spacelike surface with twist. -/
theorem HasTwistOn.codazzi_spacelike {α lam1 lam2 : ℝ → ℝ}
    (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) (hσ : δ * ε = 1) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ J) :
    Real.sin (2 * α v) * ρ u * (deriv lam1 u + deriv lam2 u) = 0 ∧
      -deriv lam1 u * Real.sin (α v) ^ 2 + deriv lam2 u * Real.cos (α v) ^ 2 +
        (1 / ρ u) * (lam1 u - lam2 u) * (ρ u * deriv α v - deriv ρ u) = 0 := by
  have hcod := satisfiesCodazziCoord_of_shapeOp_eq h.isIntrinsicRotational
    (fun _ hq ↦ h.isUnitNormalAt hq) h.contDiffOn_N fun q hq ↦ by simpa [hσ] using h.shapeOp_eq hq
  exact (satisfiesCodazziCoord_spacelike_iff h.isIntrinsicRotational.isOpenInterval_left.isOpen
    (fun _ hu ↦ h.isIntrinsicRotational.rho_pos hu) hσ h.contDiff_alpha h.contDiffOn_lam1
    h.contDiffOn_lam2).mp hcod u hu v hv

/-- Lemma 2.3(2) for a timelike surface with twist. -/
theorem HasTwistOn.codazzi_timelike {α lam1 lam2 : ℝ → ℝ}
    (h : HasTwistOn X N I J ρ δ ε α lam1 lam2) (hσ : δ * ε = -1) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ J) :
    Real.sinh (2 * α v) * ρ u * (deriv lam1 u + deriv lam2 u) = 0 ∧
      Real.sinh (α v) ^ 2 * deriv lam1 u + Real.cosh (α v) ^ 2 * deriv lam2 u +
        (1 / ρ u) * (lam1 u - lam2 u) * (ρ u * deriv α v - deriv ρ u) = 0 := by
  have hne : δ * ε ≠ 1 := by linarith
  have hcod := satisfiesCodazziCoord_of_shapeOp_eq h.isIntrinsicRotational
    (fun _ hq ↦ h.isUnitNormalAt hq) h.contDiffOn_N fun q hq ↦ by simpa [hne] using h.shapeOp_eq hq
  exact (satisfiesCodazziCoord_timelike_iff h.isIntrinsicRotational.isOpenInterval_left.isOpen
    (fun _ hu ↦ h.isIntrinsicRotational.rho_pos hu) hσ h.contDiff_alpha h.contDiffOn_lam1
    h.contDiffOn_lam2).mp hcod u hu v hv

end CodazziEquations

end Papers.arxiv_2411_19499
