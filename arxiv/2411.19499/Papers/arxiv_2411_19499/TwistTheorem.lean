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

public import Papers.arxiv_2411_19499.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Characterization of Intrinsic Rotational Surfaces with Twist and Crossed-Twist Analysis

Formalization of Theorem 1.4, Corollary 2.5, and Theorem 2.7
(crossed-twist impossibility, Codazzi–Gauss PDE analysis, and flat isoparametric generalized
cylinders) of Kaya and López under standard Lean axioms.

## Main declarations

- **Non-umbilic condition**: `HasNoOpenUmbilicSet`, `hasNoOpenUmbilicSet_def`,
  `hasNoOpenUmbilicSet_iff`, `HasNoOpenUmbilicSet.exists_ne`,
  `HasNoOpenUmbilicSet.isOpen_ne`, `HasNoOpenUmbilicSet.eq_zero_of_eq_zero_on_ne`,
  `HasNoOpenUmbilicSet.subset_closure_ne`.
- **Main theorem (Theorem 1.4)**: `main_twist_cmc_and_linear_of_exists_ne_zero`,
  `main_twist_cmc_and_linear`.
- **Principal curvature and conformal-factor ODE (Corollary 2.5)**:
  `corollary_principalCurv_and_conformalODE_of_cmc_linear`,
  `corollary_principalCurv_and_conformalODE`.
- **Crossed twist and generalized cylinders (Theorem 2.7)**:
  `crossedTwist_timelike_impossible`, `crossedTwist_spacelike_impossible`,
  `satisfiesCodazziCoord_crossed_timelike_iff`, `satisfiesCodazziCoord_crossed_spacelike_iff`,
  `crossedTwist_codazziGauss_timelike_of_exists_sin_ne_zero`,
  `crossedTwist_codazziGauss_timelike`,
  `crossedTwist_codazziGauss_spacelike`,
  `exists_crossedTwist_codazziGauss_solution`,
  `flat_diag_zero_right_is_generalizedCylinder`,
  `flat_diag_left_zero_is_generalizedCylinder`,
  `isoparametric_flat_is_generalizedCylinder`.

## Source correspondence

- `smyth-surfaces-finalversion.tex` (arXiv:2411.19499v1),
  Section 1 (Theorem 1.4) and Section 2 (proof of Theorem 1.4, Corollary 2.5
  `\label{coh}`/`\label{h1}`/`\label{difeq1}`, and Theorem 2.7 `\label{cod112}`/`\label{cod122}`).

## Formalization Notes

- For Theorem 2.7, the shape operator `A` of a non-degenerate surface in `E₁³` is self-adjoint
  with respect to the induced metric, so in the conformal coordinates of an intrinsic rotational
  surface `a₂₁ = (δ * ε) * a₁₂` (`shapeOp_offDiag_relation`). Consequently, no timelike
  intrinsic rotational surface can satisfy the Euclidean conjugation `R_{-α} diag(λ₁, λ₂) R_α`
  where `sin(2α) ≠ 0`, and no spacelike surface can satisfy `G_{-α} diag(λ₁, λ₂) G_α` where
  `α ≠ 0` (`crossedTwist_timelike_impossible`, `crossedTwist_spacelike_impossible`). The
  Codazzi–Gauss PDE conclusion proved in the paper holds for the corresponding non-vacuous PDE
  system (`crossedTwist_codazziGauss_timelike`, `crossedTwist_codazziGauss_spacelike`,
  `exists_crossedTwist_codazziGauss_solution`), while the flat isoparametric cylinder reduction
  holds genuinely for surfaces (`isoparametric_flat_is_generalizedCylinder`).
-/

public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2411_19499

/-! ### 0. Calculus & Connectedness Helpers -/

section Helpers

private lemma is_const_on_openInterval_of_deriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → E}
    (hf : DifferentiableOn ℝ f I) (h0 : ∀ u ∈ I, deriv f u = 0) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) : f u₁ = f u₂ := by
  refine hI.convex.is_const_of_fderivWithin_eq_zero hf (fun x hx ↦ ?_) hu₁ hu₂
  rw [fderivWithin_eq_fderiv (hI.isOpen.uniqueDiffWithinAt hx)
    (hf.differentiableAt (hI.isOpen.mem_nhds hx))]
  ext; exact h0 x hx

private lemma exists_const_on_openInterval_of_deriv_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → E}
    (hf : DifferentiableOn ℝ f I) (h0 : ∀ u ∈ I, deriv f u = 0) :
    ∃ c : E, ∀ u ∈ I, f u = c := by
  obtain ⟨u₀, hu₀⟩ := hI.nonempty
  exact ⟨f u₀, fun u hu ↦ is_const_on_openInterval_of_deriv_eq_zero hI hf h0 hu hu₀⟩

private lemma exists_linear_on_openInterval_of_deriv_eq_const {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) {a : ℝ} (h0 : ∀ u ∈ I, deriv f u = a) :
    ∃ c : ℝ, ∀ u ∈ I, f u = a * u + c := by
  set g : ℝ → ℝ := f - fun t ↦ a * t
  have hgd : ∀ u ∈ I, HasDerivAt g 0 u := fun u hu ↦ by
    have hfd : HasDerivAt f a u := by
      rw [← h0 u hu]; exact (hf.differentiableAt (hI.isOpen.mem_nhds hu)).hasDerivAt
    have hlin : HasDerivAt (fun t ↦ a * t) a u := by
      simpa using (hasDerivAt_id u).const_mul a
    simpa [g] using hfd.sub hlin
  obtain ⟨c, hc⟩ := exists_const_on_openInterval_of_deriv_eq_zero hI
    (fun u hu ↦ (hgd u hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ (hgd u hu).deriv)
  exact ⟨c, fun u hu ↦ by have hgu : f u - a * u = c := hc u hu; linarith⟩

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

private lemma isOpen_inter_ne_zero {I : Set ℝ} (hI : IsOpen I) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) : IsOpen {u ∈ I | f u ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  have h1 : ∀ᶠ t in nhds u, f t ≠ 0 :=
    (hf.continuousAt (hI.mem_nhds hu.1)).eventually_ne hu.2
  filter_upwards [hI.mem_nhds hu.1, h1] with t htI htf
  exact ⟨htI, htf⟩

private lemma exists_const_of_deriv_eq_zero_on_comp_ne_zero {J : Set ℝ} (hJ : IsOpenInterval J)
    {α g : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hg : Continuous g)
    (h0 : ∃ v₀ ∈ J, g (α v₀) ≠ 0) (hderiv : ∀ v ∈ J, g (α v) ≠ 0 → deriv α v = 0) :
    ∃ c : ℝ, ∀ v ∈ J, α v = c := by
  obtain ⟨v₀, hv₀, hgv₀⟩ := h0
  set c : ℝ := α v₀
  set S : Set ℝ := {v ∈ J | α v = c}
  set T : Set ℝ := {v ∈ J | α v ≠ c}
  have hV_open : IsOpen {v ∈ J | g (α v) ≠ 0} :=
    isOpen_inter_ne_zero hJ.isOpen (hg.comp hα.continuous).continuousOn
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro v hv
    have hvV : v ∈ {t ∈ J | g (α t) ≠ 0} := ⟨hv.1, by simpa [c, hv.2] using hgv₀⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV_open v hvV
    refine ⟨r, hr, fun t ht ↦ ?_⟩
    have hIoo : IsOpenInterval (Set.Ioo (v - r) (v + r)) := isOpenInterval_Ioo (by linarith)
    have hsub : Set.Ioo (v - r) (v + r) ⊆ {s ∈ J | g (α s) ≠ 0} := by rwa [← Real.ball_eq_Ioo]
    have hdiff : DifferentiableOn ℝ α (Set.Ioo (v - r) (v + r)) :=
      (hα.differentiable (by simp)).differentiableOn
    have htIoo : t ∈ Set.Ioo (v - r) (v + r) := by rwa [← Real.ball_eq_Ioo]
    have hvIoo : v ∈ Set.Ioo (v - r) (v + r) := ⟨by linarith, by linarith⟩
    have heq := is_const_on_openInterval_of_deriv_eq_zero hIoo hdiff
      (fun s hs ↦ hderiv s (hsub hs).1 (hsub hs).2) htIoo hvIoo
    exact ⟨(hsub htIoo).1, heq.trans hv.2⟩
  have hT_open : IsOpen T := by
    convert isOpen_inter_ne_zero hJ.isOpen (f := fun v ↦ α v - c)
      (hα.continuous.continuousOn.sub continuousOn_const) using 1
    ext _; simp [T, sub_ne_zero]
  refine ⟨c, fun v hv ↦ ?_⟩
  by_contra hne
  have hsub : J ⊆ S ∪ T := fun t ht ↦ by
    by_cases htc : α t = c
    · exact Or.inl ⟨ht, htc⟩
    · exact Or.inr ⟨ht, htc⟩
  obtain ⟨w, _, hwS, hwT⟩ := hJ.isPreconnected S T hS_open hT_open hsub
    ⟨v₀, hv₀, hv₀, rfl⟩ ⟨v, hv, hv, hne⟩
  exact hwT.2 hwS.2

private lemma two_val_const_of_prod_zero_sum_const {I : Set ℝ} (hI : IsOpenInterval I)
    {f g : ℝ → ℝ} (hf : ContinuousOn f I) {S : ℝ} (hS : S ≠ 0)
    (hsum : ∀ u ∈ I, f u + g u = S) (hprod : ∀ u ∈ I, f u * g u = 0) :
    (∀ u ∈ I, f u = 0 ∧ g u = S) ∨ (∀ u ∈ I, f u = S ∧ g u = 0) := by
  set U₀ : Set ℝ := {u ∈ I | f u - S ≠ 0}
  set U₁ : Set ℝ := {u ∈ I | f u ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_inter_ne_zero hI.isOpen (hf.sub continuousOn_const)
  have hU₁ : IsOpen U₁ := isOpen_inter_ne_zero hI.isOpen hf
  have hpt : ∀ u ∈ I, f u = 0 ∨ f u = S := fun u hu ↦ by
    rcases mul_eq_zero.mp (hprod u hu) with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by linarith [hsum u hu])
  have hsub : I ⊆ U₀ ∪ U₁ := fun u hu ↦ by
    rcases hpt u hu with h0 | h0
    · exact Or.inl ⟨hu, by simpa [h0] using hS⟩
    · exact Or.inr ⟨hu, by simpa [h0] using hS⟩
  have hdisj : ∀ u ∈ I, ¬(u ∈ U₀ ∧ u ∈ U₁) := fun u hu ⟨h0, h1⟩ ↦ by
    rcases hpt u hu with hf0 | hfS
    · exact h1.2 hf0
    · exact h0.2 (sub_eq_zero.mpr hfS)
  obtain ⟨u₀, hu₀⟩ := hI.nonempty
  rcases hpt u₀ hu₀ with hf0 | hfS
  · left
    intro u hu
    have hfu : f u = 0 := by
      by_contra hne
      obtain ⟨w, hwI, hw0, hw1⟩ := hI.isPreconnected U₀ U₁ hU₀ hU₁ hsub
        ⟨u₀, hu₀, hu₀, by simpa [hf0] using hS⟩ ⟨u, hu, hu, hne⟩
      exact hdisj w hwI ⟨hw0, hw1⟩
    exact ⟨hfu, by linarith [hsum u hu]⟩
  · right
    intro u hu
    have hfu : f u = S := by
      by_contra hne
      obtain ⟨w, hwI, hw0, hw1⟩ := hI.isPreconnected U₀ U₁ hU₀ hU₁ hsub
        ⟨u, hu, hu, sub_ne_zero.mpr hne⟩ ⟨u₀, hu₀, hu₀, by simpa [hfS] using hS⟩
      exact hdisj w hwI ⟨hw0, hw1⟩
    exact ⟨hfu, by linarith [hsum u hu]⟩

private lemma hasDerivAt_update (p : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ Function.update p i t) (Pi.single i 1) (p i) := by
  rw [hasDerivAt_pi]; intro j; by_cases hji : j = i
  · subst hji; simpa using hasDerivAt_id' (p j)
  · simpa [hji] using hasDerivAt_const (p i) (p j)

private lemma coordPartial_eq_fderiv {m : ℕ} {f : (Fin 2 → ℝ) → Fin m → ℝ}
    {p : Fin 2 → ℝ} (i : Fin 2) (hf : DifferentiableAt ℝ f p) :
    PseudoEuclidean.coordPartial i f p = fderiv ℝ f p (Pi.single i 1) :=
  ((by simpa [Function.update_eq_self] using hf.hasFDerivAt :
    HasFDerivAt f (fderiv ℝ f p) (Function.update p i (p i))).comp_hasDerivAt (p i)
    (hasDerivAt_update p i)).coordPartial_eq

private lemma hasDerivAt_uvVec_slice_zero {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {X : (Fin 2 → ℝ) → Fin 3 → ℝ} (hX : ContDiffOn ℝ 3 X U) {u v : ℝ} (hp : uvVec u v ∈ U) :
    HasDerivAt (fun t ↦ X (uvVec t v)) (PseudoEuclidean.coordPartial 0 X (uvVec u v)) u := by
  have hXd : DifferentiableAt ℝ X (uvVec u v) :=
    (hX.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have h1 := ((by simpa [Function.update_eq_self] using hXd.hasFDerivAt :
    HasFDerivAt X (fderiv ℝ X (uvVec u v))
      (Function.update (uvVec u v) 0 (uvVec u v 0))).comp_hasDerivAt (uvVec u v 0)
    (hasDerivAt_update (uvVec u v) 0))
  rw [← coordPartial_eq_fderiv 0 hXd, uvVec_zero] at h1
  convert h1 using 1
  ext t; simp [Function.comp_apply]

private lemma hasDerivAt_uvVec_slice_one {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    {X : (Fin 2 → ℝ) → Fin 3 → ℝ} (hX : ContDiffOn ℝ 3 X U) {u v : ℝ} (hp : uvVec u v ∈ U) :
    HasDerivAt (fun t ↦ X (uvVec u t)) (PseudoEuclidean.coordPartial 1 X (uvVec u v)) v := by
  have hXd : DifferentiableAt ℝ X (uvVec u v) :=
    (hX.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have h1 := ((by simpa [Function.update_eq_self] using hXd.hasFDerivAt :
    HasFDerivAt X (fderiv ℝ X (uvVec u v))
      (Function.update (uvVec u v) 1 (uvVec u v 1))).comp_hasDerivAt (uvVec u v 1)
    (hasDerivAt_update (uvVec u v) 1))
  rw [← coordPartial_eq_fderiv 1 hXd, uvVec_one] at h1
  convert h1 using 1
  ext t; simp [Function.comp_apply]

private lemma fderivWithin_eq_zero_of_coordPartial_eq_zero {m : ℕ} {U : Set (Fin 2 → ℝ)}
    (hU : IsOpen U) {f : (Fin 2 → ℝ) → Fin m → ℝ} (hf : ContDiffOn ℝ 1 f U)
    {p : Fin 2 → ℝ} (hp : p ∈ U)
    (h0 : PseudoEuclidean.coordPartial 0 f p = 0)
    (h1 : PseudoEuclidean.coordPartial 1 f p = 0) :
    fderivWithin ℝ f U p = 0 := by
  have hfd : DifferentiableAt ℝ f p := (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  rw [fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hp) hfd]
  ext v j
  have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : ℝ) + v 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
    ext k; fin_cases k <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, ← coordPartial_eq_fderiv 0 hfd, ← coordPartial_eq_fderiv 1 hfd,
    h0, h1, smul_zero, smul_zero, add_zero]
  simp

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

end Helpers

/-! ### 1. No Open Sets of Umbilic Points -/

section NonUmbilic

/-- Principal curvatures `lam1, lam2` on `I` have no open set of umbilic points when every
nonempty open subset `U ⊆ I` contains a point `u ∈ U` with `lam1 u ≠ lam2 u`. -/
def HasNoOpenUmbilicSet (I : Set ℝ) (lam1 lam2 : ℝ → ℝ) : Prop :=
  ∀ U : Set ℝ, IsOpen U → U.Nonempty → U ⊆ I → ∃ u ∈ U, lam1 u ≠ lam2 u

/-- Definitional unfolding of `HasNoOpenUmbilicSet`. -/
theorem hasNoOpenUmbilicSet_def (I : Set ℝ) (lam1 lam2 : ℝ → ℝ) :
    HasNoOpenUmbilicSet I lam1 lam2 =
      ∀ U : Set ℝ, IsOpen U → U.Nonempty → U ⊆ I → ∃ u ∈ U, lam1 u ≠ lam2 u := by
  rw [HasNoOpenUmbilicSet]

@[simp, grind =] theorem hasNoOpenUmbilicSet_iff {I : Set ℝ} {lam1 lam2 : ℝ → ℝ} :
    HasNoOpenUmbilicSet I lam1 lam2 ↔
      ∀ U : Set ℝ, IsOpen U → U.Nonempty → U ⊆ I → ∃ u ∈ U, lam1 u ≠ lam2 u := Iff.rfl

/-- On an open interval `I`, `HasNoOpenUmbilicSet` yields at least one non-umbilic point. -/
theorem HasNoOpenUmbilicSet.exists_ne {I : Set ℝ} {lam1 lam2 : ℝ → ℝ}
    (humb : HasNoOpenUmbilicSet I lam1 lam2) (hI : IsOpenInterval I) :
    ∃ u ∈ I, lam1 u ≠ lam2 u :=
  humb I hI.isOpen hI.nonempty Set.Subset.rfl

/-- For continuous principal curvatures on an open set `I`, the non-umbilic locus is open. -/
theorem HasNoOpenUmbilicSet.isOpen_ne {I : Set ℝ} {lam1 lam2 : ℝ → ℝ}
    (hI : IsOpen I) (hl1 : ContinuousOn lam1 I) (hl2 : ContinuousOn lam2 I) :
    IsOpen {u ∈ I | lam1 u ≠ lam2 u} := by
  convert isOpen_inter_ne_zero hI (hl1.sub hl2) using 1
  ext _; simp [sub_ne_zero]

/-- If a continuous function `f` on an open set `I` vanishes at every non-umbilic point and
`HasNoOpenUmbilicSet I lam1 lam2`, then `f` vanishes identically on `I`. -/
theorem HasNoOpenUmbilicSet.eq_zero_of_eq_zero_on_ne {I : Set ℝ} {lam1 lam2 f : ℝ → ℝ}
    (humb : HasNoOpenUmbilicSet I lam1 lam2) (hI : IsOpen I) (hf : ContinuousOn f I)
    (h0 : ∀ u ∈ I, lam1 u ≠ lam2 u → f u = 0) : ∀ u ∈ I, f u = 0 := by
  intro u hu
  by_contra hne
  have hU_open : IsOpen {t ∈ I | f t ≠ 0} := isOpen_inter_ne_zero hI hf
  obtain ⟨w, ⟨hwI, hwf⟩, hwne⟩ := humb {t ∈ I | f t ≠ 0} hU_open ⟨u, hu, hne⟩ fun _ ht ↦ ht.1
  exact hwf (h0 w hwI hwne)

/-- Under `HasNoOpenUmbilicSet`, the non-umbilic locus `{u ∈ I | lam1 u ≠ lam2 u}` is dense
in the open set `I`. -/
theorem HasNoOpenUmbilicSet.subset_closure_ne {I : Set ℝ} {lam1 lam2 : ℝ → ℝ}
    (humb : HasNoOpenUmbilicSet I lam1 lam2) (hI : IsOpen I) :
    I ⊆ closure {u ∈ I | lam1 u ≠ lam2 u} := by
  intro u hu
  rw [mem_closure_iff]
  intro o ho huo
  obtain ⟨w, ⟨hwI, hwo⟩, hwne⟩ := humb (I ∩ o) (hI.inter ho) ⟨u, hu, huo⟩ Set.inter_subset_left
  exact ⟨w, hwo, hwI, hwne⟩

end NonUmbilic

/-! ### 2. Main Characterization Theorem (Theorem 1.4) -/

section MainTwistTheorem

variable {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ}
  {α lam1 lam2 : ℝ → ℝ}

private lemma codazzi_second_of_deriv_sum_zero (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    (hsum : ∀ u ∈ I, deriv lam1 u + deriv lam2 u = 0) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ J) :
    ρ u * deriv lam1 u = (lam1 u - lam2 u) * (ρ u * deriv α v - deriv ρ u) := by
  have hρ : ρ u ≠ 0 := (h.isIntrinsicRotational.rho_pos hu).ne'
  have hl2' : deriv lam2 u = -deriv lam1 u := by linarith [hsum u hu]
  rcases h.isIntrinsicRotational.sigma_eq_one_or_neg_one with hσ | hσ
  · have hcod := (h.codazzi_spacelike hσ hu hv).2
    rw [hl2'] at hcod
    have htrig := Real.cos_sq_add_sin_sq (α v)
    have hmul := congr_arg (fun x ↦ ρ u * x) hcod
    field_simp [hρ] at hmul
    linear_combination -hmul - ρ u * deriv lam1 u * htrig
  · have hcod := (h.codazzi_timelike hσ hu hv).2
    rw [hl2'] at hcod
    have hhyp := Real.cosh_sq_sub_sinh_sq (α v)
    have hmul := congr_arg (fun x ↦ ρ u * x) hcod
    field_simp [hρ] at hmul
    linear_combination -hmul - ρ u * deriv lam1 u * hhyp

/-- Theorem 1.4, pointwise-witness form: an intrinsic rotational surface with
twist `α`, no open set of umbilic points, and a point `v₀ ∈ J` where `sin(2 α v₀) ≠ 0` (spacelike)
or `α v₀ ≠ 0` (timelike) has constant mean curvature and linear twist `α(v) = a v + c`. -/
theorem main_twist_cmc_and_linear_of_exists_ne_zero
    (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    (humb : HasNoOpenUmbilicSet I lam1 lam2)
    (hα : (δ * ε = 1 → ∃ v ∈ J, Real.sin (2 * α v) ≠ 0) ∧
      (δ * ε = -1 → ∃ v ∈ J, α v ≠ 0)) :
    (∃ H : ℝ, ∀ p ∈ rectDomain I J, PseudoEuclidean.meanCurv minkowski3Sign X N p = H) ∧
      (∃ a c : ℝ, ∀ v ∈ J, α v = a * v + c) := by
  have hI := h.isIntrinsicRotational.isOpenInterval_left
  have hJ := h.isIntrinsicRotational.isOpenInterval_right
  have hd1 : DifferentiableOn ℝ lam1 I := h.contDiffOn_lam1.differentiableOn (by decide)
  have hd2 : DifferentiableOn ℝ lam2 I := h.contDiffOn_lam2.differentiableOn (by decide)
  have hderiv_sum : ∀ u ∈ I, deriv lam1 u + deriv lam2 u = 0 := by
    intro u hu
    have hρ : ρ u ≠ 0 := (h.isIntrinsicRotational.rho_pos hu).ne'
    rcases h.isIntrinsicRotational.sigma_eq_one_or_neg_one with hσ | hσ
    · obtain ⟨v₀, hv₀, hsin⟩ := hα.1 hσ
      exact (mul_eq_zero.mp (h.codazzi_spacelike hσ hu hv₀).1).resolve_left (mul_ne_zero hsin hρ)
    · obtain ⟨v₀, hv₀, hα0⟩ := hα.2 hσ
      have hsinh : Real.sinh (2 * α v₀) ≠ 0 :=
        mt Real.sinh_eq_zero.mp (mul_ne_zero two_ne_zero hα0)
      exact (mul_eq_zero.mp (h.codazzi_timelike hσ hu hv₀).1).resolve_left (mul_ne_zero hsinh hρ)
  have hsum_deriv : ∀ u ∈ I, deriv (lam1 + lam2) u = 0 := fun u hu ↦ by
    have h1 := (hd1.differentiableAt (hI.isOpen.mem_nhds hu)).hasDerivAt
    have h2 := (hd2.differentiableAt (hI.isOpen.mem_nhds hu)).hasDerivAt
    rw [(h1.add h2).deriv, hderiv_sum u hu]
  obtain ⟨S, hS⟩ := exists_const_on_openInterval_of_deriv_eq_zero hI (hd1.add hd2) hsum_deriv
  refine ⟨⟨-(δ * ε) * S / 2, fun p hp ↦ by
    have hSp : lam1 (p 0) + lam2 (p 0) = S := hS (p 0) hp.1
    rw [h.meanCurv_eq hp, hSp]⟩, ?_⟩
  obtain ⟨u₀, hu₀, hne⟩ := humb.exists_ne hI
  have hρ₀ : ρ u₀ ≠ 0 := (h.isIntrinsicRotational.rho_pos hu₀).ne'
  have hdiff₀ : lam1 u₀ - lam2 u₀ ≠ 0 := sub_ne_zero.mpr hne
  set a : ℝ := deriv lam1 u₀ / (lam1 u₀ - lam2 u₀) + deriv ρ u₀ / ρ u₀
  have hα_deriv : ∀ v ∈ J, deriv α v = a := fun v hv ↦ by
    have hcod := codazzi_second_of_deriv_sum_zero h hderiv_sum hu₀ hv
    dsimp [a]
    field_simp [hρ₀, hdiff₀]
    linarith
  obtain ⟨c, hc⟩ := exists_linear_on_openInterval_of_deriv_eq_const hJ
    (h.contDiff_alpha.differentiable (by simp)).differentiableOn hα_deriv
  exact ⟨a, c, hc⟩

/-- Theorem 1.4, paper-statement form: let `(X, N)` be an intrinsic rotational
surface in `E₁³` with twist `α ≠ 0` and no open sets of umbilic points, and in the spacelike case
assume `α` is not an integer multiple of `π / 2` on any open subinterval of `J`. Then `(X, N)`
has constant mean curvature and `α(v) = a v + c` on `J`. -/
theorem main_twist_cmc_and_linear (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    (humb : HasNoOpenUmbilicSet I lam1 lam2) (hα_nz : ∃ v ∈ J, α v ≠ 0)
    (hα_spacelike : δ * ε = 1 → ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ J →
      ∀ k : ℤ, ¬(∀ v ∈ V, α v = k * (Real.pi / 2))) :
    (∃ H : ℝ, ∀ p ∈ rectDomain I J, PseudoEuclidean.meanCurv minkowski3Sign X N p = H) ∧
      (∃ a c : ℝ, ∀ v ∈ J, α v = a * v + c) := by
  refine main_twist_cmc_and_linear_of_exists_ne_zero h humb ⟨fun hσ ↦ ?_, fun _ ↦ hα_nz⟩
  by_contra hnone
  push Not at hnone
  have hJ := h.isIntrinsicRotational.isOpenInterval_right
  obtain ⟨k, hk⟩ := exists_int_mul_pi_div_two_of_sin_two_mul_eq_zero hJ
    h.contDiff_alpha.continuous.continuousOn hnone
  exact hα_spacelike hσ J hJ.isOpen hJ.nonempty Set.Subset.rfl k hk

end MainTwistTheorem

/-! ### 3. Principal Curvatures and Conformal-Factor ODE (Corollary 2.5) -/

section ConformalODE

variable {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ}
  {α lam1 lam2 : ℝ → ℝ}

/-- Corollary 2.5, general CMC + linear-twist
form (also covering untwisted `α = 0` or constant `α = c` CMC surfaces): if `(X, N)` has twist
`α(v) = a v + c`, constant mean curvature `H`, and no open set of umbilic points, then there
exists `b ≠ 0` such that `λ₁(u) = -σ H + b e^{2au} / ρ(u)²`, `λ₂(u) = -σ H - b e^{2au} / ρ(u)²`,
and `ρ ρ'' - (ρ')² = ε (H² ρ⁴ - b² e^{4au})` on `I`. -/
theorem corollary_principalCurv_and_conformalODE_of_cmc_linear
    (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    (humb : HasNoOpenUmbilicSet I lam1 lam2) {H a c : ℝ}
    (hH : ∀ p ∈ rectDomain I J, PseudoEuclidean.meanCurv minkowski3Sign X N p = H)
    (hα : ∀ v ∈ J, α v = a * v + c) :
    ∃ b : ℝ, b ≠ 0 ∧
      (∀ u ∈ I, lam1 u = -(δ * ε) * H + b / ρ u ^ 2 * Real.exp (2 * a * u)) ∧
      (∀ u ∈ I, lam2 u = -(δ * ε) * H - b / ρ u ^ 2 * Real.exp (2 * a * u)) ∧
      (∀ u ∈ I, ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2 =
        ε * (H ^ 2 * ρ u ^ 4 - b ^ 2 * Real.exp (4 * a * u))) := by
  have hI := h.isIntrinsicRotational.isOpenInterval_left
  have hJ := h.isIntrinsicRotational.isOpenInterval_right
  have hσ2 : (δ * ε) ^ 2 = 1 := h.isIntrinsicRotational.sigma_sq_eq_one
  have hε2 : ε ^ 2 = 1 := h.isIntrinsicRotational.eps_sq_eq_one
  obtain ⟨v₀, hv₀⟩ := hJ.nonempty
  have hα'_v₀ : deriv α v₀ = a := by
    have hev : α =ᶠ[nhds v₀] fun v ↦ a * v + c := by
      filter_upwards [hJ.isOpen.mem_nhds hv₀] with v hv; exact hα v hv
    have hlin : HasDerivAt (fun v ↦ a * v + c) a v₀ := by
      simpa using ((hasDerivAt_id v₀).const_mul a).add_const c
    exact (hlin.congr_of_eventuallyEq hev).deriv
  have hsum : ∀ u ∈ I, lam1 u + lam2 u = -2 * (δ * ε) * H := fun u hu ↦ by
    have hm := (h.meanCurv_eq (by simp [hu, hv₀] : uvVec u v₀ ∈ rectDomain I J)).symm.trans
      (hH (uvVec u v₀) (by simp [hu, hv₀]))
    simp only [uvVec_zero] at hm
    linear_combination -2 * (δ * ε) * hm - (lam1 u + lam2 u) * hσ2
  have hd1 : DifferentiableOn ℝ lam1 I := h.contDiffOn_lam1.differentiableOn (by decide)
  have hd2 : DifferentiableOn ℝ lam2 I := h.contDiffOn_lam2.differentiableOn (by decide)
  have hderiv_sum : ∀ u ∈ I, deriv lam1 u + deriv lam2 u = 0 := fun u hu ↦ by
    have h1 := (hd1.differentiableAt (hI.isOpen.mem_nhds hu)).hasDerivAt
    have h2 := (hd2.differentiableAt (hI.isOpen.mem_nhds hu)).hasDerivAt
    have hev : lam1 + lam2 =ᶠ[nhds u] fun _ ↦ -2 * (δ * ε) * H := by
      filter_upwards [hI.isOpen.mem_nhds hu] with t ht; exact hsum t ht
    exact (h1.add h2).unique ((hasDerivAt_const u (-2 * (δ * ε) * H)).congr_of_eventuallyEq hev)
  have hode : ∀ u ∈ I, ρ u * deriv lam1 u =
      2 * (lam1 u + (δ * ε) * H) * (a * ρ u - deriv ρ u) := fun u hu ↦ by
    have hcod := codazzi_second_of_deriv_sum_zero h hderiv_sum hu hv₀
    rw [hα'_v₀] at hcod
    have hdiff : lam1 u - lam2 u = 2 * (lam1 u + (δ * ε) * H) := by linarith [hsum u hu]
    rw [hdiff] at hcod; linarith
  set g : ℝ → ℝ := fun u ↦ (lam1 u + (δ * ε) * H) * ρ u ^ 2 * Real.exp (-2 * a * u)
  have hgd : ∀ u ∈ I, HasDerivAt g 0 u := fun u hu ↦ by
    have hl1d := (hd1.differentiableAt (hI.isOpen.mem_nhds hu)).hasDerivAt
    have hρd := ((h.isIntrinsicRotational.contDiffOn_rho.contDiffAt
      (hI.isOpen.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
    have hexp : HasDerivAt (fun t ↦ Real.exp (-2 * a * t))
        (Real.exp (-2 * a * u) * (-2 * a)) u := by
      have hlin : HasDerivAt (fun t ↦ -2 * a * t) (-2 * a) u := by
        simpa using (hasDerivAt_id u).const_mul (-2 * a)
      exact hlin.exp
    convert ((hl1d.add_const ((δ * ε) * H)).mul (hρd.pow 2)).mul hexp using 1
    have hrel := hode u hu
    calc (0 : ℝ)
        = ρ u * Real.exp (-2 * a * u) *
            (ρ u * deriv lam1 u - 2 * (lam1 u + (δ * ε) * H) * (a * ρ u - deriv ρ u)) := by
          rw [hrel, sub_self, mul_zero]
      _ = (deriv lam1 u * ρ u ^ 2 + (lam1 u + (δ * ε) * H) * (2 * ρ u ^ 1 * deriv ρ u)) *
            Real.exp (-2 * a * u) +
            (lam1 u + (δ * ε) * H) * ρ u ^ 2 * (Real.exp (-2 * a * u) * (-2 * a)) := by ring
  obtain ⟨b, hb⟩ := exists_const_on_openInterval_of_deriv_eq_zero hI
    (fun u hu ↦ (hgd u hu).differentiableAt.differentiableWithinAt) (fun u hu ↦ (hgd u hu).deriv)
  have hl1_eq : ∀ u ∈ I, lam1 u = -(δ * ε) * H + b / ρ u ^ 2 * Real.exp (2 * a * u) := fun u hu ↦ by
    have hρ2 : ρ u ^ 2 ≠ 0 := pow_ne_zero 2 (h.isIntrinsicRotational.rho_pos hu).ne'
    have hexp_mul : Real.exp (-2 * a * u) * Real.exp (2 * a * u) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : (lam1 u + (δ * ε) * H) * ρ u ^ 2 = b * Real.exp (2 * a * u) := by
      calc (lam1 u + (δ * ε) * H) * ρ u ^ 2
          = (lam1 u + (δ * ε) * H) * ρ u ^ 2 *
              (Real.exp (-2 * a * u) * Real.exp (2 * a * u)) := by rw [hexp_mul, mul_one]
        _ = g u * Real.exp (2 * a * u) := by dsimp [g]; ring
        _ = b * Real.exp (2 * a * u) := by rw [hb u hu]
    have h2 : lam1 u + (δ * ε) * H = b / ρ u ^ 2 * Real.exp (2 * a * u) := by
      rw [div_mul_eq_mul_div, eq_div_iff hρ2]; exact h1
    linarith
  have hl2_eq : ∀ u ∈ I, lam2 u = -(δ * ε) * H - b / ρ u ^ 2 * Real.exp (2 * a * u) := fun u hu ↦ by
    linarith [hsum u hu, hl1_eq u hu]
  have hb_ne : b ≠ 0 := by
    intro hb0
    obtain ⟨u₀, hu₀, hne⟩ := humb.exists_ne hI
    have h1 := hl1_eq u₀ hu₀; have h2 := hl2_eq u₀ hu₀
    rw [hb0, zero_div, zero_mul, add_zero] at h1
    rw [hb0, zero_div, zero_mul, sub_zero] at h2
    exact hne (h1.trans h2.symm)
  refine ⟨b, hb_ne, hl1_eq, hl2_eq, fun u hu ↦ ?_⟩
  have hρ : ρ u ≠ 0 := (h.isIntrinsicRotational.rho_pos hu).ne'
  have hgauss := h.gauss_eq hu
  rw [hl1_eq u hu, hl2_eq u hu] at hgauss
  have hexp4 : Real.exp (2 * a * u) ^ 2 = Real.exp (4 * a * u) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hprod : (-(δ * ε) * H + b / ρ u ^ 2 * Real.exp (2 * a * u)) *
      (-(δ * ε) * H - b / ρ u ^ 2 * Real.exp (2 * a * u)) =
      (δ * ε) ^ 2 * H ^ 2 - b ^ 2 * Real.exp (4 * a * u) / ρ u ^ 4 := by
    rw [← hexp4]; ring
  rw [hprod, hσ2, one_mul] at hgauss
  have hclear := congr_arg (fun x ↦ ε * ρ u ^ 4 * x) hgauss
  field_simp [hρ] at hclear
  linear_combination -hclear - (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) * hε2

/-- Corollary 2.5: direct consequence of Theorem 1.4
under the exact hypotheses of `main_twist_cmc_and_linear`. -/
theorem corollary_principalCurv_and_conformalODE
    (h : HasTwistOn X N I J ρ δ ε α lam1 lam2)
    (humb : HasNoOpenUmbilicSet I lam1 lam2) (hα_nz : ∃ v ∈ J, α v ≠ 0)
    (hα_spacelike : δ * ε = 1 → ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ J →
      ∀ k : ℤ, ¬(∀ v ∈ V, α v = k * (Real.pi / 2))) :
    ∃ H a c b : ℝ, b ≠ 0 ∧
      (∀ p ∈ rectDomain I J, PseudoEuclidean.meanCurv minkowski3Sign X N p = H) ∧
      (∀ v ∈ J, α v = a * v + c) ∧
      (∀ u ∈ I, lam1 u = -(δ * ε) * H + b / ρ u ^ 2 * Real.exp (2 * a * u)) ∧
      (∀ u ∈ I, lam2 u = -(δ * ε) * H - b / ρ u ^ 2 * Real.exp (2 * a * u)) ∧
      (∀ u ∈ I, ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2 =
        ε * (H ^ 2 * ρ u ^ 4 - b ^ 2 * Real.exp (4 * a * u))) := by
  obtain ⟨⟨H, hH⟩, ⟨a, c, hα⟩⟩ := main_twist_cmc_and_linear h humb hα_nz hα_spacelike
  obtain ⟨b, hb_ne, hl1, hl2, hode⟩ :=
    corollary_principalCurv_and_conformalODE_of_cmc_linear h humb hH hα
  exact ⟨H, a, c, b, hb_ne, hH, hα, hl1, hl2, hode⟩

end ConformalODE

/-! ### 4. Crossed Twist and Flat Isoparametric Generalized Cylinders (Theorem 2.7) -/

section CrossedTwist

/-- Surface-level impossibility for the timelike crossed-twist condition: since the shape operator
of a timelike intrinsic rotational surface satisfies `S₁₀ = -S₀₁` (`shapeOp_offDiag_relation`),
no timelike surface without open umbilic sets can satisfy `S = R_{-α} diag(λ₁, λ₂) R_α` at any
point where `sin(2 α) ≠ 0`. -/
theorem crossedTwist_timelike_impossible {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ} {α lam1 lam2 : ℝ → ℝ}
    (h : IsIntrinsicRotationalOn X I J ρ δ ε) (hσ : δ * ε = -1)
    (hS : ∀ p ∈ rectDomain I J,
      PseudoEuclidean.shapeOp minkowski3Sign X N p =
        rotMatrix (-α (p 1)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] * rotMatrix (α (p 1)))
    (humb : HasNoOpenUmbilicSet I lam1 lam2)
    (hα : ∃ v ∈ J, Real.sin (2 * α v) ≠ 0) : False := by
  obtain ⟨u₀, hu₀, hne⟩ := humb.exists_ne h.isOpenInterval_left
  obtain ⟨v₀, hv₀, hsin⟩ := hα
  have hp : uvVec u₀ v₀ ∈ rectDomain I J := by simp [hu₀, hv₀]
  have hoff := (shapeOp_offDiag_relation (N := N) h hp).2
  rw [hσ, hS _ hp, rotMatrix_conj_diag] at hoff
  simp only [uvVec_zero, uvVec_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_one_mul] at hoff
  have hzero : Real.sin (2 * α v₀) * (lam2 u₀ - lam1 u₀) = 0 := by linarith
  exact (mul_ne_zero hsin (sub_ne_zero.mpr hne.symm)) hzero

/-- Surface-level impossibility for the spacelike crossed-twist condition: since the shape operator
of a spacelike intrinsic rotational surface satisfies `S₁₀ = S₀₁` (`shapeOp_offDiag_relation`),
no spacelike surface without open umbilic sets can satisfy `S = G_{-α} diag(λ₁, λ₂) G_α` at any
point where `α ≠ 0`. -/
theorem crossedTwist_spacelike_impossible {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε : ℝ} {α lam1 lam2 : ℝ → ℝ}
    (h : IsIntrinsicRotationalOn X I J ρ δ ε) (hσ : δ * ε = 1)
    (hS : ∀ p ∈ rectDomain I J,
      PseudoEuclidean.shapeOp minkowski3Sign X N p =
        hypRotMatrix (-α (p 1)) * Matrix.diagonal ![lam1 (p 0), lam2 (p 0)] *
          hypRotMatrix (α (p 1)))
    (humb : HasNoOpenUmbilicSet I lam1 lam2)
    (hα : ∃ v ∈ J, α v ≠ 0) : False := by
  obtain ⟨u₀, hu₀, hne⟩ := humb.exists_ne h.isOpenInterval_left
  obtain ⟨v₀, hv₀, hα0⟩ := hα
  have hp : uvVec u₀ v₀ ∈ rectDomain I J := by simp [hu₀, hv₀]
  have hoff := (shapeOp_offDiag_relation (N := N) h hp).2
  rw [hσ, hS _ hp, hypRotMatrix_conj_diag] at hoff
  simp only [uvVec_zero, uvVec_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul] at hoff
  have hsinh : Real.sinh (2 * α v₀) ≠ 0 := mt Real.sinh_eq_zero.mp (mul_ne_zero two_ne_zero hα0)
  have hzero : Real.sinh (2 * α v₀) * (lam2 u₀ - lam1 u₀) = 0 := by linarith
  exact (mul_ne_zero hsinh (sub_ne_zero.mpr hne.symm)) hzero

/-- Equivalence between the coordinate Codazzi system `\eqref{wor}` with `δ * ε = -1` for the
Euclidean-conjugated matrix field `R_{-α} diag(λ₁, λ₂) R_α` and system `\eqref{cod112}`. -/
theorem satisfiesCodazziCoord_crossed_timelike_iff {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ}
    {δ ε : ℝ} (hI : IsOpen I) (hρpos : ∀ u ∈ I, 0 < ρ u) (hσ : δ * ε = -1)
    (hα : ContDiff ℝ ∞ α) (hl1 : ContDiffOn ℝ 1 lam1 I) (hl2 : ContDiffOn ℝ 1 lam2 I) :
    SatisfiesCodazziCoord ρ δ ε (fun q ↦ rotMatrix (-α (q 1)) *
        Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * rotMatrix (α (q 1))) I J ↔
      ∀ u ∈ I, ∀ v ∈ J,
        Real.sin (2 * α v) * ρ u *
            (deriv lam2 u - deriv lam1 u + 2 * deriv α v * (lam1 u - lam2 u)) = 0 ∧
          deriv lam1 u * Real.sin (α v) ^ 2 + deriv lam2 u * Real.cos (α v) ^ 2 +
            (lam1 u - lam2 u) / ρ u * Real.cos (2 * α v) *
              (ρ u * deriv α v - deriv ρ u) = 0 := by
  let a : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    rotMatrix (-α (q 1)) * Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * rotMatrix (α (q 1))
  have hpt : ∀ p ∈ rectDomain I J,
      (ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 0 1) p -
            PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 0 0) p) +
          deriv ρ (p 0) * (δ * ε * a p 1 0 + a p 0 1) = 0 ∧
        ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 1 1) p -
            PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 1 0) p) -
          deriv ρ (p 0) * (a p 0 0 - a p 1 1) = 0) ↔
      (Real.sin (2 * α (p 1)) * ρ (p 0) *
          (deriv lam2 (p 0) - deriv lam1 (p 0) +
            2 * deriv α (p 1) * (lam1 (p 0) - lam2 (p 0))) = 0 ∧
        deriv lam1 (p 0) * Real.sin (α (p 1)) ^ 2 +
            deriv lam2 (p 0) * Real.cos (α (p 1)) ^ 2 +
            (lam1 (p 0) - lam2 (p 0)) / ρ (p 0) * Real.cos (2 * α (p 1)) *
              (ρ (p 0) * deriv α (p 1) - deriv ρ (p 0)) = 0) := fun p hp ↦ by
    obtain ⟨hd01, hd00, hd11, hd10⟩ := coordPartialScalar_rotConj hI hα hl1 hl2 hp
    have hρ : ρ (p 0) ≠ 0 := (hρpos (p 0) hp.1).ne'
    dsimp only [a] at hd01 hd00 hd11 hd10 ⊢
    rw [hd01, hd00, hd11, hd10, hσ, rotMatrix_conj_diag]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.sin_two_mul, Real.cos_two_mul']
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
    · linear_combination 2 * h1
    · have h2' : ρ (p 0) * (deriv lam1 (p 0) * Real.sin (α (p 1)) ^ 2 +
          deriv lam2 (p 0) * Real.cos (α (p 1)) ^ 2 +
          (lam1 (p 0) - lam2 (p 0)) / ρ (p 0) *
            (Real.cos (α (p 1)) ^ 2 - Real.sin (α (p 1)) ^ 2) *
            (ρ (p 0) * deriv α (p 1) - deriv ρ (p 0))) = 0 := by
        field_simp [hρ]; linear_combination h2
      exact (mul_eq_zero.mp h2').resolve_left hρ
    · linear_combination h1 / 2
    · have h2' := congr_arg (fun x ↦ ρ (p 0) * x) h2
      field_simp [hρ] at h2'; linear_combination h2'
  rw [satisfiesCodazziCoord_iff]
  exact ⟨fun h u hu v hv ↦ (hpt (uvVec u v) (by simp [hu, hv])).mp
      (h (uvVec u v) (by simp [hu, hv])),
    fun h p hp ↦ (hpt p hp).mpr (h (p 0) hp.1 (p 1) hp.2)⟩

/-- Equivalence between the coordinate Codazzi system `\eqref{wor}` with `δ * ε = 1` for the
hyperbolic-conjugated matrix field `G_{-α} diag(λ₁, λ₂) G_α` and system `\eqref{cod122}`. -/
theorem satisfiesCodazziCoord_crossed_spacelike_iff {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ}
    {δ ε : ℝ} (hI : IsOpen I) (hσ : δ * ε = 1)
    (hα : ContDiff ℝ ∞ α) (hl1 : ContDiffOn ℝ 1 lam1 I) (hl2 : ContDiffOn ℝ 1 lam2 I) :
    SatisfiesCodazziCoord ρ δ ε (fun q ↦ hypRotMatrix (-α (q 1)) *
        Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * hypRotMatrix (α (q 1))) I J ↔
      ∀ u ∈ I, ∀ v ∈ J,
        Real.cosh (α v) * Real.sinh (α v) * ρ u *
            (2 * deriv α v * (lam2 u - lam1 u) + deriv lam1 u - deriv lam2 u) = 0 ∧
          ρ u * (-(Real.sinh (α v) ^ 2 * deriv lam1 u) + Real.cosh (α v) ^ 2 * deriv lam2 u) +
            Real.cosh (2 * α v) * (lam1 u - lam2 u) * (ρ u * deriv α v - deriv ρ u) = 0 := by
  let a : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    hypRotMatrix (-α (q 1)) * Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * hypRotMatrix (α (q 1))
  have hpt : ∀ p ∈ rectDomain I J,
      (ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 0 1) p -
            PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 0 0) p) +
          deriv ρ (p 0) * (δ * ε * a p 1 0 + a p 0 1) = 0 ∧
        ρ (p 0) * (PseudoEuclidean.coordPartialScalar 0 (fun q ↦ a q 1 1) p -
            PseudoEuclidean.coordPartialScalar 1 (fun q ↦ a q 1 0) p) -
          deriv ρ (p 0) * (a p 0 0 - a p 1 1) = 0) ↔
      (Real.cosh (α (p 1)) * Real.sinh (α (p 1)) * ρ (p 0) *
          (2 * deriv α (p 1) * (lam2 (p 0) - lam1 (p 0)) +
            deriv lam1 (p 0) - deriv lam2 (p 0)) = 0 ∧
        ρ (p 0) * (-(Real.sinh (α (p 1)) ^ 2 * deriv lam1 (p 0)) +
            Real.cosh (α (p 1)) ^ 2 * deriv lam2 (p 0)) +
          Real.cosh (2 * α (p 1)) * (lam1 (p 0) - lam2 (p 0)) *
            (ρ (p 0) * deriv α (p 1) - deriv ρ (p 0)) = 0) := fun p hp ↦ by
    obtain ⟨hd01, hd00, hd11, hd10⟩ := coordPartialScalar_hypRotConj hI hα hl1 hl2 hp
    dsimp only [a] at hd01 hd00 hd11 hd10 ⊢
    rw [hd01, hd00, hd11, hd10, hσ, hypRotMatrix_conj_diag]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cosh_two_mul, one_mul]
    constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩
    · linear_combination h1
    · linear_combination h2
    · linear_combination h1
    · linear_combination h2
  rw [satisfiesCodazziCoord_iff]
  exact ⟨fun h u hu v hv ↦ (hpt (uvVec u v) (by simp [hu, hv])).mp
      (h (uvVec u v) (by simp [hu, hv])),
    fun h p hp ↦ (hpt p hp).mpr (h (p 0) hp.1 (p 1) hp.2)⟩

private lemma crossedTwist_flat_branch {I : Set ℝ} (hI : IsOpenInterval I)
    {ρ lam1 lam2 : ℝ → ℝ} {ε : ℝ} (hρ : ContDiffOn ℝ 2 ρ I) (hρpos : ∀ u ∈ I, 0 < ρ u)
    (hl1 : ContDiffOn ℝ 1 lam1 I) (hl2 : ContDiffOn ℝ 1 lam2 I)
    (humb : HasNoOpenUmbilicSet I lam1 lam2)
    (hgauss : ∀ u ∈ I, lam1 u * lam2 u = ε * (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) / ρ u ^ 4)
    (hρ'0 : ∀ u ∈ I, deriv ρ u = 0)
    (hsum' : ∀ u ∈ I, deriv lam1 u + deriv lam2 u = 0) :
    ∃ ρ₀ > 0, (∀ u ∈ I, ρ u = ρ₀) ∧
      ∃ c₁ c₂ : ℝ, c₁ * c₂ = 0 ∧ c₁ ≠ c₂ ∧
        (∀ u ∈ I, lam1 u = c₁) ∧ (∀ u ∈ I, lam2 u = c₂) := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_const_on_openInterval_of_deriv_eq_zero hI
    (hρ.differentiableOn (by decide)) hρ'0
  obtain ⟨u₀, hu₀⟩ := hI.nonempty
  have hρ₀_pos : 0 < ρ₀ := by rw [← hρ₀ u₀ hu₀]; exact hρpos u₀ hu₀
  have hρ''0 : ∀ u ∈ I, deriv (deriv ρ) u = 0 := fun u hu ↦ by
    have hev : deriv ρ =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hI.isOpen.mem_nhds hu] with t ht; exact hρ'0 t ht
    exact ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev).deriv
  have hprod : ∀ u ∈ I, lam1 u * lam2 u = 0 := fun u hu ↦ by
    rw [hgauss u hu, hρ''0 u hu, hρ'0 u hu]; ring
  have hd1 : DifferentiableOn ℝ lam1 I := hl1.differentiableOn (by decide)
  have hd2 : DifferentiableOn ℝ lam2 I := hl2.differentiableOn (by decide)
  have hsum_d : ∀ u ∈ I, deriv (lam1 + lam2) u = 0 := fun u hu ↦ by
    have h1 := (hd1.differentiableAt (hI.isOpen.mem_nhds hu)).hasDerivAt
    have h2 := (hd2.differentiableAt (hI.isOpen.mem_nhds hu)).hasDerivAt
    rw [(h1.add h2).deriv, hsum' u hu]
  obtain ⟨S, hS⟩ := exists_const_on_openInterval_of_deriv_eq_zero hI (hd1.add hd2) hsum_d
  have hS_pt : ∀ u ∈ I, lam1 u + lam2 u = S := fun u hu ↦ hS u hu
  have hS_ne : S ≠ 0 := by
    intro hS0
    obtain ⟨w, hwI, hwne⟩ := humb.exists_ne hI
    have h1 : lam2 w = -lam1 w := by linarith [hS_pt w hwI]
    have h2 : lam1 w ^ 2 = 0 := by have hp := hprod w hwI; rw [h1] at hp; linarith
    have h3 : lam1 w = 0 := sq_eq_zero_iff.mp h2
    exact hwne (by linarith)
  rcases two_val_const_of_prod_zero_sum_const hI hl1.continuousOn hS_ne hS_pt hprod with h0 | h1
  · exact ⟨ρ₀, hρ₀_pos, hρ₀, 0, S, zero_mul S, hS_ne.symm,
      fun u hu ↦ (h0 u hu).1, fun u hu ↦ (h0 u hu).2⟩
  · exact ⟨ρ₀, hρ₀_pos, hρ₀, S, 0, mul_zero S, hS_ne,
      fun u hu ↦ (h1 u hu).1, fun u hu ↦ (h1 u hu).2⟩

private lemma crossedTwist_codazziGauss_core {I J : Set ℝ} {ρ α lam1 lam2 g phi k : ℝ → ℝ}
    {ε : ℝ} (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hρ : ContDiffOn ℝ 2 ρ I) (hρpos : ∀ u ∈ I, 0 < ρ u)
    (hα : ContDiff ℝ ∞ α) (hl1 : ContDiffOn ℝ 1 lam1 I) (hl2 : ContDiffOn ℝ 1 lam2 I)
    (humb : HasNoOpenUmbilicSet I lam1 lam2)
    (hgauss : ∀ u ∈ I, lam1 u * lam2 u = ε * (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) / ρ u ^ 4)
    (hg_cont : Continuous g) (hα_nz : ∃ v ∈ J, g (α v) ≠ 0)
    (hphi_deriv : ∀ v ∈ J, HasDerivAt (fun t ↦ phi (α t)) (k (α v) * deriv α v) v)
    (hk_ne : ∀ v ∈ J, g (α v) ≠ 0 → k (α v) ≠ 0)
    (heq1 : ∀ u ∈ I, ∀ v ∈ J, g (α v) ≠ 0 →
      2 * deriv α v * (lam1 u - lam2 u) = deriv lam1 u - deriv lam2 u)
    (heq2 : ∀ u ∈ I, ∀ v ∈ J, g (α v) ≠ 0 →
      deriv lam1 u + deriv lam2 u =
        2 * phi (α v) * (lam1 u - lam2 u) * (deriv ρ u / ρ u)) :
    (∃ c : ℝ, ∀ v ∈ J, α v = c) ∧
      ((∃ a : ℝ, a ≠ 0 ∧ ∀ u ∈ I, lam2 u - lam1 u = a) ∨
        (∃ ρ₀ > 0, (∀ u ∈ I, ρ u = ρ₀) ∧
          ∃ c₁ c₂ : ℝ, c₁ * c₂ = 0 ∧ c₁ ≠ c₂ ∧
            (∀ u ∈ I, lam1 u = c₁) ∧ (∀ u ∈ I, lam2 u = c₂))) := by
  by_cases hcurve : ∃ u₀ ∈ I, lam1 u₀ ≠ lam2 u₀ ∧ deriv ρ u₀ ≠ 0
  · obtain ⟨u₀, hu₀, hne, hρ'0⟩ := hcurve
    have hρu₀ : ρ u₀ ≠ 0 := (hρpos u₀ hu₀).ne'
    have hden : 2 * (lam1 u₀ - lam2 u₀) * (deriv ρ u₀ / ρ u₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne)) (div_ne_zero hρ'0 hρu₀)
    set C : ℝ := (deriv lam1 u₀ + deriv lam2 u₀) / (2 * (lam1 u₀ - lam2 u₀) * (deriv ρ u₀ / ρ u₀))
    have hphi_eq : ∀ v ∈ J, g (α v) ≠ 0 → phi (α v) = C := fun v hv hgv ↦ by
      have h2 := heq2 u₀ hu₀ v hv hgv
      dsimp [C]; rw [eq_div_iff hden]; linarith
    have hV_open : IsOpen {v ∈ J | g (α v) ≠ 0} :=
      isOpen_inter_ne_zero hJ.isOpen (hg_cont.comp hα.continuous).continuousOn
    have hα'_zero : ∀ v ∈ J, g (α v) ≠ 0 → deriv α v = 0 := fun v hv hgv ↦ by
      have hev : (fun t ↦ phi (α t)) =ᶠ[nhds v] fun _ ↦ C := by
        filter_upwards [hV_open.mem_nhds ⟨hv, hgv⟩] with t ht; exact hphi_eq t ht.1 ht.2
      have h0 := (hphi_deriv v hv).unique ((hasDerivAt_const v C).congr_of_eventuallyEq hev)
      exact (mul_eq_zero.mp h0).resolve_left (hk_ne v hv hgv)
    obtain ⟨c, hc⟩ := exists_const_of_deriv_eq_zero_on_comp_ne_zero hJ hα hg_cont hα_nz hα'_zero
    obtain ⟨v₀, hv₀, hgv₀⟩ := hα_nz
    have hdα₀ : deriv α v₀ = 0 := hα'_zero v₀ hv₀ hgv₀
    have hd1 : DifferentiableOn ℝ lam1 I := hl1.differentiableOn (by decide)
    have hd2 : DifferentiableOn ℝ lam2 I := hl2.differentiableOn (by decide)
    have hdiff_d : ∀ u ∈ I, deriv (lam2 - lam1) u = 0 := fun u hu ↦ by
      have h1 := (hd1.differentiableAt (hI.isOpen.mem_nhds hu)).hasDerivAt
      have h2 := (hd2.differentiableAt (hI.isOpen.mem_nhds hu)).hasDerivAt
      have hsub := heq1 u hu v₀ hv₀ hgv₀
      rw [hdα₀] at hsub
      rw [(h2.sub h1).deriv]; linarith
    obtain ⟨a, ha⟩ := exists_const_on_openInterval_of_deriv_eq_zero hI (hd2.sub hd1) hdiff_d
    have ha_pt : ∀ u ∈ I, lam2 u - lam1 u = a := fun u hu ↦ ha u hu
    have ha_ne : a ≠ 0 := fun ha0 ↦ hne (by linarith [ha_pt u₀ hu₀])
    exact ⟨⟨c, hc⟩, Or.inl ⟨a, ha_ne, ha_pt⟩⟩
  · push Not at hcurve
    have hρ'_cont : ContinuousOn (deriv ρ) I :=
      (hρ.deriv_of_isOpen hI.isOpen (m := 1) (by decide)).continuousOn
    have hρ'0 : ∀ u ∈ I, deriv ρ u = 0 := humb.eq_zero_of_eq_zero_on_ne hI.isOpen hρ'_cont hcurve
    have ⟨v₀, hv₀, hgv₀⟩ := hα_nz
    have hsum' : ∀ u ∈ I, deriv lam1 u + deriv lam2 u = 0 := fun u hu ↦ by
      rw [heq2 u hu v₀ hv₀ hgv₀, hρ'0 u hu, zero_div, mul_zero]
    obtain ⟨ρ₀, hρ₀_pos, hρ₀, c₁, c₂, hmul, hne, hl1c, hl2c⟩ :=
      crossedTwist_flat_branch hI hρ hρpos hl1 hl2 humb hgauss hρ'0 hsum'
    obtain ⟨u₀, hu₀⟩ := hI.nonempty
    have hl1'0 : deriv lam1 u₀ = 0 := by
      have hev : lam1 =ᶠ[nhds u₀] fun _ ↦ c₁ := by
        filter_upwards [hI.isOpen.mem_nhds hu₀] with t ht; exact hl1c t ht
      exact ((hasDerivAt_const u₀ c₁).congr_of_eventuallyEq hev).deriv
    have hl2'0 : deriv lam2 u₀ = 0 := by
      have hev : lam2 =ᶠ[nhds u₀] fun _ ↦ c₂ := by
        filter_upwards [hI.isOpen.mem_nhds hu₀] with t ht; exact hl2c t ht
      exact ((hasDerivAt_const u₀ c₂).congr_of_eventuallyEq hev).deriv
    have hα'_zero : ∀ v ∈ J, g (α v) ≠ 0 → deriv α v = 0 := fun v hv hgv ↦ by
      have h1 := heq1 u₀ hu₀ v hv hgv
      rw [hl1'0, hl2'0, hl1c u₀ hu₀, hl2c u₀ hu₀, sub_self] at h1
      have hmul' : (2 * (c₁ - c₂)) * deriv α v = 0 := by linarith
      exact (mul_eq_zero.mp hmul').resolve_left (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne))
    obtain ⟨c, hc⟩ := exists_const_of_deriv_eq_zero_on_comp_ne_zero hJ hα hg_cont hα_nz hα'_zero
    exact ⟨⟨c, hc⟩, Or.inr ⟨ρ₀, hρ₀_pos, hρ₀, c₁, c₂, hmul, hne, hl1c, hl2c⟩⟩

/-- Theorem 2.7(1) (Codazzi–Gauss PDE, pointwise-witness form): for the timelike crossed-twist
Codazzi–Gauss system (`δ * ε = -1`, `R_{-α} diag(λ₁, λ₂) R_α`) without open umbilic sets and with
`∃ v ∈ J, sin(2 α v) ≠ 0`, `α` is constant on `J`, and either the skew curvature `λ₂ - λ₁` is a
nonzero constant or `ρ` is constant with one principal curvature identically zero and the other a
nonzero constant. -/
theorem crossedTwist_codazziGauss_timelike_of_exists_sin_ne_zero {I J : Set ℝ}
    {ρ α lam1 lam2 : ℝ → ℝ} {δ ε : ℝ} (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hρ : ContDiffOn ℝ 2 ρ I) (hρpos : ∀ u ∈ I, 0 < ρ u) (hσ : δ * ε = -1)
    (hα : ContDiff ℝ ∞ α) (hl1 : ContDiffOn ℝ 1 lam1 I) (hl2 : ContDiffOn ℝ 1 lam2 I)
    (humb : HasNoOpenUmbilicSet I lam1 lam2)
    (hcod : SatisfiesCodazziCoord ρ δ ε (fun q ↦ rotMatrix (-α (q 1)) *
      Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * rotMatrix (α (q 1))) I J)
    (hgauss : ∀ u ∈ I, lam1 u * lam2 u = ε * (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) / ρ u ^ 4)
    (hα_sin : ∃ v ∈ J, Real.sin (2 * α v) ≠ 0) :
    (∃ c : ℝ, ∀ v ∈ J, α v = c) ∧
      ((∃ a : ℝ, a ≠ 0 ∧ ∀ u ∈ I, lam2 u - lam1 u = a) ∨
        (∃ ρ₀ > 0, (∀ u ∈ I, ρ u = ρ₀) ∧
          ∃ c₁ c₂ : ℝ, c₁ * c₂ = 0 ∧ c₁ ≠ c₂ ∧
            (∀ u ∈ I, lam1 u = c₁) ∧ (∀ u ∈ I, lam2 u = c₂))) := by
  have hsys := (satisfiesCodazziCoord_crossed_timelike_iff hI.isOpen hρpos hσ hα hl1 hl2).mp hcod
  have heq1 : ∀ u ∈ I, ∀ v ∈ J, Real.sin (2 * α v) ≠ 0 →
      2 * deriv α v * (lam1 u - lam2 u) = deriv lam1 u - deriv lam2 u := fun u hu v hv hsin ↦ by
    have h1 := (mul_eq_zero.mp (hsys u hu v hv).1).resolve_left
      (mul_ne_zero hsin (hρpos u hu).ne')
    linarith
  refine crossedTwist_codazziGauss_core (g := fun x ↦ Real.sin (2 * x))
    (phi := fun x ↦ Real.cos (2 * x)) (k := fun x ↦ -2 * Real.sin (2 * x))
    hI hJ hρ hρpos hα hl1 hl2 humb hgauss
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)) hα_sin
    (fun v _ ↦ by
      have hdα := ((hα.contDiffAt (x := v)).differentiableAt (by simp)).hasDerivAt
      convert (hdα.const_mul 2).cos using 1; ring)
    (fun _ _ hsin ↦ mul_ne_zero (by norm_num) hsin) heq1 fun u hu v hv hsin ↦ ?_
  have hρu : ρ u ≠ 0 := (hρpos u hu).ne'
  have h1 := heq1 u hu v hv hsin
  have h2 := (hsys u hu v hv).2
  rw [Real.cos_two_mul'] at h2 ⊢
  have htrig := Real.cos_sq_add_sin_sq (α v)
  field_simp [hρu] at h2 ⊢
  linear_combination 2 * h2 - (Real.cos (α v) ^ 2 - Real.sin (α v) ^ 2) * ρ u * h1 -
    ρ u * (deriv lam1 u + deriv lam2 u) * htrig

/-- Theorem 2.7(1) (Codazzi–Gauss PDE, paper-wording form): under the assumption that `α` is not
an integer multiple of `π / 2` on any open subinterval of `J`, the timelike crossed-twist
Codazzi–Gauss system forces `α` constant and either constant nonzero skew curvature or a flat
isoparametric configuration (`ρ` constant, `λ₁ λ₂ = 0`, `λ₁ ≠ λ₂` constant). -/
theorem crossedTwist_codazziGauss_timelike {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ} {δ ε : ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hρ : ContDiffOn ℝ 2 ρ I) (hρpos : ∀ u ∈ I, 0 < ρ u) (hσ : δ * ε = -1)
    (hα : ContDiff ℝ ∞ α) (hl1 : ContDiffOn ℝ 1 lam1 I) (hl2 : ContDiffOn ℝ 1 lam2 I)
    (humb : HasNoOpenUmbilicSet I lam1 lam2)
    (hcod : SatisfiesCodazziCoord ρ δ ε (fun q ↦ rotMatrix (-α (q 1)) *
      Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * rotMatrix (α (q 1))) I J)
    (hgauss : ∀ u ∈ I, lam1 u * lam2 u = ε * (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) / ρ u ^ 4)
    (hα_hyp : ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ J →
      ∀ k : ℤ, ¬(∀ v ∈ V, α v = k * (Real.pi / 2))) :
    (∃ c : ℝ, ∀ v ∈ J, α v = c) ∧
      ((∃ a : ℝ, a ≠ 0 ∧ ∀ u ∈ I, lam2 u - lam1 u = a) ∨
        (∃ ρ₀ > 0, (∀ u ∈ I, ρ u = ρ₀) ∧
          ∃ c₁ c₂ : ℝ, c₁ * c₂ = 0 ∧ c₁ ≠ c₂ ∧
            (∀ u ∈ I, lam1 u = c₁) ∧ (∀ u ∈ I, lam2 u = c₂))) := by
  refine crossedTwist_codazziGauss_timelike_of_exists_sin_ne_zero hI hJ hρ hρpos hσ hα hl1 hl2
    humb hcod hgauss ?_
  by_contra hnone
  push Not at hnone
  obtain ⟨k, hk⟩ := exists_int_mul_pi_div_two_of_sin_two_mul_eq_zero hJ
    hα.continuous.continuousOn hnone
  exact hα_hyp J hJ.isOpen hJ.nonempty Set.Subset.rfl k hk

/-- Theorem 2.7(2) (Codazzi–Gauss PDE): for the spacelike crossed-twist Codazzi–Gauss system
(`δ * ε = 1`, `G_{-α} diag(λ₁, λ₂) G_α`) without open umbilic sets and with `∃ v ∈ J, α v ≠ 0`,
`α` is constant on `J`, and either the skew curvature `λ₂ - λ₁` is a nonzero constant or `ρ` is
constant with one principal curvature identically zero and the other a nonzero constant. -/
theorem crossedTwist_codazziGauss_spacelike {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ} {δ ε : ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hρ : ContDiffOn ℝ 2 ρ I) (hρpos : ∀ u ∈ I, 0 < ρ u) (hσ : δ * ε = 1)
    (hα : ContDiff ℝ ∞ α) (hl1 : ContDiffOn ℝ 1 lam1 I) (hl2 : ContDiffOn ℝ 1 lam2 I)
    (humb : HasNoOpenUmbilicSet I lam1 lam2)
    (hcod : SatisfiesCodazziCoord ρ δ ε (fun q ↦ hypRotMatrix (-α (q 1)) *
      Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * hypRotMatrix (α (q 1))) I J)
    (hgauss : ∀ u ∈ I, lam1 u * lam2 u = ε * (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) / ρ u ^ 4)
    (hα_nz : ∃ v ∈ J, α v ≠ 0) :
    (∃ c : ℝ, ∀ v ∈ J, α v = c) ∧
      ((∃ a : ℝ, a ≠ 0 ∧ ∀ u ∈ I, lam2 u - lam1 u = a) ∨
        (∃ ρ₀ > 0, (∀ u ∈ I, ρ u = ρ₀) ∧
          ∃ c₁ c₂ : ℝ, c₁ * c₂ = 0 ∧ c₁ ≠ c₂ ∧
            (∀ u ∈ I, lam1 u = c₁) ∧ (∀ u ∈ I, lam2 u = c₂))) := by
  have hsys := (satisfiesCodazziCoord_crossed_spacelike_iff hI.isOpen hσ hα hl1 hl2).mp hcod
  have heq1 : ∀ u ∈ I, ∀ v ∈ J, α v ≠ 0 →
      2 * deriv α v * (lam1 u - lam2 u) = deriv lam1 u - deriv lam2 u := fun u hu v hv hα0 ↦ by
    have hcs : Real.cosh (α v) * Real.sinh (α v) ≠ 0 :=
      mul_ne_zero (Real.cosh_pos (α v)).ne' (mt Real.sinh_eq_zero.mp hα0)
    have h1 := (mul_eq_zero.mp (hsys u hu v hv).1).resolve_left
      (mul_ne_zero hcs (hρpos u hu).ne')
    linarith
  refine crossedTwist_codazziGauss_core (g := id)
    (phi := fun x ↦ Real.cosh (2 * x)) (k := fun x ↦ 2 * Real.sinh (2 * x))
    hI hJ hρ hρpos hα hl1 hl2 humb hgauss continuous_id hα_nz
    (fun v _ ↦ by
      have hdα := ((hα.contDiffAt (x := v)).differentiableAt (by simp)).hasDerivAt
      convert (hdα.const_mul 2).cosh using 1; ring)
    (fun _ _ hα0 ↦ mul_ne_zero two_ne_zero (mt Real.sinh_eq_zero.mp (mul_ne_zero two_ne_zero hα0)))
    heq1 fun u hu v hv hα0 ↦ ?_
  have hρu : ρ u ≠ 0 := (hρpos u hu).ne'
  have h1 := heq1 u hu v hv hα0
  have h2 := (hsys u hu v hv).2
  rw [Real.cosh_two_mul] at h2 ⊢
  have hhyp := Real.cosh_sq_sub_sinh_sq (α v)
  field_simp [hρu] at h2 ⊢
  linear_combination 2 * h2 - (Real.cosh (α v) ^ 2 + Real.sinh (α v) ^ 2) * ρ u * h1 -
    ρ u * (deriv lam1 u + deriv lam2 u) * hhyp

/-- Non-vacuity witness for both crossed-twist Codazzi–Gauss systems:
1. A non-flat (`ρ'(u) ≠ 0`) solution to the timelike crossed-twist Codazzi–Gauss system
   (`ρ(u) = 1 / u`, `λ₁ = 1`, `λ₂ = -1`, `α = π / 4` on `(0, ∞) × ℝ`);
2. A flat non-umbilic solution to the spacelike crossed-twist Codazzi–Gauss system
   (`ρ = 1`, `λ₁ = 0`, `λ₂ = 1`, `α = 1` on `ℝ × ℝ`). -/
theorem exists_crossedTwist_codazziGauss_solution :
    (∃ (I J : Set ℝ) (ρ α lam1 lam2 : ℝ → ℝ) (δ ε : ℝ),
      IsOpenInterval I ∧ IsOpenInterval J ∧ ContDiffOn ℝ 2 ρ I ∧ (∀ u ∈ I, 0 < ρ u) ∧
      (∃ u ∈ I, deriv ρ u ≠ 0) ∧ δ ^ 2 = 1 ∧ ε ^ 2 = 1 ∧ δ * ε = -1 ∧
      ContDiff ℝ ∞ α ∧ ContDiffOn ℝ 1 lam1 I ∧ ContDiffOn ℝ 1 lam2 I ∧
      HasNoOpenUmbilicSet I lam1 lam2 ∧
      SatisfiesCodazziCoord ρ δ ε (fun q ↦ rotMatrix (-α (q 1)) *
        Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * rotMatrix (α (q 1))) I J ∧
      (∀ u ∈ I, lam1 u * lam2 u = ε * (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) / ρ u ^ 4) ∧
      (∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ J →
        ∀ k : ℤ, ¬(∀ v ∈ V, α v = k * (Real.pi / 2)))) ∧
    (∃ (I J : Set ℝ) (ρ α lam1 lam2 : ℝ → ℝ) (δ ε : ℝ),
      IsOpenInterval I ∧ IsOpenInterval J ∧ ContDiffOn ℝ 2 ρ I ∧ (∀ u ∈ I, 0 < ρ u) ∧
      δ ^ 2 = 1 ∧ ε ^ 2 = 1 ∧ δ * ε = 1 ∧
      ContDiff ℝ ∞ α ∧ ContDiffOn ℝ 1 lam1 I ∧ ContDiffOn ℝ 1 lam2 I ∧
      HasNoOpenUmbilicSet I lam1 lam2 ∧
      SatisfiesCodazziCoord ρ δ ε (fun q ↦ hypRotMatrix (-α (q 1)) *
        Matrix.diagonal ![lam1 (q 0), lam2 (q 0)] * hypRotMatrix (α (q 1))) I J ∧
      (∀ u ∈ I, lam1 u * lam2 u = ε * (ρ u * deriv (deriv ρ) u - deriv ρ u ^ 2) / ρ u ^ 4) ∧
      (∃ v ∈ J, α v ≠ 0)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨Set.Ioi 0, Set.univ, fun u ↦ 1 / u, fun _ ↦ Real.pi / 4, fun _ ↦ 1, fun _ ↦ -1,
      1, -1, isOpenInterval_Ioi 0, isOpenInterval_univ, ?_, fun u hu ↦ one_div_pos.mpr hu,
      ?_, by norm_num, by norm_num, by norm_num, contDiff_const, contDiffOn_const,
      contDiffOn_const, fun _ _ ⟨u, hu⟩ _ ↦ ⟨u, hu, by norm_num⟩, ?_, ?_, ?_⟩
    · exact contDiffOn_const.div contDiffOn_id fun u hu ↦ ne_of_gt hu
    · refine ⟨1, by norm_num, ?_⟩
      have hd : HasDerivAt (fun u : ℝ ↦ 1 / u) (-1) 1 := by
        convert hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0) using 1
        · ext x; simp [one_div]
        · norm_num
      rw [hd.deriv]; norm_num
    · rw [satisfiesCodazziCoord_crossed_timelike_iff isOpen_Ioi
        (fun u hu ↦ one_div_pos.mpr hu) (by norm_num) contDiff_const contDiffOn_const
        contDiffOn_const]
      intro u _ v _
      have hcos : Real.cos (2 * (Real.pi / 4)) = 0 := by
        rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring]; exact Real.cos_pi_div_two
      simp [deriv_const', hcos]
    · intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu
      have hd1 : ∀ t ∈ Set.Ioi (0 : ℝ), deriv (fun x : ℝ ↦ 1 / x) t = -(1 / t ^ 2) := fun t ht ↦ by
        have h : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / t ^ 2)) t := by
          convert hasDerivAt_inv (ne_of_gt ht) using 1
          · ext x; simp [one_div]
          · simp [one_div]
        exact h.deriv
      have hev : deriv (fun x : ℝ ↦ 1 / x) =ᶠ[nhds u] fun t ↦ -(1 / t ^ 2) := by
        filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht; exact hd1 t ht
      have hd2 : HasDerivAt (fun t : ℝ ↦ -(1 / t ^ 2)) (2 / u ^ 3) u := by
        convert (((hasDerivAt_id u).pow 2).inv (pow_ne_zero 2 hu0)).neg using 1
        · ext x; simp [one_div]
        · simp only [Pi.pow_apply, id_eq]; field_simp [hu0]; ring
      rw [(hd2.congr_of_eventuallyEq hev).deriv, hd1 u hu]
      field_simp [hu0]; ring
    · intro V _ ⟨v, hv⟩ _ k hk
      have h1 := hk v hv
      have h2 : (2 * k : ℤ) = 1 := by
        have hpi := Real.pi_ne_zero
        have h3 : (2 * k : ℝ) = 1 := by
          have := congr_arg (fun x ↦ 4 * x / Real.pi) h1
          field_simp [hpi] at this; linarith
        exact_mod_cast h3
      omega
  · refine ⟨Set.univ, Set.univ, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1, 1, 1,
      isOpenInterval_univ, isOpenInterval_univ, contDiffOn_const, fun _ _ ↦ zero_lt_one,
      by norm_num, by norm_num, by norm_num, contDiff_const, contDiffOn_const, contDiffOn_const,
      fun _ _ ⟨u, hu⟩ _ ↦ ⟨u, hu, by norm_num⟩, ?_, fun u _ ↦ by simp [deriv_const'],
      ⟨0, Set.mem_univ 0, one_ne_zero⟩⟩
    rw [satisfiesCodazziCoord_crossed_spacelike_iff isOpen_univ (by norm_num) contDiff_const
      contDiffOn_const contDiffOn_const]
    intro u _ v _
    simp [deriv_const']

/-- Flat isoparametric generalized cylinder theorem (first principal curvature zero): if `ρ` is
constant `ρ₀` on `I` and `shapeOp = diag(0, c)` on `rectDomain I J`, then `X(u, v) = γ(v) + u • w`
for a nonzero constant ruling vector `w` (`⟨w, w⟩ = δ ρ₀²`) and a `C³` profile curve `γ` on `J`
orthogonal to `w` with `⟨γ'(v), γ'(v)⟩ = ε ρ₀²`. -/
theorem flat_diag_zero_right_is_generalizedCylinder {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε ρ₀ c : ℝ}
    (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ p ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p)
    (hρ : ∀ u ∈ I, ρ u = ρ₀)
    (hS : ∀ p ∈ rectDomain I J,
      PseudoEuclidean.shapeOp minkowski3Sign X N p = Matrix.diagonal ![0, c]) :
    ∃ (w : Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ),
      w ≠ 0 ∧ lorentzInner w w = δ * ρ₀ ^ 2 ∧ ContDiffOn ℝ 3 γ J ∧
      (∀ v ∈ J, lorentzInner (deriv γ v) w = 0) ∧
      (∀ v ∈ J, lorentzInner (deriv γ v) (deriv γ v) = ε * ρ₀ ^ 2) ∧
      ∀ p ∈ rectDomain I J, X p = γ (p 1) + p 0 • w := by
  have hI := h.isOpenInterval_left
  have hJ := h.isOpenInterval_right
  have hU := h.isOpen_rectDomain
  have hρ'0 : ∀ u ∈ I, deriv ρ u = 0 := fun u hu ↦ by
    have hev : ρ =ᶠ[nhds u] fun _ ↦ ρ₀ := by
      filter_upwards [hI.isOpen.mem_nhds hu] with t ht; exact hρ t ht
    exact ((hasDerivAt_const u ρ₀).congr_of_eventuallyEq hev).deriv
  have hδ0 : δ ≠ 0 := fun h0 ↦ by have := h.delta_sq_eq_one; rw [h0] at this; norm_num at this
  have hε0 : ε ≠ 0 := fun h0 ↦ by have := h.eps_sq_eq_one; rw [h0] at this; norm_num at this
  have hX0_const : ∀ p₁ ∈ rectDomain I J, ∀ p₂ ∈ rectDomain I J,
      PseudoEuclidean.coordPartial 0 X p₁ = PseudoEuclidean.coordPartial 0 X p₂ := by
    intro p₁ hp₁ p₂ hp₂
    have hX0_c1 : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartial 0 X) (rectDomain I J) :=
      (h.coordPartial_contDiffOn 0).of_le (by decide)
    refine (convex_rectDomain hI.convex hJ.convex).is_const_of_fderivWithin_eq_zero
      (hX0_c1.differentiableOn (by decide)) (fun p hp ↦ ?_) hp₁ hp₂
    have hρp : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
    obtain ⟨hS00, _, hS10, _⟩ := h.shapeOp_entries (N := N) hp
    have hSp := hS p hp
    have h00_s : PseudoEuclidean.shapeOp minkowski3Sign X N p 0 0 = 0 := by
      simpa using congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hSp
    have h10_s : PseudoEuclidean.shapeOp minkowski3Sign X N p 1 0 = 0 := by
      simpa using congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hSp
    have hh00 : PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 0 = 0 :=
      (mul_eq_zero.mp (hS00.symm.trans h00_s)).resolve_left (div_ne_zero hδ0 (pow_ne_zero 2 hρp))
    have hh10 : PseudoEuclidean.secondFundForm minkowski3Sign X N p 1 0 = 0 :=
      (mul_eq_zero.mp (hS10.symm.trans h10_s)).resolve_left (div_ne_zero hε0 (pow_ne_zero 2 hρp))
    obtain ⟨hg00, _, hg10, _⟩ := secondPartial_eq_gauss h hp (hN p hp)
    rw [hρ'0 (p 0) hp.1, hh00, zero_div, zero_smul, mul_zero, zero_smul, sub_self] at hg00
    rw [hρ'0 (p 0) hp.1, hh10, zero_div, zero_smul, mul_zero, zero_smul, sub_self] at hg10
    exact fderivWithin_eq_zero_of_coordPartial_eq_zero hU hX0_c1 hp
      (by rwa [← PseudoEuclidean.secondPartial_def])
      (by rwa [← PseudoEuclidean.secondPartial_def])
  obtain ⟨u₀, hu₀⟩ := hI.nonempty; obtain ⟨v₀, hv₀⟩ := hJ.nonempty
  have hp₀ : uvVec u₀ v₀ ∈ rectDomain I J := by simp [hu₀, hv₀]
  set w : Fin 3 → ℝ := PseudoEuclidean.coordPartial 0 X (uvVec u₀ v₀)
  have hw_eq : ∀ p ∈ rectDomain I J, PseudoEuclidean.coordPartial 0 X p = w := fun p hp ↦
    hX0_const p hp (uvVec u₀ v₀) hp₀
  have hww : lorentzInner w w = δ * ρ₀ ^ 2 := by
    simpa [w, uvVec_zero, hρ u₀ hu₀] using (h.coordPartial_inner hp₀).1
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hρ₀ : ρ₀ ≠ 0 := by rw [← hρ u₀ hu₀]; exact (h.rho_pos hu₀).ne'
    rw [hw0, lorentzInner_zero_left] at hww
    exact (mul_ne_zero hδ0 (pow_ne_zero 2 hρ₀)) hww.symm
  set γ : ℝ → Fin 3 → ℝ := fun v ↦ X (uvVec u₀ v) - u₀ • w
  have hγ_c3 : ContDiffOn ℝ 3 γ J :=
    (h.contDiffOn_X.comp (contDiff_uvVec_right u₀).contDiffOn fun v hv ↦ by simp [hu₀, hv]).sub
      contDiffOn_const
  have hγ_deriv : ∀ v ∈ J, deriv γ v = PseudoEuclidean.coordPartial 1 X (uvVec u₀ v) := fun v hv ↦
    ((hasDerivAt_uvVec_slice_one hU h.contDiffOn_X (by simp [hu₀, hv])).sub_const (u₀ • w)).deriv
  refine ⟨w, γ, hw_ne, hww, hγ_c3, fun v hv ↦ ?_, fun v hv ↦ ?_, fun p hp ↦ ?_⟩
  · have hp : uvVec u₀ v ∈ rectDomain I J := by simp [hu₀, hv]
    rw [hγ_deriv v hv, ← hw_eq (uvVec u₀ v) hp, lorentzInner_comm]
    exact (h.coordPartial_inner hp).2.1
  · have hp : uvVec u₀ v ∈ rectDomain I J := by simp [hu₀, hv]
    rw [hγ_deriv v hv]
    simpa [uvVec_zero, hρ u₀ hu₀] using (h.coordPartial_inner hp).2.2
  · set g : ℝ → Fin 3 → ℝ := (fun u ↦ X (uvVec u (p 1))) - fun u ↦ u • w
    have hgd : ∀ u ∈ I, HasDerivAt g 0 u := fun u hu ↦ by
      have hpu : uvVec u (p 1) ∈ rectDomain I J := by simp [hu, hp.2]
      have hslice := hasDerivAt_uvVec_slice_zero hU h.contDiffOn_X hpu
      rw [hw_eq (uvVec u (p 1)) hpu] at hslice
      have hlin : HasDerivAt (fun t : ℝ ↦ t • w) w u := by
        simpa using (hasDerivAt_id u).smul_const w
      simpa [g] using hslice.sub hlin
    have hconst := is_const_on_openInterval_of_deriv_eq_zero hI
      (fun u hu ↦ (hgd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hgd u hu).deriv) hp.1 hu₀
    have hsub : X p - p 0 • w = γ (p 1) := by simpa [g, γ] using hconst
    exact eq_add_of_sub_eq hsub

/-- Flat isoparametric generalized cylinder theorem (second principal curvature zero): if `ρ` is
constant `ρ₀` on `I` and `shapeOp = diag(c, 0)` on `rectDomain I J`, then `X(u, v) = γ(u) + v • w`
for a nonzero constant ruling vector `w` (`⟨w, w⟩ = ε ρ₀²`) and a `C³` profile curve `γ` on `I`
orthogonal to `w` with `⟨γ'(u), γ'(u)⟩ = δ ρ₀²`. -/
theorem flat_diag_left_zero_is_generalizedCylinder {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε ρ₀ c : ℝ}
    (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ p ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p)
    (hρ : ∀ u ∈ I, ρ u = ρ₀)
    (hS : ∀ p ∈ rectDomain I J,
      PseudoEuclidean.shapeOp minkowski3Sign X N p = Matrix.diagonal ![c, 0]) :
    ∃ (w : Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ),
      w ≠ 0 ∧ lorentzInner w w = ε * ρ₀ ^ 2 ∧ ContDiffOn ℝ 3 γ I ∧
      (∀ u ∈ I, lorentzInner (deriv γ u) w = 0) ∧
      (∀ u ∈ I, lorentzInner (deriv γ u) (deriv γ u) = δ * ρ₀ ^ 2) ∧
      ∀ p ∈ rectDomain I J, X p = γ (p 0) + p 1 • w := by
  have hI := h.isOpenInterval_left
  have hJ := h.isOpenInterval_right
  have hU := h.isOpen_rectDomain
  have hρ'0 : ∀ u ∈ I, deriv ρ u = 0 := fun u hu ↦ by
    have hev : ρ =ᶠ[nhds u] fun _ ↦ ρ₀ := by
      filter_upwards [hI.isOpen.mem_nhds hu] with t ht; exact hρ t ht
    exact ((hasDerivAt_const u ρ₀).congr_of_eventuallyEq hev).deriv
  have hδ0 : δ ≠ 0 := fun h0 ↦ by have := h.delta_sq_eq_one; rw [h0] at this; norm_num at this
  have hε0 : ε ≠ 0 := fun h0 ↦ by have := h.eps_sq_eq_one; rw [h0] at this; norm_num at this
  have hX1_const : ∀ p₁ ∈ rectDomain I J, ∀ p₂ ∈ rectDomain I J,
      PseudoEuclidean.coordPartial 1 X p₁ = PseudoEuclidean.coordPartial 1 X p₂ := by
    intro p₁ hp₁ p₂ hp₂
    have hX1_c1 : ContDiffOn ℝ 1 (PseudoEuclidean.coordPartial 1 X) (rectDomain I J) :=
      (h.coordPartial_contDiffOn 1).of_le (by decide)
    refine (convex_rectDomain hI.convex hJ.convex).is_const_of_fderivWithin_eq_zero
      (hX1_c1.differentiableOn (by decide)) (fun p hp ↦ ?_) hp₁ hp₂
    have hρp : ρ (p 0) ≠ 0 := (h.rho_pos hp.1).ne'
    obtain ⟨_, hS01, _, hS11⟩ := h.shapeOp_entries (N := N) hp
    have hSp := hS p hp
    have h01_s : PseudoEuclidean.shapeOp minkowski3Sign X N p 0 1 = 0 := by
      simpa using congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hSp
    have h11_s : PseudoEuclidean.shapeOp minkowski3Sign X N p 1 1 = 0 := by
      simpa using congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hSp
    have hh01 : PseudoEuclidean.secondFundForm minkowski3Sign X N p 0 1 = 0 :=
      (mul_eq_zero.mp (hS01.symm.trans h01_s)).resolve_left (div_ne_zero hδ0 (pow_ne_zero 2 hρp))
    have hh11 : PseudoEuclidean.secondFundForm minkowski3Sign X N p 1 1 = 0 :=
      (mul_eq_zero.mp (hS11.symm.trans h11_s)).resolve_left (div_ne_zero hε0 (pow_ne_zero 2 hρp))
    obtain ⟨_, hg01, _, hg11⟩ := secondPartial_eq_gauss h hp (hN p hp)
    rw [hρ'0 (p 0) hp.1, hh01, zero_div, zero_smul, mul_zero, zero_smul, sub_self] at hg01
    rw [hρ'0 (p 0) hp.1, hh11, zero_div, mul_zero, zero_smul, mul_zero, zero_smul, sub_self] at hg11
    exact fderivWithin_eq_zero_of_coordPartial_eq_zero hU hX1_c1 hp
      (by rwa [← PseudoEuclidean.secondPartial_def])
      (by rwa [← PseudoEuclidean.secondPartial_def])
  obtain ⟨u₀, hu₀⟩ := hI.nonempty; obtain ⟨v₀, hv₀⟩ := hJ.nonempty
  have hp₀ : uvVec u₀ v₀ ∈ rectDomain I J := by simp [hu₀, hv₀]
  set w : Fin 3 → ℝ := PseudoEuclidean.coordPartial 1 X (uvVec u₀ v₀)
  have hw_eq : ∀ p ∈ rectDomain I J, PseudoEuclidean.coordPartial 1 X p = w := fun p hp ↦
    hX1_const p hp (uvVec u₀ v₀) hp₀
  have hww : lorentzInner w w = ε * ρ₀ ^ 2 := by
    simpa [w, uvVec_zero, hρ u₀ hu₀] using (h.coordPartial_inner hp₀).2.2
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hρ₀ : ρ₀ ≠ 0 := by rw [← hρ u₀ hu₀]; exact (h.rho_pos hu₀).ne'
    rw [hw0, lorentzInner_zero_left] at hww
    exact (mul_ne_zero hε0 (pow_ne_zero 2 hρ₀)) hww.symm
  set γ : ℝ → Fin 3 → ℝ := fun u ↦ X (uvVec u v₀) - v₀ • w
  have hγ_c3 : ContDiffOn ℝ 3 γ I :=
    (h.contDiffOn_X.comp (contDiff_uvVec_left v₀).contDiffOn fun u hu ↦ by simp [hu, hv₀]).sub
      contDiffOn_const
  have hγ_deriv : ∀ u ∈ I, deriv γ u = PseudoEuclidean.coordPartial 0 X (uvVec u v₀) := fun u hu ↦
    ((hasDerivAt_uvVec_slice_zero hU h.contDiffOn_X (by simp [hu, hv₀])).sub_const (v₀ • w)).deriv
  refine ⟨w, γ, hw_ne, hww, hγ_c3, fun u hu ↦ ?_, fun u hu ↦ ?_, fun p hp ↦ ?_⟩
  · have hp : uvVec u v₀ ∈ rectDomain I J := by simp [hu, hv₀]
    rw [hγ_deriv u hu, ← hw_eq (uvVec u v₀) hp]
    exact (h.coordPartial_inner hp).2.1
  · have hp : uvVec u v₀ ∈ rectDomain I J := by simp [hu, hv₀]
    rw [hγ_deriv u hu]
    simpa [uvVec_zero, hρ u hu] using (h.coordPartial_inner hp).1
  · set g : ℝ → Fin 3 → ℝ := (fun v ↦ X (uvVec (p 0) v)) - fun v ↦ v • w
    have hgd : ∀ v ∈ J, HasDerivAt g 0 v := fun v hv ↦ by
      have hpv : uvVec (p 0) v ∈ rectDomain I J := by simp [hp.1, hv]
      have hslice := hasDerivAt_uvVec_slice_one hU h.contDiffOn_X hpv
      rw [hw_eq (uvVec (p 0) v) hpv] at hslice
      have hlin : HasDerivAt (fun t : ℝ ↦ t • w) w v := by
        simpa using (hasDerivAt_id v).smul_const w
      simpa [g] using hslice.sub hlin
    have hconst := is_const_on_openInterval_of_deriv_eq_zero hJ
      (fun v hv ↦ (hgd v hv).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ (hgd v hv).deriv) hp.2 hv₀
    have hsub : X p - p 1 • w = γ (p 0) := by simpa [g, γ] using hconst
    exact eq_add_of_sub_eq hsub

/-- Flat isoparametric generalized cylinder theorem (combined form): an intrinsic rotational
surface with constant conformal factor `ρ = ρ₀` and constant diagonal shape operator `diag(0, c)`
or `diag(c, 0)` is a generalized cylinder over a `C³` profile curve orthogonal to its nonzero
ruling direction. -/
theorem isoparametric_flat_is_generalizedCylinder {X N : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {I J : Set ℝ} {ρ : ℝ → ℝ} {δ ε ρ₀ c : ℝ}
    (h : IsIntrinsicRotationalOn X I J ρ δ ε)
    (hN : ∀ p ∈ rectDomain I J, PseudoEuclidean.IsUnitNormalAt minkowski3Sign X N p)
    (hρ : ∀ u ∈ I, ρ u = ρ₀)
    (hS : (∀ p ∈ rectDomain I J,
        PseudoEuclidean.shapeOp minkowski3Sign X N p = Matrix.diagonal ![0, c]) ∨
      (∀ p ∈ rectDomain I J,
        PseudoEuclidean.shapeOp minkowski3Sign X N p = Matrix.diagonal ![c, 0])) :
    (∃ (w : Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ),
      w ≠ 0 ∧ lorentzInner w w = δ * ρ₀ ^ 2 ∧ ContDiffOn ℝ 3 γ J ∧
      (∀ v ∈ J, lorentzInner (deriv γ v) w = 0) ∧
      (∀ v ∈ J, lorentzInner (deriv γ v) (deriv γ v) = ε * ρ₀ ^ 2) ∧
      ∀ p ∈ rectDomain I J, X p = γ (p 1) + p 0 • w) ∨
    (∃ (w : Fin 3 → ℝ) (γ : ℝ → Fin 3 → ℝ),
      w ≠ 0 ∧ lorentzInner w w = ε * ρ₀ ^ 2 ∧ ContDiffOn ℝ 3 γ I ∧
      (∀ u ∈ I, lorentzInner (deriv γ u) w = 0) ∧
      (∀ u ∈ I, lorentzInner (deriv γ u) (deriv γ u) = δ * ρ₀ ^ 2) ∧
      ∀ p ∈ rectDomain I J, X p = γ (p 0) + p 1 • w) :=
  hS.elim (fun h0 ↦ Or.inl (flat_diag_zero_right_is_generalizedCylinder h hN hρ h0))
    (fun h1 ↦ Or.inr (flat_diag_left_zero_is_generalizedCylinder h hN hρ h1))

end CrossedTwist

end Papers.arxiv_2411_19499
