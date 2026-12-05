module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics I. The Three-Body Problem", arXiv:2410.14737 (v1),
   https://arxiv.org/abs/2410.14737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14737.Equilateral

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Global Equilateral Propagation and Arbitrary-Plane Lagrange Representations

Continuation of `Papers.«arxiv-2410.14737».Equilateral` (Section 5 of `arXiv:2410.14737v1`,
`main.tex` L266-316) under standard Lean axioms:
- `equilateral_on_of_noncollinear_pairAngMom_const`: global propagation of non-collinearity,
  equilateral side lengths, $\boldsymbol{\phi} = 0$, and two-body decoupling on `I`.
- `equilateral_rot120_representation_of_noncollinear_pairAngMom_const`: global $O(3)$-normalized
  $2\pi/3$-rotation representation on `I`.
- `threeBodyPairSolution_equilateral_of_twoBody_general`: arbitrary-plane Lagrange construction
  from `IsTwoBodyPairCurve`.
-/

public section

namespace Papers.arxiv_2410_14737

open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

private noncomputable def householderEquiv {w : Space3} (hw : w ≠ 0) : Space3 ≃ₗᵢ[ℝ] Space3 where
  toLinearEquiv :=
    { toFun x := x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
      invFun x := x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w
      map_add' x y := by
        simp only [inner_add_right, mul_add, add_div, add_smul]
        abel
      map_smul' c x := by
        simp only [real_inner_smul_right, smul_sub, smul_smul, RingHom.id_apply]
        congr 2; ring
      left_inv x := by
        have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
        have hin : ⟪w, x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ = -⟪w, x⟫_ℝ := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ hw2]
          ring
        dsimp only
        rw [hin, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]
      right_inv x := by
        have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
        have hin : ⟪w, x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ = -⟪w, x⟫_ℝ := by
          rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            div_mul_cancel₀ _ hw2]
          ring
        dsimp only
        rw [hin, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel] }
  norm_map' x := by
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    dsimp
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm x w]
    field_simp [hw2]
    ring

private lemma inner_e2_eq_ofLp_two (x : Space3) :
    ⟪EuclideanSpace.basisFun (Fin 3) ℝ 2, x⟫_ℝ = x.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [EuclideanSpace.basisFun_apply]

private lemma exists_isometry_ofLp_two_eq_inner {a : Space3} (ha : ‖a‖ = 1) :
    ∃ U : Space3 ≃ₗᵢ[ℝ] Space3, ∀ x : Space3, (U x).ofLp 2 = ⟪a, x⟫_ℝ := by
  let e2 := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have he2 : ‖e2‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2
  by_cases hae : a = e2
  · refine ⟨LinearIsometryEquiv.refl ℝ Space3, fun x ↦ ?_⟩
    subst hae
    exact (inner_e2_eq_ofLp_two x).symm
  · let w := a - e2
    have hw : w ≠ 0 := sub_ne_zero.mpr hae
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 - ⟪a, e2⟫_ℝ) := by
      dsimp only [w]
      rw [norm_sub_sq_real, ha, he2]
      ring
    have hwe2 : ⟪e2, w⟫_ℝ = -(‖w‖ ^ 2 / 2) := by
      change ⟪e2, a - e2⟫_ℝ = -(‖w‖ ^ 2 / 2)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he2, hw_sq, real_inner_comm]
      ring
    refine ⟨householderEquiv hw, fun x ↦ ?_⟩
    rw [← inner_e2_eq_ofLp_two]
    change ⟪e2, x - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) • w⟫_ℝ = ⟪a, x⟫_ℝ
    rw [inner_sub_right, real_inner_smul_right, hwe2]
    have hid : ⟪e2, x⟫_ℝ - (2 * ⟪w, x⟫_ℝ / ‖w‖ ^ 2) * -(‖w‖ ^ 2 / 2) = ⟪e2, x⟫_ℝ + ⟪w, x⟫_ℝ := by
      field_simp [hw2]; ring
    rw [hid]
    dsimp only [w]
    rw [inner_sub_left]
    ring

private noncomputable def flipYZ : Space3 ≃ₗᵢ[ℝ] Space3 where
  toLinearEquiv :=
    { toFun v := WithLp.toLp 2 ![v.ofLp 0, -v.ofLp 1, -v.ofLp 2]
      invFun v := WithLp.toLp 2 ![v.ofLp 0, -v.ofLp 1, -v.ofLp 2]
      map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
      map_smul' c u := by ext i; fin_cases i <;> simp
      left_inv v := by ext i; fin_cases i <;> simp
      right_inv v := by ext i; fin_cases i <;> simp }
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    dsimp
    simp [sq_abs]

private lemma flipYZ_ofLp_zero (v : Space3) : (flipYZ v).ofLp 0 = v.ofLp 0 := rfl

private lemma flipYZ_ofLp_one (v : Space3) : (flipYZ v).ofLp 1 = -v.ofLp 1 := rfl

private lemma flipYZ_ofLp_two (v : Space3) : (flipYZ v).ofLp 2 = -v.ofLp 2 := rfl

private lemma rot120_flipYZ (v : Space3) : rot120 (flipYZ v) = flipYZ (rot120.symm v) := by
  have hsymm : rot120.symm v = rot120 (rot120 v) := by
    apply rot120.injective
    rw [rot120.apply_symm_apply, rot120_pow_three]
  rw [hsymm]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  fin_cases i
  · change (rot120 (flipYZ v)).ofLp 0 = (flipYZ (rot120 (rot120 v))).ofLp 0
    have h0 : (flipYZ v).ofLp 0 = v.ofLp 0 := rfl
    have h1 : (flipYZ v).ofLp 1 = -v.ofLp 1 := rfl
    have h2 : (flipYZ (rot120 (rot120 v))).ofLp 0 = (rot120 (rot120 v)).ofLp 0 := rfl
    rw [rot120_ofLp_zero, h0, h1, h2, rot120_ofLp_zero, rot120_ofLp_zero, rot120_ofLp_one]
    ring_nf
    simp [hsq]
    ring
  · change (rot120 (flipYZ v)).ofLp 1 = (flipYZ (rot120 (rot120 v))).ofLp 1
    have h0 : (flipYZ v).ofLp 0 = v.ofLp 0 := rfl
    have h1 : (flipYZ v).ofLp 1 = -v.ofLp 1 := rfl
    have h2 : (flipYZ (rot120 (rot120 v))).ofLp 1 = -(rot120 (rot120 v)).ofLp 1 := rfl
    rw [rot120_ofLp_one, h0, h1, h2, rot120_ofLp_one, rot120_ofLp_zero, rot120_ofLp_one]
    ring_nf
    simp [hsq]
    ring
  · change (rot120 (flipYZ v)).ofLp 2 = (flipYZ (rot120 (rot120 v))).ofLp 2
    have h2L : (flipYZ v).ofLp 2 = -v.ofLp 2 := rfl
    have h2R : (flipYZ (rot120 (rot120 v))).ofLp 2 = -(rot120 (rot120 v)).ofLp 2 := rfl
    rw [rot120_ofLp_two, h2L, h2R, rot120_ofLp_two, rot120_ofLp_two]

private lemma isThreeBodyPairSolution_comp_equiv (U : Space3 ≃ₗᵢ[ℝ] Space3)
    {n : ℝ} {m : Fin 3 → ℝ} {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hI : IsOpen I)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I) :
    IsThreeBodyPairSolution n m (fun t ↦ U (q12 t)) (fun t ↦ U (q23 t)) (fun t ↦ U (q31 t)) I := by
  have hsingle : ∀ (q : ℝ → Space3), (∀ t ∈ I, q t ≠ 0 ∧ DifferentiableAt ℝ q t) →
      ∀ t ∈ I, ∀ rhs : Space3, HasDerivAt (deriv q) rhs t →
        HasDerivAt (deriv (fun s ↦ U (q s))) (U rhs) t := by
    intro q hq t ht rhs hode
    have hev : deriv (fun s ↦ U (q s)) =ᶠ[𝓝 t] fun s ↦ U (deriv q s) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact (U.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (hq s hs).2.hasDerivAt).deriv
    exact (U.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      hode).congr_of_eventuallyEq hev
  rw [isThreeBodyPairSolution_iff] at hsol ⊢
  intro t ht
  obtain ⟨hq12_ne, hq23_ne, hq31_ne, htri, hd12, hd23, hd31, hode12, hode23, hode31⟩ := hsol t ht
  have hphi : threeBodyPhi n m (U (q12 t)) (U (q23 t)) (U (q31 t)) =
      U (threeBodyPhi n m (q12 t) (q23 t) (q31 t)) := by
    simp only [threeBodyPhi_def, U.norm_map, map_smul, map_add]
  have hode12' := hsingle q12 (fun s hs ↦ ⟨(hsol s hs).1, (hsol s hs).2.2.2.2.1⟩) t ht _ hode12
  have hode23' := hsingle q23 (fun s hs ↦ ⟨(hsol s hs).2.1, (hsol s hs).2.2.2.2.2.1⟩) t ht _ hode23
  have hode31' :=
    hsingle q31 (fun s hs ↦ ⟨(hsol s hs).2.2.1, (hsol s hs).2.2.2.2.2.2.1⟩) t ht _ hode31
  rw [map_add, map_smul, map_smul, ← U.norm_map (q12 t), ← hphi] at hode12'
  rw [map_add, map_smul, map_smul, ← U.norm_map (q23 t), ← hphi] at hode23'
  rw [map_add, map_smul, map_smul, ← U.norm_map (q31 t), ← hphi] at hode31'
  refine ⟨fun h ↦ hq12_ne (U.injective (by simpa using h)),
    fun h ↦ hq23_ne (U.injective (by simpa using h)),
    fun h ↦ hq31_ne (U.injective (by simpa using h)),
    by rw [← map_add, ← map_add, htri, map_zero],
    U.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hd12,
    U.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hd23,
    U.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hd31,
    hode12', hode23', hode31'⟩

private lemma second_order_linear_zero_on_Icc_right {f : ℝ → ℝ} {ω : ℝ → ℝ} {a b C : ℝ}
    (hC : 0 ≤ C)
    (hf1 : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf2 : ∀ t ∈ Set.Icc a b, HasDerivAt (deriv f) (-(ω t) * f t) t)
    (hω : ∀ t ∈ Set.Icc a b, |ω t| ≤ C)
    (hfa : f a = 0) (hf'a : deriv f a = 0) :
    ∀ t ∈ Set.Icc a b, f t = 0 := by
  let u : ℝ → ℝ × ℝ := fun t ↦ (f t, deriv f t)
  let u' : ℝ → ℝ × ℝ := fun t ↦ (deriv f t, -(ω t) * f t)
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    ContinuousOn.prodMk (fun t ht ↦ (hf1 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf2 t ht).continuousAt.continuousWithinAt)
  have hu' : ∀ t ∈ Set.Ico a b, HasDerivWithinAt u (u' t) (Set.Ici t) t := fun t ht ↦
    ((hf1 t (Set.Ico_subset_Icc_self ht)).hasDerivAt.prodMk
      (hf2 t (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico a b, ‖u' t‖ ≤ max 1 C * ‖u t‖ := by
    intro t ht
    have hωt : |ω t| ≤ C := hω t (Set.Ico_subset_Icc_self ht)
    have hu_nn : 0 ≤ ‖u t‖ := norm_nonneg _
    have h1 : ‖deriv f t‖ ≤ max 1 C * ‖u t‖ := by
      calc
        ‖deriv f t‖ ≤ 1 * max ‖f t‖ ‖deriv f t‖ := by
          rw [one_mul]; exact le_max_right _ _
        _ ≤ max 1 C * ‖u t‖ := mul_le_mul (le_max_left 1 C) le_rfl hu_nn (by positivity)
    have h2 : ‖-(ω t) * f t‖ ≤ max 1 C * ‖u t‖ := by
      calc
        ‖-(ω t) * f t‖ = |ω t| * ‖f t‖ := by
          rw [Real.norm_eq_abs, abs_mul, abs_neg, Real.norm_eq_abs]
        _ ≤ C * max ‖f t‖ ‖deriv f t‖ :=
          mul_le_mul hωt (le_max_left _ _) (norm_nonneg _) hC
        _ ≤ max 1 C * ‖u t‖ := mul_le_mul (le_max_right 1 C) le_rfl hu_nn (by positivity)
    exact max_le h1 h2
  intro t ht
  have hu0_init : u a = 0 := Prod.ext hfa hf'a
  have hgr := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (K := max 1 C) hu_cont hu' hu0_init hbound t ht
  exact (Prod.ext_iff.mp hgr).1

private lemma second_order_linear_zero_on {f ω : ℝ → ℝ} {I : Set ℝ}
    (hIc : I.OrdConnected) (hIo : IsOpen I)
    (hf1 : ∀ t ∈ I, DifferentiableAt ℝ f t)
    (hf2 : ∀ t ∈ I, HasDerivAt (deriv f) (-(ω t) * f t) t)
    (hω_cont : ContinuousOn ω I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hf₀ : f t₀ = 0) (hf'₀ : deriv f t₀ = 0) :
    ∀ t ∈ I, f t = 0 := by
  have hlin_deriv : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ 2 * t₀ - x) (-1) r := by
    intro r
    have h := (hasDerivAt_const r (2 * t₀)).sub (hasDerivAt_id r)
    exact h.congr_deriv (by ring)
  intro t ht
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hsub : Set.Icc t t₀ ⊆ I := hIc.out ht ht₀
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hω_cont.mono hsub)
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    let g : ℝ → ℝ := fun s ↦ f (2 * t₀ - s)
    let ω' : ℝ → ℝ := fun s ↦ ω (2 * t₀ - s)
    have hmap : ∀ s ∈ Set.Icc t₀ (2 * t₀ - t), 2 * t₀ - s ∈ Set.Icc t t₀ := fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hg1 : ∀ s ∈ Set.Icc t₀ (2 * t₀ - t), DifferentiableAt ℝ g s := fun s hs ↦
      (hf1 _ (hsub (hmap s hs))).comp s (hlin_deriv s).differentiableAt
    have hg2 : ∀ s ∈ Set.Icc t₀ (2 * t₀ - t), HasDerivAt (deriv g) (-(ω' s) * g s) s := by
      intro s hs
      have hsI : 2 * t₀ - s ∈ I := hsub (hmap s hs)
      have hev : deriv g =ᶠ[𝓝 s] fun r ↦ -deriv f (2 * t₀ - r) := by
        have hopen : IsOpen {r : ℝ | 2 * t₀ - r ∈ I} :=
          hIo.preimage (continuous_const.sub continuous_id)
        filter_upwards [hopen.mem_nhds hsI] with r hr
        have hdr : HasDerivAt g (deriv f (2 * t₀ - r) * (-1)) r :=
          (hf1 _ hr).hasDerivAt.comp r (hlin_deriv r)
        simpa [g] using hdr.deriv
      have hd2 := ((hf2 _ hsI).comp s (hlin_deriv s)).neg.congr_of_eventuallyEq hev
      convert hd2 using 1
      ring
    have hω' : ∀ s ∈ Set.Icc t₀ (2 * t₀ - t), |ω' s| ≤ max C 0 := fun s hs ↦ by
      simpa only [Real.norm_eq_abs] using (hC _ (hmap s hs)).trans (le_max_left _ _)
    have hg0 : g t₀ = 0 := by simp [g, show 2 * t₀ - t₀ = t₀ by ring, hf₀]
    have hg'0 : deriv g t₀ = 0 := by
      have hd : HasDerivAt g (deriv f t₀ * (-1)) t₀ :=
        (hf1 t₀ ht₀).hasDerivAt.comp_of_eq t₀ (hlin_deriv t₀) (by ring)
      rw [hf'₀, zero_mul] at hd
      exact hd.deriv
    have hres := second_order_linear_zero_on_Icc_right hC0 hg1 hg2 hω' hg0 hg'0 (2 * t₀ - t)
      ⟨by linarith, le_rfl⟩
    simpa [g] using hres
  · exact hf₀
  · have hsub : Set.Icc t₀ t ⊆ I := hIc.out ht₀ ht
    obtain ⟨C, hC⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hω_cont.mono hsub)
    exact second_order_linear_zero_on_Icc_right (le_max_right C 0)
      (fun s hs ↦ hf1 s (hsub hs)) (fun s hs ↦ hf2 s (hsub hs))
      (fun s hs ↦ by simpa only [Real.norm_eq_abs] using (hC s hs).trans (le_max_left C 0))
      hf₀ hf'₀ t ⟨le_of_lt hgt, le_rfl⟩

/-- **Global equilateral propagation on an interval**: along `IsThreeBodyPairSolution` on an open
`OrdConnected` set `I` with $n > 0$ and positive masses, if all three pair angular momenta are
constant on `I` and the triangle is non-collinear at a single time `t₀ ∈ I`, then non-collinearity,
equilateral distances, and $\boldsymbol{\phi} = 0$ propagate to **all** $t \in I$, and all three
pair curves satisfy the decoupled two-body equation `IsTwoBodyPairCurve` on `I`. -/
theorem equilateral_on_of_noncollinear_pairAngMom_const {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ k, 0 < m k) {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hIo : IsOpen I)
    (hIc : I.OrdConnected) (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (h01 : ∃ L₁, ∀ s ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 s) (deriv q12 s) = L₁)
    (h12 : ∃ L₂, ∀ s ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 s) (deriv q23 s) = L₂)
    (h20 : ∃ L₃, ∀ s ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 s) (deriv q31 s) = L₃)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hnc : InnerProductGeometry.cross3 (q12 t₀) (q23 t₀) ≠ 0) :
    (∀ t ∈ I, InnerProductGeometry.cross3 (q12 t) (q23 t) ≠ 0) ∧
      (∀ t ∈ I, ‖q23 t‖ = ‖q31 t‖ ∧ ‖q31 t‖ = ‖q12 t‖) ∧
      (∀ t ∈ I, threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0) ∧
      IsTwoBodyPairCurve n (Dynamics.totalMass m) q12 I ∧
      IsTwoBodyPairCurve n (Dynamics.totalMass m) q23 I ∧
      IsTwoBodyPairCurve n (Dynamics.totalMass m) q31 I := by
  have hsol' := isThreeBodyPairSolution_iff.mp hsol
  have hcont12 : ContinuousOn q12 I := fun t ht ↦
    (hsol' t ht).2.2.2.2.1.continuousAt.continuousWithinAt
  have hcont23 : ContinuousOn q23 I := fun t ht ↦
    (hsol' t ht).2.2.2.2.2.1.continuousAt.continuousWithinAt
  let U : Set ℝ := {t ∈ I | InnerProductGeometry.cross3 (q12 t) (q23 t) ≠ 0}
  have hnorm_eq : ∀ t ∈ U,
      ‖InnerProductGeometry.cross3 (q12 t) (q23 t)‖ ^ 2 = (3 / 4 : ℝ) * ‖q12 t‖ ^ 4 := by
    intro t ht
    obtain ⟨⟨h23, h31⟩, _⟩ :=
      equilateral_of_noncollinear_pairAngMom_const hn hm hIo hIc hsol h01 h12 h20 ht.1 ht.2
    obtain ⟨_, _, _, htri, _⟩ := hsol' t ht.1
    have hq31_eq : q31 t = -(q12 t + q23 t) := eq_neg_of_add_eq_zero_right htri
    have hsum_sq : ‖q12 t + q23 t‖ ^ 2 = ‖q12 t‖ ^ 2 := by
      rw [← norm_neg (q12 t + q23 t), ← hq31_eq, h31]
    rw [norm_add_sq_real, h23.trans h31] at hsum_sq
    have hinner : ⟪q12 t, q23 t⟫_ℝ = -(1 / 2 : ℝ) * ‖q12 t‖ ^ 2 := by linarith
    rw [InnerProductGeometry.norm_cross3_sq, h23.trans h31, hinner]
    ring
  have hcross_cont : ContinuousOn (fun t ↦ InnerProductGeometry.cross3 (q12 t) (q23 t)) I := by
    intro t ht
    have h1 : ContinuousWithinAt (fun s ↦ (q12 s).ofLp) I t :=
      (PiLp.continuous_ofLp 2 _).continuousAt.comp_continuousWithinAt (hcont12 t ht)
    have h2 : ContinuousWithinAt (fun s ↦ (q23 s).ofLp) I t :=
      (PiLp.continuous_ofLp 2 _).continuousAt.comp_continuousWithinAt (hcont23 t ht)
    have hpi : ∀ f g : ℝ → Fin 3 → ℝ, ContinuousWithinAt f I t → ContinuousWithinAt g I t →
        ContinuousWithinAt (fun s ↦ f s ⨯₃ g s) I t := by
      intro f g hf hg
      rw [continuousWithinAt_pi]
      intro i
      fin_cases i
      · exact ((continuousWithinAt_pi.mp hf 1).mul (continuousWithinAt_pi.mp hg 2)).sub
          ((continuousWithinAt_pi.mp hf 2).mul (continuousWithinAt_pi.mp hg 1))
      · exact ((continuousWithinAt_pi.mp hf 2).mul (continuousWithinAt_pi.mp hg 0)).sub
          ((continuousWithinAt_pi.mp hf 0).mul (continuousWithinAt_pi.mp hg 2))
      · exact ((continuousWithinAt_pi.mp hf 0).mul (continuousWithinAt_pi.mp hg 1)).sub
          ((continuousWithinAt_pi.mp hf 1).mul (continuousWithinAt_pi.mp hg 0))
    have hcross_eq : (fun s ↦ InnerProductGeometry.cross3 (q12 s) (q23 s)) =
        fun s ↦ WithLp.toLp 2 ((q12 s).ofLp ⨯₃ (q23 s).ofLp) := by
      ext s i
      rw [InnerProductGeometry.cross3_def]
    rw [hcross_eq]
    exact (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.continuous.continuousAt
      |>.comp_continuousWithinAt (hpi _ _ h1 h2)
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hca : ContinuousAt (fun s ↦ InnerProductGeometry.cross3 (q12 s) (q23 s)) t :=
      (hcross_cont t ht.1).continuousAt (hIo.mem_nhds ht.1)
    have hne_nhds : {s : ℝ | InnerProductGeometry.cross3 (q12 s) (q23 s) ≠ 0} ∈ 𝓝 t :=
      hca.preimage_mem_nhds (isOpen_ne.mem_nhds ht.2)
    exact Filter.inter_mem (hIo.mem_nhds ht.1) hne_nhds
  let V : Set ℝ := {t ∈ I | InnerProductGeometry.cross3 (q12 t) (q23 t) = 0 ∧ t ∉ U}
  have hV_eq : V = {t ∈ I | InnerProductGeometry.cross3 (q12 t) (q23 t) = 0} := by
    ext t
    simp only [V, U, Set.mem_ofPred_eq, not_and, not_not]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun _ ↦ h2⟩⟩
  have hUV_sub : I ⊆ U ∪ V := by
    intro t ht
    rw [hV_eq]
    by_cases hc : InnerProductGeometry.cross3 (q12 t) (q23 t) = 0
    · exact Or.inr ⟨ht, hc⟩
    · exact Or.inl ⟨ht, hc⟩
  have hUV_disj : Disjoint U V := by
    rw [Set.disjoint_left, hV_eq]
    intro t htU htV
    exact htU.2 htV.2
  have hV_open : IsOpen V := by
    rw [hV_eq, isOpen_iff_mem_nhds]
    intro t ⟨htI, hct⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hIo t htI
    have hq12_ne : q12 t ≠ 0 := (hsol' t htI).1
    have hgap : (3 / 4 : ℝ) * ‖q12 t‖ ^ 4 > 0 := by
      have : 0 < ‖q12 t‖ := norm_pos_iff.mpr hq12_ne
      positivity
    have hcont_diff : ContinuousAt
        (fun s ↦ ‖InnerProductGeometry.cross3 (q12 s) (q23 s)‖ ^ 2 - (3 / 4 : ℝ) * ‖q12 s‖ ^ 4)
        t := by
      have hc1 : ContinuousAt (fun s ↦ InnerProductGeometry.cross3 (q12 s) (q23 s)) t :=
        (hcross_cont t htI).continuousAt (hIo.mem_nhds htI)
      have hc2 : ContinuousAt q12 t := (hcont12 t htI).continuousAt (hIo.mem_nhds htI)
      exact ((hc1.norm.pow 2).sub ((hc2.norm.pow 4).const_mul (3 / 4 : ℝ)))
    have hval_t :
        ‖InnerProductGeometry.cross3 (q12 t) (q23 t)‖ ^ 2 - (3 / 4 : ℝ) * ‖q12 t‖ ^ 4 < 0 := by
      rw [hct, norm_zero, zero_pow two_ne_zero, zero_sub]
      linarith
    have hlt_nhds :
        {s : ℝ |
          ‖InnerProductGeometry.cross3 (q12 s) (q23 s)‖ ^ 2 - (3 / 4 : ℝ) * ‖q12 s‖ ^ 4 < 0} ∈
          𝓝 t :=
      hcont_diff.preimage_mem_nhds (isOpen_Iio.mem_nhds hval_t)
    have hmem : I ∩ {s : ℝ |
        ‖InnerProductGeometry.cross3 (q12 s) (q23 s)‖ ^ 2 - (3 / 4 : ℝ) * ‖q12 s‖ ^ 4 < 0} ∈
        𝓝 t :=
      Filter.inter_mem (hIo.mem_nhds htI) hlt_nhds
    refine Filter.mem_of_superset hmem fun s ⟨hsI, hslt⟩ ↦ ⟨hsI, ?_⟩
    by_contra hne
    have heq := hnorm_eq s ⟨hsI, hne⟩
    have hslt' : ‖InnerProductGeometry.cross3 (q12 s) (q23 s)‖ ^ 2 < (3 / 4 : ℝ) * ‖q12 s‖ ^ 4 :=
      sub_neg.mp hslt
    linarith
  have hI_sub_U : I ⊆ U := hIc.isPreconnected.subset_left_of_subset_union hU_open hV_open hUV_disj
    hUV_sub ⟨t₀, ht₀, ht₀, hnc⟩
  have hall_nc : ∀ t ∈ I, InnerProductGeometry.cross3 (q12 t) (q23 t) ≠ 0 :=
    fun t ht ↦ (hI_sub_U ht).2
  have hall_eq : ∀ t ∈ I, ‖q23 t‖ = ‖q31 t‖ ∧ ‖q31 t‖ = ‖q12 t‖ := fun t ht ↦
    (equilateral_of_noncollinear_pairAngMom_const hn hm hIo hIc hsol h01 h12 h20 ht
      (hall_nc t ht)).1
  have hall_phi : ∀ t ∈ I, threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 := fun t ht ↦
    (equilateral_of_noncollinear_pairAngMom_const hn hm hIo hIc hsol h01 h12 h20 ht
      (hall_nc t ht)).2.1
  refine ⟨hall_nc, hall_eq, hall_phi, ?_, ?_, ?_⟩
  · rw [isTwoBodyPairCurve_iff]
    intro t ht
    obtain ⟨hq12_ne, _, _, _, hd12, _⟩ := hsol' t ht
    exact ⟨hq12_ne, hd12, (equilateral_of_noncollinear_pairAngMom_const hn hm hIo hIc hsol h01
      h12 h20 ht (hall_nc t ht)).2.2.1⟩
  · rw [isTwoBodyPairCurve_iff]
    intro t ht
    obtain ⟨_, hq23_ne, _, _, _, hd23, _⟩ := hsol' t ht
    exact ⟨hq23_ne, hd23, (equilateral_of_noncollinear_pairAngMom_const hn hm hIo hIc hsol h01
      h12 h20 ht (hall_nc t ht)).2.2.2.1⟩
  · rw [isTwoBodyPairCurve_iff]
    intro t ht
    obtain ⟨_, _, hq31_ne, _, _, _, hd31, _⟩ := hsol' t ht
    exact ⟨hq31_ne, hd31, (equilateral_of_noncollinear_pairAngMom_const hn hm hIo hIc hsol h01
      h12 h20 ht (hall_nc t ht)).2.2.2.2⟩

/-- **Global $O(3)$-normalized `rot120` representation**: under the hypotheses of
`equilateral_on_of_noncollinear_pairAngMom_const`, there exists a linear isometry equivalence
$U : \mathbb{R}^3 \simeq_{\ell i} \mathbb{R}^3$ placing $\mathbf{q}_{12}(t)$ in the $xy$-plane
for all $t \in I$ such that $\mathbf{q}_{23}(t) = (U^{-1} \mathfrak{R} U)\mathbf{q}_{12}(t)$ and
$\mathbf{q}_{31}(t) = (U^{-1} \mathfrak{R} U)\mathbf{q}_{23}(t)$ on all of $I$. -/
theorem equilateral_rot120_representation_of_noncollinear_pairAngMom_const
    {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ k, 0 < m k)
    {q12 q23 q31 : ℝ → Space3} {I : Set ℝ} (hIo : IsOpen I) (hIc : I.OrdConnected)
    (hsol : IsThreeBodyPairSolution n m q12 q23 q31 I)
    (h01 : ∃ L₁, ∀ s ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 s) (deriv q12 s) = L₁)
    (h12 : ∃ L₂, ∀ s ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 s) (deriv q23 s) = L₂)
    (h20 : ∃ L₃, ∀ s ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 s) (deriv q31 s) = L₃)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hnc : InnerProductGeometry.cross3 (q12 t₀) (q23 t₀) ≠ 0) :
    ∃ U : Space3 ≃ₗᵢ[ℝ] Space3,
      (∀ t ∈ I, (U (q12 t)).ofLp 2 = 0) ∧
        ∀ t ∈ I,
          q23 t = (U.trans (rot120.trans U.symm)) (q12 t) ∧
            q31 t = (U.trans (rot120.trans U.symm)) (q23 t) := by
  obtain ⟨hall_nc, hall_eq, hall_phi, h12_2b, h23_2b, h31_2b⟩ :=
    equilateral_on_of_noncollinear_pairAngMom_const hn hm hIo hIc hsol h01 h12 h20 ht₀ hnc
  have hsol' := isThreeBodyPairSolution_iff.mp hsol
  let c0 := InnerProductGeometry.cross3 (q12 t₀) (q23 t₀)
  let e3' : Space3 := ‖c0‖⁻¹ • c0
  have he3'_norm : ‖e3'‖ = 1 := by
    simp only [e3', norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnc)
  have he3'_q12_0 : ⟪e3', q12 t₀⟫_ℝ = 0 := by
    dsimp only [e3', c0]
    rw [real_inner_smul_left, real_inner_comm, InnerProductGeometry.inner_self_cross3, mul_zero]
  have he3'_q23_0 : ⟪e3', q23 t₀⟫_ℝ = 0 := by
    dsimp only [e3', c0]
    rw [real_inner_smul_left, real_inner_comm, InnerProductGeometry.inner_cross3_self, mul_zero]
  let f12 : ℝ → ℝ := fun t ↦ ⟪e3', q12 t⟫_ℝ
  let f23 : ℝ → ℝ := fun t ↦ ⟪e3', q23 t⟫_ℝ
  let f31 : ℝ → ℝ := fun t ↦ ⟪e3', q31 t⟫_ℝ
  have htri_sum : ∀ t ∈ I, q12 t + q23 t + q31 t = 0 := fun t ht ↦ (hsol' t ht).2.2.2.1
  have hderiv_sum_0 : deriv q12 t₀ + deriv q23 t₀ + deriv q31 t₀ = 0 := by
    have hdsum : HasDerivAt (fun s ↦ q12 s + q23 s + q31 s)
        (deriv q12 t₀ + deriv q23 t₀ + deriv q31 t₀) t₀ :=
      ((hsol' t₀ ht₀).2.2.2.2.1.hasDerivAt.add (hsol' t₀ ht₀).2.2.2.2.2.1.hasDerivAt).add
        (hsol' t₀ ht₀).2.2.2.2.2.2.1.hasDerivAt
    have hev : (fun s ↦ q12 s + q23 s + q31 s) =ᶠ[𝓝 t₀] fun _ ↦ 0 := by
      filter_upwards [hIo.mem_nhds ht₀] with s hs
      exact htri_sum s hs
    exact (hasDerivAt_const t₀ (0 : Space3)).unique (hdsum.congr_of_eventuallyEq hev.symm) |>.symm
  have hnorm23_sq : ∀ t ∈ I, ‖q23 t‖ ^ 2 = ‖q12 t‖ ^ 2 := fun t ht ↦ by
    rw [(hall_eq t ht).1, (hall_eq t ht).2]
  have hnorm31_sq : ∀ t ∈ I, ‖q31 t‖ ^ 2 = ‖q12 t‖ ^ 2 := fun t ht ↦ by
    rw [(hall_eq t ht).2]
  have h_in_12_23 : ⟪q23 t₀, deriv q23 t₀⟫_ℝ = ⟪q12 t₀, deriv q12 t₀⟫_ℝ := by
    have hd1 := (hsol' t₀ ht₀).2.2.2.2.1.hasDerivAt.norm_sq
    have hd2 := (hsol' t₀ ht₀).2.2.2.2.2.1.hasDerivAt.norm_sq
    have hev : (fun s ↦ ‖q23 s‖ ^ 2) =ᶠ[𝓝 t₀] fun s ↦ ‖q12 s‖ ^ 2 := by
      filter_upwards [hIo.mem_nhds ht₀] with s hs
      exact hnorm23_sq s hs
    have heq := hd1.unique (hd2.congr_of_eventuallyEq hev.symm)
    linarith
  have h_in_12_31 : ⟪q31 t₀, deriv q31 t₀⟫_ℝ = ⟪q12 t₀, deriv q12 t₀⟫_ℝ := by
    have hd1 := (hsol' t₀ ht₀).2.2.2.2.1.hasDerivAt.norm_sq
    have hd3 := (hsol' t₀ ht₀).2.2.2.2.2.2.1.hasDerivAt.norm_sq
    have hev : (fun s ↦ ‖q31 s‖ ^ 2) =ᶠ[𝓝 t₀] fun s ↦ ‖q12 s‖ ^ 2 := by
      filter_upwards [hIo.mem_nhds ht₀] with s hs
      exact hnorm31_sq s hs
    have heq := hd1.unique (hd3.congr_of_eventuallyEq hev.symm)
    linarith
  have h_second_deriv_sq : ∀ (q : ℝ → Space3),
      (∀ s ∈ I, DifferentiableAt ℝ q s) →
      HasDerivAt (deriv q) (-(n * Dynamics.totalMass m / ‖q t₀‖ ^ (n + 2)) • q t₀) t₀ →
      HasDerivAt (fun s ↦ 2 * ⟪q s, deriv q s⟫_ℝ)
        (2 * (‖deriv q t₀‖ ^ 2 - n * Dynamics.totalMass m / ‖q t₀‖ ^ (n + 2) * ‖q t₀‖ ^ 2)) t₀ := by
    intro q hdiff hode
    have hin := (hdiff t₀ ht₀).hasDerivAt.inner ℝ hode
    have hin' := hin.const_mul (2 : ℝ)
    convert hin' using 1
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have h_d_in_12_23 :
      ‖deriv q23 t₀‖ ^ 2 = ‖deriv q12 t₀‖ ^ 2 := by
    have hd1 := h_second_deriv_sq q12 (fun s hs ↦ (hsol' s hs).2.2.2.2.1)
      ((isTwoBodyPairCurve_iff.mp h12_2b) t₀ ht₀).2.2
    have hd2 := h_second_deriv_sq q23 (fun s hs ↦ (hsol' s hs).2.2.2.2.2.1)
      ((isTwoBodyPairCurve_iff.mp h23_2b) t₀ ht₀).2.2
    have hev1 : (fun s ↦ 2 * ⟪q12 s, deriv q12 s⟫_ℝ) =ᶠ[𝓝 t₀] fun s ↦ 2 * ⟪q23 s,
      deriv q23 s⟫_ℝ := by
      have hev_sq : (fun s ↦ ‖q12 s‖ ^ 2) =ᶠ[𝓝 t₀] fun s ↦ ‖q23 s‖ ^ 2 := by
        filter_upwards [hIo.mem_nhds ht₀] with s hs
        exact (hnorm23_sq s hs).symm
      have hderiv_eq : ∀ᶠ s in 𝓝 t₀, deriv (fun u ↦ ‖q12 u‖ ^ 2) s =
          deriv (fun u ↦ ‖q23 u‖ ^ 2) s := by
        filter_upwards [hev_sq.eventuallyEq_nhds] with s hs
        exact Filter.EventuallyEq.deriv_eq hs
      filter_upwards [hIo.mem_nhds ht₀, hderiv_eq] with s hs hds
      rw [((hsol' s hs).2.2.2.2.1.hasDerivAt.norm_sq).deriv,
        ((hsol' s hs).2.2.2.2.2.1.hasDerivAt.norm_sq).deriv] at hds
      exact hds
    have heq := hd1.unique (hd2.congr_of_eventuallyEq hev1)
    rw [(hall_eq t₀ ht₀).1, (hall_eq t₀ ht₀).2] at heq
    linarith
  have h_d_in_12_31 :
      ‖deriv q31 t₀‖ ^ 2 = ‖deriv q12 t₀‖ ^ 2 := by
    have hd1 := h_second_deriv_sq q12 (fun s hs ↦ (hsol' s hs).2.2.2.2.1)
      ((isTwoBodyPairCurve_iff.mp h12_2b) t₀ ht₀).2.2
    have hd3 := h_second_deriv_sq q31 (fun s hs ↦ (hsol' s hs).2.2.2.2.2.2.1)
      ((isTwoBodyPairCurve_iff.mp h31_2b) t₀ ht₀).2.2
    have hev1 : (fun s ↦ 2 * ⟪q12 s, deriv q12 s⟫_ℝ) =ᶠ[𝓝 t₀] fun s ↦ 2 * ⟪q31 s,
      deriv q31 s⟫_ℝ := by
      have hev_sq : (fun s ↦ ‖q12 s‖ ^ 2) =ᶠ[𝓝 t₀] fun s ↦ ‖q31 s‖ ^ 2 := by
        filter_upwards [hIo.mem_nhds ht₀] with s hs
        exact (hnorm31_sq s hs).symm
      have hderiv_eq : ∀ᶠ s in 𝓝 t₀, deriv (fun u ↦ ‖q12 u‖ ^ 2) s =
          deriv (fun u ↦ ‖q31 u‖ ^ 2) s := by
        filter_upwards [hev_sq.eventuallyEq_nhds] with s hs
        exact Filter.EventuallyEq.deriv_eq hs
      filter_upwards [hIo.mem_nhds ht₀, hderiv_eq] with s hs hds
      rw [((hsol' s hs).2.2.2.2.1.hasDerivAt.norm_sq).deriv,
        ((hsol' s hs).2.2.2.2.2.2.1.hasDerivAt.norm_sq).deriv] at hds
      exact hds
    have heq := hd1.unique (hd3.congr_of_eventuallyEq hev1)
    rw [(hall_eq t₀ ht₀).2] at heq
    linarith
  let z1 := ⟪e3', deriv q12 t₀⟫_ℝ
  let z2 := ⟪e3', deriv q23 t₀⟫_ℝ
  let z3 := ⟪e3', deriv q31 t₀⟫_ℝ
  have hz_sum : z1 + z2 + z3 = 0 := by
    dsimp only [z1, z2, z3]
    rw [← inner_add_right, ← inner_add_right, hderiv_sum_0, inner_zero_right]
  have hz_eq : ∀ q v : Space3, ⟪c0, q⟫_ℝ = 0 →
      ‖InnerProductGeometry.cross3 c0 v‖ ^ 2 = ‖c0‖ ^ 2 * (‖v‖ ^ 2 - ⟪e3', v⟫_ℝ ^ 2) := by
    intro q v _
    rw [InnerProductGeometry.norm_cross3_sq]
    change ‖c0‖ ^ 2 * ‖v‖ ^ 2 - ⟪c0, v⟫_ℝ ^ 2 = ‖c0‖ ^ 2 * (‖v‖ ^ 2 - ⟪‖c0‖⁻¹ • c0, v⟫_ℝ ^ 2)
    rw [real_inner_smul_left]
    have hc0_ne : ‖c0‖ ≠ 0 := norm_ne_zero_iff.mpr hnc
    field_simp [hc0_ne]
  have hcross_12_23 : ‖InnerProductGeometry.cross3 c0 (deriv q23 t₀)‖ ^ 2 =
      ‖InnerProductGeometry.cross3 c0 (deriv q12 t₀)‖ ^ 2 := by
    have h1 : InnerProductGeometry.cross3 c0 (deriv q12 t₀) =
        ⟪q12 t₀, deriv q12 t₀⟫_ℝ • q23 t₀ - ⟪q23 t₀, deriv q12 t₀⟫_ℝ • q12 t₀ := by
      dsimp only [c0]
      rw [InnerProductGeometry.cross3_anticomm,
        InnerProductGeometry.cross3_cross3_right (deriv q12 t₀) (q12 t₀) (q23 t₀),
        neg_sub, real_inner_comm (deriv q12 t₀) (q12 t₀), real_inner_comm (deriv q12 t₀) (q23 t₀)]
    have h2 : InnerProductGeometry.cross3 c0 (deriv q23 t₀) =
        ⟪q12 t₀, deriv q23 t₀⟫_ℝ • q23 t₀ - ⟪q23 t₀, deriv q23 t₀⟫_ℝ • q12 t₀ := by
      dsimp only [c0]
      rw [InnerProductGeometry.cross3_anticomm,
        InnerProductGeometry.cross3_cross3_right (deriv q23 t₀) (q12 t₀) (q23 t₀),
        neg_sub, real_inner_comm (deriv q23 t₀) (q12 t₀), real_inner_comm (deriv q23 t₀) (q23 t₀)]
    have hsum12_23 : ⟪q23 t₀, deriv q12 t₀⟫_ℝ + ⟪q12 t₀, deriv q23 t₀⟫_ℝ =
        -⟪q12 t₀, deriv q12 t₀⟫_ℝ := by
      have hd : HasDerivAt (fun s ↦ ⟪q12 s, q23 s⟫_ℝ)
          (⟪q12 t₀, deriv q23 t₀⟫_ℝ + ⟪deriv q12 t₀, q23 t₀⟫_ℝ) t₀ :=
        (hsol' t₀ ht₀).2.2.2.2.1.hasDerivAt.inner ℝ (hsol' t₀ ht₀).2.2.2.2.2.1.hasDerivAt
      have hev : (fun s ↦ ⟪q12 s, q23 s⟫_ℝ) =ᶠ[𝓝 t₀] fun s ↦ -(1 / 2 : ℝ) * ‖q12 s‖ ^ 2 := by
        filter_upwards [hIo.mem_nhds ht₀] with s hs
        have hsum_sq : ‖q12 s + q23 s‖ ^ 2 = ‖q12 s‖ ^ 2 := by
          rw [← norm_neg (q12 s + q23 s), ← eq_neg_of_add_eq_zero_right (htri_sum s hs),
            (hall_eq s hs).2]
        rw [norm_add_sq_real, (hall_eq s hs).1.trans (hall_eq s hs).2] at hsum_sq
        linarith
      have hd' := (hsol' t₀ ht₀).2.2.2.2.1.hasDerivAt.norm_sq.const_mul (-(1 / 2 : ℝ))
      have heq := hd.unique (hd'.congr_of_eventuallyEq hev)
      have hcomm : ⟪deriv q12 t₀, q23 t₀⟫_ℝ = ⟪q23 t₀, deriv q12 t₀⟫_ℝ := real_inner_comm _ _
      linarith
    have hin12 : ⟪q12 t₀, q23 t₀⟫_ℝ = -(1 / 2 : ℝ) * ‖q12 t₀‖ ^ 2 := by
      have hsum_sq : ‖q12 t₀ + q23 t₀‖ ^ 2 = ‖q12 t₀‖ ^ 2 := by
        rw [← norm_neg (q12 t₀ + q23 t₀), ← eq_neg_of_add_eq_zero_right (htri_sum t₀ ht₀),
          (hall_eq t₀ ht₀).2]
      rw [norm_add_sq_real, (hall_eq t₀ ht₀).1.trans (hall_eq t₀ ht₀).2] at hsum_sq
      linarith
    have hin12' : ⟪q23 t₀, q12 t₀⟫_ℝ = -(1 / 2 : ℝ) * ‖q12 t₀‖ ^ 2 := by
      rw [real_inner_comm]
      exact hin12
    have hd23_eq : ⟪q12 t₀, deriv q23 t₀⟫_ℝ =
        -⟪q12 t₀, deriv q12 t₀⟫_ℝ - ⟪q23 t₀, deriv q12 t₀⟫_ℝ := by linarith
    rw [h1, h2, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      (hall_eq t₀ ht₀).1.trans (hall_eq t₀ ht₀).2, h_in_12_23, hd23_eq, hin12']
    ring
  have hcross_12_31 : ‖InnerProductGeometry.cross3 c0 (deriv q31 t₀)‖ ^ 2 =
      ‖InnerProductGeometry.cross3 c0 (deriv q12 t₀)‖ ^ 2 := by
    have hc0_eq : c0 = InnerProductGeometry.cross3 (q31 t₀) (q12 t₀) :=
      (cross3_q31_q12_of_add_eq_zero (htri_sum t₀ ht₀)).symm
    have h1 : InnerProductGeometry.cross3 c0 (deriv q12 t₀) =
        ⟪q31 t₀, deriv q12 t₀⟫_ℝ • q12 t₀ - ⟪q12 t₀, deriv q12 t₀⟫_ℝ • q31 t₀ := by
      rw [hc0_eq, InnerProductGeometry.cross3_anticomm,
        InnerProductGeometry.cross3_cross3_right (deriv q12 t₀) (q31 t₀) (q12 t₀),
        neg_sub, real_inner_comm (deriv q12 t₀) (q31 t₀), real_inner_comm (deriv q12 t₀) (q12 t₀)]
    have h3 : InnerProductGeometry.cross3 c0 (deriv q31 t₀) =
        ⟪q31 t₀, deriv q31 t₀⟫_ℝ • q12 t₀ - ⟪q12 t₀, deriv q31 t₀⟫_ℝ • q31 t₀ := by
      rw [hc0_eq, InnerProductGeometry.cross3_anticomm,
        InnerProductGeometry.cross3_cross3_right (deriv q31 t₀) (q31 t₀) (q12 t₀),
        neg_sub, real_inner_comm (deriv q31 t₀) (q31 t₀), real_inner_comm (deriv q31 t₀) (q12 t₀)]
    have hsum31 : ⟪q31 t₀, deriv q12 t₀⟫_ℝ + ⟪q12 t₀, deriv q31 t₀⟫_ℝ =
        -⟪q12 t₀, deriv q12 t₀⟫_ℝ := by
      have htri_d : ⟪q23 t₀, deriv q23 t₀⟫_ℝ =
          ⟪-(q12 t₀ + q31 t₀), -(deriv q12 t₀ + deriv q31 t₀)⟫_ℝ := by
        have hq23 : q23 t₀ = -(q12 t₀ + q31 t₀) := by
          rw [show -(q12 t₀ + q31 t₀) = q23 t₀ - (q12 t₀ + q23 t₀ + q31 t₀) by abel,
            htri_sum t₀ ht₀, sub_zero]
        have hd23 : deriv q23 t₀ = -(deriv q12 t₀ + deriv q31 t₀) := by
          rw [show -(deriv q12 t₀ + deriv q31 t₀) =
            deriv q23 t₀ - (deriv q12 t₀ + deriv q23 t₀ + deriv q31 t₀) by abel,
            hderiv_sum_0, sub_zero]
        rw [hq23, hd23]
      rw [inner_neg_neg, inner_add_left, inner_add_right, inner_add_right,
        h_in_12_23, h_in_12_31] at htri_d
      have hcomm : ⟪q31 t₀, deriv q12 t₀⟫_ℝ = ⟪deriv q12 t₀, q31 t₀⟫_ℝ := real_inner_comm _ _
      linarith
    have hin31 : ⟪q12 t₀, q31 t₀⟫_ℝ = -(1 / 2 : ℝ) * ‖q12 t₀‖ ^ 2 := by
      have hsum_sq : ‖q31 t₀ + q12 t₀‖ ^ 2 = ‖q12 t₀‖ ^ 2 := by
        have hq23 : q23 t₀ = -(q31 t₀ + q12 t₀) := by
          rw [show -(q31 t₀ + q12 t₀) = q23 t₀ - (q12 t₀ + q23 t₀ + q31 t₀) by abel,
            htri_sum t₀ ht₀, sub_zero]
        rw [← norm_neg (q31 t₀ + q12 t₀), ← hq23, (hall_eq t₀ ht₀).1, (hall_eq t₀ ht₀).2]
      rw [norm_add_sq_real, (hall_eq t₀ ht₀).2] at hsum_sq
      have hcomm : ⟪q31 t₀, q12 t₀⟫_ℝ = ⟪q12 t₀, q31 t₀⟫_ℝ := real_inner_comm _ _
      linarith
    have hd31_eq : ⟪q12 t₀, deriv q31 t₀⟫_ℝ =
        -⟪q12 t₀, deriv q12 t₀⟫_ℝ - ⟪q31 t₀, deriv q12 t₀⟫_ℝ := by linarith
    rw [h1, h3, norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      (hall_eq t₀ ht₀).2, h_in_12_31, hd31_eq, hin31]
    ring
  have hc0_sq_ne : ‖c0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hnc)
  have hz2_sq : z2 ^ 2 = z1 ^ 2 := by
    have h1 := hz_eq (q12 t₀) (deriv q12 t₀)
      (by rw [real_inner_comm]; exact InnerProductGeometry.inner_self_cross3 _ _)
    have h2 := hz_eq (q23 t₀) (deriv q23 t₀)
      (by rw [real_inner_comm]; exact InnerProductGeometry.inner_cross3_self _ _)
    rw [hcross_12_23, h1, h_d_in_12_23] at h2
    have hsub := mul_left_cancel₀ hc0_sq_ne h2
    linarith
  have hz3_sq : z3 ^ 2 = z1 ^ 2 := by
    have h1 := hz_eq (q12 t₀) (deriv q12 t₀)
      (by rw [real_inner_comm]; exact InnerProductGeometry.inner_self_cross3 _ _)
    have h3 := hz_eq (q31 t₀) (deriv q31 t₀) (by
      change ⟪InnerProductGeometry.cross3 (q12 t₀) (q23 t₀), q31 t₀⟫_ℝ = 0
      rw [real_inner_comm, ← cross3_q31_q12_of_add_eq_zero (htri_sum t₀ ht₀)]
      exact InnerProductGeometry.inner_self_cross3 _ _)
    rw [hcross_12_31, h1, h_d_in_12_31] at h3
    have hsub := mul_left_cancel₀ hc0_sq_ne h3
    linarith
  have hz1_0 : z1 = 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2_sq with h2 | h2
    · have h3 : z3 = -2 * z1 := by linarith
      rw [h3] at hz3_sq
      exact sq_eq_zero_iff.mp (by linarith)
    · have h3 : z3 = 0 := by linarith
      rw [h3] at hz3_sq
      exact sq_eq_zero_iff.mp (by linarith)
  have hz2_0 : z2 = 0 := by
    have h2 : z2 ^ 2 = 0 := by rw [hz2_sq, hz1_0]; ring
    exact sq_eq_zero_iff.mp h2
  let ω : ℝ → ℝ := fun t ↦ n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)
  have hω_cont : ContinuousOn ω I := by
    refine ContinuousOn.div continuousOn_const ?_ fun t ht ↦
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hsol' t ht).1) _).ne'
    exact (ContinuousOn.norm fun t ht ↦
      (hsol' t ht).2.2.2.2.1.continuousAt.continuousWithinAt).rpow_const fun t ht ↦
      Or.inl (norm_ne_zero_iff.mpr (hsol' t ht).1)
  have hf12_diff : ∀ t ∈ I, DifferentiableAt ℝ f12 t := fun t ht ↦
    (differentiableAt_const e3').inner ℝ (hsol' t ht).2.2.2.2.1
  have hf23_diff : ∀ t ∈ I, DifferentiableAt ℝ f23 t := fun t ht ↦
    (differentiableAt_const e3').inner ℝ (hsol' t ht).2.2.2.2.2.1
  have hf12_ode : ∀ t ∈ I, HasDerivAt (deriv f12) (-(ω t) * f12 t) t := by
    intro t ht
    have hev : deriv f12 =ᶠ[𝓝 t] fun s ↦ ⟪e3', deriv q12 s⟫_ℝ := by
      filter_upwards [hIo.mem_nhds ht] with s hs
      have hd := (hasDerivAt_const s e3').inner ℝ (hsol' s hs).2.2.2.2.1.hasDerivAt
      simpa [f12] using hd.deriv
    have hode := ((hasDerivAt_const t e3').inner ℝ
      ((isTwoBodyPairCurve_iff.mp h12_2b) t ht).2.2).congr_of_eventuallyEq hev
    convert hode using 1
    simp only [f12, ω, inner_zero_left, real_inner_smul_right]
    ring
  have hf23_ode : ∀ t ∈ I, HasDerivAt (deriv f23) (-(ω t) * f23 t) t := by
    intro t ht
    have hev : deriv f23 =ᶠ[𝓝 t] fun s ↦ ⟪e3', deriv q23 s⟫_ℝ := by
      filter_upwards [hIo.mem_nhds ht] with s hs
      have hd := (hasDerivAt_const s e3').inner ℝ (hsol' s hs).2.2.2.2.2.1.hasDerivAt
      simpa [f23] using hd.deriv
    have hode := ((hasDerivAt_const t e3').inner ℝ
      ((isTwoBodyPairCurve_iff.mp h23_2b) t ht).2.2).congr_of_eventuallyEq hev
    convert hode using 1
    simp only [f23, ω, (hall_eq t ht).1, (hall_eq t ht).2, inner_zero_left, real_inner_smul_right]
    ring
  have hf12_d0 : deriv f12 t₀ = 0 := by
    have hd := (hasDerivAt_const t₀ e3').inner ℝ (hsol' t₀ ht₀).2.2.2.2.1.hasDerivAt
    have hd' : deriv f12 t₀ = z1 := by simpa [f12, z1] using hd.deriv
    exact hd'.trans hz1_0
  have hf23_d0 : deriv f23 t₀ = 0 := by
    have hd := (hasDerivAt_const t₀ e3').inner ℝ (hsol' t₀ ht₀).2.2.2.2.2.1.hasDerivAt
    have hd' : deriv f23 t₀ = z2 := by simpa [f23, z2] using hd.deriv
    exact hd'.trans hz2_0
  have hf12_zero : ∀ t ∈ I, ⟪e3', q12 t⟫_ℝ = 0 :=
    second_order_linear_zero_on hIc hIo hf12_diff hf12_ode hω_cont ht₀ he3'_q12_0 hf12_d0
  have hf23_zero : ∀ t ∈ I, ⟪e3', q23 t⟫_ℝ = 0 :=
    second_order_linear_zero_on hIc hIo hf23_diff hf23_ode hω_cont ht₀ he3'_q23_0 hf23_d0
  obtain ⟨U₀, hU₀⟩ := exists_isometry_ofLp_two_eq_inner he3'_norm
  have hU₀_z12 : ∀ t ∈ I, (U₀ (q12 t)).ofLp 2 = 0 := fun t ht ↦ by
    rw [hU₀, hf12_zero t ht]
  have hU₀_z23 : ∀ t ∈ I, (U₀ (q23 t)).ofLp 2 = 0 := fun t ht ↦ by
    rw [hU₀, hf23_zero t ht]
  have hbranch : ∀ t ∈ I,
      (U₀ (q23 t) = rot120 (U₀ (q12 t)) ∧ U₀ (q31 t) = rot120 (U₀ (q23 t))) ∨
        (U₀ (q23 t) = rot120.symm (U₀ (q12 t)) ∧ U₀ (q31 t) = rot120.symm (U₀ (q23 t))) := by
    intro t ht
    have htriU : U₀ (q12 t) + U₀ (q23 t) + U₀ (q31 t) = 0 := by
      rw [← map_add, ← map_add, htri_sum t ht, map_zero]
    exact xy_equilateral_rot120_or_symm htriU
      (by rw [U₀.norm_map, U₀.norm_map, (hall_eq t ht).1, (hall_eq t ht).2])
      (by rw [U₀.norm_map, U₀.norm_map, (hall_eq t ht).2])
      (hU₀_z12 t ht) (hU₀_z23 t ht)
  have hrot_ne_symm : ∀ v : Space3, v ≠ 0 → v.ofLp 2 = 0 → rot120 v ≠ rot120.symm v := by
    intro v hv hvz heq
    have h1 : rot120 (rot120 v) = v := by
      have h' := congrArg rot120 heq
      simpa using h'
    have hsum := rot120_xy_sum_eq_zero hvz
    rw [h1] at hsum
    have h2v : rot120 v = -(2 : ℝ) • v := by
      rw [show -(2 : ℝ) • v = rot120 v - (v + rot120 v + v) by module, hsum, sub_zero]
    have hnorm : ‖rot120 v‖ = ‖v‖ := rot120_norm v
    rw [h2v, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)] at hnorm
    have hv0 : ‖v‖ = 0 := by linarith
    exact hv (norm_eq_zero.mp hv0)
  let A : Set ℝ := {t ∈ I | U₀ (q23 t) = rot120 (U₀ (q12 t))}
  let B : Set ℝ := {t ∈ I | U₀ (q23 t) = rot120.symm (U₀ (q12 t))}
  have hcont12 : ContinuousOn q12 I := fun t ht ↦
    (hsol' t ht).2.2.2.2.1.continuousAt.continuousWithinAt
  have hcont23 : ContinuousOn q23 I := fun t ht ↦
    (hsol' t ht).2.2.2.2.2.1.continuousAt.continuousWithinAt
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ⟨htI, htA⟩
    have hc23 : ContinuousAt (fun s ↦ U₀ (q23 s)) t :=
      U₀.continuous.continuousAt.comp ((hcont23 t htI).continuousAt (hIo.mem_nhds htI))
    have hc12 : ContinuousAt (fun s ↦ rot120 (U₀ (q12 s))) t :=
      rot120.continuous.continuousAt.comp
        (U₀.continuous.continuousAt.comp ((hcont12 t htI).continuousAt (hIo.mem_nhds htI)))
    have hne_nhds : {s : ℝ | U₀ (q23 s) ≠ rot120.symm (U₀ (q12 s))} ∈ 𝓝 t := by
      have hc_symm : ContinuousAt (fun s ↦ rot120.symm (U₀ (q12 s))) t :=
        rot120.symm.continuous.continuousAt.comp
          (U₀.continuous.continuousAt.comp ((hcont12 t htI).continuousAt (hIo.mem_nhds htI)))
      have hne_t : U₀ (q23 t) ≠ rot120.symm (U₀ (q12 t)) := by
        rw [htA]
        exact hrot_ne_symm (U₀ (q12 t)) (fun h ↦ (hsol' t htI).1 (U₀.injective (by simpa using h)))
          (hU₀_z12 t htI)
      have hopen0 : IsOpen {x : Space3 | x ≠ 0} := isOpen_ne
      have hmem := (hc23.sub hc_symm).preimage_mem_nhds (hopen0.mem_nhds (sub_ne_zero.mpr hne_t))
      simpa only [Set.preimage_ofPred_eq, Pi.sub_apply, ne_eq, sub_eq_zero] using hmem
    refine Filter.mem_of_superset (Filter.inter_mem (hIo.mem_nhds htI) hne_nhds)
      fun s ⟨hsI, hsne⟩ ↦ ⟨hsI, ?_⟩
    rcases hbranch s hsI with h1 | h2
    · exact h1.1
    · exact False.elim (hsne h2.1)
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro t ⟨htI, htB⟩
    have hc23 : ContinuousAt (fun s ↦ U₀ (q23 s)) t :=
      U₀.continuous.continuousAt.comp ((hcont23 t htI).continuousAt (hIo.mem_nhds htI))
    have hc12 : ContinuousAt (fun s ↦ rot120 (U₀ (q12 s))) t :=
      rot120.continuous.continuousAt.comp
        (U₀.continuous.continuousAt.comp ((hcont12 t htI).continuousAt (hIo.mem_nhds htI)))
    have hne_nhds : {s : ℝ | U₀ (q23 s) ≠ rot120 (U₀ (q12 s))} ∈ 𝓝 t := by
      have hne_t : U₀ (q23 t) ≠ rot120 (U₀ (q12 t)) := by
        rw [htB]
        exact (hrot_ne_symm (U₀ (q12 t)) (fun h ↦ (hsol' t htI).1 (U₀.injective (by simpa using h)))
          (hU₀_z12 t htI)).symm
      have hopen0 : IsOpen {x : Space3 | x ≠ 0} := isOpen_ne
      have hmem := (hc23.sub hc12).preimage_mem_nhds (hopen0.mem_nhds (sub_ne_zero.mpr hne_t))
      simpa only [Set.preimage_ofPred_eq, Pi.sub_apply, ne_eq, sub_eq_zero] using hmem
    refine Filter.mem_of_superset (Filter.inter_mem (hIo.mem_nhds htI) hne_nhds)
      fun s ⟨hsI, hsne⟩ ↦ ⟨hsI, ?_⟩
    rcases hbranch s hsI with h1 | h2
    · exact False.elim (hsne h1.1)
    · exact h2.1
  have hAB_sub : I ⊆ A ∪ B := fun t ht ↦ by
    rcases hbranch t ht with h1 | h2
    · exact Or.inl ⟨ht, h1.1⟩
    · exact Or.inr ⟨ht, h2.1⟩
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro t htA htB
    have heq : rot120 (U₀ (q12 t)) = rot120.symm (U₀ (q12 t)) := htA.2.symm.trans htB.2
    exact hrot_ne_symm (U₀ (q12 t))
      (fun h ↦ (hsol' t htA.1).1 (U₀.injective (by simpa using h))) (hU₀_z12 t htA.1) heq
  rcases hbranch t₀ ht₀ with h0A | h0B
  · have hIA : I ⊆ A := hIc.isPreconnected.subset_left_of_subset_union hA_open hB_open hAB_disj
      hAB_sub ⟨t₀, ht₀, ht₀, h0A.1⟩
    refine ⟨U₀, hU₀_z12, fun t ht ↦ ?_⟩
    have htA := (hIA ht).2
    have ht31 : U₀ (q31 t) = rot120 (U₀ (q23 t)) := by
      rcases hbranch t ht with h1 | h2
      · exact h1.2
      · exfalso
        exact hrot_ne_symm (U₀ (q12 t))
          (fun h ↦ (hsol' t ht).1 (U₀.injective (by simpa using h))) (hU₀_z12 t ht)
          (htA.symm.trans h2.1)
    exact ⟨by simp [← htA], by simp [← ht31]⟩
  · have hIB : I ⊆ B := hIc.isPreconnected.subset_right_of_subset_union hA_open hB_open hAB_disj
      hAB_sub ⟨t₀, ht₀, ht₀, h0B.1⟩
    let U : Space3 ≃ₗᵢ[ℝ] Space3 := U₀.trans flipYZ
    refine ⟨U, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [U, LinearIsometryEquiv.trans_apply, flipYZ_ofLp_two, hU₀_z12 t ht, neg_zero]
    · have htB := (hIB ht).2
      have ht31 : U₀ (q31 t) = rot120.symm (U₀ (q23 t)) := by
        rcases hbranch t ht with h1 | h2
        · exfalso
          exact hrot_ne_symm (U₀ (q12 t))
            (fun h ↦ (hsol' t ht).1 (U₀.injective (by simpa using h))) (hU₀_z12 t ht)
            (h1.1.symm.trans htB)
        · exact h2.2
      have hU_symm : ∀ w : Space3, U.symm w = U₀.symm (flipYZ.symm w) := fun w ↦ by
        apply U.injective
        simp only [U, U.apply_symm_apply, LinearIsometryEquiv.trans_apply,
          U₀.apply_symm_apply, flipYZ.apply_symm_apply]
      constructor
      · simp only [U, LinearIsometryEquiv.trans_apply]
        rw [rot120_flipYZ, hU_symm, flipYZ.symm_apply_apply, ← htB, U₀.symm_apply_apply]
      · simp only [U, LinearIsometryEquiv.trans_apply]
        rw [rot120_flipYZ, hU_symm, flipYZ.symm_apply_apply, ← ht31, U₀.symm_apply_apply]

/-- **General arbitrary-plane Lagrange construction from `IsTwoBodyPairCurve`**: without any
$xy$-plane restriction, every `IsTwoBodyPairCurve` $\mathbf{q}_{12}$ on an `OrdConnected` set
`I` lifts via a conjugated $2\pi/3$-rotation $P = U^{-1}\mathfrak{R}U$ to an equilateral
`IsThreeBodyPairSolution` with $\boldsymbol{\phi} = 0$ and constant pair angular momenta. -/
theorem threeBodyPairSolution_equilateral_of_twoBody_general {n : ℝ} {m : Fin 3 → ℝ}
    {q12 : ℝ → Space3} {I : Set ℝ} (hIc : I.OrdConnected)
    (hq : IsTwoBodyPairCurve n (Dynamics.totalMass m) q12 I) :
    ∃ U : Space3 ≃ₗᵢ[ℝ] Space3,
      (∀ t ∈ I, (U (q12 t)).ofLp 2 = 0) ∧
        let P := U.trans (rot120.trans U.symm)
        let q23 : ℝ → Space3 := fun t ↦ P (q12 t)
        let q31 : ℝ → Space3 := fun t ↦ P (q23 t)
        IsThreeBodyPairSolution n m q12 q23 q31 I ∧
          (∀ t ∈ I, ‖q23 t‖ = ‖q12 t‖ ∧ ‖q31 t‖ = ‖q12 t‖ ∧
            threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0) ∧
          (∃ L₁, ∀ t ∈ I, pairAngMom (pairReducedMass m 0 1) (q12 t) (deriv q12 t) = L₁) ∧
          (∃ L₂, ∀ t ∈ I, pairAngMom (pairReducedMass m 1 2) (q23 t) (deriv q23 t) = L₂) ∧
          (∃ L₃, ∀ t ∈ I, pairAngMom (pairReducedMass m 2 0) (q31 t) (deriv q31 t) = L₃) := by
  have exists_perp_unit : ∀ u : Space3, ∃ a : Space3, ‖a‖ = 1 ∧ ⟪a, u⟫_ℝ = 0 := by
    intro u
    by_cases hu : u = 0
    · subst hu
      exact ⟨EuclideanSpace.basisFun (Fin 3) ℝ 2,
        (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2, by simp⟩
    · let e0 := EuclideanSpace.basisFun (Fin 3) ℝ 0
      let e1 := EuclideanSpace.basisFun (Fin 3) ℝ 1
      have hunit : ∀ c : Space3, c ≠ 0 → ⟪c, u⟫_ℝ = 0 →
          ∃ a : Space3, ‖a‖ = 1 ∧ ⟪a, u⟫_ℝ = 0 := by
        intro c hc hcu
        refine ⟨‖c‖⁻¹ • c, ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]
        · rw [real_inner_smul_left, hcu, mul_zero]
      by_cases h0 : InnerProductGeometry.cross3 u e0 ≠ 0
      · exact hunit (InnerProductGeometry.cross3 u e0) h0
          (by rw [real_inner_comm]; exact InnerProductGeometry.inner_self_cross3 u e0)
      · push Not at h0
        have h1 : InnerProductGeometry.cross3 u e1 ≠ 0 := by
          intro hc
          have hu1 : u.ofLp 1 = 0 := by
            have := congrArg (fun x : Space3 ↦ x.ofLp 2) h0
            simpa [e0, InnerProductGeometry.cross3_apply_two,
              EuclideanSpace.basisFun_apply] using this
          have hu2 : u.ofLp 2 = 0 := by
            have := congrArg (fun x : Space3 ↦ x.ofLp 1) h0
            simpa [e0, InnerProductGeometry.cross3_apply_one,
              EuclideanSpace.basisFun_apply] using this
          have hu0 : u.ofLp 0 = 0 := by
            have := congrArg (fun x : Space3 ↦ x.ofLp 2) hc
            simpa [e1, InnerProductGeometry.cross3_apply_two,
              EuclideanSpace.basisFun_apply] using this
          apply hu
          ext i; fin_cases i <;> [exact hu0; exact hu1; exact hu2]
        exact hunit (InnerProductGeometry.cross3 u e1) h1
          (by rw [real_inner_comm]; exact InnerProductGeometry.inner_self_cross3 u e1)
  obtain ⟨c, _, hdich⟩ := twoBody_planar_or_linear hIc hq
  have ha_ex : ∃ a : Space3, ‖a‖ = 1 ∧ ∀ t ∈ I, ⟪a, q12 t⟫_ℝ = 0 := by
    rcases hdich with ⟨hc_ne, hplanar⟩ | ⟨_, u, _, hray⟩
    · refine ⟨‖c‖⁻¹ • c, ?_, fun t ht ↦ ?_⟩
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc_ne)]
      · rw [real_inner_smul_left, real_inner_comm, (hplanar t ht).1, mul_zero]
    · obtain ⟨a, ha_norm, hau⟩ := exists_perp_unit u
      refine ⟨a, ha_norm, fun t ht ↦ ?_⟩
      obtain ⟨ρ, _, hqt⟩ := hray t ht
      rw [hqt, real_inner_smul_right, hau, mul_zero]
  obtain ⟨a, ha_norm, ha_ortho⟩ := ha_ex
  obtain ⟨U, hU⟩ := exists_isometry_ofLp_two_eq_inner ha_norm
  have hxy : ∀ t ∈ I, (U (q12 t)).ofLp 2 = 0 := fun t ht ↦ by rw [hU, ha_ortho t ht]
  have hderiv_comp : ∀ (V : Space3 ≃ₗᵢ[ℝ] Space3) (q : ℝ → Space3) (s : ℝ),
      deriv (fun u ↦ V (q u)) s = V (deriv q s) := by
    intro V q s
    by_cases hds : DifferentiableAt ℝ q s
    · exact (V.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        hds.hasDerivAt).deriv
    · have hnot : ¬ DifferentiableAt ℝ (fun u ↦ V (q u)) s := by
        intro hc
        have hback : DifferentiableAt ℝ (fun u ↦ V.symm (V (q u))) s :=
          V.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp s hc
        exact hds (by simpa using hback)
      rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hds, map_zero]
  let P : Space3 ≃ₗᵢ[ℝ] Space3 := U.trans (rot120.trans U.symm)
  let q23 : ℝ → Space3 := fun t ↦ P (q12 t)
  let q31 : ℝ → Space3 := fun t ↦ P (q23 t)
  have htwo23 : IsTwoBodyPairCurve n (Dynamics.totalMass m) q23 I := by
    rw [isTwoBodyPairCurve_iff] at hq ⊢
    intro t ht
    obtain ⟨hq_ne, hd, hode⟩ := hq t ht
    have hq23_ne : q23 t ≠ 0 := fun h ↦ hq_ne (P.injective (by simpa [q23] using h))
    have hd23 : DifferentiableAt ℝ q23 t :=
      P.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hd
    have hderiv_eq : deriv q23 = fun s ↦ P (deriv q12 s) := funext (hderiv_comp P q12)
    have hode23 : HasDerivAt (deriv q23)
        (-(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t) t := by
      rw [hderiv_eq]
      have hc := P.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hode
      refine hc.congr_deriv ?_
      change P (-(n * Dynamics.totalMass m / ‖q12 t‖ ^ (n + 2)) • q12 t) =
        -(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t
      rw [map_smul]
      simp [q23, P.norm_map]
    exact ⟨hq23_ne, hd23, hode23⟩
  have htwo31 : IsTwoBodyPairCurve n (Dynamics.totalMass m) q31 I := by
    rw [isTwoBodyPairCurve_iff] at htwo23 ⊢
    intro t ht
    obtain ⟨hq23_ne, hd23, hode23⟩ := htwo23 t ht
    have hq31_ne : q31 t ≠ 0 := fun h ↦ hq23_ne (P.injective (by simpa [q31] using h))
    have hd31 : DifferentiableAt ℝ q31 t :=
      P.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hd23
    have hderiv_eq : deriv q31 = fun s ↦ P (deriv q23 s) := funext (hderiv_comp P q23)
    have hode31 : HasDerivAt (deriv q31)
        (-(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t) t := by
      rw [hderiv_eq]
      have hc := P.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hode23
      refine hc.congr_deriv ?_
      change P (-(n * Dynamics.totalMass m / ‖q23 t‖ ^ (n + 2)) • q23 t) =
        -(n * Dynamics.totalMass m / ‖q31 t‖ ^ (n + 2)) • q31 t
      rw [map_smul]
      simp [q31, P.norm_map]
    exact ⟨hq31_ne, hd31, hode31⟩
  have heq : ∀ t ∈ I, ‖q23 t‖ = ‖q12 t‖ ∧ ‖q31 t‖ = ‖q12 t‖ ∧
      threeBodyPhi n m (q12 t) (q23 t) (q31 t) = 0 := by
    intro t ht
    have hn23 : ‖q23 t‖ = ‖q12 t‖ := P.norm_map (q12 t)
    have hn31 : ‖q31 t‖ = ‖q12 t‖ := (P.norm_map (q23 t)).trans hn23
    have htri : q12 t + q23 t + q31 t = 0 := by
      have hxy_sum := rot120_xy_sum_eq_zero (hxy t ht)
      apply U.injective
      simp only [q23, q31, P, LinearIsometryEquiv.trans_apply, U.apply_symm_apply, map_add,
        map_zero]
      exact hxy_sum
    exact ⟨hn23, hn31, threeBodyPhi_eq_zero_of_equilateral n m (hn23.trans hn31.symm) hn31 htri⟩
  have hsol : IsThreeBodyPairSolution n m q12 q23 q31 I := by
    rw [isThreeBodyPairSolution_iff]
    intro t ht
    obtain ⟨hq12_ne, hd12, hode12⟩ := (isTwoBodyPairCurve_iff.mp hq) t ht
    obtain ⟨hq23_ne, hd23, hode23⟩ := (isTwoBodyPairCurve_iff.mp htwo23) t ht
    obtain ⟨hq31_ne, hd31, hode31⟩ := (isTwoBodyPairCurve_iff.mp htwo31) t ht
    obtain ⟨hn23, hn31, hphi⟩ := heq t ht
    have htri : q12 t + q23 t + q31 t = 0 := by
      have hxy_sum := rot120_xy_sum_eq_zero (hxy t ht)
      apply U.injective
      simp only [q23, q31, P, LinearIsometryEquiv.trans_apply, U.apply_symm_apply, map_add,
        map_zero]
      exact hxy_sum
    simp only [hphi, smul_zero, add_zero]
    exact ⟨hq12_ne, hq23_ne, hq31_ne, htri, hd12, hd23, hd31, hode12, hode23, hode31⟩
  obtain ⟨c₁, hc₁⟩ := twoBody_angMom_const hIc hq
  obtain ⟨c₂, hc₂⟩ := twoBody_angMom_const hIc htwo23
  obtain ⟨c₃, hc₃⟩ := twoBody_angMom_const hIc htwo31
  refine ⟨U, hxy, hsol, heq,
    ⟨pairReducedMass m 0 1 • c₁, fun t ht ↦ ?_⟩,
    ⟨pairReducedMass m 1 2 • c₂, fun t ht ↦ ?_⟩,
    ⟨pairReducedMass m 2 0 • c₃, fun t ht ↦ ?_⟩⟩
  · simp only [pairAngMom_apply, hc₁ t ht]
  · simp only [pairAngMom_apply]
    exact congrArg (pairReducedMass m 1 2 • ·) (hc₂ t ht)
  · simp only [pairAngMom_apply]
    exact congrArg (pairReducedMass m 2 0 • ·) (hc₃ t ht)

end Papers.arxiv_2410_14737

end
