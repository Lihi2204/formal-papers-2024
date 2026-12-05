module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Mark Spivakovsky, Serge
   Tabachnikov, "Cusps of caustics by reflection in ellipses", arXiv:2406.11074,
   https://arxiv.org/abs/2406.11074, DOI: https://doi.org/10.1112/jlms.70033. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11074.AxisCusps
public import Papers.arxiv_2406_11074.EllipseCausticCases

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Axial Reflection Symmetry and Projective Axis-Cusp Bridges (Case 3 of Theorem 1)

Formalization of Section 3, Case 3 and the projective bridge between
`Dynamics.causticProj (ellipseCausticRay a b O n)` and the major/minor axis Möbius cusp projections
from Section 5.2 (`Papers.arxiv_2406_11074.AxisCusps`) of Bor, Spivakovsky, and Tabachnikov,
*Cusps of caustics by reflection in ellipses* (`main.tex`).

## Main declarations

* **Axial glide-reflection equivariance and `lemma:rho`**:
  `Papers.arxiv_2406_11074.ellipseBilliardMap_add_int_mul_pi`,
  `Papers.arxiv_2406_11074.iterate_ellipseBilliardMap_add_int_mul_pi`,
  `Papers.arxiv_2406_11074.iterate_ellipseBilliardMap_int_mul_pi_sub_neg`,
  `Papers.arxiv_2406_11074.lemma_rho_reflection`,
  `Papers.arxiv_2406_11074.case_three_axis_inflection`.
* **Projective bridges to Section 5.2 `AxisCusps`**:
  `Papers.arxiv_2406_11074.causticProj_ellipseCausticRay_zero`,
  `Papers.arxiv_2406_11074.causticProj_ellipseCausticRay_pi`,
  `Papers.arxiv_2406_11074.causticProj_ellipseCausticRay_pi_div_two`,
  `Papers.arxiv_2406_11074.causticProj_ellipseCausticRay_neg_pi_div_two`.

## Source correspondence

Corresponds to `main.tex`:
* Section 3, Case 3: `lemma_rho_reflection`, `case_three_axis_inflection`.
* Section 5.2:
  `causticProj_ellipseCausticRay_{zero,pi,pi_div_two,neg_pi_div_two}`.

## Formalization Notes

None beyond the Section 5.2 proposition notes recorded in
`Papers.arxiv_2406_11074.AxisCusps`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2406_11074

section AxialReflectionAndAxisCusps

private lemma ellipseBilliardMap_add_nat_mul_pi (a b α p : ℝ) (n : ℕ) :
    Dynamics.ellipseBilliardMap a b (α + (n : ℝ) * Real.pi, p) =
      ((Dynamics.ellipseBilliardMap a b (α, p)).1 + (n : ℝ) * Real.pi,
        (Dynamics.ellipseBilliardMap a b (α, p)).2) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero, Prod.mk.eta]
  | succ k ih =>
    push_cast
    rw [show α + ((k : ℝ) + 1) * Real.pi = (α + (k : ℝ) * Real.pi) + Real.pi by ring,
      Dynamics.ellipseBilliardMap_add_pi, ih]
    exact Prod.ext (by ring) rfl

/-- Integer $\pi$-shift equivariance of `Dynamics.ellipseBilliardMap a b`. -/
theorem ellipseBilliardMap_add_int_mul_pi (a b α p : ℝ) (k : ℤ) :
    Dynamics.ellipseBilliardMap a b (α + (k : ℝ) * Real.pi, p) =
      ((Dynamics.ellipseBilliardMap a b (α, p)).1 + (k : ℝ) * Real.pi,
        (Dynamics.ellipseBilliardMap a b (α, p)).2) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact_mod_cast ellipseBilliardMap_add_nat_mul_pi a b α p n
  · have h := ellipseBilliardMap_add_nat_mul_pi a b (α + ((-n : ℤ) : ℝ) * Real.pi) p n
    push_cast at h ⊢
    rw [show α + -(n : ℝ) * Real.pi + (n : ℝ) * Real.pi = α by ring] at h
    exact Prod.ext (by linarith [congrArg Prod.fst h]) (congrArg Prod.snd h).symm

/-- Integer $\pi$-shift equivariance for iterates of `Dynamics.ellipseBilliardMap a b`. -/
theorem iterate_ellipseBilliardMap_add_int_mul_pi (a b α p : ℝ) (k : ℤ) (n : ℕ) :
    (Dynamics.ellipseBilliardMap a b)^[n] (α + (k : ℝ) * Real.pi, p) =
      (((Dynamics.ellipseBilliardMap a b)^[n] (α, p)).1 + (k : ℝ) * Real.pi,
        ((Dynamics.ellipseBilliardMap a b)^[n] (α, p)).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ellipseBilliardMap_add_int_mul_pi,
      ← Function.iterate_succ_apply' (Dynamics.ellipseBilliardMap a b)]

/-- General axial glide-reflection equivariance for iterates of `Dynamics.ellipseBilliardMap a b`:
$T^n(k\pi - \alpha, -p) = ((k + 2n)\pi - (T^n(\alpha, p))_1, -(T^n(\alpha, p))_2)$. -/
theorem iterate_ellipseBilliardMap_int_mul_pi_sub_neg (a b : ℝ) (k : ℤ) (n : ℕ) (α p : ℝ) :
    (Dynamics.ellipseBilliardMap a b)^[n] ((k : ℝ) * Real.pi - α, -p) =
      (((k + 2 * (n : ℤ) : ℤ) : ℝ) * Real.pi - ((Dynamics.ellipseBilliardMap a b)^[n] (α, p)).1,
        -((Dynamics.ellipseBilliardMap a b)^[n] (α, p)).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, show ((k + 2 * (n : ℤ) : ℤ) : ℝ) * Real.pi -
        ((Dynamics.ellipseBilliardMap a b)^[n] (α, p)).1 =
      -((Dynamics.ellipseBilliardMap a b)^[n] (α, p)).1 +
        ((k + 2 * (n : ℤ) : ℤ) : ℝ) * Real.pi by ring,
      ellipseBilliardMap_add_int_mul_pi, Dynamics.ellipseBilliardMap_neg_neg,
      ← Function.iterate_succ_apply' (Dynamics.ellipseBilliardMap a b)]
    push_cast; exact Prod.ext (by ring) rfl

private lemma iteratedDeriv_two_eq_zero_of_reflect_sum {f : ℝ → ℝ} {s₀ C : ℝ}
    (hf : ContDiffAt ℝ 2 f s₀) (hsum : ∀ᶠ t in 𝓝 (0 : ℝ), f (s₀ - t) + f (s₀ + t) = C) :
    iteratedDeriv 2 f s₀ = 0 := by
  have hf_add : ContDiffAt ℝ 2 (fun t ↦ f (s₀ + t)) 0 :=
    (by simpa using hf : ContDiffAt ℝ 2 f (s₀ + 0)).comp 0 (contDiffAt_const.add contDiffAt_id)
  have hf_sub : ContDiffAt ℝ 2 (fun t ↦ f (s₀ - t)) 0 :=
    (by simpa using hf : ContDiffAt ℝ 2 f (s₀ - 0)).comp 0 (contDiffAt_const.sub contDiffAt_id)
  have h1 : iteratedDeriv 2 (fun t : ℝ ↦ f (s₀ - t)) 0 = iteratedDeriv 2 f s₀ := by
    rw [congrFun (iteratedDeriv_comp_const_sub 2 f s₀) 0, sub_zero, even_two.neg_one_pow, one_smul]
  have h2 : iteratedDeriv 2 (fun t : ℝ ↦ f (s₀ + t)) 0 = iteratedDeriv 2 f s₀ := by
    rw [congrFun (iteratedDeriv_comp_const_add 2 f s₀) 0, add_zero]
  have h3 : iteratedDeriv 2 (fun t : ℝ ↦ f (s₀ - t) + f (s₀ + t)) 0 = 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq 2 (g := fun _ : ℝ ↦ C) hsum, iteratedDeriv_const]
    simp
  rw [iteratedDeriv_fun_add hf_sub hf_add, h1, h2] at h3
  linarith

/-- Axial reflection criterion: any $C^2$ regular ray curve $\gamma$ locally invariant under the
axial reflection involution $\rho_C(\alpha, p) = (C - \alpha, -p)$ around $s_0$ satisfies
$(\gamma s_0)_1 = C / 2$, $(\gamma s_0)_2 = 0$, vanishing second derivatives, and hence has an
inflection point at $s_0$. -/
theorem lemma_rho_reflection {γ : ℝ → ℝ × ℝ} {s₀ C : ℝ}
    (hγ : ContDiffAt ℝ 2 γ s₀) (hγ' : deriv γ s₀ ≠ 0)
    (hsym : ∀ᶠ t in 𝓝 (0 : ℝ), γ (s₀ - t) = (C - (γ (s₀ + t)).1, -(γ (s₀ + t)).2)) :
    (γ s₀).1 = C / 2 ∧ (γ s₀).2 = 0 ∧
      iteratedDeriv 2 (Prod.fst ∘ γ) s₀ = 0 ∧ iteratedDeriv 2 (Prod.snd ∘ γ) s₀ = 0 ∧
      Dynamics.IsInflectionPoint γ s₀ := by
  have h0 := hsym.self_of_nhds
  rw [sub_zero, add_zero] at h0
  have hx0 : (γ s₀).1 = C / 2 := by linarith [congrArg Prod.fst h0]
  have hy0 : (γ s₀).2 = 0 := by linarith [congrArg Prod.snd h0]
  have hx2 := iteratedDeriv_two_eq_zero_of_reflect_sum (C := C) (contDiffAt_fst.comp s₀ hγ)
    (hsym.mono fun t ht ↦ by simp only [Function.comp_apply, congrArg Prod.fst ht]; ring)
  have hy2 := iteratedDeriv_two_eq_zero_of_reflect_sum (C := 0) (contDiffAt_snd.comp s₀ hγ)
    (hsym.mono fun t ht ↦ by simp only [Function.comp_apply, congrArg Prod.snd ht]; ring)
  have hW : Dynamics.rayCurveWronskian γ s₀ = 0 := by
    rw [Dynamics.rayCurveWronskian_apply, hx2, hy2, hy0]; ring
  exact ⟨hx0, hy0, hx2, hy2,
    (Dynamics.isInflectionPoint_iff_rayCurveWronskian_eq_zero hγ hγ').mpr hW⟩

/-- Axial caustic cusps on the major or minor axis: when $O$ lies on the major axis ($O_1 = 0$,
$\alpha_0 \in \{0, \pi\}$) or minor axis ($O_0 = 0$, $\alpha_0 \in \{\pi / 2, -\pi / 2\}$),
`ellipseCausticRay a b O n` has an inflection point at $\alpha_0$, and
`Dynamics.causticProj (ellipseCausticRay a b O n) α₀` lies on the corresponding axis ($y = 0$ on
the major axis, $x = 0$ on the minor axis). -/
theorem case_three_axis_inflection {a b : ℝ} (hb : 0 < b) (hba : b ≤ a)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : O ∈ Dynamics.ellipseInterior a b) (n : ℕ) {α₀ : ℝ}
    (hax : (O 1 = 0 ∧ (α₀ = 0 ∨ α₀ = Real.pi)) ∨
      (O 0 = 0 ∧ (α₀ = Real.pi / 2 ∨ α₀ = -(Real.pi / 2)))) :
    let E := Dynamics.causticProj (ellipseCausticRay a b O n) α₀
    Dynamics.IsInflectionPoint (ellipseCausticRay a b O n) α₀ ∧
      (O 1 = 0 → (α₀ = 0 ∨ α₀ = Real.pi) →
        E 1 = 0 ∧ EuclideanGeometry.IsOnConic (Dynamics.confocalConicMatrix a b (b ^ 2)) E) ∧
      (O 0 = 0 → (α₀ = Real.pi / 2 ∨ α₀ = -(Real.pi / 2)) →
        E 0 = 0 ∧ EuclideanGeometry.IsOnConic (Dynamics.confocalConicMatrix a b (a ^ 2)) E) := by
  intro E
  have hk_exists : ∃ k : ℤ,
      (∀ t : ℝ, Dynamics.rayPencilCurve O (α₀ - t) =
        ((k : ℝ) * Real.pi - (Dynamics.rayPencilCurve O (α₀ + t)).1,
          -(Dynamics.rayPencilCurve O (α₀ + t)).2)) ∧
      ((O 1 = 0 ∧ (α₀ = 0 ∨ α₀ = Real.pi) → Even k) ∧
        (O 0 = 0 ∧ (α₀ = Real.pi / 2 ∨ α₀ = -(Real.pi / 2)) → Odd k)) := by
    rcases hax with ⟨hO1, rfl | rfl⟩ | ⟨hO0, rfl | rfl⟩
    · refine ⟨0, fun t ↦ Prod.ext (by simp) (by simp [hO1]),
        ⟨fun _ ↦ Even.zero, fun ⟨_, h⟩ ↦ False.elim (by
          rcases h with h | h <;> linarith [Real.pi_pos])⟩⟩
    · refine ⟨2, fun t ↦ Prod.ext (by simp; ring) (by
          simp only [Dynamics.rayPencilCurve_snd, hO1, zero_mul, sub_zero, Real.sin_sub,
            Real.sin_add, Real.sin_pi, Real.cos_pi]; ring),
        ⟨fun _ ↦ by norm_num, fun ⟨_, h⟩ ↦ False.elim (by
          rcases h with h | h <;> linarith [Real.pi_pos])⟩⟩
    · refine ⟨1, fun t ↦ Prod.ext (by simp; ring) (by
          simp only [Dynamics.rayPencilCurve_snd, hO0, zero_mul, zero_sub, neg_neg,
            Real.cos_sub, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring),
        ⟨fun ⟨_, h⟩ ↦ False.elim (by
          rcases h with h | h <;> linarith [Real.pi_pos]), fun _ ↦ by decide⟩⟩
    · refine ⟨-1, fun t ↦ Prod.ext (by simp; ring) (by
          simp only [Dynamics.rayPencilCurve_snd, hO0, zero_mul, zero_sub, neg_neg,
            Real.cos_sub, Real.cos_add, Real.cos_neg, Real.sin_neg,
            Real.cos_pi_div_two, Real.sin_pi_div_two]; ring),
        ⟨fun ⟨_, h⟩ ↦ False.elim (by
          rcases h with h | h <;> linarith [Real.pi_pos]), fun _ ↦ by decide⟩⟩
  obtain ⟨k, hpen, hpar1, hpar0⟩ := hk_exists
  have hsym : ∀ᶠ t in 𝓝 (0 : ℝ), ellipseCausticRay a b O n (α₀ - t) =
      (((k + 2 * (n : ℤ) : ℤ) : ℝ) * Real.pi - (ellipseCausticRay a b O n (α₀ + t)).1,
        -(ellipseCausticRay a b O n (α₀ + t)).2) := Eventually.of_forall fun t ↦ by
    change (Dynamics.ellipseBilliardMap a b)^[n] (Dynamics.rayPencilCurve O (α₀ - t)) = _
    rw [hpen t, iterate_ellipseBilliardMap_int_mul_pi_sub_neg]
    rfl
  obtain ⟨hx0, hy0, _, _, hinf⟩ := lemma_rho_reflection
    (analyticAt_ellipseCausticRay hb hba hO n α₀).contDiffAt
    (deriv_ellipseCausticRay_ne_zero hb hba hO n α₀) hsym
  refine ⟨hinf, fun hO1 hα ↦ ?_, fun hO0 hα ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hpar1 ⟨hO1, hα⟩
    have hm' : k + 2 * (n : ℤ) = 2 * (m + (n : ℤ)) := by omega
    have hE1 : E 1 = 0 := by
      dsimp only [E]
      rw [Dynamics.causticProj_one, hy0, hx0, hm']
      push_cast
      rw [show (2 * ((m : ℝ) + (n : ℝ))) * Real.pi / 2 = ((m + n : ℤ) : ℝ) * Real.pi by
        push_cast; ring, Real.sin_int_mul_pi]
      ring
    refine ⟨hE1, ?_⟩
    rw [EuclideanGeometry.isOnConic_iff, Dynamics.confocalConicMatrix_def]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, Matrix.cons_val, hE1,
      sub_self, zero_mul, mul_zero, add_zero]
  · obtain ⟨m, hm⟩ := hpar0 ⟨hO0, hα⟩
    have hm' : k + 2 * (n : ℤ) = 2 * (m + (n : ℤ)) + 1 := by omega
    have hE0 : E 0 = 0 := by
      dsimp only [E]
      rw [Dynamics.causticProj_zero, hy0, hx0, hm']
      push_cast
      rw [show (2 * ((m : ℝ) + (n : ℝ)) + 1) * Real.pi / 2 =
        ((m + n : ℤ) : ℝ) * Real.pi + Real.pi / 2 by push_cast; ring,
        Real.cos_add_pi_div_two, Real.sin_int_mul_pi]
      ring
    refine ⟨hE0, ?_⟩
    rw [EuclideanGeometry.isOnConic_iff, Dynamics.confocalConicMatrix_def]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three, Matrix.cons_val, hE0,
      sub_self, zero_mul, mul_zero, add_zero]
    ring

private lemma causticProj_axis_bridge {a b α₀ c₀ sθ fac : ℝ} {O : EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ} {v₀ : Fin 2 → ℝ}
    (ha : 0 < a) (hb : 0 < b) (n : ℕ)
    (hp_fn : ∀ α, (Dynamics.rayPencilCurve O α).2 = p α)
    (hp0 : p α₀ = 0)
    (hphase : (α₀, (0 : ℝ)) ∈ Dynamics.ellipsePhaseSpace a b)
    (hp_d : HasDerivAt p c₀ α₀)
    (hpt : (Dynamics.ellipseBilliardMap a b)^[n] (α₀, 0) = (sθ, 0))
    (hf : fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (α₀, 0) (1, c₀) =
      (fac * ((M ^ n).mulVec v₀ 1), fac * ((M ^ n).mulVec v₀ 0))) :
    ellipseCausticRay a b O n α₀ = (sθ, 0) ∧
      (∀ u : Fin 3 → ℝ,
        u 0 = Real.cos sθ * (fac * ((M ^ n).mulVec v₀ 0)) →
        u 1 = Real.sin sθ * (fac * ((M ^ n).mulVec v₀ 0)) →
        u 2 = fac * ((M ^ n).mulVec v₀ 1) →
        Dynamics.causticProj (ellipseCausticRay a b O n) α₀ = u) := by
  have hpen : ellipseCausticRay a b O n =
      fun α ↦ (Dynamics.ellipseBilliardMap a b)^[n] (α, p α) := funext fun α ↦ by
    rw [ellipseCausticRay_def, ← hp_fn α]
    rfl
  have hpt_ray : ellipseCausticRay a b O n α₀ = (sθ, 0) := by
    rw [hpen]; dsimp only; rw [hp0]; exact hpt
  have hd_pen : HasDerivAt (fun α ↦ (α, p α)) (1, c₀) α₀ := (hasDerivAt_id α₀).prodMk hp_d
  have hγ0 : (α₀, p α₀) = (α₀, (0 : ℝ)) := by simp [hp0]
  have hphase' : (α₀, p α₀) ∈ Dynamics.ellipsePhaseSpace a b := hγ0.symm ▸ hphase
  have hTd := (analyticAt_iterate_ellipseBilliardMap ha hb n hphase').differentiableAt.hasFDerivAt
  have hd_ray : HasDerivAt (ellipseCausticRay a b O n)
      (fderiv ℝ ((Dynamics.ellipseBilliardMap a b)^[n]) (α₀, 0) (1, c₀)) α₀ := by
    rw [hpen]
    exact (hTd.comp_hasDerivAt α₀ hd_pen).congr_deriv (by rw [hγ0])
  have hf1 : deriv (Prod.fst ∘ ellipseCausticRay a b O n) α₀ = fac * ((M ^ n).mulVec v₀ 1) := by
    rw [(hasFDerivAt_fst.comp_hasDerivAt α₀ hd_ray).deriv, hf]; rfl
  have hf2 : deriv (Prod.snd ∘ ellipseCausticRay a b O n) α₀ = fac * ((M ^ n).mulVec v₀ 0) := by
    rw [(hasFDerivAt_snd.comp_hasDerivAt α₀ hd_ray).deriv, hf]; rfl
  refine ⟨hpt_ray, fun u hu0 hu1 hu2 ↦ ?_⟩
  ext i; fin_cases i <;> dsimp
  · rw [hpt_ray, hf2, hu0]; ring
  · rw [hpt_ray, hf2, hu1]; ring
  · rw [hf1, hu2]

/-- Exact projective bridge at $\alpha_0 = 0$ on the major axis ($O = (x_0, 0)$):
`causticProj (ellipseCausticRay a b O n) 0` is a nonzero multiple of
`![majorAxisCuspProj a b x₀ n 0, 0, majorAxisCuspProj a b x₀ n 1]`. -/
theorem causticProj_ellipseCausticRay_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ : ℝ)
    (n : ℕ) :
    let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, 0]
    ellipseCausticRay a b O n 0 = ((n : ℝ) * Real.pi, 0) ∧
      Dynamics.causticProj (ellipseCausticRay a b O n) 0 =
        ((b ^ 2)⁻¹ ^ n) • ![majorAxisCuspProj a b x₀ n 0, 0, majorAxisCuspProj a b x₀ n 1] := by
  intro O
  have hphase : ((0 : ℝ), (0 : ℝ)) ∈ Dynamics.ellipsePhaseSpace a b := by
    rw [Dynamics.mem_ellipsePhaseSpace_iff, Dynamics.confocalParam_apply]; simp [sq_pos_of_pos hb]
  obtain ⟨hpt, hproj⟩ := causticProj_axis_bridge ha hb n
    (O := O) (p := fun α ↦ x₀ * Real.sin α) (M := majorAxisMatrix a b) (v₀ := ![x₀, 1])
    (fun α ↦ by simp [O]) (by simp) hphase
    (by simpa using (Real.hasDerivAt_sin 0).const_mul x₀)
    (iterate_ellipseBilliardMap_zero ha hb n) (fderiv_iterate_ellipseBilliardMap_zero ha hb n x₀)
  refine ⟨hpt, hproj _ ?_ ?_ ?_⟩
  · simp [Real.cos_nat_mul_pi]; ring
  · simp [Real.sin_nat_mul_pi]
  · simp

/-- Exact projective bridge at $\alpha_0 = \pi$ on the major axis ($O = (x_0, 0)$):
`causticProj (ellipseCausticRay a b O n) π` is a nonzero multiple of
`![majorAxisCuspNegProj a b x₀ n 0, 0, majorAxisCuspNegProj a b x₀ n 1]`. -/
theorem causticProj_ellipseCausticRay_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x₀ : ℝ) (n : ℕ) :
    let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, 0]
    ellipseCausticRay a b O n Real.pi = (((n : ℝ) + 1) * Real.pi, 0) ∧
      Dynamics.causticProj (ellipseCausticRay a b O n) Real.pi = ((b ^ 2)⁻¹ ^ n) •
        ![majorAxisCuspNegProj a b x₀ n 0, 0, majorAxisCuspNegProj a b x₀ n 1] := by
  intro O
  have hphase : (Real.pi, (0 : ℝ)) ∈ Dynamics.ellipsePhaseSpace a b := by
    rw [Dynamics.mem_ellipsePhaseSpace_iff, Dynamics.confocalParam_apply]; simp [sq_pos_of_pos hb]
  obtain ⟨hpt, hproj⟩ := causticProj_axis_bridge ha hb n
    (O := O) (p := fun α ↦ x₀ * Real.sin α) (M := majorAxisMatrix a b) (v₀ := ![-x₀, 1])
    (fun α ↦ by simp [O]) (by simp) hphase
    (by simpa using (Real.hasDerivAt_sin Real.pi).const_mul x₀)
    (iterate_ellipseBilliardMap_pi ha hb n) (fderiv_iterate_ellipseBilliardMap_pi ha hb n x₀)
  refine ⟨hpt, hproj _ ?_ ?_ ?_⟩
  · rw [show ((n : ℝ) + 1) * Real.pi = ((n + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_nat_mul_pi]
    simp; ring
  · rw [show ((n : ℝ) + 1) * Real.pi = ((n + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_nat_mul_pi]
    simp
  · simp

/-- Exact projective bridge at $\alpha_0 = \pi / 2$ on the minor axis ($O = (0, y_0)$):
`causticProj (ellipseCausticRay a b O n) (π / 2)` is a nonzero multiple of
`![0, minorAxisCuspProj a b y₀ n 0, minorAxisCuspProj a b y₀ n 1]`. -/
theorem causticProj_ellipseCausticRay_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y₀ : ℝ)
    (n : ℕ) :
    let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y₀]
    ellipseCausticRay a b O n (Real.pi / 2) = (Real.pi / 2 + (n : ℝ) * Real.pi, 0) ∧
      Dynamics.causticProj (ellipseCausticRay a b O n) (Real.pi / 2) = ((-(a ^ 2)⁻¹) ^ n) •
        ![0, minorAxisCuspProj a b y₀ n 0, minorAxisCuspProj a b y₀ n 1] := by
  intro O
  have hphase : (Real.pi / 2, (0 : ℝ)) ∈ Dynamics.ellipsePhaseSpace a b := by
    rw [Dynamics.mem_ellipsePhaseSpace_iff, Dynamics.confocalParam_apply]; simp [sq_pos_of_pos ha]
  obtain ⟨hpt, hproj⟩ := causticProj_axis_bridge ha hb n
    (O := O) (p := fun α ↦ -y₀ * Real.cos α) (M := minorAxisMatrix a b) (v₀ := ![y₀, 1])
    (fun α ↦ by simp [O]) (by simp) hphase
    (by simpa using (Real.hasDerivAt_cos (Real.pi / 2)).const_mul (-y₀))
    (iterate_ellipseBilliardMap_pi_div_two ha hb n)
    (fderiv_iterate_ellipseBilliardMap_pi_div_two ha hb n y₀)
  refine ⟨hpt, hproj _ ?_ ?_ ?_⟩
  · rw [add_comm (Real.pi / 2), Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]; simp
  · rw [add_comm (Real.pi / 2), Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    simp; ring
  · simp

/-- Exact projective bridge at $\alpha_0 = -\pi / 2$ on the minor axis ($O = (0, y_0)$):
`causticProj (ellipseCausticRay a b O n) (-π / 2)` is a nonzero multiple of
`![0, minorAxisCuspNegProj a b y₀ n 0, minorAxisCuspNegProj a b y₀ n 1]`. -/
theorem causticProj_ellipseCausticRay_neg_pi_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (y₀ : ℝ) (n : ℕ) :
    let O : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, y₀]
    ellipseCausticRay a b O n (-(Real.pi / 2)) = (-(Real.pi / 2) + (n : ℝ) * Real.pi, 0) ∧
      Dynamics.causticProj (ellipseCausticRay a b O n) (-(Real.pi / 2)) =
        ((-(a ^ 2)⁻¹) ^ n) •
          ![0, minorAxisCuspNegProj a b y₀ n 0, minorAxisCuspNegProj a b y₀ n 1] := by
  intro O
  have hphase : (-(Real.pi / 2), (0 : ℝ)) ∈ Dynamics.ellipsePhaseSpace a b := by
    rw [Dynamics.mem_ellipsePhaseSpace_iff, Dynamics.confocalParam_apply]; simp [sq_pos_of_pos ha]
  obtain ⟨hpt, hproj⟩ := causticProj_axis_bridge ha hb n
    (O := O) (p := fun α ↦ -y₀ * Real.cos α) (M := minorAxisMatrix a b) (v₀ := ![-y₀, 1])
    (fun α ↦ by simp [O]) (by simp) hphase
    (by simpa using (Real.hasDerivAt_cos (-(Real.pi / 2))).const_mul (-y₀))
    (iterate_ellipseBilliardMap_neg_pi_div_two ha hb n)
    (fderiv_iterate_ellipseBilliardMap_neg_pi_div_two ha hb n y₀)
  refine ⟨hpt, hproj _ ?_ ?_ ?_⟩
  · rw [show -(Real.pi / 2) + (n : ℝ) * Real.pi = (n : ℝ) * Real.pi - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.sin_nat_mul_pi]; simp
  · rw [show -(Real.pi / 2) + (n : ℝ) * Real.pi = (n : ℝ) * Real.pi - Real.pi / 2 by ring,
      Real.sin_sub_pi_div_two, Real.cos_nat_mul_pi]
    simp [pow_succ]; ring
  · simp

end AxialReflectionAndAxisCusps

end Papers.arxiv_2406_11074
