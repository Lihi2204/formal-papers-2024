module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19181.OrbitSymmetries

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Half-Period Symmetry Conditions and Orbit-vs.-Object Equivalence

This module formalizes the half-period symmetry conditions for periodic orbits in the CR3BP, proves
invariance of `z^2` and both CR3BP primary distances from the differential identity
`z(s + T* - τ) z'(s + T* - τ) = -z(s + τ) z'(s + τ)`, establishes that `xz`-plane and `x`-axis
reflections generate half-period symmetry, and formalizes phase-parametrized orbits versus
state-space objects in the HR4BP (`arXiv:2402.19181`, Sections 2.1, 3.2, 4, and Appendix B.2).

## Main declarations

- **Half-period symmetry and norm invariance**: `IsHalfPeriodSymmetric`,
  `IsHalfPeriodSymmetric.z_sq_eq`, `IsHalfPeriodSymmetric.norm_pos_eq`,
  `IsHalfPeriodSymmetric.norm_cr3bpPrimaryVec1_eq`,
  `IsHalfPeriodSymmetric.norm_cr3bpPrimaryVec2_eq`.
- **CR3BP reflection symmetries**: `IsCr3bpSolution.planarReflect`, `IsCr3bpSolution.zReflect`,
  `IsCr3bpSolution.xAxisReflect`, `isHalfPeriodSymmetric_of_planarReflect`,
  `isHalfPeriodSymmetric_of_xAxisReflect`, `isHalfPeriodSymmetric_planarReflect_pos`,
  `isHalfPeriodSymmetric_xAxisReflect_pos`.
- **Orbits versus state-space objects**: `orbitStateSet`, `SameOrbitObject`,
  `IsHr4bpSolution.sameOrbitObject_comp_add_int_mul_pi`,
  `IsHr4bpSolution.symS1_symS2_sameOrbitObject`.

## Source correspondence

- `3_2_PHMF.tex`: `\label{eqn:HP21}` (lines 67-82).
- `A2_2_A2S2.tex`: invariance of `z^2` and primary distances
  (line 183).
- `4_POMR.tex`: orbits vs. state-space objects (lines 24-32).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_19181

/-! ### 1. Half-Period Symmetry Conditions and Primary Distance Invariance -/

/-- Half-period symmetry of a rotating-frame state trajectory `(r, v)` with period `TStar` about
initial phase `s` on `[0, TStar / 2]`. -/
def IsHalfPeriodSymmetric (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (TStar s : ℝ) : Prop :=
  ∀ τ ∈ Set.Icc (0 : ℝ) (TStar / 2),
    r (s + TStar - τ) 0 = r (s + τ) 0 ∧ v (s + TStar - τ) 0 = -v (s + τ) 0 ∧
    r (s + TStar - τ) 1 = -r (s + τ) 1 ∧ v (s + TStar - τ) 1 = v (s + τ) 1 ∧
    r (s + TStar - τ) 2 * v (s + TStar - τ) 2 = -(r (s + τ) 2 * v (s + τ) 2)

lemma isHalfPeriodSymmetric_def (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (TStar s : ℝ) :
    IsHalfPeriodSymmetric r v TStar s ↔
      ∀ τ ∈ Set.Icc (0 : ℝ) (TStar / 2),
        r (s + TStar - τ) 0 = r (s + τ) 0 ∧ v (s + TStar - τ) 0 = -v (s + τ) 0 ∧
        r (s + TStar - τ) 1 = -r (s + τ) 1 ∧ v (s + TStar - τ) 1 = v (s + τ) 1 ∧
        r (s + TStar - τ) 2 * v (s + TStar - τ) 2 = -(r (s + τ) 2 * v (s + τ) 2) := by rfl

@[simp] lemma isHalfPeriodSymmetric_iff (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (TStar s : ℝ) :
    IsHalfPeriodSymmetric r v TStar s ↔
      ∀ τ ∈ Set.Icc (0 : ℝ) (TStar / 2),
        r (s + TStar - τ) 0 = r (s + τ) 0 ∧ v (s + TStar - τ) 0 = -v (s + τ) 0 ∧
        r (s + TStar - τ) 1 = -r (s + τ) 1 ∧ v (s + TStar - τ) 1 = v (s + τ) 1 ∧
        r (s + TStar - τ) 2 * v (s + TStar - τ) 2 = -(r (s + τ) 2 * v (s + τ) 2) := by rfl

lemma IsHalfPeriodSymmetric.pos_zero {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s τ : ℝ}
    (hSym : IsHalfPeriodSymmetric r v TStar s) (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    r (s + TStar - τ) 0 = r (s + τ) 0 := (hSym τ hτ).1
lemma IsHalfPeriodSymmetric.vel_zero {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s τ : ℝ}
    (hSym : IsHalfPeriodSymmetric r v TStar s) (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    v (s + TStar - τ) 0 = -v (s + τ) 0 := (hSym τ hτ).2.1
lemma IsHalfPeriodSymmetric.pos_one {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s τ : ℝ}
    (hSym : IsHalfPeriodSymmetric r v TStar s) (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    r (s + TStar - τ) 1 = -r (s + τ) 1 := (hSym τ hτ).2.2.1
lemma IsHalfPeriodSymmetric.vel_one {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s τ : ℝ}
    (hSym : IsHalfPeriodSymmetric r v TStar s) (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    v (s + TStar - τ) 1 = v (s + τ) 1 := (hSym τ hτ).2.2.2.1
lemma IsHalfPeriodSymmetric.pos_mul_vel_two {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s τ : ℝ}
    (hSym : IsHalfPeriodSymmetric r v TStar s) (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    r (s + TStar - τ) 2 * v (s + TStar - τ) 2 = -(r (s + τ) 2 * v (s + τ) 2) :=
  (hSym τ hτ).2.2.2.2

private lemma hasDerivAt_coord_euclid {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : HasDerivAt γ w t) (i : Fin 3) :
    HasDerivAt (fun u ↦ γ u i) (w i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := γ t)).comp_hasDerivAt t hγ

/-- Along any differentiable trajectory `(r, v)` with derivative `v` and nonnegative period `TStar`,
half-period symmetry forces `r (s + TStar - τ) 2 ^ 2 = r (s + τ) 2 ^ 2` for every
`τ ∈ [0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.z_sq_eq {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s : ℝ}
    (hSym : IsHalfPeriodSymmetric r v TStar s) (hT : 0 ≤ TStar)
    (hDeriv : ∀ t, HasDerivAt r (v t) t) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    r (s + TStar - τ) 2 ^ 2 = r (s + τ) 2 ^ 2 := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · have hτ0 : τ = 0 := le_antisymm (by simpa using hτ.2) hτ.1
    subst hτ0; ring_nf
  · rcases hτ.2.eq_or_lt with rfl | hlt
    · rw [show s + TStar - TStar / 2 = s + TStar / 2 by ring]
    · let g : ℝ → ℝ := fun u ↦ r (s + TStar - u) 2 ^ 2 - r (s + u) 2 ^ 2
      let g' : ℝ → ℝ := fun u ↦
        -2 * (r (s + TStar - u) 2 * v (s + TStar - u) 2) - 2 * (r (s + u) 2 * v (s + u) 2)
      have hg : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
        have ht1 : HasDerivAt (fun x : ℝ ↦ s + TStar - x) (-1) u :=
          ((hasDerivAt_const u (s + TStar)).fun_sub (hasDerivAt_id' u)).congr_deriv (by ring)
        have ht2 : HasDerivAt (fun x : ℝ ↦ s + x) 1 u := (hasDerivAt_id' u).const_add s
        have hz1 : HasDerivAt (fun x ↦ r (s + TStar - x) 2) (-v (s + TStar - u) 2) u :=
          ((hasDerivAt_coord_euclid (hDeriv (s + TStar - u)) 2).comp u ht1).congr_deriv (by ring)
        have hz2 : HasDerivAt (fun x ↦ r (s + x) 2) (v (s + u) 2) u :=
          ((hasDerivAt_coord_euclid (hDeriv (s + u)) 2).comp u ht2).congr_deriv (by ring)
        have hsq1 := (hasDerivAt_pow 2 (r (s + TStar - u) 2)).comp u hz1
        have hsq2 := (hasDerivAt_pow 2 (r (s + u) 2)).comp u hz2
        refine (hsq1.fun_sub hsq2).congr_deriv ?_
        simp only [g', Nat.cast_ofNat]; ring
      have hcont : Continuous g := Differentiable.continuous fun u ↦ (hg u).differentiableAt
      obtain ⟨c, hc_mem, hc_eq⟩ :=
        exists_hasDerivAt_eq_slope g g' hlt hcont.continuousOn fun u _ ↦ hg u
      have hc_Icc : c ∈ Set.Icc (0 : ℝ) (TStar / 2) := ⟨hτ.1.trans hc_mem.1.le, hc_mem.2.le⟩
      have hg'c : g' c = 0 := by simp only [g', hSym.pos_mul_vel_two hc_Icc]; ring
      have hg_mid : g (TStar / 2) = 0 := by
        simp only [g, show s + TStar - TStar / 2 = s + TStar / 2 by ring, sub_self]
      have hden : TStar / 2 - τ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      rw [hg'c, hg_mid, eq_comm, div_eq_zero_iff] at hc_eq
      exact sub_eq_zero.mp (by linarith [hc_eq.resolve_right hden])

/-- Along any differentiable trajectory `(r, v)` with derivative `v` and nonnegative period `TStar`,
half-period symmetry makes the barycentric distance `‖r‖` symmetric across `TStar / 2` on
`[0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.norm_pos_eq {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s : ℝ}
    (hSym : IsHalfPeriodSymmetric r v TStar s) (hT : 0 ≤ TStar)
    (hDeriv : ∀ t, HasDerivAt r (v t) t) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    ‖r (s + TStar - τ)‖ = ‖r (s + τ)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three,
    hSym.pos_zero hτ, hSym.pos_one hτ, hSym.z_sq_eq hT hDeriv hτ]
  ring

/-- Along any differentiable trajectory `(r, v)` with derivative `v` and nonnegative period `TStar`,
half-period symmetry implies `‖cr3bpPrimaryVec1 μ (r (s + TStar - τ))‖ =
‖cr3bpPrimaryVec1 μ (r (s + τ))‖` for every `μ : ℝ` and `τ ∈ [0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.norm_cr3bpPrimaryVec1_eq
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s : ℝ}
    (hSym : IsHalfPeriodSymmetric r v TStar s) (hT : 0 ≤ TStar)
    (hDeriv : ∀ t, HasDerivAt r (v t) t) (μ : ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    ‖cr3bpPrimaryVec1 μ (r (s + TStar - τ))‖ = ‖cr3bpPrimaryVec1 μ (r (s + τ))‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [cr3bpPrimaryVec1_apply_zero, cr3bpPrimaryVec1_apply_one, cr3bpPrimaryVec1_apply_two,
    hSym.pos_zero hτ, hSym.pos_one hτ, hSym.z_sq_eq hT hDeriv hτ]
  ring

/-- Along any differentiable trajectory `(r, v)` with derivative `v` and nonnegative period `TStar`,
half-period symmetry implies `‖cr3bpPrimaryVec2 μ (r (s + TStar - τ))‖ =
‖cr3bpPrimaryVec2 μ (r (s + τ))‖` for every `μ : ℝ` and `τ ∈ [0, TStar / 2]`. -/
theorem IsHalfPeriodSymmetric.norm_cr3bpPrimaryVec2_eq
    {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s : ℝ}
    (hSym : IsHalfPeriodSymmetric r v TStar s) (hT : 0 ≤ TStar)
    (hDeriv : ∀ t, HasDerivAt r (v t) t) (μ : ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) (TStar / 2)) :
    ‖cr3bpPrimaryVec2 μ (r (s + TStar - τ))‖ = ‖cr3bpPrimaryVec2 μ (r (s + τ))‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [cr3bpPrimaryVec2_apply_zero, cr3bpPrimaryVec2_apply_one, cr3bpPrimaryVec2_apply_two,
    hSym.pos_zero hτ, hSym.pos_one hτ, hSym.z_sq_eq hT hDeriv hτ]
  ring

/-! ### 2. CR3BP Reflection Symmetries Generating `IsHalfPeriodSymmetric` -/

/-- Time-reversal `xz`-plane reflection symmetry of the autonomous CR3BP: for any `t₀ : ℝ`,
`(t ↦ planarReflectPos (r (t₀ - t)), t ↦ planarReflectVel (v (t₀ - t)))` is a CR3BP solution. -/
theorem IsCr3bpSolution.planarReflect {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (t₀ : ℝ) :
    IsCr3bpSolution μ (fun t ↦ planarReflectPos (r (t₀ - t)))
      (fun t ↦ planarReflectVel (v (t₀ - t))) := by
  have h0 : IsHr4bpSolution μ 0 r v := (isHr4bpSolution_zero_m μ r v).mpr hsol
  have hneg : IsCr3bpSolution μ (fun t ↦ planarReflectPos (r (-t)))
      (fun t ↦ planarReflectVel (v (-t))) := by
    simpa using (isHr4bpSolution_zero_m μ _ _).mp (h0.planarReflect_int_mul_pi_sub 0)
  have hshift := hneg.comp_add_left (-t₀)
  have hr_eq : (fun τ ↦ planarReflectPos (r (-(-t₀ + τ)))) =
      fun t ↦ planarReflectPos (r (t₀ - t)) :=
    funext fun τ ↦ congr_arg (planarReflectPos ∘ r) (by ring)
  have hv_eq : (fun τ ↦ planarReflectVel (v (-(-t₀ + τ)))) =
      fun t ↦ planarReflectVel (v (t₀ - t)) :=
    funext fun τ ↦ congr_arg (planarReflectVel ∘ v) (by ring)
  rwa [hr_eq, hv_eq] at hshift

/-- Out-of-plane `xy`-plane reflection symmetry of the autonomous CR3BP:
`(t ↦ zReflectVec (r t), t ↦ zReflectVec (v t))` is a CR3BP solution. -/
theorem IsCr3bpSolution.zReflect {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) :
    IsCr3bpSolution μ (fun t ↦ zReflectVec (r t)) (fun t ↦ zReflectVec (v t)) :=
  (isHr4bpSolution_zero_m μ _ _).mp (((isHr4bpSolution_zero_m μ r v).mpr hsol).zReflect)

/-- Time-reversal `x`-axis reflection symmetry of the autonomous CR3BP (sending `(x, y, z)` to
`(x, -y, -z)` and `(x', y', z')` to `(-x', y', z')` with `t ↦ t₀ - t`): composing `planarReflect`
with `zReflect` maps any CR3BP solution to a CR3BP solution. -/
theorem IsCr3bpSolution.xAxisReflect {μ : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsCr3bpSolution μ r v) (t₀ : ℝ) :
    IsCr3bpSolution μ (fun t ↦ zReflectVec (planarReflectPos (r (t₀ - t))))
      (fun t ↦ zReflectVec (planarReflectVel (v (t₀ - t)))) :=
  (hsol.planarReflect t₀).zReflect

/-- Any `TStar`-periodic state trajectory `(r, v)` fixed by `xz`-plane time-reversal about `s`
satisfies `IsHalfPeriodSymmetric r v TStar s` (covering planar Lyapunov and halo orbits crossing
the `xz`-plane orthogonally at `s`). -/
theorem isHalfPeriodSymmetric_of_planarReflect {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {TStar s : ℝ} (hr_per : Function.Periodic r TStar) (hv_per : Function.Periodic v TStar)
    (hr_sym : ∀ t, r (2 * s - t) = planarReflectPos (r t))
    (hv_sym : ∀ t, v (2 * s - t) = planarReflectVel (v t)) :
    IsHalfPeriodSymmetric r v TStar s := by
  intro τ _
  have hts : s + TStar - τ = (2 * s - (s + τ)) + TStar := by ring
  rw [hts, hr_per (2 * s - (s + τ)), hv_per (2 * s - (s + τ)), hr_sym (s + τ), hv_sym (s + τ)]
  simp [mul_neg]

/-- Any `TStar`-periodic state trajectory `(r, v)` fixed by `x`-axis time-reversal about `s`
satisfies `IsHalfPeriodSymmetric r v TStar s` (covering vertical figure-8 orbits crossing the
`x`-axis at `s`). -/
theorem isHalfPeriodSymmetric_of_xAxisReflect {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {TStar s : ℝ} (hr_per : Function.Periodic r TStar) (hv_per : Function.Periodic v TStar)
    (hr_sym : ∀ t, r (2 * s - t) = zReflectVec (planarReflectPos (r t)))
    (hv_sym : ∀ t, v (2 * s - t) = zReflectVec (planarReflectVel (v t))) :
    IsHalfPeriodSymmetric r v TStar s := by
  intro τ _
  have hts : s + TStar - τ = (2 * s - (s + τ)) + TStar := by ring
  rw [hts, hr_per (2 * s - (s + τ)), hv_per (2 * s - (s + τ)), hr_sym (s + τ), hv_sym (s + τ)]
  simp [neg_mul]

private lemma periodic_vel_of_hasDerivAt {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar : ℝ}
    (hDeriv : ∀ t, HasDerivAt r (v t) t) (hr_per : Function.Periodic r TStar) :
    Function.Periodic v TStar := by
  intro t
  have hshift : HasDerivAt (fun u ↦ r (u + TStar)) (v (t + TStar)) t := by
    have h := (hDeriv (t + TStar)).scomp t ((hasDerivAt_id' t).add_const TStar)
    rwa [one_smul] at h
  rw [show (fun u ↦ r (u + TStar)) = r from funext hr_per] at hshift
  exact hshift.unique (hDeriv t)

private lemma reflectVel_of_reflectPos_deriv {r v : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    {P V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (c : Fin 3 → ℝ)
    (hP : ∀ w i, P w i = c i * w i) (hV : ∀ w i, V w i = -c i * w i)
    (hDeriv : ∀ t, HasDerivAt r (v t) t) (hr_sym : ∀ t, r (2 * s - t) = P (r t)) :
    ∀ t, v (2 * s - t) = V (v t) := by
  intro t; ext i
  have ht : HasDerivAt (fun u : ℝ ↦ 2 * s - u) (-1) t :=
    ((hasDerivAt_const t (2 * s)).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have hlhs : HasDerivAt (fun u ↦ r (2 * s - u) i) (-v (2 * s - t) i) t :=
    ((hasDerivAt_coord_euclid (hDeriv (2 * s - t)) i).comp t ht).congr_deriv (by ring)
  have hrhs : HasDerivAt (fun u ↦ P (r u) i) (c i * v t i) t := by
    rw [show (fun u ↦ P (r u) i) = fun u ↦ c i * r u i from funext fun u ↦ hP (r u) i]
    exact (hasDerivAt_coord_euclid (hDeriv t) i).const_mul (c i)
  rw [show (fun u ↦ r (2 * s - u) i) = fun u ↦ P (r u) i from
    funext fun u ↦ congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) (hr_sym u)] at hlhs
  rw [hV (v t) i]; linarith [hlhs.unique hrhs]

/-- If a `TStar`-periodic differentiable trajectory `(r, v)` satisfies the `xz`-plane time-reversal
relation `r (2 * s - t) = planarReflectPos (r t)` about `s`, then both `s` and the antipodal
crossing `s + TStar / 2` satisfy `IsHalfPeriodSymmetric r v TStar`. -/
theorem isHalfPeriodSymmetric_planarReflect_pos {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {TStar s : ℝ} (hDeriv : ∀ t, HasDerivAt r (v t) t) (hr_per : Function.Periodic r TStar)
    (hr_sym : ∀ t, r (2 * s - t) = planarReflectPos (r t)) :
    IsHalfPeriodSymmetric r v TStar s ∧ IsHalfPeriodSymmetric r v TStar (s + TStar / 2) := by
  have hP : ∀ w (i : Fin 3), planarReflectPos w i = ![1, -1, 1] i * w i := fun w i ↦ by
    fin_cases i <;> simp
  have hV : ∀ w (i : Fin 3), planarReflectVel w i = -![1, -1, 1] i * w i := fun w i ↦ by
    fin_cases i <;> simp
  have hv_per := periodic_vel_of_hasDerivAt hDeriv hr_per
  have hr_half : ∀ t, r (2 * (s + TStar / 2) - t) = planarReflectPos (r t) := fun t ↦ by
    rw [show 2 * (s + TStar / 2) - t = (2 * s - t) + TStar by ring, hr_per (2 * s - t), hr_sym t]
  exact ⟨isHalfPeriodSymmetric_of_planarReflect hr_per hv_per hr_sym
      (reflectVel_of_reflectPos_deriv _ hP hV hDeriv hr_sym),
    isHalfPeriodSymmetric_of_planarReflect hr_per hv_per hr_half
      (reflectVel_of_reflectPos_deriv _ hP hV hDeriv hr_half)⟩

/-- If a `TStar`-periodic differentiable trajectory `(r, v)` satisfies the `x`-axis time-reversal
relation `r (2 * s - t) = zReflectVec (planarReflectPos (r t))` about `s`, then both `s` and
`s + TStar / 2` satisfy `IsHalfPeriodSymmetric r v TStar`. -/
theorem isHalfPeriodSymmetric_xAxisReflect_pos {r v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {TStar s : ℝ} (hDeriv : ∀ t, HasDerivAt r (v t) t) (hr_per : Function.Periodic r TStar)
    (hr_sym : ∀ t, r (2 * s - t) = zReflectVec (planarReflectPos (r t))) :
    IsHalfPeriodSymmetric r v TStar s ∧ IsHalfPeriodSymmetric r v TStar (s + TStar / 2) := by
  have hP : ∀ w (i : Fin 3), zReflectVec (planarReflectPos w) i = ![1, -1, -1] i * w i :=
    fun w i ↦ by fin_cases i <;> simp
  have hV : ∀ w (i : Fin 3), zReflectVec (planarReflectVel w) i = -![1, -1, -1] i * w i :=
    fun w i ↦ by fin_cases i <;> simp
  have hv_per := periodic_vel_of_hasDerivAt hDeriv hr_per
  have hr_half :
      ∀ t, r (2 * (s + TStar / 2) - t) = zReflectVec (planarReflectPos (r t)) := fun t ↦ by
    rw [show 2 * (s + TStar / 2) - t = (2 * s - t) + TStar by ring, hr_per (2 * s - t), hr_sym t]
  exact ⟨isHalfPeriodSymmetric_of_xAxisReflect hr_per hv_per hr_sym
      (reflectVel_of_reflectPos_deriv _ hP hV hDeriv hr_sym),
    isHalfPeriodSymmetric_of_xAxisReflect hr_per hv_per hr_half
      (reflectVel_of_reflectPos_deriv _ hP hV hDeriv hr_half)⟩

/-! ### 3. Orbits versus Geometric State-Space Objects in the HR4BP -/

/-- The geometric state-space object traversed by `(r, v)`: the set of states `(r τ, v τ)`
irrespective of the time parameter `τ`. -/
def orbitStateSet (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  Set.range (fun τ ↦ (r τ, v τ))

lemma orbitStateSet_def (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    orbitStateSet r v = Set.range (fun τ ↦ (r τ, v τ)) := by rfl
@[simp] lemma mem_orbitStateSet_iff (r v : ℝ → EuclideanSpace ℝ (Fin 3))
    (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    X ∈ orbitStateSet r v ↔ ∃ τ, (r τ, v τ) = X := by rfl

/-- Equivalence relation stating that two trajectories `(r₁, v₁)` and `(r₂, v₂)` trace the exact
same geometric state-space object irrespective of time parametrization. -/
def SameOrbitObject (r₁ v₁ r₂ v₂ : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  orbitStateSet r₁ v₁ = orbitStateSet r₂ v₂

lemma sameOrbitObject_def (r₁ v₁ r₂ v₂ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    SameOrbitObject r₁ v₁ r₂ v₂ ↔ orbitStateSet r₁ v₁ = orbitStateSet r₂ v₂ := by rfl
@[simp] lemma sameOrbitObject_iff (r₁ v₁ r₂ v₂ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    SameOrbitObject r₁ v₁ r₂ v₂ ↔ orbitStateSet r₁ v₁ = orbitStateSet r₂ v₂ := by rfl
lemma SameOrbitObject.refl (r v : ℝ → EuclideanSpace ℝ (Fin 3)) : SameOrbitObject r v r v := by rfl
lemma SameOrbitObject.symm {r₁ v₁ r₂ v₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : SameOrbitObject r₁ v₁ r₂ v₂) : SameOrbitObject r₂ v₂ r₁ v₁ := by exact Eq.symm h
lemma SameOrbitObject.trans {r₁ v₁ r₂ v₂ r₃ v₃ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁₂ : SameOrbitObject r₁ v₁ r₂ v₂) (h₂₃ : SameOrbitObject r₂ v₂ r₃ v₃) :
    SameOrbitObject r₁ v₁ r₃ v₃ := by exact Eq.trans h₁₂ h₂₃

/-- Shifting time by `τ ↦ τ + c` preserves the geometric state-space object `orbitStateSet`. -/
@[simp] theorem orbitStateSet_comp_add_right (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    orbitStateSet (fun τ ↦ r (τ + c)) (fun τ ↦ v (τ + c)) = orbitStateSet r v := by
  ext X; simp only [mem_orbitStateSet_iff]
  exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨τ + c, hτ⟩, fun ⟨τ, hτ⟩ ↦ ⟨τ - c, by simpa [sub_add_cancel] using hτ⟩⟩

/-- Shifting time by `τ ↦ c + τ` preserves the geometric state-space object `orbitStateSet`. -/
@[simp] theorem orbitStateSet_comp_add_left (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    orbitStateSet (fun τ ↦ r (c + τ)) (fun τ ↦ v (c + τ)) = orbitStateSet r v := by
  simpa [add_comm] using orbitStateSet_comp_add_right r v c

/-- Reversing time via `τ ↦ c - τ` preserves the geometric state-space object `orbitStateSet`. -/
@[simp] theorem orbitStateSet_comp_sub (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    orbitStateSet (fun τ ↦ r (c - τ)) (fun τ ↦ v (c - τ)) = orbitStateSet r v := by
  ext X; simp only [mem_orbitStateSet_iff]
  exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨c - τ, hτ⟩, fun ⟨τ, hτ⟩ ↦ ⟨c - τ, by simpa [sub_sub_cancel] using hτ⟩⟩

/-- Any phase shift `τ ↦ τ + c` yields the same geometric object (`SameOrbitObject`). -/
theorem sameOrbitObject_comp_add_right (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    SameOrbitObject (fun τ ↦ r (τ + c)) (fun τ ↦ v (τ + c)) r v := by simp

/-- Any phase shift `τ ↦ c + τ` yields the same geometric object (`SameOrbitObject`). -/
theorem sameOrbitObject_comp_add_left (r v : ℝ → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    SameOrbitObject (fun τ ↦ r (c + τ)) (fun τ ↦ v (c + τ)) r v := by simp

/-- Shifting an HR4BP solution `(r, v)` by an integer multiple `k * π` produces an HR4BP solution
belonging to the same `orbitStateSet`, which is a distinct phase-parametrized orbit if and only if
`r` is not `k * π`-periodic (for example, a `2π`-periodic orbit shifted by `π`). -/
theorem IsHr4bpSolution.sameOrbitObject_comp_add_int_mul_pi
    {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v) (k : ℤ) :
    let r' := fun τ ↦ r (τ + (k : ℝ) * Real.pi)
    let v' := fun τ ↦ v (τ + (k : ℝ) * Real.pi)
    IsHr4bpSolution μ m r' v' ∧ SameOrbitObject r' v' r v ∧
      ((fun τ ↦ (r' τ, v' τ)) ≠ (fun τ ↦ (r τ, v τ)) ↔
        ¬ Function.Periodic r ((k : ℝ) * Real.pi)) := by
  refine ⟨hsol.comp_add_int_mul_pi k, sameOrbitObject_comp_add_right r v _, not_iff_not.mpr ?_⟩
  refine ⟨fun heq τ ↦ (Prod.mk.inj (congr_fun heq τ)).1, fun hr_per ↦ ?_⟩
  have hv_per : Function.Periodic v ((k : ℝ) * Real.pi) := hsol.periodic_vel hr_per
  exact funext fun τ ↦ Prod.ext (hr_per τ) (hv_per τ)

/-- The `S₁`-reflected HR4BP trajectory (`n = 2 * k`) and `S₂`-reflected HR4BP trajectory
(`n = 2 * k + 1`) differ by an exact `π`-shift in `τ`, hence trace the exact same geometric object
`orbitStateSet`, while forming distinct parametrized orbits iff `r` is not `π`-periodic. -/
theorem IsHr4bpSolution.symS1_symS2_sameOrbitObject
    {μ m : ℝ} {r v : ℝ → EuclideanSpace ℝ (Fin 3)} (hsol : IsHr4bpSolution μ m r v) (k : ℤ) :
    let r₁ := fun τ ↦ planarReflectPos (r (((2 * k : ℤ) : ℝ) * Real.pi - τ))
    let v₁ := fun τ ↦ planarReflectVel (v (((2 * k : ℤ) : ℝ) * Real.pi - τ))
    let r₂ := fun τ ↦ planarReflectPos (r (((2 * k + 1 : ℤ) : ℝ) * Real.pi - τ))
    let v₂ := fun τ ↦ planarReflectVel (v (((2 * k + 1 : ℤ) : ℝ) * Real.pi - τ))
    IsHr4bpSolution μ m r₁ v₁ ∧ IsHr4bpSolution μ m r₂ v₂ ∧
      (∀ τ, (r₂ (τ + Real.pi), v₂ (τ + Real.pi)) = (r₁ τ, v₁ τ)) ∧ SameOrbitObject r₁ v₁ r₂ v₂ ∧
      ((fun τ ↦ (r₁ τ, v₁ τ)) ≠ (fun τ ↦ (r₂ τ, v₂ τ)) ↔ ¬ Function.Periodic r Real.pi) := by
  intro r₁ v₁ r₂ v₂
  have hshift : ∀ τ, (r₂ (τ + Real.pi), v₂ (τ + Real.pi)) = (r₁ τ, v₁ τ) := fun τ ↦ by
    have harg : ((2 * k + 1 : ℤ) : ℝ) * Real.pi - (τ + Real.pi) =
        ((2 * k : ℤ) : ℝ) * Real.pi - τ := by push_cast; ring
    simp only [r₁, v₁, r₂, v₂, harg]
  have hobj : SameOrbitObject r₁ v₁ r₂ v₂ := by
    rw [sameOrbitObject_iff]
    have hr_eq : r₁ = fun τ ↦ r₂ (τ + Real.pi) := funext fun τ ↦ (Prod.mk.inj (hshift τ)).1.symm
    have hv_eq : v₁ = fun τ ↦ v₂ (τ + Real.pi) := funext fun τ ↦ (Prod.mk.inj (hshift τ)).2.symm
    rw [hr_eq, hv_eq, orbitStateSet_comp_add_right]
  refine ⟨(hsol.symS1 k).1, (hsol.symS2 k).1, hshift, hobj, not_iff_not.mpr ?_⟩
  constructor
  · intro heq u
    have hτ := (Prod.mk.inj (congr_fun heq (((2 * k : ℤ) : ℝ) * Real.pi - u))).1
    have h1 := congr_arg planarReflectPos hτ
    simp only [r₁, r₂, planarReflectPos_planarReflectPos] at h1
    have ha1 : ((2 * k : ℤ) : ℝ) * Real.pi - (((2 * k : ℤ) : ℝ) * Real.pi - u) = u := by ring
    have ha2 : ((2 * k + 1 : ℤ) : ℝ) * Real.pi - (((2 * k : ℤ) : ℝ) * Real.pi - u) =
        u + Real.pi := by push_cast; ring
    rw [ha1, ha2] at h1; exact h1.symm
  · intro hr_per
    have hv_per : Function.Periodic v Real.pi := hsol.periodic_vel hr_per
    funext τ
    have harg : ((2 * k + 1 : ℤ) : ℝ) * Real.pi - τ =
        (((2 * k : ℤ) : ℝ) * Real.pi - τ) + Real.pi := by push_cast; ring
    exact Prod.ext (by simp only [r₁, r₂, harg, hr_per _]) (by simp only [v₁, v₂, harg, hv_per _])

end Papers.arxiv_2402_19181

end

end
