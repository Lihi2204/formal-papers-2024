module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marianna Euler, Norbert Euler, "On
   2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations",
   arXiv:2406.07425 (v2), https://arxiv.org/abs/2406.07425v2, DOI:
   https://doi.org/10.46298/ocnmp.13765. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07425.ThirdOrderLinks.Common
public import Papers.arxiv_2406_07425.ThirdOrderLinks.Subcase12And13a

import Papers.arxiv_2406_07425.RecursionOperators.GeneralIntegro
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 3, Subcase 1.3b: Logarithmic Potentialisation, Erratum Repair, and Recursion Operator

This module formalizes Subcase 1.3b of Section 3 of `arXiv:2406.07425v2` under standard Lean axioms,
including the repair and formal disproof of the printed exponent typo in `main.tex` lines 916, 920:

- `subcase13bThirdOrderRHS` (eq. (3.19)) and `subcase13bSecondOrderRHS` ($V_t = -1/V_{xx}$,
  eq. (3.22));
- repaired zero-order potentialisation links `subcase13b_potentialisation_link_from_v`
  ($V_x = 2^{-1/3} \ln(v_x)$ from (3.14)) and `subcase13b_potentialisation_link_from_u`
  ($V_x = 2^{-1/3} \ln|u_{xx}|$ directly from (3.13));
- explicit counterexamples `subcase13b_printed_exponent_counterexample` and
  `subcase13b_printed_exponent_counterexample_from_u` refuting the printed exponent $2^{-1/2}$;
- Lie-Bäcklund invariance `subcase13b_isLieBacklundSymmetry`, integro-differential recursion
  operator `subcase13bRecursionOp` (eqs. (3.24a)–(3.24d)) verified via
  `isIntegroRecursionOpOn_of_components` (`subcase13b_isIntegroRecursionOp`), and hierarchy flows
  `subcase13b_hierarchyFlow_applyWithPrimitive` and `subcase13b_hierarchyFlow_applyAt`.

## Main declarations

- `Papers.arxiv_2406_07425.subcase13bThirdOrderRHS`,
  `Papers.arxiv_2406_07425.subcase13bSecondOrderRHS`,
  `Papers.arxiv_2406_07425.subcase13bRecursionOp`
- `Papers.arxiv_2406_07425.subcase13b_potentialisation_link_from_v`,
  `Papers.arxiv_2406_07425.subcase13b_potentialisation_link_from_u`,
  `Papers.arxiv_2406_07425.subcase13b_printed_exponent_counterexample`,
  `Papers.arxiv_2406_07425.subcase13b_printed_exponent_counterexample_from_u`
- `Papers.arxiv_2406_07425.subcase13b_isLieBacklundSymmetry`,
  `Papers.arxiv_2406_07425.subcase13b_isIntegroRecursionOp`,
  `Papers.arxiv_2406_07425.subcase13b_hierarchyFlow_applyWithPrimitive`,
  `Papers.arxiv_2406_07425.subcase13b_hierarchyFlow_applyAt`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v2`), Section 3, lines 908–952
  (`\label{vt-3rd-case13-add1}`, eqs. (3.19)–(3.24d)).

## Formalization Notes

In `main.tex` lines 916 and 920 (eqs. (3.20)–(3.21)), the printed exponent $2^{-1/2}$ in
$V_x = 2^{-1/2}\ln(v_x)$ and $V_x = 2^{-1/2}\ln|-u_{xx}|$ must be $2^{-1/3}$ to match (3.19).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07425

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Private calculus and real-power utilities -/

private theorem hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ s, f s = g s) (hd : f' = g') : HasDerivAt g g' x := by
  have heq : f = g := funext hfg
  exact heq ▸ hd ▸ hf

private theorem hasDerivAt_iteratedDeriv {f : ℝ → ℝ} (k : ℕ) {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hk : (k : ℕ∞) < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr hk) x).hasDerivAt

private theorem hasDerivAt_0 {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f)
    (h0 : (0 : ℕ∞) < n) (s : ℝ) : HasDerivAt f (deriv f s) s := by
  have h := hasDerivAt_iteratedDeriv 0 hf h0 s
  simpa using h

private theorem hasDerivAt_1 {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f)
    (h1 : (1 : ℕ∞) < n) (s : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
  have h := hasDerivAt_iteratedDeriv 1 hf h1 s
  simpa using h

private theorem hasDerivAt_sq' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f x * f') x := by
  convert hf.pow 2 using 1
  simp only [Nat.cast_ofNat]
  ring

private theorem hasDerivAt_cube' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ f s ^ 3) (3 * f x ^ 2 * f') x := by
  convert hf.pow 3 using 1

private theorem iteratedDeriv_two_eq_of_eventually {f f' : ℝ → ℝ} {f'' x : ℝ}
    (h1 : ∀ᶠ s in 𝓝 x, HasDerivAt f (f' s) s) (h2 : HasDerivAt f' f'' x) :
    iteratedDeriv 2 f x = f'' := by
  have heq : deriv f =ᶠ[𝓝 x] f' := h1.mono fun _ hs ↦ hs.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  exact h2.deriv

private theorem two_rpow_neg_one_third_cube : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = 1 / 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private theorem two_rpow_neg_two_third_eq :
    (2 : ℝ) ^ (-(2 / 3 : ℝ)) = ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-! ### Subcase 1.3b definitions -/

/-- Right-hand side of (3.19):
$V_t = \frac{V_{xxx}}{V_{xx}^3} - 3 \cdot 2^{-2/3} \frac{1}{V_{xx}} - 2^{-1/3} x$. -/
noncomputable def subcase13bThirdOrderRHS (x _V₀ _V₁ V₂ V₃ : ℝ) : ℝ :=
  V₃ / V₂ ^ 3 - 3 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (1 / V₂) - (2 : ℝ) ^ (-(1 / 3 : ℝ)) * x

theorem subcase13bThirdOrderRHS_def :
    subcase13bThirdOrderRHS = fun x _V₀ _V₁ V₂ V₃ ↦
      V₃ / V₂ ^ 3 - 3 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (1 / V₂) - (2 : ℝ) ^ (-(1 / 3 : ℝ)) * x := by
  rfl

@[simp, grind =]
theorem subcase13bThirdOrderRHS_apply (x V₀ V₁ V₂ V₃ : ℝ) :
    subcase13bThirdOrderRHS x V₀ V₁ V₂ V₃ =
      V₃ / V₂ ^ 3 - 3 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (1 / V₂) - (2 : ℝ) ^ (-(1 / 3 : ℝ)) * x := by
  rfl

/-- Right-hand side of (3.22): $V_t = -1 / V_{xx}$. -/
noncomputable def subcase13bSecondOrderRHS (V₀ V₁ V₂ : ℝ) : ℝ := negPowVxxRHS 0 V₀ V₁ V₂

theorem subcase13bSecondOrderRHS_def :
    subcase13bSecondOrderRHS = negPowVxxRHS 0 := by
  rfl

@[simp, grind =]
theorem subcase13bSecondOrderRHS_apply (V₀ V₁ V₂ : ℝ) :
    subcase13bSecondOrderRHS V₀ V₁ V₂ = -1 / V₂ := by
  simp only [subcase13bSecondOrderRHS, negPowVxxRHS_apply, pow_zero]

/-- Integro-differential recursion operator $R_{131}[V]$ in Subcase 1.3b
(eqs. (3.24a)–(3.24d)). -/
noncomputable def subcase13bRecursionOp : IntegroDiffOp where
  g1 _V₀ _V₁ V₂ := 1 / V₂
  g0 _V₀ _V₁ _V₂ := 3 * (2 : ℝ) ^ (-(2 / 3 : ℝ))
  symmFactor _V₀ _V₁ _V₂ := 1
  cosymmFactor _V₀ _V₁ V₂ := (2 : ℝ) ^ (-(1 / 3 : ℝ)) * V₂

@[simp, grind =]
theorem subcase13bRecursionOp_g1 (V₀ V₁ V₂ : ℝ) :
    subcase13bRecursionOp.g1 V₀ V₁ V₂ = 1 / V₂ := by
  rfl

@[simp, grind =]
theorem subcase13bRecursionOp_g0 (V₀ V₁ V₂ : ℝ) :
    subcase13bRecursionOp.g0 V₀ V₁ V₂ = 3 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
  rfl

@[simp, grind =]
theorem subcase13bRecursionOp_symmFactor (V₀ V₁ V₂ : ℝ) :
    subcase13bRecursionOp.symmFactor V₀ V₁ V₂ = 1 := by
  rfl

@[simp, grind =]
theorem subcase13bRecursionOp_cosymmFactor (V₀ V₁ V₂ : ℝ) :
    subcase13bRecursionOp.cosymmFactor V₀ V₁ V₂ = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * V₂ := by
  rfl

/-! ### Potentialisation links and printed-exponent counterexamples -/

private theorem subcase13b_log_link_core {x : ℝ} {U : Set ℝ} {f V : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hf : ContDiff ℝ 3 f) (hV : ContDiff ℝ 4 V)
    (hlink : ∀ s ∈ U, deriv V s = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (f s))
    (hf0 : f x ≠ 0) (hf1 : deriv f x ≠ 0) :
    deriv (evalThirdOrder subcase13bThirdOrderRHS V) x =
      (2 : ℝ) ^ (-(1 / 3 : ℝ)) *
        (deriv (fun s ↦
          2 * f s ^ 3 * iteratedDeriv 2 f s / deriv f s ^ 3 - 3 * f s ^ 2 / deriv f s) x /
          f x) := by
  let c : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hc_ne : c ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hc3 : c ^ 3 = 1 / 2 := two_rpow_neg_one_third_cube
  have hc_sq : (2 : ℝ) ^ (-(2 / 3 : ℝ)) = c ^ 2 := two_rpow_neg_two_third_eq
  let f₁ := deriv f
  let f₂ := iteratedDeriv 2 f
  let f₃ := iteratedDeriv 3 f
  have hf₀d : ∀ s, HasDerivAt f (f₁ s) s := hasDerivAt_0 hf (by norm_num)
  have hf₁d : ∀ s, HasDerivAt f₁ (f₂ s) s := hasDerivAt_1 hf (by norm_num)
  have hf₂d : ∀ s, HasDerivAt f₂ (f₃ s) s := hasDerivAt_iteratedDeriv 2 hf (by norm_num)
  have hf0_ev : ∀ᶠ s in 𝓝 x, f s ≠ 0 := (hf₀d x).continuousAt.eventually (isOpen_ne.mem_nhds hf0)
  have hf1_ev : ∀ᶠ s in 𝓝 x, f₁ s ≠ 0 := (hf₁d x).continuousAt.eventually (isOpen_ne.mem_nhds hf1)
  have hV₁_ev : ∀ᶠ s in 𝓝 x, deriv V s = c * Real.log (f s) := (hU.eventually_mem hxU).mono hlink
  have hV₂_ev : ∀ᶠ s in 𝓝 x, iteratedDeriv 2 V s = c * (f₁ s / f s) := by
    filter_upwards [eventually_eventually_nhds.mpr hV₁_ev, hf0_ev] with s hs1 h0
    have h1' : ∀ᶠ t in 𝓝 s, HasDerivAt V (c * Real.log (f t)) t := hs1.mono fun t ht ↦ by
      have hd := hasDerivAt_0 hV (by norm_num) t
      rwa [ht] at hd
    exact iteratedDeriv_two_eq_of_eventually h1' (((hf₀d s).log h0).const_mul c)
  have hV₃_ev : ∀ᶠ s in 𝓝 x, iteratedDeriv 3 V s =
      c * ((f₂ s * f s - f₁ s ^ 2) / f s ^ 2) := by
    filter_upwards [eventually_eventually_nhds.mpr hV₂_ev, hf0_ev] with s hs2 h0
    have heq : iteratedDeriv 2 V =ᶠ[𝓝 s] fun t ↦ c * (f₁ t / f t) := hs2
    rw [iteratedDeriv_succ (n := 2), heq.deriv_eq]
    exact (hasDerivAt_of_eq (((hf₁d s).div (hf₀d s) h0).const_mul c)
      (fun _ ↦ by simp only [Pi.div_apply]) (by ring)).deriv
  let lhsExpr : ℝ → ℝ := fun s ↦
    c * (2 * f s ^ 2 * f₂ s / f₁ s ^ 3 - 5 * f s / f₁ s - s)
  have hlhs_ev : evalThirdOrder subcase13bThirdOrderRHS V =ᶠ[𝓝 x] lhsExpr := by
    filter_upwards [hV₂_ev, hV₃_ev, hf0_ev, hf1_ev] with s hV2 hV3 h0 h1
    simp only [evalThirdOrder_apply, subcase13bThirdOrderRHS_apply, hV2, hV3, hc_sq, lhsExpr]
    have hc_def : (2 : ℝ) ^ (-(1 / 3 : ℝ)) = c := rfl
    rw [hc_def]
    field_simp [hc_ne, h0, h1]
    rw [hc3]
    ring
  let d1f : ℝ → ℝ := fun s ↦ 2 * f s ^ 3 * f₂ s / f₁ s ^ 3 - 3 * f s ^ 2 / f₁ s
  have hd1f : HasDerivAt d1f _ x :=
    hasDerivAt_of_eq
      ((((((hf₀d x).pow 3).const_mul 2).mul (hf₂d x)).div
          ((hf₁d x).pow 3) (pow_ne_zero 3 hf1)).sub
        ((((hf₀d x).pow 2).const_mul 3).div (hf₁d x) hf1))
      (fun _ ↦ rfl) rfl
  have hdL : HasDerivAt lhsExpr _ x :=
    hasDerivAt_of_eq
      (((((((hf₀d x).pow 2).const_mul 2).mul (hf₂d x)).div
          ((hf₁d x).pow 3) (pow_ne_zero 3 hf1)).sub
        (((hf₀d x).const_mul 5).div (hf₁d x) hf1)).sub (hasDerivAt_id x) |>.const_mul c)
      (fun _ ↦ rfl) rfl
  rw [hlhs_ev.deriv_eq, hdL.deriv]
  change _ = c * (deriv d1f x / f x)
  rw [hd1f.deriv]
  dsimp [f₁, f₂, f₃]
  field_simp [hf0, hf1]
  ring

/-- Repaired zero-order potentialisation link $V_x = 2^{-1/3} \ln(v_x)$ between (3.14) and (3.19)
(fixing the printed exponent $2^{-1/2}$ in `main.tex` line 916). -/
theorem subcase13b_potentialisation_link_from_v {x : ℝ} {U : Set ℝ} {v V : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hv : ContDiff ℝ 5 v) (hV : ContDiff ℝ 4 V)
    (hlink : ∀ s ∈ U, deriv V s = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (deriv v s))
    (hv1 : 0 < deriv v x) (hv2 : iteratedDeriv 2 v x ≠ 0) :
    deriv (evalThirdOrder subcase13bThirdOrderRHS V) x =
      (2 : ℝ) ^ (-(1 / 3 : ℝ)) *
        (deriv (evalThirdOrder subcase13aThirdOrderRHS v) x / deriv v x) := by
  have hv₁_cd : ContDiff ℝ 3 (deriv v) := by
    have hv' : ContDiff ℝ 4 (deriv v) :=
      (contDiff_succ_iff_deriv.mp (by exact_mod_cast hv : ContDiff ℝ ((4 : ℕ∞) + 1) v)).2.2
    exact hv'.of_le (by norm_num)
  have hf1 : deriv (deriv v) x ≠ 0 := by
    rwa [show deriv (deriv v) x = iteratedDeriv 2 v x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  have h := subcase13b_log_link_core hU hxU hv₁_cd hV hlink hv1.ne' hf1
  have heq : evalThirdOrder subcase13aThirdOrderRHS v = fun s ↦
      2 * deriv v s ^ 3 * iteratedDeriv 2 (deriv v) s / deriv (deriv v) s ^ 3 -
        3 * deriv v s ^ 2 / deriv (deriv v) s := by
    ext s
    simp only [evalThirdOrder_apply, subcase13aThirdOrderRHS_apply]
    rw [show deriv (deriv v) s = iteratedDeriv 2 v s by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show iteratedDeriv 2 (deriv v) s = iteratedDeriv 3 v s by rw [← iteratedDeriv_succ']]
  rwa [← heq] at h

/-- Repaired zero-order potentialisation link $V_x = 2^{-1/3} \ln|u_{xx}|$ directly between (3.13)
and (3.19) (fixing the printed exponent $2^{-1/2}$ in `main.tex` line 920). -/
theorem subcase13b_potentialisation_link_from_u {x : ℝ} {U : Set ℝ} {u V : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hu : ContDiff ℝ 5 u) (hV : ContDiff ℝ 4 V)
    (hlink : ∀ s ∈ U, deriv V s = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log |iteratedDeriv 2 u s|)
    (hu2 : iteratedDeriv 2 u x ≠ 0) (hu3 : iteratedDeriv 3 u x ≠ 0) :
    deriv (evalThirdOrder subcase13bThirdOrderRHS V) x =
      (2 : ℝ) ^ (-(1 / 3 : ℝ)) *
        (iteratedDeriv 2 (evalThirdOrder subcase13OriginalRHS u) x / iteratedDeriv 2 u x) := by
  have hlink' : ∀ s ∈ U, deriv V s = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log (iteratedDeriv 2 u s) :=
    fun s hs ↦ by rw [← Real.log_abs]; exact hlink s hs
  have hu2_cd : ContDiff ℝ 3 (iteratedDeriv 2 u) := by
    have hu1 : ContDiff ℝ 4 (deriv u) :=
      (contDiff_succ_iff_deriv.mp (by exact_mod_cast hu : ContDiff ℝ ((4 : ℕ∞) + 1) u)).2.2
    rw [show iteratedDeriv 2 u = deriv (deriv u) from
      funext fun s ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (contDiff_succ_iff_deriv.mp (by exact_mod_cast hu1 : ContDiff ℝ ((3 : ℕ∞) + 1) _)).2.2
  have hf1 : deriv (iteratedDeriv 2 u) x ≠ 0 := by rwa [← iteratedDeriv_succ (n := 2)]
  have h := subcase13b_log_link_core hU hxU hu2_cd hV hlink' hu2 hf1
  have hu₂ := hasDerivAt_iteratedDeriv 2 hu (by norm_num)
  have hu₃ := hasDerivAt_iteratedDeriv 3 hu (by norm_num)
  have hu3_ev : ∀ᶠ s in 𝓝 x, iteratedDeriv 3 u s ≠ 0 :=
    (hu₃ x).continuousAt.eventually (isOpen_ne.mem_nhds hu3)
  have hd1U_ev : deriv (evalThirdOrder subcase13OriginalRHS u) =ᶠ[𝓝 x] fun s ↦
      2 * iteratedDeriv 2 u s ^ 3 * iteratedDeriv 2 (iteratedDeriv 2 u) s /
          deriv (iteratedDeriv 2 u) s ^ 3 -
        3 * iteratedDeriv 2 u s ^ 2 / deriv (iteratedDeriv 2 u) s := by
    filter_upwards [hu3_ev] with s h3s
    have hd := (hasDerivAt_cube' (hu₂ s)).neg.div (hasDerivAt_sq' (hu₃ s)) (pow_ne_zero 2 h3s)
    refine (hasDerivAt_of_eq hd (fun t ↦ by
      simp only [evalThirdOrder_apply, subcase13OriginalRHS_apply, Pi.div_apply, Pi.neg_apply])
      ?_).deriv
    simp only [Pi.neg_apply]
    rw [show deriv (iteratedDeriv 2 u) s = iteratedDeriv 3 u s by
          rw [← iteratedDeriv_succ (n := 2)],
      show iteratedDeriv 2 (iteratedDeriv 2 u) s = iteratedDeriv 4 u s by
        rw [iteratedDeriv_succ, iteratedDeriv_one, ← iteratedDeriv_succ (n := 2),
          ← iteratedDeriv_succ (n := 3)]]
    field_simp [h3s]
    ring
  have hd2_U : iteratedDeriv 2 (evalThirdOrder subcase13OriginalRHS u) x =
      deriv (fun s ↦ 2 * iteratedDeriv 2 u s ^ 3 * iteratedDeriv 2 (iteratedDeriv 2 u) s /
          deriv (iteratedDeriv 2 u) s ^ 3 -
        3 * iteratedDeriv 2 u s ^ 2 / deriv (iteratedDeriv 2 u) s) x := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hd1U_ev.deriv_eq]
  rw [h, hd2_U]

private theorem subcase13b_counterexample_V_deriv :
    let V : ℝ → ℝ := fun s ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * s ^ 2 / 2
    (∀ s, deriv V s = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * s) ∧
      deriv (evalThirdOrder subcase13bThirdOrderRHS V) 0 = -(2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
  intro V
  have hdV : deriv V = fun s ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * s := by
    ext s
    exact (hasDerivAt_of_eq (((hasDerivAt_id s).pow 2).const_mul ((2 : ℝ) ^ (-(1 / 2 : ℝ)) / 2))
      (fun _ ↦ by dsimp [V]; ring) (by simp only [id_eq, Nat.cast_ofNat]; ring)).deriv
  have hV2 : iteratedDeriv 2 V = fun _ ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdV]
    exact (hasDerivAt_of_eq ((hasDerivAt_id s).const_mul ((2 : ℝ) ^ (-(1 / 2 : ℝ))))
      (fun _ ↦ rfl) (by simp)).deriv
  have hV3 : iteratedDeriv 3 V = fun _ ↦ 0 := by
    ext s
    rw [iteratedDeriv_succ (n := 2), hV2, deriv_const]
  refine ⟨fun s ↦ congrFun hdV s, ?_⟩
  have hd := ((hasDerivAt_id (0 : ℝ)).const_mul (-(2 : ℝ) ^ (-(1 / 3 : ℝ)))).add_const
    (-3 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (1 / (2 : ℝ) ^ (-(1 / 2 : ℝ))))
  exact (hasDerivAt_of_eq hd (fun s ↦ by
    simp [evalThirdOrder_apply, subcase13bThirdOrderRHS_apply, hV2, hV3]; ring)
    (by simp)).deriv

private theorem two_rpow_neg_third_ne_neg_half :
    (2 : ℝ) ^ (-(1 / 3 : ℝ)) ≠ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro heq
  have h6 : ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 6 = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 6 := by rw [heq]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h6
  norm_num at h6

/-- Counterexample refuting the printed exponent $2^{-1/2}$ in (3.20) (`main.tex` line 916):
for $v(s) = \exp(s)$ and $V(s) = 2^{-1/2} s^2 / 2$, $V'(s) = 2^{-1/2} \ln(v'(s))$ everywhere,
yet $D_x(\Phi_{13b}[V])(0) = -2^{-1/3} \ne -2^{-1/2} = 2^{-1/2} D_x(\Phi_{13a}[v])(0)/v'(0)$. -/
theorem subcase13b_printed_exponent_counterexample :
    let v : ℝ → ℝ := Real.exp
    let V : ℝ → ℝ := fun s ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * s ^ 2 / 2
    (∀ s, deriv V s = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (deriv v s)) ∧
    deriv (evalThirdOrder subcase13bThirdOrderRHS V) 0 ≠
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (deriv (evalThirdOrder subcase13aThirdOrderRHS v) 0 / deriv v 0) := by
  intro v V
  obtain ⟨hdV, hdL⟩ := subcase13b_counterexample_V_deriv
  have hdv : deriv v = Real.exp := Real.deriv_exp
  have hev : evalThirdOrder subcase13aThirdOrderRHS v = fun s ↦ -Real.exp s := by
    ext s
    simp only [evalThirdOrder_apply, subcase13aThirdOrderRHS_apply, iteratedDeriv_succ,
      iteratedDeriv_zero, hdv, Real.deriv_exp]
    have hexp : Real.exp s ≠ 0 := Real.exp_ne_zero s
    field_simp [hexp]
    ring
  have hd_neg_exp : deriv (fun s ↦ -Real.exp s) 0 = -1 :=
    (hasDerivAt_of_eq (Real.hasDerivAt_exp 0).neg (fun _ ↦ rfl) (by simp [Real.exp_zero])).deriv
  refine ⟨fun s ↦ by rw [hdV s, hdv, Real.log_exp], ?_⟩
  rw [hdL, hev, hd_neg_exp, hdv, Real.exp_zero, div_one, mul_neg_one, ne_eq, neg_inj]
  exact two_rpow_neg_third_ne_neg_half

/-- Counterexample refuting the printed exponent $2^{-1/2}$ in (3.21) (`main.tex` line 920):
for $u(s) = \exp(s)$ and $V(s) = 2^{-1/2} s^2 / 2$, $V'(s) = 2^{-1/2} \ln|u_{xx}(s)|$ everywhere,
yet $D_x(\Phi_{13b}[V])(0) = -2^{-1/3} \ne -2^{-1/2} =
  2^{-1/2} D_x^2(\Phi_{13}[u])(0)/u_{xx}(0)$. -/
theorem subcase13b_printed_exponent_counterexample_from_u :
    let u : ℝ → ℝ := Real.exp
    let V : ℝ → ℝ := fun s ↦ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * s ^ 2 / 2
    (∀ s, deriv V s = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log |iteratedDeriv 2 u s|) ∧
    deriv (evalThirdOrder subcase13bThirdOrderRHS V) 0 ≠
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (iteratedDeriv 2 (evalThirdOrder subcase13OriginalRHS u) 0 / iteratedDeriv 2 u 0) := by
  intro u V
  obtain ⟨hdV, hdL⟩ := subcase13b_counterexample_V_deriv
  have hu2 : iteratedDeriv 2 u = Real.exp := by
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv u = Real.exp from Real.deriv_exp,
      Real.deriv_exp]
  have hu3 : iteratedDeriv 3 u = Real.exp := by
    ext s
    rw [iteratedDeriv_succ (n := 2), hu2, Real.deriv_exp]
  have hev : evalThirdOrder subcase13OriginalRHS u = fun s ↦ -Real.exp s := by
    ext s
    simp only [evalThirdOrder_apply, subcase13OriginalRHS_apply, hu2, hu3]
    have hexp : Real.exp s ≠ 0 := Real.exp_ne_zero s
    field_simp [hexp]
  have hd2_neg_exp : iteratedDeriv 2 (fun s ↦ -Real.exp s) 0 = -1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun s ↦ -Real.exp s) = fun s ↦ -Real.exp s from
        funext fun s ↦ (Real.hasDerivAt_exp s).neg.deriv]
    exact (hasDerivAt_of_eq (Real.hasDerivAt_exp 0).neg (fun _ ↦ rfl) (by simp)).deriv
  refine ⟨fun s ↦ by rw [hdV s, hu2, Real.log_abs, Real.log_exp], ?_⟩
  rw [hdL, hev, hd2_neg_exp, hu2, Real.exp_zero, div_one, mul_neg_one, ne_eq, neg_inj]
  exact two_rpow_neg_third_ne_neg_half

/-! ### Symmetry, integro-differential recursion operator, and hierarchy flow -/

/-- Second-order equation (3.22) $V_t = -1/V_{xx}$ admits (3.19) as a Lie-Bäcklund symmetry. -/
theorem subcase13b_isLieBacklundSymmetry :
    IsLieBacklundSymmetryOn subcase13bSecondOrderRHS subcase13bThirdOrderRHS {p | p.2.2.2 ≠ 0} := by
  have h1 : subcase13bSecondOrderRHS = negPowVxxRHS 0 := rfl
  have h2 : subcase13bThirdOrderRHS =
      genThirdOrder 1 (-3 * (2 : ℝ) ^ (-(2 / 3 : ℝ))) (-(2 : ℝ) ^ (-(1 / 3 : ℝ))) 0 := by
    ext
    simp only [subcase13bThirdOrderRHS_apply, genThirdOrder_apply, pow_zero, Nat.zero_sub,
      mul_one, one_mul]
    ring
  rw [h1, h2]
  exact negPowVxx0_genThirdOrder_symm _ _

/-- Integro-differential recursion operator `subcase13bRecursionOp` (eqs. (3.24a)–(3.24d)) is a
recursion operator for (3.22) $V_t = -1/V_{xx}$ on $\{V_{xx} \ne 0\}$. -/
theorem subcase13b_isIntegroRecursionOp :
    IsIntegroRecursionOpOn subcase13bSecondOrderRHS subcase13bRecursionOp {p | p.2.2 ≠ 0} := by
  have hF_cd : ∀ p ∈ ({p : ℝ × ℝ × ℝ | p.2.2 ≠ 0} : Set (ℝ × ℝ × ℝ)),
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ subcase13bSecondOrderRHS q.1 q.2.1 q.2.2) p := by
    intro p hp2
    rw [show (fun q : ℝ × ℝ × ℝ ↦ subcase13bSecondOrderRHS q.1 q.2.1 q.2.2) =
        fun q ↦ -(1 : ℝ) / q.2.2
      from funext fun q ↦ by simp only [subcase13bSecondOrderRHS_apply]]
    exact contDiffAt_const.div (contDiffAt_snd.comp p contDiffAt_snd) hp2
  have hg1_cd : ∀ p ∈ ({p : ℝ × ℝ × ℝ | p.2.2 ≠ 0} : Set (ℝ × ℝ × ℝ)),
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ subcase13bRecursionOp.g1 q.1 q.2.1 q.2.2) p := by
    intro p hp2
    exact contDiffAt_const.div (contDiffAt_snd.comp p contDiffAt_snd) hp2
  have hg0_cd : ∀ p ∈ ({p : ℝ × ℝ × ℝ | p.2.2 ≠ 0} : Set (ℝ × ℝ × ℝ)),
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ subcase13bRecursionOp.g0 q.1 q.2.1 q.2.2) p :=
    fun _ _ ↦ contDiffAt_const
  have hI_cd : ∀ p ∈ ({p : ℝ × ℝ × ℝ | p.2.2 ≠ 0} : Set (ℝ × ℝ × ℝ)),
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ subcase13bRecursionOp.symmFactor q.1 q.2.1 q.2.2) p :=
    fun _ _ ↦ contDiffAt_const
  have hLam_cd : ∀ p ∈ ({p : ℝ × ℝ × ℝ | p.2.2 ≠ 0} : Set (ℝ × ℝ × ℝ)),
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ subcase13bRecursionOp.cosymmFactor q.1 q.2.1 q.2.2) p :=
    fun p _ ↦ contDiffAt_const.mul (contDiffAt_snd.comp p contDiffAt_snd)
  refine isIntegroRecursionOpOn_of_components subcase13bSecondOrderRHS subcase13bRecursionOp
    {p | p.2.2 ≠ 0} hF_cd hg1_cd hg0_cd hI_cd hLam_cd fun V hV x hV2 ↦ ?_
  simp only [Set.mem_ofPred_eq] at hV2
  have hR_eq : (⟨subcase13bRecursionOp.g1, subcase13bRecursionOp.g0⟩ : FirstOrderDiffOp) =
      powerDiffOp 1 0 (3 * (2 : ℝ) ^ (-(2 / 3 : ℝ))) 0 := by
    ext <;> simp
  have hdiff : diffCommCoeff2 subcase13bSecondOrderRHS
      ⟨subcase13bRecursionOp.g1, subcase13bRecursionOp.g0⟩ V x = 0 ∧
      diffCommCoeff1 subcase13bSecondOrderRHS
      ⟨subcase13bRecursionOp.g1, subcase13bRecursionOp.g0⟩ V x = 0 ∧
      diffCommCoeff0 subcase13bSecondOrderRHS
      ⟨subcase13bRecursionOp.g1, subcase13bRecursionOp.g0⟩ V x = 0 := by
    have hrec := (isDiffRecursionOpOn_iff_coeffs (negPowVxxRHS 0)
      (powerDiffOp 1 0 (3 * (2 : ℝ) ^ (-(2 / 3 : ℝ))) 0) {p | p.2.2 ≠ 0}
      (fun p hp ↦ (hF_cd p hp).of_le (by norm_num))
      (fun p hp ↦ by
        simpa only [powerDiffOp_g1, subcase13bRecursionOp_g1, one_mul, pow_zero, mul_one] using
          (hg1_cd p hp).of_le (by norm_num))
      (fun p _ ↦ by
        simpa only [powerDiffOp_g0, pow_zero, mul_one] using
          (contDiffAt_const : ContDiffAt ℝ 2 _ p))).mp
      (negPowVxx0_constOp_recOp _) V hV x hV2
    simpa only [← subcase13bSecondOrderRHS_def, ← hR_eq] using hrec
  let c : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  let v₂f := iteratedDeriv 2 V
  let v₃f := iteratedDeriv 3 V
  let v₄f := iteratedDeriv 4 V
  have hv₂d := hasDerivAt_iteratedDeriv 2 hV (by norm_num)
  have hv₃d := hasDerivAt_iteratedDeriv 3 hV (by norm_num)
  have hv₂_ev : ∀ᶠ s in 𝓝 x, v₂f s ≠ 0 := (hv₂d x).continuousAt.eventually (isOpen_ne.mem_nhds hV2)
  have hpF_U : ∀ s, partialU subcase13bSecondOrderRHS (V s) (deriv V s) (v₂f s) = 0 := fun s ↦ by
    simp [subcase13bSecondOrderRHS_apply]
  have hpF_Ux : ∀ s, partialUx subcase13bSecondOrderRHS (V s) (deriv V s) (v₂f s) = 0 := fun s ↦ by
    simp [subcase13bSecondOrderRHS_apply]
  have hpF_Uxx_ev : (fun s ↦ partialUxx subcase13bSecondOrderRHS (V s) (deriv V s) (v₂f s)) =ᶠ[𝓝 x]
      fun s ↦ 1 / v₂f s ^ 2 := hv₂_ev.mono fun s h2s ↦ by
    simp [subcase13bSecondOrderRHS_def, v₂f]
  have hd_pUxx : deriv (fun y ↦ partialUxx subcase13bSecondOrderRHS
      (V y) (deriv V y) (v₂f y)) x = -(2 * v₂f x * v₃f x) / (v₂f x ^ 2) ^ 2 := by
    rw [hpF_Uxx_ev.deriv_eq]
    exact (hasDerivAt_of_eq ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_sq' (hv₂d x))
      (pow_ne_zero 2 hV2)) (fun _ ↦ rfl) (by ring)).deriv
  have hd_IL : deriv (fun y ↦ evalSecondOrder subcase13bRecursionOp.symmFactor V y *
      evalSecondOrder subcase13bRecursionOp.cosymmFactor V y) x = c * v₃f x := by
    exact (hasDerivAt_of_eq ((hv₂d x).const_mul c) (fun s ↦ by
      simp [evalSecondOrder_apply, subcase13bRecursionOp_symmFactor,
        subcase13bRecursionOp_cosymmFactor, c]) rfl).deriv
  have hd2_F := (negPowVxx_derivs2 0 hV hV2).2.2.2.2
  simp only [← subcase13bSecondOrderRHS_def, Nat.zero_sub, Nat.cast_zero, neg_zero, zero_mul,
    pow_zero, one_mul, zero_add] at hd2_F
  have hd2_LpUxx : iteratedDeriv 2 (fun y ↦ evalSecondOrder subcase13bRecursionOp.cosymmFactor V y *
      partialUxx subcase13bSecondOrderRHS (V y) (deriv V y) (v₂f y)) x =
      -c * (v₄f x / v₂f x ^ 2 - 2 * v₃f x ^ 2 / v₂f x ^ 3) := by
    have hev : (fun y ↦ evalSecondOrder subcase13bRecursionOp.cosymmFactor V y *
        partialUxx subcase13bSecondOrderRHS (V y) (deriv V y) (v₂f y)) =ᶠ[𝓝 x]
        fun s ↦ -c * evalSecondOrder subcase13bSecondOrderRHS V s := by
      filter_upwards [hv₂_ev] with s h2s
      rw [subcase13bSecondOrderRHS_def, (negPowVxx_derivs2 0 hV h2s).2.2.1]
      simp [evalSecondOrder_apply, subcase13bRecursionOp_cosymmFactor,
        negPowVxxRHS_apply, c]
      field_simp [h2s]
    rw [hev.iteratedDeriv_eq 2]
    have hd1_ev : ∀ᶠ s in 𝓝 x, HasDerivAt
        (fun y ↦ -c * evalSecondOrder subcase13bSecondOrderRHS V y)
        (-c * (v₃f s / v₂f s ^ 2)) s := hv₂_ev.mono fun s h2s ↦ by
      have hd := negPowVxx0_flow_deriv (hV.of_le (by norm_num)) h2s
      exact (hd.const_mul (-c)).congr_of_eventuallyEq (EventuallyEq.of_eq (funext fun y ↦ by
        simp [subcase13bSecondOrderRHS_def]))
    have hd2 : HasDerivAt (fun s ↦ -c * (v₃f s / v₂f s ^ 2))
        (-c * (v₄f x / v₂f x ^ 2 - 2 * v₃f x ^ 2 / v₂f x ^ 3)) x := by
      have hq := (hv₃d x).div (hasDerivAt_sq' (hv₂d x)) (pow_ne_zero 2 hV2)
      exact (hq.const_mul (-c)).congr_deriv (by dsimp [v₂f, v₃f, v₄f]; field_simp [hV2])
    exact iteratedDeriv_two_eq_of_eventually hd1_ev hd2
  dsimp only [v₂f, v₃f, v₄f] at hpF_U hpF_Ux hpF_Uxx_ev hd_pUxx hd_IL hd2_LpUxx
  refine ⟨hdiff.1, hdiff.2.1, ?_, ?_, ?_⟩
  · simp only [integroCommCoeff0_apply, hdiff.2.2, zero_add, hpF_Uxx_ev.self_of_nhds,
      hd_IL, hd_pUxx]
    simp only [evalSecondOrder_apply, subcase13bRecursionOp_symmFactor,
      subcase13bRecursionOp_cosymmFactor]
    dsimp [c]
    field_simp [hV2]
    ring
  · have hI1 : evalSecondOrder subcase13bRecursionOp.symmFactor V = fun _ ↦ 1 := by
      ext
      simp [subcase13bRecursionOp_symmFactor]
    simp only [integroSymmResidual_apply, dtAlongFlow2_apply, frechetDeriv2_apply, hpF_U, hI1,
      subcase13bRecursionOp_symmFactor, partialU_apply, partialUx_apply, partialUxx_apply,
      deriv_const, mul_zero, zero_mul, add_zero, zero_add]
    have hd2_one : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _,
        deriv_const]
    rw [hd2_one, mul_zero, sub_zero]
  · simp only [integroCosymmResidual_apply, dtAlongFlow2_apply, hpF_U, hpF_Ux, hd2_F,
      hd2_LpUxx]
    simp only [evalSecondOrder_apply, subcase13bRecursionOp_cosymmFactor, partialU_apply,
      partialUx_apply, partialUxx_apply, deriv_const, mul_zero, zero_mul, zero_add, sub_zero,
      add_zero]
    have hpL2 : deriv (fun w ↦ c * w) (iteratedDeriv 2 V x) = c :=
      (hasDerivAt_of_eq ((hasDerivAt_id (iteratedDeriv 2 V x)).const_mul c)
        (fun _ ↦ rfl) (by simp)).deriv
    rw [show deriv (fun w ↦ (2 : ℝ) ^ (-(1 / 3 : ℝ)) * w) (iteratedDeriv 2 V x) = c from hpL2]
    dsimp [c]
    ring

/-- First hierarchy flow $V_{t_1} = R_{131}[V](V_t)$ via `fun s ↦ -2^{-1/3} s` matches (3.19). -/
theorem subcase13b_hierarchyFlow_applyWithPrimitive {x : ℝ} {V : ℝ → ℝ}
    (hV : ContDiff ℝ 3 V) (hV2 : iteratedDeriv 2 V x ≠ 0) :
    subcase13bRecursionOp.applyWithPrimitive V (evalSecondOrder subcase13bSecondOrderRHS V)
        (fun s ↦ -(2 : ℝ) ^ (-(1 / 3 : ℝ)) * s) x =
      evalThirdOrder subcase13bThirdOrderRHS V x := by
  have hdF := negPowVxx0_flow_deriv hV hV2
  simp only [IntegroDiffOp.applyWithPrimitive_eval, evalSecondOrder_apply, evalThirdOrder_apply,
    subcase13bRecursionOp_g1, subcase13bRecursionOp_g0, subcase13bRecursionOp_symmFactor,
    subcase13bSecondOrderRHS_def, subcase13bThirdOrderRHS_apply, hdF.deriv, negPowVxxRHS_apply,
    pow_zero]
  field_simp [hV2]
  ring

/-- Definite-integral hierarchy flow $V_{t_1} = R_{131, 0}[V](V_t)$ from $x_0 = 0$
matches (3.19). -/
theorem subcase13b_hierarchyFlow_applyAt {x : ℝ} {V : ℝ → ℝ}
    (hV : ContDiff ℝ 3 V) (hdom : ∀ s ∈ uIcc (0 : ℝ) x, iteratedDeriv 2 V s ≠ 0) :
    subcase13bRecursionOp.applyAt V 0 (evalSecondOrder subcase13bSecondOrderRHS V) x =
      evalThirdOrder subcase13bThirdOrderRHS V x := by
  let σ : ℝ → ℝ := fun s ↦ -(2 : ℝ) ^ (-(1 / 3 : ℝ)) * s
  have hprim : ∀ s ∈ uIcc (0 : ℝ) x, HasDerivAt σ
      (evalSecondOrder subcase13bRecursionOp.cosymmFactor V s *
        evalSecondOrder subcase13bSecondOrderRHS V s) s := fun s hs ↦ by
    have h2s := hdom s hs
    exact hasDerivAt_of_eq ((hasDerivAt_id s).const_mul (-(2 : ℝ) ^ (-(1 / 3 : ℝ)))) (fun _ ↦ rfl)
      (by
        simp only [evalSecondOrder_apply, subcase13bRecursionOp_cosymmFactor,
          subcase13bSecondOrderRHS_apply]
        field_simp [h2s])
  have hint : IntervalIntegrable (fun s ↦
      evalSecondOrder subcase13bRecursionOp.cosymmFactor V s *
        evalSecondOrder subcase13bSecondOrderRHS V s) volume 0 x := by
    refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
    have h2s := hdom s hs
    simp only [evalSecondOrder_apply, subcase13bRecursionOp_cosymmFactor,
      subcase13bSecondOrderRHS_apply]
    have hc2 : ContinuousAt (iteratedDeriv 2 V) s :=
      (hV.continuous_iteratedDeriv 2 (by norm_num)).continuousAt
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := assumption)
  rw [subcase13bRecursionOp.applyAt_eq_applyWithPrimitive_sub hprim hint]
  simp only [σ, mul_zero, zero_mul, sub_zero]
  exact subcase13b_hierarchyFlow_applyWithPrimitive hV (hdom x right_mem_uIcc)

end Papers.arxiv_2406_07425
