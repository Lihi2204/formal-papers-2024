module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marianna Euler, Norbert Euler, "On
   2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations",
   arXiv:2406.07425 (v1), https://arxiv.org/abs/2406.07425v1, DOI:
   https://doi.org/10.46298/ocnmp.13765. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07425.ThirdOrderLinks.Common
public import Papers.arxiv_2406_07425.ThirdOrderLinks.Subcase12And13a

/-!
# Section 3, Subcase 1.3c and Case 2: Multi-Potentialisation Links and Sign Erratum Repair

This module formalizes Subcase 1.3c and Case 2 of Section 3 of `arXiv:2406.07425v1` under standard
Lean axioms, including the repair and disproof of the printed recursion-operator sign typo in Case 2
(`main.tex` line 1028):

- **Subcase 1.3c**: multi-potentialisation link $w_{xx} = 2^{-1/3} u_{xxx} / u_{xx}$
  (`subcase13c_potentialisation_link`) connecting `subcase13OriginalRHS` (eq. (3.13)) to
  `subcase13cThirdOrderRHS` (eq. (3.25)), Lie-Bäcklund invariance
  (`subcase13c_isLieBacklundSymmetry`),
  differential recursion operator `subcase13cRecursionOp` (eqs. (3.29a)–(3.29b),
  `subcase13c_isDiffRecursionOp`), and first hierarchy flow `subcase13c_hierarchyFlow_one`;
- **Case 2**: potentialisation link $v_x = -2^{-1/3} u_{xx}$ (`case2_potentialisation_link`)
  connecting `case2OriginalRHS` ($u_t = 1/u_{xxx}^2$, eq. (3.30)) to `case2ThirdOrderRHS`
  ($v_t = v_{xxx}/v_{xx}^3$, eq. (3.31)), Lie-Bäcklund invariance of `case2SecondOrderRHS`
  ($v_t = -1/v_{xx}$, eq. (3.33), `case2_isLieBacklundSymmetry`), the repaired recursion operator
  `case2RecursionOpRep` ($G_1 = +1/v_{xx}$, `case2_isDiffRecursionOp_rep`,
  `case2_hierarchyFlow_one_rep`), and the disproof `case2_printed_recursionOp_counterexample`
  refuting the printed sign $G_1 = -1/v_{xx}$ (`case2RecursionOpPrinted`).

## Main declarations

- `Papers.arxiv_2406_07425.subcase13cThirdOrderRHS`,
  `Papers.arxiv_2406_07425.subcase13cSecondOrderRHS`,
  `Papers.arxiv_2406_07425.subcase13cRecursionOp`
- `Papers.arxiv_2406_07425.subcase13c_potentialisation_link`,
  `Papers.arxiv_2406_07425.subcase13c_isLieBacklundSymmetry`,
  `Papers.arxiv_2406_07425.subcase13c_isDiffRecursionOp`,
  `Papers.arxiv_2406_07425.subcase13c_hierarchyFlow_one`
- `Papers.arxiv_2406_07425.case2OriginalRHS`,
  `Papers.arxiv_2406_07425.case2ThirdOrderRHS`,
  `Papers.arxiv_2406_07425.case2SecondOrderRHS`,
  `Papers.arxiv_2406_07425.case2RecursionOpRep`,
  `Papers.arxiv_2406_07425.case2RecursionOpPrinted`
- `Papers.arxiv_2406_07425.case2_potentialisation_link`,
  `Papers.arxiv_2406_07425.case2_isLieBacklundSymmetry`,
  `Papers.arxiv_2406_07425.case2_isDiffRecursionOp_rep`,
  `Papers.arxiv_2406_07425.case2_hierarchyFlow_one_rep`,
  `Papers.arxiv_2406_07425.case2_printed_recursionOp_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v1`), Section 3:
  - Subcase 1.3c (lines 954–991)
  - Case 2 (lines 995–1035)

## Formalization Notes

In `main.tex` line 1028 (eq. (3.35a)), the printed recursion operator coefficient
$G_1 = -1/v_{xx}$ produces $R_{14}^{\mathrm{printed}}[v](v_t) = -v_{xxx}/v_{xx}^3$, opposite in
sign to (3.31); the valid recursion operator has $G_1 = +1/v_{xx}$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07425

open Set Filter Topology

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

/-! ### Subcase 1.3c -/

/-- Right-hand side of (3.25) in Subcase 1.3c:
$w_t = \frac{w_{xxx}}{w_{xx}^3} - 2^{-2/3} \frac{3}{w_{xx}}$. -/
noncomputable def subcase13cThirdOrderRHS (_x _w₀ _w₁ w₂ w₃ : ℝ) : ℝ :=
  w₃ / w₂ ^ 3 - (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 / w₂)

theorem subcase13cThirdOrderRHS_def :
    subcase13cThirdOrderRHS =
      fun _x _w₀ _w₁ w₂ w₃ ↦ w₃ / w₂ ^ 3 - (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 / w₂) := by
  rfl

@[simp, grind =]
theorem subcase13cThirdOrderRHS_apply (x w₀ w₁ w₂ w₃ : ℝ) :
    subcase13cThirdOrderRHS x w₀ w₁ w₂ w₃ = w₃ / w₂ ^ 3 - (2 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 / w₂) := by
  rfl

/-- Right-hand side of (3.27): $w_t = -1/w_{xx}$. -/
noncomputable def subcase13cSecondOrderRHS (w₀ w₁ w₂ : ℝ) : ℝ := negPowVxxRHS 0 w₀ w₁ w₂

theorem subcase13cSecondOrderRHS_def :
    subcase13cSecondOrderRHS = negPowVxxRHS 0 := by
  rfl

@[simp, grind =]
theorem subcase13cSecondOrderRHS_apply (w₀ w₁ w₂ : ℝ) :
    subcase13cSecondOrderRHS w₀ w₁ w₂ = -1 / w₂ := by
  simp only [subcase13cSecondOrderRHS, negPowVxxRHS_apply, pow_zero]

/-- Differential recursion operator $R_{132}[w] = \frac{1}{w_{xx}} D_x + 3 \cdot 2^{-2/3}$
(eqs. (3.29a)–(3.29b)). -/
noncomputable def subcase13cRecursionOp : FirstOrderDiffOp :=
  powerDiffOp 1 0 (3 * (2 : ℝ) ^ (-(2 / 3 : ℝ))) 0

theorem subcase13cRecursionOp_def :
    subcase13cRecursionOp = powerDiffOp 1 0 (3 * (2 : ℝ) ^ (-(2 / 3 : ℝ))) 0 := by
  rfl

@[simp, grind =]
theorem subcase13cRecursionOp_g1 (w₀ w₁ w₂ : ℝ) :
    subcase13cRecursionOp.g1 w₀ w₁ w₂ = 1 / w₂ := by
  simp only [subcase13cRecursionOp, powerDiffOp_g1, pow_zero, mul_one]

@[simp, grind =]
theorem subcase13cRecursionOp_g0 (w₀ w₁ w₂ : ℝ) :
    subcase13cRecursionOp.g0 w₀ w₁ w₂ = 3 * (2 : ℝ) ^ (-(2 / 3 : ℝ)) := by
  simp only [subcase13cRecursionOp, powerDiffOp_g0, pow_zero, mul_one]

/-- Multi-potentialisation link $w_{xx} = 2^{-1/3} u_{xxx} / u_{xx}$ between (3.13) and (3.25). -/
theorem subcase13c_potentialisation_link {x : ℝ} {U : Set ℝ} {u w : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hu : ContDiff ℝ 6 u) (hw : ContDiff ℝ 5 w)
    (hlink : ∀ s ∈ U, iteratedDeriv 2 w s =
      (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (iteratedDeriv 3 u s / iteratedDeriv 2 u s))
    (hu2 : iteratedDeriv 2 u x ≠ 0) (hu3 : iteratedDeriv 3 u x ≠ 0) :
    iteratedDeriv 2 (evalThirdOrder subcase13cThirdOrderRHS w) x =
      (2 : ℝ) ^ (-(1 / 3 : ℝ)) *
        deriv (fun s ↦ iteratedDeriv 2 (evalThirdOrder subcase13OriginalRHS u) s /
          iteratedDeriv 2 u s) x := by
  let c : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hc_ne : c ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hc3 : c ^ 3 = 1 / 2 := two_rpow_neg_one_third_cube
  have hc_sq : (2 : ℝ) ^ (-(2 / 3 : ℝ)) = c ^ 2 := two_rpow_neg_two_third_eq
  let u₂ := iteratedDeriv 2 u
  let u₃ := iteratedDeriv 3 u
  let u₄ := iteratedDeriv 4 u
  let u₅ := iteratedDeriv 5 u
  have hu₂ := hasDerivAt_iteratedDeriv 2 hu (by norm_num)
  have hu₃ := hasDerivAt_iteratedDeriv 3 hu (by norm_num)
  have hu₄ := hasDerivAt_iteratedDeriv 4 hu (by norm_num)
  have hu₅ := hasDerivAt_iteratedDeriv 5 hu (by norm_num)
  have hu2_ev : ∀ᶠ s in 𝓝 x, u₂ s ≠ 0 := (hu₂ x).continuousAt.eventually (isOpen_ne.mem_nhds hu2)
  have hu3_ev : ∀ᶠ s in 𝓝 x, u₃ s ≠ 0 := (hu₃ x).continuousAt.eventually (isOpen_ne.mem_nhds hu3)
  have hw₂_ev : ∀ᶠ s in 𝓝 x, iteratedDeriv 2 w s = c * (u₃ s / u₂ s) :=
    (hU.eventually_mem hxU).mono hlink
  have hw₃_ev : ∀ᶠ s in 𝓝 x, iteratedDeriv 3 w s =
      c * ((u₄ s * u₂ s - u₃ s ^ 2) / u₂ s ^ 2) := by
    filter_upwards [eventually_eventually_nhds.mpr hw₂_ev, hu2_ev] with s hs2 h2
    have hwd := (hasDerivAt_iteratedDeriv 2 hw (by norm_num) s)
    have hud := hasDerivAt_of_eq (((hu₃ s).div (hu₂ s) h2).const_mul c) (fun _ ↦ rfl) rfl
    exact (hwd.unique (hud.congr_of_eventuallyEq hs2)).trans (by dsimp [u₂, u₃, u₄]; ring)
  let core : ℝ → ℝ := fun s ↦ c * (2 * u₂ s ^ 2 * u₄ s / u₃ s ^ 3 - 5 * u₂ s / u₃ s)
  have hlhs_ev : evalThirdOrder subcase13cThirdOrderRHS w =ᶠ[𝓝 x] core := by
    filter_upwards [hw₂_ev, hw₃_ev, hu2_ev, hu3_ev] with s hW2 hW3 h2 h3
    simp only [evalThirdOrder_apply, subcase13cThirdOrderRHS_apply, hW2, hW3, hc_sq, core]
    field_simp [hc_ne, h2, h3]
    rw [hc3]
    ring
  let d1U : ℝ → ℝ := fun s ↦ -3 * u₂ s ^ 2 / u₃ s + 2 * u₂ s ^ 3 * u₄ s / u₃ s ^ 3
  have hd1U_ev : ∀ᶠ s in 𝓝 x, HasDerivAt (evalThirdOrder subcase13OriginalRHS u) (d1U s) s := by
    filter_upwards [hu3_ev] with s h3
    exact hasDerivAt_of_eq (((hu₂ s).pow 3).neg.div (hasDerivAt_sq' (hu₃ s)) (pow_ne_zero 2 h3))
      (fun _ ↦ by
        simp only [evalThirdOrder_apply, subcase13OriginalRHS_apply, Pi.div_apply, Pi.neg_apply,
          Pi.pow_apply])
      (by dsimp [d1U, u₂, u₃, u₄] at h3 ⊢; field_simp [h3]; ring)
  let Rcore : ℝ → ℝ := fun s ↦
    -6 + 9 * u₂ s * u₄ s / u₃ s ^ 2 + 2 * u₂ s ^ 2 * u₅ s / u₃ s ^ 3 -
      6 * u₂ s ^ 2 * u₄ s ^ 2 / u₃ s ^ 4
  have hd2U_ev : ∀ᶠ s in 𝓝 x, HasDerivAt d1U (u₂ s * Rcore s) s := by
    filter_upwards [hu3_ev] with s h3
    have ha := (((hu₂ s).pow 2).const_mul (-3)).div (hu₃ s) h3
    have hb := ((((hu₂ s).pow 3).const_mul 2).mul (hu₄ s)).div ((hu₃ s).pow 3) (pow_ne_zero 3 h3)
    exact hasDerivAt_of_eq (ha.add hb) (fun _ ↦ rfl)
      (by dsimp [Rcore, u₂, u₃, u₄, u₅] at h3 ⊢; field_simp [h3]; ring)
  have hrhs_ev : (fun s ↦ iteratedDeriv 2 (evalThirdOrder subcase13OriginalRHS u) s /
      iteratedDeriv 2 u s) =ᶠ[𝓝 x] Rcore := by
    filter_upwards [eventually_eventually_nhds.mpr hd1U_ev, hd2U_ev, hu2_ev] with s hs1 hs2 h2
    rw [iteratedDeriv_two_eq_of_eventually hs1 hs2]
    dsimp [u₂] at h2 ⊢
    field_simp [h2]
  have hd1L_ev : ∀ᶠ s in 𝓝 x, HasDerivAt core (c * (Rcore s + 1)) s := by
    filter_upwards [hu3_ev] with s h3
    have ha := ((((hasDerivAt_sq' (hu₂ s)).const_mul 2).mul (hu₄ s))).div
      ((hu₃ s).pow 3) (pow_ne_zero 3 h3)
    have hb := ((hu₂ s).const_mul 5).div (hu₃ s) h3
    exact hasDerivAt_of_eq ((ha.sub hb).const_mul c) (fun _ ↦ rfl)
      (by dsimp [Rcore, u₂, u₃, u₄, u₅] at h3 ⊢; field_simp [h3]; ring)
  have hRcore := by
    have ht1 := (((hu₂ x).const_mul 9).mul (hu₄ x)).div (hasDerivAt_sq' (hu₃ x)) (pow_ne_zero 2 hu3)
    have ht2 := (((hasDerivAt_sq' (hu₂ x)).const_mul 2).mul (hu₅ x)).div
      ((hu₃ x).pow 3) (pow_ne_zero 3 hu3)
    have ht3 := (((hasDerivAt_sq' (hu₂ x)).const_mul 6).mul (hasDerivAt_sq' (hu₄ x))).div
      ((hu₃ x).pow 4) (pow_ne_zero 4 hu3)
    exact hasDerivAt_of_eq (((ht1.const_add (-6)).add ht2).sub ht3) (g := Rcore)
      (fun _ ↦ rfl) rfl
  have hd2L : HasDerivAt (fun s ↦ c * (Rcore s + 1)) _ x :=
    (hRcore.add_const 1).const_mul c
  have h2L : iteratedDeriv 2 (evalThirdOrder subcase13cThirdOrderRHS w) x =
      iteratedDeriv 2 core x :=
    hlhs_ev.iteratedDeriv_eq 2
  rw [h2L, iteratedDeriv_two_eq_of_eventually hd1L_ev hd2L, hrhs_ev.deriv_eq, hRcore.deriv]

/-- Second-order equation (3.27) $w_t = -1/w_{xx}$ admits (3.25) as a Lie-Bäcklund symmetry. -/
theorem subcase13c_isLieBacklundSymmetry :
    IsLieBacklundSymmetryOn subcase13cSecondOrderRHS subcase13cThirdOrderRHS {p | p.2.2.2 ≠ 0} := by
  have h1 : subcase13cSecondOrderRHS = negPowVxxRHS 0 := rfl
  have h2 : subcase13cThirdOrderRHS = genThirdOrder 1 (-3 * (2 : ℝ) ^ (-(2 / 3 : ℝ))) 0 0 := by
    ext
    simp only [subcase13cThirdOrderRHS_apply, genThirdOrder_apply, pow_zero, Nat.zero_sub,
      mul_one, one_mul, zero_mul, add_zero]
    ring
  rw [h1, h2]
  exact negPowVxx0_genThirdOrder_symm _ _

/-- Differential recursion operator `subcase13cRecursionOp` (eqs. (3.29a)–(3.29b)) for (3.27). -/
theorem subcase13c_isDiffRecursionOp :
    IsDiffRecursionOpOn subcase13cSecondOrderRHS subcase13cRecursionOp {p | p.2.2 ≠ 0} :=
  negPowVxx0_constOp_recOp _

/-- First hierarchy flow $w_{t_1} = R_{132}[w](w_t)$ matches (3.25) pointwise. -/
theorem subcase13c_hierarchyFlow_one {x : ℝ} {w : ℝ → ℝ}
    (hw : ContDiff ℝ 3 w) (hw2 : iteratedDeriv 2 w x ≠ 0) :
    subcase13cRecursionOp.hierarchyFlow subcase13cSecondOrderRHS 1 w x =
      evalThirdOrder subcase13cThirdOrderRHS w x := by
  have hdF := negPowVxx0_flow_deriv hw hw2
  rw [subcase13cSecondOrderRHS_def]
  simp only [FirstOrderDiffOp.hierarchyFlow_one, FirstOrderDiffOp.apply_eval,
    evalSecondOrder_apply, evalThirdOrder_apply, subcase13cRecursionOp_g1, subcase13cRecursionOp_g0,
    negPowVxxRHS_apply, pow_zero, subcase13cThirdOrderRHS_apply, hdF.deriv]
  field_simp [hw2]
  ring

/-! ### Case 2: Equations (3.30)–(3.35b) and recursion-operator sign erratum repair -/

/-- Right-hand side of Case 2 equation (3.30): $u_t = 1/u_{xxx}^2$. -/
noncomputable def case2OriginalRHS (_x _u₀ _u₁ _u₂ u₃ : ℝ) : ℝ := 1 / u₃ ^ 2

theorem case2OriginalRHS_def :
    case2OriginalRHS = fun _x _u₀ _u₁ _u₂ u₃ ↦ 1 / u₃ ^ 2 := by
  rfl

@[simp, grind =]
theorem case2OriginalRHS_apply (x u₀ u₁ u₂ u₃ : ℝ) :
    case2OriginalRHS x u₀ u₁ u₂ u₃ = 1 / u₃ ^ 2 := by
  rfl

/-- Right-hand side of Case 2 equation (3.31):
$v_t = v_{xxx}/v_{xx}^3$. -/
noncomputable def case2ThirdOrderRHS (_x _v₀ _v₁ v₂ v₃ : ℝ) : ℝ := v₃ / v₂ ^ 3

theorem case2ThirdOrderRHS_def :
    case2ThirdOrderRHS = fun _x _v₀ _v₁ v₂ v₃ ↦ v₃ / v₂ ^ 3 := by
  rfl

@[simp, grind =]
theorem case2ThirdOrderRHS_apply (x v₀ v₁ v₂ v₃ : ℝ) :
    case2ThirdOrderRHS x v₀ v₁ v₂ v₃ = v₃ / v₂ ^ 3 := by
  rfl

/-- Right-hand side of Case 2 equation (3.33): $v_t = -1/v_{xx}$. -/
noncomputable def case2SecondOrderRHS (v₀ v₁ v₂ : ℝ) : ℝ := negPowVxxRHS 0 v₀ v₁ v₂

theorem case2SecondOrderRHS_def :
    case2SecondOrderRHS = negPowVxxRHS 0 := by
  rfl

@[simp, grind =]
theorem case2SecondOrderRHS_apply (v₀ v₁ v₂ : ℝ) :
    case2SecondOrderRHS v₀ v₁ v₂ = -1 / v₂ := by
  simp only [case2SecondOrderRHS, negPowVxxRHS_apply, pow_zero]

/-- Repaired Case 2 differential recursion operator
$R_{14}^{\mathrm{rep}}[v] = \frac{1}{v_{xx}} D_x$ (fixing the printed sign $-1/v_{xx}$ in
`main.tex` line 1028). -/
noncomputable def case2RecursionOpRep : FirstOrderDiffOp := powerDiffOp 1 0 0 0

theorem case2RecursionOpRep_def :
    case2RecursionOpRep = powerDiffOp 1 0 0 0 := by
  rfl

@[simp, grind =]
theorem case2RecursionOpRep_g1 (v₀ v₁ v₂ : ℝ) :
    case2RecursionOpRep.g1 v₀ v₁ v₂ = 1 / v₂ := by
  simp only [case2RecursionOpRep, powerDiffOp_g1, pow_zero, mul_one]

@[simp, grind =]
theorem case2RecursionOpRep_g0 (v₀ v₁ v₂ : ℝ) :
    case2RecursionOpRep.g0 v₀ v₁ v₂ = 0 := by
  simp only [case2RecursionOpRep, powerDiffOp_g0, pow_zero, zero_mul]

/-- Printed Case 2 operator $R_{14}^{\mathrm{printed}}[v] = -\frac{1}{v_{xx}} D_x$ (line 1028). -/
noncomputable def case2RecursionOpPrinted : FirstOrderDiffOp := powerDiffOp (-1) 0 0 0

theorem case2RecursionOpPrinted_def :
    case2RecursionOpPrinted = powerDiffOp (-1) 0 0 0 := by
  rfl

@[simp, grind =]
theorem case2RecursionOpPrinted_g1 (v₀ v₁ v₂ : ℝ) :
    case2RecursionOpPrinted.g1 v₀ v₁ v₂ = -1 / v₂ := by
  simp only [case2RecursionOpPrinted, powerDiffOp_g1, pow_zero, mul_one]

@[simp, grind =]
theorem case2RecursionOpPrinted_g0 (v₀ v₁ v₂ : ℝ) :
    case2RecursionOpPrinted.g0 v₀ v₁ v₂ = 0 := by
  simp only [case2RecursionOpPrinted, powerDiffOp_g0, pow_zero, zero_mul]

/-- Potentialisation link $v_x = -2^{-1/3} u_{xx}$ between (3.30) and (3.31) in Case 2. -/
theorem case2_potentialisation_link {x : ℝ} {U : Set ℝ} {u v : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hu : ContDiff ℝ 5 u) (hv : ContDiff ℝ 4 v)
    (hlink : ∀ s ∈ U, deriv v s = -(2 : ℝ) ^ (-(1 / 3 : ℝ)) * iteratedDeriv 2 u s)
    (hu3 : iteratedDeriv 3 u x ≠ 0) :
    deriv (evalThirdOrder case2ThirdOrderRHS v) x =
      -(2 : ℝ) ^ (-(1 / 3 : ℝ)) * iteratedDeriv 2 (evalThirdOrder case2OriginalRHS u) x := by
  let c := -(2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hc : c ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hc3 : c ^ 3 = -(1 / 2 : ℝ) := by
    dsimp [c]
    rw [neg_pow, Odd.neg_one_pow (by decide), neg_one_mul, two_rpow_neg_one_third_cube]
  have h := linear_potentialisation_link (m := 0) (α := 1) (β := 0) (γ := 1)
    hU hxU hc hu hv hlink hu3 ⟨?_, by simp⟩
  · have h1 : evalThirdOrder
        (fun _ _ v₁ v₂ v₃ ↦ 1 * v₁ ^ 0 * v₃ / v₂ ^ 3 + 0 * v₁ ^ (0 - 1) / v₂) v =
        evalThirdOrder case2ThirdOrderRHS v := by
      ext s
      simp only [evalThirdOrder_apply, case2ThirdOrderRHS_apply]
      ring
    have h2 : evalThirdOrder (fun _ _ _ u₂ u₃ ↦ 1 * u₂ ^ 0 / u₃ ^ 2) u =
        evalThirdOrder case2OriginalRHS u := by
      ext s
      simp only [evalThirdOrder_apply, case2OriginalRHS_apply]
      ring
    rw [h1, h2] at h
    exact h
  · calc (1 : ℝ) * c ^ 0 * c = c := by simp
      _ = c * (-(1 / 2 : ℝ)) * (-2 * 1) := by ring
      _ = c ^ 4 * (-2 * 1) := by rw [← hc3]; ring

/-- Second-order equation (3.33) $v_t = -1/v_{xx}$ admits (3.31) as a Lie-Bäcklund symmetry. -/
theorem case2_isLieBacklundSymmetry :
    IsLieBacklundSymmetryOn case2SecondOrderRHS case2ThirdOrderRHS {p | p.2.2.2 ≠ 0} := by
  have h1 : case2SecondOrderRHS = negPowVxxRHS 0 := rfl
  have h2 : case2ThirdOrderRHS = genThirdOrder 1 0 0 0 := by
    ext
    simp only [case2ThirdOrderRHS_apply, genThirdOrder_apply, pow_zero, mul_one, one_mul,
      zero_mul, zero_div, add_zero]
  rw [h1, h2]
  exact negPowVxx0_genThirdOrder_symm 0 0

/-- Repaired operator `case2RecursionOpRep` ($G_1 = +1/v_{xx}$) is a recursion operator
for (3.33). -/
theorem case2_isDiffRecursionOp_rep :
    IsDiffRecursionOpOn case2SecondOrderRHS case2RecursionOpRep {p | p.2.2 ≠ 0} :=
  negPowVxx0_constOp_recOp 0

/-- First hierarchy flow $v_{t_1} = R_{14}^{\mathrm{rep}}[v](v_t)$ matches (3.31) pointwise. -/
theorem case2_hierarchyFlow_one_rep {x : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 3 v) (hv2 : iteratedDeriv 2 v x ≠ 0) :
    case2RecursionOpRep.hierarchyFlow case2SecondOrderRHS 1 v x =
      evalThirdOrder case2ThirdOrderRHS v x := by
  have hdF := negPowVxx0_flow_deriv hv hv2
  rw [case2SecondOrderRHS_def]
  simp only [FirstOrderDiffOp.hierarchyFlow_one, FirstOrderDiffOp.apply_eval,
    evalSecondOrder_apply, evalThirdOrder_apply, case2RecursionOpRep_g1, case2RecursionOpRep_g0,
    negPowVxxRHS_apply, pow_zero, case2ThirdOrderRHS_apply, hdF.deriv]
  field_simp [hv2]
  ring

/-- Counterexample refuting the printed sign $G_1 = -1/v_{xx}$ in (3.35a) (`main.tex` line 1028):
for $v(s) = s^3$ at $x = 1$, $R_{14}^{\mathrm{printed}}[v](v_t)(1) = -1/36 \ne 1/36$. -/
theorem case2_printed_recursionOp_counterexample :
    let v : ℝ → ℝ := fun s ↦ s ^ 3
    case2RecursionOpPrinted.hierarchyFlow case2SecondOrderRHS 1 v 1 ≠
      evalThirdOrder case2ThirdOrderRHS v 1 := by
  intro v
  have hv1 : deriv v = fun s ↦ 3 * s ^ 2 := by
    ext s
    exact (hasDerivAt_of_eq ((hasDerivAt_id s).pow 3) (fun _ ↦ rfl)
      (by simp only [id_eq, Nat.cast_ofNat]; ring)).deriv
  have hv2 : iteratedDeriv 2 v = fun s ↦ 6 * s := by
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_one, hv1]
    exact (hasDerivAt_of_eq (((hasDerivAt_id s).pow 2).const_mul 3) (fun _ ↦ rfl)
      (by simp only [id_eq, Nat.cast_ofNat]; ring)).deriv
  have hv3 : iteratedDeriv 3 v = fun _ ↦ 6 := by
    ext s
    rw [iteratedDeriv_succ (n := 2), hv2]
    exact (hasDerivAt_of_eq ((hasDerivAt_id s).const_mul 6) (fun _ ↦ rfl) (by simp)).deriv
  have hdF : HasDerivAt (evalSecondOrder case2SecondOrderRHS v) (1 / 6 : ℝ) 1 := by
    have h2d : HasDerivAt (iteratedDeriv 2 v) 6 1 :=
      hasDerivAt_of_eq ((hasDerivAt_id (1 : ℝ)).const_mul 6)
        (fun s ↦ (congrFun hv2 s).symm) (by simp)
    exact hasDerivAt_of_eq ((hasDerivAt_const (1 : ℝ) (-1 : ℝ)).div h2d (by simp [hv2]))
      (fun _ ↦ by simp only [evalSecondOrder_apply, case2SecondOrderRHS_apply, Pi.div_apply])
      (by simp [hv2]; norm_num)
  simp only [FirstOrderDiffOp.hierarchyFlow_one, FirstOrderDiffOp.apply_eval,
    evalSecondOrder_apply, evalThirdOrder_apply, case2RecursionOpPrinted_g1,
    case2RecursionOpPrinted_g0, case2SecondOrderRHS_apply, case2ThirdOrderRHS_apply,
    hdF.deriv, hv2, hv3]
  norm_num

end Papers.arxiv_2406_07425
