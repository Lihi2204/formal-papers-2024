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

/-!
# Section 3, Subcases 1.2 and 1.3a: Third-Order Links, Symmetries, and Differential Operators

This module formalizes Subcases 1.2 and 1.3a of Section 3 of `arXiv:2406.07425v1` under standard
Lean axioms:

- **Subcase 1.2** ($\lambda_1 = 0$, $\lambda_2 = 1$): potentialisation link
  $v_x = -2^{1/3} u_{xx}$ connecting `subcase12OriginalRHS` ($u_t = u_{xx}^6 / u_{xxx}^2$,
  eq. (3.7)) to `subcase12ThirdOrderRHS` (eq. (3.8)), Lie-Bäcklund invariance of
  `subcase12SecondOrderRHS` ($v_t = -v_x^4 / v_{xx}$, eq. (3.10)), differential recursion
  operator `subcase12RecursionOp` (eqs. (3.12a)–(3.12b)), and first hierarchy flow matching (3.8).
- **Subcase 1.3a** ($\lambda_1 = -1$, $\lambda_2 = 0$): potentialisation link $v_x = -u_{xx}$
  connecting `subcase13OriginalRHS` ($u_t = -u_{xx}^3 / u_{xxx}^2$, eq. (3.13)) to
  `subcase13aThirdOrderRHS` (eq. (3.14)), Lie-Bäcklund invariance of `subcase13aSecondOrderRHS`
  ($v_t = -v_x^2 / v_{xx}$, eq. (3.16)), differential recursion operator `subcase13aRecursionOp`
  (eqs. (3.18a)–(3.18b)), and the first hierarchy flow matching (3.14).

## Main declarations

- `Papers.arxiv_2406_07425.subcase12OriginalRHS`,
  `Papers.arxiv_2406_07425.subcase12ThirdOrderRHS`,
  `Papers.arxiv_2406_07425.subcase12SecondOrderRHS`,
  `Papers.arxiv_2406_07425.subcase12RecursionOp`
- `Papers.arxiv_2406_07425.subcase12_potentialisation_link`,
  `Papers.arxiv_2406_07425.subcase12_isLieBacklundSymmetry`,
  `Papers.arxiv_2406_07425.subcase12_isDiffRecursionOp`,
  `Papers.arxiv_2406_07425.subcase12_hierarchyFlow_one`
- `Papers.arxiv_2406_07425.subcase13OriginalRHS`,
  `Papers.arxiv_2406_07425.subcase13aThirdOrderRHS`,
  `Papers.arxiv_2406_07425.subcase13aSecondOrderRHS`,
  `Papers.arxiv_2406_07425.subcase13aRecursionOp`
- `Papers.arxiv_2406_07425.subcase13a_potentialisation_link`,
  `Papers.arxiv_2406_07425.subcase13a_isLieBacklundSymmetry`,
  `Papers.arxiv_2406_07425.subcase13a_isDiffRecursionOp`,
  `Papers.arxiv_2406_07425.subcase13a_hierarchyFlow_one`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v1`), Section 3:
  - Subcase 1.2 (lines 811–854)
  - Subcase 1.3a (lines 859–907)

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07425

open Set

/-! ### Private calculus utilities -/

private theorem hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ s, f s = g s) (hd : f' = g') : HasDerivAt g g' x := by
  have heq : f = g := funext hfg
  exact heq ▸ hd ▸ hf

private theorem hasDerivAt_iteratedDeriv {f : ℝ → ℝ} (k : ℕ) {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hk : (k : ℕ∞) < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr hk) x).hasDerivAt

private theorem hasDerivAt_1 {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f)
    (h1 : (1 : ℕ∞) < n) (s : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
  have h := hasDerivAt_iteratedDeriv 1 hf h1 s
  simpa using h

private theorem two_rpow_one_third_cube : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-! ### Subcase 1.2: $\lambda_1 = 0$, $\lambda_2 = 1$ -/

/-- Right-hand side of (3.7) in Subcase 1.2: $u_t = u_{xx}^6 / u_{xxx}^2$. -/
noncomputable def subcase12OriginalRHS (_x _u₀ _u₁ u₂ u₃ : ℝ) : ℝ := u₂ ^ 6 / u₃ ^ 2

theorem subcase12OriginalRHS_def :
    subcase12OriginalRHS = fun _x _u₀ _u₁ u₂ u₃ ↦ u₂ ^ 6 / u₃ ^ 2 := by
  rfl

@[simp, grind =]
theorem subcase12OriginalRHS_apply (x u₀ u₁ u₂ u₃ : ℝ) :
    subcase12OriginalRHS x u₀ u₁ u₂ u₃ = u₂ ^ 6 / u₃ ^ 2 := by
  rfl

/-- Right-hand side of (3.8) in Subcase 1.2: $v_t = v_x^6 v_{xxx}/v_{xx}^3 - 3 v_x^5/v_{xx}$. -/
noncomputable def subcase12ThirdOrderRHS (_x _v₀ v₁ v₂ v₃ : ℝ) : ℝ :=
  v₁ ^ 6 * v₃ / v₂ ^ 3 - 3 * v₁ ^ 5 / v₂

theorem subcase12ThirdOrderRHS_def :
    subcase12ThirdOrderRHS = fun _x _v₀ v₁ v₂ v₃ ↦ v₁ ^ 6 * v₃ / v₂ ^ 3 - 3 * v₁ ^ 5 / v₂ := by
  rfl

@[simp, grind =]
theorem subcase12ThirdOrderRHS_apply (x v₀ v₁ v₂ v₃ : ℝ) :
    subcase12ThirdOrderRHS x v₀ v₁ v₂ v₃ = v₁ ^ 6 * v₃ / v₂ ^ 3 - 3 * v₁ ^ 5 / v₂ := by
  rfl

/-- Right-hand side of (3.10) in Subcase 1.2: $v_t = -v_x^4 / v_{xx}$. -/
noncomputable def subcase12SecondOrderRHS (v₀ v₁ v₂ : ℝ) : ℝ := negPowVxxRHS 4 v₀ v₁ v₂

theorem subcase12SecondOrderRHS_def :
    subcase12SecondOrderRHS = negPowVxxRHS 4 := by
  rfl

@[simp, grind =]
theorem subcase12SecondOrderRHS_apply (v₀ v₁ v₂ : ℝ) :
    subcase12SecondOrderRHS v₀ v₁ v₂ = -v₁ ^ 4 / v₂ := by
  simp only [subcase12SecondOrderRHS, negPowVxxRHS_apply]

/-- Recursion operator $R_{12}[v] = \frac{v_x^2}{v_{xx}} D_x - v_x$ in Subcase 1.2
(eqs. (3.12a)–(3.12b)). -/
noncomputable def subcase12RecursionOp : FirstOrderDiffOp := powerDiffOp 1 2 (-1) 1

theorem subcase12RecursionOp_def :
    subcase12RecursionOp = powerDiffOp 1 2 (-1) 1 := by
  rfl

@[simp, grind =]
theorem subcase12RecursionOp_g1 (v₀ v₁ v₂ : ℝ) :
    subcase12RecursionOp.g1 v₀ v₁ v₂ = v₁ ^ 2 / v₂ := by
  simp only [subcase12RecursionOp, powerDiffOp_g1, one_mul]

@[simp, grind =]
theorem subcase12RecursionOp_g0 (v₀ v₁ v₂ : ℝ) :
    subcase12RecursionOp.g0 v₀ v₁ v₂ = -v₁ := by
  simp only [subcase12RecursionOp, powerDiffOp_g0, pow_one, neg_mul, one_mul]

/-- Potentialisation link $v_x = -2^{1/3} u_{xx}$ between (3.7) and (3.8) in Subcase 1.2. -/
theorem subcase12_potentialisation_link {x : ℝ} {U : Set ℝ} {u v : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hu : ContDiff ℝ 5 u) (hv : ContDiff ℝ 4 v)
    (hlink : ∀ s ∈ U, deriv v s = -(2 : ℝ) ^ (1 / 3 : ℝ) * iteratedDeriv 2 u s)
    (hu3 : iteratedDeriv 3 u x ≠ 0) :
    deriv (evalThirdOrder subcase12ThirdOrderRHS v) x =
      -(2 : ℝ) ^ (1 / 3 : ℝ) * iteratedDeriv 2 (evalThirdOrder subcase12OriginalRHS u) x := by
  let c := -(2 : ℝ) ^ (1 / 3 : ℝ)
  have hc : c ≠ 0 := neg_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hc3 : c ^ 3 = -2 := by
    dsimp [c]
    rw [neg_pow, Odd.neg_one_pow (by decide), neg_one_mul, neg_inj, two_rpow_one_third_cube]
  have h := linear_potentialisation_link (m := 6) (α := 1) (β := -3) (γ := 1)
    hU hxU hc hu hv hlink hu3 ⟨?_, ?_⟩
  · have h1 : evalThirdOrder (fun _ _ v₁ v₂ v₃ ↦
        1 * v₁ ^ 6 * v₃ / v₂ ^ 3 + -3 * v₁ ^ (6 - 1) / v₂) v =
        evalThirdOrder subcase12ThirdOrderRHS v := by
      ext s
      simp only [evalThirdOrder_apply, subcase12ThirdOrderRHS_apply]
      ring
    have h2 : evalThirdOrder (fun _ _ _ u₂ u₃ ↦ (1 : ℝ) * u₂ ^ 6 / u₃ ^ 2) u =
        evalThirdOrder subcase12OriginalRHS u := by
      ext s
      simp only [evalThirdOrder_apply, subcase12OriginalRHS_apply]
      ring
    rw [h1, h2] at h
    exact h
  · calc (1 : ℝ) * c ^ 6 * c = c ^ 4 * c ^ 3 := by ring
      _ = c ^ 4 * (-2 * 1) := by rw [hc3]; ring
  · simp only [Nat.reduceSubDiff, Nat.cast_ofNat]
    calc (-3 : ℝ) * c ^ 5 = -3 * c ^ 2 * c ^ 3 := by ring
      _ = c ^ 2 * (1 * 6) := by rw [hc3]; ring

/-- Second-order equation (3.10) admits (3.8) as a third-order Lie-Bäcklund symmetry. -/
theorem subcase12_isLieBacklundSymmetry :
    IsLieBacklundSymmetryOn subcase12SecondOrderRHS subcase12ThirdOrderRHS {p | p.2.2.2 ≠ 0} := by
  rw [isLieBacklundSymmetryOn_iff]
  intro v hv x hv2
  simp only [Set.mem_ofPred_eq] at hv2
  have h1 : subcase12SecondOrderRHS = negPowVxxRHS 4 := rfl
  have h2 : subcase12ThirdOrderRHS = genThirdOrder 1 (-3) 0 6 := by
    ext
    simp only [subcase12ThirdOrderRHS_apply, genThirdOrder_apply]
    ring
  rw [h1, h2, negPowVxx_genThirdOrder_res 4 6 1 (-3) 0 hv hv2, negPowVxx_deriv3 4 hv hv2]
  simp only [Nat.reduceSubDiff, Nat.cast_ofNat]
  field_simp [hv2]
  ring

/-- Recursion operator `subcase12RecursionOp` (eqs. (3.12a)–(3.12b)) for (3.10) on
$\{v_{xx} \ne 0\}$. -/
theorem subcase12_isDiffRecursionOp :
    IsDiffRecursionOpOn subcase12SecondOrderRHS subcase12RecursionOp {p | p.2.2 ≠ 0} := by
  rw [isDiffRecursionOpOn_iff]
  intro v hv ψ hψ x hv2
  simp only [Set.mem_ofPred_eq] at hv2
  have h1 : subcase12SecondOrderRHS = negPowVxxRHS 4 := rfl
  have h2 : subcase12RecursionOp = powerDiffOp 1 2 (-1) 1 := rfl
  rw [← sub_eq_zero, h1, h2, negPowVxx_powerDiffOp_comm 4 2 1 1 (-1) hv hψ hv2]
  simp only [Nat.reduceSubDiff, Nat.cast_ofNat]
  field_simp [hv2]
  ring

/-- First hierarchy flow $v_{t_1} = R_{12}[v](v_t)$ matches (3.8) pointwise. -/
theorem subcase12_hierarchyFlow_one {x : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 3 v) (hv2 : iteratedDeriv 2 v x ≠ 0) :
    subcase12RecursionOp.hierarchyFlow subcase12SecondOrderRHS 1 v x =
      evalThirdOrder subcase12ThirdOrderRHS v x := by
  have hv₁ := hasDerivAt_1 hv (by norm_num) x
  have hdF : HasDerivAt (evalSecondOrder subcase12SecondOrderRHS v)
      (-4 * deriv v x ^ 3 + deriv v x ^ 4 * iteratedDeriv 3 v x / iteratedDeriv 2 v x ^ 2) x :=
    hasDerivAt_of_eq
      ((((hv₁.pow 4).neg).div (hasDerivAt_iteratedDeriv 2 hv (by norm_num) x) hv2))
      (fun _ ↦ by
        simp only [evalSecondOrder_apply, subcase12SecondOrderRHS_apply, Pi.div_apply,
          Pi.neg_apply, Pi.pow_apply])
      (by simp only [Nat.cast_ofNat, Pi.neg_apply, Pi.pow_apply]; field_simp [hv2]; ring)
  simp only [FirstOrderDiffOp.hierarchyFlow_one, FirstOrderDiffOp.apply_eval,
    evalSecondOrder_apply, evalThirdOrder_apply, subcase12RecursionOp_g1, subcase12RecursionOp_g0,
    subcase12SecondOrderRHS_apply, subcase12ThirdOrderRHS_apply, hdF.deriv]
  field_simp [hv2]
  ring

/-! ### Subcase 1.3a: $\lambda_1 = -1$, $\lambda_2 = 0$, link $v_x = -u_{xx}$ -/

/-- Right-hand side of (3.13) in Subcase 1.3: $u_t = -u_{xx}^3 / u_{xxx}^2$. -/
noncomputable def subcase13OriginalRHS (_x _u₀ _u₁ u₂ u₃ : ℝ) : ℝ := -u₂ ^ 3 / u₃ ^ 2

theorem subcase13OriginalRHS_def :
    subcase13OriginalRHS = fun _x _u₀ _u₁ u₂ u₃ ↦ -u₂ ^ 3 / u₃ ^ 2 := by
  rfl

@[simp, grind =]
theorem subcase13OriginalRHS_apply (x u₀ u₁ u₂ u₃ : ℝ) :
    subcase13OriginalRHS x u₀ u₁ u₂ u₃ = -u₂ ^ 3 / u₃ ^ 2 := by
  rfl

/-- Right-hand side of (3.14) in Subcase 1.3a: $v_t = 2 v_x^3 v_{xxx}/v_{xx}^3 - 3 v_x^2/v_{xx}$. -/
noncomputable def subcase13aThirdOrderRHS (_x _v₀ v₁ v₂ v₃ : ℝ) : ℝ :=
  2 * v₁ ^ 3 * v₃ / v₂ ^ 3 - 3 * v₁ ^ 2 / v₂

theorem subcase13aThirdOrderRHS_def :
    subcase13aThirdOrderRHS =
      fun _x _v₀ v₁ v₂ v₃ ↦ 2 * v₁ ^ 3 * v₃ / v₂ ^ 3 - 3 * v₁ ^ 2 / v₂ := by
  rfl

@[simp, grind =]
theorem subcase13aThirdOrderRHS_apply (x v₀ v₁ v₂ v₃ : ℝ) :
    subcase13aThirdOrderRHS x v₀ v₁ v₂ v₃ = 2 * v₁ ^ 3 * v₃ / v₂ ^ 3 - 3 * v₁ ^ 2 / v₂ := by
  rfl

/-- Right-hand side of (3.16) in Subcase 1.3a: $v_t = -v_x^2 / v_{xx}$. -/
noncomputable def subcase13aSecondOrderRHS (v₀ v₁ v₂ : ℝ) : ℝ := negPowVxxRHS 2 v₀ v₁ v₂

theorem subcase13aSecondOrderRHS_def :
    subcase13aSecondOrderRHS = negPowVxxRHS 2 := by
  rfl

@[simp, grind =]
theorem subcase13aSecondOrderRHS_apply (v₀ v₁ v₂ : ℝ) :
    subcase13aSecondOrderRHS v₀ v₁ v₂ = -v₁ ^ 2 / v₂ := by
  simp only [subcase13aSecondOrderRHS, negPowVxxRHS_apply]

/-- Recursion operator $R_{13}[v] = \frac{2 v_x}{v_{xx}} D_x - 1$ in Subcase 1.3a
(eqs. (3.18a)–(3.18b)). -/
noncomputable def subcase13aRecursionOp : FirstOrderDiffOp := powerDiffOp 2 1 (-1) 0

theorem subcase13aRecursionOp_def :
    subcase13aRecursionOp = powerDiffOp 2 1 (-1) 0 := by
  rfl

@[simp, grind =]
theorem subcase13aRecursionOp_g1 (v₀ v₁ v₂ : ℝ) :
    subcase13aRecursionOp.g1 v₀ v₁ v₂ = 2 * v₁ / v₂ := by
  simp only [subcase13aRecursionOp, powerDiffOp_g1, pow_one]

@[simp, grind =]
theorem subcase13aRecursionOp_g0 (v₀ v₁ v₂ : ℝ) :
    subcase13aRecursionOp.g0 v₀ v₁ v₂ = -1 := by
  simp only [subcase13aRecursionOp, powerDiffOp_g0, pow_zero, mul_one]

/-- Potentialisation link $v_x = -u_{xx}$ between (3.13) and (3.14) in Subcase 1.3a. -/
theorem subcase13a_potentialisation_link {x : ℝ} {U : Set ℝ} {u v : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hu : ContDiff ℝ 5 u) (hv : ContDiff ℝ 4 v)
    (hlink : ∀ s ∈ U, deriv v s = -iteratedDeriv 2 u s)
    (hu3 : iteratedDeriv 3 u x ≠ 0) :
    deriv (evalThirdOrder subcase13aThirdOrderRHS v) x =
      -iteratedDeriv 2 (evalThirdOrder subcase13OriginalRHS u) x := by
  have hlink' : ∀ s ∈ U, deriv v s = (-1 : ℝ) * iteratedDeriv 2 u s := fun s hs ↦ by
    rw [hlink s hs]
    ring
  have h := linear_potentialisation_link (m := 3) (α := 2) (β := -3) (γ := -1)
    hU hxU (by norm_num) hu hv hlink' hu3 ⟨by norm_num, by norm_num⟩
  have h1 : evalThirdOrder (fun _ _ v₁ v₂ v₃ ↦
      2 * v₁ ^ 3 * v₃ / v₂ ^ 3 + -3 * v₁ ^ (3 - 1) / v₂) v =
      evalThirdOrder subcase13aThirdOrderRHS v := by
    ext s
    simp only [evalThirdOrder_apply, subcase13aThirdOrderRHS_apply]
    ring
  have h2 : evalThirdOrder (fun _ _ _ u₂ u₃ ↦ (-1 : ℝ) * u₂ ^ 3 / u₃ ^ 2) u =
      evalThirdOrder subcase13OriginalRHS u := by
    ext s
    simp only [evalThirdOrder_apply, subcase13OriginalRHS_apply]
    ring
  rw [h1, h2, neg_one_mul] at h
  exact h

/-- Second-order equation (3.16) admits (3.14) as a third-order Lie-Bäcklund symmetry. -/
theorem subcase13a_isLieBacklundSymmetry :
    IsLieBacklundSymmetryOn subcase13aSecondOrderRHS subcase13aThirdOrderRHS {p | p.2.2.2 ≠ 0} := by
  rw [isLieBacklundSymmetryOn_iff]
  intro v hv x hv2
  simp only [Set.mem_ofPred_eq] at hv2
  have h1 : subcase13aSecondOrderRHS = negPowVxxRHS 2 := rfl
  have h2 : subcase13aThirdOrderRHS = genThirdOrder 2 (-3) 0 3 := by
    ext
    simp only [subcase13aThirdOrderRHS_apply, genThirdOrder_apply]
    ring
  rw [h1, h2, negPowVxx_genThirdOrder_res 2 3 2 (-3) 0 hv hv2, negPowVxx_deriv3 2 hv hv2]
  simp only [Nat.reduceSubDiff, Nat.cast_ofNat]
  field_simp [hv2]
  ring

/-- Recursion operator `subcase13aRecursionOp` (eqs. (3.18a)–(3.18b)) for (3.16) on
$\{v_{xx} \ne 0\}$. -/
theorem subcase13a_isDiffRecursionOp :
    IsDiffRecursionOpOn subcase13aSecondOrderRHS subcase13aRecursionOp {p | p.2.2 ≠ 0} := by
  rw [isDiffRecursionOpOn_iff]
  intro v hv ψ hψ x hv2
  simp only [Set.mem_ofPred_eq] at hv2
  have h1 : subcase13aSecondOrderRHS = negPowVxxRHS 2 := rfl
  have h2 : subcase13aRecursionOp = powerDiffOp 2 1 (-1) 0 := rfl
  rw [← sub_eq_zero, h1, h2, negPowVxx_powerDiffOp_comm 2 1 0 2 (-1) hv hψ hv2]
  simp only [Nat.reduceSubDiff, Nat.cast_ofNat]
  field_simp [hv2]
  ring

/-- First hierarchy flow $v_{t_1} = R_{13}[v](v_t)$ matches (3.14) pointwise. -/
theorem subcase13a_hierarchyFlow_one {x : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 3 v) (hv2 : iteratedDeriv 2 v x ≠ 0) :
    subcase13aRecursionOp.hierarchyFlow subcase13aSecondOrderRHS 1 v x =
      evalThirdOrder subcase13aThirdOrderRHS v x := by
  have hv₁ := hasDerivAt_1 hv (by norm_num) x
  have hdF : HasDerivAt (evalSecondOrder subcase13aSecondOrderRHS v)
      (-2 * deriv v x + deriv v x ^ 2 * iteratedDeriv 3 v x / iteratedDeriv 2 v x ^ 2) x :=
    hasDerivAt_of_eq
      ((((hv₁.pow 2).neg).div (hasDerivAt_iteratedDeriv 2 hv (by norm_num) x) hv2))
      (fun _ ↦ by
        simp only [evalSecondOrder_apply, subcase13aSecondOrderRHS_apply, Pi.div_apply,
          Pi.neg_apply, Pi.pow_apply])
      (by simp only [Nat.cast_ofNat, Pi.neg_apply, Pi.pow_apply]; field_simp [hv2]; ring)
  simp only [FirstOrderDiffOp.hierarchyFlow_one, FirstOrderDiffOp.apply_eval,
    evalSecondOrder_apply, evalThirdOrder_apply, subcase13aRecursionOp_g1, subcase13aRecursionOp_g0,
    subcase13aSecondOrderRHS_apply, subcase13aThirdOrderRHS_apply, hdF.deriv]
  field_simp [hv2]
  ring

end Papers.arxiv_2406_07425
