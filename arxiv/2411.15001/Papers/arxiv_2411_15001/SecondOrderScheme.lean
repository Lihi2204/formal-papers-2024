module

public import Papers.arxiv_2411_15001.D2Q5Model

/-!
# Second-Order D2Q5 Kinetic Scheme, Finite-Volume Form, and Moment Bijection

Formalizes Remark 1 (`α = 0` reduction), exact characteristic integration
(`\label{eq:integration_charac}`), Section 2.2 (`\label{eq:order2_implicit}`–
`\label{ex:D2Q5_order2}`, Proposition 6), and Section 3.2's canonical D2Q5 moment bijection
(`\label{eq:moments_matrix}`, lines 455–477) of Wissocq, Liu, and Abgrall
(*A positive- and bound-preserving vectorial lattice Boltzmann method in two dimensions*), built on
`Papers.«arxiv-2411.15001».D2Q5Model`:

## Main declarations

- **Remark 1 & characteristic integration** (`\label{eq:integration_charac}`):
  `VectorialLBM.d2q5Maxwellian_alpha_zero`,
  `VectorialLBM.isConsistentMaxwellian_d2q4_of_alpha_zero`,
  `VectorialLBM.bgkCharacteristic_integral_eq`,
  `VectorialLBM.bgkCharacteristic_integral_eq_of_hasFDerivAt`.
- **Second-order kinetic scheme** (`\label{eq:order2_implicit}`–`\label{ex:D2Q5_order2}`):
  `VectorialLBM.d2q5MacroOfDist`, `VectorialLBM.d2q5SecondOrderVarChange`,
  `VectorialLBM.sum_d2q5SecondOrderVarChange`, `VectorialLBM.d2q5SecondOrder_implicit_iff_explicit`,
  `VectorialLBM.tendsto_d2q5SecondOrderVarUpdate_zero`, `VectorialLBM.d2q5SecondOrderStep`,
  `VectorialLBM.d2q5SecondOrderMacroStep`, `VectorialLBM.d2q5SecondOrderStep_of_eq_maxwellian`,
  `VectorialLBM.d2q5SecondOrderMacroStep_of_eq_maxwellian`.
- **Finite-volume form & conservation** (Prop. 6, `\label{eq:2nd-order_FV}`–`_flux`):
  `VectorialLBM.d2q5SecondOrderDeltaFluxX`, `VectorialLBM.d2q5SecondOrderDeltaFluxY`,
  `VectorialLBM.d2q5SecondOrderFluxX`, `VectorialLBM.d2q5SecondOrderFluxY`,
  `VectorialLBM.d2q5SecondOrderMacroStep_eq_fv`, `VectorialLBM.sum_Icc_d2q5SecondOrderMacroStep`.
- **D2Q5 moment bijection & moment-space schemes** (`\label{eq:moments_matrix}`, Sec. 3.2):
  `VectorialLBM.d2q5MomMat`, `VectorialLBM.d2q5MomInvMat`, `VectorialLBM.d2q5MomApply`,
  `VectorialLBM.d2q5MomInvApply`, `VectorialLBM.d2q5MomEquiv`, `VectorialLBM.d2q5EqMom`,
  `VectorialLBM.d2q5MomApply_maxwellian`, `VectorialLBM.d2q5MomApply_firstOrderStep`,
  `VectorialLBM.d2q5MomApply_secondOrderStep`.
- **Non-admissibility witness**: `VectorialLBM.d2q5SecondOrder_nonAdmissible_witness`.

## Source correspondence

Corresponds to `main.tex` lines 186–201, 321–358, 390–426,
452–477, and 1002–1027 (Remark 1, `\label{eq:integration_charac}`, `\label{eq:order2_implicit}`–
`\label{ex:D2Q5_order2}`, Prop. 6, `\label{eq:2nd-order_FV}`, `\label{eq:2nd-order_flux}`,
`\label{eq:moments_matrix}`).

## Formalization notes

1. Eq. (`\label{eq:integration_charac}`, lines 194–195) writes `y_i` and `t + s` for `y_j` and
   `t^n + s`.
2. Unblended second-order steps can exit `eulerAdmissibleSet 2` even from admissible populations
   with Bouchut-admissible speed (`d2q5SecondOrder_nonAdmissible_witness`).
-/

@[expose] public section

open scoped BigOperators CompressibleEuler Filter Matrix

noncomputable section

namespace Papers.arxiv_2411_15001.VectorialLBM

/-! ### 1. Remark 1 and Exact Characteristic Integration -/

section CharacteristicIntegration

/-- **Remark 1 (`α = 0` reduction to the four-wave D2Q4 model)**: when `α = 0`, the fifth
rest-wave Maxwellian vanishes (`0`) and `d2q5Maxwellian` reduces to the four-wave D2Q4
Maxwellians `(1 / 4) • u ± (2 * a)⁻¹ • f u` and `(1 / 4) • u ± (2 * a)⁻¹ • g u`. -/
theorem d2q5Maxwellian_alpha_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (a : ℝ) (k : Fin 5) (u : E) :
    d2q5Maxwellian f g 0 a k u =
      match k with
      | 0 => (1 / 4 : ℝ) • u + (2 * a)⁻¹ • f u
      | 1 => (1 / 4 : ℝ) • u - (2 * a)⁻¹ • f u
      | 2 => (1 / 4 : ℝ) • u + (2 * a)⁻¹ • g u
      | 3 => (1 / 4 : ℝ) • u - (2 * a)⁻¹ • g u
      | 4 => 0 := by
  fin_cases k <;> simp

/-- At `α = 0`, the first four waves of `d2q5Maxwellian` form a consistent 4-wave (D2Q4)
kinetic model whenever `a ≠ 0`. -/
theorem isConsistentMaxwellian_d2q4_of_alpha_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) {a : ℝ} (ha : a ≠ 0) :
    IsConsistentMaxwellian (fun k : Fin 4 ↦ d2q5VelX a k.castSucc)
      (fun k : Fin 4 ↦ d2q5VelY a k.castSucc)
      (fun k : Fin 4 ↦ d2q5Maxwellian f g 0 a k.castSucc) f g := by
  have h5 := isConsistentMaxwellian_d2q5 f g 0 ha
  intro u
  have h0 := h5.sum_eq u
  have hx := h5.sum_velX_smul u
  have hy := h5.sum_velY_smul u
  rw [Fin.sum_univ_castSucc] at h0 hx hy
  have hlast : Fin.last 4 = (4 : Fin 5) := rfl
  rw [hlast, d2q5Maxwellian_four, zero_smul, add_zero] at h0
  rw [hlast, d2q5VelX_four, zero_smul, add_zero] at hx
  rw [hlast, d2q5VelY_four, zero_smul, add_zero] at hy
  exact ⟨h0, hx, hy⟩

/-- **Exact characteristic integration (`\label{eq:integration_charac}`)**: integrating the BGK
relaxation ODE along the `k`-th characteristic `s ↦ (x + ex k * s, y + ey k * s, t + s)` over
`0..dt` yields Eq. (`\label{eq:integration_charac}`). -/
theorem bgkCharacteristic_integral_eq {Q : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ex ey : Fin Q → ℝ} {M : Fin Q → E → E}
    {eps dt x y t : ℝ} (uEps : Fin Q → ℝ × ℝ × ℝ → E) (k : Fin Q)
    (hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) dt,
      HasDerivAt (fun r : ℝ ↦ uEps k (x + ex k * r, y + ey k * r, t + r))
        (eps⁻¹ • (M k (∑ l : Fin Q, uEps l (x + ex k * s, y + ey k * s, t + s)) -
          uEps k (x + ex k * s, y + ey k * s, t + s))) s)
    (hint : IntervalIntegrable
      (fun s : ℝ ↦ eps⁻¹ • (M k (∑ l : Fin Q, uEps l (x + ex k * s, y + ey k * s, t + s)) -
        uEps k (x + ex k * s, y + ey k * s, t + s))) MeasureTheory.volume (0 : ℝ) dt) :
    uEps k (x + ex k * dt, y + ey k * dt, t + dt) - uEps k (x, y, t) =
      ∫ s in (0 : ℝ)..dt,
        eps⁻¹ • (M k (∑ l : Fin Q, uEps l (x + ex k * s, y + ey k * s, t + s)) -
          uEps k (x + ex k * s, y + ey k * s, t + s)) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa only [mul_zero, add_zero] using h.symm

/-- **Chain-rule corollary of exact characteristic integration (`\label{eq:kinetic}` →
`\label{eq:integration_charac}`)**: if `uEps k` is Fréchet differentiable along the `k`-th
characteristic path with directional derivative `Du s (ex k, ey k, 1)` solving the BGK kinetic
equation `\label{eq:kinetic}`, then `bgkCharacteristic_integral_eq` holds. -/
theorem bgkCharacteristic_integral_eq_of_hasFDerivAt {Q : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ex ey : Fin Q → ℝ} {M : Fin Q → E → E}
    {eps dt x y t : ℝ} (uEps : Fin Q → ℝ × ℝ × ℝ → E)
    (Du : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] E) (k : Fin Q)
    (hfderiv : ∀ s ∈ Set.uIcc (0 : ℝ) dt,
      HasFDerivAt (uEps k) (Du s) (x + ex k * s, y + ey k * s, t + s))
    (hpde : ∀ s ∈ Set.uIcc (0 : ℝ) dt,
      Du s (ex k, ey k, 1) =
        eps⁻¹ • (M k (∑ l : Fin Q, uEps l (x + ex k * s, y + ey k * s, t + s)) -
          uEps k (x + ex k * s, y + ey k * s, t + s)))
    (hint : IntervalIntegrable
      (fun s : ℝ ↦ eps⁻¹ • (M k (∑ l : Fin Q, uEps l (x + ex k * s, y + ey k * s, t + s)) -
        uEps k (x + ex k * s, y + ey k * s, t + s))) MeasureTheory.volume (0 : ℝ) dt) :
    uEps k (x + ex k * dt, y + ey k * dt, t + dt) - uEps k (x, y, t) =
      ∫ s in (0 : ℝ)..dt,
        eps⁻¹ • (M k (∑ l : Fin Q, uEps l (x + ex k * s, y + ey k * s, t + s)) -
          uEps k (x + ex k * s, y + ey k * s, t + s)) := by
  refine bgkCharacteristic_integral_eq uEps k (fun s hs ↦ ?_) hint
  have hx : HasDerivAt (fun r : ℝ ↦ x + ex k * r) (0 + ex k * 1) s :=
    (hasDerivAt_const s x).add ((hasDerivAt_id s).const_mul (ex k))
  have hy : HasDerivAt (fun r : ℝ ↦ y + ey k * r) (0 + ey k * 1) s :=
    (hasDerivAt_const s y).add ((hasDerivAt_id s).const_mul (ey k))
  have ht : HasDerivAt (fun r : ℝ ↦ t + r) (0 + 1) s :=
    (hasDerivAt_const s t).add (hasDerivAt_id s)
  rw [zero_add, mul_one] at hx hy
  rw [zero_add] at ht
  have hpath := hx.hasFDerivAt.prodMk (hy.hasFDerivAt.prodMk ht.hasFDerivAt)
  have hcomp := ((hfderiv s hs).comp s hpath).hasDerivAt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, hpde s hs] using hcomp

end CharacteristicIntegration

/-! ### 2. Crank–Nicolson Variable Change and Second-Order Kinetic Scheme -/

section SecondOrderKinetic

/-- Zeroth macroscopic moment `u_{i,j} = ∑ k, u_{k,i,j}` of a five-population D2Q5
distribution field `uDist : Fin 5 → ℤ × ℤ → E`. -/
def d2q5MacroOfDist {E : Type*} [AddCommMonoid E] (uDist : Fin 5 → ℤ × ℤ → E)
    (p : ℤ × ℤ) : E :=
  ∑ l : Fin 5, uDist l p

theorem d2q5MacroOfDist_def {E : Type*} [AddCommMonoid E] (uDist : Fin 5 → ℤ × ℤ → E)
    (p : ℤ × ℤ) :
    d2q5MacroOfDist uDist p = ∑ l : Fin 5, uDist l p := rfl

theorem d2q5MacroOfDist_maxwellian {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (p : ℤ × ℤ) :
    d2q5MacroOfDist (fun k q ↦ d2q5Maxwellian f g α a k (u q)) p = u p := by
  rw [d2q5MacroOfDist_def]
  exact d2q5Maxwellian_sum f g α a (u p)

/-- Second-order Crank–Nicolson explicit variable change (`\label{eq:variable_change_O2}`):
$\overline{u}_{k,i,j}^{\varepsilon} = u_{k,i,j}^{\varepsilon} - \frac{\Delta t}{2\varepsilon}
(M_k(u_{i,j}^{\varepsilon}) - u_{k,i,j}^{\varepsilon})$. -/
def d2q5SecondOrderVarChange {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Fin 5 → E → E) (dt eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) : E :=
  uDist k (i, j) - (dt / (2 * eps)) • (M k (d2q5MacroOfDist uDist (i, j)) - uDist k (i, j))

theorem d2q5SecondOrderVarChange_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Fin 5 → E → E) (dt eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5SecondOrderVarChange M dt eps uDist k i j =
      uDist k (i, j) -
        (dt / (2 * eps)) • (M k (d2q5MacroOfDist uDist (i, j)) - uDist k (i, j)) := rfl

/-- Zeroth-moment conservation under `d2q5SecondOrderVarChange`:
$\sum_k \overline{u}_{k,i,j}^{\varepsilon} = \sum_k u_{k,i,j}^{\varepsilon}$ whenever
$\sum_k M_k(u) = u$. -/
theorem sum_d2q5SecondOrderVarChange {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Fin 5 → E → E} (hM : ∀ u : E, ∑ k : Fin 5, M k u = u) (dt eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    ∑ k : Fin 5, d2q5SecondOrderVarChange M dt eps uDist k i j = d2q5MacroOfDist uDist (i, j) := by
  simp_rw [d2q5SecondOrderVarChange_def]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
    hM (d2q5MacroOfDist uDist (i, j)), ← d2q5MacroOfDist_def, sub_self, smul_zero, sub_zero]

/-- Explicit/implicit Crank–Nicolson equivalence (`\label{eq:order2_implicit}`): for `0 < eps`,
`0 ≤ dt`, and consistent zeroth moment `∑ k, M k u = u`, the implicit trapezoidal relaxation
step along exact characteristics holds iff the explicit `d2q5SecondOrderVarChange` update holds. -/
theorem d2q5SecondOrder_implicit_iff_explicit {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Fin 5 → E → E} (hM : ∀ u : E, ∑ k : Fin 5, M k u = u) {dt eps : ℝ}
    (heps : 0 < eps) (hdt : 0 ≤ dt) (uDist uDistNext : Fin 5 → ℤ × ℤ → E) :
    (∀ (k : Fin 5) (i j : ℤ),
      uDistNext k (i + d2q5ShiftX k, j + d2q5ShiftY k) - uDist k (i, j) =
        (dt / (2 * eps)) •
          ((M k (d2q5MacroOfDist uDist (i, j)) - uDist k (i, j)) +
            (M k (d2q5MacroOfDist uDistNext (i + d2q5ShiftX k, j + d2q5ShiftY k)) -
              uDistNext k (i + d2q5ShiftX k, j + d2q5ShiftY k)))) ↔
    (∀ (k : Fin 5) (i j : ℤ),
      d2q5SecondOrderVarChange M dt eps uDistNext k (i + d2q5ShiftX k) (j + d2q5ShiftY k) =
        d2q5SecondOrderVarChange M dt eps uDist k i j +
          (dt / (eps + dt / 2)) •
            (M k (∑ l : Fin 5, d2q5SecondOrderVarChange M dt eps uDist l i j) -
              d2q5SecondOrderVarChange M dt eps uDist k i j)) := by
  have heps2_ne : 2 * eps ≠ 0 := (mul_pos two_pos heps).ne'
  have hsum_ne : eps + dt / 2 ≠ 0 := (by linarith : 0 < eps + dt / 2).ne'
  have hc1 : 1 + dt / (2 * eps) - (1 + dt / (2 * eps)) * (dt / (eps + dt / 2)) =
      1 - dt / (2 * eps) := by field_simp [heps2_ne, hsum_ne]; ring
  have hc2 : -(dt / (2 * eps)) + (dt / (eps + dt / 2)) * (1 + dt / (2 * eps)) =
      dt / (2 * eps) := by field_simp [heps2_ne, hsum_ne]; ring
  have hid : ∀ (u0 uk : E) (k : Fin 5),
      let ub := uk - (dt / (2 * eps)) • (M k u0 - uk)
      ub + (dt / (eps + dt / 2)) • (M k u0 - ub) = uk + (dt / (2 * eps)) • (M k u0 - uk) := by
    intro u0 uk k
    dsimp only
    have hl : uk - (dt / (2 * eps)) • (M k u0 - uk) +
        (dt / (eps + dt / 2)) • (M k u0 - (uk - (dt / (2 * eps)) • (M k u0 - uk))) =
        (1 + dt / (2 * eps) - (1 + dt / (2 * eps)) * (dt / (eps + dt / 2))) • uk +
        (-(dt / (2 * eps)) + (dt / (eps + dt / 2)) * (1 + dt / (2 * eps))) • M k u0 := by module
    rw [hl, hc1, hc2]
    module
  simp_rw [sum_d2q5SecondOrderVarChange hM dt eps uDist]
  have hid_diff : ∀ k i j,
      d2q5SecondOrderVarChange M dt eps uDistNext k (i + d2q5ShiftX k) (j + d2q5ShiftY k) -
          (d2q5SecondOrderVarChange M dt eps uDist k i j +
            (dt / (eps + dt / 2)) • (M k (d2q5MacroOfDist uDist (i, j)) -
              d2q5SecondOrderVarChange M dt eps uDist k i j)) =
        (uDistNext k (i + d2q5ShiftX k, j + d2q5ShiftY k) - uDist k (i, j)) -
          (dt / (2 * eps)) • ((M k (d2q5MacroOfDist uDist (i, j)) - uDist k (i, j)) +
            (M k (d2q5MacroOfDist uDistNext (i + d2q5ShiftX k, j + d2q5ShiftY k)) -
              uDistNext k (i + d2q5ShiftX k, j + d2q5ShiftY k))) := fun k i j ↦ by
    have h1 := hid (d2q5MacroOfDist uDist (i, j)) (uDist k (i, j)) k
    dsimp only at h1
    rw [d2q5SecondOrderVarChange_def, d2q5SecondOrderVarChange_def, h1]
    module
  constructor <;> intro h k i j
  · rw [← sub_eq_zero, hid_diff, sub_eq_zero]
    exact h k i j
  · rw [← sub_eq_zero, ← hid_diff, sub_eq_zero]
    exact h k i j

/-- Vanishing-relaxation limit (`ε → 0⁺`) of the second-order explicit collision step yields
`2 • M_k(u) - \overline{u}_k`. -/
theorem tendsto_d2q5SecondOrderVarUpdate_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ub Mk : E) {dt : ℝ} (hdt : 0 < dt) :
    Filter.Tendsto (fun eps : ℝ ↦ ub + (dt / (eps + dt / 2)) • (Mk - ub))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 : ℝ) • Mk - ub)) := by
  have hcont : ContinuousAt (fun eps : ℝ ↦ dt / (eps + dt / 2)) 0 :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const)
      (by simpa using (half_pos hdt).ne')
  have hval : dt / ((0 : ℝ) + dt / 2) = 2 := by
    rw [zero_add, div_div_eq_mul_div, mul_div_cancel_left₀ _ hdt.ne']
  have hfrac : Filter.Tendsto (fun eps : ℝ ↦ dt / (eps + dt / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 : ℝ)) := by
    have h0 := hcont.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhds 0)
    rwa [hval] at h0
  rw [show (2 : ℝ) • Mk - ub = ub + (2 : ℝ) • (Mk - ub) by module]
  exact tendsto_const_nhds.add (hfrac.smul tendsto_const_nhds)

/-- Second-order D2Q5 kinetic distribution update (`\label{eq:2nd-order_kinetic}`,
`\label{ex:D2Q5_order2}`):
$u_{k, i, j}^{n+1} = 2 M_k(u_{i - \alpha_k, j - \beta_k}^n) -
u_{k, i - \alpha_k, j - \beta_k}^n$. -/
def d2q5SecondOrderStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) : E :=
  (2 : ℝ) • d2q5Maxwellian f g α a k
      (d2q5MacroOfDist uDist (i - d2q5ShiftX k, j - d2q5ShiftY k)) -
    uDist k (i - d2q5ShiftX k, j - d2q5ShiftY k)

theorem d2q5SecondOrderStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5SecondOrderStep f g α a uDist k i j = (2 : ℝ) • d2q5Maxwellian f g α a k
      (d2q5MacroOfDist uDist (i - d2q5ShiftX k, j - d2q5ShiftY k)) -
      uDist k (i - d2q5ShiftX k, j - d2q5ShiftY k) := rfl

@[simp, grind =] theorem d2q5SecondOrderStep_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderStep f g α a uDist 0 i j = (2 : ℝ) • d2q5Maxwellian f g α a 0
      (d2q5MacroOfDist uDist (i - 1, j)) - uDist 0 (i - 1, j) := by simp [d2q5SecondOrderStep_def]

@[simp, grind =] theorem d2q5SecondOrderStep_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderStep f g α a uDist 1 i j = (2 : ℝ) • d2q5Maxwellian f g α a 1
      (d2q5MacroOfDist uDist (i + 1, j)) - uDist 1 (i + 1, j) := by
  simp [d2q5SecondOrderStep_def, sub_neg_eq_add]

@[simp, grind =] theorem d2q5SecondOrderStep_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderStep f g α a uDist 2 i j = (2 : ℝ) • d2q5Maxwellian f g α a 2
      (d2q5MacroOfDist uDist (i, j - 1)) - uDist 2 (i, j - 1) := by simp [d2q5SecondOrderStep_def]

@[simp, grind =] theorem d2q5SecondOrderStep_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderStep f g α a uDist 3 i j = (2 : ℝ) • d2q5Maxwellian f g α a 3
      (d2q5MacroOfDist uDist (i, j + 1)) - uDist 3 (i, j + 1) := by
  simp [d2q5SecondOrderStep_def, sub_neg_eq_add]

@[simp, grind =] theorem d2q5SecondOrderStep_four {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderStep f g α a uDist 4 i j = (2 : ℝ) • d2q5Maxwellian f g α a 4
      (d2q5MacroOfDist uDist (i, j)) - uDist 4 (i, j) := by simp [d2q5SecondOrderStep_def]

/-- Second-order D2Q5 macroscopic conserved-variable update
$u_{i,j}^{n+1} = \sum_{k=1}^5 u_{k, i, j}^{n+1}$. -/
def d2q5SecondOrderMacroStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : E :=
  ∑ k : Fin 5, d2q5SecondOrderStep f g α a uDist k i j

theorem d2q5SecondOrderMacroStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderMacroStep f g α a uDist i j =
      ∑ k : Fin 5, d2q5SecondOrderStep f g α a uDist k i j := rfl

/-- Explicit five-term expansion of `d2q5SecondOrderMacroStep` (`\label{ex:D2Q5_order2}`). -/
theorem d2q5SecondOrderMacroStep_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderMacroStep f g α a uDist i j =
      ((2 : ℝ) • d2q5Maxwellian f g α a 0 (d2q5MacroOfDist uDist (i - 1, j)) - uDist 0 (i - 1, j)) +
      ((2 : ℝ) • d2q5Maxwellian f g α a 1 (d2q5MacroOfDist uDist (i + 1, j)) - uDist 1 (i + 1, j)) +
      ((2 : ℝ) • d2q5Maxwellian f g α a 2 (d2q5MacroOfDist uDist (i, j - 1)) - uDist 2 (i, j - 1)) +
      ((2 : ℝ) • d2q5Maxwellian f g α a 3 (d2q5MacroOfDist uDist (i, j + 1)) - uDist 3 (i, j + 1)) +
      ((2 : ℝ) • d2q5Maxwellian f g α a 4 (d2q5MacroOfDist uDist (i, j)) - uDist 4 (i, j)) := by
  rw [d2q5SecondOrderMacroStep_def, Fin.sum_univ_five]
  simp only [d2q5SecondOrderStep_zero, d2q5SecondOrderStep_one, d2q5SecondOrderStep_two,
    d2q5SecondOrderStep_three, d2q5SecondOrderStep_four]

/-- Any spatially constant five-population distribution `fun k _ ↦ u0 k` has its macroscopic sum
preserved in one second-order step. -/
theorem d2q5SecondOrderMacroStep_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u0 : Fin 5 → E) (i j : ℤ) :
    d2q5SecondOrderMacroStep f g α a (fun k _ ↦ u0 k) i j = ∑ k : Fin 5, u0 k := by
  have hmacro : ∀ p : ℤ × ℤ, d2q5MacroOfDist (fun k _ ↦ u0 k) p = ∑ k : Fin 5, u0 k := fun _ ↦ rfl
  rw [d2q5SecondOrderMacroStep_def]
  simp_rw [d2q5SecondOrderStep_def, hmacro, Finset.sum_sub_distrib, ← Finset.smul_sum,
    d2q5Maxwellian_sum]
  module

/-- Constant equilibrium distributions `fun k _ ↦ d2q5Maxwellian f g α a k c` are preserved by
`d2q5SecondOrderMacroStep`. -/
@[simp] theorem d2q5SecondOrderMacroStep_const_maxwellian {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (c : E) (i j : ℤ) :
    d2q5SecondOrderMacroStep f g α a (fun k _ ↦ d2q5Maxwellian f g α a k c) i j = c := by
  rw [d2q5SecondOrderMacroStep_const, d2q5Maxwellian_sum]

/-- Equilibrium initialization reduces `d2q5SecondOrderStep` to `d2q5FirstOrderStep`. -/
theorem d2q5SecondOrderStep_of_eq_maxwellian {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5SecondOrderStep f g α a (fun l p ↦ d2q5Maxwellian f g α a l (u p)) k i j =
      d2q5FirstOrderStep f g α a u k i j := by
  rw [d2q5SecondOrderStep_def, d2q5FirstOrderStep_def, d2q5MacroOfDist_maxwellian]
  module

/-- Equilibrium initialization reduces `d2q5SecondOrderMacroStep` to `d2q5FirstOrderMacroStep`. -/
theorem d2q5SecondOrderMacroStep_of_eq_maxwellian {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderMacroStep f g α a (fun l p ↦ d2q5Maxwellian f g α a l (u p)) i j =
      d2q5FirstOrderMacroStep f g α a u i j := by
  rw [d2q5SecondOrderMacroStep_def, d2q5FirstOrderMacroStep_def]
  simp_rw [d2q5SecondOrderStep_of_eq_maxwellian]

end SecondOrderKinetic

/-! ### 3. Finite-Volume Equivalence and Discrete Conservation (Proposition 6) -/

section SecondOrderFV

/-- Second-order $x$-interface flux correction (`\label{eq:2nd-order_flux}`):
$\Delta F_{i+1/2,j} = a [M_1(u_{i,j}) - u_{1,i,j} - M_2(u_{i+1,j}) + u_{2,i+1,j}]$. -/
def d2q5SecondOrderDeltaFluxX {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : E :=
  a • (d2q5Maxwellian f 0 α a 0 (d2q5MacroOfDist uDist (i, j)) - uDist 0 (i, j) -
    d2q5Maxwellian f 0 α a 1 (d2q5MacroOfDist uDist (i + 1, j)) + uDist 1 (i + 1, j))

/-- Second-order $y$-interface flux correction (`\label{eq:2nd-order_flux}`):
$\Delta G_{i,j+1/2} = a [M_3(u_{i,j}) - u_{3,i,j} - M_4(u_{i,j+1}) + u_{4,i,j+1}]$. -/
def d2q5SecondOrderDeltaFluxY {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : E :=
  a • (d2q5Maxwellian 0 g α a 2 (d2q5MacroOfDist uDist (i, j)) - uDist 2 (i, j) -
    d2q5Maxwellian 0 g α a 3 (d2q5MacroOfDist uDist (i, j + 1)) + uDist 3 (i, j + 1))

theorem d2q5SecondOrderDeltaFluxX_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderDeltaFluxX f α a uDist i j = a • (d2q5Maxwellian f 0 α a 0
      (d2q5MacroOfDist uDist (i, j)) - uDist 0 (i, j) - d2q5Maxwellian f 0 α a 1
      (d2q5MacroOfDist uDist (i + 1, j)) + uDist 1 (i + 1, j)) := rfl

theorem d2q5SecondOrderDeltaFluxY_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderDeltaFluxY g α a uDist i j = a • (d2q5Maxwellian 0 g α a 2
      (d2q5MacroOfDist uDist (i, j)) - uDist 2 (i, j) - d2q5Maxwellian 0 g α a 3
      (d2q5MacroOfDist uDist (i, j + 1)) + uDist 3 (i, j + 1)) := rfl

theorem d2q5SecondOrderDeltaFluxX_of_eq_maxwellian {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderDeltaFluxX f α a (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 0 := by
  rw [d2q5SecondOrderDeltaFluxX_def, d2q5MacroOfDist_maxwellian, d2q5MacroOfDist_maxwellian]
  simp only [d2q5Maxwellian_zero, d2q5Maxwellian_one]
  module

theorem d2q5SecondOrderDeltaFluxY_of_eq_maxwellian {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderDeltaFluxY g α a (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 0 := by
  rw [d2q5SecondOrderDeltaFluxY_def, d2q5MacroOfDist_maxwellian, d2q5MacroOfDist_maxwellian]
  simp only [d2q5Maxwellian_two, d2q5Maxwellian_three]
  module

/-- Second-order D2Q5 $x$-numerical flux (`\label{eq:2nd-order_flux}`):
$F^{(2)}_{i+1/2,j} = F^{(1)}_{i+1/2,j} + \Delta F_{i+1/2,j}$. -/
def d2q5SecondOrderFluxX {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : E :=
  d2q5FirstOrderFlux f α a (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i + 1, j)) +
    d2q5SecondOrderDeltaFluxX f α a uDist i j

/-- Second-order D2Q5 $y$-numerical flux (`\label{eq:2nd-order_flux}`):
$G^{(2)}_{i,j+1/2} = G^{(1)}_{i,j+1/2} + \Delta G_{i,j+1/2}$. -/
def d2q5SecondOrderFluxY {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) : E :=
  d2q5FirstOrderFlux g α a (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i, j + 1)) +
    d2q5SecondOrderDeltaFluxY g α a uDist i j

theorem d2q5SecondOrderFluxX_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderFluxX f α a uDist i j = d2q5FirstOrderFlux f α a
      (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i + 1, j)) +
      d2q5SecondOrderDeltaFluxX f α a uDist i j := rfl

theorem d2q5SecondOrderFluxY_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (α a : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderFluxY g α a uDist i j = d2q5FirstOrderFlux g α a
      (d2q5MacroOfDist uDist (i, j)) (d2q5MacroOfDist uDist (i, j + 1)) +
      d2q5SecondOrderDeltaFluxY g α a uDist i j := rfl

theorem d2q5SecondOrderFluxX_of_eq_maxwellian {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderFluxX f α a (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j =
      d2q5FirstOrderFlux f α a (u (i, j)) (u (i + 1, j)) := by
  rw [d2q5SecondOrderFluxX_def, d2q5SecondOrderDeltaFluxX_of_eq_maxwellian,
    d2q5MacroOfDist_maxwellian, d2q5MacroOfDist_maxwellian, add_zero]

theorem d2q5SecondOrderFluxY_of_eq_maxwellian {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderFluxY g α a (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j =
      d2q5FirstOrderFlux g α a (u (i, j)) (u (i, j + 1)) := by
  rw [d2q5SecondOrderFluxY_def, d2q5SecondOrderDeltaFluxY_of_eq_maxwellian,
    d2q5MacroOfDist_maxwellian, d2q5MacroOfDist_maxwellian, add_zero]

/-- **Proposition 6 (`\label{eq:2nd-order_FV}`)**: under exact streaming `dt * a = dx` (`dx ≠ 0`,
`a ≠ 0`), `d2q5SecondOrderMacroStep` equals the conservative 2D finite-volume update with fluxes
`d2q5SecondOrderFluxX` and `d2q5SecondOrderFluxY`. -/
theorem d2q5SecondOrderMacroStep_eq_fv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α : ℝ) {a dt dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0) (hstream : dt * a = dx)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5SecondOrderMacroStep f g α a uDist i j =
      d2q5MacroOfDist uDist (i, j) - (dt / dx) •
        ((d2q5SecondOrderFluxX f α a uDist i j - d2q5SecondOrderFluxX f α a uDist (i - 1) j) +
          (d2q5SecondOrderFluxY g α a uDist i j - d2q5SecondOrderFluxY g α a uDist i (j - 1))) := by
  have hdt_dx : dt / dx = a⁻¹ := by
    rw [← hstream, div_mul_cancel_left₀]
    intro h0
    rw [h0, zero_mul] at hstream
    exact hdx hstream.symm
  have h1 := d2q5FirstOrderMacroStep_eq_fv f g α ha hdx hstream (d2q5MacroOfDist uDist) i j
  have h4 : uDist 4 (i, j) = d2q5MacroOfDist uDist (i, j) -
      (uDist 0 (i, j) + uDist 1 (i, j) + uDist 2 (i, j) + uDist 3 (i, j)) := by
    rw [d2q5MacroOfDist_def, Fin.sum_univ_five]
    module
  have hdiff : d2q5SecondOrderMacroStep f g α a uDist i j =
      d2q5FirstOrderMacroStep f g α a (d2q5MacroOfDist uDist) i j -
        a⁻¹ • ((d2q5SecondOrderDeltaFluxX f α a uDist i j -
            d2q5SecondOrderDeltaFluxX f α a uDist (i - 1) j) +
          (d2q5SecondOrderDeltaFluxY g α a uDist i j -
            d2q5SecondOrderDeltaFluxY g α a uDist i (j - 1))) := by
    rw [d2q5SecondOrderMacroStep_eq_sum, d2q5FirstOrderMacroStep_eq_sum,
      d2q5SecondOrderDeltaFluxX_def, d2q5SecondOrderDeltaFluxX_def,
      d2q5SecondOrderDeltaFluxY_def, d2q5SecondOrderDeltaFluxY_def]
    simp only [sub_add_cancel, ← smul_sub, ← smul_add, smul_smul, inv_mul_cancel₀ ha, one_smul,
      d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two, d2q5Maxwellian_three,
      d2q5Maxwellian_four]
    rw [h4]
    module
  rw [hdiff, h1, hdt_dx, d2q5SecondOrderFluxX_def, d2q5SecondOrderFluxX_def,
    d2q5SecondOrderFluxY_def, d2q5SecondOrderFluxY_def]
  simp only [sub_add_cancel]
  module

/-- **Exact 2D discrete conservation law** over any finite rectangle
`Icc iMin iMax ×ˢ Icc jMin jMax` (`iMin ≤ iMax`, `jMin ≤ jMax`) for the second-order D2Q5
finite-volume scheme: interior fluxes telescope to boundary flux differences. -/
theorem sum_Icc_d2q5SecondOrderMacroStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α : ℝ) {a dt dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0) (hstream : dt * a = dx)
    (uDist : Fin 5 → ℤ × ℤ → E) {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax)
    (hj : jMin ≤ jMax) :
    ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        d2q5SecondOrderMacroStep f g α a uDist i j =
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, d2q5MacroOfDist uDist (i, j)) -
        (dt / dx) •
          ((∑ j ∈ Finset.Icc jMin jMax, (d2q5SecondOrderFluxX f α a uDist iMax j -
              d2q5SecondOrderFluxX f α a uDist (iMin - 1) j)) +
            (∑ i ∈ Finset.Icc iMin iMax, (d2q5SecondOrderFluxY g α a uDist i jMax -
              d2q5SecondOrderFluxY g α a uDist i (jMin - 1)))) := by
  simp_rw [d2q5SecondOrderMacroStep_eq_fv f g α ha hdx hstream uDist, Finset.sum_sub_distrib,
    ← Finset.smul_sum, Finset.sum_add_distrib]
  have hx : ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        (d2q5SecondOrderFluxX f α a uDist i j - d2q5SecondOrderFluxX f α a uDist (i - 1) j) =
      ∑ j ∈ Finset.Icc jMin jMax, (d2q5SecondOrderFluxX f α a uDist iMax j -
          d2q5SecondOrderFluxX f α a uDist (iMin - 1) j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int
      (fun i ↦ d2q5SecondOrderFluxX f α a uDist i j) hi
  have hy : ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        (d2q5SecondOrderFluxY g α a uDist i j - d2q5SecondOrderFluxY g α a uDist i (j - 1)) =
      ∑ i ∈ Finset.Icc iMin iMax, (d2q5SecondOrderFluxY g α a uDist i jMax -
          d2q5SecondOrderFluxY g α a uDist i (jMin - 1)) :=
    Finset.sum_congr rfl fun i _ ↦ NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int
      (fun j ↦ d2q5SecondOrderFluxY g α a uDist i j) hj
  rw [hx, hy]
  simp only [Finset.sum_sub_distrib]

end SecondOrderFV

/-! ### 4. Canonical D2Q5 Moment Bijection and Moment-Space Schemes -/

section MomentBijection

/-- Scalar D2Q5 moment transformation matrix `Q` (`\label{eq:moments_matrix}`). -/
def d2q5MomMat : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![1, 1, 1, 1, 1],
    ![1, -1, 0, 0, 0],
    ![0, 0, 1, -1, 0],
    ![1, 1, 0, 0, 0],
    ![0, 0, 1, 1, 0]]

/-- Inverse scalar D2Q5 moment matrix `Q⁻¹` (`\label{eq:moments_matrix}`). -/
def d2q5MomInvMat : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![0, 1 / 2, 0, 1 / 2, 0],
    ![0, -(1 / 2), 0, 1 / 2, 0],
    ![0, 0, 1 / 2, 0, 1 / 2],
    ![0, 0, -(1 / 2), 0, 1 / 2],
    ![1, 0, 0, -1, -1]]

theorem d2q5MomMat_def : d2q5MomMat = Matrix.of
    ![![1, 1, 1, 1, 1], ![1, -1, 0, 0, 0], ![0, 0, 1, -1, 0],
      ![1, 1, 0, 0, 0], ![0, 0, 1, 1, 0]] := rfl

theorem d2q5MomInvMat_def : d2q5MomInvMat = Matrix.of
    ![![0, 1 / 2, 0, 1 / 2, 0], ![0, -(1 / 2), 0, 1 / 2, 0],
      ![0, 0, 1 / 2, 0, 1 / 2], ![0, 0, -(1 / 2), 0, 1 / 2],
      ![1, 0, 0, -1, -1]] := rfl

/-- Right-inverse identity `Q * Q⁻¹ = I` for the D2Q5 moment matrix. -/
@[simp]
theorem d2q5MomMat_mul_inv : d2q5MomMat * d2q5MomInvMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, d2q5MomMat_def, d2q5MomInvMat_def] <;> norm_num

/-- Left-inverse identity `Q⁻¹ * Q = I` for the D2Q5 moment matrix. -/
@[simp]
theorem d2q5MomInvMat_mul : d2q5MomInvMat * d2q5MomMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, d2q5MomMat_def, d2q5MomInvMat_def] <;> norm_num

/-- Moment vector `m = Q v` associated to a 5-population tuple `v : Fin 5 → E`. -/
def d2q5MomApply {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 5 → E) : Fin 5 → E :=
  fun k ↦ ∑ l : Fin 5, d2q5MomMat k l • v l

theorem d2q5MomApply_def {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 5 → E) (k : Fin 5) :
    d2q5MomApply v k = ∑ l : Fin 5, d2q5MomMat k l • v l := rfl

@[simp, grind =]
theorem d2q5MomApply_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 5 → E) :
    d2q5MomApply v 0 = v 0 + v 1 + v 2 + v 3 + v 4 := by
  rw [d2q5MomApply_def, Fin.sum_univ_five]; simp [d2q5MomMat_def]

@[simp, grind =]
theorem d2q5MomApply_one {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 5 → E) :
    d2q5MomApply v 1 = v 0 - v 1 := by
  rw [d2q5MomApply_def, Fin.sum_univ_five]; simp [d2q5MomMat_def]; module

@[simp, grind =]
theorem d2q5MomApply_two {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 5 → E) :
    d2q5MomApply v 2 = v 2 - v 3 := by
  rw [d2q5MomApply_def, Fin.sum_univ_five]; simp [d2q5MomMat_def]; module

@[simp, grind =]
theorem d2q5MomApply_three {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 5 → E) :
    d2q5MomApply v 3 = v 0 + v 1 := by
  rw [d2q5MomApply_def, Fin.sum_univ_five]; simp [d2q5MomMat_def]

@[simp, grind =]
theorem d2q5MomApply_four {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 5 → E) :
    d2q5MomApply v 4 = v 2 + v 3 := by
  rw [d2q5MomApply_def, Fin.sum_univ_five]; simp [d2q5MomMat_def]

/-- Inverse moment reconstruction `v = Q⁻¹ m` associated to a 5-moment tuple `m : Fin 5 → E`
(`\label{eq:moments_matrix}`). -/
def d2q5MomInvApply {E : Type*} [AddCommGroup E] [Module ℝ E] (m : Fin 5 → E) : Fin 5 → E :=
  fun k ↦ ∑ l : Fin 5, d2q5MomInvMat k l • m l

theorem d2q5MomInvApply_def {E : Type*} [AddCommGroup E] [Module ℝ E] (m : Fin 5 → E)
    (k : Fin 5) :
    d2q5MomInvApply m k = ∑ l : Fin 5, d2q5MomInvMat k l • m l := rfl

@[simp, grind =]
theorem d2q5MomInvApply_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (m : Fin 5 → E) :
    d2q5MomInvApply m 0 = (1 / 2 : ℝ) • (m 1 + m 3) := by
  rw [d2q5MomInvApply_def, Fin.sum_univ_five]; simp [d2q5MomInvMat_def]

@[simp, grind =]
theorem d2q5MomInvApply_one {E : Type*} [AddCommGroup E] [Module ℝ E] (m : Fin 5 → E) :
    d2q5MomInvApply m 1 = (1 / 2 : ℝ) • (m 3 - m 1) := by
  rw [d2q5MomInvApply_def, Fin.sum_univ_five]; simp [d2q5MomInvMat_def]; module

@[simp, grind =]
theorem d2q5MomInvApply_two {E : Type*} [AddCommGroup E] [Module ℝ E] (m : Fin 5 → E) :
    d2q5MomInvApply m 2 = (1 / 2 : ℝ) • (m 2 + m 4) := by
  rw [d2q5MomInvApply_def, Fin.sum_univ_five]; simp [d2q5MomInvMat_def]

@[simp, grind =]
theorem d2q5MomInvApply_three {E : Type*} [AddCommGroup E] [Module ℝ E] (m : Fin 5 → E) :
    d2q5MomInvApply m 3 = (1 / 2 : ℝ) • (m 4 - m 2) := by
  rw [d2q5MomInvApply_def, Fin.sum_univ_five]; simp [d2q5MomInvMat_def]; module

@[simp, grind =]
theorem d2q5MomInvApply_four {E : Type*} [AddCommGroup E] [Module ℝ E] (m : Fin 5 → E) :
    d2q5MomInvApply m 4 = m 0 - m 3 - m 4 := by
  rw [d2q5MomInvApply_def, Fin.sum_univ_five]; simp [d2q5MomInvMat_def]; module

/-- Right-inverse property `d2q5MomApply (d2q5MomInvApply m) = m`. -/
@[simp]
theorem d2q5MomApply_inv {E : Type*} [AddCommGroup E] [Module ℝ E] (m : Fin 5 → E) :
    d2q5MomApply (d2q5MomInvApply m) = m := by
  ext k; fin_cases k <;> simp <;> module

/-- Left-inverse property `d2q5MomInvApply (d2q5MomApply v) = v`. -/
@[simp]
theorem d2q5MomInvApply_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 5 → E) :
    d2q5MomInvApply (d2q5MomApply v) = v := by
  ext k; fin_cases k <;> simp <;> module

/-- Negation equivariance `d2q5MomApply (-v) = -d2q5MomApply v`. -/
theorem d2q5MomApply_neg {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 5 → E) :
    d2q5MomApply (-v) = -d2q5MomApply v := by
  ext k; simp [d2q5MomApply_def, smul_neg, Finset.sum_neg_distrib]

/-- Canonical D2Q5 linear equivalence `(Fin 5 → E) ≃ₗ[ℝ] (Fin 5 → E)` between 5-population
distributions and 5-moment vectors `m = Q v` (`\label{eq:moments_matrix}`). -/
def d2q5MomEquiv (E : Type*) [AddCommGroup E] [Module ℝ E] : (Fin 5 → E) ≃ₗ[ℝ] (Fin 5 → E) where
  toFun := d2q5MomApply
  map_add' v w := by
    ext k
    simp only [d2q5MomApply_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext k
    simp only [d2q5MomApply_def, Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  invFun := d2q5MomInvApply
  left_inv := d2q5MomInvApply_apply
  right_inv := d2q5MomApply_inv

@[simp]
theorem d2q5MomEquiv_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (v : Fin 5 → E) :
    d2q5MomEquiv E v = d2q5MomApply v := rfl

@[simp]
theorem d2q5MomEquiv_symm_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (m : Fin 5 → E) :
    (d2q5MomEquiv E).symm m = d2q5MomInvApply m := rfl

/-- Equilibrium moment vector `m^{eq} = (u, f(u)/a, g(u)/a, (1-α)u/2, (1-α)u/2)`
(`main.tex` line 1025). -/
def d2q5EqMom {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : E) : Fin 5 → E :=
  ![u, a⁻¹ • f u, a⁻¹ • g u, ((1 - α) / 2 : ℝ) • u, ((1 - α) / 2 : ℝ) • u]

theorem d2q5EqMom_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : E) : d2q5EqMom f g α a u =
      ![u, a⁻¹ • f u, a⁻¹ • g u, ((1 - α) / 2 : ℝ) • u, ((1 - α) / 2 : ℝ) • u] := rfl

@[simp, grind =] theorem d2q5EqMom_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : E) : d2q5EqMom f g α a u 0 = u := rfl
@[simp, grind =] theorem d2q5EqMom_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : E) : d2q5EqMom f g α a u 1 = a⁻¹ • f u := rfl
@[simp, grind =] theorem d2q5EqMom_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : E) : d2q5EqMom f g α a u 2 = a⁻¹ • g u := rfl
@[simp, grind =] theorem d2q5EqMom_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : E) : d2q5EqMom f g α a u 3 = ((1 - α) / 2 : ℝ) • u := rfl
@[simp, grind =] theorem d2q5EqMom_four {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : E) : d2q5EqMom f g α a u 4 = ((1 - α) / 2 : ℝ) • u := rfl

/-- Exact evaluation of `d2q5MomApply` on `d2q5Maxwellian`: for any `a ≠ 0`,
`Q M(u) = (u, f(u)/a, g(u)/a, (1-α)u/2, (1-α)u/2)`. -/
@[simp]
theorem d2q5MomApply_maxwellian {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α : ℝ) {a : ℝ} (ha : a ≠ 0) (u : E) :
    d2q5MomApply (fun k ↦ d2q5Maxwellian f g α a k u) = d2q5EqMom f g α a u := by
  have ha2 : (2 * a)⁻¹ + (2 * a)⁻¹ = a⁻¹ := by field_simp [ha]; ring
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, d2q5MomApply_zero, d2q5EqMom_zero,
      d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two, d2q5Maxwellian_three,
      d2q5Maxwellian_four]; module
  · simp only [Fin.mk_one, Fin.isValue, d2q5MomApply_one, d2q5EqMom_one,
      d2q5Maxwellian_zero, d2q5Maxwellian_one, mul_inv_rev]
    rw [← ha2]; module
  · simp only [Fin.reduceFinMk, d2q5MomApply_two, Fin.isValue, d2q5EqMom_two,
      d2q5Maxwellian_two, d2q5Maxwellian_three, mul_inv_rev]
    rw [← ha2]; module
  · simp only [Fin.reduceFinMk, d2q5MomApply_three, Fin.isValue, d2q5EqMom_three,
      d2q5Maxwellian_zero, d2q5Maxwellian_one]; module
  · simp only [Fin.reduceFinMk, d2q5MomApply_four, Fin.isValue, d2q5EqMom_four,
      d2q5Maxwellian_two, d2q5Maxwellian_three]; module

/-- **First-order scheme in moment space** (Section 3.2, lines 460–466): under exact streaming
`dt * a = dx` (`a ≠ 0`, `dx ≠ 0`), applying `d2q5MomApply` to `d2q5FirstOrderStep` yields the
finite-volume macroscopic update and explicit moments `(v₁^{n+1}, v₂^{n+1}, w₁^{n+1}, w₂^{n+1})`.
-/
theorem d2q5MomApply_firstOrderStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α : ℝ) {a dt dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0) (hstream : dt * a = dx)
    (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5MomApply (fun k ↦ d2q5FirstOrderStep f g α a u k i j) =
      ![u (i, j) - (dt / dx) •
          ((d2q5FirstOrderFlux f α a (u (i, j)) (u (i + 1, j)) -
              d2q5FirstOrderFlux f α a (u (i - 1, j)) (u (i, j))) +
            (d2q5FirstOrderFlux g α a (u (i, j)) (u (i, j + 1)) -
              d2q5FirstOrderFlux g α a (u (i, j - 1)) (u (i, j)))),
        d2q5Maxwellian f g α a 0 (u (i - 1, j)) - d2q5Maxwellian f g α a 1 (u (i + 1, j)),
        d2q5Maxwellian f g α a 2 (u (i, j - 1)) - d2q5Maxwellian f g α a 3 (u (i, j + 1)),
        d2q5Maxwellian f g α a 0 (u (i - 1, j)) + d2q5Maxwellian f g α a 1 (u (i + 1, j)),
        d2q5Maxwellian f g α a 2 (u (i, j - 1)) + d2q5Maxwellian f g α a 3 (u (i, j + 1))] := by
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, d2q5MomApply_zero, Matrix.cons_val_zero]
    rw [← Fin.sum_univ_five (f := fun l ↦ d2q5FirstOrderStep f g α a u l i j),
      ← d2q5FirstOrderMacroStep_def, d2q5FirstOrderMacroStep_eq_fv f g α ha hdx hstream]
  · simp only [Fin.mk_one, Fin.isValue, d2q5MomApply_one, d2q5FirstOrderStep_zero,
      d2q5FirstOrderStep_one, Matrix.cons_val_one, Matrix.cons_val_zero]
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5MomApply_two, d2q5FirstOrderStep_two,
      d2q5FirstOrderStep_three, Matrix.cons_val]
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5MomApply_three, d2q5FirstOrderStep_zero,
      d2q5FirstOrderStep_one, Matrix.cons_val]
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5MomApply_four, d2q5FirstOrderStep_two,
      d2q5FirstOrderStep_three, Matrix.cons_val]

/-- **Second-order scheme in moment space** (Section 3.2, lines 470–476): under exact streaming
`dt * a = dx` (`a ≠ 0`, `dx ≠ 0`), applying `d2q5MomApply` to `d2q5SecondOrderStep` yields the
second-order finite-volume macroscopic update and explicit moments
`(v₁^{n+1}, v₂^{n+1}, w₁^{n+1}, w₂^{n+1})`. -/
theorem d2q5MomApply_secondOrderStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α : ℝ) {a dt dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0) (hstream : dt * a = dx)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    d2q5MomApply (fun k ↦ d2q5SecondOrderStep f g α a uDist k i j) =
      ![d2q5MacroOfDist uDist (i, j) - (dt / dx) •
          ((d2q5SecondOrderFluxX f α a uDist i j -
              d2q5SecondOrderFluxX f α a uDist (i - 1) j) +
            (d2q5SecondOrderFluxY g α a uDist i j -
              d2q5SecondOrderFluxY g α a uDist i (j - 1))),
        (2 : ℝ) • (d2q5Maxwellian f g α a 0 (d2q5MacroOfDist uDist (i - 1, j)) -
            d2q5Maxwellian f g α a 1 (d2q5MacroOfDist uDist (i + 1, j))) -
          uDist 0 (i - 1, j) + uDist 1 (i + 1, j),
        (2 : ℝ) • (d2q5Maxwellian f g α a 2 (d2q5MacroOfDist uDist (i, j - 1)) -
            d2q5Maxwellian f g α a 3 (d2q5MacroOfDist uDist (i, j + 1))) -
          uDist 2 (i, j - 1) + uDist 3 (i, j + 1),
        (2 : ℝ) • (d2q5Maxwellian f g α a 0 (d2q5MacroOfDist uDist (i - 1, j)) +
            d2q5Maxwellian f g α a 1 (d2q5MacroOfDist uDist (i + 1, j))) -
          uDist 0 (i - 1, j) - uDist 1 (i + 1, j),
        (2 : ℝ) • (d2q5Maxwellian f g α a 2 (d2q5MacroOfDist uDist (i, j - 1)) +
            d2q5Maxwellian f g α a 3 (d2q5MacroOfDist uDist (i, j + 1))) -
          uDist 2 (i, j - 1) - uDist 3 (i, j + 1)] := by
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, d2q5MomApply_zero, Matrix.cons_val_zero]
    rw [← Fin.sum_univ_five (f := fun l ↦ d2q5SecondOrderStep f g α a uDist l i j),
      ← d2q5SecondOrderMacroStep_def, d2q5SecondOrderMacroStep_eq_fv f g α ha hdx hstream]
  · simp only [Fin.mk_one, Fin.isValue, d2q5MomApply_one, d2q5SecondOrderStep_zero,
      d2q5SecondOrderStep_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    module
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5MomApply_two, d2q5SecondOrderStep_two,
      d2q5SecondOrderStep_three, Matrix.cons_val]
    module
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5MomApply_three, d2q5SecondOrderStep_zero,
      d2q5SecondOrderStep_one, Matrix.cons_val]
    module
  · simp only [Fin.reduceFinMk, Fin.isValue, d2q5MomApply_four, d2q5SecondOrderStep_two,
      d2q5SecondOrderStep_three, Matrix.cons_val]
    module

end MomentBijection

/-! ### 5. Section 2.2 Non-Admissibility Witness -/

section NonAdmissibilityWitness

private def nonAdmissibleCoeff (p : ℤ × ℤ) (k : Fin 5) : ℝ :=
  if p = (-1, 0) then ![9 / 10, 1 / 40, 1 / 40, 1 / 40, 1 / 40] k
  else if p = (1, 0) then ![1 / 40, 9 / 10, 1 / 40, 1 / 40, 1 / 40] k
  else if p = (0, -1) then ![1 / 40, 1 / 40, 9 / 10, 1 / 40, 1 / 40] k
  else if p = (0, 1) then ![1 / 40, 1 / 40, 1 / 40, 9 / 10, 1 / 40] k
  else if p = (0, 0) then ![1 / 40, 1 / 40, 1 / 40, 1 / 40, 9 / 10] k
  else 1 / 5

/-- **Section 2.2 non-admissibility witness**: even for 2D compressible Euler (`γ = 5 / 3`),
`α = 1 / 2`, Bouchut-admissible kinetic speed `a = 12`, strictly admissible populations
`uDist k p ∈ eulerAdmissibleSet 2` everywhere, and constant macroscopic state
`d2q5MacroOfDist uDist p = (1, 0, 1) ∈ eulerAdmissibleSet 2`, the second-order D2Q5 step exits
`eulerAdmissibleSet 2` with density `-5 / 2 < 0`. -/
theorem d2q5SecondOrder_nonAdmissible_witness :
    let γ : ℝ := 5 / 3
    let u0 : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, 0, 1)
    let uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := fun k p ↦
      (if p = (-1, 0) then ![9 / 10, 1 / 40, 1 / 40, 1 / 40, 1 / 40] k
        else if p = (1, 0) then ![1 / 40, 9 / 10, 1 / 40, 1 / 40, 1 / 40] k
        else if p = (0, -1) then ![1 / 40, 1 / 40, 9 / 10, 1 / 40, 1 / 40] k
        else if p = (0, 1) then ![1 / 40, 1 / 40, 1 / 40, 9 / 10, 1 / 40] k
        else if p = (0, 0) then ![1 / 40, 1 / 40, 1 / 40, 1 / 40, 9 / 10] k
        else (1 / 5 : ℝ)) • u0
    (∀ (k : Fin 5) (p : ℤ × ℤ), uDist k p ∈ CompressibleEuler.eulerAdmissibleSet 2) ∧
      (∀ p : ℤ × ℤ, d2q5MacroOfDist uDist p = (1, 0, 1) ∧
        d2q5MacroOfDist uDist p ∈ CompressibleEuler.eulerAdmissibleSet 2) ∧
      (d2q5SecondOrderMacroStep (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) (1 / 2) 12 uDist 0 0).1 = -5 / 2 ∧
      d2q5SecondOrderMacroStep (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) (1 / 2) 12 uDist 0 0 ∉
        CompressibleEuler.eulerAdmissibleSet 2 := by
  dsimp only
  let u0 : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, 0, 1)
  change (∀ (k : Fin 5) (p : ℤ × ℤ),
      nonAdmissibleCoeff p k • u0 ∈ CompressibleEuler.eulerAdmissibleSet 2) ∧
    (∀ p : ℤ × ℤ, d2q5MacroOfDist (fun k q ↦ nonAdmissibleCoeff q k • u0) p = u0 ∧
      d2q5MacroOfDist (fun k q ↦ nonAdmissibleCoeff q k • u0) p ∈
        CompressibleEuler.eulerAdmissibleSet 2) ∧
    (d2q5SecondOrderMacroStep (CompressibleEuler.eulerFlux (5 / 3) 0)
      (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12
      (fun k q ↦ nonAdmissibleCoeff q k • u0) 0 0).1 = -5 / 2 ∧
    d2q5SecondOrderMacroStep (CompressibleEuler.eulerFlux (5 / 3) 0)
      (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12
      (fun k q ↦ nonAdmissibleCoeff q k • u0) 0 0 ∉
      CompressibleEuler.eulerAdmissibleSet 2
  have hmem : ∀ (c : ℝ), 0 < c → c • u0 ∈ CompressibleEuler.eulerAdmissibleSet 2 :=
    fun c hc ↦ by
      rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]
      refine ⟨by simpa [u0] using hc, ?_⟩
      simp [u0, hc]
  have hu_mem : ∀ k p, nonAdmissibleCoeff p k • u0 ∈ CompressibleEuler.eulerAdmissibleSet 2 :=
    fun k p ↦ by
      apply hmem
      dsimp only [nonAdmissibleCoeff]
      split_ifs <;> fin_cases k <;> norm_num
  have hcoeff_sum : ∀ p : ℤ × ℤ, ∑ k : Fin 5, nonAdmissibleCoeff p k = 1 := fun p ↦ by
    rw [Fin.sum_univ_five]
    dsimp only [nonAdmissibleCoeff]
    split_ifs <;> norm_num
  have hsum : ∀ p : ℤ × ℤ,
      d2q5MacroOfDist (fun k q ↦ nonAdmissibleCoeff q k • u0) p = u0 := fun p ↦ by
    rw [d2q5MacroOfDist_def, ← Finset.sum_smul, hcoeff_sum p, one_smul]
  have hmacro_mem : u0 ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    rw [← one_smul ℝ u0]
    exact hmem 1 one_pos
  have hrho : (d2q5SecondOrderMacroStep (CompressibleEuler.eulerFlux (5 / 3) 0)
      (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12
      (fun k q ↦ nonAdmissibleCoeff q k • u0) 0 0).1 = -5 / 2 := by
    rw [d2q5SecondOrderMacroStep_eq_sum, hsum, hsum, hsum, hsum, hsum]
    simp only [d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two,
      d2q5Maxwellian_three, d2q5Maxwellian_four, CompressibleEuler.eulerFlux_fst, Prod.fst_add,
      Prod.fst_sub, Prod.smul_fst, smul_eq_mul, nonAdmissibleCoeff, u0]
    norm_num
  refine ⟨hu_mem, fun p ↦ ⟨hsum p, by rw [hsum p]; exact hmacro_mem⟩, hrho, ?_⟩
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, hrho]
  norm_num

end NonAdmissibilityWitness

end Papers.arxiv_2411_15001.VectorialLBM
