module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_15142.OrderConditions
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 2: Explicit SSP Runge–Kutta Barriers and Ketcheson Downwind Implicit RK

Formalization of Section 2 of `arXiv:2412.15142v1` under standard Lean axioms.

## Main declarations

- Section 2.1 (`\label{sec:SSP}`, `\eqref{rkSO}`, `\eqref{rkSSP}`): `shuOsherCoeff`,
  `shuOsherToButcher`, `shuOsher_to_butcher_isStageSolution`, `shuOsherStages_final_eq_stageOut`,
  `ssp_shuOsher_convex`, `isSSPTableau`, `explicit_ssp_effective_coeff_le_one`,
  `forwardEulerTableau_isSSP_one`, `shuOsherRK3_ssp_preserved`, `explicit_ssp_rk_order_le_four`.
- Section 2.2: `ketchesonDWPrintedStages`,
  `ketchesonDWRepairedStages`, `ketchesonDWRepaired_ssp_preserved`,
  `ketchesonDWPrinted_fails_order_and_ssp`, `ketchesonDWPrinted_linear_amplification`,
  `ketchesonDWRepairedDenom`, `ketchesonDWNum`, `ketchesonDWRepaired_order_two_and_A_stable`.

## Source correspondence

- `SSP_MDRKreview.tex` (`arXiv:2412.15142v1`):
  - Section 2.1: Shu–Osher to Butcher conversion, convex strong stability,
    sharp effective SSP coefficient bound $\mathcal{C}_{\mathrm{eff}} = r / s \le 1$, and explicit
    SSP Runge–Kutta fourth-order barrier ($p \le 4$, `¬ T.IsOrder 5`).
  - Section 2.2: Ketcheson's 2-stage 2nd-order downwind implicit Runge–Kutta
    method, downwind strong stability for $r > 2 + \sqrt{2}$, and A-stability threshold $r \ge 4$.

## Formalization Notes

In Section 2.2, the first stage of Ketcheson's 2-stage 2nd-order downwind
method prints $+ \frac{1}{r} \Delta t \tilde{F}(y^{(2)})$ instead of $- \frac{1}{r} \Delta t
\tilde{F}(y^{(2)})$. Both versions are formalized (`ketchesonDWPrintedStages` and
`ketchesonDWRepairedStages`), proving that the printed formula fails order-1 consistency and
downwind strong stability at $r = 4$ while the repaired formula is second-order, SSP for all
$r > 2 + \sqrt{2}$, and A-stable iff $r \ge 4$ among $r > 2 + \sqrt{2}$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142

/-! ### Part 1: Explicit SSP Runge–Kutta Methods, Effective Coefficient, and Order Barrier -/

section ExplicitSSPRK

/-- Recursive Butcher-form entry `a_{ij}` (with `b_j = shuOsherCoeff α β s j`) reconstructed from
an explicit Shu–Osher array `(α, β)`. -/
def shuOsherCoeff (α β : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if _h : j < i then
    β i j + ∑ k ∈ (Finset.Ico (j + 1) i).attach, α i k.1 * shuOsherCoeff α β k.1 j
  else 0
termination_by i
decreasing_by exact (Finset.mem_Ico.mp k.2).2

/-- Equation lemma for `shuOsherCoeff` when `j < i`. -/
theorem shuOsherCoeff_of_lt (α β : ℕ → ℕ → ℝ) {i j : ℕ} (hji : j < i) :
    shuOsherCoeff α β i j =
      β i j + ∑ k ∈ Finset.Ico (j + 1) i, α i k * shuOsherCoeff α β k j := by
  conv_lhs => rw [shuOsherCoeff]
  simp only [hji, ↓reduceDIte]
  exact congrArg _ (Finset.sum_attach (Finset.Ico (j + 1) i)
    (fun k ↦ α i k * shuOsherCoeff α β k j))

/-- Equation lemma for `shuOsherCoeff` when `i ≤ j`. -/
@[simp, grind =] theorem shuOsherCoeff_of_le (α β : ℕ → ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    shuOsherCoeff α β i j = 0 := by
  conv_lhs => rw [shuOsherCoeff]
  simp only [not_lt.mpr hij, ↓reduceDIte]

/-- Reconstructs an explicit `s`-stage `ButcherTableau` from a Shu–Osher array `(α, β)`. -/
def shuOsherToButcher (s : ℕ) (α β : ℕ → ℕ → ℝ) : ButcherTableau s where
  matrix := Matrix.of fun i j ↦ shuOsherCoeff α β i.1 j.1
  weights := fun j ↦ shuOsherCoeff α β s j.1
  nodes := fun i ↦ ∑ j : Fin s, shuOsherCoeff α β i.1 j.1

lemma shuOsherToButcher_def (s : ℕ) (α β : ℕ → ℕ → ℝ) :
    shuOsherToButcher s α β =
      ⟨Matrix.of fun i j ↦ shuOsherCoeff α β i.1 j.1,
        fun j ↦ shuOsherCoeff α β s j.1,
        fun i ↦ ∑ j : Fin s, shuOsherCoeff α β i.1 j.1⟩ := by rfl

@[simp, grind =] lemma shuOsherToButcher_matrix (s : ℕ) (α β : ℕ → ℕ → ℝ) (i j : Fin s) :
    (shuOsherToButcher s α β).matrix i j = shuOsherCoeff α β i.1 j.1 := by rfl

@[simp, grind =] lemma shuOsherToButcher_weights (s : ℕ) (α β : ℕ → ℕ → ℝ) (j : Fin s) :
    (shuOsherToButcher s α β).weights j = shuOsherCoeff α β s j.1 := by rfl

@[simp, grind =] lemma shuOsherToButcher_nodes (s : ℕ) (α β : ℕ → ℕ → ℝ) (i : Fin s) :
    (shuOsherToButcher s α β).nodes i = ∑ j : Fin s, shuOsherCoeff α β i.1 j.1 := by rfl

/-- The reconstructed tableau `shuOsherToButcher` is explicit. -/
theorem shuOsherToButcher_isExplicit (s : ℕ) (α β : ℕ → ℕ → ℝ) :
    (shuOsherToButcher s α β).IsExplicit :=
  fun _ _ hij ↦ shuOsherCoeff_of_le α β (Fin.le_def.mp hij)

/-- The reconstructed tableau `shuOsherToButcher` is node-consistent. -/
theorem shuOsherToButcher_isNodeConsistent (s : ℕ) (α β : ℕ → ℕ → ℝ) :
    (shuOsherToButcher s α β).IsNodeConsistent := by
  intro _; rfl

private lemma shuOsherStages_eq_butcher_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    {α β : ℕ → ℕ → ℝ} {L : V → V} {Δt : ℝ} {u₀ : V} {s : ℕ}
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1) :
    ∀ i ≤ s, shuOsherStages α β L Δt u₀ i =
      u₀ + ∑ j ∈ Finset.range i, (Δt * shuOsherCoeff α β i j) •
        L (shuOsherStages α β L Δt u₀ j) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; cases n with
    | zero => simp
    | succ m =>
      have hαm := hα_sum (m + 1) (Nat.succ_pos m) hn
      rw [shuOsherStages_succ, Finset.sum_add_distrib]
      have h1 : (∑ k : Fin (m + 1), α (m + 1) k.1 • shuOsherStages α β L Δt u₀ k.1) =
          u₀ + ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range k,
            (α (m + 1) k * (Δt * shuOsherCoeff α β k j)) • L (shuOsherStages α β L Δt u₀ j) := by
        calc (∑ k : Fin (m + 1), α (m + 1) k.1 • shuOsherStages α β L Δt u₀ k.1)
            = ∑ k : Fin (m + 1), (α (m + 1) k.1 • u₀ +
                ∑ j ∈ Finset.range k.1, (α (m + 1) k.1 * (Δt * shuOsherCoeff α β k.1 j)) •
                  L (shuOsherStages α β L Δt u₀ j)) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [ih k.1 k.2 ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hn)),
                smul_add, Finset.smul_sum]
              exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _)
          _ = _ := by
              rw [Finset.sum_add_distrib, ← Finset.sum_smul, hαm, one_smul]
              exact congrArg _ (Fin.sum_univ_eq_sum_range (fun k ↦ ∑ j ∈ Finset.range k,
                (α (m + 1) k * (Δt * shuOsherCoeff α β k j)) •
                  L (shuOsherStages α β L Δt u₀ j)) (m + 1))
      have hswap : (∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range k,
          (α (m + 1) k * (Δt * shuOsherCoeff α β k j)) • L (shuOsherStages α β L Δt u₀ j)) =
          ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.Ico (j + 1) (m + 1),
            (α (m + 1) k * (Δt * shuOsherCoeff α β k j)) • L (shuOsherStages α β L Δt u₀ j) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
          (fun ⟨_, _⟩ hp ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢; omega)
          (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
          (fun ⟨j, k⟩ hp ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
            exact ⟨⟨k, j⟩, ⟨hp.2.2, hp.2.1⟩, rfl⟩) (fun _ _ ↦ rfl)
      rw [h1, hswap, Fin.sum_univ_eq_sum_range (fun k ↦
        (Δt * β (m + 1) k) • L (shuOsherStages α β L Δt u₀ k)) (m + 1),
        add_assoc, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
      rw [shuOsherCoeff_of_lt α β (Finset.mem_range.mp hj), ← Finset.sum_smul, ← add_smul,
        add_comm, mul_add, Finset.mul_sum]
      exact congrArg (· • _) (congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring))

/-- When the Shu–Osher convex weights satisfy `∑_{k=0}^{i-1} α_{ik} = 1` for `1 ≤ i ≤ s`, the
stages `i < s` of `shuOsherStages` form a `ButcherTableau.IsStageSolution` of
`shuOsherToButcher s α β`. -/
theorem shuOsher_to_butcher_isStageSolution {V : Type*} [AddCommGroup V] [Module ℝ V]
    {α β : ℕ → ℕ → ℝ} (L : V → V) (Δt : ℝ) (u₀ : V) {s : ℕ}
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1) :
    (shuOsherToButcher s α β).IsStageSolution L Δt u₀
      (fun i : Fin s ↦ shuOsherStages α β L Δt u₀ i.1) := by
  rw [ButcherTableau.isStageSolution_iff_forall]
  intro i; rw [shuOsherStages_eq_butcher_sum hα_sum i.1 i.2.le, Finset.smul_sum]; congr 1
  have hfin : (∑ j : Fin s, Δt • (shuOsherToButcher s α β).matrix i j •
      L (shuOsherStages α β L Δt u₀ j.1)) =
      ∑ j ∈ Finset.range s, (Δt * shuOsherCoeff α β i.1 j) • L (shuOsherStages α β L Δt u₀ j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (Δt * shuOsherCoeff α β i.1 j) •
      L (shuOsherStages α β L Δt u₀ j)) s]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, shuOsherToButcher_matrix]
  rw [hfin]; symm
  exact Finset.sum_subset (Finset.range_mono i.2.le) fun j _ hj2 ↦ by
    simp [shuOsherCoeff_of_le α β (Nat.le_of_not_lt (Finset.mem_range.not.mp hj2))]

/-- The final Shu–Osher stage `u^{(s)}` equals the Butcher readout `stageOut` of
`shuOsherToButcher s α β`. -/
theorem shuOsherStages_final_eq_stageOut {V : Type*} [AddCommGroup V] [Module ℝ V]
    {α β : ℕ → ℕ → ℝ} (L : V → V) (Δt : ℝ) (u₀ : V) {s : ℕ}
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1) :
    shuOsherStages α β L Δt u₀ s =
      (shuOsherToButcher s α β).stageOut L Δt u₀
        (fun i : Fin s ↦ shuOsherStages α β L Δt u₀ i.1) := by
  rw [shuOsherStages_eq_butcher_sum hα_sum s le_rfl, ButcherTableau.stageOut_apply, Finset.smul_sum]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦
    (Δt * shuOsherCoeff α β s j) • L (shuOsherStages α β L Δt u₀ j)) s]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, shuOsherToButcher_weights]

/-- Explicit Shu–Osher strong stability: if `α_{ik}, β_{ik} ≥ 0`, `∑_{k=0}^{i-1} α_{ik} = 1`,
`r > 0` satisfies `r * β_{ik} ≤ α_{ik}`, and `SatisfiesForwardEuler J F dtFE` holds for convex `J`,
then `J (u^{(i)}) ≤ J u₀` for all `0 ≤ i ≤ s` whenever `0 ≤ Δt ≤ r * dtFE`. -/
theorem ssp_shuOsher_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {F : V → V} {α β : ℕ → ℕ → ℝ} {dtFE r Δt : ℝ} {s : ℕ} (u₀ : V)
    (hJ : ConvexOn ℝ Set.univ J) (hFE : SatisfiesForwardEuler J F dtFE) (hdtFE : 0 ≤ dtFE)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k)
    (hr_beta : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, r * β i k ≤ α i k)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ r * dtFE) :
    ∀ i ≤ s, J (shuOsherStages α β F Δt u₀ i) ≤ J u₀ := by
  refine gottlieb_shu_osher_ssp u₀ hJ
    (fun τ hτ u ↦ (satisfiesForwardEuler_iff_forwardEulerStep.mp hFE) τ hτ u)
    hα_nonneg hα_sum hβ_nonneg hΔt_nonneg (fun i hi1 his k ↦ ?_)
  calc Δt * β i k ≤ (r * dtFE) * β i k := mul_le_mul_of_nonneg_right hΔt_le (hβ_nonneg i hi1 his k)
    _ = dtFE * (r * β i k) := by ring
    _ ≤ dtFE * α i k := mul_le_mul_of_nonneg_left (hr_beta i hi1 his k) hdtFE

end ExplicitSSPRK

section ButcherSSPAndBarriers

/-- Matrix SSP characterization (`0 < r`, `(I + r S)⁻¹ e ≥ 0`, `r (I + r S)⁻¹ S ≥ 0`) for a
classical `ButcherTableau s` with positive SSP coefficient `r > 0`. -/
def isSSPTableau {s : ℕ} (T : ButcherTableau s) (r : ℝ) : Prop :=
  let S := (MDRKMethod.ofButcherTableau T).augS
  0 < r ∧ IsUnit (1 + r • S) ∧
    (∀ i : Fin (s + 1), 0 ≤ ((1 + r • S)⁻¹ *ᵥ (1 : Fin (s + 1) → ℝ)) i) ∧
    (∀ i j : Fin (s + 1), 0 ≤ (r • ((1 + r • S)⁻¹ * S)) i j)

lemma isSSPTableau_def {s : ℕ} (T : ButcherTableau s) (r : ℝ) :
    isSSPTableau T r =
      (0 < r ∧ IsUnit (1 + r • (MDRKMethod.ofButcherTableau T).augS) ∧
        (∀ i : Fin (s + 1),
          0 ≤ ((1 + r • (MDRKMethod.ofButcherTableau T).augS)⁻¹ *ᵥ (1 : Fin (s + 1) → ℝ)) i) ∧
        (∀ i j : Fin (s + 1),
          0 ≤ (r • ((1 + r • (MDRKMethod.ofButcherTableau T).augS)⁻¹ *
            (MDRKMethod.ofButcherTableau T).augS)) i j)) := by rfl

@[simp, grind =] lemma isSSPTableau_iff {s : ℕ} {T : ButcherTableau s} {r : ℝ} :
    isSSPTableau T r ↔
      0 < r ∧ IsUnit (1 + r • (MDRKMethod.ofButcherTableau T).augS) ∧
        (∀ i : Fin (s + 1),
          0 ≤ ((1 + r • (MDRKMethod.ofButcherTableau T).augS)⁻¹ *ᵥ (1 : Fin (s + 1) → ℝ)) i) ∧
        (∀ i j : Fin (s + 1),
          0 ≤ (r • ((1 + r • (MDRKMethod.ofButcherTableau T).augS)⁻¹ *
            (MDRKMethod.ofButcherTableau T).augS)) i j) := Iff.rfl

private lemma augS_isUnit_of_explicit {s : ℕ} {T : ButcherTableau s} (hExp : T.IsExplicit)
    (r : ℝ) :
    IsUnit (1 + r • (MDRKMethod.ofButcherTableau T).augS) := by
  simpa using (MDRKMethod.ofButcherTableau T).isUnit_one_add_augS_add_augSdot
    (MDRKMethod.isExplicit_ofButcherTableau_iff.mpr hExp) r 0

private lemma augS_mul_inv_identities {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (r : ℝ)
    (hunit : IsUnit (1 + r • S)) :
    let K := (1 + r • S)⁻¹; let P := r • (K * S)
    K * (1 + r • S) = 1 ∧ (1 + r • S) * K = 1 ∧ 1 - P = K ∧ (1 - P) * (r • S) = P := by
  intro K P
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have h1 : K * (1 + r • S) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hsub : 1 - P = K := by
    calc 1 - P = K * (1 + r • S) - r • (K * S) := by rw [h1]
      _ = K := by rw [mul_add, mul_one, Matrix.mul_smul, add_sub_cancel_right]
  exact ⟨h1, Matrix.mul_nonsing_inv _ hdet, hsub, by rw [hsub, Matrix.mul_smul]⟩

private lemma P_strictLower_of_explicit {s : ℕ} {T : ButcherTableau s} (hExp : T.IsExplicit)
    (r : ℝ) :
    let S := (MDRKMethod.ofButcherTableau T).augS
    let P := r • ((1 + r • S)⁻¹ * S)
    P.IsStrictlyLower := by
  intro S P i j hij
  have hS : S.IsStrictlyLower := fun a b hab ↦
    ((MDRKMethod.ofButcherTableau T).augS_eq_zero_of_le
      (MDRKMethod.isExplicit_ofButcherTableau_iff.mpr hExp) hab).1
  have hKlt : ∀ a b : Fin (s + 1), a < b → (1 + r • S)⁻¹ a b = 0 := fun a b hab ↦
    isLower_inv_one_add_of_isStrictlyLower (hS.smul r) hab
  change r * ((1 + r • S)⁻¹ * S) i j = 0
  suffices ((1 + r • S)⁻¹ * S) i j = 0 by rw [this, mul_zero]
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases him : i < m
  · rw [hKlt i m him, zero_mul]
  · rw [hS m j ((not_lt.mp him).trans hij), mul_zero]

/-- **Effective SSP Coefficient Bound (`\mathcal{C}_{\mathrm{eff}} = r / s ≤ 1`)**: for every
consistent explicit `s`-stage Runge–Kutta method (`s ≥ 1`, `IsOrderOne`) satisfying
`isSSPTableau T r`, the SSP coefficient obeys `r ≤ s`, i.e. `r / s ≤ 1`. -/
theorem explicit_ssp_effective_coeff_le_one {s : ℕ} (hs : 0 < s) {T : ButcherTableau s}
    (hExp : T.IsExplicit) (hOrd1 : T.IsOrderOne) {r : ℝ} (hSSP : isSSPTableau T r) :
    r / (s : ℝ) ≤ 1 := by
  let S := (MDRKMethod.ofButcherTableau T).augS
  let P := r • ((1 + r • S)⁻¹ * S)
  obtain ⟨_, hunit, hKe, hP⟩ := hSSP
  obtain ⟨_, _, hKP, hPS⟩ := augS_mul_inv_identities r hunit
  have hP_strict := P_strictLower_of_explicit hExp r
  have hrowsum : ∀ i : Fin (s + 1), (∑ j : Fin (s + 1), P i j) ≤ 1 := fun i ↦ by
    have hi := hKe i; rw [← hKP, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hi
    change (1 : ℝ) - ∑ j : Fin (s + 1), P i j * 1 ≥ 0 at hi
    linarith [Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ mul_one (P i j)]
  have hSe_eq : ∀ i : Fin (s + 1), r * (S *ᵥ (1 : Fin (s + 1) → ℝ)) i =
      ∑ j : Fin (s + 1), P i j * (1 + r * (S *ᵥ (1 : Fin (s + 1) → ℝ)) j) := fun i ↦ by
    have hmul := congrFun (congrArg (· *ᵥ (1 : Fin (s + 1) → ℝ)) hPS) i
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hmul
    have hrS1 : ((r • S) *ᵥ (1 : Fin (s + 1) → ℝ)) i = r * (S *ᵥ (1 : Fin (s + 1) → ℝ)) i := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have hPrS : (P *ᵥ ((r • S) *ᵥ (1 : Fin (s + 1) → ℝ))) i =
        ∑ j : Fin (s + 1), P i j * (r * (S *ᵥ (1 : Fin (s + 1) → ℝ)) j) := by
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
    have hPe : (P *ᵥ (1 : Fin (s + 1) → ℝ)) i = ∑ j : Fin (s + 1), P i j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hrS1, hPrS] at hmul
    have hadd : r * (S *ᵥ (1 : Fin (s + 1) → ℝ)) i = (P *ᵥ (1 : Fin (s + 1) → ℝ)) i +
        ∑ j : Fin (s + 1), P i j * (r * (S *ᵥ (1 : Fin (s + 1) → ℝ)) j) := by linarith
    rw [hadd, hPe, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hbound : ∀ k : ℕ, (hk : k < s + 1) →
      r * (S *ᵥ (1 : Fin (s + 1) → ℝ)) ⟨k, hk⟩ ≤ (k : ℝ) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rw [hSe_eq ⟨k, hk⟩]
      calc ∑ j : Fin (s + 1), P ⟨k, hk⟩ j * (1 + r * (S *ᵥ (1 : Fin (s + 1) → ℝ)) j)
          ≤ ∑ j : Fin (s + 1), P ⟨k, hk⟩ j * (k : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            by_cases hjk : j.1 < k
            · have : (j.1 : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
              exact mul_le_mul_of_nonneg_left (by linarith [ih j.1 hjk j.2]) (hP ⟨k, hk⟩ j)
            · have hp0 : P ⟨k, hk⟩ j = 0 := hP_strict ⟨k, hk⟩ j (Fin.le_def.mpr (not_lt.mp hjk))
              rw [hp0, zero_mul, zero_mul]
        _ ≤ 1 * (k : ℝ) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hrowsum ⟨k, hk⟩) (Nat.cast_nonneg k)
        _ = (k : ℝ) := one_mul _
  have hlast : (S *ᵥ (1 : Fin (s + 1) → ℝ)) (Fin.last s) = 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simpa [S, MDRKMethod.ofButcherTableau_b] using hOrd1
  have hbs := hbound s (Nat.lt_succ_self s)
  change r * (S *ᵥ (1 : Fin (s + 1) → ℝ)) (Fin.last s) ≤ (s : ℝ) at hbs
  rw [hlast, mul_one] at hbs; exact (div_le_one (by exact_mod_cast hs)).mpr hbs

/-- Forward Euler achieves the sharp effective SSP coefficient `1` (`r = 1, s = 1`). -/
theorem forwardEulerTableau_isSSP_one :
    isSSPTableau forwardEulerTableau 1 ∧ (1 : ℝ) / 1 = 1 := by
  let M := MDRKMethod.ofButcherTableau forwardEulerTableau; let S := M.augS
  have hS : S.IsStrictlyLower := fun i j hij ↦
    (M.augS_eq_zero_of_le (MDRKMethod.isExplicit_ofButcherTableau_iff.mpr
      forwardEulerTableau_isExplicit) hij).1
  have hinv := inv_one_add_eq_sum_pow_of_isStrictlyLower (hS.smul (1 : ℝ))
  have hK_eq : (1 + (1 : ℝ) • S)⁻¹ = 1 - S := by
    rw [hinv, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, one_smul,
      sub_eq_add_neg]
  have hS0 : ∀ j : Fin 2, S 0 j = 0 := fun j ↦ hS 0 j (Fin.zero_le j)
  have hS10 : S 1 0 = 1 := by
    change M.augS (Fin.last 1) (Fin.castSucc 0) = 1
    rw [MDRKMethod.augS_last_castSucc, MDRKMethod.ofButcherTableau_b,
      forwardEulerTableau_weights_apply]
  refine ⟨⟨zero_lt_one, augS_isUnit_of_explicit forwardEulerTableau_isExplicit 1,
    fun i ↦ ?_, fun i j ↦ ?_⟩, div_one 1⟩
  · change 0 ≤ ((1 + (1 : ℝ) • S)⁻¹ *ᵥ (1 : Fin 2 → ℝ)) i
    rw [hK_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hS0, hS10, hS 1 1 le_rfl]
  · change 0 ≤ ((1 : ℝ) • ((1 + (1 : ℝ) • S)⁻¹ * S)) i j
    rw [hK_eq, one_smul, sub_mul, one_mul, Matrix.sub_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hS0, hS10, hS 1 1 le_rfl]

/-- **Explicit SSP Runge–Kutta Order Barrier (`p ≤ 4`)**: no explicit `ButcherTableau s` with
positive SSP coefficient (`isSSPTableau T r`, `0 < r`) can achieve fifth-order B-series accuracy
(`T.IsOrder 5`). -/
theorem explicit_ssp_rk_order_le_four {s : ℕ} {T : ButcherTableau s} (hExp : T.IsExplicit)
    {r : ℝ} (hr : 0 < r) (hSSP : isSSPTableau T r) :
    ¬ T.IsOrder 5 := by
  intro hT5
  have hOrd5 : (MDRKMethod.ofButcherTableau T).HasBSeriesOrder 5 :=
    (MDRKMethod.hasBSeriesOrder_ofButcherTableau_iff T 5).mpr hT5
  let M := MDRKMethod.ofButcherTableau T; let S := M.augS
  obtain ⟨_, hunit, _, hP⟩ := hSSP
  let P := r • ((1 + r • S)⁻¹ * S)
  have hP_strict : P.IsStrictlyLower := P_strictLower_of_explicit hExp r
  obtain ⟨_, _, _, hPS⟩ := augS_mul_inv_identities r hunit
  have hP_pow_nonneg : ∀ (k : ℕ) (i j : Fin (s + 1)), 0 ≤ (P ^ k) i j := by
    intro k; induction k with
    | zero => intro i j; by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      intro i j; rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hP i m) (ih m j)
  have hrS_eq_geom : r • S = ∑ k ∈ Finset.Ico 1 (s + 2), P ^ k := by
    have h1P_inv : (1 - P)⁻¹ = ∑ k ∈ Finset.range (s + 1), P ^ k :=
      Matrix.inv_one_sub_eq_sum_pow_of_isStrictlyLower hP_strict
    have hcancel := one_sub_inv_mul_cancel hP_strict
    calc r • S = ((1 - P)⁻¹ * (1 - P)) * (r • S) := by rw [hcancel.1, one_mul]
      _ = (1 - P)⁻¹ * ((1 - P) * (r • S)) := Matrix.mul_assoc _ _ _
      _ = (∑ k ∈ Finset.range (s + 1), P ^ k) * P := by rw [hPS, h1P_inv]
      _ = ∑ k ∈ Finset.range (s + 1), P ^ (k + 1) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ (pow_succ P k).symm
      _ = ∑ k ∈ Finset.Ico 1 (s + 2), P ^ k := by
        rw [Finset.sum_Ico_eq_sum_range, show s + 2 - 1 = s + 1 by omega]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
  have hS_nonneg : ∀ i j : Fin (s + 1), 0 ≤ S i j := fun i j ↦
    nonneg_of_mul_nonneg_right (by
      have hrS : 0 ≤ (r • S) i j := by
        rw [hrS_eq_geom, Matrix.sum_apply]; exact Finset.sum_nonneg fun k _ ↦ hP_pow_nonneg k i j
      simpa using hrS) hr
  have hA_nonneg : ∀ i j : Fin s, 0 ≤ T.matrix i j := fun i j ↦ by
    simpa [S, M] using hS_nonneg (Fin.castSucc i) (Fin.castSucc j)
  have hb_nonneg : ∀ j : Fin s, 0 ≤ T.weights j := fun j ↦ by
    simpa [S, M] using hS_nonneg (Fin.last s) (Fin.castSucc j)
  have hbA_zero_of_b_zero : ∀ {j : Fin s}, T.weights j = 0 →
      ∀ i : Fin s, T.weights i * T.matrix i j = 0 := by
    intro j hbj i
    have hP0 : ∀ k ∈ Finset.Ico 1 (s + 2), (P ^ k) (Fin.last s) (Fin.castSucc j) = 0 := by
      have hsum0 : (∑ k ∈ Finset.Ico 1 (s + 2), (P ^ k) (Fin.last s) (Fin.castSucc j)) = 0 := by
        have h0 : (r • S) (Fin.last s) (Fin.castSucc j) = 0 := by simp [S, M, hbj]
        rwa [hrS_eq_geom, Matrix.sum_apply] at h0
      exact fun k hk ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ hP_pow_nonneg m _ _)).mp hsum0 k hk
    have hS2_entry : (S ^ 2) (Fin.last s) (Fin.castSucc j) =
        ∑ m : Fin s, T.weights m * T.matrix m j := by
      rw [pow_two, Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [S, M]
    have hS2_zero : (S ^ 2) (Fin.last s) (Fin.castSucc j) = 0 := by
      have hr2 : (r * r) * (S ^ 2) (Fin.last s) (Fin.castSucc j) =
          ((r • S) * (r • S)) (Fin.last s) (Fin.castSucc j) := by
        rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply,
          smul_eq_mul, smul_eq_mul, mul_assoc]
      have hprod0 : ((r • S) * (r • S)) (Fin.last s) (Fin.castSucc j) = 0 := by
        rw [hrS_eq_geom, Finset.sum_mul]; simp only [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun k1 hk1 ↦ ?_
        rw [Finset.mul_sum, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun k2 _ ↦ ?_; rw [← pow_add]
        by_cases hlt : k1 + k2 < s + 2
        · exact hP0 (k1 + k2)
            (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hk1).1; omega, hlt⟩)
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show s + 1 ≤ k1 + k2 by omega)
          rw [hm, pow_add, Matrix.pow_eq_zero_of_isStrictlyLower hP_strict, Matrix.mul_zero,
            Matrix.zero_apply]
      rw [hprod0] at hr2; exact (mul_eq_zero.mp hr2).resolve_left (mul_pos hr hr).ne'
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ mul_nonneg (hb_nonneg m) (hA_nonneg m j))).mp
      (hS2_entry.symm.trans hS2_zero) i (Finset.mem_univ i)
  have h5 := hOrd5.isOrderFive
  have hcdot0 : M.cdot = 0 := funext fun i ↦ MDRKMethod.ofButcherTableau_cdot T i
  have h2 := (MDRKMethod.isOrderTwo_iff.mp h5.isOrderFour.isOrderThree.isOrderTwo).2
  have h5' := MDRKMethod.isOrderFive_iff.mp h5
  have hbc : T.weights ⬝ᵥ M.c = 1 / 2 := by simpa [M] using h2
  have hbc4 : T.weights ⬝ᵥ (M.c ^ 4) = 1 / 5 := by simpa [M] using h5'.2.1
  have hbc2Ac : T.weights ⬝ᵥ (M.c ^ 2 * (T.matrix *ᵥ M.c)) = 1 / 10 := by
    simpa [M, hcdot0] using h5'.2.2.1
  have hbAc2 : T.weights ⬝ᵥ ((T.matrix *ᵥ M.c) ^ 2) = 1 / 20 := by
    simpa [M, hcdot0] using h5'.2.2.2.2.2.1
  have hsq_zero : ∑ i : Fin s, T.weights i * ((T.matrix *ᵥ M.c) i - M.c i ^ 2 / 2) ^ 2 = 0 := by
    calc ∑ i : Fin s, T.weights i * ((T.matrix *ᵥ M.c) i - M.c i ^ 2 / 2) ^ 2
        = T.weights ⬝ᵥ ((T.matrix *ᵥ M.c) ^ 2) - T.weights ⬝ᵥ (M.c ^ 2 * (T.matrix *ᵥ M.c)) +
            (1 / 4 : ℝ) * (T.weights ⬝ᵥ (M.c ^ 4)) := by
          simp only [dotProduct, Pi.pow_apply, Pi.mul_apply, Finset.mul_sum,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [hbAc2, hbc2Ac, hbc4]; norm_num
  have hAc_eq : ∀ i : Fin s, 0 < T.weights i → (T.matrix *ᵥ M.c) i = M.c i ^ 2 / 2 := fun i hi ↦ by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun m _ ↦ mul_nonneg (hb_nonneg m) (sq_nonneg _))).mp hsq_zero i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hi.ne')]
  have hex : ∃ i : Fin s, 0 < T.weights i ∧ M.c i ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hzero : T.weights ⬝ᵥ M.c = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rcases (hb_nonneg i).eq_or_lt with hbi | hbi
      · simp [← hbi]
      · exact mul_eq_zero_of_right (T.weights i) (hnone i hbi)
    linarith [hbc]
  let P_pred : ℕ → Prop := fun k ↦ ∃ hk : k < s, 0 < T.weights ⟨k, hk⟩ ∧ M.c ⟨k, hk⟩ ≠ 0
  have hex_nat : ∃ k : ℕ, P_pred k := by rcases hex with ⟨i, hi1, hi2⟩; exact ⟨i.1, i.2, hi1, hi2⟩
  classical
  obtain ⟨hk0_lt, hb_k0, hc_k0⟩ := Nat.find_spec hex_nat
  let i0 : Fin s := ⟨Nat.find hex_nat, hk0_lt⟩
  have hAc_i0 : (T.matrix *ᵥ M.c) i0 = 0 := by
    rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j < i0
    · by_cases hbj : T.weights j = 0
      · simp [(mul_eq_zero.mp (hbA_zero_of_b_zero hbj i0)).resolve_left hb_k0.ne']
      · have hcj : M.c j = 0 := by
          by_contra hc_ne
          exact Nat.find_min hex_nat hji ⟨j.2, lt_of_le_of_ne (hb_nonneg j) (Ne.symm hbj), hc_ne⟩
        exact mul_eq_zero_of_right (T.matrix i0 j) hcj
    · rw [hExp i0 j (not_lt.mp hji), zero_mul]
  exact hc_k0 (sq_eq_zero_iff.mp (by linarith [(hAc_eq i0 hb_k0).symm.trans hAc_i0]))

/-- The 3-stage 3rd-order Shu–Osher scheme preserves any convex functional `J` stabilized by
forward Euler on `[0, dtFE]` for `0 ≤ Δt ≤ dtFE`, and agrees with `shuOsherRK3Tableau`. -/
theorem shuOsherRK3_ssp_preserved {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J : V → ℝ} {F : V → V} {dtFE Δt : ℝ} (u₀ : V) (hJ : ConvexOn ℝ Set.univ J)
    (hFE : SatisfiesForwardEuler J F dtFE) (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ dtFE) :
    (∀ i ≤ 3, J (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F Δt u₀ i) ≤ J u₀) ∧
      shuOsherRK3Tableau.IsStageSolution F Δt u₀
        (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F Δt u₀ i) ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F Δt u₀ 3 =
        shuOsherRK3Tableau.stageOut F Δt u₀
          (fun i : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta F Δt u₀ i) :=
  ⟨(shuOsherRK3_strong_stability u₀ hJ
    (fun τ hτ u ↦ (satisfiesForwardEuler_iff_forwardEulerStep.mp hFE) τ hτ u)
    hΔt_nonneg hΔt_le).1,
   shuOsherRK3Tableau_isStageSolution F Δt u₀,
   shuOsherStages_three_eq_stageOut F Δt u₀⟩

end ButcherSSPAndBarriers

/-! ### Part 2: Section 2.2 Ketcheson Downwind Implicit Runge–Kutta and Erratum -/

section DownwindIRK

section StageRelations
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Printed stage-and-step equations for Ketcheson's 2-stage 2nd-order downwind implicit
Runge–Kutta method, placing `+ (1 / r) • dt • Ftilde y2` in the third term of `y1`. -/
def ketchesonDWPrintedStages (r : ℝ) (F Ftilde : V → V) (dt : ℝ) (u0 y1 y2 u1 : V) : Prop :=
  y1 = (2 / (r * (r - 2))) • u0 + (2 / r) • (y1 + (dt / r) • F y1) +
      ((r ^ 2 - 4 * r + 2) / (r * (r - 2))) • (y2 + (dt / r) • Ftilde y2) ∧
    y2 = y1 + (dt / r) • F y1 ∧
    u1 = y2 + (dt / r) • F y2

lemma ketchesonDWPrintedStages_def (r : ℝ) (F Ftilde : V → V) (dt : ℝ) (u0 y1 y2 u1 : V) :
    ketchesonDWPrintedStages r F Ftilde dt u0 y1 y2 u1 =
      (y1 = (2 / (r * (r - 2))) • u0 + (2 / r) • (y1 + (dt / r) • F y1) +
          ((r ^ 2 - 4 * r + 2) / (r * (r - 2))) • (y2 + (dt / r) • Ftilde y2) ∧
        y2 = y1 + (dt / r) • F y1 ∧ u1 = y2 + (dt / r) • F y2) := by rfl

@[simp, grind =] lemma ketchesonDWPrintedStages_iff {r : ℝ} {F Ftilde : V → V} {dt : ℝ}
    {u0 y1 y2 u1 : V} :
    ketchesonDWPrintedStages r F Ftilde dt u0 y1 y2 u1 ↔
      y1 = (2 / (r * (r - 2))) • u0 + (2 / r) • (y1 + (dt / r) • F y1) +
          ((r ^ 2 - 4 * r + 2) / (r * (r - 2))) • (y2 + (dt / r) • Ftilde y2) ∧
        y2 = y1 + (dt / r) • F y1 ∧ u1 = y2 + (dt / r) • F y2 := Iff.rfl

/-- Repaired stage-and-step equations for Ketcheson's 2-stage 2nd-order downwind implicit
Runge–Kutta method, replacing `+ (1 / r) • dt • Ftilde y2` with the downwind step
`- (1 / r) • dt • Ftilde y2`. -/
def ketchesonDWRepairedStages (r : ℝ) (F Ftilde : V → V) (dt : ℝ) (u0 y1 y2 u1 : V) : Prop :=
  y1 = (2 / (r * (r - 2))) • u0 + (2 / r) • (y1 + (dt / r) • F y1) +
      ((r ^ 2 - 4 * r + 2) / (r * (r - 2))) • (y2 - (dt / r) • Ftilde y2) ∧
    y2 = y1 + (dt / r) • F y1 ∧
    u1 = y2 + (dt / r) • F y2

lemma ketchesonDWRepairedStages_def (r : ℝ) (F Ftilde : V → V) (dt : ℝ) (u0 y1 y2 u1 : V) :
    ketchesonDWRepairedStages r F Ftilde dt u0 y1 y2 u1 =
      (y1 = (2 / (r * (r - 2))) • u0 + (2 / r) • (y1 + (dt / r) • F y1) +
          ((r ^ 2 - 4 * r + 2) / (r * (r - 2))) • (y2 - (dt / r) • Ftilde y2) ∧
        y2 = y1 + (dt / r) • F y1 ∧ u1 = y2 + (dt / r) • F y2) := by rfl

@[simp, grind =] lemma ketchesonDWRepairedStages_iff {r : ℝ} {F Ftilde : V → V} {dt : ℝ}
    {u0 y1 y2 u1 : V} :
    ketchesonDWRepairedStages r F Ftilde dt u0 y1 y2 u1 ↔
      y1 = (2 / (r * (r - 2))) • u0 + (2 / r) • (y1 + (dt / r) • F y1) +
          ((r ^ 2 - 4 * r + 2) / (r * (r - 2))) • (y2 - (dt / r) • Ftilde y2) ∧
        y2 = y1 + (dt / r) • F y1 ∧ u1 = y2 + (dt / r) • F y2 := Iff.rfl

private lemma ketcheson_coeffs_props {r : ℝ} (hr : 2 + Real.sqrt 2 < r) :
    0 < 2 / (r * (r - 2)) ∧ 0 < 2 / r ∧ 0 < (r ^ 2 - 4 * r + 2) / (r * (r - 2)) ∧
      2 / (r * (r - 2)) + 2 / r + (r ^ 2 - 4 * r + 2) / (r * (r - 2)) = 1 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : 2 < r := by linarith
  have hr0 : 0 < r := by linarith
  have hsq : 2 < (r - 2) ^ 2 := by
    calc (2 : ℝ) = (Real.sqrt 2) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ < (r - 2) ^ 2 := pow_lt_pow_left₀ (by linarith) hsqrt_pos.le (by norm_num)
  have hden : 0 < r * (r - 2) := mul_pos hr0 (sub_pos.mpr hr2)
  refine ⟨div_pos (by norm_num) hden, div_pos (by norm_num) hr0, div_pos (by linarith) hden, ?_⟩
  have hrne : r ≠ 0 := hr0.ne'; have hr2ne : r - 2 ≠ 0 := (sub_pos.mpr hr2).ne'
  field_simp; ring

/-- Repaired Ketcheson downwind IRK strong stability: for `r > 2 + √2`, convex `J`,
`SatisfiesForwardEuler J F dtFE` (`0 ≤ dtFE`), and `SatisfiesDownwind J Ftilde dtDW` (`0 ≤ dtDW`),
any solution `(y1, y2, u1)` of `ketchesonDWRepairedStages` with `0 ≤ dt`, `dt ≤ r * dtFE`, and
`dt ≤ r * dtDW` satisfies `J y1 ≤ J u0`, `J y2 ≤ J u0`, and `J u1 ≤ J u0`. -/
theorem ketchesonDWRepaired_ssp_preserved {J : V → ℝ} {F Ftilde : V → V}
    {r dtFE dtDW dt : ℝ} {u0 y1 y2 u1 : V} (hJ : ConvexOn ℝ Set.univ J)
    (hFE : SatisfiesForwardEuler J F dtFE) (hDW : SatisfiesDownwind J Ftilde dtDW)
    (hr : 2 + Real.sqrt 2 < r) (hdt0 : 0 ≤ dt) (hdtFE : dt ≤ r * dtFE) (hdtDW : dt ≤ r * dtDW)
    (hsol : ketchesonDWRepairedStages r F Ftilde dt u0 y1 y2 u1) :
    J y1 ≤ J u0 ∧ J y2 ≤ J u0 ∧ J u1 ≤ J u0 := by
  obtain ⟨hc0, hc1, hc2, hcsum⟩ := ketcheson_coeffs_props hr
  have hr_pos : 0 < r := by linarith [Real.sqrt_nonneg 2]
  have htauFE : dt / r ∈ Set.Icc 0 dtFE :=
    ⟨div_nonneg hdt0 hr_pos.le, (div_le_iff₀ hr_pos).mpr (by linarith)⟩
  have htauDW : dt / r ∈ Set.Icc 0 dtDW :=
    ⟨div_nonneg hdt0 hr_pos.le, (div_le_iff₀ hr_pos).mpr (by linarith)⟩
  have hFE' := satisfiesForwardEuler_iff.mp hFE
  have hDW' := satisfiesDownwind_iff.mp hDW
  rcases ketchesonDWRepairedStages_iff.mp hsol with ⟨hy1, hy2, hu1⟩
  have hJy2 : J y2 ≤ J y1 := by rw [hy2]; exact hFE' (dt / r) htauFE y1
  have hJdw : J (y2 - (dt / r) • Ftilde y2) ≤ J y1 := (hDW' (dt / r) htauDW y2).trans hJy2
  let c0 := 2 / (r * (r - 2)); let c1 := 2 / r; let c2 := (r ^ 2 - 4 * r + 2) / (r * (r - 2))
  let w : Fin 3 → ℝ := ![c0, c1, c2]
  let z : Fin 3 → V := ![u0, y1 + (dt / r) • F y1, y2 - (dt / r) • Ftilde y2]
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> [exact hc0.le; exact hc1.le; exact hc2.le]
  have hy1_comb : y1 = ∑ i : Fin 3, w i • z i := by
    rw [Fin.sum_univ_three]; simpa [w, z, add_assoc] using hy1
  have hj := hJ.map_sum_le (p := z) hw_nonneg (by simpa [Fin.sum_univ_three, w] using hcsum)
    (fun _ _ ↦ Set.mem_univ _)
  rw [← hy1_comb] at hj
  have hsum_bound : (∑ i : Fin 3, w i • J (z i)) ≤ c0 * J u0 + (c1 + c2) * J y1 := by
    rw [Fin.sum_univ_three]
    have hw0 : w 0 = c0 := rfl; have hw1 : w 1 = c1 := rfl; have hw2 : w 2 = c2 := rfl
    have hz0 : z 0 = u0 := rfl; have hz1 : z 1 = y1 + (dt / r) • F y1 := rfl
    have hz2 : z 2 = y2 - (dt / r) • Ftilde y2 := rfl
    rw [hw0, hw1, hw2, hz0, hz1, hz2, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h1 : J (y1 + (dt / r) • F y1) ≤ J y1 := hFE' (dt / r) htauFE y1
    nlinarith [hc1.le, hc2.le]
  have hJy1 : J y1 ≤ J u0 := by
    have hle := hj.trans hsum_bound
    have hsum12 : c0 + (c1 + c2) = 1 := by linarith [hcsum]
    have hmul : c0 * J y1 ≤ c0 * J u0 := by
      calc c0 * J y1 = (1 - (c1 + c2)) * J y1 := by rw [← hsum12]; ring
        _ ≤ c0 * J u0 := by linarith
    exact le_of_mul_le_mul_left hmul hc0
  exact ⟨hJy1, hJy2.trans hJy1,
    by rw [hu1]; exact (hFE' (dt / r) htauFE y2).trans (hJy2.trans hJy1)⟩

end StageRelations

section LinearStabilityAndErratum

/-- Repaired Ketcheson DW IRK linear denominator `D_rep(r, z)` when `F = Ftilde = (z * ·)` with
`dt = 1` on `ℂ`. -/
noncomputable def ketchesonDWRepairedDenom (r z : ℂ) : ℂ :=
  1 - (1 - 2 / r) * z + ((r ^ 2 - 4 * r + 2) / (2 * r ^ 2)) * z ^ 2

/-- Repaired Ketcheson DW IRK linear numerator `N(r, z) = (1 + z / r)^2`. -/
noncomputable def ketchesonDWNum (r z : ℂ) : ℂ := (1 + z / r) ^ 2

/-- At `r = 4` (`> 2 + √2`), `ketchesonDWPrintedStages` fails strong stability on `ℝ` with `abs`:
for `F = 0` (`SatisfiesForwardEuler abs 0 1`), `Ftilde = id` (`SatisfiesDownwind abs id 1`),
`dt = 1 ≤ 4`, and `u0 = 1`, `y1 = y2 = u1 = 4 / 3` solves `ketchesonDWPrintedStages`, yet
`|u1| = 4 / 3 > 1 = |u0|`. -/
theorem ketchesonDWPrinted_fails_order_and_ssp :
    SatisfiesForwardEuler abs (0 : ℝ → ℝ) 1 ∧
      SatisfiesDownwind abs (id : ℝ → ℝ) 1 ∧
      ketchesonDWPrintedStages 4 (0 : ℝ → ℝ) (id : ℝ → ℝ) 1 1 (4 / 3) (4 / 3) (4 / 3) ∧
      |(1 : ℝ)| < |(4 / 3 : ℝ)| := by
  rw [satisfiesForwardEuler_iff, satisfiesDownwind_iff, ketchesonDWPrintedStages_iff]
  refine ⟨fun _ _ _ ↦ by simp, fun dt hdt u ↦ ?_, ⟨?_, ?_, ?_⟩, by norm_num⟩
  · rw [smul_eq_mul, id_eq, show u - dt * u = (1 - dt) * u by ring, abs_mul,
      abs_of_nonneg (by linarith [hdt.2])]
    nlinarith [abs_nonneg u, hdt.1]
  all_goals norm_num [smul_eq_mul]

/-- Exact linear solution identity for the printed Ketcheson DW IRK at `r = 4`, showing the linear
amplification factor `(1 + z/4)^2 / (1 - z - z^2/16)` has derivative `3/2 ≠ 1` at `z = 0`. -/
theorem ketchesonDWPrinted_linear_amplification (z : ℝ)
    (hden : 1 - z - z ^ 2 / 16 ≠ 0) :
    let y1 := (1 : ℝ) / (1 - z - z ^ 2 / 16)
    let y2 := (1 + z / 4) * y1
    let u1 := (1 + z / 4) * y2
    ketchesonDWPrintedStages 4 (fun x ↦ z * x) (fun x ↦ z * x) 1 1 y1 y2 u1 ∧
      u1 = (1 + z / 4) ^ 2 / (1 - z - z ^ 2 / 16) ∧
      (1 + z / 4) ^ 2 - (1 + 3 / 2 * z) * (1 - z - z ^ 2 / 16) =
        z ^ 2 * (13 / 8 + 3 / 32 * z) := by
  intro y1 y2 u1
  have hy1 : (1 - z - z ^ 2 / 16) * y1 = 1 := by dsimp [y1]; rw [mul_div_cancel₀ _ hden]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, by ring⟩
  · simp only [smul_eq_mul, one_div]; dsimp [y2]; nlinarith [hy1]
  · simp only [smul_eq_mul, one_div]; dsimp [y2]; ring
  · simp only [smul_eq_mul, one_div]; dsimp [u1, y2]; ring
  · dsimp [u1, y2, y1]; ring

private lemma normSq_ketcheson_poly (a b : ℝ) (z : ℂ) :
    ‖1 + (a : ℂ) * z + (b : ℂ) * z ^ 2‖ ^ 2 =
      1 + a ^ 2 * ‖z‖ ^ 2 + b ^ 2 * ‖z‖ ^ 4 + 2 * a * z.re +
        2 * b * (2 * z.re ^ 2 - ‖z‖ ^ 2) + 2 * a * b * z.re * ‖z‖ ^ 2 := by
  have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hzre : (z ^ 2).re = 2 * z.re ^ 2 - ‖z‖ ^ 2 := by rw [pow_two, Complex.mul_re]; linarith
  have hzim : (z ^ 2).im = 2 * z.re * z.im := by rw [pow_two, Complex.mul_im]; ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (1 + (a : ℂ) * z + (b : ℂ) * z ^ 2).re =
      1 + a * z.re + b * (2 * z.re ^ 2 - ‖z‖ ^ 2) := by simp [hzre]
  have him : (1 + (a : ℂ) * z + (b : ℂ) * z ^ 2).im = a * z.im + b * (2 * z.re * z.im) := by
    simp [hzim]
  rw [hre, him]
  have hzim2 : z.im ^ 2 = ‖z‖ ^ 2 - z.re ^ 2 := by linarith
  calc (1 + a * z.re + b * (2 * z.re ^ 2 - ‖z‖ ^ 2)) *
        (1 + a * z.re + b * (2 * z.re ^ 2 - ‖z‖ ^ 2)) +
      (a * z.im + b * (2 * z.re * z.im)) * (a * z.im + b * (2 * z.re * z.im))
      = (1 + a * z.re + b * (2 * z.re ^ 2 - ‖z‖ ^ 2)) ^ 2 +
          (a + 2 * b * z.re) ^ 2 * z.im ^ 2 := by ring
    _ = (1 + a * z.re + b * (2 * z.re ^ 2 - ‖z‖ ^ 2)) ^ 2 +
          (a + 2 * b * z.re) ^ 2 * (‖z‖ ^ 2 - z.re ^ 2) := by rw [hzim2]
    _ = 1 + a ^ 2 * ‖z‖ ^ 2 + b ^ 2 * ‖z‖ ^ 4 + 2 * a * z.re +
          2 * b * (2 * z.re ^ 2 - ‖z‖ ^ 2) + 2 * a * b * z.re * ‖z‖ ^ 2 := by ring

private lemma ketchesonDW_normSq_diff {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    ‖ketchesonDWRepairedDenom r z‖ ^ 2 - ‖ketchesonDWNum r z‖ ^ 2 =
      (-2 * z.re) + (-z.re) * ‖z‖ ^ 2 * ((r - 3) ^ 2 + 1) / r ^ 2 +
        (2 * (r - 4) / r) * z.re ^ 2 + ((r - 2) ^ 2 * (r - 4) / (4 * r ^ 3)) * ‖z‖ ^ 4 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hD : ketchesonDWRepairedDenom r z =
      1 + ((-(1 - 2 / r) : ℝ) : ℂ) * z +
        (((r ^ 2 - 4 * r + 2) / (2 * r ^ 2) : ℝ) : ℂ) * z ^ 2 := by
    simp only [ketchesonDWRepairedDenom]; push_cast; field_simp; ring
  have hN : ketchesonDWNum r z =
      1 + ((2 / r : ℝ) : ℂ) * z + ((1 / r ^ 2 : ℝ) : ℂ) * z ^ 2 := by
    simp only [ketchesonDWNum]; push_cast; field_simp; ring
  rw [hD, hN, normSq_ketcheson_poly, normSq_ketcheson_poly]; field_simp; ring

/-- **Repaired Ketcheson DW IRK 2nd-Order Consistency and A-Stability**:
1) For every `r ≠ 0, 2`, the repaired scheme applied to `u' = z u` has amplification factor
`R_rep(r, z) = N(r, z) / D_rep(r, z)` agreeing with `1 + z + z^2 / 2` to `O(z^3)`.
2) For every `r ≥ 4` and every `z : ℂ` with `z.re ≤ 0`, `‖R_rep(r, z)‖ ≤ 1` (A-stability), and for
`2 + √2 < r < 4` A-stability fails on the imaginary axis `z = I`. -/
theorem ketchesonDWRepaired_order_two_and_A_stable :
    (∀ (r z : ℝ), r ≠ 0 → r ≠ 2 →
      let D := 1 - (1 - 2 / r) * z + (r ^ 2 - 4 * r + 2) / (2 * r ^ 2) * z ^ 2
      D ≠ 0 →
      let y1 := (1 : ℝ) / D
      let y2 := (1 + z / r) * y1
      let u1 := (1 + z / r) * y2
      ketchesonDWRepairedStages r (fun x ↦ z * x) (fun x ↦ z * x) 1 1 y1 y2 u1 ∧
        u1 = (1 + z / r) ^ 2 / D ∧
        (1 + z / r) ^ 2 - D * (1 + z + z ^ 2 / 2) =
          z ^ 3 * ((1 - 2 / r) / 2 - (r ^ 2 - 4 * r + 2) / (2 * r ^ 2) -
            (r ^ 2 - 4 * r + 2) / (4 * r ^ 2) * z)) ∧
    (∀ (r : ℝ) (z : ℂ), 4 ≤ r → z.re ≤ 0 →
      ketchesonDWRepairedDenom r z ≠ 0 ∧
        ‖ketchesonDWNum r z / ketchesonDWRepairedDenom r z‖ ≤ 1) ∧
    (∀ r : ℝ, 2 + Real.sqrt 2 < r → r < 4 →
      1 < ‖ketchesonDWNum r Complex.I / ketchesonDWRepairedDenom r Complex.I‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r z hr0 hr2 D hD y1 y2 u1
    have hr2ne : r - 2 ≠ 0 := sub_ne_zero.mpr hr2
    have hy1_eq : D * y1 = 1 := by dsimp [y1]; rw [mul_div_cancel₀ _ hD]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [smul_eq_mul, one_div]; dsimp [y2]
      have hident : 1 - 2 / r * (1 + z / r) -
          (r ^ 2 - 4 * r + 2) / (r * (r - 2)) * (1 - z / r) * (1 + z / r) =
          (2 / (r * (r - 2))) * D := by dsimp [D]; field_simp; ring
      have hd_y1 : (1 - 2 / r * (1 + z / r) -
          (r ^ 2 - 4 * r + 2) / (r * (r - 2)) * (1 - z / r) * (1 + z / r)) * y1 =
          2 / (r * (r - 2)) := by rw [hident, mul_assoc, hy1_eq, mul_one]
      field_simp at hd_y1 ⊢; linarith [hd_y1]
    · simp only [smul_eq_mul, one_div]; dsimp [y2]; ring
    · simp only [smul_eq_mul, one_div]; dsimp [u1, y2]; ring
    · dsimp [u1, y2, y1]; ring
    · dsimp [D]; field_simp; ring
  · intro r z hr4 hzre
    have hr_pos : 0 < r := by linarith
    have hnonneg : 0 ≤ ‖ketchesonDWRepairedDenom r z‖ ^ 2 - ‖ketchesonDWNum r z‖ ^ 2 := by
      rw [ketchesonDW_normSq_diff hr_pos.ne' z]
      have hnz : 0 ≤ -z.re := by linarith
      have hr4nn : 0 ≤ r - 4 := by linarith
      have ht1 : 0 ≤ (-z.re) * ‖z‖ ^ 2 * ((r - 3) ^ 2 + 1) / r ^ 2 := by positivity
      have ht2 : 0 ≤ 2 * (r - 4) / r * z.re ^ 2 := by positivity
      have ht3 : 0 ≤ (r - 2) ^ 2 * (r - 4) / (4 * r ^ 3) * ‖z‖ ^ 4 := by positivity
      linarith
    have hle : ‖ketchesonDWNum r z‖ ≤ ‖ketchesonDWRepairedDenom r z‖ := by
      nlinarith [norm_nonneg (ketchesonDWNum r z), norm_nonneg (ketchesonDWRepairedDenom r z)]
    have hD_ne : ketchesonDWRepairedDenom r z ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hle
      have hN0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hz_eq : z = -(r : ℂ) := by
        calc z = (r : ℂ) * (z / (r : ℂ)) := (mul_div_cancel₀ z hrC).symm
          _ = -(r : ℂ) := by rw [eq_neg_of_add_eq_zero_right (sq_eq_zero_iff.mp hN0)]; ring
      have hre_val : ketchesonDWRepairedDenom r (-(r : ℂ)) = ((r ^ 2 / 2 - r : ℝ) : ℂ) := by
        simp only [ketchesonDWRepairedDenom]
        have h1 : (1 - 2 / (r : ℂ)) * (-(r : ℂ)) = -(r : ℂ) + 2 := by field_simp; ring
        have h2 : (((r : ℂ) ^ 2 - 4 * (r : ℂ) + 2) / (2 * (r : ℂ) ^ 2)) * (-(r : ℂ)) ^ 2 =
            ((r : ℂ) ^ 2 - 4 * (r : ℂ) + 2) / 2 := by field_simp
        rw [h1, h2]; push_cast; ring
      rw [hz_eq, hre_val] at h0; nlinarith [Complex.ofReal_eq_zero.mp h0]
    exact ⟨hD_ne, by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hD_ne)).mpr hle⟩
  · intro r hr_lo hr_lt
    have hr_pos : 0 < r := by linarith [Real.sqrt_nonneg 2]
    have hr2 : 2 < r := by linarith [Real.sqrt_nonneg 2]
    have hneg : ‖ketchesonDWRepairedDenom r Complex.I‖ ^ 2 < ‖ketchesonDWNum r Complex.I‖ ^ 2 := by
      rw [← sub_neg, ketchesonDW_normSq_diff hr_pos.ne' Complex.I]
      have hsimpl : -2 * Complex.I.re +
          -Complex.I.re * ‖Complex.I‖ ^ 2 * ((r - 3) ^ 2 + 1) / r ^ 2 +
          2 * (r - 4) / r * Complex.I.re ^ 2 +
          (r - 2) ^ 2 * (r - 4) / (4 * r ^ 3) * ‖Complex.I‖ ^ 4 =
          (r - 2) ^ 2 * (r - 4) / (4 * r ^ 3) := by simp [Complex.I_re, Complex.norm_I]
      rw [hsimpl]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hr2) 2) (sub_neg.mpr hr_lt)) (by positivity)
    have hlt_norm : ‖ketchesonDWRepairedDenom r Complex.I‖ < ‖ketchesonDWNum r Complex.I‖ := by
      nlinarith [norm_nonneg (ketchesonDWRepairedDenom r Complex.I),
        norm_nonneg (ketchesonDWNum r Complex.I)]
    have hD_ne : ketchesonDWRepairedDenom r Complex.I ≠ 0 := by
      intro h0
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have hDval : ketchesonDWRepairedDenom r Complex.I =
          (((1 - (r ^ 2 - 4 * r + 2) / (2 * r ^ 2) : ℝ) : ℂ)) +
            ((-(1 - 2 / r) : ℝ) : ℂ) * Complex.I := by
        simp only [ketchesonDWRepairedDenom]; push_cast; rw [Complex.I_sq]; ring
      have him := congrArg Complex.im (h0.symm.trans hDval)
      simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at him
      have hrne : r ≠ 0 := hr_pos.ne'
      have : 1 - 2 / r = 0 := by linarith
      field_simp at this; linarith
    rw [norm_div]; exact (one_lt_div (norm_pos_iff.mpr hD_ne)).mpr hlt_norm

end LinearStabilityAndErratum

end DownwindIRK

end Papers.arxiv_2412_15142
