module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, "Zeta functions of certain
   quadratic orders", arXiv:2402.08007, https://arxiv.org/abs/2402.08007, DOI:
   https://doi.org/10.1016/j.jnt.2023.06.002. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08007.Polynomials
public import Papers.arxiv_2402_08007.PrincipalExpansion
public import Papers.arxiv_2402_08007.QuadraticExamples

/-!
# Explicit Solutions of the Quadratic Order Zeta Recurrence

This module formalizes the remaining results of Section 5 (*Solution of the Recurrence*) and the
headline theorem of Section 1 of Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*
(`arXiv:2402.08007v1`):

1. **Initial conditions $\zeta_0(s) = V(s)^{-1}$**: exact evaluation of the order zeta function at
   $n = 0$ and on the maximal orders $\mathcal{O}_L$ and $\mathcal{O}_K \times \mathcal{O}_K$ for
   all $\mathrm{Re}(s) > 0$, specializing to $(1 - q^{-s})^{-1}$ (ramified), $(1 - q^{-2s})^{-1}$
   (unramified), and $(1 - q^{-s})^{-2}$ (split).
2. **Ramified/unramified dichotomy and explicit recurrence solutions**: exhaustiveness of the
   quadratic ramification classification ($e(L/K) = 2$ or $e(L/K) = 1$) and closed-form solutions
   for all $n \ge 0$ and $\mathrm{Re}(s) > 0$:
   - $(1 - q^{-s}) \zeta_n(s) = R_n(q^{-s})$ in the ramified case;
   - $(1 - q^{-2s}) \zeta_n(s) = U_n(q^{-s})$ in the unramified case;
   - $(1 - q^{-s})^2 \zeta_n(s) = S_n(q^{-s})$ in the split case.
3. **Concrete intended-domain evaluations over $\mathbb{Q}_3$**: unconditional instantiations of
   all three headline theorems on `PadicThreeRamified` ($\mathbb{Q}_3(\sqrt{3})$),
   `PadicThreeUnramified` ($\mathbb{Q}_3(\sqrt{-1})$), and
   $\mathcal{O}_{\mathbb{Q}_3} \times \mathcal{O}_{\mathbb{Q}_3}$.

## Main declarations

- `Papers.«arxiv-2402.08007».orderZeta_mainOrder_zero_eq_ambient`,
  `Papers.«arxiv-2402.08007».nonsplit_orderZeta_zero`,
  `Papers.«arxiv-2402.08007».ramified_orderZeta_zero`,
  `Papers.«arxiv-2402.08007».unramified_orderZeta_zero`,
  `Papers.«arxiv-2402.08007».split_orderZeta_zero`,
  `Papers.«arxiv-2402.08007».nonsplit_maximalOrder_orderZeta`,
  `Papers.«arxiv-2402.08007».split_maximalOrder_orderZeta`.
- `Papers.«arxiv-2402.08007».quadratic_ramificationIndex_eq_two_or_one`,
  `Papers.«arxiv-2402.08007».ramified_orderZeta_solution`,
  `Papers.«arxiv-2402.08007».ramified_orderZeta_eq_div`,
  `Papers.«arxiv-2402.08007».unramified_orderZeta_solution`,
  `Papers.«arxiv-2402.08007».unramified_orderZeta_eq_div`,
  `Papers.«arxiv-2402.08007».split_orderZeta_solution`,
  `Papers.«arxiv-2402.08007».split_orderZeta_eq_div`,
  `Papers.«arxiv-2402.08007».nonsplit_orderZeta_dichotomy`.
- `Papers.«arxiv-2402.08007».padicThreeRamified_orderZeta_solution`,
  `Papers.«arxiv-2402.08007».padicThreeUnramified_orderZeta_solution`,
  `Papers.«arxiv-2402.08007».padicThreeSplit_orderZeta_solution`.

## Source correspondence

- Section 5 (initial condition proposition, `main.tex:1007-1025`):
  `nonsplit_orderZeta_zero`, `nonsplit_orderZeta_zero_eq_div`, `ramified_orderZeta_zero`,
  `unramified_orderZeta_zero`, `split_orderZeta_zero`, `split_orderZeta_zero_eq_div`,
  `nonsplit_maximalOrder_orderZeta`, `ramified_maximalOrder_orderZeta`,
  `unramified_maximalOrder_orderZeta`, `split_maximalOrder_orderZeta`.
- Section 1 (first theorem) and Section 5 (`solutionrecurrence`, `main.tex:90-111, 1029-1053`):
  `quadratic_ramificationIndex_eq_two_or_one`, `ramified_orderZeta_solution`,
  `ramified_orderZeta_eq_div`, `unramified_orderZeta_solution`, `unramified_orderZeta_eq_div`,
  `split_orderZeta_solution`, `split_orderZeta_eq_div`, `nonsplit_orderZeta_dichotomy`.
- Intended-domain concrete evaluations over `ℚ_[3]`:
  `padicThreeRamified_orderZeta_solution`, `padicThreeRamified_orderZeta_eq_div`,
  `padicThreeUnramified_orderZeta_solution`, `padicThreeUnramified_orderZeta_eq_div`,
  `padicThreeSplit_orderZeta_solution`, `padicThreeSplit_orderZeta_eq_div`.
-/

public section

open ValuativeRel IsLocalRing Polynomial

namespace Papers.arxiv_2402_08007

/-! ### Part 1: Complex-power helpers, quadratic dichotomy, and initial conditions -/

section Helpers

private lemma cpow_neg_nat_mul_eq_pow' {q : ℕ} (hq : 0 < q) (m : ℕ) (s : ℂ) :
    (q : ℂ) ^ (-(m : ℂ) * s) = ((q : ℂ) ^ (-s)) ^ m := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← ih, ← Complex.cpow_add _ _ hq0]
    congr 1; push_cast; ring

private lemma cpow_two_mul_inv_eq_pow {q : ℕ} (hq : 0 < q) (k : ℕ) (s : ℂ) :
    ((q : ℂ) ^ ((2 * (k : ℂ)) * s))⁻¹ = ((q : ℂ) ^ (-s)) ^ (2 * k) := by
  rw [← Complex.cpow_neg, ← cpow_neg_nat_mul_eq_pow' hq (2 * k) s]
  congr 1; push_cast; ring

private lemma cpow_neg_two_mul_eq_sq {q : ℕ} (hq : 0 < q) (s : ℂ) :
    (q : ℂ) ^ (-(2 : ℂ) * s) = ((q : ℂ) ^ (-s)) ^ 2 := by
  simpa only [Nat.cast_ofNat] using cpow_neg_nat_mul_eq_pow' hq 2 s

/-- For any quadratic extension `L / K` of nonarchimedean local fields, the ramification index
`e(L/K)` equals either `2` (ramified) or `1` (unramified). -/
theorem quadratic_ramificationIndex_eq_two_or_one {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (hdeg : Module.finrank K L = 2) :
    TauCeti.ramificationIndex K L = 2 ∨ TauCeti.ramificationIndex K L = 1 := by
  have hef : TauCeti.ramificationIndex K L * TauCeti.inertiaDegree K L = 2 :=
    (TauCeti.ramificationIndex_mul_inertiaDegree K L).trans hdeg
  have he : 1 ≤ TauCeti.ramificationIndex K L := TauCeti.ramificationIndex_pos
  have hf : 1 ≤ TauCeti.inertiaDegree K L := TauCeti.inertiaDegree_pos
  have he_le : TauCeti.ramificationIndex K L ≤ 2 := by nlinarith
  omega

/-- In a ramified quadratic extension (`[L : K] = 2`, `e(L/K) = 2`), the inertia degree is `1`. -/
theorem quadratic_inertiaDegree_of_ramified {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (hdeg : Module.finrank K L = 2) (hram : TauCeti.ramificationIndex K L = 2) :
    TauCeti.inertiaDegree K L = 1 := by
  have hef := (TauCeti.ramificationIndex_mul_inertiaDegree K L).trans hdeg
  rw [hram] at hef
  omega

/-- In an unramified quadratic extension (`[L : K] = 2`, `e(L/K) = 1`), the inertia degree is `2`.
-/
theorem quadratic_inertiaDegree_of_unramified {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    (hdeg : Module.finrank K L = 2) (hunram : TauCeti.ramificationIndex K L = 1) :
    TauCeti.inertiaDegree K L = 2 := by
  have hef := (TauCeti.ramificationIndex_mul_inertiaDegree K L).trans hdeg
  rw [hunram, one_mul] at hef
  exact hef

/-- The order zeta function of `mainOrder K O₀ 0` equals that of the ambient maximal order `O₀`. -/
theorem orderZeta_mainOrder_zero_eq_ambient (K O₀ : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CommRing O₀] [Algebra 𝒪[K] O₀] (s : ℂ) :
    Ideal.idealZeta (mainOrder K O₀ 0) s = Ideal.idealZeta O₀ s := by
  let e : mainOrder K O₀ 0 ≃+* O₀ :=
    ((Subalgebra.equivOfEq _ _ (mainOrder_zero K O₀)).trans Subalgebra.topEquiv).toRingEquiv
  exact Ideal.idealZeta_congr e s

end Helpers

section InitialConditions

section NonsplitInitial

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- Initial condition in the nonsplit case: `ζ_0(s) = V(s)⁻¹ = (1 - q ^ (-f s))⁻¹` for `0 < s.re`.
-/
theorem nonsplit_orderZeta_zero (hdeg : Module.finrank K L = 2) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K 𝒪[L] 0) s = (nonsplitEulerFactor K L s)⁻¹ := by
  rw [nonsplit_orderZeta_zero_eq_principal hdeg s, nonsplit_orderZetaPrincipal_eq hdeg 0 hs]
  simp

/-- Rational form of the nonsplit initial condition: `ζ_0(s) = 1 / (1 - q ^ (-f s))`. -/
theorem nonsplit_orderZeta_zero_eq_div (hdeg : Module.finrank K L = 2) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K 𝒪[L] 0) s =
      1 / (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(TauCeti.inertiaDegree K L : ℂ) * s)) := by
  rw [nonsplit_orderZeta_zero hdeg hs, nonsplitEulerFactor_def, one_div]

/-- Initial condition in the ramified quadratic case: `ζ_0(s) = (1 - q ^ (-s))⁻¹`. -/
theorem ramified_orderZeta_zero (hdeg : Module.finrank K L = 2)
    (hram : TauCeti.ramificationIndex K L = 2) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K 𝒪[L] 0) s = (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹ := by
  rw [nonsplit_orderZeta_zero hdeg hs, nonsplitEulerFactor_def,
    quadratic_inertiaDegree_of_ramified hdeg hram]
  simp

/-- Initial condition in the unramified quadratic case: `ζ_0(s) = (1 - q ^ (-2 s))⁻¹`. -/
theorem unramified_orderZeta_zero (hdeg : Module.finrank K L = 2)
    (hunram : TauCeti.ramificationIndex K L = 1) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K 𝒪[L] 0) s = (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(2 : ℂ) * s))⁻¹ := by
  rw [nonsplit_orderZeta_zero hdeg hs, nonsplitEulerFactor_def,
    quadratic_inertiaDegree_of_unramified hdeg hunram]
  simp

/-- Maximal-order zeta function in the nonsplit case: `ζ_{𝒪[L]}(s) = V(s)⁻¹`. -/
theorem nonsplit_maximalOrder_orderZeta (hdeg : Module.finrank K L = 2) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta 𝒪[L] s = (nonsplitEulerFactor K L s)⁻¹ := by
  rw [← orderZeta_mainOrder_zero_eq_ambient K 𝒪[L] s]
  exact nonsplit_orderZeta_zero hdeg hs

/-- Rational form of the maximal-order zeta function in the nonsplit case:
`ζ_{𝒪[L]}(s) = 1 / (1 - q ^ (-f s))`. -/
theorem nonsplit_maximalOrder_orderZeta_eq_div (hdeg : Module.finrank K L = 2) {s : ℂ}
    (hs : 0 < s.re) :
    Ideal.idealZeta 𝒪[L] s =
      1 / (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(TauCeti.inertiaDegree K L : ℂ) * s)) := by
  rw [← orderZeta_mainOrder_zero_eq_ambient K 𝒪[L] s]
  exact nonsplit_orderZeta_zero_eq_div hdeg hs

/-- Maximal-order zeta function in the ramified quadratic case: `ζ_{𝒪[L]}(s) = (1 - q ^ (-s))⁻¹`.
-/
theorem ramified_maximalOrder_orderZeta (hdeg : Module.finrank K L = 2)
    (hram : TauCeti.ramificationIndex K L = 2) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta 𝒪[L] s = (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹ := by
  rw [← orderZeta_mainOrder_zero_eq_ambient K 𝒪[L] s]
  exact ramified_orderZeta_zero hdeg hram hs

/-- Maximal-order zeta function in the unramified quadratic case:
`ζ_{𝒪[L]}(s) = (1 - q ^ (-2 s))⁻¹`. -/
theorem unramified_maximalOrder_orderZeta (hdeg : Module.finrank K L = 2)
    (hunram : TauCeti.ramificationIndex K L = 1) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta 𝒪[L] s = (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(2 : ℂ) * s))⁻¹ := by
  rw [← orderZeta_mainOrder_zero_eq_ambient K 𝒪[L] s]
  exact unramified_orderZeta_zero hdeg hunram hs

end NonsplitInitial

section SplitInitial

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Initial condition in the split case: `ζ_0(s) = V(s)⁻¹ = ((1 - q ^ (-s)) ^ 2)⁻¹` for `0 < s.re`.
-/
theorem split_orderZeta_zero {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) 0) s = (splitEulerFactor K s)⁻¹ := by
  rw [split_orderZeta_zero_eq_principal K s, split_orderZetaPrincipal_eq K 0 hs]
  simp

/-- Rational form of the split initial condition: `ζ_0(s) = 1 / (1 - q ^ (-s)) ^ 2`. -/
theorem split_orderZeta_zero_eq_div {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) 0) s =
      1 / (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 := by
  rw [split_orderZeta_zero K hs, splitEulerFactor_def, one_div]

/-- Maximal-order zeta function in the split case: `ζ_{𝒪[K] × 𝒪[K]}(s) = V(s)⁻¹`. -/
theorem split_maximalOrder_orderZeta {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (𝒪[K] × 𝒪[K]) s = (splitEulerFactor K s)⁻¹ := by
  rw [← orderZeta_mainOrder_zero_eq_ambient K (𝒪[K] × 𝒪[K]) s]
  exact split_orderZeta_zero K hs

/-- Rational form of the maximal-order zeta function in the split case:
`ζ_{𝒪[K] × 𝒪[K]}(s) = 1 / (1 - q ^ (-s)) ^ 2`. -/
theorem split_maximalOrder_orderZeta_eq_div {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (𝒪[K] × 𝒪[K]) s = 1 / (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 := by
  rw [← orderZeta_mainOrder_zero_eq_ambient K (𝒪[K] × 𝒪[K]) s]
  exact split_orderZeta_zero_eq_div K hs

end SplitInitial

end InitialConditions

/-! ### Part 2: Explicit solution of the ramified, unramified, and split recurrences -/

section RecurrenceSolutions

section NonsplitSolutions

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]

/-- Explicit zeta function identity in the ramified quadratic case (`[L : K] = 2`, `e(L/K) = 2`):
for every `n : ℕ` and `s : ℂ` with `0 < s.re`,
`(1 - q ^ (-s)) * ζ_n(s) = R_n(q ^ (-s))`. -/
theorem ramified_orderZeta_solution (hdeg : Module.finrank K L = 2)
    (hram : TauCeti.ramificationIndex K L = 2) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) * Ideal.idealZeta (mainOrder K 𝒪[L] n) s =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (ramifiedPoly (Nat.card 𝓀[K]) n) := by
  have hq_pos : 0 < Nat.card 𝓀[K] := Nat.card_pos
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hf : TauCeti.inertiaDegree K L = 1 := quadratic_inertiaDegree_of_ramified hdeg hram
  have hV_eq : nonsplitEulerFactor K L s = 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) := by
    rw [nonsplitEulerFactor_def, hf]; simp
  have h1 : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) ≠ 0 := hV_eq ▸ nonsplitEulerFactor_ne_zero K L hs
  have h0 : (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) * Ideal.idealZeta (mainOrder K 𝒪[L] 0) s = 1 := by
    rw [ramified_orderZeta_zero hdeg hram hs, mul_inv_cancel₀ h1]
  refine solve_ramified_recurrence (ζ := fun m ↦ Ideal.idealZeta (mainOrder K 𝒪[L] m) s)
    (q := Nat.card 𝓀[K]) (x := (Nat.card 𝓀[K] : ℂ) ^ (-s)) h1 h0 (fun m ↦ ?_) n
  rw [nonsplit_orderZeta_succ hdeg m hs, nonsplit_orderZetaPrincipal_eq hdeg (m + 1) hs, hV_eq]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_lt : d < m + 1 := Finset.mem_range.mp hd
    rw [unitSubgroupIndex_ramified hdeg hram (m + 1),
      unitSubgroupIndex_ramified hdeg hram (m + 1 - d),
      cpow_two_mul_inv_eq_pow hq_pos d s]
    congr 1
    push_cast
    rw [div_eq_iff (pow_ne_zero _ hq0), ← pow_add, Nat.add_sub_of_le hd_lt.le]
  · rw [unitSubgroupIndex_ramified hdeg hram (m + 1), div_mul_eq_div_div,
      div_eq_mul_inv (a := ((Nat.card 𝓀[K] ^ (m + 1) : ℕ) : ℂ)),
      cpow_two_mul_inv_eq_pow hq_pos (m + 1) s, Nat.cast_pow]

/-- Rational form of the ramified quadratic order zeta function:
`ζ_n(s) = R_n(q ^ (-s)) / (1 - q ^ (-s))` for all `n : ℕ` and `0 < s.re`. -/
theorem ramified_orderZeta_eq_div (hdeg : Module.finrank K L = 2)
    (hram : TauCeti.ramificationIndex K L = 2) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K 𝒪[L] n) s =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (ramifiedPoly (Nat.card 𝓀[K]) n) /
        (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  have hf : TauCeti.inertiaDegree K L = 1 := quadratic_inertiaDegree_of_ramified hdeg hram
  have h1 : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) ≠ 0 := by
    have h := nonsplitEulerFactor_ne_zero K L hs
    rw [nonsplitEulerFactor_def, hf] at h
    simpa using h
  rw [eq_div_iff h1, mul_comm]
  exact ramified_orderZeta_solution hdeg hram n hs

/-- Explicit zeta function identity in the unramified quadratic case (`[L : K] = 2`, `e(L/K) = 1`):
for every `n : ℕ` and `s : ℂ` with `0 < s.re`,
`(1 - q ^ (-2 s)) * ζ_n(s) = U_n(q ^ (-s))`. -/
theorem unramified_orderZeta_solution (hdeg : Module.finrank K L = 2)
    (hunram : TauCeti.ramificationIndex K L = 1) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(2 : ℂ) * s)) * Ideal.idealZeta (mainOrder K 𝒪[L] n) s =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (unramifiedPoly (Nat.card 𝓀[K]) n) := by
  have hq_pos : 0 < Nat.card 𝓀[K] := Nat.card_pos
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hf : TauCeti.inertiaDegree K L = 2 := quadratic_inertiaDegree_of_unramified hdeg hunram
  have hV_eq : nonsplitEulerFactor K L s = 1 - ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 := by
    rw [nonsplitEulerFactor_def, hf, Nat.cast_ofNat, cpow_neg_two_mul_eq_sq hq_pos s]
  have h1 : 1 - ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 ≠ 0 :=
    hV_eq ▸ nonsplitEulerFactor_ne_zero K L hs
  have h0 : (1 - ((Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2) *
      Ideal.idealZeta (mainOrder K 𝒪[L] 0) s = 1 := by
    rw [unramified_orderZeta_zero hdeg hunram hs, cpow_neg_two_mul_eq_sq hq_pos s,
      mul_inv_cancel₀ h1]
  rw [cpow_neg_two_mul_eq_sq hq_pos s]
  refine solve_unramified_recurrence (ζ := fun m ↦ Ideal.idealZeta (mainOrder K 𝒪[L] m) s)
    (q := Nat.card 𝓀[K]) (x := (Nat.card 𝓀[K] : ℂ) ^ (-s)) h1 h0 (fun m ↦ ?_) n
  rw [nonsplit_orderZeta_succ hdeg m hs, nonsplit_orderZetaPrincipal_eq hdeg (m + 1) hs, hV_eq]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_lt : d < m + 1 := Finset.mem_range.mp hd
    have hsub_pos : 1 ≤ m + 1 - d := by omega
    rw [unitSubgroupIndex_unramified hdeg hunram (Nat.succ_pos m),
      unitSubgroupIndex_unramified hdeg hunram hsub_pos,
      cpow_two_mul_inv_eq_pow hq_pos d s]
    congr 1
    have hq1_ne : ((Nat.card 𝓀[K] + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hden : ((Nat.card 𝓀[K] + 1 : ℕ) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (m + 1 - d - 1) ≠ 0 :=
      mul_ne_zero hq1_ne (pow_ne_zero _ hq0)
    have hpow_idx : d + (m + 1 - d - 1) = m := by omega
    simp only [Nat.cast_mul, Nat.cast_pow]
    rw [div_eq_iff hden]
    calc
      ((Nat.card 𝓀[K] + 1 : ℕ) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ m
          = ((Nat.card 𝓀[K] + 1 : ℕ) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (d + (m + 1 - d - 1)) := by
            rw [hpow_idx]
      _ = (Nat.card 𝓀[K] : ℂ) ^ d *
            (((Nat.card 𝓀[K] + 1 : ℕ) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (m + 1 - d - 1)) := by
            rw [pow_add]; ring
  · rw [unitSubgroupIndex_unramified hdeg hunram (Nat.succ_pos m), Nat.succ_sub_one,
      div_mul_eq_div_div,
      div_eq_mul_inv (a := (((Nat.card 𝓀[K] + 1) * Nat.card 𝓀[K] ^ m : ℕ) : ℂ)),
      cpow_two_mul_inv_eq_pow hq_pos (m + 1) s]
    push_cast; rfl

/-- Rational form of the unramified quadratic order zeta function:
`ζ_n(s) = U_n(q ^ (-s)) / (1 - q ^ (-2 s))` for all `n : ℕ` and `0 < s.re`. -/
theorem unramified_orderZeta_eq_div (hdeg : Module.finrank K L = 2)
    (hunram : TauCeti.ramificationIndex K L = 1) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K 𝒪[L] n) s =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (unramifiedPoly (Nat.card 𝓀[K]) n) /
        (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(2 : ℂ) * s)) := by
  have hf : TauCeti.inertiaDegree K L = 2 := quadratic_inertiaDegree_of_unramified hdeg hunram
  have h1 : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-(2 : ℂ) * s) ≠ 0 := by
    have h := nonsplitEulerFactor_ne_zero K L hs
    rw [nonsplitEulerFactor_def, hf] at h
    simpa using h
  rw [eq_div_iff h1, mul_comm]
  exact unramified_orderZeta_solution hdeg hunram n hs

/-- Exhaustive nonsplit quadratic dichotomy: every quadratic extension `L / K` is either ramified
(`e = 2`, solving `(1 - q ^ (-s)) * ζ_n(s) = R_n(q ^ (-s))`) or unramified (`e = 1`, solving
`(1 - q ^ (-2 s)) * ζ_n(s) = U_n(q ^ (-s))`). -/
theorem nonsplit_orderZeta_dichotomy (hdeg : Module.finrank K L = 2) (n : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (TauCeti.ramificationIndex K L = 2 ∧
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) * Ideal.idealZeta (mainOrder K 𝒪[L] n) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (ramifiedPoly (Nat.card 𝓀[K]) n)) ∨
    (TauCeti.ramificationIndex K L = 1 ∧
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (-(2 : ℂ) * s)) * Ideal.idealZeta (mainOrder K 𝒪[L] n) s =
        Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (unramifiedPoly (Nat.card 𝓀[K]) n)) := by
  rcases quadratic_ramificationIndex_eq_two_or_one hdeg with hram | hunram
  · exact Or.inl ⟨hram, ramified_orderZeta_solution hdeg hram n hs⟩
  · exact Or.inr ⟨hunram, unramified_orderZeta_solution hdeg hunram n hs⟩

end NonsplitSolutions

section SplitSolutions

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Explicit zeta function identity in the split quadratic case (`O₀ = 𝒪[K] × 𝒪[K]`):
for every `n : ℕ` and `s : ℂ` with `0 < s.re`,
`(1 - q ^ (-s)) ^ 2 * ζ_n(s) = S_n(q ^ (-s))`. -/
theorem split_orderZeta_solution (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 * Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) n) s =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (splitPoly (Nat.card 𝓀[K]) n) := by
  have hq_gt1 : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  have hq_pos : 0 < Nat.card 𝓀[K] := Nat.card_pos
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hV_ne : (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 ≠ 0 := by
    rw [← splitEulerFactor_def]
    exact splitEulerFactor_ne_zero K hs
  have h1 : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) ≠ 0 := fun h ↦ hV_ne (by simp [h])
  have h0 : (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 *
      Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) 0) s = 1 := by
    rw [split_orderZeta_zero K hs, splitEulerFactor_def, mul_inv_cancel₀ hV_ne]
  refine solve_split_recurrence (ζ := fun m ↦ Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) m) s)
    (q := Nat.card 𝓀[K]) (x := (Nat.card 𝓀[K] : ℂ) ^ (-s)) h1 h0 (fun m ↦ ?_) n
  rw [split_orderZeta_succ K m hs, split_orderZetaPrincipal_eq K (m + 1) hs, splitEulerFactor_def]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_lt : d < m + 1 := Finset.mem_range.mp hd
    have hsub_pos : 1 ≤ m + 1 - d := by omega
    rw [unitSubgroupIndex_split K (Nat.succ_pos m),
      unitSubgroupIndex_split K hsub_pos,
      cpow_two_mul_inv_eq_pow hq_pos d s]
    congr 1
    have hqm1_ne : ((Nat.card 𝓀[K] - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden : ((Nat.card 𝓀[K] - 1 : ℕ) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (m + 1 - d - 1) ≠ 0 :=
      mul_ne_zero hqm1_ne (pow_ne_zero _ hq0)
    have hpow_idx : d + (m + 1 - d - 1) = m := by omega
    simp only [Nat.cast_mul, Nat.cast_pow]
    rw [div_eq_iff hden]
    calc
      ((Nat.card 𝓀[K] - 1 : ℕ) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ m
          = ((Nat.card 𝓀[K] - 1 : ℕ) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (d + (m + 1 - d - 1)) := by
            rw [hpow_idx]
      _ = (Nat.card 𝓀[K] : ℂ) ^ d *
            (((Nat.card 𝓀[K] - 1 : ℕ) : ℂ) * (Nat.card 𝓀[K] : ℂ) ^ (m + 1 - d - 1)) := by
            rw [pow_add]; ring
  · rw [unitSubgroupIndex_split K (Nat.succ_pos m), Nat.succ_sub_one,
      div_mul_eq_div_div,
      div_eq_mul_inv (a := (((Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ m : ℕ) : ℂ)),
      cpow_two_mul_inv_eq_pow hq_pos (m + 1) s, Nat.cast_mul, Nat.cast_sub hq_gt1.le,
      Nat.cast_one, Nat.cast_pow]

/-- Rational form of the split quadratic order zeta function:
`ζ_n(s) = S_n(q ^ (-s)) / (1 - q ^ (-s)) ^ 2` for all `n : ℕ` and `0 < s.re`. -/
theorem split_orderZeta_eq_div (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder K (𝒪[K] × 𝒪[K]) n) s =
      Polynomial.aeval ((Nat.card 𝓀[K] : ℂ) ^ (-s)) (splitPoly (Nat.card 𝓀[K]) n) /
        (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 := by
  have hV_ne : (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ 2 ≠ 0 := by
    rw [← splitEulerFactor_def]
    exact splitEulerFactor_ne_zero K hs
  rw [eq_div_iff hV_ne, mul_comm]
  exact split_orderZeta_solution K n hs

end SplitSolutions

end RecurrenceSolutions

/-! ### Part 3: Concrete intended-domain evaluations over `ℚ_[3]` -/

section TriadicEvaluations

/-- Concrete ramified quadratic order zeta identity over `ℚ_[3]`: for every `n : ℕ` and `0 < s.re`,
`(1 - 3 ^ (-s)) * ζ_n(s) = R_n(3 ^ (-s))` on `PadicThreeRamified` (`ℚ_[3](√3)`). -/
theorem padicThreeRamified_orderZeta_solution (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (1 - (3 : ℂ) ^ (-s)) * Ideal.idealZeta (mainOrder ℚ_[3] 𝒪[PadicThreeRamified] n) s =
      Polynomial.aeval ((3 : ℂ) ^ (-s)) (ramifiedPoly 3 n) := by
  have h := ramified_orderZeta_solution finrank_padicThreeRamified
    ramificationIndex_padicThreeRamified n hs
  rwa [Padic.natCard_residueField 3, Nat.cast_ofNat] at h

/-- Rational form of the concrete ramified quadratic order zeta function on `ℚ_[3](√3)`. -/
theorem padicThreeRamified_orderZeta_eq_div (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder ℚ_[3] 𝒪[PadicThreeRamified] n) s =
      Polynomial.aeval ((3 : ℂ) ^ (-s)) (ramifiedPoly 3 n) / (1 - (3 : ℂ) ^ (-s)) := by
  have h := ramified_orderZeta_eq_div finrank_padicThreeRamified
    ramificationIndex_padicThreeRamified n hs
  rwa [Padic.natCard_residueField 3, Nat.cast_ofNat] at h

/-- Concrete maximal-order zeta evaluation on `𝒪[ℚ_[3](√3)]`: `ζ(s) = (1 - 3 ^ (-s))⁻¹`. -/
theorem padicThreeRamified_maximalOrder_orderZeta {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta 𝒪[PadicThreeRamified] s = (1 - (3 : ℂ) ^ (-s))⁻¹ := by
  have h := ramified_maximalOrder_orderZeta finrank_padicThreeRamified
    ramificationIndex_padicThreeRamified hs
  rwa [Padic.natCard_residueField 3, Nat.cast_ofNat] at h

/-- Concrete unramified quadratic order zeta identity over `ℚ_[3]`: for every `n : ℕ` and
`0 < s.re`, `(1 - 3 ^ (-2 s)) * ζ_n(s) = U_n(3 ^ (-s))` on `PadicThreeUnramified`
(`ℚ_[3](√(-1))`). -/
theorem padicThreeUnramified_orderZeta_solution (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (1 - (3 : ℂ) ^ (-(2 : ℂ) * s)) *
        Ideal.idealZeta (mainOrder ℚ_[3] 𝒪[PadicThreeUnramified] n) s =
      Polynomial.aeval ((3 : ℂ) ^ (-s)) (unramifiedPoly 3 n) := by
  have h := unramified_orderZeta_solution finrank_padicThreeUnramified
    ramificationIndex_padicThreeUnramified n hs
  rwa [Padic.natCard_residueField 3, Nat.cast_ofNat] at h

/-- Rational form of the concrete unramified quadratic order zeta function on `ℚ_[3](√(-1))`. -/
theorem padicThreeUnramified_orderZeta_eq_div (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder ℚ_[3] 𝒪[PadicThreeUnramified] n) s =
      Polynomial.aeval ((3 : ℂ) ^ (-s)) (unramifiedPoly 3 n) / (1 - (3 : ℂ) ^ (-(2 : ℂ) * s)) := by
  have h := unramified_orderZeta_eq_div finrank_padicThreeUnramified
    ramificationIndex_padicThreeUnramified n hs
  rwa [Padic.natCard_residueField 3, Nat.cast_ofNat] at h

/-- Concrete maximal-order zeta evaluation on `𝒪[ℚ_[3](√(-1))]`: `ζ(s) = (1 - 3 ^ (-2 s))⁻¹`. -/
theorem padicThreeUnramified_maximalOrder_orderZeta {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta 𝒪[PadicThreeUnramified] s = (1 - (3 : ℂ) ^ (-(2 : ℂ) * s))⁻¹ := by
  have h := unramified_maximalOrder_orderZeta finrank_padicThreeUnramified
    ramificationIndex_padicThreeUnramified hs
  rwa [Padic.natCard_residueField 3, Nat.cast_ofNat] at h

/-- Concrete split quadratic order zeta identity over `ℚ_[3]`: for every `n : ℕ` and `0 < s.re`,
`(1 - 3 ^ (-s)) ^ 2 * ζ_n(s) = S_n(3 ^ (-s))` on `𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]`. -/
theorem padicThreeSplit_orderZeta_solution (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (1 - (3 : ℂ) ^ (-s)) ^ 2 *
        Ideal.idealZeta (mainOrder ℚ_[3] (𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]) n) s =
      Polynomial.aeval ((3 : ℂ) ^ (-s)) (splitPoly 3 n) := by
  have h := split_orderZeta_solution ℚ_[3] n hs
  rwa [Padic.natCard_residueField 3, Nat.cast_ofNat] at h

/-- Rational form of the concrete split quadratic order zeta function on `𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]`. -/
theorem padicThreeSplit_orderZeta_eq_div (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (mainOrder ℚ_[3] (𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]) n) s =
      Polynomial.aeval ((3 : ℂ) ^ (-s)) (splitPoly 3 n) / (1 - (3 : ℂ) ^ (-s)) ^ 2 := by
  have h := split_orderZeta_eq_div ℚ_[3] n hs
  rwa [Padic.natCard_residueField 3, Nat.cast_ofNat] at h

/-- Concrete maximal-order zeta evaluation on `𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]`:
`ζ(s) = ((1 - 3 ^ (-s)) ^ 2)⁻¹`. -/
theorem padicThreeSplit_maximalOrder_orderZeta {s : ℂ} (hs : 0 < s.re) :
    Ideal.idealZeta (𝒪[ℚ_[3]] × 𝒪[ℚ_[3]]) s = ((1 - (3 : ℂ) ^ (-s)) ^ 2)⁻¹ := by
  have h := split_maximalOrder_orderZeta ℚ_[3] hs
  rw [splitEulerFactor_def, Padic.natCard_residueField 3, Nat.cast_ofNat] at h
  exact h

end TriadicEvaluations

end Papers.arxiv_2402_08007
