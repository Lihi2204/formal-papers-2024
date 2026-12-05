module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Gelfreich, A. Vieiro, "On exponentially
   accurate approximation of a near the identity map by an autonomous flow", arXiv:2411.03188,
   https://arxiv.org/abs/2411.03188v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03188.FlowTaylor

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Auxiliary Vector Field `Y_{m,\mu}` and Order-`m` Taylor Matching in `\mu`

This module formalizes the second half of the proof of Theorem 1 (`\label{Thm:alaNeishtadt}`,
`main.tex:221-256`) in V. Gelfreich and A. Vieiro, *"On exponentially accurate approximation of a
near the identity map by an autonomous flow"* (`arXiv:2411.03188`):

1. **Auxiliary vector field coefficients `a_k` and polynomial vector field `Y_{m,\mu}`
   (`auxCoeff`, `lieHomogJet`, `auxVectorField`)**:
   - `a_1 = f - \xi` and for `k \ge 2` (`main.tex:228-231`),
     `a_k = -\sum_{j=2}^k (j!)^{-1} \sum_{i_1 + \dots + i_j = k} L_{a_{i_1}} \cdots L_{a_{i_j}} \xi`
     recursively cancels higher-order flow terms,
   - `Y_{m,\mu}(x) = \sum_{k=1}^m \mu^k a_k(x)` (`main.tex:225-227`).
2. **Exact degree-`\le m` cancellation at `t = 1` (`iterLieDeriv_auxVectorField_eq_sum`,
   `taylorSum_one_auxVectorField_sub_familyMap`)**:
   - expanding `(L_{Y_{m,\mu}}^j \xi)(x)` as a finite polynomial in `\mu` of degree `\le j m`,
   - our recursive definition of `a_k` cancels all terms of order `\mu^2, \dots, \mu^m` in
     `\xi + Y_{m,\mu} + \sum_{j=2}^m \frac{1}{j!} L_{Y_{m,\mu}}^j \xi`, leaving
     `\xi + \mu a_1 + O(\mu^{m+1}) = f_\mu + O(\mu^{m+1})` (`main.tex:237-241`),
   - combining with the Taylor jet expansion `\label{Eq:PhiY}` (`main.tex:235`) yields
     `\Phi^1_{Y_{m,\mu}}(x) = f_\mu(x) + O(\mu^{m+1})` (`main.tex:239-240`).
3. **Iterate matching, `\hat{X}_{m,\mu}`, and Newton interpolation cancellation
   (`exists_norm_interpolatingVectorField_sub_auxVectorField_le`)**:
   - iterating `\Phi^1_{Y_{m,\mu}} = f_\mu + O(\mu^{m+1})` yields
     `\Phi^i_{Y_{m,\mu}} = f_\mu^{[i]} + O(\mu^{m+1})` for `0 \le i \le m` (`main.tex:242`),
   - hence `\hat{X}_{m,\mu} = X_{m,\mu} + O(\mu^{m+1})` (`main.tex:243-244`),
   - applying the Newton polynomial derivative identity
     (`interpolatingVectorField_on_taylorPoly`) to the degree-`m` Taylor polynomial in `t` of
     `\Phi^t_{Y_{m,\mu}}` at `t = 0, 1, \dots, m` yields
     `\hat{X}_{m,\mu} = Y_{m,\mu} + O(\mu^{m+1})` and therefore
     `X_{m,\mu} = Y_{m,\mu} + O(\mu^{m+1})` (`main.tex:245-250`).
4. **Time-one flow matching (`isLittleO_flowTimeOne_interpolatingVectorField_sub_familyMap`)**:
   by Grönwall flow stability (`norm_autonomousFlow_sub_autonomousFlow_le`),
   `X_{m,\mu} = Y_{m,\mu} + O(\mu^{m+1})` implies
   `\Phi^1_{X_{m,\mu}}(x_0) = \Phi^1_{Y_{m,\mu}}(x_0) + O(\mu^{m+1}) = f_\mu(x_0) + O(\mu^{m+1})`,
   and hence `\Phi^1_{X_{m,\mu}}(x_0) - f_\mu(x_0) = o(\|\mu\|^m)` as `\mu \to 0`
   (`main.tex:251-256`).

## Main declarations

- `Papers.arxiv_2411_03188.lieHomogJet`, `Papers.arxiv_2411_03188.auxCoeff`,
  `Papers.arxiv_2411_03188.auxVectorField`: homogeneous degree-`k` Lie jet
  `B(j, k) = \sum_{i_1 + \dots + i_j = k} L_{a_{i_1}} \cdots L_{a_{i_j}} \xi`,
  recursive vector field coefficients `a_k`, and auxiliary vector field `Y_{m,\mu}`.
- `Papers.arxiv_2411_03188.taylorSum_one_auxVectorField_sub_familyMap`: exact cancellation of
  `\mu^2, \dots, \mu^m` terms at `t = 1`.
- `Papers.arxiv_2411_03188.exists_norm_flowTimeOne_auxVectorField_sub_familyMap_le`:
  `\Phi^1_{Y_{m,\mu}}(x) = f_\mu(x) + O(\mu^{m+1})`.
- `Papers.arxiv_2411_03188.exists_norm_interpolatingVectorField_sub_auxVectorField_le`:
  `X_{m,\mu}(x) = Y_{m,\mu}(x) + O(\mu^{m+1})`.
- `Papers.arxiv_2411_03188.isLittleO_flowTimeOne_interpolatingVectorField_sub_familyMap`:
  `\Phi^1_{X_{m,\mu}}(x_0) - f_\mu(x_0) = o(\|\mu\|^m)` as `\mu \to 0`.

## Source correspondence

- `main.tex` (`arXiv:2411.03188`):
  - Lines 224–232: `lieHomogJet`, `auxCoeff`, `auxVectorField`.
  - Lines 233–241: `taylorSum_one_auxVectorField_sub_familyMap`,
    `exists_norm_flowTimeOne_auxVectorField_sub_familyMap_le`.
  - Lines 242–250: `exists_norm_interpolatingVectorField_sub_auxVectorField_le`.
  - Lines 251–256: `isLittleO_flowTimeOne_interpolatingVectorField_sub_familyMap`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Metric Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2411_03188

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ### 1. Recursive Construction of `a_k`, `B(j, k)`, and `Y_{m,\mu}` (`main.tex:224-232`) -/

/-- Given a sequence of vector fields `a : ℕ → E → E`, `lieHomogJet a j k` is the homogeneous
degree-`k` coefficient in `\mu` of `L_{\sum_{i \ge 1} \mu^i a_i}^j \xi`:
`lieHomogJet a 0 0 = id`, `lieHomogJet a 0 (k + 1) = 0`,
`lieHomogJet a 1 k = if k = 0 then 0 else a k`, and for `j \ge 1`,
`lieHomogJet a (j + 1) k x = \sum_{r=1}^{k-1} L_{a_r}(lieHomogJet a j (k - r))(x)`
(`main.tex:230-232`). -/
noncomputable def lieHomogJet (a : ℕ → E → E) : ℕ → ℕ → E → E
  | 0, 0 => id
  | 0, _ + 1 => fun _ ↦ 0
  | 1, 0 => fun _ ↦ 0
  | 1, k + 1 => a (k + 1)
  | j + 2, k => fun x ↦
      ∑ r ∈ Finset.Icc 1 (k - 1), lieDerivVec (a r) (lieHomogJet a (j + 1) (k - r)) x

@[simp, grind =]
theorem lieHomogJet_zero_zero (a : ℕ → E → E) (x : E) :
    lieHomogJet a 0 0 x = x := by
  rfl

@[simp, grind =]
theorem lieHomogJet_zero_succ (a : ℕ → E → E) (k : ℕ) (x : E) :
    lieHomogJet a 0 (k + 1) x = 0 := by
  rfl

@[grind =]
theorem lieHomogJet_one_zero (a : ℕ → E → E) (x : E) :
    lieHomogJet a 1 0 x = 0 := by
  rfl

@[simp, grind =]
theorem lieHomogJet_one_succ (a : ℕ → E → E) (k : ℕ) (x : E) :
    lieHomogJet a 1 (k + 1) x = a (k + 1) x := by
  rfl

theorem lieHomogJet_add_two (a : ℕ → E → E) (j k : ℕ) (x : E) :
    lieHomogJet a (j + 2) k x =
      ∑ r ∈ Finset.Icc 1 (k - 1), lieDerivVec (a r) (lieHomogJet a (j + 1) (k - r)) x := by
  rfl

@[simp, grind =]
theorem lieHomogJet_succ_zero (a : ℕ → E → E) (j : ℕ) (x : E) :
    lieHomogJet a (j + 1) 0 x = 0 := by
  rcases j with _ | j
  · rfl
  · simp [lieHomogJet_add_two]

/-- For `j \ge 1`, `lieHomogJet a j k` vanishes whenever `k < j`. -/
theorem lieHomogJet_eq_zero_of_lt (a : ℕ → E → E) :
    ∀ {j k : ℕ}, 1 ≤ j → k < j → ∀ x : E, lieHomogJet a j k x = 0
  | 0, _, hj, _, _ => by omega
  | 1, k, _, hkj, x => by
    obtain rfl : k = 0 := by omega
    rfl
  | j + 2, k, _, hkj, x => by
    rw [lieHomogJet_add_two]
    refine sum_eq_zero fun r hr ↦ ?_
    obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
    have hlt : k - r < j + 1 := by omega
    have hzero : lieHomogJet a (j + 1) (k - r) = fun _ ↦ 0 := by
      ext y
      exact lieHomogJet_eq_zero_of_lt a (by omega) hlt y
    rw [hzero, lieDerivVec_const_right]

/-- `lieHomogJet a j k` depends only on `a 1, \dots, a k`. -/
theorem lieHomogJet_congr_of_lt {a₁ a₂ : ℕ → E → E} :
    ∀ {j k : ℕ}, (∀ r ≤ k, 1 ≤ r → a₁ r = a₂ r) → lieHomogJet a₁ j k = lieHomogJet a₂ j k
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | 1, 0, _ => rfl
  | 1, k + 1, h => h (k + 1) le_rfl (by omega)
  | j + 2, k, h => by
    ext x
    rw [lieHomogJet_add_two, lieHomogJet_add_two]
    refine sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
    rw [h r (by omega) hr1,
      lieHomogJet_congr_of_lt (fun s hs hs1 ↦ h s (by omega) hs1)]

/-- For `j \ge 2`, `lieHomogJet a j k` depends only on strictly earlier indices
`1 \le r \le k - 1`. -/
theorem lieHomogJet_add_two_congr {a₁ a₂ : ℕ → E → E} (j k : ℕ)
    (h : ∀ r ≤ k - 1, 1 ≤ r → a₁ r = a₂ r) :
    lieHomogJet a₁ (j + 2) k = lieHomogJet a₂ (j + 2) k := by
  ext x
  rw [lieHomogJet_add_two, lieHomogJet_add_two]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
  rw [h r hrk hr1,
    lieHomogJet_congr_of_lt (fun s hs hs1 ↦ h s (by omega) hs1)]

/-- Prefix construction of `a_1, \dots, a_n` where `a_1(x) = f(x) - x` and for `k \ge 2`,
`a_k(x) = -\sum_{j=2}^k \frac{1}{j!} B(j, k)(x)` (`main.tex:228-231`). -/
private noncomputable def auxCoeffPrefix (f : E → E) : ℕ → ℕ → E → E
  | 0 => fun _ _ ↦ 0
  | 1 => fun r x ↦ if r = 1 then f x - x else 0
  | n + 2 =>
      let prev := auxCoeffPrefix f (n + 1)
      fun r x ↦
        if r = n + 2 then
          -∑ j ∈ Finset.Icc 2 (n + 2),
            (((j.factorial : ℂ)⁻¹) • lieHomogJet prev j (n + 2) x)
        else prev r x

/-- The `k`-th formal vector field coefficient `a_k(x)` in the expansion
`Y_{m,\mu}(x) = \sum_{k=1}^m \mu^k a_k(x)` (`main.tex:226-231`). -/
noncomputable def auxCoeff (f : E → E) (k : ℕ) (x : E) : E :=
  auxCoeffPrefix f k k x

private theorem auxCoeffPrefix_eq_of_le (f : E → E) :
    ∀ {n k : ℕ}, k ≤ n → auxCoeffPrefix f n k = auxCoeff f k
  | 0, k, hk => by
    obtain rfl : k = 0 := by omega
    rfl
  | 1, 0, _ => rfl
  | 1, 1, _ => rfl
  | n + 2, k, hk => by
    by_cases hkn : k = n + 2
    · subst hkn; rfl
    · ext x
      change (if k = n + 2 then _ else auxCoeffPrefix f (n + 1) k x) = _
      rw [ite_eq_right hkn, auxCoeffPrefix_eq_of_le f (by omega)]

@[simp, grind =]
theorem auxCoeff_zero (f : E → E) (x : E) :
    auxCoeff f 0 x = 0 := by
  rfl

@[simp, grind =]
theorem auxCoeff_one (f : E → E) (x : E) :
    auxCoeff f 1 x = f x - x := by
  rfl

/-- Recursive formula for `a_k` (`k \ge 2`, `main.tex:230`):
`a_k(x) = -\sum_{j=2}^k \frac{1}{j!} B(j, k)(x)`. -/
theorem auxCoeff_add_two (f : E → E) (n : ℕ) (x : E) :
    auxCoeff f (n + 2) x =
      -∑ j ∈ Finset.Icc 2 (n + 2),
        (((j.factorial : ℂ)⁻¹) • lieHomogJet (auxCoeff f) j (n + 2) x) := by
  change (if n + 2 = n + 2 then _ else _) = _
  rw [ite_eq_left rfl]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj2, _⟩ := Finset.mem_Icc.mp hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj2
  congr 1
  have hcongr :
      lieHomogJet (auxCoeffPrefix f (n + 1)) (i + 2) (n + 2) =
        lieHomogJet (auxCoeff f) (i + 2) (n + 2) :=
    lieHomogJet_add_two_congr i (n + 2) fun r hr _ ↦
      auxCoeffPrefix_eq_of_le f (by omega)
  exact congrFun hcongr x

/-- Cancellation identity for `2 \le k`:
`a_k(x) + \sum_{j=2}^k \frac{1}{j!} B(j, k)(x) = 0` (`main.tex:237-240`). -/
theorem auxCoeff_add_sum_lieHomogJet_eq_zero (f : E → E) {k : ℕ} (hk : 2 ≤ k) (x : E) :
    auxCoeff f k x +
      ∑ j ∈ Finset.Icc 2 k, (((j.factorial : ℂ)⁻¹) • lieHomogJet (auxCoeff f) j k x) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [auxCoeff_add_two, neg_add_cancel]

/-- Auxiliary vector field `Y_{m,\mu}(x) = \sum_{k=1}^m \mu^k a_k(x)` (`main.tex:225-227`). -/
noncomputable def auxVectorField (f : E → E) (m : ℕ) (μ : ℂ) (x : E) : E :=
  ∑ k ∈ Finset.Icc 1 m, (μ ^ k) • auxCoeff f k x

theorem auxVectorField_def (f : E → E) (m : ℕ) (μ : ℂ) (x : E) :
    auxVectorField f m μ x = ∑ k ∈ Finset.Icc 1 m, (μ ^ k) • auxCoeff f k x := by
  rfl

@[simp, grind =]
theorem auxVectorField_zero_mu (f : E → E) (m : ℕ) (x : E) :
    auxVectorField f m 0 x = 0 := by
  rw [auxVectorField_def]
  refine sum_eq_zero fun k hk ↦ ?_
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  rw [zero_pow (by omega), zero_smul]

/-- Truncated coefficient sequence `\tilde{a}_k = a_k` for `k \le m` and `0` for `k > m`. -/
noncomputable def truncAuxCoeff (f : E → E) (m k : ℕ) (x : E) : E :=
  if k ≤ m then auxCoeff f k x else 0

theorem truncAuxCoeff_def (f : E → E) (m k : ℕ) (x : E) :
    truncAuxCoeff f m k x = if k ≤ m then auxCoeff f k x else 0 := by
  rfl

@[simp, grind =]
theorem truncAuxCoeff_of_le (f : E → E) {m k : ℕ} (hk : k ≤ m) :
    truncAuxCoeff f m k = auxCoeff f k := by
  ext x
  rw [truncAuxCoeff_def, ite_eq_left hk]

@[simp, grind =]
theorem truncAuxCoeff_of_gt (f : E → E) {m k : ℕ} (hk : m < k) :
    truncAuxCoeff f m k = fun _ ↦ 0 := by
  ext x
  rw [truncAuxCoeff_def, ite_eq_right (not_le.mpr hk)]

@[simp, grind =]
theorem truncAuxCoeff_zero (f : E → E) (m : ℕ) (x : E) :
    truncAuxCoeff f m 0 x = 0 := by
  rw [truncAuxCoeff_def, ite_eq_left (Nat.zero_le m), auxCoeff_zero]

/-- For `k \le m`, `lieHomogJet (truncAuxCoeff f m) j k` coincides with
`lieHomogJet (auxCoeff f) j k`. -/
theorem lieHomogJet_truncAuxCoeff_eq_of_le (f : E → E) {m : ℕ} (j : ℕ) {k : ℕ} (hk : k ≤ m) :
    lieHomogJet (truncAuxCoeff f m) j k = lieHomogJet (auxCoeff f) j k :=
  lieHomogJet_congr_of_lt fun _ hr _ ↦ truncAuxCoeff_of_le f (hr.trans hk)

/-- `lieHomogJet (truncAuxCoeff f m) j k` vanishes whenever `k > j * m`. -/
theorem lieHomogJet_truncAuxCoeff_eq_zero_of_gt (f : E → E) (m : ℕ) :
    ∀ {j k : ℕ}, j * m < k → ∀ x : E, lieHomogJet (truncAuxCoeff f m) j k x = 0
  | 0, k, hjk, _ => by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rfl
  | 1, k, hjk, _ => by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [lieHomogJet_one_succ, truncAuxCoeff_of_gt f (by omega)]
  | j + 2, k, hjk, x => by
    rw [lieHomogJet_add_two]
    refine sum_eq_zero fun r hr ↦ ?_
    obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
    by_cases hrm : r ≤ m
    · have hgt : (j + 1) * m < k - r := by
        have h1 : (j + 2) * m = (j + 1) * m + m := by ring
        omega
      have hzero : lieHomogJet (truncAuxCoeff f m) (j + 1) (k - r) = fun _ ↦ 0 := by
        ext y
        exact lieHomogJet_truncAuxCoeff_eq_zero_of_gt f m hgt y
      rw [hzero, lieDerivVec_const_right]
    · rw [truncAuxCoeff_of_gt f (not_le.mp hrm), lieDerivVec_zero_left]

/-! ### 2. Complex Differentiability and Exact Polynomial Cancellation (`main.tex:233-241`) -/

section CompleteSpaceJet

variable [CompleteSpace E]

/-- If `a r` is complex differentiable on an open set `U ⊆ E` for all `1 \le r \le k`, then
`lieHomogJet a j k` is complex differentiable on `U`. -/
theorem differentiableOn_lieHomogJet {U : Set E} (hU : IsOpen U) {a : ℕ → E → E} :
    ∀ (j : ℕ) {k : ℕ}, (∀ r ≤ k, 1 ≤ r → DifferentiableOn ℂ (a r) U) →
      DifferentiableOn ℂ (lieHomogJet a j k) U
  | 0, 0, _ => differentiableOn_id
  | 0, _ + 1, _ => differentiableOn_const 0
  | 1, 0, _ => differentiableOn_const 0
  | 1, k + 1, ha => ha (k + 1) le_rfl (by omega)
  | j + 2, k, ha => by
    change DifferentiableOn ℂ
      (fun x ↦ ∑ r ∈ Finset.Icc 1 (k - 1),
        lieDerivVec (a r) (lieHomogJet a (j + 1) (k - r)) x) U
    refine DifferentiableOn.fun_sum fun r hr ↦ ?_
    obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
    exact differentiableOn_lieDerivVec hU (ha r (by omega) hr1)
      (differentiableOn_lieHomogJet hU (j + 1) fun s hs hs1 ↦ ha s (by omega) hs1)

/-- For `j \ge 2`, `lieHomogJet a j k` is complex differentiable on `U` as soon as `a r` is
complex differentiable on `U` for all `1 \le r \le k - 1`. -/
theorem differentiableOn_lieHomogJet_add_two {U : Set E} (hU : IsOpen U) {a : ℕ → E → E}
    (j k : ℕ) (ha : ∀ r ≤ k - 1, 1 ≤ r → DifferentiableOn ℂ (a r) U) :
    DifferentiableOn ℂ (lieHomogJet a (j + 2) k) U := by
  change DifferentiableOn ℂ
    (fun x ↦ ∑ r ∈ Finset.Icc 1 (k - 1),
      lieDerivVec (a r) (lieHomogJet a (j + 1) (k - r)) x) U
  refine DifferentiableOn.fun_sum fun r hr ↦ ?_
  obtain ⟨hr1, hrk⟩ := Finset.mem_Icc.mp hr
  exact differentiableOn_lieDerivVec hU (ha r hrk hr1)
    (differentiableOn_lieHomogJet hU (j + 1) fun s hs hs1 ↦ ha s (by omega) hs1)

/-- If `f` is complex differentiable on an open set `U ⊆ E`, then every coefficient `auxCoeff f k`
is complex differentiable on `U`. -/
theorem differentiableOn_auxCoeff {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : DifferentiableOn ℂ f U) (k : ℕ) :
    DifferentiableOn ℂ (auxCoeff f k) U := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | n
    · exact differentiableOn_const 0
    · exact hf.sub differentiableOn_id
    · have hfun : auxCoeff f (n + 2) =
          fun x ↦ -∑ j ∈ Finset.Icc 2 (n + 2),
            (((j.factorial : ℂ)⁻¹) • lieHomogJet (auxCoeff f) j (n + 2) x) := by
        ext x
        exact auxCoeff_add_two f n x
      rw [hfun]
      refine (DifferentiableOn.fun_sum fun j hj ↦ ?_).neg
      obtain ⟨hj2, _⟩ := Finset.mem_Icc.mp hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj2
      exact (differentiableOn_lieHomogJet_add_two hU i (n + 2)
        fun r hr _ ↦ ih r (by omega)).const_smul _

/-- If `f` is complex differentiable on an open set `U ⊆ E`, then `truncAuxCoeff f m k` is
complex differentiable on `U`. -/
theorem differentiableOn_truncAuxCoeff {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : DifferentiableOn ℂ f U) (m k : ℕ) :
    DifferentiableOn ℂ (truncAuxCoeff f m k) U := by
  by_cases hkm : k ≤ m
  · rw [truncAuxCoeff_of_le f hkm]
    exact differentiableOn_auxCoeff hU hf k
  · rw [truncAuxCoeff_of_gt f (not_le.mp hkm)]
    exact differentiableOn_const 0

/-- If `f` is complex differentiable on an open set `U ⊆ E`, then `auxVectorField f m μ` is
complex differentiable on `U` for every `\mu \in \mathbb{C}`. -/
theorem differentiableOn_auxVectorField {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : DifferentiableOn ℂ f U) (m : ℕ) (μ : ℂ) :
    DifferentiableOn ℂ (auxVectorField f m μ) U :=
  DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_auxCoeff hU hf k).const_smul (μ ^ k)

omit [CompleteSpace E] in
/-- For `j \ge 1` and `k \ge 1`, `lieHomogJet (truncAuxCoeff f m) (j + 1) k x` can be written as a
sum over `r \in \mathrm{Icc}\ 1\ m` rather than `r \in \mathrm{Icc}\ 1\ (k - 1)`. -/
private theorem lieHomogJet_truncAuxCoeff_succ_eq_sum_Icc (f : E → E) (m : ℕ)
    {j : ℕ} (hj : 1 ≤ j) (k : ℕ) (x : E) :
    lieHomogJet (truncAuxCoeff f m) (j + 1) k x =
      ∑ r ∈ Finset.Icc 1 m,
        lieDerivVec (auxCoeff f r) (lieHomogJet (truncAuxCoeff f m) j (k - r)) x := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [lieHomogJet_add_two]
  let M := max (k - 1) m
  have h1 :
      ∑ r ∈ Finset.Icc 1 (k - 1),
          lieDerivVec (truncAuxCoeff f m r)
            (lieHomogJet (truncAuxCoeff f m) (i + 1) (k - r)) x =
        ∑ r ∈ Finset.Icc 1 M,
          lieDerivVec (truncAuxCoeff f m r)
            (lieHomogJet (truncAuxCoeff f m) (i + 1) (k - r)) x := by
    refine sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun r hr hnot ↦ ?_
    obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
    have hgt : k - 1 < r := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hr1, not_lt.mp hle⟩)
    have hkr : k - r = 0 := by omega
    rw [hkr, show lieHomogJet (truncAuxCoeff f m) (i + 1) 0 = fun _ ↦ 0 from by
      ext y; exact lieHomogJet_succ_zero _ _ y, lieDerivVec_const_right]
  have h2 :
      ∑ r ∈ Finset.Icc 1 m,
          lieDerivVec (truncAuxCoeff f m r)
            (lieHomogJet (truncAuxCoeff f m) (i + 1) (k - r)) x =
        ∑ r ∈ Finset.Icc 1 M,
          lieDerivVec (truncAuxCoeff f m r)
            (lieHomogJet (truncAuxCoeff f m) (i + 1) (k - r)) x := by
    refine sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun r hr hnot ↦ ?_
    obtain ⟨hr1, _⟩ := Finset.mem_Icc.mp hr
    have hgt : m < r := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨hr1, not_lt.mp hle⟩)
    rw [truncAuxCoeff_of_gt f hgt, lieDerivVec_zero_left]
  rw [h1, ← h2]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨_, hrm⟩ := Finset.mem_Icc.mp hr
  rw [truncAuxCoeff_of_le f hrm]

/-- Polynomial expansion in `\mu` of the `j`-th iterated Lie derivative `(L_{Y_{m,\mu}}^j \xi)(x)`
for `j \ge 1`:
`(L_{Y_{m,\mu}}^j \xi)(x) = \sum_{k=1}^{j m} \mu^k B_m(j, k)(x)` (`main.tex:237-238`). -/
theorem iterLieDeriv_auxVectorField_eq_sum {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : DifferentiableOn ℂ f U) (m : ℕ) (μ : ℂ) :
    ∀ {j : ℕ}, 1 ≤ j → ∀ x ∈ U,
      iterLieDeriv (auxVectorField f m μ) j x =
        ∑ k ∈ Finset.Icc 1 (j * m),
          (μ ^ k) • lieHomogJet (truncAuxCoeff f m) j k x := by
  intro j hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction n with
  | zero =>
    intro x _
    rw [Nat.zero_add, iterLieDeriv_one, one_mul, auxVectorField_def]
    refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [lieHomogJet_one_succ, truncAuxCoeff_of_le f hkm]
  | succ n ih =>
    intro x hx
    have hfun_eq :
        iterLieDeriv (auxVectorField f m μ) (n + 1) =ᶠ[𝓝 x]
          fun y ↦ ∑ s ∈ Finset.Icc 1 ((n + 1) * m),
            (μ ^ s) • lieHomogJet (truncAuxCoeff f m) (n + 1) s y :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy ↦ ih (by omega) y hy
    rw [iterLieDeriv_succ, lieDerivVec_def, hfun_eq.fderiv_eq, ← lieDerivVec_def]
    have hdiff_jet : ∀ s : ℕ,
        DifferentiableAt ℂ (lieHomogJet (truncAuxCoeff f m) (n + 1) s) x :=
      fun s ↦ (differentiableOn_lieHomogJet hU (n + 1)
        fun r _ _ ↦ differentiableOn_truncAuxCoeff hU hf m r).differentiableAt (hU.mem_nhds hx)
    rw [lieDerivVec_sum_right _ _
      (fun s y ↦ (μ ^ s) • lieHomogJet (truncAuxCoeff f m) (n + 1) s y)
      (fun s _ ↦ (hdiff_jet s).const_smul (μ ^ s))]
    have h1 :
        ∑ s ∈ Finset.Icc 1 ((n + 1) * m),
            lieDerivVec (auxVectorField f m μ)
              (fun y ↦ (μ ^ s) • lieHomogJet (truncAuxCoeff f m) (n + 1) s y) x =
          ∑ r ∈ Finset.Icc 1 m, ∑ s ∈ Finset.Icc 1 ((n + 1) * m),
            (μ ^ (r + s)) •
              lieDerivVec (auxCoeff f r)
                (lieHomogJet (truncAuxCoeff f m) (n + 1) s) x := by
      have hpull :
          ∑ s ∈ Finset.Icc 1 ((n + 1) * m),
              lieDerivVec (auxVectorField f m μ)
                (fun y ↦ (μ ^ s) • lieHomogJet (truncAuxCoeff f m) (n + 1) s y) x =
            ∑ s ∈ Finset.Icc 1 ((n + 1) * m), ∑ r ∈ Finset.Icc 1 m,
              (μ ^ (r + s)) •
                lieDerivVec (auxCoeff f r)
                  (lieHomogJet (truncAuxCoeff f m) (n + 1) s) x := by
        refine sum_congr rfl fun s _ ↦ ?_
        rw [lieDerivVec_smul_right (μ ^ s) _ (hdiff_jet s),
          show auxVectorField f m μ = fun y ↦ ∑ r ∈ Finset.Icc 1 m, (μ ^ r) • auxCoeff f r y
            from rfl,
          lieDerivVec_sum_left, smul_sum]
        refine sum_congr rfl fun r _ ↦ ?_
        rw [lieDerivVec_smul_left, smul_smul, pow_add, mul_comm]
      rw [hpull, sum_comm]
    rw [h1]
    have h2 :
        ∑ k ∈ Finset.Icc 1 ((n + 1 + 1) * m),
            (μ ^ k) • lieHomogJet (truncAuxCoeff f m) (n + 1 + 1) k x =
          ∑ r ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 ((n + 1 + 1) * m),
            (μ ^ k) •
              lieDerivVec (auxCoeff f r)
                (lieHomogJet (truncAuxCoeff f m) (n + 1) (k - r)) x := by
      have hinner :
          ∑ k ∈ Finset.Icc 1 ((n + 1 + 1) * m),
              (μ ^ k) • lieHomogJet (truncAuxCoeff f m) (n + 1 + 1) k x =
            ∑ k ∈ Finset.Icc 1 ((n + 1 + 1) * m), ∑ r ∈ Finset.Icc 1 m,
              (μ ^ k) •
                lieDerivVec (auxCoeff f r)
                  (lieHomogJet (truncAuxCoeff f m) (n + 1) (k - r)) x := by
        refine sum_congr rfl fun k _ ↦ ?_
        rw [lieHomogJet_truncAuxCoeff_succ_eq_sum_Icc f m (by omega) k x, smul_sum]
      rw [hinner, sum_comm]
    rw [h2]
    refine sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
    have hsub_Icc :
        Finset.Icc (r + 1) (r + (n + 1) * m) ⊆ Finset.Icc 1 ((n + 1 + 1) * m) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
      have : (n + 1 + 1) * m = m + (n + 1) * m := by ring
      omega
    have htrim :
        ∑ k ∈ Finset.Icc 1 ((n + 1 + 1) * m),
            (μ ^ k) •
              lieDerivVec (auxCoeff f r)
                (lieHomogJet (truncAuxCoeff f m) (n + 1) (k - r)) x =
          ∑ k ∈ Finset.Icc (r + 1) (r + (n + 1) * m),
            (μ ^ k) •
              lieDerivVec (auxCoeff f r)
                (lieHomogJet (truncAuxCoeff f m) (n + 1) (k - r)) x := by
      symm
      refine sum_subset hsub_Icc fun k hk hnot ↦ ?_
      rw [Finset.mem_Icc, not_and_or] at hnot
      rcases hnot with hle | hgt
      · have hkr : k - r = 0 := by omega
        rw [hkr, show lieHomogJet (truncAuxCoeff f m) (n + 1) 0 = fun _ ↦ 0 from by
          ext y; exact lieHomogJet_succ_zero _ _ y, lieDerivVec_const_right, smul_zero]
      · have hkr : (n + 1) * m < k - r := by omega
        have hzero : lieHomogJet (truncAuxCoeff f m) (n + 1) (k - r) = fun _ ↦ 0 := by
          ext y
          exact lieHomogJet_truncAuxCoeff_eq_zero_of_gt f m hkr y
        rw [hzero, lieDerivVec_const_right, smul_zero]
    rw [htrim]
    refine sum_bij (fun s _ ↦ r + s) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro s₁ _ s₂ _ h
      omega
    · intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s _
      rw [Nat.add_sub_cancel_left]

/-- **Exact cancellation of `\mu^2, \dots, \mu^m` terms in the Taylor jet at `t = 1`
(`main.tex:237-241`)**:
for any `m \ge 1` and `x \in U`,
`\sum_{j=0}^m \frac{1}{j!} (L_{Y_{m,\mu}}^j \xi)(x) - f_\mu(x) =
  \sum_{j=2}^m \sum_{k=m+1}^{j m} ((j! : \mathbb{C})^{-1} \mu^k) \cdot B_m(j, k)(x)`. -/
theorem taylorSum_one_auxVectorField_sub_familyMap {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : DifferentiableOn ℂ f U) {m : ℕ} (hm : 1 ≤ m) (μ : ℂ) {x : E} (hx : x ∈ U) :
    (∑ j ∈ range (m + 1),
        (((1 ^ j / (j.factorial : ℝ) : ℝ) : ℂ) •
          iterLieDeriv (auxVectorField f m μ) j x)) -
      familyMap f μ x =
    ∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc (m + 1) (j * m),
      (((j.factorial : ℂ)⁻¹ * μ ^ k) •
        lieHomogJet (truncAuxCoeff f m) j k x) := by
  have hrange :
      ∑ j ∈ range (m + 1),
          (((1 ^ j / (j.factorial : ℝ) : ℝ) : ℂ) •
            iterLieDeriv (auxVectorField f m μ) j x) =
        x + auxVectorField f m μ x +
          ∑ j ∈ Finset.Icc 2 m,
            (((j.factorial : ℂ)⁻¹) • iterLieDeriv (auxVectorField f m μ) j x) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hsplit :
        range (m' + 1 + 1) = insert 0 (insert 1 (Finset.Icc 2 (m' + 1))) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
    simp only [Nat.factorial_zero, Nat.cast_one, one_pow, div_one, Complex.ofReal_one, one_smul,
      iterLieDeriv_zero, Nat.factorial_one, iterLieDeriv_one, add_assoc]
    congr 2
    refine sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp [one_div]
  rw [hrange, familyMap_eq_add_smul_sub]
  have hY_split :
      auxVectorField f m μ x =
        μ • (f x - x) + ∑ k ∈ Finset.Icc 2 m, (μ ^ k) • auxCoeff f k x := by
    rw [auxVectorField_def]
    have hIcc : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, sum_insert (by simp), pow_one, auxCoeff_one]
  rw [hY_split]
  have hsub :
      (x + (μ • (f x - x) + ∑ k ∈ Finset.Icc 2 m, (μ ^ k) • auxCoeff f k x) +
          ∑ j ∈ Finset.Icc 2 m,
            (((j.factorial : ℂ)⁻¹) • iterLieDeriv (auxVectorField f m μ) j x)) -
        (x + μ • (f x - x)) =
      ∑ k ∈ Finset.Icc 2 m, (μ ^ k) • auxCoeff f k x +
        ∑ j ∈ Finset.Icc 2 m,
          (((j.factorial : ℂ)⁻¹) • iterLieDeriv (auxVectorField f m μ) j x) := by
    abel
  rw [hsub]
  have hjet_split :
      ∑ j ∈ Finset.Icc 2 m,
          (((j.factorial : ℂ)⁻¹) • iterLieDeriv (auxVectorField f m μ) j x) =
        (∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc 2 m,
          ((μ ^ k) • (((j.factorial : ℂ)⁻¹) • lieHomogJet (auxCoeff f) j k x))) +
        ∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc (m + 1) (j * m),
          (((j.factorial : ℂ)⁻¹ * μ ^ k) • lieHomogJet (truncAuxCoeff f m) j k x) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj2, hjm⟩ := Finset.mem_Icc.mp hj
    rw [iterLieDeriv_auxVectorField_eq_sum hU hf m μ (by omega) x hx]
    have h1_zero : lieHomogJet (truncAuxCoeff f m) j 1 x = 0 :=
      lieHomogJet_eq_zero_of_lt _ (by omega) (by omega) x
    have hjm_ge : m ≤ j * m := by nlinarith
    have hpart :
        Finset.Icc 1 (j * m) =
          insert 1 (Finset.Icc 2 m ∪ Finset.Icc (m + 1) (j * m)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) (j * m)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      obtain ⟨_, h1⟩ := Finset.mem_Icc.mp hk1
      obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hk2
      omega
    rw [hpart, sum_insert (by simp; omega), h1_zero, smul_zero, zero_add,
      sum_union hdisj, smul_add, smul_sum, smul_sum]
    congr 1
    · refine sum_congr rfl fun k hk ↦ ?_
      obtain ⟨_, hkm⟩ := Finset.mem_Icc.mp hk
      rw [lieHomogJet_truncAuxCoeff_eq_of_le f j hkm, smul_comm]
    · refine sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul]
  rw [hjet_split, ← add_assoc]
  have hcancel :
      (∑ k ∈ Finset.Icc 2 m, (μ ^ k) • auxCoeff f k x) +
        (∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc 2 m,
          ((μ ^ k) • (((j.factorial : ℂ)⁻¹) • lieHomogJet (auxCoeff f) j k x))) = 0 := by
    rw [sum_comm (s := Finset.Icc 2 m) (t := Finset.Icc 2 m), ← sum_add_distrib]
    refine sum_eq_zero fun k hk ↦ ?_
    obtain ⟨hk2, hkm⟩ := Finset.mem_Icc.mp hk
    rw [← smul_sum, ← smul_add]
    have htrim_j :
        ∑ j ∈ Finset.Icc 2 m, (((j.factorial : ℂ)⁻¹) • lieHomogJet (auxCoeff f) j k x) =
          ∑ j ∈ Finset.Icc 2 k, (((j.factorial : ℂ)⁻¹) • lieHomogJet (auxCoeff f) j k x) := by
      symm
      refine sum_subset (Finset.Icc_subset_Icc_right hkm) fun j hj hnot ↦ ?_
      obtain ⟨hj2, _⟩ := Finset.mem_Icc.mp hj
      have hkj : k < j := by
        by_contra hle
        exact hnot (Finset.mem_Icc.mpr ⟨hj2, not_lt.mp hle⟩)
      rw [lieHomogJet_eq_zero_of_lt (auxCoeff f) (by omega) hkj x, smul_zero]
    rw [htrim_j, auxCoeff_add_sum_lieHomogJet_eq_zero f hk2 x, smul_zero]
  rw [hcancel, zero_add]

/-! ### 3. Time-One Matching for `Y_{m,\mu}` and `X_{m,\mu} = Y_{m,\mu} + O(\mu^{m+1})` -/

omit [CompleteSpace E] in
/-- If a sequence `P : ℕ → E` approximates the iterates `g^{[i]} x` within `δ` (`0 \le \delta`) for
all `0 \le i \le m`, then `interpolatingVectorField g m x` is within
`(\sum_{k=1}^m 2^k) \delta` of the Newton forward-difference combination of `P`. -/
theorem norm_interpolatingVectorField_sub_newtonSeq_le (g : E → E) (P : ℕ → E) (m : ℕ) (x : E)
    {δ : ℝ} (happrox : ∀ i ≤ m, ‖g^[i] x - P i‖ ≤ δ) :
    ‖interpolatingVectorField g m x -
        ∑ k ∈ Finset.Icc 1 m,
          (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) •
            ∑ i ∈ range (k + 1),
              (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) • P i))‖ ≤
      (∑ k ∈ Finset.Icc 1 m, (2 : ℝ) ^ k) * δ := by
  rw [interpolatingVectorField_def, ← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
  rw [finiteDiff_eq_sum_iterate_complex, ← smul_sub, ← sum_sub_distrib, norm_smul]
  have hcoeff_le : ‖(-1 : ℂ) ^ (k - 1) / (k : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast hk1) (by positivity)
  have hinner_le :
      ‖∑ i ∈ range (k + 1),
          (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) • g^[i] x -
            ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) • P i)‖ ≤
        (2 : ℝ) ^ k * δ := by
    have hbinom : ∑ i ∈ range (k + 1), (k.choose i : ℝ) = (2 : ℝ) ^ k := by
      exact_mod_cast Nat.sum_range_choose k
    rw [← hbinom, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← smul_sub, norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (happrox i (hik.trans hkm)) (by positivity)
  calc ‖(-1 : ℂ) ^ (k - 1) / (k : ℂ)‖ *
        ‖∑ i ∈ range (k + 1),
            (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) • g^[i] x -
              ((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) • P i)‖
      ≤ 1 * ((2 : ℝ) ^ k * δ) :=
        mul_le_mul hcoeff_le hinner_le (norm_nonneg _) zero_le_one
    _ = (2 : ℝ) ^ k * δ := one_mul _

omit [NormedSpace ℂ E] [CompleteSpace E] in
private theorem continuousAt_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → E → ℝ) (x₀ : E) (hg : ∀ i ∈ s, ContinuousAt (g i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [sum_empty] using continuousAt_const
  | @insert a s ha ih =>
    have h1 : ContinuousAt (g a) x₀ := hg a (Finset.mem_insert_self a s)
    have h2 : ContinuousAt (fun x ↦ ∑ i ∈ s, g i x) x₀ :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have h3 : ContinuousAt (fun x ↦ g a x + ∑ i ∈ s, g i x) x₀ := h1.add h2
    simpa only [sum_insert ha] using h3

/-- Local uniform bounds on `f - id`, `auxCoeff f k`, `lieHomogJet (truncAuxCoeff f m) j k`,
`auxVectorField f m μ`, and the `t = 1` Taylor cancellation remainder in a ball around
`x₀ \in U`. -/
private theorem exists_local_jet_bounds {U : Set E} (hU : IsOpen U) {f : E → E}
    (hf : DifferentiableOn ℂ f U) {m : ℕ} (hm : 1 ≤ m) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ R > (0 : ℝ), ∃ C₀ ≥ (1 : ℝ), ball x₀ R ⊆ U ∧
      (∀ x ∈ ball x₀ R, ‖f x - x‖ ≤ C₀) ∧
      (∀ x ∈ ball x₀ R, ∀ μ : ℂ, ‖μ‖ ≤ 1 → ‖auxVectorField f m μ x‖ ≤ C₀ * ‖μ‖) ∧
      (∀ x ∈ ball x₀ R, ∀ μ : ℂ, ‖μ‖ ≤ 1 →
        ‖(∑ j ∈ range (m + 1),
            (((1 ^ j / (j.factorial : ℝ) : ℝ) : ℂ) •
              iterLieDeriv (auxVectorField f m μ) j x)) -
          familyMap f μ x‖ ≤ C₀ * ‖μ‖ ^ (m + 1)) := by
  let env : E → ℝ := fun x ↦
    1 + ‖f x - x‖ + (∑ k ∈ Finset.Icc 1 m, ‖auxCoeff f k x‖) +
      ∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc (m + 1) (j * m),
        ‖lieHomogJet (truncAuxCoeff f m) j k x‖
  have hnhds : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀
  have henv_cont : ContinuousAt env x₀ := by
    refine (((continuousAt_const.add
      ((hf.sub differentiableOn_id).continuousOn.continuousAt hnhds).norm).add
      (continuousAt_finset_sum _ _ x₀ fun k _ ↦
        ((differentiableOn_auxCoeff hU hf k).continuousOn.continuousAt hnhds).norm)).add
      (continuousAt_finset_sum _ _ x₀ fun j _ ↦
        continuousAt_finset_sum _ _ x₀ fun k _ ↦
          ((differentiableOn_lieHomogJet hU j
            fun r _ _ ↦ differentiableOn_truncAuxCoeff hU hf m r).continuousOn.continuousAt
              hnhds).norm))
  obtain ⟨r₁, hr₁, hball₁⟩ := isOpen_iff.mp hU x₀ hx₀
  obtain ⟨r₂, hr₂, hbound₂⟩ := Metric.continuousAt_iff.mp henv_cont 1 zero_lt_one
  let R : ℝ := min r₁ r₂
  have hR_pos : 0 < R := lt_min hr₁ hr₂
  have hball_U : ball x₀ R ⊆ U := (ball_subset_ball (min_le_left r₁ r₂)).trans hball₁
  let C₀ : ℝ := env x₀ + 1
  have h1_le_env : ∀ x : E, 1 ≤ env x := fun x ↦ by
    have h1 : 0 ≤ ‖f x - x‖ := norm_nonneg _
    have h2 : 0 ≤ ∑ k ∈ Finset.Icc 1 m, ‖auxCoeff f k x‖ :=
      sum_nonneg fun _ _ ↦ norm_nonneg _
    have h3 : 0 ≤ ∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc (m + 1) (j * m),
        ‖lieHomogJet (truncAuxCoeff f m) j k x‖ :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [env]
    linarith
  have hC₀_ge : 1 ≤ C₀ := by
    have := h1_le_env x₀
    dsimp [C₀]
    linarith
  have henv_le : ∀ x ∈ ball x₀ R, env x ≤ C₀ := fun x hx ↦ by
    have hx₂ : dist x x₀ < r₂ := (mem_ball.mp hx).trans_le (min_le_right r₁ r₂)
    have hd := hbound₂ hx₂
    rw [Real.dist_eq, abs_lt] at hd
    dsimp [C₀]
    linarith
  refine ⟨R, hR_pos, C₀, hC₀_ge, hball_U, ?_, ?_, ?_⟩
  · intro x hx
    have hle := henv_le x hx
    have h2 : 0 ≤ ∑ k ∈ Finset.Icc 1 m, ‖auxCoeff f k x‖ :=
      sum_nonneg fun _ _ ↦ norm_nonneg _
    have h3 : 0 ≤ ∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc (m + 1) (j * m),
        ‖lieHomogJet (truncAuxCoeff f m) j k x‖ :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [env] at hle
    linarith
  · intro x hx μ hμ
    have hle := henv_le x hx
    have h1 : 0 ≤ ‖f x - x‖ := norm_nonneg _
    have h3 : 0 ≤ ∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc (m + 1) (j * m),
        ‖lieHomogJet (truncAuxCoeff f m) j k x‖ :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsum_a : ∑ k ∈ Finset.Icc 1 m, ‖auxCoeff f k x‖ ≤ C₀ := by
      dsimp [env] at hle
      linarith
    rw [auxVectorField_def]
    calc ‖∑ k ∈ Finset.Icc 1 m, (μ ^ k) • auxCoeff f k x‖
        ≤ ∑ k ∈ Finset.Icc 1 m, ‖(μ ^ k) • auxCoeff f k x‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 m, ‖μ‖ * ‖auxCoeff f k x‖ := by
          refine sum_le_sum fun k hk ↦ ?_
          obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
          rw [norm_smul, norm_pow]
          have hpow : ‖μ‖ ^ k ≤ ‖μ‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg μ) hμ hk1
          rw [pow_one] at hpow
          exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (∑ k ∈ Finset.Icc 1 m, ‖auxCoeff f k x‖) * ‖μ‖ := by
          rw [← mul_sum, mul_comm]
      _ ≤ C₀ * ‖μ‖ := mul_le_mul_of_nonneg_right hsum_a (norm_nonneg μ)
  · intro x hx μ hμ
    have hle := henv_le x hx
    have h1 : 0 ≤ ‖f x - x‖ := norm_nonneg _
    have h2 : 0 ≤ ∑ k ∈ Finset.Icc 1 m, ‖auxCoeff f k x‖ :=
      sum_nonneg fun _ _ ↦ norm_nonneg _
    have hsum_B :
        ∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc (m + 1) (j * m),
            ‖lieHomogJet (truncAuxCoeff f m) j k x‖ ≤ C₀ := by
      dsimp [env] at hle
      linarith
    rw [taylorSum_one_auxVectorField_sub_familyMap hU hf hm μ (hball_U hx)]
    calc ‖∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc (m + 1) (j * m),
            (((j.factorial : ℂ)⁻¹ * μ ^ k) • lieHomogJet (truncAuxCoeff f m) j k x)‖
        ≤ ∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc (m + 1) (j * m),
            ‖(((j.factorial : ℂ)⁻¹ * μ ^ k) • lieHomogJet (truncAuxCoeff f m) j k x)‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ norm_sum_le _ _)
      _ ≤ ∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc (m + 1) (j * m),
            ‖μ‖ ^ (m + 1) * ‖lieHomogJet (truncAuxCoeff f m) j k x‖ := by
          refine sum_le_sum fun j _ ↦ sum_le_sum fun k hk ↦ ?_
          obtain ⟨hk_ge, _⟩ := Finset.mem_Icc.mp hk
          rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
          have hfac_le : ((j.factorial : ℝ))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos j)
          have hpow_le : ‖μ‖ ^ k ≤ ‖μ‖ ^ (m + 1) :=
            pow_le_pow_of_le_one (norm_nonneg μ) hμ hk_ge
          have hprod : ((j.factorial : ℝ))⁻¹ * ‖μ‖ ^ k ≤ 1 * ‖μ‖ ^ (m + 1) :=
            mul_le_mul hfac_le hpow_le (by positivity) zero_le_one
          rw [one_mul] at hprod
          exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = (∑ j ∈ Finset.Icc 2 m, ∑ k ∈ Finset.Icc (m + 1) (j * m),
            ‖lieHomogJet (truncAuxCoeff f m) j k x‖) * ‖μ‖ ^ (m + 1) := by
          simp_rw [← mul_sum, mul_comm (‖μ‖ ^ (m + 1))]
      _ ≤ C₀ * ‖μ‖ ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hsum_B (by positivity)

/-- Combined local existence, Taylor jet remainder bound on `[0, m]`, and time-one matching bound
`\Phi^1_{Y_{m,\mu}}(x) = f_\mu(x) + O(\mu^{m+1})` on a neighborhood of `x₀ \in U`. -/
private theorem exists_local_auxVectorField_taylor_and_flowTimeOne_bounds
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : DifferentiableOn ℂ f U)
    {m : ℕ} (hm : 1 ≤ m) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ R > (0 : ℝ), ∃ r_μ > (0 : ℝ), ∃ C₀ ≥ (1 : ℝ), ∃ C_Tay ≥ (0 : ℝ),
      r_μ ≤ 1 ∧ ball x₀ R ⊆ U ∧
      (∀ x ∈ ball x₀ R, ‖f x - x‖ ≤ C₀) ∧
      (∀ x ∈ ball x₀ R, ∀ μ ∈ ball (0 : ℂ) r_μ, ‖auxVectorField f m μ x‖ ≤ C₀ * ‖μ‖) ∧
      (∀ x ∈ ball x₀ (R / 2), ∀ μ ∈ ball (0 : ℂ) r_μ,
        ODE.IsLocalForwardODESol (auxVectorField f m μ) (ball x₀ R) x (m : ℝ)
          (fun s ↦ autonomousFlow (auxVectorField f m μ) s x) ∧
        (∀ t ∈ Icc (0 : ℝ) (m : ℝ),
          ‖autonomousFlow (auxVectorField f m μ) t x -
              ∑ j ∈ range (m + 1),
                (((t ^ j / (j.factorial : ℝ) : ℝ) : ℂ) •
                  iterLieDeriv (auxVectorField f m μ) j x)‖ ≤
            C_Tay * ‖μ‖ ^ (m + 1)) ∧
        ‖flowTimeOne (auxVectorField f m μ) x - familyMap f μ x‖ ≤
          (C_Tay + C₀) * ‖μ‖ ^ (m + 1) ∧
        ‖flowTimeOne (auxVectorField f m μ) x - x‖ ≤ C₀ * ‖μ‖ ∧
        ‖familyMap f μ x - x‖ ≤ C₀ * ‖μ‖) := by
  obtain ⟨R, hR_pos, C₀, hC₀_ge, hball_U, hf_le, hY_le, hcancel_le⟩ :=
    exists_local_jet_bounds hU hf hm hx₀
  let σ : ℝ := R / (4 * ((m : ℝ) + 1))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  let r_μ : ℝ := min 1 (R / (8 * C₀ * (m : ℝ)))
  have hr_μ_pos : 0 < r_μ := lt_min zero_lt_one (by positivity)
  have hr_μ_le_one : r_μ ≤ 1 := min_le_left _ _
  let C_Tay : ℝ :=
    C₀ * (2 * C₀ / σ) ^ m * (m : ℝ) ^ (m + 1) / (m.factorial : ℝ)
  have hC_Tay_nonneg : 0 ≤ C_Tay := by dsimp [C_Tay]; positivity
  refine ⟨R, hR_pos, r_μ, hr_μ_pos, C₀, hC₀_ge, C_Tay, hC_Tay_nonneg,
    hr_μ_le_one, hball_U, hf_le,
    fun x hx μ hμ ↦ hY_le x hx μ ((mem_ball_zero_iff.mp hμ).le.trans hr_μ_le_one),
    fun x hx μ hμ ↦ ?_⟩
  have hμ_lt : ‖μ‖ < r_μ := mem_ball_zero_iff.mp hμ
  have hμ_le_one : ‖μ‖ ≤ 1 := hμ_lt.le.trans hr_μ_le_one
  have hball_x_sub : ball x (R / 2) ⊆ ball x₀ R := fun y hy ↦ by
    rw [mem_ball] at hx hy ⊢
    calc dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
      _ < R / 2 + R / 2 := add_lt_add hy hx
      _ = R := add_halves R
  have hball_x4_sub : ball x (R / 4) ⊆ ball x₀ R :=
    (ball_subset_ball (by linarith)).trans hball_x_sub
  have hMt_lt : (C₀ * ‖μ‖) * (m : ℝ) < R / 4 := by
    have hlt2 : ‖μ‖ < R / (8 * C₀ * (m : ℝ)) := hμ_lt.trans_le (min_le_right _ _)
    have hden_pos : 0 < 8 * C₀ * (m : ℝ) := by positivity
    have hmul := (lt_div_iff₀ hden_pos).mp hlt2
    linarith
  have hY_diff : DifferentiableOn ℂ (auxVectorField f m μ) (ball x₀ R) :=
    (differentiableOn_auxVectorField hU hf m μ).mono hball_U
  have hsol_m := autonomousFlow_isLocalForwardODESol hY_diff (by positivity)
    (by positivity : (0 : ℝ) ≤ (m : ℝ)) hball_x4_sub
    (fun y hy ↦ hY_le y (hball_x4_sub hy) μ hμ_le_one) hMt_lt
  have hR4_sub : ball x (R / 4) ⊆ ball x (R / 2 - ((m + 1 - 1 : ℕ) : ℝ) * σ) := by
    apply ball_subset_ball
    rw [Nat.add_sub_cancel]
    have h1 : (m : ℝ) * σ < R / 4 := by
      dsimp [σ]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hm_σ_lt : ((m + 1 - 1 : ℕ) : ℝ) * σ < R / 2 := by
    rw [Nat.add_sub_cancel]
    have h1 : (m : ℝ) * σ < R / 4 := by
      dsimp [σ]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hlie_bound : ∀ y ∈ ball x (R / 4),
      ‖iterLieDeriv (auxVectorField f m μ) (m + 1) y‖ ≤
        (C₀ * ‖μ‖) * (2 * (C₀ * ‖μ‖) / σ) ^ m := by
    intro y hy
    have hca := norm_iterLieDeriv_le_of_ball isOpen_ball (hY_diff.mono hball_x_sub)
      (by positivity : 0 ≤ C₀ * ‖μ‖) hσ_pos Subset.rfl
      (fun z hz ↦ hY_le z (hball_x_sub hz) μ hμ_le_one) (m + 1) (by omega) hm_σ_lt
      y (hR4_sub hy)
    simpa only [Nat.add_sub_cancel] using hca
  have hTay : ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      ‖autonomousFlow (auxVectorField f m μ) t x -
          ∑ j ∈ range (m + 1),
            (((t ^ j / (j.factorial : ℝ) : ℝ) : ℂ) •
              iterLieDeriv (auxVectorField f m μ) j x)‖ ≤
        C_Tay * ‖μ‖ ^ (m + 1) := by
    intro t ht
    have hsol_t : ODE.IsLocalForwardODESol (auxVectorField f m μ) (ball x₀ R) x t
        (fun s ↦ autonomousFlow (auxVectorField f m μ) s x) :=
      hsol_m.2.1.restrict_Icc ht.1 ht.2
    have hstep := norm_autonomousFlow_sub_taylorSum_le isOpen_ball hY_diff ht.1 hsol_t m
      (fun s hs ↦ hlie_bound _ (hsol_m.1.mem_domain ⟨hs.1, hs.2.trans ht.2⟩))
    have hpow_t : t ^ (m + 1) ≤ (m : ℝ) ^ (m + 1) :=
      pow_le_pow_left₀ ht.1 ht.2 (m + 1)
    have halg :
        ((C₀ * ‖μ‖) * (2 * (C₀ * ‖μ‖) / σ) ^ m) * (m : ℝ) ^ (m + 1) / (m.factorial : ℝ) =
          C_Tay * ‖μ‖ ^ (m + 1) := by
      dsimp [C_Tay]
      have : (2 * (C₀ * ‖μ‖) / σ) ^ m = (2 * C₀ / σ) ^ m * ‖μ‖ ^ m := by
        rw [← mul_pow]
        congr 1
        ring
      rw [this, pow_succ']
      ring
    calc ‖autonomousFlow (auxVectorField f m μ) t x -
            ∑ j ∈ range (m + 1),
              (((t ^ j / (j.factorial : ℝ) : ℝ) : ℂ) •
                iterLieDeriv (auxVectorField f m μ) j x)‖
        ≤ ((C₀ * ‖μ‖) * (2 * (C₀ * ‖μ‖) / σ) ^ m) * t ^ (m + 1) / (m.factorial : ℝ) := hstep
      _ ≤ ((C₀ * ‖μ‖) * (2 * (C₀ * ‖μ‖) / σ) ^ m) * (m : ℝ) ^ (m + 1) / (m.factorial : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hpow_t (by positivity)
      _ = C_Tay * ‖μ‖ ^ (m + 1) := halg
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) (m : ℝ) := ⟨zero_le_one, by exact_mod_cast hm⟩
  have hPhi1 :
      ‖flowTimeOne (auxVectorField f m μ) x - familyMap f μ x‖ ≤
        (C_Tay + C₀) * ‖μ‖ ^ (m + 1) := by
    rw [flowTimeOne_def]
    let S := ∑ j ∈ range (m + 1),
      (((1 ^ j / (j.factorial : ℝ) : ℝ) : ℂ) •
        iterLieDeriv (auxVectorField f m μ) j x)
    calc ‖autonomousFlow (auxVectorField f m μ) 1 x - familyMap f μ x‖
        = ‖(autonomousFlow (auxVectorField f m μ) 1 x - S) + (S - familyMap f μ x)‖ := by
          abel_nf
      _ ≤ ‖autonomousFlow (auxVectorField f m μ) 1 x - S‖ + ‖S - familyMap f μ x‖ :=
          norm_add_le _ _
      _ ≤ C_Tay * ‖μ‖ ^ (m + 1) + C₀ * ‖μ‖ ^ (m + 1) :=
          add_le_add (hTay 1 h1_mem)
            (hcancel_le x (hball_x_sub (mem_ball_self (half_pos hR_pos))) μ hμ_le_one)
      _ = (C_Tay + C₀) * ‖μ‖ ^ (m + 1) := by ring
  have hdisp_Phi : ‖flowTimeOne (auxVectorField f m μ) x - x‖ ≤ C₀ * ‖μ‖ := by
    rw [flowTimeOne_def]
    simpa only [mul_one] using hsol_m.2.2 1 h1_mem
  have hdisp_f : ‖familyMap f μ x - x‖ ≤ C₀ * ‖μ‖ := by
    rw [familyMap_sub_self, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hf_le x (hball_x_sub (mem_ball_self (half_pos hR_pos)))) (norm_nonneg μ)
  exact ⟨hsol_m.2.1, hTay, hPhi1, hdisp_Phi, hdisp_f⟩

/-- **Order-`(m + 1)` time-one matching for the auxiliary vector field `Y_{m,\mu}`
(`main.tex:239-240`)**:
for any `x₀ \in U` (`U` open, `f` complex differentiable on `U`, `m \ge 1`), there exist
`r_x > 0`, `r_μ > 0`, and `C \ge 0` such that for all `x \in \mathrm{ball}\ x_0\ r_x` and
`\mu \in \mathrm{ball}\ 0\ r_\mu`,
`\|\Phi^1_{Y_{m,\mu}}(x) - f_\mu(x)\| \le C \|\mu\|^{m+1}`. -/
theorem exists_norm_flowTimeOne_auxVectorField_sub_familyMap_le
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : DifferentiableOn ℂ f U)
    {m : ℕ} (hm : 1 ≤ m) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r_x > (0 : ℝ), ∃ r_μ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ball x₀ r_x ⊆ U ∧
      ∀ x ∈ ball x₀ r_x, ∀ μ ∈ ball (0 : ℂ) r_μ,
        ‖flowTimeOne (auxVectorField f m μ) x - familyMap f μ x‖ ≤
          C * ‖μ‖ ^ (m + 1) := by
  obtain ⟨R, hR_pos, r_μ, hr_μ_pos, C₀, hC₀_ge, C_Tay, hC_Tay_nonneg,
    _, hball_U, _, _, hlocal⟩ :=
    exists_local_auxVectorField_taylor_and_flowTimeOne_bounds hU hf hm hx₀
  refine ⟨R / 2, half_pos hR_pos, r_μ, hr_μ_pos, C_Tay + C₀, by linarith,
    (ball_subset_ball (half_le_self hR_pos.le)).trans hball_U,
    fun x hx μ hμ ↦ (hlocal x hx μ hμ).2.2.1⟩

/-- **Order-`(m + 1)` agreement between the interpolating vector field `X_{m,\mu}` and the
auxiliary polynomial vector field `Y_{m,\mu}` (`main.tex:242-250`)**:
for any `x₀ \in U` (`U` open, `f` complex differentiable on `U`, `m \ge 1`), there exist
`r_x > 0`, `r_μ > 0`, and `C \ge 0` such that for all `x \in \mathrm{ball}\ x_0\ r_x` and
`\mu \in \mathrm{ball}\ 0\ r_\mu`,
`\|X_{m,\mu}(x) - Y_{m,\mu}(x)\| \le C \|\mu\|^{m+1}`. -/
theorem exists_norm_interpolatingVectorField_sub_auxVectorField_le
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : DifferentiableOn ℂ f U)
    {m : ℕ} (hm : 1 ≤ m) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r_x > (0 : ℝ), ∃ r_μ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ball x₀ r_x ⊆ U ∧
      ∀ x ∈ ball x₀ r_x, ∀ μ ∈ ball (0 : ℂ) r_μ,
        ‖interpolatingVectorField (familyMap f μ) m x - auxVectorField f m μ x‖ ≤
          C * ‖μ‖ ^ (m + 1) := by
  obtain ⟨R, hR_pos, r_μ₀, hr_μ₀_pos, C₀, hC₀_ge, C_Tay, hC_Tay_nonneg,
    hr_μ₀_le_one, hball_U, hf_le, _, hlocal⟩ :=
    exists_local_auxVectorField_taylor_and_flowTimeOne_bounds hU hf hm hx₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hR4_lt_R : R / 4 < R := by linarith
  have hg_diff : DifferentiableOn ℂ (fun y ↦ f y - y) (ball x₀ R) :=
    (hf.mono hball_U).sub differentiableOn_id
  have hlip_g := lipschitzOnWith_closedBall_of_differentiableOn_ball
    (by linarith : (0 : ℝ) ≤ C₀) hR4_lt_R hg_diff hf_le
  let L_g : ℝ := 2 * C₀ / ((R - R / 4) / 2)
  have hL_g_nonneg : 0 ≤ L_g := by dsimp [L_g]; positivity
  have hlip_fμ : ∀ μ : ℂ, ‖μ‖ ≤ 1 →
      ∀ y ∈ closedBall x₀ (R / 4), ∀ z ∈ closedBall x₀ (R / 4),
        ‖familyMap f μ y - familyMap f μ z‖ ≤ (1 + L_g) * ‖y - z‖ := by
    intro μ hμ y hy z hz
    have hd := hlip_g.dist_le_mul y hy z hz
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL_g_nonneg] at hd
    have hdecomp :
        familyMap f μ y - familyMap f μ z = (y - z) + μ • ((f y - y) - (f z - z)) := by
      rw [familyMap_eq_add_smul_sub, familyMap_eq_add_smul_sub,
        smul_sub μ (f y - y) (f z - z)]
      abel
    rw [hdecomp]
    calc ‖(y - z) + μ • ((f y - y) - (f z - z))‖
        ≤ ‖y - z‖ + ‖μ • ((f y - y) - (f z - z))‖ := norm_add_le _ _
      _ = ‖y - z‖ + ‖μ‖ * ‖(f y - y) - (f z - z)‖ := by rw [norm_smul]
      _ ≤ ‖y - z‖ + 1 * (L_g * ‖y - z‖) :=
          add_le_add le_rfl (mul_le_mul hμ hd (norm_nonneg _) zero_le_one)
      _ = (1 + L_g) * ‖y - z‖ := by ring
  let r_μ : ℝ := min r_μ₀ (R / (8 * C₀ * (m : ℝ)))
  have hr_μ_pos : 0 < r_μ := lt_min hr_μ₀_pos (by positivity)
  let S₂ : ℝ := ∑ k ∈ Finset.Icc 1 m, (2 : ℝ) ^ k
  have hS₂_nonneg : 0 ≤ S₂ := sum_nonneg fun _ _ ↦ by positivity
  let C_iter : ℝ := (2 + L_g) ^ m * (C_Tay + C₀)
  let C_tot : ℝ := S₂ * C_iter + S₂ * C_Tay
  have hC_tot_nonneg : 0 ≤ C_tot := by dsimp [C_tot, C_iter]; positivity
  refine ⟨R / 8, by positivity, r_μ, hr_μ_pos, C_tot, hC_tot_nonneg,
    (ball_subset_ball (by linarith)).trans hball_U, fun x hx μ hμ ↦ ?_⟩
  have hμ_mem₀ : μ ∈ ball (0 : ℂ) r_μ₀ :=
    ball_subset_ball (min_le_left _ _) hμ
  have hμ_le_one : ‖μ‖ ≤ 1 :=
    (mem_ball_zero_iff.mp hμ_mem₀).le.trans hr_μ₀_le_one
  have hμ_lt_R8 : (m : ℝ) * (C₀ * ‖μ‖) < R / 8 := by
    have hlt : ‖μ‖ < R / (8 * C₀ * (m : ℝ)) :=
      (mem_ball_zero_iff.mp hμ).trans_le (min_le_right _ _)
    have hden_pos : 0 < 8 * C₀ * (m : ℝ) := by positivity
    have hmul := (lt_div_iff₀ hden_pos).mp hlt
    linarith
  have hcb_sub_R2 : closedBall x₀ (R / 4) ⊆ ball x₀ (R / 2) :=
    closedBall_subset_ball (by linarith)
  let Φ_μ : E → E := flowTimeOne (auxVectorField f m μ)
  have hiter : ∀ i ≤ m,
      ‖(familyMap f μ)^[i] x - x₀‖ ≤ R / 8 + (i : ℝ) * (C₀ * ‖μ‖) ∧
      ‖Φ_μ^[i] x - x₀‖ ≤ R / 8 + (i : ℝ) * (C₀ * ‖μ‖) ∧
      (familyMap f μ)^[i] x ∈ closedBall x₀ (R / 4) ∧
      Φ_μ^[i] x ∈ closedBall x₀ (R / 4) ∧
      ‖(familyMap f μ)^[i] x - Φ_μ^[i] x‖ ≤
        ((2 + L_g) ^ i * (C_Tay + C₀)) * ‖μ‖ ^ (m + 1) := by
    intro i
    induction i with
    | zero =>
      intro _
      have hx_norm : ‖x - x₀‖ < R / 8 := by simpa [dist_eq_norm] using mem_ball.mp hx
      have hx_cb : x ∈ closedBall x₀ (R / 4) := by
        rw [mem_closedBall, dist_eq_norm]
        linarith
      refine ⟨by simpa using hx_norm.le, by simpa using hx_norm.le,
        by simpa using hx_cb, by simpa using hx_cb, ?_⟩
      simp only [Function.iterate_zero_apply, sub_self, norm_zero]
      positivity
    | succ i ih =>
      intro him
      obtain ⟨hf_i_norm, hΦ_i_norm, hf_i_cb, hΦ_i_cb, hdiff_i⟩ := ih (by omega)
      have hf_i_R2 : (familyMap f μ)^[i] x ∈ ball x₀ (R / 2) := hcb_sub_R2 hf_i_cb
      have hΦ_i_R2 : Φ_μ^[i] x ∈ ball x₀ (R / 2) := hcb_sub_R2 hΦ_i_cb
      have hstep_f : ‖familyMap f μ ((familyMap f μ)^[i] x) - (familyMap f μ)^[i] x‖ ≤
          C₀ * ‖μ‖ := (hlocal _ hf_i_R2 μ hμ_mem₀).2.2.2.2
      have hstep_Φ : ‖Φ_μ (Φ_μ^[i] x) - Φ_μ^[i] x‖ ≤ C₀ * ‖μ‖ :=
        (hlocal _ hΦ_i_R2 μ hμ_mem₀).2.2.2.1
      have hi1_le : (i + 1 : ℝ) * (C₀ * ‖μ‖) ≤ (m : ℝ) * (C₀ * ‖μ‖) := by
        have : ((i + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast him
        push_cast at this
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have hf_succ_norm :
          ‖(familyMap f μ)^[i + 1] x - x₀‖ ≤ R / 8 + ((i + 1 : ℕ) : ℝ) * (C₀ * ‖μ‖) := by
        rw [Function.iterate_succ_apply']
        calc ‖familyMap f μ ((familyMap f μ)^[i] x) - x₀‖
            = ‖(familyMap f μ ((familyMap f μ)^[i] x) - (familyMap f μ)^[i] x) +
                ((familyMap f μ)^[i] x - x₀)‖ := by abel_nf
          _ ≤ ‖familyMap f μ ((familyMap f μ)^[i] x) - (familyMap f μ)^[i] x‖ +
                ‖(familyMap f μ)^[i] x - x₀‖ := norm_add_le _ _
          _ ≤ C₀ * ‖μ‖ + (R / 8 + (i : ℝ) * (C₀ * ‖μ‖)) := add_le_add hstep_f hf_i_norm
          _ = R / 8 + ((i + 1 : ℕ) : ℝ) * (C₀ * ‖μ‖) := by push_cast; ring
      have hΦ_succ_norm :
          ‖Φ_μ^[i + 1] x - x₀‖ ≤ R / 8 + ((i + 1 : ℕ) : ℝ) * (C₀ * ‖μ‖) := by
        rw [Function.iterate_succ_apply']
        calc ‖Φ_μ (Φ_μ^[i] x) - x₀‖
            = ‖(Φ_μ (Φ_μ^[i] x) - Φ_μ^[i] x) + (Φ_μ^[i] x - x₀)‖ := by abel_nf
          _ ≤ ‖Φ_μ (Φ_μ^[i] x) - Φ_μ^[i] x‖ + ‖Φ_μ^[i] x - x₀‖ := norm_add_le _ _
          _ ≤ C₀ * ‖μ‖ + (R / 8 + (i : ℝ) * (C₀ * ‖μ‖)) := add_le_add hstep_Φ hΦ_i_norm
          _ = R / 8 + ((i + 1 : ℕ) : ℝ) * (C₀ * ‖μ‖) := by push_cast; ring
      have hf_succ_cb : (familyMap f μ)^[i + 1] x ∈ closedBall x₀ (R / 4) := by
        rw [mem_closedBall, dist_eq_norm]
        push_cast at hf_succ_norm
        linarith
      have hΦ_succ_cb : Φ_μ^[i + 1] x ∈ closedBall x₀ (R / 4) := by
        rw [mem_closedBall, dist_eq_norm]
        push_cast at hΦ_succ_norm
        linarith
      have h1_le_pow : 1 ≤ (2 + L_g) ^ i := one_le_pow₀ (by linarith)
      have hdiff_succ :
          ‖(familyMap f μ)^[i + 1] x - Φ_μ^[i + 1] x‖ ≤
            ((2 + L_g) ^ (i + 1) * (C_Tay + C₀)) * ‖μ‖ ^ (m + 1) := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hloc_err : ‖familyMap f μ (Φ_μ^[i] x) - Φ_μ (Φ_μ^[i] x)‖ ≤
            (C_Tay + C₀) * ‖μ‖ ^ (m + 1) := by
          rw [norm_sub_rev]
          exact (hlocal _ hΦ_i_R2 μ hμ_mem₀).2.2.1
        have hlip_step :
            ‖familyMap f μ ((familyMap f μ)^[i] x) - familyMap f μ (Φ_μ^[i] x)‖ ≤
              (1 + L_g) * ‖(familyMap f μ)^[i] x - Φ_μ^[i] x‖ :=
          hlip_fμ μ hμ_le_one _ hf_i_cb _ hΦ_i_cb
        calc ‖familyMap f μ ((familyMap f μ)^[i] x) - Φ_μ (Φ_μ^[i] x)‖
            = ‖(familyMap f μ ((familyMap f μ)^[i] x) - familyMap f μ (Φ_μ^[i] x)) +
                (familyMap f μ (Φ_μ^[i] x) - Φ_μ (Φ_μ^[i] x))‖ := by abel_nf
          _ ≤ ‖familyMap f μ ((familyMap f μ)^[i] x) - familyMap f μ (Φ_μ^[i] x)‖ +
                ‖familyMap f μ (Φ_μ^[i] x) - Φ_μ (Φ_μ^[i] x)‖ := norm_add_le _ _
          _ ≤ (1 + L_g) * (((2 + L_g) ^ i * (C_Tay + C₀)) * ‖μ‖ ^ (m + 1)) +
                1 * ((C_Tay + C₀) * ‖μ‖ ^ (m + 1)) := by
              refine add_le_add (hlip_step.trans (mul_le_mul_of_nonneg_left hdiff_i
                (by linarith))) (by rw [one_mul]; exact hloc_err)
          _ ≤ (1 + L_g) * (((2 + L_g) ^ i * (C_Tay + C₀)) * ‖μ‖ ^ (m + 1)) +
                (2 + L_g) ^ i * ((C_Tay + C₀) * ‖μ‖ ^ (m + 1)) := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_right h1_le_pow (by positivity))
          _ = ((2 + L_g) ^ (i + 1) * (C_Tay + C₀)) * ‖μ‖ ^ (m + 1) := by
              rw [pow_succ]
              ring
      exact ⟨hf_succ_norm, hΦ_succ_norm, hf_succ_cb, hΦ_succ_cb, hdiff_succ⟩
  have hX_sub_Xhat :
      ‖interpolatingVectorField (familyMap f μ) m x -
          interpolatingVectorField Φ_μ m x‖ ≤
        (S₂ * C_iter) * ‖μ‖ ^ (m + 1) := by
    have h1 := norm_interpolatingVectorField_sub_newtonSeq_le (familyMap f μ)
      (fun i ↦ Φ_μ^[i] x) m x (δ := C_iter * ‖μ‖ ^ (m + 1))
      (fun i hi ↦ (hiter i hi).2.2.2.2.trans (by
        dsimp [C_iter]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact pow_le_pow_right₀ (by linarith) hi))
    have h2 :
        ∑ k ∈ Finset.Icc 1 m,
            (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) •
              ∑ i ∈ range (k + 1),
                (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) • Φ_μ^[i] x)) =
          interpolatingVectorField Φ_μ m x := by
      rw [interpolatingVectorField_def]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [finiteDiff_eq_sum_iterate_complex]
    rw [h2] at h1
    refine h1.trans_eq ?_
    dsimp [S₂, C_iter]
    ring
  have hx_R2 : x ∈ ball x₀ (R / 2) :=
    ball_subset_ball (by linarith) hx
  let c : ℕ → E := fun j ↦
    ((j.factorial : ℂ)⁻¹) • iterLieDeriv (auxVectorField f m μ) j x
  let P : ℕ → E := fun i ↦
    ∑ j ∈ range (m + 1), (((i : ℂ) ^ j) • c j)
  have hXhat_sub_Y :
      ‖interpolatingVectorField Φ_μ m x - auxVectorField f m μ x‖ ≤
        (S₂ * C_Tay) * ‖μ‖ ^ (m + 1) := by
    have hsol_x := (hlocal x hx_R2 μ hμ_mem₀).1
    have hTay_x := (hlocal x hx_R2 μ hμ_mem₀).2.1
    have hY_diff : DifferentiableOn ℂ (auxVectorField f m μ) (ball x₀ R) :=
      (differentiableOn_auxVectorField hU hf m μ).mono hball_U
    have hiter_eq := autonomousFlow_natCast_eq_iterate_flowTimeOne isOpen_ball hY_diff hsol_x
    have happrox_P : ∀ i ≤ m, ‖Φ_μ^[i] x - P i‖ ≤ C_Tay * ‖μ‖ ^ (m + 1) := by
      intro i hi
      have hi_mem : (i : ℝ) ∈ Icc (0 : ℝ) (m : ℝ) :=
        ⟨Nat.cast_nonneg i, by exact_mod_cast hi⟩
      rw [← hiter_eq i hi]
      have hP_eq :
          P i = ∑ j ∈ range (m + 1),
            ((((i : ℝ) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) •
              iterLieDeriv (auxVectorField f m μ) j x) := by
        dsimp [P, c]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, ← div_eq_mul_inv]
        have hscalar :
            ((i : ℂ) ^ j / (j.factorial : ℂ)) =
              (((i : ℝ) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
          push_cast
          rfl
        exact congr_arg (· • iterLieDeriv (auxVectorField f m μ) j x) hscalar
      rw [hP_eq]
      exact hTay_x (i : ℝ) hi_mem
    have h1 := norm_interpolatingVectorField_sub_newtonSeq_le Φ_μ P m x happrox_P
    have h2 :
        ∑ k ∈ Finset.Icc 1 m,
            (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) •
              ∑ i ∈ range (k + 1),
                (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) • P i)) =
          auxVectorField f m μ x := by
      rw [interpolatingVectorField_on_taylorPoly hm c]
      dsimp [c]
      simp only [Nat.cast_one, inv_one, one_smul]
      exact iterLieDeriv_one (auxVectorField f m μ) x
    rw [h2] at h1
    refine h1.trans_eq ?_
    dsimp [S₂]
    ring
  calc ‖interpolatingVectorField (familyMap f μ) m x - auxVectorField f m μ x‖
      = ‖(interpolatingVectorField (familyMap f μ) m x -
            interpolatingVectorField Φ_μ m x) +
          (interpolatingVectorField Φ_μ m x - auxVectorField f m μ x)‖ := by abel_nf
    _ ≤ ‖interpolatingVectorField (familyMap f μ) m x -
            interpolatingVectorField Φ_μ m x‖ +
          ‖interpolatingVectorField Φ_μ m x - auxVectorField f m μ x‖ := norm_add_le _ _
    _ ≤ (S₂ * C_iter) * ‖μ‖ ^ (m + 1) + (S₂ * C_Tay) * ‖μ‖ ^ (m + 1) :=
        add_le_add hX_sub_Xhat hXhat_sub_Y
    _ = C_tot * ‖μ‖ ^ (m + 1) := by dsimp [C_tot]; ring

/-! ### 4. Time-One Flow Matching `\Phi^1_{X_{m,\mu}}(x_0) - f_\mu(x_0) = o(\|\mu\|^m)` -/

/-- **Order-`(m + 1)` time-one flow matching for the interpolating vector field `X_{m,\mu}`
(`main.tex:251-256`)**:
for any `x₀ \in U` (`U` open, `f` complex differentiable on `U`, `m \ge 1`), there exist
`r_μ > 0` and `C \ge 0` such that for all `\mu \in \mathrm{ball}\ 0\ r_\mu`,
`\|\Phi^1_{X_{m,\mu}}(x_0) - f_\mu(x_0)\| \le C \|\mu\|^{m+1}`. -/
theorem exists_norm_flowTimeOne_interpolatingVectorField_sub_familyMap_le
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : DifferentiableOn ℂ f U)
    {m : ℕ} (hm : 1 ≤ m) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r_μ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ μ ∈ ball (0 : ℂ) r_μ,
        ‖flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀ -
            familyMap f μ x₀‖ ≤
          C * ‖μ‖ ^ (m + 1) := by
  obtain ⟨r₁, hr₁, r_μ₁, hr_μ₁, C₁, hC₁, hball₁, hPhiY⟩ :=
    exists_norm_flowTimeOne_auxVectorField_sub_familyMap_le hU hf hm hx₀
  obtain ⟨r₂, hr₂, r_μ₂, hr_μ₂, C₂, hC₂, hball₂, hXY⟩ :=
    exists_norm_interpolatingVectorField_sub_auxVectorField_le hU hf hm hx₀
  obtain ⟨R₃, hR₃, C₀, hC₀_ge, hball₃, hf_le₃, hY_le₃, _⟩ :=
    exists_local_jet_bounds hU hf hm hx₀
  let r : ℝ := min r₁ (min r₂ (R₃ / 2))
  have hr_pos : 0 < r := lt_min hr₁ (lt_min hr₂ (half_pos hR₃))
  have hr_sub_R₃ : ball x₀ r ⊆ ball x₀ R₃ :=
    ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans (half_le_self hR₃.le)))
  have hthick_sub : Metric.thickening (r / 2) (ball x₀ r) ⊆ ball x₀ R₃ := by
    intro y hy
    rw [Metric.mem_thickening_iff] at hy
    obtain ⟨z, hz, hyz⟩ := hy
    rw [mem_ball] at hz ⊢
    have hr_le : r ≤ R₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    calc dist y x₀ ≤ dist y z + dist z x₀ := dist_triangle y z x₀
      _ < r / 2 + r := add_lt_add hyz hz
      _ ≤ R₃ := by linarith
  have hε_pos : 0 < C₀ := by linarith
  have hδ_pos : 0 < r / 2 := half_pos hr_pos
  have hf_R₃ : ∀ y ∈ Metric.thickening (r / 2) (ball x₀ r), ‖f y - y‖ ≤ C₀ :=
    fun y hy ↦ hf_le₃ y (hthick_sub hy)
  let r_μ_X : ℝ := muRadius (r / 2) C₀ m / 4
  have hr_μ_X_pos : 0 < r_μ_X := div_pos (muRadius_pos hδ_pos hε_pos m) (by positivity)
  let M : ℝ := 2 * C₀ + C₂ + 1
  have hM_pos : 0 < M := by positivity
  let r_μ : ℝ := min 1 (min r_μ₁ (min r_μ₂ (min r_μ_X (r / (2 * M)))))
  have hr_μ_pos : 0 < r_μ :=
    lt_min zero_lt_one (lt_min hr_μ₁ (lt_min hr_μ₂ (lt_min hr_μ_X_pos (by positivity))))
  let L : ℝ := 2 * (r / 2) / ((r - (r / 2) * 1) / 2)
  let C_tot : ℝ := C₂ * Real.exp L + C₁
  have hC_tot_nonneg : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  refine ⟨r_μ, hr_μ_pos, C_tot, hC_tot_nonneg, fun μ hμ ↦ ?_⟩
  have hμ_lt : ‖μ‖ < r_μ := mem_ball_zero_iff.mp hμ
  have hμ_le_one : ‖μ‖ ≤ 1 := hμ_lt.le.trans (min_le_left _ _)
  have hμ₁ : μ ∈ ball (0 : ℂ) r_μ₁ :=
    ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hμ
  have hμ₂ : μ ∈ ball (0 : ℂ) r_μ₂ :=
    ball_subset_ball
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hμ
  have hμ_X : ‖μ‖ < muRadius (r / 2) C₀ m / 4 :=
    hμ_lt.trans_le
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hμ_M : ‖μ‖ < r / (2 * M) :=
    hμ_lt.trans_le
      ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hM_μ_le_r2 : M * ‖μ‖ ≤ r / 2 := by
    have h1 : ‖μ‖ * (2 * M) < r := (lt_div_iff₀ (by positivity)).mp hμ_M
    linarith
  have hr2_lt_r : (r / 2) * 1 < r := by linarith
  have hX_diff : DifferentiableOn ℂ (interpolatingVectorField (familyMap f μ) m) (ball x₀ r) :=
    (differentiableOn_interpolatingVectorField_familyMap hδ_pos hε_pos
      (hf.mono (hthick_sub.trans hball₃)) hf_R₃
      (hμ_X.le.trans (by linarith [muRadius_pos hδ_pos hε_pos m]))).mono
      (Metric.self_subset_thickening (by positivity) (E := ball x₀ r))
  have hY_diff : DifferentiableOn ℂ (auxVectorField f m μ) (ball x₀ r) :=
    (differentiableOn_auxVectorField hU hf m μ).mono (hr_sub_R₃.trans hball₃)
  have hY_bound : ∀ y ∈ ball x₀ r, ‖auxVectorField f m μ y‖ ≤ r / 2 := by
    intro y hy
    calc ‖auxVectorField f m μ y‖ ≤ C₀ * ‖μ‖ := hY_le₃ y (hr_sub_R₃ hy) μ hμ_le_one
      _ ≤ M * ‖μ‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg μ)
      _ ≤ r / 2 := hM_μ_le_r2
  have hXY_ball : ∀ y ∈ ball x₀ r,
      ‖interpolatingVectorField (familyMap f μ) m y - auxVectorField f m μ y‖ ≤
        C₂ * ‖μ‖ ^ (m + 1) :=
    fun y hy ↦ hXY y (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy) μ hμ₂
  have hX_bound : ∀ y ∈ ball x₀ r,
      ‖interpolatingVectorField (familyMap f μ) m y‖ ≤ r / 2 := by
    intro y hy
    have h1 := hXY_ball y hy
    have h2 := hY_le₃ y (hr_sub_R₃ hy) μ hμ_le_one
    have hpow_le : ‖μ‖ ^ (m + 1) ≤ ‖μ‖ := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one (norm_nonneg μ) hμ_le_one (by omega : 1 ≤ m + 1)
    calc ‖interpolatingVectorField (familyMap f μ) m y‖
        ≤ ‖interpolatingVectorField (familyMap f μ) m y - auxVectorField f m μ y‖ +
            ‖auxVectorField f m μ y‖ := norm_le_norm_sub_add _ _
      _ ≤ C₂ * ‖μ‖ ^ (m + 1) + C₀ * ‖μ‖ := add_le_add h1 h2
      _ ≤ C₂ * ‖μ‖ + C₀ * ‖μ‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hpow_le hC₂) le_rfl
      _ ≤ M * ‖μ‖ := by
          have : (C₂ + C₀) * ‖μ‖ ≤ M * ‖μ‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg μ)
          linarith
      _ ≤ r / 2 := hM_μ_le_r2
  have hcb_sub_ball : closedBall x₀ ((r / 2) * 1) ⊆ ball x₀ r :=
    closedBall_subset_ball hr2_lt_r
  have hgron := norm_autonomousFlow_sub_autonomousFlow_le hX_diff hY_diff
    (half_pos hr_pos).le zero_le_one (by positivity : 0 ≤ C₂ * ‖μ‖ ^ (m + 1))
    Subset.rfl hX_bound hY_bound hr2_lt_r
    (fun y hy ↦ hXY_ball y (hcb_sub_ball hy)) (t := 1) ⟨zero_le_one, le_rfl⟩
  have hPhiY_x₀ := hPhiY x₀ (mem_ball_self hr₁) μ hμ₁
  rw [flowTimeOne_def] at hPhiY_x₀ ⊢
  calc ‖autonomousFlow (interpolatingVectorField (familyMap f μ) m) 1 x₀ -
          familyMap f μ x₀‖
      = ‖(autonomousFlow (interpolatingVectorField (familyMap f μ) m) 1 x₀ -
            autonomousFlow (auxVectorField f m μ) 1 x₀) +
          (autonomousFlow (auxVectorField f m μ) 1 x₀ - familyMap f μ x₀)‖ := by abel_nf
    _ ≤ ‖autonomousFlow (interpolatingVectorField (familyMap f μ) m) 1 x₀ -
            autonomousFlow (auxVectorField f m μ) 1 x₀‖ +
          ‖autonomousFlow (auxVectorField f m μ) 1 x₀ - familyMap f μ x₀‖ := norm_add_le _ _
    _ ≤ (C₂ * ‖μ‖ ^ (m + 1)) * 1 * Real.exp (L * 1) + C₁ * ‖μ‖ ^ (m + 1) :=
        add_le_add hgron hPhiY_x₀
    _ = C_tot * ‖μ‖ ^ (m + 1) := by dsimp [C_tot]; ring

/-- **Little-`o` asymptotic `\Phi^1_{X_{m,\mu}}(x_0) - f_\mu(x_0) = o(\|\mu\|^m)` as `\mu \to 0`
(`main.tex:253-265`)**:
for any `x₀ \in U` (`U` open, `f` complex differentiable on `U`, `m \ge 1`),
`(\mu \mapsto \Phi^1_{X_{m,\mu}}(x_0) - f_\mu(x_0)) =o[\mathcal{N}(0)] (\mu \mapsto \mu^m)`. -/
theorem isLittleO_flowTimeOne_interpolatingVectorField_sub_familyMap
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : DifferentiableOn ℂ f U)
    {m : ℕ} (hm : 1 ≤ m) {x₀ : E} (hx₀ : x₀ ∈ U) :
    (fun μ : ℂ ↦ flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀ -
        familyMap f μ x₀) =o[𝓝 0] (fun μ : ℂ ↦ μ ^ m) := by
  obtain ⟨r_μ, hr_μ_pos, C, hC_nonneg, hbound⟩ :=
    exists_norm_flowTimeOne_interpolatingVectorField_sub_familyMap_le hU hf hm hx₀
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let η : ℝ := min r_μ (c / (C + 1))
  have hη_pos : 0 < η := lt_min hr_μ_pos (div_pos hc (by linarith))
  filter_upwards [ball_mem_nhds (0 : ℂ) hη_pos] with μ hμ
  have hμ_r : μ ∈ ball (0 : ℂ) r_μ := ball_subset_ball (min_le_left _ _) hμ
  have hμ_c : ‖μ‖ < c / (C + 1) :=
    (mem_ball_zero_iff.mp hμ).trans_le (min_le_right _ _)
  have hC_μ_le : C * ‖μ‖ ≤ c := by
    have h1 : ‖μ‖ * (C + 1) < c := (lt_div_iff₀ (by linarith)).mp hμ_c
    have h2 : 0 ≤ ‖μ‖ := norm_nonneg μ
    nlinarith
  calc ‖flowTimeOne (interpolatingVectorField (familyMap f μ) m) x₀ - familyMap f μ x₀‖
      ≤ C * ‖μ‖ ^ (m + 1) := hbound μ hμ_r
    _ = (C * ‖μ‖) * ‖μ ^ m‖ := by rw [pow_succ', norm_pow]; ring
    _ ≤ c * ‖μ ^ m‖ := mul_le_mul_of_nonneg_right hC_μ_le (norm_nonneg _)

end CompleteSpaceJet

end Papers.arxiv_2411_03188
