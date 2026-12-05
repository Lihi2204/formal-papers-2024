module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.AppendixE
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concentrated Structure and Local Approximation of Magnus Operators (Appendix E, Part 2)

This module proves Corollaries `cor:Omega-structure` and `cor:Omega-structure-geometrically-local`
from Appendix E of `arXiv:2404.02966`, together with the iterated commutator (`adPow` and
`nestedCommSum`) closure lemmas for `IsConcentratedHam` used in Theorem 1.

## Main definitions

* `Papers.arxiv_2404_02966.adPowC`, `nestedCommC`: explicit recursive scale constants for
  iterated adjoint actions and `nestedCommSum` of concentrated Hamiltonians.
* `magnusConcC`, `magnusConcK`: explicit recursive concentration parameters `(c_q, κ_q)` for the
  `q`-th order Magnus operator `Ω_q(t)` and its derivative `Ω_q'(t)`, depending only on
  `(χ, k, T, q)`.

## Main results

* `isConcentratedHam_adPow`, `isConcentratedHam_nestedCommSum`: closure of `IsConcentratedHam`
  under `adPow` and `nestedCommSum`.
* `isConcentratedHam_magnusDeriv`, `isConcentratedHam_magnusTerm`,
  `isConcentratedHam_truncatedMagnus`: Appendix E, Corollary `cor:Omega-structure`
  (main.tex:L1090–1096).
* `approx_magnusTerm_geometrically_local`: Appendix E, Corollary
  `cor:Omega-structure-geometrically-local` (lines 1102–1111), producing a skew-Hermitian local
  approximation `Ω_{loc, q} = ∑ i, Ω_{loc, q, i}` with each term supported on at most `q + R`
  qubits, `Ω_{loc, q} ∈ H(c_q, 2^{q+1} χ, q, (α t)^q)` (and `H(c_q, 2^{q+1} χ, q, 1)` for
  `α t ≤ 1`), and error `O(n t^q α^q e^{-R / 8χ})`.
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section IteratedCommutatorClosure

/-- Simplified commutator closure of `IsConcentratedHam` without fractional exponents:
since `x ^ (1 / N) ≤ x` for `x ≥ 1` and `N ≥ 1`, we may replace the root in
`isConcentratedHam_lie` by the linear factor `8 * (4 * κ + 1) * k₁ * k₂`. -/
lemma isConcentratedHam_lie_simple {n k₁ k₂ : ℕ} {c κ d₁ d₂ : ℝ} {H K : QubitOp n}
    (hc : 0 ≤ c) (hκ : 0 < κ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hH : IsConcentratedHam n c κ k₁ d₁ H) (hK : IsConcentratedHam n c κ k₂ d₂ K) :
    IsConcentratedHam n (c * (8 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ))) (2 * κ) (k₁ + k₂)
      (d₁ * d₂) ⁅H, K⁆ := by
  have hbase := isConcentratedHam_lie hc hκ hk₁ hk₂ hd₁ hd₂ hH hK
  let D : ℝ := 8 * (4 * κ + 1) * (k₁ : ℝ) * (k₂ : ℝ)
  have hk1 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
  have hk2 : (1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂
  have hD_ge1 : 1 ≤ D := by
    have h1 : 1 ≤ 8 * (4 * κ + 1) := by linarith
    have h2 : 1 ≤ (k₁ : ℝ) * (k₂ : ℝ) := by nlinarith
    dsimp only [D]
    rw [mul_assoc (8 * (4 * κ + 1))]
    nlinarith
  have hpow_le : D ^ ((1 : ℝ) / ((k₁ + k₂ : ℕ) : ℝ)) ≤ D := by
    have hexp_le : (1 : ℝ) / ((k₁ + k₂ : ℕ) : ℝ) ≤ 1 := by
      have hge : (1 : ℝ) ≤ ((k₁ + k₂ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k₁ + k₂ by omega)
      exact div_le_one_of_le₀ hge (by linarith)
    calc D ^ ((1 : ℝ) / ((k₁ + k₂ : ℕ) : ℝ))
        ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD_ge1 hexp_le
      _ = D := Real.rpow_one D
  exact hbase.mono (by positivity) (mul_le_mul_of_nonneg_left hpow_le hc) (by positivity) le_rfl
    le_rfl

/-- Explicit recursive scale constant for `adPow X r Y` of concentrated Hamiltonians. -/
def adPowC (c κ : ℝ) (k₁ k₂ : ℕ) : ℕ → ℝ
  | 0 => c
  | r + 1 => adPowC c κ k₁ k₂ r *
      (8 * (4 * (2 ^ r * κ) + 1) * (k₁ : ℝ) * (((r * k₁ + k₂ : ℕ) : ℝ)))

lemma adPowC_ge_base (c κ : ℝ) (k₁ k₂ : ℕ) (hc : 0 ≤ c) (hκ : 0 < κ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    ∀ r : ℕ, c ≤ adPowC c κ k₁ k₂ r := by
  intro r
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    unfold adPowC
    have hk1 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁
    have hkr : (1 : ℝ) ≤ ((r * k₁ + k₂ : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ r * k₁ + k₂ by omega)
    have hfac : 1 ≤ 8 * (4 * ((2 : ℝ) ^ r * κ) + 1) * (k₁ : ℝ) * ((r * k₁ + k₂ : ℕ) : ℝ) := by
      have hpos : 0 < (2 : ℝ) ^ r * κ := by positivity
      have h1 : 1 ≤ 8 * (4 * ((2 : ℝ) ^ r * κ) + 1) := by linarith
      have h2 : 1 ≤ (k₁ : ℝ) * ((r * k₁ + k₂ : ℕ) : ℝ) := by nlinarith
      rw [mul_assoc (8 * (4 * ((2 : ℝ) ^ r * κ) + 1))]
      nlinarith
    have hnn : 0 ≤ adPowC c κ k₁ k₂ r := hc.trans ih
    nlinarith

/-- Closure of `IsConcentratedHam` under iterated adjoint action `adPow X r Y`. -/
lemma isConcentratedHam_adPow {n k₁ k₂ : ℕ} {c κ d₁ d₂ : ℝ} {X Y : QubitOp n}
    (hc : 0 ≤ c) (hκ : 0 < κ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hX : IsConcentratedHam n c κ k₁ d₁ X) (hY : IsConcentratedHam n c κ k₂ d₂ Y) :
    ∀ r : ℕ, IsConcentratedHam n (adPowC c κ k₁ k₂ r) (2 ^ r * κ) (r * k₁ + k₂) (d₁ ^ r * d₂)
      (adPow X r Y) := by
  intro r
  induction r with
  | zero =>
    simpa [adPowC, adPow_zero] using hY
  | succ r ih =>
    have hX' : IsConcentratedHam n (adPowC c κ k₁ k₂ r) (2 ^ r * κ) k₁ d₁ X :=
      hX.mono hc (adPowC_ge_base c κ k₁ k₂ hc hκ hk₁ hk₂ r) hκ
        (le_mul_of_one_le_left hκ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) le_rfl
    have hC_nn : 0 ≤ adPowC c κ k₁ k₂ r := hc.trans (adPowC_ge_base c κ k₁ k₂ hc hκ hk₁ hk₂ r)
    have hlie := isConcentratedHam_lie_simple hC_nn (by positivity) hk₁ (by omega)
      hd₁ (by positivity) hX' ih
    have hloc : k₁ + (r * k₁ + k₂) = (r + 1) * k₁ + k₂ := by ring
    have hkap : 2 * ((2 : ℝ) ^ r * κ) = (2 : ℝ) ^ (r + 1) * κ := by rw [pow_succ']; ring
    have hdeg : d₁ * (d₁ ^ r * d₂) = d₁ ^ (r + 1) * d₂ := by rw [pow_succ']; ring
    rw [adPow_succ, ← hloc, ← hkap, ← hdeg]
    exact hlie

/-- Explicit recursive scale constant for `nestedCommSum X Y r m` (`m ≤ M`). -/
def nestedCommC (c κ : ℝ) (k j0 M : ℕ) : ℕ → ℝ
  | 0 => c
  | r + 1 => nestedCommC c κ k j0 M r *
      (8 * (4 * (2 ^ r * κ) + 1) * (((M + j0) * k : ℕ) : ℝ) ^ 2)

lemma nestedCommC_ge_base (c κ : ℝ) (k j0 M : ℕ) (hc : 0 ≤ c) (hκ : 0 < κ)
    (hk : 1 ≤ k) (hj0 : 1 ≤ j0) : ∀ r : ℕ, c ≤ nestedCommC c κ k j0 M r := by
  intro r
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    unfold nestedCommC
    have hM1 : (1 : ℝ) ≤ (((M + j0) * k : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ (M + j0) * k by nlinarith)
    have hsq : (1 : ℝ) ≤ (((M + j0) * k : ℕ) : ℝ) ^ 2 := by nlinarith
    have hfac : 1 ≤ 8 * (4 * ((2 : ℝ) ^ r * κ) + 1) * (((M + j0) * k : ℕ) : ℝ) ^ 2 := by
      have hpos : 0 < (2 : ℝ) ^ r * κ := by positivity
      nlinarith
    have hnn : 0 ≤ nestedCommC c κ k j0 M r := hc.trans ih
    nlinarith

lemma nestedCommC_mono_r (c κ : ℝ) (k j0 M : ℕ) (hc : 0 ≤ c) (hκ : 0 < κ)
    (hk : 1 ≤ k) (hj0 : 1 ≤ j0) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    nestedCommC c κ k j0 M r₁ ≤ nestedCommC c κ k j0 M r₂ := by
  induction hr with
  | refl => exact le_rfl
  | @step m hle ih =>
    refine ih.trans ?_
    conv_rhs => unfold nestedCommC
    have hM1 : (1 : ℝ) ≤ (((M + j0) * k : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ (M + j0) * k by nlinarith)
    have hsq : (1 : ℝ) ≤ (((M + j0) * k : ℕ) : ℝ) ^ 2 := by nlinarith
    have hfac : 1 ≤ 8 * (4 * ((2 : ℝ) ^ m * κ) + 1) * (((M + j0) * k : ℕ) : ℝ) ^ 2 := by
      have hpos : 0 < (2 : ℝ) ^ m * κ := by positivity
      nlinarith
    have hnn : 0 ≤ nestedCommC c κ k j0 M m :=
      hc.trans (nestedCommC_ge_base c κ k j0 M hc hκ hk hj0 m)
    nlinarith

/-- Closure of `IsConcentratedHam` under `nestedCommSum X Y r m` for all `m ≤ M`. -/
lemma isConcentratedHam_nestedCommSum {n k j0 M : ℕ} {c κ a b : ℝ}
    {X : ℕ → QubitOp n} {Y : QubitOp n}
    (hc : 0 ≤ c) (hκ : 0 < κ) (hk : 1 ≤ k) (hj0 : 1 ≤ j0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : ∀ i ∈ Finset.Icc 1 M, IsConcentratedHam n c κ (i * k) (a ^ i) (X i))
    (hY : IsConcentratedHam n c κ (j0 * k) b Y) :
    ∀ r : ℕ, ∀ m ≤ M,
      IsConcentratedHam n (nestedCommC c κ k j0 M r) (2 ^ r * κ) ((m + j0) * k)
        ((max M 1 : ℝ) ^ r * a ^ m * b) (nestedCommSum X Y r m) := by
  intro r
  induction r with
  | zero =>
    intro m _
    cases m with
    | zero => simpa [nestedCommC, nestedCommSum_zero] using hY
    | succ m =>
      rw [nestedCommSum_zero]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact isConcentratedHam_zero (by positivity)
  | succ r ih =>
    intro m hm
    rw [nestedCommSum_succ]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
      exact isConcentratedHam_zero (by positivity)
    · have hC_ge : c ≤ nestedCommC c κ k j0 M r :=
        nestedCommC_ge_base c κ k j0 M hc hκ hk hj0 r
      have hC_nn : 0 ≤ nestedCommC c κ k j0 M r := hc.trans hC_ge
      have hterm : ∀ i ∈ Finset.Icc 1 m,
          IsConcentratedHam n (nestedCommC c κ k j0 M (r + 1)) (2 ^ (r + 1) * κ)
            ((m + j0) * k) ((max M 1 : ℝ) ^ r * a ^ m * b)
            ⁅X i, nestedCommSum X Y r (m - i)⁆ := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hXi : IsConcentratedHam n (nestedCommC c κ k j0 M r) (2 ^ r * κ) (i * k) (a ^ i)
            (X i) :=
          (hX i (Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hm⟩)).mono hc hC_ge hκ
            (le_mul_of_one_le_left hκ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) le_rfl
        have hrec := ih (m - i) (by omega)
        have hlie := isConcentratedHam_lie_simple hC_nn (by positivity)
          (by nlinarith) (by nlinarith) (by positivity) (by positivity) hXi hrec
        have hloc : i * k + (m - i + j0) * k = (m + j0) * k := by
          have : i + (m - i + j0) = m + j0 := by omega
          rw [← add_mul, this]
        have hkap : 2 * ((2 : ℝ) ^ r * κ) = (2 : ℝ) ^ (r + 1) * κ := by rw [pow_succ']; ring
        have hdeg : a ^ i * ((max M 1 : ℝ) ^ r * a ^ (m - i) * b) =
            (max M 1 : ℝ) ^ r * a ^ m * b := by
          have : a ^ i * a ^ (m - i) = a ^ m := by
            rw [← pow_add, show i + (m - i) = m by omega]
          calc a ^ i * ((max M 1 : ℝ) ^ r * a ^ (m - i) * b)
              = (max M 1 : ℝ) ^ r * (a ^ i * a ^ (m - i)) * b := by ring
            _ = (max M 1 : ℝ) ^ r * a ^ m * b := by rw [this]
        have hcle : nestedCommC c κ k j0 M r *
              (8 * (4 * ((2 : ℝ) ^ r * κ) + 1) * ((i * k : ℕ) : ℝ) *
                (((m - i + j0) * k : ℕ) : ℝ)) ≤
            nestedCommC c κ k j0 M (r + 1) := by
          conv_rhs => unfold nestedCommC
          have h1 : ((i * k : ℕ) : ℝ) ≤ (((M + j0) * k : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right k (by omega : i ≤ M + j0)
          have h2 : (((m - i + j0) * k : ℕ) : ℝ) ≤ (((M + j0) * k : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right k (by omega : m - i + j0 ≤ M + j0)
          have hmul : ((i * k : ℕ) : ℝ) * (((m - i + j0) * k : ℕ) : ℝ) ≤
              (((M + j0) * k : ℕ) : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
          have hfac : 8 * (4 * ((2 : ℝ) ^ r * κ) + 1) * ((i * k : ℕ) : ℝ) *
                (((m - i + j0) * k : ℕ) : ℝ) ≤
              8 * (4 * ((2 : ℝ) ^ r * κ) + 1) * (((M + j0) * k : ℕ) : ℝ) ^ 2 := by
            have h8 : 0 ≤ 8 * (4 * ((2 : ℝ) ^ r * κ) + 1) := by positivity
            calc 8 * (4 * ((2 : ℝ) ^ r * κ) + 1) * ((i * k : ℕ) : ℝ) *
                    (((m - i + j0) * k : ℕ) : ℝ)
                = (8 * (4 * ((2 : ℝ) ^ r * κ) + 1)) *
                    (((i * k : ℕ) : ℝ) * (((m - i + j0) * k : ℕ) : ℝ)) := by ring
              _ ≤ (8 * (4 * ((2 : ℝ) ^ r * κ) + 1)) * (((M + j0) * k : ℕ) : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_left hmul h8
          exact mul_le_mul_of_nonneg_left hfac hC_nn
        rw [hloc, hkap, hdeg] at hlie
        exact hlie.mono (by positivity) hcle (by positivity) le_rfl le_rfl
      have hsum := isConcentratedHam_finset_sum (Finset.Icc 1 m)
        (fun _ => (max M 1 : ℝ) ^ r * a ^ m * b)
        (fun i => ⁅X i, nestedCommSum X Y r (m - i)⁆)
        (fun _ _ => by positivity) hterm
      have hcard_le : (∑ _i ∈ Finset.Icc 1 m, (max M 1 : ℝ) ^ r * a ^ m * b) ≤
          (max M 1 : ℝ) ^ (r + 1) * a ^ m * b := by
        rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]
        have hm_le : (m : ℝ) ≤ (max M 1 : ℝ) := by
          have : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
          exact this.trans (le_max_left _ _)
        calc (m : ℝ) * ((max M 1 : ℝ) ^ r * a ^ m * b)
            ≤ (max M 1 : ℝ) * ((max M 1 : ℝ) ^ r * a ^ m * b) :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
          _ = (max M 1 : ℝ) ^ (r + 1) * a ^ m * b := by rw [pow_succ']; ring
      exact hsum.mono (hc.trans (nestedCommC_ge_base c κ k j0 M hc hκ hk hj0 (r + 1)))
        le_rfl (by positivity) le_rfl hcard_le

end IteratedCommutatorClosure

section MagnusOperatorStructure

/-- Explicit recursive decay length `κ_q` for the `q`-th order Magnus operator `Ω_q(t)`
(Appendix E, Corollary `cor:Omega-structure`), depending only on `(χ, q)`. -/
def magnusConcK (χ : ℕ) : ℕ → ℝ
  | 0 => (χ : ℝ)
  | 1 => (χ : ℝ)
  | j + 2 => 2 ^ (j + 1) * magnusConcK χ (j + 1)

/-- Explicit recursive amplitude `c_q` for the `q`-th order Magnus operator `Ω_q(t)` and its
derivative `Ω_q'(t)` on `[0, T]` (Appendix E, Corollary `cor:Omega-structure`), depending only on
`(χ, k, T, q)`. -/
def magnusConcC (χ k : ℕ) (T : ℝ) : ℕ → ℝ
  | 0 => 16 * Real.exp (liebRobinsonVel χ * T)
  | 1 => 16 * Real.exp (liebRobinsonVel χ * T)
  | j + 2 =>
      let Cprev := magnusConcC χ k T (j + 1)
      let Kprev := magnusConcK χ (j + 1)
      let Mfac : ℝ := (∑ r ∈ Finset.Icc 1 (j + 1),
          |((bernoulli r : ℝ) / (r.factorial : ℝ))| * ((j + 1 : ℝ) ^ r)) + 1
      nestedCommC Cprev Kprev k 1 (j + 1) (j + 1) * Mfac

lemma magnusConcK_pos {χ : ℕ} (hχ : 1 ≤ χ) : ∀ q : ℕ, 0 < magnusConcK χ q := by
  intro q
  induction q with
  | zero => unfold magnusConcK; exact_mod_cast hχ
  | succ q ih =>
    cases q with
    | zero => unfold magnusConcK; exact_mod_cast hχ
    | succ q => unfold magnusConcK; positivity

lemma magnusConcK_mono {χ : ℕ} (hχ : 1 ≤ χ) : Monotone (magnusConcK χ) := by
  refine monotone_nat_of_le_succ fun q => ?_
  cases q with
  | zero => simp [magnusConcK]
  | succ q =>
    conv_rhs => unfold magnusConcK
    exact le_mul_of_one_le_left (magnusConcK_pos hχ (q + 1)).le
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

lemma magnusConcC_ge_one {χ k : ℕ} {T : ℝ} (hχ : 1 ≤ χ) (hk : 1 ≤ k) (hT : 0 ≤ T) :
    ∀ q : ℕ, 1 ≤ magnusConcC χ k T q := by
  intro q
  induction q with
  | zero =>
    unfold magnusConcC
    have h1 : (1 : ℝ) ≤ Real.exp (liebRobinsonVel χ * T) :=
      Real.one_le_exp (mul_nonneg (liebRobinsonVel_pos χ).le hT)
    linarith
  | succ q ih =>
    cases q with
    | zero =>
      unfold magnusConcC
      have h1 : (1 : ℝ) ≤ Real.exp (liebRobinsonVel χ * T) :=
        Real.one_le_exp (mul_nonneg (liebRobinsonVel_pos χ).le hT)
      linarith
    | succ q =>
      unfold magnusConcC
      dsimp only
      have hC_ge := nestedCommC_ge_base (magnusConcC χ k T (q + 1)) (magnusConcK χ (q + 1))
        k 1 (q + 1) (by linarith) (magnusConcK_pos hχ (q + 1)) hk le_rfl (q + 1)
      have hM_ge1 : (1 : ℝ) ≤ (∑ r ∈ Finset.Icc 1 (q + 1),
          |((bernoulli r : ℝ) / (r.factorial : ℝ))| * ((q + 1 : ℝ) ^ r)) + 1 := by
        have hnn : 0 ≤ ∑ r ∈ Finset.Icc 1 (q + 1),
            |((bernoulli r : ℝ) / (r.factorial : ℝ))| * ((q + 1 : ℝ) ^ r) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      nlinarith

lemma magnusConcC_mono {χ k : ℕ} {T : ℝ} (hχ : 1 ≤ χ) (hk : 1 ≤ k) (hT : 0 ≤ T) :
    Monotone (magnusConcC χ k T) := by
  refine monotone_nat_of_le_succ fun q => ?_
  cases q with
  | zero => simp [magnusConcC]
  | succ q =>
    conv_rhs => unfold magnusConcC
    dsimp only
    have hC1 : 1 ≤ magnusConcC χ k T (q + 1) := magnusConcC_ge_one hχ hk hT (q + 1)
    have hC_ge := nestedCommC_ge_base (magnusConcC χ k T (q + 1)) (magnusConcK χ (q + 1))
      k 1 (q + 1) (by linarith) (magnusConcK_pos hχ (q + 1)) hk le_rfl (q + 1)
    have hM_ge1 : (1 : ℝ) ≤ (∑ r ∈ Finset.Icc 1 (q + 1),
        |((bernoulli r : ℝ) / (r.factorial : ℝ))| * ((q + 1 : ℝ) ^ r)) + 1 := by
      have hnn : 0 ≤ ∑ r ∈ Finset.Icc 1 (q + 1),
          |((bernoulli r : ℝ) / (r.factorial : ℝ))| * ((q + 1 : ℝ) ^ r) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith
    nlinarith

/-- Corollary `cor:Omega-structure` (Appendix E, main.tex:L1090–1091):
simultaneous concentrated-Hamiltonian membership of both the `q`-th Magnus derivative
`Ω_q'(t) ∈ H(c_q, κ_q, q k, (α d)^q t^{q-1})` and the `q`-th Magnus operator
`Ω_q(t) ∈ H(c_q, κ_q, q k, (α d t)^q)` for all `q ≥ 1` and `0 ≤ t ≤ T`. -/
theorem isConcentratedHam_magnus_pair {n χ k : ℕ} {α d T : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hk : 1 ≤ k) (hα : 0 ≤ α) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (hA : IsGeometricallyLocal n χ A) (hB : IsKLocal n k d B) :
    ∀ q : ℕ, 1 ≤ q → ∀ t ∈ Set.Icc (0 : ℝ) T,
      IsConcentratedHam n (magnusConcC χ k T q) (magnusConcK χ q) (q * k)
        ((α * d) ^ q * t ^ (q - 1)) (magnusDeriv (interactionHam A B α) q t) ∧
      IsConcentratedHam n (magnusConcC χ k T q) (magnusConcK χ q) (q * k)
        ((α * d * t) ^ q) (magnusTerm (interactionHam A B α) q t) := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro hq
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
        IsConcentratedHam n (magnusConcC χ k T q) (magnusConcK χ q) (q * k)
          ((α * d) ^ q * t ^ (q - 1)) (magnusDeriv (interactionHam A B α) q t) := by
      intro t ht
      cases q with
      | zero => omega
      | succ q =>
        cases q with
        | zero =>
          rw [magnusDeriv_one]
          simp only [Nat.zero_add, one_mul, pow_one, Nat.sub_self, pow_zero, mul_one,
            magnusConcC, magnusConcK]
          have hbase := isConcentratedHam_interactionHam hχ hk hα hA hB t
          have hle : 16 * Real.exp (liebRobinsonVel χ * |t|) ≤
              16 * Real.exp (liebRobinsonVel χ * T) := by
            rw [abs_of_nonneg ht.1]
            gcongr
            · exact (liebRobinsonVel_pos χ).le
            · exact ht.2
          exact hbase.mono (by positivity) hle (by exact_mod_cast hχ) le_rfl le_rfl
        | succ j =>
          rw [magnusDeriv_succ_succ]
          set Cprev := magnusConcC χ k T (j + 1)
          set Kprev := magnusConcK χ (j + 1)
          have hCprev_ge1 : 1 ≤ Cprev := magnusConcC_ge_one hχ hk hT (j + 1)
          have hKprev_pos : 0 < Kprev := magnusConcK_pos hχ (j + 1)
          have hX : ∀ i ∈ Finset.Icc 1 (j + 1),
              IsConcentratedHam n Cprev Kprev (i * k) ((α * d * t) ^ i)
                (magnusTerm (interactionHam A B α) i t) := by
            intro i hi
            rw [Finset.mem_Icc] at hi
            have hprev := (ih i (by omega) hi.1 t ht).2
            exact hprev.mono (by linarith [magnusConcC_ge_one hχ hk hT i])
              (magnusConcC_mono hχ hk hT hi.2) (magnusConcK_pos hχ i)
              (magnusConcK_mono hχ hi.2) le_rfl
          have hY : IsConcentratedHam n Cprev Kprev (1 * k) (α * d)
              (interactionHam A B α t) := by
            have h1 := (ih 1 (by omega) le_rfl t ht).1
            simp only [magnusDeriv_one, pow_one, Nat.sub_self, pow_zero, mul_one] at h1
            exact h1.mono (by linarith [magnusConcC_ge_one hχ hk hT 1])
              (magnusConcC_mono hχ hk hT (Nat.succ_pos j)) (magnusConcK_pos hχ 1)
              (magnusConcK_mono hχ (Nat.succ_pos j)) le_rfl
          let Mfac : ℝ := (∑ r ∈ Finset.Icc 1 (j + 1),
              |((bernoulli r : ℝ) / (r.factorial : ℝ))| * ((j + 1 : ℝ) ^ r)) + 1
          have hM_ge1 : 1 ≤ Mfac := by
            have hnn : 0 ≤ ∑ r ∈ Finset.Icc 1 (j + 1),
                |((bernoulli r : ℝ) / (r.factorial : ℝ))| * ((j + 1 : ℝ) ^ r) :=
              Finset.sum_nonneg fun _ _ => by positivity
            dsimp only [Mfac]; linarith
          have hM_pos : 0 < Mfac := by linarith
          have hterm : ∀ r ∈ Finset.Icc 1 (j + 1),
              IsConcentratedHam n (nestedCommC Cprev Kprev k 1 (j + 1) (j + 1))
                (2 ^ (j + 1) * Kprev) ((j + 2) * k)
                (|((bernoulli r : ℝ) / (r.factorial : ℝ))| * ((j + 1 : ℝ) ^ r) *
                  ((α * d) ^ (j + 2) * t ^ (j + 1)))
                (((bernoulli r : ℝ) / (r.factorial : ℝ)) •
                  nestedCommSum (fun i => magnusTerm (interactionHam A B α) i t)
                    (interactionHam A B α t) r (j + 1)) := by
            intro r hr
            rw [Finset.mem_Icc] at hr
            have hnc := isConcentratedHam_nestedCommSum (by linarith) hKprev_pos hk le_rfl
              (mul_nonneg (mul_nonneg hα hd) ht.1) (mul_nonneg hα hd) hX hY r (j + 1) le_rfl
            have hmax_eq : (max (j + 1 : ℕ) 1 : ℝ) = (j + 1 : ℝ) := by
              have : max (j + 1) 1 = j + 1 := max_eq_left (Nat.succ_pos j)
              exact_mod_cast this
            rw [hmax_eq] at hnc
            have hnc_ge : Cprev ≤ nestedCommC Cprev Kprev k 1 (j + 1) r :=
              nestedCommC_ge_base Cprev Kprev k 1 (j + 1) (by linarith) hKprev_pos hk le_rfl r
            have hmono := hnc.mono (by linarith)
              (nestedCommC_mono_r Cprev Kprev k 1 (j + 1) (by linarith) hKprev_pos hk le_rfl hr.2)
              (by positivity)
              (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr.2) hKprev_pos.le)
              le_rfl
            have hsm := hmono.smul_real ((bernoulli r : ℝ) / (r.factorial : ℝ))
            have hdeg_eq : |((bernoulli r : ℝ) / (r.factorial : ℝ))| *
                  ((j + 1 : ℝ) ^ r * (α * d * t) ^ (j + 1) * (α * d)) =
                |((bernoulli r : ℝ) / (r.factorial : ℝ))| * (j + 1 : ℝ) ^ r *
                  ((α * d) ^ (j + 2) * t ^ (j + 1)) := by
              rw [mul_pow, pow_succ (α * d) (j + 1)]; ring
            have hloc_eq : (j + 1 + 1) * k = (j + 2) * k := rfl
            rw [hdeg_eq, hloc_eq] at hsm
            exact hsm
          have ht0 : 0 ≤ t := ht.1
          have hC_nn : 0 ≤ nestedCommC Cprev Kprev k 1 (j + 1) (j + 1) :=
            (by linarith : (0 : ℝ) ≤ Cprev).trans
              (nestedCommC_ge_base Cprev Kprev k 1 (j + 1) (by linarith) hKprev_pos hk le_rfl _)
          have hsum := isConcentratedHam_finset_sum (Finset.Icc 1 (j + 1))
            (fun r => |((bernoulli r : ℝ) / (r.factorial : ℝ))| * ((j + 1 : ℝ) ^ r) *
              ((α * d) ^ (j + 2) * t ^ (j + 1)))
            (fun r => ((bernoulli r : ℝ) / (r.factorial : ℝ)) •
              nestedCommSum (fun i => magnusTerm (interactionHam A B α) i t)
                (interactionHam A B α t) r (j + 1))
            (fun _ _ => by positivity) hterm
          have hdeg_le : (∑ r ∈ Finset.Icc 1 (j + 1),
                |((bernoulli r : ℝ) / (r.factorial : ℝ))| * ((j + 1 : ℝ) ^ r) *
                  ((α * d) ^ (j + 2) * t ^ (j + 1))) ≤
              Mfac * ((α * d) ^ (j + 2) * t ^ (j + 1)) := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [Mfac]; linarith
          have hsum' := hsum.mono hC_nn le_rfl (by positivity) le_rfl hdeg_le
          let g : ℝ := Mfac ^ ((1 : ℝ) / (((j + 2) * k : ℕ) : ℝ))
          have hg_pos : 0 < g := Real.rpow_pos_of_pos hM_pos _
          have hg_pow : g ^ ((j + 2) * k) = Mfac := by
            dsimp only [g]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
            have hne : (((j + 2) * k : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (show (j + 2) * k ≠ 0 by nlinarith)
            rw [one_div_mul_cancel hne, Real.rpow_one]
          have hg_le : g ≤ Mfac := by
            dsimp only [g]
            have hge1 : (1 : ℝ) ≤ (((j + 2) * k : ℕ) : ℝ) := by
              exact_mod_cast (show 1 ≤ (j + 2) * k by nlinarith)
            calc Mfac ^ ((1 : ℝ) / (((j + 2) * k : ℕ) : ℝ))
                ≤ Mfac ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM_ge1
                  (div_le_one_of_le₀ hge1 (by linarith))
              _ = Mfac := Real.rpow_one Mfac
          have hres := hsum'.rescale hg_pos
          rw [hg_pow, mul_div_cancel_left₀ _ hM_pos.ne'] at hres
          have hcle : g * nestedCommC Cprev Kprev k 1 (j + 1) (j + 1) ≤
              magnusConcC χ k T (j + 2) := by
            unfold magnusConcC
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hg_le hC_nn
          have hKeq : 2 ^ (j + 1) * Kprev = magnusConcK χ (j + 2) := rfl
          rw [hKeq] at hres
          simpa only [Nat.add_sub_cancel] using
            hres.mono (by positivity) hcle (magnusConcK_pos hχ (j + 2)) le_rfl le_rfl
    intro t ht
    refine ⟨hderiv t ht, ?_⟩
    rw [magnusTerm_eq_integral_magnusDeriv]
    have hcont : ContinuousOn (magnusDeriv (interactionHam A B α) q) (Set.Icc 0 t) :=
      (continuous_magnusDeriv (continuous_interactionHam A B α) q).continuousOn
    have hmem : ∀ s ∈ Set.Icc (0 : ℝ) t,
        IsConcentratedHam n (magnusConcC χ k T q) (magnusConcK χ q) (q * k)
          ((α * d) ^ q * t ^ (q - 1)) (magnusDeriv (interactionHam A B α) q s) := by
      intro s hs
      have hds := hderiv s ⟨hs.1, hs.2.trans ht.2⟩
      exact hds.mono (by linarith [magnusConcC_ge_one hχ hk hT q]) le_rfl
        (magnusConcK_pos hχ q) le_rfl
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 (q - 1)) (by positivity))
    have hint := isConcentratedHam_intervalIntegral
      (by linarith [magnusConcC_ge_one hχ hk hT q]) (magnusConcK_pos hχ q)
      (by nlinarith) ht.1 hcont hmem
    have hdeg_eq : t * ((α * d) ^ q * t ^ (q - 1)) = (α * d * t) ^ q := by
      have : t * t ^ (q - 1) = t ^ q := by
        rw [← pow_succ', show q - 1 + 1 = q by omega]
      calc t * ((α * d) ^ q * t ^ (q - 1)) = (α * d) ^ q * (t * t ^ (q - 1)) := by ring
        _ = (α * d) ^ q * t ^ q := by rw [this]
        _ = (α * d * t) ^ q := (mul_pow (α * d) t q).symm
    rwa [hdeg_eq] at hint

/-- Corollary `cor:Omega-structure` (Appendix E, main.tex:L1091):
`Ω_q'(t) ∈ H(c_q, κ_q, q k, (α d)^q t^{q-1})` for `q ≥ 1` and `0 ≤ t ≤ T`. -/
theorem isConcentratedHam_magnusDeriv {n χ k q : ℕ} {α d T t : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hα : 0 ≤ α) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hA : IsGeometricallyLocal n χ A) (hB : IsKLocal n k d B) :
    IsConcentratedHam n (magnusConcC χ k T q) (magnusConcK χ q) (q * k)
      ((α * d) ^ q * t ^ (q - 1)) (magnusDeriv (interactionHam A B α) q t) :=
  (isConcentratedHam_magnus_pair hχ hk hα hd hT hA hB q hq t ht).1

/-- Corollary `cor:Omega-structure` (Appendix E, main.tex:L1090):
`Ω_q(t) ∈ H(c_q, κ_q, q k, (α d t)^q)` for `q ≥ 1` and `0 ≤ t ≤ T`. -/
theorem isConcentratedHam_magnusTerm {n χ k q : ℕ} {α d T t : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hα : 0 ≤ α) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hA : IsGeometricallyLocal n χ A) (hB : IsKLocal n k d B) :
    IsConcentratedHam n (magnusConcC χ k T q) (magnusConcK χ q) (q * k)
      ((α * d * t) ^ q) (magnusTerm (interactionHam A B α) q t) :=
  (isConcentratedHam_magnus_pair hχ hk hα hd hT hA hB q hq t ht).2

/-- Corollary `cor:Omega-structure` (Appendix E, main.tex:L1096):
the truncated Magnus operator `∑_{j=1}^q Ω_j(t)` belongs to
`H(c'_q, κ_q, q k, α d t)` whenever `α d t ≤ 1` and `0 ≤ t ≤ T`. -/
theorem isConcentratedHam_truncatedMagnus {n χ k q : ℕ} {α d T t : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hα : 0 ≤ α) (hd : 0 ≤ d) (hT : 0 ≤ T)
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hsmall : α * d * t ≤ 1)
    (hA : IsGeometricallyLocal n χ A) (hB : IsKLocal n k d B) :
    IsConcentratedHam n (magnusConcC χ k T q * (q : ℝ)) (magnusConcK χ q) (q * k)
      (α * d * t) (truncatedMagnus (interactionHam A B α) q t) := by
  rw [truncatedMagnus_eq]
  have hCq1 : 1 ≤ magnusConcC χ k T q := magnusConcC_ge_one hχ hk hT q
  have hKq_pos : 0 < magnusConcK χ q := magnusConcK_pos hχ q
  have hterm : ∀ j ∈ Finset.Icc 1 q,
      IsConcentratedHam n (magnusConcC χ k T q) (magnusConcK χ q) (q * k) (α * d * t)
        (magnusTerm (interactionHam A B α) j t) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hΩj := isConcentratedHam_magnusTerm hχ hk hj.1 hα hd hT ht hA hB
    have hpow_le : (α * d * t) ^ j ≤ α * d * t := by
      have hnn : 0 ≤ α * d * t := mul_nonneg (mul_nonneg hα hd) ht.1
      calc (α * d * t) ^ j ≤ (α * d * t) ^ 1 := pow_le_pow_of_le_one hnn hsmall hj.1
        _ = α * d * t := pow_one _
    have hmono := hΩj.mono (by linarith [magnusConcC_ge_one hχ hk hT j])
      (magnusConcC_mono hχ hk hT hj.2) (magnusConcK_pos hχ j)
      (magnusConcK_mono hχ hj.2) hpow_le
    exact hmono.pad (by nlinarith) (Nat.mul_le_mul_right k hj.2) hCq1
  have hsum := isConcentratedHam_finset_sum (Finset.Icc 1 q) (fun _ => α * d * t)
    (fun j => magnusTerm (interactionHam A B α) j t)
    (fun _ _ => mul_nonneg (mul_nonneg hα hd) ht.1) hterm
  have hsum_deg : ∑ _j ∈ Finset.Icc 1 q, α * d * t = (q : ℝ) * (α * d * t) := by
    rw [Finset.sum_const, Nat.card_Icc, show q + 1 - 1 = q by omega, nsmul_eq_mul]
  rw [hsum_deg] at hsum
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let g : ℝ := (q : ℝ) ^ ((1 : ℝ) / ((q * k : ℕ) : ℝ))
  have hg_pos : 0 < g := Real.rpow_pos_of_pos hq_pos _
  have hg_pow : g ^ (q * k) = (q : ℝ) := by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    have hne : ((q * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show q * k ≠ 0 by nlinarith)
    rw [one_div_mul_cancel hne, Real.rpow_one]
  have hg_le : g ≤ (q : ℝ) := by
    dsimp only [g]
    have hge1 : (1 : ℝ) ≤ ((q * k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ q * k by nlinarith)
    calc (q : ℝ) ^ ((1 : ℝ) / ((q * k : ℕ) : ℝ))
        ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq_ge1
          (div_le_one_of_le₀ hge1 (by linarith))
      _ = (q : ℝ) := Real.rpow_one _
  have hres := hsum.rescale hg_pos
  rw [hg_pow, mul_div_cancel_left₀ _ hq_pos.ne'] at hres
  have hcle : g * magnusConcC χ k T q ≤ magnusConcC χ k T q * (q : ℝ) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hg_le (by linarith)
  exact hres.mono (by positivity) hcle hKq_pos le_rfl le_rfl

end MagnusOperatorStructure

section GeometricallyLocalMagnusApprox

/-- Explicit site-and-radius amplitude for the continuous Heisenberg evolution of a geometrically
local Hamiltonian `B` of interaction range `χ_B` under a geometrically local Hamiltonian `A` of
interaction range `χ ≥ 1` on `[0, T]`. -/
def geoHeisenbergAmp (χ χ_B : ℕ) (T : ℝ) : ℝ :=
  4 * (2 * (χ_B : ℝ) + 1) * Real.exp (liebRobinsonVel χ * T + (χ_B : ℝ) / (χ : ℝ))

lemma geoHeisenbergAmp_ge_four {χ χ_B : ℕ} {T : ℝ} (hχ : 1 ≤ χ) (hT : 0 ≤ T) :
    4 ≤ geoHeisenbergAmp χ χ_B T := by
  unfold geoHeisenbergAmp
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have h1 : (1 : ℝ) ≤ 2 * (χ_B : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) χ_B]
  have h2 : (1 : ℝ) ≤ Real.exp (liebRobinsonVel χ * T + (χ_B : ℝ) / (χ : ℝ)) :=
    Real.one_le_exp (add_nonneg (mul_nonneg (liebRobinsonVel_pos χ).le hT) (by positivity))
  nlinarith

/-- Continuous site-and-radius decomposition of `heisenbergEvol A τ B` for geometrically local
`A` (range `χ ≥ 1`) and `B` (range `χ_B`) with `0 ≤ τ ≤ T`, decaying with length `2 χ`. -/
private lemma exists_continuous_site_decomp_heisenberg {n χ χ_B : ℕ} {T : ℝ}
    {A B : QubitOp n} (hχ : 1 ≤ χ) (hT : 0 ≤ T)
    (hA : IsGeometricallyLocal n χ A) (hB : IsGeometricallyLocal n χ_B B) :
    ∃ f : ℕ → ℕ → ℝ → QubitOp n,
      (∀ i r, Continuous (f i r)) ∧
      (∀ i ∈ Lattice n, ∀ r τ, SupportedOn n (ball n i r) (f i r τ)) ∧
      (∀ i ∈ Lattice n, ∀ r : ℕ, ∀ τ ∈ Set.Icc (0 : ℝ) T,
        ‖f i r τ‖ ≤ geoHeisenbergAmp χ χ_B T * Real.exp (-(r : ℝ) / (2 * (χ : ℝ)))) ∧
      (∀ i ∈ Lattice n, ∀ τ : ℝ, Summable (fun r : ℕ => f i r τ)) ∧
      (∀ τ : ℝ, heisenbergEvol A τ B = ∑ i ∈ Lattice n, ∑' r : ℕ, f i r τ) := by
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  rcases isGeometricallyLocal_iff.mp hB with ⟨S, hB_term, rfl, hprop⟩
  let f : ℕ → ℕ → ℝ → QubitOp n := fun i r τ =>
    projectorShell n i (heisenbergEvol A τ (hB_term i)) r
  refine ⟨f, fun i r => continuous_projectorShell (continuous_heisenbergEvol A (hB_term i)),
    fun i _ r τ => supportedOn_projectorShell _ r, fun i hi r τ hτ => ?_,
    fun i hi τ => (hasSum_projectorShell hi (heisenbergEvol A τ (hB_term i))).summable,
    fun τ => ?_⟩
  · have hp := hprop i hi
    have hsub : S i ⊆ ball n i χ_B := fun x hx =>
      mem_ball.mpr ⟨Finset.mem_range.mp (hp.2.2.1 hx),
        Nat.dist_comm x i ▸ hp.2.2.2.2.1 x hx i hp.2.2.2.1⟩
    have hsupp : SupportedOn n (ball n i χ_B) (hB_term i) :=
      hp.2.2.2.2.2.mono hsub (ball_subset_lattice n i χ_B)
    have hBnorm : ‖hB_term i‖ ≤ 1 := hp.2.1
    have hv_le : Real.exp (liebRobinsonVel χ * |τ|) ≤ Real.exp (liebRobinsonVel χ * T) := by
      rw [abs_of_nonneg hτ.1]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 (liebRobinsonVel_pos χ).le)
    have hexp_half : Real.exp (-(r : ℝ) / (χ : ℝ)) ≤ Real.exp (-(r : ℝ) / (2 * (χ : ℝ))) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg r) hχ_pos (by linarith)
    suffices h1 : ‖f i r τ‖ ≤ geoHeisenbergAmp χ χ_B T * Real.exp (-(r : ℝ) / (χ : ℝ)) by
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_half (by unfold geoHeisenbergAmp; positivity))
    by_cases hle : r ≤ χ_B
    · have hf_le2 : ‖f i r τ‖ ≤ 2 := by
        dsimp only [f]
        rw [projectorShell_eq]
        split_ifs
        · calc ‖localProjector n i 0 (heisenbergEvol A τ (hB_term i))‖
              ≤ ‖heisenbergEvol A τ (hB_term i)‖ := norm_localProjector_le _ _ _ _
            _ = ‖hB_term i‖ := norm_heisenbergEvol hA.isHermitian τ _
            _ ≤ 2 := by linarith
        · calc ‖localProjector n i r (heisenbergEvol A τ (hB_term i)) -
                  localProjector n i (r - 1) (heisenbergEvol A τ (hB_term i))‖
              ≤ ‖localProjector n i r (heisenbergEvol A τ (hB_term i))‖ +
                  ‖localProjector n i (r - 1) (heisenbergEvol A τ (hB_term i))‖ := norm_sub_le _ _
            _ ≤ ‖heisenbergEvol A τ (hB_term i)‖ + ‖heisenbergEvol A τ (hB_term i)‖ :=
                add_le_add (norm_localProjector_le _ _ _ _) (norm_localProjector_le _ _ _ _)
            _ = 2 * ‖hB_term i‖ := by rw [norm_heisenbergEvol hA.isHermitian τ]; ring
            _ ≤ 2 := by linarith
      have hexp_ge1 : (1 : ℝ) ≤ Real.exp (liebRobinsonVel χ * T + (χ_B : ℝ) / (χ : ℝ)) *
          Real.exp (-(r : ℝ) / (χ : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have h1 : 0 ≤ liebRobinsonVel χ * T := mul_nonneg (liebRobinsonVel_pos χ).le hT
        have h2 : (r : ℝ) / (χ : ℝ) ≤ (χ_B : ℝ) / (χ : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle) hχ_pos.le
        rw [neg_div]; linarith
      have h4_ge2 : (2 : ℝ) ≤ 4 * (2 * (χ_B : ℝ) + 1) := by
        linarith [Nat.cast_nonneg (α := ℝ) χ_B]
      calc ‖f i r τ‖ ≤ 2 := hf_le2
        _ ≤ 4 * (2 * (χ_B : ℝ) + 1) * 1 := by linarith
        _ ≤ 4 * (2 * (χ_B : ℝ) + 1) *
              (Real.exp (liebRobinsonVel χ * T + (χ_B : ℝ) / (χ : ℝ)) *
                Real.exp (-(r : ℝ) / (χ : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
        _ = geoHeisenbergAmp χ χ_B T * Real.exp (-(r : ℝ) / (χ : ℝ)) := by
            unfold geoHeisenbergAmp; ring
    · push Not at hle
      set s : ℕ := r - χ_B
      have hs_pos : s ≠ 0 := by omega
      have hr_eq : r = χ_B + s := by omega
      have hr0 : r ≠ 0 := by omega
      have hsh := norm_shifted_shell_le (r₀ := χ_B) (s := s) hχ hA hsupp τ
      have hf_eq : f i r τ = if s = 0 then localProjector n i χ_B (heisenbergEvol A τ (hB_term i))
          else localProjector n i (χ_B + s) (heisenbergEvol A τ (hB_term i)) -
            localProjector n i (χ_B + s - 1) (heisenbergEvol A τ (hB_term i)) := by
        dsimp only [f]
        rw [projectorShell_eq]
        simp only [hr0, hs_pos, ↓reduceIte, ← hr_eq]
      rw [hf_eq]
      have hexp_eq : Real.exp (liebRobinsonVel χ * T) * Real.exp (-(s : ℝ) / (χ : ℝ)) =
          Real.exp (liebRobinsonVel χ * T + (χ_B : ℝ) / (χ : ℝ)) *
            Real.exp (-(r : ℝ) / (χ : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        have hscast : (s : ℝ) = (r : ℝ) - (χ_B : ℝ) := by
          rw [hr_eq, Nat.cast_add]; ring
        rw [hscast]; field_simp [hχ_pos.ne']; ring
      calc ‖if s = 0 then localProjector n i χ_B (heisenbergEvol A τ (hB_term i))
              else localProjector n i (χ_B + s) (heisenbergEvol A τ (hB_term i)) -
                localProjector n i (χ_B + s - 1) (heisenbergEvol A τ (hB_term i))‖
          ≤ 4 * (2 * (χ_B : ℝ) + 1) * ‖hB_term i‖ * Real.exp (liebRobinsonVel χ * |τ|) *
              Real.exp (-(s : ℝ) / (χ : ℝ)) := hsh
        _ ≤ 4 * (2 * (χ_B : ℝ) + 1) * 1 * Real.exp (liebRobinsonVel χ * T) *
              Real.exp (-(s : ℝ) / (χ : ℝ)) := by
            have h1 : 4 * (2 * (χ_B : ℝ) + 1) * ‖hB_term i‖ ≤ 4 * (2 * (χ_B : ℝ) + 1) * 1 :=
              mul_le_mul_of_nonneg_left hBnorm (by positivity)
            have h2 := mul_le_mul h1 hv_le (Real.exp_pos _).le (by positivity)
            exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = geoHeisenbergAmp χ χ_B T * Real.exp (-(r : ℝ) / (χ : ℝ)) := by
            unfold geoHeisenbergAmp
            rw [mul_one, mul_assoc (4 * (2 * (χ_B : ℝ) + 1)), hexp_eq]
            ring
  · rw [heisenbergEvol_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (hasSum_projectorShell hi (heisenbergEvol A τ (hB_term i))).tsum_eq.symm

/-- Corollary `cor:Omega-structure-geometrically-local` (Appendix E, lines 1102–1111):
if `A` and `B` are geometrically local Hamiltonians (of interaction ranges `χ ≥ 1` and `χ_B`),
then for every `q ≥ 1`, `T ≥ 0`, `t ∈ [0, T]`, `α ≥ 0`, and `R : ℕ`, there exist explicit
site-indexed skew-Hermitian operators `Ω_{loc, q, i}` supported on `intervalSupp n q R i`
(at most `q + R` qubits) whose sum `Ω_{loc, q} = ∑ i ∈ Lattice n, Ω_{loc, q, i}` satisfies:
1. `(Ω_{loc, q, i})ᴴ = -Ω_{loc, q, i}` (so `Ω_{loc, q}` is skew-Hermitian),
2. `SupportedOn n (intervalSupp n q R i) (Ω_{loc, q, i})` (`(intervalSupp n q R i).card ≤ q + R`),
3. `Ω_{loc, q} ∈ H(c_q, 2^{q+1} χ, q, (α t)^q)` (and hence `∈ H(c_q, 2^{q+1} χ, q, 1)` when
   `α t ≤ 1`), where `c_q` depends only on `(χ, χ_B, q, T)`, and
4. `‖Ω_q(t) - Ω_{loc, q}‖ ≤ C_q * n * t^q * α^q * exp (-R / (8 χ))`, where `C_q` depends only on
   `(χ, χ_B, q, T)`. -/
theorem approx_magnusTerm_geometrically_local {n χ χ_B q R : ℕ} {α T t : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hq : 1 ≤ q) (hα : 0 ≤ α) (hT : 0 ≤ T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hA : IsGeometricallyLocal n χ A) (hB : IsGeometricallyLocal n χ_B B) :
    let cgeo : ℝ := geoHeisenbergAmp χ χ_B T
    let Dq : ℝ := (2 : ℝ) ^ (q - 1) * (q : ℝ) * (16 * (2 * (χ : ℝ)) * (q : ℝ) + 1) ^ (q - 1) *
      (1 + 4 * (2 * (χ : ℝ))) ^ q
    let cq : ℝ := cgeo * Dq ^ ((1 : ℝ) / (q : ℝ)) * ((q.factorial : ℕ) : ℝ)
    let Cq : ℝ := (2 : ℝ) ^ (q - 1) * cgeo ^ q * (16 * (2 * (χ : ℝ)) * (q : ℝ) + 1) ^ (q - 1) *
      (1 + 4 * (2 * (χ : ℝ))) ^ q
    ∃ Ω_loc_site : ℕ → QubitOp n,
      (∀ i ∈ Lattice n, (Ω_loc_site i)ᴴ = -Ω_loc_site i) ∧
      (∀ i ∈ Lattice n, SupportedOn n (intervalSupp n q R i) (Ω_loc_site i)) ∧
      IsConcentratedHam n cq (2 ^ (q + 1) * (χ : ℝ)) q ((α * t) ^ q)
        (∑ i ∈ Lattice n, Ω_loc_site i) ∧
      ‖magnusTerm (interactionHam A B α) q t - ∑ i ∈ Lattice n, Ω_loc_site i‖ ≤
        Cq * (n : ℝ) * t ^ q * α ^ q * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by
  classical
  dsimp only
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have h2χ_pos : (0 : ℝ) < 2 * (χ : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne : q ≠ 0 := by omega
  set cgeo : ℝ := geoHeisenbergAmp χ χ_B T
  have hcgeo_pos : 0 < cgeo := by dsimp only [cgeo, geoHeisenbergAmp]; positivity
  set Dq : ℝ := (2 : ℝ) ^ (q - 1) * (q : ℝ) * (16 * (2 * (χ : ℝ)) * (q : ℝ) + 1) ^ (q - 1) *
    (1 + 4 * (2 * (χ : ℝ))) ^ q
  have hDq_pos : 0 < Dq := by dsimp only [Dq]; positivity
  set cq : ℝ := cgeo * Dq ^ ((1 : ℝ) / (q : ℝ)) * ((q.factorial : ℕ) : ℝ)
  set Cq : ℝ := (2 : ℝ) ^ (q - 1) * cgeo ^ q * (16 * (2 * (χ : ℝ)) * (q : ℝ) + 1) ^ (q - 1) *
    (1 + 4 * (2 * (χ : ℝ))) ^ q
  rcases exists_continuous_site_decomp_heisenberg hχ hT hA hB with
    ⟨f, hf_cont, hf_supp, hf_norm, hf_summ, hf_sum⟩
  let g : ℕ → ℕ → ℝ → QubitOp n := fun i r τ => (-Complex.I * (α : ℂ)) • f i r τ
  have hg_cont : ∀ i r, Continuous (g i r) := fun i r =>
    (hf_cont i r).const_smul (-Complex.I * (α : ℂ))
  have hg_supp : ∀ i ∈ Lattice n, ∀ r τ, SupportedOn n (ball n i r) (g i r τ) :=
    fun i hi r τ => (hf_supp i hi r τ).smul _
  have hg_norm : ∀ i ∈ Lattice n, ∀ r : ℕ, ∀ τ ∈ Set.Icc (0 : ℝ) T,
      ‖g i r τ‖ ≤ (α * cgeo) * Real.exp (-(r : ℝ) / (2 * (χ : ℝ))) := by
    intro i hi r τ hτ
    dsimp only [g]
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hα, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf_norm i hi r τ hτ) hα
  have hg_sum : ∀ τ : ℝ, interactionHam A B α τ = ∑ i ∈ Lattice n, ∑' r : ℕ, g i r τ := by
    intro τ
    rw [interactionHam_eq, hf_sum τ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    let Smap : QubitOp n →L[ℝ] QubitOp n :=
      ((-Complex.I * (α : ℂ)) • ContinuousLinearMap.id ℂ (QubitOp n)).restrictScalars ℝ
    have hmap := Smap.map_tsum (hf_summ i hi τ)
    simpa [Smap, g] using hmap
  -- Build raw site-grouped local Magnus approximation via Lemma 1 (`magnusTerm_eq_magnusPermTerm`)
  let wPerm : Equiv.Perm (Fin q) → ℝ := fun σ =>
    ((-1 : ℝ) ^ permDescents σ) / (((q - 1).choose (permDescents σ) : ℕ) : ℝ)
  have hwPerm_le : ∀ σ : Equiv.Perm (Fin q), |wPerm σ| ≤ 1 := fun σ => by
    have hd_le : permDescents σ ≤ q - 1 := by
      rw [permDescents_eq]
      exact (Finset.card_le_univ _).trans (by simp)
    have hchoose_ge1 : (1 : ℝ) ≤ (((q - 1).choose (permDescents σ) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos hd_le
    dsimp only [wPerm]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by linarith)]
    exact div_le_one_of_le₀ hchoose_ge1 (by linarith)
  let Vsite : Equiv.Perm (Fin q) → ℕ → (Fin q → ℝ) → QubitOp n := fun σ a τs =>
    approxIterCommSite q R (fun s i r => g i r (τs (σ s))) a
  have hVsite_cont : ∀ σ a, Continuous (Vsite σ a) := fun σ a =>
    continuous_approxIterCommSite fun s i r => (hg_cont i r).comp (continuous_apply (σ s))
  let Ω_raw_site : ℕ → QubitOp n := fun a =>
    ((1 : ℝ) / ((q : ℝ) ^ 2)) •
      ∑ σ : Equiv.Perm (Fin q), wPerm σ • simplexInt q (Vsite σ a) t
  let Ω_loc_site : ℕ → QubitOp n := fun a =>
    ((1 : ℝ) / 2) • (Ω_raw_site a - (Ω_raw_site a)ᴴ)
  -- 1. Skew-Hermiticity of each site term
  have hskew : ∀ a ∈ Lattice n, (Ω_loc_site a)ᴴ = -Ω_loc_site a := fun a _ => by
    dsimp only [Ω_loc_site]
    change star (((1 : ℝ) / 2) • (Ω_raw_site a - star (Ω_raw_site a))) = _
    rw [star_smul, star_trivial, star_sub, star_star, ← smul_neg, neg_sub]
    rfl
  -- 2. Support of each site term on `intervalSupp n q R a` (≤ q + R qubits)
  have hsupp_raw : ∀ a ∈ Lattice n, SupportedOn n (intervalSupp n q R a) (Ω_raw_site a) := by
    intro a _
    refine (supportedOn_sum (intervalSupp_subset_lattice n q R a) fun σ _ => ?_).smul_real _
    refine (supportedOn_simplexInt q t (hVsite_cont σ a) fun τs => ?_).smul_real _
    exact supportedOn_approxIterCommSite hq fun s i hi r => hg_supp i hi r (τs (σ s))
  have hsupp_loc : ∀ a ∈ Lattice n, SupportedOn n (intervalSupp n q R a) (Ω_loc_site a) :=
    fun a ha => ((hsupp_raw a ha).sub (hsupp_raw a ha).conjTranspose).smul_real _
  -- 3. Concentrated Hamiltonian membership of `∑ a ∈ Lattice n, Ω_loc_site a`
  have hVsum_conc : ∀ σ : Equiv.Perm (Fin q), ∀ τs : Fin q → ℝ,
      (∀ s, τs s ∈ Set.Icc (0 : ℝ) t) →
      IsConcentratedHam n (cgeo * Dq ^ ((1 : ℝ) / (q : ℝ))) (2 ^ (q + 1) * (χ : ℝ)) q (α ^ q)
        (∑ a ∈ Lattice n, Vsite σ a τs) := by
    intro σ τs hτs
    have hτsT : ∀ s, τs (σ s) ∈ Set.Icc (0 : ℝ) T := fun s =>
      ⟨(hτs (σ s)).1, (hτs (σ s)).2.trans ht.2⟩
    have hf_step := approx_iterated_lie_of_site_decomp (R := R) hq
      (mul_nonneg hα hcgeo_pos.le) h2χ_pos (fun s i r => g i r (τs (σ s)))
      (fun s i hi r => ⟨hg_supp i hi r (τs (σ s)), hg_norm i hi r (τs (σ s)) (hτsT s)⟩)
    have hkap_eq : (2 : ℝ) ^ q * (2 * (χ : ℝ)) = (2 : ℝ) ^ (q + 1) * (χ : ℝ) := by
      rw [pow_succ]; ring
    have hbase := hf_step.1
    rw [hkap_eq] at hbase
    rcases hα.eq_or_lt with rfl | hα_pos
    · have hzero_g : ∀ i ∈ Lattice n, ∀ r, g i r (τs (σ ⟨0, hq⟩)) = 0 := fun i _ r => by
        simp [g]
      have hzero_V : ∑ a ∈ Lattice n, Vsite σ a τs = 0 := by
        dsimp only [Vsite]
        rw [sum_approxIterCommSite_eq hq]
        refine Finset.sum_eq_zero fun p _ => ?_
        have hzero_all : ∀ s, g (p.1 s) (p.2 s) (τs (σ s)) = 0 := fun s => by simp [g]
        have hfun0 : (fun s => g (p.1 s) (p.2 s) (τs (σ s))) = fun _ => 0 := funext hzero_all
        rw [hfun0]
        cases q with
        | zero => omega
        | succ q =>
          cases q with
          | zero => simp [rightIterComm_one]
          | succ q => rw [rightIterComm_succ_succ, Ring.lie_def]; simp
      rw [hzero_V, zero_pow hq_ne]
      exact isConcentratedHam_zero le_rfl
    · have hres := hbase.rescale (g := α⁻¹) (inv_pos.mpr hα_pos)
      have hc_eq : α⁻¹ * (α * cgeo * Dq ^ ((1 : ℝ) / (q : ℝ))) =
          cgeo * Dq ^ ((1 : ℝ) / (q : ℝ)) := by
        field_simp [hα_pos.ne']
      have hd_eq : (1 : ℝ) / (α⁻¹) ^ q = α ^ q := by
        rw [inv_pow, div_inv_eq_mul, one_mul]
      rwa [hc_eq, hd_eq] at hres
  have ht0 : 0 ≤ t := ht.1
  have hraw_conc : IsConcentratedHam n cq (2 ^ (q + 1) * (χ : ℝ)) q ((α * t) ^ q)
      (∑ a ∈ Lattice n, Ω_raw_site a) := by
    have hsum_eq : ∑ a ∈ Lattice n, Ω_raw_site a =
        ((1 : ℝ) / ((q : ℝ) ^ 2)) •
          ∑ σ : Equiv.Perm (Fin q), wPerm σ •
            simplexInt q (fun τs => ∑ a ∈ Lattice n, Vsite σ a τs) t := by
      dsimp only [Ω_raw_site]
      rw [← Finset.smul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.smul_sum, simplexInt_sum (Lattice n) (fun a _ => hVsite_cont σ a) t]
    rw [hsum_eq]
    have hσ_conc : ∀ σ : Equiv.Perm (Fin q),
        IsConcentratedHam n (cgeo * Dq ^ ((1 : ℝ) / (q : ℝ))) (2 ^ (q + 1) * (χ : ℝ)) q
          ((α * t) ^ q)
          (wPerm σ • simplexInt q (fun τs => ∑ a ∈ Lattice n, Vsite σ a τs) t) := by
      intro σ
      have hcont_sum : Continuous (fun τs : Fin q → ℝ => ∑ a ∈ Lattice n, Vsite σ a τs) :=
        continuous_finset_sum_poly _ fun a _ => hVsite_cont σ a
      have hsimp := isConcentratedHam_simplexInt q hcont_sum (by positivity) (by positivity) hq
        (by positivity) ht.1 (hVsum_conc σ)
      have hsm := hsimp.smul_real (wPerm σ)
      have hd_le : |wPerm σ| * (t ^ q * α ^ q) ≤ (α * t) ^ q := by
        rw [mul_pow, mul_comm (α ^ q) (t ^ q)]
        calc |wPerm σ| * (t ^ q * α ^ q) ≤ 1 * (t ^ q * α ^ q) :=
              mul_le_mul_of_nonneg_right (hwPerm_le σ) (by positivity)
          _ = t ^ q * α ^ q := one_mul _
      exact hsm.mono (by positivity) le_rfl (by positivity) le_rfl hd_le
    have hsum_σ := isConcentratedHam_finset_sum Finset.univ (fun _ => (α * t) ^ q)
      (fun σ => wPerm σ • simplexInt q (fun τs => ∑ a ∈ Lattice n, Vsite σ a τs) t)
      (fun _ _ => by positivity) (fun σ _ => hσ_conc σ)
    have hsm_q2 := hsum_σ.smul_real ((1 : ℝ) / ((q : ℝ) ^ 2))
    have hdeg_le : |(1 : ℝ) / ((q : ℝ) ^ 2)| * ∑ _σ : Equiv.Perm (Fin q), (α * t) ^ q ≤
        ((q.factorial : ℕ) : ℝ) * (α * t) ^ q := by
      rw [abs_of_pos (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith
      have hdiv_le : (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ hq2 (by linarith)
      calc (1 : ℝ) / ((q : ℝ) ^ 2) * (((q.factorial : ℕ) : ℝ) * (α * t) ^ q)
          ≤ 1 * (((q.factorial : ℕ) : ℝ) * (α * t) ^ q) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        _ = ((q.factorial : ℕ) : ℝ) * (α * t) ^ q := one_mul _
    have hsum' := hsm_q2.mono (by positivity) le_rfl (by positivity) le_rfl hdeg_le
    have hqfac_ge1 : (1 : ℝ) ≤ ((q.factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos q
    have hqfac_pos : (0 : ℝ) < ((q.factorial : ℕ) : ℝ) := by linarith
    let gsc : ℝ := ((q.factorial : ℕ) : ℝ) ^ ((1 : ℝ) / (q : ℝ))
    have hgsc_pos : 0 < gsc := Real.rpow_pos_of_pos hqfac_pos _
    have hgsc_pow : gsc ^ q = ((q.factorial : ℕ) : ℝ) := by
      dsimp only [gsc]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqfac_pos.le, one_div_mul_cancel hq_pos.ne',
        Real.rpow_one]
    have hgsc_le : gsc ≤ ((q.factorial : ℕ) : ℝ) := by
      dsimp only [gsc]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      calc ((q.factorial : ℕ) : ℝ) ^ ((1 : ℝ) / (q : ℝ))
          ≤ ((q.factorial : ℕ) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hqfac_ge1 (div_le_one_of_le₀ hq1 (by linarith))
        _ = ((q.factorial : ℕ) : ℝ) := Real.rpow_one _
    have hres := hsum'.rescale hgsc_pos
    rw [hgsc_pow, mul_div_cancel_left₀ _ hqfac_pos.ne'] at hres
    have hcle : gsc * (cgeo * Dq ^ ((1 : ℝ) / (q : ℝ))) ≤ cq := by
      dsimp only [cq]; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hgsc_le (by positivity)
    exact hres.mono (by positivity) hcle (by positivity) le_rfl le_rfl
  have hloc_conc : IsConcentratedHam n cq (2 ^ (q + 1) * (χ : ℝ)) q ((α * t) ^ q)
      (∑ a ∈ Lattice n, Ω_loc_site a) := by
    have hEq : ∑ a ∈ Lattice n, Ω_loc_site a =
        ((1 : ℝ) / 2) • (∑ a ∈ Lattice n, Ω_raw_site a) +
          ((1 : ℝ) / 2) • (-(∑ a ∈ Lattice n, Ω_raw_site a)ᴴ) := by
      dsimp only [Ω_loc_site]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, Matrix.conjTranspose_sum, smul_sub,
        sub_eq_add_neg, smul_neg]
    rw [hEq]
    have hneg_adj : IsConcentratedHam n cq (2 ^ (q + 1) * (χ : ℝ)) q ((α * t) ^ q)
        (-(∑ a ∈ Lattice n, Ω_raw_site a)ᴴ) := by
      have h := hraw_conc.conjTranspose.smul_real (-1)
      simpa using h
    exact convex_isConcentratedHam n q cq (2 ^ (q + 1) * (χ : ℝ)) ((α * t) ^ q)
      hraw_conc hneg_adj (by norm_num) (by norm_num) (by norm_num)
  -- 4. Exponential error bound `‖Ω_q(t) - Ω_loc‖ ≤ Cq * n * t^q * α^q * exp (-R / (8 χ))`
  have herr_raw : ‖magnusTerm (interactionHam A B α) q t - ∑ a ∈ Lattice n, Ω_raw_site a‖ ≤
      Cq * (n : ℝ) * t ^ q * α ^ q * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by
    rw [magnusTerm_eq_magnusPermTerm (continuous_interactionHam A B α) q t,
      magnusPermTerm_pos _ hq_ne t]
    have hraw_eq : ∑ a ∈ Lattice n, Ω_raw_site a =
        ((1 : ℝ) / ((q : ℝ) ^ 2)) •
          ∑ σ : Equiv.Perm (Fin q), wPerm σ •
            simplexInt q (fun τs => ∑ a ∈ Lattice n, Vsite σ a τs) t := by
      dsimp only [Ω_raw_site]
      rw [← Finset.smul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.smul_sum, simplexInt_sum (Lattice n) (fun a _ => hVsite_cont σ a) t]
    rw [hraw_eq, ← smul_sub, ← Finset.sum_sub_distrib]
    have hcont_comm : ∀ σ : Equiv.Perm (Fin q),
        Continuous (fun τs : Fin q → ℝ =>
          rightIterComm q (fun s => interactionHam A B α (τs (σ s)))) := by
      intro σ
      have hgen : ∀ (m : ℕ) (idx : Fin m → Fin q),
          Continuous (fun τs : Fin q → ℝ =>
            rightIterComm m (fun s => interactionHam A B α (τs (idx s)))) := by
        intro m
        induction m with
        | zero => intro _; simpa [rightIterComm_zero] using continuous_const
        | succ m ihm =>
          intro idx
          cases m with
          | zero =>
            have hfun : (fun τs : Fin q → ℝ =>
                  rightIterComm 1 (fun s => interactionHam A B α (τs (idx s)))) =
                fun τs => interactionHam A B α (τs (idx 0)) := funext fun _ => rightIterComm_one _
            rw [hfun]
            exact (continuous_interactionHam A B α).comp (continuous_apply (idx 0))
          | succ m =>
            have hfun : (fun τs : Fin q → ℝ =>
                  rightIterComm (m + 2) (fun s => interactionHam A B α (τs (idx s)))) =
                fun τs => interactionHam A B α (τs (idx 0)) *
                    rightIterComm (m + 1) (fun s => interactionHam A B α (τs (idx s.succ))) -
                  rightIterComm (m + 1) (fun s => interactionHam A B α (τs (idx s.succ))) *
                    interactionHam A B α (τs (idx 0)) :=
              funext fun _ => by rw [rightIterComm_succ_succ, Ring.lie_def]
            rw [hfun]
            have h0 : Continuous (fun τs : Fin q → ℝ => interactionHam A B α (τs (idx 0))) :=
              (continuous_interactionHam A B α).comp (continuous_apply (idx 0))
            have hr := ihm (fun s => idx s.succ)
            exact (h0.mul hr).sub (hr.mul h0)
      exact hgen q σ
    have hterm_le : ∀ σ : Equiv.Perm (Fin q),
        ‖wPerm σ • simplexInt q (fun τs =>
            rightIterComm q (fun s => interactionHam A B α (τs (σ s)))) t -
          wPerm σ • simplexInt q (fun τs => ∑ a ∈ Lattice n, Vsite σ a τs) t‖ ≤
        (Cq * (n : ℝ) * α ^ q * Real.exp (-(R : ℝ) / (8 * (χ : ℝ)))) *
          t ^ q / (q.factorial : ℝ) := by
      intro σ
      rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      have hcont_V : Continuous (fun τs : Fin q → ℝ => ∑ a ∈ Lattice n, Vsite σ a τs) :=
        continuous_finset_sum_poly _ fun a _ => hVsite_cont σ a
      have hsub_int : simplexInt q (fun τs =>
              rightIterComm q (fun s => interactionHam A B α (τs (σ s)))) t -
            simplexInt q (fun τs => ∑ a ∈ Lattice n, Vsite σ a τs) t =
          simplexInt q (fun τs =>
            rightIterComm q (fun s => interactionHam A B α (τs (σ s))) -
              ∑ a ∈ Lattice n, Vsite σ a τs) t := by
        have hneg : simplexInt q (fun τs => -(∑ a ∈ Lattice n, Vsite σ a τs)) t =
            -(simplexInt q (fun τs => ∑ a ∈ Lattice n, Vsite σ a τs) t) := by
          have := simplexInt_real_smul q (-1 : ℝ) (fun τs => ∑ a ∈ Lattice n, Vsite σ a τs) t
          simpa using this
        have hcont_neg : Continuous (fun τs : Fin q → ℝ => -(∑ a ∈ Lattice n, Vsite σ a τs)) :=
          hcont_V.neg
        rw [sub_eq_add_neg, ← hneg, ← simplexInt_add q (hcont_comm σ) hcont_neg]
        simp_rw [sub_eq_add_neg]
      rw [hsub_int]
      have hpoint : ∀ τs : Fin q → ℝ, (∀ s, τs s ∈ Set.Icc (0 : ℝ) t) →
          ‖rightIterComm q (fun s => interactionHam A B α (τs (σ s))) -
            ∑ a ∈ Lattice n, Vsite σ a τs‖ ≤
          Cq * (n : ℝ) * α ^ q * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by
        intro τs hτs
        have hτsT : ∀ s, τs (σ s) ∈ Set.Icc (0 : ℝ) T := fun s =>
          ⟨(hτs (σ s)).1, (hτs (σ s)).2.trans ht.2⟩
        have hstep := approx_iterated_lie_of_site_decomp (R := R) hq
          (mul_nonneg hα hcgeo_pos.le) h2χ_pos (fun s i r => g i r (τs (σ s)))
          (fun s i hi r => ⟨hg_supp i hi r (τs (σ s)), hg_norm i hi r (τs (σ s)) (hτsT s)⟩)
        have hH_eq : (fun s : Fin q => ∑ i ∈ Lattice n, ∑' r : ℕ, g i r (τs (σ s))) =
            fun s => interactionHam A B α (τs (σ s)) := funext fun s => (hg_sum (τs (σ s))).symm
        have herr := hstep.2.2
        rw [hH_eq, norm_sub_rev] at herr
        calc ‖rightIterComm q (fun s => interactionHam A B α (τs (σ s))) -
                ∑ a ∈ Lattice n, Vsite σ a τs‖
            ≤ (2 : ℝ) ^ (q - 1) * (α * cgeo) ^ q *
                (16 * (2 * (χ : ℝ)) * (q : ℝ) + 1) ^ (q - 1) *
                (1 + 4 * (2 * (χ : ℝ))) ^ q * (n : ℝ) *
                Real.exp (-(R : ℝ) / (4 * (2 * (χ : ℝ)))) := herr
          _ = Cq * (n : ℝ) * α ^ q * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by
              dsimp only [Cq]
              rw [mul_pow, show 4 * (2 * (χ : ℝ)) = 8 * (χ : ℝ) by ring]
              ring
      have hint_le := norm_simplexInt_le q ((hcont_comm σ).sub hcont_V) (by positivity) ht.1 hpoint
      calc |wPerm σ| * ‖simplexInt q (fun τs =>
              rightIterComm q (fun s => interactionHam A B α (τs (σ s))) -
                ∑ a ∈ Lattice n, Vsite σ a τs) t‖
          ≤ 1 * ((Cq * (n : ℝ) * α ^ q * Real.exp (-(R : ℝ) / (8 * (χ : ℝ)))) *
              t ^ q / (q.factorial : ℝ)) :=
            mul_le_mul (hwPerm_le σ) hint_le (norm_nonneg _) zero_le_one
        _ = (Cq * (n : ℝ) * α ^ q * Real.exp (-(R : ℝ) / (8 * (χ : ℝ)))) *
              t ^ q / (q.factorial : ℝ) := one_mul _
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hq2_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
    have hqfac_ne : ((q.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    calc (1 : ℝ) / ((q : ℝ) ^ 2) *
          ‖∑ σ : Equiv.Perm (Fin q),
            (wPerm σ • simplexInt q (fun τs =>
                rightIterComm q (fun s => interactionHam A B α (τs (σ s)))) t -
              wPerm σ • simplexInt q (fun τs => ∑ a ∈ Lattice n, Vsite σ a τs) t)‖
        ≤ 1 * ∑ σ : Equiv.Perm (Fin q),
            ‖wPerm σ • simplexInt q (fun τs =>
                rightIterComm q (fun s => interactionHam A B α (τs (σ s)))) t -
              wPerm σ • simplexInt q (fun τs => ∑ a ∈ Lattice n, Vsite σ a τs) t‖ :=
          mul_le_mul (div_le_one_of_le₀ hq2_ge1 (by linarith)) (norm_sum_le _ _) (norm_nonneg _)
            zero_le_one
      _ ≤ ∑ _σ : Equiv.Perm (Fin q),
            ((Cq * (n : ℝ) * α ^ q * Real.exp (-(R : ℝ) / (8 * (χ : ℝ)))) *
              t ^ q / (q.factorial : ℝ)) := by
          rw [one_mul]; exact Finset.sum_le_sum fun σ _ => hterm_le σ
      _ = Cq * (n : ℝ) * t ^ q * α ^ q * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hqfac_ne]
  have herr_loc : ‖magnusTerm (interactionHam A B α) q t - ∑ a ∈ Lattice n, Ω_loc_site a‖ ≤
      Cq * (n : ℝ) * t ^ q * α ^ q * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by
    have hA_skew : ∀ s : ℝ, star (interactionHam A B α s) = -interactionHam A B α s := fun s =>
      interactionHam_skew hA.isHermitian hB.isHermitian α s
    have hΩ_skew : (magnusTerm (interactionHam A B α) q t)ᴴ =
        -magnusTerm (interactionHam A B α) q t :=
      (magnusTerm_skew (continuous_interactionHam A B α) hA_skew q t).2
    set Ωq := magnusTerm (interactionHam A B α) q t
    set Ωraw := ∑ a ∈ Lattice n, Ω_raw_site a
    have hloc_eq : ∑ a ∈ Lattice n, Ω_loc_site a = ((1 : ℝ) / 2) • (Ωraw - Ωrawᴴ) := by
      dsimp only [Ω_loc_site, Ωraw]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, Matrix.conjTranspose_sum]
    have hdiff_skew : Ωq - ((1 : ℝ) / 2) • (Ωraw - Ωrawᴴ) =
        ((1 : ℝ) / 2) • ((Ωq - Ωraw) - (Ωq - Ωraw)ᴴ) := by
      rw [conjTranspose_sub, hΩ_skew]
      have h2 : ((1 : ℝ) / 2) • (Ωq + Ωq) = Ωq := by
        rw [← two_smul ℝ Ωq, smul_smul]; norm_num
      calc Ωq - ((1 : ℝ) / 2) • (Ωraw - Ωrawᴴ)
          = ((1 : ℝ) / 2) • (Ωq + Ωq) - ((1 : ℝ) / 2) • (Ωraw - Ωrawᴴ) := by rw [h2]
        _ = ((1 : ℝ) / 2) • ((Ωq + Ωq) - (Ωraw - Ωrawᴴ)) := (smul_sub _ _ _).symm
        _ = ((1 : ℝ) / 2) • ((Ωq - Ωraw) - (-Ωq - Ωrawᴴ)) := by congr 1; abel
    rw [hloc_eq, hdiff_skew, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc ((1 : ℝ) / 2) * ‖(Ωq - Ωraw) - (Ωq - Ωraw)ᴴ‖
        ≤ ((1 : ℝ) / 2) * (‖Ωq - Ωraw‖ + ‖(Ωq - Ωraw)ᴴ‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ = ‖Ωq - Ωraw‖ := by
          have hst : ‖(Ωq - Ωraw)ᴴ‖ = ‖Ωq - Ωraw‖ := norm_star (Ωq - Ωraw)
          rw [hst]; ring
      _ ≤ Cq * (n : ℝ) * t ^ q * α ^ q * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := herr_raw
  exact ⟨Ω_loc_site, hskew, hsupp_loc, hloc_conc, herr_loc⟩

end GeometricallyLocalMagnusApprox

end Papers.arxiv_2404_02966
