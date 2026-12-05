module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Asadi, Richard Cleve, Eric Culf, Alex
   May, "Linear gate bounds against natural functions for position-verification",
   arXiv:2402.18648, https://arxiv.org/abs/2402.18648, DOI:
   https://doi.org/10.22331/q-2025-01-21-1604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit quadratic-node Lagrange dual polynomial for `OR_m`

This module constructs an explicit symmetric dual polynomial `dualOrFunc c d m` on `BitString m`
with `L₁` norm `1`, vanishing Fourier coefficients of degree `< d`, and correlation approaching
`1` with `OR_m` as `c → ∞`. It serves as the analytic input to Sherstov's pattern-matrix method
for Razborov's worst-case disjointness lower bound in `DisjointnessBound.lean`.

## Main definitions

* `Papers.arxiv_2402_18648.dualOrFunc`: symmetric dual function for `OR_m` of pure degree `≥ d`.

## Main results

* `Papers.arxiv_2402_18648.dualOrFunc_properties`: `L₁` normalization, degree-`< d`
  orthogonality, and explicit correlation lower bound with `OR_m`.
-/

public section

namespace Papers.arxiv_2402_18648

open Cslib Cslib.BitString

/-! ### Explicit quadratic-node Lagrange dual polynomial for `OR_m` -/

section DualPolynomial

/-- Quadratic interpolation nodes `t_0 = 0`, `t_{k+1} = 1 + c k²` for `k < d`. -/
private def quadNode (c d : ℕ) (j : Fin (d + 1)) : ℕ :=
  match j.1 with
  | 0 => 0
  | k + 1 => 1 + c * k ^ 2

private theorem quadNode_strictMono {c d : ℕ} (hc : 0 < c) : StrictMono (quadNode c d) := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ hab
  change a < b at hab
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b' => simp [quadNode]
  | succ a' =>
    cases b with
    | zero => omega
    | succ b' =>
      simp only [quadNode]
      have hlt : a' < b' := by omega
      have hsq : a' ^ 2 < b' ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      have hmul : c * a' ^ 2 < c * b' ^ 2 := Nat.mul_lt_mul_of_pos_left hsq hc
      omega

private theorem quadNode_le_max {c d : ℕ} (hd : 1 ≤ d) (j : Fin (d + 1)) :
    quadNode c d j ≤ 1 + c * (d - 1) ^ 2 := by
  rcases j with ⟨a, ha⟩
  cases a with
  | zero => simp [quadNode]
  | succ a' =>
    simp only [quadNode]
    have hle : a' ≤ d - 1 := by omega
    have hsq : a' ^ 2 ≤ (d - 1) ^ 2 := Nat.pow_le_pow_left hle 2
    exact Nat.add_le_add_left (Nat.mul_le_mul_left c hsq) 1

/-- Unnormalized Lagrange dual weights on `quadNode c d`. -/
private noncomputable def dualWeightRaw (c d : ℕ) (j : Fin (d + 1)) : ℝ :=
  (-1 : ℝ) ^ d * (∏ i ∈ Finset.univ.erase j, ((quadNode c d j : ℝ) - (quadNode c d i : ℝ)))⁻¹

/-- Leading coefficient of `Lagrange.basis` equals the product of inverse node differences. -/
private theorem coeff_lagrange_basis_card {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → ℝ) (j : ι) (hj : j ∈ s) :
    (Lagrange.basis s v j).coeff (s.card - 1) =
      ∏ i ∈ s.erase j, (v j - v i)⁻¹ := by
  unfold Lagrange.basis Lagrange.basisDivisor
  have hcard : (s.erase j).card = s.card - 1 := Finset.card_erase_of_mem hj
  rw [← hcard]
  -- Prove by Finset induction on `t` that `∏ i ∈ t, (X - C (v i)) / C (v j - v i)` has
  -- `coeff t.card = ∏ i ∈ t, (v j - v i)⁻¹` and `natDegree ≤ t.card`.
  suffices hgen : ∀ t : Finset ι,
      (∏ i ∈ t, Polynomial.C (v j - v i)⁻¹ * (Polynomial.X - Polynomial.C (v i))).natDegree ≤
        t.card ∧
      (∏ i ∈ t, Polynomial.C (v j - v i)⁻¹ * (Polynomial.X - Polynomial.C (v i))).coeff t.card =
        ∏ i ∈ t, (v j - v i)⁻¹ by
    exact (hgen (s.erase j)).2
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    set P := ∏ i ∈ t, Polynomial.C (v j - v i)⁻¹ * (Polynomial.X - Polynomial.C (v i))
    set L := Polynomial.C (v j - v a)⁻¹ * (Polynomial.X - Polynomial.C (v a))
    have hL_deg : L.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) (by simp))
    have hL_c1 : L.coeff 1 = (v j - v a)⁻¹ := by
      simp [L, Polynomial.coeff_C_mul]
    have hP_deg : P.natDegree ≤ t.card := ih.1
    refine ⟨(Polynomial.natDegree_mul_le).trans (by omega), ?_⟩
    rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (1, t.card)]
    · rw [hL_c1, ih.2]
    · intro ⟨p, q⟩ hpq hne
      rw [Finset.mem_antidiagonal] at hpq
      rcases lt_trichotomy p 1 with hp0 | rfl | hp2
      · have hq_gt : t.card < q := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_deg hq_gt), mul_zero]
      · exfalso; apply hne; ext <;> [rfl; omega]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hL_deg hp2), zero_mul]
    · intro h; exfalso; apply h; rw [Finset.mem_antidiagonal]; omega

/-- Orthogonality of `dualWeightRaw c d` to all polynomials of degree `< d`. -/
private theorem sum_dualWeightRaw_mul_eval_eq_zero {c d : ℕ} (hc : 0 < c)
    (P : Polynomial ℝ) (hdeg : P.natDegree < d) :
    ∑ j : Fin (d + 1), dualWeightRaw c d j * P.eval (quadNode c d j : ℝ) = 0 := by
  have hinj : Set.InjOn (fun j : Fin (d + 1) => (quadNode c d j : ℝ))
      ↑(Finset.univ : Finset (Fin (d + 1))) := by
    intro a _ b _ hab
    exact (quadNode_strictMono hc).injective (Nat.cast_injective hab)
  have hP_deg : P.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    by_cases hP0 : P = 0
    · subst hP0; simp
    · rw [Polynomial.degree_eq_natDegree hP0]
      exact_mod_cast (Nat.lt_succ_of_lt hdeg)
  have hinterp := Lagrange.eq_interpolate hinj hP_deg
  have hcoeff := congrArg (fun Q : Polynomial ℝ => Q.coeff d) hinterp
  have hlhs : P.coeff d = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
  rw [hlhs, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  have hrhs : ∑ j : Fin (d + 1), (Polynomial.C (P.eval (quadNode c d j : ℝ)) *
      Lagrange.basis Finset.univ (fun i : Fin (d + 1) => (quadNode c d i : ℝ)) j).coeff d =
      ∑ j : Fin (d + 1), P.eval (quadNode c d j : ℝ) *
        ∏ i ∈ Finset.univ.erase j, ((quadNode c d j : ℝ) - (quadNode c d i : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_C_mul]
    have hc_b := coeff_lagrange_basis_card (Finset.univ : Finset (Fin (d + 1)))
      (fun i => (quadNode c d i : ℝ)) j (Finset.mem_univ j)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hc_b
    rw [hc_b]
  rw [hrhs] at hcoeff
  unfold dualWeightRaw
  simp_rw [← Finset.prod_inv_distrib, mul_assoc, ← Finset.mul_sum]
  have hcomm : ∑ j : Fin (d + 1),
      (∏ i ∈ Finset.univ.erase j, ((quadNode c d j : ℝ) - (quadNode c d i : ℝ))⁻¹) *
        P.eval (quadNode c d j : ℝ) = 0 := by
    simpa only [mul_comm] using hcoeff.symm
  rw [hcomm, mul_zero]

/-- Elementary sum bound `∑_{k=1}^{n} 1 / k² ≤ 2`. -/
private theorem sum_inv_sq_le_two (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 (n + 1), ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd]
      norm_num
    | succ m' =>
      -- Prove the stronger telescoping bound `∑_{k=1}^{m} 1/k² ≤ 2 - 1/m` for `m ≥ 1`.
      suffices hstrong : ∀ N : ℕ, 1 ≤ N →
          ∑ k ∈ Finset.Ico 1 (N + 1), ((k : ℝ) ^ 2)⁻¹ ≤ 2 - (N : ℝ)⁻¹ by
        have h := hstrong (m' + 2) (by omega)
        have hpos : (0 : ℝ) ≤ ((m' + 2 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
      intro N hN
      induction N with
      | zero => omega
      | succ r ihr =>
        cases r with
        | zero => norm_num
        | succ r' =>
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r' + 2)]
          have hstep := ihr (by omega)
          have hr1 : (0 : ℝ) < (r' + 1 : ℕ) := by positivity
          have hr2 : (0 : ℝ) < (r' + 2 : ℕ) := by positivity
          have hdiff : (((r' + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
              ((r' + 1 : ℕ) : ℝ)⁻¹ - ((r' + 2 : ℕ) : ℝ)⁻¹ := by
            have h1 : ((r' + 1 : ℕ) : ℝ)⁻¹ - ((r' + 2 : ℕ) : ℝ)⁻¹ =
                1 / (((r' + 1 : ℕ) : ℝ) * ((r' + 2 : ℕ) : ℝ)) := by
              field_simp [hr1.ne', hr2.ne']
              push_cast; ring
            rw [h1, one_div, inv_le_inv₀ (by positivity) (by positivity)]
            push_cast; nlinarith
          linarith

/-- Elementary product bound `∏_{l=1}^D (1 + 1 / (c l²)) ≤ exp(2 / c)`. -/
private theorem prod_one_add_inv_sq_le_exp {c : ℕ} (hc : 0 < c) (D : ℕ) :
    ∏ l ∈ Finset.Ico 1 (D + 1), (1 + ((c : ℝ) * (l : ℝ) ^ 2)⁻¹) ≤ Real.exp (2 / (c : ℝ)) := by
  have h1 : ∏ l ∈ Finset.Ico 1 (D + 1), (1 + ((c : ℝ) * (l : ℝ) ^ 2)⁻¹) ≤
      ∏ l ∈ Finset.Ico 1 (D + 1), Real.exp (((c : ℝ) * (l : ℝ) ^ 2)⁻¹) := by
    gcongr with l _
    linarith [Real.add_one_le_exp (((c : ℝ) * (l : ℝ) ^ 2)⁻¹)]
  refine h1.trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hfac : ∑ l ∈ Finset.Ico 1 (D + 1), ((c : ℝ) * (l : ℝ) ^ 2)⁻¹ =
      (c : ℝ)⁻¹ * ∑ l ∈ Finset.Ico 1 (D + 1), ((l : ℝ) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by rw [mul_inv]
  rw [hfac, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_two D) (by positivity)

/-- Factorial inequality `(D!)² ≤ (D - k)! (D + k)!` for `k ≤ D`. -/
private theorem factorial_sq_le_sub_mul_add (D k : ℕ) (hk : k ≤ D) :
    D.factorial * D.factorial ≤ (D - k).factorial * (D + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    have hstep : (D - k).factorial * (D + k).factorial ≤
        (D - (k + 1)).factorial * (D + (k + 1)).factorial := by
      have h1 : D - k = (D - (k + 1)) + 1 := by omega
      have h2 : D + (k + 1) = (D + k) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
      have hle : D - (k + 1) + 1 ≤ D + k + 1 := by omega
      calc
        ((D - (k + 1) + 1) * (D - (k + 1)).factorial) * (D + k).factorial
            = (D - (k + 1)).factorial * ((D - (k + 1) + 1) * (D + k).factorial) := by ring
        _ ≤ (D - (k + 1)).factorial * ((D + k + 1) * (D + k).factorial) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hle)
    exact ih'.trans hstep

/-- Exact product identity:
`2 * k² * ∏_{l ∈ Ico 1 (D+1), l ≠ k} |k² - l²| = (D - k)! * (D + k)!` for `1 ≤ k ≤ D`. -/
private theorem prod_abs_sq_sub_eq_factorial {D k : ℕ} (hk1 : 1 ≤ k) (hkD : k ≤ D) :
    (2 : ℝ) * (k : ℝ) ^ 2 *
        ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, |(k : ℝ) ^ 2 - (l : ℝ) ^ 2| =
      ((D - k).factorial : ℝ) * ((D + k).factorial : ℝ) := by
  -- Split `|k² - l²| = |k - l| * (k + l)`.
  have hsplit : ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, |(k : ℝ) ^ 2 - (l : ℝ) ^ 2| =
      (∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, |(k : ℝ) - (l : ℝ)|) *
      (∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, ((k : ℝ) + (l : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [show (k : ℝ) ^ 2 - (l : ℝ) ^ 2 = ((k : ℝ) - (l : ℝ)) * ((k : ℝ) + (l : ℝ)) by ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + (l : ℝ))]
  -- Split the `|k - l|` product into `Ico 1 k` and `Ico (k + 1) (D + 1)`.
  have herase : (Finset.Ico 1 (D + 1)).erase k = Finset.Ico 1 k ∪ Finset.Ico (k + 1) (D + 1) := by
    ext l
    simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Ico (k + 1) (D + 1)) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_Ico] at h1 h2
    omega
  have hprod_lo : ∏ l ∈ Finset.Ico 1 k, |(k : ℝ) - (l : ℝ)| = ((k - 1).factorial : ℝ) := by
    have h1 : ∏ l ∈ Finset.Ico 1 k, |(k : ℝ) - (l : ℝ)| =
        ∏ r ∈ Finset.Ico 1 k, (r : ℝ) := by
      refine Finset.prod_bij (fun l _ => k - l) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_Ico] at hl ⊢; omega
      · intro l₁ hl₁ l₂ hl₂ h; simp only [Finset.mem_Ico] at hl₁ hl₂; omega
      · intro r hr; refine ⟨k - r, ?_, ?_⟩
        · simp only [Finset.mem_Ico] at hr ⊢; omega
        · simp only [Finset.mem_Ico] at hr; omega
      · intro l hl
        simp only [Finset.mem_Ico] at hl
        rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))),
          Nat.cast_sub (by omega)]
    rw [h1]
    have hfac (m : ℕ) : ∏ r ∈ Finset.Ico 1 (m + 1), (r : ℝ) = (m.factorial : ℝ) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ]
        push_cast; ring
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    exact hfac (k - 1)
  have hprod_hi : ∏ l ∈ Finset.Ico (k + 1) (D + 1), |(k : ℝ) - (l : ℝ)| =
      ((D - k).factorial : ℝ) := by
    have h1 : ∏ l ∈ Finset.Ico (k + 1) (D + 1), |(k : ℝ) - (l : ℝ)| =
        ∏ r ∈ Finset.Ico 1 (D - k + 1), (r : ℝ) := by
      refine Finset.prod_bij (fun l _ => l - k) ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_Ico] at hl ⊢; omega
      · intro l₁ hl₁ l₂ hl₂ h; simp only [Finset.mem_Ico] at hl₁ hl₂; omega
      · intro r hr; refine ⟨k + r, ?_, ?_⟩
        · simp only [Finset.mem_Ico] at hr ⊢; omega
        · omega
      · intro l hl
        simp only [Finset.mem_Ico] at hl
        rw [abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega))),
          Nat.cast_sub (by omega)]
    rw [h1]
    have hfac (m : ℕ) : ∏ r ∈ Finset.Ico 1 (m + 1), (r : ℝ) = (m.factorial : ℝ) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ]
        push_cast; ring
    exact hfac (D - k)
  -- Product of `(k + l)` over `l ∈ Ico 1 (D + 1)` equals `(D + k)! / k!`.
  have hprod_sum_full : ∀ M : ℕ,
      (k.factorial : ℝ) * ∏ l ∈ Finset.Ico 1 (M + 1), ((k : ℝ) + (l : ℝ)) =
        ((M + k).factorial : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ d + 1), ← mul_assoc, ih]
      have h1 : d + 1 + k = (d + k) + 1 := by omega
      rw [h1, Nat.factorial_succ]
      push_cast; ring
  have hk_mem : k ∈ Finset.Ico 1 (D + 1) := Finset.mem_Ico.mpr ⟨hk1, by omega⟩
  have hprod_sum_erase :
      ((k : ℝ) + (k : ℝ)) * ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, ((k : ℝ) + (l : ℝ)) =
        ∏ l ∈ Finset.Ico 1 (D + 1), ((k : ℝ) + (l : ℝ)) :=
    Finset.mul_prod_erase (Finset.Ico 1 (D + 1)) (fun l : ℕ => (k : ℝ) + (l : ℝ)) hk_mem
  have hk_fac : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq, Nat.factorial_succ]
    push_cast
    have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_eq.symm
    rw [this]
  have hprod_abs : ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, |(k : ℝ) - (l : ℝ)| =
      ((k - 1).factorial : ℝ) * ((D - k).factorial : ℝ) := by
    rw [herase, Finset.prod_union hdisj, hprod_lo, hprod_hi]
  rw [hsplit, hprod_abs]
  calc
    (2 : ℝ) * (k : ℝ) ^ 2 *
        (((k - 1).factorial : ℝ) * ((D - k).factorial : ℝ) *
          ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, ((k : ℝ) + (l : ℝ)))
        = ((D - k).factorial : ℝ) * (((k : ℝ) * ((k - 1).factorial : ℝ)) *
            (((k : ℝ) + (k : ℝ)) *
              ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, ((k : ℝ) + (l : ℝ)))) := by ring
    _ = ((D - k).factorial : ℝ) * ((k.factorial : ℝ) *
          ∏ l ∈ Finset.Ico 1 (D + 1), ((k : ℝ) + (l : ℝ))) := by
          rw [hk_fac, hprod_sum_erase]
    _ = ((D - k).factorial : ℝ) * ((D + k).factorial : ℝ) := by rw [hprod_sum_full D]

/-- Positivity of `dualWeightRaw c d 0`. -/
private theorem dualWeightRaw_zero_pos {c d : ℕ} (hc : 0 < c) :
    0 < dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ := by
  unfold dualWeightRaw
  have hprod : ∏ i ∈ Finset.univ.erase (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)),
      ((quadNode c d ⟨0, Nat.succ_pos d⟩ : ℝ) - (quadNode c d i : ℝ)) =
      (-1 : ℝ) ^ d * ∏ k : Fin d, ((1 + c * (k : ℕ) ^ 2 : ℕ) : ℝ) := by
    have hbij : ∏ i ∈ Finset.univ.erase (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)),
        ((quadNode c d ⟨0, Nat.succ_pos d⟩ : ℝ) - (quadNode c d i : ℝ)) =
        ∏ k : Fin d, (-(1 + c * (k : ℕ) ^ 2 : ℕ) : ℝ) := by
      refine Finset.prod_bij (fun i hi => ⟨i.1 - 1, by
          have hne : i.1 ≠ 0 := by
            intro h0
            exact (Finset.mem_erase.mp hi).1 (Fin.ext h0)
          omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 : i₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₁).1 (Fin.ext h0)
        have h2 : i₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₂).1 (Fin.ext h0)
        have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro k _
        refine ⟨⟨k.1 + 1, by omega⟩,
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩, by ext; simp⟩
      · intro i hi
        have hne : i.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        rcases i with ⟨a, ha⟩
        cases a with
        | zero => exact absurd rfl hne
        | succ a' => simp [quadNode]
    rw [hbij]
    have hneg : ∏ k : Fin d, (-((1 + c * (k : ℕ) ^ 2 : ℕ) : ℝ)) =
        ∏ k : Fin d, (-1 : ℝ) * ((1 + c * (k : ℕ) ^ 2 : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun k _ => by ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, mul_inv, ← mul_assoc]
  have hsign : (-1 : ℝ) ^ d * ((-1 : ℝ) ^ d)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero d (by norm_num))
  rw [hsign, one_mul]
  refine inv_pos.mpr (Finset.prod_pos fun k _ => ?_)
  positivity

/-- Exact `L₁`-ratio bound for `dualWeightRaw`:
`∑ j, |dualWeightRaw c d j| ≤ dualWeightRaw c d 0 * (1 + exp(2 / c) * (1 + 4 / c))`. -/
private theorem sum_abs_dualWeightRaw_le {c d : ℕ} (hc : 0 < c) (hd : 1 ≤ d) :
    ∑ j : Fin (d + 1), |dualWeightRaw c d j| ≤
      dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ * (1 + Real.exp (2 / (c : ℝ)) * (1 + 4 / (c : ℝ))) := by
  let D := d - 1
  have hd_eq : d = D + 1 := by omega
  have h0_pos : 0 < dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ := dualWeightRaw_zero_pos hc
  -- Compute `(dualWeightRaw c d 0)⁻¹ = ∏_{l=1}^D (1 + c l²)`.
  have h0_inv : (dualWeightRaw c d ⟨0, Nat.succ_pos d⟩)⁻¹ =
      ∏ l ∈ Finset.Ico 1 (D + 1), (1 + (c : ℝ) * (l : ℝ) ^ 2) := by
    have h0_eq : dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ =
        (∏ k : Fin d, (1 + (c : ℝ) * (k : ℕ) ^ 2))⁻¹ := by
      unfold dualWeightRaw
      have hprod : ∏ i ∈ Finset.univ.erase (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)),
          ((quadNode c d ⟨0, Nat.succ_pos d⟩ : ℝ) - (quadNode c d i : ℝ)) =
          (-1 : ℝ) ^ d * ∏ k : Fin d, (1 + (c : ℝ) * (k : ℕ) ^ 2) := by
        have hbij : ∏ i ∈ Finset.univ.erase (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)),
            ((quadNode c d ⟨0, Nat.succ_pos d⟩ : ℝ) - (quadNode c d i : ℝ)) =
            ∏ k : Fin d, (-1 : ℝ) * (1 + (c : ℝ) * (k : ℕ) ^ 2) := by
          refine Finset.prod_bij (fun i hi => ⟨i.1 - 1, by
              have hne : i.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
              omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro i₁ hi₁ i₂ hi₂ h
            have h1 : i₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₁).1 (Fin.ext h0)
            have h2 : i₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₂).1 (Fin.ext h0)
            have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro k _
            refine ⟨⟨k.1 + 1, by omega⟩,
              Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩,
              by ext; simp⟩
          · intro i hi
            have hne : i.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0)
            rcases i with ⟨a, ha⟩
            cases a with
            | zero => exact absurd rfl hne
            | succ a' => simp [quadNode]
        rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d (by norm_num)), one_mul]
    rw [h0_eq, inv_inv]
    have hsplit : ∏ k : Fin d, (1 + (c : ℝ) * (k : ℕ) ^ 2) =
        ∏ l ∈ Finset.Ico 1 (D + 1), (1 + (c : ℝ) * (l : ℝ) ^ 2) := by
      have h0_mem : (⟨0, hd⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.mul_prod_erase _ _ h0_mem]
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero, one_mul]
      refine Finset.prod_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
      · intro k hk
        have hne : k.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hk).1 (Fin.ext h0)
        simp only [Finset.mem_Ico]; omega
      · intro k₁ _ k₂ _ h; exact Fin.ext h
      · intro l hl
        simp only [Finset.mem_Ico] at hl
        exact ⟨⟨l, by omega⟩,
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    exact hsplit
  -- Bound `|dualWeightRaw c d 1| / dualWeightRaw c d 0 ≤ exp(2/c)`.
  have h1_bound :
      |dualWeightRaw c d ⟨1, by omega⟩| ≤
        dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ * Real.exp (2 / (c : ℝ)) := by
    rw [← div_le_iff₀' h0_pos, div_eq_inv_mul, h0_inv]
    unfold dualWeightRaw
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_inv,
      Finset.abs_prod]
    have hden : ∏ i ∈ Finset.univ.erase (⟨1, by omega⟩ : Fin (d + 1)),
        |(quadNode c d ⟨1, by omega⟩ : ℝ) - (quadNode c d i : ℝ)| =
        ∏ l ∈ Finset.Ico 1 (D + 1), ((c : ℝ) * (l : ℝ) ^ 2) := by
      have h0_mem : (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) ∈
          Finset.univ.erase (⟨1, by omega⟩ : Fin (d + 1)) :=
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ h0_mem]
      have hfac0 : |(quadNode c d ⟨1, by omega⟩ : ℝ) -
          (quadNode c d ⟨0, Nat.succ_pos d⟩ : ℝ)| = 1 := by
        simp [quadNode]
      rw [hfac0, one_mul]
      refine Finset.prod_bij (fun i _ => i.1 - 1) ?_ ?_ ?_ ?_
      · intro i hi
        have h1 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have h2 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        simp only [Finset.mem_Ico]; omega
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 : i₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₁).1 (Fin.ext h0)
        have h2 : i₂.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hi₂).1 (Fin.ext h0)
        exact Fin.ext (by omega)
      · intro l hl
        simp only [Finset.mem_Ico] at hl
        refine ⟨⟨l + 1, by omega⟩, ?_, by simp⟩
        exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff],
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega, Finset.mem_univ _⟩⟩
      · intro i hi
        have h1 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have h2 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        rcases i with ⟨a, ha⟩
        cases a with
        | zero => exact absurd rfl h1
        | succ a' =>
          simp only [quadNode, Nat.add_sub_cancel]
          rw [abs_sub_comm]
          have hsub : (1 + (c : ℝ) * (a' : ℝ) ^ 2) - 1 = (c : ℝ) * (a' : ℝ) ^ 2 := by ring
          push_cast
          simp only [mul_zero, add_zero, hsub]
          exact abs_of_nonneg (by positivity)
    rw [hden, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    have hterm : ∏ l ∈ Finset.Ico 1 (D + 1),
        (1 + (c : ℝ) * (l : ℝ) ^ 2) * ((c : ℝ) * (l : ℝ) ^ 2)⁻¹ =
        ∏ l ∈ Finset.Ico 1 (D + 1), (1 + ((c : ℝ) * (l : ℝ) ^ 2)⁻¹) := by
      refine Finset.prod_congr rfl fun l hl => ?_
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have hpos : (0 : ℝ) < (c : ℝ) * (l : ℝ) ^ 2 := by positivity
      field_simp [hpos.ne']
      ring
    rw [hterm]
    exact prod_one_add_inv_sq_le_exp hc D
  -- Bound `|dualWeightRaw c d (k + 1)| / dualWeightRaw c d 0 ≤ (2 / (c k²)) * exp(2 / c)`.
  have hk_bound (k : ℕ) (hk1 : 1 ≤ k) (hkD : k ≤ D) :
      |dualWeightRaw c d ⟨k + 1, by omega⟩| ≤
        dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ *
          (2 * ((c : ℝ) * (k : ℝ) ^ 2)⁻¹ * Real.exp (2 / (c : ℝ))) := by
    rw [← div_le_iff₀' h0_pos, div_eq_inv_mul, h0_inv]
    unfold dualWeightRaw
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_inv, Finset.abs_prod]
    let jk : Fin (d + 1) := ⟨k + 1, by omega⟩
    have h0_mem : (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) ∈ Finset.univ.erase jk :=
      Finset.mem_erase.mpr ⟨by simp [jk, Fin.ext_iff], Finset.mem_univ _⟩
    have h1_mem : (⟨1, by omega⟩ : Fin (d + 1)) ∈
        (Finset.univ.erase jk).erase ⟨0, Nat.succ_pos d⟩ :=
      Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff],
        Finset.mem_erase.mpr ⟨by simp [jk, Fin.ext_iff]; omega, Finset.mem_univ _⟩⟩
    have hden_split : ∏ i ∈ Finset.univ.erase jk, |(quadNode c d jk : ℝ) - (quadNode c d i : ℝ)| =
        (1 + (c : ℝ) * (k : ℝ) ^ 2) * ((c : ℝ) * (k : ℝ) ^ 2) *
          ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, ((c : ℝ) * |(k : ℝ) ^ 2 - (l : ℝ) ^ 2|) := by
      rw [← Finset.mul_prod_erase _ _ h0_mem, ← Finset.mul_prod_erase _ _ h1_mem, ← mul_assoc]
      have hf0 : |(quadNode c d jk : ℝ) - (quadNode c d ⟨0, Nat.succ_pos d⟩ : ℝ)| =
          1 + (c : ℝ) * (k : ℝ) ^ 2 := by
        simp only [jk, quadNode, Nat.cast_zero, sub_zero]
        push_cast
        exact abs_of_nonneg (by positivity)
      have hf1 : |(quadNode c d jk : ℝ) - (quadNode c d ⟨1, by omega⟩ : ℝ)| =
          (c : ℝ) * (k : ℝ) ^ 2 := by
        simp only [jk, quadNode]
        push_cast
        simp only [mul_zero, add_zero, add_sub_cancel_left]
        exact abs_of_nonneg (by positivity)
      rw [hf0, hf1]
      congr 1
      refine Finset.prod_bij (fun i _ => i.1 - 1) ?_ ?_ ?_ ?_
      · intro i hi
        have h1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        have hk' : i.1 ≠ k + 1 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1 (Fin.ext h)
        simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      · intro i₁ hi₁ i₂ hi₂ h
        have h0₁ : i₁.1 ≠ 0 := fun h0 =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi₁).2).1 (Fin.ext h0)
        have h0₂ : i₂.1 ≠ 0 := fun h0 =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp hi₂).2).1 (Fin.ext h0)
        exact Fin.ext (by omega)
      · intro l hl
        simp only [Finset.mem_erase, Finset.mem_Ico] at hl
        refine ⟨⟨l + 1, by omega⟩, ?_, by simp⟩
        refine Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; omega,
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff],
            Finset.mem_erase.mpr ⟨by simp [jk, Fin.ext_iff]; omega, Finset.mem_univ _⟩⟩⟩
      · intro i hi
        have h0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
        rcases i with ⟨a, ha⟩
        cases a with
        | zero => exact absurd rfl h0
        | succ a' =>
          simp only [jk, quadNode, Nat.add_sub_cancel]
          push_cast
          rw [show (1 + (c : ℝ) * (k : ℝ) ^ 2) - (1 + (c : ℝ) * (a' : ℝ) ^ 2) =
              (c : ℝ) * ((k : ℝ) ^ 2 - (a' : ℝ) ^ 2) by ring, abs_mul,
            abs_of_nonneg (Nat.cast_nonneg c)]
    have hden_ge : (1 + (c : ℝ) * (k : ℝ) ^ 2) * (2 : ℝ)⁻¹ *
        ∏ l ∈ Finset.Ico 1 (D + 1), ((c : ℝ) * (l : ℝ) ^ 2) ≤
        ∏ i ∈ Finset.univ.erase jk, |(quadNode c d jk : ℝ) - (quadNode c d i : ℝ)| := by
      rw [hden_split]
      have hcard_erase : ((Finset.Ico 1 (D + 1)).erase k).card = D - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_Ico.mpr ⟨hk1, by omega⟩), Nat.card_Ico]; omega
      have hprod_c : ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k,
          ((c : ℝ) * |(k : ℝ) ^ 2 - (l : ℝ) ^ 2|) =
          (c : ℝ) ^ (D - 1) * ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k,
            |(k : ℝ) ^ 2 - (l : ℝ) ^ 2| := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard_erase]
      have hprod_l : ∏ l ∈ Finset.Ico 1 (D + 1), ((c : ℝ) * (l : ℝ) ^ 2) =
          (c : ℝ) ^ D * ((D.factorial : ℝ) * (D.factorial : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel]
        congr 1
        have hsq : ∏ l ∈ Finset.Ico 1 (D + 1), (l : ℝ) ^ 2 =
            (∏ l ∈ Finset.Ico 1 (D + 1), (l : ℝ)) * (∏ l ∈ Finset.Ico 1 (D + 1), (l : ℝ)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l _ => sq (l : ℝ)
        have hfac (m : ℕ) : ∏ r ∈ Finset.Ico 1 (m + 1), (r : ℝ) = (m.factorial : ℝ) := by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ]
            push_cast; ring
        rw [hsq, hfac D]
      have hc_pow : (c : ℝ) * (c : ℝ) ^ (D - 1) = (c : ℝ) ^ D := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hfac_eq := prod_abs_sq_sub_eq_factorial hk1 hkD
      have hfac_le : (D.factorial : ℝ) * (D.factorial : ℝ) ≤
          ((D - k).factorial : ℝ) * ((D + k).factorial : ℝ) := by
        exact_mod_cast factorial_sq_le_sub_mul_add D k hkD
      rw [hprod_c, hprod_l]
      have hlhs_eq : (1 + (c : ℝ) * (k : ℝ) ^ 2) * ((c : ℝ) * (k : ℝ) ^ 2) *
          ((c : ℝ) ^ (D - 1) * ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, |(k : ℝ) ^ 2 - (l : ℝ) ^ 2|) =
          (1 + (c : ℝ) * (k : ℝ) ^ 2) * (2 : ℝ)⁻¹ * (c : ℝ) ^ D *
            ((2 : ℝ) * (k : ℝ) ^ 2 *
              ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, |(k : ℝ) ^ 2 - (l : ℝ) ^ 2|) := by
        calc
          _ = (1 + (c : ℝ) * (k : ℝ) ^ 2) * (2 : ℝ)⁻¹ * ((c : ℝ) * (c : ℝ) ^ (D - 1)) *
              ((2 : ℝ) * (k : ℝ) ^ 2 *
                ∏ l ∈ (Finset.Ico 1 (D + 1)).erase k, |(k : ℝ) ^ 2 - (l : ℝ) ^ 2|) := by ring
          _ = _ := by rw [hc_pow]
      rw [hlhs_eq, hfac_eq, mul_assoc]
      have hnn : 0 ≤ (1 + (c : ℝ) * (k : ℝ) ^ 2) * (2 : ℝ)⁻¹ * (c : ℝ) ^ D := by positivity
      calc
        (1 + (c : ℝ) * (k : ℝ) ^ 2) *
            ((2 : ℝ)⁻¹ * ((c : ℝ) ^ D * ((D.factorial : ℝ) * (D.factorial : ℝ))))
            = (1 + (c : ℝ) * (k : ℝ) ^ 2) * (2 : ℝ)⁻¹ * (c : ℝ) ^ D *
                ((D.factorial : ℝ) * (D.factorial : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hfac_le hnn
    have hden_pos : 0 < (1 + (c : ℝ) * (k : ℝ) ^ 2) * (2 : ℝ)⁻¹ *
        ∏ l ∈ Finset.Ico 1 (D + 1), ((c : ℝ) * (l : ℝ) ^ 2) := by
      refine mul_pos (by positivity) (Finset.prod_pos fun l hl => ?_)
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      positivity
    have hinv_le := inv_anti₀ hden_pos hden_ge
    have hnum_nn : 0 ≤ ∏ l ∈ Finset.Ico 1 (D + 1), (1 + (c : ℝ) * (l : ℝ) ^ 2) :=
      Finset.prod_nonneg fun _ _ => by positivity
    calc
      (∏ l ∈ Finset.Ico 1 (D + 1), (1 + (c : ℝ) * (l : ℝ) ^ 2)) *
          (∏ i ∈ Finset.univ.erase jk, |(quadNode c d jk : ℝ) - (quadNode c d i : ℝ)|)⁻¹
          ≤ (∏ l ∈ Finset.Ico 1 (D + 1), (1 + (c : ℝ) * (l : ℝ) ^ 2)) *
              ((1 + (c : ℝ) * (k : ℝ) ^ 2) * (2 : ℝ)⁻¹ *
                ∏ l ∈ Finset.Ico 1 (D + 1), ((c : ℝ) * (l : ℝ) ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_left hinv_le hnum_nn
      _ = (2 : ℝ) * (1 + (c : ℝ) * (k : ℝ) ^ 2)⁻¹ *
            ∏ l ∈ Finset.Ico 1 (D + 1), (1 + ((c : ℝ) * (l : ℝ) ^ 2)⁻¹) := by
            rw [mul_inv, mul_inv, inv_inv, ← Finset.prod_inv_distrib]
            have hmerge : (∏ l ∈ Finset.Ico 1 (D + 1), (1 + (c : ℝ) * (l : ℝ) ^ 2)) *
                (∏ l ∈ Finset.Ico 1 (D + 1), ((c : ℝ) * (l : ℝ) ^ 2)⁻¹) =
                ∏ l ∈ Finset.Ico 1 (D + 1), (1 + ((c : ℝ) * (l : ℝ) ^ 2)⁻¹) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun l hl => ?_
              have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
              have hpos : (0 : ℝ) < (c : ℝ) * (l : ℝ) ^ 2 := by positivity
              field_simp [hpos.ne']; ring
            rw [← hmerge]; ring
      _ ≤ 2 * ((c : ℝ) * (k : ℝ) ^ 2)⁻¹ * Real.exp (2 / (c : ℝ)) := by
            have hck_pos : 0 < (c : ℝ) * (k : ℝ) ^ 2 := by positivity
            have hinv_ck : (1 + (c : ℝ) * (k : ℝ) ^ 2)⁻¹ ≤ ((c : ℝ) * (k : ℝ) ^ 2)⁻¹ :=
              inv_anti₀ hck_pos (by linarith)
            have hexp := prod_one_add_inv_sq_le_exp hc D
            have hprod_nn : 0 ≤ ∏ l ∈ Finset.Ico 1 (D + 1), (1 + ((c : ℝ) * (l : ℝ) ^ 2)⁻¹) :=
              Finset.prod_nonneg fun _ _ => by positivity
            calc
              2 * (1 + (c : ℝ) * (k : ℝ) ^ 2)⁻¹ *
                  ∏ l ∈ Finset.Ico 1 (D + 1), (1 + ((c : ℝ) * (l : ℝ) ^ 2)⁻¹)
                  ≤ 2 * ((c : ℝ) * (k : ℝ) ^ 2)⁻¹ *
                      ∏ l ∈ Finset.Ico 1 (D + 1), (1 + ((c : ℝ) * (l : ℝ) ^ 2)⁻¹) := by
                    gcongr
              _ ≤ 2 * ((c : ℝ) * (k : ℝ) ^ 2)⁻¹ * Real.exp (2 / (c : ℝ)) := by
                    gcongr
  -- Sum over `j = 0`, `j = 1`, and `j = k + 2` (`k : Fin D`).
  have hsum_split : ∑ j : Fin (d + 1), |dualWeightRaw c d j| =
      |dualWeightRaw c d ⟨0, Nat.succ_pos d⟩| +
      |dualWeightRaw c d ⟨1, by omega⟩| +
      ∑ k : Fin D, |dualWeightRaw c d ⟨k.1 + 2, by omega⟩| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)))]
    have h1m : (⟨1, by omega⟩ : Fin (d + 1)) ∈
        Finset.univ.erase (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) :=
      Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1m, ← add_assoc]
    congr 1
    refine Finset.sum_bij (fun j hj => ⟨j.1 - 2, by
        have h1 : j.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have h0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
        omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro j₁ hj₁ j₂ hj₂ h
      have h1₁ : j₁.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj₁).1 (Fin.ext h)
      have h0₁ : j₁.1 ≠ 0 :=
        fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj₁).2).1 (Fin.ext h)
      have h1₂ : j₂.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj₂).1 (Fin.ext h)
      have h0₂ : j₂.1 ≠ 0 :=
        fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1 (Fin.ext h)
      have hv : j₁.1 - 2 = j₂.1 - 2 := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro k _
      refine ⟨⟨k.1 + 2, by omega⟩, ?_, by ext; simp⟩
      exact Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff],
        Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩⟩
    · intro j hj
      have h1 : j.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have h0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
      congr 2
      ext; dsimp; omega
  rw [hsum_split, abs_of_pos h0_pos]
  have htail : ∑ k : Fin D, |dualWeightRaw c d ⟨k.1 + 2, by omega⟩| ≤
      dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ * (Real.exp (2 / (c : ℝ)) * (4 / (c : ℝ))) := by
    have hsum_ico : ∑ k : Fin D, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
        ∑ r ∈ Finset.Ico 1 (D + 1), ((r : ℝ) ^ 2)⁻¹ := by
      refine Finset.sum_bij (fun k _ => k.1 + 1) ?_ ?_ ?_ ?_
      · intro k _; simp only [Finset.mem_Ico]; omega
      · intro k₁ _ k₂ _ h; exact Fin.ext (by omega)
      · intro r hr
        simp only [Finset.mem_Ico] at hr
        exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro _ _; rfl
    calc
      ∑ k : Fin D, |dualWeightRaw c d ⟨k.1 + 2, by omega⟩|
          ≤ ∑ k : Fin D,
              dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ *
                (2 * ((c : ℝ) * ((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ * Real.exp (2 / (c : ℝ))) :=
            Finset.sum_le_sum fun k _ => hk_bound (k.1 + 1) (by omega) (by have := k.2; omega)
      _ = dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ * (Real.exp (2 / (c : ℝ)) * (2 / (c : ℝ))) *
            ∑ k : Fin D, (((k.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_inv, div_eq_mul_inv]; ring
      _ = dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ * (Real.exp (2 / (c : ℝ)) * (2 / (c : ℝ))) *
            ∑ r ∈ Finset.Ico 1 (D + 1), ((r : ℝ) ^ 2)⁻¹ := by rw [hsum_ico]
      _ ≤ dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ * (Real.exp (2 / (c : ℝ)) * (2 / (c : ℝ))) * 2 := by
            gcongr
            exact sum_inv_sq_le_two D
      _ = dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ * (Real.exp (2 / (c : ℝ)) * (4 / (c : ℝ))) := by
            ring
  linarith

/-- Symmetric dual function `ψ : BitString m → ℝ` for `OR_m` of pure degree `≥ d`. -/
noncomputable def dualOrFunc (c d m : ℕ) (z : BitString m) : ℝ :=
  let Z := ∑ j : Fin (d + 1), |dualWeightRaw c d j|
  (∑ j : Fin (d + 1), if quadNode c d j = weight z then dualWeightRaw c d j / Z else 0) /
    (m.choose (weight z) : ℝ)

/-- Properties of `dualOrFunc c d m` needed for Sherstov's pattern-matrix lower bound. -/
theorem dualOrFunc_properties {c d m : ℕ} (hc : 0 < c) (hd : 1 ≤ d)
    (hm : 1 + c * (d - 1) ^ 2 ≤ m) :
    (∑ z : BitString m, |dualOrFunc c d m z| = 1) ∧
    (∀ S : Finset (Fin m), S.card < d → fourierCoeff (dualOrFunc c d m) S = 0) ∧
    (2 / (1 + Real.exp (2 / (c : ℝ)) * (1 + 4 / (c : ℝ))) ≤
      ∑ z : BitString m, dualOrFunc c d m z * signVal (decide (z ≠ 0))) := by
  let Z := ∑ j : Fin (d + 1), |dualWeightRaw c d j|
  have h0_pos : 0 < dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ := dualWeightRaw_zero_pos hc
  have hZ_pos : 0 < Z := lt_of_lt_of_le (abs_pos.mpr h0_pos.ne')
    (Finset.single_le_sum (f := fun j : Fin (d + 1) => |dualWeightRaw c d j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ (⟨0, Nat.succ_pos d⟩ : Fin (d + 1))))
  have hinj : Function.Injective (quadNode c d) := (quadNode_strictMono hc).injective
  have hcard_layer (t : ℕ) :
      (Finset.univ.filter fun z : BitString m => weight z = t).card = m.choose t := by
    have hbij : Finset.univ.filter (fun z : BitString m => weight z = t) =
        (Finset.powersetCard t (Finset.univ : Finset (Fin m))).map
          ⟨fun S i => decide (i ∈ S), fun S₁ S₂ h => by
            ext i; simpa using congrFun h i⟩ := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hz
        refine ⟨Finset.univ.filter fun i => z i = true, ?_, ?_⟩
        · simpa [weight] using hz
        · ext i
          change decide (i ∈ Finset.univ.filter fun j => z j = true) = z i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases z i <;> rfl
      · rintro ⟨S, hS, rfl⟩
        have heq : (Finset.univ.filter fun i : Fin m => decide (i ∈ S) = true) = S := by
          ext i; simp
        change (Finset.univ.filter fun i : Fin m => decide (i ∈ S) = true).card = t
        rw [heq]
        exact hS
    rw [hbij, Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose_pos (j : Fin (d + 1)) : (0 : ℝ) < (m.choose (quadNode c d j) : ℝ) := by
    exact_mod_cast Nat.choose_pos ((quadNode_le_max hd j).trans hm)
  -- Helper: collapsing any symmetric sum `∑ z, dualOrFunc c d m z * g (weight z)`.
  have hcollapse (g : ℕ → ℝ) :
      ∑ z : BitString m, dualOrFunc c d m z * g (weight z) =
        ∑ j : Fin (d + 1), (dualWeightRaw c d j / Z) * g (quadNode c d j) := by
    unfold dualOrFunc
    have hstep : ∑ z : BitString m,
        ((∑ j : Fin (d + 1), if quadNode c d j = weight z then dualWeightRaw c d j / Z else 0) /
          (m.choose (weight z) : ℝ)) * g (weight z) =
        ∑ j : Fin (d + 1), ∑ z : BitString m,
          if quadNode c d j = weight z then
            (dualWeightRaw c d j / Z) / (m.choose (weight z) : ℝ) * g (weight z) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hstep]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun z : BitString m => quadNode c d j = weight z) =
        Finset.univ.filter (fun z : BitString m => weight z = quadNode c d j) := by
      ext z; simp [eq_comm]
    rw [hfilt]
    have hconst : ∑ z ∈ Finset.univ.filter (fun z : BitString m => weight z = quadNode c d j),
        (dualWeightRaw c d j / Z) / (m.choose (weight z) : ℝ) * g (weight z) =
        ∑ _z ∈ Finset.univ.filter (fun z : BitString m => weight z = quadNode c d j),
          (dualWeightRaw c d j / Z) / (m.choose (quadNode c d j) : ℝ) * g (quadNode c d j) :=
      Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
    rw [hconst, Finset.sum_const, hcard_layer, nsmul_eq_mul]
    have hcp := (hchoose_pos j).ne'
    field_simp [hcp]
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `L₁` norm = 1.
    have habs_eq (z : BitString m) :
        |dualOrFunc c d m z| =
          (∑ j : Fin (d + 1), if quadNode c d j = weight z then |dualWeightRaw c d j| / Z else 0) /
            (m.choose (weight z) : ℝ) := by
      unfold dualOrFunc
      rw [abs_div,
        show |(m.choose (weight z) : ℝ)| = (m.choose (weight z) : ℝ) from
          abs_of_nonneg (Nat.cast_nonneg _)]
      congr 1
      by_cases hex : ∃ j : Fin (d + 1), quadNode c d j = weight z
      · obtain ⟨j₀, hj₀⟩ := hex
        have hl : ∑ j : Fin (d + 1),
            (if quadNode c d j = weight z then dualWeightRaw c d j / Z else 0) =
            dualWeightRaw c d j₀ / Z := by
          rw [Finset.sum_eq_single j₀]
          · simp [hj₀]
          · intro j _ hne
            have hneq : quadNode c d j ≠ weight z := fun h => hne (hinj (h.trans hj₀.symm))
            simp [hneq]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        have hr : ∑ j : Fin (d + 1),
            (if quadNode c d j = weight z then |dualWeightRaw c d j| / Z else 0) =
            |dualWeightRaw c d j₀| / Z := by
          rw [Finset.sum_eq_single j₀]
          · simp [hj₀]
          · intro j _ hne
            have hneq : quadNode c d j ≠ weight z := fun h => hne (hinj (h.trans hj₀.symm))
            simp [hneq]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        rw [hl, hr, abs_div, abs_of_pos hZ_pos]
      · push Not at hex
        simp [hex]
    simp_rw [habs_eq]
    have hstep : ∑ z : BitString m,
        (∑ j : Fin (d + 1), if quadNode c d j = weight z then |dualWeightRaw c d j| / Z else 0) /
          (m.choose (weight z) : ℝ) =
        ∑ j : Fin (d + 1), ∑ z : BitString m,
          if quadNode c d j = weight z then
            (|dualWeightRaw c d j| / Z) / (m.choose (weight z) : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hstep]
    have hsum : ∑ j : Fin (d + 1), ∑ z : BitString m,
        (if quadNode c d j = weight z then
          (|dualWeightRaw c d j| / Z) / (m.choose (weight z) : ℝ) else 0) =
        ∑ j : Fin (d + 1), |dualWeightRaw c d j| / Z := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun z : BitString m => quadNode c d j = weight z) =
          Finset.univ.filter (fun z : BitString m => weight z = quadNode c d j) := by
        ext z; simp [eq_comm]
      rw [hfilt]
      have hconst : ∑ z ∈ Finset.univ.filter (fun z : BitString m => weight z = quadNode c d j),
          (|dualWeightRaw c d j| / Z) / (m.choose (weight z) : ℝ) =
          ∑ _z ∈ Finset.univ.filter (fun z : BitString m => weight z = quadNode c d j),
            (|dualWeightRaw c d j| / Z) / (m.choose (quadNode c d j) : ℝ) :=
        Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
      rw [hconst, Finset.sum_const, hcard_layer, nsmul_eq_mul]
      have hcp := (hchoose_pos j).ne'
      field_simp [hcp]
    rw [hsum, ← Finset.sum_div, div_self hZ_pos.ne']
  · -- (2) Fourier coefficients vanish for `|S| < d`.
    intro S hS
    rw [fourierCoeff_eq_sum]
    have hlow : chi ℝ S ∈ lowDegree ℝ (Fin m) S.card := by
      -- `chi ℝ S x = ∏ i ∈ S, (1 - 2 * bitVal ℝ (x i))` has degree `≤ |S|`.
      have hchi : chi ℝ S = fun x => ∏ i ∈ S, (1 - 2 * bitVal ℝ (x i)) := by
        ext x
        rw [chi_eq_prod_signVal]
        refine Finset.prod_congr rfl fun i _ => signVal_eq_one_sub_two_mul_bitVal (x i)
      rw [hchi]
      clear hchi hS
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Finset.card_empty]
        exact one_mem_lowDegree (R := ℝ) (ι := Fin m) 0
      | @insert a T ha ih =>
        rw [Finset.card_insert_of_notMem ha]
        have h1 : (fun x : BitString m => ∏ i ∈ insert a T, (1 - 2 * bitVal ℝ (x i))) =
            (fun x : BitString m => (1 - 2 * bitVal ℝ (x a)) *
              ∏ i ∈ T, (1 - 2 * bitVal ℝ (x i))) := by
          ext x; exact Finset.prod_insert ha
        rw [h1]
        have hlin : (fun x : BitString m => 1 - 2 * bitVal ℝ (x a)) ∈ lowDegree ℝ (Fin m) 1 := by
          have hc1 : (fun _ : BitString m => (1 : ℝ)) ∈ lowDegree ℝ (Fin m) 1 :=
            one_mem_lowDegree 1
          have hba : (fun x : BitString m => bitVal ℝ (x a)) ∈ lowDegree ℝ (Fin m) 1 := by
            rw [← monomial_singleton]
            exact monomial_mem_lowDegree (by simp)
          have hsub := (lowDegree ℝ (Fin m) 1).sub_mem hc1
            ((lowDegree ℝ (Fin m) 1).smul_mem 2 hba)
          exact hsub
        change ((fun x : BitString m => 1 - 2 * bitVal ℝ (x a)) *
            (fun x : BitString m => ∏ i ∈ T, (1 - 2 * bitVal ℝ (x i)))) ∈
            lowDegree ℝ (Fin m) (T.card + 1)
        simpa only [add_comm 1 T.card] using mul_mem_lowDegree hlin ih
    obtain ⟨q, hq_deg, hq_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hlow
    have hsum0 : ∑ z : BitString m, dualOrFunc c d m z * chi ℝ S z = 0 := by
      -- Group by Hamming weight `t` using `layerAverage`.
      have hgroup : ∑ z : BitString m, dualOrFunc c d m z * chi ℝ S z =
          ∑ j : Fin (d + 1),
            (dualWeightRaw c d j / Z) * layerAverage (chi ℝ S) (quadNode c d j) := by
        unfold dualOrFunc
        have hstep : ∑ z : BitString m,
            ((∑ j : Fin (d + 1),
                if quadNode c d j = weight z then dualWeightRaw c d j / Z else 0) /
              (m.choose (weight z) : ℝ)) * chi ℝ S z =
            ∑ j : Fin (d + 1), ∑ z : BitString m,
              if quadNode c d j = weight z then
                (dualWeightRaw c d j / Z) / (m.choose (weight z) : ℝ) * chi ℝ S z else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        rw [hstep]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun z : BitString m => quadNode c d j = weight z) =
            Finset.univ.filter (fun z : BitString m => weight z = quadNode c d j) := by
          ext z; simp [eq_comm]
        rw [hfilt]
        have hsum_eq : ∑ z ∈ Finset.univ.filter (fun z : BitString m => weight z = quadNode c d j),
            (dualWeightRaw c d j / Z) / (m.choose (weight z) : ℝ) * chi ℝ S z =
            (dualWeightRaw c d j / Z) *
              ((∑ z ∈ Finset.univ.filter (fun z : BitString m => weight z = quadNode c d j),
                chi ℝ S z) / (m.choose (quadNode c d j) : ℝ)) := by
          rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          rw [(Finset.mem_filter.mp hz).2]; ring
        rw [hsum_eq]
        congr 1
        unfold layerAverage
        rw [Finset.expect_eq_sum_div_card, hcard_layer]
      rw [hgroup]
      have heval : ∑ j : Fin (d + 1), (dualWeightRaw c d j / Z) *
          layerAverage (chi ℝ S) (quadNode c d j) =
          Z⁻¹ * ∑ j : Fin (d + 1), dualWeightRaw c d j * q.eval (quadNode c d j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hq_eval (quadNode c d j) (by
          rw [Fintype.card_fin]; exact (quadNode_le_max hd j).trans hm)]
        ring
      rw [heval, sum_dualWeightRaw_mul_eval_eq_zero hc q (lt_of_le_of_lt hq_deg hS), mul_zero]
    rw [hsum0, zero_div]
  · -- (3) Correlation with `OR_m`.
    have hsign_eq (z : BitString m) :
        signVal (decide (z ≠ 0)) = if weight z = 0 then (1 : ℝ) else -1 := by
      have hw0 : weight z = 0 ↔ z = 0 := by
        constructor
        · intro h
          ext i
          by_contra hne
          have hti : z i = true := by cases hzi : z i <;> simp_all
          have hpos : 0 < weight z :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti⟩⟩
          omega
        · rintro rfl
          simp [weight]
      by_cases hz : z = 0
      · rw [hw0.mpr hz]; simp [hz, signVal]
      · have hwz : weight z ≠ 0 := mt hw0.mp hz
        simp [hz, hwz, signVal]
    simp_rw [hsign_eq]
    rw [hcollapse (fun t => if t = 0 then (1 : ℝ) else -1)]
    have horth0 : ∑ j : Fin (d + 1), dualWeightRaw c d j = 0 := by
      simpa using sum_dualWeightRaw_mul_eval_eq_zero hc (1 : Polynomial ℝ) (by simp; omega)
    have hcorr_eq : ∑ j : Fin (d + 1),
        (dualWeightRaw c d j / Z) * (if quadNode c d j = 0 then (1 : ℝ) else -1) =
        2 * dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ / Z := by
      have h0_eq : ∑ j : Fin (d + 1),
          (dualWeightRaw c d j / Z) * (if quadNode c d j = 0 then (1 : ℝ) else -1) =
          (∑ j : Fin (d + 1), dualWeightRaw c d j *
            (if j = ⟨0, Nat.succ_pos d⟩ then (1 : ℝ) else -1)) / Z := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : quadNode c d j = 0 ↔ j = ⟨0, Nat.succ_pos d⟩ := by
          constructor
          · intro h; exact hinj (by simpa [quadNode] using h)
          · rintro rfl; rfl
        simp only [hiff]; ring
      rw [h0_eq]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)))]
      simp only [ite_true, mul_one]
      have hrest : ∑ j ∈ Finset.univ.erase (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)),
          dualWeightRaw c d j * (if j = ⟨0, Nat.succ_pos d⟩ then (1 : ℝ) else -1) =
          -(∑ j ∈ Finset.univ.erase (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)), dualWeightRaw c d j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ ⟨0, Nat.succ_pos d⟩ := (Finset.mem_erase.mp hj).1
        simp only [hne, ite_false]; ring
      rw [hrest]
      have hsum_rest : dualWeightRaw c d ⟨0, Nat.succ_pos d⟩ +
          ∑ j ∈ Finset.univ.erase (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)), dualWeightRaw c d j = 0 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]; exact horth0
      linarith
    rw [hcorr_eq]
    have hZ_le := sum_abs_dualWeightRaw_le hc hd
    have hden_pos : 0 < 1 + Real.exp (2 / (c : ℝ)) * (1 + 4 / (c : ℝ)) := by positivity
    rw [div_le_div_iff₀ hden_pos hZ_pos]
    nlinarith

end DualPolynomial


end Papers.arxiv_2402_18648
