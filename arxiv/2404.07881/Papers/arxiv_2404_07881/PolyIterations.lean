module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.PolyIterationsMoments
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.PSeries

/-!
# Analyzing $\mathrm{poly}(n)$ Iterations of Debiased Power Iteration (`thm:power-iteration`)

Formalizes the Chebyshev--Clebsch--Gordan--Duhamel polynomial transfer between `debiasedPowerIter`
and `nbWalkIter`, the fourth-moment bridge (`debiasedPowerIter_sub_nbWalkIter_fourth_moment_bound`),
and the almost-sure $\ell_\infty$ tree approximation theorems (`nbWalk_tree_approx` and the
unmodified headline theorem `power_iteration_tree_approx`, Theorem `thm:power-iteration` of
`poly-iterations.tex`).
-/

public section

noncomputable section

open Finset BigOperators MeasureTheory ProbabilityTheory Filter Polynomial
open scoped Matrix Topology ENNReal

namespace Papers.arxiv_2404_07881

/-! ### Section 4: Chebyshev--Clebsch--Gordan--Duhamel Polynomial Transfer -/

/-- Scaled Chebyshev polynomials of the second kind:
$U_{\beta,0}(X) = 1$, $U_{\beta,1}(X) = X$, and
$U_{\beta,k+2}(X) = X U_{\beta,k+1}(X) - (1 - \beta) U_{\beta,k}(X)$. -/
@[expose] def chebU (β : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | k + 2 => X * chebU β (k + 1) - C (1 - β) * chebU β k

/-- Non-backtracking walk polynomials:
$P_{\beta,0} = 1$, $P_{\beta,1} = X$, $P_{\beta,k+2} = U_{\beta,k+2} - \beta U_{\beta,k}$. -/
@[expose] def nbPoly (β : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | k + 2 => chebU β (k + 2) - C β * chebU β k

/-- Recurrence satisfied by `nbPoly β`. -/
theorem nbPoly_recurrence (β : ℝ) :
    nbPoly β 0 = 1 ∧ nbPoly β 1 = X ∧ nbPoly β 2 = X * nbPoly β 1 - 1 ∧
    ∀ m : ℕ, nbPoly β (m + 3) = X * nbPoly β (m + 2) - C (1 - β) * nbPoly β (m + 1) := by
  refine ⟨rfl, rfl, ?_, fun m ↦ ?_⟩
  · simp [nbPoly, chebU, map_sub]; ring
  · cases m with
    | zero =>
      simp only [nbPoly, chebU, map_sub, map_one]
      ring
    | succ m' =>
      simp only [nbPoly, chebU]
      ring

/-- `debiasedPowerIter t A` equals `(aeval A (chebU 0 t)) *ᵥ 1`. -/
theorem debiasedPowerIter_eq_aeval_chebU {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    debiasedPowerIter t A = (Polynomial.aeval A (chebU 0 t)) *ᵥ (1 : Fin n → ℝ) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 => funext i; simp [debiasedPowerIter_zero, chebU]
    | 1 =>
      funext i
      simp [debiasedPowerIter_one, chebU, Matrix.mulVec, dotProduct]
    | t' + 2 =>
      rw [chebU, map_sub, map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        sub_zero, map_one, one_mul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        ← ih (t' + 1) (by omega), ← ih t' (by omega)]
      funext i
      simp [debiasedPowerIter_add_two, Matrix.mulVec, dotProduct]

/-- `nbWalkIter t A` equals `(aeval A (nbPoly β t)) *ᵥ 1` on any symmetric matrix with zero
diagonal and off-diagonal squares equal to $\beta = (n - 1)^{-1}$. -/
theorem nbWalkIter_eq_aeval_nbPoly {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, A i j = A j i) (hdiag : ∀ i, A i i = 0)
    (hsq : ∀ i j, i ≠ j → A i j ^ 2 = ((n - 1 : ℕ) : ℝ)⁻¹) (t : ℕ) :
    nbWalkIter t A = (Polynomial.aeval A (nbPoly (((n - 1 : ℕ) : ℝ)⁻¹) t)) *ᵥ (1 : Fin n → ℝ) := by
  let β : ℝ := ((n - 1 : ℕ) : ℝ)⁻¹
  have hrec := nbWalkIter_recurrence hn A hsym hdiag hsq
  have hprec := nbPoly_recurrence β
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 => funext i; simp [hrec.1, nbPoly]
    | 1 => funext i; simp [hrec.2.1, nbPoly]
    | 2 =>
      funext i
      rw [hprec.2.2.1, map_sub, map_mul, Polynomial.aeval_X, map_one, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, ← ih 1 (by omega), hrec.2.2.1 i, hrec.1 i]
      simp
    | m + 3 =>
      funext i
      rw [hprec.2.2.2 m, map_sub, map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← ih (m + 2) (by omega),
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec,
        ← ih (m + 1) (by omega), hrec.2.2.2 m i]
      simp [β]

private theorem X_mul_chebU (β : ℝ) (m : ℕ) :
    X * chebU β m = chebU β (m + 1) + if m = 0 then 0 else C (1 - β) * chebU β (m - 1) := by
  cases m with
  | zero => simp [chebU]
  | succ m' => simp [chebU]

/-- **Clebsch--Gordan identity** for `chebU β`:
$$U_{\beta, a} U_{\beta, b} = \sum_{r = 0}^{\min(a, b)} (1 - \beta)^r U_{\beta, a + b - 2r}.$$ -/
theorem chebU_mul_chebU (β : ℝ) : ∀ a b : ℕ,
    chebU β a * chebU β b =
      ∑ r ∈ Finset.range (min a b + 1), C ((1 - β) ^ r) * chebU β (a + b - 2 * r) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b
    match a with
    | 0 => simp [chebU]
    | 1 =>
      cases b with
      | zero => simp [chebU]
      | succ b' =>
        have hmin : min 1 (b' + 1) = 1 := by omega
        rw [hmin, Finset.sum_range_succ, Finset.sum_range_one]
        have h1 : 1 + (b' + 1) = b' + 2 := by omega
        have h2 : b' + 2 - 2 = b' := by omega
        simp only [h1, mul_zero, mul_one, Nat.sub_zero, pow_zero, pow_one, map_one, one_mul, h2,
          chebU]
        ring
    | a' + 2 =>
      cases b with
      | zero => simp [chebU]
      | succ b' =>
        rw [chebU, sub_mul, mul_assoc, mul_assoc (C (1 - β)),
          ih (a' + 1) (by omega) (b' + 1), ih a' (by omega) (b' + 1),
          Finset.mul_sum, Finset.mul_sum]
        have hterm : ∀ r ∈ Finset.range (min (a' + 1) (b' + 1) + 1),
            X * (C ((1 - β) ^ r) * chebU β (a' + 1 + (b' + 1) - 2 * r)) =
              C ((1 - β) ^ r) * chebU β (a' + 2 + (b' + 1) - 2 * r) +
              if a' + 1 + (b' + 1) - 2 * r = 0 then 0
              else C ((1 - β) ^ (r + 1)) * chebU β (a' + (b' + 1) - 2 * r) := by
          intro r hr
          rw [Finset.mem_range] at hr
          have hcomm : X * (C ((1 - β) ^ r) * chebU β (a' + 1 + (b' + 1) - 2 * r)) =
              C ((1 - β) ^ r) * (X * chebU β (a' + 1 + (b' + 1) - 2 * r)) := by ring
          rw [hcomm, X_mul_chebU, mul_add]
          congr 1
          · congr 2; omega
          · split_ifs with h0
            · simp
            · rw [pow_succ, map_mul]
              have hsub : a' + 1 + (b' + 1) - 2 * r - 1 = a' + (b' + 1) - 2 * r := by omega
              rw [hsub]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have hsub_eq : ∑ r ∈ Finset.range (min a' (b' + 1) + 1),
            C (1 - β) * (C ((1 - β) ^ r) * chebU β (a' + (b' + 1) - 2 * r)) =
            ∑ r ∈ Finset.range (min a' (b' + 1) + 1),
              C ((1 - β) ^ (r + 1)) * chebU β (a' + (b' + 1) - 2 * r) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ, map_mul]; ring
        rw [hsub_eq]
        by_cases hle : a' + 1 ≤ b'
        · have h1 : min (a' + 1) (b' + 1) = a' + 1 := by omega
          have h2 : min a' (b' + 1) = a' := by omega
          have h3 : min (a' + 2) (b' + 1) = a' + 2 := by omega
          rw [h1, h2, h3]
          have hnz : ∀ r ∈ Finset.range (a' + 1 + 1), a' + 1 + (b' + 1) - 2 * r ≠ 0 := by
            intro r hr; rw [Finset.mem_range] at hr; omega
          have hsum2 : (∑ r ∈ Finset.range (a' + 1 + 1),
              if a' + 1 + (b' + 1) - 2 * r = 0 then (0 : Polynomial ℝ)
              else C ((1 - β) ^ (r + 1)) * chebU β (a' + (b' + 1) - 2 * r)) =
              (∑ r ∈ Finset.range (a' + 1),
                C ((1 - β) ^ (r + 1)) * chebU β (a' + (b' + 1) - 2 * r)) +
              C ((1 - β) ^ (a' + 2)) * chebU β (a' + 2 + (b' + 1) - 2 * (a' + 2)) := by
            rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_right (hnz r hr), Finset.sum_range_succ]
            have hlast : a' + (b' + 1) - 2 * (a' + 1) = a' + 2 + (b' + 1) - 2 * (a' + 2) := by
              omega
            rw [hlast]
          rw [hsum2, add_sub_assoc, add_sub_cancel_left, ← Finset.sum_range_succ]
        · by_cases heq : a' = b'
          · subst heq
            have h1 : min (a' + 1) (a' + 1) = a' + 1 := by omega
            have h2 : min a' (a' + 1) = a' := by omega
            have h3 : min (a' + 2) (a' + 1) = a' + 1 := by omega
            rw [h1, h2, h3, Finset.sum_range_succ (n := a' + 1) (f := fun r ↦
              if a' + 1 + (a' + 1) - 2 * r = 0 then (0 : Polynomial ℝ)
              else C ((1 - β) ^ (r + 1)) * chebU β (a' + (a' + 1) - 2 * r))]
            have hzero_top : a' + 1 + (a' + 1) - 2 * (a' + 1) = 0 := by omega
            rw [ite_eq_left hzero_top, add_zero]
            have hnz : ∀ r ∈ Finset.range (a' + 1), a' + 1 + (a' + 1) - 2 * r ≠ 0 := by
              intro r hr; rw [Finset.mem_range] at hr; omega
            rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_right (hnz r hr), add_sub_cancel_right]
          · have hgt : b' + 1 ≤ a' := by omega
            have h1 : min (a' + 1) (b' + 1) = b' + 1 := by omega
            have h2 : min a' (b' + 1) = b' + 1 := by omega
            have h3 : min (a' + 2) (b' + 1) = b' + 1 := by omega
            rw [h1, h2, h3]
            have hnz : ∀ r ∈ Finset.range (b' + 1 + 1), a' + 1 + (b' + 1) - 2 * r ≠ 0 := by
              intro r hr; rw [Finset.mem_range] at hr; omega
            rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_right (hnz r hr), add_sub_cancel_right]

/-- **Duhamel identity** comparing `chebU 0 t` and `chebU β t`:
$$U_{0,t} - U_{\beta,t} = -\beta \sum_{k = 0}^{t - 2} U_{\beta, t - 2 - k} U_{0, k}.$$ -/
theorem chebU_zero_sub_chebU (β : ℝ) (t : ℕ) :
    chebU 0 t - chebU β t =
      -C β * ∑ k ∈ Finset.range (t - 1), chebU β (t - 2 - k) * chebU 0 k := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 => simp [chebU]
    | 1 => simp [chebU]
    | t' + 2 =>
      have hrec : chebU 0 (t' + 2) - chebU β (t' + 2) =
          X * (chebU 0 (t' + 1) - chebU β (t' + 1)) -
            C (1 - β) * (chebU 0 t' - chebU β t') - C β * chebU 0 t' := by
        simp only [chebU, sub_zero, map_one, one_mul, map_sub]
        ring
      rw [hrec, ih (t' + 1) (by omega), ih t' (by omega)]
      simp only [Nat.add_sub_cancel]
      cases t' with
      | zero =>
        simp [chebU]
      | succ m =>
        have hm1 : ∀ k, m + 1 + 1 - 2 - k = m - k := fun _ ↦ by omega
        have hm2 : ∀ k, m + 1 - 2 - k = m - 1 - k := fun _ ↦ by omega
        have h31 : m + 1 + 2 - 1 = m + 2 := by omega
        simp only [hm1, hm2, h31, Nat.add_sub_cancel]
        have hstep : X * (-C β * ∑ k ∈ Finset.range (m + 1), chebU β (m - k) * chebU 0 k) -
            C (1 - β) * (-C β * ∑ k ∈ Finset.range m, chebU β (m - 1 - k) * chebU 0 k) -
            C β * chebU 0 (m + 1) =
            -C β * ((∑ k ∈ Finset.range (m + 1), X * (chebU β (m - k) * chebU 0 k)) -
              (∑ k ∈ Finset.range m, C (1 - β) * (chebU β (m - 1 - k) * chebU 0 k)) +
              chebU 0 (m + 1)) := by
          calc X * (-C β * ∑ k ∈ Finset.range (m + 1), chebU β (m - k) * chebU 0 k) -
                C (1 - β) * (-C β * ∑ k ∈ Finset.range m, chebU β (m - 1 - k) * chebU 0 k) -
                C β * chebU 0 (m + 1)
              = -C β * (X * (∑ k ∈ Finset.range (m + 1), chebU β (m - k) * chebU 0 k) -
                  C (1 - β) * (∑ k ∈ Finset.range m, chebU β (m - 1 - k) * chebU 0 k) +
                  chebU 0 (m + 1)) := by ring
            _ = -C β * ((∑ k ∈ Finset.range (m + 1), X * (chebU β (m - k) * chebU 0 k)) -
                  (∑ k ∈ Finset.range m, C (1 - β) * (chebU β (m - 1 - k) * chebU 0 k)) +
                  chebU 0 (m + 1)) := by rw [Finset.mul_sum, Finset.mul_sum]
        rw [hstep]
        congr 1
        rw [Finset.sum_range_succ (n := m) (f := fun k ↦ X * (chebU β (m - k) * chebU 0 k)),
          add_sub_right_comm, ← Finset.sum_sub_distrib]
        have hcombine : ∑ k ∈ Finset.range m,
            (X * (chebU β (m - k) * chebU 0 k) - C (1 - β) * (chebU β (m - 1 - k) * chebU 0 k)) =
            ∑ k ∈ Finset.range m, chebU β (m + 1 - k) * chebU 0 k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          have h1 : m + 1 - k = (m - 1 - k) + 2 := by omega
          have h2 : m - k = (m - 1 - k) + 1 := by omega
          rw [h1, h2, chebU]; ring
        rw [hcombine, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [Nat.sub_self, show m + 1 - m = 1 by omega, chebU, one_mul]

/-- Inversion expressing `chebU β s` in the `nbPoly β` basis. -/
theorem chebU_eq_sum_nbPoly (β : ℝ) (s : ℕ) :
    chebU β s = ∑ j ∈ Finset.range (s / 2 + 1), C (β ^ j) * nbPoly β (s - 2 * j) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    match s with
    | 0 => simp [chebU, nbPoly]
    | 1 => simp [chebU, nbPoly]
    | s' + 2 =>
      have hrel : chebU β (s' + 2) = nbPoly β (s' + 2) + C β * chebU β s' := by
        simp [nbPoly]
      rw [hrel, ih s' (by omega), Finset.mul_sum]
      have hdiv : (s' + 2) / 2 + 1 = (s' / 2 + 1) + 1 := by omega
      conv_rhs =>
        rw [hdiv, Finset.sum_range_succ', pow_zero, map_one, mul_zero, Nat.sub_zero, one_mul,
          add_comm]
      refine congrArg (nbPoly β (s' + 2) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← mul_assoc, ← map_mul, ← pow_succ', show s' + 2 - 2 * (j + 1) = s' - 2 * j by omega]

/-- $\ell_1$ stability of `chebU 0 t` in the `chebU β` basis when $\beta t^2 \le 1/2$. -/
private theorem chebU_zero_l1_in_chebU {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∀ t : ℕ, β * (t : ℝ) ^ 2 ≤ 1 / 2 →
      ∃ a : Fin (t + 1) → ℝ,
        chebU 0 t = ∑ m : Fin (t + 1), C (a m) * chebU β m ∧
        (∑ m : Fin (t + 1), |a m|) ≤ 2 ∧
        ∃ d : Fin (t + 1) → ℝ,
          chebU 0 t - chebU β t = ∑ m : Fin (t + 1), C (d m) * chebU β m ∧
          (∑ m : Fin (t + 1), |d m|) ≤ β * (t : ℝ) ^ 2 := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro hsmall
    by_cases ht2 : t < 2
    · refine ⟨fun m ↦ if m.1 = t then 1 else 0, ?_, ?_, fun _ ↦ 0, ?_,
        by simp only [abs_zero, sum_const_zero]; positivity⟩
      · rw [Finset.sum_eq_single ⟨t, by omega⟩]
        · simp only [↓reduceIte, map_one, one_mul]; match t with | 0 => rfl | 1 => rfl
        · intro m _ hm; dsimp only; rw [ite_eq_right (fun h ↦ hm (Fin.ext h))]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single ⟨t, by omega⟩]
        · norm_num
        · intro m _ hm; dsimp only; rw [ite_eq_right (fun h ↦ hm (Fin.ext h))]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [map_zero, zero_mul, sum_const_zero]
        match t with | 0 => simp [chebU] | 1 => simp [chebU]
    · have hih : ∀ k ∈ Finset.range (t - 1),
          ∃ a : Fin (k + 1) → ℝ,
            chebU 0 k = ∑ m : Fin (k + 1), C (a m) * chebU β m ∧
            (∑ m : Fin (k + 1), |a m|) ≤ 2 := fun k hk ↦ by
        rw [Finset.mem_range] at hk
        have hk_small : β * (k : ℝ) ^ 2 ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (Nat.cast_le.mpr (by omega : k ≤ t)) 2) hβ0).trans hsmall
        obtain ⟨a, ha1, ha2, _⟩ := ih k (by omega) hk_small
        exact ⟨a, ha1, ha2⟩
      choose ak hak_eq hak_l1 using hih
      -- Expand chebU 0 t - chebU β t via Duhamel + Clebsch-Gordan into chebU β basis
      let d : Fin (t + 1) → ℝ := fun s ↦
        ∑ k ∈ (Finset.range (t - 1)).attach,
          ∑ m : Fin (k.1 + 1),
            ∑ r ∈ Finset.range (min (t - 2 - k.1) m.1 + 1),
              if (t - 2 - k.1) + m.1 - 2 * r = s.1 then
                -β * ak k.1 k.2 m * (1 - β) ^ r
              else 0
      have hd_eq : chebU 0 t - chebU β t = ∑ s : Fin (t + 1), C (d s) * chebU β s := by
        rw [chebU_zero_sub_chebU, Finset.mul_sum, ← Finset.sum_attach (Finset.range (t - 1))]
        calc ∑ k ∈ (Finset.range (t - 1)).attach, -C β * (chebU β (t - 2 - k.1) * chebU 0 k.1)
            = ∑ k ∈ (Finset.range (t - 1)).attach,
                ∑ m : Fin (k.1 + 1),
                  ∑ r ∈ Finset.range (min (t - 2 - k.1) m.1 + 1),
                    C (-β * ak k.1 k.2 m * (1 - β) ^ r) *
                      chebU β ((t - 2 - k.1) + m.1 - 2 * r) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hak_eq k.1 k.2, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hcomm : -C β * (chebU β (t - 2 - k.1) * (C (ak k.1 k.2 m) * chebU β m.1)) =
                  C (-β * ak k.1 k.2 m) * (chebU β (t - 2 - k.1) * chebU β m.1) := by
                simp only [map_mul, map_neg]; ring
              rw [hcomm, chebU_mul_chebU, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp only [map_mul]; ring
          _ = ∑ k ∈ (Finset.range (t - 1)).attach,
                ∑ m : Fin (k.1 + 1),
                  ∑ r ∈ Finset.range (min (t - 2 - k.1) m.1 + 1),
                    ∑ s : Fin (t + 1),
                      if (t - 2 - k.1) + m.1 - 2 * r = s.1 then
                        C (-β * ak k.1 k.2 m * (1 - β) ^ r) * chebU β s.1
                      else 0 := by
              refine Finset.sum_congr rfl fun k _ ↦
                Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
              have hlt : (t - 2 - k.1) + m.1 - 2 * r < t + 1 := by
                have := Finset.mem_range.mp k.2; have := m.isLt; omega
              symm
              rw [Finset.sum_eq_single ⟨(t - 2 - k.1) + m.1 - 2 * r, hlt⟩]
              · simp
              · intro s _ hs; rw [ite_eq_right (fun h ↦ hs (Fin.ext h.symm))]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = ∑ s : Fin (t + 1), C (d s) * chebU β s := by
              simp_rw [d, map_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              split_ifs <;> simp
      have hd_l1 : (∑ s : Fin (t + 1), |d s|) ≤ β * (t : ℝ) ^ 2 := by
        calc ∑ s : Fin (t + 1), |d s|
            ≤ ∑ s : Fin (t + 1),
                ∑ k ∈ (Finset.range (t - 1)).attach,
                  ∑ m : Fin (k.1 + 1),
                    ∑ r ∈ Finset.range (min (t - 2 - k.1) m.1 + 1),
                      |if (t - 2 - k.1) + m.1 - 2 * r = s.1 then
                        -β * ak k.1 k.2 m * (1 - β) ^ r else 0| :=
              Finset.sum_le_sum fun s _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun k _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                    (Finset.sum_le_sum fun m _ ↦ Finset.abs_sum_le_sum_abs _ _))
          _ = ∑ k ∈ (Finset.range (t - 1)).attach,
                ∑ m : Fin (k.1 + 1),
                  ∑ r ∈ Finset.range (min (t - 2 - k.1) m.1 + 1),
                    ∑ s : Fin (t + 1),
                      if (t - 2 - k.1) + m.1 - 2 * r = s.1 then
                        |-β * ak k.1 k.2 m * (1 - β) ^ r| else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              split_ifs <;> simp
          _ = ∑ k ∈ (Finset.range (t - 1)).attach,
                ∑ m : Fin (k.1 + 1),
                  ∑ r ∈ Finset.range (min (t - 2 - k.1) m.1 + 1),
                    β * |ak k.1 k.2 m| * (1 - β) ^ r := by
              refine Finset.sum_congr rfl fun k _ ↦
                Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
              have hlt : (t - 2 - k.1) + m.1 - 2 * r < t + 1 := by
                have := Finset.mem_range.mp k.2; have := m.isLt; omega
              rw [Finset.sum_eq_single ⟨(t - 2 - k.1) + m.1 - 2 * r, hlt⟩]
              · simp only [↓reduceIte, abs_mul, abs_neg, abs_of_nonneg hβ0,
                  abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - β) r)]
              · intro s _ hs; rw [ite_eq_right (fun h ↦ hs (Fin.ext h.symm))]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ ≤ ∑ k ∈ (Finset.range (t - 1)).attach,
                ∑ m : Fin (k.1 + 1), ((k.1 + 1 : ℕ) : ℝ) * (β * |ak k.1 k.2 m|) := by
              refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
              calc ∑ r ∈ Finset.range (min (t - 2 - k.1) m.1 + 1),
                    β * |ak k.1 k.2 m| * (1 - β) ^ r
                  ≤ ∑ _r ∈ Finset.range (min (t - 2 - k.1) m.1 + 1),
                    β * |ak k.1 k.2 m| * 1 :=
                    Finset.sum_le_sum fun r _ ↦
                      mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith))
                        (by positivity)
                _ = ((min (t - 2 - k.1) m.1 + 1 : ℕ) : ℝ) * (β * |ak k.1 k.2 m|) := by
                    simp [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ((k.1 + 1 : ℕ) : ℝ) * (β * |ak k.1 k.2 m|) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    exact_mod_cast (by have := m.isLt; omega : min (t - 2 - k.1) m.1 + 1 ≤ k.1 + 1)
          _ ≤ ∑ k ∈ (Finset.range (t - 1)).attach, ((k.1 + 1 : ℕ) : ℝ) * (2 * β) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hpull : (∑ m : Fin (k.1 + 1), ((k.1 + 1 : ℕ) : ℝ) * (β * |ak k.1 k.2 m|)) =
                  ((k.1 + 1 : ℕ) : ℝ) * β * (∑ m : Fin (k.1 + 1), |ak k.1 k.2 m|) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
              rw [hpull]
              nlinarith [hak_l1 k.1 k.2, (by positivity : (0 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) * β)]
          _ = 2 * β * ∑ k ∈ Finset.range (t - 1), ((k + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_attach (Finset.range (t - 1)) (fun k ↦ ((k + 1 : ℕ) : ℝ) * (2 * β)),
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ β * (t : ℝ) ^ 2 := by
              have htri : 2 * ∑ k ∈ Finset.range (t - 1), (k + 1) = (t - 1) * t := by
                have hnat : ∀ m : ℕ, 2 * ∑ k ∈ Finset.range m, (k + 1) = m * (m + 1) := by
                  intro m; induction m with
                  | zero => simp
                  | succ m' ihm =>
                    rw [Finset.sum_range_succ, mul_add, ihm]; ring
                have := hnat (t - 1)
                rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)] at this
              have htriR : 2 * ∑ k ∈ Finset.range (t - 1), ((k + 1 : ℕ) : ℝ) =
                  ((t - 1 : ℕ) : ℝ) * (t : ℝ) := by
                exact_mod_cast htri
              have hle_t : ((t - 1 : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Nat.sub_le t 1)
              have hmul : 2 * β * ∑ k ∈ Finset.range (t - 1), ((k + 1 : ℕ) : ℝ) =
                  β * (((t - 1 : ℕ) : ℝ) * (t : ℝ)) := by linear_combination β * htriR
              rw [hmul, sq]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_t (by positivity)) hβ0
      let a : Fin (t + 1) → ℝ := fun s ↦ d s + if s.1 = t then 1 else 0
      refine ⟨a, ?_, ?_, d, hd_eq, hd_l1⟩
      · have heq_a : ∑ s : Fin (t + 1), C (a s) * chebU β s =
            (∑ s : Fin (t + 1), C (d s) * chebU β s) + chebU β t := by
          simp_rw [a, map_add, add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single ⟨t, by omega⟩]
          · simp
          · intro s _ hs; rw [ite_eq_right (fun h ↦ hs (Fin.ext h))]; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [heq_a, ← hd_eq]; ring
      · calc ∑ s : Fin (t + 1), |a s|
            ≤ (∑ s : Fin (t + 1), |d s|) + ∑ s : Fin (t + 1), |if s.1 = t then (1 : ℝ) else 0| := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun s _ ↦ abs_add_le _ _
          _ ≤ β * (t : ℝ) ^ 2 + 1 := by
              refine add_le_add hd_l1 ?_
              rw [Finset.sum_eq_single ⟨t, by omega⟩]
              · norm_num
              · intro s _ hs; rw [ite_eq_right (fun h ↦ hs (Fin.ext h))]; simp
              · intro h; exact absurd (Finset.mem_univ _) h
          _ ≤ 2 := by linarith

/-- **$\ell_1$ transfer from `chebU 0 t` to `nbPoly β t`**: whenever $0 \le \beta \le 1/2$ and
$\beta t^2 \le 1/2$,
$$U_{0,t} - P_{\beta,t} = \sum_{s = 0}^{t} c_s P_{\beta, s} \quad\text{with}\quad
  \sum_{s = 0}^{t} |c_s| \le 4 \beta (t + 1)^2.$$ -/
theorem chebU_zero_sub_nbPoly_l1 {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    (t : ℕ) (hsmall : β * (t : ℝ) ^ 2 ≤ 1 / 2) :
    ∃ c : Fin (t + 1) → ℝ,
      chebU 0 t - nbPoly β t = ∑ s : Fin (t + 1), C (c s) * nbPoly β s ∧
      (∑ s : Fin (t + 1), |c s|) ≤ 4 * β * ((t + 1 : ℝ) ^ 2) := by
  obtain ⟨_, _, _, d, hd_eq, hd_l1⟩ := chebU_zero_l1_in_chebU hβ0 (by linarith) t hsmall
  let d' : Fin (t + 1) → ℝ := fun m ↦ d m + if 2 ≤ t ∧ m.1 = t - 2 then β else 0
  have hd'_eq : chebU 0 t - nbPoly β t = ∑ m : Fin (t + 1), C (d' m) * chebU β m := by
    have hsplit : chebU 0 t - nbPoly β t = (chebU 0 t - chebU β t) + (chebU β t - nbPoly β t) := by
      ring
    rw [hsplit, hd_eq]
    simp_rw [d', map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    by_cases ht2 : 2 ≤ t
    · have ht_sub : chebU β t - nbPoly β t = C β * chebU β (t - 2) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht2
        simp [nbPoly]
      rw [ht_sub, Finset.sum_eq_single ⟨t - 2, by omega⟩]
      · simp [ht2]
      · intro m _ hm; rw [ite_eq_right (fun h ↦ hm (Fin.ext h.2))]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · have ht_zero : chebU β t - nbPoly β t = 0 := by
        match t with | 0 => simp [chebU, nbPoly] | 1 => simp [chebU, nbPoly] | k + 2 => omega
      rw [ht_zero]; symm
      exact Finset.sum_eq_zero fun m _ ↦ by rw [ite_eq_right (fun h ↦ ht2 h.1)]; simp
  have hd'_l1 : (∑ m : Fin (t + 1), |d' m|) ≤ 2 * β * ((t + 1 : ℝ) ^ 2) := by
    calc ∑ m : Fin (t + 1), |d' m|
        ≤ (∑ m : Fin (t + 1), |d m|) +
          ∑ m : Fin (t + 1), |if 2 ≤ t ∧ m.1 = t - 2 then β else 0| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun m _ ↦ abs_add_le _ _
      _ ≤ β * (t : ℝ) ^ 2 + β := by
          refine add_le_add hd_l1 ?_
          by_cases ht2 : 2 ≤ t
          · rw [Finset.sum_eq_single ⟨t - 2, by omega⟩]
            · simp [ht2, abs_of_nonneg hβ0]
            · intro m _ hm; rw [ite_eq_right (fun h ↦ hm (Fin.ext h.2))]; simp
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_zero fun m _ ↦ by rw [ite_eq_right (fun h ↦ ht2 h.1)]; simp]
            exact hβ0
      _ ≤ 2 * β * ((t + 1 : ℝ) ^ 2) := by
          have ht_le : (t : ℝ) ^ 2 + 1 ≤ 2 * ((t + 1 : ℝ) ^ 2) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) t]
          calc β * (t : ℝ) ^ 2 + β = β * ((t : ℝ) ^ 2 + 1) := by ring
            _ ≤ β * (2 * ((t + 1 : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left ht_le hβ0
            _ = 2 * β * ((t + 1 : ℝ) ^ 2) := by ring
  -- Convert each chebU β m into nbPoly β using chebU_eq_sum_nbPoly
  let c : Fin (t + 1) → ℝ := fun s ↦
    ∑ m : Fin (t + 1), ∑ j ∈ Finset.range (m.1 / 2 + 1),
      if m.1 - 2 * j = s.1 then d' m * β ^ j else 0
  refine ⟨c, ?_, ?_⟩
  · rw [hd'_eq]
    calc ∑ m : Fin (t + 1), C (d' m) * chebU β m.1
        = ∑ m : Fin (t + 1), ∑ j ∈ Finset.range (m.1 / 2 + 1),
            C (d' m * β ^ j) * nbPoly β (m.1 - 2 * j) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [chebU_eq_sum_nbPoly, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
      _ = ∑ m : Fin (t + 1), ∑ j ∈ Finset.range (m.1 / 2 + 1), ∑ s : Fin (t + 1),
            if m.1 - 2 * j = s.1 then C (d' m * β ^ j) * nbPoly β s.1 else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          symm
          rw [Finset.sum_eq_single ⟨m.1 - 2 * j, by have := m.isLt; omega⟩]
          · simp
          · intro s _ hs; rw [ite_eq_right (fun h ↦ hs (Fin.ext h.symm))]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ s : Fin (t + 1), C (c s) * nbPoly β s := by
          simp_rw [c, map_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs <;> simp
  · calc ∑ s : Fin (t + 1), |c s|
        ≤ ∑ s : Fin (t + 1), ∑ m : Fin (t + 1), ∑ j ∈ Finset.range (m.1 / 2 + 1),
            |if m.1 - 2 * j = s.1 then d' m * β ^ j else 0| :=
          Finset.sum_le_sum fun s _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun m _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ m : Fin (t + 1), ∑ j ∈ Finset.range (m.1 / 2 + 1), ∑ s : Fin (t + 1),
            if m.1 - 2 * j = s.1 then |d' m| * β ^ j else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          split_ifs <;> simp [abs_mul, abs_of_nonneg (pow_nonneg hβ0 j)]
      _ = ∑ m : Fin (t + 1), |d' m| * ∑ j ∈ Finset.range (m.1 / 2 + 1), β ^ j := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single ⟨m.1 - 2 * j, by have := m.isLt; omega⟩]
          · simp
          · intro s _ hs; rw [ite_eq_right (fun h ↦ hs (Fin.ext h.symm))]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ ≤ ∑ m : Fin (t + 1), |d' m| * 2 := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hgeom := sum_Icc_pow_le_two_mul hβ0 hβ1 0 (m.1 / 2)
          have hIcc : Finset.Icc 0 (m.1 / 2) = Finset.range (m.1 / 2 + 1) := by
            ext k; simp
          rw [hIcc, pow_zero, mul_one] at hgeom
          exact hgeom
      _ = 2 * ∑ m : Fin (t + 1), |d' m| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 4 * β * ((t + 1 : ℝ) ^ 2) := by linarith

/-! ### Section 5: Fourth-Moment Bridge Between `debiasedPowerIter` and `nbWalkIter` -/

/-- Elementary 4th-power weighted Jensen/Cauchy--Schwarz inequality:
$\big(\sum c_s y_s\big)^4 \le \big(\sum |c_s|\big)^3 \sum |c_s| y_s^4$. -/
private theorem sum_mul_pow_four_le {ι : Type*} (s : Finset ι) (c y : ι → ℝ) :
    (∑ k ∈ s, c k * y k) ^ 4 ≤ (∑ k ∈ s, |c k|) ^ 3 * ∑ k ∈ s, |c k| * y k ^ 4 := by
  let L := ∑ k ∈ s, |c k|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcs1 : (∑ k ∈ s, |c k| * |y k|) ^ 2 ≤ L * ∑ k ∈ s, |c k| * y k ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun k ↦ Real.sqrt |c k|) (fun k ↦ Real.sqrt |c k| * |y k|)
    have hl : (∑ k ∈ s, Real.sqrt |c k| * (Real.sqrt |c k| * |y k|)) =
        ∑ k ∈ s, |c k| * |y k| :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hr1 : (∑ k ∈ s, Real.sqrt |c k| ^ 2) = L :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hr2 : (∑ k ∈ s, (Real.sqrt |c k| * |y k|) ^ 2) = ∑ k ∈ s, |c k| * y k ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hl, hr1, hr2] at h; exact h
  have hcs2 : (∑ k ∈ s, |c k| * y k ^ 2) ^ 2 ≤ L * ∑ k ∈ s, |c k| * y k ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun k ↦ Real.sqrt |c k|) (fun k ↦ Real.sqrt |c k| * y k ^ 2)
    have hl : (∑ k ∈ s, Real.sqrt |c k| * (Real.sqrt |c k| * y k ^ 2)) =
        ∑ k ∈ s, |c k| * y k ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hr1 : (∑ k ∈ s, Real.sqrt |c k| ^ 2) = L :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (abs_nonneg _)
    have hr2 : (∑ k ∈ s, (Real.sqrt |c k| * y k ^ 2) ^ 2) = ∑ k ∈ s, |c k| * y k ^ 4 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    rw [hl, hr1, hr2] at h; exact h
  have habs : |∑ k ∈ s, c k * y k| ≤ ∑ k ∈ s, |c k| * |y k| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; exact le_rfl)
  calc (∑ k ∈ s, c k * y k) ^ 4
      = (|∑ k ∈ s, c k * y k| ^ 2) ^ 2 := by rw [sq_abs]; ring
    _ ≤ ((∑ k ∈ s, |c k| * |y k|) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) habs 2) 2
    _ ≤ (L * ∑ k ∈ s, |c k| * y k ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcs1 2
    _ = L ^ 2 * (∑ k ∈ s, |c k| * y k ^ 2) ^ 2 := by ring
    _ ≤ L ^ 2 * (L * ∑ k ∈ s, |c k| * y k ^ 4) :=
        mul_le_mul_of_nonneg_left hcs2 (by positivity)
    _ = L ^ 3 * ∑ k ∈ s, |c k| * y k ^ 4 := by ring

/-- Fourth-moment difference between `debiasedPowerIter` and `nbWalkIter`. -/
theorem debiasedPowerIter_sub_nbWalkIter_fourth_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n t : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRademacherWignerMatrix P n A) (hn : 3 ≤ n) (i : Fin n)
    (hsmall : (48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ)) ^ 6 ≤ ((n - 1 : ℕ) : ℝ) / 2) :
    ∫ ω, (debiasedPowerIter t (A ω) i - nbWalkIter t (A ω) i) ^ 4 ∂P ≤
      512 * (48 * Real.exp 1 * 4) ^ 8 * ((t + 1 : ℝ) ^ 16) * (((n - 1 : ℕ) : ℝ)⁻¹) ^ 4 := by
  let β : ℝ := ((n - 1 : ℕ) : ℝ)⁻¹
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 2 ≤ n - 1 := by omega
    exact_mod_cast (by omega : 0 < n - 1)
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 / 2 := by
    dsimp only [β]
    rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - 1)
    linarith
  have hβt2 : β * (t : ℝ) ^ 2 ≤ 1 / 2 := by
    dsimp only [β]
    rw [← div_eq_inv_mul, div_le_iff₀ hpos]
    have h1 : (t : ℝ) ^ 2 ≤ (48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ)) ^ 6 := by
      have ht1 : (t : ℝ) ≤ 48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ) := by
        have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        push_cast; nlinarith
      have hge1 : (1 : ℝ) ≤ 48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ) := by
        have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        push_cast; nlinarith
      calc (t : ℝ) ^ 2 ≤ (48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) ht1 2
        _ ≤ (48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ)) ^ 6 :=
            pow_le_pow_right₀ hge1 (by norm_num)
    linarith
  obtain ⟨c, hc_eq, hc_l1⟩ := chebU_zero_sub_nbPoly_l1 hβ0 hβ1 t hβt2
  have hae_diff : ∀ᵐ ω ∂P,
      debiasedPowerIter t (A ω) i - nbWalkIter t (A ω) i =
        ∑ s : Fin (t + 1), c s * nbWalkIter s.1 (A ω) i := by
    filter_upwards [rademacher_matrix_ae_sq_offdiag hA (by omega : 2 ≤ n)] with ω hsq
    have h1 := congrFun (debiasedPowerIter_eq_aeval_chebU (A ω) t) i
    have h2 := congrFun (nbWalkIter_eq_aeval_nbPoly (by omega : 2 ≤ n) (A ω) (hA.2.1 ω)
      (hA.2.2.1 ω) hsq t) i
    have h3 : ∀ s : Fin (t + 1), nbWalkIter s.1 (A ω) i =
        ((Polynomial.aeval (A ω) (nbPoly β s.1)) *ᵥ (1 : Fin n → ℝ)) i := fun s ↦
      congrFun (nbWalkIter_eq_aeval_nbPoly (by omega : 2 ≤ n) (A ω) (hA.2.1 ω) (hA.2.2.1 ω) hsq
        s.1) i
    rw [h1, h2]
    simp_rw [h3]
    have hsub : ((Polynomial.aeval (A ω) (chebU 0 t)) *ᵥ (1 : Fin n → ℝ)) i -
        ((Polynomial.aeval (A ω) (nbPoly β t)) *ᵥ (1 : Fin n → ℝ)) i =
        ((Polynomial.aeval (A ω) (chebU 0 t - nbPoly β t)) *ᵥ (1 : Fin n → ℝ)) i := by
      rw [map_sub, Matrix.sub_mulVec]; rfl
    rw [hsub, hc_eq, map_sum, Matrix.sum_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec]
    rfl
  have hint_nb4 : ∀ s : Fin (t + 1), Integrable (fun ω ↦ (nbWalkIter s.1 (A ω) i) ^ 4) P :=
    fun s ↦ by
    have hpt : (fun ω ↦ (nbWalkIter s.1 (A ω) i) ^ 4) =
        fun ω ↦ ∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal 4 s.1 ↦
          γ.IsNonBacktracking ∧ γ.IsLoopFree), γ.eval (A ω) i :=
      funext fun ω ↦ nbWalkIter_pow_eq_sum_traversals (by omega : 1 ≤ 4) (A ω) (hA.2.2.1 ω) i
    rw [hpt]
    exact integrable_finsetSum _ fun γ _ ↦ rademacher_traversal_eval_integrable hA (by omega) γ i
  have hmeas_dp : Measurable (fun ω ↦ debiasedPowerIter t (A ω) i) := by
    have h : ∀ k (j : Fin n), Measurable (fun ω ↦ debiasedPowerIter k (A ω) j) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro j
        match k with
        | 0 => exact measurable_const
        | 1 => exact Finset.measurable_sum _ fun l _ ↦ hA.2.2.2.1 j l
        | k' + 2 =>
          exact (Finset.measurable_sum _ fun l _ ↦
            (hA.2.2.2.1 j l).mul (ih (k' + 1) (by omega) l)).sub (ih k' (by omega) j)
    exact h t i
  have hmeas_nb : Measurable (fun ω ↦ nbWalkIter t (A ω) i) := by
    have hpt : (fun ω ↦ nbWalkIter t (A ω) i) =
        fun ω ↦ (nbWalkIter t (A ω) i) ^ 1 := funext fun _ ↦ (pow_one _).symm
    rw [hpt]
    have h2 : (fun ω ↦ (nbWalkIter t (A ω) i) ^ 1) =
        fun ω ↦ ∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal 1 t ↦
          γ.IsNonBacktracking ∧ γ.IsLoopFree), γ.eval (A ω) i :=
      funext fun ω ↦ nbWalkIter_pow_eq_sum_traversals le_rfl (A ω) (hA.2.2.1 ω) i
    rw [h2]
    exact Finset.measurable_sum _ fun γ _ ↦
      Finset.measurable_sum _ fun φ _ ↦
        Finset.measurable_prod _ fun r _ ↦ Finset.measurable_prod _ fun s _ ↦ hA.2.2.2.1 _ _
  have hint_rhs : Integrable (fun ω ↦
      (∑ s : Fin (t + 1), |c s|) ^ 3 * ∑ s : Fin (t + 1), |c s| * (nbWalkIter s.1 (A ω) i) ^ 4) P :=
    (integrable_finsetSum _ fun s _ ↦ (hint_nb4 s).const_mul |c s|).const_mul _
  have hint_lhs : Integrable (fun ω ↦
      (debiasedPowerIter t (A ω) i - nbWalkIter t (A ω) i) ^ 4) P := by
    refine Integrable.mono' hint_rhs (((hmeas_dp.sub hmeas_nb).pow_const 4).aestronglyMeasurable) ?_
    filter_upwards [hae_diff] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hω]
    exact sum_mul_pow_four_le Finset.univ c (fun s ↦ nbWalkIter s.1 (A ω) i)
  have hstep1 : ∫ ω, (debiasedPowerIter t (A ω) i - nbWalkIter t (A ω) i) ^ 4 ∂P ≤
      (∑ s : Fin (t + 1), |c s|) ^ 3 *
        ∑ s : Fin (t + 1), |c s| * ∫ ω, (nbWalkIter s.1 (A ω) i) ^ 4 ∂P := by
    calc ∫ ω, (debiasedPowerIter t (A ω) i - nbWalkIter t (A ω) i) ^ 4 ∂P
        ≤ ∫ ω, (∑ s : Fin (t + 1), |c s|) ^ 3 *
            ∑ s : Fin (t + 1), |c s| * (nbWalkIter s.1 (A ω) i) ^ 4 ∂P := by
          refine integral_mono_ae hint_lhs hint_rhs ?_
          filter_upwards [hae_diff] with ω hω
          rw [hω]; exact sum_mul_pow_four_le Finset.univ c (fun s ↦ nbWalkIter s.1 (A ω) i)
      _ = (∑ s : Fin (t + 1), |c s|) ^ 3 *
            ∑ s : Fin (t + 1), |c s| * ∫ ω, (nbWalkIter s.1 (A ω) i) ^ 4 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun s _ ↦ (hint_nb4 s).const_mul |c s|]
          congr 1; refine Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
  have hM4 : ∀ s : Fin (t + 1),
      ∫ ω, (nbWalkIter s.1 (A ω) i) ^ 4 ∂P ≤
        2 * (48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ)) ^ 8 := fun s ↦ by
    have hs_le : ((4 * (s.1 + 1) : ℕ) : ℝ) ≤ ((4 * (t + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by have := s.isLt; omega : 4 * (s.1 + 1) ≤ 4 * (t + 1))
    have hsm : (48 * Real.exp 1 * ((4 * (s.1 + 1) : ℕ) : ℝ)) ^ 6 ≤ ((n - 1 : ℕ) : ℝ) / 2 :=
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs_le (by positivity)) 6).trans
        hsmall
    exact (nbWalkIter_fourth_moment_bound hA (by omega : 2 ≤ n) i hsm).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs_le (by positivity)) 8)
        (by norm_num))
  calc ∫ ω, (debiasedPowerIter t (A ω) i - nbWalkIter t (A ω) i) ^ 4 ∂P
      ≤ (∑ s : Fin (t + 1), |c s|) ^ 3 *
          ∑ s : Fin (t + 1), |c s| * (2 * (48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ)) ^ 8) :=
        hstep1.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hM4 s) (abs_nonneg _))
          (by positivity))
    _ = (∑ s : Fin (t + 1), |c s|) ^ 4 *
          (2 * (48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ)) ^ 8) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (4 * β * ((t + 1 : ℝ) ^ 2)) ^ 4 *
          (2 * (48 * Real.exp 1 * ((4 * (t + 1) : ℕ) : ℝ)) ^ 8) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hc_l1 4) (by positivity)
    _ = 512 * (48 * Real.exp 1 * 4) ^ 8 * ((t + 1 : ℝ) ^ 16) * β ^ 4 := by
        push_cast; ring

/-! ### Section 6: Almost-Sure $\ell_\infty$ Tree Approximation (`thm:power-iteration`) -/

/-- Markov inequality for an even power $2k$ of a real random variable. -/
private theorem measure_abs_ge_le_of_even_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) (k : ℕ) (hint : Integrable (fun ω ↦ f ω ^ (2 * k)) P)
    {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |f ω|} ≤ ENNReal.ofReal ((∫ ω, f ω ^ (2 * k) ∂P) / ε ^ (2 * k)) := by
  have hmeas_set : MeasurableSet {ω | ε ≤ |f ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hf)
  have hind_le : ∀ ω, Set.indicator {ω | ε ≤ |f ω|} (fun _ ↦ ε ^ (2 * k)) ω ≤ f ω ^ (2 * k) := by
    intro ω
    by_cases hω : ω ∈ {ω | ε ≤ |f ω|}
    · rw [Set.indicator_of_mem hω]
      have habs : |f ω| ^ (2 * k) = f ω ^ (2 * k) := by
        rw [pow_mul, sq_abs, ← pow_mul]
      rw [← habs]
      exact pow_le_pow_left₀ (le_of_lt hε) hω (2 * k)
    · rw [Set.indicator_of_notMem hω]
      rw [pow_mul]; positivity
  have hle_int : ε ^ (2 * k) * P.real {ω | ε ≤ |f ω|} ≤ ∫ ω, f ω ^ (2 * k) ∂P := by
    have hint_ind : Integrable (Set.indicator {ω | ε ≤ |f ω|} (fun _ ↦ ε ^ (2 * k))) P := by
      refine Integrable.mono' hint ((measurable_const.indicator hmeas_set).aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) ω)]
      exact hind_le ω
    have h1 := integral_mono hint_ind hint hind_le
    rw [integral_indicator_const _ hmeas_set, smul_eq_mul, mul_comm] at h1
    exact h1
  have hreal : P.real {ω | ε ≤ |f ω|} ≤ (∫ ω, f ω ^ (2 * k) ∂P) / ε ^ (2 * k) :=
    (le_div_iff₀ (pow_pos hε (2 * k))).mpr (by linarith)
  by_cases htop : P {ω | ε ≤ |f ω|} = ∞
  · exfalso
    have h1 : ENNReal.ofReal (ε ^ (2 * k)) * P {ω | ε ≤ |f ω|} ≤
        ∫⁻ ω, ENNReal.ofReal (f ω ^ (2 * k)) ∂P := by
      calc ENNReal.ofReal (ε ^ (2 * k)) * P {ω | ε ≤ |f ω|}
          = ∫⁻ ω, Set.indicator {ω | ε ≤ |f ω|} (fun _ ↦ ENNReal.ofReal (ε ^ (2 * k))) ω ∂P := by
            rw [lintegral_indicator_const hmeas_set]
        _ ≤ ∫⁻ ω, ENNReal.ofReal (f ω ^ (2 * k)) ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            by_cases hω : ω ∈ {ω | ε ≤ |f ω|}
            · rw [Set.indicator_of_mem hω]
              exact ENNReal.ofReal_le_ofReal (by simpa [Set.indicator_of_mem hω] using hind_le ω)
            · rw [Set.indicator_of_notMem hω]; exact bot_le
    rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hε (2 * k))))] at h1
    have hfin : ∫⁻ ω, ENNReal.ofReal (f ω ^ (2 * k)) ∂P < ∞ := by
      have := hint.2
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) this
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by dsimp only; rw [pow_mul]; positivity)]
    exact not_lt_of_ge h1 hfin
  · rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal hreal

/-- Borel--Cantelli criterion for almost-sure convergence of $\ell_\infty$ norms on `Fin n → ℝ`
from a uniform $O(n^{-5/2})$ bound on even coordinate moments. -/
private theorem ae_tendsto_zero_norm_of_even_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (v : ∀ n : ℕ, Ω → Fin n → ℝ) (k : ℕ) (C : ℝ)
    (hmeas : ∀ n (i : Fin n), Measurable (fun ω ↦ v n ω i))
    (hint : ∀ᶠ n in atTop, ∀ i : Fin n, Integrable (fun ω ↦ (v n ω i) ^ (2 * k)) P)
    (hbound : ∀ᶠ n in atTop, ∀ i : Fin n,
      ∫ ω, (v n ω i) ^ (2 * k) ∂P ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖v n ω‖) atTop (nhds 0) := by
  have hε : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ‖v n ω‖ < ε := by
    intro ε hε
    have hbc : P (Filter.limsup (fun n ↦ {ω | ε ≤ ‖v n ω‖}) atTop) = 0 := by
      refine measure_limsup_atTop_eq_zero ?_
      have hev : ∀ᶠ n in atTop,
          P {ω | ε ≤ ‖v n ω‖} ≤ ENNReal.ofReal ((C / ε ^ (2 * k)) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
        filter_upwards [hint, hbound, eventually_ge_atTop 1] with n hint_n hbound_n hn1
        have hsub : {ω | ε ≤ ‖v n ω‖} ⊆ ⋃ i : Fin n, {ω | ε ≤ |v n ω i|} := by
          intro ω hω
          by_contra hnot
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
          have hlt : ‖v n ω‖ < ε := (pi_norm_lt_iff hε).mpr fun i ↦ by
            rw [Real.norm_eq_abs]; exact hnot i
          exact not_lt_of_ge hω hlt
        calc P {ω | ε ≤ ‖v n ω‖}
            ≤ P (⋃ i : Fin n, {ω | ε ≤ |v n ω i|}) := measure_mono hsub
          _ ≤ ∑ i : Fin n, P {ω | ε ≤ |v n ω i|} := measure_iUnion_fintype_le P _
          _ ≤ ∑ i : Fin n, ENNReal.ofReal ((∫ ω, (v n ω i) ^ (2 * k) ∂P) / ε ^ (2 * k)) :=
              Finset.sum_le_sum fun i _ ↦
                measure_abs_ge_le_of_even_moment (hmeas n i) k (hint_n i) hε
          _ ≤ ∑ _i : Fin n, ENNReal.ofReal ((C * (n : ℝ) ^ (-(5 / 2 : ℝ))) / ε ^ (2 * k)) :=
              Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal
                (div_le_div_of_nonneg_right (hbound_n i) (by positivity))
          _ = ENNReal.ofReal ((n : ℝ) * ((C * (n : ℝ) ^ (-(5 / 2 : ℝ))) / ε ^ (2 * k))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          _ = ENNReal.ofReal ((C / ε ^ (2 * k)) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
              congr 1
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
              have hrpow : (n : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ)) = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
                calc (n : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ))
                    = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by rw [Real.rpow_one]
                  _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add hn_pos]; norm_num
              calc (n : ℝ) * (C * (n : ℝ) ^ (-(5 / 2 : ℝ)) / ε ^ (2 * k))
                  = (C / ε ^ (2 * k)) * ((n : ℝ) * (n : ℝ) ^ (-(5 / 2 : ℝ))) := by ring
                _ = (C / ε ^ (2 * k)) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hrpow]
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      have hsum_p : Summable (fun n : ℕ ↦ (C / ε ^ (2 * k)) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
        have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by norm_num)
        refine (hbase.mul_left (C / ε ^ (2 * k))).congr fun n ↦ ?_
        rw [Real.rpow_neg (Nat.cast_nonneg n)]
      let g : ℕ → ℝ := fun n ↦
        if n < N then (P {ω | ε ≤ ‖v n ω‖}).toReal
        else (C / ε ^ (2 * k)) * (n : ℝ) ^ (-(3 / 2 : ℝ))
      have hg : Summable g := (summable_nat_add_iff N).mp <|
        (hsum_p.comp_injective (add_left_injective N)).congr fun n ↦ by
          dsimp only [g, Function.comp]
          rw [ite_eq_right (by omega : ¬ n + N < N)]
      have hle_g : ∀ n : ℕ, P {ω | ε ≤ ‖v n ω‖} ≤ ENNReal.ofReal (g n) := fun n ↦ by
        dsimp only [g]
        split_ifs with hn
        · rw [ENNReal.ofReal_toReal (measure_ne_top P _)]
        · exact hN n (by omega)
      exact ne_top_of_le_ne_top hg.tsum_ofReal_ne_top (tsum_le_tsum hle_g)
    have hae_not : ∀ᵐ ω ∂P, ω ∉ Filter.limsup (fun n ↦ {ω | ε ≤ ‖v n ω‖}) atTop := by
      rw [ae_iff]; simpa using hbc
    filter_upwards [hae_not] with ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_forall, not_exists, not_le] at hω
    obtain ⟨N, hN⟩ := hω
    exact eventually_atTop.mpr ⟨N, hN⟩
  have hall : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n in atTop, ‖v n ω‖ < ((m : ℝ) + 1)⁻¹ :=
    ae_all_iff.mpr fun m ↦ hε _ (by positivity)
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  linarith [one_div ((m : ℝ) + 1)]

/-- Helper: for any $A, \alpha > 0$ with $\alpha < 1$, eventually
$A \cdot n^\alpha \le (n - 1) / 2$. -/
private theorem eventually_mul_rpow_le_sub_one_div_two (A : ℝ) {α : ℝ} (hα : α < 1) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ α ≤ ((n - 1 : ℕ) : ℝ) / 2 := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - α)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, htend.eventually_ge_atTop (4 * max A 1)] with n hn2 hn_big
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsub : (n : ℝ) / 4 ≤ ((n - 1 : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    linarith
  have hmul : A * (n : ℝ) ^ α ≤ (n : ℝ) / 4 := by
    have h1 : A ≤ max A 1 := le_max_left _ _
    have h2 : (n : ℝ) ^ α * (4 * max A 1) ≤ (n : ℝ) ^ α * (n : ℝ) ^ (1 - α) :=
      mul_le_mul_of_nonneg_left hn_big (by positivity)
    rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one] at h2
    nlinarith [Real.rpow_nonneg (le_of_lt hn_pos) α]
  exact hmul.trans hsub

/-- **Almost-sure $\ell_\infty$ tree approximation for non-backtracking walk iteration**:
for $t(n) \le n^{1/20}$, $\|y_{t(n)} - Z_{t(n)\text{-path}}\|_\infty \to 0$ almost surely. -/
theorem nbWalk_tree_approx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ n : ℕ, IsRademacherWignerMatrix P n (A n))
    (t : ℕ → ℕ) (ht : ∀ n : ℕ, (t n : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖nbWalkIter (t n) (A n ω) - pathDiagramEval (t n) (A n ω)‖)
      atTop (nhds 0) := by
  have : IsProbabilityMeasure P := (hA 0).1
  let v : ∀ n : ℕ, Ω → Fin n → ℝ := fun n ω i ↦
    nbWalkIter (t n) (A n ω) i - pathDiagramEval (t n) (A n ω) i
  have hmeas_v : ∀ n (i : Fin n), Measurable (fun ω ↦ v n ω i) := fun n i ↦ by
    have hnb : Measurable (fun ω ↦ nbWalkIter (t n) (A n ω) i) := by
      have h1 : (fun ω ↦ nbWalkIter (t n) (A n ω) i) =
          fun ω ↦ ∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal 1 (t n) ↦
            γ.IsNonBacktracking ∧ γ.IsLoopFree), γ.eval (A n ω) i :=
        funext fun ω ↦ by
          simpa using nbWalkIter_pow_eq_sum_traversals le_rfl (A n ω) ((hA n).2.2.1 ω) i
      rw [h1]
      exact Finset.measurable_sum _ fun γ _ ↦ Finset.measurable_sum _ fun φ _ ↦
        Finset.measurable_prod _ fun r _ ↦ Finset.measurable_prod _ fun s _ ↦ (hA n).2.2.2.1 _ _
    have hpath : Measurable (fun ω ↦ pathDiagramEval (t n) (A n ω) i) :=
      Finset.measurable_sum _ fun φ _ ↦ Finset.measurable_prod _ fun r _ ↦ (hA n).2.2.2.1 _ _
    exact hnb.sub hpath
  have hint_v : ∀ᶠ n in atTop, ∀ i : Fin n, Integrable (fun ω ↦ (v n ω i) ^ 10) P := by
    filter_upwards [eventually_ge_atTop 2] with n hn2 i
    have hpt : (fun ω ↦ (v n ω i) ^ 10) =
        fun ω ↦ ∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal 10 (t n) ↦
          γ.IsNonBacktracking ∧ γ.IsLoopFree ∧ γ.IsNonFullForward), γ.eval (A n ω) i :=
      funext fun ω ↦ nbWalkIter_sub_path_pow_eq_sum_traversals (by omega : 1 ≤ 10) (A n ω)
        ((hA n).2.2.1 ω) i
    rw [hpt]
    exact integrable_finsetSum _ fun γ _ ↦ rademacher_traversal_eval_integrable (hA n) hn2 γ i
  let C : ℝ := 64 * (48 * Real.exp 1 * 10) ^ 50
  have hsmall_ev := eventually_mul_rpow_le_sub_one_div_two
    ((48 * Real.exp 1 * 10) ^ 6) (by norm_num : (3 / 10 : ℝ) < 1)
  have hbound_v : ∀ᶠ n in atTop, ∀ i : Fin n,
      ∫ ω, (v n ω i) ^ 10 ∂P ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2, hsmall_ev] with n hn2 hsm i
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    by_cases ht0 : t n = 0
    · have hzero : ∀ ω, v n ω i = 0 := fun ω ↦ by
        dsimp only [v]; rw [ht0, nbWalkIter_zero, pathDiagramEval_eq]
        have hfilt : Finset.univ.filter (fun φ : Fin 1 ↪ Fin n ↦ φ 0 = i) =
            {⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩} := by
          ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ Function.Embedding.ext fun x ↦ by rw [Fin.eq_zero x, h]; rfl,
            fun h ↦ by rw [h]; rfl⟩
        rw [hfilt]; simp
      simp only [hzero, zero_pow (by norm_num : 10 ≠ 0), integral_zero]
      positivity
    · have ht1 : 1 ≤ t n := Nat.pos_of_ne_zero ht0
      have hsm_n : (48 * Real.exp 1 * ((2 * 5 * t n : ℕ) : ℝ)) ^ 6 ≤ ((n - 1 : ℕ) : ℝ) / 2 := by
        have hbase : 48 * Real.exp 1 * ((2 * 5 * t n : ℕ) : ℝ) ≤
            48 * Real.exp 1 * 10 * (n : ℝ) ^ (1 / 20 : ℝ) := by
          push_cast
          have := ht n
          nlinarith [Real.exp_pos 1]
        calc (48 * Real.exp 1 * ((2 * 5 * t n : ℕ) : ℝ)) ^ 6
            ≤ (48 * Real.exp 1 * 10 * (n : ℝ) ^ (1 / 20 : ℝ)) ^ 6 :=
              pow_le_pow_left₀ (by positivity) hbase 6
          _ = (48 * Real.exp 1 * 10) ^ 6 * (n : ℝ) ^ (3 / 10 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 20 : ℝ)) 6,
                ← Real.rpow_mul (le_of_lt hn_pos)]
              norm_num
          _ ≤ ((n - 1 : ℕ) : ℝ) / 2 := hsm
      have hm := nbWalkIter_sub_path_moment_bound (hA n) hn2 (by omega : 1 ≤ 5) ht1 i hsm_n
      have hinv : (((n - 1 : ℕ) : ℝ)⁻¹) ^ 5 ≤ 32 * (n : ℝ) ^ (-(5 : ℝ)) := by
        have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2; linarith
        have hle : ((n - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (n : ℝ)⁻¹ := by
          rw [inv_le_iff_one_le_mul₀' (by linarith)]
          calc (1 : ℝ) = (2 * (n : ℝ)⁻¹) * ((n : ℝ) / 2) := by field_simp [ne_of_gt hn_pos]
            _ ≤ (2 * (n : ℝ)⁻¹) * ((n - 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hhalf (by positivity)
            _ = ((n - 1 : ℕ) : ℝ) * (2 * (n : ℝ)⁻¹) := by ring
        calc (((n - 1 : ℕ) : ℝ)⁻¹) ^ 5 ≤ (2 * (n : ℝ)⁻¹) ^ 5 :=
              pow_le_pow_left₀ (by positivity) hle 5
          _ = 32 * (n : ℝ) ^ (-(5 : ℝ)) := by
              rw [mul_pow, Real.rpow_neg (le_of_lt hn_pos), inv_pow]
              norm_num
      have ht50 : (48 * Real.exp 1 * ((2 * 5 * t n : ℕ) : ℝ)) ^ 50 ≤
          (48 * Real.exp 1 * 10) ^ 50 * (n : ℝ) ^ (5 / 2 : ℝ) := by
        have hbase : 48 * Real.exp 1 * ((2 * 5 * t n : ℕ) : ℝ) ≤
            48 * Real.exp 1 * 10 * (n : ℝ) ^ (1 / 20 : ℝ) := by
          push_cast; nlinarith [ht n, Real.exp_pos 1]
        calc (48 * Real.exp 1 * ((2 * 5 * t n : ℕ) : ℝ)) ^ 50
            ≤ (48 * Real.exp 1 * 10 * (n : ℝ) ^ (1 / 20 : ℝ)) ^ 50 :=
              pow_le_pow_left₀ (by positivity) hbase 50
          _ = (48 * Real.exp 1 * 10) ^ 50 * (n : ℝ) ^ (5 / 2 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 20 : ℝ)) 50,
                ← Real.rpow_mul (le_of_lt hn_pos)]
              norm_num
      calc ∫ ω, (v n ω i) ^ 10 ∂P
          ≤ 2 * (48 * Real.exp 1 * ((2 * 5 * t n : ℕ) : ℝ)) ^ 50 *
              (((n - 1 : ℕ) : ℝ)⁻¹) ^ 5 := hm
        _ ≤ 2 * ((48 * Real.exp 1 * 10) ^ 50 * (n : ℝ) ^ (5 / 2 : ℝ)) *
              (32 * (n : ℝ) ^ (-(5 : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht50 (by norm_num)) hinv
              (by positivity) (by positivity)
        _ = C * ((n : ℝ) ^ (5 / 2 : ℝ) * (n : ℝ) ^ (-(5 : ℝ))) := by dsimp only [C]; ring
        _ = C * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; norm_num
  exact ae_tendsto_zero_norm_of_even_moment v 5 C hmeas_v hint_v hbound_v

/-- Almost-sure $\ell_\infty$ equivalence between `debiasedPowerIter` and `nbWalkIter` for
$t(n) \le n^{1/20}$. -/
theorem debiasedPowerIter_sub_nbWalkIter_ae_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ n : ℕ, IsRademacherWignerMatrix P n (A n))
    (t : ℕ → ℕ) (ht : ∀ n : ℕ, (t n : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ‖debiasedPowerIter (t n) (A n ω) - nbWalkIter (t n) (A n ω)‖)
      atTop (nhds 0) := by
  have : IsProbabilityMeasure P := (hA 0).1
  let v : ∀ n : ℕ, Ω → Fin n → ℝ := fun n ω i ↦
    debiasedPowerIter (t n) (A n ω) i - nbWalkIter (t n) (A n ω) i
  have hmeas_dp : ∀ n k (i : Fin n), Measurable (fun ω ↦ debiasedPowerIter k (A n ω) i) := by
    intro n k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i
      match k with
      | 0 => exact measurable_const
      | 1 => exact Finset.measurable_sum _ fun l _ ↦ (hA n).2.2.2.1 i l
      | k' + 2 =>
        exact (Finset.measurable_sum _ fun l _ ↦
          ((hA n).2.2.2.1 i l).mul (ih (k' + 1) (by omega) l)).sub (ih k' (by omega) i)
  have hmeas_nb : ∀ n k (i : Fin n), Measurable (fun ω ↦ nbWalkIter k (A n ω) i) := fun n k i ↦ by
    have h1 : (fun ω ↦ nbWalkIter k (A n ω) i) =
        fun ω ↦ ∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal 1 k ↦
          γ.IsNonBacktracking ∧ γ.IsLoopFree), γ.eval (A n ω) i :=
      funext fun ω ↦ by
        simpa using nbWalkIter_pow_eq_sum_traversals le_rfl (A n ω) ((hA n).2.2.1 ω) i
    rw [h1]
    exact Finset.measurable_sum _ fun γ _ ↦ Finset.measurable_sum _ fun φ _ ↦
      Finset.measurable_prod _ fun r _ ↦ Finset.measurable_prod _ fun s _ ↦ (hA n).2.2.2.1 _ _
  have hmeas_v : ∀ n (i : Fin n), Measurable (fun ω ↦ v n ω i) := fun n i ↦
    (hmeas_dp n (t n) i).sub (hmeas_nb n (t n) i)
  have hsmall_ev := eventually_mul_rpow_le_sub_one_div_two
    ((48 * Real.exp 1 * 8) ^ 6) (by norm_num : (3 / 10 : ℝ) < 1)
  have hint_v : ∀ᶠ n in atTop, ∀ i : Fin n, Integrable (fun ω ↦ (v n ω i) ^ 4) P := by
    filter_upwards [eventually_ge_atTop 2] with n hn2 i
    have : IsProbabilityMeasure P := (hA n).1
    have hbd_dp : ∀ k, ∃ M : ℝ, ∀ j : Fin n, ∀ᵐ ω ∂P, |debiasedPowerIter k (A n ω) j| ≤ M := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        match k with
        | 0 => exact ⟨1, fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
            simp [debiasedPowerIter_zero]⟩
        | 1 =>
          refine ⟨(n : ℝ) * (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹, fun j ↦ ?_⟩
          have hall : ∀ᵐ ω ∂P, ∀ l : Fin n, |A n ω j l| ≤ (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ :=
            ae_all_iff.mpr fun l ↦ rademacher_entry_ae_abs_le (hA n) hn2 j l
          filter_upwards [hall] with ω hω
          calc |∑ l : Fin n, A n ω j l|
              ≤ ∑ l : Fin n, |A n ω j l| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _l : Fin n, (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ := Finset.sum_le_sum fun l _ ↦ hω l
            _ = (n : ℝ) * (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ := by simp
        | k' + 2 =>
          obtain ⟨M1, hM1⟩ := ih (k' + 1) (by omega)
          obtain ⟨M0, hM0⟩ := ih k' (by omega)
          refine ⟨(n : ℝ) * (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ * max M1 0 + max M0 0, fun j ↦ ?_⟩
          have hallA : ∀ᵐ ω ∂P, ∀ l : Fin n, |A n ω j l| ≤ (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ :=
            ae_all_iff.mpr fun l ↦ rademacher_entry_ae_abs_le (hA n) hn2 j l
          have hall1 : ∀ᵐ ω ∂P, ∀ l : Fin n, |debiasedPowerIter (k' + 1) (A n ω) l| ≤ M1 :=
            ae_all_iff.mpr hM1
          filter_upwards [hallA, hall1, hM0 j] with ω hωA hω1 hω0
          rw [debiasedPowerIter_add_two]
          calc |(∑ l, A n ω j l * debiasedPowerIter (k' + 1) (A n ω) l) -
                debiasedPowerIter k' (A n ω) j|
              ≤ (∑ l : Fin n, |A n ω j l| * |debiasedPowerIter (k' + 1) (A n ω) l|) +
                |debiasedPowerIter k' (A n ω) j| := by
                refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
                exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; exact le_rfl)
            _ ≤ (∑ _l : Fin n, (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ * max M1 0) + max M0 0 := by
                refine add_le_add (Finset.sum_le_sum fun l _ ↦ ?_) (hω0.trans (le_max_left _ _))
                exact mul_le_mul (hωA l) ((hω1 l).trans (le_max_left _ _)) (abs_nonneg _)
                  (by positivity)
            _ = (n : ℝ) * (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ * max M1 0 + max M0 0 := by
                simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    obtain ⟨Mdp, hMdp⟩ := hbd_dp (t n)
    have hbd_nb : ∃ M : ℝ, ∀ᵐ ω ∂P, |nbWalkIter (t n) (A n ω) i| ≤ M := by
      have hnb4 : Integrable (fun ω ↦ (nbWalkIter (t n) (A n ω) i) ^ 4) P := by
        have hpt : (fun ω ↦ (nbWalkIter (t n) (A n ω) i) ^ 4) =
            fun ω ↦ ∑ γ ∈ Finset.univ.filter (fun γ : CanonicalTraversal 4 (t n) ↦
              γ.IsNonBacktracking ∧ γ.IsLoopFree), γ.eval (A n ω) i :=
          funext fun ω ↦ nbWalkIter_pow_eq_sum_traversals (by omega : 1 ≤ 4) (A n ω)
            ((hA n).2.2.1 ω) i
        rw [hpt]
        exact integrable_finsetSum _ fun γ _ ↦ rademacher_traversal_eval_integrable (hA n) hn2 γ i
      -- Actually nbWalkIter is also bounded a.e. directly from walk sum!
      refine ⟨((n : ℝ) ^ (t n + 1)) * ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ (t n), ?_⟩
      have hall : ∀ᵐ ω ∂P, ∀ u v : Fin n, |A n ω u v| ≤ (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ :=
        ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ rademacher_entry_ae_abs_le (hA n) hn2 u v
      filter_upwards [hall] with ω hω
      rw [nbWalkIter_eq_sum_walks (A n ω) ((hA n).2.2.1 ω) (t n) i]
      calc |∑ w : Fin (t n + 1) → Fin n,
            if w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w then
              ∏ r : Fin (t n), A n ω (w r.castSucc) (w r.succ) else 0|
          ≤ ∑ w : Fin (t n + 1) → Fin n,
            |if w 0 = i ∧ IsNBWalk w ∧ IsLoopFreeWalk w then
              ∏ r : Fin (t n), A n ω (w r.castSucc) (w r.succ) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w : Fin (t n + 1) → Fin n, ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ (t n) := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            split_ifs
            · rw [Finset.abs_prod]
              calc ∏ r : Fin (t n), |A n ω (w r.castSucc) (w r.succ)|
                  ≤ ∏ _r : Fin (t n), (Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹ :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ hω _ _
                _ = ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ (t n) := by simp
            · rw [abs_zero]; positivity
        _ = ((n : ℝ) ^ (t n + 1)) * ((Real.sqrt ((n - 1 : ℕ) : ℝ))⁻¹) ^ (t n) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    obtain ⟨Mnb, hMnb⟩ := hbd_nb
    refine Integrable.of_bound ((hmeas_v n i).pow_const 4).aestronglyMeasurable
      ((max Mdp 0 + max Mnb 0) ^ 4) ?_
    filter_upwards [hMdp i, hMnb] with ω h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have habs : |v n ω i| ≤ max Mdp 0 + max Mnb 0 :=
      (abs_sub _ _).trans (add_le_add (h1.trans (le_max_left _ _)) (h2.trans (le_max_left _ _)))
    calc v n ω i ^ 4 = |v n ω i| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      _ ≤ (max Mdp 0 + max Mnb 0) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
  let C : ℝ := 512 * (48 * Real.exp 1 * 4) ^ 8 * (2 ^ 16) * 16
  have hbound_v : ∀ᶠ n in atTop, ∀ i : Fin n,
      ∫ ω, (v n ω i) ^ 4 ∂P ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 3, hsmall_ev] with n hn3 hsm i
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    have ht1_le : (t n + 1 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 20 : ℝ) := by linarith [ht n]
    have hsm_n : (48 * Real.exp 1 * ((4 * (t n + 1) : ℕ) : ℝ)) ^ 6 ≤ ((n - 1 : ℕ) : ℝ) / 2 := by
      have hbase : 48 * Real.exp 1 * ((4 * (t n + 1) : ℕ) : ℝ) ≤
          48 * Real.exp 1 * 8 * (n : ℝ) ^ (1 / 20 : ℝ) := by
        push_cast; nlinarith [ht1_le, Real.exp_pos 1]
      calc (48 * Real.exp 1 * ((4 * (t n + 1) : ℕ) : ℝ)) ^ 6
          ≤ (48 * Real.exp 1 * 8 * (n : ℝ) ^ (1 / 20 : ℝ)) ^ 6 :=
            pow_le_pow_left₀ (by positivity) hbase 6
        _ = (48 * Real.exp 1 * 8) ^ 6 * (n : ℝ) ^ (3 / 10 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 20 : ℝ)) 6,
              ← Real.rpow_mul (le_of_lt hn_pos)]
            norm_num
        _ ≤ ((n - 1 : ℕ) : ℝ) / 2 := hsm
    have hm := debiasedPowerIter_sub_nbWalkIter_fourth_moment_bound (hA n) hn3 i hsm_n
    have hinv : (((n - 1 : ℕ) : ℝ)⁻¹) ^ 4 ≤ 16 * (n : ℝ) ^ (-(4 : ℝ)) := by
      have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn3; linarith
      have hle : ((n - 1 : ℕ) : ℝ)⁻¹ ≤ 2 * (n : ℝ)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀' (by linarith)]
        calc (1 : ℝ) = (2 * (n : ℝ)⁻¹) * ((n : ℝ) / 2) := by field_simp [ne_of_gt hn_pos]
          _ ≤ (2 * (n : ℝ)⁻¹) * ((n - 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hhalf (by positivity)
          _ = ((n - 1 : ℕ) : ℝ) * (2 * (n : ℝ)⁻¹) := by ring
      calc (((n - 1 : ℕ) : ℝ)⁻¹) ^ 4 ≤ (2 * (n : ℝ)⁻¹) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hle 4
        _ = 16 * (n : ℝ) ^ (-(4 : ℝ)) := by
            rw [mul_pow, Real.rpow_neg (le_of_lt hn_pos), inv_pow]
            norm_num
    have ht16 : (t n + 1 : ℝ) ^ 16 ≤ 2 ^ 16 * (n : ℝ) ^ (4 / 5 : ℝ) := by
      calc (t n + 1 : ℝ) ^ 16 ≤ (2 * (n : ℝ) ^ (1 / 20 : ℝ)) ^ 16 :=
            pow_le_pow_left₀ (by positivity) ht1_le 16
        _ = 2 ^ 16 * (n : ℝ) ^ (4 / 5 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 20 : ℝ)) 16,
              ← Real.rpow_mul (le_of_lt hn_pos)]
            norm_num
    have hrpow_le : (n : ℝ) ^ (-(16 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    calc ∫ ω, (v n ω i) ^ 4 ∂P
        ≤ 512 * (48 * Real.exp 1 * 4) ^ 8 * ((t n + 1 : ℝ) ^ 16) *
            (((n - 1 : ℕ) : ℝ)⁻¹) ^ 4 := hm
      _ ≤ 512 * (48 * Real.exp 1 * 4) ^ 8 * (2 ^ 16 * (n : ℝ) ^ (4 / 5 : ℝ)) *
            (16 * (n : ℝ) ^ (-(4 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht16 (by positivity)) hinv
            (by positivity) (by positivity)
      _ = C * ((n : ℝ) ^ (4 / 5 : ℝ) * (n : ℝ) ^ (-(4 : ℝ))) := by dsimp only [C]; ring
      _ = C * (n : ℝ) ^ (-(16 / 5 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ C * (n : ℝ) ^ (-(5 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  exact ae_tendsto_zero_norm_of_even_moment v 2 C hmeas_v hint_v hbound_v

/-- **Theorem `thm:power-iteration`** (`poly-iterations.tex`, unmodified):
Suppose $A = A(n)$ satisfies Assumption `assume:rademacher` (`IsRademacherWignerMatrix`) and
$x_t$ is generated by debiased power iteration (`debiasedPowerIter`, `eq:debiased-power-iteration`).
Then there exist universal constants $c, \delta > 0$ such that for every $t(n) \le c n^\delta$,
$$\|x_{t(n)} - Z_{t(n)\text{-path}}\|_\infty \xrightarrow{\text{a.s.}} 0.$$ -/
theorem power_iteration_tree_approx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ n : ℕ, IsRademacherWignerMatrix P n (A n)) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∀ (t : ℕ → ℕ), (∀ n : ℕ, (t n : ℝ) ≤ c * (n : ℝ) ^ δ) →
        ∀ᵐ ω ∂P,
          Tendsto
            (fun n ↦ ‖debiasedPowerIter (t n) (A n ω) - pathDiagramEval (t n) (A n ω)‖)
            atTop (nhds 0) := by
  refine ⟨1, 1 / 20, by norm_num, by norm_num, fun t ht ↦ ?_⟩
  have ht' : ∀ n : ℕ, (t n : ℝ) ≤ (n : ℝ) ^ (1 / 20 : ℝ) := fun n ↦ by
    simpa using ht n
  filter_upwards [debiasedPowerIter_sub_nbWalkIter_ae_tendsto_zero hA t ht',
    nbWalk_tree_approx hA t ht'] with ω h1 h2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using h1.add h2)
  have hsplit : debiasedPowerIter (t n) (A n ω) - pathDiagramEval (t n) (A n ω) =
      (debiasedPowerIter (t n) (A n ω) - nbWalkIter (t n) (A n ω)) +
      (nbWalkIter (t n) (A n ω) - pathDiagramEval (t n) (A n ω)) := by
    ext i; simp
  rw [hsplit]
  exact norm_add_le _ _

end Papers.arxiv_2404_07881

end
