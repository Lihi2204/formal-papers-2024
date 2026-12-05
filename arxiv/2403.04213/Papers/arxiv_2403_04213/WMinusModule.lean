module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunguang Xia, Tianyu Ma, Xiao Dong,
   Mingjing Zhang, "Representations of non-finitely graded Lie algebras related to Virasoro
   algebra", arXiv:2403.04213 (v1), https://arxiv.org/abs/2403.04213, DOI:
   https://doi.org/10.1515/forum-2023-0320. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2403_04213.VirPrelims

/-!
# Free Rank-One $\mathcal{U}(\mathfrak{h})$-Modules over $\mathcal{W}(-1)$

Formalization of the rank-one free $\mathcal{U}(\mathfrak{h})$-modules
$\Omega_{\mathcal{W}(-1)}(\lambda, \alpha, \beta)$ over $\mathcal{W}(-1)$ from Section 4 of
Chunguang Xia, Tianyu Ma, Xiao Dong, and Mingjing Zhang, *Representations of non-finitely graded
Lie algebras related to Virasoro algebra* (`arXiv:2403.04213v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2403.04213».binWMinus`: generalized binomial coefficient $\binom{m+s-1}{s}$.
- `Papers.«arxiv-2403.04213».wMinusGenEnd`: complex linear endomorphism $L_{i,m}$ on
  $\mathbb{C}[t]$, together with `wMinusGenEnd_eq_iff_X_pow`.
- `Papers.«arxiv-2403.04213».OmegaWMinus`: the $\mathcal{W}(-1)$-module
  $\Omega_{\mathcal{W}(-1)}(\lambda, \alpha, \beta) = \mathbb{C}[t]$, with
  `prop_WMinus_module` (`\label{W-1-module}`), `OmegaWMinus.isFreeRankOne`, and
  `OmegaWMinus.tSubmodule`.
- `Papers.«arxiv-2403.04213».lemma_wMinus_action_on_tk`: expansion of $L_{i,m} \cdot t^k$ in
  terms of $L_{i,m+s} \cdot 1$ (`\label{w-1-action-on-tk}`, `\eqref{claim-relation-2.1}`).

## Source correspondence

- `main.tex`: Section 4 (`L587–L696`), `\eqref{action-of-w-1}`,
  `\eqref{action-of-w-1-ft}`, `\label{W-1-module}`, `\label{w-1-action-on-tk}`,
  `\eqref{claim-relation-2.1}`.
-/

public section

namespace Papers.arxiv_2403_04213

open Module

/-! ### Generalized binomial coefficients for $\mathcal{W}(-1)$ -/

/-- Generalized binomial coefficient $\binom{m+s-1}{s}$ for $m, s \in \mathbb{N}$, with
$\binom{-1}{0} = 1$ and $\binom{s-1}{s} = 0$ for $s > 0$. -/
@[expose] def binWMinus (m s : ℕ) : ℕ :=
  if m = 0 then (if s = 0 then 1 else 0) else (m + s - 1).choose s

/-- Evaluating `binWMinus 0 s`. -/
@[simp] lemma binWMinus_zero_left (s : ℕ) : binWMinus 0 s = if s = 0 then 1 else 0 := by
  simp [binWMinus]
/-- Evaluating `binWMinus m 0`. -/
@[simp] lemma binWMinus_zero_right (m : ℕ) : binWMinus m 0 = 1 := by cases m <;> simp [binWMinus]
/-- Evaluating `binWMinus 1 s`. -/
@[simp] lemma binWMinus_one_left (s : ℕ) : binWMinus 1 s = 1 := by simp [binWMinus]
/-- Evaluating `binWMinus 2 s`. -/
@[simp] lemma binWMinus_two_left (s : ℕ) : binWMinus 2 s = s + 1 := by
  simp [binWMinus, show 2 + s - 1 = s + 1 by omega, Nat.choose_succ_self_right]
/-- Evaluating `binWMinus 0 (s + 1)`. -/
lemma binWMinus_zero_succ (s : ℕ) : binWMinus 0 (s + 1) = 0 := by simp
/-- Evaluating `binWMinus (m + 1) s`. -/
lemma binWMinus_succ_left (m s : ℕ) : binWMinus (m + 1) s = (m + s).choose s := by
  simp [binWMinus]

/-- Pascal identity for `binWMinus`. -/
lemma binWMinus_pascal (m s : ℕ) :
    binWMinus m (s + 1) + binWMinus (m + 1) s = binWMinus (m + 1) (s + 1) := by
  cases m with | zero => simp | succ m =>
  simp only [binWMinus_succ_left]; rw [show m + 1 + (s + 1) = m + s + 1 + 1 by omega,
    Nat.choose_succ_succ', show m + 1 + s = m + s + 1 by omega,
    show m + (s + 1) = m + s + 1 by omega, add_comm]

/-- Absorption identity `(s + 1) * binWMinus m (s + 1) = m * binWMinus (m + 1) s`. -/
lemma succ_mul_binWMinus_succ (m s : ℕ) :
    (s + 1) * binWMinus m (s + 1) = m * binWMinus (m + 1) s := by
  cases m with | zero => simp | succ m =>
  rw [binWMinus_succ_left, binWMinus_succ_left, show m + (s + 1) = m + s + 1 by omega,
    show m + 1 + s = m + s + 1 by omega, mul_comm (s + 1), Nat.choose_succ_right_eq,
    show m + s + 1 - s = m + 1 by omega, mul_comm]

/-- Absorption identity for positive `s`: `s * binWMinus m s = m * binWMinus (m + 1) (s - 1)`. -/
lemma mul_binWMinus_of_pos (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    s * binWMinus m s = m * binWMinus (m + 1) (s - 1) := by
  cases s with | zero => omega | succ r => simpa using succ_mul_binWMinus_succ m r

/-- Identity `(m + s) * binWMinus m s = m * binWMinus (m + 1) s`. -/
lemma add_mul_binWMinus (m s : ℕ) : (m + s) * binWMinus m s = m * binWMinus (m + 1) s := by
  cases m with | zero => cases s <;> simp | succ m =>
  cases s with | zero => simp | succ r =>
  rw [Nat.add_mul, succ_mul_binWMinus_succ (m + 1) r, ← mul_add, binWMinus_pascal]

section
open Polynomial (X C derivative smul_eq_C_mul iterate_derivative_eq_zero)
open Finset (range sum_range_succ sum_congr sum_add_distrib sum_comm mul_sum mem_range
  sum_eq_single)
open Function (iterate_succ_apply')

/-- Hockey-stick sum `∑ s ∈ range (k + 1), binWMinus n s = binWMinus (n + 1) k`. -/
lemma sum_range_binWMinus (n k : ℕ) :
    ∑ s ∈ range (k + 1), binWMinus n s = binWMinus (n + 1) k := by
  induction k with | zero => simp | succ k ih =>
  rw [sum_range_succ, ih, add_comm (binWMinus (n + 1) k), binWMinus_pascal]

private lemma sum_range_weighted1_binWMinus (n k : ℕ) :
    ∑ s ∈ range (k + 1), (k + 1 - s) * binWMinus n s = binWMinus (n + 2) k := by
  induction k with | zero => simp | succ k ih =>
  have hsp : ∑ s ∈ range (k + 1), (k + 2 - s) * binWMinus n s =
      ∑ s ∈ range (k + 1), (k + 1 - s) * binWMinus n s + ∑ s ∈ range (k + 1), binWMinus n s := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun s hs ↦ ?_
    rw [mem_range] at hs; rw [show k + 2 - s = (k + 1 - s) + 1 by omega, add_mul, one_mul]
  rw [sum_range_succ (fun s ↦ (k + 2 - s) * binWMinus n s) (k + 1),
    show k + 2 - (k + 1) = 1 by omega, one_mul, hsp, ih, add_assoc,
    ← sum_range_succ (fun s ↦ binWMinus n s) (k + 1), sum_range_binWMinus,
    add_comm (binWMinus (n + 2) k), binWMinus_pascal]

private lemma sum_range_weighted2_binWMinus (n k : ℕ) :
    ∑ s ∈ range (k + 1), (k + 1 - s) * (k + 2 - s) * binWMinus n s =
      2 * binWMinus (n + 3) k := by
  induction k with | zero => simp | succ k ih =>
  have hsp : ∑ s ∈ range (k + 1), (k + 2 - s) * (k + 3 - s) * binWMinus n s =
      ∑ s ∈ range (k + 1), (k + 1 - s) * (k + 2 - s) * binWMinus n s +
        2 * ∑ s ∈ range (k + 1), (k + 2 - s) * binWMinus n s := by
    rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun s hs ↦ ?_
    rw [mem_range] at hs; rw [show k + 3 - s = (k + 1 - s) + 2 by omega]; ring
  rw [sum_range_succ (fun s ↦ (k + 2 - s) * (k + 3 - s) * binWMinus n s) (k + 1),
    show k + 2 - (k + 1) = 1 by omega, show k + 3 - (k + 1) = 2 by omega, hsp, ih, add_assoc,
    show 1 * 2 * binWMinus n (k + 1) = 2 * ((k + 2 - (k + 1)) * binWMinus n (k + 1)) by
      rw [show k + 2 - (k + 1) = 1 by omega]; ring, ← mul_add,
    ← sum_range_succ (fun s ↦ (k + 2 - s) * binWMinus n s) (k + 1),
    sum_range_weighted1_binWMinus, ← mul_add, add_comm (binWMinus (n + 3) k), binWMinus_pascal]

/-! ### Polynomial derivative and finite-sum helpers -/

private lemma iterate_derivative_comp_X_sub (p : Polynomial ℂ) (c : ℂ) (s : ℕ) :
    derivative^[s] (p.comp (X - C c)) = (derivative^[s] p).comp (X - C c) := by
  induction s generalizing p with | zero => rfl | succ k ih =>
  rw [iterate_succ_apply', iterate_succ_apply', ih]; simp [Polynomial.derivative_comp]

private lemma iterate_derivative_X_sub_mul (a : ℂ) (q : Polynomial ℂ) (s : ℕ) :
    derivative^[s] ((X - C a) * q) =
      (X - C a) * derivative^[s] q + (s : ℂ) • derivative^[s - 1] q := by
  induction s with | zero => simp | succ k ih =>
  rw [iterate_succ_apply', ih, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_X_sub_C, one_mul, Polynomial.derivative_smul,
    ← iterate_succ_apply' derivative]
  cases k with | zero => simp [add_comm] | succ r =>
  rw [Nat.add_sub_cancel r 1, Nat.add_sub_cancel (r + 1) 1, ← iterate_succ_apply' derivative r q,
    iterate_succ_apply' derivative (r + 1) q, smul_eq_C_mul, smul_eq_C_mul]
  push_cast; simp only [map_add, map_one]; ring

private lemma sum_square_eq_sum_diag (M : ℕ) (P : ℕ → ℕ → Polynomial ℂ)
    (g : ℕ → Polynomial ℂ) (hg : ∀ k ≥ M, g k = 0) :
    ∑ r ∈ range (M + 1), ∑ s ∈ range (M + 1), P r s * g (r + s) =
      ∑ k ∈ range M, (∑ s ∈ range (k + 1), P (k - s) s) * g k := by
  have hexp r s : P r s * g (r + s) = ∑ k ∈ range M, if r + s = k then P r s * g k else 0 := by
    rw [Finset.sum_ite_eq]; simp only [mem_range]
    split_ifs with h <;> [rfl; rw [hg _ (by omega), mul_zero]]
  simp_rw [hexp]; conv_lhs => enter [2, r]; rw [sum_comm]
  rw [sum_comm]; refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk; rw [sum_comm, Finset.sum_mul]
  have hrow : ∀ s ∈ range (M + 1), ∑ r ∈ range (M + 1), (if r + s = k then P r s * g k else 0) =
      if s ≤ k then P (k - s) s * g k else 0 := fun s _ ↦ by
    split_ifs with hsk
    · rw [sum_eq_single (k - s) (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega))
        (fun hm ↦ absurd (mem_range.mpr (by omega)) hm)]; simp [Nat.sub_add_cancel hsk]
    · exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  rw [sum_congr rfl hrow, ← Finset.sum_filter,
    show (range (M + 1)).filter (· ≤ k) = range (k + 1) by ext s; simp [mem_range]; omega]

private lemma sum_range_shift_add_sub (M s : ℕ) (u g : ℕ → Polynomial ℂ)
    (hu0 : u 0 = 0) (hgM : g (M + s) = 0) :
    ∑ r ∈ range (M + 1), u r * g (r + s - 1) = ∑ r ∈ range (M + 1), u (r + 1) * g (r + s) := by
  rw [Finset.sum_range_succ' (fun r ↦ u r * g (r + s - 1)) M, hu0, zero_mul, add_zero,
    sum_range_succ (fun r ↦ u (r + 1) * g (r + s)) M, hgM, mul_zero, add_zero]
  exact sum_congr rfl fun r _ ↦ by rw [show r + 1 + s - 1 = r + s by omega]

private lemma sum_range_shift_sub (M : ℕ) (u g : ℕ → Polynomial ℂ)
    (hu0 : u 0 = 0) (hgM : g M = 0) :
    ∑ r ∈ range (M + 1), u r * g (r - 1) = ∑ r ∈ range (M + 1), u (r + 1) * g r :=
  by simpa using sum_range_shift_add_sub M 0 u g hu0 (by simpa using hgM)

private lemma poly_quad_diff (u v w z : ℂ) :
    (X - C u) * (X - C v) - (X - C w) * (X - C z) =
      C (w + z - u - v) * X + C (u * v - w * z) := by simp only [map_add, map_sub, map_mul]; ring

private lemma poly_C_mul_lin_sub_lin (β c₁ q₁ r₁ c₂ d₂ c₃ d₃ : ℂ) :
    C c₁ * (C q₁ * X + C r₁) - C β * (C c₂ * (X - C d₂) - C c₃ * (X - C d₃)) =
      C (c₁ * q₁ + β * (c₃ - c₂)) * X + C (c₁ * r₁ + β * (c₂ * d₂ - c₃ * d₃)) := by
  simp only [map_add, map_sub, map_mul]; ring

private lemma poly_lin_eq {a₁ b₁ a₂ b₂ : ℂ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    C a₁ * X + C b₁ = C a₂ * X + C b₂ := by rw [ha, hb]

private lemma poly_two_lin_add (c₁ d₁ c₂ d₂ : ℂ) :
    C c₁ * (X - C d₁) + C c₂ * (X - C d₂) =
      C (c₁ + c₂) * X + C (-(c₁ * d₁ + c₂ * d₂)) := by simp only [map_add, map_mul, map_neg]; ring

/-! ### Action of $\mathcal{W}(-1)$ on $\mathbb{C}[t]$ via `\eqref{action-of-w-1-ft}` -/

private noncomputable def wMinusTerm (lam α β : ℂ) (i : ℤ) (m : ℕ)
    (f : Polynomial ℂ) (s : ℕ) : Polynomial ℂ :=
  ((-1 : ℂ) ^ s * (binWMinus m s : ℂ) * lam ^ i * β ^ (m + s)) •
    ((X - C ((i : ℂ) * α + ((m + s : ℕ) : ℂ) * α * β)) *
      (derivative^[s] f).comp (X - C (i : ℂ)))

private lemma wMinusSum_eq_sum_of_le (lam α β : ℂ) (i : ℤ) (m : ℕ) (p : Polynomial ℂ)
    (N : ℕ) (hN : p.natDegree ≤ N) :
    ∑ s ∈ range (p.natDegree + 1), wMinusTerm lam α β i m p s =
      ∑ s ∈ range (N + 1), wMinusTerm lam α β i m p s := by
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun s _ hns ↦ ?_
  rw [mem_range, not_lt] at hns; simp [wMinusTerm, iterate_derivative_eq_zero hns]

end

/-- The complex linear operator on $\mathbb{C}[t]$ giving the action of
$L_{i,m} \in \mathcal{W}(-1)$ on $\Omega_{\mathcal{W}(-1)}(\lambda, \alpha, \beta)$. -/
noncomputable def wMinusGenEnd (lam α β : ℂ) (i : ℤ) (m : ℕ) :
    Module.End ℂ (Polynomial ℂ) where
  toFun f := ∑ s ∈ Finset.range (f.natDegree + 1), wMinusTerm lam α β i m f s
  map_add' f g := by
    let N := max f.natDegree g.natDegree
    rw [wMinusSum_eq_sum_of_le lam α β i m (f + g) N (Polynomial.natDegree_add_le f g),
      wMinusSum_eq_sum_of_le lam α β i m f N (le_max_left _ _),
      wMinusSum_eq_sum_of_le lam α β i m g N (le_max_right _ _), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp [wMinusTerm, Polynomial.add_comp, mul_add, smul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, wMinusSum_eq_sum_of_le lam α β i m (c • f) f.natDegree
      (Polynomial.natDegree_smul_le c f), Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp only [wMinusTerm]
    rw [Polynomial.iterate_derivative_smul, Polynomial.smul_eq_C_mul c, Polynomial.mul_comp,
      Polynomial.C_comp]; simp only [Polynomial.smul_eq_C_mul]; ring

/-- Evaluating `wMinusGenEnd` on any polynomial `f`. -/
@[simp] lemma wMinusGenEnd_apply (lam α β : ℂ) (i : ℤ) (m : ℕ) (f : Polynomial ℂ) :
    wMinusGenEnd lam α β i m f = ∑ s ∈ Finset.range (f.natDegree + 1),
      ((-1 : ℂ) ^ s * (binWMinus m s : ℂ) * lam ^ i * β ^ (m + s)) •
        ((Polynomial.X - Polynomial.C ((i : ℂ) * α + ((m + s : ℕ) : ℂ) * α * β)) *
          (Polynomial.derivative^[s] f).comp (Polynomial.X - Polynomial.C (i : ℂ))) :=
  wMinusSum_eq_sum_of_le lam α β i m f f.natDegree (le_refl _)

/-- Truncating the derivative expansion of `wMinusGenEnd` at any `N ≥ f.natDegree`. -/
lemma wMinusGenEnd_eq_sum_of_le (lam α β : ℂ) (i : ℤ) (m : ℕ) (f : Polynomial ℂ)
    (N : ℕ) (hN : f.natDegree ≤ N) :
    wMinusGenEnd lam α β i m f = ∑ s ∈ Finset.range (N + 1),
      ((-1 : ℂ) ^ s * (binWMinus m s : ℂ) * lam ^ i * β ^ (m + s)) •
        ((Polynomial.X - Polynomial.C ((i : ℂ) * α + ((m + s : ℕ) : ℂ) * α * β)) *
          (Polynomial.derivative^[s] f).comp (Polynomial.X - Polynomial.C (i : ℂ))) :=
  wMinusSum_eq_sum_of_le lam α β i m f N hN

/-- Evaluating `wMinusGenEnd` at `m = 0` recovers `virGenEnd`. -/
lemma wMinusGenEnd_zero_right (lam α β : ℂ) (i : ℤ) :
    wMinusGenEnd lam α β i 0 = virGenEnd lam α i := by
  refine LinearMap.ext fun f ↦ ?_
  rw [wMinusGenEnd_apply, virGenEnd_apply, Finset.sum_eq_single 0
    (fun s _ hs ↦ by simp [binWMinus_zero_left, hs]) (by simp)]
  simp [Polynomial.smul_eq_C_mul, mul_assoc]

/-- Evaluating `wMinusGenEnd` on monomials $t^k$. -/
lemma wMinusGenEnd_X_pow (lam α β : ℂ) (i : ℤ) (m k : ℕ) :
    wMinusGenEnd lam α β i m (Polynomial.X ^ k) =
      ∑ s ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ s * (s.factorial : ℂ) * (binWMinus m s : ℂ) * (k.choose s : ℂ) *
            lam ^ i * β ^ (m + s)) •
          ((Polynomial.X - Polynomial.C ((i : ℂ) * α + ((m + s : ℕ) : ℂ) * α * β)) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s)) := by
  rw [wMinusGenEnd_apply, Polynomial.natDegree_X_pow]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.descFactorial_eq_factorial_mul_choose,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
  simp only [Polynomial.smul_eq_C_mul, Nat.cast_mul, map_mul, map_natCast]; ring

/-- Equivalence between the monomial action formula on $t^k$ and the derivative-series formula
on all polynomials for any complex linear endomorphism of $\mathbb{C}[t]$. -/
theorem wMinusGenEnd_eq_iff_X_pow (lam α β : ℂ) (i : ℤ) (m : ℕ)
    (T : Module.End ℂ (Polynomial ℂ)) :
    (∀ f : Polynomial ℂ, T f = wMinusGenEnd lam α β i m f) ↔
      (∀ k : ℕ, T (Polynomial.X ^ k) = ∑ s ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ s * (s.factorial : ℂ) * (binWMinus m s : ℂ) * (k.choose s : ℂ) *
            lam ^ i * β ^ (m + s)) •
          ((Polynomial.X - Polynomial.C ((i : ℂ) * α + ((m + s : ℕ) : ℂ) * α * β)) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s))) := by
  refine ⟨fun h k ↦ by rw [h, wMinusGenEnd_X_pow], fun h f ↦ ?_⟩
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n c => rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
      map_smul, map_smul, h n, wMinusGenEnd_X_pow]

section
open Polynomial (X C derivative smul_eq_C_mul iterate_derivative_eq_zero)
open Finset (range sum_congr sum_add_distrib sum_sub_distrib sum_comm mul_sum smul_sum mem_range
  sum_eq_single)
open LinearMap (sub_comp comp_sub add_comp comp_add smul_comp comp_smul comp_assoc)

private lemma natDegree_wMinusGenEnd_le (lam α β : ℂ) (i : ℤ) (m : ℕ) (f : Polynomial ℂ) :
    (wMinusGenEnd lam α β i m f).natDegree ≤ f.natDegree + 1 := by
  rw [wMinusGenEnd_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ ↦
    (Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
  rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C,
    mul_one]; have hd := Polynomial.natDegree_iterate_derivative f s; omega

private lemma wMinusGenEnd_comp_apply (lam α β : ℂ) (hlam : lam ≠ 0) (a b : ℤ) (m n : ℕ)
    (f : Polynomial ℂ) :
    wMinusGenEnd lam α β a m (wMinusGenEnd lam α β b n f) =
      ∑ r ∈ range (f.natDegree + 2), ∑ s ∈ range (f.natDegree + 2),
        ((C ((-1 : ℂ) ^ (r + s) * (binWMinus m r : ℂ) * (binWMinus n s : ℂ) * lam ^ (a + b) *
              β ^ (m + n + r + s)) * (X - C ((a : ℂ) * α + ((m + r : ℕ) : ℂ) * α * β)) *
            (X - C ((a : ℂ) + (b : ℂ) * α + ((n + s : ℕ) : ℂ) * α * β))) *
            (derivative^[r + s] f).comp (X - C ((a + b : ℤ) : ℂ)) +
          (C ((-1 : ℂ) ^ (r + s) * (r : ℂ) * (binWMinus m r : ℂ) * (binWMinus n s : ℂ) *
              lam ^ (a + b) * β ^ (m + n + r + s)) *
            (X - C ((a : ℂ) * α + ((m + r : ℕ) : ℂ) * α * β))) *
            (derivative^[r + s - 1] f).comp (X - C ((a + b : ℤ) : ℂ))) := by
  let M := f.natDegree + 1
  rw [wMinusGenEnd_eq_sum_of_le _ _ _ _ _ _ M (natDegree_wMinusGenEnd_le lam α β b n f),
    wMinusGenEnd_eq_sum_of_le _ _ _ _ _ _ M (by omega)]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.iterate_derivative_sum, Polynomial.sum_comp, mul_sum, smul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [Polynomial.iterate_derivative_smul, iterate_derivative_X_sub_mul]
  simp only [iterate_derivative_comp_X_sub, smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.add_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.comp_assoc]
  have hcomp : X - C (a : ℂ) - C (b : ℂ) = X - C ((a + b : ℤ) : ℂ) := by
    simp only [Int.cast_add, map_add]; ring
  have hc (c : ℂ) : ((-1 : ℂ) ^ r * (binWMinus m r : ℂ) * lam ^ a * β ^ (m + r)) *
      ((-1 : ℂ) ^ s * (binWMinus n s : ℂ) * lam ^ b * β ^ (n + s)) * c = (-1 : ℂ) ^ (r + s) * c *
        (binWMinus m r : ℂ) * (binWMinus n s : ℂ) * lam ^ (a + b) * β ^ (m + n + r + s) := by
    rw [pow_add (-1 : ℂ) r s, zpow_add₀ hlam, show m + n + r + s = (m + r) + (n + s) by omega,
      pow_add β (m + r) (n + s)]; ring
  have hc1 := by simpa using hc 1
  have hsub_C : X - C (a : ℂ) - C ((b : ℂ) * α + ((n + s : ℕ) : ℂ) * α * β) =
      X - C ((a : ℂ) + (b : ℂ) * α + ((n + s : ℕ) : ℂ) * α * β) := by
    simp only [map_add]; ring
  rw [hcomp, hsub_C, ← Function.iterate_add_apply derivative r s f]
  cases r with
  | zero => rw [← hc1]; simp [zero_add, map_mul]; ring
  | succ r' =>
    rw [Nat.add_sub_cancel, show r' + 1 + s - 1 = r' + s by omega, ← Function.iterate_add_apply,
      ← hc1, ← hc ((r' + 1 : ℕ) : ℂ)]; simp only [map_mul]; ring

private lemma wMinusGenEnd_bracket_zero_left (lam α β : ℂ) (hlam : lam ≠ 0) (i j : ℤ) (n : ℕ) :
    wMinusGenEnd lam α β i 0 ∘ₗ wMinusGenEnd lam α β j n -
        wMinusGenEnd lam α β j n ∘ₗ wMinusGenEnd lam α β i 0 =
      ((j - i : ℤ) : ℂ) • wMinusGenEnd lam α β (i + j) n +
        (n : ℂ) • wMinusGenEnd lam α β (i + j) (n + 1) := by
  refine LinearMap.ext fun f ↦ ?_
  let M := f.natDegree + 1; let g (k : ℕ) := (derivative^[k] f).comp (X - C ((i + j : ℤ) : ℂ))
  have hgM : g M = 0 := by simp [g, iterate_derivative_eq_zero (by omega : f.natDegree < M)]
  have h0L : wMinusGenEnd lam α β i 0 (wMinusGenEnd lam α β j n f) = ∑ r ∈ range (M + 1),
      (C ((-1 : ℂ) ^ r * (binWMinus n r : ℂ) * lam ^ (i + j) * β ^ (n + r)) *
        (X - C ((i : ℂ) * α)) *
        (X - C ((i : ℂ) + (j : ℂ) * α + ((n + r : ℕ) : ℂ) * α * β))) * g r := by
    rw [wMinusGenEnd_comp_apply lam α β hlam i j 0 n f, sum_eq_single 0
      (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [binWMinus_zero_left, hr]) (by simp)]
    exact sum_congr rfl fun r _ ↦ by simp [g, zero_add]
  have h0R : wMinusGenEnd lam α β j n (wMinusGenEnd lam α β i 0 f) = ∑ r ∈ range (M + 1),
      (C ((-1 : ℂ) ^ r * (binWMinus n r : ℂ) * lam ^ (i + j) * β ^ (n + r)) *
        (X - C ((j : ℂ) * α + ((n + r : ℕ) : ℂ) * α * β)) * (X - C ((j : ℂ) + (i : ℂ) * α)) +
      C ((-1 : ℂ) ^ (r + 1) * (n : ℂ) * (binWMinus (n + 1) r : ℂ) * lam ^ (i + j) *
          β ^ (n + 1 + r)) * (X - C ((j : ℂ) * α + ((n + r + 1 : ℕ) : ℂ) * α * β))) * g r := by
    rw [wMinusGenEnd_comp_apply lam α β hlam j i n 0 f]
    simp_rw [show ∀ k, (derivative^[k] f).comp (X - C ((j + i : ℤ) : ℂ)) = g k from
      fun k ↦ by simp [g, add_comm j i]]
    conv_lhs => enter [2, r]; rw [sum_eq_single 0
      (fun s _ hs ↦ by simp [binWMinus_zero_left, hs]) (by simp)]
    simp only [add_zero, binWMinus_zero_left, ↓reduceIte, Nat.cast_one, mul_one,
      Nat.cast_zero, zero_mul, add_comm j i, sum_add_distrib]
    conv_rhs => simp only [add_mul, sum_add_distrib]
    congr 1; rw [sum_range_shift_sub M _ g (by simp) hgM]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [show β ^ (n + (r + 1)) = β ^ (n + 1 + r) by congr 1; omega,
      show n + (r + 1) = n + r + 1 by omega]; congr 3
    rw [mul_assoc ((-1 : ℂ) ^ (r + 1)), show ((r + 1 : ℕ) : ℂ) * (binWMinus n (r + 1) : ℂ) =
      (n : ℂ) * (binWMinus (n + 1) r : ℂ) by exact_mod_cast succ_mul_binWMinus_succ n r]; ring
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply]
  rw [h0L, h0R, wMinusGenEnd_eq_sum_of_le _ _ _ _ _ _ M (by omega),
    wMinusGenEnd_eq_sum_of_le _ _ _ _ _ _ M (by omega), smul_sum, smul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun r _ ↦ ?_
  have habs2 : ((n + r : ℕ) : ℂ) * (binWMinus n r : ℂ) = (n : ℂ) * (binWMinus (n + 1) r : ℂ) := by
    exact_mod_cast add_mul_binWMinus n r
  simp only [smul_eq_C_mul]
  rw [show β ^ (n + 1 + r) = β ^ (n + r) * β by rw [← pow_succ]; congr 1; omega,
    pow_succ (-1 : ℂ) r]
  let P_L : Polynomial ℂ := C (binWMinus n r : ℂ) * ((X - C ((i : ℂ) * α)) *
      (X - C ((i : ℂ) + (j : ℂ) * α + ((n + r : ℕ) : ℂ) * α * β)) -
      (X - C ((j : ℂ) * α + ((n + r : ℕ) : ℂ) * α * β)) * (X - C ((j : ℂ) + (i : ℂ) * α))) -
    C β * (C 0 * (X - C 0) - C ((n : ℂ) * (binWMinus (n + 1) r : ℂ)) *
      (X - C ((j : ℂ) * α + ((n + r + 1 : ℕ) : ℂ) * α * β)))
  let P_R : Polynomial ℂ := C (((j - i : ℤ) : ℂ) * (binWMinus n r : ℂ)) *
      (X - C (((i + j : ℤ) : ℂ) * α + ((n + r : ℕ) : ℂ) * α * β)) +
    C ((n : ℂ) * (binWMinus (n + 1) r : ℂ) * β) *
      (X - C (((i + j : ℤ) : ℂ) * α + ((n + 1 + r : ℕ) : ℂ) * α * β))
  have hpoly : P_L = P_R := by
    dsimp only [P_L, P_R]; rw [poly_quad_diff, poly_C_mul_lin_sub_lin, poly_two_lin_add]
    refine poly_lin_eq (by push_cast; ring) ?_
    rw [show ((n + r + 1 : ℕ) : ℂ) = ((n + 1 + r : ℕ) : ℂ) by push_cast; ring]
    calc
      _ = (binWMinus n r : ℂ) * ((i : ℂ) ^ 2 - (j : ℂ) ^ 2) * α - (j : ℂ) * α * β *
            (((n + r : ℕ) : ℂ) * (binWMinus n r : ℂ)) - (n : ℂ) * (binWMinus (n + 1) r : ℂ) * β *
            ((j : ℂ) * α + ((n + 1 + r : ℕ) : ℂ) * α * β) := by ring
      _ = -((j : ℂ) - i) * (binWMinus n r : ℂ) * ((i : ℂ) + j) * α - ((j : ℂ) - i) *
            ((n : ℂ) * (binWMinus (n + 1) r : ℂ)) * α * β - (n : ℂ) * (binWMinus (n + 1) r : ℂ) *
            β * (((i : ℂ) + j) * α + ((n + 1 + r : ℕ) : ℂ) * α * β) := by rw [habs2]; ring
      _ = _ := by rw [← habs2]; push_cast; ring
  calc
    _ = C ((-1 : ℂ) ^ r * lam ^ (i + j) * β ^ (n + r)) * P_L * g r := by
      dsimp only [P_L]
      simp only [Polynomial.C_0, zero_mul, sub_zero, zero_sub, map_mul, map_neg, map_one]; ring
    _ = _ := by rw [hpoly]; dsimp only [P_R, g]; simp only [map_mul]; ring

private lemma sum_wMinus_one_diag_poly (α β : ℂ) (i j : ℤ) (n k : ℕ) :
    ∑ s ∈ range (k + 1), (C (binWMinus n s : ℂ) *
        ((X - C ((i : ℂ) * α + ((k + 1 - s : ℕ) : ℂ) * α * β)) *
          (X - C ((i : ℂ) + (j : ℂ) * α + ((n + s : ℕ) : ℂ) * α * β)) -
        (X - C ((j : ℂ) * α + ((n + s : ℕ) : ℂ) * α * β)) *
          (X - C ((j : ℂ) + (i : ℂ) * α + ((k + 1 - s : ℕ) : ℂ) * α * β))) -
      C β * (C (((k + 1 - s : ℕ) : ℂ) * (binWMinus n s : ℂ)) *
          (X - C ((i : ℂ) * α + ((k + 2 - s : ℕ) : ℂ) * α * β)) -
        C ((n : ℂ) * (binWMinus (n + 1) s : ℂ)) *
          (X - C ((j : ℂ) * α + ((n + s + 1 : ℕ) : ℂ) * α * β)))) =
    C ((j - i : ℤ) : ℂ) * C (binWMinus (n + 1) k : ℂ) *
      (X - C (((i + j : ℤ) : ℂ) * α + ((n + 1 + k : ℕ) : ℂ) * α * β)) +
    C (((n : ℤ) - 1 : ℤ) : ℂ) * C (binWMinus (n + 2) k : ℂ) * C β *
      (X - C (((i + j : ℤ) : ℂ) * α + ((n + 2 + k : ℕ) : ℂ) * α * β)) := by
  let a (s : ℕ) : ℂ := ((j : ℂ) - i) * (binWMinus n s : ℂ) +
    β * ((n : ℂ) * (binWMinus (n + 1) s : ℂ) - ((k + 1 - s : ℕ) : ℂ) * (binWMinus n s : ℂ))
  let b (s : ℕ) : ℂ := ((i : ℂ) ^ 2 - (j : ℂ) ^ 2) * α * (binWMinus n s : ℂ) +
    2 * (i : ℂ) * α * β * (((k + 1 - s : ℕ) : ℂ) * (binWMinus n s : ℂ)) -
    2 * (j : ℂ) * (n : ℂ) * α * β * (binWMinus (n + 1) s : ℂ) +
    α * β ^ 2 * (((k + 1 - s : ℕ) : ℂ) * ((k + 2 - s : ℕ) : ℂ) * (binWMinus n s : ℂ)) -
    (n : ℂ) * α * β ^ 2 * (((n + 1 + s : ℕ) : ℂ) * (binWMinus (n + 1) s : ℂ))
  have hns (m s : ℕ) : ((m + s : ℕ) : ℂ) * (binWMinus m s : ℂ) =
      (m : ℂ) * (binWMinus (m + 1) s : ℂ) := by exact_mod_cast add_mul_binWMinus m s
  trans ∑ s ∈ range (k + 1), (C (a s) * X + C (b s))
  · refine sum_congr rfl fun s _ ↦ ?_
    rw [poly_quad_diff, poly_C_mul_lin_sub_lin]; refine poly_lin_eq (by dsimp [a]; ring) ?_
    rw [show ((n + s + 1 : ℕ) : ℂ) = ((n + 1 + s : ℕ) : ℂ) by push_cast; ring]; dsimp only [b]
    calc
      _ = ((i : ℂ) ^ 2 - (j : ℂ) ^ 2) * α * (binWMinus n s : ℂ) + 2 * (i : ℂ) * α * β *
            (((k + 1 - s : ℕ) : ℂ) * (binWMinus n s : ℂ)) + α * β ^ 2 * (((k + 1 - s : ℕ) : ℂ) *
            ((k + 2 - s : ℕ) : ℂ) * (binWMinus n s : ℂ)) - (n : ℂ) * α * β ^ 2 *
            (((n + 1 + s : ℕ) : ℂ) * (binWMinus (n + 1) s : ℂ)) - (j : ℂ) * (n : ℂ) * α * β *
            (binWMinus (n + 1) s : ℂ) - (j : ℂ) * α * β *
            (((n + s : ℕ) : ℂ) * (binWMinus n s : ℂ)) := by ring
      _ = _ := by rw [hns n s]; ring
  simp only [sum_add_distrib, ← Finset.sum_mul, ← map_sum]
  have hs0 (m : ℕ) : ∑ s ∈ range (k + 1), (binWMinus m s : ℂ) = (binWMinus (m + 1) k : ℂ) := by
    exact_mod_cast sum_range_binWMinus m k
  have hs1 : ∑ s ∈ range (k + 1), ((k + 1 - s : ℕ) : ℂ) * (binWMinus n s : ℂ) =
      (binWMinus (n + 2) k : ℂ) := by exact_mod_cast sum_range_weighted1_binWMinus n k
  have hs2 : ∑ s ∈ range (k + 1), ((k + 1 - s : ℕ) : ℂ) * ((k + 2 - s : ℕ) : ℂ) *
      (binWMinus n s : ℂ) = 2 * (binWMinus (n + 3) k : ℂ) := by
    exact_mod_cast sum_range_weighted2_binWMinus n k
  have hs_n1 : ∑ s ∈ range (k + 1), ((n + 1 + s : ℕ) : ℂ) * (binWMinus (n + 1) s : ℂ) =
      ((n : ℂ) + 1) * (binWMinus (n + 3) k : ℂ) := by
    simp_rw [hns (n + 1), ← mul_sum, hs0 (n + 2)]; push_cast; rfl
  have ha_sum : ∑ s ∈ range (k + 1), a s = ((j : ℂ) - i) * (binWMinus (n + 1) k : ℂ) +
      ((n : ℂ) - 1) * (binWMinus (n + 2) k : ℂ) * β := by
    simp only [a, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs0 n, hs0 (n + 1), hs1]; ring
  have hb_eq : ∑ s ∈ range (k + 1), b s = -((j : ℂ) - i) * (binWMinus (n + 1) k : ℂ) *
      (((i : ℂ) + j) * α + ((n + 1 + k : ℕ) : ℂ) * α * β) - ((n : ℂ) - 1) *
      (binWMinus (n + 2) k : ℂ) * β * (((i : ℂ) + j) * α + ((n + 2 + k : ℕ) : ℂ) * α * β) := by
    calc
      _ = ((i : ℂ) ^ 2 - (j : ℂ) ^ 2) * α * (binWMinus (n + 1) k : ℂ) + (2 * (i : ℂ) - 2 *
            (j : ℂ) * (n : ℂ)) * α * β * (binWMinus (n + 2) k : ℂ) - ((n : ℂ) - 1) *
            (((n + 2 : ℕ) : ℂ) * (binWMinus (n + 3) k : ℂ)) * α * β ^ 2 := by
          simp only [b, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs0 n, hs0 (n + 1), hs1, hs2,
            hs_n1]; push_cast; ring
      _ = -((j : ℂ) - i) * (binWMinus (n + 1) k : ℂ) * ((i : ℂ) + j) * α - ((j : ℂ) - i) *
            (((n + 1 : ℕ) : ℂ) * (binWMinus (n + 2) k : ℂ)) * α * β - ((n : ℂ) - 1) *
            (binWMinus (n + 2) k : ℂ) * β *
            (((i : ℂ) + j) * α + ((n + 2 + k : ℕ) : ℂ) * α * β) := by
          rw [← hns (n + 2) k]; push_cast; ring
      _ = _ := by rw [← hns (n + 1) k]; push_cast; ring
  rw [ha_sum, hb_eq]; push_cast; simp only [map_add, map_sub, map_mul, map_neg]; ring

private lemma wMinusGenEnd_bracket_one_left (lam α β : ℂ) (hlam : lam ≠ 0) (i j : ℤ) (n : ℕ) :
    wMinusGenEnd lam α β i 1 ∘ₗ wMinusGenEnd lam α β j n -
        wMinusGenEnd lam α β j n ∘ₗ wMinusGenEnd lam α β i 1 =
      ((j - i : ℤ) : ℂ) • wMinusGenEnd lam α β (i + j) (n + 1) -
        ((1 - (n : ℤ) : ℤ) : ℂ) • wMinusGenEnd lam α β (i + j) (n + 2) := by
  refine LinearMap.ext fun f ↦ ?_
  let M := f.natDegree + 1; let g (k : ℕ) := (derivative^[k] f).comp (X - C ((i + j : ℤ) : ℂ))
  have hg_ge : ∀ k ≥ M, g k = 0 := fun k hk ↦ by
    dsimp [g]; rw [iterate_derivative_eq_zero (by omega), Polynomial.zero_comp]
  let L (r s : ℕ) : Polynomial ℂ :=
    C ((-1 : ℂ) ^ (r + s) * (binWMinus n s : ℂ) * lam ^ (i + j) * β ^ (n + r + s + 1)) *
      (X - C ((i : ℂ) * α + ((1 + r : ℕ) : ℂ) * α * β)) *
      (X - C ((i : ℂ) + (j : ℂ) * α + ((n + s : ℕ) : ℂ) * α * β)) +
    C ((-1 : ℂ) ^ (r + s + 1) * ((r + 1 : ℕ) : ℂ) * (binWMinus n s : ℂ) * lam ^ (i + j) *
        β ^ (n + r + s + 2)) * (X - C ((i : ℂ) * α + ((r + 2 : ℕ) : ℂ) * α * β))
  let R (r s : ℕ) : Polynomial ℂ :=
    C ((-1 : ℂ) ^ (r + s) * (binWMinus n s : ℂ) * lam ^ (i + j) * β ^ (n + r + s + 1)) *
      (X - C ((j : ℂ) * α + ((n + s : ℕ) : ℂ) * α * β)) *
      (X - C ((j : ℂ) + (i : ℂ) * α + ((1 + r : ℕ) : ℂ) * α * β)) +
    C ((-1 : ℂ) ^ (r + s + 1) * (n : ℂ) * (binWMinus (n + 1) s : ℂ) * lam ^ (i + j) *
        β ^ (n + r + s + 2)) * (X - C ((j : ℂ) * α + ((n + s + 1 : ℕ) : ℂ) * α * β))
  have hleft : wMinusGenEnd lam α β i 1 (wMinusGenEnd lam α β j n f) =
      ∑ r ∈ range (M + 1), ∑ s ∈ range (M + 1), L r s * g (r + s) := by
    rw [wMinusGenEnd_comp_apply lam α β hlam i j 1 n f]
    simp_rw [binWMinus_one_left, Nat.cast_one, mul_one, sum_add_distrib]
    conv_rhs => simp only [L, add_mul, sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ by
        rw [show 1 + n + r + s = n + r + s + 1 by omega]
    · rw [sum_comm]; conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [sum_range_shift_add_sub M s _ g (by simp) (hg_ge (M + s) (by omega))]
      exact sum_congr rfl fun r _ ↦ by rw [show r + 1 + s = r + s + 1 by omega,
        show 1 + (r + 1) = r + 2 by omega, show 1 + n + (r + 1) + s = n + r + s + 2 by omega]
  have hright : wMinusGenEnd lam α β j n (wMinusGenEnd lam α β i 1 f) =
      ∑ r ∈ range (M + 1), ∑ s ∈ range (M + 1), R r s * g (r + s) := by
    rw [wMinusGenEnd_comp_apply lam α β hlam j i n 1 f]
    simp_rw [show ∀ k, (derivative^[k] f).comp (X - C ((j + i : ℤ) : ℂ)) = g k from
      fun k ↦ by simp [g, add_comm j i], binWMinus_one_left, Nat.cast_one, mul_one,
      sum_add_distrib]
    conv_rhs => simp only [R, add_mul, sum_add_distrib]
    rw [sum_comm (s := range (M + 1))]; conv_lhs => enter [2]; rw [sum_comm]
    congr 1
    · exact sum_congr rfl fun r _ ↦ sum_congr rfl fun s _ ↦ by
        simp_rw [add_comm s r, add_comm j i]; rw [show n + 1 + s + r = n + r + s + 1 by omega]
    · refine sum_congr rfl fun r _ ↦ ?_
      rw [sum_range_shift_add_sub M r _ g (by simp) (hg_ge (M + r) (by omega))]
      refine sum_congr rfl fun s _ ↦ ?_
      simp_rw [add_comm s r, show s + 1 + r = r + s + 1 by omega, add_comm j i]
      rw [show n + 1 + (s + 1) + r = n + r + s + 2 by omega,
        show n + (s + 1) = n + s + 1 by omega]; congr 3
      rw [mul_assoc ((-1 : ℂ) ^ (r + s + 1)), show ((s + 1 : ℕ) : ℂ) * (binWMinus n (s + 1) : ℂ) =
        (n : ℂ) * (binWMinus (n + 1) s : ℂ) by exact_mod_cast succ_mul_binWMinus_succ n s]; ring
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [hleft, hright, ← sum_sub_distrib]; simp_rw [← sum_sub_distrib, ← sub_mul]
  rw [sum_square_eq_sum_diag M (fun r s ↦ L r s - R r s) g hg_ge, wMinusGenEnd_apply,
    wMinusGenEnd_apply, smul_sum, smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have hdiag : ∑ s ∈ range (k + 1), (L (k - s) s - R (k - s) s) =
      C ((-1 : ℂ) ^ k * lam ^ (i + j) * β ^ (n + k + 1)) *
        (C ((j - i : ℤ) : ℂ) * C (binWMinus (n + 1) k : ℂ) *
          (X - C (((i + j : ℤ) : ℂ) * α + ((n + 1 + k : ℕ) : ℂ) * α * β)) +
        C (((n : ℤ) - 1 : ℤ) : ℂ) * C (binWMinus (n + 2) k : ℂ) * C β *
          (X - C (((i + j : ℤ) : ℂ) * α + ((n + 2 + k : ℕ) : ℂ) * α * β))) := by
    rw [← sum_wMinus_one_diag_poly α β i j n k, mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_; rw [mem_range] at hs; dsimp only [L, R]
    rw [Nat.sub_add_cancel (by omega : s ≤ k), show n + (k - s) + s + 1 = n + k + 1 by omega,
      show 1 + (k - s) = k + 1 - s by omega, show k - s + 1 = k + 1 - s by omega,
      show k - s + 2 = k + 2 - s by omega, show n + (k - s) + s + 2 = n + k + 1 + 1 by omega,
      pow_succ β (n + k + 1), pow_succ (-1 : ℂ) k]; simp only [map_mul, map_neg, map_one]; ring
  rw [hdiag]; simp only [smul_eq_C_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, map_mul,
    map_sub, show β ^ (n + 1 + k) = β ^ (n + k + 1) by congr 1; omega,
    show β ^ (n + 2 + k) = β ^ (n + k + 1) * β by rw [← pow_succ]; congr 1; omega]
  dsimp only [g]; ring

private lemma wMinusGenEnd_bracket (lam α β : ℂ) (hlam : lam ≠ 0) (i j : ℤ) (m n : ℕ) :
    wMinusGenEnd lam α β i m ∘ₗ wMinusGenEnd lam α β j n -
        wMinusGenEnd lam α β j n ∘ₗ wMinusGenEnd lam α β i m =
      ((j - i : ℤ) : ℂ) • wMinusGenEnd lam α β (i + j) (m + n) -
        ((m - n : ℤ) : ℂ) • wMinusGenEnd lam α β (i + j) (m + n + 1) := by
  induction m generalizing i j n with
  | zero => simpa using wMinusGenEnd_bracket_zero_left lam α β hlam i j n
  | succ m ih => cases m with
    | zero => rw [add_comm 1 n]; simpa using wMinusGenEnd_bracket_one_left lam α β hlam i j n
    | succ m =>
      let T := wMinusGenEnd lam α β
      have hT0 (a : ℤ) (p : ℕ) : T 0 0 ∘ₗ T a p - T a p ∘ₗ T 0 0 =
          (a : ℂ) • T a p + (p : ℂ) • T a (p + 1) := by
        simpa [T, zero_add] using wMinusGenEnd_bracket_zero_left lam α β hlam 0 a p
      have hrec : ((m + 1 : ℕ) : ℂ) • T i (m + 2) =
          (T 0 0 ∘ₗ T i (m + 1) - T i (m + 1) ∘ₗ T 0 0) - (i : ℂ) • T i (m + 1) := by
        rw [hT0 i (m + 1)]; abel
      have hjac (A B D : End ℂ (Polynomial ℂ)) : (A ∘ₗ B - B ∘ₗ A) ∘ₗ D - D ∘ₗ (A ∘ₗ B - B ∘ₗ A) =
          (A ∘ₗ (B ∘ₗ D - D ∘ₗ B) - (B ∘ₗ D - D ∘ₗ B) ∘ₗ A) - (B ∘ₗ (A ∘ₗ D - D ∘ₗ A) -
            (A ∘ₗ D - D ∘ₗ A) ∘ₗ B) := by simp only [sub_comp, comp_sub, comp_assoc]; abel
      have hcomm_sub (c₁ c₂ : ℂ) (A B D : End ℂ (Polynomial ℂ)) : D ∘ₗ (c₁ • A - c₂ • B) -
          (c₁ • A - c₂ • B) ∘ₗ D = c₁ • (D ∘ₗ A - A ∘ₗ D) - c₂ • (D ∘ₗ B - B ∘ₗ D) := by
        simp only [sub_comp, comp_sub, smul_comp, comp_smul, smul_sub]; abel
      have hcomm_add (c₁ c₂ : ℂ) (A B D : End ℂ (Polynomial ℂ)) : D ∘ₗ (c₁ • A + c₂ • B) -
          (c₁ • A + c₂ • B) ∘ₗ D = c₁ • (D ∘ₗ A - A ∘ₗ D) + c₂ • (D ∘ₗ B - B ∘ₗ D) := by
        simp only [add_comp, comp_add, smul_comp, comp_smul, smul_sub]; abel
      let D0 := T 0 0 ∘ₗ T i (m + 1) - T i (m + 1) ∘ₗ T 0 0
      let C1 := T i (m + 1) ∘ₗ T j n - T j n ∘ₗ T i (m + 1)
      let C0 := T 0 0 ∘ₗ T j n - T j n ∘ₗ T 0 0
      have hmul : ((m + 1 : ℕ) : ℂ) • (T i (m + 2) ∘ₗ T j n - T j n ∘ₗ T i (m + 2)) =
          ((m + 1 : ℕ) : ℂ) • (((j - i : ℤ) : ℂ) • T (i + j) (m + 2 + n) -
            (((m + 2 : ℕ) - (n : ℤ) : ℤ) : ℂ) • T (i + j) (m + 2 + n + 1)) := by
        calc
          _ = (D0 ∘ₗ T j n - T j n ∘ₗ D0) - (i : ℂ) • C1 := by
              rw [smul_sub, ← smul_comp, ← comp_smul, hrec]
              simp only [D0, C1, sub_comp, comp_sub, smul_comp, comp_smul, smul_sub]; abel
          _ = (T 0 0 ∘ₗ C1 - C1 ∘ₗ T 0 0) - (T i (m + 1) ∘ₗ C0 - C0 ∘ₗ T i (m + 1)) -
              (i : ℂ) • C1 := by dsimp only [D0, C1, C0]; rw [hjac]
          _ = _ := by
              dsimp only [C1, C0]
              rw [hT0 j n, ih i j n, hcomm_sub, hcomm_add, hT0 (i + j) (m + 1 + n),
                hT0 (i + j) (m + 1 + n + 1), ih i j n, ih i j (n + 1),
                show m + 1 + n + 1 = m + 2 + n by omega,
                show m + 1 + (n + 1) = m + 2 + n by omega]; push_cast; module
      exact smul_right_injective _ (by exact_mod_cast Nat.succ_ne_zero m) hmul

end

/-! ### Generic `WMinus`-module constructor from basis operators -/

/-- Equip a `ℂ`-vector space `M` with a map `WMinus →ₗ[ℂ] Module.End ℂ M` from basis
operators `T : ℤ → ℕ → Module.End ℂ M`. -/
noncomputable def wMinusModuleMap (M : Type*) [AddCommGroup M] [Module ℂ M]
    (T : ℤ → ℕ → Module.End ℂ M) : WMinus →ₗ[ℂ] Module.End ℂ M :=
  (WAlg.basis .minus).constr ℂ fun p ↦ T p.1 p.2

/-- Evaluating `wMinusModuleMap` on `WAlg.gen .minus i m`. -/
@[simp] lemma wMinusModuleMap_gen (M : Type*) [AddCommGroup M] [Module ℂ M]
    (T : ℤ → ℕ → Module.End ℂ M) (i : ℤ) (m : ℕ) :
    wMinusModuleMap M T (WAlg.gen .minus i m) = T i m := by
  rw [wMinusModuleMap, ← WAlg.basis_apply, Basis.constr_basis]

/-- Commutator identity for `wMinusModuleMap` on arbitrary `WMinus` elements. -/
lemma wMinusModuleMap_lie (M : Type*) [AddCommGroup M] [Module ℂ M]
    (T : ℤ → ℕ → Module.End ℂ M)
    (hT : ∀ (i j : ℤ) (m n : ℕ), T i m ∘ₗ T j n - T j n ∘ₗ T i m =
      ((j - i : ℤ) : ℂ) • T (i + j) (m + n) - ((m - n : ℤ) : ℂ) • T (i + j) (m + n + 1))
    (x y : WMinus) (v : M) :
    wMinusModuleMap M T ⁅x, y⁆ v =
      wMinusModuleMap M T x (wMinusModuleMap M T y v) -
        wMinusModuleMap M T y (wMinusModuleMap M T x v) := by
  rw [← (WAlg.basis .minus).linearCombination_repr x,
    ← (WAlg.basis .minus).linearCombination_repr y]
  induction ((WAlg.basis .minus).repr x) using Finsupp.induction_linear with
  | zero => simp [zero_lie]
  | add a b ha hb => simp only [map_add, add_lie, LinearMap.add_apply]; rw [ha, hb]; abel
  | single p c₁ =>
    induction ((WAlg.basis .minus).repr y) using Finsupp.induction_linear with
    | zero => simp [lie_zero]
    | add a b ha hb => simp only [map_add, lie_add, LinearMap.add_apply]; rw [ha, hb]; abel
    | single q c₂ =>
      rcases p with ⟨i, m⟩; rcases q with ⟨j, n⟩
      simp only [Finsupp.linearCombination_single, WAlg.basis_apply, smul_lie, lie_smul,
        WAlg.bracket_wMinus_gen, LinearMap.map_sub, LinearMap.map_smul, wMinusModuleMap_gen,
        LinearMap.sub_apply, LinearMap.smul_apply]
      have hsub := congrArg (fun f : Module.End ℂ M ↦ (c₁ * c₂) • f v) (hT i j m n)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hsub
      simp_rw [smul_smul]; rw [mul_comm c₂ c₁, ← smul_sub, ← hsub, smul_sub]

/-! ### The rank-one $\mathcal{W}(-1)$-module `OmegaWMinus` -/

/-- The rank-one free $\mathcal{U}(\mathfrak{h})$-module
$\Omega_{\mathcal{W}(-1)}(\lambda, \alpha, \beta) = \mathbb{C}[t]$ over $\mathcal{W}(-1)$. -/
@[ext] structure OmegaWMinus (lam α β : ℂ) (hlam : lam ≠ 0) : Type where
  /-- Underlying polynomial in `ℂ[t]`. -/
  toPoly : Polynomial ℂ

namespace OmegaWMinus
section Linear
variable {lam α β : ℂ} {hlam : lam ≠ 0}

/-- Equivalence between `Polynomial ℂ` and `OmegaWMinus lam α β hlam`. -/
@[expose] def ofPoly : Polynomial ℂ ≃ OmegaWMinus lam α β hlam :=
  ⟨mk, toPoly, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- `toPoly` of `ofPoly`. -/
@[simp] lemma toPoly_ofPoly (f : Polynomial ℂ) :
    (ofPoly (lam := lam) (α := α) (β := β) (hlam := hlam) f).toPoly = f := rfl
/-- `ofPoly` of `toPoly`. -/
@[simp] lemma ofPoly_toPoly (v : OmegaWMinus lam α β hlam) : ofPoly v.toPoly = v := rfl
/-- Additive group structure on `OmegaWMinus`. -/
noncomputable instance instAddCommGroup : AddCommGroup (OmegaWMinus lam α β hlam) :=
  ofPoly.symm.addCommGroup
/-- Complex vector space structure on `OmegaWMinus`. -/
noncomputable instance instModule : Module ℂ (OmegaWMinus lam α β hlam) :=
  AddEquiv.module ℂ { ofPoly.symm with map_add' _ _ := rfl }
/-- Underlying polynomial of `0`. -/
@[simp] lemma toPoly_zero : (0 : OmegaWMinus lam α β hlam).toPoly = 0 := rfl
/-- `toPoly` preserves addition. -/
@[simp] lemma toPoly_add (u v : OmegaWMinus lam α β hlam) :
    (u + v).toPoly = u.toPoly + v.toPoly := rfl
/-- `toPoly` preserves negation. -/
@[simp] lemma toPoly_neg (u : OmegaWMinus lam α β hlam) : (-u).toPoly = -u.toPoly := rfl
/-- `toPoly` preserves subtraction. -/
@[simp] lemma toPoly_sub (u v : OmegaWMinus lam α β hlam) :
    (u - v).toPoly = u.toPoly - v.toPoly := rfl
/-- `toPoly` preserves `ℕ`-scalar multiplication. -/
@[simp] lemma toPoly_nsmul (n : ℕ) (u : OmegaWMinus lam α β hlam) :
    (n • u).toPoly = n • u.toPoly := rfl
/-- `toPoly` preserves `ℤ`-scalar multiplication. -/
@[simp] lemma toPoly_zsmul (n : ℤ) (u : OmegaWMinus lam α β hlam) :
    (n • u).toPoly = n • u.toPoly := rfl
/-- `toPoly` preserves `ℂ`-scalar multiplication. -/
@[simp] lemma toPoly_smul (c : ℂ) (u : OmegaWMinus lam α β hlam) :
    (c • u).toPoly = c • u.toPoly := rfl
/-- Linear equivalence `OmegaWMinus lam α β hlam ≃ₗ[ℂ] Polynomial ℂ`. -/
@[expose] noncomputable def toPolyLinearEquiv : OmegaWMinus lam α β hlam ≃ₗ[ℂ] Polynomial ℂ where
  toFun := toPoly; invFun := ofPoly; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Evaluating `toPolyLinearEquiv`. -/
@[simp] lemma toPolyLinearEquiv_apply (v : OmegaWMinus lam α β hlam) :
    toPolyLinearEquiv v = v.toPoly := rfl
/-- Evaluating `toPolyLinearEquiv.symm`. -/
@[simp] lemma toPolyLinearEquiv_symm_apply (f : Polynomial ℂ) :
    (toPolyLinearEquiv (lam := lam) (α := α) (β := β) (hlam := hlam)).symm f = ofPoly f := rfl
/-- `toPoly` preserves finite sums. -/
@[simp] lemma toPoly_sum {ι : Type*} (s : Finset ι) (f : ι → OmegaWMinus lam α β hlam) :
    (∑ x ∈ s, f x).toPoly = ∑ x ∈ s, (f x).toPoly :=
  map_sum (toPolyLinearEquiv (lam := lam) (α := α) (β := β) (hlam := hlam)) f s
/-- `OmegaWMinus` is nontrivial (`1 ≠ 0`). -/
instance instNontrivial : Nontrivial (OmegaWMinus lam α β hlam) :=
  ⟨⟨⟨1⟩, 0, fun h ↦ one_ne_zero (congrArg toPoly h)⟩⟩
/-- Bracket action of `WMinus` on `OmegaWMinus lam α β hlam`. -/
noncomputable instance instBracket : Bracket WMinus (OmegaWMinus lam α β hlam) where
  bracket x v := ⟨wMinusModuleMap (Polynomial ℂ) (wMinusGenEnd lam α β) x v.toPoly⟩
/-- `toPoly` of the `WMinus`-action on `OmegaWMinus`. -/
@[simp] lemma toPoly_bracket (x : WMinus) (v : OmegaWMinus lam α β hlam) :
    (⁅x, v⁆).toPoly = wMinusModuleMap (Polynomial ℂ) (wMinusGenEnd lam α β) x v.toPoly := rfl

/-- Explicit derivative-series action of `WAlg.gen .minus i m` on `OmegaWMinus`. -/
lemma toPoly_bracket_gen (i : ℤ) (m : ℕ) (v : OmegaWMinus lam α β hlam) :
    (⁅WAlg.gen .minus i m, v⁆).toPoly = ∑ s ∈ Finset.range (v.toPoly.natDegree + 1),
      ((-1 : ℂ) ^ s * (binWMinus m s : ℂ) * lam ^ i * β ^ (m + s)) •
        ((Polynomial.X - Polynomial.C ((i : ℂ) * α + ((m + s : ℕ) : ℂ) * α * β)) *
          (Polynomial.derivative^[s] v.toPoly).comp (Polynomial.X - Polynomial.C (i : ℂ))) := by
  simp [toPoly_bracket]

/-- Explicit action of `WAlg.gen .minus i m` on monomials $t^k$. -/
lemma toPoly_bracket_gen_X_pow (i : ℤ) (m k : ℕ) :
    (⁅WAlg.gen .minus i m, (⟨Polynomial.X ^ k⟩ : OmegaWMinus lam α β hlam)⁆).toPoly =
      ∑ s ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ s * (s.factorial : ℂ) * (binWMinus m s : ℂ) * (k.choose s : ℂ) *
            lam ^ i * β ^ (m + s)) •
          ((Polynomial.X - Polynomial.C ((i : ℂ) * α + ((m + s : ℕ) : ℂ) * α * β)) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s)) := by
  rw [toPoly_bracket, wMinusModuleMap_gen, wMinusGenEnd_X_pow]

/-- Action of `WAlg.gen .minus i 0` on `OmegaWMinus` agrees with `virGenEnd`. -/
lemma toPoly_bracket_gen_zero (i : ℤ) (v : OmegaWMinus lam α β hlam) :
    (⁅WAlg.gen .minus i 0, v⁆).toPoly = virGenEnd lam α i v.toPoly := by
  simp [toPoly_bracket, wMinusGenEnd_zero_right]

/-- Action of `WAlg.gen .minus 0 0` on `OmegaWMinus` is multiplication by `X`. -/
lemma toPoly_bracket_gen_zero_zero (v : OmegaWMinus lam α β hlam) :
    (⁅WAlg.gen .minus 0 0, v⁆).toPoly = Polynomial.X * v.toPoly := by
  rw [toPoly_bracket_gen_zero, virGenEnd_apply]; simp

/-- `OmegaWMinus lam α β hlam` is a `LieRingModule` over `WMinus`. -/
noncomputable instance instLieRingModule :
    LieRingModule WMinus (OmegaWMinus lam α β hlam) where
  add_lie x y v := by ext; simp [toPoly_bracket]
  lie_add x u v := by ext; simp [toPoly_bracket]
  leibniz_lie x y v := by
    ext; simp only [toPoly_bracket, toPoly_add]
    rw [wMinusModuleMap_lie _ _ (wMinusGenEnd_bracket lam α β hlam) x y v.toPoly, sub_add_cancel]

/-- `OmegaWMinus lam α β hlam` is a complex `LieModule` over `WMinus`. -/
noncomputable instance instLieModule : LieModule ℂ WMinus (OmegaWMinus lam α β hlam) where
  smul_lie c x v := by ext; simp [toPoly_bracket]
  lie_smul c x v := by ext; simp [toPoly_bracket]

/-- `OmegaWMinus lam α β hlam` is a free $\mathcal{U}(\mathfrak{h})$-module of rank one. -/
theorem isFreeRankOne :
    IsFreeRankOne WMinus WAlg.cartanWMinus (OmegaWMinus lam α β hlam) :=
  isFreeRankOne_of_polynomial_model WAlg.cartanWMinus (WAlg.gen .minus 0 0)
    WAlg.gen_zero_mem_cartanWMinus (WAlg.gen_ne_zero (ε := .minus) 0 0)
    WAlg.cartanWMinus_toSubmodule (OmegaWMinus lam α β hlam) toPolyLinearEquiv fun f ↦ by simp

end Linear

private lemma zero_bracket_dvd_X {lam β : ℂ} {hlam : lam ≠ 0}
    (x : WMinus) (v : OmegaWMinus lam 0 β hlam) :
    Polynomial.X ∣ (⁅x, v⁆).toPoly := by
  simp only [toPoly_bracket]
  have hx : x = Finsupp.linearCombination ℂ (WAlg.basis .minus) ((WAlg.basis .minus).repr x) :=
    ((WAlg.basis .minus).linearCombination_repr x).symm
  rw [hx]
  induction ((WAlg.basis .minus).repr x) using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply]; exact dvd_add ha hb
  | single p c =>
    rcases p with ⟨i, r⟩
    simp only [Finsupp.linearCombination_single, WAlg.basis_apply, map_smul,
      LinearMap.smul_apply, wMinusModuleMap_gen, Polynomial.smul_eq_C_mul]
    refine dvd_mul_of_dvd_right ?_ _
    have hv_sum : v.toPoly = ∑ k ∈ Finset.range (v.toPoly.natDegree + 1),
        Polynomial.monomial k (v.toPoly.coeff k) :=
      Polynomial.as_sum_range' v.toPoly (v.toPoly.natDegree + 1) (Nat.lt_succ_self _)
    rw [hv_sum, map_sum]
    refine Finset.dvd_sum fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul,
      Polynomial.smul_eq_C_mul]
    refine dvd_mul_of_dvd_right ?_ _
    rw [wMinusGenEnd_X_pow]
    refine Finset.dvd_sum fun s _ ↦ ?_
    simp only [Polynomial.smul_eq_C_mul, mul_zero, zero_mul, add_zero, map_zero, sub_zero]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- At `α = 0`, the canonical proper nonzero `WMinus`-submodule
`t Ω_{W(-1)}(λ, 0, β) = {v | X ∣ v.toPoly}`. -/
noncomputable def tSubmodule (lam β : ℂ) (hlam : lam ≠ 0) :
    LieSubmodule ℂ WMinus (OmegaWMinus lam 0 β hlam) where
  carrier := {v : OmegaWMinus lam 0 β hlam | Polynomial.X ∣ v.toPoly}
  add_mem' := fun hx hy ↦ by
    simp only [Set.mem_ofPred_eq, toPoly_add]; exact dvd_add hx hy
  zero_mem' := by simp only [Set.mem_ofPred_eq, toPoly_zero]; exact dvd_zero _
  smul_mem' := fun c _ hx ↦ by
    simp only [Set.mem_ofPred_eq, toPoly_smul, Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hx _
  lie_mem := fun {x v} _ ↦ zero_bracket_dvd_X x v

/-- Membership in `OmegaWMinus.tSubmodule lam β hlam` means `Polynomial.X ∣ v.toPoly`. -/
@[simp]
lemma mem_tSubmodule_iff {lam β : ℂ} {hlam : lam ≠ 0} {v : OmegaWMinus lam 0 β hlam} :
    v ∈ tSubmodule lam β hlam ↔ Polynomial.X ∣ v.toPoly :=
  Iff.rfl

/-- Every element of `WMinus` maps `OmegaWMinus lam 0 β hlam` into `tSubmodule lam β hlam`. -/
lemma bracket_mem_tSubmodule {lam β : ℂ} {hlam : lam ≠ 0}
    (x : WMinus) (v : OmegaWMinus lam 0 β hlam) :
    ⁅x, v⁆ ∈ tSubmodule lam β hlam :=
  mem_tSubmodule_iff.mpr (zero_bracket_dvd_X x v)

/-- `OmegaWMinus.tSubmodule lam β hlam` is nonzero (`⟨X⟩` lies in it). -/
lemma tSubmodule_ne_bot (lam β : ℂ) (hlam : lam ≠ 0) : tSubmodule lam β hlam ≠ ⊥ := by
  intro hbot
  have hx : (⟨Polynomial.X⟩ : OmegaWMinus lam 0 β hlam) ∈ tSubmodule lam β hlam :=
    mem_tSubmodule_iff.mpr (dvd_refl (Polynomial.X : Polynomial ℂ))
  rw [hbot, LieSubmodule.mem_bot] at hx
  exact Polynomial.X_ne_zero (congrArg toPoly hx)

/-- `OmegaWMinus.tSubmodule lam β hlam` is proper (`⟨1⟩` does not lie in it). -/
lemma tSubmodule_ne_top (lam β : ℂ) (hlam : lam ≠ 0) : tSubmodule lam β hlam ≠ ⊤ := by
  intro htop
  have h1 : (⟨1⟩ : OmegaWMinus lam 0 β hlam) ∈ tSubmodule lam β hlam := by rw [htop]; trivial
  rw [mem_tSubmodule_iff] at h1
  have hdeg := Polynomial.natDegree_le_of_dvd h1 one_ne_zero
  simp at hdeg

end OmegaWMinus

/-- The space $\Omega_{\mathcal{W}(-1)}(\lambda, \alpha, \beta)$ is a complex Lie module over
$\mathcal{W}(-1)$. -/
theorem prop_WMinus_module (lam α β : ℂ) (hlam : lam ≠ 0) :
    LieModule ℂ WMinus (OmegaWMinus lam α β hlam) := inferInstance

/-! ### Action of $L_{i,m}$ on monomials $t^k$ -/

/-- For any $\mathcal{W}(-1)$-module `M` identified linearly with $\mathbb{C}[t]$ via `φ` such
that $L_{0,0}$ acts as multiplication by $t$, the action of $L_{i,m}$ on $t^k$ is given by
$$L_{i,m}\cdot t^k = \sum_{s=0}^{k}(-1)^s s! \binom{m+s-1}{s}\binom{k}{s}(t-i)^{k-s}
L_{i,m+s}\cdot 1.$$ -/
theorem lemma_wMinus_action_on_tk
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    [LieModule ℂ WMinus M] (φ : M ≃ₗ[ℂ] Polynomial ℂ)
    (hX : ∀ f : Polynomial ℂ, φ ⁅WAlg.gen .minus 0 0, φ.symm f⁆ = Polynomial.X * f)
    (i : ℤ) (m k : ℕ) :
    φ ⁅WAlg.gen .minus i m, φ.symm (Polynomial.X ^ k)⁆ =
      ∑ s ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ s * (s.factorial : ℂ) * (binWMinus m s : ℂ) * (k.choose s : ℂ)) •
          ((Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s) *
            φ ⁅WAlg.gen .minus i (m + s), φ.symm 1⁆) := by
  induction k generalizing m with | zero => simp | succ k ih =>
  have h0k : ⁅WAlg.gen .minus 0 0, φ.symm (Polynomial.X ^ k)⁆ = φ.symm (Polynomial.X ^ (k + 1)) :=
    φ.injective (by rw [φ.apply_symm_apply, hX, pow_succ'])
  have hrel : φ ⁅WAlg.gen .minus i m, φ.symm (Polynomial.X ^ (k + 1))⁆ =
      (Polynomial.X - Polynomial.C (i : ℂ)) * φ ⁅WAlg.gen .minus i m, φ.symm (Polynomial.X ^ k)⁆ -
      (m : ℂ) • φ ⁅WAlg.gen .minus i (m + 1), φ.symm (Polynomial.X ^ k)⁆ := by
    have hmap := congrArg φ (leibniz_lie (WAlg.gen .minus i m) (WAlg.gen .minus 0 0)
      (φ.symm (Polynomial.X ^ k)))
    have hL0 := hX (φ ⁅WAlg.gen .minus i m, φ.symm (Polynomial.X ^ k)⁆)
    rw [φ.symm_apply_apply] at hL0
    rw [h0k, show ⁅WAlg.gen .minus i m, WAlg.gen .minus 0 0⁆ =
      ((-i : ℤ) : ℂ) • WAlg.gen .minus i m -
      (m : ℂ) • WAlg.gen .minus i (m + 1) by simp [WAlg.bracket_wMinus_gen], sub_lie, smul_lie,
      smul_lie, map_add, map_sub, map_smul, map_smul, hL0] at hmap
    rw [hmap]; simp only [Int.cast_neg, Polynomial.smul_eq_C_mul, map_neg, map_intCast]; ring
  let T (s : ℕ) := (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k + 1 - s) *
    φ ⁅WAlg.gen .minus i (m + s), φ.symm 1⁆
  let c (d s : ℕ) : ℂ :=
    (-1 : ℂ) ^ s * (s.factorial : ℂ) * (binWMinus m s : ℂ) * (d.choose s : ℂ)
  let b (s : ℕ) : ℂ := (-1 : ℂ) ^ (s + 1) * ((s + 1).factorial : ℂ) *
    (binWMinus m (s + 1) : ℂ) * (k.choose s : ℂ)
  rw [hrel, ih m, ih (m + 1), Finset.mul_sum, Finset.smul_sum]
  trans (∑ s ∈ Finset.range (k + 1), c k s • T s) + ∑ s ∈ Finset.range (k + 1), b s • T (s + 1)
  · rw [← sub_neg_eq_add]; congr 1
    · refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.mem_range] at hs; dsimp [c, T]
      rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
        show k + 1 - s = (k - s) + 1 by omega, pow_succ']; ring
    · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_; dsimp [b, T]
      rw [smul_smul, ← neg_smul, Nat.add_sub_add_right, show m + 1 + s = m + (s + 1) by omega]
      have hbin : (m : ℂ) * (binWMinus (m + 1) s : ℂ) = ((s + 1 : ℕ) : ℂ) *
          (binWMinus m (s + 1) : ℂ) := by exact_mod_cast (succ_mul_binWMinus_succ m s).symm
      congr 1; rw [Nat.factorial_succ, pow_succ]
      rw [show (m : ℂ) * ((-1 : ℂ) ^ s * (s.factorial : ℂ) * (binWMinus (m + 1) s : ℂ) *
          (k.choose s : ℂ)) = (-1 : ℂ) ^ s * (s.factorial : ℂ) *
          ((m : ℂ) * (binWMinus (m + 1) s : ℂ)) * (k.choose s : ℂ) by ring, hbin]
      push_cast; ring
  have hmid : (∑ s ∈ Finset.range k, c k (s + 1) • T (s + 1)) + ∑ s ∈ Finset.range k,
      b s • T (s + 1) = ∑ s ∈ Finset.range k, c (k + 1) (s + 1) • T (s + 1) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by
      dsimp [c, b]; rw [← add_smul, Nat.choose_succ_succ']; push_cast; ring_nf
  rw [Finset.sum_range_succ' (fun s ↦ c k s • T s) k,
    Finset.sum_range_succ (fun s ↦ b s • T (s + 1)) k,
    Finset.sum_range_succ (fun s ↦ c (k + 1) s • T s) (k + 1),
    Finset.sum_range_succ' (fun s ↦ c (k + 1) s • T s) k,
    show c k 0 • T 0 = c (k + 1) 0 • T 0 by simp [c],
    show b k • T (k + 1) = c (k + 1) (k + 1) • T (k + 1) by simp [b, c], ← hmid]; abel

/-- Expansion of the $\mathcal{W}(-1)$-action of $L_{i,m}$ on monomials $t^k$ under the Virasoro
action hypothesis $L_{i,0} \cdot t^k = \lambda^i (t - i\alpha)(t - i)^k$. -/
theorem lemma_wMinus_action_on_tk_of_vir
    (M : Type*) [AddCommGroup M] [Module ℂ M] [LieRingModule WMinus M]
    [LieModule ℂ WMinus M] (φ : M ≃ₗ[ℂ] Polynomial ℂ) (lam α : ℂ)
    (hvir : ∀ (i : ℤ) (k : ℕ), φ ⁅WAlg.gen .minus i 0, φ.symm (Polynomial.X ^ k)⁆ =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
    (i : ℤ) (m k : ℕ) :
    φ ⁅WAlg.gen .minus i m, φ.symm (Polynomial.X ^ k)⁆ =
      ∑ s ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ s * (s.factorial : ℂ) * (binWMinus m s : ℂ) * (k.choose s : ℂ)) •
          ((Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s) *
            φ ⁅WAlg.gen .minus i (m + s), φ.symm 1⁆) := by
  refine lemma_wMinus_action_on_tk M φ (fun f ↦ ?_) i m k
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, lie_add, map_add, hp, hq, mul_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, lie_smul,
      map_smul, hvir 0 n]; simp [Polynomial.smul_eq_C_mul, mul_left_comm]

end Papers.arxiv_2403_04213
