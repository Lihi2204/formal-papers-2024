module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunguang Xia, Tianyu Ma, Xiao Dong,
   Mingjing Zhang, "Representations of non-finitely graded Lie algebras related to Virasoro
   algebra", arXiv:2403.04213 (v2), https://arxiv.org/abs/2403.04213, DOI:
   https://doi.org/10.1515/forum-2023-0320. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04213.VirPrelims
import Mathlib.Algebra.Polynomial.Basis

/-!
# Rank-One Free $\mathcal{U}(\mathfrak{h})$-Modules over $\mathcal{W}(1)$

Formalization of the construction of the family of rank-one free
$\mathcal{U}(\mathfrak{h})$-modules $\Omega_{\mathcal{W}(1)}(\lambda, \alpha, \beta)$ over
$\mathcal{W}(1)$ from Section 3.1 of Chunguang Xia, Tianyu Ma, Xiao Dong, and Mingjing Zhang,
*Representations of non-finitely graded Lie algebras related to Virasoro algebra*
(`arXiv:2403.04213v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2403.04213».wPlusBetaFactor`: polynomial factor in the action formula.
- `Papers.«arxiv-2403.04213».wPlusGenEnd`: differential-difference endomorphism $L_{i,m}$ on
  $\mathbb{C}[t]$, together with the commutation relation `wPlusGenEnd_bracket`.
- `Papers.«arxiv-2403.04213».wPlusModuleMap`: constructor for `WPlus`-module maps from
  generator operators.
- `Papers.«arxiv-2403.04213».OmegaWPlus`: the $\mathcal{W}(1)$-module
  $\Omega_{\mathcal{W}(1)}(\lambda, \alpha, \beta) = \mathbb{C}[t]$, with
  `prop_W1_module` (`\label{W1-module}`), `OmegaWPlus.isFreeRankOne`, and
  `OmegaWPlus.tSubmodule`.

## Source correspondence

- `main.tex`: Section 3.1 (`L259–L355`),
  `\eqref{action-of-w1}`, `\label{W1-module}`, `\eqref{action-i0-tk}`–`\eqref{action-i2-tk}`.
-/

public section

namespace Papers.arxiv_2403_04213

open Module

/-! ### Generator operators for $\Omega_{\mathcal{W}(1)}(\lambda, \alpha, \beta)$ -/

/-- The polynomial factor appearing in the $\mathcal{W}(1)$-action of $L_{i,m}$ on $t^k$,
handling the $\beta = 0$, $s = m$ convention as $t - i\alpha$. -/
@[expose] noncomputable def wPlusBetaFactor (α β : ℂ) (i : ℤ) (m s : ℕ) : Polynomial ℂ :=
  if s = m then Polynomial.X - Polynomial.C ((i : ℂ) * α)
  else Polynomial.C (β ^ (m - s - 1)) *
    (Polynomial.C (((m - s : ℕ) : ℂ) * α - (i : ℂ) * α * β) + Polynomial.C β * Polynomial.X)

/-- Definitional formula for `wPlusBetaFactor`. -/
lemma wPlusBetaFactor_def (α β : ℂ) (i : ℤ) (m s : ℕ) :
    wPlusBetaFactor α β i m s =
      if s = m then Polynomial.X - Polynomial.C ((i : ℂ) * α)
      else Polynomial.C (β ^ (m - s - 1)) *
        (Polynomial.C (((m - s : ℕ) : ℂ) * α - (i : ℂ) * α * β) +
          Polynomial.C β * Polynomial.X) := rfl

/-- Evaluating `wPlusBetaFactor` at `s = m`. -/
@[simp]
lemma wPlusBetaFactor_self (α β : ℂ) (i : ℤ) (m : ℕ) :
    wPlusBetaFactor α β i m m = Polynomial.X - Polynomial.C ((i : ℂ) * α) := by
  simp [wPlusBetaFactor]

/-- Evaluating `wPlusBetaFactor` for `s ≠ m`. -/
lemma wPlusBetaFactor_of_ne (α β : ℂ) (i : ℤ) {m s : ℕ} (hs : s ≠ m) :
    wPlusBetaFactor α β i m s =
      Polynomial.C (β ^ (m - s - 1)) *
        (Polynomial.C (((m - s : ℕ) : ℂ) * α - (i : ℂ) * α * β) +
          Polynomial.C β * Polynomial.X) := by
  simp [wPlusBetaFactor, hs]

/-- Linear endomorphism of $\mathbb{C}[t]$ representing the generator $L_{i,m}$ of
$\mathcal{W}(1)$ on $\Omega_{\mathcal{W}(1)}(\lambda, \alpha, \beta)$. -/
noncomputable def wPlusGenEnd (lam α β : ℂ) (i : ℤ) (m : ℕ) : Module.End ℂ (Polynomial ℂ) :=
  (Polynomial.basisMonomials ℂ).constr ℂ fun k ↦
    ∑ s ∈ Finset.range (min m k + 1),
      (s.factorial : ℂ) • (((m.choose s : ℂ) * (k.choose s : ℂ)) •
        (Polynomial.C (lam ^ i) * wPlusBetaFactor α β i m s *
          (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s)))

/-- Action of `wPlusGenEnd lam α β i m` on monomials $t^k$. -/
@[simp]
lemma wPlusGenEnd_X_pow (lam α β : ℂ) (i : ℤ) (m k : ℕ) :
    wPlusGenEnd lam α β i m (Polynomial.X ^ k) =
      ∑ s ∈ Finset.range (min m k + 1),
        (s.factorial : ℂ) • (((m.choose s : ℂ) * (k.choose s : ℂ)) •
          (Polynomial.C (lam ^ i) * wPlusBetaFactor α β i m s *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s))) := by
  have hk : Polynomial.X ^ k = Polynomial.basisMonomials ℂ k := by
    rw [Polynomial.coe_basisMonomials]
    dsimp only
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  rw [hk, wPlusGenEnd, Basis.constr_basis]

/-! ### Weyl-algebra operator representation and commutation relation -/

private noncomputable def mulX : Module.End ℂ (Polynomial ℂ) :=
  LinearMap.mulLeft ℂ Polynomial.X

private noncomputable def betaDeriv (β : ℂ) : Module.End ℂ (Polynomial ℂ) :=
  β • LinearMap.id + Polynomial.derivative

private noncomputable def derivPowPred (A : Module.End ℂ (Polynomial ℂ)) (m : ℕ) :
    Module.End ℂ (Polynomial ℂ) :=
  (m : ℂ) • A ^ (m - 1)

private noncomputable def uOp (α β : ℂ) (i : ℤ) (m : ℕ) : Module.End ℂ (Polynomial ℂ) :=
  (mulX - ((i : ℂ) * α) • (1 : Module.End ℂ (Polynomial ℂ))) * betaDeriv β ^ m +
    α • derivPowPred (betaDeriv β) m

private lemma derivative_pow_X_sub_C (c : ℂ) (s k : ℕ) :
    (Polynomial.derivative ^ s) ((Polynomial.X - Polynomial.C c) ^ k) =
      ((s.factorial * k.choose s : ℕ) : ℂ) • (Polynomial.X - Polynomial.C c) ^ (k - s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.map_smul]
    by_cases hsk : k ≤ s
    · rw [Nat.sub_eq_zero_of_le hsk, pow_zero, Polynomial.derivative_one, smul_zero,
        Nat.choose_eq_zero_of_lt (by omega), mul_zero, Nat.cast_zero, zero_smul]
    · have hsub : k - s = (k - (s + 1)) + 1 := by omega
      rw [hsub, Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one, Nat.add_sub_cancel, ← hsub,
        ← Polynomial.smul_eq_C_mul, smul_smul, ← Nat.cast_mul]
      congr 2
      rw [mul_assoc, ← Nat.choose_succ_right_eq k s, Nat.factorial_succ]; ring

private lemma betaDeriv_pow_eq_sum (β : ℂ) (m : ℕ) :
    betaDeriv β ^ m =
      ∑ s ∈ Finset.range (m + 1),
        ((m.choose s : ℂ) * β ^ (m - s)) • Polynomial.derivative ^ s := by
  have hcomm : Commute (Polynomial.derivative : Module.End ℂ (Polynomial ℂ))
      (β • (1 : Module.End ℂ (Polynomial ℂ))) :=
    LinearMap.ext fun f ↦ by simp
  have hadd : betaDeriv β = Polynomial.derivative + β • 1 := by rw [add_comm]; rfl
  rw [hadd, hcomm.add_pow]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_pow, one_pow, mul_smul_comm, mul_one, ← nsmul_one, mul_smul_comm, mul_one,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]

private lemma derivPowPred_betaDeriv_eq_sum (β : ℂ) (m : ℕ) :
    derivPowPred (betaDeriv β) m =
      ∑ s ∈ Finset.range (m + 1),
        (((m - s : ℕ) : ℂ) * (m.choose s : ℂ) * β ^ (m - s - 1)) •
          Polynomial.derivative ^ s := by
  cases m with
  | zero => simp [derivPowPred]
  | succ m' =>
    simp only [derivPowPred, Nat.add_sub_cancel, betaDeriv_pow_eq_sum, Finset.smul_sum]
    rw [Finset.sum_range_succ _ (m' + 1)]
    have hzero : ((((m' + 1 - (m' + 1) : ℕ) : ℂ) * ((m' + 1).choose (m' + 1) : ℂ) *
        β ^ (m' + 1 - (m' + 1) - 1)) • Polynomial.derivative ^ (m' + 1) :
          Module.End ℂ (Polynomial ℂ)) = 0 := by simp
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    have hsub1 : m' - s = m' + 1 - s - 1 := by omega
    have hch : (m' + 1) * m'.choose s = (m' + 1 - s) * (m' + 1).choose s := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ m')
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ m' + 1)
      have hfacs : (m' + 1 - s).factorial = (m' + 1 - s) * (m' - s).factorial := by
        rw [show m' + 1 - s = (m' - s) + 1 by omega, Nat.factorial_succ]
      apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < s.factorial * (m' - s).factorial)
      calc (m' + 1) * m'.choose s * (s.factorial * (m' - s).factorial)
          = (m' + 1) * (m'.choose s * s.factorial * (m' - s).factorial) := by ring
        _ = (m' + 1) * m'.factorial := by rw [h1]
        _ = (m' + 1).choose s * s.factorial * (m' + 1 - s).factorial := by
            rw [← Nat.factorial_succ, h2]
        _ = (m' + 1 - s) * (m' + 1).choose s * (s.factorial * (m' - s).factorial) := by
            rw [hfacs]; ring
    rw [smul_smul, hsub1]; congr 1
    rw [← mul_assoc, ← Nat.cast_mul, hch, Nat.cast_mul]

private lemma uOp_X_sub_pow (α β : ℂ) (i : ℤ) (m k : ℕ) :
    uOp α β i m ((Polynomial.X - Polynomial.C (i : ℂ)) ^ k) =
      ∑ s ∈ Finset.range (min m k + 1),
        (s.factorial : ℂ) • (((m.choose s : ℂ) * (k.choose s : ℂ)) •
          (wPlusBetaFactor α β i m s * (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s))) := by
  let g : ℕ → Polynomial ℂ := fun s ↦ (Polynomial.derivative ^ s)
    ((Polynomial.X - Polynomial.C (i : ℂ)) ^ k)
  have h1 : ((mulX - ((i : ℂ) * α) • (1 : Module.End ℂ (Polynomial ℂ))) * betaDeriv β ^ m)
        ((Polynomial.X - Polynomial.C (i : ℂ)) ^ k) =
      ∑ s ∈ Finset.range (m + 1), ((m.choose s : ℂ) * β ^ (m - s)) •
        ((Polynomial.X - Polynomial.C ((i : ℂ) * α)) * g s) := by
    rw [mul_apply_eq_comp, betaDeriv_pow_eq_sum]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, LinearMap.map_smul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1; dsimp [g]; simp [mulX, Polynomial.smul_eq_C_mul, sub_mul]
  have h2 : (α • derivPowPred (betaDeriv β) m) ((Polynomial.X - Polynomial.C (i : ℂ)) ^ k) =
      ∑ s ∈ Finset.range (m + 1),
        (((m - s : ℕ) : ℂ) * (m.choose s : ℂ) * β ^ (m - s - 1) * α) • g s := by
    rw [LinearMap.smul_apply, derivPowPred_betaDeriv_eq_sum, LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp [g]; rw [smul_smul, mul_comm α]
  have hsum : uOp α β i m ((Polynomial.X - Polynomial.C (i : ℂ)) ^ k) =
      ∑ s ∈ Finset.range (m + 1), (m.choose s : ℂ) • (wPlusBetaFactor α β i m s * g s) := by
    change ((mulX - ((i : ℂ) * α) • (1 : Module.End ℂ (Polynomial ℂ))) * betaDeriv β ^ m) _ +
      (α • derivPowPred (betaDeriv β) m) _ = _
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_range] at hs
    by_cases hsm : s = m
    · subst hsm; simp [wPlusBetaFactor_self]
    · have hlt : s < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hs) hsm
      have hpow : β ^ (m - s) = β ^ (m - s - 1) * β := by
        have hpos : m - s = (m - s - 1) + 1 := by omega
        conv_lhs => rw [hpos, pow_succ]
      rw [wPlusBetaFactor_of_ne α β i hsm, hpow]
      simp only [Polynomial.smul_eq_C_mul, map_mul, map_sub, map_natCast]; ring
  rw [hsum]
  have hg : ∀ s, (m.choose s : ℂ) • (wPlusBetaFactor α β i m s * g s) =
      (s.factorial : ℂ) • (((m.choose s : ℂ) * (k.choose s : ℂ)) •
        (wPlusBetaFactor α β i m s * (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s))) := by
    intro s; dsimp [g]; rw [derivative_pow_X_sub_C]
    simp only [Polynomial.smul_eq_C_mul, map_mul, map_natCast]; push_cast; ring
  simp_rw [hg]
  refine (Finset.sum_subset (Finset.range_mono (by omega : min m k + 1 ≤ m + 1)) ?_).symm
  intro s hs hnot; rw [Finset.mem_range] at hs hnot
  rw [Nat.choose_eq_zero_of_lt (by omega : k < s), Nat.cast_zero, mul_zero, zero_smul, smul_zero]

private lemma wPlusGenEnd_eq_uOp_mul_shift (lam α β : ℂ) (i : ℤ) (m : ℕ) :
    wPlusGenEnd lam α β i m = (lam ^ i) • (uOp α β i m * shiftLinear (i : ℂ)) := by
  refine (Polynomial.basisMonomials ℂ).ext fun k ↦ ?_
  have hk : (Polynomial.basisMonomials ℂ) k = Polynomial.X ^ k := by
    rw [Polynomial.coe_basisMonomials]; dsimp only
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
  rw [hk, wPlusGenEnd_X_pow, LinearMap.smul_apply, mul_apply_eq_comp, shiftLinear_X_pow,
    uOp_X_sub_pow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Polynomial.smul_eq_C_mul]; ring

/-- `wPlusGenEnd lam α β i 0` coincides with the Virasoro generator operator `virGenEnd`. -/
@[simp]
lemma wPlusGenEnd_zero (lam α β : ℂ) (i : ℤ) :
    wPlusGenEnd lam α β i 0 = virGenEnd lam α i := by
  refine LinearMap.ext fun f ↦ ?_
  rw [wPlusGenEnd_eq_uOp_mul_shift, virGenEnd_apply]
  simp only [uOp, pow_zero, derivPowPred, Nat.cast_zero, zero_smul, smul_zero, add_zero, mul_one,
    LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.sub_apply, mulX, LinearMap.mulLeft_apply,
    one_apply_eq_self, shiftLinear_apply, Polynomial.smul_eq_C_mul]
  ring

private lemma betaDeriv_mul_mulX (β : ℂ) :
    betaDeriv β * mulX = mulX * betaDeriv β + 1 := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, betaDeriv, mulX,
    LinearMap.smul_apply, LinearMap.id_apply, LinearMap.mulLeft_apply, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul, Polynomial.smul_eq_C_mul]
  ring

private lemma betaDeriv_pow_mul_mulX (β : ℂ) (m : ℕ) :
    betaDeriv β ^ m * mulX = mulX * betaDeriv β ^ m + derivPowPred (betaDeriv β) m := by
  induction m with
  | zero => simp [derivPowPred]
  | succ k ih =>
    rw [pow_succ, mul_assoc, betaDeriv_mul_mulX, mul_add, mul_one, ← mul_assoc, ih, add_mul,
      mul_assoc, ← pow_succ, add_assoc]
    congr 1
    cases k with
    | zero => simp [derivPowPred]
    | succ k' =>
      simp only [derivPowPred, Nat.add_sub_cancel, smul_mul_assoc, ← pow_succ]
      conv_lhs => rhs; rw [← one_smul ℂ (betaDeriv β ^ (k' + 1))]
      rw [← add_smul, ← Nat.cast_add_one]

private lemma derivPowPred_mul_mulX (β : ℂ) (m : ℕ) :
    derivPowPred (betaDeriv β) m * mulX =
      mulX * derivPowPred (betaDeriv β) m + ((m * (m - 1) : ℕ) : ℂ) • betaDeriv β ^ (m - 2) := by
  cases m with
  | zero => simp [derivPowPred]
  | succ k =>
    simp only [derivPowPred, Nat.add_sub_cancel, smul_mul_assoc, betaDeriv_pow_mul_mulX, smul_add,
      mul_smul_comm]
    congr 1
    cases k with
    | zero => simp
    | succ k' => simp only [Nat.add_sub_cancel, smul_smul]; congr 1; push_cast; ring

private lemma pow_mul_derivPowPred (A : Module.End ℂ (Polynomial ℂ)) (m n : ℕ) :
    A ^ m * derivPowPred A n = (n : ℂ) • A ^ (m + n - 1) := by
  cases n with
  | zero => simp [derivPowPred]
  | succ k =>
    simp only [derivPowPred, Nat.add_sub_cancel, mul_smul_comm, ← pow_add]
    rw [show m + (k + 1) - 1 = m + k by omega]

private lemma derivPowPred_mul_pow (A : Module.End ℂ (Polynomial ℂ)) (m n : ℕ) :
    derivPowPred A m * A ^ n = (m : ℂ) • A ^ (m + n - 1) := by
  cases m with
  | zero => simp [derivPowPred]
  | succ k =>
    simp only [derivPowPred, Nat.add_sub_cancel, smul_mul_assoc, ← pow_add]
    rw [show k + 1 + n - 1 = k + n by omega]

private lemma derivPowPred_mul_derivPowPred (A : Module.End ℂ (Polynomial ℂ)) (m n : ℕ) :
    derivPowPred A m * derivPowPred A n = ((m * n : ℕ) : ℂ) • A ^ (m + n - 2) := by
  cases m with
  | zero => simp [derivPowPred]
  | succ m' =>
    cases n with
    | zero => simp [derivPowPred]
    | succ n' =>
      simp only [derivPowPred, Nat.add_sub_cancel, smul_mul_assoc, mul_smul_comm, ← pow_add,
        smul_smul, Nat.cast_mul, mul_comm]
      rw [show m' + 1 + (n' + 1) - 2 = m' + n' by omega]

private lemma derivPowPred_mul_mulX_mul_pow (β : ℂ) (m n : ℕ) :
    (derivPowPred (betaDeriv β) m * mulX) * betaDeriv β ^ n =
      mulX * ((m : ℂ) • betaDeriv β ^ (m + n - 1)) +
        ((m * (m - 1) : ℕ) : ℂ) • betaDeriv β ^ (m + n - 2) := by
  rw [derivPowPred_mul_mulX, add_mul, mul_assoc, derivPowPred_mul_pow, smul_mul_assoc]
  rcases m with _ | _ | k
  · simp
  · simp
  · rw [← pow_add, show k + 2 - 2 + n = k + 2 + n - 2 by omega]

private lemma shiftLinear_mul_mulX (c : ℂ) :
    shiftLinear c * mulX = (mulX - c • (1 : Module.End ℂ (Polynomial ℂ))) * shiftLinear c := by
  refine LinearMap.ext fun f ↦ ?_
  simp [mul_apply_eq_comp, mulX, Polynomial.smul_eq_C_mul, sub_mul]

private lemma shiftLinear_mul_betaDeriv (c β : ℂ) :
    shiftLinear c * betaDeriv β = betaDeriv β * shiftLinear c := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [mul_apply_eq_comp, betaDeriv, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, shiftLinear_apply, Polynomial.add_comp, Polynomial.smul_eq_C_mul,
    Polynomial.mul_comp, Polynomial.C_comp, Polynomial.derivative_comp, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]

private lemma shiftLinear_mul_betaDeriv_pow (c β : ℂ) (n : ℕ) :
    shiftLinear c * betaDeriv β ^ n = betaDeriv β ^ n * shiftLinear c := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, shiftLinear_mul_betaDeriv, mul_assoc, ih, ← mul_assoc]

private lemma shiftLinear_mul_uOp (i j : ℤ) (α β : ℂ) (n : ℕ) :
    shiftLinear (i : ℂ) * uOp α β j n =
      (uOp α β j n - (i : ℂ) • betaDeriv β ^ n) * shiftLinear (i : ℂ) := by
  have hderiv : shiftLinear (i : ℂ) * derivPowPred (betaDeriv β) n =
      derivPowPred (betaDeriv β) n * shiftLinear (i : ℂ) := by
    simp only [derivPowPred, mul_smul_comm, smul_mul_assoc, shiftLinear_mul_betaDeriv_pow]
  simp only [uOp, mul_add, mul_sub, ← mul_assoc, mul_smul_comm, hderiv]
  rw [shiftLinear_mul_mulX, mul_one, sub_mul, smul_mul_assoc,
    mul_assoc (mulX - (i : ℂ) • 1), shiftLinear_mul_betaDeriv_pow, ← mul_assoc]
  simp only [sub_mul, add_mul, smul_mul_assoc, one_mul]; abel

private lemma uOp_mul_shift_expand (α β : ℂ) (i j : ℤ) (m n : ℕ) :
    uOp α β i m * (uOp α β j n - (i : ℂ) • betaDeriv β ^ n) =
      (mulX - ((i : ℂ) * α) • (1 : Module.End ℂ (Polynomial ℂ))) *
          (mulX - ((i : ℂ) + (j : ℂ) * α) • (1 : Module.End ℂ (Polynomial ℂ))) *
          betaDeriv β ^ (m + n) +
        ((m : ℂ) • (mulX - ((i : ℂ) * α) • 1) +
          ((n : ℂ) * α) • (mulX - ((i : ℂ) * α) • 1) +
          ((m : ℂ) * α) • (mulX - ((i : ℂ) + (j : ℂ) * α) • 1)) *
          betaDeriv β ^ (m + n - 1) +
        (((m * (m - 1) : ℕ) : ℂ) * α + ((m * n : ℕ) : ℂ) * α ^ 2) •
          betaDeriv β ^ (m + n - 2) := by
  let A := betaDeriv β
  let Pa : Module.End ℂ (Polynomial ℂ) := mulX - ((i : ℂ) * α) • 1
  let Pb : Module.End ℂ (Polynomial ℂ) := mulX - ((i : ℂ) + (j : ℂ) * α) • 1
  have hrhs : uOp α β j n - (i : ℂ) • A ^ n = Pb * A ^ n + α • derivPowPred A n := by
    simp only [uOp, A, Pb, add_smul, add_mul, sub_mul, smul_mul_assoc, one_mul]; abel
  have hPb_comm : A ^ m * Pb = Pb * A ^ m + derivPowPred A m := by
    dsimp only [A, Pb]
    rw [mul_sub, betaDeriv_pow_mul_mulX, mul_smul_comm, mul_one, sub_mul, smul_mul_assoc,
      one_mul]
    abel
  have h1 : (Pa * A ^ m) * (Pb * A ^ n) =
      Pa * Pb * A ^ (m + n) + (m : ℂ) • Pa * A ^ (m + n - 1) := by
    rw [mul_assoc Pa (A ^ m) (Pb * A ^ n), ← mul_assoc (A ^ m) Pb (A ^ n), hPb_comm, add_mul,
      mul_assoc, mul_assoc, ← pow_add, derivPowPred_mul_pow, mul_add, ← mul_assoc Pa Pb,
      mul_smul_comm, smul_mul_assoc, ← smul_mul_assoc (m : ℂ) Pa]
  have h2 : (Pa * A ^ m) * (α • derivPowPred A n) = ((n : ℂ) * α) • Pa * A ^ (m + n - 1) := by
    rw [mul_smul_comm, mul_assoc, pow_mul_derivPowPred, mul_smul_comm, smul_smul, mul_comm α,
      ← smul_mul_assoc]
  have h3 : (α • derivPowPred A m) * (Pb * A ^ n) = ((m : ℂ) * α) • Pb * A ^ (m + n - 1) +
      (((m * (m - 1) : ℕ) : ℂ) * α) • A ^ (m + n - 2) := by
    rw [smul_mul_assoc, ← mul_assoc (derivPowPred A m) Pb (A ^ n)]
    have hPb_n : (derivPowPred A m * Pb) * A ^ n =
        Pb * ((m : ℂ) • A ^ (m + n - 1)) + ((m * (m - 1) : ℕ) : ℂ) • A ^ (m + n - 2) := by
      dsimp only [A, Pb]
      have hsc : (derivPowPred (betaDeriv β) m *
            (((i : ℂ) + (j : ℂ) * α) • (1 : Module.End ℂ (Polynomial ℂ)))) * betaDeriv β ^ n =
          (((i : ℂ) + (j : ℂ) * α) • (1 : Module.End ℂ (Polynomial ℂ))) *
            ((m : ℂ) • betaDeriv β ^ (m + n - 1)) := by
        rw [mul_smul_comm, mul_one, smul_mul_assoc, derivPowPred_mul_pow, smul_mul_assoc, one_mul]
      rw [mul_sub, sub_mul, derivPowPred_mul_mulX_mul_pow, hsc, sub_mul, smul_mul_assoc,
        mul_smul_comm]; abel
    rw [hPb_n, smul_add, mul_smul_comm, smul_smul, smul_smul, mul_comm α, mul_comm α,
      ← smul_mul_assoc ((m : ℂ) * α) Pb]
  have h4 : (α • derivPowPred A m) * (α • derivPowPred A n) =
      (((m * n : ℕ) : ℂ) * α ^ 2) • A ^ (m + n - 2) := by
    rw [smul_mul_assoc, mul_smul_comm, derivPowPred_mul_derivPowPred, smul_smul, smul_smul]
    congr 1; ring
  rw [hrhs]
  change (Pa * A ^ m + α • derivPowPred A m) * (Pb * A ^ n + α • derivPowPred A n) = _
  rw [add_mul, mul_add, mul_add, h1, h2, h3, h4]
  dsimp only [A, Pa, Pb]
  simp only [add_mul, add_smul]; abel

private lemma uOp_bracket_eq (α β : ℂ) (i j : ℤ) (m n : ℕ) :
    uOp α β i m * (uOp α β j n - (i : ℂ) • betaDeriv β ^ n) -
      uOp α β j n * (uOp α β i m - (j : ℂ) • betaDeriv β ^ m) =
        ((j - i : ℤ) : ℂ) • uOp α β (i + j) (m + n) +
          ((m - n : ℤ) : ℂ) • uOp α β (i + j) (m + n - 1) := by
  let A := betaDeriv β
  let P0ij : Module.End ℂ (Polynomial ℂ) :=
    (mulX - ((i : ℂ) * α) • 1) * (mulX - ((i : ℂ) + (j : ℂ) * α) • 1)
  let P0ji : Module.End ℂ (Polynomial ℂ) :=
    (mulX - ((j : ℂ) * α) • 1) * (mulX - ((j : ℂ) + (i : ℂ) * α) • 1)
  let P1ij : Module.End ℂ (Polynomial ℂ) :=
    (m : ℂ) • (mulX - ((i : ℂ) * α) • 1) + ((n : ℂ) * α) • (mulX - ((i : ℂ) * α) • 1) +
      ((m : ℂ) * α) • (mulX - ((i : ℂ) + (j : ℂ) * α) • 1)
  let P1ji : Module.End ℂ (Polynomial ℂ) :=
    (n : ℂ) • (mulX - ((j : ℂ) * α) • 1) + ((m : ℂ) * α) • (mulX - ((j : ℂ) * α) • 1) +
      ((n : ℂ) * α) • (mulX - ((j : ℂ) + (i : ℂ) * α) • 1)
  let c2ij : ℂ := ((m * (m - 1) : ℕ) : ℂ) * α + ((m * n : ℕ) : ℂ) * α ^ 2
  let c2ji : ℂ := ((n * (n - 1) : ℕ) : ℂ) * α + ((n * m : ℕ) : ℂ) * α ^ 2
  have hdeg0 : P0ij - P0ji = ((j - i : ℤ) : ℂ) • (mulX - (((i + j : ℤ) : ℂ) * α) • 1) := by
    refine LinearMap.ext fun f ↦ ?_; dsimp only [P0ij, P0ji]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, mulX,
      LinearMap.mulLeft_apply, one_apply_eq_self, Polynomial.smul_eq_C_mul]
    push_cast; simp only [map_sub, map_add, map_mul]; ring
  have hdeg1 : (P1ij - P1ji) * A ^ (m + n - 1) =
      ((j - i : ℤ) : ℂ) • (α • derivPowPred A (m + n)) +
        ((m - n : ℤ) : ℂ) • ((mulX - (((i + j : ℤ) : ℂ) * α) • 1) * A ^ (m + n - 1)) := by
    have hdp : ((j - i : ℤ) : ℂ) • (α • derivPowPred A (m + n)) =
        ((((j - i : ℤ) : ℂ) * α * ((m + n : ℕ) : ℂ)) •
          (1 : Module.End ℂ (Polynomial ℂ))) * A ^ (m + n - 1) := by
      simp only [derivPowPred, smul_smul, smul_mul_assoc, one_mul, mul_assoc]
    rw [hdp, ← smul_mul_assoc, ← add_mul]; congr 1
    refine LinearMap.ext fun f ↦ ?_; dsimp only [P1ij, P1ji]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, mulX,
      LinearMap.mulLeft_apply, one_apply_eq_self, Polynomial.smul_eq_C_mul]
    push_cast; simp only [map_sub, map_add, map_mul]; ring
  have hdeg2 : (c2ij - c2ji) • A ^ (m + n - 2) =
      ((m - n : ℤ) : ℂ) • (α • derivPowPred A (m + n - 1)) := by
    simp only [derivPowPred, smul_smul]; congr 1
    have hm1 : ((m * (m - 1) : ℕ) : ℂ) = (m : ℂ) * ((m : ℂ) - 1) := by
      cases m with | zero => simp | succ k => push_cast; ring
    have hn1 : ((n * (n - 1) : ℕ) : ℂ) = (n : ℂ) * ((n : ℂ) - 1) := by
      cases n with | zero => simp | succ k => push_cast; ring
    have hmn1 : ((m - n : ℤ) : ℂ) * α * ((m + n - 1 : ℕ) : ℂ) =
        ((m : ℂ) * ((m : ℂ) - 1) - (n : ℂ) * ((n : ℂ) - 1)) * α := by
      cases m with
      | zero =>
        cases n with
        | zero => simp
        | succ k => simp only [zero_add, Nat.add_sub_cancel]; push_cast; ring
      | succ k => rw [show k + 1 + n - 1 = k + n by omega]; push_cast; ring
    dsimp only [c2ij, c2ji]; rw [hm1, hn1, ← mul_assoc, hmn1]; push_cast; ring
  rw [uOp_mul_shift_expand α β i j m n, uOp_mul_shift_expand α β j i n m, add_comm n m]
  change (P0ij * A ^ (m + n) + P1ij * A ^ (m + n - 1) + c2ij • A ^ (m + n - 2)) -
    (P0ji * A ^ (m + n) + P1ji * A ^ (m + n - 1) + c2ji • A ^ (m + n - 2)) = _
  have hsplit : (P0ij * A ^ (m + n) + P1ij * A ^ (m + n - 1) + c2ij • A ^ (m + n - 2)) -
      (P0ji * A ^ (m + n) + P1ji * A ^ (m + n - 1) + c2ji • A ^ (m + n - 2)) =
        (P0ij - P0ji) * A ^ (m + n) + (P1ij - P1ji) * A ^ (m + n - 1) +
          (c2ij - c2ji) • A ^ (m + n - 2) := by
    simp only [sub_mul, sub_smul]; abel
  rw [hsplit, hdeg0, hdeg1, hdeg2]; simp only [uOp, smul_add, smul_mul_assoc]; abel

/-- Commutation relation for `wPlusGenEnd`: `[T(i, m), T(j, n)] = (j - i) T(i + j, m + n) +
(m - n) T(i + j, m + n - 1)` when `lam ≠ 0`. -/
theorem wPlusGenEnd_bracket (lam α β : ℂ) (hlam : lam ≠ 0) (i j : ℤ) (m n : ℕ) :
    wPlusGenEnd lam α β i m ∘ₗ wPlusGenEnd lam α β j n -
      wPlusGenEnd lam α β j n ∘ₗ wPlusGenEnd lam α β i m =
        ((j - i : ℤ) : ℂ) • wPlusGenEnd lam α β (i + j) (m + n) +
          ((m - n : ℤ) : ℂ) • wPlusGenEnd lam α β (i + j) (m + n - 1) := by
  change wPlusGenEnd lam α β i m * wPlusGenEnd lam α β j n -
    wPlusGenEnd lam α β j n * wPlusGenEnd lam α β i m = _
  rw [wPlusGenEnd_eq_uOp_mul_shift lam α β i m, wPlusGenEnd_eq_uOp_mul_shift lam α β j n,
    wPlusGenEnd_eq_uOp_mul_shift lam α β (i + j) (m + n),
    wPlusGenEnd_eq_uOp_mul_shift lam α β (i + j) (m + n - 1)]
  have hshift :
      ∀ (a b : ℤ) (p q : ℕ),
        (lam ^ a) • (uOp α β a p * shiftLinear (a : ℂ)) *
            ((lam ^ b) • (uOp α β b q * shiftLinear (b : ℂ))) =
          (lam ^ (a + b)) •
            ((uOp α β a p * (uOp α β b q - (a : ℂ) • betaDeriv β ^ q)) *
              shiftLinear ((a + b : ℤ) : ℂ)) := by
    intro a b p q
    have hss : shiftLinear (a : ℂ) * shiftLinear (b : ℂ) = shiftLinear ((a + b : ℤ) : ℂ) := by
      refine LinearMap.ext fun f ↦ ?_
      rw [mul_apply_eq_comp, shiftLinear_shiftLinear, ← Int.cast_add]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add₀ hlam, mul_assoc (uOp α β a p),
      ← mul_assoc (shiftLinear (a : ℂ)) (uOp α β b q), shiftLinear_mul_uOp, mul_assoc, hss,
      ← mul_assoc (uOp α β a p)]
  rw [hshift i j m n, hshift j i n m, show j + i = i + j by ring, ← smul_sub, ← sub_mul,
    uOp_bracket_eq, add_mul, smul_mul_assoc, smul_mul_assoc, smul_add,
    smul_comm (lam ^ (i + j)) ((j - i : ℤ) : ℂ), smul_comm (lam ^ (i + j)) ((m - n : ℤ) : ℂ)]

/-! ### Generic `WPlus`-module constructor from basis operators -/

/-- Equip a `ℂ`-vector space `M` with a map `WPlus →ₗ[ℂ] Module.End ℂ M` from generator
operators `T : ℤ → ℕ → Module.End ℂ M`. -/
noncomputable def wPlusModuleMap (M : Type*) [AddCommGroup M] [Module ℂ M]
    (T : ℤ → ℕ → Module.End ℂ M) : WPlus →ₗ[ℂ] Module.End ℂ M :=
  (WAlg.basis .plus).constr ℂ fun p ↦ T p.1 p.2

/-- Evaluating `wPlusModuleMap` on `WAlg.gen .plus i m`. -/
@[simp]
lemma wPlusModuleMap_gen (M : Type*) [AddCommGroup M] [Module ℂ M]
    (T : ℤ → ℕ → Module.End ℂ M) (i : ℤ) (m : ℕ) :
    wPlusModuleMap M T (WAlg.gen .plus i m) = T i m := by
  change ((WAlg.basis .plus).constr ℂ fun p ↦ T p.1 p.2) (WAlg.gen .plus i m) = T i m
  rw [← WAlg.basis_apply, Basis.constr_basis]

/-- Commutator identity for `wPlusModuleMap` on arbitrary `WPlus` elements. -/
lemma wPlusModuleMap_lie (M : Type*) [AddCommGroup M] [Module ℂ M]
    (T : ℤ → ℕ → Module.End ℂ M)
    (hT : ∀ (i j : ℤ) (m n : ℕ), T i m ∘ₗ T j n - T j n ∘ₗ T i m =
      ((j - i : ℤ) : ℂ) • T (i + j) (m + n) + ((m - n : ℤ) : ℂ) • T (i + j) (m + n - 1))
    (x y : WPlus) (v : M) :
    wPlusModuleMap M T ⁅x, y⁆ v =
      wPlusModuleMap M T x (wPlusModuleMap M T y v) -
        wPlusModuleMap M T y (wPlusModuleMap M T x v) := by
  have hx : x = Finsupp.linearCombination ℂ (WAlg.basis .plus) ((WAlg.basis .plus).repr x) :=
    ((WAlg.basis .plus).linearCombination_repr x).symm
  have hy : y = Finsupp.linearCombination ℂ (WAlg.basis .plus) ((WAlg.basis .plus).repr y) :=
    ((WAlg.basis .plus).linearCombination_repr y).symm
  rw [hx, hy]
  induction ((WAlg.basis .plus).repr x) using Finsupp.induction_linear with
  | zero => simp [zero_lie]
  | add a b ha hb =>
    simp only [map_add, add_lie, LinearMap.add_apply]
    rw [ha, hb]; abel
  | single p c₁ =>
    induction ((WAlg.basis .plus).repr y) using Finsupp.induction_linear with
    | zero => simp [lie_zero]
    | add a b ha hb =>
      simp only [map_add, lie_add, LinearMap.add_apply]
      rw [ha, hb]; abel
    | single q c₂ =>
      rcases p with ⟨i, m⟩
      rcases q with ⟨j, n⟩
      simp only [Finsupp.linearCombination_single, WAlg.basis_apply, smul_lie, lie_smul,
        WAlg.bracket_wPlus_gen, LinearMap.map_smul, LinearMap.map_add, wPlusModuleMap_gen,
        LinearMap.smul_apply, LinearMap.add_apply]
      have hsub := congrArg (fun f : Module.End ℂ M ↦ f v) (hT i j m n)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.add_apply] at hsub
      rw [← hsub, smul_sub, smul_sub]
      simp only [smul_comm c₁ c₂]

/-! ### The rank-one $\mathcal{W}(1)$-module `OmegaWPlus` -/

/-- The rank-one free $\mathcal{U}(\mathfrak{h})$-module
$\Omega_{\mathcal{W}(1)}(\lambda, \alpha, \beta) = \mathbb{C}[t]$ over $\mathcal{W}(1)$. -/
@[ext]
structure OmegaWPlus (lam α β : ℂ) (hlam : lam ≠ 0) : Type where
  /-- Underlying polynomial in `ℂ[t]`. -/
  toPoly : Polynomial ℂ

namespace OmegaWPlus

section Linear

variable {lam α β : ℂ} {hlam : lam ≠ 0}

/-- Equivalence between `Polynomial ℂ` and `OmegaWPlus lam α β hlam`. -/
@[expose] def ofPoly : Polynomial ℂ ≃ OmegaWPlus lam α β hlam :=
  ⟨mk, toPoly, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `toPoly` of `ofPoly`. -/
@[simp] lemma toPoly_ofPoly (f : Polynomial ℂ) :
    (ofPoly (lam := lam) (α := α) (β := β) (hlam := hlam) f).toPoly = f := rfl

/-- `ofPoly` of `toPoly`. -/
@[simp] lemma ofPoly_toPoly (v : OmegaWPlus lam α β hlam) : ofPoly v.toPoly = v := rfl

/-- Additive group structure on `OmegaWPlus`. -/
noncomputable instance instAddCommGroup : AddCommGroup (OmegaWPlus lam α β hlam) :=
  ofPoly.symm.addCommGroup

/-- Complex vector space structure on `OmegaWPlus`. -/
noncomputable instance instModule : Module ℂ (OmegaWPlus lam α β hlam) :=
  AddEquiv.module ℂ { ofPoly.symm with map_add' _ _ := rfl }

/-- Underlying polynomial of `0`. -/
@[simp] lemma toPoly_zero : (0 : OmegaWPlus lam α β hlam).toPoly = 0 := rfl
/-- `toPoly` preserves addition. -/
@[simp] lemma toPoly_add (u v : OmegaWPlus lam α β hlam) :
    (u + v).toPoly = u.toPoly + v.toPoly := rfl
/-- `toPoly` preserves negation. -/
@[simp] lemma toPoly_neg (u : OmegaWPlus lam α β hlam) : (-u).toPoly = -u.toPoly := rfl
/-- `toPoly` preserves subtraction. -/
@[simp] lemma toPoly_sub (u v : OmegaWPlus lam α β hlam) :
    (u - v).toPoly = u.toPoly - v.toPoly := rfl
/-- `toPoly` preserves `ℂ`-scalar multiplication. -/
@[simp] lemma toPoly_smul (c : ℂ) (u : OmegaWPlus lam α β hlam) :
    (c • u).toPoly = c • u.toPoly := rfl

/-- Linear equivalence `OmegaWPlus lam α β hlam ≃ₗ[ℂ] Polynomial ℂ`. -/
@[expose] noncomputable def toPolyLinearEquiv : OmegaWPlus lam α β hlam ≃ₗ[ℂ] Polynomial ℂ where
  toFun := toPoly
  invFun := ofPoly
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating `toPolyLinearEquiv`. -/
@[simp] lemma toPolyLinearEquiv_apply (v : OmegaWPlus lam α β hlam) :
    toPolyLinearEquiv v = v.toPoly := rfl

/-- Evaluating `toPolyLinearEquiv.symm`. -/
@[simp] lemma toPolyLinearEquiv_symm_apply (f : Polynomial ℂ) :
    (toPolyLinearEquiv (lam := lam) (α := α) (β := β) (hlam := hlam)).symm f = ofPoly f := rfl

/-- `OmegaWPlus` is nontrivial (contains `1 ≠ 0`). -/
instance instNontrivial : Nontrivial (OmegaWPlus lam α β hlam) :=
  ⟨⟨⟨1⟩, 0, fun h ↦ one_ne_zero (congrArg toPoly h)⟩⟩

/-- Bracket action of `WPlus` on `OmegaWPlus lam α β hlam`. -/
noncomputable instance instBracket : Bracket WPlus (OmegaWPlus lam α β hlam) where
  bracket x v := ⟨wPlusModuleMap (Polynomial ℂ) (wPlusGenEnd lam α β) x v.toPoly⟩

/-- `toPoly` of the `WPlus`-action on `OmegaWPlus`. -/
@[simp]
lemma toPoly_bracket (x : WPlus) (v : OmegaWPlus lam α β hlam) :
    (⁅x, v⁆).toPoly = wPlusModuleMap (Polynomial ℂ) (wPlusGenEnd lam α β) x v.toPoly := rfl

/-- Action of `WAlg.gen .plus i m` on an element `v : OmegaWPlus lam α β hlam`. -/
lemma toPoly_bracket_gen (i : ℤ) (m : ℕ) (v : OmegaWPlus lam α β hlam) :
    (⁅WAlg.gen .plus i m, v⁆).toPoly = wPlusGenEnd lam α β i m v.toPoly := by
  simp

/-- Action of `WAlg.gen .plus i m` on monomials $t^k$. -/
lemma toPoly_bracket_gen_X_pow (i : ℤ) (m k : ℕ) :
    (⁅WAlg.gen .plus i m, (⟨Polynomial.X ^ k⟩ : OmegaWPlus lam α β hlam)⁆).toPoly =
      ∑ s ∈ Finset.range (min m k + 1),
        (s.factorial : ℂ) • (((m.choose s : ℂ) * (k.choose s : ℂ)) •
          (Polynomial.C (lam ^ i) * wPlusBetaFactor α β i m s *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - s))) := by
  simp

/-- Action of `WAlg.gen .plus i 0` on an arbitrary element of `OmegaWPlus`. -/
lemma toPoly_bracket_gen_zero_apply (i : ℤ) (v : OmegaWPlus lam α β hlam) :
    (⁅WAlg.gen .plus i 0, v⁆).toPoly =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        v.toPoly.comp (Polynomial.X - Polynomial.C (i : ℂ)) := by
  simp [virGenEnd_apply]

/-- Explicit action of $L_{i,0}$ on $t^k$. -/
lemma toPoly_bracket_gen_zero (i : ℤ) (k : ℕ) :
    (⁅WAlg.gen .plus i 0, (⟨Polynomial.X ^ k⟩ : OmegaWPlus lam α β hlam)⁆).toPoly =
      Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
        (Polynomial.X - Polynomial.C (i : ℂ)) ^ k := by
  simp [virGenEnd_apply]

/-- Explicit action of $L_{i,1}$ on $t^k$. -/
lemma toPoly_bracket_gen_one (i : ℤ) (k : ℕ) :
    (⁅WAlg.gen .plus i 1, (⟨Polynomial.X ^ k⟩ : OmegaWPlus lam α β hlam)⁆).toPoly =
      if k = 0 then
        Polynomial.C (lam ^ i) *
          (Polynomial.C (α - (i : ℂ) * α * β) + Polynomial.C β * Polynomial.X)
      else
        Polynomial.C (lam ^ i) *
            (Polynomial.C (α - (i : ℂ) * α * β) + Polynomial.C β * Polynomial.X) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ k +
          (k : ℂ) • (Polynomial.C (lam ^ i) * (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - 1)) := by
  rw [toPoly_bracket_gen_X_pow]
  rcases k with _ | k'
  · simp [wPlusBetaFactor_of_ne]
  · have hmin : min 1 (k' + 1) + 1 = 2 := by omega
    rw [hmin, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.factorial_zero,
      Nat.cast_one, Nat.choose_zero_right, one_smul, one_mul, Nat.sub_zero,
      Nat.factorial_one, Nat.choose_self, Nat.choose_one_right, Nat.add_sub_cancel]
    rw [wPlusBetaFactor_of_ne α β i (by decide), wPlusBetaFactor_self]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, map_one, one_mul, Nat.cast_one,
      Polynomial.smul_eq_C_mul]

/-- Explicit action of $L_{i,2}$ on $t^k$. -/
lemma toPoly_bracket_gen_two (i : ℤ) (k : ℕ) :
    (⁅WAlg.gen .plus i 2, (⟨Polynomial.X ^ k⟩ : OmegaWPlus lam α β hlam)⁆).toPoly =
      if k = 0 then
        Polynomial.C (lam ^ i) * Polynomial.C β *
          (Polynomial.C (2 * α - (i : ℂ) * α * β) + Polynomial.C β * Polynomial.X)
      else if k = 1 then
        Polynomial.C (lam ^ i) * Polynomial.C β *
            (Polynomial.C (2 * α - (i : ℂ) * α * β) + Polynomial.C β * Polynomial.X) *
            (Polynomial.X - Polynomial.C (i : ℂ)) +
          (2 : ℂ) • (Polynomial.C (lam ^ i) *
            (Polynomial.C (α - (i : ℂ) * α * β) + Polynomial.C β * Polynomial.X))
      else
        Polynomial.C (lam ^ i) * Polynomial.C β *
            (Polynomial.C (2 * α - (i : ℂ) * α * β) + Polynomial.C β * Polynomial.X) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ k +
          (2 * (k : ℂ)) • (Polynomial.C (lam ^ i) *
            (Polynomial.C (α - (i : ℂ) * α * β) + Polynomial.C β * Polynomial.X) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - 1)) +
          ((k : ℂ) * ((k : ℂ) - 1)) • (Polynomial.C (lam ^ i) *
            (Polynomial.X - Polynomial.C ((i : ℂ) * α)) *
            (Polynomial.X - Polynomial.C (i : ℂ)) ^ (k - 2)) := by
  rw [toPoly_bracket_gen_X_pow]
  rcases k with _ | _ | k'
  · simp [wPlusBetaFactor_of_ne]
    ring
  · rw [show min 2 1 + 1 = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.choose_zero_right, one_smul, one_mul,
      Nat.sub_zero, Nat.factorial_one, Nat.choose_one_right, Nat.choose_self, Nat.sub_self,
      pow_zero]
    rw [wPlusBetaFactor_of_ne α β i (by decide), wPlusBetaFactor_of_ne α β i (by decide)]
    simp only [Nat.sub_zero, Nat.sub_self, pow_zero, map_one, one_mul,
      Polynomial.smul_eq_C_mul]
    push_cast
    simp only [mul_one, one_mul]
    ring_nf
  · rw [show k' + 1 + 1 = k' + 2 by omega, show min 2 (k' + 2) + 1 = 3 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      wPlusBetaFactor_of_ne α β i (by decide), wPlusBetaFactor_of_ne α β i (by decide),
      wPlusBetaFactor_self]
    have hc2 : (2 : ℂ) * ((k' + 2).choose 2 : ℂ) = ((k' + 2 : ℕ) : ℂ) * ((k' + 1 : ℕ) : ℂ) := by
      rw [mul_comm, Nat.choose_two_right]
      have hdvd : 2 ∣ (k' + 2) * (k' + 1) := by
        rw [mul_comm]; exact (Nat.even_mul_succ_self (k' + 1)).two_dvd
      exact_mod_cast Nat.div_mul_cancel hdvd
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.choose_zero_right, one_smul, one_mul,
      Nat.sub_zero, Nat.factorial_one, Nat.choose_one_right, Nat.reduceSub, pow_zero, pow_one,
      map_one, Nat.choose_self, Nat.factorial_two, Nat.cast_ofNat, Polynomial.smul_eq_C_mul,
      Nat.add_sub_cancel]
    rw [← mul_assoc (Polynomial.C (2 : ℂ)) (Polynomial.C ((k' + 2).choose 2 : ℂ)), ← map_mul, hc2,
      show ((k' + 2 : ℕ) : ℂ) - 1 = ((k' + 1 : ℕ) : ℂ) by push_cast; ring]
    simp only [map_mul]; ring

/-- `OmegaWPlus lam α β hlam` is a `LieRingModule` over `WPlus`. -/
noncomputable instance instLieRingModule :
    LieRingModule WPlus (OmegaWPlus lam α β hlam) where
  add_lie x y v := by ext; simp [toPoly_bracket]
  lie_add x u v := by ext; simp [toPoly_bracket]
  leibniz_lie x y v := by
    ext
    simp only [toPoly_bracket, toPoly_add]
    rw [wPlusModuleMap_lie (Polynomial ℂ) (wPlusGenEnd lam α β)
      (wPlusGenEnd_bracket lam α β hlam) x y v.toPoly]
    exact (sub_add_cancel _ _).symm

/-- `OmegaWPlus lam α β hlam` is a complex `LieModule` over `WPlus`. -/
noncomputable instance instLieModule : LieModule ℂ WPlus (OmegaWPlus lam α β hlam) where
  smul_lie c x v := by ext; simp [toPoly_bracket]
  lie_smul c x v := by ext; simp [toPoly_bracket]

/-- `OmegaWPlus lam α β hlam` is a free $\mathcal{U}(\mathfrak{h})$-module of rank one. -/
theorem isFreeRankOne :
    IsFreeRankOne WPlus WAlg.cartanWPlus (OmegaWPlus lam α β hlam) := by
  apply isFreeRankOne_of_polynomial_model WAlg.cartanWPlus (WAlg.gen .plus 0 0)
    WAlg.gen_zero_mem_cartanWPlus (WAlg.gen_ne_zero 0 0) WAlg.cartanWPlus_toSubmodule
    (OmegaWPlus lam α β hlam) toPolyLinearEquiv
  intro f
  change (⁅WAlg.gen .plus 0 0, (⟨f⟩ : OmegaWPlus lam α β hlam)⁆).toPoly = Polynomial.X * f
  rw [toPoly_bracket_gen_zero_apply]
  simp

private lemma zero_bracket_dvd_X (lam β : ℂ) (hlam : lam ≠ 0)
    (x : WPlus) (v : OmegaWPlus lam 0 β hlam) :
    Polynomial.X ∣ (⁅x, v⁆).toPoly := by
  simp only [toPoly_bracket]
  have hx : x = Finsupp.linearCombination ℂ (WAlg.basis .plus) ((WAlg.basis .plus).repr x) :=
    ((WAlg.basis .plus).linearCombination_repr x).symm
  rw [hx]
  induction ((WAlg.basis .plus).repr x) using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply]; exact dvd_add ha hb
  | single p c =>
    rcases p with ⟨i, r⟩
    simp only [Finsupp.linearCombination_single, WAlg.basis_apply, map_smul,
      LinearMap.smul_apply, wPlusModuleMap_gen, Polynomial.smul_eq_C_mul]
    refine dvd_mul_of_dvd_right ?_ _
    have hv_sum : v.toPoly = ∑ k ∈ Finset.range (v.toPoly.natDegree + 1),
        Polynomial.monomial k (v.toPoly.coeff k) :=
      Polynomial.as_sum_range' v.toPoly (v.toPoly.natDegree + 1) (Nat.lt_succ_self _)
    rw [hv_sum, map_sum]
    refine Finset.dvd_sum fun k _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul,
      Polynomial.smul_eq_C_mul]
    refine dvd_mul_of_dvd_right ?_ _
    rw [wPlusGenEnd_X_pow]
    refine Finset.dvd_sum fun s _ ↦ ?_
    simp only [Polynomial.smul_eq_C_mul]
    have hw : Polynomial.X ∣ wPlusBetaFactor 0 β i r s := by
      rw [wPlusBetaFactor_def]
      split_ifs
      · simp
      · simp only [map_pow, mul_zero, zero_mul, sub_self, map_zero, zero_add]
        exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hw _) _) _) _

/-- At `α = 0`, the canonical proper nonzero `WPlus`-submodule
`t Ω_{W(1)}(λ, 0, β) = {v | X ∣ v.toPoly}`. -/
noncomputable def tSubmodule (lam β : ℂ) (hlam : lam ≠ 0) :
    LieSubmodule ℂ WPlus (OmegaWPlus lam 0 β hlam) where
  carrier := {v : OmegaWPlus lam 0 β hlam | Polynomial.X ∣ v.toPoly}
  add_mem' := fun hx hy ↦ by
    simp only [Set.mem_ofPred_eq, toPoly_add]; exact dvd_add hx hy
  zero_mem' := by simp only [Set.mem_ofPred_eq, toPoly_zero]; exact dvd_zero _
  smul_mem' := fun c _ hx ↦ by
    simp only [Set.mem_ofPred_eq, toPoly_smul, Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hx _
  lie_mem := fun {x v} _ ↦ zero_bracket_dvd_X lam β hlam x v

/-- Membership in `OmegaWPlus.tSubmodule lam β hlam` means `Polynomial.X ∣ v.toPoly`. -/
@[simp]
lemma mem_tSubmodule_iff {v : OmegaWPlus lam 0 β hlam} :
    v ∈ tSubmodule lam β hlam ↔ Polynomial.X ∣ v.toPoly :=
  Iff.rfl

/-- Every `WPlus`-bracket in `OmegaWPlus lam 0 β hlam` lands in
`OmegaWPlus.tSubmodule lam β hlam`. -/
lemma lie_mem_tSubmodule (x : WPlus) (v : OmegaWPlus lam 0 β hlam) :
    ⁅x, v⁆ ∈ tSubmodule lam β hlam :=
  zero_bracket_dvd_X lam β hlam x v

/-- `OmegaWPlus.tSubmodule lam β hlam` is nonzero. -/
lemma tSubmodule_ne_bot (lam β : ℂ) (hlam : lam ≠ 0) : tSubmodule lam β hlam ≠ ⊥ := by
  intro hbot
  have hx : (⟨Polynomial.X⟩ : OmegaWPlus lam 0 β hlam) ∈ tSubmodule lam β hlam :=
    mem_tSubmodule_iff.mpr (dvd_refl (Polynomial.X : Polynomial ℂ))
  rw [hbot, LieSubmodule.mem_bot] at hx
  exact Polynomial.X_ne_zero (congrArg toPoly hx)

/-- `OmegaWPlus.tSubmodule lam β hlam` is proper. -/
lemma tSubmodule_ne_top (lam β : ℂ) (hlam : lam ≠ 0) : tSubmodule lam β hlam ≠ ⊤ := by
  intro htop
  have h1 : (⟨1⟩ : OmegaWPlus lam 0 β hlam) ∈ tSubmodule lam β hlam := by rw [htop]; trivial
  rw [mem_tSubmodule_iff] at h1
  have hdeg := Polynomial.natDegree_le_of_dvd h1 one_ne_zero
  simp at hdeg

end Linear

end OmegaWPlus

/-- The space $\Omega_{\mathcal{W}(1)}(\lambda, \alpha, \beta)$ is a complex Lie module over
$\mathcal{W}(1)$. -/
theorem prop_W1_module (lam α β : ℂ) (hlam : lam ≠ 0) :
    LieModule ℂ WPlus (OmegaWPlus lam α β hlam) :=
  inferInstance

end Papers.arxiv_2403_04213
