module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mensah Folly-Gbetoula, Kwassi Anani,
   "Method of Lie Symmetry for analytical solutions, periodicity and attractivity of a family of
   tenth-order difference equations", arXiv:2409.19244, https://arxiv.org/abs/2409.19244. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19244/README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2409_19244.InvariantReduction
public import Papers.arxiv_2409_19244.LieSymmetry

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Basis.Basic
import TauCeti.Algebra.Ring.GeomSum

/-!
# Root-of-Unity Symmetry Basis and Canonical Coordinate Invariant Bridge

This module formalizes the middle part of Section 2 (`\label{alpha}` through `\label{V}`,
lines 213–242) of `arXiv:2409.19244v1`:

1. Eight-dimensional root-of-unity symmetry basis `rootSymCoeff` (`\eqref{alpha}`, `\eqref{f3'}`),
   characterization `rootSymCoeff_satisfies_f4_iff` (`¬ 5 ∣ k`), symmetry verification
   `rootSym_satisfies_LSC`, solution subspace `symCoeffSubspace`, and `ℂ`-basis theorems
   `rootSymCoeff_basis` and `rootSymCoeffBasis`.
2. Canonical coordinate $S_n(x) = \frac{\ln |x|}{\alpha_n}$ (`canonicalCoord`), derivative
   `hasDerivAt_canonicalCoord`, five-term canonical-coordinate sum `canonicalCoordSum`
   ($\tilde F_n = \sum_{j=0}^4 S_{n+2j}(x_{n+2j})\alpha_{n+2j}$), and bridges
   `exp_neg_re_canonicalCoordSum_eq_invFiveProd` and
   `exp_neg_re_canonicalCoordSum_eq_abs_invFiveProd` to `invFiveProd` (`\eqref{V}`).

## Main declarations

- `Papers.arxiv_2409_19244.rootSymCoeff`,
  `Papers.arxiv_2409_19244.rootSymCoeff_satisfies_f4_iff`,
  `Papers.arxiv_2409_19244.rootSym_satisfies_LSC`
- `Papers.arxiv_2409_19244.symCoeffSubspace`, `Papers.arxiv_2409_19244.rootSymCoeff_basis`,
  `Papers.arxiv_2409_19244.rootSymCoeffBasis`
- `Papers.arxiv_2409_19244.canonicalCoord`, `Papers.arxiv_2409_19244.canonicalCoord_mul`,
  `Papers.arxiv_2409_19244.hasDerivAt_canonicalCoord`,
  `Papers.arxiv_2409_19244.canonicalCoordSum`
- `Papers.arxiv_2409_19244.canonicalCoordSum_eq_log_abs`,
  `Papers.arxiv_2409_19244.canonicalCoordSum_eq_log`,
  `Papers.arxiv_2409_19244.exp_neg_re_canonicalCoordSum_eq_invFiveProd`,
  `Papers.arxiv_2409_19244.exp_neg_re_canonicalCoordSum_eq_abs_invFiveProd`,
  `Papers.arxiv_2409_19244.printed_tildeF_ne_log_fiveLagProd`,
  `Papers.arxiv_2409_19244.exp_neg_re_canonicalCoordSum_ne_invFiveProd_of_neg`

## Source correspondence

Corresponds to `Article__Folly_Anani_3.tex` (`arXiv:2409.19244v1`,
Section 2, lines 213–242): `\eqref{alpha}`, `\eqref{f3'}`, canonical coordinate $S_n$,
$\tilde F_n$, and `\eqref{V}`.

## Formalization Notes

- Line 234 displays a four-term expression
  $S_n\alpha_n + S_{n+2}\alpha_{n+4} + S_{n+6}\alpha_{n+6} + S_{n+8}\alpha_{n+8}$ omitting the
  $n + 4$ summand and mismatching $S_{n+2}\alpha_{n+4}$, whereas line 238 requires the full
  five-term sum $\sum_{j=0}^4 S_{n+2j}\alpha_{n+2j}$ (`canonicalCoordSum`; counterexample
  `printed_tildeF_ne_log_fiveLagProd`). Moreover, since $S_m\alpha_m = \ln|x_m|$ (line 228),
  $e^{-\mathrm{Re}\tilde F_n}$ equals $F_n$ when $x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8} > 0$
  (`exp_neg_re_canonicalCoordSum_eq_invFiveProd`) and $|F_n| = -F_n$ when the lag product is
  negative (`exp_neg_re_canonicalCoordSum_ne_invFiveProd_of_neg`), while the rational invariant
  $F_n$ (`\eqref{V}`) and its recurrence `\eqref{V2}` hold for all nonzero real factors.
-/

public section

namespace Papers.arxiv_2409_19244

open Finset

/-! ### 1. Root-of-unity eight-dimensional symmetry basis (`\eqref{alpha}`, `\eqref{f3'}`) -/

section RootOfUnitySymmetryBasis

/-- Root-of-unity symmetry coefficient $\alpha_n^{(k)} = e^{i(2kn\pi/10)}$ from `\eqref{alpha}`. -/
noncomputable def rootSymCoeff (k : ℤ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * (2 * k * n * Real.pi / 10))

/-- Definitional unfolding of `rootSymCoeff`. -/
theorem rootSymCoeff_def (k : ℤ) (n : ℕ) :
    rootSymCoeff k n = Complex.exp (Complex.I * (2 * k * n * Real.pi / 10)) := by rfl

@[simp, grind =] theorem rootSymCoeff_apply (k : ℤ) (n : ℕ) :
    rootSymCoeff k n = Complex.exp (Complex.I * (2 * k * n * Real.pi / 10)) := by rfl

private noncomputable def omega10 (d : ℤ) : ℂ :=
  Complex.exp (Complex.I * (2 * (d : ℂ) * Real.pi / 10))

private lemma rootSymCoeff_eq_pow (k : ℤ) (n : ℕ) :
    rootSymCoeff k n = omega10 k ^ n := by
  rw [rootSymCoeff_apply, omega10, ← Complex.exp_nat_mul]; congr 1; ring

private lemma rootSymCoeff_periodic (k : ℤ) (n : ℕ) :
    rootSymCoeff k (n + 10) = rootSymCoeff k n := by
  rw [rootSymCoeff_apply, rootSymCoeff_apply]
  have harg : Complex.I * (2 * ↑k * ↑(n + 10) * ↑Real.pi / 10) =
      Complex.I * (2 * ↑k * ↑n * ↑Real.pi / 10) + ↑k * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma omega10_pow_ten (d : ℤ) : omega10 d ^ 10 = 1 := by
  rw [omega10, ← Complex.exp_nat_mul]
  have harg : ((10 : ℕ) : ℂ) * (Complex.I * (2 * ↑d * ↑Real.pi / 10)) =
      ↑d * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private lemma omega10_eq_one_iff (d : ℤ) : omega10 d = 1 ↔ (10 : ℤ) ∣ d := by
  rw [omega10, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : (↑d : ℂ) / 10 = (↑m : ℂ) := mul_right_cancel₀ hpi (by linear_combination hm)
    have hint : (↑d : ℂ) = ((10 * m : ℤ) : ℂ) := by push_cast; linear_combination 10 * hdiv
    exact ⟨m, Int.cast_injective hint⟩
  · rintro ⟨m, rfl⟩; refine ⟨m, ?_⟩; push_cast; ring

private lemma sum_omega10_pow_eq (a b : ℤ) (ha : 0 ≤ a ∧ a < 10) (hb : 0 ≤ b ∧ b < 10) :
    ∑ j ∈ range 10, omega10 (a - b) ^ j = if a = b then (10 : ℂ) else 0 := by
  have hdvd : (10 : ℤ) ∣ a - b ↔ a = b :=
    ⟨fun ⟨q, hq⟩ ↦ by omega, fun h ↦ by subst h; simp⟩
  by_cases hab : a = b
  · subst hab
    have h0 : omega10 0 = 1 := (omega10_eq_one_iff 0).mpr (dvd_zero 10)
    simp [h0]
  · simp only [hab, ↓reduceIte]
    have hne : omega10 (a - b) ≠ 1 := fun h ↦ hab (hdvd.mp ((omega10_eq_one_iff (a - b)).mp h))
    exact (TauCeti.geom_sum_eq_zero_iff_pow_eq_one hne 10).mpr (omega10_pow_ten (a - b))

/-- `rootSymCoeff k` satisfies `\eqref{f4}` for all `n : ℕ` if and only if `¬ (5 : ℤ) ∣ k`. -/
theorem rootSymCoeff_satisfies_f4_iff (k : ℤ) :
    (∀ n : ℕ, rootSymCoeff k n + rootSymCoeff k (n + 2) + rootSymCoeff k (n + 4) +
      rootSymCoeff k (n + 6) + rootSymCoeff k (n + 8) = 0) ↔ ¬ (5 : ℤ) ∣ k := by
  have hsum : ∀ n : ℕ, rootSymCoeff k n + rootSymCoeff k (n + 2) + rootSymCoeff k (n + 4) +
      rootSymCoeff k (n + 6) + rootSymCoeff k (n + 8) =
      omega10 k ^ n * ∑ j ∈ range 5, (omega10 k ^ 2) ^ j := fun n ↦ by
    simp only [rootSymCoeff_eq_pow, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, pow_zero]; ring
  have hpow5 : (omega10 k ^ 2) ^ 5 = 1 := by rw [← pow_mul]; exact omega10_pow_ten k
  have hsq1 : omega10 k ^ 2 = 1 ↔ (5 : ℤ) ∣ k := by
    have h : omega10 k ^ 2 = omega10 (2 * k) := by
      rw [omega10, omega10, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [h, omega10_eq_one_iff]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩, fun ⟨m, hm⟩ ↦ ⟨m, by omega⟩⟩
  constructor
  · intro hf4 h5
    have h0 := hf4 0
    rw [hsum 0, pow_zero, one_mul, hsq1.mpr h5] at h0; norm_num at h0
  · intro hn5 n
    rw [hsum n]
    have hne : omega10 k ^ 2 ≠ 1 := fun h ↦ hn5 (hsq1.mp h)
    rw [(TauCeti.geom_sum_eq_zero_iff_pow_eq_one hne 5).mpr hpow5, mul_zero]

/-- All eight generators $k \in \{1, 2, 3, 4, 6, 7, 8, 9\}$ yield symmetries (`\eqref{f3'}`)
satisfying `LinearizedSymmetryCondition` for `\eqref{shift}`. -/
theorem rootSym_satisfies_LSC {k : ℤ} (hk : k ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℤ))
    {A B : ℝ} (n : ℕ) {u : Fin 5 → ℝ}
    (hD : A + B * (u 0 * u 1 * u 2 * u 3 * u 4) ≠ 0) :
    LinearizedSymmetryCondition (fun m x ↦ rootSymCoeff k m * (x : ℂ))
      (ratTenthRhs A B) n u := by
  have hn5 : ¬ (5 : ℤ) ∣ k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact linearSym_satisfies_LSC ((rootSymCoeff_satisfies_f4_iff k).mpr hn5) n hD

/-- Complex vector subspace of sequences `ℕ → ℂ` solving `\eqref{f4}`. -/
def symCoeffSubspace : Submodule ℂ (ℕ → ℂ) where
  carrier := {α : ℕ → ℂ | ∀ n : ℕ, α n + α (n + 2) + α (n + 4) + α (n + 6) + α (n + 8) = 0}
  add_mem' ha hb n := by simp only [Pi.add_apply]; linear_combination ha n + hb n
  zero_mem' n := by simp
  smul_mem' c α hα n := by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * hα n

@[simp] theorem mem_symCoeffSubspace_iff (α : ℕ → ℂ) :
    α ∈ symCoeffSubspace ↔
      ∀ n : ℕ, α n + α (n + 2) + α (n + 4) + α (n + 6) + α (n + 8) = 0 := Iff.rfl

private lemma rootSymCoeff_mul_neg (k m : ℤ) (n : ℕ) :
    rootSymCoeff k n * rootSymCoeff (-m) n = omega10 (k - m) ^ n := by
  rw [rootSymCoeff_apply, rootSymCoeff_apply, omega10, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma omega10_swap_eq (k n m : ℕ) :
    rootSymCoeff (k : ℤ) n * rootSymCoeff (-(k : ℤ)) m = omega10 ((n : ℤ) - m) ^ k := by
  rw [rootSymCoeff_apply, rootSymCoeff_apply, omega10, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma rootSymCoeff_neg_five (m : ℕ) :
    rootSymCoeff (-5 : ℤ) m = (-1 : ℂ) ^ m := by
  rw [rootSymCoeff_apply, ← Complex.exp_neg_pi_mul_I, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma period10_eq_mod {α : ℕ → ℂ} (hper : ∀ n : ℕ, α (n + 10) = α n) (n : ℕ) :
    α n = α (n % 10) := by
  have hq : ∀ q r : ℕ, α (10 * q + r) = α r := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : 10 * (q + 1) + r = 10 * q + r + 10 := by omega
      rw [hstep, hper, ih]
  rw [← hq (n / 10) (n % 10), Nat.div_add_mod]

private lemma sum_range_ten {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m ∈ range 10, f m =
      (f 0 + f 2 + f 4 + f 6 + f 8) + (f 1 + f 3 + f 5 + f 7 + f 9) := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; abel

private lemma mem_S8_bounds {k : ℤ} (hk : k ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℤ)) :
    0 ≤ k ∧ k < 10 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h | h | h | h | h | h <;> omega

private lemma exists_coeffs_of_mem_symCoeffSubspace {α : ℕ → ℂ} (hα : α ∈ symCoeffSubspace) :
    ∃ c : ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℤ) → ℂ,
      α = ∑ k : ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℤ), c k • rootSymCoeff k.1 := by
  rw [mem_symCoeffSubspace_iff] at hα
  have hper : ∀ n : ℕ, α (n + 10) = α n := fun n ↦ by
    have h1 := hα n; have h2 := hα (n + 2)
    have e4 : n + 2 + 2 = n + 4 := by omega
    have e6 : n + 2 + 4 = n + 6 := by omega
    have e8 : n + 2 + 6 = n + 8 := by omega
    have e10 : n + 2 + 8 = n + 10 := by omega
    rw [e4, e6, e8, e10] at h2; linear_combination h2 - h1
  let c : ℕ → ℂ := fun k ↦ (1 / 10 : ℂ) * ∑ m ∈ range 10, α m * rootSymCoeff (-(k : ℤ)) m
  have hc0 : c 0 = 0 := by
    simp only [c, Nat.cast_zero, neg_zero, rootSymCoeff_apply, Int.cast_zero, mul_zero, zero_mul,
      zero_div, Complex.exp_zero, mul_one, sum_range_ten]
    rw [hα 0, hα 1]; norm_num
  have hc5 : c 5 = 0 := by
    simp only [c, Nat.cast_ofNat]
    have hev : ∀ m : ℕ, α m * rootSymCoeff (-5 : ℤ) m = (-1 : ℂ) ^ m * α m := fun m ↦ by
      rw [rootSymCoeff_neg_five, mul_comm]
    simp_rw [hev, sum_range_ten]
    have hodd : ((-1 : ℂ) ^ 0 * α 0 + (-1 : ℂ) ^ 2 * α 2 + (-1 : ℂ) ^ 4 * α 4 +
        (-1 : ℂ) ^ 6 * α 6 + (-1 : ℂ) ^ 8 * α 8) +
        ((-1 : ℂ) ^ 1 * α 1 + (-1 : ℂ) ^ 3 * α 3 + (-1 : ℂ) ^ 5 * α 5 +
        (-1 : ℂ) ^ 7 * α 7 + (-1 : ℂ) ^ 9 * α 9) =
        (α 0 + α 2 + α 4 + α 6 + α 8) - (α 1 + α 3 + α 5 + α 7 + α 9) := by norm_num; ring
    rw [hodd, hα 0, hα 1]; norm_num
  have hα_dft : ∀ n : ℕ, α n = ∑ k ∈ range 10, c k * rootSymCoeff (k : ℤ) n := fun n ↦ by
    rw [period10_eq_mod hper n]
    have hr : ∑ k ∈ range 10, c k * rootSymCoeff (k : ℤ) n =
        ∑ k ∈ range 10, c k * rootSymCoeff (k : ℤ) (n % 10) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [period10_eq_mod (rootSymCoeff_periodic k) n]
    rw [hr]
    set r := n % 10
    have hr_lt : r < 10 := Nat.mod_lt n (by norm_num)
    calc α r = (1 / 10 : ℂ) * ∑ m ∈ range 10, α m * (if r = m then (10 : ℂ) else 0) := by
          rw [Finset.sum_eq_single r (fun m _ hm ↦ by simp [hm.symm])
            (fun h ↦ absurd (mem_range.mpr hr_lt) h)]
          simp only [↓reduceIte]; ring
      _ = (1 / 10 : ℂ) * ∑ m ∈ range 10, ∑ k ∈ range 10, α m * omega10 ((r : ℤ) - m) ^ k := by
          congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_lt : m < 10 := mem_range.mp hm
          have hite : (if r = m then (10 : ℂ) else 0) = if (r : ℤ) = m then (10 : ℂ) else 0 := by
            by_cases h : r = m <;> simp [h]
          rw [hite, ← sum_omega10_pow_eq (r : ℤ) m (by omega) (by omega), Finset.mul_sum]
      _ = (1 / 10 : ℂ) * ∑ k ∈ range 10, ∑ m ∈ range 10,
            α m * rootSymCoeff (-(k : ℤ)) m * rootSymCoeff (k : ℤ) r := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun m _ ↦ by rw [← omega10_swap_eq k r m]; ring
      _ = ∑ k ∈ range 10, c k * rootSymCoeff (k : ℤ) r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [c]
          rw [mul_assoc, ← Finset.sum_mul]
  refine ⟨fun k ↦ c k.1.toNat, ?_⟩
  ext n
  rw [hα_dft n, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hs10 : range 10 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  have h8 : ∑ k ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℕ), c k * rootSymCoeff (k : ℤ) n =
      ∑ k ∈ range 10, c k * rootSymCoeff (k : ℤ) n := by
    rw [hs10]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, hc0, hc5, zero_mul,
      zero_add]
  rw [← h8, Finset.sum_coe_sort ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℤ)
    (fun k : ℤ ↦ c k.toNat * rootSymCoeff k n)]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Int.reduceEq,
    or_self, not_false_eq_true, Finset.sum_singleton]
  norm_num

/-- **Basis theorem for `\eqref{f4}` (L213–217)**: the eight sequences `rootSymCoeff k` for
$k \in \{1, 2, 3, 4, 6, 7, 8, 9\}$ are `ℂ`-linearly independent and span `symCoeffSubspace`. -/
theorem rootSymCoeff_basis :
    LinearIndependent ℂ (fun k : ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℤ) ↦ rootSymCoeff k.1) ∧
      Submodule.span ℂ
        (Set.range (fun k : ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℤ) ↦ rootSymCoeff k.1)) =
        symCoeffSubspace := by
  let S8 : Finset ℤ := {1, 2, 3, 4, 6, 7, 8, 9}
  have hli : LinearIndependent ℂ (fun k : S8 ↦ rootSymCoeff k.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k0
    have h_eval : ∀ n ∈ range 10, (∑ k : S8, g k * rootSymCoeff k.1 n) = 0 := fun n _ ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg n
    have h_orth :
        ∑ n ∈ range 10, (∑ k : S8, g k * rootSymCoeff k.1 n) * rootSymCoeff (-k0.1) n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by rw [h_eval n hn, zero_mul]
    simp_rw [Finset.sum_mul] at h_orth
    rw [Finset.sum_comm] at h_orth
    have hterm : ∀ k : S8,
        ∑ n ∈ range 10, g k * rootSymCoeff k.1 n * rootSymCoeff (-k0.1) n =
          if k = k0 then 10 * g k0 else 0 := fun k ↦ by
      have hfac :
          ∑ n ∈ range 10, g k * rootSymCoeff k.1 n * rootSymCoeff (-k0.1) n =
            g k * ∑ n ∈ range 10, omega10 (k.1 - k0.1) ^ n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_assoc, rootSymCoeff_mul_neg]
      rw [hfac, sum_omega10_pow_eq k.1 k0.1 (mem_S8_bounds k.2) (mem_S8_bounds k0.2)]
      by_cases hkk0 : k = k0
      · subst hkk0; simp; ring
      · have hk1 : k.1 ≠ k0.1 := fun h ↦ hkk0 (Subtype.ext h)
        simp [hkk0, hk1]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h_orth
    exact (mul_eq_zero.mp h_orth).resolve_left (by norm_num)
  refine ⟨hli, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, mem_symCoeffSubspace_iff]
    have hn5 : ¬ (5 : ℤ) ∣ k.1 := by
      have hk : k.1 ∈ ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℤ) := k.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    exact (rootSymCoeff_satisfies_f4_iff k.1).mpr hn5
  · intro α hα
    obtain ⟨c, rfl⟩ := exists_coeffs_of_mem_symCoeffSubspace hα
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Explicit `Module.Basis` for `symCoeffSubspace` indexed by `k ∈ {1, 2, 3, 4, 6, 7, 8, 9}`. -/
noncomputable def rootSymCoeffBasis :
    Module.Basis ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℤ) ℂ symCoeffSubspace :=
  (Module.Basis.span rootSymCoeff_basis.1).map (LinearEquiv.ofEq _ _ rootSymCoeff_basis.2)

@[simp] theorem rootSymCoeffBasis_apply (k : ({1, 2, 3, 4, 6, 7, 8, 9} : Finset ℤ)) :
    (rootSymCoeffBasis k : ℕ → ℂ) = rootSymCoeff k.1 := by
  simp [rootSymCoeffBasis]

end RootOfUnitySymmetryBasis

/-! ### 2. Canonical coordinate $S_n$ and invariant bridge (`\eqref{V}`) -/

section CanonicalCoordinate

/-- Canonical coordinate $S_n(x) = \frac{\ln |x|}{\alpha_n}$ solving
$S_n'(x) = \frac{1}{\alpha_n x}$ (lines 223–229). -/
noncomputable def canonicalCoord (α : ℕ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (Real.log |x| : ℂ) / α n

/-- Definitional unfolding of `canonicalCoord`. -/
theorem canonicalCoord_def (α : ℕ → ℂ) (n : ℕ) (x : ℝ) :
    canonicalCoord α n x = (Real.log |x| : ℂ) / α n := by rfl

@[simp, grind =] theorem canonicalCoord_apply (α : ℕ → ℂ) (n : ℕ) (x : ℝ) :
    canonicalCoord α n x = (Real.log |x| : ℂ) / α n := by rfl

/-- Clearing the denominator $\alpha_n \neq 0$ gives $S_n(x) \alpha_n = \ln |x|$ (line 228). -/
theorem canonicalCoord_mul {α : ℕ → ℂ} {n : ℕ} (hα : α n ≠ 0) (x : ℝ) :
    canonicalCoord α n x * α n = (Real.log |x| : ℂ) := by
  rw [canonicalCoord_apply, div_mul_cancel₀ _ hα]

/-- Derivative $\frac{d}{dx} S_n(x) = \frac{1}{\alpha_n x}$ when $\alpha_n \neq 0$ and
$x \neq 0$ (line 224). -/
theorem hasDerivAt_canonicalCoord {α : ℕ → ℂ} {n : ℕ} (hα : α n ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (canonicalCoord α n) (1 / (α n * (x : ℂ))) x := by
  have hfun : canonicalCoord α n = fun t : ℝ ↦ (Real.log t : ℂ) / α n := by
    ext t; rw [canonicalCoord_apply, Real.log_abs]
  rw [hfun]
  have hd := (Real.hasDerivAt_log hx).ofReal_comp.div_const (α n)
  convert hd using 1
  have hxk : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  rw [Complex.ofReal_inv]; field_simp [hα, hxk]

/-- Canonical-coordinate invariant sum
$\tilde F_n = \sum_{j=0}^{4} S_{n+2j}(x_{n+2j}) \alpha_{n+2j}$ (line 234). -/
noncomputable def canonicalCoordSum (α : ℕ → ℂ) (x : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∑ j : Fin 5, canonicalCoord α (n + 2 * j.1) (x (n + 2 * j.1)) * α (n + 2 * j.1)

/-- Definitional unfolding of `canonicalCoordSum`. -/
theorem canonicalCoordSum_def (α : ℕ → ℂ) (x : ℕ → ℝ) (n : ℕ) :
    canonicalCoordSum α x n =
      ∑ j : Fin 5, canonicalCoord α (n + 2 * j.1) (x (n + 2 * j.1)) * α (n + 2 * j.1) := by rfl

@[simp, grind =] theorem canonicalCoordSum_apply (α : ℕ → ℂ) (x : ℕ → ℝ) (n : ℕ) :
    canonicalCoordSum α x n =
      ∑ j : Fin 5, canonicalCoord α (n + 2 * j.1) (x (n + 2 * j.1)) * α (n + 2 * j.1) := by rfl

/-- For non-vanishing $\alpha_{n+2j}$ and nonzero $x_{n+2j}$,
$\tilde F_n = \ln |x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8}|$. -/
theorem canonicalCoordSum_eq_log_abs {α : ℕ → ℂ} {x : ℕ → ℝ} {n : ℕ}
    (hα : ∀ j : Fin 5, α (n + 2 * j.1) ≠ 0) (hx : ∀ j : Fin 5, x (n + 2 * j.1) ≠ 0) :
    canonicalCoordSum α x n = (Real.log |fiveLagProd x n| : ℂ) := by
  rw [canonicalCoordSum_apply]
  have hsum : ∑ j : Fin 5,
      canonicalCoord α (n + 2 * j.1) (x (n + 2 * j.1)) * α (n + 2 * j.1) =
      ((∑ j : Fin 5, Real.log (x (n + 2 * j.1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [canonicalCoord_mul (hα j), Real.log_abs]
  rw [hsum, ← Real.log_prod (fun j _ ↦ hx j), ← fiveLagProd_eq_prod, Real.log_abs]

/-- For non-vanishing $\alpha_{n+2j}$ and positive $x_{n+2j} > 0$,
$\tilde F_n = \ln(x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8})$ (line 238). -/
theorem canonicalCoordSum_eq_log {α : ℕ → ℂ} {x : ℕ → ℝ} {n : ℕ}
    (hα : ∀ j : Fin 5, α (n + 2 * j.1) ≠ 0) (hx : ∀ j : Fin 5, 0 < x (n + 2 * j.1)) :
    canonicalCoordSum α x n = (Real.log (fiveLagProd x n) : ℂ) := by
  rw [canonicalCoordSum_eq_log_abs hα (fun j ↦ (hx j).ne'), Real.log_abs]

/-- Bridge to `InvariantReduction.invFiveProd` (`\eqref{V}`, line 241): for positive factors
$x_{n+2j} > 0$ and non-vanishing $\alpha_{n+2j}$,
$e^{-\mathrm{Re}\tilde F_n} = F_n = (x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8})^{-1}$. -/
theorem exp_neg_re_canonicalCoordSum_eq_invFiveProd {α : ℕ → ℂ} {x : ℕ → ℝ} {n : ℕ}
    (hα : ∀ j : Fin 5, α (n + 2 * j.1) ≠ 0) (hx : ∀ j : Fin 5, 0 < x (n + 2 * j.1)) :
    Real.exp (-(canonicalCoordSum α x n).re) = invFiveProd x n := by
  have hpos : 0 < fiveLagProd x n := by
    rw [fiveLagProd_eq_prod]; exact Finset.prod_pos fun j _ ↦ hx j
  rw [canonicalCoordSum_eq_log hα hx, Complex.ofReal_re, Real.exp_neg, Real.exp_log hpos,
    invFiveProd_apply]

/-- Absolute-value bridge to `InvariantReduction.invFiveProd`: for general nonzero
$x_{n+2j} \neq 0$ and non-vanishing $\alpha_{n+2j}$,
$e^{-\mathrm{Re}\tilde F_n} = |F_n|$. -/
theorem exp_neg_re_canonicalCoordSum_eq_abs_invFiveProd {α : ℕ → ℂ} {x : ℕ → ℝ} {n : ℕ}
    (hα : ∀ j : Fin 5, α (n + 2 * j.1) ≠ 0) (hx : ∀ j : Fin 5, x (n + 2 * j.1) ≠ 0) :
    Real.exp (-(canonicalCoordSum α x n).re) = |invFiveProd x n| := by
  have hne : fiveLagProd x n ≠ 0 := by
    rw [fiveLagProd_eq_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hx j
  rw [canonicalCoordSum_eq_log_abs hα hx, Complex.ofReal_re, Real.exp_neg,
    Real.exp_log (abs_pos.mpr hne), invFiveProd_apply, abs_inv]

/-- Counterexample on a strictly positive global solution of `\eqref{shift}` ($A = 2, B = 1$)
showing that the four-term display at line 234
($S_n \alpha_n + S_{n+2}\alpha_{n+4} + S_{n+6}\alpha_{n+6} + S_{n+8}\alpha_{n+8}$, omitting the
$n + 4$ term and mismatching $S_{n+2}\alpha_{n+4}$) does not equal
$\ln(x_n x_{n+2} x_{n+4} x_{n+6} x_{n+8})$. -/
theorem printed_tildeF_ne_log_fiveLagProd :
    let α := rootSymCoeff 1
    let x := Dynamics.delayOrbit (constTenthOp 2 1)
      ![1, 1, 1, 1, Real.exp 1, 1, 1, 1, 1, 1]
    IsShiftedTenthSol (fun _ ↦ 2) (fun _ ↦ 1) x ∧
      (∀ n : ℕ, 0 < x n ∧ 2 + 1 * fiveLagProd x n ≠ 0) ∧
      canonicalCoord α 0 (x 0) * α 0 + canonicalCoord α 2 (x 2) * α 4 +
        canonicalCoord α 6 (x 6) * α 6 + canonicalCoord α 8 (x 8) * α 8 ≠
        (Real.log (fiveLagProd x 0) : ℂ) := by
  intro α x
  have hdelay : Dynamics.IsDelaySolution (constTenthOp 2 1) x :=
    Dynamics.isDelaySolution_delayOrbit (constTenthOp 2 1)
      ![1, 1, 1, 1, Real.exp 1, 1, 1, 1, 1, 1]
  have hx_sol : IsShiftedTenthSol (fun _ ↦ 2) (fun _ ↦ 1) x :=
    isShiftedTenthSol_const_iff_isDelaySolution.mpr hdelay
  have hpos : ∀ n : ℕ, 0 < x n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < 10
      · dsimp [x]; rw [Dynamics.delayOrbit_lt _ _ hn]
        interval_cases n <;> simp [Real.exp_pos]
      · have hnm : (n - 10) + 10 = n := by omega
        rw [← hnm, hx_sol.apply (n - 10), fiveLagProd_apply]
        have p0 := ih (n - 10) (by omega)
        have p2 := ih (n - 10 + 2) (by omega)
        have p4 := ih (n - 10 + 4) (by omega)
        have p6 := ih (n - 10 + 6) (by omega)
        have p8 := ih (n - 10 + 8) (by omega)
        positivity
  have hden : ∀ n : ℕ, 2 + 1 * fiveLagProd x n ≠ 0 := fun n ↦ by
    rw [fiveLagProd_apply]
    have p0 := hpos n; have p2 := hpos (n + 2); have p4 := hpos (n + 4)
    have p6 := hpos (n + 6); have p8 := hpos (n + 8)
    positivity
  refine ⟨hx_sol, fun n ↦ ⟨hpos n, hden n⟩, ?_⟩
  have hx0 : x 0 = 1 := by dsimp [x]; rw [Dynamics.delayOrbit_lt _ _ (by decide)]; simp
  have hx2 : x 2 = 1 := by dsimp [x]; rw [Dynamics.delayOrbit_lt _ _ (by decide)]; simp
  have hx4 : x 4 = Real.exp 1 := by dsimp [x]; rw [Dynamics.delayOrbit_lt _ _ (by decide)]; simp
  have hx6 : x 6 = 1 := by dsimp [x]; rw [Dynamics.delayOrbit_lt _ _ (by decide)]; simp
  have hx8 : x 8 = 1 := by dsimp [x]; rw [Dynamics.delayOrbit_lt _ _ (by decide)]; simp
  rw [fiveLagProd_apply, hx0, hx2, hx4, hx6, hx8]
  simp [canonicalCoord_apply, Real.log_exp]

/-- When the five-factor lag product is negative (so `invFiveProd x n < 0`),
$e^{-\mathrm{Re}\tilde F_n} = -F_n \neq F_n$. -/
theorem exp_neg_re_canonicalCoordSum_ne_invFiveProd_of_neg {α : ℕ → ℂ} {x : ℕ → ℝ} {n : ℕ}
    (hα : ∀ j : Fin 5, α (n + 2 * j.1) ≠ 0) (hneg : fiveLagProd x n < 0) :
    Real.exp (-(canonicalCoordSum α x n).re) = -invFiveProd x n ∧
      Real.exp (-(canonicalCoordSum α x n).re) ≠ invFiveProd x n := by
  have hx_ne : ∀ j : Fin 5, x (n + 2 * j.1) ≠ 0 := by
    have hprod_ne : ∏ j : Fin 5, x (n + 2 * j.1) ≠ 0 := by
      rw [← fiveLagProd_eq_prod]; exact hneg.ne
    exact fun j ↦ (Finset.prod_ne_zero_iff.mp hprod_ne) j (Finset.mem_univ j)
  have hinv_neg : invFiveProd x n < 0 := by
    rw [invFiveProd_apply]; exact inv_lt_zero.mpr hneg
  have heq : Real.exp (-(canonicalCoordSum α x n).re) = -invFiveProd x n := by
    rw [exp_neg_re_canonicalCoordSum_eq_abs_invFiveProd hα hx_ne, abs_of_neg hinv_neg]
  exact ⟨heq, by linarith⟩

end CanonicalCoordinate

end Papers.arxiv_2409_19244
