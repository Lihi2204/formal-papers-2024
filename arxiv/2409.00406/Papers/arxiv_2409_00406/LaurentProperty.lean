module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.DualSomosBasic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Laurent Property for Somos-5 and Dual Somos-5 Sequences

Formalization of the Laurent phenomenon and integer specializations from Sections 1 and 2 of
J. W. E. Harrow and A. N. W. Hone, *Casting more light in the shadows: dual Somos-5 sequences*
(`arXiv:2409.00406v1`), proved under standard Lean axioms.

## Main declarations

* `Laurent5`, `UniversalSomos5Laurent`, `laurent5Var`, `laurent5Eval`, `somos5LaurentEval`:
  the 5-variable Laurent polynomial algebra `R[x₀±¹, …, x₄±¹]` (`AddMonoidAlgebra R (Fin 5 → ℤ)`),
  the universal Somos-5 Laurent ring `ℤ[α, β, x₀±¹, …, x₄±¹]`, its unit generators, and its
  universal evaluation homomorphisms.
* `universalSomos5Seq`, `universalSomos5Seq_init`, `isSomos5_universalSomos5Seq`:
  the universal Somos-5 sequence in `ℤ[α, β, x₀±¹, …, x₄±¹]` satisfying initial conditions
  `x_j` (`0 ≤ j ≤ 4`) and the global Somos-5 recurrence for all `n : ℤ`.
* `somos5_eq_universalSomos5Seq_eval`, `existsUnique_isSomos5_of_mem_nonZeroDivisors`:
  specialization and uniqueness of Somos-5 orbits over any commutative ring `R`.
* `dualSomos5FromUnits`, `isDualSomos5_dualSomos5FromUnits`, `dualSomos5_eq_eval`,
  `evenSomos5Laurent`, `oddSomos5Laurent`, `dualSomos5_fst_snd_eq_even_odd_laurent`:
  the dual Laurent property over `DualNumber S` and refined even/odd Laurent integrality.
* `intSomos5Seq`, `baseSomos5Seq_eq_intSomos5Seq`, `isSomos5_baseSomos5Seq`,
  `existsUnique_isDualSomos5Ovsienko1_int`, `existsUnique_isDualSomos5Ovsienko2_int`:
  integrality for unit initial conditions, global exactness of `baseSomos5Seq` (OEIS A006721),
  and unique integer-valued dual Somos-5 orbits for both Ovsienko–Tabachnikov specializations.

## Source correspondence

* `S5shadows.tex` lines 208–220, lines 282–289,
  and lines 306–324 (`\label{dualReciprocal}` and even/odd Laurent property).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00406

open DualNumber TrivSqZeroExt

/-! ### 1. Five-variable Laurent polynomial algebra and universal evaluation -/

section LaurentCarrier

/-- Five-variable Laurent polynomial ring `R[x₀±¹, x₁±¹, x₂±¹, x₃±¹, x₄±¹]` over `R`. -/
abbrev Laurent5 (R : Type*) [Semiring R] : Type _ := AddMonoidAlgebra R (Fin 5 → ℤ)

/-- Universal Somos-5 Laurent ring `ℤ[α, β, x₀±¹, x₁±¹, x₂±¹, x₃±¹, x₄±¹]`. -/
abbrev UniversalSomos5Laurent : Type := Laurent5 (MvPolynomial (Fin 2) ℤ)

/-- Universal odd-part polynomial-Laurent ring
`ℤ[α₀, β₀, α₁, β₁, y₀, y₁, y₂, y₃, y₄, x₀±¹, x₁±¹, x₂±¹, x₃±¹, x₄±¹]`. -/
abbrev UniversalOddSomos5Laurent : Type := Laurent5 (MvPolynomial (Fin 9) ℤ)

/-- The `i`-th Laurent coordinate generator `x_i` as a unit of `Laurent5 R`. -/
@[expose]
noncomputable def laurent5Var (R : Type*) [CommSemiring R] (i : Fin 5) : (Laurent5 R)ˣ where
  val := AddMonoidAlgebra.single (Pi.single i 1) 1
  inv := AddMonoidAlgebra.single (-Pi.single i 1) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]; rfl

@[simp]
theorem coe_laurent5Var (R : Type*) [CommSemiring R] (i : Fin 5) :
    ((laurent5Var R i : (Laurent5 R)ˣ) : Laurent5 R) =
      AddMonoidAlgebra.single (Pi.single i 1) 1 := by rfl

@[simp]
theorem coe_laurent5Var_inv (R : Type*) [CommSemiring R] (i : Fin 5) :
    (((laurent5Var R i)⁻¹ : (Laurent5 R)ˣ) : Laurent5 R) =
      AddMonoidAlgebra.single (-Pi.single i 1) 1 := by rfl

/-- Multiplicative evaluation of exponent vectors `e : Fin 5 → ℤ` at five units `u : Fin 5 → Aˣ`. -/
@[expose]
def laurent5MonomialHom {A : Type*} [CommMonoid A] (u : Fin 5 → Aˣ) :
    Multiplicative (Fin 5 → ℤ) →* A where
  toFun e := ∏ i : Fin 5, ((u i ^ (Multiplicative.toAdd e i) : Aˣ) : A)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul, Finset.prod_mul_distrib]

@[simp]
private lemma prod_zpow_pi_single {A : Type*} [CommMonoid A] (u : Fin 5 → Aˣ) (j : Fin 5) :
    (∏ i : Fin 5, ((u i ^ (Pi.single j 1 : Fin 5 → ℤ) i : Aˣ) : A)) = u j := by
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma prod_zpow_neg_pi_single {A : Type*} [CommMonoid A] (u : Fin 5 → Aˣ) (j : Fin 5) :
    (∏ i : Fin 5, ((u i ^ (-(Pi.single j 1 : Fin 5 → ℤ)) i : Aˣ) : A)) = ((u j)⁻¹ : Aˣ) := by
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Universal `R`-algebra evaluation homomorphism `Laurent5 R →ₐ[R] A` sending `laurent5Var R i`
to `u i`. -/
noncomputable def laurent5Eval {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (u : Fin 5 → Aˣ) : Laurent5 R →ₐ[R] A :=
  AddMonoidAlgebra.lift R A (Fin 5 → ℤ) (laurent5MonomialHom u)

theorem laurent5Eval_def {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (u : Fin 5 → Aˣ) :
    laurent5Eval u = AddMonoidAlgebra.lift R A (Fin 5 → ℤ) (laurent5MonomialHom u) := by rfl

@[simp]
theorem laurent5Eval_single {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (u : Fin 5 → Aˣ) (e : Fin 5 → ℤ) (r : R) :
    laurent5Eval u (AddMonoidAlgebra.single e r) =
      algebraMap R A r * ∏ i : Fin 5, ((u i ^ e i : Aˣ) : A) := by
  rw [laurent5Eval_def, AddMonoidAlgebra.lift_single, Algebra.smul_def]; rfl

theorem laurent5Eval_single_zero {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (u : Fin 5 → Aˣ) (r : R) :
    laurent5Eval u (AddMonoidAlgebra.single 0 r) = algebraMap R A r := by simp

theorem laurent5Eval_laurent5Var {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (u : Fin 5 → Aˣ) (i : Fin 5) :
    laurent5Eval u ((laurent5Var R i : (Laurent5 R)ˣ) : Laurent5 R) = u i := by simp

theorem laurent5Eval_laurent5Var_inv {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (u : Fin 5 → Aˣ) (i : Fin 5) :
    laurent5Eval u (((laurent5Var R i)⁻¹ : (Laurent5 R)ˣ) : Laurent5 R) = ((u i)⁻¹ : Aˣ) := by
  rw [coe_laurent5Var_inv, laurent5Eval_single, map_one, one_mul, prod_zpow_neg_pi_single]

/-- Ring homomorphism specializing `UniversalSomos5Laurent = ℤ[α, β, x₀±¹, …, x₄±¹]` into any
commutative ring `R` at parameters `α, β : R` and unit initial data `u : Fin 5 → Rˣ`. -/
noncomputable def somos5LaurentEval {R : Type*} [CommRing R] (α β : R) (u : Fin 5 → Rˣ) :
    UniversalSomos5Laurent →+* R :=
  AddMonoidAlgebra.liftNCRingHom (MvPolynomial.aeval ![α, β]).toRingHom (laurent5MonomialHom u)
    (fun _ _ ↦ mul_comm _ _)

theorem somos5LaurentEval_def {R : Type*} [CommRing R] (α β : R) (u : Fin 5 → Rˣ) :
    somos5LaurentEval α β u =
      AddMonoidAlgebra.liftNCRingHom (MvPolynomial.aeval ![α, β]).toRingHom
        (laurent5MonomialHom u) (fun _ _ ↦ mul_comm _ _) := by rfl

@[simp]
theorem somos5LaurentEval_single {R : Type*} [CommRing R] (α β : R) (u : Fin 5 → Rˣ)
    (e : Fin 5 → ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    somos5LaurentEval α β u (AddMonoidAlgebra.single e p) =
      MvPolynomial.aeval ![α, β] p * ∏ i : Fin 5, ((u i ^ e i : Rˣ) : R) := by
  simp [somos5LaurentEval_def]; rfl

theorem somos5LaurentEval_alpha {R : Type*} [CommRing R] (α β : R) (u : Fin 5 → Rˣ) :
    somos5LaurentEval α β u (AddMonoidAlgebra.single 0 (MvPolynomial.X 0)) = α := by simp

theorem somos5LaurentEval_beta {R : Type*} [CommRing R] (α β : R) (u : Fin 5 → Rˣ) :
    somos5LaurentEval α β u (AddMonoidAlgebra.single 0 (MvPolynomial.X 1)) = β := by simp

theorem somos5LaurentEval_laurent5Var {R : Type*} [CommRing R] (α β : R) (u : Fin 5 → Rˣ)
    (i : Fin 5) :
    somos5LaurentEval α β u ((laurent5Var (MvPolynomial (Fin 2) ℤ) i :
      UniversalSomos5Laurentˣ) : UniversalSomos5Laurent) = u i := by simp

/-- Factorization of `somos5LaurentEval` through coefficient specialization and `laurent5Eval`. -/
theorem somos5LaurentEval_eq_laurent5Eval {R : Type*} [CommRing R] (α β : R) (u : Fin 5 → Rˣ)
    (p : UniversalSomos5Laurent) :
    somos5LaurentEval α β u p =
      laurent5Eval u
        (AddMonoidAlgebra.mapRingHom (Fin 5 → ℤ) (MvPolynomial.aeval ![α, β]).toRingHom p) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single e r =>
      simp only [somos5LaurentEval_single, AddMonoidAlgebra.mapRingHom_single,
        laurent5Eval_single, Algebra.algebraMap_self, RingHom.id_apply]; rfl

/-- Functoriality of `somos5LaurentEval` under any ring homomorphism `f : A →+* B`. -/
theorem map_somos5LaurentEval {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (α β : A) (u : Fin 5 → Aˣ) (p : UniversalSomos5Laurent) :
    f (somos5LaurentEval α β u p) =
      somos5LaurentEval (f α) (f β) (fun j ↦ Units.map f.toMonoidHom (u j)) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single e r =>
      simp only [somos5LaurentEval_single, map_mul, map_prod]
      congr 1
      · have hf : f.toIntAlgHom.comp (MvPolynomial.aeval ![α, β]) =
            MvPolynomial.aeval ![f α, f β] := by ext i; fin_cases i <;> simp
        exact DFunLike.congr_fun hf r
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← map_zpow (Units.map f.toMonoidHom)]; rfl

end LaurentCarrier

/-! ### 2. Self-contained Dyck-path and Hankel proof of the universal Somos-5 sequence -/

section UniversalHankelProof

private def hMoment {S : Type*} [CommRing S] (k1 k2 s1 s2 : S) : ℕ → S
  | 0 => 0
  | 1 => s1
  | 2 => s2
  | j + 3 =>
      k1 * hMoment k1 k2 s1 s2 (j + 2) +
        (∑ i ∈ (Finset.range (j + 2)).attach,
          hMoment k1 k2 s1 s2 (i.1 + 1) * hMoment k1 k2 s1 s2 (j + 2 - i.1)) +
        k2 * (∑ i ∈ (Finset.range (j + 1)).attach,
          hMoment k1 k2 s1 s2 (i.1 + 1) * hMoment k1 k2 s1 s2 (j + 1 - i.1))
termination_by n => n
decreasing_by all_goals (try have := Finset.mem_range.mp i.2); omega

private lemma hMoment_add_three {S : Type*} [CommRing S] (k1 k2 s1 s2 : S) (j : ℕ) :
    hMoment k1 k2 s1 s2 (j + 3) =
      k1 * hMoment k1 k2 s1 s2 (j + 2) +
        (∑ i ∈ Finset.range (j + 2),
          hMoment k1 k2 s1 s2 (i + 1) * hMoment k1 k2 s1 s2 (j + 2 - i)) +
        k2 * (∑ i ∈ Finset.range (j + 1),
          hMoment k1 k2 s1 s2 (i + 1) * hMoment k1 k2 s1 s2 (j + 1 - i)) := by
  conv_lhs => rw [hMoment]
  rw [Finset.sum_attach (Finset.range (j + 2))
        (fun i ↦ hMoment k1 k2 s1 s2 (i + 1) * hMoment k1 k2 s1 s2 (j + 2 - i)),
      Finset.sum_attach (Finset.range (j + 1))
        (fun i ↦ hMoment k1 k2 s1 s2 (i + 1) * hMoment k1 k2 s1 s2 (j + 1 - i))]

private noncomputable def hDelta {S : Type*} [CommRing S] (k1 k2 s1 s2 : S) (n : ℤ) : S :=
  if n ≤ 0 then 1
  else (NumberWall.hankelMatrix (hMoment k1 k2 s1 s2)
    ((n.toNat + 1) / 2) (if n % 2 = 0 then 2 else 1)).det

private lemma map_hMoment {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (k1 k2 s1 s2 : S) (j : ℕ) :
    f (hMoment k1 k2 s1 s2 j) = hMoment (f k1) (f k2) (f s1) (f s2) j := by
  induction j using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 | 1 | 2 => simp [hMoment]
    | d + 3 =>
      rw [hMoment_add_three, hMoment_add_three]
      simp only [map_add, map_mul, map_sum, ih (d + 2) (by omega)]
      have hs1 : ∑ i ∈ Finset.range (d + 2),
            f (hMoment k1 k2 s1 s2 (i + 1)) * f (hMoment k1 k2 s1 s2 (d + 2 - i)) =
          ∑ i ∈ Finset.range (d + 2),
            hMoment (f k1) (f k2) (f s1) (f s2) (i + 1) *
              hMoment (f k1) (f k2) (f s1) (f s2) (d + 2 - i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have := Finset.mem_range.mp hi
          rw [ih (i + 1) (by omega), ih (d + 2 - i) (by omega)]
      have hs2 : ∑ i ∈ Finset.range (d + 1),
            f (hMoment k1 k2 s1 s2 (i + 1)) * f (hMoment k1 k2 s1 s2 (d + 1 - i)) =
          ∑ i ∈ Finset.range (d + 1),
            hMoment (f k1) (f k2) (f s1) (f s2) (i + 1) *
              hMoment (f k1) (f k2) (f s1) (f s2) (d + 1 - i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have := Finset.mem_range.mp hi
          rw [ih (i + 1) (by omega), ih (d + 1 - i) (by omega)]
      rw [hs1, hs2]

private lemma map_hDelta {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (k1 k2 s1 s2 : S) (n : ℤ) :
    f (hDelta k1 k2 s1 s2 n) = hDelta (f k1) (f k2) (f s1) (f s2) n := by
  by_cases hn : n ≤ 0
  · simp [hDelta, hn]
  · simp only [hDelta, hn, ite_false, RingHom.map_det]
    congr 1; ext p q; simp [NumberWall.hankelMatrix_apply, map_hMoment]

private def dyck {K : Type*} [CommRing K] (a : ℕ → K) : ℕ → ℕ → K
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => a 0 * dyck a n 1
  | n + 1, h + 1 => dyck a n h + a (h + 1) * dyck a n (h + 2)

private lemma dyck_eq_zero_of_lt {K : Type*} [CommRing K] (a : ℕ → K) :
    ∀ n h : ℕ, n < h → dyck a n h = 0
  | 0, 0, hlt => False.elim (Nat.lt_irrefl 0 hlt)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | n + 1, h + 1, hlt => by
      simp [dyck, dyck_eq_zero_of_lt a n h (by omega), dyck_eq_zero_of_lt a n (h + 2) (by omega)]

private lemma dyck_diag {K : Type*} [CommRing K] (a : ℕ → K) : ∀ n : ℕ, dyck a n n = 1
  | 0 => rfl
  | n + 1 => by simp [dyck, dyck_diag a n, dyck_eq_zero_of_lt a n (n + 2) (by omega)]

private lemma dyck_eq_zero_of_odd {K : Type*} [CommRing K] (a : ℕ → K) :
    ∀ n h : ℕ, (n + h) % 2 = 1 → dyck a n h = 0
  | 0, 0, hp => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, hp => by simp [dyck, dyck_eq_zero_of_odd a n 1 (by omega)]
  | n + 1, h + 1, hp => by
      simp [dyck, dyck_eq_zero_of_odd a n h (by omega), dyck_eq_zero_of_odd a n (h + 2) (by omega)]

private lemma dyck_last_return {K : Type*} [CommRing K] (a : ℕ → K) :
    ∀ m h : ℕ, dyck a m (h + 1) =
      ∑ j ∈ Finset.range m, dyck a j 0 * dyck (fun i ↦ a (i + 1)) (m - 1 - j) h
  | 0, _ => by simp [dyck]
  | m + 1, 0 => by
      have hterm : a 1 * dyck a m 2 =
          ∑ j ∈ Finset.range m, dyck a j 0 * dyck (fun i ↦ a (i + 1)) (m - j) 0 := by
        rw [dyck_last_return a m 1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [show m - j = m - 1 - j + 1 by have := Finset.mem_range.mp hj; omega]
        simp only [dyck]; ring
      rw [Finset.sum_range_succ,
        show dyck a m 0 * dyck (fun i ↦ a (i + 1)) (m + 1 - 1 - m) 0 = dyck a m 0 by simp [dyck],
        Finset.sum_congr rfl (fun j _ ↦ by simp : ∀ j ∈ Finset.range m,
          dyck a j 0 * dyck (fun i ↦ a (i + 1)) (m + 1 - 1 - j) 0 =
            dyck a j 0 * dyck (fun i ↦ a (i + 1)) (m - j) 0),
        ← hterm]
      simp [dyck, add_comm]
  | m + 1, h + 1 => by
      rw [Finset.sum_range_succ,
        show dyck a m 0 * dyck (fun i ↦ a (i + 1)) (m + 1 - 1 - m) (h + 1) = 0 by simp [dyck],
        add_zero, dyck, dyck_last_return a m h, dyck_last_return a m (h + 2),
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show m + 1 - 1 - j = m - 1 - j + 1 by have := Finset.mem_range.mp hj; omega]
      simp only [dyck]; ring

private lemma dyck_even_return {K : Type*} [CommRing K] (a : ℕ → K) (k : ℕ) :
    dyck a (2 * (k + 1)) 0 =
      a 0 * ∑ i ∈ Finset.range (k + 1),
        dyck a (2 * i) 0 * dyck (fun t ↦ a (t + 1)) (2 * (k - i)) 0 := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, dyck, dyck_last_return a (2 * k + 1) 0]
  congr 1
  let s := (Finset.range (k + 1)).image (fun i ↦ 2 * i)
  have hs : s ⊆ Finset.range (2 * k + 1) := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
  rw [← Finset.sum_subset hs]
  · rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show 2 * k + 1 - 1 - 2 * i = 2 * (k - i) by have := Finset.mem_range.mp hi; omega]
  · intro j hj hjs
    have := Finset.mem_range.mp hj
    have hodd : (j + 0) % 2 = 1 := by
      by_contra hev
      exact hjs (Finset.mem_image.mpr ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩)
    rw [dyck_eq_zero_of_odd a j 0 hodd, zero_mul]

private def dyckWt {K : Type*} [CommRing K] (a : ℕ → K) (h : ℕ) : K := ∏ i ∈ Finset.range h, a i

private lemma dyckWt_zero {K : Type*} [CommRing K] (a : ℕ → K) : dyckWt a 0 = 1 := by simp [dyckWt]
private lemma dyckWt_succ {K : Type*} [CommRing K] (a : ℕ → K) (h : ℕ) :
    dyckWt a (h + 1) = dyckWt a h * a h := by simp [dyckWt, Finset.prod_range_succ]

private def dyckStep {K : Type*} [CommRing K] (a : ℕ → K) (u : ℕ → K) : ℕ → K
  | 0 => a 0 * u 1
  | h + 1 => u h + a (h + 1) * u (h + 2)

private def dyckInner {K : Type*} [CommRing K] (a : ℕ → K) (M : ℕ) (u v : ℕ → K) : K :=
  ∑ h ∈ Finset.range (M + 1), u h * v h * dyckWt a h

private lemma dyckInner_step {K : Type*} [CommRing K] (a : ℕ → K) (M : ℕ) (u v : ℕ → K)
    (hu : u (M + 1) = 0) :
    dyckInner a M (dyckStep a u) v =
      ∑ k ∈ Finset.range M, (u (k + 1) * v k + u k * v (k + 1)) * dyckWt a (k + 1) := by
  rw [dyckInner, Finset.sum_range_succ']
  simp only [dyckStep, dyckWt_zero, mul_one]
  have hsplit :
      ∑ k ∈ Finset.range M, (u k + a (k + 1) * u (k + 2)) * v (k + 1) * dyckWt a (k + 1) =
        (∑ k ∈ Finset.range M, u k * v (k + 1) * dyckWt a (k + 1)) +
        (∑ k ∈ Finset.range M, u (k + 2) * v (k + 1) * dyckWt a (k + 2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [dyckWt_succ a (k + 1)]; ring
  have hshift :
      (∑ k ∈ Finset.range M, u (k + 2) * v (k + 1) * dyckWt a (k + 2)) + a 0 * u 1 * v 0 =
        ∑ k ∈ Finset.range M, u (k + 1) * v k * dyckWt a (k + 1) := by
    have h1 := Finset.sum_range_succ' (fun k ↦ u (k + 1) * v k * dyckWt a (k + 1)) M
    have h2 := Finset.sum_range_succ (fun k ↦ u (k + 1) * v k * dyckWt a (k + 1)) M
    rw [dyckWt_succ a 0, dyckWt_zero, one_mul] at h1
    rw [hu, zero_mul, zero_mul, add_zero] at h2
    linear_combination h2 - h1
  rw [hsplit, add_assoc, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dyck_add_zero {K : Type*} [CommRing K] (a : ℕ → K) (M : ℕ) :
    ∀ q p : ℕ, p + q ≤ M → dyck a (p + q) 0 = dyckInner a M (dyck a p) (dyck a q)
  | 0, p, _ => by rw [Nat.add_zero, dyckInner, Finset.sum_range_succ']; simp [dyck, dyckWt_zero]
  | q + 1, p, hpq => by
      have hcomm : ∀ u v, dyckInner a M u v = dyckInner a M v u := fun u v ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
      have hstep_eq : ∀ n, dyck a (n + 1) = dyckStep a (dyck a n) := fun n ↦ by
        ext (_ | _) <;> rfl
      have hsym : dyckInner a M (dyck a p) (dyck a (q + 1)) =
          dyckInner a M (dyck a (p + 1)) (dyck a q) := by
        rw [hcomm (dyck a p), hstep_eq q, hstep_eq p,
          dyckInner_step a M (dyck a q) (dyck a p) (dyck_eq_zero_of_lt a q (M + 1) (by omega)),
          dyckInner_step a M (dyck a p) (dyck a q) (dyck_eq_zero_of_lt a p (M + 1) (by omega))]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsym, ← dyck_add_zero a M q (p + 1) (by omega), show p + 1 + q = p + (q + 1) by omega]

private abbrev P4 : Type := MvPolynomial (Fin 4) ℤ
private abbrev K4 : Type := FractionRing P4

private noncomputable def alphaP4 : P4 := -MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 3
private noncomputable def betaP4 : P4 :=
  MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 3 +
    MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 + 2 * MvPolynomial.X 2 * MvPolynomial.X 3

private noncomputable def qrtNumDen : ℕ → P4 × P4
  | 0 => (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2, 1)
  | 1 => (MvPolynomial.X 2, 1)
  | 2 => (MvPolynomial.X 3, MvPolynomial.X 2)
  | m + 3 =>
      ((alphaP4 * (qrtNumDen (m + 2)).1 + betaP4 * (qrtNumDen (m + 2)).2) *
          (qrtNumDen (m + 1)).2,
        (qrtNumDen (m + 1)).1 * (qrtNumDen (m + 2)).1)

private lemma aeval_qrtNumDen_base :
    ∀ m : ℕ, MvPolynomial.aeval (![0, 0, 1, 1] : Fin 4 → ℤ) (qrtNumDen m).1 = 1 ∧
      MvPolynomial.aeval (![0, 0, 1, 1] : Fin 4 → ℤ) (qrtNumDen m).2 = 1
  | 0 | 1 | 2 => by simp [qrtNumDen]
  | m + 3 => by
      obtain ⟨hn1, hd1⟩ := aeval_qrtNumDen_base (m + 1)
      obtain ⟨hn2, hd2⟩ := aeval_qrtNumDen_base (m + 2)
      have ha : MvPolynomial.aeval (![0, 0, 1, 1] : Fin 4 → ℤ) alphaP4 = -1 := by simp [alphaP4]
      have hb : MvPolynomial.aeval (![0, 0, 1, 1] : Fin 4 → ℤ) betaP4 = 2 := by simp [betaP4]
      simp only [qrtNumDen, map_mul, map_add, ha, hb, hn1, hd1, hn2, hd2]; decide

private lemma qrtNumDen_ne_zero (m : ℕ) :
    (algebraMap P4 K4 (qrtNumDen m).1 ≠ 0) ∧ (algebraMap P4 K4 (qrtNumDen m).2 ≠ 0) := by
  obtain ⟨h1, h2⟩ := aeval_qrtNumDen_base m
  have hinj := IsFractionRing.injective P4 K4
  refine ⟨fun hc1 ↦ (zero_ne_one : (0 : ℤ) ≠ 1) ?_, fun hc2 ↦ (zero_ne_one : (0 : ℤ) ≠ 1) ?_⟩
  · have hz : (qrtNumDen m).1 = 0 := hinj (by simpa using hc1)
    rwa [hz, map_zero] at h1
  · have hz : (qrtNumDen m).2 = 0 := hinj (by simpa using hc2)
    rwa [hz, map_zero] at h2

private noncomputable def wK4 (m : ℕ) : K4 :=
  algebraMap P4 K4 (qrtNumDen m).1 / algebraMap P4 K4 (qrtNumDen m).2

private noncomputable def k1K4 : K4 := algebraMap P4 K4 (MvPolynomial.X 0)
private noncomputable def k2K4 : K4 := algebraMap P4 K4 (MvPolynomial.X 1)
private noncomputable def s1K4 : K4 := algebraMap P4 K4 (MvPolynomial.X 2)
private noncomputable def s2K4 : K4 := algebraMap P4 K4 (MvPolynomial.X 3)
private noncomputable def alphaK4 : K4 := algebraMap P4 K4 alphaP4
private noncomputable def betaK4 : K4 := algebraMap P4 K4 betaP4
private noncomputable def JK4 : K4 := k1K4 + 2 * s1K4

private lemma alphaK4_eq : alphaK4 = -k2K4 * s1K4 - s2K4 := by
  simp [alphaK4, alphaP4, k2K4, s1K4, s2K4]

private lemma betaK4_eq :
    betaK4 = k2K4 * s2K4 + k1K4 * s2K4 + k2K4 * s1K4 ^ 2 + 2 * s1K4 * s2K4 := by
  simp [betaK4, betaP4, k1K4, k2K4, s1K4, s2K4, map_ofNat]

private lemma wK4_ne_zero (m : ℕ) : wK4 m ≠ 0 :=
  div_ne_zero (qrtNumDen_ne_zero m).1 (qrtNumDen_ne_zero m).2

private lemma wK4_zero : wK4 0 = k1K4 + k2K4 + s1K4 := by simp [wK4, qrtNumDen, k1K4, k2K4, s1K4]
private lemma wK4_one : wK4 1 = s1K4 := by simp [wK4, qrtNumDen, s1K4]
private lemma wK4_two : wK4 2 = s2K4 / s1K4 := by simp [wK4, qrtNumDen, s1K4, s2K4]

private lemma wK4_rec (m : ℕ) :
    wK4 m * wK4 (m + 1) * wK4 (m + 2) = alphaK4 * wK4 (m + 1) + betaK4 := by
  cases m with
  | zero =>
      have hs1 : s1K4 ≠ 0 := by rw [← wK4_one]; exact wK4_ne_zero 1
      rw [wK4_zero, wK4_one, wK4_two, alphaK4_eq, betaK4_eq]; field_simp; ring
  | succ d =>
      obtain ⟨hn1, hd1⟩ := qrtNumDen_ne_zero (d + 1)
      obtain ⟨hn2, hd2⟩ := qrtNumDen_ne_zero (d + 2)
      simp only [wK4, qrtNumDen, map_mul, map_add, alphaK4, betaK4]; field_simp

private lemma wK4_biquad :
    ∀ m : ℕ, wK4 m * wK4 (m + 1) * (wK4 m + wK4 (m + 1) - JK4) +
      alphaK4 * (wK4 m + wK4 (m + 1)) + betaK4 = 0
  | 0 => by rw [wK4_zero, wK4_one, JK4, alphaK4_eq, betaK4_eq]; ring
  | m + 1 => by
      have hrec := wK4_rec m
      have hfac1 : wK4 m * wK4 (m + 1) * (wK4 m + wK4 (m + 1) - JK4) +
            alphaK4 * (wK4 m + wK4 (m + 1)) + betaK4 =
          wK4 m * (wK4 (m + 1) * (wK4 m + wK4 (m + 1) + wK4 (m + 2) - JK4) + alphaK4) := by
        linear_combination -hrec
      have hphi : wK4 (m + 1) * (wK4 m + wK4 (m + 1) + wK4 (m + 2) - JK4) + alphaK4 = 0 :=
        (mul_eq_zero.mp (hfac1.symm.trans (wK4_biquad m))).resolve_left (wK4_ne_zero m)
      calc wK4 (m + 1) * wK4 (m + 2) * (wK4 (m + 1) + wK4 (m + 2) - JK4) +
            alphaK4 * (wK4 (m + 1) + wK4 (m + 2)) + betaK4
          = wK4 (m + 2) *
              (wK4 (m + 1) * (wK4 m + wK4 (m + 1) + wK4 (m + 2) - JK4) + alphaK4) := by
              linear_combination -hrec
        _ = 0 := by rw [hphi, mul_zero]

private lemma wK4_phi (m : ℕ) :
    wK4 (m + 1) * (wK4 m + wK4 (m + 1) + wK4 (m + 2) - JK4) + alphaK4 = 0 := by
  have hfac : wK4 m * wK4 (m + 1) * (wK4 m + wK4 (m + 1) - JK4) +
        alphaK4 * (wK4 m + wK4 (m + 1)) + betaK4 =
      wK4 m * (wK4 (m + 1) * (wK4 m + wK4 (m + 1) + wK4 (m + 2) - JK4) + alphaK4) := by
    linear_combination -(wK4_rec m)
  exact (mul_eq_zero.mp (hfac.symm.trans (wK4_biquad m))).resolve_left (wK4_ne_zero m)

private noncomputable def smK4 (r : ℕ) : ℕ → K4
  | 0 => 0
  | j + 1 => wK4 r * dyck (fun i ↦ wK4 (r + 1 + i)) (2 * j) 0

private lemma smK4_conv (r k : ℕ) :
    smK4 r (k + 2) = ∑ i ∈ Finset.range (k + 1), smK4 r (i + 1) * smK4 (r + 1) (k - i + 1) := by
  change wK4 r * dyck (fun i ↦ wK4 (r + 1 + i)) (2 * (k + 1)) 0 = _
  rw [dyck_even_return (fun i ↦ wK4 (r + 1 + i)) k]
  simp only [Nat.add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun t ↦ wK4 (r + 1 + (t + 1))) = (fun t ↦ wK4 (r + 1 + 1 + t)) by
    ext t; congr 1; omega]
  simp only [smK4]; ring

private noncomputable def smSeries (r : ℕ) : PowerSeries K4 := PowerSeries.mk (smK4 r)
private noncomputable def smShiftSeries (r : ℕ) : PowerSeries K4 :=
  PowerSeries.mk (fun j ↦ smK4 r (j + 1))

private lemma smSeries_eq_X_mul (r : ℕ) : smSeries r = PowerSeries.X * smShiftSeries r := by
  ext (_ | _) <;> simp [smSeries, smShiftSeries, smK4]

private lemma smSeries_mul_succ (r : ℕ) :
    smSeries r * smSeries (r + 1) = smSeries r - PowerSeries.C (wK4 r) * PowerSeries.X := by
  ext n
  match n with
  | 0 => simp [smSeries, smK4]
  | 1 =>
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (smSeries r) * PowerSeries.coeff j (smSeries (r + 1))),
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp [smSeries, smK4, dyck]
  | k + 2 =>
      have hc : PowerSeries.coeff (k + 2) (PowerSeries.C (wK4 r) * PowerSeries.X) = 0 := by
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]; simp
      rw [map_sub, hc, sub_zero, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i (smSeries r) * PowerSeries.coeff j (smSeries (r + 1))),
        Finset.sum_range_succ', Finset.sum_range_succ]
      have hz : k + 2 - (k + 1 + 1) = 0 := by omega
      simp only [smSeries, PowerSeries.coeff_mk, hz, show smK4 r 0 = 0 from rfl,
        show smK4 (r + 1) 0 = 0 from rfl, zero_mul, mul_zero, add_zero]
      have hsub : ∀ i ∈ Finset.range (k + 1),
          smK4 r (i + 1) * smK4 (r + 1) (k + 2 - (i + 1)) =
            smK4 r (i + 1) * smK4 (r + 1) (k - i + 1) := fun i hi ↦ by
        rw [show k + 2 - (i + 1) = k - i + 1 by have := Finset.mem_range.mp hi; omega]
      rw [Finset.sum_congr rfl hsub, ← smK4_conv]

private noncomputable def quadRem (r : ℕ) : PowerSeries K4 :=
  (1 + PowerSeries.C (wK4 r + wK4 (r + 1) - JK4) * PowerSeries.X) * smSeries (r + 1) ^ 2 -
    (1 - PowerSeries.C (JK4 - 2 * wK4 (r + 1)) * PowerSeries.X) * smSeries (r + 1) +
    PowerSeries.C (wK4 (r + 1)) * PowerSeries.X +
    PowerSeries.C (wK4 (r + 1) * wK4 (r + 2) - (JK4 - 2 * wK4 (r + 1)) * wK4 (r + 1) -
      wK4 (r + 1) ^ 2) * PowerSeries.X ^ 2

private lemma quadRem_step (r : ℕ) :
    PowerSeries.C (wK4 (r + 1)) * quadRem r =
      PowerSeries.X * (smShiftSeries (r + 1) ^ 2 * quadRem (r + 1)) := by
  apply PowerSeries.X_mul_cancel
  have hmul : smSeries (r + 1) * smSeries (r + 2) =
      smSeries (r + 1) - PowerSeries.C (wK4 (r + 1)) * PowerSeries.X := smSeries_mul_succ (r + 1)
  have hphi1 := congrArg (PowerSeries.C (R := K4)) (wK4_phi r)
  have hphi2 := congrArg (PowerSeries.C (R := K4)) (wK4_phi (r + 1))
  have n2 : r + 1 + 1 = r + 2 := rfl
  have n3 : r + 1 + 2 = r + 3 := rfl
  simp only [n2, n3, map_add, map_sub, map_mul, map_zero] at hphi1 hphi2
  have hquad : smSeries (r + 1) ^ 2 * quadRem (r + 1) =
      PowerSeries.X * (PowerSeries.C (wK4 (r + 1)) * quadRem r) := by
    simp only [quadRem, n2, n3, map_add, map_sub, map_mul, map_pow, map_ofNat]
    have hsq : smSeries (r + 1) ^ 2 * smSeries (r + 2) ^ 2 =
        (smSeries (r + 1) - PowerSeries.C (wK4 (r + 1)) * PowerSeries.X) ^ 2 := by
      rw [← mul_pow, hmul]
    have hlin : smSeries (r + 1) ^ 2 * smSeries (r + 2) =
        smSeries (r + 1) * (smSeries (r + 1) - PowerSeries.C (wK4 (r + 1)) * PowerSeries.X) := by
      rw [sq, mul_assoc, hmul]
    linear_combination
      (1 + (PowerSeries.C (wK4 (r + 1)) + PowerSeries.C (wK4 (r + 2)) - PowerSeries.C JK4) *
        PowerSeries.X) * hsq -
      (1 - (PowerSeries.C JK4 - 2 * PowerSeries.C (wK4 (r + 2))) * PowerSeries.X) * hlin +
      PowerSeries.X ^ 2 * smSeries (r + 1) ^ 2 * (hphi2 - hphi1)
  calc PowerSeries.X * (PowerSeries.C (wK4 (r + 1)) * quadRem r)
      = smSeries (r + 1) ^ 2 * quadRem (r + 1) := hquad.symm
    _ = (PowerSeries.X * smShiftSeries (r + 1)) ^ 2 * quadRem (r + 1) := by
          rw [← smSeries_eq_X_mul]
    _ = PowerSeries.X * (PowerSeries.X * (smShiftSeries (r + 1) ^ 2 * quadRem (r + 1))) := by ring

private lemma coeff_quadRem_eq_zero (n : ℕ) :
    ∀ r : ℕ, PowerSeries.coeff n (quadRem r) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro r
    have hstep := congrArg (PowerSeries.coeff m) (quadRem_step r)
    rw [PowerSeries.coeff_C_mul] at hstep
    have hrhs : PowerSeries.coeff m
        (PowerSeries.X * (smShiftSeries (r + 1) ^ 2 * quadRem (r + 1))) = 0 := by
      cases m with
      | zero => simp
      | succ d =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [ih p.2 (by have := Finset.mem_antidiagonal.mp hp; omega) (r + 1), mul_zero]
    rw [hrhs] at hstep
    exact (mul_eq_zero.mp hstep).resolve_left (wK4_ne_zero (r + 1))

private lemma coeff_smSeries_sq (r m : ℕ) :
    PowerSeries.coeff (m + 1) (smSeries r ^ 2) =
      ∑ i ∈ Finset.range m, smK4 r (i + 1) * smK4 r (m - i) := by
  rw [sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (smSeries r) * PowerSeries.coeff j (smSeries r)),
    Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [smSeries, PowerSeries.coeff_mk, show smK4 r 0 = 0 from rfl,
    show m + 1 - (m + 1) = 0 by omega, zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [show m + 1 - (i + 1) = m - i by have := Finset.mem_range.mp hi; omega]

private lemma smK4_one_eq_hMoment (j : ℕ) :
    smK4 1 j = hMoment k1K4 k2K4 s1K4 s2K4 j := by
  induction j using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => simp [smK4, hMoment]
    | 1 => simp [smK4, dyck, wK4_one, hMoment]
    | 2 =>
        have hs1 : s1K4 ≠ 0 := by rw [← wK4_one]; exact wK4_ne_zero 1
        simp [smK4, dyck, wK4_one, wK4_two, hMoment, mul_div_cancel₀ _ hs1]
    | d + 3 =>
        have hq := coeff_quadRem_eq_zero (d + 3) 0
        dsimp only [quadRem] at hq
        simp only [Nat.zero_add] at hq
        have hcX2 : PowerSeries.coeff (d + 3)
            (PowerSeries.C (wK4 1 * wK4 2 - (JK4 - 2 * wK4 1) * wK4 1 - wK4 1 ^ 2) *
              PowerSeries.X ^ 2) = 0 := by
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; simp
        have hcX1 : PowerSeries.coeff (d + 3) (PowerSeries.C (wK4 1) * PowerSeries.X) = 0 := by
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]; simp
        let cf := PowerSeries.coeff (R := K4) (d + 3)
        rw [map_add cf, hcX2, add_zero, map_add cf, hcX1, add_zero, map_sub cf,
          add_mul, one_mul, sub_mul, one_mul, map_add cf, map_sub cf] at hq
        have ht1 : cf (PowerSeries.C (wK4 0 + wK4 1 - JK4) * PowerSeries.X * smSeries 1 ^ 2) =
            (wK4 0 + wK4 1 - JK4) *
              ∑ i ∈ Finset.range (d + 1), smK4 1 (i + 1) * smK4 1 (d + 1 - i) := by
          rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
            coeff_smSeries_sq 1 (d + 1)]
        have ht2 : cf (PowerSeries.C (JK4 - 2 * wK4 1) * PowerSeries.X * smSeries 1) =
            (JK4 - 2 * wK4 1) * smK4 1 (d + 2) := by
          rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]; simp [smSeries]
        rw [ht1, ht2, show cf (smSeries 1 ^ 2) = _ from coeff_smSeries_sq 1 (d + 2)] at hq
        simp only [cf, smSeries, PowerSeries.coeff_mk] at hq
        have hk1 : JK4 - 2 * wK4 1 = k1K4 := by rw [JK4, wK4_one]; ring
        have hk2 : wK4 0 + wK4 1 - JK4 = k2K4 := by rw [wK4_zero, wK4_one, JK4]; ring
        rw [hk1, hk2] at hq
        have hrec : smK4 1 (d + 3) = k1K4 * smK4 1 (d + 2) +
            (∑ i ∈ Finset.range (d + 2), smK4 1 (i + 1) * smK4 1 (d + 2 - i)) +
            k2K4 * (∑ i ∈ Finset.range (d + 1), smK4 1 (i + 1) * smK4 1 (d + 1 - i)) := by
          linear_combination -hq
        rw [hrec, hMoment_add_three]
        congr 2
        · exact congrArg (k1K4 * ·) (ih (d + 2) (by omega))
        · exact Finset.sum_congr rfl fun i hi ↦ by
            have := Finset.mem_range.mp hi
            rw [ih (i + 1) (by omega), ih (d + 2 - i) (by omega)]
        · exact Finset.sum_congr rfl fun i hi ↦ by
            have := Finset.mem_range.mp hi
            rw [ih (i + 1) (by omega), ih (d + 1 - i) (by omega)]

private noncomputable def prodWK4 (r : ℕ) : K4 := wK4 1 * dyckWt (fun i ↦ wK4 (2 + i)) r

private lemma prodWK4_zero : prodWK4 0 = wK4 1 := by simp [prodWK4, dyckWt_zero]
private lemma prodWK4_succ (r : ℕ) : prodWK4 (r + 1) = prodWK4 r * wK4 (r + 2) := by
  rw [prodWK4, dyckWt_succ, prodWK4, show 2 + r = r + 2 by omega]; ring

private lemma prodWK4_ne_zero : ∀ r : ℕ, prodWK4 r ≠ 0
  | 0 => by rw [prodWK4_zero]; exact wK4_ne_zero 1
  | r + 1 => by rw [prodWK4_succ]; exact mul_ne_zero (prodWK4_ne_zero r) (wK4_ne_zero (r + 2))

private lemma det_hankelMatrix_K4 (k b : ℕ) (hb : b ≤ 1) :
    (NumberWall.hankelMatrix (hMoment k1K4 k2K4 s1K4 s2K4) k (b + 1)).det =
      ∏ t ∈ Finset.range k, prodWK4 (2 * t + b) := by
  let a1 : ℕ → K4 := fun i ↦ wK4 (2 + i)
  let L : Matrix (Fin k) (Fin k) K4 := Matrix.of fun p t ↦ dyck a1 (2 * p.1 + b) (2 * t.1 + b)
  let d : Fin k → K4 := fun t ↦ prodWK4 (2 * t.1 + b)
  have hH : NumberWall.hankelMatrix (hMoment k1K4 k2K4 s1K4 s2K4) k (b + 1) =
      L * Matrix.diagonal d * L.transpose := by
    ext p q
    rw [NumberWall.hankelMatrix_apply, ← smK4_one_eq_hMoment,
      show b + 1 + p.1 + q.1 = (p.1 + q.1 + b) + 1 by omega]
    change wK4 1 * dyck a1 (2 * (p.1 + q.1 + b)) 0 = _
    rw [show 2 * (p.1 + q.1 + b) = (2 * p.1 + b) + (2 * q.1 + b) by omega,
      dyck_add_zero a1 (4 * k + 2) (2 * q.1 + b) (2 * p.1 + b) (by omega),
      dyckInner, Finset.mul_sum, Matrix.mul_apply]
    have hmuld : ∀ t : Fin k, (L * Matrix.diagonal d) p t = L p t * d t := fun t ↦ by
      rw [Matrix.mul_diagonal]
    simp only [hmuld, Matrix.transpose_apply, Matrix.of_apply, L, d]
    symm
    let s := Finset.univ.image (fun t : Fin k ↦ 2 * t.1 + b)
    have hs : s ⊆ Finset.range (4 * k + 3) := fun x hx ↦ by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hs, Finset.sum_image (fun t₁ _ t₂ _ h ↦ Fin.ext (by omega))]
    · refine Finset.sum_congr rfl fun t _ ↦ by simp only [prodWK4]; ring
    · intro h hh hnot
      have hh' : h < 4 * k + 3 := Finset.mem_range.mp hh
      by_cases hpar : ((2 * p.1 + b) + h) % 2 = 1
      · rw [dyck_eq_zero_of_odd a1 (2 * p.1 + b) h hpar]; ring
      · have hge : 2 * p.1 + b < h := by
          by_contra hle
          have hp_lt : p.1 < k := p.2
          have hbh : b ≤ h := by omega
          have hlt_k : (h - b) / 2 < k := by omega
          have heq_h : 2 * ((h - b) / 2) + b = h := by omega
          exact hnot (Finset.mem_image.mpr ⟨⟨(h - b) / 2, hlt_k⟩, Finset.mem_univ _, heq_h⟩)
        rw [dyck_eq_zero_of_lt a1 (2 * p.1 + b) h hge]; ring
  have hL_low : L.IsLowerTriangular := fun p t hpt ↦ by
    have hlt : p.1 < t.1 := hpt
    exact dyck_eq_zero_of_lt a1 (2 * p.1 + b) (2 * t.1 + b) (by omega)
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_low]
    exact Finset.prod_eq_one fun p _ ↦ dyck_diag a1 (2 * p.1 + b)
  rw [hH, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one,
    Matrix.det_diagonal]
  exact Fin.prod_univ_eq_prod_range (fun t ↦ prodWK4 (2 * t + b)) k

private lemma hDelta_K4_odd (k : ℕ) :
    hDelta k1K4 k2K4 s1K4 s2K4 (2 * (k : ℤ) - 1) = ∏ t ∈ Finset.range k, prodWK4 (2 * t) := by
  cases k with
  | zero => simp [hDelta]
  | succ d =>
      have hp : ¬ (2 * ((d + 1 : ℕ) : ℤ) - 1 ≤ 0) := by omega
      have hm : ¬ ((2 * ((d + 1 : ℕ) : ℤ) - 1) % 2 = 0) := by omega
      have hs : ((2 * ((d + 1 : ℕ) : ℤ) - 1).toNat + 1) / 2 = d + 1 := by omega
      simp only [hDelta, hp, hm, ite_false]
      rw [hs, det_hankelMatrix_K4 (d + 1) 0 (by omega)]
      simp only [add_zero]

private lemma hDelta_K4_even (k : ℕ) :
    hDelta k1K4 k2K4 s1K4 s2K4 (2 * (k : ℤ)) = ∏ t ∈ Finset.range k, prodWK4 (2 * t + 1) := by
  cases k with
  | zero => simp [hDelta]
  | succ d =>
      have hp : ¬ (2 * ((d + 1 : ℕ) : ℤ) ≤ 0) := by omega
      have hm : (2 * ((d + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
      have hs : ((2 * ((d + 1 : ℕ) : ℤ)).toNat + 1) / 2 = d + 1 := by omega
      simp only [hDelta, hp, hm, ite_false, ite_true]
      rw [hs, det_hankelMatrix_K4 (d + 1) 1 (by omega)]

private lemma hDelta_K4_step (n : ℕ) :
    hDelta k1K4 k2K4 s1K4 s2K4 ((n : ℤ) + 1) =
      hDelta k1K4 k2K4 s1K4 s2K4 ((n : ℤ) - 1) * prodWK4 n := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show ((2 * k : ℕ) : ℤ) + 1 = 2 * ((k + 1 : ℕ) : ℤ) - 1 by push_cast; ring,
        show ((2 * k : ℕ) : ℤ) - 1 = 2 * (k : ℤ) - 1 by push_cast; ring,
        hDelta_K4_odd (k + 1), hDelta_K4_odd k, Finset.prod_range_succ]
  · rw [show ((2 * k + 1 : ℕ) : ℤ) + 1 = 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((2 * k + 1 : ℕ) : ℤ) - 1 = 2 * (k : ℤ) by push_cast; ring,
        hDelta_K4_even (k + 1), hDelta_K4_even k, Finset.prod_range_succ]

private lemma hDelta_K4_ne_zero (z : ℤ) : hDelta k1K4 k2K4 s1K4 s2K4 z ≠ 0 := by
  by_cases hz : z ≤ 0
  · simp [hDelta, hz]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = (n : ℤ) + 1 := ⟨(z - 1).toNat, by omega⟩
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      rw [hDelta_K4_step m]
      refine mul_ne_zero ?_ (prodWK4_ne_zero m)
      by_cases hm : (m : ℤ) - 1 ≤ 0
      · simp [hDelta, hm]
      · rw [show (m : ℤ) - 1 = ((m - 2 : ℕ) : ℤ) + 1 by omega]
        exact ih (m - 2) (by omega) (by omega)

private lemma hDelta_K4_ratio (m : ℕ) :
    wK4 (m + 1) =
      hDelta k1K4 k2K4 s1K4 s2K4 ((m : ℤ) - 2) * hDelta k1K4 k2K4 s1K4 s2K4 ((m : ℤ) + 1) /
        (hDelta k1K4 k2K4 s1K4 s2K4 (m : ℤ) * hDelta k1K4 k2K4 s1K4 s2K4 ((m : ℤ) - 1)) := by
  have hd1 := hDelta_K4_ne_zero (m : ℤ)
  have hd2 := hDelta_K4_ne_zero ((m : ℤ) - 1)
  rw [eq_div_iff (mul_ne_zero hd1 hd2)]
  cases m with
  | zero =>
      have hp1 := hDelta_K4_step 0
      have hm2 : hDelta k1K4 k2K4 s1K4 s2K4 (((0 : ℕ) : ℤ) - 2) = 1 := by simp [hDelta]
      have hm1 : hDelta k1K4 k2K4 s1K4 s2K4 (((0 : ℕ) : ℤ) - 1) = 1 := by simp [hDelta]
      have hm0 : hDelta k1K4 k2K4 s1K4 s2K4 ((0 : ℕ) : ℤ) = 1 := by simp [hDelta]
      rw [hp1, hm2, hm1, hm0, prodWK4_zero]; ring
  | succ d =>
      have hs1 := hDelta_K4_step d
      have hs2 := hDelta_K4_step (d + 1)
      rw [prodWK4_succ] at hs2
      rw [hs2, show ((d + 1 : ℕ) : ℤ) - 2 = (d : ℤ) - 1 by push_cast; ring,
          show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by push_cast; ring,
          show ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 by push_cast; ring, hs1]
      ring

private lemma hDelta_somos5_universal {S : Type*} [CommRing S] (k1 k2 s1 s2 : S) (n : ℕ) :
    hDelta k1 k2 s1 s2 ((n : ℤ) + 3) * hDelta k1 k2 s1 s2 ((n : ℤ) - 2) =
      (-k2 * s1 - s2) * hDelta k1 k2 s1 s2 ((n : ℤ) + 2) *
          hDelta k1 k2 s1 s2 ((n : ℤ) - 1) +
        (k2 * s2 + k1 * s2 + k2 * s1 ^ 2 + 2 * s1 * s2) *
          hDelta k1 k2 s1 s2 ((n : ℤ) + 1) * hDelta k1 k2 s1 s2 (n : ℤ) := by
  have hK4 :
      hDelta k1K4 k2K4 s1K4 s2K4 ((n : ℤ) + 3) * hDelta k1K4 k2K4 s1K4 s2K4 ((n : ℤ) - 2) =
        alphaK4 * hDelta k1K4 k2K4 s1K4 s2K4 ((n : ℤ) + 2) *
            hDelta k1K4 k2K4 s1K4 s2K4 ((n : ℤ) - 1) +
          betaK4 * hDelta k1K4 k2K4 s1K4 s2K4 ((n : ℤ) + 1) *
            hDelta k1K4 k2K4 s1K4 s2K4 (n : ℤ) := by
    have hw := wK4_rec (n + 1)
    rw [hDelta_K4_ratio n, hDelta_K4_ratio (n + 1), hDelta_K4_ratio (n + 2)] at hw
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring,
      show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring,
      show (n : ℤ) + 1 - 1 = (n : ℤ) by ring,
      show (n : ℤ) + 2 - 2 = (n : ℤ) by ring,
      show (n : ℤ) + 2 + 1 = (n : ℤ) + 3 by ring,
      show (n : ℤ) + 2 - 1 = (n : ℤ) + 1 by ring] at hw
    have nz1 := hDelta_K4_ne_zero ((n : ℤ) - 1)
    have nz0 := hDelta_K4_ne_zero (n : ℤ)
    have nzp1 := hDelta_K4_ne_zero ((n : ℤ) + 1)
    have nzp2 := hDelta_K4_ne_zero ((n : ℤ) + 2)
    field_simp at hw
    linear_combination hw
  rw [alphaK4_eq, betaK4_eq] at hK4
  let X0 : P4 := MvPolynomial.X 0
  let X1 : P4 := MvPolynomial.X 1
  let X2 : P4 := MvPolynomial.X 2
  let X3 : P4 := MvPolynomial.X 3
  have hP4 :
      hDelta X0 X1 X2 X3 ((n : ℤ) + 3) * hDelta X0 X1 X2 X3 ((n : ℤ) - 2) =
        (-X1 * X2 - X3) * hDelta X0 X1 X2 X3 ((n : ℤ) + 2) * hDelta X0 X1 X2 X3 ((n : ℤ) - 1) +
          (X1 * X3 + X0 * X3 + X1 * X2 ^ 2 + 2 * X2 * X3) *
            hDelta X0 X1 X2 X3 ((n : ℤ) + 1) * hDelta X0 X1 X2 X3 (n : ℤ) := by
    apply IsFractionRing.injective P4 K4
    simpa only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat,
      map_hDelta (algebraMap P4 K4), k1K4, k2K4, s1K4, s2K4, X0, X1, X2, X3] using hK4
  let φ : P4 →+* S := (MvPolynomial.aeval ![k1, k2, s1, s2]).toRingHom
  have hφ := congrArg φ hP4
  have hX0 : φ X0 = k1 := by simp [φ, X0]
  have hX1 : φ X1 = k2 := by simp [φ, X1]
  have hX2 : φ X2 = s1 := by simp [φ, X2]
  have hX3 : φ X3 = s2 := by simp [φ, X3]
  simpa only [map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat,
    map_hDelta φ, hX0, hX1, hX2, hX3] using hφ

private noncomputable def somos5Pos {S : Type*} [CommRing S] (α β : S) (u : Fin 5 → Sˣ) :
    ℕ → S
  | 0 => u 0
  | n + 1 =>
      let u0 := (u 0 : S); let u1 := (u 1 : S); let u2 := (u 2 : S)
      let u3 := (u 3 : S); let u4 := (u 4 : S)
      let u0i := (((u 0)⁻¹ : Sˣ) : S); let u1i := (((u 1)⁻¹ : Sˣ) : S)
      let u2i := (((u 2)⁻¹ : Sˣ) : S); let u3i := (((u 3)⁻¹ : Sˣ) : S)
      let u4i := (((u 4)⁻¹ : Sˣ) : S)
      let w0 := u0 * u3 * u1i * u2i
      let w1 := u1 * u4 * u2i * u3i
      let w0i := u1 * u2 * u0i * u3i
      let w1i := u2 * u3 * u1i * u4i
      let k2 := -(α * (w0i + w1i) + β * w0i * w1i)
      let k1 := w0 - w1 - k2
      let sc := if (n + 1) % 2 = 0 then u1 * u2 * u3i * (u3 * u1i) ^ ((n + 1) / 2)
                else u1 * (u3 * u1i) ^ ((n + 1) / 2)
      sc * hDelta k1 k2 w1 ((α * w1 + β) * w0i) ((n + 1 : ℕ) - 3 : ℤ)

private lemma somos5Pos_init {S : Type*} [CommRing S] (α β : S) (u : Fin 5 → Sˣ) :
    (somos5Pos α β u 0 = u 0) ∧ (somos5Pos α β u 1 = u 1) ∧ (somos5Pos α β u 2 = u 2) ∧
    (somos5Pos α β u 3 = u 3) ∧ (somos5Pos α β u 4 = u 4) := by
  have hd_le : ∀ (k1 k2 s1 s2 : S) (z : ℤ), z ≤ 0 → hDelta k1 k2 s1 s2 z = 1 :=
    fun _ _ _ _ _ hz ↦ by simp [hDelta, hz]
  have hd_1 : ∀ k1 k2 s1 s2 : S, hDelta k1 k2 s1 s2 1 = s1 := fun _ _ _ _ ↦ by
    simp [hDelta, NumberWall.hankelMatrix_apply, hMoment]
  have hu1 : (u 1 : S) * (((u 1)⁻¹ : Sˣ) : S) = 1 := (u 1).mul_inv
  have hu2 : (u 2 : S) * (((u 2)⁻¹ : Sˣ) : S) = 1 := (u 2).mul_inv
  have hu3 : (u 3 : S) * (((u 3)⁻¹ : Sˣ) : S) = 1 := (u 3).mul_inv
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [somos5Pos, hd_le _ _ _ _ _ (by omega)]; simp
  · rw [somos5Pos, hd_le _ _ _ _ _ (by omega)]
    simp only [Nat.reduceAdd, Nat.reduceMod, ite_true, Nat.reduceDiv, pow_one, mul_one]
    linear_combination (u 2 : S) * (u 3 : S) * (((u 3)⁻¹ : Sˣ) : S) * hu1 + (u 2 : S) * hu3
  · rw [somos5Pos, hd_le _ _ _ _ _ (by omega)]
    simp only [Nat.reduceAdd, Nat.reduceMod, one_ne_zero, ite_false, Nat.reduceDiv, pow_one,
      mul_one]
    linear_combination (u 3 : S) * hu1
  · rw [somos5Pos, show ((3 + 1 : ℕ) - 3 : ℤ) = 1 by omega, hd_1]
    simp only [Nat.reduceAdd, Nat.reduceMod, ite_true, Nat.reduceDiv]
    linear_combination
      (u 4 : S) * (((u 1 : S) * (((u 1)⁻¹ : Sˣ) : S) + 1) *
        ((u 2 : S) * (((u 2)⁻¹ : Sˣ) : S)) * ((u 3 : S) * (((u 3)⁻¹ : Sˣ) : S)) ^ 2) * hu1 +
      (u 4 : S) * ((u 3 : S) * (((u 3)⁻¹ : Sˣ) : S)) ^ 2 * hu2 +
      (u 4 : S) * ((u 3 : S) * (((u 3)⁻¹ : Sˣ) : S) + 1) * hu3

private lemma somos5Pos_step {S : Type*} [CommRing S] (α β : S) (u : Fin 5 → Sˣ) (n : ℕ) :
    somos5Pos α β u n * somos5Pos α β u (n + 5) =
      α * somos5Pos α β u (n + 1) * somos5Pos α β u (n + 4) +
        β * somos5Pos α β u (n + 2) * somos5Pos α β u (n + 3) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := somos5Pos_init α β u
  have hu0 : (u 0 : S) * (((u 0)⁻¹ : Sˣ) : S) = 1 := (u 0).mul_inv
  have hu1 : (u 1 : S) * (((u 1)⁻¹ : Sˣ) : S) = 1 := (u 1).mul_inv
  have hu2 : (u 2 : S) * (((u 2)⁻¹ : Sˣ) : S) = 1 := (u 2).mul_inv
  have hu3 : (u 3 : S) * (((u 3)⁻¹ : Sˣ) : S) = 1 := (u 3).mul_inv
  have hu4 : (u 4 : S) * (((u 4)⁻¹ : Sˣ) : S) = 1 := (u 4).mul_inv
  cases n with
  | zero =>
      rw [h0, h1, h2, h3, h4]
      have hd_2 : ∀ k1 k2 s1 s2 : S, hDelta k1 k2 s1 s2 2 = s2 := fun _ _ _ _ ↦ by
        simp [hDelta, NumberWall.hankelMatrix_apply, hMoment]
      rw [Nat.zero_add, somos5Pos, show ((4 + 1 : ℕ) - 3 : ℤ) = 2 by omega, hd_2]
      calc (u 0 : S) * ((u 1 : S) * ((u 3 : S) * (((u 1)⁻¹ : Sˣ) : S)) ^ 2 *
            ((α * ((u 1 : S) * (u 4 : S) * (((u 2)⁻¹ : Sˣ) : S) * (((u 3)⁻¹ : Sˣ) : S)) + β) *
              ((u 1 : S) * (u 2 : S) * (((u 0)⁻¹ : Sˣ) : S) * (((u 3)⁻¹ : Sˣ) : S))))
          = (α * (u 1 : S) * (u 4 : S) * ((u 2 : S) * (((u 2)⁻¹ : Sˣ) : S)) *
                ((u 3 : S) * (((u 3)⁻¹ : Sˣ) : S)) + β * (u 2 : S) * (u 3 : S)) *
              ((u 0 : S) * (((u 0)⁻¹ : Sˣ) : S)) *
              ((u 1 : S) * (((u 1)⁻¹ : Sˣ) : S)) ^ 2 *
              ((u 3 : S) * (((u 3)⁻¹ : Sˣ) : S)) := by ring
        _ = α * u 1 * u 4 + β * u 2 * u 3 := by rw [hu0, hu1, hu2, hu3]; ring
  | succ m =>
      let w0 := (u 0 : S) * u 3 * ((u 1)⁻¹ : Sˣ) * ((u 2)⁻¹ : Sˣ)
      let w1 := (u 1 : S) * u 4 * ((u 2)⁻¹ : Sˣ) * ((u 3)⁻¹ : Sˣ)
      let w0i := (u 1 : S) * u 2 * ((u 0)⁻¹ : Sˣ) * ((u 3)⁻¹ : Sˣ)
      let w1i := (u 2 : S) * u 3 * ((u 1)⁻¹ : Sˣ) * ((u 4)⁻¹ : Sˣ)
      let k2 := -(α * (w0i + w1i) + β * w0i * w1i)
      let k1 := w0 - w1 - k2
      let s2 := (α * w1 + β) * w0i
      have hw0 : w0 * w0i = 1 := by
        dsimp only [w0, w0i]
        calc (u 0 : S) * u 3 * ((u 1)⁻¹ : Sˣ) * ((u 2)⁻¹ : Sˣ) *
              ((u 1 : S) * u 2 * ((u 0)⁻¹ : Sˣ) * ((u 3)⁻¹ : Sˣ))
            = ((u 0 : S) * ((u 0)⁻¹ : Sˣ)) * ((u 1 : S) * ((u 1)⁻¹ : Sˣ)) *
              ((u 2 : S) * ((u 2)⁻¹ : Sˣ)) * ((u 3 : S) * ((u 3)⁻¹ : Sˣ)) := by ring
          _ = 1 := by rw [hu0, hu1, hu2, hu3]; ring
      have hw1 : w1 * w1i = 1 := by
        dsimp only [w1, w1i]
        calc (u 1 : S) * u 4 * ((u 2)⁻¹ : Sˣ) * ((u 3)⁻¹ : Sˣ) *
              ((u 2 : S) * u 3 * ((u 1)⁻¹ : Sˣ) * ((u 4)⁻¹ : Sˣ))
            = ((u 1 : S) * ((u 1)⁻¹ : Sˣ)) * ((u 2 : S) * ((u 2)⁻¹ : Sˣ)) *
              ((u 3 : S) * ((u 3)⁻¹ : Sˣ)) * ((u 4 : S) * ((u 4)⁻¹ : Sˣ)) := by ring
          _ = 1 := by rw [hu1, hu2, hu3, hu4]; ring
      have ha_eq : -k2 * w1 - s2 = α := by
        dsimp only [k2, s2]
        linear_combination (α + β * w0i) * hw1
      have hb_eq : k2 * s2 + k1 * s2 + k2 * w1 ^ 2 + 2 * w1 * s2 = β := by
        have hk2s1 : k2 * w1 = -s2 - α := by linear_combination -ha_eq
        calc k2 * s2 + k1 * s2 + k2 * w1 ^ 2 + 2 * w1 * s2
            = (w0 + w1) * s2 + (k2 * w1) * w1 := by dsimp only [k1]; ring
          _ = (w0 + w1) * s2 + (-s2 - α) * w1 := by rw [hk2s1]
          _ = (α * w1 + β) * (w0 * w0i) - α * w1 := by dsimp only [s2]; ring
          _ = β := by rw [hw0]; ring
      have hD := hDelta_somos5_universal k1 k2 w1 s2 m
      rw [ha_eq, hb_eq] at hD
      change somos5Pos α β u (m + 1) * somos5Pos α β u ((m + 5) + 1) =
        α * somos5Pos α β u ((m + 1) + 1) * somos5Pos α β u ((m + 4) + 1) +
          β * somos5Pos α β u ((m + 2) + 1) * somos5Pos α β u ((m + 3) + 1)
      simp only [somos5Pos,
        show (((m + 1 : ℕ) : ℤ) - 3) = (m : ℤ) - 2 by push_cast; ring,
        show (((m + 1 + 1 : ℕ) : ℤ) - 3) = (m : ℤ) - 1 by push_cast; ring,
        show (((m + 2 + 1 : ℕ) : ℤ) - 3) = (m : ℤ) by push_cast; ring,
        show (((m + 3 + 1 : ℕ) : ℤ) - 3) = (m : ℤ) + 1 by push_cast; ring,
        show (((m + 4 + 1 : ℕ) : ℤ) - 3) = (m : ℤ) + 2 by push_cast; ring,
        show (((m + 5 + 1 : ℕ) : ℤ) - 3) = (m : ℤ) + 3 by push_cast; ring]
      let r := (u 3 : S) * (((u 1)⁻¹ : Sˣ) : S)
      rcases Nat.even_or_odd' (m + 1) with ⟨q, hq | hq⟩
      · have p0 : (m + 1) % 2 = 0 := by omega
        have p1 : (m + 1 + 1) % 2 ≠ 0 := by omega
        have p2 : (m + 2 + 1) % 2 = 0 := by omega
        have p3 : (m + 3 + 1) % 2 ≠ 0 := by omega
        have p4 : (m + 4 + 1) % 2 = 0 := by omega
        have p5 : (m + 5 + 1) % 2 ≠ 0 := by omega
        simp only [p0, p1, p2, p3, p4, p5, ite_true, ite_false,
          show (m + 1) / 2 = q by omega, show (m + 1 + 1) / 2 = q by omega,
          show (m + 2 + 1) / 2 = q + 1 by omega, show (m + 3 + 1) / 2 = q + 1 by omega,
          show (m + 4 + 1) / 2 = q + 2 by omega, show (m + 5 + 1) / 2 = q + 2 by omega,
          pow_add]
        linear_combination
          ((u 1 : S) ^ 2 * u 2 * (((u 3)⁻¹ : Sˣ) : S) * (r ^ q) ^ 2 * r ^ 2) * hD
      · have p0 : (m + 1) % 2 ≠ 0 := by omega
        have p1 : (m + 1 + 1) % 2 = 0 := by omega
        have p2 : (m + 2 + 1) % 2 ≠ 0 := by omega
        have p3 : (m + 3 + 1) % 2 = 0 := by omega
        have p4 : (m + 4 + 1) % 2 ≠ 0 := by omega
        have p5 : (m + 5 + 1) % 2 = 0 := by omega
        simp only [p0, p1, p2, p3, p4, p5, ite_true, ite_false,
          show (m + 1) / 2 = q by omega, show (m + 1 + 1) / 2 = q + 1 by omega,
          show (m + 2 + 1) / 2 = q + 1 by omega, show (m + 3 + 1) / 2 = q + 2 by omega,
          show (m + 4 + 1) / 2 = q + 2 by omega, show (m + 5 + 1) / 2 = q + 3 by omega,
          pow_add]
        linear_combination
          ((u 1 : S) ^ 2 * u 2 * (((u 3)⁻¹ : Sˣ) : S) * (r ^ q) ^ 2 * r ^ 3) * hD

private noncomputable def somos5Orbit {S : Type*} [CommRing S] (α β : S) (u : Fin 5 → Sˣ)
    (n : ℤ) : S :=
  if 0 ≤ n then somos5Pos α β u n.toNat
  else somos5Pos α β (fun j ↦ u (Fin.rev j)) (4 - n).toNat

private lemma somos5Orbit_of_le_four {S : Type*} [CommRing S] (α β : S) (u : Fin 5 → Sˣ)
    {n : ℤ} (hn : n ≤ 4) :
    somos5Orbit α β u n = somos5Pos α β (fun j ↦ u (Fin.rev j)) (4 - n).toNat := by
  by_cases h0 : 0 ≤ n
  · obtain ⟨h_0, h_1, h_2, h_3, h_4⟩ := somos5Pos_init α β u
    obtain ⟨r_0, r_1, r_2, r_3, r_4⟩ := somos5Pos_init α β (fun j ↦ u (Fin.rev j))
    simp only [somos5Orbit, h0, ite_true]
    interval_cases n
    · simpa [Fin.rev] using h_0.trans r_4.symm
    · simpa [Fin.rev] using h_1.trans r_3.symm
    · simpa [Fin.rev] using h_2.trans r_2.symm
    · simpa [Fin.rev] using h_3.trans r_1.symm
    · simpa [Fin.rev] using h_4.trans r_0.symm
  · simp [somos5Orbit, h0]

private lemma somos5Orbit_init {S : Type*} [CommRing S] (α β : S) (u : Fin 5 → Sˣ) (j : Fin 5) :
    somos5Orbit α β u j = u j := by
  simp only [somos5Orbit, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  obtain ⟨h0, h1, h2, h3, h4⟩ := somos5Pos_init α β u
  fin_cases j <;> assumption

private lemma isSomos5_somos5Orbit {S : Type*} [CommRing S] (α β : S) (u : Fin 5 → Sˣ) :
    IsSomos5 α β (somos5Orbit α β u) := by
  intro n
  by_cases h0 : 0 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩
    simpa only [somos5Orbit, show (0 : ℤ) ≤ k by omega, show (0 : ℤ) ≤ (k : ℤ) + 1 by omega,
      show (0 : ℤ) ≤ (k : ℤ) + 2 by omega, show (0 : ℤ) ≤ (k : ℤ) + 3 by omega,
      show (0 : ℤ) ≤ (k : ℤ) + 4 by omega, show (0 : ℤ) ≤ (k : ℤ) + 5 by omega, ite_true,
      Int.toNat_natCast, show ((k : ℤ) + 1).toNat = k + 1 by omega,
      show ((k : ℤ) + 2).toNat = k + 2 by omega, show ((k : ℤ) + 3).toNat = k + 3 by omega,
      show ((k : ℤ) + 4).toNat = k + 4 by omega, show ((k : ℤ) + 5).toNat = k + 5 by omega]
      using somos5Pos_step α β u k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -1 - k := ⟨(-1 - n).toNat, by omega⟩
    rw [somos5Orbit_of_le_four α β u (by omega), somos5Orbit_of_le_four α β u (by omega),
        somos5Orbit_of_le_four α β u (by omega), somos5Orbit_of_le_four α β u (by omega),
        somos5Orbit_of_le_four α β u (by omega), somos5Orbit_of_le_four α β u (by omega),
        show (4 - (-1 - (k : ℤ))).toNat = k + 5 by omega,
        show (4 - (-1 - (k : ℤ) + 5)).toNat = k by omega,
        show (4 - (-1 - (k : ℤ) + 1)).toNat = k + 4 by omega,
        show (4 - (-1 - (k : ℤ) + 4)).toNat = k + 1 by omega,
        show (4 - (-1 - (k : ℤ) + 2)).toNat = k + 3 by omega,
        show (4 - (-1 - (k : ℤ) + 3)).toNat = k + 2 by omega]
    linear_combination somos5Pos_step α β (fun j ↦ u (Fin.rev j)) k

end UniversalHankelProof

/-! ### 3. Universal Somos-5 Laurent sequence and specialization over arbitrary commutative rings -/

section UniversalSomos5

/-- The universal Somos-5 sequence in `UniversalSomos5Laurent = ℤ[α, β, x₀±¹, …, x₄±¹]`. -/
noncomputable def universalSomos5Seq (n : ℤ) : UniversalSomos5Laurent :=
  somos5Orbit (AddMonoidAlgebra.single 0 (MvPolynomial.X 0))
    (AddMonoidAlgebra.single 0 (MvPolynomial.X 1)) (laurent5Var (MvPolynomial (Fin 2) ℤ)) n

/-- At indices `0, 1, 2, 3, 4`, `universalSomos5Seq` equals the five Laurent coordinate
generators `x₀, x₁, x₂, x₃, x₄`. -/
@[simp]
theorem universalSomos5Seq_init (j : Fin 5) :
    universalSomos5Seq j = ((laurent5Var (MvPolynomial (Fin 2) ℤ) j :
      UniversalSomos5Laurentˣ) : UniversalSomos5Laurent) :=
  somos5Orbit_init _ _ _ j

/-- The universal sequence `universalSomos5Seq` satisfies the Somos-5 recurrence over
`ℤ[α, β, x₀±¹, x₁±¹, x₂±¹, x₃±¹, x₄±¹]` for all `n : ℤ`. -/
theorem isSomos5_universalSomos5Seq :
    IsSomos5
      (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ))
      (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ))
      universalSomos5Seq :=
  isSomos5_somos5Orbit _ _ _

/-- Evaluating `universalSomos5Seq` at `(α, β, u)` in any commutative ring `R` defines a global
Somos-5 sequence `ℤ → R`. -/
theorem isSomos5_somos5LaurentEval_universalSomos5Seq {R : Type*} [CommRing R]
    (α β : R) (u : Fin 5 → Rˣ) :
    IsSomos5 α β (fun n ↦ somos5LaurentEval α β u (universalSomos5Seq n)) := by
  intro n
  simpa only [map_mul, map_add, somos5LaurentEval_alpha, somos5LaurentEval_beta] using
    congrArg (somos5LaurentEval α β u) (isSomos5_universalSomos5Seq n)

theorem somos5LaurentEval_universalSomos5Seq_init {R : Type*} [CommRing R]
    (α β : R) (u : Fin 5 → Rˣ) (j : Fin 5) :
    somos5LaurentEval α β u (universalSomos5Seq j) = u j := by
  rw [universalSomos5Seq_init, somos5LaurentEval_laurent5Var]

private lemma isSomos5_rev {R : Type*} [CommRing R] {α β : R} {x : ℤ → R} (hx : IsSomos5 α β x) :
    IsSomos5 α β (fun n ↦ x (4 - n)) := fun n ↦ by
  have h := hx (-(n + 1))
  rw [show -(n + 1) + 5 = 4 - n by ring, show -(n + 1) + 1 = 4 - (n + 4) by ring,
      show -(n + 1) + 4 = 4 - (n + 1) by ring, show -(n + 1) + 2 = 4 - (n + 3) by ring,
      show -(n + 1) + 3 = 4 - (n + 2) by ring, show -(n + 1) = 4 - (n + 5) by ring] at h
  linear_combination h

private lemma eq_nonneg_of_isSomos5 {R : Type*} [CommRing R] {α β : R} {x y : ℤ → R}
    (hx : IsSomos5 α β x) (hy : IsSomos5 α β y) (hinit : ∀ j : Fin 5, y j = x j)
    (hnzd : ∀ k : ℕ, x k ∈ nonZeroDivisors R) : ∀ m : ℕ, y m = x m := fun m ↦ by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm5 : m < 5
    · exact hinit ⟨m, hm5⟩
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 5 := ⟨m - 5, by omega⟩
      have hmul : x k * (y ((k : ℤ) + 5) - x ((k : ℤ) + 5)) = 0 := by
        have hk0 := ih k (by omega)
        have hsum : α * y ((k : ℤ) + 1) * y ((k : ℤ) + 4) +
              β * y ((k : ℤ) + 2) * y ((k : ℤ) + 3) =
            α * x ((k : ℤ) + 1) * x ((k : ℤ) + 4) +
              β * x ((k : ℤ) + 2) * x ((k : ℤ) + 3) := by
          rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
              show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
              show (k : ℤ) + 3 = ((k + 3 : ℕ) : ℤ) by push_cast; ring,
              show (k : ℤ) + 4 = ((k + 4 : ℕ) : ℤ) by push_cast; ring,
              ih (k + 1) (by omega), ih (k + 2) (by omega),
              ih (k + 3) (by omega), ih (k + 4) (by omega)]
        have hxk := hx k
        have hyk := hy k
        rw [← hk0, mul_sub, hyk, hsum, ← hxk, hk0, sub_self]
      have heq : y ((k : ℤ) + 5) = x ((k : ℤ) + 5) :=
        sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (hnzd k)).1 _ hmul)
      simpa [show ((k + 5 : ℕ) : ℤ) = (k : ℤ) + 5 by push_cast; ring] using heq

/-- One-sided uniqueness for Somos-5 sequences over any commutative ring `R`: if `x` has
non-zero-divisor entries everywhere and `y` satisfies the same Somos-5 recurrence and initial
values `y_0, …, y_4`, then `y = x` globally on `ℤ`. -/
theorem eq_of_isSomos5_of_mem_nonZeroDivisors {R : Type*} [CommRing R] {α β : R} {x y : ℤ → R}
    (hx : IsSomos5 α β x) (hy : IsSomos5 α β y)
    (hinit : ∀ j : Fin 5, y j = x j) (hnzd : ∀ n : ℤ, x n ∈ nonZeroDivisors R) :
    ∀ n : ℤ, y n = x n := by
  intro n
  by_cases hn : 0 ≤ n
  · rw [show n = (n.toNat : ℤ) by omega]
    exact eq_nonneg_of_isSomos5 hx hy hinit (fun k ↦ hnzd k) n.toNat
  · have hrev := eq_nonneg_of_isSomos5 (isSomos5_rev hx) (isSomos5_rev hy)
      (fun j ↦ by
        have hj : 4 - (j : ℤ) = ((Fin.rev j : Fin 5) : ℤ) := by
          have := j.2
          simp [Fin.val_rev]
          omega
        rw [hj]
        exact hinit (Fin.rev j))
      (fun k ↦ hnzd (4 - k)) (4 - n).toNat
    have h4n : 4 - (((4 - n).toNat : ℕ) : ℤ) = n := by omega
    rwa [h4n] at hrev

/-- Any Somos-5 sequence `x : ℤ → R` with unit initial data `u : Fin 5 → Rˣ` and non-zero-divisor
entries along the orbit is given globally by evaluating `universalSomos5Seq n` at `(α, β, u)`. -/
theorem somos5_eq_universalSomos5Seq_eval {R : Type*} [CommRing R] {α β : R} (u : Fin 5 → Rˣ)
    {x : ℤ → R} (hx : IsSomos5 α β x) (hinit : ∀ j : Fin 5, x j = u j)
    (hnzd : ∀ n : ℤ, x n ∈ nonZeroDivisors R) (n : ℤ) :
    x n = somos5LaurentEval α β u (universalSomos5Seq n) := by
  symm
  refine eq_of_isSomos5_of_mem_nonZeroDivisors hx
    (isSomos5_somos5LaurentEval_universalSomos5Seq α β u) (fun j ↦ ?_) hnzd n
  rw [somos5LaurentEval_universalSomos5Seq_init, hinit]

/-- Existence and uniqueness of a Somos-5 orbit `x : ℤ → R` matching unit initial data `u` when
its Laurent specialization has non-zero-divisor entries everywhere. -/
theorem existsUnique_isSomos5_of_mem_nonZeroDivisors {R : Type*} [CommRing R] {α β : R}
    (u : Fin 5 → Rˣ)
    (hnzd : ∀ n : ℤ, somos5LaurentEval α β u (universalSomos5Seq n) ∈ nonZeroDivisors R) :
    ∃! x : ℤ → R, IsSomos5 α β x ∧ ∀ j : Fin 5, x j = u j := by
  refine ⟨fun n ↦ somos5LaurentEval α β u (universalSomos5Seq n),
    ⟨isSomos5_somos5LaurentEval_universalSomos5Seq α β u,
      somos5LaurentEval_universalSomos5Seq_init α β u⟩, ?_⟩
  rintro y ⟨hy, hy_init⟩
  funext n
  refine eq_of_isSomos5_of_mem_nonZeroDivisors
    (isSomos5_somos5LaurentEval_universalSomos5Seq α β u) hy (fun j ↦ ?_) hnzd n
  rw [hy_init, somos5LaurentEval_universalSomos5Seq_init]

end UniversalSomos5

/-! ### 4. Dual Laurent property and refined even/odd polynomial-Laurent integrality -/

section DualLaurentProperty

/-- Canonical unit in `DualNumber S` (`S[ε]`) with scalar part `u : Sˣ` and dual part `y : S`. -/
@[expose]
def dualUnit {S : Type*} [CommRing S] (u : Sˣ) (y : S) : (DualNumber S)ˣ where
  val := inl (u : S) + inr y
  inv := dualUnitInv (((u⁻¹ : Sˣ) : S)) y
  val_inv := mul_dualUnitInv u.mul_inv
  inv_val := by rw [mul_comm]; exact mul_dualUnitInv u.mul_inv

@[simp]
theorem coe_dualUnit {S : Type*} [CommRing S] (u : Sˣ) (y : S) :
    ((dualUnit u y : (DualNumber S)ˣ) : DualNumber S) = inl (u : S) + inr y := by rfl

/-- The dual Somos-5 sequence in `DualNumber S` generated by evaluating `universalSomos5Seq`
at dual parameters `α, β : DualNumber S` and dual unit initial data `U : Fin 5 → (DualNumber S)ˣ`.
-/
noncomputable def dualSomos5FromUnits {S : Type*} [CommRing S]
    (α β : DualNumber S) (U : Fin 5 → (DualNumber S)ˣ) (n : ℤ) : DualNumber S :=
  somos5LaurentEval α β U (universalSomos5Seq n)

theorem dualSomos5FromUnits_def {S : Type*} [CommRing S]
    (α β : DualNumber S) (U : Fin 5 → (DualNumber S)ˣ) (n : ℤ) :
    dualSomos5FromUnits α β U n = somos5LaurentEval α β U (universalSomos5Seq n) := by rfl

@[simp]
theorem dualSomos5FromUnits_init {S : Type*} [CommRing S]
    (α β : DualNumber S) (U : Fin 5 → (DualNumber S)ˣ) (j : Fin 5) :
    dualSomos5FromUnits α β U j = U j := by simp [dualSomos5FromUnits_def]

/-- Dual Laurent property: evaluating `universalSomos5Seq` at `(α, β, U)` in `DualNumber S`
produces a global solution of `IsDualSomos5 α β`. -/
theorem isDualSomos5_dualSomos5FromUnits {S : Type*} [CommRing S]
    (α β : DualNumber S) (U : Fin 5 → (DualNumber S)ˣ) :
    IsDualSomos5 α β (dualSomos5FromUnits α β U) :=
  isSomos5_somos5LaurentEval_universalSomos5Seq α β U

/-- Uniqueness / Laurent representation of any dual Somos-5 orbit `X : ℤ → DualNumber S` with
unit initial data `U` and non-zero-divisor entries. -/
theorem dualSomos5_eq_eval {S : Type*} [CommRing S] {α β : DualNumber S}
    (U : Fin 5 → (DualNumber S)ˣ) {X : ℤ → DualNumber S}
    (hX : IsDualSomos5 α β X) (hinit : ∀ j : Fin 5, X j = U j)
    (hnzd : ∀ n : ℤ, X n ∈ nonZeroDivisors (DualNumber S)) (n : ℤ) :
    X n = dualSomos5FromUnits α β U n :=
  somos5_eq_universalSomos5Seq_eval U hX hinit hnzd n

/-- Universal even-component Laurent element `evenSomos5Laurent n ∈ ℤ[α₀, β₀, x₀±¹, …, x₄±¹]`. -/
@[expose]
noncomputable def evenSomos5Laurent (n : ℤ) : Laurent5 (MvPolynomial (Fin 2) ℤ) :=
  universalSomos5Seq n

theorem evenSomos5Laurent_def (n : ℤ) : evenSomos5Laurent n = universalSomos5Seq n := by rfl

/-- Universal odd-component polynomial-Laurent element
`oddSomos5Laurent n ∈ ℤ[α₀, β₀, α₁, β₁, y₀, y₁, y₂, y₃, y₄, x₀±¹, x₁±¹, x₂±¹, x₃±¹, x₄±¹]`. -/
noncomputable def oddSomos5Laurent (n : ℤ) : UniversalOddSomos5Laurent :=
  let αUniv : DualNumber UniversalOddSomos5Laurent :=
    inl (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X 0)) +
      inr (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X 2))
  let βUniv : DualNumber UniversalOddSomos5Laurent :=
    inl (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X 1)) +
      inr (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X 3))
  let UUniv : Fin 5 → (DualNumber UniversalOddSomos5Laurent)ˣ := fun j ↦
    dualUnit (laurent5Var (MvPolynomial (Fin 9) ℤ) j)
      (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X ⟨4 + j.1, by omega⟩))
  (dualSomos5FromUnits αUniv βUniv UUniv n).snd

/-- Parameter vector `Fin 9 → S` packing `(α₀, β₀, α₁, β₁, y₀, y₁, y₂, y₃, y₄)`. -/
def oddSomos5ParamVec {S : Type*} (α₀ β₀ α₁ β₁ : S) (yInit : Fin 5 → S) : Fin 9 → S
  | ⟨0, _⟩ => α₀
  | ⟨1, _⟩ => β₀
  | ⟨2, _⟩ => α₁
  | ⟨3, _⟩ => β₁
  | ⟨k + 4, hk⟩ => yInit ⟨k, by omega⟩

/-- Ring homomorphism evaluating `UniversalOddSomos5Laurent` at `(α₀, β₀, α₁, β₁, u, yInit)`. -/
noncomputable def oddSomos5LaurentEval {S : Type*} [CommRing S]
    (α₀ β₀ α₁ β₁ : S) (u : Fin 5 → Sˣ) (yInit : Fin 5 → S) : UniversalOddSomos5Laurent →+* S :=
  AddMonoidAlgebra.liftNCRingHom
    (MvPolynomial.aeval (oddSomos5ParamVec α₀ β₀ α₁ β₁ yInit)).toRingHom
    (laurent5MonomialHom u) (fun _ _ ↦ mul_comm _ _)

theorem oddSomos5LaurentEval_def {S : Type*} [CommRing S]
    (α₀ β₀ α₁ β₁ : S) (u : Fin 5 → Sˣ) (yInit : Fin 5 → S) :
    oddSomos5LaurentEval α₀ β₀ α₁ β₁ u yInit =
      AddMonoidAlgebra.liftNCRingHom
        (MvPolynomial.aeval (oddSomos5ParamVec α₀ β₀ α₁ β₁ yInit)).toRingHom
        (laurent5MonomialHom u) (fun _ _ ↦ mul_comm _ _) := by rfl

@[simp]
theorem oddSomos5LaurentEval_single {S : Type*} [CommRing S]
    (α₀ β₀ α₁ β₁ : S) (u : Fin 5 → Sˣ) (yInit : Fin 5 → S)
    (e : Fin 5 → ℤ) (p : MvPolynomial (Fin 9) ℤ) :
    oddSomos5LaurentEval α₀ β₀ α₁ β₁ u yInit (AddMonoidAlgebra.single e p) =
      MvPolynomial.aeval (oddSomos5ParamVec α₀ β₀ α₁ β₁ yInit) p *
        ∏ i : Fin 5, ((u i ^ e i : Sˣ) : S) := by
  simp [oddSomos5LaurentEval_def]; rfl

theorem oddSomos5LaurentEval_laurent5Var {S : Type*} [CommRing S]
    (α₀ β₀ α₁ β₁ : S) (u : Fin 5 → Sˣ) (yInit : Fin 5 → S) (j : Fin 5) :
    oddSomos5LaurentEval α₀ β₀ α₁ β₁ u yInit
      ((laurent5Var (MvPolynomial (Fin 9) ℤ) j : UniversalOddSomos5Laurentˣ) :
        UniversalOddSomos5Laurent) = u j := by simp

/-- Refined even/odd Laurent property for dual Somos-5: `(X n).fst` is given by
`evenSomos5Laurent n` and `(X n).snd` is given by `oddSomos5Laurent n` for all `n : ℤ`. -/
theorem dualSomos5_fst_snd_eq_even_odd_laurent {S : Type*} [CommRing S]
    (α₀ β₀ α₁ β₁ : S) (u : Fin 5 → Sˣ) (yInit : Fin 5 → S) (n : ℤ) :
    let X := dualSomos5FromUnits (inl α₀ + inr α₁) (inl β₀ + inr β₁)
      (fun j ↦ dualUnit (u j) (yInit j))
    (X n).fst = somos5LaurentEval α₀ β₀ u (evenSomos5Laurent n) ∧
    (X n).snd = oddSomos5LaurentEval α₀ β₀ α₁ β₁ u yInit (oddSomos5Laurent n) := by
  intro X
  refine ⟨?_, ?_⟩
  · have hfst := map_somos5LaurentEval (TrivSqZeroExt.fstHom S S S).toRingHom
      (inl α₀ + inr α₁) (inl β₀ + inr β₁) (fun j ↦ dualUnit (u j) (yInit j))
      (universalSomos5Seq n)
    have hu : (fun j ↦ Units.map (TrivSqZeroExt.fstHom S S S).toRingHom.toMonoidHom
        (dualUnit (u j) (yInit j))) = u := by ext j; simp [dualUnit]
    change (TrivSqZeroExt.fstHom S S S).toRingHom
        (somos5LaurentEval (inl α₀ + inr α₁) (inl β₀ + inr β₁)
          (fun j ↦ dualUnit (u j) (yInit j)) (universalSomos5Seq n)) = _
    rw [hfst, hu, evenSomos5Laurent_def]; simp
  · let g : UniversalOddSomos5Laurent →+* S := oddSomos5LaurentEval α₀ β₀ α₁ β₁ u yInit
    let gDual : DualNumber UniversalOddSomos5Laurent →+* DualNumber S :=
      g.toIntAlgHom.dualNumberMap.toRingHom
    let αUniv : DualNumber UniversalOddSomos5Laurent :=
      inl (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X 0)) +
        inr (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X 2))
    let βUniv : DualNumber UniversalOddSomos5Laurent :=
      inl (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X 1)) +
        inr (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X 3))
    let UUniv : Fin 5 → (DualNumber UniversalOddSomos5Laurent)ˣ := fun j ↦
      dualUnit (laurent5Var (MvPolynomial (Fin 9) ℤ) j)
        (AddMonoidAlgebra.single (0 : Fin 5 → ℤ) (MvPolynomial.X ⟨4 + j.1, by omega⟩))
    have hgα : gDual αUniv = inl α₀ + inr α₁ := by
      ext <;> simp [gDual, αUniv, g, oddSomos5ParamVec]
    have hgβ : gDual βUniv = inl β₀ + inr β₁ := by
      ext <;> simp [gDual, βUniv, g, oddSomos5ParamVec]
    have hgU : (fun j ↦ Units.map gDual.toMonoidHom (UUniv j)) =
        (fun j ↦ dualUnit (u j) (yInit j)) := by
      ext j : 1; apply Units.ext
      have hj : oddSomos5ParamVec α₀ β₀ α₁ β₁ yInit ⟨4 + j.1, by omega⟩ = yInit j := by
        rw [show (⟨4 + j.1, by omega⟩ : Fin 9) = ⟨j.1 + 4, by omega⟩ from
          Fin.ext (Nat.add_comm 4 j.1)]; rfl
      ext <;> simp [gDual, UUniv, dualUnit, g, hj]
    have hnat := map_somos5LaurentEval gDual αUniv βUniv UUniv (universalSomos5Seq n)
    rw [hgα, hgβ, hgU] at hnat
    have hsnd : (X n).snd = (gDual (dualSomos5FromUnits αUniv βUniv UUniv n)).snd := by
      rw [show X n = somos5LaurentEval (inl α₀ + inr α₁) (inl β₀ + inr β₁)
        (fun j ↦ dualUnit (u j) (yInit j)) (universalSomos5Seq n) from rfl,
        ← hnat, dualSomos5FromUnits_def]
    rw [hsnd]
    simp [gDual, g, oddSomos5Laurent, αUniv, βUniv, UUniv]

/-- Coupled even/odd recurrences satisfied by `evenSomos5Laurent` and `oddSomos5Laurent`. -/
theorem isOddDualSomos5_oddSomos5LaurentEval {S : Type*} [CommRing S]
    (α₀ β₀ α₁ β₁ : S) (u : Fin 5 → Sˣ) (yInit : Fin 5 → S) :
    IsSomos5 α₀ β₀ (fun n ↦ somos5LaurentEval α₀ β₀ u (evenSomos5Laurent n)) ∧
    IsOddDualSomos5 α₀ β₀ α₁ β₁
      (fun n ↦ somos5LaurentEval α₀ β₀ u (evenSomos5Laurent n))
      (fun n ↦ oddSomos5LaurentEval α₀ β₀ α₁ β₁ u yInit (oddSomos5Laurent n)) := by
  let X := dualSomos5FromUnits (inl α₀ + inr α₁) (inl β₀ + inr β₁)
    (fun j ↦ dualUnit (u j) (yInit j))
  have hX := isDualSomos5_iff.mp (isDualSomos5_dualSomos5FromUnits
    (inl α₀ + inr α₁) (inl β₀ + inr β₁) (fun j ↦ dualUnit (u j) (yInit j)))
  simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at hX
  rwa [show (fun n ↦ (X n).fst) = (fun n ↦ somos5LaurentEval α₀ β₀ u (evenSomos5Laurent n)) from
         funext fun n ↦ (dualSomos5_fst_snd_eq_even_odd_laurent α₀ β₀ α₁ β₁ u yInit n).1,
       show (fun n ↦ (X n).snd) =
         (fun n ↦ oddSomos5LaurentEval α₀ β₀ α₁ β₁ u yInit (oddSomos5Laurent n)) from
         funext fun n ↦ (dualSomos5_fst_snd_eq_even_odd_laurent α₀ β₀ α₁ β₁ u yInit n).2] at hX

end DualLaurentProperty

/-! ### 5. Integer specializations, classical Somos-5, and Ovsienko–Tabachnikov orbits -/

section IntegerSpecializations

/-- Integer Somos-5 sequence `ℤ → ℤ` with unit initial conditions `x₀ = … = x₄ = 1`. -/
noncomputable def intSomos5Seq (α β : ℤ) (n : ℤ) : ℤ :=
  somos5LaurentEval α β (fun _ ↦ 1) (universalSomos5Seq n)

theorem intSomos5Seq_def (α β : ℤ) (n : ℤ) :
    intSomos5Seq α β n = somos5LaurentEval α β (fun _ ↦ 1) (universalSomos5Seq n) := by rfl

@[simp]
theorem intSomos5Seq_init (α β : ℤ) (j : Fin 5) : intSomos5Seq α β j = 1 := by
  simp [intSomos5Seq_def]

/-- For every `α, β : ℤ`, `intSomos5Seq α β` is an integer Somos-5 sequence on all of `ℤ`. -/
theorem isSomos5_intSomos5Seq (α β : ℤ) : IsSomos5 α β (intSomos5Seq α β) :=
  isSomos5_somos5LaurentEval_universalSomos5Seq α β (fun _ ↦ 1)

/-- The division-defined sequence `baseSomos5Nat` (OEIS A006721) agrees with `intSomos5Seq 1 1`
and is strictly positive at every natural index `m : ℕ`. -/
theorem baseSomos5Nat_eq_intSomos5Seq_and_pos (m : ℕ) :
    baseSomos5Nat m = intSomos5Seq 1 1 m ∧ 0 < intSomos5Seq 1 1 m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm5 : m < 5
    · have hi : intSomos5Seq 1 1 m = 1 := intSomos5Seq_init 1 1 ⟨m, hm5⟩
      interval_cases m <;> simp at hi ⊢ <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 5 := ⟨m - 5, by omega⟩
      obtain ⟨e0, p0⟩ := ih k (by omega)
      obtain ⟨e1, p1⟩ := ih (k + 1) (by omega)
      obtain ⟨e2, p2⟩ := ih (k + 2) (by omega)
      obtain ⟨e3, p3⟩ := ih (k + 3) (by omega)
      obtain ⟨e4, p4⟩ := ih (k + 4) (by omega)
      have hrec : intSomos5Seq 1 1 k * intSomos5Seq 1 1 ((k + 5 : ℕ) : ℤ) =
          intSomos5Seq 1 1 ((k + 1 : ℕ) : ℤ) * intSomos5Seq 1 1 ((k + 4 : ℕ) : ℤ) +
          intSomos5Seq 1 1 ((k + 2 : ℕ) : ℤ) * intSomos5Seq 1 1 ((k + 3 : ℕ) : ℤ) := by
        simpa only [one_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
          isSomos5_intSomos5Seq 1 1 k
      have hp5 : 0 < intSomos5Seq 1 1 ((k + 5 : ℕ) : ℤ) :=
        pos_of_mul_pos_right (hrec.symm ▸ add_pos (mul_pos p1 p4) (mul_pos p2 p3)) (le_of_lt p0)
      exact ⟨by rw [baseSomos5Nat_add_five_def, e0, e1, e2, e3, e4, ← hrec, mul_comm,
                  Int.mul_ediv_cancel _ (ne_of_gt p0)], hp5⟩

/-- The bidirectional classical Somos-5 sequence `baseSomos5Seq` equals `intSomos5Seq 1 1`
for all `n : ℤ`. -/
theorem baseSomos5Seq_eq_intSomos5Seq (n : ℤ) : baseSomos5Seq n = intSomos5Seq 1 1 n := by
  have hpal : ∀ m : ℕ, intSomos5Seq 1 1 (4 - (m : ℤ)) = intSomos5Seq 1 1 m :=
    eq_nonneg_of_isSomos5 (isSomos5_intSomos5Seq 1 1) (isSomos5_rev (isSomos5_intSomos5Seq 1 1))
      (fun j ↦ by
        have hj : 4 - (j : ℤ) = ((Fin.rev j : Fin 5) : ℤ) := by
          have := j.2
          simp [Fin.val_rev]
          omega
        rw [intSomos5Seq_init, hj, intSomos5Seq_init])
      (fun k ↦ mem_nonZeroDivisors_of_ne_zero
        (ne_of_gt (baseSomos5Nat_eq_intSomos5Seq_and_pos k).2))
  rw [baseSomos5Seq_def]
  split_ifs with hn
  · simpa [Int.toNat_of_nonneg hn] using (baseSomos5Nat_eq_intSomos5Seq_and_pos n.toNat).1
  · rw [(baseSomos5Nat_eq_intSomos5Seq_and_pos (4 - n).toNat).1, ← hpal (4 - n).toNat,
        show 4 - (((4 - n).toNat : ℕ) : ℤ) = n by omega]

/-- Every entry of `baseSomos5Seq` is a positive integer (`1 ≤ baseSomos5Seq n`). -/
theorem baseSomos5Seq_pos (n : ℤ) : 0 < baseSomos5Seq n := by
  rw [baseSomos5Seq_def]
  split_ifs <;> exact (baseSomos5Nat_eq_intSomos5Seq_and_pos _).1.symm ▸
    (baseSomos5Nat_eq_intSomos5Seq_and_pos _).2

@[simp]
theorem baseSomos5Seq_init (j : Fin 5) : baseSomos5Seq j = 1 := by
  rw [baseSomos5Seq_eq_intSomos5Seq, intSomos5Seq_init]

/-- The classical Somos-5 sequence `baseSomos5Seq` satisfies `IsSomos5 1 1` globally on `ℤ`. -/
theorem isSomos5_baseSomos5Seq : IsSomos5 1 1 baseSomos5Seq := by
  rw [funext baseSomos5Seq_eq_intSomos5Seq]; exact isSomos5_intSomos5Seq 1 1

/-- Uniqueness of `baseSomos5Seq` among all integer sequences satisfying `IsSomos5 1 1` with
initial values `x₀ = … = x₄ = 1`. -/
theorem eq_baseSomos5Seq_of_isSomos5 {x : ℤ → ℤ} (hx : IsSomos5 1 1 x)
    (hinit : ∀ j : Fin 5, x j = 1) : x = baseSomos5Seq := by
  funext n
  exact eq_of_isSomos5_of_mem_nonZeroDivisors isSomos5_baseSomos5Seq hx
    (fun j ↦ (hinit j).trans (baseSomos5Seq_init j).symm)
    (fun m ↦ mem_nonZeroDivisors_of_ne_zero (ne_of_gt (baseSomos5Seq_pos m))) n

/-- General integer-valued dual Somos-5 existence and uniqueness around `x₀ = … = x₄ = 1` for
`α = 1 + α₁ ε`, `β = 1 + β₁ ε` and arbitrary shadow initial values `y₀, …, y₄ ∈ ℤ`. -/
theorem existsUnique_isDualSomos5_int_unit_init (α₁ β₁ : ℤ) (yInit : Fin 5 → ℤ) :
    ∃! X : ℤ → DualNumber ℤ,
      IsDualSomos5 (inl 1 + inr α₁) (inl 1 + inr β₁) X ∧
      ∀ j : Fin 5, (X j).fst = 1 ∧ (X j).snd = yInit j := by
  let U : Fin 5 → (DualNumber ℤ)ˣ := fun j ↦ dualUnit 1 (yInit j)
  refine ⟨dualSomos5FromUnits (inl 1 + inr α₁) (inl 1 + inr β₁) U,
    ⟨isDualSomos5_dualSomos5FromUnits _ _ U, fun j ↦ by simp [U]⟩, ?_⟩
  rintro Y ⟨hY, hYinit⟩
  have hY_fst : (fun n ↦ (Y n).fst) = baseSomos5Seq :=
    eq_baseSomos5Seq_of_isSomos5 (by simpa using (isDualSomos5_iff.mp hY).1) (fun j ↦ (hYinit j).1)
  have hY_nzd : ∀ n : ℤ, Y n ∈ nonZeroDivisors (DualNumber ℤ) := fun n ↦ by
    rw [DualNumber.mem_nonZeroDivisors_iff, congrFun hY_fst n]
    exact ne_of_gt (baseSomos5Seq_pos n)
  funext n
  refine dualSomos5_eq_eval U hY (fun j ↦ ?_) hY_nzd n
  ext <;> simp [U, (hYinit j).1, (hYinit j).2]

/-- First Ovsienko–Tabachnikov integrality theorem (`α = 1 + α₁ ε`, `β = 1`, `x_j = 1`,
arbitrary `y_j ∈ ℤ`). -/
theorem existsUnique_isDualSomos5Ovsienko1_int (α₁ : ℤ) (yInit : Fin 5 → ℤ) :
    ∃! X : ℤ → DualNumber ℤ,
      IsDualSomos5Ovsienko1 α₁ X ∧ ∀ j : Fin 5, (X j).fst = 1 ∧ (X j).snd = yInit j := by
  have hb : (inl (1 : ℤ) + inr (0 : ℤ) : DualNumber ℤ) = 1 := by ext <;> simp
  simpa only [isDualSomos5Ovsienko1_def, hb] using
    existsUnique_isDualSomos5_int_unit_init α₁ 0 yInit

/-- Second Ovsienko–Tabachnikov integrality theorem (`α = 1`, `β = 1 + β₁ ε`, `x_j = 1`,
arbitrary `y_j ∈ ℤ`). -/
theorem existsUnique_isDualSomos5Ovsienko2_int (β₁ : ℤ) (yInit : Fin 5 → ℤ) :
    ∃! X : ℤ → DualNumber ℤ,
      IsDualSomos5Ovsienko2 β₁ X ∧ ∀ j : Fin 5, (X j).fst = 1 ∧ (X j).snd = yInit j := by
  have ha : (inl (1 : ℤ) + inr (0 : ℤ) : DualNumber ℤ) = 1 := by ext <;> simp
  simpa only [isDualSomos5Ovsienko2_def, ha] using
    existsUnique_isDualSomos5_int_unit_init 0 β₁ yInit

end IntegerSpecializations

end Papers.arxiv_2409_00406

end
