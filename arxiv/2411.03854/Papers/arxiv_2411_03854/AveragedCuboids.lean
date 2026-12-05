module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté
   Matolcsi, Gábor Somlai, "Functional tilings and the Coven-Meyerowitz tiling conditions",
   arXiv:2411.03854, https://arxiv.org/abs/2411.03854. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03854.Defs

import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Section 3: Cyclotomic Divisibility for Averaged Functions

This module formalizes Section 3 of Kiss, Londner, Matolcsi, and Somlai (*Functional Tilings
and the Coven-Meyerowitz Tiling Conditions*, `arXiv:2411.03854`, *Discrete Analysis* 2025:18,
DOI: `10.19086/da.144131`), developing the simplified classic-cuboid cyclotomic divisibility
criterion for exact-$\gcd$ step functions on $\mathbb{Z}/M\mathbb{Z}$:

1. **Classic $M$-cuboids and modular reduction**: `cuboidVertexVec`,
   `realMaskPoly_cuboidWeight_eq`, `cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid`,
   `inducedRealWeight_eq_sum_dvd`, `isStepFun_inducedRealWeight`, and
   `cyclotomic_real_dvd_inducedRealWeight_iff`.
2. **Adjacent vertices and constant-exponent nullity**: `isStepFun_cuboid_adjacent_eq`,
   `cuboid_gcd_pow_const_of_le_sub_two`, `isStepFun_cuboid_adjacent_eq_of_le_sub_two`, and
   `realCuboidEval_eq_zero_of_forall_gcd_pow_eq`.
3. **Zero-vertex cuboid criterion and practical formulas**: `canonicalZeroCuboid`,
   `cyclotomic_real_dvd_tfae_of_isStepFun` (including $M = 1$),
   `cyclotomic_real_dvd_iff_realCuboidEval_canonicalZeroCuboid`,
   `cyclotomic_real_dvd_iff_two_prime_eval`, and `cyclotomic_real_dvd_iff_prime_pow_eval`.

## Source correspondence

* `Final_version.tex` (`arXiv:2411.03854`), Section 3 (L651–769):
  - `\eqref{cub}`, `\eqref{cubeval}` (L658–674): `cuboidVertexVec`,
    `realCuboidEval_eq_sum_cuboidVertexVec`, `realMaskPoly_cuboidWeight_eq`.
  - `\label{cuboid}` (L679–685): `cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid`.
  - `\eqref{fmodN}` (L687–690): `inducedRealWeight_eq_sum_dvd`,
    `isStepFun_inducedRealWeight`, `cyclotomic_real_dvd_inducedRealWeight_iff`.
  - `\label{adjecantver}` (L696–722): `isStepFun_cuboid_adjacent_eq`,
    `cuboid_gcd_pow_const_of_le_sub_two`, `isStepFun_cuboid_adjacent_eq_of_le_sub_two`.
  - `\label{mnull}` (L724–729): `realCuboidEval_eq_zero_of_forall_gcd_pow_eq`.
  - `\label{avgcyc}` (L732–757): `canonicalZeroCuboid`, `zero_mem_canonicalZeroCuboid_vertices`,
    `zero_mem_vertices_of_one`, `cyclotomic_real_dvd_tfae_of_isStepFun`.
  - `\eqref{fn}` (L759–763): `cyclotomic_real_dvd_iff_two_prime_eval`.
  - `\eqref{pri}` (L764–768): `cyclotomic_real_dvd_iff_prime_pow_eval`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped BigOperators

namespace Papers.arxiv_2411_03854

/-! ### Section 3.1: Classic Cuboids and Modular Reduction -/

section CuboidsAndModularReduction

/-- The $S$-indexed vertex $x_\epsilon = c + \sum_{p \in S} d_p \in \mathbb{Z}/M\mathbb{Z}$ of
a classic $M$-cuboid `Δ : ZMod.ClassicCuboid M`. -/
def cuboidVertexVec (M : ℕ) (Δ : ZMod.ClassicCuboid M) (S : Finset ℕ) : ZMod M :=
  Δ.vertex S

/-- Definitional formula for `cuboidVertexVec`. -/
theorem cuboidVertexVec_def (M : ℕ) (Δ : ZMod.ClassicCuboid M) :
    cuboidVertexVec M Δ = fun S ↦ Δ.vertex S := by rfl

/-- Pointwise evaluation formula for `cuboidVertexVec`. -/
@[simp, grind =]
theorem cuboidVertexVec_apply (M : ℕ) (Δ : ZMod.ClassicCuboid M) (S : Finset ℕ) :
    cuboidVertexVec M Δ S = Δ.vertex S := by rfl

/-- Expression of `ZMod.realCuboidEval` in terms of `cuboidVertexVec`. -/
theorem realCuboidEval_eq_sum_cuboidVertexVec {M : ℕ} (f : ZMod M → ℝ)
    (Δ : ZMod.ClassicCuboid M) :
    ZMod.realCuboidEval M f Δ =
      ∑ S ∈ M.primeFactors.powerset, (-1 : ℝ) ^ S.card * f (cuboidVertexVec M Δ S) := by
  rw [ZMod.realCuboidEval_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [cuboidVertexVec_apply, ZMod.ClassicCuboid.vertex_apply]
  simp_rw [ZMod.ClassicCuboid.steps_apply]

/-- Mask-polynomial congruence for a classic $M$-cuboid modulo $X^M - 1$ in $\mathbb{R}[X]$. -/
theorem realMaskPoly_cuboidWeight_eq {M : ℕ} [NeZero M] (Δ : ZMod.ClassicCuboid M) :
    (X ^ M - 1 : Polynomial ℝ) ∣
      ZMod.realMaskPoly M (fun z ↦ (ZMod.cuboidWeight M.primeFactors Δ.base Δ.steps z : ℝ)) -
        X ^ Δ.base.val * ∏ p ∈ M.primeFactors, (1 - X ^ (Δ.steps p).val) := by
  have hZ := ZMod.X_pow_sub_one_dvd_maskPoly_cuboidWeight_sub M.primeFactors Δ.base Δ.steps
  simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_prod, ← ZMod.realMaskPoly_intCast_weight] using
    Polynomial.map_dvd (algebraMap ℤ ℝ) hZ

/-- **Real Cuboid Test**: for $M \ne 0$ and $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$,
$\Phi_M(X) \mid F(X)$ in $\mathbb{R}[X]$ if and only if `ZMod.realCuboidEval M f Δ = 0` for
every classic $M$-cuboid $\Delta$. -/
theorem cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid {M : ℕ} [NeZero M]
    (f : ZMod M → ℝ) :
    Polynomial.cyclotomic M ℝ ∣ ZMod.realMaskPoly M f ↔
      ∀ Δ : ZMod.ClassicCuboid M, ZMod.realCuboidEval M f Δ = 0 :=
  ZMod.cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid f

/-- Explicit modular-reduction sum formula $f_N(z) = \sum_{N \mid z - y} f(y)$ for
`ZMod.inducedRealWeight N f z` when $N \mid M$. -/
theorem inducedRealWeight_eq_sum_dvd {M N : ℕ} [NeZero M] (hNM : N ∣ M)
    (f : ZMod M → ℝ) (z : ZMod N) :
    ZMod.inducedRealWeight N f z =
      ∑ y : ZMod M with (N : ℤ) ∣ (z.val : ℤ) - (y.val : ℤ), f y := by
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne M) hNM⟩
  rw [ZMod.inducedRealWeight_eq_sum_castHom hNM]
  refine Finset.sum_congr (Finset.filter_congr fun y _ ↦ ?_) fun _ _ ↦ rfl
  rw [← ZMod.natCast_val_eq_castHom hNM, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
    Int.cast_natCast, Int.cast_natCast, sub_eq_zero, ZMod.natCast_zmod_val, eq_comm]

/-- Pushing forward an exact-$\gcd$ step function along $N \mid M$ preserves step functions:
if `f` is a step function on $\mathbb{Z}/M\mathbb{Z}$, then `ZMod.inducedRealWeight N f` is a
step function on $\mathbb{Z}/N\mathbb{Z}$. -/
theorem isStepFun_inducedRealWeight {M N : ℕ} [NeZero M] (hNM : N ∣ M) {f : ZMod M → ℝ}
    (hf : ZMod.IsStepFun M f) :
    ZMod.IsStepFun N (ZMod.inducedRealWeight N f) := by
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne M) hNM⟩
  rw [ZMod.isStepFun_iff_forall_unitMul]
  intro u y
  obtain ⟨uM, huM⟩ := ZMod.unitsMap_surjective hNM u
  have hcast : ∀ x : ZMod M,
      ZMod.castHom hNM (ZMod N) ((uM : ZMod M) * x) =
        (u : ZMod N) * ZMod.castHom hNM (ZMod N) x := fun x ↦ by
    rw [map_mul, ← huM, ZMod.unitsMap_val]
    rfl
  rw [ZMod.inducedRealWeight_eq_sum_castHom hNM, ZMod.inducedRealWeight_eq_sum_castHom hNM]
  symm
  refine Finset.sum_equiv uM.mulLeft (fun x ↦ ?_) fun x _ ↦
    ((ZMod.isStepFun_iff_forall_unitMul M f).mp hf uM x).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show uM.mulLeft x = (uM : ZMod M) * x from rfl, hcast]
  exact ⟨fun h ↦ by rw [h], fun h ↦ u.mulLeft.injective h⟩

/-- For $N \mid M$, $\Phi_N(X) \mid F(X)$ in $\mathbb{R}[X]$ if and only if the
pushed-forward weight $f_N$ evaluates to $0$ on every classic $N$-cuboid. -/
theorem cyclotomic_real_dvd_inducedRealWeight_iff {M N : ℕ} [NeZero M]
    (hNM : N ∣ M) (f : ZMod M → ℝ) :
    Polynomial.cyclotomic N ℝ ∣ ZMod.realMaskPoly M f ↔
      ∀ Δ : ZMod.ClassicCuboid N, ZMod.realCuboidEval N (ZMod.inducedRealWeight N f) Δ = 0 := by
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne M) hNM⟩
  rw [← ZMod.cyclotomic_real_dvd_realMaskPoly_inducedRealWeight_iff hNM dvd_rfl f,
    ZMod.cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid]

end CuboidsAndModularReduction

/-! ### Section 3.2: Adjacent Vertices and Constant-Exponent Nullity -/

section AdjacentVerticesAndNullity

private lemma gcd_eq_of_zmod_cast_eq {a b P : ℕ} (h : (a : ZMod P) = (b : ZMod P)) :
    Nat.gcd a P = Nat.gcd b P := by
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at h
  rw [Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]

private lemma gcd_castHom_val_eq {M P : ℕ} [NeZero M] [NeZero P] (hPM : P ∣ M) (z : ZMod M) :
    Nat.gcd z.val P = Nat.gcd (ZMod.castHom hPM (ZMod P) z).val P :=
  gcd_eq_of_zmod_cast_eq (by rw [ZMod.natCast_val_eq_castHom hPM, ZMod.natCast_zmod_val])

private lemma gcd_unit_mul_val_mod {P : ℕ} [NeZero P] (u : (ZMod P)ˣ) (x : ZMod P) :
    Nat.gcd ((u : ZMod P) * x).val P = Nat.gcd x.val P := by
  have hu : Nat.Coprime (u : ZMod P).val P := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u.isUnit
  rw [ZMod.val_mul, ← Nat.gcd_rec P ((u : ZMod P).val * x.val), Nat.gcd_comm]
  exact hu.gcd_mul_left_cancel x.val

private lemma gcd_prod_of_pairwiseCoprime {ι : Type*} (s : Finset ι) (a : ℕ) (g : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (g i) (g j)) :
    Nat.gcd a (∏ i ∈ s, g i) = ∏ i ∈ s, Nat.gcd a (g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hcop_prod : Nat.Coprime (g i) (∏ j ∈ s, g j) :=
      Nat.Coprime.prod_right fun j hj ↦
        hcop (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))
    rw [hcop_prod.gcd_mul, ih (hcop.mono (Finset.subset_insert i s))]

private lemma prod_nat_dvd_of_coprime {ι : Type*} (s : Finset ι) (n : ℕ) (g : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j ↦ Nat.Coprime (g i) (g j))
    (hdvd : ∀ i ∈ s, g i ∣ n) : (∏ i ∈ s, g i) ∣ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hcop_prod : Nat.Coprime (g i) (∏ j ∈ s, g j) :=
      Nat.Coprime.prod_right fun j hj ↦
        hcop (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))
    exact hcop_prod.mul_dvd_of_dvd_of_dvd (hdvd i (Finset.mem_insert_self i s))
      (ih (hcop.mono (Finset.subset_insert i s)) fun j hj ↦ hdvd j (Finset.mem_insert_of_mem hj))

private lemma prod_primeFactors_pow_self (M : ℕ) [NeZero M] :
    ∏ p ∈ M.primeFactors, p ^ M.factorization p = M := by
  simpa [Finsupp.prod, Nat.support_factorization] using
    Nat.prod_factorization_pow_eq_self (NeZero.ne M)

private lemma gcd_eq_gcd_of_forall_gcd_pow_eq {M a b : ℕ} [NeZero M]
    (h : ∀ p ∈ M.primeFactors,
      Nat.gcd a (p ^ M.factorization p) = Nat.gcd b (p ^ M.factorization p)) :
    Nat.gcd a M = Nat.gcd b M := by
  have hcop : (M.primeFactors : Set ℕ).Pairwise
      fun p q ↦ Nat.Coprime (p ^ M.factorization p) (q ^ M.factorization q) :=
    fun p hp q hq hpq ↦ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  conv_lhs => rw [← prod_primeFactors_pow_self M]
  conv_rhs => rw [← prod_primeFactors_pow_self M]
  rw [gcd_prod_of_pairwiseCoprime _ a _ hcop, gcd_prod_of_pairwiseCoprime _ b _ hcop]
  exact Finset.prod_congr rfl h

private lemma castHom_pow_dvd_steps_eq_zero {M : ℕ} (Δ : ZMod.ClassicCuboid M)
    {p q : ℕ} (hp : p ∈ M.primeFactors) (hq : q ∈ M.primeFactors) (hpq : q ≠ p) :
    ZMod.castHom (Nat.ordProj_dvd M p) (ZMod (p ^ M.factorization p)) (Δ.steps q) = 0 := by
  have hcop : Nat.Coprime (p ^ M.factorization p) q :=
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq.symm).pow_left _
  have hdvd_div : p ^ M.factorization p ∣ M / q :=
    hcop.dvd_of_dvd_mul_left
      ((Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)).symm ▸ Nat.ordProj_dvd M p)
  rw [ZMod.ClassicCuboid.steps_apply, map_natCast, ZMod.natCast_eq_zero_iff]
  exact dvd_mul_of_dvd_right hdvd_div (Δ.coeff q)

private lemma gcd_steps_val {M : ℕ} (Δ : ZMod.ClassicCuboid M)
    {p : ℕ} (hp : p ∈ M.primeFactors) :
    Nat.gcd (Δ.steps p).val M = M / p := by
  obtain ⟨hc1, hcp⟩ := Δ.coeff_mem p hp
  have hcop : Nat.Coprime (Δ.coeff p) p :=
    ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hc1 hcp)).symm
  rw [ZMod.ClassicCuboid.steps_apply, ZMod.val_natCast,
    ← Nat.gcd_rec M (Δ.coeff p * (M / p)), Nat.gcd_comm]
  conv_lhs => arg 2; rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
  rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]

private lemma pow_pred_dvd_div {M p : ℕ} [NeZero M] (hp : p ∈ M.primeFactors) :
    p ^ (M.factorization p - 1) ∣ M / p := by
  refine Nat.dvd_div_of_mul_dvd ?_
  rw [← pow_succ', Nat.sub_add_cancel
    ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd (NeZero.ne M)
      (Nat.dvd_of_mem_primeFactors hp))]
  exact Nat.ordProj_dvd M p

private lemma gcd_val_pow_pred_congr {M : ℕ} [NeZero M] (Δ : ZMod.ClassicCuboid M)
    {p : ℕ} (hp : p ∈ M.primeFactors) {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ∈ M.primeFactors.powerset) (hS₂ : S₂ ∈ M.primeFactors.powerset) :
    ((Δ.vertex S₁).val : ZMod (p ^ (M.factorization p - 1))) =
      ((Δ.vertex S₂).val : ZMod (p ^ (M.factorization p - 1))) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hP_dvd : p ^ (M.factorization p - 1) ∣ M :=
    (pow_dvd_pow p (Nat.sub_le _ 1)).trans (Nat.ordProj_dvd M p)
  have hstep_zero : ∀ q ∈ M.primeFactors,
      ZMod.castHom hP_dvd (ZMod (p ^ (M.factorization p - 1))) (Δ.steps q) = 0 := by
    intro q hq
    rw [ZMod.ClassicCuboid.steps_apply, map_natCast, ZMod.natCast_eq_zero_iff]
    refine dvd_mul_of_dvd_right ?_ (Δ.coeff q)
    rcases eq_or_ne q p with rfl | hqp
    · exact pow_pred_dvd_div hp
    · have hcop : Nat.Coprime (p ^ (M.factorization p - 1)) q :=
        ((Nat.coprime_primes hp_prime (Nat.prime_of_mem_primeFactors hq)).mpr hqp.symm).pow_left _
      exact hcop.dvd_of_dvd_mul_left
        ((Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)).symm ▸ hP_dvd)
  have hcast_v : ∀ S ∈ M.primeFactors.powerset,
      ((Δ.vertex S).val : ZMod (p ^ (M.factorization p - 1))) =
        ZMod.castHom hP_dvd (ZMod (p ^ (M.factorization p - 1))) Δ.base := fun S hS ↦ by
    rw [ZMod.natCast_val_eq_castHom hP_dvd, ZMod.ClassicCuboid.vertex_apply, map_add, map_sum,
      Finset.sum_eq_zero fun q hq ↦ hstep_zero q (Finset.mem_powerset.mp hS hq), add_zero]
  rw [hcast_v S₁ hS₁, hcast_v S₂ hS₂]

private lemma zmod_cast_val_eq_of_dvd_sub {M P : ℕ} [NeZero M] (hPM : P ∣ M)
    {x y : ZMod M} (hdvd : P ∣ (x - y).val) :
    (x.val : ZMod P) = (y.val : ZMod P) := by
  rw [ZMod.natCast_val_eq_castHom hPM, ZMod.natCast_val_eq_castHom hPM,
    show x = y + (x - y) by ring, map_add,
    ← ZMod.natCast_val_eq_castHom hPM (x - y),
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, add_zero]

private lemma gcd_pow_eq_of_cast_eq {p n β a b : ℕ} (hp : p.Prime) (hβ : β + 2 ≤ n)
    (ha : Nat.gcd a (p ^ n) = p ^ β)
    (hcast : (a : ZMod (p ^ (n - 1))) = (b : ZMod (p ^ (n - 1)))) :
    Nat.gcd b (p ^ n) = p ^ β := by
  set P := p ^ (n - 1)
  have hP_dvd_pn : P ∣ p ^ n := pow_dvd_pow p (Nat.sub_le n 1)
  have hgcd_a_P : Nat.gcd a P = p ^ β :=
    Nat.dvd_antisymm
      ((Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hP_dvd_pn)).trans
        (ha ▸ dvd_rfl))
      (Nat.dvd_gcd (ha ▸ Nat.gcd_dvd_left _ _) (pow_dvd_pow p (by omega)))
  have hgcd_b_P : Nat.gcd b P = p ^ β :=
    (gcd_eq_of_zmod_cast_eq hcast).symm.trans hgcd_a_P
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right b (p ^ n))
  have hk_eq : k = β := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have hpow_dvd_gcd : p ^ (β + 1) ∣ p ^ β :=
        hgcd_b_P ▸ Nat.dvd_gcd
          (((pow_dvd_pow p (Nat.lt_of_not_ge hgt)).trans hk.symm.dvd).trans
            (Nat.gcd_dvd_left _ _))
          (pow_dvd_pow p (by omega))
      have hle := (Nat.pow_le_pow_iff_right hp.one_lt).mp
        (Nat.le_of_dvd (pow_pos hp.pos β) hpow_dvd_gcd)
      omega
    · have hpow_dvd_pk : p ^ β ∣ p ^ k := by
        rw [← hk, ← hgcd_b_P]
        exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hP_dvd_pn)
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp
        (Nat.le_of_dvd (pow_pos hp.pos k) hpow_dvd_pk)
  rw [hk, hk_eq]

/-- **Adjacent-vertex step equality**: if a step function $f$ on $\mathbb{Z}/M\mathbb{Z}$
is evaluated at vertices of a classic $M$-cuboid $\Delta$ whose $p$-adic gcd $\gcd(x_\epsilon,
p^{n_p}) = p^\beta$ is constant ($\beta \le n_p - 1$), then $f(x_{\epsilon_1}) =
f(x_{\epsilon_2})$ for any pair of vertices with $\gcd(x_{\epsilon_1} - x_{\epsilon_2}, M) =
M / p$. -/
theorem isStepFun_cuboid_adjacent_eq {M : ℕ} [NeZero M] {Δ : ZMod.ClassicCuboid M}
    {f : ZMod M → ℝ} (hf : ZMod.IsStepFun M f) {p : ℕ} (hp : p ∈ M.primeFactors)
    {β : ℕ} (hβ : β ≤ M.factorization p - 1)
    (hall : ∀ S ∈ M.primeFactors.powerset,
      Nat.gcd (Δ.vertex S).val (p ^ M.factorization p) = p ^ β)
    {S₁ S₂ : Finset ℕ} (hS₁ : S₁ ∈ M.primeFactors.powerset)
    (hS₂ : S₂ ∈ M.primeFactors.powerset)
    (hpair : Nat.gcd (Δ.vertex S₁ - Δ.vertex S₂).val M = M / p) :
    f (Δ.vertex S₁) = f (Δ.vertex S₂) := by
  refine ZMod.isStepFun_iff.mp hf (gcd_eq_gcd_of_forall_gcd_pow_eq fun q hq ↦ ?_)
  rcases eq_or_ne q p with rfl | hqp
  · rcases lt_or_eq_of_le hβ with hβ_lt | _
    · have hP_dvd_M : q ^ (M.factorization q - 1) ∣ M :=
        (pow_dvd_pow q (Nat.sub_le _ 1)).trans (Nat.ordProj_dvd M q)
      have hcast := zmod_cast_val_eq_of_dvd_sub hP_dvd_M
        ((pow_pred_dvd_div hp).trans (hpair ▸ Nat.gcd_dvd_left _ M))
      rw [hall S₁ hS₁, (gcd_pow_eq_of_cast_eq (Nat.prime_of_mem_primeFactors hp) (by omega)
        (hall S₁ hS₁) hcast).symm]
    · rw [hall S₁ hS₁, hall S₂ hS₂]
  · have hq_dvd_M : q ^ M.factorization q ∣ M := Nat.ordProj_dvd M q
    have hcop : Nat.Coprime (q ^ M.factorization q) p :=
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
        (Nat.prime_of_mem_primeFactors hp)).mpr hqp).pow_left _
    have hq_dvd_div : q ^ M.factorization q ∣ M / p := by
      refine hcop.dvd_of_dvd_mul_left ?_
      rwa [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)]
    exact gcd_eq_of_zmod_cast_eq
      (zmod_cast_val_eq_of_dvd_sub hq_dvd_M (hq_dvd_div.trans (hpair ▸ Nat.gcd_dvd_left _ M)))

/-- **Constant $p$-adic valuation for $\beta \le n_p - 2$**: if $\beta + 2 \le v_p(M)$ (i.e.,
$v_p(M) \ge 2$ and $\beta \le v_p(M) - 2$) and some vertex of $\Delta$ satisfies
$\gcd(x_{\epsilon_0}, p^{v_p(M)}) = p^\beta$, then every vertex of $\Delta$ satisfies
$\gcd(x_\epsilon, p^{v_p(M)}) = p^\beta$. -/
theorem cuboid_gcd_pow_const_of_le_sub_two {M : ℕ} [NeZero M] {Δ : ZMod.ClassicCuboid M}
    {p β : ℕ} (hp : p ∈ M.primeFactors) (hβ : β + 2 ≤ M.factorization p)
    (hex : ∃ S₀ ∈ M.primeFactors.powerset,
      Nat.gcd (Δ.vertex S₀).val (p ^ M.factorization p) = p ^ β) :
    ∀ S ∈ M.primeFactors.powerset,
      Nat.gcd (Δ.vertex S).val (p ^ M.factorization p) = p ^ β := by
  obtain ⟨S₀, hS₀, hgcd₀⟩ := hex
  intro S hS
  exact gcd_pow_eq_of_cast_eq (Nat.prime_of_mem_primeFactors hp) hβ hgcd₀
    (gcd_val_pow_pred_congr Δ hp hS₀ hS)

/-- Adjacent-vertex step equality deduced from a single vertex having $p$-adic valuation
$\beta \le v_p(M) - 2$. -/
theorem isStepFun_cuboid_adjacent_eq_of_le_sub_two {M : ℕ} [NeZero M]
    {Δ : ZMod.ClassicCuboid M} {f : ZMod M → ℝ} (hf : ZMod.IsStepFun M f)
    {p : ℕ} (hp : p ∈ M.primeFactors) {β : ℕ} (hβ : β + 2 ≤ M.factorization p)
    (hex : ∃ S₀ ∈ M.primeFactors.powerset,
      Nat.gcd (Δ.vertex S₀).val (p ^ M.factorization p) = p ^ β)
    {S₁ S₂ : Finset ℕ} (hS₁ : S₁ ∈ M.primeFactors.powerset)
    (hS₂ : S₂ ∈ M.primeFactors.powerset)
    (hpair : Nat.gcd (Δ.vertex S₁ - Δ.vertex S₂).val M = M / p) :
    f (Δ.vertex S₁) = f (Δ.vertex S₂) :=
  isStepFun_cuboid_adjacent_eq hf hp (by omega)
    (cuboid_gcd_pow_const_of_le_sub_two hp hβ hex) hS₁ hS₂ hpair

/-- **Constant-exponent cuboid nullity**: if $f$ is a step function on $\mathbb{Z}/M\mathbb{Z}$
and $\Delta$ is a classic $M$-cuboid with $\gcd(x_\epsilon, p^{v_p(M)}) = p^\beta$ ($\beta \le
v_p(M) - 1$) at all vertices, then `ZMod.realCuboidEval M f Δ = 0`. -/
theorem realCuboidEval_eq_zero_of_forall_gcd_pow_eq {M : ℕ} [NeZero M]
    {Δ : ZMod.ClassicCuboid M} {f : ZMod M → ℝ} (hf : ZMod.IsStepFun M f)
    {p : ℕ} (hp : p ∈ M.primeFactors) {β : ℕ} (hβ : β ≤ M.factorization p - 1)
    (hall : ∀ S ∈ M.primeFactors.powerset,
      Nat.gcd (Δ.vertex S).val (p ^ M.factorization p) = p ^ β) :
    ZMod.realCuboidEval M f Δ = 0 := by
  rw [realCuboidEval_eq_sum_cuboidVertexVec]
  set J := M.primeFactors.erase p
  have hpJ : p ∉ J := Finset.notMem_erase p M.primeFactors
  rw [← Finset.insert_erase hp, Finset.powerset_insert, Finset.sum_union]
  · have himg :
        (∑ S ∈ J.powerset.image (insert p),
            (-1 : ℝ) ^ S.card * f (cuboidVertexVec M Δ S)) =
          ∑ S ∈ J.powerset,
            (-1 : ℝ) ^ (insert p S).card * f (cuboidVertexVec M Δ (insert p S)) :=
      Finset.sum_image fun S₁ hS₁ S₂ hS₂ heq ↦ by
        have hp₁ : p ∉ S₁ := fun h ↦ hpJ (Finset.mem_powerset.mp hS₁ h)
        have hp₂ : p ∉ S₂ := fun h ↦ hpJ (Finset.mem_powerset.mp hS₂ h)
        simpa [Finset.erase_insert hp₁, Finset.erase_insert hp₂] using congrArg (·.erase p) heq
    rw [himg, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hpS : p ∉ S := fun h ↦ hpJ (Finset.mem_powerset.mp hS h)
    have hSJ : S ⊆ M.primeFactors := (Finset.mem_powerset.mp hS).trans (Finset.erase_subset _ _)
    have hpair : Nat.gcd (Δ.vertex (insert p S) - Δ.vertex S).val M = M / p := by
      rw [show Δ.vertex (insert p S) - Δ.vertex S = Δ.steps p by
        rw [ZMod.ClassicCuboid.vertex_apply, ZMod.ClassicCuboid.vertex_apply, Finset.sum_insert hpS]
        ring]
      exact gcd_steps_val Δ hp
    have hfeq : f (Δ.vertex (insert p S)) = f (Δ.vertex S) :=
      isStepFun_cuboid_adjacent_eq hf hp hβ hall
        (Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hp, hSJ⟩))
        (Finset.mem_powerset.mpr hSJ) hpair
    simp only [cuboidVertexVec_apply, Finset.card_insert_of_notMem hpS, pow_succ, hfeq]
    ring
  · refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
    rcases Finset.mem_image.mp hS₂ with ⟨T, _, rfl⟩
    exact hpJ (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self p T))

end AdjacentVerticesAndNullity

/-! ### Section 3.3: Zero-Vertex Cuboid Test and Practical Formulas -/

section ZeroVertexCuboidTest

/-- The canonical zero-base classic $M$-cuboid with base $0$ and unit step multipliers
$c_p = 1$ for every prime factor $p \mid M$. -/
def canonicalZeroCuboid (M : ℕ) : ZMod.ClassicCuboid M where
  base := 0
  coeff := fun _ ↦ 1
  coeff_mem := fun _ hp ↦ ⟨le_rfl, (Nat.prime_of_mem_primeFactors hp).one_lt⟩

/-- Definitional formula for `canonicalZeroCuboid`. -/
theorem canonicalZeroCuboid_def (M : ℕ) :
    canonicalZeroCuboid M =
      ⟨0, fun _ ↦ 1, fun _ hp ↦ ⟨le_rfl, (Nat.prime_of_mem_primeFactors hp).one_lt⟩⟩ := by rfl

/-- Base vertex of `canonicalZeroCuboid M` is `0`. -/
@[simp, grind =]
theorem canonicalZeroCuboid_base (M : ℕ) : (canonicalZeroCuboid M).base = 0 := by rfl

/-- Step multipliers of `canonicalZeroCuboid M` are identically `1`. -/
@[simp, grind =]
theorem canonicalZeroCuboid_coeff (M p : ℕ) : (canonicalZeroCuboid M).coeff p = 1 := by rfl

/-- Steps of `canonicalZeroCuboid M` are `(M / p : ZMod M)`. -/
theorem canonicalZeroCuboid_steps (M p : ℕ) :
    (canonicalZeroCuboid M).steps p = ((M / p : ℕ) : ZMod M) := by
  rw [ZMod.ClassicCuboid.steps_apply, canonicalZeroCuboid_coeff, one_mul]

/-- Vertices of `canonicalZeroCuboid M` are `∑ p ∈ S, ((M / p : ℕ) : ZMod M)`. -/
theorem canonicalZeroCuboid_vertex (M : ℕ) (S : Finset ℕ) :
    (canonicalZeroCuboid M).vertex S = ∑ p ∈ S, ((M / p : ℕ) : ZMod M) := by
  rw [ZMod.ClassicCuboid.vertex_apply, canonicalZeroCuboid_base, zero_add]
  exact Finset.sum_congr rfl fun p _ ↦ canonicalZeroCuboid_steps M p

/-- Zero belongs to the vertex set of `canonicalZeroCuboid M` for every $M$. -/
theorem zero_mem_canonicalZeroCuboid_vertices (M : ℕ) :
    (0 : ZMod M) ∈ (canonicalZeroCuboid M).vertices := by
  rw [ZMod.ClassicCuboid.mem_vertices_iff]
  exact ⟨∅, Finset.empty_subset _, by rw [canonicalZeroCuboid_vertex, Finset.sum_empty]⟩

/-- When $M = 1$, every classic $1$-cuboid contains `0` as a vertex (since `ZMod 1` is a
subsingleton). -/
theorem zero_mem_vertices_of_one (Δ : ZMod.ClassicCuboid 1) :
    (0 : ZMod 1) ∈ Δ.vertices :=
  (ZMod.ClassicCuboid.mem_vertices_iff Δ 0).mpr
    ⟨∅, Finset.empty_subset _, Subsingleton.elim _ _⟩

private lemma sum_castHom_pow_steps {M : ℕ} (Δ : ZMod.ClassicCuboid M)
    {p : ℕ} (hp : p ∈ M.primeFactors) {U : Finset ℕ} (hU : U ⊆ M.primeFactors) :
    ∑ q ∈ U, ZMod.castHom (Nat.ordProj_dvd M p) (ZMod (p ^ M.factorization p)) (Δ.steps q) =
      if p ∈ U then
        ZMod.castHom (Nat.ordProj_dvd M p) (ZMod (p ^ M.factorization p)) (Δ.steps p)
      else 0 := by
  by_cases hpU : p ∈ U
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpU h, Finset.sum_eq_single p]
    · exact fun q hq hqp ↦ castHom_pow_dvd_steps_eq_zero Δ hp (hU hq) hqp
    · exact fun hmem ↦ absurd hpU hmem
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpU]
    exact Finset.sum_eq_zero fun q hq ↦
      castHom_pow_dvd_steps_eq_zero Δ hp (hU hq) (fun h ↦ hpU (h ▸ hq))

private lemma symmDiff_subset_of_subset {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hA : A ⊆ C) (hB : B ⊆ C) : symmDiff A B ⊆ C := fun _ hx ↦
  (Finset.mem_symmDiff.mp hx).elim (fun h ↦ hA h.1) (fun h ↦ hB h.1)

private lemma realCuboidEval_eq_neg_one_pow_mul_canonicalZeroCuboid {M : ℕ} [NeZero M]
    {f : ZMod M → ℝ} (hf : ZMod.IsStepFun M f) (Δ : ZMod.ClassicCuboid M)
    {S₀ : Finset ℕ} (hS₀ : S₀ ⊆ M.primeFactors) (hv₀ : Δ.vertex S₀ = 0) :
    ZMod.realCuboidEval M f Δ =
      (-1 : ℝ) ^ S₀.card * ZMod.realCuboidEval M f (canonicalZeroCuboid M) := by
  rw [realCuboidEval_eq_sum_cuboidVertexVec, realCuboidEval_eq_sum_cuboidVertexVec,
    Finset.mul_sum]
  refine Finset.sum_bij (fun S _ ↦ symmDiff S S₀)
    (fun S hS ↦ Finset.mem_powerset.mpr (symmDiff_subset_of_subset (Finset.mem_powerset.mp hS) hS₀))
    (fun _ _ _ _ h ↦ by simpa [symmDiff_symmDiff_cancel_right] using congrArg (symmDiff · S₀) h)
    (fun T hT ↦ ⟨symmDiff T S₀,
      Finset.mem_powerset.mpr (symmDiff_subset_of_subset (Finset.mem_powerset.mp hT) hS₀),
      by rw [symmDiff_symmDiff_cancel_right]⟩)
    fun S hS ↦ ?_
  have hS_sub : S ⊆ M.primeFactors := Finset.mem_powerset.mp hS
  set T := symmDiff S S₀
  have hT_sub : T ⊆ M.primeFactors := symmDiff_subset_of_subset hS_sub hS₀
  have hcard : S.card + S₀.card = T.card + 2 * (S ∩ S₀).card := by
    have hT_card : T.card = (S \ S₀).card + (S₀ \ S).card := by
      rw [show T = (S \ S₀) ∪ (S₀ \ S) from Finset.symmDiff_def S S₀,
        Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    have h1 := Finset.card_sdiff_add_card_inter S S₀
    have h2 := Finset.card_sdiff_add_card_inter S₀ S
    rw [Finset.inter_comm] at h2; omega
  have hsign : (-1 : ℝ) ^ S.card = (-1 : ℝ) ^ S₀.card * (-1 : ℝ) ^ T.card := by
    have h1 : (-1 : ℝ) ^ (S.card + S₀.card) = (-1 : ℝ) ^ (T.card + 2 * (S ∩ S₀).card) := by
      rw [hcard]
    rw [pow_add, pow_add, pow_mul, neg_one_sq, one_pow, mul_one] at h1
    calc (-1 : ℝ) ^ S.card
        = (-1 : ℝ) ^ S.card * ((-1 : ℝ) ^ S₀.card * (-1 : ℝ) ^ S₀.card) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : ℝ) ^ S₀.card * ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S₀.card) := by ring
      _ = (-1 : ℝ) ^ S₀.card * (-1 : ℝ) ^ T.card := by rw [h1]
  have hval_eq : f (cuboidVertexVec M Δ S) = f (cuboidVertexVec M (canonicalZeroCuboid M) T) := by
    refine ZMod.isStepFun_iff.mp hf (gcd_eq_gcd_of_forall_gcd_pow_eq fun p hp ↦ ?_)
    simp only [cuboidVertexVec_apply]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ^ M.factorization p ∣ M := Nat.ordProj_dvd M p
    set P := p ^ M.factorization p
    have : NeZero P := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
    let φ := ZMod.castHom hp_dvd (ZMod P)
    have hφ_S : φ (Δ.vertex S) =
        (if p ∈ S then φ (Δ.steps p) else 0) - (if p ∈ S₀ then φ (Δ.steps p) else 0) := by
      rw [show Δ.vertex S = Δ.vertex S - Δ.vertex S₀ by rw [hv₀, sub_zero],
        ZMod.ClassicCuboid.vertex_apply, ZMod.ClassicCuboid.vertex_apply,
        show (Δ.base + ∑ q ∈ S, Δ.steps q) - (Δ.base + ∑ q ∈ S₀, Δ.steps q) =
          (∑ q ∈ S, Δ.steps q) - ∑ q ∈ S₀, Δ.steps q by ring,
        map_sub, map_sum, map_sum,
        sum_castHom_pow_steps Δ hp hS_sub, sum_castHom_pow_steps Δ hp hS₀]
    have hφ_T : φ ((canonicalZeroCuboid M).vertex T) =
        if p ∈ T then φ ((canonicalZeroCuboid M).steps p) else 0 := by
      rw [ZMod.ClassicCuboid.vertex_apply, canonicalZeroCuboid_base, zero_add, map_sum,
        sum_castHom_pow_steps (canonicalZeroCuboid M) hp hT_sub]
    rw [gcd_castHom_val_eq hp_dvd (Δ.vertex S),
      gcd_castHom_val_eq hp_dvd ((canonicalZeroCuboid M).vertex T), hφ_S, hφ_T]
    obtain ⟨hc1, hcp⟩ := Δ.coeff_mem p hp
    have hcop : Nat.Coprime (Δ.coeff p) p :=
      (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc1 hcp)).symm
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (Δ.coeff p) P).mpr (hcop.pow_right _)
    have hsteps_rel : φ (Δ.steps p) = (u : ZMod P) * φ ((canonicalZeroCuboid M).steps p) := by
      rw [ZMod.ClassicCuboid.steps_apply, canonicalZeroCuboid_steps, map_natCast, map_natCast,
        Nat.cast_mul, hu]
    by_cases hpT : p ∈ T
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpT h]
      rcases (show p ∈ S ∧ p ∉ S₀ ∨ p ∈ S₀ ∧ p ∉ S by simpa [T, Finset.mem_symmDiff] using hpT)
        with ⟨hpS, hpS₀⟩ | ⟨hpS₀, hpS⟩
      · simp only [hpS, ↓reduceIte, hpS₀, sub_zero, hsteps_rel]
        exact gcd_unit_mul_val_mod u _
      · simp only [hpS, ↓reduceIte, hpS₀, zero_sub, hsteps_rel]
        rw [show -((u : ZMod P) * φ ((canonicalZeroCuboid M).steps p)) =
          ((-u : (ZMod P)ˣ) : ZMod P) * φ ((canonicalZeroCuboid M).steps p) by simp]
        exact gcd_unit_mul_val_mod (-u) _
    · have hiff : p ∈ S ↔ p ∈ S₀ := by
        have hnot : ¬ (p ∈ S ∧ p ∉ S₀ ∨ p ∈ S₀ ∧ p ∉ S) := by
          simpa [T, Finset.mem_symmDiff] using hpT
        tauto
      simp [hpT, hiff]
  rw [hsign, hval_eq]; ring

/-- **Zero-vertex cuboid test for step functions**: when $f : \mathbb{Z}/M\mathbb{Z} \to
\mathbb{R}$ is an exact-$\gcd$ step function, the following are equivalent:
1. $\Phi_M(X) \mid F(X)$ in $\mathbb{R}[X]$;
2. `ZMod.realCuboidEval M f Δ = 0` for every classic $M$-cuboid $\Delta$ having $0$ as a vertex;
3. `ZMod.realCuboidEval M f Δ = 0` for at least one classic $M$-cuboid $\Delta$ having $0$ as a
   vertex. -/
theorem cyclotomic_real_dvd_tfae_of_isStepFun {M : ℕ} [NeZero M] {f : ZMod M → ℝ}
    (hf : ZMod.IsStepFun M f) :
    [Polynomial.cyclotomic M ℝ ∣ ZMod.realMaskPoly M f,
      ∀ Δ : ZMod.ClassicCuboid M, (0 : ZMod M) ∈ Δ.vertices → ZMod.realCuboidEval M f Δ = 0,
      ∃ Δ : ZMod.ClassicCuboid M, (0 : ZMod M) ∈ Δ.vertices ∧
        ZMod.realCuboidEval M f Δ = 0].TFAE := by
  tfae_have 1 → 2 := fun hdvd Δ _ ↦
    (cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid f).mp hdvd Δ
  tfae_have 2 → 3 := fun hall ↦
    ⟨canonicalZeroCuboid M, zero_mem_canonicalZeroCuboid_vertices M,
      hall (canonicalZeroCuboid M) (zero_mem_canonicalZeroCuboid_vertices M)⟩
  tfae_have 3 → 2 := by
    rintro ⟨Δ₀, h0, heval0⟩ Δ hΔ
    obtain ⟨S₀, hS₀, hv₀⟩ := (ZMod.ClassicCuboid.mem_vertices_iff Δ₀ 0).mp h0
    obtain ⟨S, hS, hv⟩ := (ZMod.ClassicCuboid.mem_vertices_iff Δ 0).mp hΔ
    have heq₀ := realCuboidEval_eq_neg_one_pow_mul_canonicalZeroCuboid hf Δ₀ hS₀ hv₀
    have heq := realCuboidEval_eq_neg_one_pow_mul_canonicalZeroCuboid hf Δ hS hv
    rw [heval0] at heq₀
    rw [heq, (mul_eq_zero.mp heq₀.symm).resolve_left (pow_ne_zero _ (by norm_num)), mul_zero]
  tfae_have 2 → 1 := fun hall ↦ by
    rw [cyclotomic_real_dvd_realMaskPoly_iff_forall_cuboid]
    intro Δ
    by_cases hpow : ∀ p ∈ M.primeFactors,
        ∃ S ∈ M.primeFactors.powerset, p ^ M.factorization p ∣ (Δ.vertex S).val
    · have hex : ∀ p : ℕ, ∃ S : Finset ℕ, S ∈ M.primeFactors.powerset ∧
          (p ∈ M.primeFactors → p ^ M.factorization p ∣ (Δ.vertex S).val) := fun p ↦ by
        by_cases hp : p ∈ M.primeFactors
        · obtain ⟨S, hS, hd⟩ := hpow p hp; exact ⟨S, hS, fun _ ↦ hd⟩
        · exact ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), fun h ↦ absurd h hp⟩
      choose S_fun hS_fun using hex
      set S_star := M.primeFactors.filter fun p ↦ p ∈ S_fun p
      have hS_star_sub : S_star ⊆ M.primeFactors := Finset.filter_subset _ _
      have hzero : Δ.vertex S_star = 0 := by
        have hdvd_all : ∀ p ∈ M.primeFactors, p ^ M.factorization p ∣ (Δ.vertex S_star).val := by
          intro p hp
          have hp_dvd : p ^ M.factorization p ∣ M := Nat.ordProj_dvd M p
          let φ := ZMod.castHom hp_dvd (ZMod (p ^ M.factorization p))
          have hφ_eq : φ (Δ.vertex S_star) = φ (Δ.vertex (S_fun p)) := by
            rw [ZMod.ClassicCuboid.vertex_apply, ZMod.ClassicCuboid.vertex_apply, map_add,
              map_add, map_sum, map_sum, sum_castHom_pow_steps Δ hp hS_star_sub,
              sum_castHom_pow_steps Δ hp (Finset.mem_powerset.mp (hS_fun p).1)]
            simp only [show p ∈ S_star ↔ p ∈ S_fun p by simp [S_star, hp]]
          have hφ_zero : φ (Δ.vertex (S_fun p)) = 0 := by
            rw [← ZMod.natCast_val_eq_castHom hp_dvd, ZMod.natCast_eq_zero_iff]
            exact (hS_fun p).2 hp
          rw [hφ_zero] at hφ_eq
          rwa [← ZMod.natCast_val_eq_castHom hp_dvd, ZMod.natCast_eq_zero_iff] at hφ_eq
        have hM_dvd : M ∣ (Δ.vertex S_star).val := by
          conv_lhs => rw [← prod_primeFactors_pow_self M]
          exact prod_nat_dvd_of_coprime M.primeFactors _ _ (fun p hp q hq hpq ↦
            ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
              (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _) hdvd_all
        exact ZMod.val_injective M (by simpa using Nat.eq_zero_of_dvd_of_lt hM_dvd (ZMod.val_lt _))
      exact hall Δ ((ZMod.ClassicCuboid.mem_vertices_iff Δ 0).mpr ⟨S_star, hS_star_sub, hzero⟩)
    · push Not at hpow
      obtain ⟨p, hp, hndvd⟩ := hpow
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      set n := M.factorization p
      have hn_pos : 1 ≤ n :=
        hp_prime.factorization_pos_of_dvd (NeZero.ne M) (Nat.dvd_of_mem_primeFactors hp)
      obtain ⟨β, hβ_le, hβ_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp
        (Nat.gcd_dvd_right (Δ.vertex ∅).val (p ^ n))
      have hβ_lt : β ≤ n - 1 := by
        have hne : β ≠ n := fun hEq ↦ hndvd ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
          (hEq ▸ hβ_eq ▸ Nat.gcd_dvd_left _ _)
        omega
      by_cases hβ_sub2 : β + 2 ≤ n
      · exact realCuboidEval_eq_zero_of_forall_gcd_pow_eq hf hp hβ_lt
          (cuboid_gcd_pow_const_of_le_sub_two hp hβ_sub2
            ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), hβ_eq⟩)
      · refine realCuboidEval_eq_zero_of_forall_gcd_pow_eq hf hp (le_refl (n - 1)) fun S hS ↦ ?_
        obtain ⟨βS, hβS_le, hβS_eq⟩ := (Nat.dvd_prime_pow hp_prime).mp
          (Nat.gcd_dvd_right (Δ.vertex S).val (p ^ n))
        have hβS_ne_n : βS ≠ n := fun hEq ↦ hndvd S hS (hEq ▸ hβS_eq ▸ Nat.gcd_dvd_left _ _)
        have hβS_not_sub2 : ¬ (βS + 2 ≤ n) := fun hsub2 ↦ by
          have h0 := cuboid_gcd_pow_const_of_le_sub_two hp hsub2 ⟨S, hS, hβS_eq⟩ ∅
            (Finset.mem_powerset.mpr (Finset.empty_subset _))
          rw [hβ_eq] at h0
          have := (Nat.pow_right_injective hp_prime.one_lt) h0
          omega
        rw [hβS_eq, show βS = n - 1 by omega]
  tfae_finish

/-- Equivalence between $\Phi_M(X) \mid F(X)$ and vanishing of `ZMod.realCuboidEval M f` on
the single cuboid `canonicalZeroCuboid M` for any step function $f$. -/
theorem cyclotomic_real_dvd_iff_realCuboidEval_canonicalZeroCuboid {M : ℕ} [NeZero M]
    {f : ZMod M → ℝ} (hf : ZMod.IsStepFun M f) :
    Polynomial.cyclotomic M ℝ ∣ ZMod.realMaskPoly M f ↔
      ZMod.realCuboidEval M f (canonicalZeroCuboid M) = 0 := by
  have h12 : Polynomial.cyclotomic M ℝ ∣ ZMod.realMaskPoly M f ↔
      ∀ Δ : ZMod.ClassicCuboid M, (0 : ZMod M) ∈ Δ.vertices → ZMod.realCuboidEval M f Δ = 0 :=
    (cyclotomic_real_dvd_tfae_of_isStepFun hf).out 1 2
  have h31 : (∃ Δ : ZMod.ClassicCuboid M, (0 : ZMod M) ∈ Δ.vertices ∧
      ZMod.realCuboidEval M f Δ = 0) ↔ Polynomial.cyclotomic M ℝ ∣ ZMod.realMaskPoly M f :=
    (cyclotomic_real_dvd_tfae_of_isStepFun hf).out 3 1
  exact ⟨fun h ↦ h12.mp h (canonicalZeroCuboid M) (zero_mem_canonicalZeroCuboid_vertices M),
    fun h ↦ h31.mp ⟨canonicalZeroCuboid M, zero_mem_canonicalZeroCuboid_vertices M, h⟩⟩

private lemma sum_powerset_pair {α : Type*} [AddCommMonoid α] {p q : ℕ} (hpq : p ≠ q)
    (g : Finset ℕ → α) :
    ∑ S ∈ ({p, q} : Finset ℕ).powerset, g S = g ∅ + g {p} + g {q} + g {p, q} := by
  have hpq' : p ∉ ({q} : Finset ℕ) := by simp [hpq]
  have hpow_q : ({q} : Finset ℕ).powerset = {∅, {q}} := by ext S; simp [Finset.subset_singleton_iff]
  have hne_q : (∅ : Finset ℕ) ∉ ({({q} : Finset ℕ)} : Finset (Finset ℕ)) := by simp
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image (fun S₁ h₁ S₂ h₂ heq ↦ by
      have hp₁ : p ∉ S₁ := fun h ↦ hpq' (Finset.mem_powerset.mp h₁ h)
      have hp₂ : p ∉ S₂ := fun h ↦ hpq' (Finset.mem_powerset.mp h₂ h)
      simpa [Finset.erase_insert hp₁, Finset.erase_insert hp₂] using congrArg (·.erase p) heq),
      hpow_q]
    simp_rw [Finset.sum_insert hne_q, Finset.sum_singleton]
    rw [show insert p (∅ : Finset ℕ) = {p} from rfl,
      show insert p ({q} : Finset ℕ) = {p, q} from rfl]
    abel
  · refine Finset.disjoint_left.mpr fun S h₁ h₂ ↦ ?_
    rcases Finset.mem_image.mp h₂ with ⟨T, _, rfl⟩
    exact hpq' (Finset.mem_powerset.mp h₁ (Finset.mem_insert_self p T))

/-- **Practical criterion for two-prime divisors**: for a step function $f$ on
$\mathbb{Z}/M\mathbb{Z}$ and $N \mid M$ with exactly two distinct prime factors
$\{p, q\}$, $\Phi_N(X) \mid F(X)$ if and only if
$f_N(0) - f_N(N/p) - f_N(N/q) + f_N(N/(pq)) = 0$. -/
theorem cyclotomic_real_dvd_iff_two_prime_eval {M N p q : ℕ} [NeZero M] {f : ZMod M → ℝ}
    (hf : ZMod.IsStepFun M f) (hNM : N ∣ M) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpf : N.primeFactors = {p, q}) :
    Polynomial.cyclotomic N ℝ ∣ ZMod.realMaskPoly M f ↔
      ZMod.inducedRealWeight N f 0 -
        ZMod.inducedRealWeight N f ((N / p : ℕ) : ZMod N) -
        ZMod.inducedRealWeight N f ((N / q : ℕ) : ZMod N) +
        ZMod.inducedRealWeight N f ((N / (p * q) : ℕ) : ZMod N) = 0 := by
  have hN0 : N ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne M) hNM
  have : NeZero N := ⟨hN0⟩
  have hfN : ZMod.IsStepFun N (ZMod.inducedRealWeight N f) := isStepFun_inducedRealWeight hNM hf
  rw [← ZMod.cyclotomic_real_dvd_realMaskPoly_inducedRealWeight_iff hNM dvd_rfl f,
    cyclotomic_real_dvd_iff_realCuboidEval_canonicalZeroCuboid hfN,
    realCuboidEval_eq_sum_cuboidVertexVec, hpf, sum_powerset_pair hpq]
  simp only [cuboidVertexVec_apply, Finset.card_empty, pow_zero, one_mul,
    canonicalZeroCuboid_vertex, Finset.sum_empty, Finset.card_singleton, pow_one,
    Finset.sum_singleton, Finset.card_pair hpq, Finset.sum_pair hpq]
  have hpqN : p * q ∣ N :=
    ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
      (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  set K := N / (p * q)
  have hN_eq : p * q * K = N := Nat.mul_div_cancel' hpqN
  have hcop_sum : Nat.Coprime (p + q) (p * q) := by
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr fun h ↦ hpq
        ((hq.eq_one_or_self_of_dvd p ((Nat.dvd_add_right dvd_rfl).mp h)).resolve_left hp.ne_one)
    · rw [Nat.coprime_comm]
      exact hq.coprime_iff_not_dvd.mpr fun h ↦ hpq.symm
        ((hp.eq_one_or_self_of_dvd q ((Nat.dvd_add_left dvd_rfl).mp h)).resolve_left hq.ne_one)
  have hgcd_pq :
      Nat.gcd (((N / p : ℕ) : ZMod N) + ((N / q : ℕ) : ZMod N)).val N =
        Nat.gcd ((K : ℕ) : ZMod N).val N := by
    have hK_lt : K < N :=
      Nat.div_lt_self (Nat.pos_of_ne_zero hN0) (by nlinarith [hp.two_le, hq.two_le])
    have hNp : N / p = q * K := Nat.div_eq_of_eq_mul_left hp.pos (by rw [← hN_eq]; ring)
    have hNq : N / q = p * K := Nat.div_eq_of_eq_mul_left hq.pos (by rw [← hN_eq]; ring)
    have hadd_cast :
        ((N / p : ℕ) : ZMod N) + ((N / q : ℕ) : ZMod N) = (((p + q) * K : ℕ) : ZMod N) := by
      rw [hNp, hNq]; push_cast; ring
    rw [hadd_cast, ZMod.val_natCast, ZMod.val_natCast_of_lt hK_lt,
      ← Nat.gcd_rec N ((p + q) * K), Nat.gcd_comm, Nat.gcd_eq_left (Nat.div_dvd_of_dvd hpqN)]
    conv_lhs => arg 2; rw [← hN_eq, mul_comm (p * q) K]
    rw [mul_comm (p + q) K, Nat.gcd_mul_left, hcop_sum.gcd_eq_one, mul_one]
  rw [ZMod.isStepFun_iff.mp hfN hgcd_pq]
  ring_nf

/-- **Practical criterion for prime-power divisors**: for a step function $f$ on
$\mathbb{Z}/M\mathbb{Z}$ and a prime power $N = p^\alpha \mid M$ with $\alpha \ge 1$,
$\Phi_N(X) \mid F(X)$ if and only if $f_N(0) = f_N(p^{\alpha - 1})$. -/
theorem cyclotomic_real_dvd_iff_prime_pow_eval {M N p α : ℕ} [NeZero M] {f : ZMod M → ℝ}
    (hf : ZMod.IsStepFun M f) (hp : p.Prime) (hα : 1 ≤ α) (hN : N = p ^ α) (hNM : N ∣ M) :
    Polynomial.cyclotomic N ℝ ∣ ZMod.realMaskPoly M f ↔
      ZMod.inducedRealWeight N f 0 =
        ZMod.inducedRealWeight N f ((p ^ (α - 1) : ℕ) : ZMod N) := by
  subst hN
  have : NeZero (p ^ α) := ⟨(pow_pos hp.pos α).ne'⟩
  have hfN : ZMod.IsStepFun (p ^ α) (ZMod.inducedRealWeight (p ^ α) f) :=
    isStepFun_inducedRealWeight hNM hf
  rw [← ZMod.cyclotomic_real_dvd_realMaskPoly_inducedRealWeight_iff hNM dvd_rfl f,
    cyclotomic_real_dvd_iff_realCuboidEval_canonicalZeroCuboid hfN,
    realCuboidEval_eq_sum_cuboidVertexVec, Nat.primeFactors_prime_pow (by omega : α ≠ 0) hp]
  have hpow : ({p} : Finset ℕ).powerset = {∅, {p}} := by
    ext S; simp [Finset.subset_singleton_iff]
  have hne : (∅ : Finset ℕ) ∉ ({({p} : Finset ℕ)} : Finset (Finset ℕ)) := by simp
  have hdiv : p ^ α / p = p ^ (α - 1) :=
    Nat.div_eq_of_eq_mul_left hp.pos (by rw [← pow_succ, Nat.sub_add_cancel hα])
  rw [hpow, Finset.sum_insert hne, Finset.sum_singleton]
  simp only [cuboidVertexVec_apply, Finset.card_empty, pow_zero, one_mul,
    canonicalZeroCuboid_vertex, Finset.sum_empty, Finset.card_singleton, pow_one,
    Finset.sum_singleton, hdiv, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]

end ZeroVertexCuboidTest

end Papers.arxiv_2411_03854
