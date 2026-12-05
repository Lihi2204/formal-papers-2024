module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16379.PrimeDegLifting

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Non-Lifting Classification for $V_p(p^r)$ when $r \ge 2$ and $(p, r) \ne (2, 2)$

Proves the true non-lifting half of `Proposition \label{noplift}` (`LiftingRepresentations.tex`,
lines 494--555): $V_p(p^r)$ fails to lift to $\mathbb{Z}/p^s\mathbb{Z}$ ($s \ge 2$),
$\mathbb{Z}_p$, and $\mathbb{Q}_p$ whenever $r \ge 2$ and $(p, r) \ne (2, 2)$. Together with
`PrimeDegLifting.lean`, this establishes the exact corrected equivalence:
$$V_p(p^r)\text{ lifts to }\mathbb{Z}/p^s\mathbb{Z}\ (s \ge 2)\text{ / }\mathbb{Z}_p\text{ / }
\mathbb{Q}_p \iff r = 1 \lor (p, r) = (2, 2).$$

Our proof derives the contradiction algebraically for all $(p, r)$ with $r \ge 2$ and
$(p, r) \ne (2, 2)$ directly from `orderP_row1` and `pi0_commutator` (using $c^2$ alongside $c$
for $p = 2, r \ge 3$ and bypassing the misprinted `(4.5.2)` for odd $p$), covering $(p, r) = (3, 2)$
without computer verification.

## Main declarations

- `Papers.arxiv_2411_16379.not_liftsModPow_two_polyRepFp_charTwo_prime`: non-lifting of
  $V_2(2^r)$ for $r \ge 3$.
- `Papers.arxiv_2411_16379.not_liftsModPow_two_polyRepFp_odd_prime`: non-lifting of
  $V_p(p^r)$ for odd primes $p$ and $r \ge 2$.
- `Papers.arxiv_2411_16379.not_liftsModPow_two_polyRepFp_prime_deg`,
  `Papers.arxiv_2411_16379.not_liftsModPow_polyRepFp_prime_deg`,
  `Papers.arxiv_2411_16379.not_liftsToPadic_polyRepFp_prime_deg`,
  `Papers.arxiv_2411_16379.polyRepFp_prime_deg_lifting_iff`: complete lifting classification
  for $V_p(p^r)$.

## Source correspondence & errata

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 4, `Proposition \label{noplift}`
  (lines 494--555, equations `(4.5.1)` and `(4.5.2)`).
- Refutes the literal claim of `Proposition \label{noplift}` ($r = 1 \land p = 2$): both $V_p(p)$
  for every odd prime $p$ and $V_2(4)$ lift to $\mathbb{Z}_p$, $\mathbb{Q}_p$, and
  $\mathbb{Z}/p^s\mathbb{Z}$ (`PrimeDegLifting.lean`).
- In `(4.5.2)` (line 542) and lines 518/530/548, the exponents and $p = 2$ boundary terms differ
  from the exact commutator blocks; our proof works directly from `orderP_row1` and
  `pi0_commutator`.
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix

section Helpers

private lemma pi0_mul_smul_one_nl {p r : ℕ} [Fact p.Prime] (hr : 1 ≤ r)
    (M : Matrix (Fin r) (Fin r) (ZMod p)) (c : ZMod p) :
    pi0 p r hr (M * (c • (1 : Matrix (Fin r) (Fin r) (ZMod p)))) =
      algebraMap (ZMod p) (GaloisField p r) c * pi0 p r hr M := by
  rw [mul_smul_comm, Matrix.mul_one, map_smul, Algebra.smul_def]

private lemma unit_zpow_ne_of_lt_orderOf_nl {G : Type*} [Group G] {N : ℕ} (lam : G)
    (hord : orderOf lam = N) {e : ℤ} (hpos : 0 < e) (hlt : e < N) :
    lam ^ e ≠ 1 := by
  intro heq
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
  rw [zpow_natCast] at heq
  have hdvd := orderOf_dvd_of_pow_eq_one heq
  rw [hord] at hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma gf_two_ne_zero_nl {p r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : GaloisField p r) ≠ 0 := by
  change ((2 : ℕ) : GaloisField p r) ≠ 0
  rw [Ne, CharP.cast_eq_zero_iff (GaloisField p r) p]
  intro hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
  · exact hp.out.ne_one h1
  · exact hp2 h2

private lemma gammaSL_pow_nl (p r : ℕ) [Fact p.Prime] (lam : (GaloisField p r)ˣ) (m : ℕ) :
    gammaSL p r lam ^ m = gammaSL p r (lam ^ m) := by
  induction m with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [gammaSL_coe]
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [gammaSL_coe, pow_succ, mul_comm]

private lemma fieldMulMatrixGL_pow (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (lam : (GaloisField p r)ˣ) (m : ℕ) :
    fieldMulMatrixGL p r hr (lam ^ m) = fieldMulMatrixGL p r hr lam ^ m := by
  apply Units.ext
  rw [fieldMulMatrixGL_coe, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    fieldMulMatrixGL_coe, ← map_pow]

private noncomputable def borelLiftDataPow {p r n : ℕ} [Fact p.Prime] {hr : 1 ≤ r}
    {lam : (GaloisField p r)ˣ}
    {aMat : Matrix (Fin ((n + 1) * r)) (Fin ((n + 1) * r)) (ZMod (p ^ 2))}
    (D : BorelLiftData p r n hr lam aMat) (m : ℕ) :
    BorelLiftData p r n hr (lam ^ m) aMat where
  C := D.C ^ m
  hC_pow := by rw [pow_right_comm, D.hC_pow, one_pow]
  hC_red := by rw [map_pow, D.hC_red, fieldMulMatrixGL_pow]
  θ := D.θ
  hθ_gamma := by
    rw [← gammaSL_pow_nl, map_pow]
    induction m with
    | zero =>
      simp only [pow_zero, one_zpow, Units.val_one]
      ext i j
      obtain ⟨⟨u, a⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨v, b⟩, rfl⟩ := finProdFinEquiv.surjective j
      have hb := congrFun (congrFun (blockEntry_blockDiagMat (R := ZMod (p ^ 2)) n r
        (fun _ ↦ (1 : Matrix (Fin r) (Fin r) (ZMod (p ^ 2)))) u v) a) b
      rw [blockEntry_apply] at hb
      rw [hb]
      have h1 := congrFun (congrFun (blockEntry_one (R := ZMod (p ^ 2)) n r u v) a) b
      rw [blockEntry_apply] at h1
      simpa using h1
    | succ m ih =>
      rw [pow_succ (D.θ (gammaSL p r lam)) m, Units.val_mul, ih, D.hθ_gamma, blockDiagMat_mul]
      congr 1; funext u
      rw [← Units.val_mul, ← zpow_natCast D.C (m + 1), ← zpow_mul, ← zpow_natCast D.C m,
        ← zpow_mul, ← zpow_add]
      exact congrArg (fun e : ℤ ↦ (D.C ^ e : Matrix.GeneralLinearGroup (Fin r) (ZMod (p ^ 2))).1)
        (by push_cast; ring)
  Q := D.Q
  hθ_alpha := D.hθ_alpha

private lemma pascalSubOne_prime_row_last {p : ℕ} [hp : Fact p.Prime] (j : Fin (p + 1))
    (hj : 1 ≤ j.1) :
    pascalSubOne (ZMod p) (p + 1) ⟨p, Nat.lt_succ_self p⟩ j = 0 := by
  by_cases hjp : j.1 = p
  · exact pascalSubOne_apply_of_le (ZMod p) (by simp [hjp])
  · rw [pascalSubOne_apply_of_lt (ZMod p) (by have := j.isLt; simp; omega)]
    have hdvd : p ∣ Nat.choose p j.1 :=
      Nat.Prime.dvd_choose_self hp.out (by omega) (by have := j.isLt; omega)
    exact (ZMod.natCast_eq_zero_iff (Nat.choose p j.1) p).mpr hdvd

private lemma pascalSubOne_prime_pow_last_zero {p ℓ : ℕ} [Fact p.Prime] (hℓ : 1 ≤ ℓ) :
    (pascalSubOne (ZMod p) (p + 1) ^ (ℓ + 1)) ⟨p, Nat.lt_succ_self p⟩ 0 = 0 := by
  rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_succ]
  have h00 : (pascalSubOne (ZMod p) (p + 1) ^ ℓ) 0 0 = 0 :=
    pascalSubOne_pow_eq_zero_of_lt (ZMod p) (p + 1) ℓ 0 0 (by simpa using (by omega : 0 < ℓ))
  rw [h00, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [pascalSubOne_prime_row_last j.succ (by simp), zero_mul]

private lemma gf2_add_self {r : ℕ} (a : GaloisField 2 r) : a + a = 0 := by
  have h2 : (2 : GaloisField 2 r) = 0 := CharP.cast_eq_zero (GaloisField 2 r) 2
  rw [← two_mul, h2, zero_mul]

private lemma gf2_sub_eq_add {r : ℕ} (a b : GaloisField 2 r) : a - b = a + b := by
  rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr (gf2_add_self b)]

end Helpers

section CharTwoPrimeNonLift

/-- For $r \ge 3$, $V_2(2^r)$ does not lift to $\mathbb{Z}/4\mathbb{Z}$. -/
theorem not_liftsModPow_two_polyRepFp_charTwo_prime {r : ℕ} (hr : 3 ≤ r) :
    ¬ LiftsModPow 2 2 (polyRepFp 2 r 2) := by
  classical
  intro hLift
  have hr1 : 1 ≤ r := le_trans (by decide) hr
  obtain ⟨lam, hlam_ord, _⟩ := exists_primitive_fieldMulMatrixGL 2 r hr1
  obtain ⟨D⟩ := exists_borelLiftData_pascal (p := 2) (r := r) (n := 2) hr1 lam hLift
  let qbar : Fin 3 → Fin 3 → GaloisField 2 r :=
    fun u v ↦ pi0 2 r hr1 (blockEntry 2 r D.Q u v)
  let x : GaloisField 2 r := lam.1
  have hrow1 := D.orderP_row1 (by decide : 1 ≤ 2) 0
  have hpi1 := congrArg (pi0 2 r hr1) hrow1
  simp only [↓reduceIte, map_add, map_sum, pi0_one, map_zero, pi0_mul_smul_one_nl] at hpi1
  have hsum_a0 : (∑ k : Fin 3, algebraMap (ZMod 2) (GaloisField 2 r)
      ((pascalSubOne (ZMod 2) 3 ^ (2 - 2)) k 0) * qbar 0 k) = qbar 0 0 := by
    rw [Nat.sub_self, pow_zero, Fin.sum_univ_three]
    simp [qbar]
  have hsum_a1 : (∑ k : Fin 3, algebraMap (ZMod 2) (GaloisField 2 r)
      ((pascalSubOne (ZMod 2) 3 ^ (2 - 1)) k 0) * qbar 1 k) = qbar 1 1 + qbar 1 2 := by
    rw [show 2 - 1 = 1 by decide, pow_one, Fin.sum_univ_three]
    simp [qbar]
  have hq_sum : qbar 0 0 + qbar 1 1 = 1 + qbar 1 2 := by
    change (1 + ∑ k : Fin 3, algebraMap (ZMod 2) (GaloisField 2 r)
        ((pascalSubOne (ZMod 2) 3 ^ (2 - 2)) k 0) * qbar 0 k +
      ∑ k : Fin 3, algebraMap (ZMod 2) (GaloisField 2 r)
        ((pascalSubOne (ZMod 2) 3 ^ (2 - 1)) k 0) * qbar 1 k) = 0 at hpi1
    rw [hsum_a0, hsum_a1] at hpi1
    calc qbar 0 0 + qbar 1 1
      _ = (qbar 0 0 + qbar 1 1) + (1 + qbar 0 0 + (qbar 1 1 + qbar 1 2)) := by rw [hpi1, add_zero]
      _ = (qbar 0 0 + qbar 0 0) + (qbar 1 1 + qbar 1 1) + (1 + qbar 1 2) := by ring
      _ = 1 + qbar 1 2 := by rw [gf2_add_self, gf2_add_self, zero_add, zero_add]
  have ha10 : pascalSubOne (ZMod 2) 3 1 0 = 1 := by
    rw [pascalSubOne_apply_of_lt (ZMod 2) (by decide)]; simp
  have ha20 : pascalSubOne (ZMod 2) 3 2 0 = 1 := by
    rw [pascalSubOne_apply_of_lt (ZMod 2) (by decide)]; simp
  have ha00 : pascalSubOne (ZMod 2) 3 0 0 = 0 := pascalSubOne_apply_of_le (ZMod 2) le_rfl
  have ha11 : pascalSubOne (ZMod 2) 3 1 1 = 0 := pascalSubOne_apply_of_le (ZMod 2) le_rfl
  have ha12 : pascalSubOne (ZMod 2) 3 1 2 = 0 := pascalSubOne_apply_of_le (ZMod 2) (by decide)
  have hcomm_eq : ∀ (m : ℕ),
      let xm := x ^ m
      (1 + xm ^ 2) * (1 + qbar 1 2) + (xm ^ 4 + (xm ^ 2)⁻¹) * qbar 1 2 = 0 := by
    intro m
    let Dm := borelLiftDataPow D m
    have hc := Dm.pi0_commutator (i := 1) (j := 0) (by decide)
    dsimp only at hc
    rw [Fin.sum_univ_three] at hc
    have hDmq : ∀ u v, pi0 2 r hr1 (blockEntry 2 r Dm.Q u v) = qbar u v := fun _ _ ↦ rfl
    have hl0 : (((lam ^ m) ^ (2 * (((0 : Fin 3) : ℤ) - (0 : Fin 3))) : (GaloisField 2 r)ˣ) :
        GaloisField 2 r) = 1 := by simp
    have hl11 : (((lam ^ m) ^ (2 * (((1 : Fin 3) : ℤ) - (1 : Fin 3))) : (GaloisField 2 r)ˣ) :
        GaloisField 2 r) = 1 := by simp
    have hl2 : (((lam ^ m) ^ (2 * (((1 : Fin 3) : ℤ) - (0 : Fin 3))) : (GaloisField 2 r)ˣ) :
        GaloisField 2 r) = (x ^ m) ^ 2 := by
      simp [x]
    have hl4 : (((lam ^ m) ^ (2 * (((2 : Fin 3) : ℤ) - (0 : Fin 3))) : (GaloisField 2 r)ˣ) :
        GaloisField 2 r) = (x ^ m) ^ 4 := by
      simp [x]
    have hlneg2 : (((lam ^ m) ^ (2 * (((1 : Fin 3) : ℤ) - (2 : Fin 3))) : (GaloisField 2 r)ˣ) :
        GaloisField 2 r) = ((x ^ m) ^ 2)⁻¹ := by
      rw [show (2 * (((1 : Fin 3) : ℤ) - (2 : Fin 3)) : ℤ) = -2 by decide, zpow_neg,
        Units.val_inv_eq_inv_val]
      simp [x]
    simp only [hDmq, ha00, ha10, ha11, ha12, ha20, map_zero, map_one, zero_mul, one_mul, add_zero,
      zero_add, sub_zero, hl0, hl11, hl2, hl4, hlneg2, gf2_sub_eq_add] at hc
    have hc' : (1 + (x ^ m) ^ 2) * qbar 0 0 + (1 + (x ^ m) ^ 2) * qbar 1 1 +
        ((x ^ m) ^ 4 + ((x ^ m) ^ 2)⁻¹) * qbar 1 2 = 0 := by
      linear_combination hc
    rw [← mul_add, hq_sum] at hc'
    exact hc'
  have hc1 := hcomm_eq 1
  have hc2 := hcomm_eq 2
  dsimp only at hc1 hc2
  simp only [pow_one] at hc1
  rw [← pow_mul, show 2 * 2 = 4 by decide, ← pow_mul, show 2 * 4 = 8 by decide] at hc2
  have hx_ne : x ≠ 0 := lam.ne_zero
  have h8 : 8 ≤ 2 ^ r := calc 8 = 2 ^ 3 := by decide
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hx2_ne1 : x ^ 2 ≠ 1 := by
    intro h1
    exact unit_zpow_ne_of_lt_orderOf_nl lam hlam_ord (by decide : (0 : ℤ) < 2)
      (Int.ofNat_lt.mpr (by omega : 2 < 2 ^ r - 1)) (Units.ext (by simpa [x] using h1))
  have hx4_ne1 : x ^ 4 ≠ 1 := by
    intro h1
    exact unit_zpow_ne_of_lt_orderOf_nl lam hlam_ord (by decide : (0 : ℤ) < 4)
      (Int.ofNat_lt.mpr (by omega : 4 < 2 ^ r - 1)) (Units.ext (by simpa [x] using h1))
  have hx6_ne1 : x ^ 6 ≠ 1 := by
    intro h1
    exact unit_zpow_ne_of_lt_orderOf_nl lam hlam_ord (by decide : (0 : ℤ) < 6)
      (Int.ofNat_lt.mpr (by omega : 6 < 2 ^ r - 1)) (Units.ext (by simpa [x] using h1))
  have h1x2_ne : 1 + x ^ 2 ≠ 0 := fun h ↦ hx2_ne1 <| calc
    x ^ 2 = x ^ 2 + (1 + x ^ 2) := by rw [h, add_zero]
    _ = 1 + (x ^ 2 + x ^ 2) := by ring
    _ = 1 := by rw [gf2_add_self, add_zero]
  have h1x4_ne : 1 + x ^ 4 ≠ 0 := fun h ↦ hx4_ne1 <| calc
    x ^ 4 = x ^ 4 + (1 + x ^ 4) := by rw [h, add_zero]
    _ = 1 + (x ^ 4 + x ^ 4) := by ring
    _ = 1 := by rw [gf2_add_self, add_zero]
  have h1x6_ne : 1 + x ^ 6 ≠ 0 := fun h ↦ hx6_ne1 <| calc
    x ^ 6 = x ^ 6 + (1 + x ^ 6) := by rw [h, add_zero]
    _ = 1 + (x ^ 6 + x ^ 6) := by ring
    _ = 1 := by rw [gf2_add_self, add_zero]
  have hm1 : (1 + x ^ 2) * (x ^ 2 + (1 + x ^ 4) * qbar 1 2) = 0 := by
    have hmul := congrArg (· * x ^ 2) hc1
    rw [zero_mul] at hmul
    have hx2_inv : (x ^ 2)⁻¹ * x ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hx_ne)
    calc (1 + x ^ 2) * (x ^ 2 + (1 + x ^ 4) * qbar 1 2)
      _ = ((1 + x ^ 2) * (1 + qbar 1 2) + (x ^ 4 + (x ^ 2)⁻¹) * qbar 1 2) * x ^ 2 +
            (1 - (x ^ 2)⁻¹ * x ^ 2) * qbar 1 2 := by ring
      _ = 0 := by rw [hmul, hx2_inv, sub_self, zero_mul, zero_add]
  have hq1 : (1 + x ^ 4) * qbar 1 2 = x ^ 2 := by
    have h0 := (mul_eq_zero.mp hm1).resolve_left h1x2_ne
    calc (1 + x ^ 4) * qbar 1 2
      _ = (1 + x ^ 4) * qbar 1 2 + (x ^ 2 + (1 + x ^ 4) * qbar 1 2) := by rw [h0, add_zero]
      _ = x ^ 2 + ((1 + x ^ 4) * qbar 1 2 + (1 + x ^ 4) * qbar 1 2) := by ring
      _ = x ^ 2 := by rw [gf2_add_self, add_zero]
  have hm2 : (1 + x ^ 4) * (x ^ 4 + (1 + x ^ 8) * qbar 1 2) = 0 := by
    have hmul := congrArg (· * x ^ 4) hc2
    rw [zero_mul] at hmul
    have hx4_inv : (x ^ 4)⁻¹ * x ^ 4 = 1 := inv_mul_cancel₀ (pow_ne_zero 4 hx_ne)
    calc (1 + x ^ 4) * (x ^ 4 + (1 + x ^ 8) * qbar 1 2)
      _ = ((1 + x ^ 4) * (1 + qbar 1 2) + (x ^ 8 + (x ^ 4)⁻¹) * qbar 1 2) * x ^ 4 +
            (1 - (x ^ 4)⁻¹ * x ^ 4) * qbar 1 2 := by ring
      _ = 0 := by rw [hmul, hx4_inv, sub_self, zero_mul, zero_add]
  have hq2 : (1 + x ^ 8) * qbar 1 2 = x ^ 4 := by
    have h0 := (mul_eq_zero.mp hm2).resolve_left h1x4_ne
    calc (1 + x ^ 8) * qbar 1 2
      _ = (1 + x ^ 8) * qbar 1 2 + (x ^ 4 + (1 + x ^ 8) * qbar 1 2) := by rw [h0, add_zero]
      _ = x ^ 4 + ((1 + x ^ 8) * qbar 1 2 + (1 + x ^ 8) * qbar 1 2) := by ring
      _ = x ^ 4 := by rw [gf2_add_self, add_zero]
  have hpoly : x ^ 2 * (1 + x ^ 2) * (1 + x ^ 6) = 0 := by
    calc x ^ 2 * (1 + x ^ 2) * (1 + x ^ 6)
      _ = (1 + x ^ 8) * x ^ 2 + (1 + x ^ 4) * x ^ 4 := by ring
      _ = (1 + x ^ 8) * ((1 + x ^ 4) * qbar 1 2) +
            (1 + x ^ 4) * ((1 + x ^ 8) * qbar 1 2) := by rw [hq1, hq2]
      _ = (1 + x ^ 8) * (1 + x ^ 4) * qbar 1 2 +
            (1 + x ^ 8) * (1 + x ^ 4) * qbar 1 2 := by ring
      _ = 0 := gf2_add_self _
  have hne : x ^ 2 * (1 + x ^ 2) * (1 + x ^ 6) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx_ne) h1x2_ne) h1x6_ne
  exact hne hpoly

end CharTwoPrimeNonLift

section OddPrimeNonLift

/-- For an odd prime $p$ and $r \ge 2$, $V_p(p^r)$ does not lift to $\mathbb{Z}/p^2\mathbb{Z}$
(`LiftingRepresentations.tex`, lines 494--555). -/
theorem not_liftsModPow_two_polyRepFp_odd_prime {p r : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 2 ≤ r) :
    ¬ LiftsModPow p 2 (polyRepFp p r p) := by
  classical
  intro hLift
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hr1 : 1 ≤ r := le_trans (by decide) hr
  obtain ⟨lam, hlam_ord, _⟩ := exists_primitive_fieldMulMatrixGL p r hr1
  obtain ⟨D⟩ := exists_borelLiftData_pascal (p := p) (r := r) (n := p) hr1 lam hLift
  let qbar : Fin (p + 1) → Fin (p + 1) → GaloisField p r :=
    fun u v ↦ pi0 p r hr1 (blockEntry p r D.Q u v)
  let lpow : ℤ → GaloisField p r := fun e ↦ ((lam ^ e : (GaloisField p r)ˣ) : GaloisField p r)
  let kp : Fin (p + 1) := ⟨p, by omega⟩
  let kp1 : Fin (p + 1) := ⟨p - 1, by omega⟩
  let kp2 : Fin (p + 1) := ⟨p - 2, by omega⟩
  let i1 : Fin (p + 1) := ⟨1, by omega⟩
  let i2 : Fin (p + 1) := ⟨2, by omega⟩
  have h2p_lt : (2 * (p : ℤ) : ℤ) < ↑(p ^ r - 1) := by
    have hsq : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr
    have hmul : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
    rw [pow_two] at hsq
    omega
  have h2p2_lt : (2 * (p : ℤ) - 2 : ℤ) < ↑(p ^ r - 1) := by omega
  have hzero_0 : ∀ k : Fin (p + 1), pascalSubOne (ZMod p) (p + 1) 0 k = 0 := fun k ↦
    pascalSubOne_apply_of_le (ZMod p) (Nat.zero_le k.1)
  have hzero_kp_all : ∀ k : Fin (p + 1), pascalSubOne (ZMod p) (p + 1) k kp1 = 0 := fun k ↦ by
    by_cases hk : k.1 ≤ kp1.1
    · exact pascalSubOne_apply_of_le (ZMod p) hk
    · have hkp : k = kp := Fin.ext (by have := k.isLt; simp [kp1, kp] at hk ⊢; omega)
      subst hkp
      exact pascalSubOne_prime_row_last kp1 (by simp [kp1]; omega)
  have hq0_p1 : qbar 0 kp1 = 0 := by
    have hcomm := D.pi0_commutator (i := 0) (j := kp2) (by simp)
    dsimp only at hcomm
    have hzero_j : ∀ k : Fin (p + 1), k ≠ kp1 →
        pascalSubOne (ZMod p) (p + 1) k kp2 = 0 := fun k hk ↦ by
      by_cases hk_le : k.1 ≤ kp2.1
      · exact pascalSubOne_apply_of_le (ZMod p) hk_le
      · have hkp : k = kp := Fin.ext (by
          have := k.isLt; have hkn : k.1 ≠ p - 1 := fun h ↦ hk (Fin.ext h)
          simp [kp2, kp] at hk_le ⊢; omega)
        subst hkp
        exact pascalSubOne_prime_row_last kp2 (by simp [kp2]; omega)
    rw [Finset.sum_eq_single kp1 (fun k _ hk ↦ by rw [hzero_0 k, hzero_j k hk]; simp)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hcomm
    simp only [hzero_0 kp1, map_zero, zero_mul, add_zero, sub_zero] at hcomm
    have habar : pascalSubOne (ZMod p) (p + 1) kp1 kp2 = (-1 : ZMod p) := by
      rw [pascalSubOne_apply_of_lt (ZMod p) (by simp [kp1, kp2]; omega)]
      simp only [kp1, kp2]
      rw [show p - 2 = p - 1 - 1 by omega, Nat.choose_symm (by omega : 1 ≤ p - 1),
        Nat.choose_one_right, Nat.cast_sub hp.out.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [habar, map_neg, map_one] at hcomm
    have h1 : 2 * ((kp1 : ℤ) - kp2) = 2 := by
      dsimp only [kp1, kp2]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      ring
    have h2 : 2 * (((0 : Fin (p + 1)) : ℤ) - kp1) = -2 * (p - 1 : ℤ) := by
      simp only [Fin.val_zero, Nat.cast_zero, kp1]
      rw [Nat.cast_sub (by omega)]
      ring
    change (-1 : GaloisField p r) * lpow (2 * ((kp1 : ℤ) - kp2)) * qbar 0 kp1 -
      (-1 : GaloisField p r) * lpow (2 * (((0 : Fin (p + 1)) : ℤ) - kp1)) * qbar 0 kp1 = 0
      at hcomm
    rw [h1, h2] at hcomm
    have hfac : (lpow 2 - lpow (-2 * (p - 1 : ℤ))) * qbar 0 kp1 = 0 := by
      linear_combination -hcomm
    have hdiff_ne : lpow 2 - lpow (-2 * (p - 1 : ℤ)) ≠ 0 := by
      intro h0
      have hunit : lam ^ (2 : ℤ) = lam ^ (-2 * (p - 1 : ℤ)) := Units.ext (sub_eq_zero.mp h0)
      have hpow1 : lam ^ (2 * (p : ℤ)) = 1 := by
        rw [show (2 * (p : ℤ) : ℤ) = 2 - (-2 * (p - 1 : ℤ)) by ring, zpow_sub, hunit,
          mul_inv_cancel]
      exact unit_zpow_ne_of_lt_orderOf_nl lam hlam_ord (by omega : (0 : ℤ) < 2 * p) h2p_lt hpow1
    exact (mul_eq_zero.mp hfac).resolve_left hdiff_ne
  have hq1_p1 : qbar i1 kp1 = 0 := by
    have hcomm := D.pi0_commutator (i := i2) (j := kp1) (by simp [i2, kp1]; omega)
    dsimp only at hcomm
    have hk01 : (0 : Fin (p + 1)) ≠ i1 := fun h ↦ by
      have := congrArg Fin.val h; simp [i1] at this
    have hsum_zero : ∀ k : Fin (p + 1), k ≠ 0 → k ≠ i1 →
        (algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) k kp1) * lpow (2 * ((k : ℤ) - kp1)) * qbar i2 k
        + algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) i2 k) * lpow (2 * ((k : ℤ) - kp1)) * qbar k kp1
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) i2 k) * lpow (2 * ((i2 : ℤ) - k)) * qbar k kp1
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) k kp1) * lpow (2 * ((i2 : ℤ) - k)) *
            qbar i2 k) = 0 := by
      intro k hk0 hk1
      have hle : i2.1 ≤ k.1 := by
        dsimp only [i2, i1] at hk0 hk1 ⊢
        have h0 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        have h1 : k.1 ≠ 1 := fun h ↦ hk1 (Fin.ext h)
        omega
      rw [hzero_kp_all k, pascalSubOne_apply_of_le (ZMod p) hle]; simp
    rw [Finset.sum_eq_add_of_mem 0 i1 (Finset.mem_univ _) (Finset.mem_univ _) hk01
      (fun k _ hk ↦ hsum_zero k hk.1 hk.2)] at hcomm
    have hterm0 : (algebraMap (ZMod p) (GaloisField p r)
          (pascalSubOne (ZMod p) (p + 1) 0 kp1) *
          lpow (2 * (((0 : Fin (p + 1)) : ℤ) - kp1)) * qbar i2 0
        + algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) i2 0) *
            lpow (2 * (((0 : Fin (p + 1)) : ℤ) - kp1)) * qbar 0 kp1
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) i2 0) *
            lpow (2 * ((i2 : ℤ) - ((0 : Fin (p + 1)) : ℤ))) * qbar 0 kp1
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) 0 kp1) *
            lpow (2 * ((i2 : ℤ) - ((0 : Fin (p + 1)) : ℤ))) * qbar i2 0) = 0 := by
      rw [hzero_kp_all 0, hq0_p1]; simp
    rw [hterm0, zero_add] at hcomm
    have habar21 : pascalSubOne (ZMod p) (p + 1) i2 i1 = (2 : ZMod p) := by
      rw [pascalSubOne_apply_of_lt (ZMod p) (by simp [i2, i1])]
      simp [i2, i1]
    rw [hzero_kp_all i1, habar21, map_zero, map_ofNat] at hcomm
    have h1 : 2 * ((i1 : ℤ) - kp1) = 4 - 2 * (p : ℤ) := by
      dsimp only [i1, kp1]
      rw [Nat.cast_sub (by omega)]
      ring
    have h2 : 2 * ((i2 : ℤ) - i1) = 2 := by
      dsimp only [i2, i1]
      ring
    change (0 * lpow (2 * ((i1 : ℤ) - kp1)) * qbar i2 i1 +
      (2 : GaloisField p r) * lpow (2 * ((i1 : ℤ) - kp1)) * qbar i1 kp1 -
      (2 : GaloisField p r) * lpow (2 * ((i2 : ℤ) - i1)) * qbar i1 kp1 -
      0 * lpow (2 * ((i2 : ℤ) - i1)) * qbar i2 i1) = 0 at hcomm
    simp only [zero_mul, zero_add, sub_zero] at hcomm
    rw [h1, h2] at hcomm
    have hfac : (2 : GaloisField p r) * ((lpow (4 - 2 * (p : ℤ)) - lpow 2) * qbar i1 kp1) = 0 := by
      linear_combination hcomm
    have hmul := (mul_eq_zero.mp hfac).resolve_left (gf_two_ne_zero_nl hp2)
    have hdiff_ne : lpow (4 - 2 * (p : ℤ)) - lpow 2 ≠ 0 := by
      intro h0
      have hunit : lam ^ (4 - 2 * (p : ℤ)) = lam ^ (2 : ℤ) := Units.ext (sub_eq_zero.mp h0)
      have hpow1 : lam ^ (2 * (p : ℤ) - 2) = 1 := by
        rw [show (2 * (p : ℤ) - 2 : ℤ) = 2 - (4 - 2 * (p : ℤ)) by ring, zpow_sub, ← hunit,
          mul_inv_cancel]
      exact unit_zpow_ne_of_lt_orderOf_nl lam hlam_ord (by omega : (0 : ℤ) < 2 * p - 2) h2p2_lt
        hpow1
    exact (mul_eq_zero.mp hmul).resolve_left hdiff_ne
  have hq0_p2 : qbar 0 kp2 = 0 := by
    have hcomm := D.pi0_commutator (i := i1) (j := kp2) (by simp [i1, kp2])
    dsimp only at hcomm
    have hk0p1 : (0 : Fin (p + 1)) ≠ kp1 := fun h ↦ by
      have := congrArg Fin.val h; simp [kp1] at this; omega
    have hsum_zero : ∀ k : Fin (p + 1), k ≠ 0 → k ≠ kp1 →
        (algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) k kp2) * lpow (2 * ((k : ℤ) - kp2)) * qbar i1 k
        + algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) i1 k) * lpow (2 * ((k : ℤ) - kp2)) * qbar k kp2
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) i1 k) * lpow (2 * ((i1 : ℤ) - k)) * qbar k kp2
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) k kp2) * lpow (2 * ((i1 : ℤ) - k)) *
            qbar i1 k) = 0 := by
      intro k hk0 hk1
      have hle1 : i1.1 ≤ k.1 := by
        dsimp only [i1] at hk0 ⊢
        have h0 : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
        omega
      have hk_kp2 : pascalSubOne (ZMod p) (p + 1) k kp2 = 0 := by
        by_cases hk_le : k.1 ≤ kp2.1
        · exact pascalSubOne_apply_of_le (ZMod p) hk_le
        · have hkp : k = kp := Fin.ext (by
            have := k.isLt; have h1 : k.1 ≠ p - 1 := fun h ↦ hk1 (Fin.ext h)
            simp [kp2, kp] at hk_le ⊢; omega)
          subst hkp
          exact pascalSubOne_prime_row_last kp2 (by simp [kp2]; omega)
      rw [hk_kp2, pascalSubOne_apply_of_le (ZMod p) hle1]; simp
    rw [Finset.sum_eq_add_of_mem 0 kp1 (Finset.mem_univ _) (Finset.mem_univ _) hk0p1
      (fun k _ hk ↦ hsum_zero k hk.1 hk.2)] at hcomm
    have hi1_kp1 : pascalSubOne (ZMod p) (p + 1) i1 kp1 = 0 :=
      pascalSubOne_apply_of_le (ZMod p) (by simp [i1, kp1]; omega)
    have htermp1 : (algebraMap (ZMod p) (GaloisField p r)
          (pascalSubOne (ZMod p) (p + 1) kp1 kp2) * lpow (2 * ((kp1 : ℤ) - kp2)) * qbar i1 kp1
        + algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) i1 kp1) * lpow (2 * ((kp1 : ℤ) - kp2)) * qbar kp1 kp2
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) i1 kp1) * lpow (2 * ((i1 : ℤ) - kp1)) * qbar kp1 kp2
        - algebraMap (ZMod p) (GaloisField p r)
            (pascalSubOne (ZMod p) (p + 1) kp1 kp2) * lpow (2 * ((i1 : ℤ) - kp1)) *
            qbar i1 kp1) = 0 := by
      rw [hi1_kp1, hq1_p1]; simp
    rw [htermp1, add_zero] at hcomm
    have ha0_kp2 : pascalSubOne (ZMod p) (p + 1) 0 kp2 = 0 :=
      pascalSubOne_apply_of_le (ZMod p) (by simp)
    have ha10 : pascalSubOne (ZMod p) (p + 1) i1 0 = 1 := by
      rw [pascalSubOne_apply_of_lt (ZMod p) (by simp [i1])]; simp [i1]
    rw [ha0_kp2, ha10, map_zero, map_one] at hcomm
    have h1 : 2 * (((0 : Fin (p + 1)) : ℤ) - kp2) = 4 - 2 * (p : ℤ) := by
      simp only [Fin.val_zero, Nat.cast_zero, kp2]
      rw [Nat.cast_sub (by omega)]
      ring
    have h2 : 2 * ((i1 : ℤ) - ((0 : Fin (p + 1)) : ℤ)) = 2 := by
      simp only [Fin.val_zero, Nat.cast_zero, i1]
      ring
    change (0 * lpow (2 * (((0 : Fin (p + 1)) : ℤ) - kp2)) * qbar i1 0 +
      1 * lpow (2 * (((0 : Fin (p + 1)) : ℤ) - kp2)) * qbar 0 kp2 -
      1 * lpow (2 * ((i1 : ℤ) - ((0 : Fin (p + 1)) : ℤ))) * qbar 0 kp2 -
      0 * lpow (2 * ((i1 : ℤ) - ((0 : Fin (p + 1)) : ℤ))) * qbar i1 0) = 0 at hcomm
    simp only [zero_mul, zero_add, sub_zero, one_mul] at hcomm
    rw [h1, h2] at hcomm
    have hdiff_ne : lpow (4 - 2 * (p : ℤ)) - lpow 2 ≠ 0 := by
      intro h0
      have hunit : lam ^ (4 - 2 * (p : ℤ)) = lam ^ (2 : ℤ) := Units.ext (sub_eq_zero.mp h0)
      have hpow1 : lam ^ (2 * (p : ℤ) - 2) = 1 := by
        rw [show (2 * (p : ℤ) - 2 : ℤ) = 2 - (4 - 2 * (p : ℤ)) by ring, zpow_sub, ← hunit,
          mul_inv_cancel]
      exact unit_zpow_ne_of_lt_orderOf_nl lam hlam_ord (by omega : (0 : ℤ) < 2 * p - 2) h2p2_lt
        hpow1
    exact (mul_eq_zero.mp (by linear_combination hcomm)).resolve_left hdiff_ne
  have hrow1 := D.orderP_row1 (by omega : 1 ≤ p) 0
  have hpi := congrArg (pi0 p r hr1) hrow1
  simp only [↓reduceIte, map_add, map_sum, pi0_one, map_zero, pi0_mul_smul_one_nl] at hpi
  have hsum1 : (∑ k : Fin (p + 1), algebraMap (ZMod p) (GaloisField p r)
      ((pascalSubOne (ZMod p) (p + 1) ^ (p - 2)) k 0) * qbar 0 k) =
      algebraMap (ZMod p) (GaloisField p r) ((pascalSubOne (ZMod p) (p + 1) ^ (p - 2)) kp 0) *
        qbar 0 kp := by
    rw [Finset.sum_eq_single kp]
    · intro k _ hkne
      have hk_lt : k.1 < p := by
        have := k.isLt; have hkn : k.1 ≠ p := fun h ↦ hkne (Fin.ext h); omega
      by_cases hkp2 : k.1 < p - 2
      · rw [pascalSubOne_pow_eq_zero_of_lt (ZMod p) (p + 1) (p - 2) k 0 (by simpa using hkp2),
          map_zero, zero_mul]
      · have h2 : k = kp2 ∨ k = kp1 := by
          rcases (by omega : k.1 = p - 2 ∨ k.1 = p - 1) with h | h
          · exact Or.inl (Fin.ext (by simp [kp2, h]))
          · exact Or.inr (Fin.ext (by simp [kp1, h]))
        rcases h2 with rfl | rfl
        · rw [hq0_p2, mul_zero]
        · rw [hq0_p1, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hsum2 : (∑ k : Fin (p + 1), algebraMap (ZMod p) (GaloisField p r)
      ((pascalSubOne (ZMod p) (p + 1) ^ (p - 1)) k 0) * qbar 1 k) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkp1 : k.1 < p - 1
    · rw [pascalSubOne_pow_eq_zero_of_lt (ZMod p) (p + 1) (p - 1) k 0 (by simpa using hkp1),
        map_zero, zero_mul]
    · rcases (by have := k.isLt; omega : k.1 = p - 1 ∨ k.1 = p) with h | h
      · have hk_eq : k = kp1 := Fin.ext (by simp [kp1, h])
        have hi1_eq : (1 : Fin (p + 1)) = i1 :=
          Fin.ext (by have : NeZero p := ⟨hp.out.ne_zero⟩; simp [i1, hp.out.pos])
        rw [hk_eq, show qbar 1 kp1 = qbar i1 kp1 by rw [hi1_eq], hq1_p1, mul_zero]
      · have hk_eq : k = kp := Fin.ext (by simp [kp, h])
        rw [hk_eq, show p - 1 = (p - 2) + 1 by omega,
          pascalSubOne_prime_pow_last_zero (by omega : 1 ≤ p - 2), map_zero, zero_mul]
  change (1 + ∑ k, algebraMap (ZMod p) (GaloisField p r)
      ((pascalSubOne (ZMod p) (p + 1) ^ (p - 2)) k 0) * qbar 0 k +
    ∑ k, algebraMap (ZMod p) (GaloisField p r)
      ((pascalSubOne (ZMod p) (p + 1) ^ (p - 1)) k 0) * qbar 1 k) = 0 at hpi
  rw [hsum1, hsum2, add_zero] at hpi
  by_cases hp3_eq : p = 3
  · subst hp3_eq
    have hq0_3 : qbar 0 kp = 0 := by
      have hcomm := D.pi0_commutator (i := 0) (j := 0) (by decide)
      dsimp only at hcomm
      have hk0 : (0 : Fin 4) ≠ kp := fun h ↦ by have := congrArg Fin.val h; simp [kp] at this
      have hk_other : ∀ k : Fin 4, k ≠ kp →
          (algebraMap (ZMod 3) (GaloisField 3 r) (pascalSubOne (ZMod 3) 4 k 0) *
              lpow (2 * ((k : ℤ) - (0 : Fin 4))) * qbar 0 k
          + algebraMap (ZMod 3) (GaloisField 3 r) (pascalSubOne (ZMod 3) 4 0 k) *
              lpow (2 * ((k : ℤ) - (0 : Fin 4))) * qbar k 0
          - algebraMap (ZMod 3) (GaloisField 3 r) (pascalSubOne (ZMod 3) 4 0 k) *
              lpow (2 * (((0 : Fin 4) : ℤ) - k)) * qbar k 0
          - algebraMap (ZMod 3) (GaloisField 3 r) (pascalSubOne (ZMod 3) 4 k 0) *
              lpow (2 * (((0 : Fin 4) : ℤ) - k)) * qbar 0 k) = 0 := by
        intro k hk
        rw [hzero_0 k]
        have hk_lt : k.1 < 3 := by
          have := k.isLt; have hkn : k.1 ≠ 3 := fun h ↦ hk (Fin.ext h); omega
        rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2) with hk0v | hk1v | hk2v
        · have hke : k = 0 := Fin.ext hk0v
          subst hke
          have h00 : pascalSubOne (ZMod 3) 4 0 0 = 0 := pascalSubOne_apply_of_le (ZMod 3) le_rfl
          rw [h00]; simp
        · have hk1 : k = kp2 := Fin.ext (by simp [kp2, hk1v])
          rw [hk1, hq0_p2]; simp
        · have hk2 : k = kp1 := Fin.ext (by simp [kp1, hk2v])
          rw [hk2, hq0_p1]; simp
      rw [Finset.sum_eq_single kp (fun k _ hk ↦ hk_other k hk)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hcomm
      have ha30 : pascalSubOne (ZMod 3) 4 kp 0 = 1 := by
        rw [pascalSubOne_apply_of_lt (ZMod 3) (by simp [kp])]; simp [kp]
      rw [hzero_0 kp, ha30, map_zero, map_one] at hcomm
      have h1 : 2 * ((kp : ℤ) - ((0 : Fin 4) : ℤ)) = 6 := by simp [kp]
      have h2 : 2 * (((0 : Fin 4) : ℤ) - kp) = -6 := by simp [kp]
      change (1 * lpow (2 * ((kp : ℤ) - ((0 : Fin 4) : ℤ))) * qbar 0 kp +
        0 * lpow (2 * ((kp : ℤ) - ((0 : Fin 4) : ℤ))) * qbar kp 0 -
        0 * lpow (2 * (((0 : Fin 4) : ℤ) - kp)) * qbar kp 0 -
        1 * lpow (2 * (((0 : Fin 4) : ℤ) - kp)) * qbar 0 kp) = 0 at hcomm
      simp only [zero_mul, add_zero, one_mul, sub_zero] at hcomm
      rw [h1, h2] at hcomm
      have hdiff_ne : lpow 6 - lpow (-6) ≠ 0 := by
        intro h0
        have hunit : lam ^ (6 : ℤ) = lam ^ (-6 : ℤ) := Units.ext (sub_eq_zero.mp h0)
        have hpow12 : lam ^ (12 : ℕ) = 1 := by
          rw [← zpow_natCast, show ((12 : ℕ) : ℤ) = 6 - (-6 : ℤ) by decide, zpow_sub, hunit,
            mul_inv_cancel]
        have hdvd := orderOf_dvd_of_pow_eq_one hpow12
        rw [hlam_ord] at hdvd
        by_cases hr2 : r = 2
        · subst hr2; norm_num at hdvd
        · have h27 : 27 ≤ 3 ^ r := calc 27 = 3 ^ 3 := by decide
            _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
          have hle := Nat.le_of_dvd (by decide) hdvd
          omega
      exact (mul_eq_zero.mp (by linear_combination hcomm)).resolve_left hdiff_ne
    rw [hq0_3, mul_zero, add_zero] at hpi
    exact one_ne_zero hpi
  · have hp5 : 5 ≤ p := by
      have := hp.out.two_le
      have h4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp.out (by decide)
      omega
    rw [show p - 2 = (p - 3) + 1 by omega,
      pascalSubOne_prime_pow_last_zero (by omega : 1 ≤ p - 3), map_zero, zero_mul, add_zero] at hpi
    exact one_ne_zero hpi

end OddPrimeNonLift

section PublicSummary

/-- For any prime $p$ and $r \ge 2$ with $(p, r) \ne (2, 2)$, $V_p(p^r)$ does not lift to
$\mathbb{Z}/p^2\mathbb{Z}$. -/
theorem not_liftsModPow_two_polyRepFp_prime_deg {p r : ℕ} [hp : Fact p.Prime] (hr : 2 ≤ r)
    (h22 : ¬ (p = 2 ∧ r = 2)) :
    ¬ LiftsModPow p 2 (polyRepFp p r p) := by
  by_cases hp2 : p = 2
  · subst hp2
    exact not_liftsModPow_two_polyRepFp_charTwo_prime (by omega)
  · exact not_liftsModPow_two_polyRepFp_odd_prime hp2 hr

/-- For any prime $p$, $r \ge 2$ with $(p, r) \ne (2, 2)$, and $s \ge 2$, $V_p(p^r)$ does not lift
to $\mathbb{Z}/p^s\mathbb{Z}$. -/
theorem not_liftsModPow_polyRepFp_prime_deg {p r s : ℕ} [Fact p.Prime] (hr : 2 ≤ r) (hs : 2 ≤ s)
    (h22 : ¬ (p = 2 ∧ r = 2)) :
    ¬ LiftsModPow p s (polyRepFp p r p) := fun h ↦
  not_liftsModPow_two_polyRepFp_prime_deg hr h22 (liftsModPow_two_of_liftsModPow hs h)

/-- For any prime $p$ and $r \ge 2$ with $(p, r) \ne (2, 2)$, $V_p(p^r)$ does not lift to
$\mathbb{Z}_p$ or $\mathbb{Q}_p$. -/
theorem not_liftsToPadic_polyRepFp_prime_deg {p r : ℕ} [Fact p.Prime] (hr : 2 ≤ r)
    (h22 : ¬ (p = 2 ∧ r = 2)) :
    ¬ LiftsToPadicInt p (polyRepFp p r p) ∧ ¬ LiftsToPadic p (polyRepFp p r p) :=
  ⟨fun h ↦ not_liftsModPow_two_polyRepFp_prime_deg hr h22
      (liftsToPadicInt_implies_liftsModPow h 2 (by decide)),
   fun h ↦ not_liftsModPow_two_polyRepFp_prime_deg hr h22
      (liftsToPadicInt_implies_liftsModPow (liftsToPadicInt_of_liftsToPadic h) 2 (by decide))⟩

/-- Complete lifting classification for $V_p(p^r)$ ($r \ge 1$, $s \ge 2$), correcting
`Proposition \label{noplift}` (`LiftingRepresentations.tex`, line 494): $V_p(p^r)$ lifts to
$\mathbb{Z}/p^s\mathbb{Z}$, $\mathbb{Z}_p$, or $\mathbb{Q}_p$ if and only if $r = 1$ or
$(p, r) = (2, 2)$. -/
theorem polyRepFp_prime_deg_lifting_iff {p r s : ℕ} [Fact p.Prime] (hr : 1 ≤ r) (hs : 2 ≤ s) :
    (LiftsModPow p s (polyRepFp p r p) ↔ r = 1 ∨ (p = 2 ∧ r = 2)) ∧
      (LiftsToPadicInt p (polyRepFp p r p) ↔ r = 1 ∨ (p = 2 ∧ r = 2)) ∧
      (LiftsToPadic p (polyRepFp p r p) ↔ r = 1 ∨ (p = 2 ∧ r = 2)) := by
  refine ⟨⟨fun hLift ↦ ?_, ?_⟩, ⟨fun hLift ↦ ?_, ?_⟩, ⟨fun hLift ↦ ?_, ?_⟩⟩
  · by_contra hbad
    have hnot : r ≠ 1 ∧ ¬ (p = 2 ∧ r = 2) := not_or.mp hbad
    exact not_liftsModPow_polyRepFp_prime_deg (by omega) hs hnot.2 hLift
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact liftsModPow_polyRepFp_prime p s (by omega)
    · exact liftsModPow_polyRepFp_two_two_two s (by omega)
  · by_contra hbad
    have hnot : r ≠ 1 ∧ ¬ (p = 2 ∧ r = 2) := not_or.mp hbad
    exact (not_liftsToPadic_polyRepFp_prime_deg (by omega) hnot.2).1 hLift
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact liftsToPadicInt_polyRepFp_prime p
    · exact liftsToPadicInt_polyRepFp_two_two_two
  · by_contra hbad
    have hnot : r ≠ 1 ∧ ¬ (p = 2 ∧ r = 2) := not_or.mp hbad
    exact (not_liftsToPadic_polyRepFp_prime_deg (by omega) hnot.2).2 hLift
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact liftsToPadic_polyRepFp_prime p
    · exact liftsToPadic_polyRepFp_two_two_two

end PublicSummary

end Papers.arxiv_2411_16379
