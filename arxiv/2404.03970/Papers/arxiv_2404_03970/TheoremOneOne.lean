module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh, "A question of Erd\"{o}s on
   $3$-powerful numbers and an elliptic curve analogue of the Ankeny-Artin-Chowla conjecture",
   arXiv:2404.03970, https://arxiv.org/abs/2404.03970. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AbelianVariety.MordellWeilRank
public import Papers.arxiv_2404_03970.ReductionOrder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Theorem 1.1 and Squarefree Gluing for $3$-Powerful Numbers

This module completes the proof of Theorem 1.1 and the Section 2 squarefree remark from P. G.
Walsh, *A question of Erd\H{o}s on $3$-powerful numbers and an elliptic curve analogue of the
Ankeny-Artin-Chowla conjecture* (`arXiv:2404.03970`):

1. **Theorem 1.1 (`walsh_theorem_1_1_from_point`, `walsh_theorem_1_1`)**: if $p$ is an odd prime
   such that $E_{p,2} : Y^2 = X^3 - 432 p^2$ has positive Mordell--Weil rank, then any point $P$ of
   infinite order produces via $(3pk) P$ ($k \ge 1$) infinitely many pairwise distinct, pairwise
   coprime integer solutions $(x, y, z)$ to $x^3 + y^3 = p^4 z^3$ and pairwise coprime
   $3$-powerful numbers.
2. **Squarefree gluing (`walsh_squarefree_solutions`, `walsh_squarefree_thirty_five`)**: for any
   odd squarefree $m > 1$ (and specifically $m = 35$) for which $E_{m,2}$ has positive rank,
   multiples $(3mk) P$ ($k \ge 1$) yield infinitely many pairwise coprime integer solutions to
   $x^3 + y^3 = m^4 z^3$.

## Main declarations

- `Papers.arxiv_2404_03970.walsh_theorem_1_1_from_point`: explicit construction of pairwise
  distinct, pairwise coprime solutions to `x ^ 3 + y ^ 3 = p ^ 4 * z ^ 3` from `(3 * p * k) • P`
  (`k ≥ 1`) for any point `P` of infinite order.
- `Papers.arxiv_2404_03970.walsh_theorem_1_1`: full statement of Theorem 1.1 assuming positive
  Mordell--Weil rank.
- `Papers.arxiv_2404_03970.walsh_squarefree_solutions` and
  `Papers.arxiv_2404_03970.walsh_squarefree_thirty_five`: Section 2 squarefree gluing for odd
  squarefree `m > 1` and the explicit case `m = 35`.

## Source correspondence

- `main.tex` (`arXiv:2404.03970`, Theorem 1.1 lines 169–173 and
  Section 2 line 192):
  - Theorem 1.1: `walsh_theorem_1_1_from_point`, `walsh_theorem_1_1`.
  - Squarefree $m$ remark and $m = 35$: `walsh_squarefree_solutions`,
    `walsh_squarefree_thirty_five`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_03970

open WeierstrassCurve.Affine.Point
open TauCeti.AlgebraicGeometry.AbelianVariety

/-! ### Theorem 1.1 and Squarefree Gluing Corollaries -/

section TheoremOneOne

private lemma exists_infinite_order_of_finrank_pos {M : Type*} [AddCommGroup M]
    (hrk : 0 < Module.finrank ℤ M) :
    ∃ x : M, ∀ n : ℤ, n ≠ 0 → n • x ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℤ) (M := M) hrk
  refine ⟨v 0, fun n hn hnx => hn ?_⟩
  exact Fintype.linearIndependent_iff.mp hv (fun _ => n) (by simpa using hnx) 0

private lemma nonzero_coords_of_prime_pow_four {p : ℕ} (hp : p.Prime)
    {x y z : ℤ} (heq : x ^ 3 + y ^ 3 = (p : ℤ) ^ 4 * z ^ 3) (hz : 0 < z) :
    x ≠ 0 ∧ y ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro hx0
    rw [hx0] at heq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at heq
    have hnat : y.natAbs ^ 3 = p ^ 4 * z.natAbs ^ 3 := by
      have := congrArg Int.natAbs heq
      simpa [Int.natAbs_pow, Int.natAbs_mul] using this
    have hfact := congrArg (fun n : ℕ => n.factorization p) hnat
    rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero 4 hp.ne_zero)
        (pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hz.ne'))] at hfact
    simp only [Nat.factorization_pow, hp.factorization_self, Finsupp.coe_smul, Finsupp.coe_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_one] at hfact
    omega
  · intro hy0
    rw [hy0] at heq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at heq
    have hnat : x.natAbs ^ 3 = p ^ 4 * z.natAbs ^ 3 := by
      have := congrArg Int.natAbs heq
      simpa [Int.natAbs_pow, Int.natAbs_mul] using this
    have hfact := congrArg (fun n : ℕ => n.factorization p) hnat
    rw [Nat.factorization_pow, Nat.factorization_mul (pow_ne_zero 4 hp.ne_zero)
        (pow_ne_zero 3 (Int.natAbs_ne_zero.mpr hz.ne'))] at hfact
    simp only [Nat.factorization_pow, hp.factorization_self, Finsupp.coe_smul, Finsupp.coe_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_one] at hfact
    omega

private lemma pointNumX_ne_zero_of_neg_const {c : ℤ} (hc : c < 0) {u v d : ℤ}
    (heq : v ^ 2 = u ^ 3 + c * d ^ 6) (hd : 0 < d) :
    u ≠ 0 := by
  intro hu0
  rw [hu0] at heq
  have hy_nonneg : 0 ≤ v ^ 2 := sq_nonneg v
  have hd6 : (0 : ℤ) < d ^ 6 := pow_pos hd 6
  nlinarith

/-- **Theorem 1.1 (explicit point-multiple form)** (`arXiv:2404.03970`, Theorem 1.1):
let `p` be an odd prime and let `P` be a rational point of infinite order on
`E : Y ^ 2 = X ^ 3 - 432 * p ^ 2`. For every integer `k ≥ 1`, let `Q_k = (3 * (p : ℤ) * k) • P`,
`(x₀, y₀, z₀) = walshTriple p (pointNumX Q_k) (pointNumY Q_k) (pointDenom Q_k : ℤ)`,
and `z_k = z₀ / (p : ℤ)`. Then:
1. `(x₀, y₀, z_k)` is a pairwise coprime integer solution to `x₀ ^ 3 + y₀ ^ 3 = p ^ 4 * z_k ^ 3`
   with `x₀ ≠ 0`, `y₀ ≠ 0`, and `0 < z_k`;
2. `x₀ ^ 3`, `y₀ ^ 3`, and `p ^ 4 * z_k ^ 3` are $3$-full integers (`Int.IsRFull 3`);
3. Distinct integers `k₁ ≠ k₂` (`1 ≤ k₁`, `1 ≤ k₂`) produce distinct triples
   `(x₀(k₁), y₀(k₁), z_k(k₁)) ≠ (x₀(k₂), y₀(k₂), z_k(k₂))`. -/
theorem walsh_theorem_1_1_from_point {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {P : (shortWeierstrassCurve ((-432 * (p : ℤ) ^ 2 : ℤ) : ℚ)).toAffine.Point}
    (hP_inf : ∀ n : ℤ, n ≠ 0 → n • P ≠ 0) :
    let sol : ℤ → ℤ × ℤ × ℤ := fun k =>
      let Q := (3 * (p : ℤ) * k) • P
      let t := walshTriple p (pointNumX Q) (pointNumY Q) (pointDenom Q : ℤ)
      (t.1, t.2.1, t.2.2 / (p : ℤ))
    (∀ k : ℤ, 1 ≤ k →
      let (x, y, z) := sol k
      x ^ 3 + y ^ 3 = (p : ℤ) ^ 4 * z ^ 3 ∧
        x ≠ 0 ∧ y ≠ 0 ∧ 0 < z ∧
        Nat.Coprime x.natAbs y.natAbs ∧
        Nat.Coprime y.natAbs z.natAbs ∧
        Nat.Coprime x.natAbs z.natAbs ∧
        PaperLib.Int.IsRFull 3 (x ^ 3) ∧
        PaperLib.Int.IsRFull 3 (y ^ 3) ∧
        PaperLib.Int.IsRFull 3 ((p : ℤ) ^ 4 * z ^ 3)) ∧
    (∀ k₁ k₂ : ℤ, 1 ≤ k₁ → 1 ≤ k₂ → sol k₁ = sol k₂ → k₁ = k₂) := by
  dsimp only
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hc_neg : -432 * (p : ℤ) ^ 2 < 0 := by
    have : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_ne_zero hp_ne
    nlinarith
  have hQ_ne : ∀ k : ℤ, 1 ≤ k → (3 * (p : ℤ) * k) • P ≠ 0 := by
    intro k hk
    exact hP_inf (3 * (p : ℤ) * k) (mul_ne_zero (mul_ne_zero (by norm_num) hp_ne) (by linarith))
  have hpd_dvd : ∀ k : ℤ, 1 ≤ k → p ∣ pointDenom ((3 * (p : ℤ) * k) • P) := by
    intro k hk
    have h3p := inKernelOfReduction_three_mul_prime_smul hp hp_odd P
    have hcomm : (3 * (p : ℤ) * k) • P = k • ((3 * (p : ℤ)) • P) := by
      rw [mul_comm (3 * (p : ℤ)) k, mul_smul]
    have hker : inKernelOfReduction (-432 * (p : ℤ) ^ 2) p ((3 * (p : ℤ) * k) • P) := by
      rw [hcomm]
      exact inKernelOfReduction_zsmul hp hp_odd h3p k
    exact ((inKernelOfReduction_iff_dvd_pointDenom hp ((3 * (p : ℤ) * k) • P)).mp hker).resolve_left
      (hQ_ne k hk)
  have hspec : ∀ k : ℤ, 1 ≤ k →
      let Q := (3 * (p : ℤ) * k) • P
      let t := walshTriple p (pointNumX Q) (pointNumY Q) (pointDenom Q : ℤ)
      t.2.2 = (p : ℤ) * (t.2.2 / (p : ℤ)) ∧
        t.1 ^ 3 + t.2.1 ^ 3 = (p : ℤ) ^ 4 * (t.2.2 / (p : ℤ)) ^ 3 ∧
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ 0 < t.2.2 / (p : ℤ) ∧
        Nat.Coprime t.1.natAbs t.2.1.natAbs ∧
        Nat.Coprime t.2.1.natAbs (t.2.2 / (p : ℤ)).natAbs ∧
        Nat.Coprime t.1.natAbs (t.2.2 / (p : ℤ)).natAbs ∧
        PaperLib.Int.IsRFull 3 (t.1 ^ 3) ∧
        PaperLib.Int.IsRFull 3 (t.2.1 ^ 3) ∧
        PaperLib.Int.IsRFull 3 ((p : ℤ) ^ 4 * (t.2.2 / (p : ℤ)) ^ 3) := by
    intro k hk
    dsimp only
    set Q := (3 * (p : ℤ) * k) • P
    obtain ⟨hd_pos, _, _, _, _, hcop, heq_uvd⟩ := point_coords_lowest_terms (hQ_ne k hk)
    have hd_zpos : (0 : ℤ) < (pointDenom Q : ℤ) := Int.natCast_pos.mpr hd_pos
    have hu_ne : pointNumX Q ≠ 0 := pointNumX_ne_zero_of_neg_const hc_neg heq_uvd hd_zpos
    have hpd_int : (p : ℤ) ∣ (pointDenom Q : ℤ) := Int.ofNat_dvd.mpr (hpd_dvd k hk)
    obtain ⟨hz₀_eq, hcubic, _, _, hz_pos, hxy, hxz, hyz⟩ :=
      walshTriple_prime_pow_four hp hd_zpos hu_ne hcop (by linear_combination heq_uvd) hpd_int
    obtain ⟨hx_nz, hy_nz⟩ := nonzero_coords_of_prime_pow_four hp hcubic hz_pos
    have h3full_cube : ∀ a : ℤ, PaperLib.Int.IsRFull 3 (a ^ 3) := by
      intro a
      rw [PaperLib.Int.isRFull_natAbs_iff, Int.natAbs_pow]
      intro q hq hqdvd
      exact pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hqdvd) 3
    have h3full_z : PaperLib.Int.IsRFull 3 ((p : ℤ) ^ 4 *
        ((walshTriple p (pointNumX Q) (pointNumY Q) (pointDenom Q : ℤ)).2.2 / (p : ℤ)) ^ 3) := by
      rw [PaperLib.Int.isRFull_natAbs_iff, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
        Int.natAbs_natCast]
      intro q hq hqdvd
      rcases hq.dvd_mul.mp hqdvd with hqp | hqz
      · have hpq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
        subst hpq
        exact dvd_mul_of_dvd_left (pow_dvd_pow q (by decide : 3 ≤ 4)) _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hq.dvd_of_dvd_pow hqz) 3) _
    exact ⟨hz₀_eq, hcubic, hx_nz, hy_nz, hz_pos,
      Int.isCoprime_iff_nat_coprime.mp hxy,
      Int.isCoprime_iff_nat_coprime.mp hyz,
      Int.isCoprime_iff_nat_coprime.mp hxz,
      h3full_cube _, h3full_cube _, h3full_z⟩
  refine ⟨fun k hk => ?_, fun k₁ k₂ hk₁ hk₂ hsol_eq => ?_⟩
  · obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hspec k hk
    exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · simp only [Prod.mk.injEq] at hsol_eq
    obtain ⟨hx_eq, hy_eq, hz_div_eq⟩ := hsol_eq
    have hz₀₁ := (hspec k₁ hk₁).1
    have hz₀₂ := (hspec k₂ hk₂).1
    have hz₀_eq : (walshTriple p (pointNumX ((3 * (p : ℤ) * k₁) • P))
        (pointNumY ((3 * (p : ℤ) * k₁) • P)) (pointDenom ((3 * (p : ℤ) * k₁) • P) : ℤ)).2.2 =
        (walshTriple p (pointNumX ((3 * (p : ℤ) * k₂) • P))
        (pointNumY ((3 * (p : ℤ) * k₂) • P)) (pointDenom ((3 * (p : ℤ) * k₂) • P) : ℤ)).2.2 := by
      rw [hz₀₁, hz₀₂, hz_div_eq]
    have htrip_eq : walshTriple p (pointNumX ((3 * (p : ℤ) * k₁) • P))
        (pointNumY ((3 * (p : ℤ) * k₁) • P)) (pointDenom ((3 * (p : ℤ) * k₁) • P) : ℤ) =
        walshTriple p (pointNumX ((3 * (p : ℤ) * k₂) • P))
        (pointNumY ((3 * (p : ℤ) * k₂) • P)) (pointDenom ((3 * (p : ℤ) * k₂) • P) : ℤ) :=
      Prod.ext hx_eq (Prod.ext hy_eq hz₀_eq)
    obtain ⟨hd₁_pos, _, _, hx₁_coord, hy₁_coord, _, heq₁⟩ :=
      point_coords_lowest_terms (hQ_ne k₁ hk₁)
    obtain ⟨hd₂_pos, _, _, hx₂_coord, hy₂_coord, _, heq₂⟩ :=
      point_coords_lowest_terms (hQ_ne k₂ hk₂)
    have hu₁_ne : pointNumX ((3 * (p : ℤ) * k₁) • P) ≠ 0 :=
      pointNumX_ne_zero_of_neg_const hc_neg heq₁ (Int.natCast_pos.mpr hd₁_pos)
    have hu₂_ne : pointNumX ((3 * (p : ℤ) * k₂) • P) ≠ 0 :=
      pointNumX_ne_zero_of_neg_const hc_neg heq₂ (Int.natCast_pos.mpr hd₂_pos)
    obtain ⟨hxc, hyc⟩ := walshTriple_injective hp.pos hu₁_ne (Int.natCast_ne_zero.mpr hd₁_pos.ne')
      hu₂_ne (Int.natCast_ne_zero.mpr hd₂_pos.ne')
      (by linear_combination heq₁) (by linear_combination heq₂) htrip_eq
    have hQ_eq : (3 * (p : ℤ) * k₁) • P = (3 * (p : ℤ) * k₂) • P := by
      rw [← some_coords (hQ_ne k₁ hk₁), ← some_coords (hQ_ne k₂ hk₂), some.injEq]
      exact ⟨by rw [hx₁_coord, hx₂_coord, hxc], by rw [hy₁_coord, hy₂_coord, hyc]⟩
    have hdiff0 : (3 * (p : ℤ) * (k₁ - k₂)) • P = 0 := by
      have h1 : 3 * (p : ℤ) * (k₁ - k₂) = 3 * (p : ℤ) * k₁ - 3 * (p : ℤ) * k₂ := by ring
      rw [h1, sub_smul, hQ_eq, sub_self]
    by_contra hne
    exact hP_inf (3 * (p : ℤ) * (k₁ - k₂))
      (mul_ne_zero (mul_ne_zero (by norm_num) hp_ne) (sub_ne_zero.mpr hne)) hdiff0

/-- **Theorem 1.1** (`arXiv:2404.03970`, Theorem 1.1):
let `p` denote an odd prime for which the curve `E : Y ^ 2 = X ^ 3 - 432 * p ^ 2`
(`walshCurve2 (p : ℚ)`) has positive Mordell--Weil rank. Then there exist infinitely many
pairwise coprime integer solutions `(x, y, z)` to `x ^ 3 + y ^ 3 = p ^ 4 * z ^ 3` (indexed by an
injective family `sol : ℕ → ℤ × ℤ × ℤ`), and each solution yields pairwise coprime $3$-powerful
numbers. -/
theorem walsh_theorem_1_1 {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hrk : 0 < mordellWeilRank
      (@WeierstrassCurve.toAbelianVariety ℚ _ (walshCurve2 (p : ℚ))
        (walshCurve2_isElliptic (Nat.cast_ne_zero.mpr hp.ne_zero)))) :
    ∃ sol : ℕ → ℤ × ℤ × ℤ,
      Function.Injective sol ∧
      ∀ n : ℕ,
        let (x, y, z) := sol n
        x ^ 3 + y ^ 3 = (p : ℤ) ^ 4 * z ^ 3 ∧
          x ≠ 0 ∧ y ≠ 0 ∧ 0 < z ∧
          Nat.Coprime x.natAbs y.natAbs ∧
          Nat.Coprime y.natAbs z.natAbs ∧
          Nat.Coprime x.natAbs z.natAbs ∧
          PaperLib.Int.IsRFull 3 (x ^ 3) ∧
          PaperLib.Int.IsRFull 3 (y ^ 3) ∧
          PaperLib.Int.IsRFull 3 ((p : ℤ) ^ 4 * z ^ 3) := by
  have hcurve := walshCurve2_nat_eq p
  have : (walshCurve2 (p : ℚ)).IsElliptic :=
    walshCurve2_isElliptic (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [mordellWeilRank_toAbelianVariety, hcurve] at hrk
  obtain ⟨P, hP_inf⟩ := exists_infinite_order_of_finrank_pos hrk
  obtain ⟨hsol_prop, hsol_inj⟩ := walsh_theorem_1_1_from_point hp hp_odd hP_inf
  refine ⟨fun n =>
      let k : ℤ := (n : ℤ) + 1
      let Q := (3 * (p : ℤ) * k) • P
      let t := walshTriple p (pointNumX Q) (pointNumY Q) (pointDenom Q : ℤ)
      (t.1, t.2.1, t.2.2 / (p : ℤ)), ?_, ?_⟩
  · intro n₁ n₂ heq
    have h1 := hsol_inj ((n₁ : ℤ) + 1) ((n₂ : ℤ) + 1) (by omega) (by omega) heq
    omega
  · intro n
    exact hsol_prop ((n : ℤ) + 1) (by omega)

/-- **Section 2 squarefree gluing theorem** (`arXiv:2404.03970`, Section 2):
for any odd squarefree integer `m > 1` for which `E_{m,2} : Y ^ 2 = X ^ 3 - 432 * m ^ 2` has
positive Mordell--Weil rank, multiples `(3 * m * k) • P` (`k ≥ 1`) yield infinitely many pairwise
coprime integer solutions `(x, y, z)` to `x ^ 3 + y ^ 3 = m ^ 4 * z ^ 3`. -/
theorem walsh_squarefree_solutions {m : ℕ} (hm_gt : 1 < m) (hm_odd : Odd m) (hm_sq : Squarefree m)
    (hrk : 0 < mordellWeilRank
      (@WeierstrassCurve.toAbelianVariety ℚ _ (walshCurve2 (m : ℚ))
        (walshCurve2_isElliptic (Nat.cast_ne_zero.mpr (by omega))))) :
    ∃ sol : ℕ → ℤ × ℤ × ℤ,
      Function.Injective sol ∧
      ∀ n : ℕ,
        let (x, y, z) := sol n
        x ^ 3 + y ^ 3 = (m : ℤ) ^ 4 * z ^ 3 ∧
          0 < z ∧
          Nat.Coprime x.natAbs y.natAbs ∧
          Nat.Coprime y.natAbs z.natAbs ∧
          Nat.Coprime x.natAbs z.natAbs := by
  have hm_ne_nat : m ≠ 0 := by omega
  have hm_ne : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm_ne_nat
  have hc_neg : -432 * (m : ℤ) ^ 2 < 0 := by
    have : (0 : ℤ) < (m : ℤ) ^ 2 := sq_pos_of_ne_zero hm_ne
    nlinarith
  have hcurve := walshCurve2_nat_eq m
  have : (walshCurve2 (m : ℚ)).IsElliptic :=
    walshCurve2_isElliptic (Nat.cast_ne_zero.mpr hm_ne_nat)
  rw [mordellWeilRank_toAbelianVariety, hcurve] at hrk
  obtain ⟨P, hP_inf⟩ := exists_infinite_order_of_finrank_pos hrk
  have hQ_ne : ∀ k : ℤ, 1 ≤ k → (3 * (m : ℤ) * k) • P ≠ 0 := by
    intro k hk
    exact hP_inf (3 * (m : ℤ) * k) (mul_ne_zero (mul_ne_zero (by norm_num) hm_ne) (by linarith))
  have hspec : ∀ k : ℤ, 1 ≤ k →
      let Q := (3 * (m : ℤ) * k) • P
      let t := walshTriple m (pointNumX Q) (pointNumY Q) (pointDenom Q : ℤ)
      t.2.2 = (m : ℤ) * (t.2.2 / (m : ℤ)) ∧
        t.1 ^ 3 + t.2.1 ^ 3 = (m : ℤ) ^ 4 * (t.2.2 / (m : ℤ)) ^ 3 ∧
        0 < t.2.2 / (m : ℤ) ∧
        Nat.Coprime t.1.natAbs t.2.1.natAbs ∧
        Nat.Coprime t.2.1.natAbs (t.2.2 / (m : ℤ)).natAbs ∧
        Nat.Coprime t.1.natAbs (t.2.2 / (m : ℤ)).natAbs := by
    intro k hk
    dsimp only
    set Q := (3 * (m : ℤ) * k) • P
    obtain ⟨hd_pos, _, _, _, _, hcop, heq_uvd⟩ := point_coords_lowest_terms (hQ_ne k hk)
    have hd_zpos : (0 : ℤ) < (pointDenom Q : ℤ) := Int.natCast_pos.mpr hd_pos
    have hu_ne : pointNumX Q ≠ 0 := pointNumX_ne_zero_of_neg_const hc_neg heq_uvd hd_zpos
    have hm_dvd_Q : m ∣ pointDenom Q := by
      have hcomm : Q = (3 * (m : ℤ)) • (k • P) := by
        dsimp only [Q]
        rw [← mul_smul]
      have hkP0 : (3 * (m : ℤ)) • (k • P) ≠ 0 := by rw [← hcomm]; exact hQ_ne k hk
      have h1 := squarefree_dvd_pointDenom_three_mul_smul hm_odd hm_sq (k • P) hkP0
      rwa [← hcomm] at h1
    obtain ⟨h1, h2, _, _, h5, h6, h7, h8⟩ :=
      walshTriple_squarefree_pow_four hm_sq hm_gt hd_zpos hu_ne hcop
        (by linear_combination heq_uvd) (Int.ofNat_dvd.mpr hm_dvd_Q)
    exact ⟨h1, h2, h5,
      Int.isCoprime_iff_nat_coprime.mp h6,
      Int.isCoprime_iff_nat_coprime.mp h8,
      Int.isCoprime_iff_nat_coprime.mp h7⟩
  refine ⟨fun n =>
      let k : ℤ := (n : ℤ) + 1
      let Q := (3 * (m : ℤ) * k) • P
      let t := walshTriple m (pointNumX Q) (pointNumY Q) (pointDenom Q : ℤ)
      (t.1, t.2.1, t.2.2 / (m : ℤ)), ?_, ?_⟩
  · intro n₁ n₂ hsol_eq
    dsimp only at hsol_eq
    simp only [Prod.mk.injEq] at hsol_eq
    obtain ⟨hx_eq, hy_eq, hz_div_eq⟩ := hsol_eq
    have hk₁ : (1 : ℤ) ≤ (n₁ : ℤ) + 1 := by omega
    have hk₂ : (1 : ℤ) ≤ (n₂ : ℤ) + 1 := by omega
    have hz₀₁ := (hspec ((n₁ : ℤ) + 1) hk₁).1
    have hz₀₂ := (hspec ((n₂ : ℤ) + 1) hk₂).1
    have hz₀_eq : (walshTriple m (pointNumX ((3 * (m : ℤ) * ((n₁ : ℤ) + 1)) • P))
        (pointNumY ((3 * (m : ℤ) * ((n₁ : ℤ) + 1)) • P))
        (pointDenom ((3 * (m : ℤ) * ((n₁ : ℤ) + 1)) • P) : ℤ)).2.2 =
        (walshTriple m (pointNumX ((3 * (m : ℤ) * ((n₂ : ℤ) + 1)) • P))
        (pointNumY ((3 * (m : ℤ) * ((n₂ : ℤ) + 1)) • P))
        (pointDenom ((3 * (m : ℤ) * ((n₂ : ℤ) + 1)) • P) : ℤ)).2.2 := by
      rw [hz₀₁, hz₀₂, hz_div_eq]
    have htrip_eq := Prod.ext hx_eq (Prod.ext hy_eq hz₀_eq)
    obtain ⟨hd₁_pos, _, _, hx₁_coord, hy₁_coord, _, heq₁⟩ :=
      point_coords_lowest_terms (hQ_ne ((n₁ : ℤ) + 1) hk₁)
    obtain ⟨hd₂_pos, _, _, hx₂_coord, hy₂_coord, _, heq₂⟩ :=
      point_coords_lowest_terms (hQ_ne ((n₂ : ℤ) + 1) hk₂)
    have hu₁_ne : pointNumX ((3 * (m : ℤ) * ((n₁ : ℤ) + 1)) • P) ≠ 0 :=
      pointNumX_ne_zero_of_neg_const hc_neg heq₁ (Int.natCast_pos.mpr hd₁_pos)
    have hu₂_ne : pointNumX ((3 * (m : ℤ) * ((n₂ : ℤ) + 1)) • P) ≠ 0 :=
      pointNumX_ne_zero_of_neg_const hc_neg heq₂ (Int.natCast_pos.mpr hd₂_pos)
    obtain ⟨hxc, hyc⟩ := walshTriple_injective (by omega : 0 < m)
      hu₁_ne (Int.natCast_ne_zero.mpr hd₁_pos.ne')
      hu₂_ne (Int.natCast_ne_zero.mpr hd₂_pos.ne')
      (by linear_combination heq₁) (by linear_combination heq₂) htrip_eq
    have hQ_eq : (3 * (m : ℤ) * ((n₁ : ℤ) + 1)) • P = (3 * (m : ℤ) * ((n₂ : ℤ) + 1)) • P := by
      rw [← some_coords (hQ_ne ((n₁ : ℤ) + 1) hk₁), ← some_coords (hQ_ne ((n₂ : ℤ) + 1) hk₂),
        some.injEq]
      exact ⟨by rw [hx₁_coord, hx₂_coord, hxc], by rw [hy₁_coord, hy₂_coord, hyc]⟩
    have hdiff0 : (3 * (m : ℤ) * (((n₁ : ℤ) + 1) - ((n₂ : ℤ) + 1))) • P = 0 := by
      have h1 : 3 * (m : ℤ) * (((n₁ : ℤ) + 1) - ((n₂ : ℤ) + 1)) =
          3 * (m : ℤ) * ((n₁ : ℤ) + 1) - 3 * (m : ℤ) * ((n₂ : ℤ) + 1) := by ring
      rw [h1, sub_smul, hQ_eq, sub_self]
    by_contra hne
    have hne_z : ((n₁ : ℤ) + 1) - ((n₂ : ℤ) + 1) ≠ 0 := by omega
    exact hP_inf (3 * (m : ℤ) * (((n₁ : ℤ) + 1) - ((n₂ : ℤ) + 1)))
      (mul_ne_zero (mul_ne_zero (by norm_num) hm_ne) hne_z) hdiff0
  · intro n
    obtain ⟨_, h2, h3, h4, h5, h6⟩ := hspec ((n : ℤ) + 1) (by omega)
    exact ⟨h2, h3, h4, h5, h6⟩

/-- **Concrete example `m = 35`** (`arXiv:2404.03970`, Section 2):
since `35 = 5 * 7` is odd and squarefree (`1 < 35`), `105 • P = (3 * 35) • P` lies in `E₁(ℚ, 5)`
and `E₁(ℚ, 7)` for every rational point `P` on `E_{35,2} : Y ^ 2 = X ^ 3 - 529200`, and if
`E_{35,2}` has positive Mordell--Weil rank, there exist infinitely many pairwise coprime integer
solutions `(x, y, z)` to `x ^ 3 + y ^ 3 = 35 ^ 4 * z ^ 3`. -/
theorem walsh_squarefree_thirty_five :
    (∀ P : (shortWeierstrassCurve ((-432 * (35 : ℤ) ^ 2 : ℤ) : ℚ)).toAffine.Point,
      inKernelOfReduction (-432 * (35 : ℤ) ^ 2) 5 ((105 : ℤ) • P) ∧
        inKernelOfReduction (-432 * (35 : ℤ) ^ 2) 7 ((105 : ℤ) • P)) ∧
    (0 < mordellWeilRank
        (@WeierstrassCurve.toAbelianVariety ℚ _ (walshCurve2 (35 : ℚ))
          (walshCurve2_isElliptic (by norm_num))) →
      ∃ sol : ℕ → ℤ × ℤ × ℤ,
        Function.Injective sol ∧
        ∀ n : ℕ,
          let (x, y, z) := sol n
          x ^ 3 + y ^ 3 = (35 : ℤ) ^ 4 * z ^ 3 ∧
            0 < z ∧
            Nat.Coprime x.natAbs y.natAbs ∧
            Nat.Coprime y.natAbs z.natAbs ∧
            Nat.Coprime x.natAbs z.natAbs) := by
  have h35_odd : Odd 35 := by decide
  have h35_sq : Squarefree 35 := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hq2
    have hle : q * q ≤ 35 := Nat.le_of_dvd (by decide) hq2
    have hq_le : q ≤ 5 := by nlinarith [hq.two_le]
    interval_cases q <;> first | exact absurd hq (by decide) | norm_num at hq2
  refine ⟨fun P => ?_, walsh_squarefree_solutions (by decide) h35_odd h35_sq⟩
  have h5 := inKernelOfReduction_three_mul_squarefree_smul h35_odd h35_sq
    (by decide : Nat.Prime 5) (by decide : 5 ∣ 35) P
  have h7 := inKernelOfReduction_three_mul_squarefree_smul h35_odd h35_sq
    (by decide : Nat.Prime 7) (by decide : 7 ∣ 35) P
  have h105_5 : (105 : ℤ) • P = (7 : ℤ) • ((3 * (5 : ℤ)) • P) := by
    rw [← mul_smul]; norm_num
  have h105_7 : (105 : ℤ) • P = (5 : ℤ) • ((3 * (7 : ℤ)) • P) := by
    rw [← mul_smul]; norm_num
  exact ⟨by rw [h105_5]; exact inKernelOfReduction_zsmul (by decide) (by decide) h5 7,
    by rw [h105_7]; exact inKernelOfReduction_zsmul (by decide) (by decide) h7 5⟩

end TheoremOneOne

end Papers.arxiv_2404_03970
