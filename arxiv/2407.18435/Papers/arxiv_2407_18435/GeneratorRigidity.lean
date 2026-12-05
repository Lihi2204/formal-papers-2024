module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kazuki Sato, "Automorphism Group of the Holomorph of a Cyclic Group",
   arXiv:2407.18435 (v1), https://arxiv.org/abs/2407.18435,
   Mathematical Proceedings of the Royal Irish Academy 124A (2024), no. 2, 47-52,
   DOI: 10.1353/mpr.2024.a934189. Original paper copyright (c) 2024 Kazuki Sato, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2407_18435.Preliminaries

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generator Rigidity in the Holomorph of a Cyclic Group of Order $2 p^e$

This module formalizes the first half of Section 3 (Lemmas 3.1–3.4) of Kazuki Sato,
*Automorphism group of the holomorph of a cyclic group* (`arXiv:2407.18435v1`).

Let $p$ be an odd prime, let $e > 0$ be a positive integer, and set $n = 2 p^e$. Let $C$ be a
cyclic group of order $n$ with holomorph $G = \mathrm{Hol}(C) = C \rtimes \mathrm{Aut}(C)$, and fix
generators $x \in C$ and $y \in \mathrm{Aut}(C)$ satisfying $y(x) = x^k$ where $1 < k < n$ and
$\gcd(k, n) = 1$. Writing $\tilde{x} = \mathrm{inl}(x)$ and $\tilde{y} = \mathrm{inr}(y)$ inside
$G$, we establish:

1. **Semidirect word identities**:
   - `Holomorph.inr_pow_conj_inl_zpow` (Lemma 3.1, `\label{lemma31}`):
     $\tilde{y}^b \tilde{x}^a \tilde{y}^{-b} = \tilde{x}^{a k^b}$ for all $a \in \mathbb{Z}$ and
     $b \in \mathbb{N}$.
   - `Holomorph.inl_zpow_mul_inr_pow_pow` (Lemma 3.2, `\label{lemma32}`):
     $(\tilde{x}^a \tilde{y}^b)^m = \tilde{x}^{a \sum_{i = 0}^{m - 1} k^{b i}} \tilde{y}^{b m}$
     for all $a \in \mathbb{Z}$, $b \in \mathbb{N}$, and $m \in \mathbb{N}$ (in particular for
     every positive integer $m > 0$).
2. **Normal-form decomposition and primitive-root order**:
   - `Holomorph.generator_normal_form`: element orders $\mathrm{ord}(x) = 2 p^e$,
     $\mathrm{ord}(y) = \varphi(2 p^e)$, and normal-form factorization
     $w = \tilde{x}^a \tilde{y}^b$ ($0 \le b < \varphi(2 p^e)$) for every $w \in \mathrm{Hol}(C)$.
   - `Holomorph.orderOf_unitOfIsCoprime_eq_totient`: the unit $k \bmod 2 p^e$ in
     $(\mathbb{Z}/2 p^e \mathbb{Z})^\times$ has multiplicative order $\varphi(2 p^e)$.
3. **Rigidity of $\alpha \in \mathrm{Aut}(\mathrm{Hol}(C))$ on $\tilde{x}$ and $\tilde{y}$**:
   - `Holomorph.aut_inl_gen_eq_zpow` (Lemma 3.3, `\label{x}`): every $\alpha \in \mathrm{Aut}(G)$
     satisfies $\alpha(\tilde{x}) = \tilde{x}^a$ for an integer $a$ coprime to $n$, and hence
     $\alpha(\tilde{x}) = \mathrm{inl}(y^j(x))$ for some $j \in \mathbb{Z}$.
   - `Holomorph.aut_inr_gen_eq_inl_zpow_mul` (Lemma 3.4, `\label{y}`): every
     $\alpha \in \mathrm{Aut}(G)$ satisfies $\alpha(\tilde{y}) = \tilde{x}^c \tilde{y}$ for some
     $c \in \mathbb{Z}$.

## Main declarations

- `Holomorph.inr_pow_conj_inl_zpow`: Lemma 3.1 (`\label{lemma31}`).
- `Holomorph.inl_zpow_mul_inr_pow_pow`: Lemma 3.2 (`\label{lemma32}`).
- `Holomorph.generator_normal_form`: Section 3 normal-form decomposition in `Holomorph C`.
- `Holomorph.orderOf_unitOfIsCoprime_eq_totient`: primitive-root order of `k` in `(ZMod (2*p^e))ˣ`.
- `Holomorph.aut_inl_gen_eq_zpow`: Lemma 3.3 (`\label{x}`).
- `Holomorph.aut_inr_gen_eq_inl_zpow_mul`: Lemma 3.4 (`\label{y}`).

## Source correspondence

- `main.tex` (`arXiv:2407.18435v1`):
  - `\label{lemma31}` (Lemma 3.1): `Holomorph.inr_pow_conj_inl_zpow`.
  - `\label{lemma32}` (Lemma 3.2): `Holomorph.inl_zpow_mul_inr_pow_pow`.
  - `\label{x}` (Lemma 3.3): `Holomorph.aut_inl_gen_eq_zpow`.
  - `\label{y}` (Lemma 3.4): `Holomorph.aut_inr_gen_eq_inl_zpow_mul`.
-/

public section

namespace Papers.arxiv_2407_18435

namespace Holomorph

/-! ### Semidirect Word Identities in `Holomorph C` -/

section WordIdentities

variable {C : Type*} [Group C]

/-- For any group `C`, elements `x ∈ C` and `y ∈ Aut(C)`, and integer `k` satisfying `y x = x ^ k`,
conjugating `(inl x) ^ a` by `(inr y) ^ b` in `Holomorph C` gives `(inl x) ^ (a * k ^ b)` for all
`a : ℤ` and `b : ℕ`. -/
theorem inr_pow_conj_inl_zpow {x : C} {y : MulAut C} {k : ℤ} (hyx : y x = x ^ k)
    (a : ℤ) (b : ℕ) :
    (SemidirectProduct.inr y : Holomorph C) ^ b * (SemidirectProduct.inl x) ^ a *
        ((SemidirectProduct.inr y) ^ b)⁻¹ =
      (SemidirectProduct.inl x) ^ (a * k ^ b) := by
  have hy_pow : ∀ m : ℕ, (y ^ m) x = x ^ (k ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_zpow, hyx, ← zpow_mul, mul_comm k (k ^ m),
        pow_succ]
  have hconj : (SemidirectProduct.inr y : Holomorph C) ^ b * (SemidirectProduct.inl x) ^ a *
        ((SemidirectProduct.inr y) ^ b)⁻¹ =
      SemidirectProduct.inl ((y ^ b) (x ^ a)) := by
    rw [← map_pow, ← map_zpow, ← map_inv, ← SemidirectProduct.inl_aut, MonoidHom.id_apply]
  rw [hconj, map_zpow, hy_pow b, ← zpow_mul, mul_comm (k ^ b) a, map_zpow]

/-- For any group `C`, elements `x ∈ C` and `y ∈ Aut(C)`, and integer `k` satisfying `y x = x ^ k`,
`((inl x) ^ a * (inr y) ^ b) ^ m = (inl x) ^ (a * ∑ i ∈ Finset.range m, k ^ (b * i)) *
(inr y) ^ (b * m)` holds in `Holomorph C` for all `a : ℤ` and `b m : ℕ`. -/
theorem inl_zpow_mul_inr_pow_pow {x : C} {y : MulAut C} {k : ℤ} (hyx : y x = x ^ k)
    (a : ℤ) (b m : ℕ) :
    ((SemidirectProduct.inl x : Holomorph C) ^ a * (SemidirectProduct.inr y) ^ b) ^ m =
      (SemidirectProduct.inl x) ^ (a * ∑ i ∈ Finset.range m, k ^ (b * i)) *
        (SemidirectProduct.inr y) ^ (b * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    calc
      (SemidirectProduct.inl x : Holomorph C) ^ (a * ∑ i ∈ Finset.range m, k ^ (b * i)) *
            (SemidirectProduct.inr y) ^ (b * m) *
            ((SemidirectProduct.inl x) ^ a * (SemidirectProduct.inr y) ^ b)
          = (SemidirectProduct.inl x) ^ (a * ∑ i ∈ Finset.range m, k ^ (b * i)) *
              ((SemidirectProduct.inr y) ^ (b * m) * (SemidirectProduct.inl x) ^ a *
                ((SemidirectProduct.inr y) ^ (b * m))⁻¹) *
              ((SemidirectProduct.inr y) ^ (b * m) * (SemidirectProduct.inr y) ^ b) := by
            group
      _ = (SemidirectProduct.inl x) ^ (a * ∑ i ∈ Finset.range m, k ^ (b * i)) *
            (SemidirectProduct.inl x) ^ (a * k ^ (b * m)) *
            (SemidirectProduct.inr y) ^ (b * (m + 1)) := by
            rw [inr_pow_conj_inl_zpow hyx a (b * m), ← pow_add, Nat.mul_succ]
      _ = (SemidirectProduct.inl x) ^ (a * ∑ i ∈ Finset.range (m + 1), k ^ (b * i)) *
            (SemidirectProduct.inr y) ^ (b * (m + 1)) := by
            rw [← zpow_add, ← mul_add, ← Finset.sum_range_succ]

end WordIdentities

/-! ### Normal Forms and Generator Rigidity in `Holomorph C` for `|C| = 2 p^e` -/

section GeneratorRigidity

variable {C : Type*} [Group C] {p e : ℕ}

private lemma two_mul_prime_pow_pos (hp : p.Prime) : 0 < 2 * p ^ e :=
  Nat.mul_pos (by decide) (pow_pos hp.pos e)

private lemma six_le_two_mul_prime_pow (hp : p.Prime) (hodd : Odd p) (he : 0 < e) :
    6 ≤ 2 * p ^ e := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hodd with ⟨m, rfl⟩
    omega
  have hpe : 3 ≤ p ^ e := le_trans hp3 (Nat.le_self_pow he.ne' p)
  omega

/-- Positivity `0 < (2 * p ^ e).totient` for an odd prime `p` and `e > 0`. -/
theorem totient_two_mul_prime_pow_pos (hp : p.Prime) (hodd : Odd p) (he : 0 < e) :
    0 < (2 * p ^ e).totient := by
  rw [ZMod.totient_two_mul_prime_pow hp hodd he]
  have hp3 : 2 ≤ p - 1 := by
    have := hp.two_le
    rcases hodd with ⟨m, rfl⟩
    omega
  exact Nat.mul_pos (pow_pos hp.pos _) (by omega)

/-- Generator orders and normal-form factorization `w = (inl x)^a * (inr y)^b`
(`0 ≤ b < (2 * p ^ e).totient`) in `Holomorph C` when `p` is an odd prime, `e > 0`,
`Nat.card C = 2 * p ^ e`, `Subgroup.zpowers x = ⊤`, and `Subgroup.zpowers y = ⊤`. -/
theorem generator_normal_form
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤) :
    (orderOf x = 2 * p ^ e) ∧
      (orderOf y = (2 * p ^ e).totient) ∧
      (∀ w : Holomorph C, ∃ a : ℤ, ∃ b : ℕ, b < (2 * p ^ e).totient ∧
        w = (SemidirectProduct.inl x) ^ a * (SemidirectProduct.inr y) ^ b) := by
  have : Finite C := Nat.finite_of_card_ne_zero (hcard ▸ (two_mul_prime_pow_pos hp).ne')
  have : IsCyclic C := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hx⟩
  have hord_x : orderOf x = 2 * p ^ e := by
    rw [← Nat.card_zpowers, hx, Subgroup.card_top, hcard]
  have hord_y : orderOf y = (2 * p ^ e).totient := by
    rw [← Nat.card_zpowers, hy, Subgroup.card_top, IsCyclic.card_mulAut, hcard]
  refine ⟨hord_x, hord_y, fun w ↦ ?_⟩
  have hmem_x : w.left ∈ Subgroup.zpowers x := hx ▸ Subgroup.mem_top w.left
  rcases Subgroup.mem_zpowers_iff.mp hmem_x with ⟨a, ha⟩
  have hmem_y : w.right ∈ Subgroup.zpowers y := hy ▸ Subgroup.mem_top w.right
  rcases Subgroup.mem_zpowers_iff.mp hmem_y with ⟨d, hd⟩
  let φn := (2 * p ^ e).totient
  have hφ_pos : 0 < φn := totient_two_mul_prime_pow_pos hp hodd he
  let b : ℕ := (d % (φn : ℤ)).toNat
  have hb_lt : b < φn := by
    have hφZ : (0 : ℤ) < (φn : ℤ) := Nat.cast_pos.mpr hφ_pos
    have hlt := Int.emod_lt_of_pos d hφZ
    have hnn := Int.emod_nonneg d hφZ.ne'
    omega
  have hy_eq : y ^ b = w.right := by
    have hφZ : (0 : ℤ) < (φn : ℤ) := Nat.cast_pos.mpr hφ_pos
    have hcast : (b : ℤ) = d % (φn : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg d hφZ.ne')
    calc
      y ^ b = y ^ (b : ℤ) := (zpow_natCast y b).symm
      _ = y ^ (d % (φn : ℤ)) := by rw [hcast]
      _ = y ^ (d % (orderOf y : ℤ)) := by rw [hord_y]
      _ = y ^ d := zpow_mod_orderOf y d
      _ = w.right := hd
  refine ⟨a, b, hb_lt, ?_⟩
  rw [← map_zpow, ← map_pow, ha, hy_eq, SemidirectProduct.inl_left_mul_inr_right]

/-- If `p` is a prime, `C` is a group of cardinality `2 * p ^ e` generated by `x`, `Aut(C)` is
generated by `y`, and `y x = x ^ k` for an integer `k` coprime to `2 * p ^ e`, then
`ZMod.unitOfIsCoprime k hk` has multiplicative order `(2 * p ^ e).totient` in
`(ZMod (2 * p ^ e))ˣ`. -/
theorem orderOf_unitOfIsCoprime_eq_totient
    (hp : p.Prime) (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ)) (hyx : y x = x ^ k) :
    orderOf (ZMod.unitOfIsCoprime k hk) = (2 * p ^ e).totient := by
  have : Finite C := Nat.finite_of_card_ne_zero (hcard ▸ (two_mul_prime_pow_pos hp).ne')
  have : IsCyclic C := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hx⟩
  have hord_x : orderOf x = 2 * p ^ e := by
    rw [← Nat.card_zpowers, hx, Subgroup.card_top, hcard]
  have hord_y : orderOf y = (2 * p ^ e).totient := by
    rw [← Nat.card_zpowers, hy, Subgroup.card_top, IsCyclic.card_mulAut, hcard]
  have hy_pow : ∀ m : ℕ, (y ^ m) x = x ^ (k ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_zpow, hyx, ← zpow_mul, mul_comm k (k ^ m), pow_succ]
  have hpow_iff : ∀ m : ℕ, y ^ m = 1 ↔ ZMod.unitOfIsCoprime k hk ^ m = 1 := by
    intro m
    constructor
    · intro hym
      have hx1 : x ^ (k ^ m) = x ^ (1 : ℤ) := by
        rw [zpow_one, ← hy_pow m, hym, MulAut.one_apply]
      rw [zpow_eq_zpow_iff_modEq, hord_x] at hx1
      have hdvd : ((2 * p ^ e : ℕ) : ℤ) ∣ k ^ m - 1 := Int.modEq_iff_dvd.mp hx1.symm
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfIsCoprime, Units.val_one, ← Int.cast_pow,
        ← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    · intro hum
      have hdvd : ((2 * p ^ e : ℕ) : ℤ) ∣ k ^ m - 1 := by
        have hval :
            ((ZMod.unitOfIsCoprime k hk ^ m : (ZMod (2 * p ^ e))ˣ) : ZMod (2 * p ^ e)) = 1 :=
          by rw [hum, Units.val_one]
        rwa [Units.val_pow_eq_pow_val, ZMod.coe_unitOfIsCoprime, ← Int.cast_pow, ← sub_eq_zero,
          ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hval
      have hmod : k ^ m ≡ 1 [ZMOD (orderOf x : ℤ)] := by
        rw [hord_x]
        exact (Int.modEq_iff_dvd.mpr hdvd).symm
      have hxm : (y ^ m) x = x := by
        rw [hy_pow m]
        simpa using zpow_eq_zpow_iff_modEq.mpr hmod
      ext z
      have hmem : z ∈ Subgroup.zpowers x := hx ▸ Subgroup.mem_top z
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨r, rfl⟩
      rw [map_zpow, hxm, MulAut.one_apply]
  apply Nat.dvd_antisymm
  · rw [← hord_y, orderOf_dvd_iff_pow_eq_one, ← hpow_iff]
    exact pow_orderOf_eq_one y
  · rw [← hord_y, orderOf_dvd_iff_pow_eq_one, hpow_iff]
    exact pow_orderOf_eq_one _

private lemma aut_inl_right_exp_eq_zero
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k)
    (α : MulAut (Holomorph C))
    {a : ℤ} {b : ℕ} (hb_lt : b < (2 * p ^ e).totient)
    (hαx : α (SemidirectProduct.inl x) =
      (SemidirectProduct.inl x) ^ a * (SemidirectProduct.inr y) ^ b) :
    b = 0 := by
  have : Finite C := Nat.finite_of_card_ne_zero (hcard ▸ (two_mul_prime_pow_pos hp).ne')
  have : IsCyclic C := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hx⟩
  obtain ⟨hord_x, hord_y, hnf⟩ := generator_normal_form hp hodd he hcard hx hy
  have hord_u : orderOf (ZMod.unitOfIsCoprime k hk) = (2 * p ^ e).totient :=
    orderOf_unitOfIsCoprime_eq_totient hp hcard hx hy hk hyx
  rcases hnf (α (SemidirectProduct.inr y)) with ⟨c, d, _, hαy⟩
  by_contra hb_ne
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb_ne
  let kNat : ℕ := k.toNat
  have hkNat_cast : (kNat : ℤ) = k := by
    have hgt : 1 < k := hk_gt
    have hlt : k < ((2 * p ^ e : ℕ) : ℤ) := hk_lt
    exact Int.toNat_of_nonneg (by omega)
  have hrelG : (SemidirectProduct.inr y : Holomorph C) * SemidirectProduct.inl x *
      (SemidirectProduct.inr y)⁻¹ = (SemidirectProduct.inl x) ^ kNat := by
    have h1 := inr_pow_conj_inl_zpow hyx 1 1
    simpa [← hkNat_cast] using h1
  have hα_rel : α (SemidirectProduct.inr y) * α (SemidirectProduct.inl x) *
      (α (SemidirectProduct.inr y))⁻¹ = (α (SemidirectProduct.inl x)) ^ kNat := by
    rw [← map_inv, ← map_mul, ← map_mul, hrelG, map_pow]
  have hcomm_aut : ∀ u v : MulAut C, u * v = v * u := fun u v ↦
    (IsCyclic.mulAutMulEquiv C).injective (by rw [map_mul, map_mul, mul_comm])
  have hright' : y ^ b = y ^ (b * kNat) := by
    have hr := congrArg (SemidirectProduct.rightHom : Holomorph C →* MulAut C) hα_rel
    rw [hαx, hαy] at hr
    simp only [map_mul, map_inv, map_pow, map_zpow, SemidirectProduct.rightHom_inl,
      SemidirectProduct.rightHom_inr, one_zpow, one_mul] at hr
    rw [hcomm_aut (y ^ d) (y ^ b), mul_inv_cancel_right, ← pow_mul] at hr
    exact hr
  have hφ_dvd_bkm1 : (2 * p ^ e).totient ∣ b * (kNat - 1) := by
    have hz : y ^ (((b * kNat : ℕ) : ℤ)) = y ^ (b : ℤ) := by
      rw [zpow_natCast, zpow_natCast]
      exact hright'.symm
    rw [zpow_eq_zpow_iff_modEq, hord_y] at hz
    have hsub : ((b * kNat : ℕ) : ℤ) - (b : ℤ) ≡ (b : ℤ) - (b : ℤ)
        [ZMOD (((2 * p ^ e).totient : ℕ) : ℤ)] := hz.sub_right (b : ℤ)
    have hb_mod : (b : ℤ) * (k - 1) ≡ 0 [ZMOD (((2 * p ^ e).totient : ℕ) : ℤ)] := by
      simpa [Nat.cast_mul, hkNat_cast, mul_sub, mul_one] using hsub
    have hdvdZ : (((2 * p ^ e).totient : ℕ) : ℤ) ∣ (b : ℤ) * (k - 1) :=
      Int.modEq_zero_iff_dvd.mp hb_mod
    have hkm1_cast : ((kNat - 1 : ℕ) : ℤ) = k - 1 := by omega
    rw [← hkm1_cast, ← Int.natCast_mul] at hdvdZ
    exact Int.natCast_dvd_natCast.mp hdvdZ
  let S : ℤ := ∑ i ∈ Finset.range (kNat - 1), k ^ (b * i)
  have hpow_km1 : (α (SemidirectProduct.inl x)) ^ (kNat - 1) =
      (SemidirectProduct.inl x) ^ (a * S) := by
    have hy1 : y ^ (b * (kNat - 1)) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hord_y]
      exact hφ_dvd_bkm1
    have hy_bkm1 : (SemidirectProduct.inr y : Holomorph C) ^ (b * (kNat - 1)) = 1 := by
      rw [← map_pow, hy1, map_one]
    rw [hαx, inl_zpow_mul_inr_pow_pow hyx a b (kNat - 1), hy_bkm1, mul_one]
  have haS_gcd : (2 * p ^ e).gcd (Int.natAbs (a * S)) = 2 := by
    have hord_αx : orderOf (α (SemidirectProduct.inl x)) = 2 * p ^ e := by
      have hinj1 : orderOf (α (SemidirectProduct.inl x)) =
          orderOf (SemidirectProduct.inl x : Holomorph C) :=
        orderOf_injective α.toMonoidHom α.injective (SemidirectProduct.inl x)
      have hinj2 : orderOf (SemidirectProduct.inl x : Holomorph C) = orderOf x :=
        orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective x
      rw [hinj1, hinj2, hord_x]
    have hkm1_pos : 0 < kNat - 1 := by omega
    have hgcd_km1 : (2 * p ^ e).gcd (kNat - 1) = 2 := by
      have hgcdZ := ZMod.gcd_sub_one_eq_two_of_orderOf_eq_totient hp hodd he hk hord_u
      have hkm1_cast : ((kNat - 1 : ℕ) : ℤ) = k - 1 := by omega
      rwa [← hkm1_cast, Int.gcd_natCast_natCast] at hgcdZ
    have hord_rhs : orderOf (x ^ (a * S)) = p ^ e := by
      have h1 : orderOf ((α (SemidirectProduct.inl x)) ^ (kNat - 1)) = p ^ e := by
        rw [orderOf_pow' _ hkm1_pos.ne', hord_αx, hgcd_km1,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [hpow_km1, ← map_zpow,
        orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective _] at h1
      exact h1
    by_cases haS0 : a * S = 0
    · rw [haS0, zpow_zero, orderOf_one] at hord_rhs
      have := six_le_two_mul_prime_pow hp hodd he
      omega
    · rw [orderOf_zpow' x haS0, hord_x] at hord_rhs
      set g := (2 * p ^ e).gcd (Int.natAbs (a * S))
      have hg_dvd : g ∣ 2 * p ^ e := Nat.gcd_dvd_left _ _
      have hdiv : (2 * p ^ e) / g * g = 2 * p ^ e := Nat.div_mul_cancel hg_dvd
      have hmul_eq : p ^ e * g = 2 * p ^ e := by
        calc
          p ^ e * g = ((2 * p ^ e) / g) * g := by rw [hord_rhs]
          _ = 2 * p ^ e := hdiv
      have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
      nlinarith
  have hpe_dvd_kbm1 : ((p : ℤ) ^ e) ∣ k ^ b - 1 := by
    have hS_geom : S * (k ^ b - 1) = k ^ (b * (kNat - 1)) - 1 := by
      have hg1 := geom_sum_mul (k ^ b) (kNat - 1)
      have hsum_eq : (∑ i ∈ Finset.range (kNat - 1), (k ^ b) ^ i) = S :=
        Finset.sum_congr rfl fun i _ ↦ (pow_mul k b i).symm
      rwa [hsum_eq, ← pow_mul] at hg1
    have hn_dvd_kbkm1 : ((2 * p ^ e : ℕ) : ℤ) ∣ k ^ (b * (kNat - 1)) - 1 := by
      have hu1 : ZMod.unitOfIsCoprime k hk ^ (b * (kNat - 1)) = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hord_u]
        exact hφ_dvd_bkm1
      have hval : ((ZMod.unitOfIsCoprime k hk ^ (b * (kNat - 1)) : (ZMod (2 * p ^ e))ˣ) :
          ZMod (2 * p ^ e)) = 1 := by rw [hu1, Units.val_one]
      rwa [Units.val_pow_eq_pow_val, ZMod.coe_unitOfIsCoprime, ← Int.cast_pow, ← sub_eq_zero,
        ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at hval
    have hpe_dvd_prod : ((p : ℤ) ^ e) ∣ (a * S) * (k ^ b - 1) := by
      rw [mul_assoc, hS_geom]
      exact dvd_trans ⟨2, by push_cast; ring⟩ (dvd_mul_of_dvd_right hn_dvd_kbkm1 a)
    have hcop_aS_pe : IsCoprime (a * S) ((p : ℤ) ^ e) := by
      apply IsCoprime.pow_right
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      rw [Int.gcd_comm]
      refine hp.coprime_iff_not_dvd.mpr fun hp_aS ↦ ?_
      have hp_2pe : p ∣ 2 * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p he.ne') 2
      have hp_gcd : p ∣ (2 * p ^ e).gcd (Int.natAbs (a * S)) := Nat.dvd_gcd hp_2pe hp_aS
      rw [haS_gcd] at hp_gcd
      have hp_le_2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp_gcd
      rcases hodd with ⟨m, rfl⟩
      have := hp.two_le
      omega
    exact hcop_aS_pe.symm.dvd_of_dvd_mul_left hpe_dvd_prod
  have hn_dvd_kbm1 : ((2 * p ^ e : ℕ) : ℤ) ∣ k ^ b - 1 := by
    have hk_odd : Odd k := by
      by_contra hk_not_odd
      have h2k : (2 : ℤ) ∣ k := even_iff_two_dvd.mp (Int.not_odd_iff_even.mp hk_not_odd)
      have h2n : (2 : ℤ) ∣ ((2 * p ^ e : ℕ) : ℤ) := ⟨(p : ℤ) ^ e, by push_cast; ring⟩
      have h2u : IsUnit (2 : ℤ) := hk.isUnit_of_dvd' h2k h2n
      rcases Int.isUnit_eq_one_or h2u with h | h <;> omega
    have h2_dvd_kbm1 : (2 : ℤ) ∣ k ^ b - 1 := by
      rcases hk_odd.pow (n := b) with ⟨q, hq⟩
      exact ⟨q, by linarith⟩
    have hcop_2_pe : IsCoprime (2 : ℤ) ((p : ℤ) ^ e) := by
      exact_mod_cast (Nat.coprime_two_left.mpr hodd).pow_right e
    simpa [Nat.cast_mul, Nat.cast_pow] using hcop_2_pe.mul_dvd h2_dvd_kbm1 hpe_dvd_kbm1
  have hu_b : ZMod.unitOfIsCoprime k hk ^ b = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfIsCoprime, Units.val_one, ← Int.cast_pow,
      ← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hn_dvd_kbm1
  have hord_dvd_b : (2 * p ^ e).totient ∣ b := by
    rw [← hord_u]
    exact orderOf_dvd_of_pow_eq_one hu_b
  have hφ_le_b : (2 * p ^ e).totient ≤ b := Nat.le_of_dvd hb_pos hord_dvd_b
  omega

private lemma exists_zpow_apply_eq_zpow_of_isCoprime
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k)
    {a : ℤ} (ha_coprime : IsCoprime a ((2 * p ^ e : ℕ) : ℤ)) :
    ∃ j : ℤ, (y ^ j) x = x ^ a := by
  have : NeZero (2 * p ^ e) := ⟨(two_mul_prime_pow_pos hp).ne'⟩
  obtain ⟨hord_x, _, _⟩ := generator_normal_form hp hodd he hcard hx hy
  have hord_u : orderOf (ZMod.unitOfIsCoprime k hk) = (2 * p ^ e).totient :=
    orderOf_unitOfIsCoprime_eq_totient hp hcard hx hy hk hyx
  have hgen_u : Subgroup.zpowers (ZMod.unitOfIsCoprime k hk) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hord_u, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hmem_ua :
      ZMod.unitOfIsCoprime a ha_coprime ∈ Subgroup.zpowers (ZMod.unitOfIsCoprime k hk) := by
    rw [hgen_u]; exact Subgroup.mem_top _
  rcases Subgroup.mem_zpowers_iff.mp hmem_ua with ⟨j, hj⟩
  let m : ℕ := (j % ((2 * p ^ e).totient : ℤ)).toNat
  have hm_eq : ZMod.unitOfIsCoprime k hk ^ m = ZMod.unitOfIsCoprime a ha_coprime := by
    have hφ_pos := totient_two_mul_prime_pow_pos hp hodd he
    have hφZ : (0 : ℤ) < ((2 * p ^ e).totient : ℤ) := Nat.cast_pos.mpr hφ_pos
    have hcast : (m : ℤ) = j % ((2 * p ^ e).totient : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg j hφZ.ne')
    calc
      ZMod.unitOfIsCoprime k hk ^ m =
          ZMod.unitOfIsCoprime k hk ^ (m : ℤ) := (zpow_natCast _ m).symm
      _ = ZMod.unitOfIsCoprime k hk ^ (j % ((2 * p ^ e).totient : ℤ)) := by rw [hcast]
      _ = ZMod.unitOfIsCoprime k hk ^ (j % (orderOf (ZMod.unitOfIsCoprime k hk) : ℤ)) := by
            rw [hord_u]
      _ = ZMod.unitOfIsCoprime k hk ^ j := zpow_mod_orderOf _ j
      _ = ZMod.unitOfIsCoprime a ha_coprime := hj
  have hkm_mod : k ^ m ≡ a [ZMOD ((2 * p ^ e : ℕ) : ℤ)] := by
    have hval : ((ZMod.unitOfIsCoprime k hk ^ m : (ZMod (2 * p ^ e))ˣ) : ZMod (2 * p ^ e)) =
        (ZMod.unitOfIsCoprime a ha_coprime : ZMod (2 * p ^ e)) := congrArg Units.val hm_eq
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfIsCoprime, ZMod.coe_unitOfIsCoprime,
      ← Int.cast_pow, ZMod.intCast_eq_intCast_iff] at hval
    exact hval
  have hy_nat : ∀ r : ℕ, (y ^ r) x = x ^ (k ^ r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_zpow, hyx, ← zpow_mul, mul_comm k (k ^ r),
        pow_succ]
  refine ⟨(m : ℤ), ?_⟩
  rw [zpow_natCast, hy_nat m, zpow_eq_zpow_iff_modEq, hord_x]
  exact hkm_mod

/-- Let `p` be an odd prime, `e > 0`, and `C` a group of cardinality `2 * p ^ e` with generators
`x ∈ C` and `y ∈ Aut(C)` satisfying `y x = x ^ k`, where `k` is an integer coprime to `2 * p ^ e`
with `1 < k < 2 * p ^ e`. For every `α ∈ Aut(Hol(C))`, there exists an integer `a` coprime to
`2 * p ^ e` such that `α (inl x) = (inl x) ^ a`, and hence there exists an integer `j` such that
`α (inl x) = inl ((y ^ j) x)`. -/
theorem aut_inl_gen_eq_zpow
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k)
    (α : MulAut (Holomorph C)) :
    (∃ a : ℤ, IsCoprime a ((2 * p ^ e : ℕ) : ℤ) ∧
        α (SemidirectProduct.inl x) = (SemidirectProduct.inl x) ^ a) ∧
      (∃ j : ℤ, α (SemidirectProduct.inl x) = SemidirectProduct.inl ((y ^ j) x)) := by
  obtain ⟨hord_x, _, hnf⟩ := generator_normal_form hp hodd he hcard hx hy
  rcases hnf (α (SemidirectProduct.inl x)) with ⟨a, b, hb_lt, hαx⟩
  have hb_zero : b = 0 :=
    aut_inl_right_exp_eq_zero hp hodd he hcard hx hy hk hk_gt hk_lt hyx α hb_lt hαx
  rw [hb_zero, pow_zero, mul_one] at hαx
  have ha_coprime : IsCoprime a ((2 * p ^ e : ℕ) : ℤ) := by
    have hord_αx : orderOf (α (SemidirectProduct.inl x)) = 2 * p ^ e := by
      have hinj1 : orderOf (α (SemidirectProduct.inl x)) =
          orderOf (SemidirectProduct.inl x : Holomorph C) :=
        orderOf_injective α.toMonoidHom α.injective (SemidirectProduct.inl x)
      have hinj2 : orderOf (SemidirectProduct.inl x : Holomorph C) = orderOf x :=
        orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective x
      rw [hinj1, hinj2, hord_x]
    rw [hαx, ← map_zpow,
      orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective _] at hord_αx
    have ha_ne0 : a ≠ 0 := by
      rintro rfl
      simp only [zpow_zero, orderOf_one] at hord_αx
      have := six_le_two_mul_prime_pow hp hodd he
      omega
    rw [orderOf_zpow' x ha_ne0, hord_x] at hord_αx
    have hg1 : (2 * p ^ e).gcd a.natAbs = 1 := by
      set g := (2 * p ^ e).gcd a.natAbs
      have hdvd : g ∣ 2 * p ^ e := Nat.gcd_dvd_left _ _
      have hdiv : (2 * p ^ e) / g * g = 2 * p ^ e := Nat.div_mul_cancel hdvd
      have hmul : (2 * p ^ e) * g = 2 * p ^ e := by
        calc
          (2 * p ^ e) * g = ((2 * p ^ e) / g) * g := by rw [hord_αx]
          _ = 2 * p ^ e := hdiv
      have hpos : 0 < 2 * p ^ e := two_mul_prime_pow_pos hp
      nlinarith
    apply Int.isCoprime_iff_gcd_eq_one.mpr
    rw [Int.gcd_comm]
    exact hg1
  refine ⟨⟨a, ha_coprime, hαx⟩, ?_⟩
  rcases exists_zpow_apply_eq_zpow_of_isCoprime hp hodd he hcard hx hy hk hyx ha_coprime with
    ⟨j, hj⟩
  exact ⟨j, by rw [hαx, ← map_zpow, hj]⟩

/-- Let `p` be an odd prime, `e > 0`, and `C` a group of cardinality `2 * p ^ e` with generators
`x ∈ C` and `y ∈ Aut(C)` satisfying `y x = x ^ k`, where `k` is an integer coprime to `2 * p ^ e`
with `1 < k < 2 * p ^ e`. For every `α ∈ Aut(Hol(C))`, there exists an integer `c` such that
`α (inr y) = (inl x) ^ c * inr y`. -/
theorem aut_inr_gen_eq_inl_zpow_mul
    (hp : p.Prime) (hodd : Odd p) (he : 0 < e)
    (hcard : Nat.card C = 2 * p ^ e)
    {x : C} (hx : Subgroup.zpowers x = ⊤)
    {y : MulAut C} (hy : Subgroup.zpowers y = ⊤)
    {k : ℤ} (hk : IsCoprime k ((2 * p ^ e : ℕ) : ℤ))
    (hk_gt : 1 < k) (hk_lt : k < ((2 * p ^ e : ℕ) : ℤ))
    (hyx : y x = x ^ k)
    (α : MulAut (Holomorph C)) :
    ∃ c : ℤ, α (SemidirectProduct.inr y) =
      (SemidirectProduct.inl x) ^ c * SemidirectProduct.inr y := by
  have : IsCyclic C := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hx⟩
  let : CommGroup C := IsCyclic.commGroup
  obtain ⟨hord_x, _, hnf⟩ := generator_normal_form hp hodd he hcard hx hy
  have hord_u : orderOf (ZMod.unitOfIsCoprime k hk) = (2 * p ^ e).totient :=
    orderOf_unitOfIsCoprime_eq_totient hp hcard hx hy hk hyx
  rcases (aut_inl_gen_eq_zpow hp hodd he hcard hx hy hk hk_gt hk_lt hyx α).1 with ⟨a, ha_cop, hαx⟩
  rcases hnf (α (SemidirectProduct.inr y)) with ⟨c, d, hd_lt, hαy⟩
  have hrelG : (SemidirectProduct.inr y : Holomorph C) * SemidirectProduct.inl x *
      (SemidirectProduct.inr y)⁻¹ = (SemidirectProduct.inl x) ^ k := by
    simpa using inr_pow_conj_inl_zpow hyx 1 1
  have hα_rel : α (SemidirectProduct.inr y) * α (SemidirectProduct.inl x) *
      (α (SemidirectProduct.inr y))⁻¹ = (α (SemidirectProduct.inl x)) ^ k := by
    rw [← map_inv, ← map_mul, ← map_mul, hrelG, map_zpow]
  rw [hαx, hαy, ← zpow_mul] at hα_rel
  have hlhs : ((SemidirectProduct.inl x : Holomorph C) ^ c * (SemidirectProduct.inr y) ^ d) *
        (SemidirectProduct.inl x) ^ a *
        ((SemidirectProduct.inl x) ^ c * (SemidirectProduct.inr y) ^ d)⁻¹ =
      (SemidirectProduct.inl x) ^ (a * k ^ d) := by
    calc
      ((SemidirectProduct.inl x : Holomorph C) ^ c * (SemidirectProduct.inr y) ^ d) *
            (SemidirectProduct.inl x) ^ a *
            ((SemidirectProduct.inl x) ^ c * (SemidirectProduct.inr y) ^ d)⁻¹
          = (SemidirectProduct.inl x) ^ c *
              ((SemidirectProduct.inr y) ^ d * (SemidirectProduct.inl x) ^ a *
                ((SemidirectProduct.inr y) ^ d)⁻¹) *
              ((SemidirectProduct.inl x) ^ c)⁻¹ := by group
      _ = (SemidirectProduct.inl x) ^ c * (SemidirectProduct.inl x) ^ (a * k ^ d) *
            ((SemidirectProduct.inl x) ^ c)⁻¹ := by rw [inr_pow_conj_inl_zpow hyx a d]
      _ = (SemidirectProduct.inl x) ^ (a * k ^ d) := by
            rw [← map_zpow, ← map_zpow, ← map_inv, ← map_mul, ← map_mul]
            congr 1
            rw [mul_comm (x ^ c), mul_inv_cancel_right]
  rw [hlhs, ← map_zpow, ← map_zpow] at hα_rel
  have hx_eq : x ^ (a * k ^ d) = x ^ (a * k) := SemidirectProduct.inl_injective hα_rel
  rw [zpow_eq_zpow_iff_modEq, hord_x] at hx_eq
  have hu_eq : ZMod.unitOfIsCoprime k hk ^ d = ZMod.unitOfIsCoprime k hk := by
    have hmod_zmod : ((a * k ^ d : ℤ) : ZMod (2 * p ^ e)) = ((a * k : ℤ) : ZMod (2 * p ^ e)) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hx_eq
    have hu_mul : ZMod.unitOfIsCoprime a ha_cop * ZMod.unitOfIsCoprime k hk ^ d =
        ZMod.unitOfIsCoprime a ha_cop * ZMod.unitOfIsCoprime k hk := by
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val] using hmod_zmod
    exact mul_left_cancel hu_mul
  have hd_eq_one : d = 1 := by
    have hd_ne0 : d ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hu_eq
      have h1 : (1 : ZMod (2 * p ^ e)) = (k : ZMod (2 * p ^ e)) :=
        congrArg Units.val hu_eq
      have hmod1 : (1 : ℤ) ≡ k [ZMOD ((2 * p ^ e : ℕ) : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff 1 k (2 * p ^ e)).mp (by simpa using h1)
      have hdvd1 : ((2 * p ^ e : ℕ) : ℤ) ∣ k - 1 := Int.modEq_iff_dvd.mp hmod1
      have hle : ((2 * p ^ e : ℕ) : ℤ) ≤ k - 1 :=
        Int.le_of_dvd (by omega) hdvd1
      omega
    have hu_sub : ZMod.unitOfIsCoprime k hk ^ (d - 1) = 1 := by
      have hd_succ : d = (d - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hd_ne0)).symm
      have hmul1 : ZMod.unitOfIsCoprime k hk ^ (d - 1) * ZMod.unitOfIsCoprime k hk =
          1 * ZMod.unitOfIsCoprime k hk := by
        rw [one_mul, ← pow_succ, ← hd_succ, hu_eq]
      exact mul_right_cancel hmul1
    have hφ_dvd : (2 * p ^ e).totient ∣ d - 1 := by
      rw [← hord_u]
      exact orderOf_dvd_of_pow_eq_one hu_sub
    by_contra hd_ne1
    have hd_sub_pos : 0 < d - 1 := by omega
    have hle : (2 * p ^ e).totient ≤ d - 1 := Nat.le_of_dvd hd_sub_pos hφ_dvd
    omega
  exact ⟨c, by rw [hαy, hd_eq_one, pow_one]⟩

end GeneratorRigidity

end Holomorph

end Papers.arxiv_2407_18435
