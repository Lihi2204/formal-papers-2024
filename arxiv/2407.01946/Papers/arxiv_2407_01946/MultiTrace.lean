module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Han, Keli Pu, "The characterization of
   hyper-bent function with multiple trace terms in the extension field", arXiv:2407.01946 (v1),
   https://arxiv.org/abs/2407.01946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01946.Mobius

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiple-Trace Hyper-Bent Functions over $\mathbb{F}_{2^{2m}}$

This module formalizes the exponential-sum reduction, partial exponential sums $T_1$ and $S_i$,
coset decomposition of $U_{2^m + 1}$ modulo its index-$3$ subgroup
$V = \{u^3 : u \in U_{2^m + 1}\}$, and Hamming-weight characterization for multiple-trace
Boolean functions $f_{a_r}$ and $f^{(r)}_{a_r, b}$ over $\mathbb{F}_{2^{2m}}$.

## Main declarations

* `Papers.arxiv_2407_01946.existsUnique_pow_eq_unitSubgroup`: existence and uniqueness of $p$-th
  roots $w_0 \in U_{2^m + 1}$ with $w_0^p = u_0$ when $\gcd(p, 2^m + 1) = 1$.
* `Papers.arxiv_2407_01946.sum_signChar_multiTraceFun_pow`,
  `Papers.arxiv_2407_01946.theorem_3_2`, `Papers.arxiv_2407_01946.theorem_3_2_of_orderOf`:
  general power-evaluation character sum identity for
  $\sum_{u \in U_{2^m + 1}} (-1)^{f_{a_r}(u^p)}$ in terms of Dickson polynomials $D_p$ and $D_r$.
* `Papers.arxiv_2407_01946.partialExpSumTp`, `Papers.arxiv_2407_01946.partialExpSumT1`,
  `Papers.arxiv_2407_01946.corollary_3_1`, `Papers.arxiv_2407_01946.corollary_3_1_sharp`:
  partial exponential sums $T_1$ and power variants, and hyper-bentness criteria in terms of $T_1$.
* `Papers.arxiv_2407_01946.cubeSubgroupUnit`,
  `Papers.arxiv_2407_01946.partialCosetSum`, `Papers.arxiv_2407_01946.partialCosetSumInt`,
  `Papers.arxiv_2407_01946.cosetCubeEquivUnitSubgroup`,
  `Papers.arxiv_2407_01946.remark_3_1`, `Papers.arxiv_2407_01946.remark_3_1_partialExpSumT1`,
  `Papers.arxiv_2407_01946.cubicRootFromUnitGen`,
  `Papers.arxiv_2407_01946.proposition_3_1`: index-$3$ subgroup $V \le U_{2^m + 1}$, partial
  coset sums $S_i$, and the exponential sum formula for $f^{(r)}_{a_r, b}$.
* `Papers.arxiv_2407_01946.hyperBentSum_multiTraceFun_eq_sum_auxTraceOneFun`,
  `Papers.arxiv_2407_01946.theorem_3_3`, `Papers.arxiv_2407_01946.theorem_3_3_sharp`:
  Hamming-weight criteria on $\mathbb{F}_{2^m}$ for $f_{a_r}$ to be hyper-bent.

## Source correspondence

Corresponds to `cas-sc-template.tex` Section 3:
* Theorem 3.2 (Eq. (7), lines 363--380).
* Definition of $T_1$ and Corollary 3.1 (lines 381--389).
* Subgroup $V$, partial sums $S_i$, Definition 3.1, Remark 3.1, and Proposition 3.1
  (lines 390--402).
* Theorem 3.3 (lines 403--418).

## Formalization Notes

* In Theorem 3.2 (line 365), Corollary 3.1 (line 384), Remark 3.1 (line 396), and Theorem 3.3
  (line 403), the $u = 1$ contribution $\chi(f_{a_r}(1)) = (-1)^{f_{a_r}(1)}$ is replaced by
  $1$; this holds when $f_{a_r}(1) = 0$ (e.g. $a_r \in \mathbb{F}_{2^m}$), but fails in general
  when $f_{a_r}(1) = 1$. Both the constrained statements (`hf1 : multiTraceFun m R a 1 = 0`) and
  the sharp statements (`sum_signChar_multiTraceFun_pow`, `corollary_3_1_sharp`,
  `remark_3_1_partialExpSumT1`, `theorem_3_3_sharp`) are proved here. Theorem 3.3 also requires
  $u_0^r + u_0^{-r} \ne 0$ for $r \in R$ and $m \ge 3$.
* In Definition 3.1 (line 394) and Proposition 3.1 (line 399), the paper swaps the generator
  $\xi \in U_{2^m + 1}$ with its cubic projection $\zeta \in \mathbb{F}_4^\times$ and writes
  $\overline{S}_i$ ($\overline{f}_{a_r}$) in place of $S_i$ ($f_{a_r}$).
-/

public section

namespace Papers.arxiv_2407_01946

/-! ### 1. Power Bijections on $U_{2^m + 1}$ and Theorem 3.2 -/

section PowerSum

variable {F : Type*} [Field F]

/-- Power map $g \mapsto g^e$ is a bijection on any finite commutative group $G$ when
$\gcd(e, |G|) = 1$. -/
private lemma pow_bijective_of_coprime {G : Type*} [CommGroup G] [Finite G] {e : ℕ}
    (he : Nat.Coprime e (Nat.card G)) :
    Function.Bijective (fun g : G ↦ g ^ e) := by
  refine Finite.injective_iff_bijective.mp fun g₁ g₂ h ↦ ?_
  have hquot : (g₁ * g₂⁻¹) ^ e = 1 := by
    rw [mul_pow, inv_pow, h, mul_inv_cancel]
  have hord1 : orderOf (g₁ * g₂⁻¹) ∣ e := orderOf_dvd_of_pow_eq_one hquot
  have hord2 : orderOf (g₁ * g₂⁻¹) ∣ Nat.card G := orderOf_dvd_natCard (g₁ * g₂⁻¹)
  have h1 : orderOf (g₁ * g₂⁻¹) ∣ 1 :=
    (Nat.dvd_gcd hord1 hord2).trans (by rw [Nat.coprime_iff_gcd_eq_one.mp he])
  exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1))

/-- When $\gcd(p, 2^m + 1) = 1$, every $u_0 \in U_{2^m + 1}$ has a unique $p$-th root
$w_0 \in U_{2^m + 1}$ satisfying $w_0^p = u_0$. -/
theorem existsUnique_pow_eq_unitSubgroup [Finite F] {m p : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (hp : Nat.Coprime p (2 ^ m + 1))
    (u₀ : unitSubgroup F m) :
    ∃! w₀ : unitSubgroup F m, w₀ ^ p = u₀ := by
  have hp' : Nat.Coprime p (Nat.card (unitSubgroup F m)) := by
    rwa [card_unitSubgroup hcard]
  exact (pow_bijective_of_coprime hp').existsUnique u₀

/-- The map $v \mapsto (v^{-1})^2$ is a bijection on $U_{2^m + 1}$ when $|F| = 2^{2m}$. -/
private lemma inv_sq_bijective_unitSubgroup [Finite F] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    Function.Bijective (fun v : unitSubgroup F m ↦ v⁻¹ ^ 2) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [mul_zero, pow_zero] at hcard
    have := Finite.one_lt_card (α := F)
    omega
  have h2 : Nat.Coprime 2 (Nat.card (unitSubgroup F m)) := by
    rw [card_unitSubgroup hcard]
    have heven : Even (2 ^ m) := Even.pow_of_ne_zero even_two hm0
    rcases heven with ⟨t, ht⟩
    rw [Nat.coprime_two_left]
    exact ⟨t, by omega⟩
  exact (pow_bijective_of_coprime h2).comp (Equiv.inv (unitSubgroup F m)).bijective

/-- For $v \in U_{2^m + 1}$, $(v^{-1})^2 = v^{2^m - 1}$ in $F$. -/
private lemma coe_inv_sq_eq_pow_two_pow_sub_one {m : ℕ} (v : unitSubgroup F m) :
    (((v⁻¹ ^ 2 : unitSubgroup F m) : Fˣ) : F) = ((v : Fˣ) : F) ^ (2 ^ m - 1) := by
  have hv1 : ((v : Fˣ) : F) ^ (2 ^ m + 1) = 1 := by
    have h := congrArg Units.val (mem_unitSubgroup_iff.mp v.2)
    simpa [Units.val_pow_eq_pow_val] using h
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  simp only [Subgroup.coe_pow, Subgroup.coe_inv, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val]
  apply mul_left_cancel₀ (pow_ne_zero 2 v.1.ne_zero)
  have hl : ((v : Fˣ) : F) ^ 2 * (((v : Fˣ) : F)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ v.1.ne_zero, one_pow]
  have hr : ((v : Fˣ) : F) ^ 2 * ((v : Fˣ) : F) ^ (2 ^ m - 1) = 1 := by
    rw [← pow_add, show 2 + (2 ^ m - 1) = 2 ^ m + 1 by omega, hv1]
  exact hl.trans hr.symm

variable [CharP F 2] [Algebra (ZMod 2) F]

/-- For $u \in U_{2^m + 1}$ in characteristic $2$, $u + u^{-1} \in \mathbb{F}_{2^m}$. -/
lemma unit_add_inv_mem_subFieldM {m : ℕ} (u : unitSubgroup F m) :
    ((u : Fˣ) : F) + (((u : Fˣ) : F)⁻¹) ∈ subFieldM F m := by
  rw [mem_subFieldM_iff, add_pow_char_pow, inv_pow, coe_pow_two_pow_eq_inv u.2, inv_inv,
    add_comm]

/-- For $u \in U_{2^m + 1}$ in characteristic $2$, $D_p(u + u^{-1}) \in \mathbb{F}_{2^m}$. -/
lemma dicksonEval_unit_add_inv_mem_subFieldM {m : ℕ} (p : ℕ) (u : unitSubgroup F m) :
    dicksonEval p (((u : Fˣ) : F) + (((u : Fˣ) : F)⁻¹)) ∈ subFieldM F m :=
  dicksonEval_mem_subFieldM p ⟨((u : Fˣ) : F) + (((u : Fˣ) : F)⁻¹), unit_add_inv_mem_subFieldM u⟩

omit [CharP F 2] in
/-- Relative trace $\mathrm{Tr}^{2m}_m(c y^k) = c (y^k + y^{-k})$ for $c \in \mathbb{F}_{2^m}$
and $y \in U_{2^m + 1}$. -/
private lemma relTraceM_subFieldM_mul_unit_pow {m : ℕ} (c : subFieldM F m)
    (y : unitSubgroup F m) (k : ℕ) :
    relTraceM m ((c : F) * ((y : Fˣ) : F) ^ k) =
      (c : F) * (((y : Fˣ) : F) ^ k + (((y : Fˣ) : F)⁻¹) ^ k) := by
  rw [relTraceM_def, mul_pow, mem_subFieldM_iff.mp c.2, ← pow_mul, mul_comm k (2 ^ m), pow_mul,
    coe_pow_two_pow_eq_inv y.2, mul_add]

/-- Single-element Dickson reduction for $\sum_{r \in R} \mathrm{Tr}^{2m}_1(a_r u^{rp})$. -/
private lemma sum_absTrace_mul_pow_eq_dicksonTraceFun [Finite F] {m p : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (u₀ w₀ : unitSubgroup F m) (hw₀ : w₀ ^ p = u₀)
    (R : Finset ℕ) (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
    (a : ℕ → F) (u : unitSubgroup F m) :
    (∑ r ∈ R, absTrace (a r * ((u : Fˣ) : F) ^ (r * p))) =
      dicksonTraceFun m R
          (fun r ↦ ⟨coeffPrime u₀ r (a r), coeffPrime_mem_subFieldM hcard u₀ r (a r)⟩)
          ⟨dicksonEval p (((u : Fˣ) : F) + (((u : Fˣ) : F)⁻¹)),
            dicksonEval_unit_add_inv_mem_subFieldM p u⟩ +
        dicksonTraceFun m R
          (fun r ↦ ⟨coeffDoublePrime u₀ r (a r), coeffDoublePrime_mem_subFieldM hcard u₀ r (a r)⟩)
          ⟨dicksonEval p (((w₀ : Fˣ) : F) * ((u : Fˣ) : F) +
              (((w₀ : Fˣ) : F) * ((u : Fˣ) : F))⁻¹),
            dicksonEval_unit_add_inv_mem_subFieldM p (w₀ * u)⟩ := by
  rw [dicksonTraceFun_def, dicksonTraceFun_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  let a' : subFieldM F m :=
    ⟨coeffPrime u₀ r (a r), coeffPrime_mem_subFieldM hcard u₀ r (a r)⟩
  let a'' : subFieldM F m :=
    ⟨coeffDoublePrime u₀ r (a r), coeffDoublePrime_mem_subFieldM hcard u₀ r (a r)⟩
  have hdecomp : a r = (a' : F) + (a'' : F) * ((u₀ : Fˣ) : F) ^ r :=
    (coeffPrime_add_coeffDoublePrime_mul u₀ r (a r) (hden r hr)).symm
  have hw₀_val : ((u₀ : Fˣ) : F) ^ r = ((w₀ : Fˣ) : F) ^ (r * p) := by
    have h := congrArg (fun z : unitSubgroup F m ↦ ((z : Fˣ) : F)) hw₀
    simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val] at h
    rw [← h, ← pow_mul, mul_comm p r]
  have hprod : a r * ((u : Fˣ) : F) ^ (r * p) =
      (a' : F) * ((u : Fˣ) : F) ^ (r * p) +
        (a'' : F) * (((w₀ * u : unitSubgroup F m) : Fˣ) : F) ^ (r * p) := by
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [hdecomp, hw₀_val, mul_pow]
    ring
  rw [hprod, absTrace_add, absTrace_eq_subTrace_relTraceM hcard,
    absTrace_eq_subTrace_relTraceM hcard, ← subTrace_add, ← subTrace_add]
  congr 1
  apply Subtype.ext
  have hd1 : ((u : Fˣ) : F) ^ (r * p) + (((u : Fˣ) : F)⁻¹) ^ (r * p) =
      dicksonEval r (dicksonEval p (((u : Fˣ) : F) + (((u : Fˣ) : F)⁻¹))) := by
    rw [← dicksonEval_mul, dicksonEval_add_inv (r * p) u.1.ne_zero]
  have hd2 : (((w₀ * u : unitSubgroup F m) : Fˣ) : F) ^ (r * p) +
      ((((w₀ * u : unitSubgroup F m) : Fˣ) : F)⁻¹) ^ (r * p) =
      dicksonEval r (dicksonEval p (((w₀ : Fˣ) : F) * ((u : Fˣ) : F) +
        (((w₀ : Fˣ) : F) * ((u : Fˣ) : F))⁻¹)) := by
    have hcoe : (((w₀ * u : unitSubgroup F m) : Fˣ) : F) =
        ((w₀ : Fˣ) : F) * ((u : Fˣ) : F) := by
      simp
    rw [← dicksonEval_mul, ← hcoe, dicksonEval_add_inv (r * p) (w₀ * u).1.ne_zero]
  change relTraceM m ((a' : F) * ((u : Fˣ) : F) ^ (r * p)) +
      relTraceM m ((a'' : F) * (((w₀ * u : unitSubgroup F m) : Fˣ) : F) ^ (r * p)) =
    (a' : F) * dicksonEval r (dicksonEval p (((u : Fˣ) : F) + (((u : Fˣ) : F)⁻¹))) +
      (a'' : F) * dicksonEval r (dicksonEval p (((w₀ : Fˣ) : F) * ((u : Fˣ) : F) +
        (((w₀ : Fˣ) : F) * ((u : Fˣ) : F))⁻¹))
  rw [relTraceM_subFieldM_mul_unit_pow, relTraceM_subFieldM_mul_unit_pow, hd1, hd2]

/-- Partial exponential sum over $U_{2^m + 1} \setminus \{1\}$ for power $p$ and $p$-th root
$w_0$ with $w_0^p = u_0$ appearing in Theorem 3.2 (Eq. (7)):
$\sum_{u \in U_{2^m + 1} \setminus \{1\}} \chi(g_{a'_r}(D_p(u + u^{-1})) +
g_{a''_r}(D_p(w_0 u + (w_0 u)^{-1})))$. -/
noncomputable def partialExpSumTp [Finite F] {m p : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    (u₀ w₀ : unitSubgroup F m) : ℤ :=
  let _ := Fintype.ofFinite (unitSubgroup F m)
  let _ := Classical.decEq (unitSubgroup F m)
  ∑ u ∈ Finset.univ.erase (1 : unitSubgroup F m),
    signChar
      (dicksonTraceFun m R
          (fun r ↦ ⟨coeffPrime u₀ r (a r), coeffPrime_mem_subFieldM hcard u₀ r (a r)⟩)
          ⟨dicksonEval p (((u : Fˣ) : F) + (((u : Fˣ) : F)⁻¹)),
            dicksonEval_unit_add_inv_mem_subFieldM p u⟩ +
        dicksonTraceFun m R
          (fun r ↦ ⟨coeffDoublePrime u₀ r (a r),
            coeffDoublePrime_mem_subFieldM hcard u₀ r (a r)⟩)
          ⟨dicksonEval p (((w₀ : Fˣ) : F) * ((u : Fˣ) : F) +
              (((w₀ : Fˣ) : F) * ((u : Fˣ) : F))⁻¹),
            dicksonEval_unit_add_inv_mem_subFieldM p (w₀ * u)⟩)

/-- Definitional unfolding of `partialExpSumTp`. -/
lemma partialExpSumTp_def [Finite F] {m p : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    (u₀ w₀ : unitSubgroup F m) [instF : Fintype (unitSubgroup F m)]
    [instD : DecidableEq (unitSubgroup F m)] :
    partialExpSumTp (p := p) hcard R a u₀ w₀ =
      ∑ u ∈ Finset.univ.erase (1 : unitSubgroup F m),
        signChar
          (dicksonTraceFun m R
              (fun r ↦ ⟨coeffPrime u₀ r (a r), coeffPrime_mem_subFieldM hcard u₀ r (a r)⟩)
              ⟨dicksonEval p (((u : Fˣ) : F) + (((u : Fˣ) : F)⁻¹)),
                dicksonEval_unit_add_inv_mem_subFieldM p u⟩ +
            dicksonTraceFun m R
              (fun r ↦ ⟨coeffDoublePrime u₀ r (a r),
                coeffDoublePrime_mem_subFieldM hcard u₀ r (a r)⟩)
              ⟨dicksonEval p (((w₀ : Fˣ) : F) * ((u : Fˣ) : F) +
                  (((w₀ : Fˣ) : F) * ((u : Fˣ) : F))⁻¹),
                dicksonEval_unit_add_inv_mem_subFieldM p (w₀ * u)⟩) := by
  unfold partialExpSumTp
  rw [Subsingleton.elim (Fintype.ofFinite (unitSubgroup F m)) instF,
    Subsingleton.elim (Classical.decEq (unitSubgroup F m)) instD]

/-- General character sum identity for $u \mapsto f_{a_r}(u^p)$ over $U_{2^m + 1}$ before
specializing $f_{a_r}(1) = 0$. -/
theorem sum_signChar_multiTraceFun_pow [Finite F] {m p : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (u₀ w₀ : unitSubgroup F m) (hw₀ : w₀ ^ p = u₀)
    (R : Finset ℕ) (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
    (a : ℕ → F) :
    let _ := Fintype.ofFinite (unitSubgroup F m)
    ∑ u : unitSubgroup F m, signChar (multiTraceFun m R a (((u : Fˣ) : F) ^ p)) =
      signChar (multiTraceFun m R a 1) + partialExpSumTp (p := p) hcard R a u₀ w₀ := by
  intro _
  let _ := Classical.decEq (unitSubgroup F m)
  have hreindex :
      ∑ v : unitSubgroup F m, signChar (multiTraceFun m R a (((v : Fˣ) : F) ^ p)) =
      ∑ u : unitSubgroup F m, signChar (∑ r ∈ R, absTrace (a r * ((u : Fˣ) : F) ^ (r * p))) := by
    refine Fintype.sum_bijective (fun v : unitSubgroup F m ↦ v⁻¹ ^ 2)
      (inv_sq_bijective_unitSubgroup hcard) _ _ fun v ↦ ?_
    congr 1
    rw [multiTraceFun_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [coe_inv_sq_eq_pow_two_pow_sub_one, ← pow_mul, ← pow_mul]
    congr 2
    ring
  rw [hreindex, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : unitSubgroup F m)),
    partialExpSumTp_def]
  congr 1
  · congr 1
    rw [multiTraceFun_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sum_absTrace_mul_pow_eq_dicksonTraceFun hcard u₀ w₀ hw₀ R hden a u]

/-- **Theorem 3.2** (Eq. (7)): for $w_0 \in U_{2^m + 1}$ with $w_0^p = u_0$ and
$f_{a_r}(1) = 0$,
$\sum_{u \in U_{2^m + 1}} \chi(f_{a_r}(u^p)) =
1 + \sum_{u \in U_{2^m + 1} \setminus \{1\}} \chi(g_{a'_r}(D_p(u + u^{-1})) +
g_{a''_r}(D_p(w_0 u + (w_0 u)^{-1})))$. -/
theorem theorem_3_2 [Finite F] {m p : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (u₀ w₀ : unitSubgroup F m) (hw₀ : w₀ ^ p = u₀)
    (R : Finset ℕ) (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
    (a : ℕ → F) (hf1 : multiTraceFun m R a 1 = 0) :
    let _ := Fintype.ofFinite (unitSubgroup F m)
    ∑ u : unitSubgroup F m, signChar (multiTraceFun m R a (((u : Fˣ) : F) ^ p)) =
      1 + partialExpSumTp (p := p) hcard R a u₀ w₀ := by
  intro _
  rw [sum_signChar_multiTraceFun_pow hcard u₀ w₀ hw₀ R hden a, hf1, signChar_zero]

/-- **Theorem 3.2** (primitive-root form, Eq. (7)): for $m \ge 1$, a primitive $(2^m + 1)$-st
root of unity $u_0 \in U_{2^m + 1}$, $\gcd(p, 2^m + 1) = 1$, $(2^m + 1) \nmid r$ for $r \in R$,
and $f_{a_r}(1) = 0$, there is a unique $w_0 \in U_{2^m + 1}$ with $w_0^p = u_0$ satisfying
Eq. (7). -/
theorem theorem_3_2_of_orderOf [Finite F] {m p : ℕ} (hm : 0 < m)
    (hcard : Nat.card F = 2 ^ (2 * m)) {u₀ : unitSubgroup F m} (hu₀ : orderOf u₀ = 2 ^ m + 1)
    (hp : Nat.Coprime p (2 ^ m + 1)) (R : Finset ℕ) (hr : ∀ r ∈ R, ¬ 2 ^ m + 1 ∣ r)
    (a : ℕ → F) (hf1 : multiTraceFun m R a 1 = 0) :
    let _ := Fintype.ofFinite (unitSubgroup F m)
    ∃! w₀ : unitSubgroup F m, w₀ ^ p = u₀ ∧
      ∑ u : unitSubgroup F m, signChar (multiTraceFun m R a (((u : Fˣ) : F) ^ p)) =
        1 + partialExpSumTp (p := p) hcard R a u₀ w₀ := by
  intro _
  have hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0 :=
    fun r hr' ↦ unit_pow_add_inv_pow_ne_zero_of_orderOf_eq hm hu₀ (hr r hr')
  obtain ⟨w₀, hw₀, hw₀_uniq⟩ := existsUnique_pow_eq_unitSubgroup hcard hp u₀
  exact ⟨w₀, ⟨hw₀, theorem_3_2 hcard u₀ w₀ hw₀ R hden a hf1⟩, fun w hw ↦ hw₀_uniq w hw.1⟩

end PowerSum

/-! ### 2. Partial Exponential Sum $T_1$ and Corollary 3.1 -/

section PartialSumT1

variable {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

/-- Partial exponential sum $T_1(g_{a'_r}(c_1) + g_{a''_r}(c_2))$ over
$U_{2^m + 1} \setminus \{1\}$ (Section 3). -/
noncomputable def partialExpSumT1 [Finite F] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    (u₀ : unitSubgroup F m) : ℤ :=
  let _ := Fintype.ofFinite (unitSubgroup F m)
  let _ := Classical.decEq (unitSubgroup F m)
  ∑ u ∈ Finset.univ.erase (1 : unitSubgroup F m),
    signChar
      (dicksonTraceFun m R
          (fun r ↦ ⟨coeffPrime u₀ r (a r), coeffPrime_mem_subFieldM hcard u₀ r (a r)⟩)
          ⟨((u : Fˣ) : F) + (((u : Fˣ) : F)⁻¹), unit_add_inv_mem_subFieldM u⟩ +
        dicksonTraceFun m R
          (fun r ↦ ⟨coeffDoublePrime u₀ r (a r), coeffDoublePrime_mem_subFieldM hcard u₀ r (a r)⟩)
          ⟨((u₀ : Fˣ) : F) * ((u : Fˣ) : F) + (((u₀ : Fˣ) : F) * ((u : Fˣ) : F))⁻¹,
            unit_add_inv_mem_subFieldM (u₀ * u)⟩)

/-- Definitional unfolding of `partialExpSumT1`. -/
lemma partialExpSumT1_def [Finite F] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    (u₀ : unitSubgroup F m) [instF : Fintype (unitSubgroup F m)]
    [instD : DecidableEq (unitSubgroup F m)] :
    partialExpSumT1 hcard R a u₀ =
      ∑ u ∈ Finset.univ.erase (1 : unitSubgroup F m),
        signChar
          (dicksonTraceFun m R
              (fun r ↦ ⟨coeffPrime u₀ r (a r), coeffPrime_mem_subFieldM hcard u₀ r (a r)⟩)
              ⟨((u : Fˣ) : F) + (((u : Fˣ) : F)⁻¹), unit_add_inv_mem_subFieldM u⟩ +
            dicksonTraceFun m R
              (fun r ↦ ⟨coeffDoublePrime u₀ r (a r),
                coeffDoublePrime_mem_subFieldM hcard u₀ r (a r)⟩)
              ⟨((u₀ : Fˣ) : F) * ((u : Fˣ) : F) + (((u₀ : Fˣ) : F) * ((u : Fˣ) : F))⁻¹,
                unit_add_inv_mem_subFieldM (u₀ * u)⟩) := by
  unfold partialExpSumT1
  rw [Subsingleton.elim (Fintype.ofFinite (unitSubgroup F m)) instF,
    Subsingleton.elim (Classical.decEq (unitSubgroup F m)) instD]

/-- General decomposition $\Lambda(f_{a_r}) = \chi(f_{a_r}(1)) + T_1$. -/
theorem hyperBentSum_multiTraceFun_eq_signChar_add_partialExpSumT1 [Fintype F] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    (u₀ : unitSubgroup F m)
    (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0) :
    hyperBentSum m (multiTraceFun m R a) =
      signChar (multiTraceFun m R a 1) + partialExpSumT1 hcard R a u₀ := by
  let _ := Fintype.ofFinite (unitSubgroup F m)
  let _ := Classical.decEq (unitSubgroup F m)
  have h1 := sum_signChar_multiTraceFun_pow hcard u₀ u₀ (pow_one u₀) R hden a
  dsimp only at h1
  rw [partialExpSumTp_def] at h1
  simp only [pow_one, dicksonEval_one] at h1
  rw [hyperBentSum_def, partialExpSumT1_def]
  exact h1

/-- When $f_{a_r}(1) = 0$, $\Lambda(f_{a_r}) = 1 + T_1$. -/
theorem hyperBentSum_multiTraceFun_eq_one_add_partialExpSumT1 [Fintype F] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    (u₀ : unitSubgroup F m)
    (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
    (hf1 : multiTraceFun m R a 1 = 0) :
    hyperBentSum m (multiTraceFun m R a) = 1 + partialExpSumT1 hcard R a u₀ := by
  rw [hyperBentSum_multiTraceFun_eq_signChar_add_partialExpSumT1 hcard R a u₀ hden,
    hf1, signChar_zero]

/-- **Corollary 3.1**: for $m \ge 3$, $0 \notin R$, and $f_{a_r}(1) = 0$, $f_{a_r}$ is hyper-bent
if and only if $T_1 = 0$. -/
theorem corollary_3_1 [Fintype F] {m : ℕ} (hm : 3 ≤ m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) (R : Finset ℕ) (h0R : 0 ∉ R) (a : ℕ → F)
    (u₀ : unitSubgroup F m)
    (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
    (hf1 : multiTraceFun m R a 1 = 0) :
    IsHyperBent m (multiTraceFun m R a) ↔
      partialExpSumT1 (by rwa [Nat.card_eq_fintype_card]) R a u₀ = 0 := by
  have hcard' : Nat.card F = 2 ^ (2 * m) := by rwa [Nat.card_eq_fintype_card]
  rw [isHyperBent_iff_hyperBentSum_eq_one hm hcard
      (multiTraceFun_zero (by omega) h0R a) (multiTraceFun_mul_subFieldM hcard' R a),
    hyperBentSum_multiTraceFun_eq_one_add_partialExpSumT1 hcard' R a u₀ hden hf1]
  omega

/-- **Corollary 3.1 (sharp)**: for $m \ge 3$ and $0 \notin R$ without assuming $f_{a_r}(1) = 0$,
$f_{a_r}$ is hyper-bent iff $T_1 = 1 - \chi(f_{a_r}(1))$. -/
theorem corollary_3_1_sharp [Fintype F] {m : ℕ} (hm : 3 ≤ m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) (R : Finset ℕ) (h0R : 0 ∉ R) (a : ℕ → F)
    (u₀ : unitSubgroup F m)
    (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0) :
    IsHyperBent m (multiTraceFun m R a) ↔
      partialExpSumT1 (by rwa [Nat.card_eq_fintype_card]) R a u₀ =
        1 - signChar (multiTraceFun m R a 1) := by
  have hcard' : Nat.card F = 2 ^ (2 * m) := by rwa [Nat.card_eq_fintype_card]
  rw [isHyperBent_iff_hyperBentSum_eq_one hm hcard
      (multiTraceFun_zero (by omega) h0R a) (multiTraceFun_mul_subFieldM hcard' R a),
    hyperBentSum_multiTraceFun_eq_signChar_add_partialExpSumT1 hcard' R a u₀ hden]
  omega

end PartialSumT1

/-! ### 3. Index-$3$ Subgroup $V$, Coset Sums $S_i$, Remark 3.1, and Proposition 3.1 -/

section CosetDecomposition

/-- The subgroup $V = \{u^3 : u \in U_{2^m + 1}\}$ of $U_{2^m + 1}$. -/
def cubeSubgroupUnit (F : Type*) [Field F] (m : ℕ) : Subgroup (unitSubgroup F m) :=
  Subgroup.map (powMonoidHom 3) ⊤

variable {F : Type*} [Field F]

/-- Definitional unfolding of `cubeSubgroupUnit`. -/
lemma cubeSubgroupUnit_def (m : ℕ) :
    cubeSubgroupUnit F m = Subgroup.map (powMonoidHom 3) ⊤ := by
  unfold cubeSubgroupUnit
  rfl

/-- Membership in `cubeSubgroupUnit F m` holds iff $v = u^3$ for some $u \in U_{2^m + 1}$. -/
@[simp]
lemma mem_cubeSubgroupUnit_iff {m : ℕ} {v : unitSubgroup F m} :
    v ∈ cubeSubgroupUnit F m ↔ ∃ u : unitSubgroup F m, u ^ 3 = v := by
  rw [cubeSubgroupUnit_def, Subgroup.mem_map]
  simp [powMonoidHom_apply]

/-- Partial coset exponential sum $S_i = \sum_{v \in V} \chi(f_{a_r}(\xi^i v))$ for
$i \in \{0, 1, 2\}$ (Definition 3.1). -/
noncomputable def partialCosetSum [Finite F] [Algebra (ZMod 2) F]
    (m : ℕ) (R : Finset ℕ) (a : ℕ → F) (ξ : unitSubgroup F m) (i : Fin 3) : ℤ :=
  let _ := Fintype.ofFinite (cubeSubgroupUnit F m)
  ∑ v : cubeSubgroupUnit F m,
    signChar
      (multiTraceFun m R a (((ξ : Fˣ) : F) ^ i.1 * (((v : unitSubgroup F m) : Fˣ) : F)))

/-- Definitional unfolding of `partialCosetSum`. -/
lemma partialCosetSum_def [Finite F] [Algebra (ZMod 2) F]
    (m : ℕ) (R : Finset ℕ) (a : ℕ → F) (ξ : unitSubgroup F m) (i : Fin 3)
    [inst : Fintype (cubeSubgroupUnit F m)] :
    partialCosetSum m R a ξ i =
      ∑ v : cubeSubgroupUnit F m,
        signChar
          (multiTraceFun m R a (((ξ : Fˣ) : F) ^ i.1 * (((v : unitSubgroup F m) : Fˣ) : F))) := by
  unfold partialCosetSum
  rw [Subsingleton.elim (Fintype.ofFinite (cubeSubgroupUnit F m)) inst]

/-- Integer-indexed partial coset exponential sum $S_i = \sum_{v \in V} \chi(f_{a_r}(\xi^i v))$
for $i \in \mathbb{Z}$ (Definition 3.1, line 394). -/
noncomputable def partialCosetSumInt [Finite F] [Algebra (ZMod 2) F]
    (m : ℕ) (R : Finset ℕ) (a : ℕ → F) (ξ : unitSubgroup F m) (i : ℤ) : ℤ :=
  let _ := Fintype.ofFinite (cubeSubgroupUnit F m)
  ∑ v : cubeSubgroupUnit F m,
    signChar
      (multiTraceFun m R a ((((ξ ^ i : unitSubgroup F m) : Fˣ) : F) *
        (((v : unitSubgroup F m) : Fˣ) : F)))

/-- Definitional unfolding of `partialCosetSumInt`. -/
lemma partialCosetSumInt_def [Finite F] [Algebra (ZMod 2) F]
    (m : ℕ) (R : Finset ℕ) (a : ℕ → F) (ξ : unitSubgroup F m) (i : ℤ)
    [inst : Fintype (cubeSubgroupUnit F m)] :
    partialCosetSumInt m R a ξ i =
      ∑ v : cubeSubgroupUnit F m,
        signChar
          (multiTraceFun m R a ((((ξ ^ i : unitSubgroup F m) : Fˣ) : F) *
            (((v : unitSubgroup F m) : Fˣ) : F))) := by
  unfold partialCosetSumInt
  rw [Subsingleton.elim (Fintype.ofFinite (cubeSubgroupUnit F m)) inst]

/-- On `i : Fin 3`, `partialCosetSumInt` agrees with `partialCosetSum`. -/
@[simp]
lemma partialCosetSumInt_natCast_fin [Finite F] [Algebra (ZMod 2) F]
    (m : ℕ) (R : Finset ℕ) (a : ℕ → F) (ξ : unitSubgroup F m) (i : Fin 3) :
    partialCosetSumInt m R a ξ (i.1 : ℤ) = partialCosetSum m R a ξ i := by
  have _ := Fintype.ofFinite (cubeSubgroupUnit F m)
  rw [partialCosetSumInt_def, partialCosetSum_def]
  simp [zpow_natCast]

/-- Periodicity $S_{i + 3} = S_i$ of `partialCosetSumInt` over $i \in \mathbb{Z}$. -/
@[simp]
lemma partialCosetSumInt_add_three [Finite F] [Algebra (ZMod 2) F]
    (m : ℕ) (R : Finset ℕ) (a : ℕ → F) (ξ : unitSubgroup F m) (i : ℤ) :
    partialCosetSumInt m R a ξ (i + 3) = partialCosetSumInt m R a ξ i := by
  have _ := Fintype.ofFinite (cubeSubgroupUnit F m)
  rw [partialCosetSumInt_def, partialCosetSumInt_def]
  let ξ3 : cubeSubgroupUnit F m := ⟨ξ ^ 3, mem_cubeSubgroupUnit_iff.mpr ⟨ξ, rfl⟩⟩
  rw [← Equiv.sum_comp (Equiv.mulLeft ξ3)
    (fun v : cubeSubgroupUnit F m ↦
      signChar (multiTraceFun m R a
        ((((ξ ^ i : unitSubgroup F m) : Fˣ) : F) * (((v : unitSubgroup F m) : Fˣ) : F))))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 2
  have hz : ξ ^ (i + 3) = ξ ^ i * ξ ^ (3 : ℕ) := by
    rw [show (i + 3 : ℤ) = i + ((3 : ℕ) : ℤ) from rfl, zpow_add, zpow_natCast]
  rw [hz]
  simp [ξ3, mul_assoc]

/-- $3 \mid 2^{2k + 1} + 1$ for every $k \in \mathbb{N}$. -/
private lemma three_dvd_two_pow_odd_add_one (k : ℕ) : 3 ∣ 2 ^ (2 * k + 1) + 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨4 * t - 1, ?_⟩
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        ring
      have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
      omega

/-- $3 \mid 2^{2m} - 1$ for every $m \in \mathbb{N}$. -/
private lemma three_dvd_two_pow_two_mul_sub_one (m : ℕ) : 3 ∣ 2 ^ (2 * m) - 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rcases ih with ⟨k, hk⟩
      refine ⟨4 * k + 1, ?_⟩
      have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
        ring
      have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      omega

/-- For $m$ odd and a generator $\xi$ of $U_{2^m + 1}$, $(i, v) \mapsto \xi^i v$ is a bijection
$\mathrm{Fin}\ 3 \times V \simeq U_{2^m + 1}$. -/
noncomputable def cosetCubeEquivUnitSubgroup [Finite F] {m : ℕ} (hm : Odd m)
    (hcard : Nat.card F = 2 ^ (2 * m)) {ξ : unitSubgroup F m} (hξ : Subgroup.zpowers ξ = ⊤) :
    Fin 3 × cubeSubgroupUnit F m ≃ unitSubgroup F m :=
  Equiv.ofBijective
    (fun p ↦ ξ ^ p.1.1 * (p.2 : unitSubgroup F m))
    ⟨by
      rintro ⟨⟨i₁, hi₁⟩, v₁⟩ ⟨⟨i₂, hi₂⟩, v₂⟩ heq
      have h3dvd : 3 ∣ 2 ^ m + 1 := by
        rcases hm with ⟨k, rfl⟩
        exact three_dvd_two_pow_odd_add_one k
      have hordξ : orderOf ξ = 2 ^ m + 1 := by
        have hcard_z : Nat.card (Subgroup.zpowers ξ) = Nat.card (unitSubgroup F m) := by
          rw [hξ]
          exact Nat.card_congr (Equiv.Set.univ (unitSubgroup F m))
        rw [Nat.card_zpowers, card_unitSubgroup hcard] at hcard_z
        exact hcard_z
      obtain ⟨u₁, hu₁⟩ := mem_cubeSubgroupUnit_iff.mp v₁.2
      obtain ⟨u₂, hu₂⟩ := mem_cubeSubgroupUnit_iff.mp v₂.2
      have hdiff_pow : ∀ {a b : ℕ} {w₁ w₂ : unitSubgroup F m},
          a < 3 → b ≤ a → ξ ^ a * w₁ ^ 3 = ξ ^ b * w₂ ^ 3 → a = b := by
        intro a b w₁ w₂ ha hba hrel
        have hsub : ξ ^ (a - b) = (w₂ * w₁⁻¹) ^ 3 := by
          apply mul_left_cancel (a := ξ ^ b)
          calc ξ ^ b * ξ ^ (a - b)
              = ξ ^ (b + (a - b)) := (pow_add ξ b (a - b)).symm
            _ = ξ ^ a := by rw [Nat.add_sub_of_le hba]
            _ = ξ ^ a * w₁ ^ 3 * (w₁ ^ 3)⁻¹ := (mul_inv_cancel_right _ _).symm
            _ = ξ ^ b * w₂ ^ 3 * (w₁ ^ 3)⁻¹ := by rw [hrel]
            _ = ξ ^ b * (w₂ * w₁⁻¹) ^ 3 := by rw [mul_pow, inv_pow, mul_assoc]
        rcases h3dvd with ⟨q, hq⟩
        have hpos2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hqpos : 0 < q := by omega
        have hpowq : ξ ^ ((a - b) * q) = 1 := by
          rw [pow_mul, hsub, ← pow_mul, ← hq]
          exact Subtype.ext (mem_unitSubgroup_iff.mp (w₂ * w₁⁻¹).2)
        have hdvd1 : 3 * q ∣ (a - b) * q := by
          rw [← hq, ← hordξ]
          exact orderOf_dvd_of_pow_eq_one hpowq
        have hdvd2 : 3 ∣ a - b := (Nat.mul_dvd_mul_iff_right hqpos).mp hdvd1
        omega
      have hi_eq : i₁ = i₂ := by
        rcases le_total i₂ i₁ with hle | hle
        · exact hdiff_pow hi₁ hle (by simpa [← hu₁, ← hu₂] using heq)
        · exact (hdiff_pow hi₂ hle (by simpa [← hu₁, ← hu₂] using heq.symm)).symm
      subst hi_eq
      have hv_eq : (v₁ : unitSubgroup F m) = (v₂ : unitSubgroup F m) := mul_left_cancel heq
      rw [Subtype.ext_iff.mpr hv_eq],
     by
      have _ : Fintype (unitSubgroup F m) := Fintype.ofFinite _
      intro u
      have humem : u ∈ Subgroup.zpowers ξ := hξ ▸ Subgroup.mem_top u
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp humem
      have hex_nat : ∃ n : ℕ, ξ ^ n = u := by
        rcases z with n | n
        · exact ⟨n, by simpa using hz⟩
        · refine ⟨(Fintype.card (unitSubgroup F m) - 1) * (n + 1), ?_⟩
          rw [pow_mul]
          have hinv : ξ ^ (Fintype.card (unitSubgroup F m) - 1) = ξ⁻¹ := by
            apply mul_left_cancel (a := ξ)
            rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos,
              pow_card_eq_one]
          rw [hinv, ← zpow_natCast, inv_zpow, ← zpow_neg]
          exact hz
      obtain ⟨n, hn⟩ := hex_nat
      refine ⟨(⟨n % 3, Nat.mod_lt n (by decide)⟩,
        ⟨(ξ ^ (n / 3)) ^ 3, mem_cubeSubgroupUnit_iff.mpr ⟨ξ ^ (n / 3), rfl⟩⟩), ?_⟩
      dsimp only
      rw [← pow_mul, ← pow_add, mul_comm (n / 3) 3, Nat.mod_add_div, hn]⟩

/-- Action formula for `cosetCubeEquivUnitSubgroup`. -/
@[simp]
lemma cosetCubeEquivUnitSubgroup_apply [Finite F] {m : ℕ} (hm : Odd m)
    (hcard : Nat.card F = 2 ^ (2 * m)) {ξ : unitSubgroup F m} (hξ : Subgroup.zpowers ξ = ⊤)
    (i : Fin 3) (v : cubeSubgroupUnit F m) :
    cosetCubeEquivUnitSubgroup hm hcard hξ (i, v) = ξ ^ i.1 * (v : unitSubgroup F m) := by
  unfold cosetCubeEquivUnitSubgroup
  rfl

/-- **Remark 3.1** (coset decomposition): $\sum_{i = 0}^2 S_i = \Lambda(f_{a_r})$. -/
theorem sum_partialCosetSum_eq_hyperBentSum [Fintype F] [Algebra (ZMod 2) F] {m : ℕ}
    (hm : Odd m) (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    {ξ : unitSubgroup F m} (hξ : Subgroup.zpowers ξ = ⊤) :
    ∑ i : Fin 3, partialCosetSum m R a ξ i = hyperBentSum m (multiTraceFun m R a) := by
  have _ : Fintype (unitSubgroup F m) := Fintype.ofFinite _
  have _ : Fintype (cubeSubgroupUnit F m) := Fintype.ofFinite _
  rw [hyperBentSum_def, ← (cosetCubeEquivUnitSubgroup hm hcard hξ).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialCosetSum_def]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [cosetCubeEquivUnitSubgroup_apply]
  simp

/-- **Remark 3.1**: when $m \ge 3$ is odd and $0 \notin R$, $f_{a_r}$ is hyper-bent if and only
if $\sum_{i = 0}^2 S_i = 1$. -/
theorem remark_3_1 [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] {m : ℕ}
    (hm : 3 ≤ m) (hmodd : Odd m) (hcard : Fintype.card F = 2 ^ (2 * m))
    (R : Finset ℕ) (h0R : 0 ∉ R) (a : ℕ → F)
    {ξ : unitSubgroup F m} (hξ : Subgroup.zpowers ξ = ⊤) :
    IsHyperBent m (multiTraceFun m R a) ↔ ∑ i : Fin 3, partialCosetSum m R a ξ i = 1 := by
  have hcard' : Nat.card F = 2 ^ (2 * m) := by rwa [Nat.card_eq_fintype_card]
  rw [isHyperBent_iff_hyperBentSum_eq_one hm hcard
      (multiTraceFun_zero (by omega) h0R a) (multiTraceFun_mul_subFieldM hcard' R a),
    sum_partialCosetSum_eq_hyperBentSum hmodd hcard' R a hξ]

/-- **Remark 3.1** ($T_1$ bridge): $\sum_{i = 0}^2 S_i = \chi(f_{a_r}(1)) + T_1$
(and $1 + T_1$ when $f_{a_r}(1) = 0$). -/
theorem remark_3_1_partialExpSumT1 [Finite F] [CharP F 2] [Algebra (ZMod 2) F] {m : ℕ}
    (hm : Odd m) (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    {ξ : unitSubgroup F m} (hξ : Subgroup.zpowers ξ = ⊤) (u₀ : unitSubgroup F m)
    (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0) :
    ∑ i : Fin 3, partialCosetSum m R a ξ i =
      signChar (multiTraceFun m R a 1) + partialExpSumT1 hcard R a u₀ := by
  let _ := Fintype.ofFinite F
  rw [sum_partialCosetSum_eq_hyperBentSum hm hcard R a hξ,
    hyperBentSum_multiTraceFun_eq_signChar_add_partialExpSumT1 hcard R a u₀ hden]

/-- The element $\zeta = \xi^{(2^{2m} - 1) / 3} \in \mathbb{F}_4$ associated to a generator
$\xi$ of $U_{2^m + 1}$. -/
noncomputable def cubicRootFromUnitGen [Finite F] [Algebra (ZMod 2) F] (m : ℕ)
    (hm : 0 < m) (hcard : Nat.card F = 2 ^ (2 * m)) (ξ : unitSubgroup F m) :
    subFieldFour F :=
  ⟨((ξ : Fˣ) : F) ^ ((2 ^ (2 * m) - 1) / 3),
    pow_two_pow_sub_one_div_three_mem_subFieldFour hm hcard ((ξ : Fˣ) : F)⟩

/-- Coercion unfolding of `cubicRootFromUnitGen`. -/
lemma cubicRootFromUnitGen_def [Finite F] [Algebra (ZMod 2) F] (m : ℕ)
    (hm : 0 < m) (hcard : Nat.card F = 2 ^ (2 * m)) (ξ : unitSubgroup F m) :
    (cubicRootFromUnitGen m hm hcard ξ : F) = ((ξ : Fˣ) : F) ^ ((2 ^ (2 * m) - 1) / 3) := by
  unfold cubicRootFromUnitGen
  rfl

/-- **Proposition 3.1** (exponential sum identity): for $m$ odd and a generator $\xi$ of
$U_{2^m + 1}$ with $\zeta = \xi^{(2^{2m} - 1)/3} \in \mathbb{F}_4$,
$\Lambda(f^{(r)}_{a_r, b}) = \sum_{i = 0}^2 \chi(\mathrm{Tr}^2_1(b \zeta^i)) S_i$. -/
theorem proposition_3_1 [Fintype F] [Algebra (ZMod 2) F] {m : ℕ} (hm : Odd m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F) (b : subFieldFour F)
    {ξ : unitSubgroup F m} (hξ : Subgroup.zpowers ξ = ⊤) :
    hyperBentSum m
        (multiTraceFourFun (m := m) (Nat.pos_of_ne_zero (by rintro rfl; simp at hm))
          (by rwa [Nat.card_eq_fintype_card]) R a b) =
      ∑ i : Fin 3,
        signChar
          (fourTrace
            (b * cubicRootFromUnitGen m (Nat.pos_of_ne_zero (by rintro rfl; simp at hm))
              (by rwa [Nat.card_eq_fintype_card]) ξ ^ i.1)) *
          partialCosetSum m R a ξ i := by
  have _ : Fintype (unitSubgroup F m) := Fintype.ofFinite _
  have _ : Fintype (cubeSubgroupUnit F m) := Fintype.ofFinite _
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hcard' : Nat.card F = 2 ^ (2 * m) := by rwa [Nat.card_eq_fintype_card]
  rw [hyperBentSum_def, ← (cosetCubeEquivUnitSubgroup hm hcard' hξ).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialCosetSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcoe : (((cosetCubeEquivUnitSubgroup hm hcard' hξ (i, v) : unitSubgroup F m) : Fˣ) : F) =
      ((ξ : Fˣ) : F) ^ i.1 * (((v : unitSubgroup F m) : Fˣ) : F) := by
    rw [cosetCubeEquivUnitSubgroup_apply]
    simp
  rw [hcoe, multiTraceFourFun_def, add_comm (multiTraceFun m R a _), signChar_add]
  congr 2
  congr 1
  apply Subtype.ext
  obtain ⟨u, hu⟩ := mem_cubeSubgroupUnit_iff.mp v.2
  have hv_pow : (((v : unitSubgroup F m) : Fˣ) : F) ^ ((2 ^ (2 * m) - 1) / 3) = 1 := by
    have hvcoe : (((v : unitSubgroup F m) : Fˣ) : F) = ((u : Fˣ) : F) ^ 3 := by
      rw [← hu]
      simp
    have h3 : 3 ∣ 2 ^ (2 * m) - 1 := three_dvd_two_pow_two_mul_sub_one m
    have hcardF : ((u : Fˣ) : F) ^ (2 ^ (2 * m) - 1) = 1 := by
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one _ u.1.ne_zero
    rw [hvcoe, ← pow_mul, Nat.mul_div_cancel' h3, hcardF]
  have hzeta : (cubicRootFromUnitGen m hmpos hcard' ξ : F) =
      ((ξ : Fˣ) : F) ^ ((2 ^ (2 * m) - 1) / 3) := rfl
  change (b : F) * (((ξ : Fˣ) : F) ^ i.1 * (((v : unitSubgroup F m) : Fˣ) : F)) ^
      ((2 ^ (2 * m) - 1) / 3) =
    (b : F) * ((cubicRootFromUnitGen m hmpos hcard' ξ : F) ^ i.1)
  rw [hzeta, mul_pow, hv_pow, mul_one, ← pow_mul, mul_comm i.1 ((2 ^ (2 * m) - 1) / 3), pow_mul]

/-- **Proposition 3.1** (hyper-bent equivalence): for $m \ge 3$ odd and $0 \notin R$,
$f^{(r)}_{a_r, b}$ is hyper-bent if and only if
$\sum_{i = 0}^2 \chi(\mathrm{Tr}^2_1(b \zeta^i)) S_i = 1$. -/
theorem isHyperBent_multiTraceFourFun_iff_sum_partialCosetSum [Fintype F] [CharP F 2]
    [Algebra (ZMod 2) F] {m : ℕ} (hm : 3 ≤ m) (hmodd : Odd m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) (R : Finset ℕ) (h0R : 0 ∉ R)
    (a : ℕ → F) (b : subFieldFour F) {ξ : unitSubgroup F m} (hξ : Subgroup.zpowers ξ = ⊤) :
    IsHyperBent m
        (multiTraceFourFun (m := m) (by omega) (by rwa [Nat.card_eq_fintype_card]) R a b) ↔
      ∑ i : Fin 3,
        signChar
          (fourTrace
            (b * cubicRootFromUnitGen m (by omega)
              (by rwa [Nat.card_eq_fintype_card]) ξ ^ i.1)) *
          partialCosetSum m R a ξ i = 1 := by
  have hcard' : Nat.card F = 2 ^ (2 * m) := by rwa [Nat.card_eq_fintype_card]
  rw [isHyperBent_iff_hyperBentSum_eq_one hm hcard
      (multiTraceFourFun_zero (by omega) hcard' h0R a b)
      (multiTraceFourFun_mul_subFieldM hmodd hcard' R a b),
    proposition_3_1 hmodd hcard R a b hξ]

end CosetDecomposition

/-! ### 4. Möbius Parameterization Reduction and Theorem 3.3 -/

section Theorem33

variable {F : Type*} [Field F] [CharP F 2] [Algebra (ZMod 2) F]

/-- Reduction of $\Lambda(f_{a_r})$ via the Möbius parameterization
$\mathbb{F}_{2^m} \cup \{\infty\} \simeq U_{2^m + 1}$. -/
theorem hyperBentSum_multiTraceFun_eq_sum_dickson [Fintype F] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0) :
    let _ := Fintype.ofFinite (subFieldM F m)
    hyperBentSum m (multiTraceFun m R a) =
      signChar (multiTraceFun m R a 1) +
        ∑ x : subFieldM F m,
          signChar
            (dicksonTraceFun m R
                (fun r ↦ ⟨coeffPrime u₀ r (a r), coeffPrime_mem_subFieldM hcard u₀ r (a r)⟩)
                ⟨1 / ((x : F) ^ 2 + (x : F) + mobiusRho u₀),
                  div_mem (one_mem (subFieldM F m))
                    (add_mem (add_mem (pow_mem x.2 2) x.2) (mobiusRho_mem_subFieldM hu₀))⟩ +
              dicksonTraceFun m R
                (fun r ↦
                  ⟨coeffDoublePrime u₀ r (a r), coeffDoublePrime_mem_subFieldM hcard u₀ r (a r)⟩)
                ⟨(x : F) ^ 2 / (mobiusRho u₀ * ((x : F) ^ 2 + (x : F) + mobiusRho u₀)),
                  div_mem (pow_mem x.2 2)
                    (mul_mem (mobiusRho_mem_subFieldM hu₀)
                      (add_mem (add_mem (pow_mem x.2 2) x.2)
                        (mobiusRho_mem_subFieldM hu₀)))⟩) := by
  intro _
  let _ := Fintype.ofFinite (unitSubgroup F m)
  let _ := Classical.decEq (unitSubgroup F m)
  rw [hyperBentSum_multiTraceFun_eq_signChar_add_partialExpSumT1 hcard R a u₀ hden,
    partialExpSumT1_def]
  congr 1
  refine (Finset.sum_bij
    (s := (Finset.univ : Finset (subFieldM F m)))
    (t := Finset.univ.erase (1 : unitSubgroup F m))
    (fun x _ ↦ mobiusRootEquiv hcard hu₀ (some x))
    ?_ ?_ ?_ ?_).symm
  · intro x _
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro h1
    have hval := congrArg (fun u : unitSubgroup F m ↦ ((u : Fˣ) : F)) h1
    rw [mobiusRootEquiv_some_val] at hval
    exact mobiusRootVal_some_ne_one hu₀ x hval
  · intro x₁ _ x₂ _ h
    exact Option.some_injective _ ((mobiusRootEquiv hcard hu₀).injective h)
  · intro u hu
    obtain ⟨ox, hox⟩ := (mobiusRootEquiv hcard hu₀).surjective u
    cases ox with
    | none =>
        rw [mobiusRootEquiv_none] at hox
        exact absurd hox.symm (Finset.mem_erase.mp hu).1
    | some x => exact ⟨x, Finset.mem_univ x, hox⟩
  · intro x _
    have hval : ((mobiusRootEquiv hcard hu₀ (some x) : Fˣ) : F) = mobiusRootVal u₀ (some x) := by
      rw [mobiusRootEquiv_some_val]
      rfl
    congr 2
    · congr 1
      apply Subtype.ext
      dsimp only
      rw [hval, mobiusRootVal_add_inv hu₀ x]
    · congr 1
      apply Subtype.ext
      dsimp only
      rw [hval, mul_mobiusRootVal_add_inv hu₀ x]

/-- **Theorem 3.3**: for $m \ge 3$, $u_0 \in U_{2^m + 1} \setminus \{1\}$, $0 \notin R$, and
$f_{a_r}(1) = 0$, $f_{a_r}$ is hyper-bent if and only if the Hamming weight on
$\mathbb{F}_{2^m}$ of
$x \mapsto g_{a'_r}\!\left(\frac{1}{x^2 + x + \rho_0}\right) +
g_{a''_r}\!\left(\frac{x^2}{\rho_0(x^2 + x + \rho_0)}\right)$ equals $2^{m - 1}$. -/
theorem theorem_3_3 [Fintype F] {m : ℕ} (hm : 3 ≤ m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) (R : Finset ℕ) (h0R : 0 ∉ R) (a : ℕ → F)
    {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0)
    (hf1 : multiTraceFun m R a 1 = 0) :
    let _ := Fintype.ofFinite (subFieldM F m)
    IsHyperBent m (multiTraceFun m R a) ↔
      hammingWeight (fun x : subFieldM F m ↦
        dicksonTraceFun m R
          (fun r ↦ ⟨coeffPrime u₀ r (a r),
            coeffPrime_mem_subFieldM (by rwa [Nat.card_eq_fintype_card]) u₀ r (a r)⟩)
          ⟨1 / ((x : F) ^ 2 + (x : F) + mobiusRho u₀),
            div_mem (one_mem (subFieldM F m))
              (add_mem (add_mem (pow_mem x.2 2) x.2) (mobiusRho_mem_subFieldM hu₀))⟩ +
        dicksonTraceFun m R
          (fun r ↦ ⟨coeffDoublePrime u₀ r (a r),
            coeffDoublePrime_mem_subFieldM (by rwa [Nat.card_eq_fintype_card]) u₀ r (a r)⟩)
          ⟨(x : F) ^ 2 / (mobiusRho u₀ * ((x : F) ^ 2 + (x : F) + mobiusRho u₀)),
            div_mem (pow_mem x.2 2)
              (mul_mem (mobiusRho_mem_subFieldM hu₀)
                (add_mem (add_mem (pow_mem x.2 2) x.2)
                  (mobiusRho_mem_subFieldM hu₀)))⟩) = 2 ^ (m - 1) := by
  intro _
  have hcard' : Nat.card F = 2 ^ (2 * m) := by rwa [Nat.card_eq_fintype_card]
  have hsum := hyperBentSum_multiTraceFun_eq_sum_dickson hcard' R a hu₀ hden
  dsimp only at hsum
  rw [isHyperBent_iff_hyperBentSum_eq_one hm hcard
      (multiTraceFun_zero (by omega) h0R a) (multiTraceFun_mul_subFieldM hcard' R a),
    hsum, hf1, signChar_zero,
    sum_signChar_eq_card_sub_two_mul_hammingWeight, ← Nat.card_eq_fintype_card,
    card_subFieldM hcard']
  have hpow2 : (2 : ℤ) ^ m = 2 * ((2 ^ (m - 1) : ℕ) : ℤ) := by
    exact_mod_cast
      (show 2 ^ m = 2 * 2 ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
  push_cast
  rw [hpow2]
  omega

/-- Reduction of $\Lambda(f_{a_r})$ in terms of `auxTraceOneFun` ($g_{a_r, 1}$):
$\Lambda(f_{a_r}) = \chi(f_{a_r}(1)) + \sum_{x \in \mathbb{F}_{2^m}} \chi(g_{a_r, 1}(x))$. -/
theorem hyperBentSum_multiTraceFun_eq_sum_auxTraceOneFun [Fintype F] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0) :
    let _ := Fintype.ofFinite (subFieldM F m)
    hyperBentSum m (multiTraceFun m R a) =
      signChar (multiTraceFun m R a 1) +
        ∑ x : subFieldM F m, signChar (auxTraceOneFun hcard R a u₀ x) := by
  intro _
  rw [hyperBentSum_multiTraceFun_eq_sum_dickson hcard R a hu₀ hden]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [auxTraceOneFun_eq_add_dicksonTraceFun hcard R a hu₀ x]

/-- **Theorem 3.3 (sharp)**: for $m \ge 3$, $u_0 \in U_{2^m + 1} \setminus \{1\}$, $0 \notin R$,
and $u_0^r + u_0^{-r} \ne 0$ for all $r \in R$ (without assuming $f_{a_r}(1) = 0$),
$f_{a_r}$ is hyper-bent iff the Hamming weight of $g_{a_r, 1}$ on $\mathbb{F}_{2^m}$ equals
$2^{m - 1}$ when $f_{a_r}(1) = 0$ and $2^{m - 1} - 1$ when $f_{a_r}(1) = 1$. -/
theorem theorem_3_3_sharp [Fintype F] {m : ℕ} (hm : 3 ≤ m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) (R : Finset ℕ) (h0R : 0 ∉ R) (a : ℕ → F)
    {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0) :
    let _ := Fintype.ofFinite (subFieldM F m)
    IsHyperBent m (multiTraceFun m R a) ↔
      hammingWeight
          (auxTraceOneFun (by rwa [Nat.card_eq_fintype_card]) R a u₀) =
        if multiTraceFun m R a 1 = 0 then 2 ^ (m - 1) else 2 ^ (m - 1) - 1 := by
  intro _
  have hcard' : Nat.card F = 2 ^ (2 * m) := by rwa [Nat.card_eq_fintype_card]
  have hsum := hyperBentSum_multiTraceFun_eq_sum_auxTraceOneFun hcard' R a hu₀ hden
  dsimp only at hsum
  rw [isHyperBent_iff_hyperBentSum_eq_one hm hcard
      (multiTraceFun_zero (by omega) h0R a) (multiTraceFun_mul_subFieldM hcard' R a),
    hsum, sum_signChar_eq_card_sub_two_mul_hammingWeight,
    ← Nat.card_eq_fintype_card, card_subFieldM hcard']
  have hpow2 : (2 : ℤ) ^ m = 2 * ((2 ^ (m - 1) : ℕ) : ℤ) := by
    exact_mod_cast
      (show 2 ^ m = 2 * 2 ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
  have hle1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  push_cast
  rw [hpow2]
  have hv : multiTraceFun m R a 1 = 0 ∨ multiTraceFun m R a 1 = 1 := by
    generalize multiTraceFun m R a 1 = v
    fin_cases v
    · left; rfl
    · right; rfl
  rcases hv with hv | hv
  · rw [hv, signChar_zero]
    simp only [↓reduceIte]
    omega
  · rw [hv, signChar_one]
    simp only [one_ne_zero, ↓reduceIte]
    zify [hle1]
    omega

end Theorem33

end Papers.arxiv_2407_01946
