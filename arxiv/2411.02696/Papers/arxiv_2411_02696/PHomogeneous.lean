module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilei Fan, Mamateli Kadir, Peishan Li,
   "The structure of tiles in $\mathbb{Z}_{p^n}\times \mathbb{Z}_q$ and $\mathbb{Z}_{p^n}\times
   \mathbb{Z}_p$", arXiv:2411.02696, https://arxiv.org/abs/2411.02696v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02696.Defs
public import PaperLib.Combinatorics.IntegerTiling.Basic

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Vanishing Root Relations and $p$-Homogeneous Tiles in $\mathbb{Z}/p^n\mathbb{Z}$

This module formalizes Sections 2.3–2.4 of Fan–Kadir–Li (2024), `arXiv:2411.02696v1`, covering:
* Periodicity of integer relations among $p^n$-th roots of unity
  (`rootRelationModule_add_mul_pow_eq`), the repaired permutation congruence for $p$-term
  vanishing sums (`exists_perm_modEq_of_sum_exp_eq_zero`), and the $p$-element partition lemma
  for vanishing subsets of $\mathbb{Z}$ (`exists_partition_of_sum_exp_eq_zero`).
* Base-$p$ digit equivalence `digitSeqEquiv : ZMod (p ^ n) ≃ (Fin n → Fin p)`, structural API for
  `IsPHomogeneousWith`, the $\mathbb{Z}/27\mathbb{Z}$ example, prime-power weight divisibility,
  the multiset/finset $p$-homogeneity criterion, and the characterization of cyclic tiles in
  $\mathbb{Z}/p^n\mathbb{Z}$ as $p$-homogeneous sets.
-/

public section

namespace Papers.arxiv_2411_02696

open Polynomial
open scoped BigOperators Pointwise

section RootRelations

private lemma add_mul_pow_lt {p n k j : ℕ} (hn : 1 ≤ n)
    (hk : k < p ^ (n - 1)) (hj : j < p) : k + j * p ^ (n - 1) < p ^ n := by
  calc k + j * p ^ (n - 1) < p ^ (n - 1) + j * p ^ (n - 1) := Nat.add_lt_add_right hk _
    _ = (j + 1) * p ^ (n - 1) := by ring
    _ ≤ p * p ^ (n - 1) := Nat.mul_le_mul_right _ hj
    _ = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]

private lemma cexp_mul_nat_eq_primRootExp_pow (m k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) = primRootExp m ^ k := by
  rw [primRootExp_def, ← Complex.exp_nat_mul]
  congr 1; ring

private lemma cexp_int_eq_primRootExp_pow_val (m : ℕ) [NeZero m] (c : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) / (m : ℂ)) =
      primRootExp m ^ (c : ZMod m).val := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨q, hq⟩ : (m : ℤ) ∣ c - ((c : ZMod m).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  have hc_eq : (c : ℂ) = ((c : ZMod m).val : ℂ) + (m : ℂ) * (q : ℂ) := by
    have : (c : ℤ) = ((c : ZMod m).val : ℤ) + (m : ℤ) * q := by lia
    exact_mod_cast this
  rw [hc_eq, mul_add, add_div, Complex.exp_add, cexp_mul_nat_eq_primRootExp_pow,
    show 2 * Real.pi * Complex.I * ((m : ℂ) * (q : ℂ)) / (m : ℂ) =
      (q : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hm_ne],
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma rootRelation_iff_cyclotomic_dvd {m : ℕ} [NeZero m] (a : Fin m → ℤ) :
    a ∈ rootRelationModule m ↔
      Polynomial.cyclotomic m ℤ ∣
        ZMod.maskPoly (fun x : ZMod m ↦ a ⟨x.val, ZMod.val_lt x⟩) := by
  have hm : m ≠ 0 := NeZero.ne m
  have hζ : IsPrimitiveRoot (primRootExp m) m := by
    rw [primRootExp_def]; exact Complex.isPrimitiveRoot_exp m hm
  rw [mem_rootRelationModule_iff, ← hζ.aeval_eq_zero_iff_cyclotomic_int_dvd hm, ZMod.maskPoly_def,
    map_sum]
  simp only [aeval_monomial, eq_intCast]
  let e : Fin m ≃ ZMod m :=
    { toFun := fun j ↦ (j : ZMod m)
      invFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun j ↦ Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      right_inv := ZMod.natCast_zmod_val }
  have hsum := Fintype.sum_equiv e (fun j ↦ (a j : ℂ) * primRootExp m ^ (j : ℕ))
    (fun x ↦ (a ⟨x.val, ZMod.val_lt x⟩ : ℂ) * primRootExp m ^ x.val) fun j ↦ by
      simp [e, ZMod.val_natCast_of_lt j.isLt]
  rw [hsum]

/-- Lemma 2.3: for `a ∈ rootRelationModule (p ^ n)` with `p` prime and `1 ≤ n`,
`a` is constant along each coset `k + j * p ^ (n - 1)` (`k < p ^ (n - 1)`, `j < p`). -/
theorem rootRelationModule_add_mul_pow_eq {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {a : Fin (p ^ n) → ℤ} (ha : a ∈ rootRelationModule (p ^ n))
    {k j : ℕ} (hk : k < p ^ (n - 1)) (hj : j < p) :
    a ⟨k + j * p ^ (n - 1), by
      calc k + j * p ^ (n - 1) < p ^ (n - 1) + j * p ^ (n - 1) := Nat.add_lt_add_right hk _
        _ = (j + 1) * p ^ (n - 1) := by ring
        _ ≤ p * p ^ (n - 1) := Nat.mul_le_mul_right _ hj
        _ = p ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]⟩ =
      a ⟨k, hk.trans_le (Nat.pow_le_pow_right hp.pos (Nat.sub_le n 1))⟩ := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let w : ZMod (p ^ n) → ℤ := fun x ↦ a ⟨x.val, ZMod.val_lt x⟩
  have hplane := (ZMod.cyclotomic_prime_pow_dvd_maskPoly_iff hp hn dvd_rfl w).mp
    ((rootRelation_iff_cyclotomic_dvd a).mp ha)
  have hkj_lt := add_mul_pow_lt hn hk hj
  have hk_lt : k < p ^ n := hk.trans_le (Nat.pow_le_pow_right hp.pos (Nat.sub_le n 1))
  let x1 : ZMod (p ^ n) := ((k + j * p ^ (n - 1) : ℕ) : ZMod (p ^ n))
  let x0 : ZMod (p ^ n) := (k : ZMod (p ^ n))
  have hplane_self : ∀ x : ZMod (p ^ n), ZMod.plane p n x = {x} := fun x ↦ by
    ext z; simp only [ZMod.mem_plane_iff, Finset.mem_singleton]
    exact ⟨fun ⟨y, hy⟩ ↦ by simpa [ZMod.natCast_self] using hy, fun hz ↦ ⟨0, by simp [hz]⟩⟩
  have hplane_prev : ZMod.plane p (n - 1) x1 = ZMod.plane p (n - 1) x0 :=
    ZMod.grid_eq_of_mem (pow_dvd_pow p (Nat.sub_le n 1))
      (ZMod.mem_plane_iff.mpr ⟨(j : ZMod (p ^ n)), by simp only [x1, x0]; push_cast; ring⟩)
  have h1 := hplane x1
  have h0 := hplane x0
  rw [hplane_self x1, Finset.sum_singleton, hplane_prev] at h1
  rw [hplane_self x0, Finset.sum_singleton] at h0
  have heq : w x1 = w x0 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (h1.trans h0.symm)
  simpa only [w, x1, x0, ZMod.val_natCast_of_lt hkj_lt, ZMod.val_natCast_of_lt hk_lt] using heq

private lemma fiberCount_mem_rootRelationModule {ι : Type*}
    (s : Finset ι) (f : ι → ℤ) {m : ℕ} [NeZero m]
    (hsum : ∑ i ∈ s, Complex.exp (2 * Real.pi * Complex.I * (f i : ℂ) / (m : ℂ)) = 0) :
    (fun r : Fin m ↦
      ((s.filter fun i ↦ (f i : ZMod m).val = r.val).card : ℤ)) ∈ rootRelationModule m := by
  classical
  rw [mem_rootRelationModule_iff]
  let g : ι → Fin m := fun i ↦ ⟨(f i : ZMod m).val, ZMod.val_lt _⟩
  have hfib : ∑ r : Fin m,
      (((s.filter fun i ↦ (f i : ZMod m).val = r.val).card : ℤ) : ℂ) *
        primRootExp m ^ (r : ℕ) =
      ∑ r ∈ Finset.univ, ∑ i ∈ s with g i = r, primRootExp m ^ (f i : ZMod m).val := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hfilt : s.filter (fun i ↦ (f i : ZMod m).val = r.val) = s.filter (fun i ↦ g i = r) := by
      ext i; simp [g, Fin.ext_iff]
    rw [hfilt, Finset.sum_congr rfl fun i hi ↦ by
      have := (Finset.mem_filter.mp hi).2; simp only [g, Fin.ext_iff] at this; rw [this]]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  simpa [← cexp_int_eq_primRootExp_pow_val] using hsum

private def finPowEquiv {p n : ℕ} (hp : 0 < p) (hn : 1 ≤ n) :
    Fin (p ^ n) ≃ Fin (p ^ (n - 1)) × Fin p where
  toFun m :=
    (⟨m.val % p ^ (n - 1), Nat.mod_lt _ (pow_pos hp _)⟩,
     ⟨m.val / p ^ (n - 1), Nat.div_lt_of_lt_mul
       (by rw [mul_comm, ← pow_succ', Nat.sub_add_cancel hn]; exact m.isLt)⟩)
  invFun kj := ⟨kj.1.val + kj.2.val * p ^ (n - 1), add_mul_pow_lt hn kj.1.isLt kj.2.isLt⟩
  left_inv m := Fin.ext (by dsimp only; rw [add_comm, mul_comm, Nat.div_add_mod])
  right_inv kj := Prod.ext
    (Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt kj.1.isLt]))
    (Fin.ext (by
      dsimp only; rw [Nat.add_mul_div_right _ _ (pow_pos hp _),
        Nat.div_eq_of_lt kj.1.isLt, zero_add]))

/-- Repaired Lemma 2.4: if `p` is prime, `1 ≤ n`, and `b : Fin p → ℤ` satisfies
$\sum_{j=0}^{p-1} e^{2\pi i b_j / p^n} = 0$, then after a permutation $\sigma \in S_p$ there
exists $r < p^{n-1}$ with $b_{\sigma(j)} \equiv r + j p^{n-1} \pmod{p^n}$ for all $j$. -/
theorem exists_perm_modEq_of_sum_exp_eq_zero {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (b : Fin p → ℤ)
    (hsum : ∑ j : Fin p,
      Complex.exp (2 * Real.pi * Complex.I * (b j : ℂ) / (p ^ n : ℕ)) = 0) :
    ∃ (σ : Equiv.Perm (Fin p)) (r : ℕ), r < p ^ (n - 1) ∧
      ∀ j : Fin p, b (σ j) ≡ (r : ℤ) + (j : ℤ) * (p ^ (n - 1) : ℤ) [ZMOD (p ^ n : ℕ)] := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let a : Fin (p ^ n) → ℤ := fun m ↦
    ((Finset.univ.filter fun i : Fin p ↦ (b i : ZMod (p ^ n)).val = m.val).card : ℤ)
  have ha := fiberCount_mem_rootRelationModule Finset.univ b hsum
  let e := finPowEquiv hp.pos hn
  let ak : Fin (p ^ (n - 1)) → ℤ := fun k ↦ a (e.symm (k, ⟨0, hp.pos⟩))
  have hcoset : ∀ k j, a (e.symm (k, j)) = ak k := fun k j ↦ by
    have h1 := rootRelationModule_add_mul_pow_eq hp hn ha k.isLt j.isLt
    have h0 := rootRelationModule_add_mul_pow_eq hp hn ha k.isLt hp.pos
    exact h1.trans h0.symm
  have hsum_a : ∑ m : Fin (p ^ n), a m = (p : ℤ) := by
    let g : Fin p → Fin (p ^ n) := fun i ↦ ⟨(b i : ZMod (p ^ n)).val, ZMod.val_lt _⟩
    have hfib : ∑ m : Fin (p ^ n), a m = ∑ m ∈ Finset.univ, ∑ _i ∈ Finset.univ with g _i = m,
        (1 : ℤ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hfilt : (Finset.univ.filter fun i : Fin p ↦ (b i : ZMod (p ^ n)).val = m.val) =
          Finset.univ.filter fun i : Fin p ↦ g i = m := by ext i; simp [g, Fin.ext_iff]
      simp [a, hfilt]
    rw [hfib, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]; simp
  have hsum_eq : (p : ℤ) * ∑ k : Fin (p ^ (n - 1)), ak k = (p : ℤ) := by
    calc (p : ℤ) * ∑ k : Fin (p ^ (n - 1)), ak k
        = ∑ k : Fin (p ^ (n - 1)), ∑ j : Fin p, a (e.symm (k, j)) := by
          simp_rw [hcoset]; simp [Finset.mul_sum]
      _ = ∑ kj : Fin (p ^ (n - 1)) × Fin p, a (e.symm kj) :=
          (Fintype.sum_prod_type fun kj ↦ a (e.symm kj)).symm
      _ = ∑ m : Fin (p ^ n), a m := Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
      _ = (p : ℤ) := hsum_a
  have hsum_k : ∑ k : Fin (p ^ (n - 1)), ak k = 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by simpa using hsum_eq)
  have hnonneg : ∀ k, 0 ≤ ak k := fun _ ↦ Int.natCast_nonneg _
  obtain ⟨r, hr_pos⟩ : ∃ r, 0 < ak r := by
    by_contra hnone; push Not at hnone
    have : ∑ k, ak k = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (hnone k) (hnonneg k)
    lia
  have hr_eq : ak r = 1 := le_antisymm
    (hsum_k ▸ Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ r)) (by lia)
  let F : Fin p → Finset (Fin p) := fun j ↦
    Finset.univ.filter fun i : Fin p ↦ (b i : ZMod (p ^ n)).val = r.val + j.val * p ^ (n - 1)
  have hF_card : ∀ j, (F j).card = 1 := fun j ↦
    Int.ofNat.inj ((hcoset r j).trans hr_eq)
  choose pick hpick using fun j ↦ Finset.card_eq_one.mp (hF_card j)
  have hpick_mem : ∀ j, (b (pick j) : ZMod (p ^ n)).val = r.val + j.val * p ^ (n - 1) := fun j ↦
    (Finset.mem_filter.mp (show pick j ∈ F j by rw [hpick j]; exact Finset.mem_singleton_self _)).2
  have hpick_inj : Function.Injective pick := fun j₁ j₂ heq ↦ by
    have h1 := hpick_mem j₁; rw [heq, hpick_mem j₂] at h1
    exact Fin.ext
      (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (Nat.add_left_cancel h1.symm))
  let σ := Equiv.ofBijective pick
    ((Fintype.bijective_iff_injective_and_card pick).mpr ⟨hpick_inj, rfl⟩)
  refine ⟨σ, r.val, r.isLt, fun j ↦ (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_⟩
  have hval : (b (σ j) : ZMod (p ^ n)).val = r.val + j.val * p ^ (n - 1) := hpick_mem j
  calc (b (σ j) : ZMod (p ^ n))
      = ((b (σ j) : ZMod (p ^ n)).val : ZMod (p ^ n)) := (ZMod.natCast_zmod_val _).symm
    _ = (((r.val : ℤ) + (j.val : ℤ) * (p ^ (n - 1) : ℤ) : ℤ) : ZMod (p ^ n)) := by
        rw [hval]; push_cast; rfl

/-- Lemma 2.5: if $C \subset \mathbb{Z}$ is a finite set satisfying
$\sum_{c \in C} e^{2\pi i c / p^n} = 0$ with $p$ prime and $1 \le n$, then $p \mid |C|$ and $C$
partitions into $|C|/p$ pairwise disjoint $p$-element subsets $P_u$ each having vanishing
exponential sum and distinct elements congruent modulo $p^{n-1}$ yet incongruent modulo $p^n$. -/
theorem exists_partition_of_sum_exp_eq_zero {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (C : Finset ℤ)
    (hsum : ∑ c ∈ C,
      Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) / (p ^ n : ℕ)) = 0) :
    p ∣ C.card ∧
      ∃ P : Fin (C.card / p) → Finset ℤ,
        Pairwise (fun u v ↦ Disjoint (P u) (P v)) ∧
        Finset.univ.biUnion P = C ∧
        (∀ u, (P u).card = p) ∧
        (∀ u, ∑ c ∈ P u,
          Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) / (p ^ n : ℕ)) = 0) ∧
        (∀ u, ∀ x ∈ P u, ∀ y ∈ P u, x ≠ y →
          (p ^ (n - 1) : ℤ) ∣ (x - y) ∧ ¬ ((p ^ n : ℕ) : ℤ) ∣ (x - y)) := by
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let a : Fin (p ^ n) → ℤ := fun m ↦
    ((C.filter fun c : ℤ ↦ (c : ZMod (p ^ n)).val = m.val).card : ℤ)
  have ha := fiberCount_mem_rootRelationModule C id hsum
  let fib : Fin (p ^ (n - 1)) → Fin p → Finset ℤ := fun k j ↦
    C.filter fun c : ℤ ↦ (c : ZMod (p ^ n)).val = k.val + j.val * p ^ (n - 1)
  let m : Fin (p ^ (n - 1)) → ℕ := fun k ↦ (fib k ⟨0, hp.pos⟩).card
  have hfib_card : ∀ k j, (fib k j).card = m k := fun k j ↦ by
    have heq := rootRelationModule_add_mul_pow_eq hp hn ha k.isLt j.isLt
    have h0 : a ⟨k.val, k.isLt.trans_le (Nat.pow_le_pow_right hp.pos (Nat.sub_le n 1))⟩ =
        ((m k : ℕ) : ℤ) := by simp [a, m, fib]
    exact Int.ofNat.inj (heq.trans h0)
  have hfib_disj : Pairwise fun kj₁ kj₂ : Fin (p ^ (n - 1)) × Fin p ↦
      Disjoint (fib kj₁.1 kj₁.2) (fib kj₂.1 kj₂.2) := by
    rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ hne
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    have h1 := (Finset.mem_filter.mp hc₁).2
    have h2 := (Finset.mem_filter.mp hc₂).2
    exact hne ((finPowEquiv hp.pos hn).symm.injective (Fin.ext (h1.symm.trans h2)))
  have hfib_biUnion : (Finset.univ : Finset (Fin (p ^ (n - 1)) × Fin p)).biUnion
      (fun kj ↦ fib kj.1 kj.2) = C := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Prod.exists]
    refine ⟨fun ⟨_, _, hc⟩ ↦ (Finset.mem_filter.mp hc).1, fun hc ↦ ?_⟩
    let idx := finPowEquiv hp.pos hn ⟨(c : ZMod (p ^ n)).val, ZMod.val_lt _⟩
    have hleft := congrArg Fin.val
      ((finPowEquiv hp.pos hn).left_inv ⟨(c : ZMod (p ^ n)).val, ZMod.val_lt _⟩)
    exact ⟨idx.1, idx.2, Finset.mem_filter.mpr ⟨hc, hleft.symm⟩⟩
  have hcard_eq : C.card = p * ∑ k : Fin (p ^ (n - 1)), m k := by
    rw [← hfib_biUnion, Finset.card_biUnion (fun x _ y _ hxy ↦ hfib_disj hxy),
      Fintype.sum_prod_type]
    simp_rw [hfib_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← Finset.mul_sum]
  have hdiv : C.card / p = ∑ k : Fin (p ^ (n - 1)), m k := by
    rw [hcard_eq, Nat.mul_div_right _ hp.pos]
  let e : Fin (C.card / p) ≃ Σ k : Fin (p ^ (n - 1)), Fin (m k) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma, hdiv]; simp)).symm
  let elem : ∀ (k : Fin (p ^ (n - 1))) (t : Fin (m k)) (j : Fin p), ℤ := fun k t j ↦
    ((fib k j).equivFin.symm (t.cast (hfib_card k j).symm)).1
  have helem_mem : ∀ k t j, elem k t j ∈ fib k j := fun k t j ↦
    ((fib k j).equivFin.symm (t.cast (hfib_card k j).symm)).2
  have helem_inj_j : ∀ k t, Function.Injective (elem k t) := fun k t j₁ j₂ heq ↦ by
    have h1 := (Finset.mem_filter.mp (helem_mem k t j₁)).2
    have h2 := (Finset.mem_filter.mp (helem_mem k t j₂)).2
    rw [heq] at h1
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _)
      (Nat.add_left_cancel (h1.symm.trans h2)))
  let piece : (Σ k : Fin (p ^ (n - 1)), Fin (m k)) → Finset ℤ := fun kt ↦
    Finset.univ.image (elem kt.1 kt.2)
  let P : Fin (C.card / p) → Finset ℤ := fun u ↦ piece (e u)
  refine ⟨⟨_, hcard_eq⟩, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [P, piece, Finset.mem_image, Finset.mem_univ, true_and] at hxu hxv
    obtain ⟨j₁, rfl⟩ := hxu; obtain ⟨j₂, hx₂⟩ := hxv
    have hm1 := helem_mem (e u).1 (e u).2 j₁
    have hm2 := helem_mem (e v).1 (e v).2 j₂
    rw [hx₂] at hm2
    have hkj : ((e u).1, j₁) = ((e v).1, j₂) := by
      by_contra hne
      exact Finset.disjoint_left.mp (hfib_disj hne) hm1 hm2
    rcases Prod.ext_iff.mp hkj with ⟨hk_eq, hj_eq⟩
    rcases hu_eq : e u with ⟨ku, tu⟩; rcases hv_eq : e v with ⟨kv, tv⟩
    rw [hu_eq, hv_eq] at hk_eq hx₂; dsimp only at hk_eq; subst hk_eq hj_eq
    have hcast := (fib ku j₁).equivFin.symm.injective (Subtype.ext hx₂.symm)
    have ht_eq : tu = tv := Fin.ext (by simpa using congrArg Fin.val hcast)
    subst ht_eq; exact huv (e.injective (hu_eq.trans hv_eq.symm))
  · ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, P, piece, Finset.mem_image]
    refine ⟨fun ⟨u, j, hc⟩ ↦ hc ▸ (Finset.mem_filter.mp (helem_mem (e u).1 (e u).2 j)).1,
      fun hc ↦ ?_⟩
    rw [← hfib_biUnion] at hc
    rcases Finset.mem_biUnion.mp hc with ⟨⟨k, j⟩, _, hckj⟩
    let t : Fin (m k) := ((fib k j).equivFin ⟨c, hckj⟩).cast (hfib_card k j)
    refine ⟨e.symm ⟨k, t⟩, j, ?_⟩
    dsimp only [elem]; rw [e.apply_symm_apply]
    exact congrArg Subtype.val ((fib k j).equivFin.symm_apply_apply ⟨c, hckj⟩)
  · intro u
    simp only [P, piece]
    rw [Finset.card_image_of_injective _ (helem_inj_j (e u).1 (e u).2), Finset.card_univ,
      Fintype.card_fin]
  · intro u
    simp only [P, piece]
    rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ helem_inj_j (e u).1 (e u).2 h)]
    have hterm : ∀ j : Fin p,
        Complex.exp (2 * Real.pi * Complex.I * (elem (e u).1 (e u).2 j : ℂ) / (p ^ n : ℕ)) =
          primRootExp (p ^ n) ^ (e u).1.val *
            (primRootExp (p ^ n) ^ (p ^ (n - 1))) ^ j.val := fun j ↦ by
      rw [cexp_int_eq_primRootExp_pow_val (p ^ n),
        (Finset.mem_filter.mp (helem_mem (e u).1 (e u).2 j)).2, pow_add, mul_comm j.val _, pow_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    have hζp : IsPrimitiveRoot (primRootExp (p ^ n) ^ (p ^ (n - 1))) p := by
      have hζ : IsPrimitiveRoot (primRootExp (p ^ n)) (p ^ n) := by
        rw [primRootExp_def]; exact Complex.isPrimitiveRoot_exp (p ^ n) (pow_ne_zero n hp.ne_zero)
      exact hζ.pow (pow_pos hp.pos n) (by rw [← pow_succ, Nat.sub_add_cancel hn])
    rw [Fin.sum_univ_eq_sum_range, hζp.geom_sum_eq_zero hp.one_lt, mul_zero]
  · intro u x hx y hy hxy
    simp only [P, piece, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨j₁, rfl⟩ := hx; obtain ⟨j₂, rfl⟩ := hy
    have hj_ne : j₁ ≠ j₂ := fun h ↦ hxy (by rw [h])
    have hv1 := (Finset.mem_filter.mp (helem_mem (e u).1 (e u).2 j₁)).2
    have hv2 := (Finset.mem_filter.mp (helem_mem (e u).1 (e u).2 j₂)).2
    refine ⟨?_, ?_⟩
    · rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      have hcast_eq : ∀ z : ℤ,
          (z : ZMod (p ^ (n - 1))) = ((z : ZMod (p ^ n)).val : ZMod (p ^ (n - 1))) := fun z ↦ by
        rw [ZMod.natCast_val_eq_castHom (pow_dvd_pow p (Nat.sub_le n 1)), map_intCast]
      rw [hcast_eq, hcast_eq, hv1, hv2, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, mul_zero, mul_zero]
    · intro hdvd_pn
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero] at hdvd_pn
      have hv_eq := congrArg ZMod.val hdvd_pn
      rw [hv1, hv2] at hv_eq
      exact hj_ne (Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _)
        (Nat.add_left_cancel hv_eq)))

end RootRelations

section DigitSeq

private lemma sum_div_pow_mod_mul_pow_lt {p : ℕ} :
    ∀ (n m : ℕ), m < p ^ n → ∑ i : Fin n, ((m / p ^ (i : ℕ)) % p) * p ^ (i : ℕ) = m := by
  intro n; induction n with
  | zero => intro m hm; simp [Nat.lt_one_iff.mp hm]
  | succ n ih =>
    intro m hm
    rw [Fin.sum_univ_succ]
    have hdiv_lt : m / p < p ^ n := Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← pow_succ])
    have hstep : ∑ i : Fin n, ((m / p ^ ((i : ℕ) + 1)) % p) * p ^ ((i : ℕ) + 1) =
        (∑ i : Fin n, (((m / p) / p ^ (i : ℕ)) % p) * p ^ (i : ℕ)) * p := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]; ring
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    rw [hstep, ih (m / p) hdiv_lt, mul_comm, Nat.mod_add_div]

private lemma sum_mul_pow_lt {p : ℕ} :
    ∀ (n : ℕ) (t : Fin n → Fin p), ∑ i : Fin n, (t i : ℕ) * p ^ (i : ℕ) < p ^ n := by
  intro n; induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro t; rw [Fin.sum_univ_castSucc]
    calc ∑ i : Fin n, (t i.castSucc : ℕ) * p ^ (i : ℕ) + (t (Fin.last n) : ℕ) * p ^ n
        < p ^ n + (t (Fin.last n) : ℕ) * p ^ n :=
          Nat.add_lt_add_right (ih fun i ↦ t i.castSucc) _
      _ = ((t (Fin.last n) : ℕ) + 1) * p ^ n := by ring
      _ ≤ p * p ^ n := Nat.mul_le_mul_right _ (t (Fin.last n)).isLt
      _ = p ^ (n + 1) := (pow_succ' p n).symm

private lemma div_pow_mod_sum_mul_pow {p : ℕ} (hp : 0 < p) :
    ∀ (k n : ℕ) (hk : k < n) (t : Fin n → Fin p),
      ((∑ i : Fin n, (t i : ℕ) * p ^ (i : ℕ)) / p ^ k) % p = (t ⟨k, hk⟩ : ℕ) := by
  intro k; induction k with
  | zero =>
    intro n hk t; cases n with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ n =>
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
      have hfac : ∑ i : Fin n, (t i.succ : ℕ) * p ^ ((i : ℕ) + 1) =
          (∑ i : Fin n, (t i.succ : ℕ) * p ^ (i : ℕ)) * p := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
      rw [hfac, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (t 0).isLt]; rfl
  | succ k ih =>
    intro n hk t; cases n with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ n =>
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      have hfac : ∑ i : Fin n, (t i.succ : ℕ) * p ^ ((i : ℕ) + 1) =
          (∑ i : Fin n, (t i.succ : ℕ) * p ^ (i : ℕ)) * p := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ]; ring
      rw [hfac, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hp,
        Nat.div_eq_of_lt (t 0).isLt, zero_add]
      exact ih n (Nat.lt_of_succ_lt_succ hk) fun i ↦ t i.succ

/-- Reconstructing `c : ZMod (p ^ n)` from its base-`p` digit sequence recovers `c`. -/
@[simp]
theorem ofDigitSeq_toDigitSeq {p n : ℕ} [NeZero p] (c : ZMod (p ^ n)) :
    ofDigitSeq p n (toDigitSeq p n c) = c := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (NeZero.ne p)⟩
  rw [ofDigitSeq_apply]; simp_rw [toDigitSeq_apply]
  rw [sum_div_pow_mod_mul_pow_lt n c.val (ZMod.val_lt c), ZMod.natCast_zmod_val]

/-- Extracting the base-`p` digit sequence of `ofDigitSeq p n t` recovers `t`. -/
@[simp]
theorem toDigitSeq_ofDigitSeq {p n : ℕ} [NeZero p] (t : Fin n → Fin p) :
    toDigitSeq p n (ofDigitSeq p n t) = t := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n (NeZero.ne p)⟩
  ext k
  rw [toDigitSeq_apply, ofDigitSeq_apply, ZMod.val_natCast_of_lt (sum_mul_pow_lt n t)]
  exact div_pow_mod_sum_mul_pow (NeZero.pos p) k.val n k.isLt t

/-- Base-`p` digit bijection `ZMod (p ^ n) ≃ (Fin n → Fin p)` from Section 2.4. -/
@[expose] def digitSeqEquiv (p n : ℕ) [NeZero p] : ZMod (p ^ n) ≃ (Fin n → Fin p) where
  toFun := toDigitSeq p n
  invFun := ofDigitSeq p n
  left_inv := ofDigitSeq_toDigitSeq
  right_inv := toDigitSeq_ofDigitSeq

@[simp]
theorem digitSeqEquiv_apply {p n : ℕ} [NeZero p] (c : ZMod (p ^ n)) :
    digitSeqEquiv p n c = toDigitSeq p n c := rfl

@[simp]
theorem digitSeqEquiv_symm_apply {p n : ℕ} [NeZero p] (t : Fin n → Fin p) :
    (digitSeqEquiv p n).symm t = ofDigitSeq p n t := rfl

/-- For prime `p`, the primary array coordinate in `ZMod (p ^ n)` equals `x.val`. -/
theorem arrayCoord_prime_pow {p n : ℕ} (hp : p.Prime) (x : ZMod (p ^ n)) :
    ZMod.arrayCoord x p = x.val := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hfac : (p ^ n).factorization p = n := by rw [hp.factorization_pow, Finsupp.single_eq_same]
  have hcof : ZMod.primeCofactor (p ^ n) p = 1 := by
    rw [ZMod.primeCofactor_def, hfac, Nat.div_self (pow_pos hp.pos n)]
  have hlt : ZMod.arrayCoord x p < p ^ n := by have h := ZMod.arrayCoord_lt x p; rwa [hfac] at h
  have hmod := ZMod.arrayCoord_mul_primeCofactor_modEq x p
  rw [hcof, mul_one, hfac, Nat.ModEq, Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (ZMod.val_lt x)] at hmod
  exact hmod

/-- For prime `p` and `i < n`, `ZMod.arrayDigit x p i` matches `toDigitSeq p n x ⟨i, hi⟩`. -/
theorem arrayDigit_prime_pow {p n : ℕ} [NeZero p] (hp : p.Prime) (x : ZMod (p ^ n))
    {i : ℕ} (hi : i < n) :
    ZMod.arrayDigit x p i = (toDigitSeq p n x ⟨i, hi⟩ : ℕ) := by
  rw [ZMod.arrayDigit_def, arrayCoord_prime_pow hp x, toDigitSeq_apply]

end DigitSeq

section TreeAPI

private lemma natCast_val_natCast_zmod_pow {p γ k m : ℕ} (hp : 0 < p) (hγk : γ ≤ k)
    (v : ZMod (p ^ m)) :
    ((v.val : ZMod (p ^ k)).val : ZMod (p ^ γ)) = (v.val : ZMod (p ^ γ)) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne'⟩
  have : NeZero (p ^ γ) := ⟨pow_ne_zero γ hp.ne'⟩
  rw [ZMod.val_natCast, ← ZMod.natCast_mod, Nat.mod_mod_of_dvd v.val (pow_dvd_pow p hγk),
    ZMod.natCast_mod]

/-- Any singleton `{x} ⊆ ZMod (p ^ n)` is `p`-homogeneous with empty branched level set `∅`. -/
theorem isPHomogeneousWith_singleton {p n : ℕ} (x : ZMod (p ^ n)) :
    IsPHomogeneousWith p n {x} ∅ := by
  rw [isPHomogeneousWith_iff]
  refine ⟨Finset.singleton_nonempty x, Finset.empty_subset _, fun i _ u hu ↦ ?_⟩
  rcases mem_levelModSet_iff.mp hu with ⟨c, hc, rfl⟩
  rw [Finset.mem_singleton.mp hc]
  have hlev : levelModSet p n {x} (i + 1) = {(x.val : ZMod (p ^ (i + 1)))} := by
    rw [levelModSet_def, Finset.image_singleton]
  have hval : ((x.val : ZMod (p ^ (i + 1))).val : ZMod (p ^ i)) = (x.val : ZMod (p ^ i)) := by
    by_cases hp : p = 0
    · subst hp; rw [zero_pow (Nat.succ_ne_zero i)]
      exact congrArg (Nat.cast : ℕ → ZMod (0 ^ i)) (Int.natAbs_natCast x.val)
    · exact natCast_val_natCast_zmod_pow (Nat.pos_of_ne_zero hp) (Nat.le_succ i) x
  rw [descendantCount_def, hlev, Finset.filter_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd hval h), Finset.card_singleton]
  simp

/-- Every 1-element subset of `ZMod (p ^ n)` is `p`-homogeneous with empty branched level set `∅`.
-/
theorem isPHomogeneousWith_of_card_eq_one {p n : ℕ} {C : Finset (ZMod (p ^ n))}
    (hC : C.card = 1) : IsPHomogeneousWith p n C ∅ := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hC
  exact isPHomogeneousWith_singleton x

private lemma levelModSet_proj_mem {p n γ k : ℕ} (hp : 0 < p) (hγk : γ ≤ k)
    {C : Finset (ZMod (p ^ n))} {v : ZMod (p ^ k)} (hv : v ∈ levelModSet p n C k) :
    (v.val : ZMod (p ^ γ)) ∈ levelModSet p n C γ := by
  rw [mem_levelModSet_iff] at hv ⊢
  rcases hv with ⟨c, hc, rfl⟩
  exact ⟨c, hc, (natCast_val_natCast_zmod_pow hp hγk c).symm⟩

private lemma levelModSet_self {p n : ℕ} [NeZero (p ^ n)] (C : Finset (ZMod (p ^ n))) :
    levelModSet p n C n = C := by
  ext x; simp only [mem_levelModSet_iff, ZMod.natCast_zmod_val, exists_eq_right]

private lemma plane_eq_filter_val_cast {p n γ : ℕ} [NeZero (p ^ n)] (hγ : γ ≤ n)
    (c : ZMod (p ^ n)) :
    ZMod.plane p γ c =
      Finset.univ.filter fun a : ZMod (p ^ n) ↦
        (a.val : ZMod (p ^ γ)) = (c.val : ZMod (p ^ γ)) := by
  have hdiv : p ^ γ ∣ p ^ n := pow_dvd_pow p hγ
  rw [ZMod.plane_def, ZMod.grid_eq_filter_castHom c hdiv]
  ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.natCast_val_eq_castHom hdiv]

private lemma card_lifts_zmod_pow {p i : ℕ} (hp : 0 < p) [NeZero (p ^ i)]
    [NeZero (p ^ (i + 1))] (u : ZMod (p ^ i)) :
    (Finset.univ.filter fun v : ZMod (p ^ (i + 1)) ↦ (v.val : ZMod (p ^ i)) = u).card = p := by
  have hlt : ∀ j < p, u.val + j * p ^ i < p ^ (i + 1) := fun j hj ↦ by
    calc u.val + j * p ^ i < p ^ i + j * p ^ i := Nat.add_lt_add_right (ZMod.val_lt u) _
      _ = (j + 1) * p ^ i := by ring
      _ ≤ p * p ^ i := Nat.mul_le_mul_right _ hj
      _ = p ^ (i + 1) := (pow_succ' p i).symm
  refine (Finset.card_bij
    (fun j _ ↦ ((u.val + j * p ^ i : ℕ) : ZMod (p ^ (i + 1)))) ?_ ?_ ?_).symm.trans
    (Finset.card_range p)
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt (hlt j (Finset.mem_range.mp hj)), Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero]
  · intro j₁ hj₁ j₂ hj₂ heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt j₁ (Finset.mem_range.mp hj₁)),
      ZMod.val_natCast_of_lt (hlt j₂ (Finset.mem_range.mp hj₂))] at hv
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp i) (Nat.add_left_cancel hv)
  · intro v hv
    have huv : v.val % p ^ i = u.val := by
      have hc := congrArg ZMod.val (Finset.mem_filter.mp hv).2
      rwa [ZMod.val_natCast] at hc
    have hdiv : v.val / p ^ i < p :=
      Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact ZMod.val_lt v)
    refine ⟨v.val / p ^ i, Finset.mem_range.mpr hdiv, ?_⟩
    have hsum : u.val + (v.val / p ^ i) * p ^ i = v.val := by
      rw [← huv, add_comm, mul_comm, Nat.div_add_mod]
    rw [hsum, ZMod.natCast_zmod_val]

/-- For a `p`-homogeneous set `C` with branched level set `I`, each nonempty level-`γ` slice
`C ∩ ZMod.plane p γ c` (`γ ≤ n`) has cardinality `p ^ (I.filter (γ ≤ ·)).card`. -/
theorem IsPHomogeneousWith.card_inter_plane {p n γ : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    {C : Finset (ZMod (p ^ n))} {I : Finset ℕ} (hC : IsPHomogeneousWith p n C I)
    (hγ : γ ≤ n) {c : ZMod (p ^ n)} (hc : (c.val : ZMod (p ^ γ)) ∈ levelModSet p n C γ) :
    (C ∩ ZMod.plane p γ c).card = p ^ (I.filter (γ ≤ ·)).card := by
  have : NeZero (p ^ γ) := ⟨pow_ne_zero γ hp.ne_zero⟩
  rcases isPHomogeneousWith_iff.mp hC with ⟨_, hI_sub, hdesc⟩
  let G : ∀ k : ℕ, Finset (ZMod (p ^ k)) := fun k ↦
    (levelModSet p n C k).filter fun v : ZMod (p ^ k) ↦
      (v.val : ZMod (p ^ γ)) = (c.val : ZMod (p ^ γ))
  have hG_gamma : (G γ).card = 1 := by
    have heq : G γ = {(c.val : ZMod (p ^ γ))} := by
      ext v; simp only [G, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hv⟩ ↦ by simpa [ZMod.natCast_zmod_val] using hv,
        fun hv ↦ ⟨hv ▸ hc, by rw [hv, ZMod.natCast_zmod_val]⟩⟩
    rw [heq, Finset.card_singleton]
  have hG_step : ∀ m : ℕ, γ + m < n →
      (G (γ + m + 1)).card = (G (γ + m)).card * (if γ + m ∈ I then p else 1) := by
    intro m hm
    let k := γ + m
    have hγk : γ ≤ k := Nat.le_add_right γ m
    let fib : ZMod (p ^ k) → Finset (ZMod (p ^ (k + 1))) := fun u ↦
      (levelModSet p n C (k + 1)).filter fun v ↦ (v.val : ZMod (p ^ k)) = u
    have hfib_card : ∀ u ∈ G k, (fib u).card = if k ∈ I then p else 1 := fun u hu ↦ by
      simpa [descendantCount_def, fib] using
        hdesc k (Finset.mem_range.mpr hm) u (Finset.mem_filter.mp hu).1
    have hG_biUnion : G (k + 1) = (G k).biUnion fib := by
      ext v; simp only [G, fib, Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun ⟨hv_lev, hv_eq⟩ ↦ ?_, fun ⟨u, ⟨_, hu_eq⟩, hv_lev, hv_u⟩ ↦ ⟨hv_lev, ?_⟩⟩
      · refine ⟨(v.val : ZMod (p ^ k)), ⟨levelModSet_proj_mem hp.pos (Nat.le_succ k) hv_lev, ?_⟩,
          hv_lev, rfl⟩
        rwa [natCast_val_natCast_zmod_pow hp.pos hγk v]
      · rw [← natCast_val_natCast_zmod_pow hp.pos hγk v, hv_u, hu_eq]
    have hfib_disj : Set.PairwiseDisjoint (G k : Set (ZMod (p ^ k))) fib := fun u₁ _ u₂ _ hne ↦
      Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
        hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
    rw [hG_biUnion, Finset.card_biUnion hfib_disj]
    calc ∑ u ∈ G k, (fib u).card
        = ∑ _u ∈ G k, (if k ∈ I then p else 1) := Finset.sum_congr rfl hfib_card
      _ = (G k).card * (if k ∈ I then p else 1) := by simp
  have hG_eq : ∀ m : ℕ, γ + m ≤ n →
      (G (γ + m)).card = p ^ ((I.filter (γ ≤ ·)).filter (· < γ + m)).card := by
    intro m; induction m with
    | zero =>
      intro _
      have hemp : (I.filter (γ ≤ ·)).filter (· < γ) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; lia
      rw [Nat.add_zero, hemp, Finset.card_empty, pow_zero, hG_gamma]
    | succ m ih =>
      intro hm
      have hm_lt : γ + m < n := Nat.lt_of_succ_le hm
      rw [← add_assoc, hG_step m hm_lt, ih hm_lt.le]
      by_cases hmem : γ + m ∈ I
      · have hsplit : (I.filter (γ ≤ ·)).filter (· < γ + m + 1) =
            insert (γ + m) ((I.filter (γ ≤ ·)).filter (· < γ + m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert]; lia
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), hsplit,
          Finset.card_insert_of_notMem (by simp), pow_succ]
      · have hsplit : (I.filter (γ ≤ ·)).filter (· < γ + m + 1) =
            (I.filter (γ ≤ ·)).filter (· < γ + m) := by
          ext j; simp only [Finset.mem_filter]
          refine ⟨fun ⟨⟨hjI, hj1⟩, hj2⟩ ↦ ⟨⟨hjI, hj1⟩, ?_⟩,
            fun ⟨⟨hjI, hj1⟩, hj2⟩ ↦ ⟨⟨hjI, hj1⟩, Nat.lt_succ_of_lt hj2⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hlt | rfl
          · exact hlt
          · exact absurd hjI hmem
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), hsplit, mul_one]
  have hGn := hG_eq (n - γ) (by lia)
  rw [Nat.add_sub_cancel' hγ] at hGn
  have hG_inter : G n = C ∩ ZMod.plane p γ c := by
    rw [plane_eq_filter_val_cast hγ c]; ext a
    simp only [G, levelModSet_self C, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ,
      true_and]
  have hfilt_eq : (I.filter (γ ≤ ·)).filter (· < n) = I.filter (γ ≤ ·) := by
    ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hj ↦ Finset.mem_range.mp (hI_sub hj.1)
  rw [← hG_inter, hGn, hfilt_eq]

/-- A `p`-homogeneous subset `C` with branched level set `I` has cardinality `p ^ I.card`. -/
theorem IsPHomogeneousWith.card {p n : ℕ} (hp : p.Prime) {C : Finset (ZMod (p ^ n))}
    {I : Finset ℕ} (hC : IsPHomogeneousWith p n C I) : C.card = p ^ I.card := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  obtain ⟨c, hc⟩ := (isPHomogeneousWith_iff.mp hC).1
  have hplane := hC.card_inter_plane hp (Nat.zero_le n) (mem_levelModSet_iff.mpr ⟨c, hc, rfl⟩)
  rw [ZMod.plane_zero, Finset.inter_univ] at hplane
  simpa using hplane

/-- Cyclotomic divisibility characterization for `p`-homogeneous sets: for `i < n`,
`Φ_{p^(i+1)}(X) ∣ setMaskPoly C ↔ i ∈ I`. -/
theorem IsPHomogeneousWith.cyclotomic_dvd_iff {p n : ℕ} (hp : p.Prime)
    {C : Finset (ZMod (p ^ n))} {I : Finset ℕ} (hC : IsPHomogeneousWith p n C I)
    {i : ℕ} (hi : i < n) :
    Polynomial.cyclotomic (p ^ (i + 1)) ℤ ∣ ZMod.setMaskPoly C ↔ i ∈ I := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : NeZero (p ^ i) := ⟨pow_ne_zero i hp.ne_zero⟩
  have : NeZero (p ^ (i + 1)) := ⟨pow_ne_zero (i + 1) hp.ne_zero⟩
  rw [ZMod.cyclotomic_prime_pow_dvd_setMaskPoly_iff (α := i + 1) hp (by lia)
    (pow_dvd_pow p (by lia)) C, Nat.add_sub_cancel]
  rcases isPHomogeneousWith_iff.mp hC with ⟨⟨c₀, hc₀⟩, _, hdesc⟩
  refine ⟨fun hforall ↦ ?_, fun hi_mem x ↦ ?_⟩
  · have heq := hforall c₀
    rw [hC.card_inter_plane hp (Nat.succ_le_of_lt hi) (mem_levelModSet_iff.mpr ⟨c₀, hc₀, rfl⟩),
      hC.card_inter_plane hp hi.le (mem_levelModSet_iff.mpr ⟨c₀, hc₀, rfl⟩), ← pow_succ'] at heq
    have hcard_eq := Nat.pow_right_injective hp.one_lt heq
    by_contra hi_not
    have hfilt : I.filter (i ≤ ·) = I.filter (i + 1 ≤ ·) := by
      ext j; simp only [Finset.mem_filter]
      refine ⟨fun ⟨hjI, hj⟩ ↦ ⟨hjI, ?_⟩, fun ⟨hjI, hj⟩ ↦ ⟨hjI, by lia⟩⟩
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact absurd hjI hi_not
      · exact hlt
    rw [hfilt] at hcard_eq; lia
  · by_cases hmem : (x.val : ZMod (p ^ i)) ∈ levelModSet p n C i
    · have hdesc_u := hdesc i (Finset.mem_range.mpr hi) (x.val : ZMod (p ^ i)) hmem
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi_mem h), descendantCount_def] at hdesc_u
      let S := (levelModSet p n C (i + 1)).filter fun v ↦
        (v.val : ZMod (p ^ i)) = (x.val : ZMod (p ^ i))
      have hSU : S = Finset.univ.filter fun v : ZMod (p ^ (i + 1)) ↦
          (v.val : ZMod (p ^ i)) = (x.val : ZMod (p ^ i)) :=
        Finset.eq_of_subset_of_card_le
          (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
          (by rw [hdesc_u, card_lifts_zmod_pow hp.pos])
      have hx1_lev : (x.val : ZMod (p ^ (i + 1))) ∈ levelModSet p n C (i + 1) := by
        have hx1_mem : (x.val : ZMod (p ^ (i + 1))) ∈ S := by
          rw [hSU]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            natCast_val_natCast_zmod_pow hp.pos (Nat.le_succ i) x⟩
        exact (Finset.mem_filter.mp hx1_mem).1
      rw [hC.card_inter_plane hp (Nat.succ_le_of_lt hi) hx1_lev,
        hC.card_inter_plane hp hi.le hmem, ← pow_succ']
      congr 1
      have hfilt : I.filter (i ≤ ·) = insert i (I.filter (i + 1 ≤ ·)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hjI, hj⟩ ↦ by rcases eq_or_lt_of_le hj with rfl | hlt <;> [left; right] <;>
          simp_all, fun h ↦ by rcases h with rfl | ⟨hjI, hj⟩ <;> [exact ⟨hi_mem, le_rfl⟩;
          exact ⟨hjI, by lia⟩]⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp)]
    · have h_empty : ∀ k ≤ n, (x.val : ZMod (p ^ k)) ∉ levelModSet p n C k →
          C ∩ ZMod.plane p k x = ∅ := fun k hk hnk ↦ by
        rw [plane_eq_filter_val_cast hk x, Finset.eq_empty_iff_forall_notMem]
        intro a ha; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact hnk (mem_levelModSet_iff.mpr ⟨a, ha.1, ha.2⟩)
      have hx1_not : (x.val : ZMod (p ^ (i + 1))) ∉ levelModSet p n C (i + 1) := by
        intro hx1
        have hp' := levelModSet_proj_mem hp.pos (Nat.le_succ i) hx1
        rw [natCast_val_natCast_zmod_pow hp.pos (Nat.le_succ i)] at hp'
        exact hmem hp'
      rw [h_empty i hi.le hmem, h_empty (i + 1) (Nat.succ_le_of_lt hi) hx1_not,
        Finset.card_empty, mul_zero]

/-- If `C` is `p`-homogeneous with branched level set `I`, then `Φ_{p^(i+1)}(X) ∣ setMaskPoly C`
for all `i ∈ I`. -/
theorem IsPHomogeneousWith.cyclotomic_dvd {p n : ℕ} (hp : p.Prime)
    {C : Finset (ZMod (p ^ n))} {I : Finset ℕ} (hC : IsPHomogeneousWith p n C I)
    {i : ℕ} (hi : i ∈ I) :
    Polynomial.cyclotomic (p ^ (i + 1)) ℤ ∣ ZMod.setMaskPoly C :=
  (hC.cyclotomic_dvd_iff hp (Finset.mem_range.mp ((isPHomogeneousWith_iff.mp hC).2.1 hi))).mpr hi

/-- Uniqueness of the branched level set `I` when `1 < p`. -/
theorem IsPHomogeneousWith.unique_set {p n : ℕ} (hp : 1 < p) {C : Finset (ZMod (p ^ n))}
    {I₁ I₂ : Finset ℕ} (h₁ : IsPHomogeneousWith p n C I₁) (h₂ : IsPHomogeneousWith p n C I₂) :
    I₁ = I₂ := by
  have hmem_iff : ∀ (J : Finset ℕ), IsPHomogeneousWith p n C J → ∀ i ∈ Finset.range n,
      (i ∈ J ↔ ∃ u ∈ levelModSet p n C i, descendantCount p n i C u = p) := fun J hJ i hi ↦ by
    rcases isPHomogeneousWith_iff.mp hJ with ⟨⟨c, hc⟩, _, hdesc⟩
    refine ⟨fun hiJ ↦ ⟨(c.val : ZMod (p ^ i)), mem_levelModSet_iff.mpr ⟨c, hc, rfl⟩, ?_⟩,
      fun ⟨u, hu, hdp⟩ ↦ ?_⟩
    · rw [hdesc i hi _ (mem_levelModSet_iff.mpr ⟨c, hc, rfl⟩),
        ite_eq_left_iff.mpr (fun h ↦ absurd hiJ h)]
    · by_contra hiJ
      have hd := hdesc i hi u hu
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hiJ)] at hd
      exact hp.ne' (hdp.symm.trans hd)
  ext i
  exact ⟨fun hi ↦ (hmem_iff I₂ h₂ i ((isPHomogeneousWith_iff.mp h₁).2.1 hi)).mpr
      ((hmem_iff I₁ h₁ i ((isPHomogeneousWith_iff.mp h₁).2.1 hi)).mp hi),
    fun hi ↦ (hmem_iff I₁ h₁ i ((isPHomogeneousWith_iff.mp h₂).2.1 hi)).mpr
      ((hmem_iff I₂ h₂ i ((isPHomogeneousWith_iff.mp h₂).2.1 hi)).mp hi)⟩

end TreeAPI

section WeightDivisibility

private lemma plane_eq_biUnion_succ {p n γ : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    (x : ZMod (p ^ n)) :
    ZMod.plane p γ x =
      (Finset.range p).biUnion fun j ↦
        ZMod.plane p (γ + 1) (x + ((j * p ^ γ : ℕ) : ZMod (p ^ n))) := by
  ext a; simp only [Finset.mem_biUnion, Finset.mem_range, ZMod.mem_plane_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨j, _, y, hy⟩ ↦ ?_⟩
  · refine ⟨y.val % p, Nat.mod_lt _ hp.pos, (y.val / p : ZMod (p ^ n)), ?_⟩
    have hy_decomp : y = ((y.val % p : ℕ) : ZMod (p ^ n)) +
        (p : ZMod (p ^ n)) * ((y.val / p : ℕ) : ZMod (p ^ n)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val p]
      push_cast; rfl
    rw [hy]; nth_rw 1 [hy_decomp]; push_cast; rw [pow_succ']; ring
  · refine ⟨(j : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * y, ?_⟩
    rw [hy]; push_cast; rw [pow_succ']; ring

private lemma pairwiseDisjoint_plane_succ {p n γ : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    (hγ : γ < n) (x : ZMod (p ^ n)) :
    Set.PairwiseDisjoint (Finset.range p : Set ℕ) fun j ↦
      ZMod.plane p (γ + 1) (x + ((j * p ^ γ : ℕ) : ZMod (p ^ n))) := by
  have : NeZero (p ^ (γ + 1)) := ⟨pow_ne_zero (γ + 1) hp.ne_zero⟩
  have hdiv_g1 : p ^ (γ + 1) ∣ p ^ n := pow_dvd_pow p (Nat.succ_le_of_lt hγ)
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
  rw [Function.onFun, Finset.disjoint_left]
  intro a ha₁ ha₂
  rw [ZMod.plane_def, ZMod.mem_grid_iff_mod_eq hdiv_g1] at ha₁ ha₂
  have hcast : ((j₁ * p ^ γ : ℕ) : ZMod (p ^ (γ + 1))) =
      ((j₂ * p ^ γ : ℕ) : ZMod (p ^ (γ + 1))) := by
    have hz : ((x + ((j₁ * p ^ γ : ℕ) : ZMod (p ^ n))).val : ZMod (p ^ (γ + 1))) =
        ((x + ((j₂ * p ^ γ : ℕ) : ZMod (p ^ n))).val : ZMod (p ^ (γ + 1))) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha₁.symm.trans ha₂)
    rw [ZMod.natCast_val_eq_castHom hdiv_g1, ZMod.natCast_val_eq_castHom hdiv_g1,
      map_add, map_add, map_natCast, map_natCast] at hz
    exact add_left_cancel hz
  have hv := congrArg ZMod.val hcast
  have hlt : ∀ j < p, j * p ^ γ < p ^ (γ + 1) := fun j hj ↦ by
    calc j * p ^ γ < p * p ^ γ := Nat.mul_lt_mul_of_pos_right hj (pow_pos hp.pos γ)
      _ = p ^ (γ + 1) := (pow_succ' p γ).symm
  rw [ZMod.val_natCast_of_lt (hlt j₁ hj₁), ZMod.val_natCast_of_lt (hlt j₂ hj₂)] at hv
  exact hne (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos γ) hv)

/-- Shared weight divisibility lemma: for any weight `w : ZMod (p ^ n) → ℤ`, prime `p`, and
`S ⊆ Finset.Icc 1 n` such that `Φ_{p^α} ∣ maskPoly w` for all `α ∈ S`, every level-`γ` plane
sum (`γ ≤ n`) is divisible by `(p : ℤ) ^ (S.filter (γ < ·)).card`. -/
theorem pow_card_filter_dvd_sum_plane {p n : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    (w : ZMod (p ^ n) → ℤ) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (hdvd : ∀ α ∈ S, Polynomial.cyclotomic (p ^ α) ℤ ∣ ZMod.maskPoly w) :
    ∀ γ ≤ n, ∀ x : ZMod (p ^ n),
      (p : ℤ) ^ (S.filter (γ < ·)).card ∣ ∑ a ∈ ZMod.plane p γ x, w a := by
  have hstep : ∀ m ≤ n, ∀ x : ZMod (p ^ n),
      (p : ℤ) ^ (S.filter (n - m < ·)).card ∣ ∑ a ∈ ZMod.plane p (n - m) x, w a := by
    intro m; induction m with
    | zero =>
      intro _ x
      have hemp : S.filter (n - 0 < ·) = ∅ := by
        ext α; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro hmem; have := (Finset.mem_Icc.mp (hS hmem.1)).2; lia
      rw [hemp, Finset.card_empty, pow_zero]; exact one_dvd _
    | succ m ih =>
      intro hm x
      have hm_le : m ≤ n := Nat.le_of_succ_le hm
      let γ := n - (m + 1)
      have hγ_lt : γ < n := by lia
      have hγ_succ : γ + 1 = n - m := by lia
      by_cases hmem : γ + 1 ∈ S
      · have hfilt : S.filter (γ < ·) = insert (γ + 1) (S.filter (γ + 1 < ·)) := by
          ext α; simp only [Finset.mem_filter, Finset.mem_insert]; lia
        rw [hfilt, Finset.card_insert_of_notMem (by simp), pow_succ']
        have hcyc := (ZMod.cyclotomic_prime_pow_dvd_maskPoly_iff (α := γ + 1) hp (by lia)
          (pow_dvd_pow p (by lia)) w).mp (hdvd (γ + 1) hmem) x
        rw [Nat.add_sub_cancel] at hcyc
        rw [← hcyc]
        have hih := ih hm_le x; rw [← hγ_succ] at hih
        exact mul_dvd_mul_left (p : ℤ) hih
      · have hfilt : S.filter (γ < ·) = S.filter (γ + 1 < ·) := by
          ext α; simp only [Finset.mem_filter]
          refine ⟨fun ⟨hα, hgt⟩ ↦ ⟨hα, ?_⟩, fun ⟨hα, hlt⟩ ↦ ⟨hα, by lia⟩⟩
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with h_eq | hlt
          · rw [← h_eq] at hα; exact absurd hα hmem
          · exact hlt
        change (p : ℤ) ^ (S.filter (γ < ·)).card ∣ ∑ a ∈ ZMod.plane p γ x, w a
        rw [hfilt, plane_eq_biUnion_succ hp x,
          Finset.sum_biUnion (pairwiseDisjoint_plane_succ hp hγ_lt x)]
        refine Finset.dvd_sum fun j _ ↦ ?_
        have hih := ih hm_le (x + ((j * p ^ γ : ℕ) : ZMod (p ^ n)))
        rwa [← hγ_succ] at hih
  intro γ hγ x
  have hres := hstep (n - γ) (Nat.sub_le n γ) x
  rwa [Nat.sub_sub_self hγ] at hres

/-- Total weight divisibility corollary: under the hypotheses of
`pow_card_filter_dvd_sum_plane`, `(p : ℤ) ^ S.card ∣ ∑ a : ZMod (p ^ n), w a`. -/
theorem pow_card_dvd_sum_of_cyclotomic_dvd {p n : ℕ} [NeZero (p ^ n)] (hp : p.Prime)
    (w : ZMod (p ^ n) → ℤ) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (hdvd : ∀ α ∈ S, Polynomial.cyclotomic (p ^ α) ℤ ∣ ZMod.maskPoly w) :
    (p : ℤ) ^ S.card ∣ ∑ a : ZMod (p ^ n), w a := by
  have h0 := pow_card_filter_dvd_sum_plane hp w hS hdvd 0 (Nat.zero_le n) 0
  have hfilt : S.filter (0 < ·) = S := by
    ext α; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hα ↦ (Finset.mem_Icc.mp (hS hα)).1
  rwa [hfilt, ZMod.plane_zero] at h0

end WeightDivisibility

end Papers.arxiv_2411_02696
