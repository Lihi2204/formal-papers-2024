module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Billiards, Checkers, and
   Quadratic Reciprocity", arXiv:2401.17135, https://arxiv.org/abs/2401.17135. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/-!
# Euler's Criterion (Section 2 of Wästlund, arXiv:2401.17135v1)

This module formalizes Section 2 of Johan Wästlund's paper *Billiards, Checkers, and Quadratic
Reciprocity* (`arXiv:2401.17135v1`), presenting both proofs of Euler's criterion under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2401_17135.euler_criterion_poly_proof`: Wästlund's first proof using Fermat's
  little theorem and counting the roots of $X^{(p-1)/2} - 1$ over $\mathbb{Z}/p\mathbb{Z}$.
* `Papers.arxiv_2401_17135.euler_criterion_pairing_proof`: the Hardy–Wright pairing proof using
  the involution $x \mapsto a x^{-1}$ on $(\mathbb{Z}/p\mathbb{Z})^\times$ and specializing $a = 1$.
* `Papers.arxiv_2401_17135.euler_criterion_legendreSym`: full Legendre symbol congruence
  $a^{(p-1)/2} \equiv (a/p) \pmod p$ for all $a \in \mathbb{Z}$.
* `Papers.arxiv_2401_17135.euler_criterion_witness_seven_two`,
  `Papers.arxiv_2401_17135.euler_criterion_witness_seven_five`: concrete witnesses for
  $p = 7, a = 2$ (quadratic residue) and $p = 7, a = 5$ (non-residue).

## Source correspondence

* `main.tex` (`arXiv:2401.17135v1`), Section 2 and Lemma 1: `euler_criterion_poly_proof`,
  `euler_criterion_pairing_proof`, `euler_criterion_legendreSym`.
-/

public section

namespace Papers.arxiv_2401_17135

private lemma pow_half_sub_one_eq_one_of_isSquare {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {x : ZMod p} (hx0 : x ≠ 0) (hx : IsSquare x) : x ^ ((p - 1) / 2) = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp)
  have hdiv : 2 * ((p - 1) / 2) = p - 1 := by
    have hp_div : 2 * (p / 2) = p - 1 := Nat.two_mul_odd_div_two hp_odd
    have h_eq : (p - 1) / 2 = p / 2 := by omega
    rw [h_eq, hp_div]
  rcases hx with ⟨b, rfl⟩
  have hb : b ≠ 0 := by
    intro hb0
    apply hx0
    simp [hb0]
  calc
    (b * b) ^ ((p - 1) / 2) = (b ^ 2) ^ ((p - 1) / 2) := by rw [sq]
    _ = b ^ (2 * ((p - 1) / 2)) := by rw [← pow_mul]
    _ = b ^ (p - 1) := by rw [hdiv]
    _ = 1 := ZMod.pow_card_sub_one_eq_one hb

/-- Euler's criterion for nonzero residues modulo an odd prime `p`, proved by counting the roots
of `X ^ ((p - 1) / 2) - 1` over `ZMod p` against the `(p - 1) / 2` nonzero squares. -/
theorem euler_criterion_poly_proof (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) :
    (a : ZMod p) ^ ((p - 1) / 2) = if IsSquare (a : ZMod p) then 1 else -1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp)
  have hdiv : 2 * ((p - 1) / 2) = p - 1 := by
    have hp_div : 2 * (p / 2) = p - 1 := Nat.two_mul_odd_div_two hp_odd
    have h_eq : (p - 1) / 2 = p / 2 := by omega
    rw [h_eq, hp_div]
  have hpos : 0 < (p - 1) / 2 := by
    have h2 : 2 < p := lt_of_le_of_ne hp_prime.two_le hp.symm
    omega
  by_cases hsq : IsSquare (a : ZMod p)
  · simp only [hsq, ↓reduceIte]
    exact pow_half_sub_one_eq_one_of_isSquare hp ha hsq
  · simp only [hsq, ↓reduceIte]
    have hsq_one : ((a : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hdiv]
      exact ZMod.pow_card_sub_one_eq_one ha
    rcases sq_eq_one_iff.mp hsq_one with h1 | hm1
    · exfalso
      let f : Polynomial (ZMod p) := Polynomial.X ^ ((p - 1) / 2) - 1
      have hdeg1 : (1 : Polynomial (ZMod p)).natDegree <
          (Polynomial.X ^ ((p - 1) / 2) : Polynomial (ZMod p)).natDegree := by
        simpa [Polynomial.natDegree_X_pow] using hpos
      have hf_deg : f.natDegree = (p - 1) / 2 := by
        dsimp [f]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1, Polynomial.natDegree_X_pow]
      have hf_ne : f ≠ 0 := by
        intro hf0
        rw [hf0, Polynomial.natDegree_zero] at hf_deg
        omega
      have hcard_roots : f.roots.toFinset.card ≤ (p - 1) / 2 := by
        calc
          f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le f.roots
          _ ≤ f.natDegree := Polynomial.card_roots' f
          _ = (p - 1) / 2 := hf_deg
      let I : Finset ℕ := Finset.Icc 1 ((p - 1) / 2)
      let S : Finset (ZMod p) := I.image (fun k : ℕ => (k : ZMod p) ^ 2)
      have hk_lt : ∀ k ∈ I, k < p := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        omega
      have hk_ne : ∀ k ∈ I, (k : ZMod p) ≠ 0 := by
        intro k hk hkz
        have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hkz
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hle : p ≤ k := Nat.le_of_dvd hk1 hdvd
        have hlt : k < p := hk_lt k hk
        omega
      have hinj : Set.InjOn (fun k : ℕ => (k : ZMod p) ^ 2) I := by
        intro j hj k hk hjk
        dsimp at hjk
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hjk with hpos_eq | hneg_eq
        · have hj_lt := hk_lt j hj
          have hk_lt' := hk_lt k hk
          have hval := congr_arg ZMod.val hpos_eq
          rwa [ZMod.val_natCast_of_lt hj_lt, ZMod.val_natCast_of_lt hk_lt'] at hval
        · exfalso
          have hsum0 : ((j + k : ℕ) : ZMod p) = 0 := by
            push_cast
            rw [hneg_eq, neg_add_cancel]
          have hdvd : p ∣ j + k := (ZMod.natCast_eq_zero_iff (j + k) p).mp hsum0
          have hj_mem := Finset.mem_Icc.mp hj
          have hk_mem := Finset.mem_Icc.mp hk
          have hsum_pos : 0 < j + k := by omega
          have hle : p ≤ j + k := Nat.le_of_dvd hsum_pos hdvd
          omega
      have hS_card : S.card = (p - 1) / 2 := by
        dsimp [S, I]
        rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
        omega
      have hS_sub : S ⊆ f.roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨k, hkI, rfl⟩
        have hkx_ne : (k : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 (hk_ne k hkI)
        have hkx_sq : IsSquare ((k : ZMod p) ^ 2) := ⟨(k : ZMod p), sq (k : ZMod p)⟩
        have hpow : ((k : ZMod p) ^ 2) ^ ((p - 1) / 2) = 1 :=
          pow_half_sub_one_eq_one_of_isSquare hp hkx_ne hkx_sq
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
        dsimp [f]
        simp [hpow]
      have hS_eq : S = f.roots.toFinset := by
        refine Finset.eq_of_subset_of_card_le hS_sub ?_
        omega
      have ha_mem : (a : ZMod p) ∈ f.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
        dsimp [f]
        simp [h1]
      rw [← hS_eq, Finset.mem_image] at ha_mem
      rcases ha_mem with ⟨k, _, hka⟩
      exact hsq ⟨(k : ZMod p), by rw [← hka, sq]⟩
    · exact hm1

private lemma pairing_prod_units (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (u : (ZMod p)ˣ) :
    ∏ x : (ZMod p)ˣ, x = if IsSquare u then -u ^ ((p - 1) / 2) else u ^ ((p - 1) / 2) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have h2_le : 2 < p := lt_of_le_of_ne hp_prime.two_le hp.symm
  have hcard_univ : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  let τ : (ZMod p)ˣ → (ZMod p)ˣ := fun x => u * x⁻¹
  have hτ_inv : ∀ x, τ (τ x) = x := by
    intro x
    dsimp [τ]
    rw [mul_inv, inv_inv, mul_comm u⁻¹ x, mul_comm u (x * u⁻¹), mul_assoc, inv_mul_cancel,
      mul_one]
  have hτ_inj : Function.Injective τ := by
    intro x y h
    simpa [hτ_inv] using congr_arg τ h
  have hτ_mul : ∀ x, x * τ x = u := by
    intro x
    dsimp [τ]
    rw [mul_comm u x⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
  have hτ_fix : ∀ x, τ x = x ↔ x ^ 2 = u := by
    intro x
    dsimp [τ]
    rw [mul_inv_eq_iff_eq_mul, ← sq, eq_comm]
  let F : Finset (ZMod p)ˣ := Finset.univ.filter (fun x => τ x = x)
  let N : Finset (ZMod p)ˣ := Finset.univ.filter (fun x => τ x ≠ x)
  have hprod_split : ∏ x : (ZMod p)ˣ, x = (∏ x ∈ F, x) * (∏ x ∈ N, x) := by
    simpa [F, N] using
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x => τ x = x) id).symm
  have hcard_split : F.card + N.card = p - 1 := by
    simpa [F, N, hcard_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod p)ˣ))
        (p := fun x => τ x = x)
  let N_lo : Finset (ZMod p)ˣ := N.filter (fun x => (x : ZMod p).val < (τ x : ZMod p).val)
  have hdisj : Disjoint N_lo (N_lo.image τ) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [Finset.mem_filter] at hy1
    rw [Finset.mem_image] at hy2
    rcases hy2 with ⟨x, hx, rfl⟩
    rw [Finset.mem_filter] at hx
    have h1 := hy1.2
    have h2 := hx.2
    rw [hτ_inv] at h1
    omega
  have hN_eq : N = N_lo ∪ N_lo.image τ := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, N_lo, N,
      Finset.mem_univ, true_and]
    constructor
    · intro hy
      have hval_ne : (y : ZMod p).val ≠ (τ y : ZMod p).val := by
        intro hval
        apply hy
        symm
        exact Units.ext (ZMod.val_injective p hval)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · left
        exact ⟨hy, hlt⟩
      · right
        refine ⟨τ y, ⟨?_, ?_⟩, hτ_inv y⟩
        · simpa [hτ_inv] using hy.symm
        · simpa [hτ_inv] using hgt
    · rintro (⟨hy, _⟩ | ⟨x, ⟨hx, _⟩, rfl⟩)
      · exact hy
      · simpa [hτ_inv] using hx.symm
  have hN_card : N.card = 2 * N_lo.card := by
    rw [hN_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hτ_inj, two_mul]
  have hN_prod : ∏ x ∈ N, x = u ^ N_lo.card := by
    rw [hN_eq, Finset.prod_union hdisj, Finset.prod_image (fun x _ y _ h => hτ_inj h),
      ← Finset.prod_mul_distrib]
    calc
      ∏ x ∈ N_lo, (x * τ x) = ∏ _x ∈ N_lo, u := by
        refine Finset.prod_congr rfl ?_
        intro x _
        exact hτ_mul x
      _ = u ^ N_lo.card := Finset.prod_const u
  rw [hprod_split, hN_prod]
  by_cases hsq : IsSquare u
  · simp only [hsq, ↓reduceIte]
    rcases hsq with ⟨x₀, rfl⟩
    have hx₀_ne : x₀ ≠ -x₀ := by
      intro heq
      have hval : (x₀ : ZMod p) = -(x₀ : ZMod p) := congr_arg Units.val heq
      have h2x : (2 : ZMod p) * (x₀ : ZMod p) = 0 := by
        calc
          (2 : ZMod p) * (x₀ : ZMod p) = (x₀ : ZMod p) + (x₀ : ZMod p) := two_mul _
          _ = (x₀ : ZMod p) + -(x₀ : ZMod p) := by nth_rw 2 [hval]
          _ = 0 := add_neg_cancel _
      have h2_zero : (2 : ZMod p) = 0 := by
        exact (mul_eq_zero.mp h2x).resolve_right (Units.ne_zero x₀)
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2_zero)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have hF_eq : F = {x₀, -x₀} := by
      ext x
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, hτ_fix, Finset.mem_insert,
        Finset.mem_singleton]
      rw [Units.ext_iff, Units.ext_iff, Units.ext_iff]
      simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_neg]
      rw [← sq (x₀ : ZMod p), sq_eq_sq_iff_eq_or_eq_neg]
    have hF_card : F.card = 2 := by
      rw [hF_eq, Finset.card_pair hx₀_ne]
    have hF_prod : ∏ x ∈ F, x = -(x₀ * x₀) := by
      rw [hF_eq, Finset.prod_pair hx₀_ne]
      exact mul_neg x₀ x₀
    have hNlo_val : N_lo.card = (p - 1) / 2 - 1 := by
      omega
    have hpos : 1 ≤ (p - 1) / 2 := by omega
    rw [hF_prod, hNlo_val]
    calc
      -(x₀ * x₀) * (x₀ * x₀) ^ ((p - 1) / 2 - 1)
          = -((x₀ * x₀) ^ 1 * (x₀ * x₀) ^ ((p - 1) / 2 - 1)) := by rw [neg_mul, pow_one]
      _ = -(x₀ * x₀) ^ (1 + ((p - 1) / 2 - 1)) := by rw [← pow_add]
      _ = -(x₀ * x₀) ^ ((p - 1) / 2) := by rw [Nat.add_sub_of_le hpos]
  · simp only [hsq, ↓reduceIte]
    have hF_empty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      have hfx : x ^ 2 = u := (hτ_fix x).mp hx.2
      exact hsq ⟨x, by rw [← hfx, sq]⟩
    have hF_card : F.card = 0 := by rw [hF_empty, Finset.card_empty]
    have hF_prod : ∏ x ∈ F, x = 1 := by rw [hF_empty, Finset.prod_empty]
    have hNlo_val : N_lo.card = (p - 1) / 2 := by omega
    rw [hF_prod, hNlo_val, one_mul]

/-- Euler's criterion for nonzero residues modulo an odd prime `p`, proved by Hardy and Wright's
pairing argument on `(ZMod p)ˣ` and specializing `a = 1`. -/
theorem euler_criterion_pairing_proof (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ℤ)
    (ha : (a : ZMod p) ≠ 0) :
    (a : ZMod p) ^ ((p - 1) / 2) = if IsSquare (a : ZMod p) then 1 else -1 := by
  have hprod_neg_one : ∏ x : (ZMod p)ˣ, x = -1 := by
    have h1 := pairing_prod_units p hp 1
    simpa [IsSquare.one] using h1
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha
  have hu := pairing_prod_units p hp u
  rw [hprod_neg_one] at hu
  have hsq_iff : IsSquare u ↔ IsSquare (a : ZMod p) := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(y : ZMod p), ?_⟩
      simpa [u] using congr_arg Units.val hy
    · rintro ⟨b, hb⟩
      have hb0 : b ≠ 0 := by
        intro hb0
        apply ha
        simp [hb, hb0]
      refine ⟨Units.mk0 b hb0, ?_⟩
      exact Units.ext (by simpa [u] using hb)
  have hu_pow : u ^ ((p - 1) / 2) = if IsSquare (a : ZMod p) then 1 else -1 := by
    by_cases hsq : IsSquare (a : ZMod p)
    · have hsqu : IsSquare u := hsq_iff.mpr hsq
      simp only [hsq, ↓reduceIte]
      simp only [hsqu, ↓reduceIte] at hu
      exact neg_inj.mp hu.symm
    · have hnsqu : ¬ IsSquare u := fun h => hsq (hsq_iff.mp h)
      simp only [hsq, ↓reduceIte]
      simp only [hnsqu, ↓reduceIte] at hu
      exact hu.symm
  have hval := congr_arg Units.val hu_pow
  by_cases hsq : IsSquare (a : ZMod p)
  · simp only [hsq, ↓reduceIte] at hval ⊢
    simpa [u] using hval
  · simp only [hsq, ↓reduceIte] at hval ⊢
    simpa [u] using hval

/-- Euler's criterion in terms of the Legendre symbol for all integers `a` modulo an odd prime `p`.
-/
theorem euler_criterion_legendreSym (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ℤ) :
    (a : ZMod p) ^ ((p - 1) / 2) = (legendreSym p a : ZMod p) := by
  have hp_prime : p.Prime := Fact.out
  have hpos : 0 < (p - 1) / 2 := by
    have h2 : 2 < p := lt_of_le_of_ne hp_prime.two_le hp.symm
    omega
  by_cases ha : (a : ZMod p) = 0
  · have hleg : legendreSym p a = 0 := (legendreSym.eq_zero_iff p a).mpr ha
    rw [ha, zero_pow hpos.ne', hleg, Int.cast_zero]
  · rw [euler_criterion_poly_proof p hp a ha]
    by_cases hsq : IsSquare (a : ZMod p)
    · have hleg : legendreSym p a = 1 := (legendreSym.eq_one_iff p ha).mpr hsq
      simp [hsq, hleg]
    · have hleg : legendreSym p a = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
      simp [hsq, hleg]

/-- Concrete witness for Euler's criterion at `p = 7, a = 2` (quadratic residue: `3^2 ≡ 2 mod 7`).
-/
theorem euler_criterion_witness_seven_two :
    (2 : ZMod 7) ^ ((7 - 1) / 2) = 1 ∧ IsSquare (2 : ZMod 7) ∧
      @legendreSym 7 ⟨by decide⟩ 2 = 1 := by
  have hsq : IsSquare (2 : ZMod 7) := ⟨3, by decide⟩
  refine ⟨?_, hsq, (@legendreSym.eq_one_iff 7 ⟨by decide⟩ 2 (by decide)).mpr hsq⟩
  have he := @euler_criterion_poly_proof 7 ⟨by decide⟩ (by decide) 2 (by decide)
  simpa [hsq] using he

/-- Concrete witness for Euler's criterion at `p = 7, a = 5` (quadratic non-residue modulo `7`). -/
theorem euler_criterion_witness_seven_five :
    (5 : ZMod 7) ^ ((7 - 1) / 2) = -1 ∧ ¬ IsSquare (5 : ZMod 7) ∧
      @legendreSym 7 ⟨by decide⟩ 5 = -1 := by
  have hnsq : ¬ IsSquare (5 : ZMod 7) := by
    rintro ⟨b, hb⟩
    fin_cases b <;> revert hb <;> decide
  refine ⟨?_, hnsq, (@legendreSym.eq_neg_one_iff 7 ⟨by decide⟩ 5).mpr hnsq⟩
  have he := @euler_criterion_pairing_proof 7 ⟨by decide⟩ (by decide) 5 (by decide)
  simpa [hnsq] using he

end Papers.arxiv_2401_17135
