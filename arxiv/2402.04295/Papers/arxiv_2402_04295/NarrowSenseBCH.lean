module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04295.MinDistPreservation
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Section 4 (Part 2a): Narrow-Sense Primitive BCH Codes and Binary $r = 2^m - 1$ Families

This module formalizes the narrow-sense BCH and binary multiplied-dimension family results from
Section 4 of José Joaquín Bernal, Diana H. Bueno-Carreño, and Juan Jacobo Simón, *"Constructions
of Abelian Codes multiplying dimension of cyclic codes"* (`arXiv:2402.04295v1`):

1. **MacWilliams–Sloane theorem and Corollary 4.6**: for any narrow-sense ($b = 1$) primitive BCH
   code $C = B_q(\alpha_2, \delta, 1)$ of length $r = q^m - 1$ and designed distance
   $\delta = q^h - 1$ ($1 \le h \le m$) over $\mathbb{F}_q$ in any extension $L / \mathbb{F}_q$
   (not necessarily finite), $d(C) = sd^*(C) = \delta$ and $d(C_n) = sd^*(C_n) = \delta$ for all
   $n \ge 1$ with $\gcd(n, q) = 1$, plus concrete non-vacuity witnesses with $n \nmid q^m - 1$
   (including strict intermediate $1 < h < m$).
2. **Binary $r = 2^m - 1$ family**: for every $m \ge 1$ and odd $n \ge 1$, there exist at least
   $\phi(r) / m$ binary multiplied-dimension abelian codes $C_n$ satisfying $sd^*(C_n) = d(C_n)$
   (and $d(C_n) = 3$ for $m \ge 2$).

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`):
  * Binary $r = 2^m - 1$ family (lines 278–279), MacWilliams–Sloane & Corollary 4.6
    (lines 280–284).

## Formalization Notes

See `README.md#formalization-notes` and `BCHCounterexample.lean` for the non-narrow-sense
counterexample to Corollary 4.6.
-/

public section

open scoped BigOperators
open Finset Polynomial

namespace Papers.arxiv_2402_04295

/-! ### MacWilliams–Sloane, Corollary 4.6, and Binary $r = 2^m - 1$ Family -/

section NarrowSenseBCHAndBinaryFamily

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {n r : ℕ}

private theorem coprime_of_eq_pow_sub_one {r q m : ℕ} (hq : 1 < q) (hm : 0 < m)
    (hr : r = q ^ m - 1) : Nat.Coprime r q := by
  have hdiv : q ∣ r + 1 := by
    rw [hr, Nat.sub_add_cancel (Nat.one_le_pow m q (by omega))]
    exact dvd_pow_self q hm.ne'
  exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right r)).of_dvd_right hdiv

/-- Inside any extension field $L / F$ containing a primitive $r$-th root of unity $\alpha$ with
$r = |F|^m - 1$, for every $h \le m$ there exists an $F$-subspace $V \subseteq \{0\} \cup
\{\alpha^i \mid i \in \mathbb{Z}_r\}$ of cardinality $|F|^h$. -/
theorem exists_subspace_finset_card_eq_pow_of_isPrimitiveRoot [NeZero r]
    {m h : ℕ} (hr : r = (Fintype.card F) ^ m - 1) (hh : h ≤ m)
    {α : L} (hα : IsPrimitiveRoot α r) :
    ∃ V : Finset L, V.card = (Fintype.card F) ^ h ∧ (0 : L) ∈ V ∧
      (∀ u ∈ V, ∀ w ∈ V, u - w ∈ V) ∧
      (∀ x ∈ V, x = 0 ∨ ∃ i : ZMod r, zmodPow α i = x) := by
  classical
  set q := Fintype.card F
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hm_pos : 0 < m := by
    by_contra hm0; have hm_eq : m = 0 := by omega
    subst hm_eq; simp only [pow_zero, Nat.sub_self] at hr; exact NeZero.ne r hr
  have hqm_gt : 1 < q ^ m := one_lt_pow₀ hq_gt hm_pos.ne'
  have hr_add : r + 1 = q ^ m := by omega
  let K : Finset L := insert 0 ((Finset.univ : Finset (ZMod r)).image (zmodPow α))
  have h0_notMem : (0 : L) ∉ (Finset.univ : Finset (ZMod r)).image (zmodPow α) := by
    rw [Finset.mem_image]; rintro ⟨i, _, hi⟩; exact zmodPow_ne_zero hα.pow_eq_one i hi
  have hK_card : K.card = q ^ m := by
    rw [Finset.card_insert_of_notMem h0_notMem,
      Finset.card_image_of_injective _ (zmodPow_injective hα),
      Finset.card_univ, ZMod.card, hr_add]
  have hsub_pow : ∀ (k : ℕ) (u w : L), (u - w) ^ (q ^ k) = u ^ (q ^ k) - w ^ (q ^ k) := by
    intro k; induction k with
    | zero => intro u w; simp
    | succ k ih =>
      intro u w; rw [pow_succ, pow_mul, pow_mul, pow_mul, ih,
        ← frobeniusCardHom_apply (F := F), map_sub, frobeniusCardHom_apply, frobeniusCardHom_apply]
  have hsmul_pow : ∀ (k : ℕ) (c : F) (u : L), (c • u) ^ (q ^ k) = c • (u ^ (q ^ k)) := by
    intro k; induction k with
    | zero => intro c u; simp
    | succ k ih =>
      intro c u; rw [pow_succ, pow_mul, pow_mul, ih, ← frobeniusCardHom_apply (F := F),
        Algebra.smul_def, map_mul, frobeniusCardHom_algebraMap, frobeniusCardHom_apply,
        ← Algebra.smul_def]
  have hK_pow : ∀ x ∈ K, x ^ (q ^ m) = x := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx_img
    · exact zero_pow (by omega)
    · rcases Finset.mem_image.mp hx_img with ⟨i, _, rfl⟩
      have hpow_r : (zmodPow α i) ^ r = 1 := by
        rw [zmodPow_def, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
      rw [← hr_add, pow_succ, hpow_r, one_mul]
  let P : L[X] := X ^ (q ^ m) - X
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hqm_gt
  have hK_eq_roots : K = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
      simp [P, hK_pow x hx])
      ((Multiset.toFinset_card_le _).trans
        (by rw [hK_card, ← Polynomial.natDegree_X_pow_sub_X (R := L) hqm_gt]; exact card_roots' P))
  have hmem_K_iff : ∀ x : L, x ∈ K ↔ x ^ (q ^ m) = x := fun x ↦ by
    rw [hK_eq_roots, Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]; simp [P, sub_eq_zero]
  have h0K : (0 : L) ∈ K := Finset.mem_insert_self 0 _
  have hsubK : ∀ u ∈ K, ∀ w ∈ K, u - w ∈ K := fun u hu w hw ↦ by
    rw [hmem_K_iff] at hu hw ⊢; rw [hsub_pow m u w, hu, hw]
  have hsmulK : ∀ c : F, ∀ u ∈ K, c • u ∈ K := fun c u hu ↦ by
    rw [hmem_K_iff] at hu ⊢; rw [hsmul_pow m c u, hu]
  have hex_sub : ∀ k ≤ m, ∃ V : Finset L, V ⊆ K ∧ V.card = q ^ k ∧ (0 : L) ∈ V ∧
      (∀ u ∈ V, ∀ w ∈ V, u - w ∈ V) ∧ (∀ c : F, ∀ u ∈ V, c • u ∈ V) := by
    intro k hk; induction k with
    | zero =>
      refine ⟨{0}, Finset.singleton_subset_iff.mpr h0K, by simp, Finset.mem_singleton_self 0,
        fun u hu w hw ↦ by simp [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw],
        fun c u hu ↦ by simp [Finset.mem_singleton.mp hu]⟩
    | succ k ih =>
      obtain ⟨V, hVK, hV_card, h0V, hsubV, hsmulV⟩ := ih (Nat.le_of_succ_le hk)
      have hcard_lt : V.card < K.card := by
        rw [hV_card, hK_card]; exact Nat.pow_lt_pow_right hq_gt (Nat.lt_of_succ_le hk)
      obtain ⟨x, hxK, hxV⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      let f : L × F → L := fun p ↦ p.1 + p.2 • x
      let V' : Finset L := (V ×ˢ (Finset.univ : Finset F)).image f
      have hinj : Set.InjOn f ↑(V ×ˢ (Finset.univ : Finset F)) := by
        rintro ⟨u₁, c₁⟩ h₁ ⟨u₂, c₂⟩ h₂ hfeq
        rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂; dsimp [f] at hfeq
        have hdiff : (c₁ - c₂) • x = u₂ - u₁ := by
          rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm (c₁ • x), hfeq, add_comm]
        have hc_eq : c₁ = c₂ := by
          by_contra hne
          have h1 := hsmulV (c₁ - c₂)⁻¹ (u₂ - u₁) (hsubV u₂ h₂.1 u₁ h₁.1)
          rw [← hdiff, inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h1; exact hxV h1
        subst hc_eq; exact Prod.ext (add_right_cancel hfeq) rfl
      refine ⟨V', fun z hz ↦ ?_, ?_, ?_, fun u hu w hw ↦ ?_, fun c u hu ↦ ?_⟩
      · rcases Finset.mem_image.mp hz with ⟨⟨u, c⟩, huc, rfl⟩
        rw [Finset.mem_product] at huc
        have hcx : 0 - c • x ∈ K := hsubK 0 h0K (c • x) (hsmulK c x hxK)
        simpa [f] using hsubK u (hVK huc.1) (0 - c • x) hcx
      · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hV_card, Finset.card_univ,
          pow_succ]
      · exact Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨h0V, Finset.mem_univ 0⟩,
          by simp [f]⟩
      · rcases Finset.mem_image.mp hu with ⟨⟨u₁, c₁⟩, hu₁, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨⟨u₂, c₂⟩, hu₂, rfl⟩
        rw [Finset.mem_product] at hu₁ hu₂
        refine Finset.mem_image.mpr ⟨(u₁ - u₂, c₁ - c₂),
          Finset.mem_product.mpr ⟨hsubV u₁ hu₁.1 u₂ hu₂.1, Finset.mem_univ _⟩, ?_⟩
        dsimp [f]; rw [sub_smul]; abel
      · rcases Finset.mem_image.mp hu with ⟨⟨u₁, c₁⟩, hu₁, rfl⟩
        rw [Finset.mem_product] at hu₁
        refine Finset.mem_image.mpr ⟨(c • u₁, c * c₁),
          Finset.mem_product.mpr ⟨hsmulV c u₁ hu₁.1, Finset.mem_univ _⟩, ?_⟩
        dsimp [f]; rw [smul_add, mul_smul]
  obtain ⟨V, hVK, hV_card, h0V, hsubV, _⟩ := hex_sub h hh
  refine ⟨V, hV_card, h0V, hsubV, fun x hx ↦ ?_⟩
  rcases Finset.mem_insert.mp (hVK hx) with rfl | hx_img
  · exact Or.inl rfl
  · rcases Finset.mem_image.mp hx_img with ⟨i, _, rfl⟩; exact Or.inr ⟨i, rfl⟩

omit [Field F] [Algebra F L] [Fintype F] in
/-- In a field $L$, for any finite subset $V \subseteq L$ closed under subtraction,
$\sum_{v \in V} v^j = 0$ for all $1 \le j \le |V| - 2$. -/
theorem sum_pow_eq_zero_of_sub_closed {V : Finset L}
    (hsubV : ∀ u ∈ V, ∀ w ∈ V, u - w ∈ V)
    {j : ℕ} (hj_pos : 0 < j) (hj_lt : j + 1 < V.card) :
    ∑ v ∈ V, v ^ j = 0 := by
  classical
  let π₀ : L := ∏ z ∈ V.erase 0, z
  have hprod_eq : ∀ u ∈ V, (∏ w ∈ V.erase u, (u - w)) = π₀ := fun u hu ↦ by
    refine Finset.prod_bij (fun w _ ↦ u - w) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ sub_right_injective h) (fun z hz ↦ ⟨u - z, ?_, sub_sub_cancel u z⟩)
      (fun _ _ ↦ rfl)
    · rw [Finset.mem_erase] at hw ⊢; exact ⟨sub_ne_zero.mpr (Ne.symm hw.1), hsubV u hu w hw.2⟩
    · rw [Finset.mem_erase] at hz ⊢; exact ⟨fun h ↦ hz.1 (sub_eq_self.mp h), hsubV u hu z hz.2⟩
  let Q : L → L[X] := fun v ↦ ∏ w ∈ V.erase v, (X - C w)
  have hQ_eval_self : ∀ u ∈ V, (Q u).eval u = π₀ := fun u hu ↦ by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact hprod_eq u hu
  have hQ_eval_ne : ∀ u ∈ V, ∀ v ∈ V, v ≠ u → (Q v).eval u = 0 := fun u hu v _ hvu ↦ by
    simp only [Q, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hvu.symm, hu⟩) (by simp)
  have hQ_deg : ∀ v ∈ V, (Q v).natDegree = V.card - 1 := fun v hv ↦ by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun w _ ↦ Polynomial.monic_X_sub_C w)]
    simp [Finset.card_erase_of_mem hv]
  have hQ_monic : ∀ v ∈ V, (Q v).Monic := fun v _ ↦
    Polynomial.monic_prod_of_monic _ _ (fun w _ ↦ Polynomial.monic_X_sub_C w)
  let R : L[X] := (∑ v ∈ V, C (v ^ j) * Q v) - C π₀ * X ^ j
  have hR_eval : ∀ u ∈ V, R.eval u = 0 := fun u hu ↦ by
    change (Polynomial.evalRingHom u) R = 0
    simp only [R, map_sub, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.sum_eq_single u (fun v hv hvu ↦ by rw [hQ_eval_ne u hu v hv hvu, mul_zero])
      (fun h ↦ absurd hu h), hQ_eval_self u hu, mul_comm, sub_self]
  have hR_deg : R.natDegree ≤ V.card - 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun v hv ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (by rw [hQ_deg v hv]))
      ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)))
  have hR_zero : R = 0 := by
    by_contra hR_ne
    have hsub : V ⊆ R.roots.toFinset := fun u hu ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
      exact hR_eval u hu
    have hcard := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hR_deg))
    omega
  have hcoeff := congr_arg (Polynomial.lcoeff L (V.card - 1)) hR_zero
  simp only [R, map_sub, map_sum, map_zero, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hcoeff
  have hQ_coeff : ∀ v ∈ V, (Q v).coeff (V.card - 1) = 1 := fun v hv ↦ by
    rw [← hQ_deg v hv]; exact (hQ_monic v hv).leadingCoeff
  have hj_ne : V.card - 1 ≠ j := by omega
  have hsum_eq : (∑ v ∈ V, v ^ j * (Q v).coeff (V.card - 1)) = ∑ v ∈ V, v ^ j :=
    Finset.sum_congr rfl fun v hv ↦ by rw [hQ_coeff v hv, mul_one]
  rw [hsum_eq] at hcoeff; simpa [hj_ne] using hcoeff

/-- **MacWilliams–Sloane Theorem**: for any narrow-sense ($b = 1$) primitive BCH code
$C = B_q(\alpha, \delta, 1)$ of length $r = q^m - 1$ and designed distance $\delta = q^h - 1$
($1 \le h \le m$) over $\mathbb{F}_q$ in any extension field $L / \mathbb{F}_q$, we have
$d(C) = sd^*(C) = sd_\alpha^*(C) = \delta$ and $\alpha \in \mathcal{R}(C)$. -/
theorem minDist1D_eq_strongApparentDistCode1D_bchCode1D_pow_sub_one [NeZero r]
    {m h : ℕ} (hr : r = (Fintype.card F) ^ m - 1)
    (hh_pos : 0 < h) (hh_le : h ≤ m) {α : L} (hα : IsPrimitiveRoot α r) :
    minDist1D (bchCode1D F r α 1 ((Fintype.card F) ^ h - 1)) = (Fintype.card F) ^ h - 1 ∧
      strongApparentDistCode1D L (bchCode1D F r α 1 ((Fintype.card F) ^ h - 1)) =
        (Fintype.card F) ^ h - 1 ∧
      strongApparentDistCodeAt1D α (bchCode1D F r α 1 ((Fintype.card F) ^ h - 1)) =
        (Fintype.card F) ^ h - 1 ∧
      α ∈ optimizedRoots1D L (bchCode1D F r α 1 ((Fintype.card F) ^ h - 1)) := by
  classical
  set q := Fintype.card F; set δ := q ^ h - 1
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hδ_pos : 0 < δ := Nat.sub_pos_of_lt (one_lt_pow₀ hq_gt hh_pos.ne')
  have hcop : Nat.Coprime r q := coprime_of_eq_pow_sub_one hq_gt (lt_of_lt_of_le hh_pos hh_le) hr
  obtain ⟨V, hV_card, h0V, hsubV, hV_roots⟩ :=
    exists_subspace_finset_card_eq_pow_of_isPrimitiveRoot (F := F) hr hh_le hα
  have hinj := zmodPow_injective hα
  let S : Finset (ZMod r) := Finset.univ.filter (fun i : ZMod r ↦ zmodPow α i ∈ V.erase 0)
  have hS_image : S.image (zmodPow α) = V.erase 0 := by
    ext x; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
    rcases Finset.mem_erase.mp hx with ⟨hx0, hxV⟩
    rcases hV_roots x hxV with rfl | ⟨i, rfl⟩
    · exact absurd rfl hx0
    · exact ⟨i, hx, rfl⟩
  have hS_card : S.card = δ := by
    rw [← Finset.card_image_of_injective S hinj, hS_image, Finset.card_erase_of_mem h0V, hV_card]
  let c : CyclicGroupAlg F r := ofCoeffVec1D (fun i : ZMod r ↦ if i ∈ S then 1 else 0)
  have hc_wt : hammingWeight1D c = δ := by
    rw [hammingWeight1D_def, coeffVec1D_ofCoeffVec1D, hammingNorm]
    have hfilt : (Finset.univ.filter
        (fun i : ZMod r ↦ (if i ∈ S then (1 : F) else 0) ≠ 0)) = S := by ext i; simp
    rw [hfilt, hS_card]
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    rw [h0, hammingWeight1D_def, coeffVec1D_zero, hammingNorm_zero] at hc_wt; omega
  have hc_eval_consec : ∀ j ∈ bchConsecSet1D r 1 δ, evalAtRoot1D c α j = 0 := by
    intro j hj; rw [bchConsecSet1D_def] at hj; rcases Finset.mem_image.mp hj with ⟨l, hl, rfl⟩
    rw [Finset.mem_range] at hl; rw [evalAtRoot1D_def]
    have hsum : (∑ i : ZMod r, (algebraMap F L) (c.coeff i) *
        zmodPow α (i * ((1 + l : ℕ) : ZMod r))) = ∑ i ∈ S, (zmodPow α i) ^ (1 + l) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpow_i : (zmodPow α i) ^ r = 1 := by
          rw [zmodPow_def, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
        simp only [c, coeff_ofCoeffVec1D, hi, ↓reduceIte, map_one, one_mul,
          ← zmodPow_zmodPow hα.pow_eq_one, zmodPow_natCast hpow_i]
      · intro i _ hiS; simp [c, coeff_ofCoeffVec1D, hiS]
    rw [hsum, ← Finset.sum_image (f := fun x : L ↦ x ^ (1 + l)) (fun _ _ _ _ h ↦ hinj h),
      hS_image]
    have hsum_V := Finset.sum_erase_add V (fun x : L ↦ x ^ (1 + l)) h0V
    rw [zero_pow (by omega), add_zero] at hsum_V; rw [hsum_V]
    exact sum_pow_eq_zero_of_sub_closed hsubV (by omega)
      (by rw [hV_card]; dsimp only [δ, q] at hl; omega)
  have hc_mem : c ∈ bchCode1D F r α 1 δ := by
    rw [bchCode1D_def, mem_codeOfDefiningSet1D_iff hα.pow_eq_one]
    have hclosed := isQOrbitClosed1D_polyDefiningSet1D (F := F) hα.pow_eq_one c
    intro a ha; rw [bchDefiningSet1D_def, Finset.mem_biUnion] at ha
    rcases ha with ⟨j, hj, haj⟩
    exact mem_polyDefiningSet1D_iff.mp ((isQOrbitClosed1D_def _ _).mp hclosed j
      (mem_polyDefiningSet1D_iff.mpr (hc_eval_consec j hj)) haj)
  have hD_ne : bchDefiningSet1D q r 1 δ ≠ Finset.univ := fun huniv ↦ hc_ne <| by
    apply evalAtRoot1D_injective (L := L) hα hcop; ext a; dsimp only; rw [evalAtRoot1D_zero]
    rw [bchCode1D_def, huniv, mem_codeOfDefiningSet1D_iff hα.pow_eq_one] at hc_mem
    exact hc_mem a (Finset.mem_univ a)
  obtain ⟨hbch_at, hbch_sup, hbch_min⟩ := le_strongApparentDistCode1D_bchCode1D hα hcop hD_ne
  have hmin_le : minDist1D (bchCode1D F r α 1 δ) ≤ δ :=
    (minDist1D_le_hammingWeight1D hc_mem hc_ne).trans_eq hc_wt
  have h_at_le := strongApparentDistCodeAt1D_le_strongApparentDistCode1D (L := L)
    (C := bchCode1D F r α 1 δ) hα
  have h_sup_le := strongApparentDistCode1D_le_minDist1D (L := L) hcop (bchCode1D F r α 1 δ)
  have h_min_eq : minDist1D (bchCode1D F r α 1 δ) = δ := le_antisymm hmin_le hbch_min
  exact ⟨h_min_eq, by omega, by omega, mem_optimizedRoots1D_iff.mpr ⟨hα, by omega⟩⟩

/-- **Corollary 4.6**: if $C = B_q(\alpha_2, \delta, 1)$ is a narrow-sense BCH code of length
$r = q^m - 1$ and designed distance $\delta = q^h - 1$ ($1 \le h \le m$) over $\mathbb{F}_q$ in
any extension field $L / \mathbb{F}_q$, then for any $n \ge 1$ with $\gcd(n, q) = 1$ and
$\alpha_1 \in U_n$, $d(C_n) = sd^*(C_n) = sd_{(\alpha_1, \alpha_2)}^*(C_n) = \delta$. -/
theorem minDist2D_eq_strongApparentDistCode2D_bchCode_pow_sub_one [NeZero n] [NeZero r]
    {m h : ℕ} (hr : r = (Fintype.card F) ^ m - 1)
    (hh_pos : 0 < h) (hh_le : h ≤ m) {α₁ α₂ : L} (hα₁ : IsPrimitiveRoot α₁ n)
    (hα₂ : IsPrimitiveRoot α₂ r) (hcop_n : Nat.Coprime n (Fintype.card F)) :
    let C := bchCode1D F r α₂ 1 ((Fintype.card F) ^ h - 1)
    let Cn := multipliedCode F n (α₁, α₂) C
    minDist2D Cn = strongApparentDistCode2D L Cn ∧
      minDist2D Cn = (Fintype.card F) ^ h - 1 ∧
      strongApparentDistCodeAt2D (α₁, α₂) Cn = (Fintype.card F) ^ h - 1 := by
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hcop_r : Nat.Coprime r (Fintype.card F) :=
    coprime_of_eq_pow_sub_one hq_gt (lt_of_lt_of_le hh_pos hh_le) hr
  obtain ⟨hmin1, hsup1, hat1, hopt⟩ :=
    minDist1D_eq_strongApparentDistCode1D_bchCode1D_pow_sub_one hr hh_pos hh_le hα₂
  have hC_ne : bchCode1D F r α₂ 1 ((Fintype.card F) ^ h - 1) ≠ ⊥ := fun hbot ↦ by
    have h0 : strongApparentDistCodeAt1D α₂ (⊥ : CyclicIdealCode F r) = 0 := by
      have hemp : {e : CyclicGroupAlg F r | e ∈ (⊥ : CyclicIdealCode F r) ∧
          e ≠ 0 ∧ IsIdempotentElem e} = ∅ := by ext e; simp +contextual
      rw [strongApparentDistCodeAt1D_def, hemp, Set.image_empty, Nat.sInf_empty]
    rw [hbot, h0] at hat1
    have : 1 < (Fintype.card F) ^ h := one_lt_pow₀ hq_gt hh_pos.ne'; omega
  have hα : IsBivariatePrimitiveRoot n r (α₁, α₂) :=
    (isBivariatePrimitiveRoot_def n r (α₁, α₂)).mpr ⟨hα₁, hα₂⟩
  have hmin2 := minDist2D_multipliedCode_eq_minDist1D hα hcop_n hcop_r hC_ne
  have hthm := multipliedCode_strongApparentDist_and_finrank hα₁ hopt hcop_n hcop_r hC_ne
  dsimp only
  exact ⟨by rw [hmin2, hmin1, hthm.2.1, hsup1], by rw [hmin2, hmin1], by rw [hthm.1, hsup1]⟩

/-- Concrete non-vacuity witness for Corollary 4.6 with $n \nmid q^m - 1$: over
$\mathbb{F}_2 = \mathrm{ZMod}\ 2$ inside $L = \mathrm{GaloisField}\ 2\ 4$ ($|L| = 16$), taking
$m = 2$, $r = 3$, $h = 2$, and $n = 5$ ($5 \nmid 3$), the multiplied code $C_5$ satisfies
$d(C_5) = sd^*(C_5) = 3$ and $\dim_{\mathbb{F}_2}(C_5) = 5$. -/
theorem corollary_4_6_non_vacuous_not_dvd :
    ∃ (α₁ α₂ : GaloisField 2 4),
      IsPrimitiveRoot α₁ 5 ∧ IsPrimitiveRoot α₂ 3 ∧ ¬ (5 ∣ 3) ∧
      let C := bchCode1D (ZMod 2) 3 α₂ 1 3
      let Cn := multipliedCode (ZMod 2) 5 (α₁, α₂) C
      minDist2D Cn = strongApparentDistCode2D (GaloisField 2 4) Cn ∧
        minDist2D Cn = 3 ∧ Module.finrank (ZMod 2) Cn = 5 := by
  have hcardL : Nat.card (GaloisField 2 4) = 16 := by simpa using GaloisField.card 2 4 (by decide)
  obtain ⟨α₁, hα₁⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (GaloisField 2 4)
    (k := 5) (by decide) (by rw [hcardL]; decide)
  obtain ⟨α₂, hα₂⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (GaloisField 2 4)
    (k := 3) (by decide) (by rw [hcardL]; decide)
  have hF2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have h3_eq : (Fintype.card (ZMod 2)) ^ 2 - 1 = 3 := by rw [hF2]; rfl
  have hcop5 : Nat.Coprime 5 (Fintype.card (ZMod 2)) := by rw [hF2]; decide
  have hcop3 : Nat.Coprime 3 (Fintype.card (ZMod 2)) := by rw [hF2]; decide
  have hcor := minDist2D_eq_strongApparentDistCode2D_bchCode_pow_sub_one
    (F := ZMod 2) (L := GaloisField 2 4) (n := 5) (r := 3) (m := 2) (h := 2)
    h3_eq.symm (by decide) (by decide) hα₁ hα₂ hcop5
  have hms := minDist1D_eq_strongApparentDistCode1D_bchCode1D_pow_sub_one
    (F := ZMod 2) (L := GaloisField 2 4) (r := 3) (m := 2) (h := 2)
    h3_eq.symm (by decide) (by decide) hα₂
  rw [h3_eq] at hcor hms
  have hdef_card : (bchDefiningSet1D 2 3 1 3).card = 2 := by
    have hq : (qOrbit1D 2 : ZMod 3 → Finset (ZMod 3)) =
        fun a ↦ (Finset.range 2).image (fun i : ℕ ↦ a * (2 : ZMod 3) ^ i) :=
      _root_.funext (qOrbit1D_eq_image_range (by decide) (by decide))
    rw [bchDefiningSet1D_def, bchConsecSet1D_def, hq]; decide
  have hdimC : Module.finrank (ZMod 2) (bchCode1D (ZMod 2) 3 α₂ 1 3) = 1 := by
    have hfin := (finrank_cyclicIdealCode hα₂ hcop3 (bchCode1D (ZMod 2) 3 α₂ 1 3)).2.1
    rw [hfin, bchCode1D_def,
      definingSet1D_codeOfDefiningSet1D hα₂ hcop3 (isQOrbitClosed1D_bchDefiningSet1D _ 1 3),
      hF2, hdef_card]
  have hC_ne : bchCode1D (ZMod 2) 3 α₂ 1 3 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Module.finrank_zero_of_subsingleton] at hdimC; exact absurd hdimC (by decide)
  have hthm := multipliedCode_strongApparentDist_and_finrank hα₁ hms.2.2.2 hcop5 hcop3 hC_ne
  exact ⟨α₁, α₂, hα₁, hα₂, by decide, hcor.1, hcor.2.1, by rw [hthm.2.2, hdimC, mul_one]⟩

/-- Concrete strict intermediate witness ($1 < h < m$, $n \nmid q^m - 1$) for Corollary 4.6:
over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ inside $L = \mathrm{GaloisField}\ 2\ 12$ ($|L| = 4096$),
taking $m = 3, r = 7, h = 2, \delta = 3, n = 5$ ($1 < 2 < 3$, $5 \nmid 7$), the multiplied code
$C_5$ satisfies $d(C_5) = sd^*(C_5) = 3$ and $\dim_{\mathbb{F}_2}(C_5) = 20$. -/
theorem corollary_4_6_strict_intermediate_witness :
    ∃ (α₁ α₂ : GaloisField 2 12),
      IsPrimitiveRoot α₁ 5 ∧ IsPrimitiveRoot α₂ 7 ∧ ¬ (5 ∣ 7) ∧
      let C := bchCode1D (ZMod 2) 7 α₂ 1 3
      let Cn := multipliedCode (ZMod 2) 5 (α₁, α₂) C
      minDist2D Cn = strongApparentDistCode2D (GaloisField 2 12) Cn ∧
        minDist2D Cn = 3 ∧ Module.finrank (ZMod 2) Cn = 20 := by
  have hcardL : Nat.card (GaloisField 2 12) = 2 ^ 12 := GaloisField.card 2 12 (by decide)
  obtain ⟨α₁, hα₁⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (GaloisField 2 12)
    (k := 5) (by decide) (by rw [hcardL]; decide)
  obtain ⟨α₂, hα₂⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (GaloisField 2 12)
    (k := 7) (by decide) (by rw [hcardL]; decide)
  have hF2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have h7_eq : (Fintype.card (ZMod 2)) ^ 3 - 1 = 7 := by rw [hF2]; rfl
  have h3_eq : (Fintype.card (ZMod 2)) ^ 2 - 1 = 3 := by rw [hF2]; rfl
  have hcop5 : Nat.Coprime 5 (Fintype.card (ZMod 2)) := by rw [hF2]; decide
  have hcop7 : Nat.Coprime 7 (Fintype.card (ZMod 2)) := by rw [hF2]; decide
  have hcor := minDist2D_eq_strongApparentDistCode2D_bchCode_pow_sub_one
    (F := ZMod 2) (L := GaloisField 2 12) (n := 5) (r := 7) (m := 3) (h := 2)
    h7_eq.symm (by decide) (by decide) hα₁ hα₂ hcop5
  have hms := minDist1D_eq_strongApparentDistCode1D_bchCode1D_pow_sub_one
    (F := ZMod 2) (L := GaloisField 2 12) (r := 7) (m := 3) (h := 2)
    h7_eq.symm (by decide) (by decide) hα₂
  rw [h3_eq] at hcor hms
  have hdef_card : (bchDefiningSet1D 2 7 1 3).card = 3 := by
    have hq : (qOrbit1D 2 : ZMod 7 → Finset (ZMod 7)) =
        fun a ↦ (Finset.range 3).image (fun i : ℕ ↦ a * (2 : ZMod 7) ^ i) :=
      _root_.funext (qOrbit1D_eq_image_range (by decide) (by decide))
    rw [bchDefiningSet1D_def, bchConsecSet1D_def, hq]; decide
  have hdimC : Module.finrank (ZMod 2) (bchCode1D (ZMod 2) 7 α₂ 1 3) = 4 := by
    have hfin := (finrank_cyclicIdealCode hα₂ hcop7 (bchCode1D (ZMod 2) 7 α₂ 1 3)).2.1
    rw [hfin, bchCode1D_def,
      definingSet1D_codeOfDefiningSet1D hα₂ hcop7 (isQOrbitClosed1D_bchDefiningSet1D _ 1 3),
      hF2, hdef_card]
  have hC_ne : bchCode1D (ZMod 2) 7 α₂ 1 3 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Module.finrank_zero_of_subsingleton] at hdimC; exact absurd hdimC (by decide)
  have hthm := multipliedCode_strongApparentDist_and_finrank hα₁ hms.2.2.2 hcop5 hcop7 hC_ne
  exact ⟨α₁, α₂, hα₁, hα₂, by decide, hcor.1, hcor.2.1, by rw [hthm.2.2, hdimC]⟩

/-- The family of unit $q$-orbits $\{C_q(u) \mid u \in (\mathbb{Z}_r)^\times\}$ in
$\mathbb{Z}_r$. -/
noncomputable def unitQOrbits1D (q r : ℕ) [NeZero r] : Finset (Finset (ZMod r)) :=
  (Finset.univ.filter (fun u : ZMod r ↦ Nat.Coprime u.val r)).image (qOrbit1D q)

/-- Defining equation for `unitQOrbits1D`. -/
theorem unitQOrbits1D_def (q r : ℕ) [NeZero r] :
    unitQOrbits1D q r =
      (Finset.univ.filter (fun u : ZMod r ↦ Nat.Coprime u.val r)).image (qOrbit1D q) := (rfl)

/-- If $q^m \equiv 1 \pmod r$ ($m > 0$), then the number of distinct unit $q$-orbits in
$\mathbb{Z}_r$ is at least $\phi(r) / m$. -/
theorem totient_div_le_card_unitQOrbits1D [NeZero r] {q m : ℕ} (hm : 0 < m)
    (hqm : (q : ZMod r) ^ m = 1) :
    Nat.totient r / m ≤ (unitQOrbits1D q r).card := by
  let U : Finset (ZMod r) := Finset.univ.filter (fun u : ZMod r ↦ Nat.Coprime u.val r)
  have hU_card : U.card = Nat.totient r := by
    rw [Nat.totient_eq_card_coprime r]
    refine Finset.card_bij (fun a _ ↦ a.val) (fun a ha ↦ ?_)
      (fun a _ b _ h ↦ ZMod.val_injective r h)
      (fun k hk ↦ ⟨(k : ZMod r), ?_,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)⟩)
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨a.val_lt, (Finset.mem_filter.mp ha).2.symm⟩
    · rw [Finset.mem_filter] at hk ⊢; rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk.1)]
      exact ⟨Finset.mem_univ _, hk.2.symm⟩
  have hsub : U ⊆ (unitQOrbits1D q r).biUnion id := fun u hu ↦
    Finset.mem_biUnion.mpr ⟨qOrbit1D q u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, self_mem_qOrbit1D q u⟩
  have hcard_orb : ∀ O ∈ unitQOrbits1D q r, O.card ≤ m := fun O hO ↦ by
    rcases Finset.mem_image.mp hO with ⟨u, _, rfl⟩
    rw [qOrbit1D_eq_image_range hm hqm u]; exact le_trans Finset.card_image_le (by simp)
  have hmul : Nat.totient r ≤ (unitQOrbits1D q r).card * m := calc
    Nat.totient r = U.card := hU_card.symm
    _ ≤ ((unitQOrbits1D q r).biUnion id).card := Finset.card_le_card hsub
    _ ≤ ∑ O ∈ unitQOrbits1D q r, O.card := Finset.card_biUnion_le
    _ ≤ ∑ _O ∈ unitQOrbits1D q r, m := Finset.sum_le_sum hcard_orb
    _ = (unitQOrbits1D q r).card * m := by rw [Finset.sum_const, smul_eq_mul]
  exact Nat.div_le_of_le_mul (by linarith)

/-- **Binary $r = 2^m - 1$ family**: for every $m \ge 1$, $r = 2^m - 1$, and odd $n \ge 1$, in
any extension field $L / F$ ($|F| = 2$) containing primitive $n$-th and $r$-th roots of unity,
there exists a finite family $\mathcal{F}$ of binary multiplied-dimension abelian codes $C_n$ in
$\mathbb{F}_2(n, r)$ of cardinality $|\mathcal{F}| \ge \phi(r) / m$ such that every code in
$\mathcal{F}$ satisfies $sd^*(C_n) = d(C_n)$ (and $d(C_n) = 3$ whenever $m \ge 2$). -/
theorem exists_family_multipliedCodes_eq_minDist_ge_totient_div [NeZero n] [NeZero r]
    {m : ℕ} (hm : 1 ≤ m) (hF : Fintype.card F = 2) (hr : r = 2 ^ m - 1)
    {α₁ α₂ : L} (hα₁ : IsPrimitiveRoot α₁ n)
    (hα₂ : IsPrimitiveRoot α₂ r) (hcop_n : Nat.Coprime n 2) :
    ∃ Fam : Finset (AbelianCode F n r), Nat.totient r / m ≤ Fam.card ∧
      ∀ Cn ∈ Fam, ∃ C : CyclicIdealCode F r,
        C ≠ ⊥ ∧ Cn = multipliedCode F n (α₁, α₂) C ∧
        strongApparentDistCode2D L Cn = minDist2D Cn ∧
        (2 ≤ m → minDist2D Cn = 3) := by
  classical
  have hcop_n' : Nat.Coprime n (Fintype.card F) := hF ▸ hcop_n
  have hcop_r : Nat.Coprime r (Fintype.card F) :=
    hF ▸ coprime_of_eq_pow_sub_one (by decide : 1 < 2) hm hr
  have hα : IsBivariatePrimitiveRoot n r (α₁, α₂) :=
    (isBivariatePrimitiveRoot_def n r (α₁, α₂)).mpr ⟨hα₁, hα₂⟩
  by_cases hm2 : 2 ≤ m
  · have : Fact (1 < r) := ⟨by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm2; omega⟩
    have h2m : (2 : ZMod r) ^ m = 1 := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have h1 : ((2 ^ m : ℕ) : ZMod r) = ((r + 1 : ℕ) : ZMod r) := by congr 1; omega
      simpa using h1
    let codeOfOrb : Finset (ZMod r) → AbelianCode F n r :=
      fun O ↦ multipliedCode F n (α₁, α₂) (codeOfDefiningSet1D F α₂ O)
    let Fam : Finset (AbelianCode F n r) := (unitQOrbits1D 2 r).image codeOfOrb
    have hclosed_orb : ∀ O ∈ unitQOrbits1D 2 r, IsQOrbitClosed1D (Fintype.card F) O :=
      fun O hO ↦ by
        rcases Finset.mem_image.mp hO with ⟨u, _, rfl⟩
        rw [hF, isQOrbitClosed1D_iff_mul_mem]; intro a ha
        rcases mem_qOrbit1D_iff.mp ha with ⟨i, rfl⟩
        exact mem_qOrbit1D_iff.mpr ⟨i + 1, by rw [pow_succ, ← mul_assoc]⟩
    have hinj : Set.InjOn codeOfOrb (unitQOrbits1D 2 r : Set (Finset (ZMod r))) :=
      fun O₁ hO₁ O₂ hO₂ hEq ↦ by
        have hdef := congr_arg (definingSet2D (α₁, α₂)) hEq; dsimp [codeOfOrb] at hdef
        rw [definingSet2D_multipliedCode hα hcop_n' hcop_r,
          definingSet2D_multipliedCode hα hcop_n' hcop_r,
          definingSet1D_codeOfDefiningSet1D hα₂ hcop_r (hclosed_orb O₁ hO₁),
          definingSet1D_codeOfDefiningSet1D hα₂ hcop_r (hclosed_orb O₂ hO₂)] at hdef
        ext j
        simpa using congr_arg (fun S : Finset (ZMod n × ZMod r) ↦ ((0 : ZMod n), j) ∈ S) hdef
    refine ⟨Fam, (Finset.card_image_of_injOn hinj).symm ▸
      totient_div_le_card_unitQOrbits1D (by omega) h2m, fun Cn hCn ↦ ?_⟩
    rcases Finset.mem_image.mp hCn with ⟨O, hO, rfl⟩
    rcases Finset.mem_image.mp hO with ⟨u, hu_filt, rfl⟩
    have hu_cop : Nat.Coprime u.val r := (Finset.mem_filter.mp hu_filt).2
    let u_unit : (ZMod r)ˣ := ZMod.unitOfCoprime u.val hu_cop; let v : ZMod r := ↑u_unit⁻¹
    have hu_coe : (u_unit : ZMod r) = u := by rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    have hvu : v * u = 1 := by rw [← hu_coe]; exact Units.inv_mul u_unit
    have huv : u * v = 1 := by rw [mul_comm, hvu]
    let β : L := zmodPow α₂ u
    have hβ : IsPrimitiveRoot β r := by
      rw [show β = α₂ ^ u.val from zmodPow_def α₂ u]; exact hα₂.pow_of_coprime u.val hu_cop
    have hα_β : IsBivariatePrimitiveRoot n r (α₁, β) :=
      (isBivariatePrimitiveRoot_def n r (α₁, β)).mpr ⟨hα₁, hβ⟩
    have hα₂_eq : α₂ = zmodPow β v := by
      dsimp [β]; rw [zmodPow_zmodPow hα₂.pow_eq_one, huv]
      simpa using (zmodPow_natCast hα₂.pow_eq_one 1).symm
    have hbch13 : bchDefiningSet1D 2 r 1 3 = qOrbit1D 2 1 := by
      ext x; simp only [bchDefiningSet1D_def, bchConsecSet1D_def, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_range]; constructor
      · rintro ⟨a, ⟨l, hl, rfl⟩, hxa⟩; rcases mem_qOrbit1D_iff.mp hxa with ⟨i, rfl⟩
        rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
        · exact mem_qOrbit1D_iff.mpr ⟨i, by push_cast; ring⟩
        · exact mem_qOrbit1D_iff.mpr ⟨i + 1, by push_cast; rw [pow_succ']; ring⟩
      · exact fun hx1 ↦ ⟨1, ⟨0, by decide, by push_cast; ring⟩, hx1⟩
    have hF3 : (Fintype.card F) ^ 2 - 1 = 3 := by rw [hF]; rfl
    have hC_eq : codeOfDefiningSet1D F α₂ (qOrbit1D 2 u) =
        bchCode1D F r β 1 ((Fintype.card F) ^ 2 - 1) := by
      have hdef1 := definingSet1D_codeOfDefiningSet1D hα₂ hcop_r (hclosed_orb (qOrbit1D 2 u) hO)
      have hdefβ : definingSet1D β (bchCode1D F r β 1 ((Fintype.card F) ^ 2 - 1)) =
          qOrbit1D 2 1 := by
        rw [bchCode1D_def,
          definingSet1D_codeOfDefiningSet1D hβ hcop_r (isQOrbitClosed1D_bchDefiningSet1D _ 1 _),
          hF3, hF, hbch13]
      have hdef2 : definingSet1D α₂ (bchCode1D F r β 1 ((Fintype.card F) ^ 2 - 1)) =
          qOrbit1D 2 u := by
        ext a; rw [mem_definingSet1D_iff]
        have h1 : (∀ c ∈ bchCode1D F r β 1 ((Fintype.card F) ^ 2 - 1), evalAtRoot1D c α₂ a = 0) ↔
            v * a ∈ definingSet1D β (bchCode1D F r β 1 ((Fintype.card F) ^ 2 - 1)) := by
          rw [mem_definingSet1D_iff, hα₂_eq]; simp_rw [evalAtRoot1D_zmodPow hβ.pow_eq_one _ v a]
        rw [h1, hdefβ, mem_qOrbit1D_iff, mem_qOrbit1D_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [← one_mul a, ← huv, mul_assoc, ← hi]; ring⟩,
          fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, ← mul_assoc, hvu, one_mul]⟩⟩
      rw [← codeOfDefiningSet1D_definingSet1D hα₂ hcop_r (codeOfDefiningSet1D F α₂ (qOrbit1D 2 u)),
        ← codeOfDefiningSet1D_definingSet1D hα₂ hcop_r
          (bchCode1D F r β 1 ((Fintype.card F) ^ 2 - 1)), hdef1, hdef2]
    have hcor := minDist2D_eq_strongApparentDistCode2D_bchCode_pow_sub_one
      (F := F) (L := L) (n := n) (r := r) (m := m) (h := 2)
      (by rw [hF, hr]) (by decide) hm2 hα₁ hβ hcop_n'
    have hCn_eq : multipliedCode F n (α₁, α₂) (codeOfDefiningSet1D F α₂ (qOrbit1D 2 u)) =
        multipliedCode F n (α₁, β) (bchCode1D F r β 1 ((Fintype.card F) ^ 2 - 1)) := by
      rw [hC_eq, multipliedCode_eq_of_isBivariatePrimitiveRoot hα hα_β hcop_n' hcop_r]
    have hC_ne : codeOfDefiningSet1D F α₂ (qOrbit1D 2 u) ≠ ⊥ := fun hbot ↦ by
      have h0 : (0 : ZMod r) ∈ qOrbit1D 2 u := by
        have hdef := definingSet1D_codeOfDefiningSet1D hα₂ hcop_r (hclosed_orb (qOrbit1D 2 u) hO)
        rw [hbot] at hdef; rw [← hdef, mem_definingSet1D_iff]
        rintro c (rfl : c = 0); exact evalAtRoot1D_zero α₂ 0
      rcases mem_qOrbit1D_iff.mp h0 with ⟨i, hi⟩
      have h2_unit : IsUnit ((2 : ℕ) : ZMod r) :=
        (ZMod.coe_unitOfCoprime 2 (hF ▸ hcop_r.symm)) ▸
          (ZMod.unitOfCoprime 2 (hF ▸ hcop_r.symm)).isUnit
      have hunit : IsUnit (u * ((2 : ℕ) : ZMod r) ^ i) :=
        (hu_coe ▸ u_unit.isUnit).mul (h2_unit.pow i)
      rw [hi] at hunit; exact not_isUnit_zero hunit
    exact ⟨codeOfDefiningSet1D F α₂ (qOrbit1D 2 u), hC_ne, rfl,
      by dsimp only [codeOfOrb]; rw [hCn_eq, hcor.1],
      fun _ ↦ by dsimp only [codeOfOrb]; rw [hCn_eq, hcor.2.1, hF3]⟩
  · have hm1 : m = 1 := by omega
    have hr1 : r = 1 := by rw [hr, hm1]; rfl
    let C : CyclicIdealCode F r := ⊤
    let Cn : AbelianCode F n r := multipliedCode F n (α₁, α₂) C
    have h1_ne : (1 : CyclicGroupAlg F r) ≠ 0 := fun h0 ↦ by
      have hc := congr_arg (fun f : CyclicGroupAlg F r ↦ f.coeff 0) h0; simp at hc
    have hC_ne : C ≠ ⊥ := fun hbot ↦
      h1_ne (by simpa [C, hbot] using (Submodule.mem_top : (1 : CyclicGroupAlg F r) ∈ C))
    have hsd_at : ∀ β : L, IsPrimitiveRoot β r → strongApparentDistCodeAt1D β C = 1 :=
      fun β hβ ↦ by
        have hdef : definingSet1D β C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
          have h0 := (mem_definingSet1D_iff.mp ha) 1 Submodule.mem_top
          have h1 : evalAtRoot1D (1 : CyclicGroupAlg F r) β a = 1 := by
            change evalAtRoot1D (AddMonoidAlgebra.single (0 : ZMod r) (1 : F)) β a = 1; simp
          exact one_ne_zero (h1 ▸ h0)
        rw [strongApparentDistCodeAt1D_eq_strongApparentDistVec hβ hcop_r hC_ne, hdef]
        exact strongApparentDistVec_eq_one_of_forall_ne_zero fun i ↦ by
          simp [affordedVector1D_apply]
    have hsd1D : strongApparentDistCode1D L C = 1 := by
      rw [strongApparentDistCode1D_def]
      refine le_antisymm (csSup_le ⟨_, ⟨α₂, hα₂, rfl⟩⟩ fun _ ⟨β, hβ, h⟩ ↦ h ▸ (hsd_at β hβ).le) ?_
      rw [← hsd_at α₂ hα₂]; exact le_csSup (bddAbove_strongApparentDistCodeAt1D C) ⟨α₂, hα₂, rfl⟩
    have hwt1 : hammingWeight1D (1 : CyclicGroupAlg F r) = 1 := by
      rw [hammingWeight1D_def, hammingNorm]
      have hfilt : (Finset.univ.filter
          (fun i : ZMod r ↦ coeffVec1D (1 : CyclicGroupAlg F r) i ≠ 0)) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          coeffVec1D_apply]
        change (AddMonoidAlgebra.single (0 : ZMod r) (1 : F)).coeff i ≠ 0 ↔ i = 0
        rw [AddMonoidAlgebra.coeff_single]; by_cases hi : i = 0 <;> simp [hi, eq_comm]
      rw [hfilt, Finset.card_singleton]
    have hmin1D : minDist1D C = 1 := le_antisymm
      ((minDist1D_le_hammingWeight1D Submodule.mem_top h1_ne).trans_eq hwt1)
      (hsd1D ▸ strongApparentDistCode1D_le_minDist1D hcop_r C)
    have hthm := multipliedCode_strongApparentDist_and_finrank hα₁
      (mem_optimizedRoots1D_iff.mpr ⟨hα₂, by rw [hsd1D, hsd_at α₂ hα₂]⟩) hcop_n' hcop_r hC_ne
    have hmin2D := minDist2D_multipliedCode_eq_minDist1D hα hcop_n' hcop_r hC_ne
    have htot : Nat.totient r / m = 1 := by rw [hr1, hm1]; decide
    refine ⟨{Cn}, by rw [htot, Finset.card_singleton], fun D hD ↦ ?_⟩
    rw [Finset.mem_singleton.mp hD]
    exact ⟨C, hC_ne, rfl, by rw [hthm.2.1, hsd1D, hmin2D, hmin1D], fun h ↦ absurd h hm2⟩

end NarrowSenseBCHAndBinaryFamily

end Papers.arxiv_2402_04295
