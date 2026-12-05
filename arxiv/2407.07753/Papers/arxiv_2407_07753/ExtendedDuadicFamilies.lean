module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Olatz Sanz Larrarte, Josu
   Etxezarreta Martinez, Antonio deMarti iOlius, Javier Oliva del Moral, Pedro Crespo Bofill,
   "Quantum CSS Duadic and Triadic Codes: New Insights and Properties", arXiv:2407.07753 (v1),
   https://arxiv.org/abs/2407.07753. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07753.ExtendedSplitting

import PaperLib.InformationTheory.Coding.CyclicIdempotent
import Mathlib.Data.List.Sort
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Degenerate Quantum CSS Duadic Codes and Infinite Families

This module formalizes Corollary 1 (`\label{C:deg duadic}`) and the infinite families and
worked examples from Section 4 (`\label{S:Extended splitting}`) of Dastbasteh et al., *Quantum
CSS Duadic and Triadic Codes: New Insights and Properties* (`arXiv:2407.07753v1`), including:

1. **Degenerate quantum CSS duadic codes (`exists_degenerate_quantum_duadic_of_extended`,
   Corollary 1 `\label{C:deg duadic}`)**: when $|T_0| n_2 \le n_1$, extending $T$ and $U$ yields
   a degenerate $[\![n_1 n_2, |T_0|, d]\!]_2$ quantum CSS duadic code with $d > n_2$.
2. **Length-`7` quadratic residue quantum duadic code (`seven_qr_duadic_params`)** and its
   iterated infinite family **$[\![7^m, 1, 3^m]\!]_2$ (`seven_pow_family_params`)** ($m \ge 1$,
   degenerate with even-like minimum distance $4$ for $m \ge 2$).
3. **Length-`15` and length-`105` quantum duadic codes** and the iterated infinite family
   **$[\![7^i \cdot 15, 7, 3^{i+1}]\!]_2$ (`fifteen_and_hundredFive_family_params`)** ($i \ge 0$,
   degenerate with even-like minimum distance $4$ for $i \ge 1$).

All results are proved under standard Lean axioms.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2407_07753

private lemma add_mul_n₂_lt_mul (n₁ n₂ : ℕ) [NeZero n₂]
    (i : ZMod n₂) {j : ℕ} (hj : j < n₁) : i.val + j * n₂ < n₁ * n₂ := by
  have : (j + 1) * n₂ ≤ n₁ * n₂ := Nat.mul_le_mul_right n₂ hj
  have : i.val < n₂ := i.val_lt; linarith

private lemma map_eval_one {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X]) :
    (p.map f).eval 1 = f (p.eval 1) := by simp [eval_map]

private lemma minOddLikeWeightWrt_duadic_eq_relMinWeight {n : ℕ} [NeZero n]
    (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E] (δ : E) :
    minOddLikeWeightWrt δ sp.X (oddLikeDuadicCode₁ sp δ) =
      relMinWeight (oddLikeDuadicCode₁ sp δ : Set (Fin n → ZMod 2))
        (evenLikeDuadicCode₁ sp δ : Set (Fin n → ZMod 2)) := by
  rw [oddLikeDuadicCode₁_def, evenLikeDuadicCode₁_def, minOddLikeWeightWrt_eq_sInf_sdiff,
    relMinWeight_def]; simp only [SetLike.mem_coe]


private lemma codewordToPoly_eq_sum {n : ℕ} (c : Fin n → ZMod 2) :
    codewordToPoly c = ∑ i : Fin n, monomial (i : ℕ) (c i) := (rfl)

private lemma aeval_codewordToPoly {n : ℕ} {E : Type*} [CommSemiring E] [Algebra (ZMod 2) E]
    (v : Fin n → ZMod 2) (x : E) :
    aeval x (codewordToPoly v) = ∑ i : Fin n, algebraMap (ZMod 2) E (v i) * x ^ (i : ℕ) := by
  rw [codewordToPoly_eq_sum]; simp [aeval_monomial]

private lemma val_natCast_mul_n₂ (n₁ n₂ : ℕ) [NeZero n₁] [NeZero n₂] (i : ZMod n₁) :
    (((i.val * n₂ : ℕ) : ZMod (n₁ * n₂))).val = i.val * n₂ := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right i.val_lt (NeZero.pos n₂))]


private lemma isPrimitiveRoot_pow_right_of_mul {E : Type*} [CommMonoidWithZero E]
    {n₁ n₂ : ℕ} (hn₂ : 0 < n₂) {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂)) :
    IsPrimitiveRoot (δ ^ n₂) n₁ := by
  rw [IsPrimitiveRoot.iff_def] at hδ ⊢
  refine ⟨by rw [← pow_mul, mul_comm n₂ n₁, hδ.1], fun l hl ↦ ?_⟩; rw [← pow_mul] at hl
  exact Nat.dvd_of_mul_dvd_mul_left hn₂ (by rw [mul_comm n₂ n₁]; exact hδ.2 (n₂ * l) hl)

private lemma isPrimitiveRoot_pow_left_of_mul {E : Type*} [CommMonoidWithZero E]
    {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂)) :
    IsPrimitiveRoot (δ ^ n₁) n₂ :=
  isPrimitiveRoot_pow_right_of_mul hn₁ (mul_comm n₁ n₂ ▸ hδ)

private lemma linearCode_toAddSubgroup_ne_bot {n : ℕ}
    {C : LinearCode (ZMod 2) (Fin n)} (hC : C ≠ ⊥) : C.toAddSubgroup ≠ ⊥ := fun hbot ↦
  hC (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp hbot x)

private lemma ne_bot_of_hammingMinDist_pos {n : ℕ} {C : LinearCode (ZMod 2) (Fin n)}
    (hpos : 0 < Set.hammingMinDist (C : Set (Fin n → ZMod 2))) : C ≠ ⊥ := fun hbot ↦ by
  have : Set.hammingMinDist (C : Set (Fin n → ZMod 2)) = 0 := hbot ▸ Set.hammingMinDist_singleton 0
  omega

private lemma odd_zmod2_eq_one {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 := by
  rcases hn with ⟨k, rfl⟩; push_cast; rw [show (2 : ZMod 2) = 0 from rfl]; ring

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := map_sum (lcoeff R m) f s

private lemma finset_sum_comp {R : Type*} [CommSemiring R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (q : R[X]) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_comp]
  | @insert a s ha ih => rw [sum_insert ha, add_comp, ih, sum_insert ha]

private lemma eval_finset_sum {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := map_sum (evalRingHom x) f s


private lemma prod_X_pow_sub_C_eq_prod_range {E : Type*} [Field E]
    {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂))
    (u : ZMod n₂) :
    (X ^ n₁ - C ((δ ^ n₁) ^ u.val) : E[X]) =
      ∏ j ∈ range n₁, (X - C (δ ^ (u.val + j * n₂))) := by
  have hlin : ∀ j ∈ range n₁, (X - C (δ ^ (u.val + j * n₂))) ∣
      (X ^ n₁ - C ((δ ^ n₁) ^ u.val) : E[X]) := fun j _ ↦ by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_X_pow, eval_C, ← pow_mul,
      (show (u.val + j * n₂) * n₁ = n₁ * u.val + (n₁ * n₂) * j by ring),
      pow_add, pow_mul, pow_mul, hδ.pow_eq_one, one_pow, mul_one, sub_self]
  have hcop : ((range n₁ : Finset ℕ) : Set ℕ).Pairwise (fun j₁ j₂ ↦
      IsCoprime (X - C (δ ^ (u.val + j₁ * n₂))) (X - C (δ ^ (u.val + j₂ * n₂)))) := by
    intro j₁ hj₁ j₂ hj₂ hne; rw [mem_coe, mem_range] at hj₁ hj₂
    refine isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr fun heq ↦
      hne (Nat.mul_right_cancel (NeZero.pos n₂) (Nat.add_left_cancel (hδ.injOn_pow
        (mem_coe.mpr (mem_range.mpr (add_mul_n₂_lt_mul n₁ n₂ u hj₁)))
        (mem_coe.mpr (mem_range.mpr (add_mul_n₂_lt_mul n₁ n₂ u hj₂))) heq)))))
  have hdeg₁ : (∏ j ∈ range n₁, (X - C (δ ^ (u.val + j * n₂)))).natDegree = n₁ := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp_rw [natDegree_X_sub_C]; simp
  exact eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _) (monic_X_pow_sub_C _ (NeZero.ne n₁))
    (prod_dvd_of_coprime hcop hlin) (le_of_eq ((natDegree_X_pow_sub_C _).trans hdeg₁.symm))


/-! ### 4. Degenerate quantum CSS duadic codes (Corollary 1, `\label{C:deg duadic}`) -/

private lemma exists_gap_in_twoSplitting_X {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : 0 < n₂) (T : TwoSplitting n₁) (hcard : #T.X * n₂ ≤ n₁) :
    ∃ a b' : ℕ, a + n₂ ≤ b' ∧ b' ≤ n₁ ∧ ∀ k ∈ Finset.Icc (n₂ * a + 1) (n₂ * b' - 1),
        (k : ZMod (n₁ * n₂)) ∉ extendedSplittingX n₁ n₂ T.X := by
  have hsort_mem : ∀ x : ℕ, x ∈ (T.X.image ZMod.val).sort (· ≤ ·) ↔ x ∈ T.X.image ZMod.val :=
    fun _ ↦ Finset.mem_sort _
  have hsort_len : ((T.X.image ZMod.val).sort (· ≤ ·)).length = #T.X :=
    (Finset.length_sort _).trans (Finset.card_image_of_injective _ (ZMod.val_injective n₁))
  let W : List ℕ := (T.X.image ZMod.val).sort (· ≤ ·) ++ [n₁]
  have hW_len : W.length = #T.X + 1 := by simp [W, hsort_len]
  have hW_sorted : W.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, fun x hx y hy ↦ by
      rw [List.mem_singleton] at hy; subst hy
      rcases Finset.mem_image.mp ((hsort_mem x).mp hx) with ⟨q, _, rfl⟩; exact le_of_lt q.val_lt⟩
  let fW : ℕ → ℕ := fun i ↦ (W[i]?).getD n₁
  have hfW_get : ∀ {i : ℕ} (hi : i < W.length), fW i = W[i] := fun hi ↦ by
    dsimp only [fW]; simp [List.getElem?_eq_getElem hi]
  have hfW_le : ∀ {i j : ℕ}, i ≤ j → j < #T.X + 1 → fW i ≤ fW j := fun {i j} hij hj ↦ by
    have hj' : j < W.length := by omega
    have hi' : i < W.length := by omega
    rw [hfW_get hi', hfW_get hj']
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hW_sorted) _ _ hi' hj' hlt
  have hfW0 : fW 0 = 0 := by
    obtain ⟨idx, hidx, hval0⟩ := List.mem_iff_getElem.mp (List.mem_append_left [n₁]
      ((hsort_mem 0).mpr (Finset.mem_image.mpr
        ⟨0, (twoSplitting_X_eq_fixSet hn₁ T) ▸ zero_mem_fixSet hn₁, ZMod.val_zero⟩)))
    have hidx' : idx < W.length := hidx
    have h0le := hfW_le (Nat.zero_le idx) (by omega)
    rw [hfW_get hidx', hval0] at h0le; exact Nat.eq_zero_of_le_zero h0le
  have hfWm : fW #T.X = n₁ := by
    rw [hfW_get (by omega : #T.X < W.length)]; dsimp only [W]
    rw [List.getElem_append_right (by omega)]; simp [hsort_len]
  have htele : ∀ k ≤ #T.X, ∑ j ∈ Finset.range k, (fW (j + 1) - fW j) = fW k - fW 0 := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have h1 := hfW_le (Nat.le_add_right k 1) (by omega : k + 1 < #T.X + 1)
      have h0 := hfW_le (Nat.zero_le k) (by omega : k < #T.X + 1); omega
  have hex_gap : ∃ j < #T.X, n₂ ≤ fW (j + 1) - fW j := by
    by_contra hall; push Not at hall
    have hlt_sum := Finset.sum_le_sum fun j hj ↦
      Nat.le_sub_one_of_lt (hall j (Finset.mem_range.mp hj))
    rw [htele #T.X le_rfl, hfWm, hfW0, Nat.sub_zero, Finset.sum_const, Finset.card_range,
      smul_eq_mul] at hlt_sum
    have : #T.X * (n₂ - 1) < #T.X * n₂ :=
      Nat.mul_lt_mul_of_pos_left (by omega) T.nonempty_X.card_pos
    omega
  obtain ⟨j, hj, hgap⟩ := hex_gap
  have hb'_le : fW (j + 1) ≤ n₁ := (hfW_le (Nat.succ_le_of_lt hj) (by omega)).trans (le_of_eq hfWm)
  refine ⟨fW j, fW (j + 1), by omega, hb'_le, fun k hk hxS ↦ ?_⟩
  rw [Finset.mem_Icc] at hk; rcases (mem_extendedSplittingX_iff _ _ _ _).mp hxS with ⟨q, hqT, hqk⟩
  obtain ⟨idx, hidx, hq_eq⟩ := List.mem_iff_getElem.mp
    (List.mem_append_left [n₁] ((hsort_mem q.val).mpr (Finset.mem_image_of_mem _ hqT)))
  have hidx' : idx < W.length := hidx
  have hfq : fW idx = q.val := (hfW_get hidx').trans hq_eq
  have hk_lt : k < n₁ * n₂ := by
    have : n₂ * fW (j + 1) ≤ n₂ * n₁ := Nat.mul_le_mul_left n₂ hb'_le; rw [mul_comm n₁ n₂]; omega
  have hval := congrArg ZMod.val hqk
  rw [val_natCast_mul_n₂, ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt] at hval
  rcases le_or_gt idx j with hij | hij
  · have hmul := Nat.mul_le_mul_right n₂ (hfq ▸ hfW_le hij (by omega))
    rw [mul_comm n₂ (fW j)] at hk; omega
  · have hmul := Nat.mul_le_mul_right n₂ (hfq ▸ hfW_le (by omega : j + 1 ≤ idx) (by omega))
    rw [mul_comm n₂ (fW (j + 1))] at hk; omega

private lemma X_pow_modByMonic_X_pow_sub_one {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] (k : ℕ) : (X ^ k : R[X]) %ₘ (X ^ n - 1) = X ^ (k % n) := by
  have hmon : (X ^ n - 1 : R[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : R) (NeZero.ne n)
  have hdvd : (X ^ n - 1 : R[X]) ∣ X ^ k - X ^ (k % n) := by
    have hfac : (X ^ k - X ^ (k % n) : R[X]) = X ^ (k % n) * ((X ^ n) ^ (k / n) - 1 ^ (k / n)) := by
      conv_lhs => arg 1; rw [← Nat.mod_add_div k n]
      rw [pow_add, pow_mul, one_pow, mul_sub, mul_one]
    rw [hfac]; exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ n) 1 (k / n)) _
  rw [modByMonic_eq_of_dvd_sub hmon hdvd, modByMonic_eq_self_iff hmon,
    degree_X_pow, ← C_1, degree_X_pow_sub_C (NeZero.pos n)]
  exact WithBot.coe_lt_coe.mpr (Nat.mod_lt k (NeZero.pos n))

private lemma modByMonic_finset_sum {R : Type*} [CommRing R] {n : ℕ}
    {ι : Type*} (S : Finset ι) (g : ι → R[X]) :
    (∑ x ∈ S, g x) %ₘ (X ^ n - 1) = ∑ x ∈ S, (g x %ₘ (X ^ n - 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zero_modByMonic]
  | @insert a S ha ih => rw [sum_insert ha, add_modByMonic, ih, sum_insert ha]

private lemma aeval_codewordToPoly_mul_comp_modByMonic_local {n : ℕ} [NeZero n]
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) (b : ℕ)
    (c : Fin n → ZMod 2) (t : ZMod n) :
    aeval (α ^ t.val) (codewordToPoly (polyToCodeword n
      ((codewordToPoly c * (codewordToPoly c).comp (X ^ b)) %ₘ (X ^ n - 1)))) =
      aeval (α ^ t.val) (codewordToPoly c) *
        aeval (α ^ ((b : ZMod n) * t).val) (codewordToPoly c) := by
  rw [codewordToPoly_polyToCodeword_mul_comp_modByMonic]
  obtain ⟨q, hq⟩ := X_pow_sub_one_dvd_mul_comp_sub_modByMonic (m := b) c
  have hev := congrArg (aeval (α ^ t.val)) hq
  have hroot : aeval (α ^ t.val) (X ^ n - 1 : (ZMod 2)[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]
    rw [← pow_mul, mul_comm t.val n, pow_mul, hα.pow_eq_one, one_pow, sub_self]
  rw [map_sub, map_mul, aeval_comp, map_pow, aeval_X, map_mul, hroot, zero_mul, sub_eq_zero] at hev
  have hpow_b : (α ^ t.val) ^ b = α ^ ((b : ZMod n) * t).val := by
    have hmod : (t.val * b) % n = (((b : ZMod n) * t).val) % n := by
      rw [← ZMod.val_natCast, Nat.mod_eq_of_lt (((b : ZMod n) * t).val_lt)]
      congr 1; push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [← pow_mul, ← Nat.mod_add_div (t.val * b) n, ← Nat.mod_add_div (((b : ZMod n) * t).val) n,
      pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one,
      pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one, hmod]
  rw [← hev, hpow_b]

private lemma bch_gap_lower_bound {n : ℕ} [NeZero n]
    (hn : Odd n) (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {δ : E} (hδ : IsPrimitiveRoot δ n) {lo hi : ℕ} (hlo : 1 ≤ lo) (_hhi : hi < n)
    (_hle : lo ≤ hi) (havoid : ∀ m : ℕ, lo ≤ m → m ≤ hi → (m : ZMod n) ∉ sp.X) :
    hi - lo + 2 ≤ Set.hammingMinDist
      ((cyclicCodeOfDefiningSet δ (univ \ fixSet sp.b n) : LinearCode (ZMod 2) (Fin n)) :
        Set (Fin n → ZMod 2)) := by
  have hC_ne : cyclicCodeOfDefiningSet δ (univ \ fixSet sp.b n) ≠ ⊥ := fun hbot ↦ by
    have hdim := congrArg (fun C : LinearCode (ZMod 2) (Fin n) ↦ Module.finrank (ZMod 2) C) hbot
    rw [finrank_cyclicCodeOfDefiningSet hn hδ ((isTwoCosetUnion_fixSet hn sp.coprime_b).compl hn),
      finrank_bot, ← twoSplitting_X_eq_fixSet hn sp, card_sdiff_of_subset (subset_univ _),
      card_univ, ZMod.card] at hdim
    have := sp.nonempty_X.card_pos
    have : #sp.X ≤ n := (card_le_univ sp.X).trans (by simp [ZMod.card]); omega
  have hbch := bch_bound_cyclicCodeOfDefiningSet hn hδ
    ((isTwoCosetUnion_fixSet hn sp.coprime_b).compl hn) (a := (lo : ℤ)) (b := (hi : ℤ)) (by omega)
    (fun k hk ↦ by
      simp only [mem_Icc] at hk; refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      rw [← twoSplitting_X_eq_fixSet hn sp,
        ← Int.natCast_toNat_eq_self.mpr (by omega : 0 ≤ k), Int.cast_natCast]
      exact havoid k.toNat (by omega) (by omega)) hC_ne
  exact (by omega : ((hi : ℤ) - (lo : ℤ)).toNat + 2 = hi - lo + 2) ▸ hbch

private lemma sq_lt_minOddLikeWeight_of_X_eq_singleton {n₂ : ℕ} [NeZero n₂]
    (hn₂ : Odd n₂) (U : TwoSplitting n₂) (hU0 : U.X = {0})
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n₂) :
    n₂ < (minOddLikeWeightWrt α U.X (oddLikeDuadicCode₁ U α)) ^ 2 := by
  have hn₂_ge3 : 3 ≤ n₂ := by
    have := U.card_X_add_two_mul_card_S₁; have : #U.X = 1 := by rw [hU0, card_singleton]
    have := U.nonempty_S₁.card_pos; omega
  obtain ⟨c, hcU, hc_odd, hc_wt⟩ := exists_not_isEvenLikeWrt_hammingNorm_eq_minOddLikeWeightWrt
    (isOddLikeCodeWrt_oddLikeDuadicCode₁ hn₂ U hα)
  have hC_rep : oddLikeDuadicCode₁ U α ⊓ oddLikeDuadicCode₂ U α =
      cyclicCodeOfDefiningSet α (univ \ ({0} : Finset (ZMod n₂))) := by
    rw [inf_oddLikeDuadicCodes_eq_cyclicCodeOfDefiningSet_compl_X, hU0]
  have hdist_rep : Set.hammingMinDist
      ((cyclicCodeOfDefiningSet α (univ \ ({0} : Finset (ZMod n₂))) :
        LinearCode (ZMod 2) (Fin n₂)) : Set (Fin n₂ → ZMod 2)) = n₂ := by
    have hfix : fixSet U.b n₂ = {0} := (twoSplitting_X_eq_fixSet hn₂ U).symm.trans hU0
    have hlb := bch_gap_lower_bound hn₂ U hα (lo := 1) (hi := n₂ - 1) (by omega) (by omega)
      (by omega) fun m _ _ hm ↦ by
        rw [hU0, mem_singleton] at hm; have hv := congrArg ZMod.val hm
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega
    rw [hfix] at hlb; exact le_antisymm (Set.hammingMinDist_le_card.trans (by simp)) (by omega)
  have hle_sq : n₂ ≤ (minOddLikeWeightWrt α U.X (oddLikeDuadicCode₁ U α)) ^ 2 := by
    have h1 := hammingMinDist_inf_le_sq_minOddLikeWeight_one hn₂ U hα; rwa [hC_rep, hdist_rep] at h1
  refine lt_of_le_of_ne hle_sq fun heq ↦ ?_
  let m : ℕ := minOddLikeWeightWrt α U.X (oddLikeDuadicCode₁ U α)
  have hm_ge2 : 2 ≤ m := by have : m ^ 2 = n₂ := heq.symm; nlinarith
  let I : Finset (Fin n₂) := univ.filter fun i : Fin n₂ ↦ c i ≠ 0
  have hI_card : #I = m := by simpa [I, hammingNorm, m] using hc_wt
  let w : Fin n₂ → ZMod 2 := polyToCodeword n₂
    ((codewordToPoly c * (codewordToPoly c).comp (X ^ U.b)) %ₘ (X ^ n₂ - 1))
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [isEvenLikeWrt_def] at hc_odd; push Not at hc_odd
    obtain ⟨s, hsX, hs_ne⟩ := hc_odd; rw [hU0, mem_singleton] at hsX; subst hsX
    have hev := eval_one_mul_comp_modByMonic (m := U.b) c
    have hpoly0 := congrArg codewordToPoly hw0
    rw [← codewordToPoly_polyToCodeword_mul_comp_modByMonic (n := n₂) (m := U.b) c, hpoly0,
      map_zero, eval_zero, sq] at hev
    have hc1_eq : (codewordToPoly c).eval 1 = 0 := sq_eq_zero_iff.mp (by rw [sq]; exact hev.symm)
    apply hs_ne; rw [ZMod.val_zero, pow_zero, aeval_def, ← eval_map, map_eval_one, hc1_eq, map_zero]
  have hw_mem : w ∈ cyclicCodeOfDefiningSet α (univ \ ({0} : Finset (ZMod n₂))) := by
    rw [← hC_rep, Submodule.mem_inf]; refine ⟨?_, ?_⟩
    · rw [oddLikeDuadicCode₁_def, mem_cyclicCodeOfDefiningSet] at hcU ⊢; intro t ht; dsimp only [w]
      rw [aeval_codewordToPoly_mul_comp_modByMonic_local hα U.b c t, hcU t ht, zero_mul]
    · rw [oddLikeDuadicCode₂_def, mem_cyclicCodeOfDefiningSet]
      rw [oddLikeDuadicCode₁_def, mem_cyclicCodeOfDefiningSet] at hcU
      intro t ht; dsimp only [w]; rw [aeval_codewordToPoly_mul_comp_modByMonic_local hα U.b c t]
      have hmem : (U.b : ZMod n₂) * t ∈ U.S₁ :=
        U.image_S₂ ▸ mem_image_of_mem ((U.b : ZMod n₂) * ·) ht
      rw [hcU _ hmem, mul_zero]
  have hw_wt : hammingNorm w = n₂ := by
    have := hdist_rep ▸ Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hw_mem hw_ne
    have : hammingNorm w ≤ n₂ := (card_le_univ _).trans (by simp); omega
  let f : Fin n₂ × Fin n₂ → Fin n₂ := fun ij ↦
    ⟨((ij.1 : ℕ) + U.b * (ij.2 : ℕ)) % n₂, Nat.mod_lt _ (NeZero.pos n₂)⟩
  have hc_poly_sum : codewordToPoly c = ∑ i ∈ I, X ^ (i : ℕ) := by
    rw [codewordToPoly_eq_sum, ← sum_subset (subset_univ I)]
    · exact sum_congr rfl fun i hi ↦ by
        rw [((by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c i)).resolve_left (mem_filter.mp hi).2,
          monomial_one_right_eq_X_pow]
    · intro i _ hi; rw [by_contra fun hne ↦ hi (mem_filter.mpr ⟨mem_univ i, hne⟩), map_zero]
  have hsupp_sub : (univ.filter fun r : Fin n₂ ↦ w r ≠ 0) ⊆ (I ×ˢ I).image f := by
    intro r hr; rw [mem_filter] at hr; by_contra hnot
    have hc0 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff (r : ℕ))
      (codewordToPoly_polyToCodeword_mul_comp_modByMonic (n := n₂) (m := U.b) c)
    rw [coeff_codewordToPoly w r, hc_poly_sum, finset_sum_comp, sum_mul] at hc0
    simp_rw [mul_sum, X_pow_comp, ← pow_mul, ← pow_add] at hc0
    rw [modByMonic_finset_sum] at hc0; simp_rw [modByMonic_finset_sum,
      X_pow_modByMonic_X_pow_sub_one, coeff_finset_sum, coeff_X_pow] at hc0
    apply hr.2; rw [hc0]; refine sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ ?_
    simp only [ite_eq_right_iff]; intro hmod_eq
    exact (hnot (mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, Fin.ext hmod_eq.symm⟩)).elim
  have hcard_eq : #((I ×ˢ I).image f) = #(I ×ˢ I) := by
    have := card_le_card hsupp_sub; have : #((I ×ˢ I).image f) ≤ #(I ×ˢ I) := card_image_le
    have : #(univ.filter fun r : Fin n₂ ↦ w r ≠ 0) = m ^ 2 := by rw [← hammingNorm, hw_wt, heq]
    rw [card_product, hI_card, ← sq] at *; omega
  have hinj_f : Set.InjOn f ↑(I ×ˢ I) := card_image_iff.mp hcard_eq
  have himg_univ : (I ×ˢ I).image f = univ := eq_univ_of_card ((I ×ˢ I).image f)
    (by rw [hcard_eq, card_product, hI_card, ← sq, heq, Fintype.card_fin])
  let P : ℚ[X] := ∑ i ∈ I, X ^ (i : ℕ)
  have hP_eval1 : P.eval 1 = (m : ℚ) := by dsimp only [P]; rw [eval_finset_sum]; simp [hI_card]
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    rw [h0, eval_zero] at hP_eval1; have : (2 : ℚ) ≤ m := Nat.cast_le.mpr hm_ge2; linarith
  have hP_deg : P.natDegree < m ^ 2 := by
    rw [← heq]; refine (natDegree_sum_le I _).trans_lt ?_
    rw [fold_max_lt]; refine ⟨NeZero.pos n₂, fun i _ ↦ ?_⟩
    dsimp only [Function.comp_apply]; rw [natDegree_X_pow]; exact i.2
  have hm2_nz : NeZero (m ^ 2) := ⟨by positivity⟩
  have hP_mod : (P * P.comp (X ^ U.b)) %ₘ (X ^ (m ^ 2) - 1) = ∑ r ∈ range (m ^ 2), X ^ r := by
    dsimp only [P]; rw [finset_sum_comp, sum_mul]
    simp_rw [mul_sum, X_pow_comp, ← pow_mul, ← pow_add]
    rw [modByMonic_finset_sum]; simp_rw [modByMonic_finset_sum, X_pow_modByMonic_X_pow_sub_one]
    have hsum_eq : ∑ ij ∈ I ×ˢ I, (X ^ (((f ij : Fin n₂) : ℕ)) : ℚ[X]) =
        ∑ r ∈ range (m ^ 2), X ^ r := by
      have hsi := Finset.sum_nbij (s := I ×ˢ I) (t := (I ×ˢ I).image f)
        (f := fun ij ↦ (X ^ (((f ij : Fin n₂) : ℕ)) : ℚ[X]))
        (g := fun r : Fin n₂ ↦ (X ^ (r : ℕ) : ℚ[X])) f
        (fun _ h ↦ mem_image_of_mem f h) hinj_f
        (fun _ h ↦ by rcases mem_image.mp h with ⟨ij, hij, rfl⟩; exact ⟨ij, hij, rfl⟩)
        (fun _ _ ↦ rfl)
      rw [hsi, himg_univ, Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ (X ^ r : ℚ[X])) n₂, heq]
    rw [← sum_product']
    exact (sum_congr rfl fun ij _ ↦ by dsimp only [f]; congr 2; rw [← heq]).trans hsum_eq
  let K := CyclotomicField (m ^ 2) ℚ
  obtain ⟨ζ, hζ⟩ := @IsCyclotomicExtension.exists_isPrimitiveRoot {m ^ 2} ℚ K _ _ _
    (CyclotomicField.isCyclotomicExtension (m ^ 2) ℚ) (m ^ 2)
    (Set.mem_singleton (m ^ 2)) (NeZero.ne (m ^ 2))
  have haev_zero : ∀ k ∈ Ico 1 (m ^ 2), aeval (ζ ^ k) P = 0 := fun k hk ↦ by
    obtain ⟨hk1, _⟩ := mem_Ico.mp hk
    have hdiv := congrArg (aeval (ζ ^ k))
      (modByMonic_add_div (P * P.comp (X ^ U.b)) (X ^ (m ^ 2) - 1))
    rw [hP_mod] at hdiv
    have hroot : aeval (ζ ^ k) (X ^ (m ^ 2) - 1 : ℚ[X]) = 0 := by
      simp only [map_sub, map_pow, aeval_X, map_one]
      rw [← pow_mul, mul_comm k (m ^ 2), pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    have hζk_ne1 : ζ ^ k ≠ 1 := fun h1 ↦ by
      have := Nat.le_of_dvd hk1 (hζ.dvd_of_pow_eq_one k h1); omega
    have hgeom : aeval (ζ ^ k) (∑ r ∈ range (m ^ 2), (X ^ r : ℚ[X])) = 0 := by
      simp only [map_sum, map_pow, aeval_X]
      rw [geom_sum_eq hζk_ne1, ← pow_mul, mul_comm k (m ^ 2), pow_mul, hζ.pow_eq_one, one_pow,
        sub_self, zero_div]
    rw [map_add, map_mul, hgeom, hroot, zero_mul, add_zero, map_mul, aeval_comp,
      map_pow, aeval_X] at hdiv
    rcases mul_eq_zero.mp hdiv.symm with h1 | h2
    · exact h1
    · let g := Nat.gcd k (m ^ 2); let d' := (m ^ 2) / g
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k (NeZero.pos (m ^ 2))
      have hd'_pos : 0 < d' := Nat.div_pos
        (Nat.le_of_dvd (NeZero.pos (m ^ 2)) (Nat.gcd_dvd_right k (m ^ 2))) hg_pos
      have hζk_prim : IsPrimitiveRoot (ζ ^ k) d' := by
        rw [(show ζ ^ k = (ζ ^ g) ^ (k / g) by
          rw [← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left k (m ^ 2))])]
        exact (hζ.pow (NeZero.pos (m ^ 2))
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right k (m ^ 2))).symm).pow_of_coprime
          (k / g) (Nat.coprime_div_gcd_div_gcd hg_pos)
      have hζkb_prim : IsPrimitiveRoot ((ζ ^ k) ^ U.b) d' := hζk_prim.pow_of_coprime U.b
        (Nat.Coprime.coprime_dvd_left
          (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k (m ^ 2))) (heq ▸ U.coprime_b)).symm
      have hirr := cyclotomic.irreducible_rat hd'_pos; have hd'_nz : NeZero d' := ⟨hd'_pos.ne'⟩
      have hmp : minpoly ℚ (ζ ^ k) = minpoly ℚ ((ζ ^ k) ^ U.b) :=
        (hζk_prim.minpoly_eq_cyclotomic_of_irreducible hirr).symm.trans
          (hζkb_prim.minpoly_eq_cyclotomic_of_irreducible hirr)
      rwa [← minpoly.dvd_iff, ← hmp, minpoly.dvd_iff] at h2
  let PK : K[X] := P.map (algebraMap ℚ K)
  let Qprod : K[X] := ∏ k ∈ Ico 1 (m ^ 2), (X - C (ζ ^ k))
  have hQ_dvd_PK : Qprod ∣ PK := prod_dvd_of_coprime
    (fun k₁ hk₁ k₂ hk₂ hne ↦ isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _
      (sub_ne_zero.mpr fun heq ↦ hne (hζ.injOn_pow (mem_coe.mpr (mem_range.mpr (mem_Ico.mp hk₁).2))
        (mem_coe.mpr (mem_range.mpr (mem_Ico.mp hk₂).2)) heq))))
    (fun k hk ↦ by rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]; exact haev_zero k hk)
  have hQ_deg : Qprod.natDegree = m ^ 2 - 1 := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp_rw [natDegree_X_sub_C]; simp
  have hPK_deg : PK.natDegree = m ^ 2 - 1 := le_antisymm (natDegree_map_le.trans (by omega))
    (hQ_deg ▸ natDegree_le_of_dvd hQ_dvd_PK (map_ne_zero hP_ne))
  rcases hQ_dvd_PK with ⟨R, hPK_eq⟩
  have hR_deg : R.natDegree = 0 := by
    have hQ_mon : Qprod.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    have h1 := natDegree_mul hQ_mon.ne_zero
      (fun h0 : R = 0 ↦ (map_ne_zero hP_ne : PK ≠ 0) (by
        dsimp only [PK] at hPK_eq; rw [hPK_eq, h0, mul_zero]))
    rw [← hPK_eq, hPK_deg, hQ_deg] at h1; omega
  obtain ⟨c₀, rfl⟩ := natDegree_eq_zero.mp hR_deg
  have hQ_eq_geom : Qprod = (∑ r ∈ range (m ^ 2), X ^ r).map (algebraMap ℚ K) := by
    have hX_split : (X ^ (m ^ 2) - 1 : K[X]) = (X - 1) * Qprod := by
      have hprod := prod_X_pow_sub_C_eq_prod_range
        (by simpa using hζ : IsPrimitiveRoot ζ (m ^ 2 * 1)) 0
      simp only [ZMod.val_zero, pow_zero, map_one, zero_add, mul_one] at hprod
      rw [hprod, (by ext x; simp only [mem_range, mem_insert, mem_Ico]; omega :
        range (m ^ 2) = insert 0 (Ico 1 (m ^ 2))), prod_insert (by simp)]; simp [Qprod]
    have hX_geom : (X ^ (m ^ 2) - 1 : K[X]) =
        (X - 1) * (∑ r ∈ range (m ^ 2), X ^ r).map (algebraMap ℚ K) := by
      rw [Polynomial.map_sum]; simp only [Polynomial.map_pow, Polynomial.map_X,
        ← geom_sum_mul, mul_comm]
    exact mul_left_cancel₀ (X_sub_C_ne_zero (1 : K)) (hX_split.symm.trans hX_geom)
  rw [hQ_eq_geom] at hPK_eq; have hev0 := congrArg (fun p : K[X] ↦ p.eval 0) hPK_eq
  have hgeom_eval0 : ((∑ r ∈ range (m ^ 2), (X ^ r : ℚ[X])).map (algebraMap ℚ K)).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, eval_finset_sum]
    simp only [eval_pow, eval_X, zero_pow_eq]; rw [sum_ite_eq']
    simp [show 0 < m ^ 2 by positivity]
  have hPK_eval0 : PK.eval 0 = algebraMap ℚ K (P.eval 0) := by
    dsimp only [PK]; rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, coeff_map]
  rw [eval_mul, eval_C, hPK_eval0, hgeom_eval0, one_mul] at hev0
  rw [← hev0, ← Polynomial.map_C, ← Polynomial.map_mul] at hPK_eq
  have hev1 := congrArg (fun p : ℚ[X] ↦ p.eval 1)
    (map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective hPK_eq)
  rw [hP_eval1, eval_mul, eval_C, eval_finset_sum] at hev1
  simp only [eval_pow, eval_X, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hev1
  push_cast at hev1
  have hP0_01 : P.eval 0 = 0 ∨ P.eval 0 = 1 := by
    dsimp only [P]; rw [eval_finset_sum]; simp only [eval_pow, eval_X, zero_pow_eq]
    by_cases h0I : (⟨0, NeZero.pos n₂⟩ : Fin n₂) ∈ I
    · right; rw [sum_eq_single ⟨0, NeZero.pos n₂⟩]
      · simp
      · intro i _ hi; rw [ite_eq_right_iff]; intro h; exact (hi (Fin.ext h)).elim
      · intro hnot; exact (hnot h0I).elim
    · left; rw [sum_eq_zero]; intro i hi; rw [ite_eq_right_iff]; intro h
      exact (h0I ((Fin.ext h : i = ⟨0, NeZero.pos n₂⟩) ▸ hi)).elim
  have hm_cast_ge : (2 : ℚ) ≤ m := Nat.cast_le.mpr hm_ge2
  rcases hP0_01 with h0 | h1 <;> [rw [h0, mul_zero] at hev1; rw [h1, mul_one] at hev1] <;> nlinarith

private lemma finrank_sub_duadic {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ n) :
    Module.finrank (ZMod 2) (oddLikeDuadicCode₁ sp δ) -
      Module.finrank (ZMod 2) (evenLikeDuadicCode₁ sp δ) = #sp.X := by
  rw [finrank_oddLikeDuadicCode₁ hn sp hδ, finrank_evenLikeDuadicCode₁ hn sp hδ]
  have := sp.card_X_add_two_mul_card_S₁; have := sp.two_dvd_add_card_X hn
  have := sp.two_dvd_sub_card_X hn; omega

private lemma cssStabilizerMinDist_duadic_eq_minOddLikeWeight {n : ℕ} [NeZero n]
    (hn : Odd n) (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {δ : E} (hδ : IsPrimitiveRoot δ n) :
    stabilizerMinDist
        (cssStabilizerGroup (oddLikeDuadicCode₁ sp δ) (evenLikeDuadicCode₁ sp δ)) #sp.X =
      minOddLikeWeightWrt δ sp.X (oddLikeDuadicCode₁ sp δ) := by
  let C₁ := oddLikeDuadicCode₁ sp δ; let D₁ := evenLikeDuadicCode₁ sp δ
  have hd_min := cssStabilizerMinDist_eq (evenLikeDuadicCode₁_lt_oddLikeDuadicCode₁ hn sp hδ)
  rw [finrank_sub_duadic hn sp hδ] at hd_min
  have hcop_neg1 : Nat.Coprime n (n - 1) := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn.pos).symm; conv_lhs => rw [hn_eq]
    exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (n - 1))
  have hb_cast : ((n - 1 : ℕ) : ZMod n) = -1 := eq_neg_of_add_eq_zero_left (by
    norm_cast; rw [Nat.sub_add_cancel hn.pos]; exact ZMod.natCast_self n)
  have hinv_neg1 :
      (((ZMod.unitOfCoprime (n - 1) hcop_neg1.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) = -1 := by
    have hmul : (ZMod.unitOfCoprime (n - 1) hcop_neg1.symm : ZMod n) *
        (((ZMod.unitOfCoprime (n - 1) hcop_neg1.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [ZMod.coe_unitOfCoprime, hb_cast] at hmul; linear_combination -hmul
  have hmap_neg : ∀ B : Finset (ZMod n),
      (cyclicCodeOfDefiningSet δ B).map (multiplierLinearEquiv n hcop_neg1).toLinearMap =
        cyclicCodeOfDefiningSet δ (B.image (-·)) := fun B ↦ by
    rw [map_multiplierLinearEquiv_cyclicCodeOfDefiningSet hcop_neg1 hδ B]
    congr 1; ext; simp [hinv_neg1]
  have hmap_C₂ : (oddLikeDuadicCode₂ sp δ).map
      (multiplierLinearEquiv n hcop_neg1).toLinearMap = Submodule.euclideanDual D₁ := by
    dsimp only [D₁]
    rw [oddLikeDuadicCode₂_def, hmap_neg, euclideanDual_evenLikeDuadicCode₁ hn sp hδ]
  have hmap_D₂ : (evenLikeDuadicCode₂ sp δ).map
      (multiplierLinearEquiv n hcop_neg1).toLinearMap = Submodule.euclideanDual C₁ := by
    dsimp only [C₁]; rw [evenLikeDuadicCode₂_def, hmap_neg, oddLikeDuadicCode₁_def,
      euclideanDual_cyclicCodeOfDefiningSet hn hδ sp.isTwoCosetUnion_S₁]
    congr 1; ext x; simp only [mem_image, mem_union, mem_sdiff, mem_univ, true_and]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, hyS₂ | hyX, rfl⟩ ⟨s₁, hs₁, h12⟩
      · exact disjoint_left.mp sp.disjoint_S₁_S₂ (neg_injective h12 ▸ hs₁) hyS₂
      · exact disjoint_left.mp sp.disjoint_X_S₁ hyX (neg_injective h12 ▸ hs₁)
    · have hmem : -x ∈ sp.X ∪ sp.S₁ ∪ sp.S₂ := sp.union_eq_univ ▸ mem_univ (-x)
      simp only [mem_union] at hmem; rcases hmem with (hX | hS₁) | hS₂
      · exact ⟨-x, Or.inr hX, neg_neg x⟩
      · exact absurd ⟨-x, hS₁, neg_neg x⟩ hx
      · exact ⟨-x, Or.inl hS₂, neg_neg x⟩
  have hrel1 := relMinWeight_eq_of_perm (multiplierPerm n hcop_neg1) hmap_C₂ hmap_D₂
  have hrel2 := relMinWeight_eq_of_perm (multiplierPerm n sp.coprime_b)
    (map_multiplierLinearEquiv_oddLikeDuadicCode₁ sp hδ)
    (map_multiplierLinearEquiv_evenLikeDuadicCode₁ sp hδ)
  rw [hd_min, ← hrel1, ← hrel2, min_self, ← minOddLikeWeightWrt_duadic_eq_relMinWeight sp δ]

private lemma isDegenerateStabilizer_of_evenLike_lt {n : ℕ} [NeZero n]
    (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} {d : ℕ}
    (hD_ne : evenLikeDuadicCode₁ sp δ ≠ ⊥)
    (hD_lt : Set.hammingMinDist (evenLikeDuadicCode₁ sp δ : Set (Fin n → ZMod 2)) < d) :
    IsDegenerateStabilizer
      (cssStabilizerGroup (oddLikeDuadicCode₁ sp δ) (evenLikeDuadicCode₁ sp δ)) d := by
  let C₁ := oddLikeDuadicCode₁ sp δ; let D₁ := evenLikeDuadicCode₁ sp δ
  obtain ⟨w_even, hw_mem, hw_ne, hw_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (E := D₁.toAddSubgroup) (linearCode_toAddSubgroup_ne_bot hD_ne)
  have hD₁C₁ : D₁ ≤ C₁ := by
    dsimp only [D₁, C₁]; rw [evenLikeDuadicCode₁_def, oddLikeDuadicCode₁_def]
    exact cyclicCodeOfDefiningSet_anti δ subset_union_left
  have hne1 : qubitPauliUnitary n w_even 0 ≠ 1 := fun h1 ↦ by
    have htr := congrArg (fun x : qubitPauliGroup n ↦ Matrix.trace
      (x.1.1 : Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ)) h1
    change Matrix.trace (qubitPauliOp n w_even 0) = Matrix.trace (1 : _) at htr
    rw [trace_qubitPauliOp, Matrix.trace_one, Fintype.card_fun] at htr
    simp only [Fintype.card_fin, Nat.cast_pow] at htr; split_ifs at htr with h0
    · exact hw_ne h0.1
    · exact pow_ne_zero n two_ne_zero htr.symm
  have hwt_eq : pauliWeight (qubitPauliUnitary n w_even 0) = hammingNorm w_even := by
    rw [pauliWeight_qubitPauliUnitary, hammingNorm]; congr 1; ext; simp
  rw [isDegenerateStabilizer_iff]
  refine ⟨qubitPauliUnitary n w_even 0, (mem_cssStabilizerGroup_iff hD₁C₁).mpr
    ⟨w_even, hw_mem, 0, (Submodule.euclideanDual C₁).zero_mem, rfl⟩, hne1, ?_⟩
  have hw_wt' : hammingNorm w_even = Set.hammingMinDist (D₁ : Set (Fin n → ZMod 2)) := hw_wt
  rwa [hwt_eq, hw_wt']

/-- **Corollary 1 (`\label{C:deg duadic}`)**: given positive odd `n₁, n₂`, $2$-splittings `T` of
`ZMod n₁` and `U` of `ZMod n₂` with `U.X = {0}`, either `T.b = U.b` or `Nat.Coprime n₁ n₂`,
and `#T.X * n₂ ≤ n₁`, any primitive `(n₁ * n₂)`-th root of unity `δ` over `ZMod 2` yields an
extended splitting `S` whose quantum CSS duadic code
`G = cssStabilizerGroup (oddLikeDuadicCode₁ S δ) (evenLikeDuadicCode₁ S δ)` has parameters
`[[n₁ * n₂, #T.X, d]]_2` with `n₂ < d` and is degenerate. -/
theorem exists_degenerate_quantum_duadic_of_extended {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂]
    (hn₁ : Odd n₁) (hn₂ : Odd n₂) (T : TwoSplitting n₁) (U : TwoSplitting n₂)
    (hU0 : U.X = {0}) (hmult : T.b = U.b ∨ Nat.Coprime n₁ n₂) (hcard : #T.X * n₂ ≤ n₁)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ (n₁ * n₂)) :
    ∃ (S : TwoSplitting (n₁ * n₂)) (d : ℕ), S.X = extendedSplittingX n₁ n₂ T.X ∧
      S.S₁ = extendedSplittingSide n₁ n₂ T.S₁ U.S₁ ∧
      S.S₂ = extendedSplittingSide n₁ n₂ T.S₂ U.S₂ ∧
      IsQuantumStabilizerCode
        (cssStabilizerGroup (oddLikeDuadicCode₁ S δ) (evenLikeDuadicCode₁ S δ)) #T.X d ∧
      n₂ < d ∧
      IsDegenerateStabilizer
        (cssStabilizerGroup (oddLikeDuadicCode₁ S δ) (evenLikeDuadicCode₁ S δ)) d := by
  obtain ⟨b, hcop, hb₁, hb₂⟩ :=
    exists_common_multiplier_of_eq_or_coprime T.coprime_b U.coprime_b hmult
  let S := extendedTwoSplitting hn₁ hn₂ T U hU0 b hcop hb₁ hb₂
  have hSX_card : #S.X = #T.X := card_extendedTwoSplitting_X hn₁ hn₂ T U hU0 b hcop hb₁ hb₂
  have hS_card : #(fixSet S.b (n₁ * n₂)) = #T.X :=
    (congrArg Finset.card (twoSplitting_X_eq_fixSet (hn₁.mul hn₂) S)).symm.trans hSX_card
  obtain ⟨hqsc, hsq, _⟩ := quantum_duadic_code_params (hn₁.mul hn₂) hδ S
  rw [hS_card] at hqsc hsq
  generalize hd_def : stabilizerMinDist
    (cssStabilizerGroup (oddLikeDuadicCode₁ S δ) (evenLikeDuadicCode₁ S δ)) #T.X = d at hqsc hsq
  obtain ⟨a, b', hgap, hb'_le, havoid⟩ := exists_gap_in_twoSplitting_X hn₁ hn₂.pos T hcard
  have hn₂_pos : 1 ≤ n₂ := hn₂.pos
  have hn₂_ge3 : 3 ≤ n₂ := by
    have := U.card_X_add_two_mul_card_S₁; have : #U.X = 1 := by rw [hU0, card_singleton]
    have := U.nonempty_S₁.card_pos; omega
  have hstep_mul : n₂ * a + n₂ ≤ n₂ * b' :=
    (show n₂ * a + n₂ = n₂ * (a + 1) by ring) ▸ Nat.mul_le_mul_left n₂ (by omega)
  have hhi_lt : n₂ * b' - 1 < n₁ * n₂ := by
    have : n₂ * b' ≤ n₂ * n₁ := Nat.mul_le_mul_left n₂ hb'_le; rw [mul_comm n₁ n₂]; omega
  have hbch := bch_gap_lower_bound (hn₁.mul hn₂) S hδ (lo := n₂ * a + 1) (hi := n₂ * b' - 1)
    (by omega) hhi_lt (by omega)
    (fun m hlo hhi ↦ by
      dsimp only [S]; rw [extendedTwoSplitting_X]; exact havoid m (mem_Icc.mpr ⟨hlo, hhi⟩))
  have hspan_eq : (n₂ * b' - 1) - (n₂ * a + 1) + 2 = n₂ * (b' - a) := by
    have := (Nat.mul_sub_left_distrib n₂ b' a).symm; omega
  rw [hspan_eq] at hbch
  have hn₂_sq_le : n₂ ^ 2 ≤ d ^ 2 :=
    ((sq n₂).symm ▸ Nat.mul_le_mul_left n₂ (by omega : n₂ ≤ b' - a) |>.trans hbch).trans hsq
  have hn₂_lt_d : n₂ < d := by
    refine lt_of_le_of_ne ((Nat.pow_le_pow_iff_left two_ne_zero).mp hn₂_sq_le) fun hd_eq ↦ ?_
    have hd_eq_do : d = minOddLikeWeightWrt δ S.X (oddLikeDuadicCode₁ S δ) := by
      have h1 := cssStabilizerMinDist_duadic_eq_minOddLikeWeight (hn₁.mul hn₂) S hδ
      rwa [hSX_card, hd_def] at h1
    have hdoT_sq : n₂ ≤ (minOddLikeWeightWrt (δ ^ n₂) T.X (oddLikeDuadicCode₁ T (δ ^ n₂))) ^ 2 := by
      have h1 := hammingMinDist_inf_le_sq_minOddLikeWeight_one hn₁ T
        (isPrimitiveRoot_pow_right_of_mul hn₂.pos hδ)
      rw [inf_oddLikeDuadicCodes_eq_cyclicCodeOfDefiningSet_compl_X] at h1
      conv_lhs at h1 => rw [twoSplitting_X_eq_fixSet hn₁ T]
      have hbchT := bch_gap_lower_bound hn₁ T (isPrimitiveRoot_pow_right_of_mul hn₂.pos hδ)
        (lo := a + 1) (hi := b' - 1) (by omega) (by omega) (by omega) fun m hlo hhi hmT ↦ by
          have := Nat.mul_le_mul_left n₂ hlo; have := Nat.mul_le_mul_left n₂ hhi
          have : n₂ * (a + 1) = n₂ * a + n₂ := by ring
          have : n₂ * (b' - 1) = n₂ * b' - n₂ := by rw [Nat.mul_sub_left_distrib, mul_one]
          refine havoid (n₂ * m) (mem_Icc.mpr ⟨by omega, by omega⟩)
            ((mem_extendedSplittingX_iff _ _ _ _).mpr ⟨(m : ZMod n₁), hmT, ?_⟩)
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), mul_comm m n₂]
      exact ((by omega : n₂ ≤ (b' - 1) - (a + 1) + 2).trans hbchT).trans h1
    have hmul := Nat.mul_lt_mul_of_le_of_lt hdoT_sq
      (sq_lt_minOddLikeWeight_of_X_eq_singleton hn₂ U hU0
        (isPrimitiveRoot_pow_left_of_mul hn₁.pos hδ))
      (hn₂.pos.trans_le hdoT_sq)
    rw [← mul_pow, ← minOddLikeWeight_extended_eq hn₁ hn₂ T U hU0 S
      (extendedTwoSplitting_X _ _ _ _ _ _ _ _ _) (extendedTwoSplitting_S₁ _ _ _ _ _ _ _ _ _) hδ,
      ← hd_eq_do, hd_eq] at hmul
    simp [sq] at hmul
  obtain ⟨hD₁_pos, hD₁_le, hU_lt⟩ := hammingMinDist_evenLikeDuadic_extended_le hn₁ hn₂ T U hU0 S
    (extendedTwoSplitting_X _ _ _ _ _ _ _ _ _) (extendedTwoSplitting_S₁ _ _ _ _ _ _ _ _ _) hδ
  exact ⟨S, d, extendedTwoSplitting_X _ _ _ _ _ _ _ _ _,
    extendedTwoSplitting_S₁ _ _ _ _ _ _ _ _ _, extendedTwoSplitting_S₂ _ _ _ _ _ _ _ _ _,
    hqsc, hn₂_lt_d,
    isDegenerateStabilizer_of_evenLike_lt S (ne_bot_of_hammingMinDist_pos hD₁_pos)
      ((hD₁_le.trans_lt hU_lt).trans hn₂_lt_d)⟩

/-! ### 5. Infinite families and concrete examples (lines 506–527) -/

private lemma char2_two_eq_zero (E : Type*) [Ring E] [Algebra (ZMod 2) E] : (2 : E) = 0 :=
  (map_ofNat (algebraMap (ZMod 2) E) 2).symm.trans (map_zero (algebraMap (ZMod 2) E))

private lemma char2_frob_step {E : Type*} [CommRing E] [Algebra (ZMod 2) E] {a : E} {k₁ k₂ : ℕ}
    (h : 1 + a ^ k₁ + a ^ k₂ = 0) : 1 + (a ^ 2) ^ k₁ + (a ^ 2) ^ k₂ = 0 := by
  have hsq : (1 : E) ^ 2 + (a ^ k₁) ^ 2 + (a ^ k₂) ^ 2 =
      (1 + a ^ k₁ + a ^ k₂) ^ 2 - 2 * (a ^ k₁ + a ^ k₁ * a ^ k₂ + a ^ k₂) := by ring
  rw [h, char2_two_eq_zero E] at hsq
  have h2 : 1 + (a ^ 2) ^ k₁ + (a ^ 2) ^ k₂ = (1 : E) ^ 2 + (a ^ k₁) ^ 2 + (a ^ k₂) ^ 2 := by
    simp only [one_pow, ← pow_mul, mul_comm]
  rw [h2, hsq]; ring

private lemma aeval_supp3 {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (w : Fin n → ZMod 2) (i₀ i₁ i₂ : Fin n) (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (hw : ∀ i : Fin n, w i = if i = i₀ ∨ i = i₁ ∨ i = i₂ then 1 else 0) (x : E) :
    aeval x (codewordToPoly w) = x ^ (i₀ : ℕ) + x ^ (i₁ : ℕ) + x ^ (i₂ : ℕ) := by
  rw [aeval_codewordToPoly]; simp_rw [hw, apply_ite (algebraMap (ZMod 2) E), map_one, map_zero,
    ite_mul, one_mul, zero_mul, sum_ite, sum_const_zero, add_zero]
  rw [show (univ.filter fun i : Fin n ↦ i = i₀ ∨ i = i₁ ∨ i = i₂) = {i₀, i₁, i₂} by ext; simp,
    sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton, add_assoc]

private lemma hammingNorm_le_three_supp {n : ℕ} (w : Fin n → ZMod 2) (i₀ i₁ i₂ : Fin n)
    (hw : ∀ i : Fin n, w i = if i = i₀ ∨ i = i₁ ∨ i = i₂ then 1 else 0) : hammingNorm w ≤ 3 := by
  rw [hammingNorm]; refine (card_le_card (s := univ.filter fun i ↦ w i ≠ 0) (t := {i₀, i₁, i₂})
    fun i hi ↦ ?_).trans ((card_insert_le _ _).trans (by
      have := card_insert_le i₁ {i₂}; simp only [card_singleton] at this; omega))
  simp only [mem_filter, mem_univ, true_and, hw, mem_insert, mem_singleton] at hi ⊢
  split_ifs at hi with hmem
  · exact hmem
  · exact (hi rfl).elim

private lemma minOddLikeWeight_eq_three_of_witness {n : ℕ} [NeZero n] (hn : Odd n)
    (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E}
    (hα : IsPrimitiveRoot α n) (u : Fin n → ZMod 2) (hu_wt : hammingNorm u ≤ 3)
    (hu_mem : u ∈ oddLikeDuadicCode₁ sp α) (hu_odd : ¬ IsEvenLikeWrt α sp.X u)
    (h12 : ∀ k ∈ Icc (1 : ℤ) 2, (k : ZMod n) ∈ sp.S₁) :
    minOddLikeWeightWrt α sp.X (oddLikeDuadicCode₁ sp α) = 3 := by
  have hC_ne : cyclicCodeOfDefiningSet α sp.S₁ ≠ ⊥ := fun hbot ↦
    hu_odd ((by rw [oddLikeDuadicCode₁_def, hbot] at hu_mem; exact hu_mem : u = 0) ▸
      isEvenLikeWrt_zero α _)
  have hbch := bch_bound_cyclicCodeOfDefiningSet hn hα sp.isTwoCosetUnion_S₁
    (a := 1) (b := 2) (by decide) h12 hC_ne
  have h1 := hammingMinDist_le_relMinWeight (evenLikeDuadicCode₁_lt_oddLikeDuadicCode₁ hn sp hα)
  rw [← minOddLikeWeightWrt_duadic_eq_relMinWeight sp α] at h1
  rw [← oddLikeDuadicCode₁_def] at hbch
  exact le_antisymm ((minOddLikeWeightWrt_le hu_mem hu_odd).trans hu_wt) (hbch.trans h1)

private lemma duadic_qsc_of_do_eq_three {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ n)
    (hdo : minOddLikeWeightWrt δ sp.X (oddLikeDuadicCode₁ sp δ) = 3) :
    IsQuantumStabilizerCode
      (cssStabilizerGroup (oddLikeDuadicCode₁ sp δ) (evenLikeDuadicCode₁ sp δ)) #sp.X 3 := by
  have hD₁C₁ := evenLikeDuadicCode₁_lt_oddLikeDuadicCode₁ hn sp hδ
  have hqsc := css_isQuantumStabilizerCode hD₁C₁
  rwa [← cssStabilizerMinDist_eq hD₁C₁, finrank_sub_duadic hn sp hδ,
    cssStabilizerMinDist_duadic_eq_minOddLikeWeight hn sp hδ, hdo] at hqsc

/-- The length-`7` quadratic residue $2$-splitting `({0}, {1, 2, 4}, {3, 5, 6})` given by
`μ_{-1}` (`b = 6`). -/
def sevenQRTwoSplitting : TwoSplitting 7 :=
  ⟨{0}, {1, 2, 4}, {3, 5, 6}, 6,
    (isTwoCosetUnion_iff_mul_two (by decide : Odd 7) _).mpr (by decide),
    (isTwoCosetUnion_iff_mul_two (by decide : Odd 7) _).mpr (by decide),
    (isTwoCosetUnion_iff_mul_two (by decide : Odd 7) _).mpr (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, fun s hs ↦ by
      have hs0 : s = 0 := mem_singleton.mp hs; subst hs0; rw [ZMod.cyclotomicCoset_def]; decide⟩

private lemma exists_seven_qr_witnesses {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α 7) :
    ∃ (w₃ w₄ : Fin 7 → ZMod 2), hammingNorm w₃ ≤ 3 ∧ hammingNorm w₄ ≤ 4 ∧ w₄ ≠ 0 ∧
      w₃ ∈ oddLikeDuadicCode₁ sevenQRTwoSplitting α ∧
      ¬ IsEvenLikeWrt α sevenQRTwoSplitting.X w₃ ∧
      w₄ ∈ evenLikeDuadicCode₁ sevenQRTwoSplitting α := by
  have htwo := char2_two_eq_zero E
  have h0ne : (1 : E) + 1 + 1 ≠ 0 := fun h0 ↦ one_ne_zero (α := E) (by linear_combination h0 - htwo)
  have h1 : (1 - α) * (1 + α + α ^ 2 + α ^ 3 + α ^ 4 + α ^ 5 + α ^ 6) = 1 - α ^ 7 := by ring
  rw [sub_eq_zero.mpr hα.pow_eq_one.symm] at h1
  have hgeom := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (hα.ne_one (by decide)).symm)
  have hprod : (1 + α + α ^ 3) * (1 + α ^ 2 + α ^ 3) =
      (1 + α + α ^ 2 + α ^ 3 + α ^ 4 + α ^ 5 + α ^ 6) + 2 * α ^ 3 := by ring
  rw [hgeom, htwo, zero_mul, add_zero] at hprod
  have hgo : ∀ (w₃ w₄ : Fin 7 → ZMod 2) (i₁ i₂ j₁ j₂ j₃ : Fin 7),
      0 ≠ i₁ ∧ 0 ≠ i₂ ∧ i₁ ≠ i₂ ∧ 0 ≠ j₁ ∧ 0 ≠ j₂ ∧ 0 ≠ j₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ →
      ((i₁ : ℕ) = 1 ∧ (i₂ : ℕ) = 3 ∧ (j₁ : ℕ) = 2 ∧ (j₂ : ℕ) = 3 ∧ (j₃ : ℕ) = 4) ∨
        ((i₁ : ℕ) = 2 ∧ (i₂ : ℕ) = 3 ∧ (j₁ : ℕ) = 1 ∧ (j₂ : ℕ) = 2 ∧ (j₃ : ℕ) = 4) →
      (∀ i : Fin 7, w₃ i = if i = 0 ∨ i = i₁ ∨ i = i₂ then 1 else 0) →
      (∀ i : Fin 7, w₄ i = if i = 0 ∨ i = j₁ ∨ i = j₂ ∨ i = j₃ then 1 else 0) →
      w₄ ≠ 0 → 1 + α ^ (i₁ : ℕ) + α ^ (i₂ : ℕ) = 0 →
      ∃ (w₃ w₄ : Fin 7 → ZMod 2), hammingNorm w₃ ≤ 3 ∧ hammingNorm w₄ ≤ 4 ∧ w₄ ≠ 0 ∧
        w₃ ∈ oddLikeDuadicCode₁ sevenQRTwoSplitting α ∧
        ¬ IsEvenLikeWrt α sevenQRTwoSplitting.X w₃ ∧
        w₄ ∈ evenLikeDuadicCode₁ sevenQRTwoSplitting α := by
    rintro w₃ w₄ i₁ i₂ j₁ j₂ j₃ ⟨h01, h02, h12, hj01, hj02, hj03, hj12, hj13, hj23⟩
      hidx hw₃ hw₄ h40 hr1
    have h4 : hammingNorm w₄ ≤ 4 := by
      rw [hammingNorm]; refine (card_le_card (s := univ.filter fun i ↦ w₄ i ≠ 0)
        (t := {0, j₁, j₂, j₃}) fun i hi ↦ ?_).trans ?_
      · simp only [mem_filter, mem_univ, true_and, hw₄, mem_insert, mem_singleton] at hi ⊢
        split_ifs at hi with hmem
        · exact hmem
        · exact (hi rfl).elim
      · rw [card_insert_of_notMem (by simp [hj01, hj02, hj03]),
          card_insert_of_notMem (by simp [hj12, hj13]), card_insert_of_notMem (by simp [hj23]),
          card_singleton]
    have hr2 := char2_frob_step hr1
    have hr4 : 1 + (α ^ 4) ^ (i₁ : ℕ) + (α ^ 4) ^ (i₂ : ℕ) = 0 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact char2_frob_step hr2
    have hev_root : ∀ (z : E), 1 + z ^ (i₁ : ℕ) + z ^ (i₂ : ℕ) = 0 →
        1 + z ^ (j₁ : ℕ) + z ^ (j₂ : ℕ) + z ^ (j₃ : ℕ) = 0 := fun z hz ↦ by
      rcases hidx with ⟨hi1, hi2, hj1, hj2, hj3⟩ | ⟨hi1, hi2, hj1, hj2, hj3⟩
      · rw [hi1, hi2] at hz; rw [hj1, hj2, hj3]; linear_combination (1 + z) * hz - z * htwo
      · rw [hi1, hi2] at hz; rw [hj1, hj2, hj3]; linear_combination (1 + z) * hz - z ^ 3 * htwo
    have haev4 : ∀ x : E, aeval x (codewordToPoly w₄) =
        1 + x ^ (j₁ : ℕ) + x ^ (j₂ : ℕ) + x ^ (j₃ : ℕ) := fun x ↦ by
      rw [aeval_codewordToPoly]; simp_rw [hw₄, apply_ite (algebraMap (ZMod 2) E), map_one, map_zero,
        ite_mul, one_mul, zero_mul, sum_ite, sum_const_zero, add_zero]
      rw [show (univ.filter fun i : Fin 7 ↦ i = 0 ∨ i = j₁ ∨ i = j₂ ∨ i = j₃) = {0, j₁, j₂, j₃} by
          ext; simp, sum_insert (by simp [hj01, hj02, hj03]), sum_insert (by simp [hj12, hj13]),
        sum_insert (by simp [hj23]), sum_singleton]; simp only [Fin.val_zero, pow_zero]; ring
    refine ⟨w₃, w₄, hammingNorm_le_three_supp w₃ 0 i₁ i₂ hw₃, h4, h40,
      by rw [oddLikeDuadicCode₁_def, mem_cyclicCodeOfDefiningSet]; intro s hs
         rw [aeval_supp3 w₃ 0 i₁ i₂ h01 h02 h12 hw₃]; simp only [Fin.val_zero, pow_zero]
         have hs' : s ∈ ({1, 2, 4} : Finset (ZMod 7)) := hs; fin_cases hs'
         · rw [show (1 : ZMod 7).val = 1 from rfl, pow_one]; exact hr1
         · exact (show (2 : ZMod 7).val = 2 from rfl) ▸ hr2
         · exact (show (4 : ZMod 7).val = 4 from rfl) ▸ hr4,
      by rw [isEvenLikeWrt_def]; push Not; refine ⟨0, mem_singleton_self 0, ?_⟩
         rw [aeval_supp3 w₃ 0 i₁ i₂ h01 h02 h12 hw₃]; simp [h0ne],
      by rw [evenLikeDuadicCode₁_def, mem_cyclicCodeOfDefiningSet]; intro s hs
         rw [haev4]; have hs' : s ∈ ({1, 2, 4} : Finset (ZMod 7)) ∪ {0} := hs; fin_cases hs'
         · rw [show (1 : ZMod 7).val = 1 from rfl, pow_one]; exact hev_root α hr1
         · exact (show (2 : ZMod 7).val = 2 from rfl) ▸ hev_root (α ^ 2) hr2
         · exact (show (4 : ZMod 7).val = 4 from rfl) ▸ hev_root (α ^ 4) hr4
         · simp only [ZMod.val_zero, pow_zero, one_pow]; linear_combination 2 * htwo⟩
  rcases mul_eq_zero.mp hprod with hr1 | hr1
  · exact hgo ![1, 1, 0, 1, 0, 0, 0] ![1, 0, 1, 1, 1, 0, 0] 1 3 2 3 4 (by decide)
      (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> decide) (by decide) (by simpa using hr1)
  · exact hgo ![1, 0, 1, 1, 0, 0, 0] ![1, 1, 1, 0, 1, 0, 0] 2 3 1 2 4 (by decide)
      (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> decide) (by decide) (by simpa using hr1)

/-- **Length-`7` QR quantum duadic code** (line 506): `sevenQRTwoSplitting` yields a non-degenerate
`[[7, 1, 3]]_2` quantum CSS duadic code with `d(C_U) = d_o(C_U) = 3` and even-like minimum
distance `d(D_U) = 4`. -/
theorem seven_qr_duadic_params {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α 7) :
    let U := sevenQRTwoSplitting; let C_U := oddLikeDuadicCode₁ U α
    let D_U := evenLikeDuadicCode₁ U α; let G := cssStabilizerGroup C_U D_U
    IsQuantumStabilizerCode G 1 3 ∧ Set.hammingMinDist (C_U : Set (Fin 7 → ZMod 2)) = 3 ∧
      minOddLikeWeightWrt α U.X C_U = 3 ∧
      Set.hammingMinDist (D_U : Set (Fin 7 → ZMod 2)) = 4 ∧ ¬ IsDegenerateStabilizer G 3 := by
  intro U C_U D_U G
  obtain ⟨w₃, w₄, hw₃_wt, hw₄_wt, hw₄_ne, hw₃_mem, hw₃_odd, hw₄_mem⟩ := exists_seven_qr_witnesses hα
  have hD₁C₁ : D_U < C_U := evenLikeDuadicCode₁_lt_oddLikeDuadicCode₁ (by decide : Odd 7) U hα
  have hdo_eq : minOddLikeWeightWrt α U.X C_U = 3 :=
    minOddLikeWeight_eq_three_of_witness (by decide) U hα w₃ hw₃_wt hw₃_mem hw₃_odd
      (fun k hk ↦ by fin_cases hk <;> decide)
  have hCU_le : Set.hammingMinDist (C_U : Set (Fin 7 → ZMod 2)) ≤ 3 := by
    have h1 := hammingMinDist_le_relMinWeight hD₁C₁
    rwa [← minOddLikeWeightWrt_duadic_eq_relMinWeight U α, hdo_eq] at h1
  have hCU_dist : Set.hammingMinDist (C_U : Set (Fin 7 → ZMod 2)) = 3 := by
    refine le_antisymm hCU_le ?_; have h1 := bch_bound_cyclicCodeOfDefiningSet (by decide : Odd 7)
      hα U.isTwoCosetUnion_S₁ (a := 1) (b := 2) (by decide) (fun k hk ↦ by fin_cases hk <;> decide)
      (fun hbot ↦ hw₃_odd ((by
        have hm : w₃ ∈ oddLikeDuadicCode₁ U α := hw₃_mem
        rw [oddLikeDuadicCode₁_def, hbot] at hm; exact hm : w₃ = 0) ▸ isEvenLikeWrt_zero α U.X))
    rwa [← oddLikeDuadicCode₁_def] at h1
  have hDU_ne : D_U ≠ ⊥ := fun hbot ↦ hw₄_ne (by
    dsimp only [D_U] at hbot; rw [hbot] at hw₄_mem; exact hw₄_mem)
  have hDU_lb : 4 ≤ Set.hammingMinDist (D_U : Set (Fin 7 → ZMod 2)) := by
    have h1 := bch_bound_cyclicCodeOfDefiningSet (by decide : Odd 7) hα
      (U.isTwoCosetUnion_S₁.union U.isTwoCosetUnion_X) (a := 0) (b := 2) (by decide)
      (fun k hk ↦ by fin_cases hk <;> decide) (by rwa [← evenLikeDuadicCode₁_def])
    rwa [← evenLikeDuadicCode₁_def] at h1
  have hDU_dist := le_antisymm
    ((Set.hammingMinDist_le_hammingNorm D_U.zero_mem hw₄_mem hw₄_ne).trans hw₄_wt) hDU_lb
  refine ⟨duadic_qsc_of_do_eq_three (by decide : Odd 7) U hα hdo_eq, hCU_dist, hdo_eq, hDU_dist, ?_⟩
  rw [isDegenerateStabilizer_iff]; rintro ⟨g, hgG, hg1, hwt⟩
  obtain ⟨u, huD, v, hvC, rfl⟩ := (mem_cssStabilizerGroup_iff hD₁C₁.le).mp hgG
  have hu0 : u = 0 := by_contra fun hu_ne ↦ by
    have := hDU_dist ▸ Set.hammingMinDist_le_hammingNorm D_U.zero_mem huD hu_ne
    have := hammingNorm_le_pauliWeight_left 7 u v; omega
  have hv0 : v = 0 := by_contra fun hv_ne ↦ by
    have hdual : Submodule.euclideanDual C_U = D_U := by
      dsimp only [C_U, D_U]; rw [oddLikeDuadicCode₁_def, evenLikeDuadicCode₁_def,
        euclideanDual_cyclicCodeOfDefiningSet (by decide : Odd 7) hα U.isTwoCosetUnion_S₁]
      congr 1; decide
    have := hDU_dist ▸ Set.hammingMinDist_le_hammingNorm D_U.zero_mem (hdual ▸ hvC) hv_ne
    have := hammingNorm_le_pauliWeight_right 7 u v; omega
  subst hu0 hv0; exact hg1 (by apply Subtype.ext; apply Subtype.ext; simp)

private def extendBySevenPair {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    (hb : sp.b = 6 ∨ sp.b = 104) : TwoSplitting (n * 7) :=
  extendedTwoSplitting hn (by decide : Odd 7) sp sevenQRTwoSplitting rfl sp.b
    (Nat.coprime_mul_iff_left.mpr ⟨sp.coprime_b, by rcases hb with h | h <;> rw [h] <;> decide⟩)
    rfl (by rcases hb with h | h <;> rw [h] <;> decide)

private lemma extendBySevenPair_b {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    (hb : sp.b = 6 ∨ sp.b = 104) : (extendBySevenPair hn sp hb).b = sp.b :=
  extendedTwoSplitting_b _ _ _ _ _ _ _ _ _

private lemma extendBySevenPair_X {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    (hb : sp.b = 6 ∨ sp.b = 104) :
    (extendBySevenPair hn sp hb).X = extendedSplittingX n 7 sp.X :=
  extendedTwoSplitting_X _ _ _ _ _ _ _ _ _

private lemma extendBySevenPair_S₁ {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    (hb : sp.b = 6 ∨ sp.b = 104) :
    (extendBySevenPair hn sp hb).S₁ = extendedSplittingSide n 7 sp.S₁ sevenQRTwoSplitting.S₁ :=
  extendedTwoSplitting_S₁ _ _ _ _ _ _ _ _ _

private lemma extendBySevenPair_step {n m Xcard : ℕ} [NeZero n] (hn : Odd n) (prev : TwoSplitting n)
    (hb : prev.b = 6 ∨ prev.b = 104) (hXc : #prev.X = Xcard) (hm2 : 2 ≤ m)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {δ : E} (hδ : IsPrimitiveRoot δ (n * 7))
    (hprev : minOddLikeWeightWrt (δ ^ 7) prev.X (oddLikeDuadicCode₁ prev (δ ^ 7)) = m) :
    let curr := extendBySevenPair hn prev hb
    let C_S := oddLikeDuadicCode₁ curr δ; let D_S := evenLikeDuadicCode₁ curr δ
    let G := cssStabilizerGroup C_S D_S
    IsQuantumStabilizerCode G Xcard (m * 3) ∧ minOddLikeWeightWrt δ curr.X C_S = m * 3 ∧
      Set.hammingMinDist (D_S : Set (Fin (n * 7) → ZMod 2)) = 4 ∧
      IsDegenerateStabilizer G (m * 3) := by
  intro curr C_S D_S G
  have hcurr_Xc : #curr.X = Xcard :=
    (card_extendedTwoSplitting_X hn (by decide : Odd 7) prev sevenQRTwoSplitting rfl
      prev.b _ rfl _).trans hXc
  obtain ⟨_, _, hdo_U, hDU_U, _⟩ :=
    seven_qr_duadic_params (isPrimitiveRoot_pow_left_of_mul hn.pos hδ)
  have hdo_curr : minOddLikeWeightWrt δ curr.X C_S = m * 3 :=
    (minOddLikeWeight_extended_eq hn (by decide : Odd 7) prev sevenQRTwoSplitting rfl curr
      (extendedTwoSplitting_X _ _ _ _ _ _ _ _ _)
      (extendedTwoSplitting_S₁ _ _ _ _ _ _ _ _ _) hδ).trans (by rw [hprev, hdo_U])
  have hD₁C₁ : D_S < C_S := evenLikeDuadicCode₁_lt_oddLikeDuadicCode₁ (hn.mul (by decide)) curr hδ
  have hmin := cssStabilizerMinDist_duadic_eq_minOddLikeWeight (hn.mul (by decide)) curr hδ
  rw [hcurr_Xc, hdo_curr] at hmin
  have hqsc := css_isQuantumStabilizerCode hD₁C₁
  rw [← cssStabilizerMinDist_eq hD₁C₁, finrank_sub_duadic (hn.mul (by decide)) curr hδ,
    hcurr_Xc, hmin] at hqsc
  obtain ⟨hDS_pos, hDS_le, _⟩ := hammingMinDist_evenLikeDuadic_extended_le hn (by decide : Odd 7)
    prev sevenQRTwoSplitting rfl curr (extendedTwoSplitting_X _ _ _ _ _ _ _ _ _)
    (extendedTwoSplitting_S₁ _ _ _ _ _ _ _ _ _) hδ
  rw [hDU_U] at hDS_le; have hDS_ne : D_S ≠ ⊥ := ne_bot_of_hammingMinDist_pos hDS_pos
  have hDS_lb : 4 ≤ Set.hammingMinDist (D_S : Set (Fin (n * 7) → ZMod 2)) := by
    have h1 := bch_bound_cyclicCodeOfDefiningSet (hn.mul (by decide)) hδ
      (curr.isTwoCosetUnion_S₁.union curr.isTwoCosetUnion_X) (a := 0) (b := 2) (by decide)
      (fun r hr ↦ by
        rcases mem_Icc.mp hr with ⟨_, _⟩
        obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        · dsimp only [curr]; rw [extendBySevenPair_X]
          exact mem_union_right _ ((mem_extendedSplittingX_iff _ _ _ _).mpr
            ⟨0, (twoSplitting_X_eq_fixSet hn prev) ▸ zero_mem_fixSet hn, by simp⟩)
        · dsimp only [curr]; rw [extendBySevenPair_S₁]
          exact mem_union_left _ ((mem_extendedSplittingSide_iff _ _ _ _ _).mpr
            (Or.inr ⟨1, by decide, 0, mem_range.mpr hn.pos, by
              change (((1 : ZMod 7).val + 0 * 7 : ℕ) : ZMod (n * 7)) = ((1 : ℤ) : ZMod (n * 7))
              rw [show ((1 : ZMod 7).val + 0 * 7 : ℕ) = 1 from rfl]; norm_num⟩))
        · dsimp only [curr]; rw [extendBySevenPair_S₁]
          exact mem_union_left _ ((mem_extendedSplittingSide_iff _ _ _ _ _).mpr
            (Or.inr ⟨2, by decide, 0, mem_range.mpr hn.pos, by
              change (((2 : ZMod 7).val + 0 * 7 : ℕ) : ZMod (n * 7)) = ((2 : ℤ) : ZMod (n * 7))
              rw [show ((2 : ZMod 7).val + 0 * 7 : ℕ) = 2 from rfl]; norm_num⟩)))
      (by rwa [← evenLikeDuadicCode₁_def])
    rwa [← evenLikeDuadicCode₁_def] at h1
  have hDS_eq := le_antisymm hDS_le hDS_lb
  refine ⟨hqsc, hdo_curr, hDS_eq, isDegenerateStabilizer_of_evenLike_lt curr hDS_ne ?_⟩
  change Set.hammingMinDist (D_S : Set (Fin (n * 7) → ZMod 2)) < m * 3; rw [hDS_eq]; omega

section Families

universe u

private def iterSevenMul (n₀ : ℕ) : ℕ → ℕ
  | 0 => n₀
  | k + 1 => iterSevenMul n₀ k * 7

private lemma iterSevenMul_eq (n₀ k : ℕ) : iterSevenMul n₀ k = 7 ^ k * n₀ := by
  induction k with | zero => simp [iterSevenMul] | succ k ih => rw [iterSevenMul, ih]; ring

private lemma iterSevenMul_odd {n₀ : ℕ} (hn₀ : Odd n₀) (k : ℕ) : Odd (iterSevenMul n₀ k) := by
  induction k with | zero => exact hn₀ | succ k ih => exact ih.mul (by decide : Odd 7)

private lemma iterSevenMul_nz {n₀ : ℕ} [NeZero n₀] (k : ℕ) : NeZero (iterSevenMul n₀ k) :=
  ⟨(iterSevenMul_eq n₀ k ▸ mul_ne_zero (pow_ne_zero k (by decide)) (NeZero.ne n₀))⟩

private def iterSevenSplitting (n₀ : ℕ) [NeZero n₀] (hn₀ : Odd n₀) (sp₀ : TwoSplitting n₀)
    (hb₀ : sp₀.b = 6 ∨ sp₀.b = 104) : (k : ℕ) →
    { sp : @TwoSplitting (iterSevenMul n₀ k) (iterSevenMul_nz k) //
      @TwoSplitting.b _ (iterSevenMul_nz k) sp = sp₀.b }
  | 0 => ⟨sp₀, rfl⟩
  | k + 1 =>
    let prev := iterSevenSplitting n₀ hn₀ sp₀ hb₀ k
    ⟨@extendBySevenPair _ (iterSevenMul_nz k) (iterSevenMul_odd hn₀ k) prev.1
      (by rw [prev.2]; exact hb₀),
      (@extendBySevenPair_b _ (iterSevenMul_nz k) (iterSevenMul_odd hn₀ k) prev.1 _).trans prev.2⟩

private lemma iterSevenSplitting_cardX (n₀ : ℕ) [NeZero n₀] (hn₀ : Odd n₀) (sp₀ : TwoSplitting n₀)
    (hb₀ : sp₀.b = 6 ∨ sp₀.b = 104) (k : ℕ) :
    #(@TwoSplitting.X _ (iterSevenMul_nz k) (iterSevenSplitting n₀ hn₀ sp₀ hb₀ k).1) = #sp₀.X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have := iterSevenMul_nz (n₀ := n₀) k
    exact (card_extendedTwoSplitting_X (iterSevenMul_odd hn₀ k) (by decide : Odd 7) _
      sevenQRTwoSplitting rfl _ _ rfl (by
        have hb := (iterSevenSplitting n₀ hn₀ sp₀ hb₀ k).2
        rcases hb₀ with h | h <;> rw [hb, h] <;> decide)).trans ih

private lemma iterSevenSplitting_family (n₀ Xcard : ℕ) [NeZero n₀] (hn₀ : Odd n₀)
    (sp₀ : TwoSplitting n₀) (hb₀ : sp₀.b = 6 ∨ sp₀.b = 104) (hXc : #sp₀.X = Xcard)
    (hbase : ∀ {E : Type u} [Field E] [Algebra (ZMod 2) E] {δ : E}, IsPrimitiveRoot δ n₀ →
      let C_S := oddLikeDuadicCode₁ sp₀ δ; let D_S := evenLikeDuadicCode₁ sp₀ δ
      let G := cssStabilizerGroup C_S D_S
      IsQuantumStabilizerCode G Xcard 3 ∧ minOddLikeWeightWrt δ sp₀.X C_S = 3)
    (k : ℕ) {m : ℕ} [NeZero m] (hm : 7 ^ k * n₀ = m) :
    ∃ S : TwoSplitting m, #S.X = Xcard ∧
      ∀ {E : Type u} [Field E] [Algebra (ZMod 2) E] {δ : E}, IsPrimitiveRoot δ m →
        let C_S := oddLikeDuadicCode₁ S δ; let D_S := evenLikeDuadicCode₁ S δ
        let G := cssStabilizerGroup C_S D_S
        IsQuantumStabilizerCode G Xcard (3 ^ (k + 1)) ∧
          minOddLikeWeightWrt δ S.X C_S = 3 ^ (k + 1) ∧
          (1 ≤ k → Set.hammingMinDist (D_S : Set (Fin m → ZMod 2)) = 4 ∧
            IsDegenerateStabilizer G (3 ^ (k + 1))) := by
  have hstep : ∀ j, ∀ {E : Type u} [Field E] [Algebra (ZMod 2) E] {δ : E},
      IsPrimitiveRoot δ (iterSevenMul n₀ j) →
        have : NeZero (iterSevenMul n₀ j) := iterSevenMul_nz (n₀ := n₀) j
        let S := (iterSevenSplitting n₀ hn₀ sp₀ hb₀ j).1
        let C_S := oddLikeDuadicCode₁ S δ; let D_S := evenLikeDuadicCode₁ S δ
        let G := cssStabilizerGroup C_S D_S
        IsQuantumStabilizerCode G Xcard (3 ^ (j + 1)) ∧
          minOddLikeWeightWrt δ S.X C_S = 3 ^ (j + 1) ∧
          (1 ≤ j → Set.hammingMinDist (D_S : Set (Fin (iterSevenMul n₀ j) → ZMod 2)) = 4 ∧
            IsDegenerateStabilizer G (3 ^ (j + 1))) := fun j ↦ by
    induction j with
    | zero => intro E _ _ δ hδ; obtain ⟨h1, h2⟩ := hbase hδ; exact ⟨h1, h2, fun h ↦ by omega⟩
    | succ j ih =>
      intro E _ _ δ hδ; have := iterSevenMul_nz (n₀ := n₀) j
      obtain ⟨_, hdo_prev, _⟩ := ih (isPrimitiveRoot_pow_right_of_mul (by decide) hδ)
      have hm2 : 2 ≤ 3 ^ (j + 1) := by have := Nat.le_self_pow (Nat.succ_ne_zero j) 3; omega
      let prev := iterSevenSplitting n₀ hn₀ sp₀ hb₀ j
      obtain ⟨hqsc, hdo, hDS, hdeg⟩ := extendBySevenPair_step (iterSevenMul_odd hn₀ j)
        prev.1 (by rw [prev.2]; exact hb₀) ((iterSevenSplitting_cardX n₀ hn₀ sp₀ hb₀ j).trans hXc)
        hm2 hδ hdo_prev
      rw [← pow_succ] at hqsc hdo hdeg; exact ⟨hqsc, hdo, fun _ ↦ ⟨hDS, hdeg⟩⟩
  have hnm : iterSevenMul n₀ k = m := (iterSevenMul_eq n₀ k).trans hm
  subst hnm; have := iterSevenMul_nz (n₀ := n₀) k
  exact ⟨(iterSevenSplitting n₀ hn₀ sp₀ hb₀ k).1,
    (iterSevenSplitting_cardX n₀ hn₀ sp₀ hb₀ k).trans hXc, hstep k⟩

/-- **Infinite family `[[7^m, 1, 3^m]]_2`** (lines 506–508): for every `m ≥ 1`, iterated extended
splittings yield a `2`-splitting `S` of `ZMod (7 ^ m)` with `S.X = {0}` whose quantum CSS duadic
code has parameters `[[7 ^ m, 1, 3 ^ m]]_2` (`d_o = 3 ^ m`); for every `m ≥ 2`, the code is
degenerate with even-like minimum distance `4`. -/
theorem seven_pow_family_params (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : TwoSplitting (7 ^ m), S.X = {0} ∧
      ∀ {E : Type u} [Field E] [Algebra (ZMod 2) E] {δ : E}, IsPrimitiveRoot δ (7 ^ m) →
        let C_S := oddLikeDuadicCode₁ S δ; let D_S := evenLikeDuadicCode₁ S δ
        let G := cssStabilizerGroup C_S D_S
        IsQuantumStabilizerCode G 1 (3 ^ m) ∧ minOddLikeWeightWrt δ S.X C_S = 3 ^ m ∧
          (2 ≤ m → Set.hammingMinDist (D_S : Set (Fin (7 ^ m) → ZMod 2)) = 4 ∧
            IsDegenerateStabilizer G (3 ^ m)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [add_comm]
  obtain ⟨S, hX1, hprop⟩ := iterSevenSplitting_family 7 1 (by decide) sevenQRTwoSplitting
    (Or.inl rfl) rfl (fun hδ ↦ let ⟨h1, _, h2, _, _⟩ := seven_qr_duadic_params hδ; ⟨h1, h2⟩)
    k (by ring : 7 ^ k * 7 = 7 ^ (k + 1))
  have h0 : (0 : ZMod (7 ^ (k + 1))) ∈ S.X :=
    twoSplitting_X_eq_fixSet ((by decide : Odd 7).pow) S ▸ zero_mem_fixSet ((by decide : Odd 7).pow)
  have hSX0 : S.X = {0} := eq_singleton_iff_unique_mem.mpr ⟨h0, fun x hx ↦ by
    rcases card_eq_one.mp hX1 with ⟨y, hy⟩; rw [hy] at h0 hx
    rw [mem_singleton.mp hx, mem_singleton.mp h0]⟩
  exact ⟨S, hSX0, fun hδ ↦ let ⟨h1, h2, h3⟩ := hprop hδ; ⟨h1, h2, fun h2' ↦ h3 (by omega)⟩⟩

/-- The length-`15` $2$-splitting `(Z(0) ∪ Z(3) ∪ Z(5), Z(1), Z(7))` given by `μ_{-1}` (`b = 14`)
(Example, line 515). -/
def fifteenTwoSplitting : TwoSplitting 15 :=
  ⟨{0, 3, 5, 6, 9, 10, 12}, {1, 2, 4, 8}, {7, 11, 13, 14}, 14,
    (isTwoCosetUnion_iff_mul_two (by decide : Odd 15) _).mpr (by decide),
    (isTwoCosetUnion_iff_mul_two (by decide : Odd 15) _).mpr (by decide),
    (isTwoCosetUnion_iff_mul_two (by decide : Odd 15) _).mpr (by decide),
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, fun s hs ↦ by
      have hs' : s ∈ ({0, 3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) := hs
      rw [ZMod.cyclotomicCoset_def]; fin_cases hs' <;> decide⟩

private def fifteenMod104TwoSplitting : TwoSplitting 15 :=
  { fifteenTwoSplitting with
    b := 104, coprime_b := by decide, image_S₁ := by decide, image_S₂ := by decide,
    image_coset_X := fun s hs ↦ by
      have hs' : s ∈ ({0, 3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) := hs
      rw [ZMod.cyclotomicCoset_def]; fin_cases hs' <;> decide }

private lemma fifteen_duadic_do {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α 15) :
    minOddLikeWeightWrt α fifteenMod104TwoSplitting.X
      (oddLikeDuadicCode₁ fifteenMod104TwoSplitting α) = 3 := by
  have htwo := char2_two_eq_zero E
  have h0ne : (1 : E) + 1 + 1 ≠ 0 := fun h0 ↦ one_ne_zero (α := E) (by linear_combination h0 - htwo)
  let Q := 1 + α + α ^ 2 + α ^ 5 + α ^ 6 + α ^ 7
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ by
    have hmul : Q * (1 + α) = (1 - α ^ 3) * (1 - α ^ 5) +
        2 * (α + α ^ 2 + α ^ 3 + α ^ 5 + α ^ 6 + α ^ 7) := by dsimp only [Q]; ring
    rw [hQ0, zero_mul, htwo, zero_mul, add_zero] at hmul
    rcases mul_eq_zero.mp hmul.symm with h3 | h5
    · exact hα.pow_ne_one_of_pos_of_lt (by decide) (by decide) (sub_eq_zero.mp h3).symm
    · exact hα.pow_ne_one_of_pos_of_lt (by decide) (by decide) (sub_eq_zero.mp h5).symm
  have hprod : Q * ((1 + α + α ^ 4) * (1 + α ^ 3 + α ^ 4)) =
      (1 - α ^ 15) + 2 * (α + α ^ 2 + α ^ 3 + 2 * α ^ 4 + 3 * α ^ 5 + 3 * α ^ 6 + 2 * α ^ 7 +
        2 * α ^ 8 + 3 * α ^ 9 + 3 * α ^ 10 + 2 * α ^ 11 + α ^ 12 + α ^ 13 + α ^ 14 + α ^ 15) := by
    dsimp only [Q]; ring
  rw [hα.pow_eq_one, htwo] at hprod; simp only [sub_self, zero_mul, add_zero] at hprod
  have hgo : ∀ (w : Fin 15 → ZMod 2) (i₁ i₂ : Fin 15), 0 ≠ i₁ ∧ 0 ≠ i₂ ∧ i₁ ≠ i₂ →
      (∀ i : Fin 15, w i = if i = 0 ∨ i = i₁ ∨ i = i₂ then 1 else 0) →
      1 + α ^ (i₁ : ℕ) + α ^ (i₂ : ℕ) = 0 →
      minOddLikeWeightWrt α fifteenMod104TwoSplitting.X
        (oddLikeDuadicCode₁ fifteenMod104TwoSplitting α) = 3 := by
    rintro w i₁ i₂ ⟨h01, h02, h12⟩ hw hr1
    have hr2 := char2_frob_step hr1
    have hr4 : 1 + (α ^ 4) ^ (i₁ : ℕ) + (α ^ 4) ^ (i₂ : ℕ) = 0 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact char2_frob_step hr2
    have hr8 : 1 + (α ^ 8) ^ (i₁ : ℕ) + (α ^ 8) ^ (i₂ : ℕ) = 0 := by
      rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul]; exact char2_frob_step hr4
    refine minOddLikeWeight_eq_three_of_witness (by decide) fifteenMod104TwoSplitting hα w
      (hammingNorm_le_three_supp w 0 i₁ i₂ hw)
      (by rw [oddLikeDuadicCode₁_def, mem_cyclicCodeOfDefiningSet]; intro s hs
          rw [aeval_supp3 w 0 i₁ i₂ h01 h02 h12 hw]; simp only [Fin.val_zero, pow_zero]
          have hs' : s ∈ ({1, 2, 4, 8} : Finset (ZMod 15)) := hs; fin_cases hs'
          · rw [show (1 : ZMod 15).val = 1 from rfl, pow_one]; exact hr1
          · exact (show (2 : ZMod 15).val = 2 from rfl) ▸ hr2
          · exact (show (4 : ZMod 15).val = 4 from rfl) ▸ hr4
          · exact (show (8 : ZMod 15).val = 8 from rfl) ▸ hr8)
      (by rw [isEvenLikeWrt_def]; push Not; refine ⟨0, by decide, ?_⟩
          rw [aeval_supp3 w 0 i₁ i₂ h01 h02 h12 hw]; simp [h0ne])
      (fun k hk ↦ by fin_cases hk <;> decide)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hQ_ne) with hr1 | hr1
  · exact hgo ![1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 4 (by decide)
      (fun i ↦ by fin_cases i <;> decide) (by simpa using hr1)
  · exact hgo ![1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 3 4 (by decide)
      (fun i ↦ by fin_cases i <;> decide) (by simpa using hr1)

/-- **Infinite family `[[7^i * 15, 7, 3^(i + 1)]]_2`** (Example, lines 514–527):
- At `i = 0`, `fifteenTwoSplitting` gives a `[[15, 7, 3]]_2` quantum duadic code (`d_o = 3`).
- Extending with `sevenQRTwoSplitting` (`i = 1`) yields `[[105, 7, 9]]_2`, degenerate with
  even-like distance `4`; iterating gives `[[7 ^ i * 15, 7, 3 ^ (i + 1)]]_2` for all `i ≥ 1`,
  degenerate with even-like distance `4`. -/
theorem fifteen_and_hundredFive_family_params (i : ℕ) :
    ∃ S : TwoSplitting (7 ^ i * 15), #S.X = 7 ∧
      ∀ {E : Type u} [Field E] [Algebra (ZMod 2) E] {δ : E}, IsPrimitiveRoot δ (7 ^ i * 15) →
        let C_S := oddLikeDuadicCode₁ S δ; let D_S := evenLikeDuadicCode₁ S δ
        let G := cssStabilizerGroup C_S D_S
        IsQuantumStabilizerCode G 7 (3 ^ (i + 1)) ∧
          minOddLikeWeightWrt δ S.X C_S = 3 ^ (i + 1) ∧
          (1 ≤ i → Set.hammingMinDist (D_S : Set (Fin (7 ^ i * 15) → ZMod 2)) = 4 ∧
            IsDegenerateStabilizer G (3 ^ (i + 1))) :=
  iterSevenSplitting_family 15 7 (by decide) fifteenMod104TwoSplitting (Or.inr rfl)
    (by decide) (fun hδ ↦ ⟨by
      have h := duadic_qsc_of_do_eq_three (by decide : Odd 15)
        fifteenMod104TwoSplitting hδ (fifteen_duadic_do hδ)
      rwa [show #fifteenMod104TwoSplitting.X = 7 by decide] at h,
      fifteen_duadic_do hδ⟩) i rfl

end Families

end Papers.arxiv_2407_07753
