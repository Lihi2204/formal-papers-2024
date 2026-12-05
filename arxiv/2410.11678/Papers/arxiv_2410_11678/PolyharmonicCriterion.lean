module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v1), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11678.GeneralGaussLaw

/-!
# Proposition 2 (`prop:type_A_criterion`) and Appendix A Polyharmonic Vanishing Criterion

This module formalizes Proposition 2 (`prop:type_A_criterion`, `eqs. (15)–(18)`) and its proof in
Appendix A (`eqs. (36)–(43)`) of Erica Bertolini and Hyungrok Kim, *"Strings as Hyper-Fractons"*
(`arXiv:2410.11678v1`).

## Main declarations

* `Papers.arxiv_2410_11678.iterate_laplacian_normSq_pow_mul_eq_zero_of_lt`,
  `exists_iterate_laplacian_normSq_pow_mul_of_ge`: exact action of $\Delta^m$ on
  $|x|^{2n} H(x)$ for harmonic homogeneous $H \in \mathcal{H}_l(\mathbb{R}^d)$.
* `Papers.arxiv_2410_11678.traceless_deriv_normSq_pow_mul_eq_zero`: vanishing of traceless
  symmetric $r$-th derivatives $T^{i_1 \dots i_r} \partial_{i_1} \dots \partial_{i_r}
  (|x|^{2s} H(x))$ whenever $l + s < r$ (`eq. (38)`).
* `Papers.arxiv_2410_11678.polyharmonic_traceless_annihilates_radial_harmonic`: Appendix A main
  identity (`eq. (38)` / `eq. (43)`), proving
  $\Delta^m T^{i_1 \dots i_r} \partial_{i_1} \dots \partial_{i_r}(|x|^{2n} H(x)) = 0$
  whenever $n < m$ or $l + n < r + m$.
* `Papers.arxiv_2410_11678.prop_type_A_criterion`,
  `isHyperFractonic_of_laplacian_factor`, `laplacianStepKernel`, `laplacianFactoredKernel`, and
  `isHyperFractonic_laplacianFactoredKernel`: Proposition 2 (`prop:type_A_criterion`) and the
  `IsHyperFractonic` classification theorem for Laplacian-factored Gauss laws when $d \ge 2$ and
  $m \ge 1$.
* `Papers.arxiv_2410_11678.finrank_harmonicSubmodule_pos`,
  `exists_ne_zero_mem_harmonicSubmodule`, `exists_ne_zero_mem_tracelessSymTensor`: nontriviality of
  $\mathcal{H}_l(\mathbb{R}^d)$ and $\square^{\vee l}$ for every $l \ge 0$ when $d \ge 2$.

## Source correspondence

* Section 2 (`forme-frattoniche2.tex`, lines 190–213): `eqs. (15)–(18)` and `prop:type_A_criterion`.
* Appendix A (`forme-frattoniche2.tex`, lines 488–554): `eqs. (36)–(43)`.

## Formalization Notes

* In Proposition 2 (`prop:type_A_criterion`, `forme-frattoniche2.tex`, line 209), the second
  inequality is printed as $l + n < k + m$ where $k$ is the total derivative order
  ($k = r + 2m$ in `eq. (16)`), whereas Appendix A (`eq. (43)`, line 552) proves
  $m > n$ or $k_{\mathrm{App}} + m > l + n$ with $k_{\mathrm{App}} = r = k - 2m$, i.e.
  $n < m$ or $l + n < k - m$. Here `prop_type_A_criterion` formalizes the sharp bound
  $n < m \lor l + n < r + m$ (`r = k - 2m`). See `README.md#formalization-notes`.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. Polyharmonic action on radial-harmonic polynomials -/

private lemma iterate_laplacian_nsmul {d : ℕ} (m c : ℕ) (p : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.laplacian)^[m] (c • p) = c • (MvPolynomial.laplacian)^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, map_nsmul]

/-- Repeated action of `MvPolynomial.laplacian` on `normSq ^ n * H` for a harmonic homogeneous
polynomial `H`: when $n < m$, $\Delta^m (|x|^{2n} H) = 0$. -/
theorem iterate_laplacian_normSq_pow_mul_eq_zero_of_lt {d l n m : ℕ}
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
    (hnm : n < m) :
    (MvPolynomial.laplacian)^[m] (MvPolynomial.normSq (Fin d) ℝ ^ n * H) = 0 := by
  rcases (MvPolynomial.mem_harmonicSubmodule_iff).1 hH with ⟨_, hΔ⟩
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [pow_zero, one_mul, Function.iterate_succ_apply, hΔ]
      clear hnm hΔ
      induction m' with
      | zero => rfl
      | succ m'' => simp
  | succ n' ih =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [Function.iterate_succ_apply]
      rw [MvPolynomial.laplacian_normSq_pow_mul
            (MvPolynomial.mem_harmonicSubmodule_iff.1 hH).1 hΔ n',
        iterate_laplacian_nsmul, ih (by omega), smul_zero]

/-- Repeated action of `MvPolynomial.laplacian` on `normSq ^ n * H` for $n \ge m$:
$\Delta^m (|x|^{2n} H) = c \cdot |x|^{2(n - m)} H$ for a scalar $c \in \mathbb{R}$. -/
theorem exists_iterate_laplacian_normSq_pow_mul_of_ge {d l n m : ℕ}
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
    (hmn : m ≤ n) :
    ∃ c : ℝ,
      (MvPolynomial.laplacian)^[m] (MvPolynomial.normSq (Fin d) ℝ ^ n * H) =
        c • (MvPolynomial.normSq (Fin d) ℝ ^ (n - m) * H) := by
  rcases (MvPolynomial.mem_harmonicSubmodule_iff).1 hH with ⟨hhom, hΔ⟩
  induction m generalizing n with
  | zero =>
    exact ⟨1, by simp⟩
  | succ m' ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Function.iterate_succ_apply]
    rw [MvPolynomial.laplacian_normSq_pow_mul hhom hΔ n', iterate_laplacian_nsmul]
    obtain ⟨c', hc'⟩ := ih (n := n') (by omega)
    rw [Nat.add_sub_add_right n' 1 m', hc', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    exact ⟨_, rfl⟩

/-! ### 2. Traceless tensor slices, trace contractions, and Leibniz expansion -/

/-- Fixing the first index of a symmetric rank-$(r + 1)$ tensor yields a symmetric rank-$r$
tensor. -/
private lemma slice_mem_symTensor {d r : ℕ} {T : Tensor d (r + 1)}
    (hT : T ∈ symTensor d (r + 1)) (a : Fin d) :
    (fun idx' : Fin r → Fin d ↦ T (Fin.cons a idx')) ∈ symTensor d r := by
  intro σ idx'
  dsimp only
  let σ' : Equiv.Perm (Fin (r + 1)) :=
    { toFun := Fin.cases 0 (fun s ↦ (σ s).succ)
      invFun := Fin.cases 0 (fun s ↦ (σ.symm s).succ)
      left_inv := fun x ↦ Fin.cases rfl (fun s ↦ by simp) x
      right_inv := fun x ↦ Fin.cases rfl (fun s ↦ by simp) x }
  have hcomp :
      T (Fin.cons a (idx' ∘ σ)) =
        T ((Fin.cons a idx') ∘ σ') :=
    congrArg T (funext fun x ↦ Fin.cases rfl (fun _ ↦ rfl) x)
  rw [hcomp]
  exact hT σ' (Fin.cons a idx')

/-- Fixing one index of a totally traceless symmetric rank-$(r + 1)$ tensor yields a totally
traceless symmetric rank-$r$ tensor. -/
private lemma slice_mem_tracelessSymTensor {d : ℕ} :
    ∀ {r : ℕ} {T : Tensor d (r + 1)},
      T ∈ tracelessSymTensor d (r + 1) → ∀ (a : Fin d),
      (fun idx' : Fin r → Fin d ↦ T (Fin.cons a idx')) ∈ tracelessSymTensor d r
  | 0, _, hT, a => slice_mem_symTensor (tracelessSymTensor_le_symTensor d 1 hT) a
  | 1, _, hT, a => slice_mem_symTensor (tracelessSymTensor_le_symTensor d 2 hT) a
  | r' + 2, T, hT, a => by
    rw [mem_tracelessSymTensor_add_two_iff] at hT ⊢
    refine ⟨slice_mem_symTensor hT.1 a, ?_⟩
    ext idx'
    simp only [traceContract_apply, Pi.zero_apply]
    let σ' : Equiv.Perm (Fin (r' + 3)) :=
      Equiv.swap 0 2 * Equiv.swap 1 2
    have h01 : (0 : Fin (r' + 3)) ≠ 1 := (Fin.succ_ne_zero 0).symm
    have h02 : (0 : Fin (r' + 3)) ≠ 2 := (Fin.succ_ne_zero 1).symm
    have h12 : (1 : Fin (r' + 3)) ≠ 2 :=
      Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (show 2 < r' + 3 by omega)])
    have hperm : ∀ b : Fin d,
        T (Fin.cons a (Fin.cons b (Fin.cons b idx'))) =
          T (Fin.cons b (Fin.cons b (Fin.cons a idx'))) := by
      intro b
      have hcons0 : ∀ (u v w : Fin d),
          (Fin.cons u (Fin.cons v (Fin.cons w idx')) : Fin (r' + 3) → Fin d) 0 = u :=
        fun _ _ _ ↦ rfl
      have hcons1 : ∀ (u v w : Fin d),
          (Fin.cons u (Fin.cons v (Fin.cons w idx')) : Fin (r' + 3) → Fin d) 1 = v :=
        fun _ _ _ ↦ rfl
      have hcons2 : ∀ (u v w : Fin d),
          (Fin.cons u (Fin.cons v (Fin.cons w idx')) : Fin (r' + 3) → Fin d) 2 = w :=
        fun _ _ _ ↦ rfl
      have heq :
          (Fin.cons b (Fin.cons b (Fin.cons a idx')) : Fin (r' + 3) → Fin d) ∘ σ' =
            Fin.cons a (Fin.cons b (Fin.cons b idx')) := by
        ext x
        refine congrArg Fin.val ?_
        refine Fin.cases
          (by simp only [Function.comp_apply, σ', Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left, hcons0, hcons2])
          (fun y ↦ Fin.cases
            (by
              have h1_eq : (Fin.succ (0 : Fin (r' + 2))) = 1 := rfl
              rw [h1_eq]
              simp only [Function.comp_apply, σ', Equiv.Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_right, hcons1, hcons0])
            (fun z ↦ Fin.cases
              (by
                have h2_eq : ((Fin.succ (0 : Fin (r' + 1))).succ) = 2 := rfl
                rw [h2_eq]
                simp only [Function.comp_apply, σ', Equiv.Perm.mul_apply, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne h01.symm h12, hcons2, hcons1])
              (fun w ↦ by
                have hw0 : w.succ.succ.succ ≠ (0 : Fin (r' + 3)) := Fin.succ_ne_zero _
                have hw1 : w.succ.succ.succ ≠ (1 : Fin (r' + 3)) := by
                  intro h; exact Fin.succ_ne_zero _ (Fin.succ_injective _ h)
                have hw2 : w.succ.succ.succ ≠ (2 : Fin (r' + 3)) := by
                  intro h
                  exact Fin.succ_ne_zero _ (Fin.succ_injective _ (Fin.succ_injective _ h))
                simp [σ', Equiv.swap_apply_of_ne_of_ne, hw0, hw1, hw2]) z) y) x
      rw [← heq]
      exact hT.1 σ' _
    simp_rw [hperm]
    exact congrFun hT.2 (Fin.cons a idx')

private lemma foldr_pderiv_perm' {d : ℕ} {l₁ l₂ : List (Fin d)} (h : l₁.Perm l₂)
    (p : MvPolynomial (Fin d) ℝ) :
    l₁.foldr (fun i q ↦ MvPolynomial.pderiv i q) p =
      l₂.foldr (fun i q ↦ MvPolynomial.pderiv i q) p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp [MvPolynomial.pderiv_comm y x]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Contracting any two distinct indices $(u, v)$ of a totally traceless symmetric tensor against
any function of the multiset of remaining indices vanishes. -/
private lemma trace_pair_multiset_eq_zero {d r : ℕ} {T : Tensor d r}
    (hT : T ∈ tracelessSymTensor d r) {u v : Fin r} (huv : u ≠ v)
    (g : Multiset (Fin d) → MvPolynomial (Fin d) ℝ) :
    (∑ idx : Fin r → Fin d,
      (if idx u = idx v then T idx else 0) •
        g (((Finset.univ.erase u).erase v).val.map idx)) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := by
    have hr2 : 1 < Fintype.card (Fin r) := Fintype.one_lt_card_iff.2 ⟨u, v, huv⟩
    simp only [Fintype.card_fin] at hr2
    exact ⟨r - 2, by omega⟩
  rw [mem_tracelessSymTensor_add_two_iff] at hT
  let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 u
  have hv1 : τ₁ v ≠ 0 := by
    intro h
    have h0 : v = τ₁ 0 := by
      rw [← h]
      exact (Equiv.swap_apply_self 0 u v).symm
    simp only [τ₁, Equiv.swap_apply_left] at h0
    exact huv h0.symm
  obtain ⟨v', hv'⟩ := Fin.exists_succ_eq.2 hv1
  let τ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 v'.succ
  let τ : Equiv.Perm (Fin (m + 2)) := τ₁ * τ₂
  have hτ0 : τ 0 = u := by
    dsimp [τ, τ₁, τ₂]
    have h1 : Equiv.swap (1 : Fin (m + 2)) v'.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by simp : (0 : Fin (m + 2)) ≠ 1) (Fin.succ_ne_zero v').symm
    rw [h1, Equiv.swap_apply_left]
  have hτ1 : τ 1 = v := by
    dsimp [τ, τ₁, τ₂]
    rw [Equiv.swap_apply_left, hv']
    exact Equiv.swap_apply_self 0 u v
  have hreindex :
      (∑ idx : Fin (m + 2) → Fin d,
        (if idx u = idx v then T idx else 0) •
          g (((Finset.univ.erase u).erase v).val.map idx)) =
      ∑ idx' : Fin (m + 2) → Fin d,
        (if idx' 0 = idx' 1 then T idx' else 0) •
          g (((Finset.univ.erase (0 : Fin (m + 2))).erase 1).val.map idx') := by
    refine Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl (Fin d))) _ _ fun idx ↦ ?_
    have h0 : idx (τ 0) = idx u := congrArg idx hτ0
    have h1 : idx (τ 1) = idx v := congrArg idx hτ1
    have hT_eq : T (idx ∘ τ) = T idx := hT.1 τ idx
    have hmap_eq :
        ((Finset.univ.erase u).erase v).val.map idx =
          ((Finset.univ.erase (0 : Fin (m + 2))).erase 1).val.map (idx ∘ τ) := by
      have hset :
          ((Finset.univ.erase (0 : Fin (m + 2))).erase 1).map τ.toEmbedding =
            (Finset.univ.erase u).erase v := by
        ext x
        simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
          Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, ⟨hy1, hy0⟩, rfl⟩
          exact ⟨fun h ↦ hy1 (τ.injective (h.trans hτ1.symm)),
            fun h ↦ hy0 (τ.injective (h.trans hτ0.symm))⟩
        · rintro ⟨hxu, hxv⟩
          refine ⟨τ.symm x, ⟨fun h1' ↦ hxu ?_, fun h0' ↦ hxv ?_⟩, Equiv.apply_symm_apply τ x⟩
          · rw [← hτ1, ← h1', Equiv.apply_symm_apply]
          · rw [← hτ0, ← h0', Equiv.apply_symm_apply]
      rw [← hset, Finset.map_val, Multiset.map_map]
      rfl
    change (if idx u = idx v then T idx else 0) •
        g (((Finset.univ.erase u).erase v).val.map idx) =
      (if idx (τ 0) = idx (τ 1) then T (idx ∘ τ) else 0) •
        g (((Finset.univ.erase (0 : Fin (m + 2))).erase 1).val.map (idx ∘ τ))
    rw [h0, h1, hT_eq, hmap_eq]
  rw [hreindex]
  let split2 : (Fin (m + 2) → Fin d) ≃ Fin d × Fin d × (Fin m → Fin d) :=
    { toFun := fun idx' ↦ (idx' 0, idx' 1, fun s : Fin m ↦ idx' s.succ.succ)
      invFun := fun ⟨a, b, tail⟩ ↦ Fin.cons a (Fin.cons b tail)
      left_inv := fun idx' ↦ by
        ext x
        refine Fin.cases rfl (fun y ↦ Fin.cases rfl (fun s ↦ rfl) y) x
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← split2.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hmult_tail : ∀ (a b : Fin d) (tail : Fin m → Fin d),
      ((Finset.univ.erase (0 : Fin (m + 2))).erase 1).val.map (Fin.cons a (Fin.cons b tail)) =
        (Finset.univ : Finset (Fin m)).val.map tail := by
    intro a b tail
    have hset :
        (Finset.univ : Finset (Fin m)).map ⟨fun s : Fin m ↦ s.succ.succ,
          fun s₁ s₂ h ↦ Fin.succ_injective _ (Fin.succ_injective _ h)⟩ =
          (Finset.univ.erase (0 : Fin (m + 2))).erase 1 := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro ⟨s, hx⟩
        have hs : s.succ.succ = x := hx
        rw [← hs]
        exact ⟨fun h ↦ Fin.succ_ne_zero s (Fin.succ_injective (m + 1) h),
          fun h ↦ Fin.succ_ne_zero s.succ h⟩
      · rintro ⟨hx1, hx0⟩
        obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.2 hx0
        obtain ⟨s, rfl⟩ := Fin.exists_succ_eq.2 (fun h ↦ hx1 (congrArg Fin.succ h))
        exact ⟨s, rfl⟩
    rw [← hset, Finset.map_val, Multiset.map_map]
    rfl
  simp only [split2, Equiv.coe_fn_symm_mk, Fin.cons_zero]
  simp_rw [hmult_tail]
  have hswap1 :
      (∑ b : Fin d, ∑ a : Fin d, ∑ tail : Fin m → Fin d,
        (if a = (Fin.cons a (Fin.cons b tail) : Fin (m + 2) → Fin d) 1 then
          T (Fin.cons a (Fin.cons b tail)) else 0) •
          g ((Finset.univ : Finset (Fin m)).val.map tail)) =
      ∑ b : Fin d, ∑ tail : Fin m → Fin d, ∑ a : Fin d,
        (if a = (Fin.cons a (Fin.cons b tail) : Fin (m + 2) → Fin d) 1 then
          T (Fin.cons a (Fin.cons b tail)) else 0) •
          g ((Finset.univ : Finset (Fin m)).val.map tail) :=
    Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_eq_zero fun tail _ ↦ ?_
  have hdiag : ∀ b a : Fin d,
      (if a = (Fin.cons a (Fin.cons b tail) : Fin (m + 2) → Fin d) 1 then
        T (Fin.cons a (Fin.cons b tail)) else 0) •
        g ((Finset.univ : Finset (Fin m)).val.map tail) =
      (if a = b then T (Fin.cons a (Fin.cons a tail)) else 0) •
        g ((Finset.univ : Finset (Fin m)).val.map tail) := by
    intro b a
    have hb1 : (Fin.cons a (Fin.cons b tail) : Fin (m + 2) → Fin d) 1 = b := rfl
    rw [hb1]
    by_cases hab : a = b
    · subst hab; rfl
    · simp [hab]
  simp_rw [hdiag]
  have hinner : ∀ b : Fin d,
      (∑ a : Fin d,
        (if a = b then T (Fin.cons a (Fin.cons a tail)) else 0) •
          g ((Finset.univ : Finset (Fin m)).val.map tail)) =
        T (Fin.cons b (Fin.cons b tail)) •
          g ((Finset.univ : Finset (Fin m)).val.map tail) := by
    intro b
    rw [Fintype.sum_eq_single b (fun a hab ↦ by simp [hab])]
    simp
  simp_rw [hinner]
  have htr0 := congrFun hT.2 tail
  simp only [traceContract_apply, Pi.zero_apply] at htr0
  rw [← Finset.sum_smul (s := Finset.univ), htr0, zero_smul]

private lemma foldr_pderiv_normSq_mul_one {d : ℕ} (i : Fin d) (Q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.normSq (Fin d) ℝ * Q) =
      MvPolynomial.normSq (Fin d) ℝ * MvPolynomial.pderiv i Q +
        (2 : MvPolynomial (Fin d) ℝ) * (MvPolynomial.X (R := ℝ) i * Q) := by
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_normSq]
  ring

private lemma pderiv_foldr_comm {d : ℕ} (a : Fin d) :
    ∀ (l : List (Fin d)) (p : MvPolynomial (Fin d) ℝ),
      MvPolynomial.pderiv a (l.foldr (fun i q ↦ MvPolynomial.pderiv i q) p) =
        l.foldr (fun i q ↦ MvPolynomial.pderiv i q) (MvPolynomial.pderiv a p)
  | [], _ => rfl
  | b :: t, p => by simp [pderiv_foldr_comm a t p, MvPolynomial.pderiv_comm a b]

private lemma foldr_pderiv_normSq_mul_add_two {d : ℕ} :
    ∀ {r : ℕ} (idx : Fin (r + 2) → Fin d) (Q : MvPolynomial (Fin d) ℝ),
      (List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
          (MvPolynomial.normSq (Fin d) ℝ * Q) =
        MvPolynomial.normSq (Fin d) ℝ *
            ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q) +
          (2 : MvPolynomial (Fin d) ℝ) *
            (∑ u : Fin (r + 2),
              MvPolynomial.X (R := ℝ) (idx u) *
                ((List.ofFn (fun s : Fin (r + 1) ↦ idx (u.succAbove s))).foldr
                  (fun i q ↦ MvPolynomial.pderiv i q) Q)) +
          (2 : MvPolynomial (Fin d) ℝ) *
            (∑ u : Fin (r + 2), ∑ v : Fin (r + 1),
              if (u : ℕ) < (u.succAbove v : ℕ) then
                (if idx u = idx (u.succAbove v) then (1 : MvPolynomial (Fin d) ℝ) else 0) *
                  ((List.ofFn (fun s : Fin r ↦ idx (u.succAbove (v.succAbove s)))).foldr
                    (fun i q ↦ MvPolynomial.pderiv i q) Q)
              else 0)
  | 0, idx, Q => by
    simp only [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil]
    have h1_eq : idx (Fin.succ 0) = idx 1 := rfl
    rw [h1_eq, foldr_pderiv_normSq_mul_one (idx 1) Q, map_add,
      foldr_pderiv_normSq_mul_one (idx 0)]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    have hp2 : MvPolynomial.pderiv (idx 0) (2 : MvPolynomial (Fin d) ℝ) = 0 := by
      simpa using (MvPolynomial.pderiv (idx 0)).map_natCast 2
    rw [hp2, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    have h0 : (0 : Fin 2).succAbove 0 = 1 := rfl
    have h1 : (1 : Fin 2).succAbove 0 = 0 := rfl
    simp only [h0, h1, Fin.val_zero, Fin.val_one, Nat.zero_lt_succ, ↓reduceIte,
      not_lt_of_ge (Nat.zero_le 1), zero_mul, zero_add, add_zero]
    by_cases h01 : idx 0 = idx 1
    · have h10 : idx 1 = idx 0 := h01.symm
      simp only [h01, ↓reduceIte]
      ring
    · have h10 : idx 1 ≠ idx 0 := fun h ↦ h01 h.symm
      simp only [h01, h10, ↓reduceIte]
      ring
  | r' + 1, idx, Q => by
    rw [List.ofFn_succ, List.foldr_cons, foldr_pderiv_normSq_mul_add_two (fun s ↦ idx s.succ) Q]
    simp only [map_add, MvPolynomial.pderiv_mul, foldr_pderiv_normSq_mul_one (idx 0)]
    have hp2 : MvPolynomial.pderiv (idx 0) (2 : MvPolynomial (Fin d) ℝ) = 0 := by
      simpa using (MvPolynomial.pderiv (idx 0)).map_natCast 2
    rw [hp2, zero_mul, zero_add, zero_mul, zero_add]
    simp only [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
      Finset.sum_add_distrib]
    have htail_single :
        (∑ u' : Fin (r' + 2),
            MvPolynomial.X (R := ℝ) (idx u'.succ) *
              (MvPolynomial.pderiv (idx 0)
                ((List.ofFn (fun s : Fin (r' + 1) ↦ idx (u'.succAbove s).succ)).foldr
                  (fun i q ↦ MvPolynomial.pderiv i q) Q))) =
          ∑ u' : Fin (r' + 2),
            MvPolynomial.X (R := ℝ) (idx u'.succ) *
              ((List.ofFn (fun s : Fin (r' + 1) ↦ idx (u'.succAbove s).succ)).foldr
                (fun i q ↦ MvPolynomial.pderiv i q) (MvPolynomial.pderiv (idx 0) Q)) := by
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [pderiv_foldr_comm (idx 0) _ Q]
    rw [htail_single]
    rw [Fin.sum_univ_succ (n := r' + 2), Fin.sum_univ_succ (n := r' + 2)]
    have hrow0 :
        (∑ v : Fin (r' + 2),
            if ((0 : Fin (r' + 3)) : ℕ) < ((0 : Fin (r' + 3)).succAbove v : ℕ) then
              (if idx 0 = idx ((0 : Fin (r' + 3)).succAbove v) then
                (1 : MvPolynomial (Fin d) ℝ) else 0) *
                ((List.ofFn (fun s : Fin (r' + 1) ↦
                  idx ((0 : Fin (r' + 3)).succAbove (v.succAbove s)))).foldr
                  (fun i q ↦ MvPolynomial.pderiv i q) Q)
            else 0) =
          ∑ v' : Fin (r' + 2),
            (if idx 0 = idx v'.succ then (1 : MvPolynomial (Fin d) ℝ) else 0) *
              ((List.ofFn (fun s : Fin (r' + 1) ↦ idx (v'.succAbove s).succ)).foldr
                (fun i q ↦ MvPolynomial.pderiv i q) Q) := by
      refine Finset.sum_congr rfl fun v' _ ↦ ?_
      have h0s : (0 : Fin (r' + 3)).succAbove v' = v'.succ := rfl
      have h0s' : ∀ s : Fin (r' + 1),
          (0 : Fin (r' + 3)).succAbove (v'.succAbove s) = (v'.succAbove s).succ := fun _ ↦ rfl
      simp only [h0s, h0s', Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
    rw [hrow0]
    have hsuccAbove_succ : ∀ {n : ℕ} (a : Fin (n + 1)) (b : Fin n),
        a.succ.succAbove b.succ = (a.succAbove b).succ := by
      intro n a b
      ext
      simp only [Fin.succAbove]
      split_ifs <;> simp [Fin.val_castSucc] at * <;> omega
    have hrows :
        (∑ u' : Fin (r' + 2), ∑ v : Fin (r' + 2),
            if (u'.succ : ℕ) < (u'.succ.succAbove v : ℕ) then
              (if idx u'.succ = idx (u'.succ.succAbove v) then
                (1 : MvPolynomial (Fin d) ℝ) else 0) *
                ((List.ofFn (fun s : Fin (r' + 1) ↦
                  idx (u'.succ.succAbove (v.succAbove s)))).foldr
                  (fun i q ↦ MvPolynomial.pderiv i q) Q)
            else 0) =
          ∑ u' : Fin (r' + 2), ∑ v' : Fin (r' + 1),
            MvPolynomial.pderiv (idx 0)
              (if (u' : ℕ) < (u'.succAbove v' : ℕ) then
                (if idx u'.succ = idx (u'.succAbove v').succ then
                  (1 : MvPolynomial (Fin d) ℝ) else 0) *
                  ((List.ofFn (fun s : Fin r' ↦
                    idx (u'.succAbove (v'.succAbove s)).succ)).foldr
                    (fun i q ↦ MvPolynomial.pderiv i q) Q)
              else 0) := by
      refine Finset.sum_congr rfl fun u' _ ↦ ?_
      rw [Fin.sum_univ_succ (n := r' + 1)]
      have h0_succ : u'.succ.succAbove (0 : Fin (r' + 2)) = 0 := rfl
      have hnot0 : ¬ ((u'.succ : ℕ) < ((0 : Fin (r' + 3)) : ℕ)) := by simp
      simp only [h0_succ, hnot0, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun v' _ ↦ ?_
      rw [hsuccAbove_succ u' v']
      simp only [Fin.val_succ, Nat.add_lt_add_iff_right]
      by_cases huv : (u' : ℕ) < (u'.succAbove v' : ℕ)
      · simp only [huv, ↓reduceIte]
        have hconst_pderiv :
            MvPolynomial.pderiv (idx 0)
              (if idx u'.succ = idx (u'.succAbove v').succ then
                (1 : MvPolynomial (Fin d) ℝ) else 0) = 0 := by
          split_ifs <;> simp
        have hidx_s : ∀ s : Fin r',
            idx (u'.succ.succAbove (v'.succ.succAbove s.succ)) =
              idx (u'.succAbove (v'.succAbove s)).succ :=
          fun s ↦ by rw [hsuccAbove_succ, hsuccAbove_succ]
        have h0_val :
            idx (u'.succ.succAbove (v'.succ.succAbove (0 : Fin (r' + 1)))) = idx 0 := rfl
        rw [Derivation.leibniz, hconst_pderiv, smul_eq_mul, smul_eq_mul, mul_zero,
          add_zero, List.ofFn_succ, List.foldr_cons, h0_val, pderiv_foldr_comm (idx 0)]
        simp_rw [hidx_s]
        rw [pderiv_foldr_comm (idx 0)]
      · simp only [huv, ↓reduceIte, map_zero]
    rw [hrows]
    simp only [List.ofFn_succ, List.foldr_cons]
    have h0_eq : (0 : Fin (r' + 3)).succAbove = Fin.succ := rfl
    have hsucc_0 : ∀ u' : Fin (r' + 2), u'.succ.succAbove 0 = 0 := fun _ ↦ rfl
    simp only [h0_eq, hsucc_0, hsuccAbove_succ, eq_comm (a := idx 0),
      MvPolynomial.pderiv_comm (idx 0), pderiv_foldr_comm (idx 0)]
    ring

/-- Contracting the $r$-th derivatives of $|x|^{2s} H$ with any totally traceless symmetric
rank-$r$ tensor $T \in \square^{\vee r}$ vanishes whenever $l + s < r$ (`eq. (38)`). -/
theorem traceless_deriv_normSq_pow_mul_eq_zero {d : ℕ} :
    ∀ {r s l : ℕ} {T : Tensor d r},
      T ∈ tracelessSymTensor d r →
      ∀ {H : MvPolynomial (Fin d) ℝ},
        H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l →
        l + s < r →
        (∑ idx : Fin r → Fin d,
          T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
            (MvPolynomial.normSq (Fin d) ℝ ^ s * H))) = 0
  | r, 0, l, T, _, H, hH, hsl => by
    simp only [pow_zero, one_mul]
    have hhom : H.IsHomogeneous l := (MvPolynomial.mem_harmonicSubmodule_iff.1 hH).1
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [foldr_pderiv_eq_zero_of_lt (List.ofFn idx) hhom (by simp; omega), smul_zero]
  | 0, s' + 1, l, _, _, _, _, hsl => by omega
  | 1, s' + 1, l, _, _, _, _, hsl => by omega
  | r'' + 2, s' + 1, l, T, hT, H, hH, hsl => by
    rw [pow_succ', mul_assoc]
    set Q : MvPolynomial (Fin d) ℝ := MvPolynomial.normSq (Fin d) ℝ ^ s' * H
    simp only [foldr_pderiv_normSq_mul_add_two _ Q, smul_add, Finset.sum_add_distrib]
    have hterm1 :
        (∑ idx : Fin (r'' + 2) → Fin d,
          T idx • (MvPolynomial.normSq (Fin d) ℝ *
            ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q))) = 0 := by
      have hpull :
          (∑ idx : Fin (r'' + 2) → Fin d,
            T idx • (MvPolynomial.normSq (Fin d) ℝ *
              ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q))) =
          MvPolynomial.normSq (Fin d) ℝ *
            (∑ idx : Fin (r'' + 2) → Fin d,
              T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
        ring
      rw [hpull, traceless_deriv_normSq_pow_mul_eq_zero hT hH (by omega), mul_zero]
    have hterm2 :
        (∑ idx : Fin (r'' + 2) → Fin d,
          T idx • ((2 : MvPolynomial (Fin d) ℝ) *
            (∑ u : Fin (r'' + 2),
              MvPolynomial.X (R := ℝ) (idx u) *
                ((List.ofFn (fun s : Fin (r'' + 1) ↦ idx (u.succAbove s))).foldr
                  (fun i q ↦ MvPolynomial.pderiv i q) Q)))) = 0 := by
      have hpull2 :
          (∑ idx : Fin (r'' + 2) → Fin d,
            T idx • ((2 : MvPolynomial (Fin d) ℝ) *
              (∑ u : Fin (r'' + 2),
                MvPolynomial.X (R := ℝ) (idx u) *
                  ((List.ofFn (fun s : Fin (r'' + 1) ↦ idx (u.succAbove s))).foldr
                    (fun i q ↦ MvPolynomial.pderiv i q) Q)))) =
          (2 : MvPolynomial (Fin d) ℝ) *
            (∑ u : Fin (r'' + 2), ∑ a : Fin d,
              MvPolynomial.X (R := ℝ) a *
                (∑ idx' : Fin (r'' + 1) → Fin d,
                  (fun idx'' : Fin (r'' + 1) → Fin d ↦
                    T (Fin.cons a idx'')) idx' •
                    ((List.ofFn idx').foldr (fun i q ↦ MvPolynomial.pderiv i q) Q))) := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.smul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        let fU : Fin (r'' + 2) → Fin (r'' + 2) :=
          Fin.cases (motive := fun _ ↦ Fin (r'' + 2)) u u.succAbove
        have hfU_bij : Function.Bijective fU :=
          (Finite.injective_iff_bijective).1 fun x y ↦ by
            refine Fin.cases ?_ (fun sx ↦ ?_) x <;> refine Fin.cases ?_ (fun sy ↦ ?_) y <;>
              intro hxy
            · rfl
            · exact absurd hxy.symm (Fin.succAbove_ne u sy)
            · exact absurd hxy (Fin.succAbove_ne u sx)
            · exact congrArg Fin.succ (Fin.succAbove_right_injective (p := u) hxy)
        let σu : Fin (r'' + 2) ≃ Fin (r'' + 2) := Equiv.ofBijective fU hfU_bij
        have hσu0 : σu.symm u = 0 :=
          (σu.symm_apply_eq).2 (Equiv.ofBijective_apply fU hfU_bij 0).symm
        have hσus : ∀ s : Fin (r'' + 1), σu.symm (u.succAbove s) = s.succ := fun s ↦
          (σu.symm_apply_eq).2 (Equiv.ofBijective_apply fU hfU_bij s.succ).symm
        let splitU : (Fin (r'' + 2) → Fin d) ≃ Fin d × (Fin (r'' + 1) → Fin d) :=
          { toFun := fun idx ↦ (idx u, fun s ↦ idx (u.succAbove s))
            invFun := fun ⟨a, idx'⟩ ↦ (Fin.cons a idx') ∘ σu.symm
            left_inv := fun idx ↦ by
              funext x
              dsimp only
              by_cases hx : x = u
              · subst hx
                simp [hσu0]
              · rcases Fin.exists_succAbove_eq hx with ⟨s, rfl⟩
                simp [hσus]
            right_inv := fun ⟨a, idx'⟩ ↦ by
              ext
              · simp [hσu0]
              · next s => simp [hσus] }
        rw [← splitU.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun idx' _ ↦ ?_
        have hT_sym : T (splitU.symm (a, idx')) = T (Fin.cons a idx') :=
          (tracelessSymTensor_le_symTensor d (r'' + 2) hT) σu.symm (Fin.cons a idx')
        have hu_eq : splitU.symm (a, idx') u = a := congrArg Prod.fst (splitU.right_inv (a, idx'))
        have hsucc_eq : (fun s : Fin (r'' + 1) ↦ splitU.symm (a, idx') (u.succAbove s)) = idx' :=
          congrArg Prod.snd (splitU.right_inv (a, idx'))
        rw [hT_sym, hu_eq, hsucc_eq, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
        ring
      rw [hpull2]
      have hslice_zero : ∀ (a : Fin d),
          (∑ idx' : Fin (r'' + 1) → Fin d,
            (fun idx'' : Fin (r'' + 1) → Fin d ↦ T (Fin.cons a idx'')) idx' •
              ((List.ofFn idx').foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)) = 0 := fun a ↦
        traceless_deriv_normSq_pow_mul_eq_zero (slice_mem_tracelessSymTensor hT a) hH (by omega)
      simp only [hslice_zero, Finset.sum_const_zero, mul_zero]
    have hterm3 :
        (∑ idx : Fin (r'' + 2) → Fin d,
          T idx • ((2 : MvPolynomial (Fin d) ℝ) *
            (∑ u : Fin (r'' + 2), ∑ v : Fin (r'' + 1),
              if (u : ℕ) < (u.succAbove v : ℕ) then
                (if idx u = idx (u.succAbove v) then (1 : MvPolynomial (Fin d) ℝ) else 0) *
                  ((List.ofFn (fun s : Fin r'' ↦ idx (u.succAbove (v.succAbove s)))).foldr
                    (fun i q ↦ MvPolynomial.pderiv i q) Q)
              else 0))) = 0 := by
      have hpull3 :
          (∑ idx : Fin (r'' + 2) → Fin d,
            T idx • ((2 : MvPolynomial (Fin d) ℝ) *
              (∑ u : Fin (r'' + 2), ∑ v : Fin (r'' + 1),
                if (u : ℕ) < (u.succAbove v : ℕ) then
                  (if idx u = idx (u.succAbove v) then (1 : MvPolynomial (Fin d) ℝ) else 0) *
                    ((List.ofFn (fun s : Fin r'' ↦ idx (u.succAbove (v.succAbove s)))).foldr
                      (fun i q ↦ MvPolynomial.pderiv i q) Q)
                else 0))) =
          (2 : MvPolynomial (Fin d) ℝ) *
            (∑ u : Fin (r'' + 2), ∑ v : Fin (r'' + 1),
              if (u : ℕ) < (u.succAbove v : ℕ) then
                ∑ idx : Fin (r'' + 2) → Fin d,
                  (if idx u = idx (u.succAbove v) then T idx else 0) •
                    ((List.ofFn (fun s : Fin r'' ↦ idx (u.succAbove (v.succAbove s)))).foldr
                      (fun i q ↦ MvPolynomial.pderiv i q) Q)
              else 0) := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, Finset.smul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : (u : ℕ) < (u.succAbove v : ℕ)
        · simp only [huv, ↓reduceIte]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          split_ifs with heq
          · simp [MvPolynomial.smul_eq_C_mul]; ring
          · simp
        · simp [huv]
      rw [hpull3]
      have huv_zero : ∀ (u : Fin (r'' + 2)) (v : Fin (r'' + 1)),
          (if (u : ℕ) < (u.succAbove v : ℕ) then
            ∑ idx : Fin (r'' + 2) → Fin d,
              (if idx u = idx (u.succAbove v) then T idx else 0) •
                ((List.ofFn (fun s : Fin r'' ↦ idx (u.succAbove (v.succAbove s)))).foldr
                  (fun i q ↦ MvPolynomial.pderiv i q) Q)
          else 0) = 0 := by
        intro u v
        split_ifs with huv
        · let gM : Multiset (Fin d) → MvPolynomial (Fin d) ℝ :=
            fun M ↦ M.toList.foldr (fun i q ↦ MvPolynomial.pderiv i q) Q
          have hlist_eq : ∀ idx : Fin (r'' + 2) → Fin d,
              ((List.ofFn (fun s : Fin r'' ↦ idx (u.succAbove (v.succAbove s)))).foldr
                (fun i q ↦ MvPolynomial.pderiv i q) Q) =
              gM (((Finset.univ.erase u).erase (u.succAbove v)).val.map idx) := by
            intro idx
            refine foldr_pderiv_perm' (Multiset.coe_eq_coe.1 ?_) Q
            rw [Multiset.coe_toList]
            let emb : Fin r'' ↪ Fin (r'' + 2) :=
              ⟨fun s ↦ u.succAbove (v.succAbove s),
                fun s₁ s₂ h ↦
                  Fin.succAbove_right_injective (p := v)
                    (Fin.succAbove_right_injective (p := u) h)⟩
            have hset :
                (Finset.univ : Finset (Fin r'')).map emb =
                  (Finset.univ.erase u).erase (u.succAbove v) := by
              ext x
              simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
              constructor
              · rintro ⟨s, rfl⟩
                exact ⟨fun h ↦ Fin.succAbove_ne v s (Fin.succAbove_right_injective (p := u) h),
                  Fin.succAbove_ne u (v.succAbove s)⟩
              · rintro ⟨hxv, hxu⟩
                obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hxu
                have hyv : y ≠ v := fun h ↦ hxv (by rw [← hy, h])
                obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hyv
                refine ⟨s, ?_⟩
                change u.succAbove (v.succAbove s) = x
                rw [hs, hy]
            rw [← hset, Finset.map_val, Multiset.map_map]
            have hfinRange : ((List.finRange r'' : List (Fin r'')) : Multiset (Fin r'')) =
                (Finset.univ : Finset (Fin r'')).val := by
              ext a; simp
            rw [List.ofFn_eq_map, ← Multiset.map_coe, hfinRange]
            rfl
          simp_rw [hlist_eq]
          exact trace_pair_multiset_eq_zero hT (Fin.succAbove_ne u v).symm gM
        · rfl
      simp only [huv_zero, Finset.sum_const_zero, mul_zero]
    rw [hterm1, hterm2, hterm3, add_zero, add_zero]

/-! ### 3. Appendix A Main Identity (`eq. (38)` / `eq. (43)`) &
Proposition 2 (`prop:type_A_criterion`) -/

private lemma iteratedPartial_zero_field {d : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d),
      iteratedPartial d idx (0 : Space d → ℝ) = 0
  | 0, idx => by simp [iteratedPartial_zero]
  | _ + 1, idx => by
    simp only [iteratedPartial_succ, iteratedPartial_zero_field]
    ext x
    simp [partialDeriv_apply]

private lemma foldr_pderiv_smul {d : ℕ} (c : ℝ) :
    ∀ (l : List (Fin d)) (p : MvPolynomial (Fin d) ℝ),
      l.foldr (fun i q ↦ MvPolynomial.pderiv i q) (c • p) =
        c • l.foldr (fun i q ↦ MvPolynomial.pderiv i q) p
  | [], _ => rfl
  | a :: t, p => by simp [foldr_pderiv_smul c t p]

private lemma polyharmonicOp_iteratedPartial_polyToField {d m r : ℕ}
    (idx : Fin r → Fin d) (p : MvPolynomial (Fin d) ℝ) :
    polyharmonicOp d m (iteratedPartial d idx (polyToField p)) =
      iteratedPartial d idx (polyharmonicOp d m (polyToField p)) := by
  rw [iteratedPartial_polyToField, polyharmonicOp_polyToField, polyharmonicOp_polyToField,
    iteratedPartial_polyToField]
  congr 2
  have hlap_pderiv : ∀ (xs : List (Fin d)) (q : MvPolynomial (Fin d) ℝ),
      (MvPolynomial.laplacian)^[m] (xs.foldr (fun i q' ↦ MvPolynomial.pderiv i q') q) =
        xs.foldr (fun i q' ↦ MvPolynomial.pderiv i q') ((MvPolynomial.laplacian)^[m] q) := by
    intro xs q
    induction m generalizing q with
    | zero => rfl
    | succ m' ih =>
      simp only [Function.iterate_succ_apply]
      have h1 : ∀ (ys : List (Fin d)) (p' : MvPolynomial (Fin d) ℝ),
          MvPolynomial.laplacian (ys.foldr (fun i q' ↦ MvPolynomial.pderiv i q') p') =
            ys.foldr (fun i q' ↦ MvPolynomial.pderiv i q') (MvPolynomial.laplacian p') := by
        intro ys p'
        induction ys with
        | nil => rfl
        | cons a t iht =>
          rw [List.foldr_cons, List.foldr_cons, ← iht, MvPolynomial.laplacian_apply,
            MvPolynomial.laplacian_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [MvPolynomial.pderiv_comm j a, MvPolynomial.pderiv_comm j a]
      rw [h1, ih]
  exact hlap_pderiv (List.ofFn idx) _

/-- **Appendix A Main Identity (`eq. (38)` / `eq. (43)`)**: for any
$H \in \mathcal{H}_l(\mathbb{R}^d)$ and any traceless symmetric tensor $T \in \square^{\vee r}$,
$$\Delta^m T^{i_1 \dots i_r} \partial_{i_1} \dots \partial_{i_r} \left(|x|^{2n} H(x)\right) = 0$$
whenever $n < m$ or $l + n < r + m$. -/
theorem polyharmonic_traceless_annihilates_radial_harmonic {d m r n l : ℕ}
    {T : Tensor d r} (hT : T ∈ tracelessSymTensor d r)
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
    (hcond : n < m ∨ l + n < r + m) :
    (∑ idx : Fin r → Fin d,
      T idx • polyharmonicOp d m
        (iteratedPartial d idx
          (fun x ↦ polyToField (MvPolynomial.normSq (Fin d) ℝ ^ n * H) x))) = 0 := by
  ext x
  simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcomm : ∀ idx : Fin r → Fin d,
      polyharmonicOp d m
        (iteratedPartial d idx (polyToField (MvPolynomial.normSq (Fin d) ℝ ^ n * H))) x =
      iteratedPartial d idx
        (polyToField
          ((MvPolynomial.laplacian)^[m] (MvPolynomial.normSq (Fin d) ℝ ^ n * H))) x := by
    intro idx
    rw [polyharmonicOp_iteratedPartial_polyToField, polyharmonicOp_polyToField]
  simp_rw [hcomm]
  rcases hcond with hnm | hln
  · rw [iterate_laplacian_normSq_pow_mul_eq_zero_of_lt hH hnm]
    simp [iteratedPartial_zero_field]
  · by_cases hnm : n < m
    · rw [iterate_laplacian_normSq_pow_mul_eq_zero_of_lt hH hnm]
      simp [iteratedPartial_zero_field]
    · obtain ⟨c, hc⟩ :=
        exists_iterate_laplacian_normSq_pow_mul_of_ge hH (m := m) (n := n) (by omega)
      rw [hc]
      have hvanish :=
        congrArg (fun p : MvPolynomial (Fin d) ℝ ↦ c * polyToField p x)
          (traceless_deriv_normSq_pow_mul_eq_zero hT hH (s := n - m) (by omega))
      simp only [polyToField_zero, Pi.zero_apply, mul_zero] at hvanish
      have hsum_eq :
          (∑ idx : Fin r → Fin d,
            T idx *
              iteratedPartial d idx
                (polyToField (c • (MvPolynomial.normSq (Fin d) ℝ ^ (n - m) * H))) x) =
          c * polyToField
            (∑ idx : Fin r → Fin d,
              T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
                (MvPolynomial.normSq (Fin d) ℝ ^ (n - m) * H))) x := by
        simp only [iteratedPartial_polyToField]
        simp_rw [foldr_pderiv_smul]
        simp only [polyToField_apply, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
          MvPolynomial.eval_C, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ by ring
      rw [hsum_eq, hvanish]

/-- **Proposition 2 (`prop:type_A_criterion`, `eqs. (15)–(17)`, repaired bound)**:
for any Laplacian-factored Gauss law
$$\rho^a = \tilde Y^{i_1 \dots i_r a}_A \Delta^m \partial_{i_1} \dots \partial_{i_r} E^A$$
where $\tilde Y(\cdot, a, A) \in \square^{\vee r}$ is totally traceless symmetric, the
radial-harmonic multipole moment
$$\int_{\mathbb{R}^d} |x|^{2n} H(x) \, \rho^a(x) \, dx$$
for $H \in \mathcal{H}_l(\mathbb{R}^d)$ vanishes identically on compactly supported smooth electric
fields whenever $n < m$ or $l + n < r + m$. -/
theorem prop_type_A_criterion {d m r n l nR nS : ℕ}
    (Ytilde : GaussKernel d r nR nS)
    (hY_traceless : ∀ a A, (fun idx ↦ Ytilde idx a A) ∈ tracelessSymTensor d r)
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
    (hcond : n < m ∨ l + n < r + m)
    (E : Space d → Fin nR → ℝ)
    (hE_smooth : ∀ A : Fin nR, ContDiff ℝ (2 * m + r) (fun x ↦ E x A))
    (hE_supp : ∀ A : Fin nR, HasCompactSupport (fun x ↦ E x A))
    (a : Fin nS) :
    (∫ x : Space d,
      polyToField (MvPolynomial.normSq (Fin d) ℝ ^ n * H) x *
        (∑ A : Fin nR, ∑ idx : Fin r → Fin d,
          Ytilde idx a A *
            polyharmonicOp d m (iteratedPartial d idx (fun y ↦ E y A)) x)) = 0 := by
  let M : Space d → ℝ := polyToField (MvPolynomial.normSq (Fin d) ℝ ^ n * H)
  have hM_cd : ContDiff ℝ ⊤ M := contDiff_polyToField _
  have hterm : ∀ x : Space d,
      M x *
          (∑ A : Fin nR, ∑ idx : Fin r → Fin d,
            Ytilde idx a A *
              polyharmonicOp d m (iteratedPartial d idx (fun y ↦ E y A)) x) =
        ∑ A : Fin nR, ∑ idx : Fin r → Fin d,
          Ytilde idx a A *
            (M x * polyharmonicOp d m (iteratedPartial d idx (fun y ↦ E y A)) x) := by
    intro x
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring
  change (∫ x : Space d,
      M x *
        (∑ A : Fin nR, ∑ idx : Fin r → Fin d,
          Ytilde idx a A *
            polyharmonicOp d m (iteratedPartial d idx (fun y ↦ E y A)) x)) = 0
  simp_rw [hterm]
  have hint_term : ∀ (A : Fin nR) (idx : Fin r → Fin d),
      MeasureTheory.Integrable
        (fun x : Space d ↦
          Ytilde idx a A *
            (M x * polyharmonicOp d m (iteratedPartial d idx (fun y ↦ E y A)) x)) := by
    intro A idx
    have hE_iter_cd : ContDiff ℝ (2 * m) (iteratedPartial d idx (fun y ↦ E y A)) :=
      contDiff_iteratedPartial (r := 2 * m) idx
        ((hE_smooth A).of_le (by exact_mod_cast (show r + 2 * m ≤ 2 * m + r by omega)))
    have hpoly_cont := (contDiff_polyharmonicOp (r := 0) hE_iter_cd).continuous
    have hpoly_supp :=
      hasCompactSupport_polyharmonicOp (m := m) (hasCompactSupport_iteratedPartial idx (hE_supp A))
    exact ((continuous_const.mul (hM_cd.continuous.mul hpoly_cont)).integrable_of_hasCompactSupport
      ((hpoly_supp.mul_left).comp_left (mul_zero _)))
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun A _ ↦
    MeasureTheory.integrable_finsetSum (s := Finset.univ) fun idx _ ↦ hint_term A idx]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun idx _ ↦ hint_term A idx]
  have hstep : ∀ idx : Fin r → Fin d,
      (∫ x : Space d,
          Ytilde idx a A *
            (M x * polyharmonicOp d m (iteratedPartial d idx (fun y ↦ E y A)) x)) =
        (-1 : ℝ) ^ r *
          ∫ x : Space d,
            (Ytilde idx a A * polyharmonicOp d m (iteratedPartial d idx M) x) * E x A := by
    intro idx
    have hE_iter_cd : ContDiff ℝ (2 * m) (iteratedPartial d idx (fun y ↦ E y A)) :=
      contDiff_iteratedPartial (r := 2 * m) idx
        ((hE_smooth A).of_le (by exact_mod_cast (show r + 2 * m ≤ 2 * m + r by omega)))
    have hE_iter_supp := hasCompactSupport_iteratedPartial idx (hE_supp A)
    have hpolyM_cd : ContDiff ℝ (r + 1) (polyharmonicOp d m M) :=
      contDiff_polyharmonicOp (r := r + 1) (hM_cd.of_le le_top)
    have hE_r : ContDiff ℝ r (fun y ↦ E y A) :=
      (hE_smooth A).of_le (by exact_mod_cast (show r ≤ 2 * m + r by omega))
    rw [MeasureTheory.integral_const_mul,
      integral_mul_polyharmonicOp_eq (hM_cd.of_le le_top) hE_iter_cd hE_iter_supp,
      integral_mul_iteratedPartial_eq idx hpolyM_cd hE_r (hE_supp A)]
    have hcomm_M :
        iteratedPartial d idx (polyharmonicOp d m M) =
          polyharmonicOp d m (iteratedPartial d idx M) :=
      (polyharmonicOp_iteratedPartial_polyToField idx _).symm
    rw [hcomm_M]
    have hconst_in :
        (∫ x : Space d,
            (Ytilde idx a A * polyharmonicOp d m (iteratedPartial d idx M) x) * E x A) =
          Ytilde idx a A *
            ∫ x : Space d, polyharmonicOp d m (iteratedPartial d idx M) x * E x A := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    rw [hconst_in]
    ring
  simp_rw [hstep, ← Finset.mul_sum]
  have hint_prod : ∀ idx : Fin r → Fin d,
      MeasureTheory.Integrable
        (fun x : Space d ↦
          (Ytilde idx a A * polyharmonicOp d m (iteratedPartial d idx M) x) * E x A) := by
    intro idx
    have hiter_cd : ContDiff ℝ (2 * m) (iteratedPartial d idx M) :=
      contDiff_iteratedPartial (r := 2 * m) idx (hM_cd.of_le le_top)
    have hcont := (contDiff_polyharmonicOp (r := 0) hiter_cd).continuous
    have hprod_cont :
        Continuous
          (fun x : Space d ↦
            (Ytilde idx a A * polyharmonicOp d m (iteratedPartial d idx M) x) * E x A) :=
      (continuous_const.mul hcont).mul (hE_smooth A).continuous
    exact hprod_cont.integrable_of_hasCompactSupport ((hE_supp A).mul_left)
  rw [← MeasureTheory.integral_finsetSum (s := Finset.univ) fun idx _ ↦ hint_prod idx]
  have hvan := congrFun
    (polyharmonic_traceless_annihilates_radial_harmonic (hY_traceless a A) hH hcond)
  have hsum_zero : ∀ x : Space d,
      (∑ idx : Fin r → Fin d,
        (Ytilde idx a A * polyharmonicOp d m (iteratedPartial d idx M) x) * E x A) = 0 := by
    intro x
    have hx := hvan x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
    rw [← Finset.sum_mul, hx, zero_mul]
  simp only [hsum_zero, MeasureTheory.integral_zero, mul_zero]

/-- **Laplacian factor implies hyper-fractonicity (`eq. (18)`)**: whenever $m \ge 1$, every
harmonic polynomial $H \in \mathcal{H}_l(\mathbb{R}^d)$ of arbitrary degree $l \ge 0$ defines a
conserved multipole moment ($n = 0 < m$ in `prop_type_A_criterion`). -/
theorem isHyperFractonic_of_laplacian_factor {d m r nR nS : ℕ} (hm : 1 ≤ m)
    (Ytilde : GaussKernel d r nR nS)
    (hY_traceless : ∀ a A, (fun idx ↦ Ytilde idx a A) ∈ tracelessSymTensor d r)
    (a₀ : Fin nS) (l : ℕ) {H : MvPolynomial (Fin d) ℝ}
    (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
    (E : Space d → Fin nR → ℝ)
    (hE_smooth : ∀ A : Fin nR, ContDiff ℝ (2 * m + r) (fun x ↦ E x A))
    (hE_supp : ∀ A : Fin nR, HasCompactSupport (fun x ↦ E x A)) :
    (∫ x : Space d,
      polyToField H x *
        (∑ A : Fin nR, ∑ idx : Fin r → Fin d,
          Ytilde idx a₀ A *
            polyharmonicOp d m (iteratedPartial d idx (fun y ↦ E y A)) x)) = 0 := by
  have hcrit := prop_type_A_criterion (n := 0) Ytilde hY_traceless hH
    (Or.inl (by omega)) E hE_smooth hE_supp a₀
  simpa only [pow_zero, one_mul] using hcrit

/-- **Counterexample to the literal printed inequality $l + n < k + m$ in Proposition 2**
(`arXiv:2410.11678v1`, `forme-frattoniche2.tex`, line 209): for the Poisson Gauss law
($m = 1, r = 0, k = r + 2m = 2$, $\Delta E = \rho$) in any dimension $d \ge 1$, taking
$l = 0, n = 1$ and $H = 1 \in \mathcal{H}_0(\mathbb{R}^d)$ satisfies the literal inequality
$l + n < k + m$ ($0 + 1 < 2 + 1$), yet $\Delta^1(|x|^2 \cdot 1) = 2d \neq 0$, so for every
$E \in C^2_c(\mathbb{R}^d)$ with $\int_{\mathbb{R}^d} E(x)\,dx \neq 0$, the moment
$\int_{\mathbb{R}^d} |x|^2 \Delta E(x)\,dx = 2d \int_{\mathbb{R}^d} E(x)\,dx$ is nonzero. -/
theorem prop_type_A_criterion_literal_counterexample {d : ℕ} (hd : 1 ≤ d) :
    let m := 1
    let r := 0
    let k := r + 2 * m
    let l := 0
    let n := 1
    (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l ∧
    (l + n < k + m) ∧
    ((MvPolynomial.laplacian)^[m]
      (MvPolynomial.normSq (Fin d) ℝ ^ n * (1 : MvPolynomial (Fin d) ℝ)) ≠ 0) ∧
    (∀ (E : Space d → ℝ),
      ContDiff ℝ 2 E → HasCompactSupport E → (∫ x : Space d, E x) ≠ 0 →
      (∫ x : Space d,
        polyToField (MvPolynomial.normSq (Fin d) ℝ ^ n * (1 : MvPolynomial (Fin d) ℝ)) x *
          laplacianField d E x) ≠ 0) := by
  dsimp only
  have h1 : (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ 0 := by
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    refine ⟨by simpa using (@MvPolynomial.isHomogeneous_C (Fin d) ℝ _ (1 : ℝ)), ?_⟩
    have hc : (1 : MvPolynomial (Fin d) ℝ) = MvPolynomial.C (σ := Fin d) 1 := by simp
    rw [hc]; simp [MvPolynomial.laplacian_apply]
  have hhom : (1 : MvPolynomial (Fin d) ℝ).IsHomogeneous 0 :=
    (MvPolynomial.mem_harmonicSubmodule_iff.1 h1).1
  have hΔ : MvPolynomial.laplacian (1 : MvPolynomial (Fin d) ℝ) = 0 :=
    (MvPolynomial.mem_harmonicSubmodule_iff.1 h1).2
  have hlap_val :
      (MvPolynomial.laplacian)^[1]
        (MvPolynomial.normSq (Fin d) ℝ ^ 1 * (1 : MvPolynomial (Fin d) ℝ)) =
        (2 * d : ℕ) • (1 : MvPolynomial (Fin d) ℝ) := by
    simp only [Function.iterate_one, pow_one]
    rw [← pow_one (MvPolynomial.normSq (Fin d) ℝ), ← zero_add 1,
      MvPolynomial.laplacian_normSq_pow_mul hhom hΔ 0]
    simp
  refine ⟨h1, by omega, ?_, ?_⟩
  · rw [hlap_val, nsmul_eq_mul]
    intro hzero
    have heval := congrArg (MvPolynomial.eval (0 : Fin d → ℝ)) hzero
    simp only [map_natCast, mul_one, map_zero, Nat.cast_eq_zero] at heval
    omega
  · intro E hE_cd hE_supp hE_int
    have hM_cd :
        ContDiff ℝ 3
          (polyToField (MvPolynomial.normSq (Fin d) ℝ ^ 1 * (1 : MvPolynomial (Fin d) ℝ))) :=
      (contDiff_polyToField _).of_le le_top
    rw [integral_mul_laplacianField_eq hM_cd hE_cd hE_supp]
    have hlap_field :
        laplacianField d
            (polyToField (MvPolynomial.normSq (Fin d) ℝ ^ 1 * (1 : MvPolynomial (Fin d) ℝ))) =
          fun _ ↦ ((2 * d : ℕ) : ℝ) := by
      simp only [Function.iterate_one] at hlap_val
      rw [laplacianField_polyToField, hlap_val]
      ext x
      simp [polyToField_apply, nsmul_eq_mul]
    simp_rw [hlap_field]
    rw [MeasureTheory.integral_const_mul]
    exact mul_ne_zero (by exact_mod_cast (show 2 * d ≠ 0 by omega)) hE_int

/-! ### 4. Harmonic nontriviality for $d \ge 2$ and `IsHyperFractonic` for Laplacian-factored
kernels -/

private lemma multichoose_succ_pos (n : ℕ) : ∀ k : ℕ, 0 < (n + 1).multichoose k
  | 0 => by simp [Nat.multichoose_zero_right]
  | k + 1 => by
    rw [Nat.multichoose_succ_succ]
    exact Nat.add_pos_right _ (multichoose_succ_pos n k)

/-- In dimension $d \ge 2$, the harmonic polynomial space $\mathcal{H}_l(\mathbb{R}^d)$ has
strictly positive dimension for every degree $l \ge 0$. -/
theorem finrank_harmonicSubmodule_pos {d : ℕ} (hd : 2 ≤ d) :
    ∀ l : ℕ, 0 < Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
  | 0 => by
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega)]
    simp [Nat.multichoose_zero_right]
  | 1 => by
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin,
      Nat.multichoose_one_right]
    omega
  | e + 2 => by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin]
    have hstep :
        (n + 2).multichoose (e + 2) =
          (n + 1).multichoose (e + 2) +
            ((n + 1).multichoose (e + 1) + (n + 2).multichoose e) := by
      rw [Nat.multichoose_succ_succ (n + 1) (e + 1), Nat.multichoose_succ_succ (n + 1) e]
    have hpos := multichoose_succ_pos n (e + 2)
    omega

/-- In dimension $d \ge 2$, every degree $l \ge 0$ admits a nonzero harmonic homogeneous
polynomial $H \in \mathcal{H}_l(\mathbb{R}^d)$. -/
theorem exists_ne_zero_mem_harmonicSubmodule {d : ℕ} (hd : 2 ≤ d) (l : ℕ) :
    ∃ H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ l, H ≠ 0 := by
  have : Nontrivial (MvPolynomial.harmonicSubmodule (Fin d) ℝ l) :=
    Module.nontrivial_of_finrank_pos (finrank_harmonicSubmodule_pos hd l)
  obtain ⟨⟨H, hH⟩, hne⟩ := exists_ne (0 : MvPolynomial.harmonicSubmodule (Fin d) ℝ l)
  exact ⟨H, hH, fun h0 ↦ hne (Subtype.ext h0)⟩

/-- In dimension $d \ge 2$, every rank $l \ge 0$ admits a nonzero totally traceless symmetric
tensor $T \in \square^{\vee l}$. -/
theorem exists_ne_zero_mem_tracelessSymTensor {d : ℕ} (hd : 2 ≤ d) (l : ℕ) :
    ∃ T ∈ tracelessSymTensor d l, T ≠ 0 := by
  obtain ⟨H, hH, hH_ne⟩ := exists_ne_zero_mem_harmonicSubmodule hd l
  let T := (tracelessSymHarmonicEquiv d l).symm ⟨H, hH⟩
  refine ⟨T.1, T.2, fun h0 ↦ hH_ne ?_⟩
  have hT0 : T = 0 := Subtype.ext h0
  have h1 := congrArg (tracelessSymHarmonicEquiv d l) hT0
  rw [LinearEquiv.apply_symm_apply, map_zero] at h1
  exact congrArg Subtype.val h1

/-- Adjoin one Laplacian factor $\Delta$ to a rank-$k$ `GaussKernel`, producing a rank-$(k + 2)$
`GaussKernel` representing $\Delta \circ D_Y$. -/
def laplacianStepKernel {d k nR nS : ℕ} (Y : GaussKernel d k nR nS) :
    GaussKernel d (k + 2) nR nS :=
  fun idx a A ↦ if idx 0 = idx 1 then Y (fun s : Fin k ↦ idx s.succ.succ) a A else 0

@[simp]
theorem laplacianStepKernel_apply {d k nR nS : ℕ} (Y : GaussKernel d k nR nS)
    (idx : Fin (k + 2) → Fin d) (a : Fin nS) (A : Fin nR) :
    laplacianStepKernel Y idx a A =
      if idx 0 = idx 1 then Y (fun s : Fin k ↦ idx s.succ.succ) a A else 0 := by
  unfold laplacianStepKernel; rfl

/-- Iteratively adjoin $m$ Laplacian factors $\Delta^m$ to a rank-$r$ `GaussKernel` $\tilde Y$,
producing the rank-$(r + 2m)$ `GaussKernel` for
$\rho^a = \tilde Y^{i_1 \dots i_r a}_A \Delta^m \partial_{i_1} \dots \partial_{i_r} E^A$. -/
def laplacianFactoredKernel {d r nR nS : ℕ} :
    (m : ℕ) → GaussKernel d r nR nS → GaussKernel d (r + 2 * m) nR nS
  | 0, Ytilde => Ytilde
  | m + 1, Ytilde => laplacianStepKernel (laplacianFactoredKernel m Ytilde)

@[simp]
theorem laplacianFactoredKernel_zero {d r nR nS : ℕ} (Ytilde : GaussKernel d r nR nS) :
    laplacianFactoredKernel 0 Ytilde = Ytilde := by
  unfold laplacianFactoredKernel; rfl

@[simp]
theorem laplacianFactoredKernel_succ {d r nR nS : ℕ} (m : ℕ) (Ytilde : GaussKernel d r nR nS) :
    laplacianFactoredKernel (m + 1) Ytilde =
      laplacianStepKernel (laplacianFactoredKernel m Ytilde) := by
  conv_lhs => unfold laplacianFactoredKernel

private lemma partialDeriv_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Space d → ℝ) (i : Fin d) (x : Space d)
    (hf : ∀ u ∈ s, DifferentiableAt ℝ (f u) x) :
    partialDeriv d i (fun y ↦ ∑ u ∈ s, f u y) x = ∑ u ∈ s, partialDeriv d i (f u) x := by
  rw [partialDeriv_apply, fderiv_fun_sum hf, sum_apply]
  simp only [partialDeriv_apply]

private lemma partialDeriv_const_mul {d : ℕ} (c : ℝ) {f : Space d → ℝ}
    (i : Fin d) (x : Space d) (hf : DifferentiableAt ℝ f x) :
    partialDeriv d i (fun y ↦ c * f y) x = c * partialDeriv d i f x := by
  rw [partialDeriv_apply, fderiv_const_mul hf, smul_apply, smul_eq_mul, partialDeriv_apply]

private lemma laplacianField_finset_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → Space d → ℝ)
    (hf : ∀ u ∈ s, ContDiff ℝ 2 (f u)) (x : Space d) :
    laplacianField d (fun y ↦ ∑ u ∈ s, c u * f u y) x =
      ∑ u ∈ s, c u * laplacianField d (f u) x := by
  simp only [laplacianField_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd1 : ∀ y : Space d,
      partialDeriv d i (fun z ↦ ∑ u ∈ s, c u * f u z) y =
        ∑ u ∈ s, c u * partialDeriv d i (f u) y := by
    intro y
    rw [partialDeriv_finset_sum s (fun u z ↦ c u * f u z) i y fun u hu ↦
      ((hf u hu).differentiable (by norm_num) y).const_mul (c u)]
    refine Finset.sum_congr rfl fun u hu ↦
      partialDeriv_const_mul (c u) i y ((hf u hu).differentiable (by norm_num) y)
  have hfun1 :
      partialDeriv d i (fun z ↦ ∑ u ∈ s, c u * f u z) =
        fun y ↦ ∑ u ∈ s, c u * partialDeriv d i (f u) y := funext hd1
  rw [hfun1]
  have hdf_diff : ∀ u ∈ s, Differentiable ℝ (partialDeriv d i (f u)) := fun u hu ↦ by
    rw [partialDeriv_def]
    exact (((hf u hu).fderiv_right (by norm_num)).clm_apply contDiff_const).differentiable
      one_ne_zero
  rw [partialDeriv_finset_sum s (fun u y ↦ c u * partialDeriv d i (f u) y) i x fun u hu ↦
    (hdf_diff u hu x).const_mul (c u)]
  exact Finset.sum_congr rfl fun u hu ↦ partialDeriv_const_mul (c u) i x (hdf_diff u hu x)

private lemma polyharmonicOp_finset_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → Space d → ℝ) :
    ∀ {m : ℕ}, (∀ u ∈ s, ContDiff ℝ (2 * m) (f u)) → ∀ x : Space d,
      polyharmonicOp d m (fun y ↦ ∑ u ∈ s, c u * f u y) x =
        ∑ u ∈ s, c u * polyharmonicOp d m (f u) x
  | 0, _, x => by simp [polyharmonicOp_zero]
  | m + 1, hf, x => by
    rw [polyharmonicOp_def, Function.iterate_succ_apply']
    have hfun :
        (laplacianField d)^[m] (fun y ↦ ∑ u ∈ s, c u * f u y) =
          fun y ↦ ∑ u ∈ s, c u * polyharmonicOp d m (f u) y := by
      ext y
      rw [← polyharmonicOp_def]
      exact polyharmonicOp_finset_sum_const_mul s c f
        (fun u hu ↦ (hf u hu).of_le (by exact_mod_cast (show 2 * m ≤ 2 * (m + 1) by omega))) y
    rw [hfun, laplacianField_finset_sum_const_mul s c (fun u ↦ polyharmonicOp d m (f u))
      (fun u hu ↦ contDiff_polyharmonicOp (r := 2)
        ((hf u hu).of_le (by exact_mod_cast (show 2 * m + 2 ≤ 2 * (m + 1) by omega)))) x]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [polyharmonicOp_def, polyharmonicOp_def, Function.iterate_succ_apply']

/-- Pointwise evaluation of `gaussLawOp (laplacianStepKernel Y)`: for any field $E$ (without even
requiring differentiability), the kernel `laplacianStepKernel Y` evaluates to
$\sum_{A, \mathrm{tail}} Y^{\mathrm{tail}, a}_A \Delta(\partial_{\mathrm{tail}} E^A)$, and on
$C^{k+2}$ fields equals $\Delta((D_Y E)^a)$. -/
theorem gaussLawOp_laplacianStepKernel_eq {d k nR nS : ℕ}
    (Y : GaussKernel d k nR nS) {E : Space d → Fin nR → ℝ}
    (hE : ∀ A, ContDiff ℝ (k + 2) (fun x ↦ E x A)) (x : Space d) (a : Fin nS) :
    gaussLawOp (laplacianStepKernel Y) E x a =
      laplacianField d (fun y ↦ gaussLawOp Y E y a) x := by
  simp only [gaussLawOp_apply, laplacianStepKernel_apply]
  let split2 : (Fin (k + 2) → Fin d) ≃ Fin d × Fin d × (Fin k → Fin d) :=
    { toFun := fun idx ↦ (idx 0, idx 1, fun s : Fin k ↦ idx s.succ.succ)
      invFun := fun ⟨i, j, tail⟩ ↦ Fin.cons i (Fin.cons j tail)
      left_inv := fun idx ↦ by
        ext u; refine Fin.cases rfl (fun v ↦ Fin.cases rfl (fun _ ↦ rfl) v) u
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hsum_A : ∀ A : Fin nR,
      (∑ idx : Fin (k + 2) → Fin d,
        (if idx 0 = idx 1 then Y (fun s ↦ idx s.succ.succ) a A else 0) *
          iteratedPartial d idx (fun y ↦ E y A) x) =
      ∑ tail : Fin k → Fin d,
        Y tail a A * laplacianField d (iteratedPartial d tail (fun y ↦ E y A)) x := by
    intro A
    rw [← split2.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [split2, Equiv.coe_fn_symm_mk]
    have hcons_eval : ∀ (i j : Fin d) (tail : Fin k → Fin d),
        (if (Fin.cons i (Fin.cons j tail) : Fin (k + 2) → Fin d) 0 =
            (Fin.cons i (Fin.cons j tail) : Fin (k + 2) → Fin d) 1 then
          Y (fun s ↦ (Fin.cons i (Fin.cons j tail) : Fin (k + 2) → Fin d) s.succ.succ) a A else 0) *
          iteratedPartial d (Fin.cons i (Fin.cons j tail)) (fun y ↦ E y A) x =
        if i = j then
          Y tail a A *
            partialDeriv d i (partialDeriv d i (iteratedPartial d tail (fun y ↦ E y A))) x
        else 0 := by
      intro i j tail
      have h0 : (Fin.cons i (Fin.cons j tail) : Fin (k + 2) → Fin d) 0 = i := rfl
      have h1 : (Fin.cons i (Fin.cons j tail) : Fin (k + 2) → Fin d) 1 = j := rfl
      have ht :
          (fun s : Fin k ↦ (Fin.cons i (Fin.cons j tail) : Fin (k + 2) → Fin d) s.succ.succ) =
          tail := rfl
      rw [h0, h1, ht]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, iteratedPartial_succ]
        rfl
      · simp [hij]
    simp_rw [hcons_eval]
    have hj_sum : ∀ i : Fin d,
        (∑ j : Fin d, ∑ tail : Fin k → Fin d,
          if i = j then
            Y tail a A *
              partialDeriv d i (partialDeriv d i (iteratedPartial d tail (fun y ↦ E y A))) x
          else 0) =
        ∑ tail : Fin k → Fin d,
          Y tail a A *
            partialDeriv d i (partialDeriv d i (iteratedPartial d tail (fun y ↦ E y A))) x := by
      intro i
      rw [Fintype.sum_eq_single i (fun j hij ↦ by simp [hij.symm])]
      simp
    simp_rw [hj_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun tail _ ↦ ?_
    rw [laplacianField_apply, Finset.mul_sum]
  simp_rw [hsum_A]
  have hprod :
      (fun y : Space d ↦ ∑ A : Fin nR, ∑ tail : Fin k → Fin d,
        Y tail a A * iteratedPartial d tail (fun z ↦ E z A) y) =
      fun y : Space d ↦ ∑ p ∈ (Finset.univ : Finset (Fin nR × (Fin k → Fin d))),
        Y p.2 a p.1 * iteratedPartial d p.2 (fun z ↦ E z p.1) y := by
    ext y; rw [← Fintype.sum_prod_type']
  rw [hprod, laplacianField_finset_sum_const_mul Finset.univ
    (fun p : Fin nR × (Fin k → Fin d) ↦ Y p.2 a p.1)
    (fun p ↦ iteratedPartial d p.2 (fun z ↦ E z p.1))
    (fun p _ ↦ contDiff_iteratedPartial (r := 2) p.2 (hE p.1)) x,
    ← Fintype.sum_prod_type']

/-- On $C^{r + 2m}$ electric fields, `gaussLawOp (laplacianFactoredKernel m Ytilde)` evaluates to
$\sum_{A, \mathrm{idx}} \tilde Y^{\mathrm{idx}, a}_A \Delta^m \partial_{\mathrm{idx}} E^A$. -/
theorem gaussLawOp_laplacianFactoredKernel_eq {d m r nR nS : ℕ}
    (Ytilde : GaussKernel d r nR nS) {E : Space d → Fin nR → ℝ}
    (hE : ∀ A, ContDiff ℝ (r + 2 * m) (fun x ↦ E x A)) (x : Space d) (a : Fin nS) :
    gaussLawOp (laplacianFactoredKernel m Ytilde) E x a =
      ∑ A : Fin nR, ∑ idx : Fin r → Fin d,
        Ytilde idx a A * polyharmonicOp d m (iteratedPartial d idx (fun y ↦ E y A)) x := by
  have hstep : ∀ {q : ℕ},
      (∀ A, ContDiff ℝ (r + 2 * q) (fun z ↦ E z A)) →
      ∀ y : Space d,
        gaussLawOp (laplacianFactoredKernel q Ytilde) E y a =
          polyharmonicOp d q (fun z ↦ gaussLawOp Ytilde E z a) y := by
    intro q
    induction q with
    | zero =>
      intro _ y
      simp [laplacianFactoredKernel_zero, polyharmonicOp_zero]
    | succ q' ih =>
      intro hEq y
      rw [laplacianFactoredKernel_succ, gaussLawOp_laplacianStepKernel_eq _ hEq y a]
      have hfun :
          (fun z ↦ gaussLawOp (laplacianFactoredKernel q' Ytilde) E z a) =
            polyharmonicOp d q' (fun z ↦ gaussLawOp Ytilde E z a) :=
        funext (ih (fun A ↦ (hEq A).of_le
          (by exact_mod_cast (show r + 2 * q' ≤ r + 2 * (q' + 1) by omega))))
      rw [hfun, polyharmonicOp_def, polyharmonicOp_def, Function.iterate_succ_apply']
  rw [hstep hE x]
  have hprod :
      (fun z : Space d ↦ gaussLawOp Ytilde E z a) =
      fun z : Space d ↦ ∑ p ∈ (Finset.univ : Finset (Fin nR × (Fin r → Fin d))),
        Ytilde p.2 a p.1 * iteratedPartial d p.2 (fun w ↦ E w p.1) z := by
    ext z; simp only [gaussLawOp_apply]; rw [← Fintype.sum_prod_type']
  rw [hprod, polyharmonicOp_finset_sum_const_mul Finset.univ
    (fun p : Fin nR × (Fin r → Fin d) ↦ Ytilde p.2 a p.1)
    (fun p ↦ iteratedPartial d p.2 (fun w ↦ E w p.1))
    (fun p _ ↦ contDiff_iteratedPartial (r := 2 * m) p.2 (hE p.1)) x,
    ← Fintype.sum_prod_type']

/-- **Classification Corollary of Proposition 2 (`eq. (18)`)**: in spatial dimension $d \ge 2$,
every Laplacian-factored Gauss law kernel `laplacianFactoredKernel m Ytilde` with $m \ge 1$,
$n_S \ge 1$, and totally traceless symmetric $\tilde Y(\cdot, a, A) \in \square^{\vee r}$ is
**hyper-fractonic** (`IsHyperFractonic`). -/
theorem isHyperFractonic_laplacianFactoredKernel {d m r nR nS : ℕ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hnS : 1 ≤ nS)
    (Ytilde : GaussKernel d r nR nS)
    (hY_traceless : ∀ a A, (fun idx ↦ Ytilde idx a A) ∈ tracelessSymTensor d r) :
    IsHyperFractonic (laplacianFactoredKernel m Ytilde) := by
  rw [isHyperFractonic_iff]
  intro L
  obtain ⟨T, hT, hT_ne⟩ := exists_ne_zero_mem_tracelessSymTensor hd L
  have hT_ex : ∃ j : Fin L → Fin d, T j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT_ne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hT_ex
  let a₀ : Fin nS := ⟨0, hnS⟩
  let P : (Fin L → Fin d) → Fin nS → ℝ := fun j a ↦ if a = a₀ then T j else 0
  refine ⟨L, le_rfl, P, ?_⟩
  rw [isConservedMomentProjector_iff]
  refine ⟨fun a ↦ ?_, ⟨j₀, a₀, by simp [P, hj₀]⟩, fun E hEs hEc ↦ ?_⟩
  · by_cases ha : a = a₀
    · subst ha
      simpa [P] using tracelessSymTensor_le_symTensor d L hT
    · have h0 : (fun j : Fin L → Fin d ↦ P j a) = 0 := by ext j; simp [P, ha]
      rw [h0]
      exact (symTensor d L).zero_mem
  · rw [chargeMoment_single_eq_integral_tensorToPoly T a₀ _
      (continuous_gaussLawOp _ hEs a₀) (hasCompactSupport_gaussLawOp _ hEc a₀)]
    have hH : tensorToPoly T ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ L :=
      (tracelessSymHarmonicEquiv d L ⟨T, hT⟩).2
    have hE' : ∀ A : Fin nR, ContDiff ℝ (2 * m + r) (fun x ↦ E x A) := fun A ↦
      (hEs A).of_le (by exact_mod_cast (show 2 * m + r ≤ r + 2 * m by omega))
    have hpoint : ∀ x : Space d,
        gaussLawOp (laplacianFactoredKernel m Ytilde) E x a₀ =
          ∑ A : Fin nR, ∑ idx : Fin r → Fin d,
            Ytilde idx a₀ A * polyharmonicOp d m (iteratedPartial d idx (fun y ↦ E y A)) x :=
      fun x ↦ gaussLawOp_laplacianFactoredKernel_eq Ytilde hEs x a₀
    simp_rw [hpoint]
    exact isHyperFractonic_of_laplacian_factor hm Ytilde hY_traceless a₀ L hH E hE' hEc

end Papers.arxiv_2410_11678
