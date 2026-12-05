module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.SmallWeights
public import Papers.arxiv_2403_18075.StuffleAndReversal

/-!
# Reversal Relations, Homogeneous Evaluations, and Alternating Multiple $T$-Values

This module formalizes the remaining reversal, homogeneous, and alternating finite multiple $T$-
and $S$-value results of Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and Symmetric
(Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210) under
standard Lean axioms:

1. **Proposition 2.2 (`prop:FMMVreversal`, finite part, lines 354--367)**: reversal identities
   for $T_{\mathcal{A}}(\overleftarrow{\mathbf{s}})$ and
   $S_{\mathcal{A}}(\overleftarrow{\mathbf{s}})$ in even and odd depth.
2. **Proposition 3.14 & Example 3.15 (lines 827--862)**: vanishing of homogeneous finite Euler
   sums $\zeta_{\mathcal{A}}(\{\overline{s}\}^d) = 0$ for even $s$ and $d \ge 1$, and explicit
   evaluation of $\zeta_{\mathcal{A}}(\{\overline{1}\}^6)$ via harmonic stuffle / Newton
   identities.
3. **Proposition 4.1 (`prop:FAMTVreversal`, lines 945--951)**: even-depth reversal relation for
   finite alternating multiple $T$-values $T_{\mathcal{A}}(\overleftarrow{\mathbf{s}})$.
4. **Proposition 4.2 (`prop:FAMTVwt1`, lines 979--984)**: weight-$1$ evaluations
   $S_{\mathcal{A}}(\overline{1}) = -\frac{1}{2}\mathtt{q}_2$ and
   $T_{\mathcal{A}}(\overline{1}) = \frac{1}{2}(-1)^{p'}\mathtt{q}_2$.
5. **Conjecture 4.3 (`conj:q2Conj`, lines 1011--1015) & Theorem 4.4 (`thm:abcConj`, lines
   1017--1029)**: arithmetic-progression nonvanishing conjecture for Fermat quotients $q_2(p)$
   and conditional $\mathbb{Q}$-linear independence of $T_{\mathcal{A}}(1)$ and
   $T_{\mathcal{A}}(\overline{1})$.
6. **Proposition 4.5 (line 1041)**: unconditional generating set
   $\mathsf{FAMTV}_1 = \langle \mathtt{q}_2, (-1)^{p'}\mathtt{q}_2 \rangle$.

Note: `main.tex` line 980 (`prop:FAMTVwt1`) misprints $q_2(p) = (2^{p-1}-1)/2$ instead of the Fermat
quotient $(2^{p-1}-1)/p$ used in line 233 and lines 992--1000; `prop_FAMTVwt1_literal_q2_false`
disproves the literal formula (`q_2(p) ≡ 0 mod p` for all primes `p > 2`, and `T_3(\bar 1) ≠ 0`).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

/-! ### Section 1: Reversal Relations for Finite Multiple $T$- and $S$-Values (Proposition 2.2) -/

section FMMVReversal

private def revFinEquiv {d₁ d₂ : ℕ} (h : d₁ = d₂) : Fin d₁ ≃ Fin d₂ where
  toFun j := ⟨d₂ - 1 - j.1, by omega⟩
  invFun j := ⟨d₁ - 1 - j.1, by omega⟩
  left_inv j := Fin.ext (by dsimp only; omega)
  right_inv j := Fin.ext (by dsimp only; omega)

private lemma revFinEquiv_apply {d₁ d₂ : ℕ} (h : d₁ = d₂) (j : Fin d₁) :
    revFinEquiv h j = ⟨d₂ - 1 - j.1, by omega⟩ := rfl

private lemma revFinEquiv_symm_apply {d₁ d₂ : ℕ} (h : d₁ = d₂) (j : Fin d₂) :
    (revFinEquiv h).symm j = ⟨d₁ - 1 - j.1, by omega⟩ := rfl

private def revSignTuple (s : List ℕ+) :
    (Fin s.reverse.length → Bool) ≃ (Fin s.length → Bool) where
  toFun σ j := σ ((revFinEquiv List.length_reverse).symm j)
  invFun τ j := τ (revFinEquiv List.length_reverse j)
  left_inv σ := funext fun j ↦ by simp
  right_inv τ := funext fun j ↦ by simp

private lemma signedListOfSigns_reverse_eq (s : List ℕ+) (σ : Fin s.reverse.length → Bool) :
    signedListOfSigns s.reverse σ = (signedListOfSigns s (revSignTuple s σ)).reverse := by
  rw [signedListOfSigns_def, signedListOfSigns_def]
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    have hi : i < s.length := by simpa using hi₁
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn,
      revSignTuple, Equiv.coe_fn_mk, revFinEquiv_symm_apply]
    have hidx : s.length - 1 - (s.length - 1 - i) = i := by omega
    have hσ_eq : σ ⟨i, by simp; omega⟩ =
        σ ⟨s.reverse.length - 1 - (s.length - 1 - i), by simp; omega⟩ :=
      congrArg σ (by ext; simp only [List.length_reverse]; omega)
    cases hσ1 : σ ⟨i, by simp; omega⟩ <;> simp [hσ1, List.getElem_reverse, hidx]

private lemma weight_signedListOfSigns (s : List ℕ+) (τ : Fin s.length → Bool) :
    SignedIndex.weight (signedListOfSigns s τ) = (s.map PNat.val).sum := by
  induction s with
  | nil => rw [signedListOfSigns_def]; simp
  | cons a rest ih =>
    have hcons : signedListOfSigns (a :: rest) τ =
        (if τ 0 then .neg a else .pos a) :: signedListOfSigns rest (fun j ↦ τ j.succ) := by
      rw [signedListOfSigns_def, signedListOfSigns_def, List.ofFn_succ]; rfl
    rw [hcons, SignedIndex.weight_cons, ih]; cases τ 0 <;> simp

private lemma neg_one_pow_signedNegCount_signedListOfSigns (s : List ℕ+)
    (τ : Fin s.length → Bool) :
    (-1 : ℚ) ^ signedNegCount (signedListOfSigns s τ) =
      ∏ j : Fin s.length, if τ j then (-1 : ℚ) else 1 := by
  induction s with
  | nil => rw [signedListOfSigns_def]; simp
  | cons a rest ih =>
    have hcons : signedListOfSigns (a :: rest) τ =
        (if τ 0 then .neg a else .pos a) :: signedListOfSigns rest (fun j ↦ τ j.succ) := by
      rw [signedListOfSigns_def, signedListOfSigns_def, List.ofFn_succ]; rfl
    rw [hcons]
    simp only [List.length_cons, Fin.prod_univ_succ]
    cases τ 0 <;> simp [ih, pow_succ']

private lemma signWeight_rev_mul (s : List ℕ+) (τ : Fin s.length → Bool) (r : ℕ) :
    (∏ j : Fin s.reverse.length,
      if (s.reverse.length - 1 - j.1) % 2 = r % 2 then
        (if (revSignTuple s).symm τ j then (-1 : ℚ) else 1)
      else 1) *
      (-1 : ℚ) ^ signedNegCount (signedListOfSigns s τ) =
    ∏ j : Fin s.length,
      if (s.length - 1 - j.1) % 2 = (s.length + r) % 2 then
        (if τ j then (-1 : ℚ) else 1)
      else 1 := by
  have hprod_rev :
      (∏ j : Fin s.length, if j.1 % 2 = r % 2 then (if τ j then (-1 : ℚ) else 1) else 1) =
      ∏ i : Fin s.reverse.length,
        if (s.reverse.length - 1 - i.1) % 2 = r % 2 then
          (if (revSignTuple s).symm τ i then (-1 : ℚ) else 1)
        else 1 := by
    refine Fintype.prod_equiv (revFinEquiv List.length_reverse).symm
      (fun j : Fin s.length ↦ if j.1 % 2 = r % 2 then (if τ j then (-1 : ℚ) else 1) else 1)
      (fun i : Fin s.reverse.length ↦
        if (s.reverse.length - 1 - i.1) % 2 = r % 2 then
          (if (revSignTuple s).symm τ i then (-1 : ℚ) else 1)
        else 1)
      fun i ↦ ?_
    simp only [revSignTuple, Equiv.coe_fn_symm_mk, revFinEquiv_symm_apply, revFinEquiv_apply,
      List.length_reverse]
    have hidx : s.length - 1 - (s.length - 1 - i.1) = i.1 := by have := i.2; simp at this; omega
    simp only [hidx]
  rw [neg_one_pow_signedNegCount_signedListOfSigns, ← hprod_rev, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : j.1 < s.length := j.2
  by_cases h0 : j.1 % 2 = r % 2
  · have h1 : ¬ ((s.length - 1 - j.1) % 2 = (s.length + r) % 2) := by omega
    cases τ j <;> simp [h0, h1]
  · have h1 : (s.length - 1 - j.1) % 2 = (s.length + r) % 2 := by omega
    cases τ j <;> simp [h0, h1]

private lemma tSignWeight_rev_mul (s : List ℕ+) (τ : Fin s.length → Bool) :
    tSignWeight ((revSignTuple s).symm τ) *
      (-1 : ℚ) ^ signedNegCount (signedListOfSigns s τ) =
    if Even s.length then tSignWeight τ else sSignWeight τ := by
  rw [tSignWeight_def]; have h := signWeight_rev_mul s τ 0; simp only [Nat.zero_mod] at h; rw [h]
  split_ifs with hev
  · rw [tSignWeight_def]; rcases hev with ⟨k, hk⟩
    exact Finset.prod_congr rfl fun j _ ↦ by simp [show s.length % 2 = 0 by omega]
  · rw [sSignWeight_def]
    have hodd : s.length % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
    exact Finset.prod_congr rfl fun j _ ↦ by simp [show s.length % 2 = 1 by omega]

private lemma sSignWeight_rev_mul (s : List ℕ+) (τ : Fin s.length → Bool) :
    sSignWeight ((revSignTuple s).symm τ) *
      (-1 : ℚ) ^ signedNegCount (signedListOfSigns s τ) =
    if Even s.length then sSignWeight τ else tSignWeight τ := by
  rw [sSignWeight_def]; have h := signWeight_rev_mul s τ 1; simp only [Nat.one_mod] at h; rw [h]
  split_ifs with hev
  · rw [sSignWeight_def]; rcases hev with ⟨k, hk⟩
    exact Finset.prod_congr rfl fun j _ ↦ by simp [show (s.length + 1) % 2 = 1 by omega]
  · rw [tSignWeight_def]
    have hodd : s.length % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
    exact Finset.prod_congr rfl fun j _ ↦ by simp [show (s.length + 1) % 2 = 0 by omega]

private lemma sum_signs_reverse_eq (s : List ℕ+)
    (w_rev : (Fin s.reverse.length → Bool) → ℚ) (w_dual : (Fin s.length → Bool) → ℚ)
    (hw : ∀ τ, w_rev ((revSignTuple s).symm τ) *
      (-1 : ℚ) ^ signedNegCount (signedListOfSigns s τ) = w_dual τ) :
    (∑ σ : Fin s.reverse.length → Bool,
      w_rev σ • finiteEulerSum (signedListOfSigns s.reverse σ)) =
    ((-1 : ℚ) ^ (s.map PNat.val).sum) •
      ∑ τ : Fin s.length → Bool, w_dual τ • finiteEulerSum (signedListOfSigns s τ) := by
  rw [Finset.smul_sum]
  refine (Fintype.sum_equiv (revSignTuple s).symm
    (fun τ ↦ w_rev ((revSignTuple s).symm τ) •
      finiteEulerSum (signedListOfSigns s.reverse ((revSignTuple s).symm τ)))
    (fun σ ↦ w_rev σ • finiteEulerSum (signedListOfSigns s.reverse σ))
    fun _ ↦ rfl).symm.trans ?_
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [signedListOfSigns_reverse_eq, Equiv.apply_symm_apply, finiteEulerSum_reverse,
    weight_signedListOfSigns, pow_add, smul_smul, mul_comm ((-1 : ℚ) ^ (s.map PNat.val).sum),
    ← mul_assoc, hw, mul_comm (w_dual τ), smul_smul]

private lemma finiteMultipleT_reverse_aux (s : List ℕ+) :
    finiteMultipleT (s.reverse.map PNat.val) =
      ((-1 : ℚ) ^ (s.map PNat.val).sum) •
        (if Even s.length then finiteMultipleT (s.map PNat.val)
         else finiteMultipleS (s.map PNat.val)) := by
  rw [finiteMultipleT_eq_sum_signs s.reverse,
    show (1 / (2 : ℚ) ^ s.reverse.length) = 1 / (2 : ℚ) ^ s.length by rw [List.length_reverse],
    sum_signs_reverse_eq s tSignWeight _ (tSignWeight_rev_mul s),
    smul_smul, mul_comm, ← smul_smul]
  split_ifs <;> simp only [finiteMultipleT_eq_sum_signs, finiteMultipleS_eq_sum_signs]

private lemma finiteMultipleS_reverse_aux (s : List ℕ+) :
    finiteMultipleS (s.reverse.map PNat.val) =
      ((-1 : ℚ) ^ (s.map PNat.val).sum) •
        (if Even s.length then finiteMultipleS (s.map PNat.val)
         else finiteMultipleT (s.map PNat.val)) := by
  rw [finiteMultipleS_eq_sum_signs s.reverse,
    show (1 / (2 : ℚ) ^ s.reverse.length) = 1 / (2 : ℚ) ^ s.length by rw [List.length_reverse],
    sum_signs_reverse_eq s sSignWeight _ (sSignWeight_rev_mul s),
    smul_smul, mul_comm, ← smul_smul]
  split_ifs <;> simp only [finiteMultipleT_eq_sum_signs, finiteMultipleS_eq_sum_signs]

/-- Even-depth reversal for finite multiple $T$-values (Proposition 2.2, `prop:FMMVreversal`,
`main.tex` line 357): $T_{\mathcal{A}}(\overleftarrow{\mathbf{s}}) =
(-1)^{|\mathbf{s}|} T_{\mathcal{A}}(\mathbf{s})$ when $d = \mathrm{len}(\mathbf{s})$ is even. -/
theorem finiteMultipleT_reverse_of_even {s : List ℕ+} (hs : Even s.length) :
    finiteMultipleT (s.reverse.map PNat.val) =
      ((-1 : ℚ) ^ (s.map PNat.val).sum) • finiteMultipleT (s.map PNat.val) := by
  rw [finiteMultipleT_reverse_aux, ite_eq_left hs]

/-- Even-depth reversal for finite multiple $S$-values (Proposition 2.2, `prop:FMMVreversal`,
`main.tex` line 357): $S_{\mathcal{A}}(\overleftarrow{\mathbf{s}}) =
(-1)^{|\mathbf{s}|} S_{\mathcal{A}}(\mathbf{s})$ when $d = \mathrm{len}(\mathbf{s})$ is even. -/
theorem finiteMultipleS_reverse_of_even {s : List ℕ+} (hs : Even s.length) :
    finiteMultipleS (s.reverse.map PNat.val) =
      ((-1 : ℚ) ^ (s.map PNat.val).sum) • finiteMultipleS (s.map PNat.val) := by
  rw [finiteMultipleS_reverse_aux, ite_eq_left hs]

/-- Odd-depth reversal for finite multiple $T$-values (Proposition 2.2, `prop:FMMVreversal`,
`main.tex` line 363): $T_{\mathcal{A}}(\overleftarrow{\mathbf{s}}) =
(-1)^{|\mathbf{s}|} S_{\mathcal{A}}(\mathbf{s})$ when $d = \mathrm{len}(\mathbf{s})$ is odd. -/
theorem finiteMultipleT_reverse_of_odd {s : List ℕ+} (hs : Odd s.length) :
    finiteMultipleT (s.reverse.map PNat.val) =
      ((-1 : ℚ) ^ (s.map PNat.val).sum) • finiteMultipleS (s.map PNat.val) := by
  rw [finiteMultipleT_reverse_aux, ite_eq_right (Nat.not_even_iff_odd.mpr hs)]

/-- Odd-depth reversal for finite multiple $S$-values (Proposition 2.2, `prop:FMMVreversal`,
`main.tex` line 363): $S_{\mathcal{A}}(\overleftarrow{\mathbf{s}}) =
(-1)^{|\mathbf{s}|} T_{\mathcal{A}}(\mathbf{s})$ when $d = \mathrm{len}(\mathbf{s})$ is odd. -/
theorem finiteMultipleS_reverse_of_odd {s : List ℕ+} (hs : Odd s.length) :
    finiteMultipleS (s.reverse.map PNat.val) =
      ((-1 : ℚ) ^ (s.map PNat.val).sum) • finiteMultipleT (s.map PNat.val) := by
  rw [finiteMultipleS_reverse_aux, ite_eq_right (Nat.not_even_iff_odd.mpr hs)]

end FMMVReversal

/-! ### Section 2: Homogeneous Finite Euler Sums (Proposition 3.14 & Example 3.15) -/

section HomogeneousEulerSums

private def insertPositions (y : SignedIndex) (u : List SignedIndex) :
    List (List SignedIndex) :=
  (List.range (u.length + 1)).map fun j ↦ u.take j ++ y :: u.drop j

private def contractPositions (y : SignedIndex) (u : List SignedIndex) :
    List (List SignedIndex) :=
  (List.range u.length).map fun j ↦
    u.take j ++ signedIndexMul y (u.getD j y) :: u.drop (j + 1)

private lemma signedStuffle_singleton_perm (y : SignedIndex) (u : List SignedIndex) :
    (signedStuffle [y] u).Perm (insertPositions y u ++ contractPositions y u) := by
  induction u with
  | nil => simp [signedStuffle_nil_right, insertPositions, contractPositions]
  | cons z u ih =>
    have hins : insertPositions y (z :: u) =
        (y :: z :: u) :: (insertPositions y u).map (z :: ·) := by
      simp only [insertPositions, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.take_zero, List.drop_zero, List.nil_append, List.map_map]; rfl
    have hcon : contractPositions y (z :: u) =
        (signedIndexMul y z :: u) :: (contractPositions y u).map (z :: ·) := by
      simp only [contractPositions, List.length_cons, List.range_succ_eq_map, List.map_cons,
        List.take_zero, List.nil_append, List.getD_cons_zero, List.map_map]; rfl
    have hst : signedStuffle [y] (z :: u) =
        (y :: z :: u) :: ((signedStuffle [y] u).map (z :: ·) ++ [signedIndexMul y z :: u]) := by
      rw [signedStuffle_cons_cons, signedStuffle_def [] (z :: u), signedStuffle_def [] u]
      simp
    rw [hins, hcon, hst]
    refine List.Perm.cons (y :: z :: u) ?_
    have h1 : ((signedStuffle [y] u).map (z :: ·) ++ [signedIndexMul y z :: u]).Perm
        ((insertPositions y u).map (z :: ·) ++
          ((contractPositions y u).map (z :: ·) ++ [signedIndexMul y z :: u])) := by
      rw [← List.append_assoc, ← List.map_append]
      exact List.Perm.append_right _ (ih.map _)
    exact h1.trans (List.Perm.append_left _ (List.perm_append_singleton _ _))

private def iterSignedIndexMul (x : SignedIndex) : ℕ → SignedIndex
  | 0 => x
  | r + 1 => signedIndexMul (iterSignedIndexMul x r) x

private lemma insertPositions_replicate_self (x : SignedIndex) (m : ℕ) :
    insertPositions x (List.replicate m x) =
      List.replicate (m + 1) (List.replicate (m + 1) x) := by
  apply List.ext_getElem
  · simp [insertPositions]
  · intro j hj₁ _
    have hj : j < m + 1 := by simpa [insertPositions] using hj₁
    simp only [insertPositions, List.length_replicate, List.getElem_map, List.getElem_range,
      List.getElem_replicate, List.take_replicate, List.drop_replicate,
      Nat.min_eq_left (Nat.le_of_lt_succ hj)]
    rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega

private lemma contractPositions_replicate (y x : SignedIndex) (k : ℕ) :
    contractPositions y (List.replicate (k + 1) x) =
      insertPositions (signedIndexMul y x) (List.replicate k x) := by
  apply List.ext_getElem
  · simp [contractPositions, insertPositions]
  · intro j hj₁ _
    have hj : j < k + 1 := by simpa [contractPositions] using hj₁
    simp only [contractPositions, insertPositions, List.length_replicate, List.getElem_map,
      List.getElem_range, List.take_replicate, List.drop_replicate,
      Nat.min_eq_left (Nat.le_of_lt_succ hj), Nat.min_eq_left (Nat.le_of_lt hj),
      Nat.add_sub_add_right]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

private lemma newton_replicate (x : SignedIndex) (m : ℕ) :
    ((m + 1 : ℚ) • finiteEulerSum (List.replicate (m + 1) x)) =
      ∑ r ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ r) •
          (finiteEulerSum [iterSignedIndexMul x r] *
            finiteEulerSum (List.replicate (m - r) x)) := by
  let f : ℕ → KanekoZagierRing := fun r ↦
    ((-1 : ℚ) ^ r) •
      ((insertPositions (iterSignedIndexMul x r)
        (List.replicate (m - r) x)).map finiteEulerSum).sum
  have hmul : ∀ y u, finiteEulerSum [y] * finiteEulerSum u =
      ((insertPositions y u).map finiteEulerSum).sum +
        ((contractPositions y u).map finiteEulerSum).sum := fun y u ↦ by
    rw [finiteEulerSum_mul_eq_sum_signedStuffle,
      ((signedStuffle_singleton_perm y u).map finiteEulerSum).sum_eq,
      List.map_append, List.sum_append]
  have hterm : ∀ r ∈ Finset.range (m + 1),
      ((-1 : ℚ) ^ r) •
        (finiteEulerSum [iterSignedIndexMul x r] *
          finiteEulerSum (List.replicate (m - r) x)) =
      (f r - f (r + 1)) + (if r = m then f (m + 1) else 0) := by
    intro r hr
    have hrm : r ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    dsimp only [f]
    rw [hmul]
    by_cases hlt : r < m
    · have hne : r ≠ m := by omega
      rw [ite_eq_right hne, add_zero, smul_add, pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add]
      congr 2
      conv_lhs => rw [show m - r = (m - (r + 1)) + 1 by omega]
      rw [contractPositions_replicate]; rfl
    · have hreq : r = m := by omega
      subst hreq
      simp [contractPositions]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_range_sub' f (m + 1), Finset.sum_ite_eq' (Finset.range (m + 1)) m]
  simp only [Finset.self_mem_range_succ, ↓reduceIte, sub_add_cancel, f, pow_zero, one_smul,
    Nat.sub_zero, iterSignedIndexMul, insertPositions_replicate_self, List.map_replicate,
    List.sum_replicate, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_add, Nat.cast_one]

private lemma finiteEulerSum_singleton_of_even_abs (y : SignedIndex) (hy : Even y.abs) :
    finiteEulerSum [y] = 0 := by
  cases y with
  | pos a => exact finiteEulerSum_singleton_pos a
  | neg a =>
    rw [SignedIndex.neg_abs] at hy; obtain ⟨k, hk⟩ := hy
    have ha1 : 1 ≤ (a : ℕ) := a.2; have hk1 : 1 ≤ k := by omega
    rw [finiteEulerSum_singleton_neg_of_two_le (by omega : 2 ≤ (a : ℕ)),
      show (a : ℕ) = 2 * k by omega, MultipleZeta.bernoulliKanekoZagier_two_mul hk1, smul_zero]

private lemma even_iterSignedIndexMul_abs {s : ℕ+} (hs : Even (s : ℕ)) (r : ℕ) :
    Even (iterSignedIndexMul (.neg s) r).abs := by
  induction r with
  | zero => simpa [iterSignedIndexMul] using hs
  | succ r ih =>
    simp only [iterSignedIndexMul, signedIndexMul_abs, SignedIndex.neg_abs]
    exact ih.add hs

/-- Vanishing of homogeneous finite Euler sums at even barred indices (Proposition 3.14,
`main.tex` line 833): $\zeta_{\mathcal{A}}(\{\overline{s}\}^d) = 0$ for all $d \ge 1$ and even
$s \in \mathbb{N}_+$. -/
theorem finiteEulerSum_replicate_neg_of_even {d : ℕ} (hd : 1 ≤ d) {s : ℕ+} (hs : Even (s : ℕ)) :
    finiteEulerSum (List.replicate d (.neg s)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hn := newton_replicate (.neg s) m
  have hzero : (∑ r ∈ Finset.range (m + 1),
      ((-1 : ℚ) ^ r) •
        (finiteEulerSum [iterSignedIndexMul (.neg s) r] *
          finiteEulerSum (List.replicate (m - r) (.neg s)))) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [finiteEulerSum_singleton_of_even_abs _ (even_iterSignedIndexMul_abs hs r), zero_mul,
        smul_zero]
  rw [hzero] at hn
  exact smul_right_injective KanekoZagierRing
    (by positivity : ((m : ℚ) + 1) ≠ 0) (hn.trans (smul_zero _).symm)

/-- $\mathbb{Q}$-submodule spanned by monomials
$\mathtt{q}_2^{\delta_{s,1} k_0} \beta_{s k_1} \cdots \beta_{s k_\ell}$ with
$k_0 \in \mathbb{N}$, $k_1, \dots, k_\ell \in \mathbb{N}_{\mathrm{odd}}$ ($s k_j \ge 3$),
and $\delta_{s,1} k_0 + k_1 + \dots + k_\ell = d$ (`main.tex` line 830). -/
noncomputable def homogeneousNegSpan (s : ℕ+) (d : ℕ) : Submodule ℚ KanekoZagierRing :=
  Submodule.span ℚ {x : KanekoZagierRing |
    ∃ (k₀ : ℕ) (ks : List ℕ),
      ((s : ℕ) ≠ 1 → k₀ = 0) ∧
      (∀ k ∈ ks, Odd k ∧ 3 ≤ (s : ℕ) * k) ∧
      (if (s : ℕ) = 1 then k₀ else 0) + ks.sum = d ∧
      x = fermatQuotientTwo ^ (if (s : ℕ) = 1 then k₀ else 0) *
        (ks.map fun k ↦ bernoulliKanekoZagier ((s : ℕ) * k)).prod}

private lemma iterSignedIndexMul_neg_eq (s : ℕ+) (r : ℕ) :
    iterSignedIndexMul (.neg s) r =
      if Even r then
        .neg ⟨(r + 1) * (s : ℕ), Nat.mul_pos (Nat.succ_pos r) s.pos⟩
      else
        .pos ⟨(r + 1) * (s : ℕ), Nat.mul_pos (Nat.succ_pos r) s.pos⟩ := by
  induction r with
  | zero =>
    simp only [iterSignedIndexMul, Even.zero, ↓reduceIte, zero_add, one_mul]
    rfl
  | succ r ih =>
    rw [iterSignedIndexMul, ih]
    rcases Nat.even_or_odd r with hev | hodd
    · have hnot : ¬ Even (r + 1) := Nat.not_even_iff_odd.mpr (hev.add_odd odd_one)
      rw [ite_eq_left hev, ite_eq_right hnot, signedIndexMul_def]
      dsimp only
      congr 1; apply PNat.eq
      change (r + 1) * (s : ℕ) + (s : ℕ) = (r + 1 + 1) * (s : ℕ); ring
    · have hev' : Even (r + 1) := hodd.add_odd odd_one
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), ite_eq_left hev', signedIndexMul_def]
      dsimp only
      congr 1; apply PNat.eq
      change (r + 1) * (s : ℕ) + (s : ℕ) = (r + 1 + 1) * (s : ℕ); ring

private lemma q2_mul_mem_homogeneousNegSpan {s : ℕ+} (hs1 : (s : ℕ) = 1) {d : ℕ}
    {y : KanekoZagierRing} (hy : y ∈ homogeneousNegSpan s d) :
    fermatQuotientTwo * y ∈ homogeneousNegSpan s (d + 1) := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
    rw [mul_add]; exact Submodule.add_mem _ ha hb) (fun c a _ ha ↦ by
    rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy
  rintro x ⟨k₀, ks, _, hks, hsum, rfl⟩
  refine Submodule.subset_span ⟨k₀ + 1, ks, fun h ↦ absurd hs1 h, hks, ?_, ?_⟩
  · simp only [hs1, ↓reduceIte] at hsum ⊢; omega
  · simp only [hs1, ↓reduceIte, pow_succ', mul_assoc]

private lemma beta_mul_mem_homogeneousNegSpan (s : ℕ+) {k : ℕ} (hk : Odd k)
    (hsk : 3 ≤ (s : ℕ) * k) {d : ℕ} {y : KanekoZagierRing} (hy : y ∈ homogeneousNegSpan s d) :
    bernoulliKanekoZagier ((s : ℕ) * k) * y ∈ homogeneousNegSpan s (d + k) := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by
    rw [mul_add]; exact Submodule.add_mem _ ha hb) (fun c a _ ha ↦ by
    rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hy
  rintro x ⟨k₀, ks, hk₀, hks, hsum, rfl⟩
  refine Submodule.subset_span ⟨k₀, k :: ks, hk₀, fun m hm ↦ ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨hk, hsk⟩
    · exact hks m hm'
  · simp only [List.sum_cons]; omega
  · simp only [List.map_cons, List.prod_cons]; ring

/-- **Proposition 3.14** (`main.tex` lines 827--834): for all $d \in \mathbb{N}$ and $s \in
\mathbb{N}_+$, $\zeta_{\mathcal{A}}(\{\overline{s}\}^d)$ lies in the $\mathbb{Q}$-span of
monomials $\mathtt{q}_2^{\delta_{s,1} k_0} \beta_{s k_1} \cdots \beta_{s k_\ell}$ with
$k_0 \in \mathbb{N}$, $k_1, \dots, k_\ell \in \mathbb{N}_{\mathrm{odd}}$, and
$\delta_{s,1} k_0 + k_1 + \dots + k_\ell = d$. -/
theorem finiteEulerSum_replicate_neg_mem_span (s : ℕ+) (d : ℕ) :
    finiteEulerSum (List.replicate d (.neg s)) ∈ homogeneousNegSpan s d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases d with _ | m
    · simp only [List.replicate_zero, finiteEulerSum_nil]
      refine Submodule.subset_span ⟨0, [], fun _ ↦ rfl, fun _ h ↦ by simp at h, ?_, ?_⟩
      · simp
      · simp
    · have hn := newton_replicate (.neg s) m
      have hsum_mem :
          (∑ r ∈ Finset.range (m + 1),
            ((-1 : ℚ) ^ r) •
              (finiteEulerSum [iterSignedIndexMul (.neg s) r] *
                finiteEulerSum (List.replicate (m - r) (.neg s)))) ∈
          homogeneousNegSpan s (m + 1) := by
        refine Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _ ?_
        have hrm : r ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        rw [iterSignedIndexMul_neg_eq]
        split_ifs with hev
        · set k : ℕ := r + 1
          have hk_odd : Odd k := hev.add_odd odd_one
          by_cases hsk3 : 3 ≤ (s : ℕ) * k
          · let sk : ℕ+ := ⟨k * (s : ℕ), Nat.mul_pos (Nat.succ_pos r) s.pos⟩
            have hsk_val : (sk : ℕ) = (s : ℕ) * k := by dsimp [sk]; ring
            have hsing := finiteEulerSum_singleton_neg_of_two_le (s := sk) (by omega)
            change finiteEulerSum [.neg sk] * finiteEulerSum (List.replicate (m - r) (.neg s)) ∈
              homogeneousNegSpan s (m + 1)
            rw [hsing, hsk_val, smul_mul_assoc]
            refine Submodule.smul_mem _ _ ?_
            have hrec := beta_mul_mem_homogeneousNegSpan s hk_odd hsk3 (ih (m - r) (by omega))
            rwa [show m - r + k = m + 1 by dsimp [k]; omega] at hrec
          · have hs_pos : 1 ≤ (s : ℕ) := s.pos
            have hk_pos : 1 ≤ k := Nat.succ_pos r
            have hlt3 : (s : ℕ) * k < 3 := Nat.lt_of_not_ge hsk3
            have hpos1 : 1 ≤ (s : ℕ) * k := Nat.mul_pos hs_pos hk_pos
            have hsk_cases : (s : ℕ) * k = 1 ∨ (s : ℕ) * k = 2 := by omega
            rcases hsk_cases with hsk1 | hsk2
            · have hs1 : (s : ℕ) = 1 := by nlinarith
              have hk1 : k = 1 := by nlinarith
              have hr0 : r = 0 := by omega
              subst hr0
              have hs_eq1 : s = 1 := Subtype.ext hs1
              subst hs_eq1
              change finiteEulerSum [.neg 1] * finiteEulerSum (List.replicate (m - 0) (.neg 1)) ∈
                homogeneousNegSpan 1 (m + 1)
              rw [finiteEulerSum_singleton_neg_one, smul_mul_assoc]
              exact Submodule.smul_mem _ _
                (q2_mul_mem_homogeneousNegSpan rfl (ih (m - 0) (by omega)))
            · let sk : ℕ+ := ⟨k * (s : ℕ), Nat.mul_pos hk_pos hs_pos⟩
              have hev_sk : Even (sk : ℕ) := ⟨1, by dsimp [sk]; linarith [mul_comm k (s : ℕ)]⟩
              change finiteEulerSum [.neg sk] * finiteEulerSum (List.replicate (m - r) (.neg s)) ∈
                homogeneousNegSpan s (m + 1)
              rw [finiteEulerSum_singleton_of_even_abs (.neg sk)
                (by simpa [SignedIndex.neg_abs] using hev_sk), zero_mul]
              exact Submodule.zero_mem _
        · let sk : ℕ+ := ⟨(r + 1) * (s : ℕ), Nat.mul_pos (Nat.succ_pos r) s.pos⟩
          change finiteEulerSum [.pos sk] * finiteEulerSum (List.replicate (m - r) (.neg s)) ∈
            homogeneousNegSpan s (m + 1)
          rw [finiteEulerSum_singleton_pos, zero_mul]
          exact Submodule.zero_mem _
      have hscaled := Submodule.smul_mem (homogeneousNegSpan s (m + 1))
        (((m + 1 : ℚ))⁻¹) hsum_mem
      rw [← hn, smul_smul, inv_mul_cancel₀ (by positivity : (m + 1 : ℚ) ≠ 0), one_smul] at hscaled
      exact hscaled

private lemma iterSignedIndexMul_neg_one_eval :
    finiteEulerSum [iterSignedIndexMul (.neg 1) 0] = (-2 : ℚ) • fermatQuotientTwo ∧
    finiteEulerSum [iterSignedIndexMul (.neg 1) 1] = 0 ∧
    finiteEulerSum [iterSignedIndexMul (.neg 1) 2] = -(3 / 2 : ℚ) • bernoulliKanekoZagier 3 ∧
    finiteEulerSum [iterSignedIndexMul (.neg 1) 3] = 0 ∧
    finiteEulerSum [iterSignedIndexMul (.neg 1) 4] = -(15 / 8 : ℚ) • bernoulliKanekoZagier 5 ∧
    finiteEulerSum [iterSignedIndexMul (.neg 1) 5] = 0 := by
  refine ⟨finiteEulerSum_singleton_neg_one, finiteEulerSum_singleton_pos 2, ?_,
    finiteEulerSum_singleton_pos 4, ?_, finiteEulerSum_singleton_pos 6⟩
  · have h2 : iterSignedIndexMul (.neg 1) 2 = .neg 3 := rfl
    rw [h2, finiteEulerSum_singleton_neg_of_two_le (by decide)]; norm_num
  · have h4 : iterSignedIndexMul (.neg 1) 4 = .neg 5 := rfl
    rw [h4, finiteEulerSum_singleton_neg_of_two_le (by decide)]; norm_num

/-- Evaluation of $\zeta_{\mathcal{A}}(\{\overline{1}\}^6)$ (Example 3.15, `main.tex` line 857):
$$\zeta_{\mathcal{A}}(\{\overline{1}\}^6) = \frac{4}{45}\mathtt{q}_2^6 +
\frac{3}{4}\mathtt{q}_2\beta_5 + \frac{1}{8}\beta_3^2 + \frac{2}{3}\mathtt{q}_2^3\beta_3.$$ -/
theorem finiteEulerSum_replicate_neg_one_six :
    finiteEulerSum (List.replicate 6 (.neg 1)) =
      (4 / 45 : ℚ) • fermatQuotientTwo ^ 6 +
        (3 / 4 : ℚ) • (fermatQuotientTwo * bernoulliKanekoZagier 5) +
        (1 / 8 : ℚ) • bernoulliKanekoZagier 3 ^ 2 +
        (2 / 3 : ℚ) • (fermatQuotientTwo ^ 3 * bernoulliKanekoZagier 3) := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := iterSignedIndexMul_neg_one_eval
  have he0 : finiteEulerSum (List.replicate 0 (.neg 1)) = 1 := finiteEulerSum_nil
  have he1 : finiteEulerSum (List.replicate 1 (.neg 1)) = (-2 : ℚ) • fermatQuotientTwo :=
    finiteEulerSum_singleton_neg_one
  have he2 : finiteEulerSum (List.replicate 2 (.neg 1)) = (2 : ℚ) • fermatQuotientTwo ^ 2 := by
    have hn := newton_replicate (.neg 1) 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self,
      pow_zero, pow_one, hp0, hp1, he0, he1, zero_mul, smul_zero, zero_add, add_zero, ← sq,
      one_smul] at hn
    norm_num [smul_pow] at hn
    refine smul_right_injective KanekoZagierRing (by norm_num : (2 : ℚ) ≠ 0) ?_
    simp only [List.replicate_succ, List.replicate_zero]
    rw [hn, smul_smul]; congr 1; norm_num
  have he3 : finiteEulerSum (List.replicate 3 (.neg 1)) =
      -(4 / 3 : ℚ) • fermatQuotientTwo ^ 3 - (1 / 2 : ℚ) • bernoulliKanekoZagier 3 := by
    have hn := newton_replicate (.neg 1) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.reduceSub,
      Nat.sub_self, pow_zero, pow_one, even_two.neg_one_pow, hp0, hp1, hp2, he0, he1, he2,
      zero_mul, smul_zero, zero_add, add_zero, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul] at hn
    rw [show fermatQuotientTwo * fermatQuotientTwo ^ 2 = fermatQuotientTwo ^ 3 by ring] at hn
    norm_num at hn
    refine smul_right_injective KanekoZagierRing (by norm_num : (3 : ℚ) ≠ 0) ?_
    simp only [List.replicate_succ, List.replicate_zero]
    rw [hn]; simp only [smul_sub, smul_smul]; norm_num; module
  have he4 : finiteEulerSum (List.replicate 4 (.neg 1)) =
      (2 / 3 : ℚ) • fermatQuotientTwo ^ 4 + fermatQuotientTwo * bernoulliKanekoZagier 3 := by
    have hn := newton_replicate (.neg 1) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.reduceSub,
      Nat.sub_self, pow_zero, pow_one, even_two.neg_one_pow, (by decide : Odd 3).neg_one_pow,
      hp0, hp1, hp2, hp3, he0, he1, he2, he3, zero_mul, smul_zero, zero_add, add_zero,
      mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul] at hn
    rw [show fermatQuotientTwo * fermatQuotientTwo ^ 3 = fermatQuotientTwo ^ 4 by ring,
      mul_comm (bernoulliKanekoZagier 3)] at hn
    norm_num at hn
    refine smul_right_injective KanekoZagierRing (by norm_num : (4 : ℚ) ≠ 0) ?_
    simp only [List.replicate_succ, List.replicate_zero]
    rw [hn]; simp only [smul_add, smul_smul]; norm_num; module
  have he5 : finiteEulerSum (List.replicate 5 (.neg 1)) =
      -(4 / 15 : ℚ) • fermatQuotientTwo ^ 5 -
        fermatQuotientTwo ^ 2 * bernoulliKanekoZagier 3 -
        (3 / 8 : ℚ) • bernoulliKanekoZagier 5 := by
    have hn := newton_replicate (.neg 1) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.reduceSub,
      Nat.sub_self, pow_zero, pow_one, even_two.neg_one_pow, (by decide : Odd 3).neg_one_pow,
      (by decide : Even 4).neg_one_pow, hp0, hp1, hp2, hp3, hp4, he0, he1, he2, he3, he4,
      zero_mul, smul_zero, zero_add, add_zero, mul_add, mul_one, smul_add,
      smul_mul_assoc, mul_smul_comm, smul_smul] at hn
    rw [show fermatQuotientTwo * fermatQuotientTwo ^ 4 = fermatQuotientTwo ^ 5 by ring,
      show fermatQuotientTwo * (fermatQuotientTwo * bernoulliKanekoZagier 3) =
        fermatQuotientTwo ^ 2 * bernoulliKanekoZagier 3 by ring,
      mul_comm (bernoulliKanekoZagier 3)] at hn
    norm_num at hn
    refine smul_right_injective KanekoZagierRing (by norm_num : (5 : ℚ) ≠ 0) ?_
    simp only [List.replicate_succ, List.replicate_zero]
    rw [hn]; simp only [smul_sub, smul_smul]; norm_num; module
  have hn := newton_replicate (.neg 1) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.reduceSub,
    Nat.sub_self, pow_zero, pow_one, even_two.neg_one_pow, (by decide : Odd 3).neg_one_pow,
    (by decide : Even 4).neg_one_pow, (by decide : Odd 5).neg_one_pow,
    hp0, hp1, hp2, hp3, hp4, hp5, he0, he1, he2, he3, he4, he5,
    zero_mul, smul_zero, zero_add, add_zero, mul_sub, smul_sub,
    smul_mul_assoc, mul_smul_comm, smul_smul] at hn
  rw [show fermatQuotientTwo * fermatQuotientTwo ^ 5 = fermatQuotientTwo ^ 6 by ring,
    show fermatQuotientTwo * (fermatQuotientTwo ^ 2 * bernoulliKanekoZagier 3) =
      fermatQuotientTwo ^ 3 * bernoulliKanekoZagier 3 by ring,
    mul_comm (bernoulliKanekoZagier 3) (fermatQuotientTwo ^ 3), ← sq,
    mul_comm (bernoulliKanekoZagier 5)] at hn
  norm_num at hn
  refine smul_right_injective KanekoZagierRing (by norm_num : (6 : ℚ) ≠ 0) ?_
  simp only [List.replicate_succ, List.replicate_zero]
  rw [hn]; simp only [smul_add, smul_smul]; norm_num; module

end HomogeneousEulerSums

/-! ### Section 3: Even-Depth Reversal for Finite Alternating MTVs (Proposition 4.1) -/

section FAMTVReversal

private def revDescBoundedTuple {p d₁ d₂ : ℕ} (hd : d₁ = d₂) (t : DescBoundedTuple p d₁) :
    DescBoundedTuple p d₂ :=
  ⟨fun j ↦ p - t.1 ⟨d₁ - 1 - j.1, by omega⟩,
    fun i j hij ↦ by
      have hij' : i.1 < j.1 := hij
      let idxJ : Fin d₁ := ⟨d₁ - 1 - j.1, by omega⟩
      let idxI : Fin d₁ := ⟨d₁ - 1 - i.1, by omega⟩
      have h1 : t.1 idxJ < p := (t.2.2 idxJ).2
      have h2 : t.1 idxI < p := (t.2.2 idxI).2
      have hidx_lt : idxJ.1 < idxI.1 := by dsimp only [idxJ, idxI]; omega
      have h3 : t.1 idxI < t.1 idxJ := t.2.1 (Fin.lt_def.mpr hidx_lt)
      change p - t.1 idxJ < p - t.1 idxI
      omega,
    fun j ↦ by have hj := t.2.2 ⟨d₁ - 1 - j.1, by omega⟩; dsimp only; omega⟩

private def revDescBoundedTupleEquiv (p : ℕ) {d₁ d₂ : ℕ} (hd : d₁ = d₂) :
    DescBoundedTuple p d₁ ≃ DescBoundedTuple p d₂ where
  toFun := revDescBoundedTuple hd
  invFun := revDescBoundedTuple hd.symm
  left_inv t := by
    subst hd; ext j; have hj : j.1 < d₁ := j.2; have h2 := (t.2.2 j).2
    dsimp only [revDescBoundedTuple]
    have hidx : (⟨d₁ - 1 - (d₁ - 1 - j.1), by omega⟩ : Fin d₁) = j := Fin.ext (by dsimp only; omega)
    rw [hidx]; omega
  right_inv t := by
    subst hd; ext j; have hj : j.1 < d₁ := j.2; have h2 := (t.2.2 j).2
    dsimp only [revDescBoundedTuple]
    have hidx : (⟨d₁ - 1 - (d₁ - 1 - j.1), by omega⟩ : Fin d₁) = j := Fin.ext (by dsimp only; omega)
    rw [hidx]; omega

private lemma le_descBoundedTuple_apply {M d : ℕ} (t : DescBoundedTuple M d) :
    ∀ (r : ℕ) (i : Fin d), d - 1 - i.1 = r → d - i.1 ≤ t.1 i
  | 0, i, hr => by have hi : i.1 < d := i.2; have hpos := (t.2.2 i).1; omega
  | r + 1, i, hr => by
    have hi : i.1 + 1 < d := by have := i.2; omega
    have hstep := le_descBoundedTuple_apply t r ⟨i.1 + 1, hi⟩ (by dsimp only; omega)
    have hlt : t.1 ⟨i.1 + 1, hi⟩ < t.1 i := t.2.1 (show i.1 < i.1 + 1 by omega)
    dsimp only at hstep; omega

private lemma sign_pow_of_add_eq {R : Type*} [CommRing R] (σ : R) (hσ : σ ^ 2 = 1)
    {a b c : ℕ} (h : a + b = c) :
    σ ^ a = σ ^ c * σ ^ b := by
  calc
    σ ^ a = σ ^ a * (σ ^ b * σ ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul, hσ, one_pow, mul_one]
    _ = (σ ^ a * σ ^ b) * σ ^ b := by ring
    _ = σ ^ c * σ ^ b := by rw [← pow_add, h]

private lemma prod_signedIndexRingSign_eq {R : Type*} [CommRing R] (s : List SignedIndex) :
    (∏ i : Fin s.length, signedIndexRingSign R s[i]) = (-1 : R) ^ signedNegCount s := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.prod_univ_succ]
    have htail : (∏ i : Fin xs.length, signedIndexRingSign R ((x :: xs)[i.succ])) =
        (-1 : R) ^ signedNegCount xs := ih
    rw [htail]; cases x <;> simp [signedIndexRingSign_def, pow_succ']

private lemma sum_fin_abs_eq_weight_alt (s : List SignedIndex) :
    (∑ i : Fin s.length, (s[i].abs : ℕ)) = SignedIndex.weight s := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, SignedIndex.weight_cons]
    have hs : (∑ i : Fin xs.length, ((x :: xs)[i.succ].abs : ℕ)) = SignedIndex.weight xs := ih
    rw [hs]; rfl

/-- Even-depth reversal relation for finite alternating multiple $T$-values (Proposition 4.1,
`prop:FAMTVreversal`, `main.tex` line 948): for $\mathbf{s} \in \mathbb{D}^d$ with $d$ even,
$$T_{\mathcal{A}}(\overleftarrow{\mathbf{s}}) =
(\sigma_1 \cdots \sigma_d)^{(p - 1 - d)/2} (-1)^{|\mathbf{s}|} T_{\mathcal{A}}(\mathbf{s}).$$ -/
theorem finiteAltMultipleT_reverse_of_even {s : List SignedIndex} (hs : Even s.length) :
    finiteAltMultipleT s.reverse =
      ((if Even (signedNegCount s) then (1 : ℚ) else (-1 : ℚ) ^ (s.length / 2)) *
        (-1 : ℚ) ^ SignedIndex.weight s) •
        ((if Even (signedNegCount s) then (1 : KanekoZagierRing) else negOneHalfPrime) *
          finiteAltMultipleT s) := by
  rcases hs with ⟨k, hk⟩
  have hhalf : s.length / 2 = k := by omega
  rw [hhalf, finiteAltMultipleT_def, finiteAltMultipleT_def, negOneHalfPrime_def]
  split_ifs with hev
  · rw [one_mul (mkKanekoZagier _), rat_smul_mkKanekoZagier]
    refine mkKanekoZagier_eq_of_forall_gt (max 3 s.length) fun p hp_gt ↦ ?_
    rcases p with ⟨p, hp⟩; have : Fact p.Prime := ⟨hp⟩; dsimp only at hp_gt ⊢
    have hp3 : 3 ≤ p := by omega
    have hsp : s.length < p := by omega
    have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    rw [descTruncatedAltT_def, descTruncatedAltT_def]
    let e := revDescBoundedTupleEquiv p (List.length_reverse : s.reverse.length = s.length)
    have hpar_iff : ∀ t : DescBoundedTuple p s.reverse.length,
        IsMultipleTParity t.1 ↔ IsMultipleTParity (e t).1 := by
      intro t; rw [IsMultipleTParity_def, IsMultipleTParity_def]
      constructor
      · intro ht i
        let j : Fin s.reverse.length := ⟨s.reverse.length - 1 - i.1, by simp; omega⟩
        have htj := ht j; have hj_lt : t.1 j < p := (t.2.2 j).2
        have hidx : (e t).1 i = p - t.1 j := by
          dsimp only [e, revDescBoundedTupleEquiv, revDescBoundedTuple, Equiv.coe_fn_mk, j]
        rw [hidx]
        have hjval : j.1 = k + k - 1 - i.1 := by dsimp [j]; simp; omega
        have hsrev : s.reverse.length = k + k := by simp; omega
        omega
      · intro het j
        let i : Fin s.length := ⟨s.length - 1 - j.1, by have := j.2; simp at this; omega⟩
        have heti := het i; have hj_lt : t.1 j < p := (t.2.2 j).2
        have hidx : (e t).1 i = p - t.1 j := by
          dsimp only [e, revDescBoundedTupleEquiv, revDescBoundedTuple, Equiv.coe_fn_mk, i]
          exact congrArg (fun x ↦ p - t.1 x) (Fin.ext (by
            have hj : j.1 < s.length := by simpa using j.2
            simp only [List.length_reverse]
            omega))
        rw [hidx] at heti
        have hival : i.1 = k + k - 1 - j.1 := by dsimp [i]; omega
        have hsrev : s.reverse.length = k + k := by simp; omega
        omega
    have hsum_eq :
        (∑ n : DescBoundedTuple p s.reverse.length with IsMultipleTParity n.1,
          ∏ j : Fin s.reverse.length,
            ((signedIndexRingSign (ZMod p) s.reverse[j]) ^
                ((n.1 j - (s.reverse.length - j.1)) / 2)) /
              ((n.1 j : ZMod p) ^ (s.reverse[j].abs : ℕ))) =
        ∑ m : DescBoundedTuple p s.length with IsMultipleTParity m.1,
          ∏ j : Fin s.reverse.length,
            ((signedIndexRingSign (ZMod p) s.reverse[j]) ^
                (((e.symm m).1 j - (s.reverse.length - j.1)) / 2)) /
              (((e.symm m).1 j : ZMod p) ^ (s.reverse[j].abs : ℕ)) := by
      refine Finset.sum_bij (fun n _ ↦ e n)
        (fun n hn ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
          exact (hpar_iff n).mp hn)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          exact ⟨e.symm m, (hpar_iff (e.symm m)).mpr (by simpa using hm), e.apply_symm_apply m⟩)
        (fun n _ ↦ by simp)
    rw [hsum_eq]
    have hcoeff_cast :
        (((1 : ℚ) * (-1 : ℚ) ^ SignedIndex.weight s : ℚ) : ZMod p) =
        ((-1 : ZMod p) ^ signedNegCount s) ^ ((p - 1) / 2 - k) *
          (-1 : ZMod p) ^ SignedIndex.weight s := by
      simp [hev.neg_one_pow]
    rw [hcoeff_cast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_par : IsMultipleTParity m.1 := (Finset.mem_filter.mp hm).2
    let ep := revFinEquiv (List.length_reverse : s.reverse.length = s.length)
    have hterm : ∀ j : Fin s.reverse.length,
        ((signedIndexRingSign (ZMod p) s.reverse[j]) ^
            (((e.symm m).1 j - (s.reverse.length - j.1)) / 2)) /
          (((e.symm m).1 j : ZMod p) ^ (s.reverse[j].abs : ℕ)) =
        ((signedIndexRingSign (ZMod p) s[ep j]) ^ ((p - 1) / 2 - k) *
          (-1 : ZMod p) ^ (s[ep j].abs : ℕ)) *
        (((signedIndexRingSign (ZMod p) s[ep j]) ^ ((m.1 (ep j) - (s.length - (ep j).1)) / 2)) /
          ((m.1 (ep j) : ZMod p) ^ (s[ep j].abs : ℕ))) := by
      intro j
      have hidx_rev : s.reverse[j] = s[ep j] := by
        simp [ep, revFinEquiv_apply, List.getElem_reverse]
      have hm_lt : m.1 (ep j) < p := (m.2.2 (ep j)).2
      have he_val : (e.symm m).1 j = p - m.1 (ep j) := rfl
      rw [hidx_rev, he_val]
      have hlow_m : s.length - (ep j).1 ≤ m.1 (ep j) :=
        le_descBoundedTuple_apply m (s.length - 1 - (ep j).1) (ep j) rfl
      have hlow_n : s.reverse.length - j.1 ≤ (e.symm m).1 j :=
        le_descBoundedTuple_apply (e.symm m) (s.reverse.length - 1 - j.1) j rfl
      rw [he_val] at hlow_n
      have hpar_m : m.1 (ep j) % 2 = (s.length - (ep j).1) % 2 := hm_par (ep j)
      have hj_eq : s.reverse.length - j.1 = (ep j).1 + 1 := by
        dsimp [ep, revFinEquiv]; have := j.2; simp at this ⊢; omega
      have hadd_exp :
          ((p - m.1 (ep j) - (s.reverse.length - j.1)) / 2) +
            ((m.1 (ep j) - (s.length - (ep j).1)) / 2) =
          (p - 1) / 2 - k := by
        rw [hj_eq] at hlow_n ⊢; have hep_lt : (ep j).1 < k + k := by have := (ep j).2; omega
        omega
      have hsq : (signedIndexRingSign (ZMod p) s[ep j]) ^ 2 = 1 := by
        cases s[ep j] <;> simp [signedIndexRingSign_def]
      have hnum := sign_pow_of_add_eq (signedIndexRingSign (ZMod p) s[ep j]) hsq hadd_exp
      have hden : (((p - m.1 (ep j) : ℕ) : ZMod p) ^ (s[ep j].abs : ℕ))⁻¹ =
          (-1 : ZMod p) ^ (s[ep j].abs : ℕ) * (((m.1 (ep j) : ZMod p) ^ (s[ep j].abs : ℕ))⁻¹) := by
        have hden_pow : (((p - m.1 (ep j) : ℕ) : ZMod p) ^ (s[ep j].abs : ℕ)) =
            (-1 : ZMod p) ^ (s[ep j].abs : ℕ) * ((m.1 (ep j) : ZMod p) ^ (s[ep j].abs : ℕ)) := by
          rw [Nat.cast_sub hm_lt.le, ZMod.natCast_self, zero_sub, neg_eq_neg_one_mul, mul_pow]
        have hinv_neg : ((-1 : ZMod p) ^ (s[ep j].abs : ℕ))⁻¹ = (-1 : ZMod p) ^ (s[ep j].abs : ℕ) :=
          inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, even_two_mul _ |>.neg_one_pow])
        rw [hden_pow, mul_inv_rev, mul_comm, hinv_neg]
      rw [div_eq_mul_inv, div_eq_mul_inv, hnum, hden]; ring
    simp_rw [hterm]
    rw [Fintype.prod_equiv ep
      (fun j ↦ ((signedIndexRingSign (ZMod p) s[ep j]) ^ ((p - 1) / 2 - k) *
          (-1 : ZMod p) ^ (s[ep j].abs : ℕ)) *
        (((signedIndexRingSign (ZMod p) s[ep j]) ^ ((m.1 (ep j) - (s.length - (ep j).1)) / 2)) /
          ((m.1 (ep j) : ZMod p) ^ (s[ep j].abs : ℕ))))
      (fun i ↦ ((signedIndexRingSign (ZMod p) s[i]) ^ ((p - 1) / 2 - k) *
          (-1 : ZMod p) ^ (s[i].abs : ℕ)) *
        (((signedIndexRingSign (ZMod p) s[i]) ^ ((m.1 i - (s.length - i.1)) / 2)) /
          ((m.1 i : ZMod p) ^ (s[i].abs : ℕ))))
      (fun _ ↦ rfl),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow, Finset.prod_pow_eq_pow_sum,
      prod_signedIndexRingSign_eq, sum_fin_abs_eq_weight_alt]
  · rw [← map_mul, rat_smul_mkKanekoZagier]
    refine mkKanekoZagier_eq_of_forall_gt (max 3 s.length) fun p hp_gt ↦ ?_
    simp only [Pi.mul_apply]
    rcases p with ⟨p, hp⟩; have : Fact p.Prime := ⟨hp⟩; dsimp only at hp_gt ⊢
    have hp3 : 3 ≤ p := by omega
    have hsp : s.length < p := by omega
    have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    rw [descTruncatedAltT_def, descTruncatedAltT_def]
    let e := revDescBoundedTupleEquiv p (List.length_reverse : s.reverse.length = s.length)
    have hpar_iff : ∀ t : DescBoundedTuple p s.reverse.length,
        IsMultipleTParity t.1 ↔ IsMultipleTParity (e t).1 := by
      intro t; rw [IsMultipleTParity_def, IsMultipleTParity_def]
      constructor
      · intro ht i
        let j : Fin s.reverse.length := ⟨s.reverse.length - 1 - i.1, by simp; omega⟩
        have htj := ht j; have hj_lt : t.1 j < p := (t.2.2 j).2
        have hidx : (e t).1 i = p - t.1 j := by
          dsimp only [e, revDescBoundedTupleEquiv, revDescBoundedTuple, Equiv.coe_fn_mk, j]
        rw [hidx]
        have hjval : j.1 = k + k - 1 - i.1 := by dsimp [j]; simp; omega
        have hsrev : s.reverse.length = k + k := by simp; omega
        omega
      · intro het j
        let i : Fin s.length := ⟨s.length - 1 - j.1, by have := j.2; simp at this; omega⟩
        have heti := het i; have hj_lt : t.1 j < p := (t.2.2 j).2
        have hidx : (e t).1 i = p - t.1 j := by
          dsimp only [e, revDescBoundedTupleEquiv, revDescBoundedTuple, Equiv.coe_fn_mk, i]
          exact congrArg (fun x ↦ p - t.1 x) (Fin.ext (by
            have hj : j.1 < s.length := by simpa using j.2
            simp only [List.length_reverse]
            omega))
        rw [hidx] at heti
        have hival : i.1 = k + k - 1 - j.1 := by dsimp [i]; omega
        have hsrev : s.reverse.length = k + k := by simp; omega
        omega
    have hsum_eq :
        (∑ n : DescBoundedTuple p s.reverse.length with IsMultipleTParity n.1,
          ∏ j : Fin s.reverse.length,
            ((signedIndexRingSign (ZMod p) s.reverse[j]) ^
                ((n.1 j - (s.reverse.length - j.1)) / 2)) /
              ((n.1 j : ZMod p) ^ (s.reverse[j].abs : ℕ))) =
        ∑ m : DescBoundedTuple p s.length with IsMultipleTParity m.1,
          ∏ j : Fin s.reverse.length,
            ((signedIndexRingSign (ZMod p) s.reverse[j]) ^
                (((e.symm m).1 j - (s.reverse.length - j.1)) / 2)) /
              (((e.symm m).1 j : ZMod p) ^ (s.reverse[j].abs : ℕ)) := by
      refine Finset.sum_bij (fun n _ ↦ e n)
        (fun n hn ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
          exact (hpar_iff n).mp hn)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          exact ⟨e.symm m, (hpar_iff (e.symm m)).mpr (by simpa using hm), e.apply_symm_apply m⟩)
        (fun n _ ↦ by simp)
    rw [hsum_eq]
    have hcoeff_cast :
        ((((-1 : ℚ) ^ k * (-1 : ℚ) ^ SignedIndex.weight s : ℚ) : ZMod p)) *
          ((if 3 ≤ p then (-1 : ZMod p) ^ ((p - 1) / 2) else 0) *
            ∑ m : DescBoundedTuple p s.length with IsMultipleTParity m.1,
              ∏ i : Fin s.length,
                ((signedIndexRingSign (ZMod p) s[i]) ^ ((m.1 i - (s.length - i.1)) / 2)) /
                  ((m.1 i : ZMod p) ^ (s[i].abs : ℕ))) =
        (((-1 : ZMod p) ^ signedNegCount s) ^ ((p - 1) / 2 - k) *
          (-1 : ZMod p) ^ SignedIndex.weight s) *
        ∑ m : DescBoundedTuple p s.length with IsMultipleTParity m.1,
          ∏ i : Fin s.length,
            ((signedIndexRingSign (ZMod p) s[i]) ^ ((m.1 i - (s.length - i.1)) / 2)) /
              ((m.1 i : ZMod p) ^ (s[i].abs : ℕ)) := by
      simp only [hp3, ↓reduceIte]
      have hcast_q : ((((-1 : ℚ) ^ k * (-1 : ℚ) ^ SignedIndex.weight s : ℚ) : ZMod p)) =
          (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ SignedIndex.weight s := by
        rcases Nat.even_or_odd k with hk_par | hk_par <;>
          rcases Nat.even_or_odd (SignedIndex.weight s) with hw_par | hw_par <;>
          simp [hk_par.neg_one_pow, hw_par.neg_one_pow]
      rw [hcast_q, (Nat.not_even_iff_odd.mp hev).neg_one_pow,
        sign_pow_of_add_eq (-1 : ZMod p) neg_one_sq (by omega : (p - 1) / 2 - k + k = (p - 1) / 2)]
      ring
    rw [hcoeff_cast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_par : IsMultipleTParity m.1 := (Finset.mem_filter.mp hm).2
    let ep := revFinEquiv (List.length_reverse : s.reverse.length = s.length)
    have hterm : ∀ j : Fin s.reverse.length,
        ((signedIndexRingSign (ZMod p) s.reverse[j]) ^
            (((e.symm m).1 j - (s.reverse.length - j.1)) / 2)) /
          (((e.symm m).1 j : ZMod p) ^ (s.reverse[j].abs : ℕ)) =
        ((signedIndexRingSign (ZMod p) s[ep j]) ^ ((p - 1) / 2 - k) *
          (-1 : ZMod p) ^ (s[ep j].abs : ℕ)) *
        (((signedIndexRingSign (ZMod p) s[ep j]) ^ ((m.1 (ep j) - (s.length - (ep j).1)) / 2)) /
          ((m.1 (ep j) : ZMod p) ^ (s[ep j].abs : ℕ))) := by
      intro j
      have hidx_rev : s.reverse[j] = s[ep j] := by
        simp [ep, revFinEquiv_apply, List.getElem_reverse]
      have hm_lt : m.1 (ep j) < p := (m.2.2 (ep j)).2
      have he_val : (e.symm m).1 j = p - m.1 (ep j) := rfl
      rw [hidx_rev, he_val]
      have hlow_m : s.length - (ep j).1 ≤ m.1 (ep j) :=
        le_descBoundedTuple_apply m (s.length - 1 - (ep j).1) (ep j) rfl
      have hlow_n : s.reverse.length - j.1 ≤ (e.symm m).1 j :=
        le_descBoundedTuple_apply (e.symm m) (s.reverse.length - 1 - j.1) j rfl
      rw [he_val] at hlow_n
      have hpar_m : m.1 (ep j) % 2 = (s.length - (ep j).1) % 2 := hm_par (ep j)
      have hj_eq : s.reverse.length - j.1 = (ep j).1 + 1 := by
        dsimp [ep, revFinEquiv]; have := j.2; simp at this ⊢; omega
      have hadd_exp :
          ((p - m.1 (ep j) - (s.reverse.length - j.1)) / 2) +
            ((m.1 (ep j) - (s.length - (ep j).1)) / 2) =
          (p - 1) / 2 - k := by
        rw [hj_eq] at hlow_n ⊢; have hep_lt : (ep j).1 < k + k := by have := (ep j).2; omega
        omega
      have hsq : (signedIndexRingSign (ZMod p) s[ep j]) ^ 2 = 1 := by
        cases s[ep j] <;> simp [signedIndexRingSign_def]
      have hnum := sign_pow_of_add_eq (signedIndexRingSign (ZMod p) s[ep j]) hsq hadd_exp
      have hden : (((p - m.1 (ep j) : ℕ) : ZMod p) ^ (s[ep j].abs : ℕ))⁻¹ =
          (-1 : ZMod p) ^ (s[ep j].abs : ℕ) * (((m.1 (ep j) : ZMod p) ^ (s[ep j].abs : ℕ))⁻¹) := by
        have hden_pow : (((p - m.1 (ep j) : ℕ) : ZMod p) ^ (s[ep j].abs : ℕ)) =
            (-1 : ZMod p) ^ (s[ep j].abs : ℕ) * ((m.1 (ep j) : ZMod p) ^ (s[ep j].abs : ℕ)) := by
          rw [Nat.cast_sub hm_lt.le, ZMod.natCast_self, zero_sub, neg_eq_neg_one_mul, mul_pow]
        have hinv_neg : ((-1 : ZMod p) ^ (s[ep j].abs : ℕ))⁻¹ = (-1 : ZMod p) ^ (s[ep j].abs : ℕ) :=
          inv_eq_of_mul_eq_one_right (by rw [← pow_add, ← two_mul, even_two_mul _ |>.neg_one_pow])
        rw [hden_pow, mul_inv_rev, mul_comm, hinv_neg]
      rw [div_eq_mul_inv, div_eq_mul_inv, hnum, hden]; ring
    simp_rw [hterm]
    rw [Fintype.prod_equiv ep
      (fun j ↦ ((signedIndexRingSign (ZMod p) s[ep j]) ^ ((p - 1) / 2 - k) *
          (-1 : ZMod p) ^ (s[ep j].abs : ℕ)) *
        (((signedIndexRingSign (ZMod p) s[ep j]) ^ ((m.1 (ep j) - (s.length - (ep j).1)) / 2)) /
          ((m.1 (ep j) : ZMod p) ^ (s[ep j].abs : ℕ))))
      (fun i ↦ ((signedIndexRingSign (ZMod p) s[i]) ^ ((p - 1) / 2 - k) *
          (-1 : ZMod p) ^ (s[i].abs : ℕ)) *
        (((signedIndexRingSign (ZMod p) s[i]) ^ ((m.1 i - (s.length - i.1)) / 2)) /
          ((m.1 i : ZMod p) ^ (s[i].abs : ℕ))))
      (fun _ ↦ rfl),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow, Finset.prod_pow_eq_pow_sum,
      prod_signedIndexRingSign_eq, sum_fin_abs_eq_weight_alt]

end FAMTVReversal

/-! ### Section 4: Weight-1 Finite Alternating Multiple $S$- and $T$-Values (Proposition 4.2) -/

section FAMTVWeightOne

private lemma complex_I_pow_re_im (k : ℕ) :
    (Complex.I ^ k).re = (if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) else 0) ∧
    (Complex.I ^ k).im = (if k % 2 = 1 then (-1 : ℝ) ^ (k / 2) else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, ih.1, ih.2]
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp [show (r + r + 1) % 2 = 1 by omega, show (r + r) % 2 = 0 by omega,
        show (r + r + 1) / 2 = r by omega, show (r + r) / 2 = r by omega]
    · simp [show (2 * r + 1 + 1) % 2 = 0 by omega, show (2 * r + 1) % 2 = 1 by omega,
        show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega, pow_succ]

private lemma descTruncatedAltS_singleton_neg_one (p : ℕ) [hp_fact : Fact p.Prime] (hp3 : 3 < p) :
    descTruncatedAltS (ZMod p) p [.neg 1] =
      (2 : ZMod p)⁻¹ * ∑ r ∈ Finset.Icc 1 ((p - 1) / 2), (-1 : ZMod p) ^ r * ((r : ZMod p)⁻¹) := by
  have hp : p.Prime := hp_fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set N : ℕ := (p - 1) / 2 with hN_def
  rw [descTruncatedAltS_def, Finset.mul_sum]; simp only [List.length_singleton]
  let e : {n : DescBoundedTuple p 1 // IsMultipleSParity n.1} ≃ Finset.Icc 1 N :=
    { toFun := fun n ↦ ⟨n.1.1 0 / 2, Finset.mem_Icc.mpr ⟨by
        have hpar : n.1.1 0 % 2 = 0 := by simpa [IsMultipleSParity_def] using n.2 0
        have hpos := (n.1.2.2 0).1; omega, by
        have hlt := (n.1.2.2 0).2; omega⟩⟩
      invFun := fun r ↦
        ⟨⟨fun _ ↦ 2 * r.1,
          fun _ _ hij ↦ absurd (Subsingleton.elim _ _) hij.ne,
          fun _ ↦ by dsimp only; have h1 := (Finset.mem_Icc.mp r.2).1
                     have h2 := (Finset.mem_Icc.mp r.2).2; omega⟩,
         by rw [IsMultipleSParity_def]; intro j
            have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0; simp⟩
      left_inv := fun n ↦ by
        have hpar : n.1.1 0 % 2 = 0 := by simpa [IsMultipleSParity_def] using n.2 0
        ext j; have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0; dsimp only; omega
      right_inv := fun r ↦ by ext; dsimp only; omega }
  rw [Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _) _,
    ← Finset.sum_coe_sort (Finset.Icc 1 N)]
  refine Fintype.sum_equiv e _ _ fun n ↦ ?_
  have hpar : n.1.1 0 % 2 = 0 := by simpa [IsMultipleSParity_def] using n.2 0
  have hn0 : n.1.1 0 = 2 * (n.1.1 0 / 2) := by omega
  simp only [Fin.prod_univ_one, Fin.getElem_fin, List.getElem_singleton,
    signedIndexRingSign_def, SignedIndex.neg_abs, PNat.val_ofNat, pow_one,
    Fin.val_zero, Nat.sub_zero, Nat.sub_self, e, Equiv.coe_fn_mk]
  rw [hn0, Nat.mul_div_cancel_left _ two_pos]; push_cast; rw [div_eq_mul_inv, mul_inv]; ring

private lemma descTruncatedAltS_singleton_neg_one_eq_q2 (p : ℕ) [hp_fact : Fact p.Prime]
    (hp3 : 3 < p) :
    descTruncatedAltS (ZMod p) p [.neg 1] =
      -(2 : ZMod p)⁻¹ * (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod p) := by
  have hp : p.Prime := hp_fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set N : ℕ := (p - 1) / 2 with hN_def
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  have hre_bin : ((1 + Complex.I : ℂ) ^ p).re =
      1 + ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (p.choose (2 * r) : ℝ) := by
    rw [add_comm 1 Complex.I, add_pow, Complex.re_sum, Finset.sum_range_succ',
      Nat.choose_zero_right, Nat.cast_one]
    simp only [one_pow, mul_one, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      (complex_I_pow_re_im _).1, pow_zero]
    rw [add_comm]; congr 1
    have hp_eq : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp_eq, Finset.sum_range_succ]
    simp only [← hp_eq, hodd, one_ne_zero, ↓reduceIte, mul_zero, zero_mul, sub_zero, add_zero]
    have hshift : (∑ x ∈ Finset.range (p - 1),
        (if (x + 1) % 2 = 0 then (-1 : ℝ) ^ ((x + 1) / 2) else 0) *
          (p.choose (x + 1) : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (2 * N),
          (if k % 2 = 0 then (-1 : ℝ) ^ (k / 2) else 0) * (p.choose k : ℝ) :=
      Finset.sum_bij (fun x _ ↦ x + 1)
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := (Finset.mem_Icc.mp hk).1; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hshift, sum_Icc_two_mul_even_odd N]
    have hodd_zero : (∑ j ∈ Finset.Icc 1 N,
        (if (2 * j - 1) % 2 = 0 then (-1 : ℝ) ^ ((2 * j - 1) / 2) else 0) *
          (p.choose (2 * j - 1) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have := (Finset.mem_Icc.mp hj).1; rw [ite_eq_right (by omega), zero_mul]
    rw [hodd_zero, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Nat.mul_div_cancel_left r two_pos]
  have h1i4 : (1 + Complex.I : ℂ) ^ 4 = ((-4 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im]; norm_num
  have hre_rep : ∃ e : ℤ, e ^ 2 = 1 ∧
      e * (2 ^ N : ℤ) = 1 + ∑ r ∈ Finset.Icc 1 N, (-1 : ℤ) ^ r * (p.choose (2 * r) : ℤ) := by
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4
    · refine ⟨(-1 : ℤ) ^ (p / 4), by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow], ?_⟩
      apply Int.cast_injective (α := ℝ); push_cast
      rw [← hre_bin]; conv_rhs => rw [show p = 4 * (p / 4) + 1 by omega]
      rw [pow_add, pow_mul, h1i4, pow_one, ← Complex.ofReal_pow, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.one_re, Complex.I_re,
        show N = 2 * (p / 4) by omega, pow_mul,
        show (-4 : ℝ) = (-1 : ℝ) * (2 ^ 2 : ℝ) by norm_num, mul_pow]
      ring
    · refine ⟨-((-1 : ℤ) ^ (p / 4)),
        by rw [neg_sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow], ?_⟩
      apply Int.cast_injective (α := ℝ); push_cast
      have h1i3 : (1 + Complex.I : ℂ) ^ 3 = -2 + 2 * Complex.I := by
        apply Complex.ext <;> simp [pow_succ, Complex.mul_re, Complex.mul_im] <;> norm_num
      rw [← hre_bin]; conv_rhs => rw [show p = 4 * (p / 4) + 3 by omega]
      rw [pow_add, pow_mul, h1i4, h1i3, ← Complex.ofReal_pow, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, show N = 2 * (p / 4) + 1 by omega, pow_succ,
        pow_mul, show (-4 : ℝ) = (-1 : ℝ) * (2 ^ 2 : ℝ) by norm_num, mul_pow]
      simp; ring
  obtain ⟨e, he_sq, he_sum⟩ := hre_rep
  have hrel : ∀ r ∈ Finset.Icc 1 N,
      p * (p - 1).choose (2 * r - 1) = p.choose (2 * r) * (2 * r) := by
    intro r hr
    have hr1 := (Finset.mem_Icc.mp hr).1; have hrN := (Finset.mem_Icc.mp hr).2
    have h := Nat.add_one_mul_choose_eq (p - 1) (2 * r - 1)
    rwa [show p - 1 + 1 = p by omega, show 2 * r - 1 + 1 = 2 * r by omega] at h
  have hdvd_choose : ∀ r ∈ Finset.Icc 1 N, p ∣ p.choose (2 * r) := by
    intro r hr
    have hr1 := (Finset.mem_Icc.mp hr).1; have hrN := (Finset.mem_Icc.mp hr).2
    have hcop : Nat.Coprime p (2 * r) :=
      hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega
    exact hcop.dvd_of_dvd_mul_right ⟨(p - 1).choose (2 * r - 1), (hrel r hr).symm⟩
  have hchoose_zmod : ∀ r ∈ Finset.Icc 1 N,
      ((p.choose (2 * r) / p : ℕ) : ZMod p) = -(((2 * r : ℕ) : ZMod p)⁻¹) := by
    intro r hr
    have hr1 := (Finset.mem_Icc.mp hr).1; have hrN := (Finset.mem_Icc.mp hr).2
    have h2r_ne : ((2 * r : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ 2 * r := (ZMod.natCast_eq_zero_iff (2 * r) p).mp h0
      have := Nat.le_of_dvd (by omega) hd; omega
    have hdiv_rel : (p - 1).choose (2 * r - 1) = (p.choose (2 * r) / p) * (2 * r) := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * (p - 1).choose (2 * r - 1) = (p * (p.choose (2 * r) / p)) * (2 * r) := by
          rw [Nat.mul_div_cancel' (hdvd_choose r hr)]; exact hrel r hr
        _ = p * ((p.choose (2 * r) / p) * (2 * r)) := by ring
    have hcast := congr_arg (Nat.cast : ℕ → ZMod p) hdiv_rel
    rw [Nat.cast_mul, choose_sub_prime_zmod (p := p) (a := 2 * r - 1) (b := 1) le_rfl
      (by omega), show 1 + (2 * r - 1) - 1 = 2 * r - 1 by omega, Nat.choose_self,
      Nat.cast_one, mul_one, (Nat.odd_iff.mpr (by omega : (2 * r - 1) % 2 = 1)).neg_one_pow]
      at hcast
    apply mul_right_cancel₀ h2r_ne
    rw [← hcast, neg_mul, inv_mul_cancel₀ h2r_ne]
  let S : ℤ := ∑ r ∈ Finset.Icc 1 N, (-1 : ℤ) ^ r * ((p.choose (2 * r) / p : ℕ) : ℤ)
  have hfst_pS : e * (2 ^ N : ℤ) - 1 = (p : ℤ) * S := by
    rw [he_sum, add_sub_cancel_left]; dsimp [S]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    calc
      (-1 : ℤ) ^ r * (p.choose (2 * r) : ℤ)
          = (-1 : ℤ) ^ r * (((p.choose (2 * r) / p : ℕ) * p : ℕ) : ℤ) := by
              rw [Nat.div_mul_cancel (hdvd_choose r hr)]
      _ = (p : ℤ) * ((-1 : ℤ) ^ r * ((p.choose (2 * r) / p : ℕ) : ℤ)) := by push_cast; ring
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ (2 ^ N : ℤ) - e := by
    refine ⟨e * S, ?_⟩
    have he2 : e * e = 1 := by linear_combination he_sq
    have hmul : e * (e * (2 ^ N : ℤ) - 1) = e * ((p : ℤ) * S) := congrArg (e * ·) hfst_pS
    calc
      (2 ^ N : ℤ) - e = (e * e) * (2 ^ N : ℤ) - e := by rw [he2, one_mul]
      _ = e * (e * (2 ^ N : ℤ) - 1) := by ring
      _ = (p : ℤ) * (e * S) := by rw [hmul]; ring
  have h1_pow : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
  have hdvd_fermat : p ∣ 2 ^ (p - 1) - 1 := by
    have hflt := ZMod.pow_card_sub_one_eq_one (p := p) (a := (2 : ZMod p)) h2ne
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, hflt, sub_self]
  let q : ℕ := (2 ^ (p - 1) - 1) / p
  have hq_int : (p : ℤ) * (q : ℤ) = (2 ^ (p - 1) : ℤ) - 1 := by
    have := congr_arg (Nat.cast : ℕ → ℤ) (Nat.mul_div_cancel' hdvd_fermat)
    rwa [Nat.cast_mul, Nat.cast_sub h1_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
  have hsq_id : (p : ℤ) * ((q : ℤ) - 2 * S) = (p : ℤ) ^ 2 * t ^ 2 := by
    have h1 : (2 ^ N : ℤ) = e + (p : ℤ) * t := by linarith
    have h2N : (2 ^ (p - 1) : ℤ) = (2 ^ N : ℤ) ^ 2 := by
      rw [← pow_mul, show N * 2 = p - 1 by omega]
    calc
      (p : ℤ) * ((q : ℤ) - 2 * S) = ((p : ℤ) * (q : ℤ)) - 2 * ((p : ℤ) * S) := by ring
      _ = ((2 ^ N : ℤ) ^ 2 - 1) - 2 * (e * (2 ^ N : ℤ) - 1) := by rw [hq_int, h2N, hfst_pS]
      _ = ((e + (p : ℤ) * t) ^ 2 - 1) - 2 * (e * (e + (p : ℤ) * t) - 1) := by rw [h1]
      _ = (p : ℤ) ^ 2 * t ^ 2 - (e ^ 2 - 1) := by ring
      _ = (p : ℤ) ^ 2 * t ^ 2 := by rw [he_sq]; ring
  have hcancel : (q : ℤ) - 2 * S = (p : ℤ) * t ^ 2 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (by linarith)
  have hmodp := congr_arg (Int.cast : ℤ → ZMod p) hcancel
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
    ZMod.natCast_self, zero_mul] at hmodp
  have hS_zmod : (S : ZMod p) = -(2 : ZMod p)⁻¹ *
      ∑ r ∈ Finset.Icc 1 N, (-1 : ZMod p) ^ r * ((r : ZMod p)⁻¹) := by
    dsimp [S]; rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hdiv_eq : ((p.choose (2 * r) : ℤ) / (p : ℤ)) = ((p.choose (2 * r) / p : ℕ) : ℤ) :=
      (Int.natCast_ediv _ _).symm
    rw [hdiv_eq, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
      hchoose_zmod r hr, Nat.cast_mul, Nat.cast_ofNat, mul_inv]; ring
  rw [descTruncatedAltS_singleton_neg_one p hp3]
  have hsum_rel : (q : ZMod p) + 2 * ((2 : ZMod p)⁻¹ *
      ∑ r ∈ Finset.Icc 1 N, (-1 : ZMod p) ^ r * ((r : ZMod p)⁻¹)) = 0 := by
    calc
      (q : ZMod p) + 2 * ((2 : ZMod p)⁻¹ *
          ∑ r ∈ Finset.Icc 1 N, (-1 : ZMod p) ^ r * ((r : ZMod p)⁻¹))
          = (q : ZMod p) - 2 * (S : ZMod p) := by rw [hS_zmod]; ring
      _ = 0 := hmodp
  apply mul_left_cancel₀ h2ne
  calc
    (2 : ZMod p) * ((2 : ZMod p)⁻¹ *
        ∑ r ∈ Finset.Icc 1 N, (-1 : ZMod p) ^ r * ((r : ZMod p)⁻¹))
        = (q : ZMod p) + 2 * ((2 : ZMod p)⁻¹ *
            ∑ r ∈ Finset.Icc 1 N, (-1 : ZMod p) ^ r * ((r : ZMod p)⁻¹)) - (q : ZMod p) := by ring
    _ = -(q : ZMod p) := by rw [hsum_rel, zero_sub]
    _ = (2 : ZMod p) * (-(2 : ZMod p)⁻¹ * (q : ZMod p)) := by
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ h2ne, neg_one_mul]

private lemma descTruncatedAltT_singleton_neg_one_eq_neg_altS (p : ℕ) [hp_fact : Fact p.Prime]
    (hp3 : 3 < p) :
    descTruncatedAltT (ZMod p) p [.neg 1] =
      -((-1 : ZMod p) ^ ((p - 1) / 2)) * descTruncatedAltS (ZMod p) p [.neg 1] := by
  have hp : p.Prime := hp_fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set N : ℕ := (p - 1) / 2 with hN_def
  rw [descTruncatedAltT_def, descTruncatedAltS_def]; simp only [List.length_singleton]
  let e : {n : DescBoundedTuple p 1 // IsMultipleTParity n.1} ≃
      {n : DescBoundedTuple p 1 // IsMultipleSParity n.1} :=
    { toFun := fun n ↦
        ⟨⟨fun _ ↦ p - n.1.1 0,
          fun _ _ hij ↦ absurd (Subsingleton.elim _ _) hij.ne,
          fun _ ↦ by dsimp only; have h1 := (n.1.2.2 0).1; have h2 := (n.1.2.2 0).2; omega⟩,
         by rw [IsMultipleSParity_def]; intro j
            have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
            have hpar : n.1.1 0 % 2 = 1 := by simpa [IsMultipleTParity_def] using n.2 0
            dsimp only; omega⟩
      invFun := fun n ↦
        ⟨⟨fun _ ↦ p - n.1.1 0,
          fun _ _ hij ↦ absurd (Subsingleton.elim _ _) hij.ne,
          fun _ ↦ by dsimp only; have h1 := (n.1.2.2 0).1; have h2 := (n.1.2.2 0).2; omega⟩,
         by rw [IsMultipleTParity_def]; intro j
            have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
            have h1 := (n.1.2.2 0).1; have h2 := (n.1.2.2 0).2
            have hpar : n.1.1 0 % 2 = 0 := by simpa [IsMultipleSParity_def] using n.2 0
            dsimp only; omega⟩
      left_inv := fun n ↦ by
        ext j; have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
        have hlt := (n.1.2.2 0).2; dsimp only; omega
      right_inv := fun n ↦ by
        ext j; have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
        have hlt := (n.1.2.2 0).2; dsimp only; omega }
  rw [Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _) _,
    Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _) _, Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ fun n ↦ ?_
  have hpar : n.1.1 0 % 2 = 1 := by simpa [IsMultipleTParity_def] using n.2 0
  have hpos := (n.1.2.2 0).1; have hlt := (n.1.2.2 0).2
  simp only [Fin.prod_univ_one, Fin.getElem_fin, List.getElem_singleton,
    signedIndexRingSign_def, SignedIndex.neg_abs, PNat.val_ofNat, pow_one,
    Fin.val_zero, Nat.sub_zero, Nat.sub_self, e, Equiv.coe_fn_mk]
  have hnum := sign_pow_of_add_eq (-1 : ZMod p) neg_one_sq
    (by omega : (n.1.1 0 - 1) / 2 + (p - n.1.1 0) / 2 = N)
  have hden : ((n.1.1 0 : ZMod p)⁻¹) = -(((p - n.1.1 0 : ℕ) : ZMod p)⁻¹) := by
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, inv_neg, neg_neg]
  rw [div_eq_mul_inv, div_eq_mul_inv, hnum, hden]; ring

/-- Evaluation of $S_{\mathcal{A}}(\overline{1})$ (Proposition 4.2, `prop:FAMTVwt1`,
`main.tex` line 982): $S_{\mathcal{A}}(\overline{1}) = -\frac{1}{2}\mathtt{q}_2$. -/
theorem finiteAltMultipleS_singleton_neg_one :
    finiteAltMultipleS [.neg 1] = -(1 / 2 : ℚ) • fermatQuotientTwo := by
  rw [finiteAltMultipleS_def, fermatQuotientTwo_def, rat_smul_mkKanekoZagier]
  refine mkKanekoZagier_eq_of_forall_gt 3 fun p hp3 ↦ ?_
  rcases p with ⟨p, hp⟩; have : Fact p.Prime := ⟨hp⟩; dsimp only at hp3 ⊢
  simp only [show 3 ≤ p by omega, ↓reduceIte]
  rw [descTruncatedAltS_singleton_neg_one_eq_q2 p hp3]
  have hcast : ((-(1 / 2 : ℚ) : ℚ) : ZMod p) = -(2 : ZMod p)⁻¹ := by
    rw [Rat.cast_def]; norm_num; ring
  rw [hcast]

/-- Evaluation of $T_{\mathcal{A}}(\overline{1})$ (Proposition 4.2, `prop:FAMTVwt1`,
`main.tex` line 982): $T_{\mathcal{A}}(\overline{1}) = \frac{1}{2}(-1)^{p'}\mathtt{q}_2$. -/
theorem finiteAltMultipleT_singleton_neg_one :
    finiteAltMultipleT [.neg 1] = (1 / 2 : ℚ) • (negOneHalfPrime * fermatQuotientTwo) := by
  rw [finiteAltMultipleT_def, negOneHalfPrime_def, fermatQuotientTwo_def, ← map_mul,
    rat_smul_mkKanekoZagier]
  refine mkKanekoZagier_eq_of_forall_gt 3 fun p hp3 ↦ ?_
  simp only [Pi.mul_apply]
  rcases p with ⟨p, hp⟩; have : Fact p.Prime := ⟨hp⟩; dsimp only at hp3 ⊢
  simp only [show 3 ≤ p by omega, ↓reduceIte]
  rw [descTruncatedAltT_singleton_neg_one_eq_neg_altS p hp3,
    descTruncatedAltS_singleton_neg_one_eq_q2 p hp3]
  have hcast : (((1 / 2 : ℚ) : ℚ) : ZMod p) = (2 : ZMod p)⁻¹ := by
    rw [Rat.cast_def]; norm_num
  rw [hcast]; ring

/-- Disproof of the literal definition $q_2^{\mathrm{lit}}(p) = (2^{p-1} - 1)/2$ in
Proposition 4.2 (`prop:FAMTVwt1`, `main.tex` line 980): for every prime $p > 2$, Fermat's little
theorem gives $q_2^{\mathrm{lit}}(p) \equiv 0 \pmod p$ (refuting literal Conjecture 4.3 at
`main.tex` line 1014 for all odd primes), and at $p = 3$, $T_3(\overline{1}) = 1 \ne 0$. -/
theorem prop_FAMTVwt1_literal_q2_false :
    (∀ (p : ℕ) [Fact p.Prime], 2 < p → (((2 ^ (p - 1) - 1 : ℚ) / 2 : ℚ) : ZMod p) = 0) ∧
    descTruncatedAltT (ZMod 3) 3 [.neg 1] ≠
      (-1 : ZMod 3) ^ ((3 - 1) / 2) * (((2 ^ (3 - 1) - 1 : ℚ) / 2 : ℚ) : ZMod 3) / 2 := by
  have hzero : ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      (((2 ^ (p - 1) - 1 : ℚ) / 2 : ℚ) : ZMod p) = 0 := fun p _ hp2 ↦ by
    have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ by
      have := Nat.le_of_dvd (by decide)
        ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); omega
    have hflt := ZMod.pow_card_sub_one_eq_one (p := p) h2
    have hq : ((2 ^ (p - 1) - 1 : ℚ) / 2 : ℚ) = ((2 ^ (p - 1) - 1 : ℤ) : ℚ) / 2 := by push_cast; rfl
    rw [hq, Rat.cast_div_of_ne_zero (by simp) (by simpa using h2), Rat.cast_intCast]
    push_cast; simp [hflt]
  refine ⟨hzero, ?_⟩
  rw [hzero 3 (by decide), mul_zero, zero_div]
  have h1 : descTruncatedAltT (ZMod 3) 3 [.neg 1] = 1 := by
    rw [descTruncatedAltT_def]; simp only [List.length_singleton]
    let x0 : DescBoundedTuple 3 1 :=
      ⟨fun _ ↦ 1, fun _ _ h ↦ absurd (Subsingleton.elim _ _) h.ne, fun _ ↦ by norm_num⟩
    have huniq : Finset.univ.filter (fun n : DescBoundedTuple 3 1 ↦ IsMultipleTParity n.1) =
        {x0} := by
      ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        IsMultipleTParity_def]
      refine ⟨fun h ↦ Subtype.ext (funext fun i ↦ ?_), fun h ↦ h ▸ fun j ↦ by fin_cases j; decide⟩
      fin_cases i; change n.1 0 = 1
      have h1 := (n.2.2 0).1; have h2 := (n.2.2 0).2; have h3 := h 0; dsimp at h3; omega
    rw [huniq, Finset.sum_singleton]; simp [x0, signedIndexRingSign_def]
  rw [h1]; decide

end FAMTVWeightOne

/-! ### Section 5: Conjecture 4.3 & Linear Independence at Weight 1 (Theorem 4.4) -/

section WeightOneLinearIndependence

/-- Conjecture 4.3 (`conj:q2Conj`, `main.tex` lines 1011--1015): for every pair of positive
integers $m > a > 0$ with $\gcd(m, a) = 1$, there are infinitely many primes $p \equiv a \pmod m$
whose Fermat quotient $q_2(p) = (2^{p-1} - 1)/p$ is not divisible by $p$ (equivalently
$p^2 \nmid 2^{p-1} - 1$). -/
def FermatQuotientArithProgConjecture : Prop :=
  ∀ (m a : ℕ), 0 < a → a < m → Nat.Coprime m a →
    Set.Infinite {p : ℕ | p.Prime ∧ p ≡ a [MOD m] ∧ ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)}

lemma FermatQuotientArithProgConjecture_def : FermatQuotientArithProgConjecture ↔
    ∀ (m a : ℕ), 0 < a → a < m → Nat.Coprime m a →
      Set.Infinite {p : ℕ | p.Prime ∧ p ≡ a [MOD m] ∧ ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)} := Iff.rfl

@[simp] lemma FermatQuotientArithProgConjecture_iff : FermatQuotientArithProgConjecture ↔
    ∀ (m a : ℕ), 0 < a → a < m → Nat.Coprime m a →
      Set.Infinite {p : ℕ | p.Prime ∧ p ≡ a [MOD m] ∧ ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)} := Iff.rfl

/-- Modulus-$4$ specialization of Conjecture 4.3 (`thm:abcConj`, `main.tex` line 1018): for
$a \in \{1, 3\}$, there are infinitely many primes $p \equiv a \pmod 4$ with
$p^2 \nmid 2^{p-1} - 1$. -/
def FermatQuotientModFourConjecture : Prop :=
  ∀ a ∈ ({1, 3} : Set ℕ),
    Set.Infinite {p : ℕ | p.Prime ∧ p ≡ a [MOD 4] ∧ ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)}

lemma FermatQuotientModFourConjecture_def : FermatQuotientModFourConjecture ↔
    ∀ a ∈ ({1, 3} : Set ℕ),
      Set.Infinite {p : ℕ | p.Prime ∧ p ≡ a [MOD 4] ∧ ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)} := Iff.rfl

@[simp] lemma FermatQuotientModFourConjecture_iff : FermatQuotientModFourConjecture ↔
    ∀ a ∈ ({1, 3} : Set ℕ),
      Set.Infinite {p : ℕ | p.Prime ∧ p ≡ a [MOD 4] ∧ ¬ (p ^ 2 ∣ 2 ^ (p - 1) - 1)} := Iff.rfl

/-- Conjecture 4.3 implies its modulus-$4$ specialization `FermatQuotientModFourConjecture`. -/
theorem FermatQuotientArithProgConjecture.toModFour (h : FermatQuotientArithProgConjecture) :
    FermatQuotientModFourConjecture := fun _ ha ↦ by
  rcases ha with rfl | rfl
  · exact h 4 1 (by decide) (by decide) (by decide)
  · exact h 4 3 (by decide) (by decide) (by decide)

private lemma finiteAltMultipleT_singleton_pos_one :
    finiteAltMultipleT [.pos 1] = fermatQuotientTwo := by
  have h : finiteAltMultipleT [.pos 1] = finiteAltMultipleT ([1].map SignedIndex.pos) := rfl
  rw [h, finiteAltMultipleT_map_pos, List.map_singleton, PNat.val_ofNat,
    finiteMultipleT_singleton_one]

/-- Conditional $\mathbb{Q}$-linear independence of $T_{\mathcal{A}}(1)$ and
$T_{\mathcal{A}}(\overline{1})$ in $\mathcal{A}$ (Theorem 4.4, `thm:abcConj`,
`main.tex` lines 1017--1029). -/
theorem linearIndependent_finiteAltMultipleT_wt1 (hconj : FermatQuotientModFourConjecture) :
    LinearIndependent ℚ ![finiteAltMultipleT [SignedIndex.pos 1],
      finiteAltMultipleT [SignedIndex.neg 1]] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    finiteAltMultipleT_singleton_pos_one, finiteAltMultipleT_singleton_neg_one, smul_smul] at hg
  let D : ℕ := 2 * (g 0).den * (g 1).den
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let c₀ : ℤ := (g 0).num * ((2 * (g 1).den : ℕ) : ℤ)
  let c₁ : ℤ := (g 1).num * ((g 0).den : ℤ)
  have hc₀ : (c₀ : ℚ) = (D : ℚ) * g 0 := by
    dsimp [c₀, D]; push_cast
    calc
      ((g 0).num : ℚ) * (2 * ((g 1).den : ℚ))
          = (g 0 * ((g 0).den : ℚ)) * (2 * ((g 1).den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = 2 * ((g 0).den : ℚ) * ((g 1).den : ℚ) * g 0 := by ring
  have hc₁ : (c₁ : ℚ) = (D : ℚ) * (g 1 * (1 / 2 : ℚ)) := by
    dsimp [c₁, D]; push_cast
    calc
      ((g 1).num : ℚ) * ((g 0).den : ℚ)
          = (g 1 * ((g 1).den : ℚ)) * ((g 0).den : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = 2 * ((g 0).den : ℚ) * ((g 1).den : ℚ) * (g 1 * (1 / 2 : ℚ)) := by ring
  have hgZ : c₀ • fermatQuotientTwo + c₁ • (negOneHalfPrime * fermatQuotientTwo) = 0 := by
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, hc₀, hc₁,
      mul_smul, mul_smul, ← smul_add, hg, smul_zero]
  let f : ∀ p : Nat.Primes, ZMod p.1 := fun p ↦
    if 3 ≤ p.1 then
      ((c₀ : ZMod p.1) + (c₁ : ZMod p.1) * (-1 : ZMod p.1) ^ ((p.1 - 1) / 2)) *
        (((2 ^ (p.1 - 1) - 1) / p.1 : ℕ) : ZMod p.1)
    else 0
  have hmk : mkKanekoZagier f = 0 := by
    have hsum_eq :
        c₀ • fermatQuotientTwo + c₁ • (negOneHalfPrime * fermatQuotientTwo) =
          mkKanekoZagier f := by
      rw [fermatQuotientTwo_def, negOneHalfPrime_def, ← map_mul, ← map_zsmul, ← map_zsmul,
        ← map_add]
      refine mkKanekoZagier_eq_of_forall_gt 3 fun p hp3 ↦ ?_
      simp only [f, Pi.add_apply, Pi.smul_apply, Pi.mul_apply]
      rcases p with ⟨p, hp⟩; dsimp only at hp3 ⊢
      simp only [show 3 ≤ p by omega, ↓reduceIte, zsmul_eq_mul]; ring
    rwa [hsum_eq] at hgZ
  have hfin_bad : {p : Nat.Primes | f p ≠ 0}.Finite :=
    MultipleZeta.mkKanekoZagier_eq_zero_iff.mp hmk
  have extract_int_zero : ∀ (a : ℕ) (ha : a ∈ ({1, 3} : Set ℕ)) (z : ℤ),
      (∀ (p : ℕ) (hp : p.Prime), p ≡ a [MOD 4] →
        ((c₀ : ZMod p) + (c₁ : ZMod p) * (-1 : ZMod p) ^ ((p - 1) / 2)) = (z : ZMod p)) →
      z = 0 := by
    intro a ha z hz
    let B : ℕ := max 3 z.natAbs
    have hbad_nat : ((Subtype.val '' {p : Nat.Primes | f p ≠ 0}) ∪ Set.Iic B).Finite :=
      (hfin_bad.image Subtype.val).union (Set.finite_Iic B)
    obtain ⟨p, hp_mem, hp_good⟩ := ((hconj a ha).sdiff hbad_nat).nonempty
    rcases hp_mem with ⟨hp, hpa, hndvd2⟩
    have : Fact p.Prime := ⟨hp⟩
    simp only [Set.mem_union, Set.mem_image, Set.mem_Iic, not_or] at hp_good
    have hpB : B < p := not_le.mp hp_good.2
    have hfp0 : f ⟨p, hp⟩ = 0 := by by_contra hne; exact hp_good.1 ⟨⟨p, hp⟩, hne, rfl⟩
    simp only [f, ite_eq_left (by omega : 3 ≤ p), mul_eq_zero] at hfp0
    have hq2_ne : (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd_q : p ∣ (2 ^ (p - 1) - 1) / p := (ZMod.natCast_eq_zero_iff _ p).mp h0
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h20
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        have := Nat.le_of_dvd (by decide) hd; omega
      have hdvd1 : p ∣ 2 ^ (p - 1) - 1 := by
        have h1_pow : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
        have hflt := ZMod.pow_card_sub_one_eq_one (p := p) (a := (2 : ZMod p)) h2ne
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1_pow, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one, hflt, sub_self]
      rcases hdvd_q with ⟨c, hc⟩
      refine hndvd2 ⟨c, ?_⟩
      calc
        2 ^ (p - 1) - 1 = p * ((2 ^ (p - 1) - 1) / p) := (Nat.mul_div_cancel' hdvd1).symm
        _ = p ^ 2 * c := by rw [hc]; ring
    have hz0 : (z : ZMod p) = 0 := by rw [← hz p hp hpa]; exact hfp0.resolve_right hq2_ne
    have hp_dvd_z : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz0
    have hp_dvd_abs : p ∣ z.natAbs := Int.natCast_dvd.mp (by simpa using hp_dvd_z)
    have habs0 : z.natAbs = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hp_dvd_abs
      dsimp [B] at hpB; omega
    exact Int.natAbs_eq_zero.mp habs0
  have hsum_zero : c₀ + c₁ = 0 := by
    refine extract_int_zero 1 (by simp) (c₀ + c₁) fun p hp hpa ↦ ?_
    have hev : Even ((p - 1) / 2) := by rw [Nat.ModEq] at hpa; refine ⟨(p - 1) / 4, by omega⟩
    rw [hev.neg_one_pow, mul_one, Int.cast_add]
  have hdiff_zero : c₀ - c₁ = 0 := by
    refine extract_int_zero 3 (by simp) (c₀ - c₁) fun p hp hpa ↦ ?_
    have hodd : Odd ((p - 1) / 2) := by rw [Nat.ModEq] at hpa; refine ⟨(p - 3) / 4, by omega⟩
    rw [hodd.neg_one_pow, mul_neg_one, ← sub_eq_add_neg, Int.cast_sub]
  have hDQ : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hg0 : g 0 = 0 := by
    have h0 : (D : ℚ) * g 0 = 0 := by rw [← hc₀, show c₀ = 0 by omega, Int.cast_zero]
    exact (mul_eq_zero.mp h0).resolve_left hDQ
  have hg1 : g 1 = 0 := by
    have h1 : (D : ℚ) * (g 1 * (1 / 2 : ℚ)) = 0 := by
      rw [← hc₁, show c₁ = 0 by omega, Int.cast_zero]
    have h1' := (mul_eq_zero.mp h1).resolve_left hDQ
    linarith
  intro i; fin_cases i <;> assumption

end WeightOneLinearIndependence

/-! ### Section 6: Generating Set of $\mathsf{FAMTV}_1$ (Proposition 4.5) -/

section FAMTVSpaceWeightOne

/-- Generating set of $\mathsf{FAMTV}_1$ (Proposition 4.5, `main.tex` line 1041):
$$\mathsf{FAMTV}_1 = \langle \mathtt{q}_2, (-1)^{p'}\mathtt{q}_2 \rangle.$$ -/
theorem famtvSubspace_one_eq_span : famtvSubspace 1 =
    Submodule.span ℚ ({fermatQuotientTwo, negOneHalfPrime * fermatQuotientTwo} : Set _) := by
  rw [famtvSubspace_def]; apply le_antisymm
  · refine Submodule.span_le.mpr fun x hx ↦ ?_
    rcases hx with ⟨_ | ⟨a, _ | ⟨b, _⟩⟩, hw, rfl⟩
    · simp at hw
    · rw [SignedIndex.weight_cons, SignedIndex.weight_nil, add_zero] at hw
      cases a with
      | pos n =>
        rw [SignedIndex.pos_abs] at hw; obtain rfl : n = 1 := Subtype.ext hw
        rw [finiteAltMultipleT_singleton_pos_one]; exact Submodule.subset_span (by simp)
      | neg n =>
        rw [SignedIndex.neg_abs] at hw; obtain rfl : n = 1 := Subtype.ext hw
        rw [finiteAltMultipleT_singleton_neg_one]
        exact Submodule.smul_mem _ (1 / 2 : ℚ) (Submodule.subset_span (by simp))
    · simp only [SignedIndex.weight_cons] at hw
      have := SignedIndex.one_le_abs a; have := SignedIndex.one_le_abs b; omega
  · refine Submodule.span_le.mpr fun x hx ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Submodule.subset_span ⟨[.pos 1], by rfl, finiteAltMultipleT_singleton_pos_one⟩
    · have hsmul := Submodule.smul_mem _ (2 : ℚ) (Submodule.subset_span (s := {x |
        ∃ s : List SignedIndex, SignedIndex.weight s = 1 ∧ finiteAltMultipleT s = x})
        ⟨[.neg 1], by rfl, rfl⟩)
      rw [finiteAltMultipleT_singleton_neg_one, smul_smul] at hsmul
      norm_num at hsmul; exact hsmul

end FAMTVSpaceWeightOne

end Papers.arxiv_2403_18075
