module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Renard, Michel Rigo, Markus A.
   Whiteland, "q-Parikh matrices and q-deformed binomial coefficients of words",
   arXiv:2402.05657, https://arxiv.org/abs/2402.05657, DOI:
   https://doi.org/10.1016/j.disc.2024.114381. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05657.MatrixInverse
public import Papers.arxiv_2402_05657.Morphism

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Position-Encoding Morphisms and Eğecioğlu Expressions (`arXiv:2402.05657`)

This module formalizes under standard Lean axioms the position-encoding morphism $\sigma_z$, the
monomial slice lemma, the $q$-binomial factorization identities under $r$-balanced words without
adjacent equal letters, and the Hadamard expression of $\mathcal{P}_z(u)(q^r)$ and its inverse via
Eğecioğlu's matrix $\mathcal{E}_{|z|}(\sigma_z(u))$, following Section 4.2 of Renard, Rigo, and
Whiteland (*$q$-Parikh matrices and $q$-deformed binomial coefficients of words*,
`arXiv:2402.05657`).

## Main declarations

- `Papers.arxiv_2402_05657.sigmaZ`, `Papers.arxiv_2402_05657.sigmaZWord`,
  `Papers.arxiv_2402_05657.mem_sigmaZ`, `Papers.arxiv_2402_05657.count_sigmaZ`,
  `Papers.arxiv_2402_05657.length_sigmaZ`, `Papers.arxiv_2402_05657.sigmaZ_example`,
  `Papers.arxiv_2402_05657.length_sigmaZWord_of_uniform`: position-encoding morphism $\sigma_z$.
- `Papers.arxiv_2402_05657.exists_pow_qBinomial_sigmaZWord_slice`,
  `Papers.arxiv_2402_05657.qBinomialEval_one_sigmaZWord_slice`,
  `Papers.arxiv_2402_05657.card_subwordEmbedding_sigmaZWord_slice`: monomial slice lemma.
- `Papers.arxiv_2402_05657.eq_extraProperty1`, `Papers.arxiv_2402_05657.eq_extraProperty2`,
  `Papers.arxiv_2402_05657.eq_extraProperty1_fintype`,
  `Papers.arxiv_2402_05657.eq_extraProperty2_fintype`: factorization identities for $\sigma_z(u)$.
- `Papers.arxiv_2402_05657.zSliceMonomialMatrix`,
  `Papers.arxiv_2402_05657.zSliceMonomialMatrixInt`,
  `Papers.arxiv_2402_05657.cor_new_expression_fst`,
  `Papers.arxiv_2402_05657.cor_new_expression_fst_fintype`,
  `Papers.arxiv_2402_05657.cor_new_expression_snd`,
  `Papers.arxiv_2402_05657.cor_new_expression_snd_fintype`: upper-triangular slice monomial
  matrix $Z$ and Hadamard identities via $\mathcal{E}_{|z|}(\sigma_z(u))$.
- `Papers.arxiv_2402_05657.sigmaZWord_example_z_u`,
  `Papers.arxiv_2402_05657.zSliceMonomialMatrix_example`,
  `Papers.arxiv_2402_05657.qWeightMatrix_example_six`,
  `Papers.arxiv_2402_05657.parikhMatrix_example_new_expression`,
  `Papers.arxiv_2402_05657.egeciogluMatrix_example_new_expression`,
  `Papers.arxiv_2402_05657.cor_new_expression_example`: worked $7 \times 7$ benchmark example.

## Source correspondence

- `parikh.tex`, Section 4.2:
  - Position-encoding morphism $\sigma_z$ and example $z = 121323$ (lines 1167–1172): `sigmaZ`,
    `sigmaZWord`, `mem_sigmaZ`, `count_sigmaZ`, `length_sigmaZ`, `self_mem_sigmaZ`,
    `existsUnique_mem_sigmaZ`, `length_sigmaZWord_of_uniform`, `sigmaZ_example`.
  - Monomial lemma for $\sigma_z(z_i \cdots z_j)$ (lines 1175–1187):
    `exists_pow_qBinomial_sigmaZWord_slice`, `qBinomialEval_one_sigmaZWord_slice`,
    `card_subwordEmbedding_sigmaZWord_slice`.
  - Proposition 4.8 (lines 1188–1261):
    `eq_extraProperty1`, `eq_extraProperty2`,
    `eq_extraProperty1_fintype`, `eq_extraProperty2_fintype`, `not_eq_extraProperty1_without_mem`.
  - Corollary 4.9 (lines 1263–1298): `zSliceMonomialMatrix`,
    `zSliceMonomialMatrixInt`, `zSliceMonomialMatrix_diag`, `zSliceMonomialMatrix_of_lt`,
    `zSliceMonomialMatrix_of_lt_idx`, `zSliceMonomialMatrixInt_diag`,
    `zSliceMonomialMatrixInt_of_lt`, `zSliceMonomialMatrixInt_of_lt_idx`,
    `cor_new_expression_fst`, `cor_new_expression_fst_fintype`, `cor_new_expression_snd`,
    `cor_new_expression_snd_fintype`.
  - Worked $7 \times 7$ benchmark example for $z = 121323$ and $u = 1121323$ (lines 1300–1349):
    `sigmaZWord_example_z_u`, `zSliceMonomialMatrix_example`, `qWeightMatrix_example_six`,
    `parikhMatrix_example_new_expression`, `egeciogluMatrix_example_new_expression`,
    `cor_new_expression_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05657

open scoped LaurentPolynomial Matrix Polynomial

section Helpers

private lemma coeff_toLaurent_natCast (p : Polynomial ℤ) (n : ℕ) :
    (Polynomial.toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _

private lemma toLaurent_inj {p q : Polynomial ℤ}
    (h : Polynomial.toLaurent p = Polynomial.toLaurent q) : p = q := by
  ext n; rw [← coeff_toLaurent_natCast p n, ← coeff_toLaurent_natCast q n, h]

private lemma map_natCast_inj {p q : Polynomial ℕ}
    (h : p.map (Nat.castRingHom ℤ) = q.map (Nat.castRingHom ℤ)) : p = q :=
  Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective h

private lemma eq_of_toLaurent_map_eq {p q : Polynomial ℕ}
    (h : Polynomial.toLaurent (p.map (Nat.castRingHom ℤ)) =
      Polynomial.toLaurent (q.map (Nat.castRingHom ℤ))) : p = q :=
  map_natCast_inj (toLaurent_inj h)

private lemma drop_take_eq_cons {α : Type*} {z : List α} {i r : ℕ}
    (hr : 1 ≤ r) (hir : i + r ≤ z.length) :
    (z.drop i).take r = z[i]'(by omega) :: (z.drop (i + 1)).take (r - 1) := by
  have hi : i < z.length := by omega
  conv_lhs => rw [← List.cons_getElem_drop_succ (h := hi)]
  cases r with | zero => omega | succ m => rw [List.take_succ_cons]; simp

end Helpers

/-! ### Position-encoding morphism `sigmaZ` and `sigmaZWord` -/

section SigmaZ

variable {α : Type*} [DecidableEq α]

/-- Position-encoding morphism $\sigma_z(a)$ mapping a letter $a$ to the increasing list of
positions `i : Fin z.length` where $z_i = a$. -/
def sigmaZ (z : List α) (a : α) : List (Fin z.length) :=
  (List.finRange z.length).filter fun i ↦ z[i] = a

/-- Definitional unfolding of `sigmaZ`. -/
lemma sigmaZ_def (z : List α) (a : α) :
    sigmaZ z a = (List.finRange z.length).filter fun i ↦ z[i] = a := by rfl

/-- Word extension $\sigma_z(u) = u.\mathrm{flatMap}\ (\sigma_z\ z)$ of the position-encoding
morphism $\sigma_z$. -/
def sigmaZWord (z u : List α) : List (Fin z.length) := u.flatMap (sigmaZ z)

/-- Definitional unfolding of `sigmaZWord`. -/
lemma sigmaZWord_def (z u : List α) : sigmaZWord z u = u.flatMap (sigmaZ z) := by rfl

@[simp, grind =] lemma mem_sigmaZ {z : List α} {a : α} {i : Fin z.length} :
    i ∈ sigmaZ z a ↔ z[i] = a := by simp [sigmaZ_def]

/-- Every position `i : Fin z.length` belongs to `sigmaZ z z[i]`. -/
lemma self_mem_sigmaZ (z : List α) (i : Fin z.length) : i ∈ sigmaZ z z[i] := by simp

/-- Every position `i : Fin z.length` appears in `sigmaZ z a` for a unique letter $a$, namely
$a = z_i$. -/
theorem existsUnique_mem_sigmaZ (z : List α) (i : Fin z.length) : ∃! a : α, i ∈ sigmaZ z a :=
  ⟨z[i], self_mem_sigmaZ z i, fun _ ha ↦ (mem_sigmaZ.mp ha).symm⟩

/-- For every word $z$ and letter $a$, `sigmaZ z a` has no duplicate entries. -/
lemma nodup_sigmaZ (z : List α) (a : α) : (sigmaZ z a).Nodup :=
  (List.nodup_finRange z.length).filter _

/-- Multiplicity of `i : Fin z.length` in `sigmaZ z a` equals $1$ if $z_i = a$ and $0$
otherwise. -/
lemma count_sigmaZ (z : List α) (a : α) (i : Fin z.length) :
    (sigmaZ z a).count i = if z[i] = a then 1 else 0 := by
  split_ifs with h
  · exact List.count_eq_one_of_mem (nodup_sigmaZ z a) (mem_sigmaZ.mpr h)
  · exact List.count_eq_zero.mpr (mt mem_sigmaZ.mp h)

@[simp, grind =] lemma length_sigmaZ (z : List α) (a : α) :
    (sigmaZ z a).length = z.count a := by
  have hmap : (List.finRange z.length).map (fun i : Fin z.length ↦ z[i]) = z :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  calc (sigmaZ z a).length
      = ((sigmaZ z a).map fun i : Fin z.length ↦ z[i]).length := (List.length_map _).symm
    _ = (((List.finRange z.length).map fun i : Fin z.length ↦ z[i]).filter
          (fun b ↦ decide (b = a))).length := by rw [sigmaZ_def, List.filter_map]; rfl
    _ = (z.filter (fun b ↦ decide (b = a))).length := by rw [hmap]
    _ = z.count a := by rw [List.count_eq_countP, List.countP_eq_length_filter]; congr 2

@[simp, grind =] lemma sigmaZWord_nil (z : List α) : sigmaZWord z [] = [] := by rfl
@[simp, grind =] lemma sigmaZWord_cons (z : List α) (a : α) (u : List α) :
    sigmaZWord z (a :: u) = sigmaZ z a ++ sigmaZWord z u := by rfl
@[simp, grind =] lemma sigmaZWord_append (z u v : List α) :
    sigmaZWord z (u ++ v) = sigmaZWord z u ++ sigmaZWord z v := by
  simp [sigmaZWord_def, List.flatMap_append]

/-- Length of `sigmaZWord z u` when every letter of $u$ occurs $r$ times in $z$. -/
lemma length_sigmaZWord_of_uniform {z u : List α} {r : ℕ} (hu : ∀ a ∈ u, z.count a = r) :
    (sigmaZWord z u).length = r * u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [sigmaZWord_cons, List.length_append, length_sigmaZ, hu a List.mem_cons_self,
      ih fun b hb ↦ hu b (List.mem_cons_of_mem a hb), List.length_cons, Nat.mul_add, mul_one,
      add_comm]

/-- Concrete computation of $\sigma_z$: for $z = 121323$, the $0$-indexed
position images are $\sigma_z(1) = [0, 2]$, $\sigma_z(2) = [1, 4]$, and $\sigma_z(3) = [3, 5]$. -/
theorem sigmaZ_example :
    sigmaZ ([1, 2, 1, 3, 2, 3] : List ℕ) 1 = [0, 2] ∧
      sigmaZ ([1, 2, 1, 3, 2, 3] : List ℕ) 2 = [1, 4] ∧
      sigmaZ ([1, 2, 1, 3, 2, 3] : List ℕ) 3 = [3, 5] := by decide

end SigmaZ

/-! ### Monomial slice lemma and factorization identities -/

section ExtraProperty

variable {α : Type*} [DecidableEq α]

private lemma finRange_drop_take_cons {n i m : ℕ} (him : i + (m + 1) ≤ n) :
    ((List.finRange n).drop i).take (m + 1) =
      ⟨i, by omega⟩ :: ((List.finRange n).drop (i + 1)).take m := by
  simpa using drop_take_eq_cons (z := List.finRange n) (i := i) (r := m + 1) (by omega)
    (by simp; omega)

private lemma finRange_drop_take_length {n i len : ℕ} (hilen : i + len ≤ n) :
    (((List.finRange n).drop i).take len).length = len := by
  simp [List.length_take, List.length_drop]; omega

omit [DecidableEq α] in
private lemma qBinomial_psi_pair_eq_zero {z : List α} (hz : z.IsChain (· ≠ ·))
    {ψ : α → List (Fin z.length)} (hmem : ∀ a (k : Fin z.length), k ∈ ψ a ↔ z[k] = a)
    {i t : ℕ} (hit : i + (t + 2) ≤ z.length) (a : α) :
    qBinomial (ψ a) (((List.finRange z.length).drop i).take (t + 2)) = 0 := by
  classical
  have h1 : ((List.finRange z.length).drop i).take (t + 2) =
      ⟨i, by omega⟩ :: ⟨i + 1, by omega⟩ :: ((List.finRange z.length).drop (i + 2)).take t := by
    rw [finRange_drop_take_cons (by omega), finRange_drop_take_cons (by omega)]
  rw [h1, qBinomial_eq_sum_subwordEmbedding]; refine Finset.sum_eq_zero fun e _ ↦ ?_; exfalso
  have he0 := e.getElem_val_apply ⟨0, by simp⟩; have he1 := e.getElem_val_apply ⟨1, by simp⟩
  simp only [Subword.ofSubword_toSubword, List.getElem_cons_zero, List.getElem_cons_succ]
    at he0 he1
  have hz0 : z[i]'(by omega) = a := (hmem a ⟨i, by omega⟩).mp (he0 ▸ List.getElem_mem (e _).isLt)
  have hz1 : z[i + 1]'(by omega) = a :=
    (hmem a ⟨i + 1, by omega⟩).mp (he1 ▸ List.getElem_mem (e _).isLt)
  exact List.isChain_iff_getElem.mp hz i (by omega) (hz0.trans hz1.symm)

omit [DecidableEq α] in
private lemma qBinomial_psi_single_of_ne {z : List α}
    {ψ : α → List (Fin z.length)} (hmem : ∀ a (k : Fin z.length), k ∈ ψ a ↔ z[k] = a)
    {i : ℕ} (hi : i < z.length) {a : α} (hne : a ≠ z[i]) : qBinomial (ψ a) [⟨i, hi⟩] = 0 := by
  rw [qBinomial_single]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
  split_ifs with h
  · exact absurd ((hmem a ⟨i, hi⟩).mp (h ▸ List.getElem_mem idx.isLt)).symm hne
  · rfl

omit [DecidableEq α] in
private lemma exists_pow_qBinomial_psi_single {z : List α}
    {ψ : α → List (Fin z.length)} (hmem : ∀ a (k : Fin z.length), k ∈ ψ a ↔ z[k] = a)
    (hnodup : ∀ a, (ψ a).Nodup) {i : ℕ} (hi : i < z.length) :
    ∃ d : ℕ, qBinomial (ψ z[i]) [⟨i, hi⟩] = Polynomial.X ^ d := by
  rcases List.mem_iff_getElem.mp ((hmem z[i] ⟨i, hi⟩).mpr rfl) with ⟨p, hp, hget⟩
  refine ⟨(ψ z[i]).length - 1 - p, ?_⟩; rw [qBinomial_single]
  refine (Finset.sum_eq_single ⟨p, hp⟩ (fun idx _ hne ↦ ?_)
    fun h ↦ absurd (Finset.mem_univ _) h).trans (by simp [hget])
  split_ifs with heq
  · exact absurd (Fin.ext ((List.Nodup.getElem_inj_iff (hnodup z[i])).mp (heq.trans hget.symm)))
      hne
  · rfl

private lemma toLaurent_qBinomialInt_flatMap_psi_cons {z : List α} (hz : z.IsChain (· ≠ ·))
    {ψ : α → List (Fin z.length)} (hmem : ∀ a (k : Fin z.length), k ∈ ψ a ↔ z[k] = a)
    {i m : ℕ} (him : i + (m + 1) ≤ z.length) (a : α) (w : List α) :
    Polynomial.toLaurent
        (qBinomialInt ((a :: w).flatMap ψ) (((List.finRange z.length).drop i).take (m + 1))) =
      Polynomial.toLaurent
          (qBinomialInt (w.flatMap ψ) (((List.finRange z.length).drop i).take (m + 1))) +
        if a = z[i]'(by omega) then
          LaurentPolynomial.T (((w.flatMap ψ).length : ℤ) - (m : ℤ)) *
            Polynomial.toLaurent (qBinomialInt (ψ z[i]) [⟨i, by omega⟩]) *
            Polynomial.toLaurent
              (qBinomialInt (w.flatMap ψ) (((List.finRange z.length).drop (i + 1)).take m))
        else 0 := by
  let v := ((List.finRange z.length).drop i).take (m + 1)
  have hv_len : v.length = m + 1 := finRange_drop_take_length him
  have hv_cons : v = ⟨i, by omega⟩ :: ((List.finRange z.length).drop (i + 1)).take m :=
    finRange_drop_take_cons him
  rw [List.flatMap_cons, toLaurent_qBinomialInt_append (ψ a) (w.flatMap ψ) v]
  let term : ℕ → LaurentPolynomial ℤ := fun k ↦
    LaurentPolynomial.T ((k : ℤ) * (((w.flatMap ψ).length : ℤ) - ((v.length : ℤ) - k))) *
      Polynomial.toLaurent (qBinomialInt (ψ a) (v.take k)) *
      Polynomial.toLaurent (qBinomialInt (w.flatMap ψ) (v.drop k))
  have hsum_cast : (∑ k : Fin (v.length + 1), term (k : ℕ)) =
      term 0 + term 1 + ∑ t : Fin m, term ((t : ℕ) + 2) := by
    have hcongr : (∑ k : Fin (v.length + 1), term (k : ℕ)) = ∑ k : Fin (m + 2), term (k : ℕ) :=
      Fin.sum_congr' (fun k : Fin (m + 2) ↦ term (k : ℕ)) (by rw [hv_len])
    rw [hcongr, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, add_assoc]
  change (∑ k : Fin (v.length + 1), term (k : ℕ)) = _; rw [hsum_cast]
  have hvanish : (∑ t : Fin m, term ((t : ℕ) + 2)) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have htake : v.take ((t : ℕ) + 2) = ((List.finRange z.length).drop i).take ((t : ℕ) + 2) := by
      simp only [v, List.take_take]; rw [min_eq_left (by omega)]
    dsimp only [term]
    rw [htake, qBinomialInt_def, qBinomial_psi_pair_eq_zero hz hmem (by omega) a]; simp
  rw [hvanish, add_zero]
  have ht0 : term 0 = Polynomial.toLaurent
      (qBinomialInt (w.flatMap ψ) (((List.finRange z.length).drop i).take (m + 1))) := by
    simp [term, v]
  have ht1 : term 1 = if a = z[i]'(by omega) then
        LaurentPolynomial.T (((w.flatMap ψ).length : ℤ) - (m : ℤ)) *
          Polynomial.toLaurent (qBinomialInt (ψ z[i]) [⟨i, by omega⟩]) *
          Polynomial.toLaurent
            (qBinomialInt (w.flatMap ψ) (((List.finRange z.length).drop (i + 1)).take m))
      else 0 := by
    have hv_take1 : v.take 1 = [⟨i, by omega⟩] := by rw [hv_cons]; rfl
    have hv_drop1 : v.drop 1 = ((List.finRange z.length).drop (i + 1)).take m := by
      rw [hv_cons]; rfl
    dsimp only [term]; rw [hv_len, hv_take1, hv_drop1]
    rw [show (((m + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (m : ℤ) by push_cast; ring, Nat.cast_one,
      one_mul]
    split_ifs with ha
    · subst ha; rfl
    · rw [qBinomialInt_def, qBinomial_psi_single_of_ne hmem (by omega) ha]; simp
  rw [ht0, ht1]

omit [DecidableEq α] in
private lemma qBinomial_flatMap_psi_eq_zero_of_length_lt {z : List α} (hz : z.IsChain (· ≠ ·))
    {ψ : α → List (Fin z.length)} (hmem : ∀ a (k : Fin z.length), k ∈ ψ a ↔ z[k] = a)
    {w : List α} {i len : ℕ} (hilen : i + len ≤ z.length) (hlt : w.length < len) :
    qBinomial (w.flatMap ψ) (((List.finRange z.length).drop i).take len) = 0 := by
  classical
  induction w generalizing i len with
  | nil =>
    refine qBinomial_nil_left fun hnil ↦ ?_; have := congrArg List.length hnil
    rw [finRange_drop_take_length hilen, List.length_nil] at this; simp at hlt; omega
  | cons a w ih =>
    rcases len with _ | m
    · simp at hlt
    · apply eq_of_toLaurent_map_eq
      rw [← qBinomialInt_def, toLaurent_qBinomialInt_flatMap_psi_cons hz hmem hilen a w]
      have hih1 := ih hilen (Nat.lt_trans (Nat.lt_succ_self _) hlt)
      have hih2 := ih (i := i + 1) (len := m) (by omega) (Nat.succ_lt_succ_iff.mp hlt)
      simp only [qBinomialInt_def, hih1, hih2, Polynomial.map_zero, map_zero, mul_zero,
        ite_self, add_zero]

omit [DecidableEq α] in
private lemma length_le_flatMap_psi_of_subset {z : List α}
    {ψ : α → List (Fin z.length)} (hmem : ∀ a (k : Fin z.length), k ∈ ψ a ↔ z[k] = a) :
    ∀ {w : List α}, (∀ b ∈ w, b ∈ z) → w.length ≤ (w.flatMap ψ).length
  | [], _ => by simp
  | b :: w, hw => by
    rcases List.mem_iff_getElem.mp (hw b List.mem_cons_self) with ⟨k, hk, hzk⟩
    have hne : ψ b ≠ [] := fun hnil ↦ List.not_mem_nil (hnil ▸ (hmem b ⟨k, hk⟩).mpr hzk)
    have hb_pos : 1 ≤ (ψ b).length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hne)
    have ih := length_le_flatMap_psi_of_subset hmem fun c hc ↦ hw c (List.mem_cons_of_mem b hc)
    simp only [List.length_cons, List.flatMap_cons, List.length_append]; omega

omit [DecidableEq α] in
private lemma qBinomial_flatMap_psi_slice_succ {z : List α} (hz : z.IsChain (· ≠ ·))
    {ψ : α → List (Fin z.length)} (hmem : ∀ a (k : Fin z.length), k ∈ ψ a ↔ z[k] = a)
    {i m : ℕ} (him : i + (m + 1) ≤ z.length) :
    qBinomial (((z.drop i).take (m + 1)).flatMap ψ)
        (((List.finRange z.length).drop i).take (m + 1)) =
      Polynomial.X ^ ((((z.drop (i + 1)).take m).flatMap ψ).length - m) *
        qBinomial (ψ (z[i]'(by omega))) [⟨i, by omega⟩] *
        qBinomial (((z.drop (i + 1)).take m).flatMap ψ)
          (((List.finRange z.length).drop (i + 1)).take m) := by
  classical
  let z' := (z.drop (i + 1)).take m
  have hz'_len : z'.length = m := by simp [z', List.length_take, List.length_drop]; omega
  have hm_le : m ≤ (z'.flatMap ψ).length := hz'_len ▸
    length_le_flatMap_psi_of_subset hmem fun b hb ↦ List.mem_of_mem_drop (List.mem_of_mem_take hb)
  have hcons : (z.drop i).take (m + 1) = z[i]'(by omega) :: z' := drop_take_eq_cons (by omega) him
  apply eq_of_toLaurent_map_eq
  rw [hcons, ← qBinomialInt_def, toLaurent_qBinomialInt_flatMap_psi_cons hz hmem him]
  have hzero : qBinomial (z'.flatMap ψ) (((List.finRange z.length).drop i).take (m + 1)) = 0 :=
    qBinomial_flatMap_psi_eq_zero_of_length_lt hz hmem him (by omega)
  simp only [↓reduceIte, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_mul,
    Polynomial.toLaurent_X_pow, ← qBinomialInt_def]
  rw [qBinomialInt_def, hzero]; simp only [Polynomial.map_zero, map_zero, zero_add]
  congr 2; rw [Nat.cast_sub hm_le]

/-- Monomial property of $\sigma_z$ on slices: when adjacent letters of $z$ are distinct
(`z.IsChain (· ≠ ·)`), for every slice `(i, len)` with `i + len ≤ z.length`, the $q$-binomial
$\binom{\sigma_z(z_i \cdots z_{i+\mathrm{len}-1})}{i \cdots (i+\mathrm{len}-1)}_q$ is a single
monomial $q^n$. -/
theorem exists_pow_qBinomial_sigmaZWord_slice {z : List α} (hz : z.IsChain (· ≠ ·))
    {i len : ℕ} (hilen : i + len ≤ z.length) :
    ∃ n : ℕ, qBinomial (sigmaZWord z ((z.drop i).take len))
      (((List.finRange z.length).drop i).take len) = Polynomial.X ^ n := by
  rw [sigmaZWord_def]
  induction len generalizing i with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    rw [qBinomial_flatMap_psi_slice_succ hz (fun _ _ ↦ mem_sigmaZ) hilen]
    rcases exists_pow_qBinomial_psi_single (i := i) (fun _ _ ↦ mem_sigmaZ) (nodup_sigmaZ z)
      (by omega) with ⟨d₀, hd₀⟩
    rcases ih (i := i + 1) (by omega) with ⟨d₁, hd₁⟩
    exact ⟨(((z.drop (i + 1)).take m).flatMap (sigmaZ z)).length - m + d₀ + d₁,
      by rw [hd₀, hd₁, ← pow_add, ← pow_add]⟩

/-- At $q = 1$, $\binom{\sigma_z(z_i \cdots z_{i+\mathrm{len}-1})}{i \cdots (i+\mathrm{len}-1)}_1
= 1$ when `z.IsChain (· ≠ ·)`. -/
theorem qBinomialEval_one_sigmaZWord_slice {z : List α} (hz : z.IsChain (· ≠ ·))
    {i len : ℕ} (hilen : i + len ≤ z.length) :
    qBinomialEval (1 : ℕ) (sigmaZWord z ((z.drop i).take len))
      (((List.finRange z.length).drop i).take len) = 1 := by
  rcases exists_pow_qBinomial_sigmaZWord_slice hz hilen with ⟨n, hn⟩
  rw [qBinomialEval_nat, hn]; simp

/-- Combinatorial restatement of the monomial property: when
`z.IsChain (· ≠ ·)`, the position slice $i \cdots (i+\mathrm{len}-1)$ occurs as a subword of
$\sigma_z(z_i \cdots z_{i+\mathrm{len}-1})$ in a unique way. -/
theorem card_subwordEmbedding_sigmaZWord_slice {z : List α} (hz : z.IsChain (· ≠ ·))
    {i len : ℕ} (hilen : i + len ≤ z.length) :
    Fintype.card (SubwordEmbedding (toSubword (((List.finRange z.length).drop i).take len))
      (toSubword (sigmaZWord z ((z.drop i).take len)))) = 1 := by
  rw [← qBinomialEval_one, qBinomialEval_one_sigmaZWord_slice hz hilen]

omit [DecidableEq α] in
private lemma length_flatMap_eq_mul_of_mem {β : Type*} {ψ : α → List β} {w : List α} {r : ℕ}
    (hw : ∀ a ∈ w, (ψ a).length = r) : (w.flatMap ψ).length = r * w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp [List.flatMap_cons, hw a List.mem_cons_self,
      ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb), Nat.mul_add, add_comm]

private lemma qBinomial_flatMap_psi_eq_mul_comp {z w : List α} {r : ℕ} (hz : z.IsChain (· ≠ ·))
    {ψ : α → List (Fin z.length)} (hmem : ∀ a (k : Fin z.length), k ∈ ψ a ↔ z[k] = a)
    (hr_z : ∀ a ∈ z, (ψ a).length = r) (hr_w : ∀ a ∈ w, (ψ a).length = r)
    {i len : ℕ} (hilen : i + len ≤ z.length) :
    qBinomial (w.flatMap ψ) (((List.finRange z.length).drop i).take len) =
      qBinomial (((z.drop i).take len).flatMap ψ) (((List.finRange z.length).drop i).take len) *
        (qBinomial w ((z.drop i).take len)).comp (Polynomial.X ^ r) := by
  induction w generalizing i len with
  | nil =>
    cases len with
    | zero => simp
    | succ m =>
      have hne_i : ((List.finRange z.length).drop i).take (m + 1) ≠ [] := fun h ↦ by
        have := congrArg List.length h; rw [finRange_drop_take_length hilen] at this; simp at this
      have hne_z : (z.drop i).take (m + 1) ≠ [] := by
        rw [drop_take_eq_cons (by omega) hilen]; simp
      rw [List.flatMap_nil, qBinomial_nil_left hne_i, qBinomial_nil_left hne_z]; simp
  | cons a w ih =>
    cases len with
    | zero => simp
    | succ m =>
      have hr_w' : ∀ b ∈ w, (ψ b).length = r := fun b hb ↦ hr_w b (List.mem_cons_of_mem a hb)
      have hz_cons : (z.drop i).take (m + 1) = z[i]'(by omega) :: (z.drop (i + 1)).take m :=
        drop_take_eq_cons (by omega) hilen
      let z' := (z.drop (i + 1)).take m
      have hz'_len : z'.length = m := by simp [z', List.length_take, List.length_drop]; omega
      by_cases ha : a = z[i]'(by omega)
      · subst ha
        by_cases hlt : w.length < m
        · have hlhs : qBinomial ((z[i] :: w).flatMap ψ)
              (((List.finRange z.length).drop i).take (m + 1)) =
              qBinomial (w.flatMap ψ) (((List.finRange z.length).drop i).take (m + 1)) := by
            apply eq_of_toLaurent_map_eq
            rw [← qBinomialInt_def, toLaurent_qBinomialInt_flatMap_psi_cons hz hmem hilen]
            simp [qBinomialInt_def, qBinomial_flatMap_psi_eq_zero_of_length_lt hz hmem
              (i := i + 1) (len := m) (by omega) hlt]
          have hz_lt : qBinomial w (z[i] :: z') = 0 := qBinomial_eq_zero_of_length_lt
            (by simp only [List.length_cons, hz'_len, Nat.lt_succ_iff]; exact hlt.le)
          have hz'_lt : qBinomial w z' = 0 :=
            qBinomial_eq_zero_of_length_lt (by rw [hz'_len]; exact hlt)
          rw [hlhs, ih hr_w' hilen, hz_cons, qBinomial_cons_cons]; simp only [↓reduceIte]
          change _ = _ * (qBinomial w (z[i] :: z') +
              Polynomial.X ^ (w.length - z'.length) * qBinomial w z').comp (Polynomial.X ^ r)
          rw [hz_lt, hz'_lt]; simp
        · have hm_le : m ≤ w.length := Nat.not_lt.mp hlt
          have hr_pos : 1 ≤ r := by
            have hk_mem : (⟨i, by omega⟩ : Fin z.length) ∈ ψ z[i] :=
              (hmem z[i] ⟨i, by omega⟩).mpr rfl
            rw [← hr_z z[i] (List.getElem_mem (by omega))]
            exact Nat.succ_le_of_lt (List.length_pos_iff.mpr (List.ne_nil_of_mem hk_mem))
          have hw_flat_len : (w.flatMap ψ).length = r * w.length :=
            length_flatMap_eq_mul_of_mem hr_w'
          have hz'_flat_len : (z'.flatMap ψ).length = r * m := by
            rw [length_flatMap_eq_mul_of_mem fun b hb ↦
              hr_z b (List.mem_of_mem_drop (List.mem_of_mem_take hb)), hz'_len]
          have hm_le_rw : m ≤ r * w.length := le_trans hm_le (Nat.le_mul_of_pos_left _ hr_pos)
          have hlhs : qBinomial ((z[i] :: w).flatMap ψ)
                (((List.finRange z.length).drop i).take (m + 1)) =
              qBinomial (w.flatMap ψ) (((List.finRange z.length).drop i).take (m + 1)) +
                Polynomial.X ^ (r * w.length - m) * qBinomial (ψ z[i]) [⟨i, by omega⟩] *
                  qBinomial (w.flatMap ψ) (((List.finRange z.length).drop (i + 1)).take m) := by
            apply eq_of_toLaurent_map_eq
            rw [← qBinomialInt_def, toLaurent_qBinomialInt_flatMap_psi_cons hz hmem hilen]
            simp only [↓reduceIte, hw_flat_len, Polynomial.map_add, Polynomial.map_mul,
              Polynomial.map_pow, Polynomial.map_X, map_add, map_mul, Polynomial.toLaurent_X_pow,
              ← qBinomialInt_def]
            rw [Nat.cast_sub hm_le_rw]
          rw [hlhs, ih hr_w' hilen, ih hr_w' (i := i + 1) (len := m) (by omega),
            qBinomial_flatMap_psi_slice_succ hz hmem hilen]
          change _ = _ *
            ((qBinomial (z[i] :: w) ((z.drop i).take (m + 1))).comp (Polynomial.X ^ r))
          rw [hz_cons, qBinomial_cons_cons]
          simp only [↓reduceIte, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
            Polynomial.X_comp, ← pow_mul]
          have hrm : m ≤ r * m := Nat.le_mul_of_pos_left m hr_pos
          have hexp : r * w.length - m = (r * m - m) + r * (w.length - m) := by
            zify [hm_le, hrm, hm_le_rw]; ring
          change _ = (Polynomial.X ^ ((z'.flatMap ψ).length - m) *
              qBinomial (ψ z[i]) [⟨i, by omega⟩] *
              qBinomial (z'.flatMap ψ) (((List.finRange z.length).drop (i + 1)).take m)) *
            ((qBinomial w (z[i] :: z')).comp (Polynomial.X ^ r) +
              Polynomial.X ^ (r * (w.length - z'.length)) *
                (qBinomial w z').comp (Polynomial.X ^ r))
          rw [hz'_len, hz'_flat_len, mul_add, hexp, pow_add]; ring
      · have hlhs :
            qBinomial ((a :: w).flatMap ψ) (((List.finRange z.length).drop i).take (m + 1)) =
              qBinomial (w.flatMap ψ) (((List.finRange z.length).drop i).take (m + 1)) := by
          apply eq_of_toLaurent_map_eq
          rw [← qBinomialInt_def, toLaurent_qBinomialInt_flatMap_psi_cons hz hmem hilen]
          simp [ha, qBinomialInt_def]
        rw [hlhs, ih hr_w' hilen, hz_cons, qBinomial_cons_cons]; simp [ha]

/-- First factorization identity for $\sigma_z(u)$ when adjacent letters of $z$ are distinct and
every letter of $z$ and of $u$ occurs $r$ times in $z$:
$\binom{\sigma_z(u)}{i \cdots (i+\mathrm{len}-1)}_q =
  \binom{\sigma_z(z_i \cdots z_{i+\mathrm{len}-1})}{i \cdots (i+\mathrm{len}-1)}_q \cdot
  \binom{u}{z_i \cdots z_{i+\mathrm{len}-1}}_{q^r}$. -/
theorem eq_extraProperty1 {z u : List α} {r : ℕ} (hz : z.IsChain (· ≠ ·))
    (hr_z : ∀ a ∈ z, z.count a = r) (hr_u : ∀ a ∈ u, z.count a = r)
    {i len : ℕ} (hilen : i + len ≤ z.length) :
    qBinomial (sigmaZWord z u) (((List.finRange z.length).drop i).take len) =
      qBinomial (sigmaZWord z ((z.drop i).take len))
          (((List.finRange z.length).drop i).take len) *
        (qBinomial u ((z.drop i).take len)).comp (Polynomial.X ^ r) := by
  rw [sigmaZWord_def, sigmaZWord_def]
  exact qBinomial_flatMap_psi_eq_mul_comp hz (fun _ _ ↦ mem_sigmaZ)
    (fun a ha ↦ by rw [length_sigmaZ]; exact hr_z a ha)
    (fun a ha ↦ by rw [length_sigmaZ]; exact hr_u a ha) hilen

omit [DecidableEq α] in
private lemma reverse_flatMap {β : Type*} (φ : α → List β) (u : List α) :
    (u.flatMap φ).reverse = u.reverse.flatMap fun a ↦ (φ a).reverse := by
  induction u with | nil => simp | cons a u ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private lemma reflect_X_pow (N d : ℕ) (hd : d ≤ N) :
    (Polynomial.X ^ d : Polynomial ℕ).reflect N = Polynomial.X ^ (N - d) := by
  simp [Polynomial.revAt_le hd]

private lemma annoyingEquality_monomial {z : List α} {r : ℕ}
    (hz : z.IsChain (· ≠ ·)) (hr_z : ∀ a ∈ z, z.count a = r)
    {i len : ℕ} (hilen : i + len ≤ z.length) :
    qBinomial (((z.drop i).take len).flatMap fun a ↦ (sigmaZ z a).reverse)
        (((List.finRange z.length).drop i).take len) =
      qBinomial (sigmaZWord z ((z.drop i).take len)).reverse
        (((List.finRange z.length).drop i).take len).reverse := by
  let τ : α → List (Fin z.length) := fun a ↦ (sigmaZ z a).reverse
  have hmem_τ : ∀ a (k : Fin z.length), k ∈ τ a ↔ z[k] = a := fun a k ↦ by simp [τ]
  have hexp_sum : ∀ {j l : ℕ} (_ : j + l ≤ z.length), ∃ e₁ e₂ : ℕ,
      qBinomial (((z.drop j).take l).flatMap (sigmaZ z))
          (((List.finRange z.length).drop j).take l) = Polynomial.X ^ e₁ ∧
        qBinomial (((z.drop j).take l).flatMap τ)
          (((List.finRange z.length).drop j).take l) = Polynomial.X ^ e₂ ∧
        e₁ + e₂ = (r - 1) * l ^ 2 := by
    intro j l; induction l generalizing j with
    | zero => intro _; exact ⟨0, 0, by simp, by simp, by simp⟩
    | succ m ih =>
      intro hjm; have hj_lt : j < z.length := by omega
      have hmem_zj : z[j] ∈ z := List.getElem_mem hj_lt
      have hr_zj : z.count z[j] = r := hr_z _ hmem_zj
      have hr_pos : 1 ≤ r := by rw [← hr_zj]; exact List.count_pos_iff.mpr hmem_zj
      rcases exists_pow_qBinomial_psi_single (fun _ _ ↦ mem_sigmaZ) (nodup_sigmaZ z) hj_lt
        with ⟨d₁, hd₁⟩
      have hd₁_le : d₁ ≤ r - 1 := by
        have hdeg := natDegree_qBinomial_le (sigmaZ z z[j]) [⟨j, hj_lt⟩]
        rw [hd₁, Polynomial.natDegree_X_pow, length_sigmaZ, hr_zj] at hdeg; simpa using hdeg
      have hd₂ : qBinomial (τ z[j]) [⟨j, hj_lt⟩] = Polynomial.X ^ (r - 1 - d₁) := by
        have href := qBinomial_eq_reflect_reverse (τ z[j]) [⟨j, hj_lt⟩]
        simp only [τ, List.reverse_reverse, List.reverse_singleton, List.length_singleton,
          List.length_reverse, length_sigmaZ, hr_zj, one_mul] at href
        rw [href, hd₁]; exact reflect_X_pow (r - 1) d₁ hd₁_le
      rcases ih (j := j + 1) (by omega) with ⟨e₁, e₂, he₁, he₂, hsum⟩
      have hlen_z' : ((z.drop (j + 1)).take m).length = m := by
        simp [List.length_take, List.length_drop]; omega
      have hsub_z' : ∀ b ∈ (z.drop (j + 1)).take m, b ∈ z := fun b hb ↦
        List.mem_of_mem_drop (List.mem_of_mem_take hb)
      have hflat₁ : (((z.drop (j + 1)).take m).flatMap (sigmaZ z)).length = r * m := by
        rw [length_flatMap_eq_mul_of_mem (ψ := sigmaZ z) fun b hb ↦ by
          rw [length_sigmaZ]; exact hr_z b (hsub_z' b hb), hlen_z']
      have hflat₂ : (((z.drop (j + 1)).take m).flatMap τ).length = r * m := by
        rw [length_flatMap_eq_mul_of_mem (ψ := τ) fun b hb ↦ by
          dsimp [τ]; rw [List.length_reverse, length_sigmaZ]
          exact hr_z b (hsub_z' b hb), hlen_z']
      refine ⟨(r * m - m) + d₁ + e₁, (r * m - m) + (r - 1 - d₁) + e₂, ?_, ?_, ?_⟩
      · rw [qBinomial_flatMap_psi_slice_succ hz (fun _ _ ↦ mem_sigmaZ) hjm, hflat₁, hd₁, he₁,
          ← pow_add, ← pow_add]
      · rw [qBinomial_flatMap_psi_slice_succ hz hmem_τ hjm, hflat₂, hd₂, he₂, ← pow_add,
          ← pow_add]
      · have hrm : r * m - m = (r - 1) * m := by
          have : r * m = (r - 1) * m + m := by
            calc r * m = ((r - 1) + 1) * m := by rw [Nat.sub_add_cancel hr_pos]
              _ = (r - 1) * m + m := by ring
          omega
        rw [hrm]
        have hlin : (r - 1) * m + d₁ + e₁ + ((r - 1) * m + (r - 1 - d₁) + e₂) =
            2 * ((r - 1) * m) + (r - 1) + (e₁ + e₂) := by omega
        rw [hlin, hsum]; ring
  rcases hexp_sum hilen with ⟨e₁, e₂, he₁, he₂, hsum⟩; rw [he₂]
  have href := qBinomial_eq_reflect_reverse (sigmaZWord z ((z.drop i).take len)).reverse
    (((List.finRange z.length).drop i).take len).reverse
  have hlen_I := finRange_drop_take_length hilen
  have hlen_Z : (sigmaZWord z ((z.drop i).take len)).length = r * len := by
    rw [length_sigmaZWord_of_uniform (r := r) fun b hb ↦
      hr_z b (List.mem_of_mem_drop (List.mem_of_mem_take hb))]
    simp [List.length_take, List.length_drop]; omega
  simp only [List.reverse_reverse, List.length_reverse, hlen_I, hlen_Z] at href
  have hN : len * (r * len - len) = (r - 1) * len ^ 2 := by
    rcases eq_or_ne len 0 with rfl | hlen_ne
    · simp
    · have hr_pos : 1 ≤ r := by
        have hmem_zi : z[i]'(by omega) ∈ z := List.getElem_mem (by omega)
        rw [← hr_z _ hmem_zi]; exact List.count_pos_iff.mpr hmem_zi
      have hrl : r * len - len = (r - 1) * len := by
        have : r * len = (r - 1) * len + len := by
          calc r * len = ((r - 1) + 1) * len := by rw [Nat.sub_add_cancel hr_pos]
            _ = (r - 1) * len + len := by ring
        omega
      rw [hrl]; ring
  rw [href, sigmaZWord_def, he₁, hN, reflect_X_pow ((r - 1) * len ^ 2) e₁ (by omega)]
  congr 1; omega

/-- Second factorization identity for $\sigma_z(u)^R$ when adjacent letters of $z$ are distinct
and every letter of $z$ and of $u$ occurs $r$ times in $z$:
$\binom{\sigma_z(u)^R}{i \cdots (i+\mathrm{len}-1)}_q =
  \binom{\sigma_z(z_i \cdots z_{i+\mathrm{len}-1})^R}{(i+\mathrm{len}-1) \cdots i}_q \cdot
  \binom{\widetilde{u}}{z_i \cdots z_{i+\mathrm{len}-1}}_{q^r}$. -/
theorem eq_extraProperty2 {z u : List α} {r : ℕ} (hz : z.IsChain (· ≠ ·))
    (hr_z : ∀ a ∈ z, z.count a = r) (hr_u : ∀ a ∈ u, z.count a = r)
    {i len : ℕ} (hilen : i + len ≤ z.length) :
    qBinomial (sigmaZWord z u).reverse (((List.finRange z.length).drop i).take len) =
      qBinomial (sigmaZWord z ((z.drop i).take len)).reverse
          (((List.finRange z.length).drop i).take len).reverse *
        (qBinomial u.reverse ((z.drop i).take len)).comp (Polynomial.X ^ r) := by
  rw [sigmaZWord_def, reverse_flatMap]
  have hgen := qBinomial_flatMap_psi_eq_mul_comp (w := u.reverse) hz
    (ψ := fun a ↦ (sigmaZ z a).reverse) (fun a k ↦ by simp)
    (fun a ha ↦ by rw [List.length_reverse, length_sigmaZ]; exact hr_z a ha)
    (fun a ha ↦ by rw [List.length_reverse, length_sigmaZ]; exact hr_u a (List.mem_reverse.mp ha))
    hilen
  rwa [annoyingEquality_monomial hz hr_z hilen] at hgen

private lemma sum_count_eq_length [Fintype α] (z : List α) : (∑ a : α, z.count a) = z.length := by
  induction z with
  | nil => simp
  | cons b z ih =>
    have hcongr : (∑ a : α, (b :: z).count a) =
        ∑ a : α, (z.count a + if b = a then 1 else 0) :=
      Finset.sum_congr rfl fun a _ ↦ by by_cases hba : b = a <;> simp [hba]
    rw [hcongr, Finset.sum_add_distrib, ih]; simp

private lemma length_eq_card_mul_of_count_eq [Fintype α] {z : List α} {r : ℕ}
    (hr : ∀ a : α, z.count a = r) : z.length = Fintype.card α * r := by
  rw [← sum_count_eq_length z]; simp [hr]

/-- Finite-alphabet specialization of `eq_extraProperty1`: when
$|z|_a = r$ for every $a \in \alpha$ on a finite alphabet $\alpha$, $|z| = |\alpha| \cdot r$ and
the first factorization identity holds for all $i + \mathrm{len} \le |\alpha| \cdot r$. -/
theorem eq_extraProperty1_fintype [Fintype α] {z u : List α} {r : ℕ}
    (hz : z.IsChain (· ≠ ·)) (hr : ∀ a : α, z.count a = r)
    {i len : ℕ} (hilen : i + len ≤ Fintype.card α * r) :
    qBinomial (sigmaZWord z u) (((List.finRange z.length).drop i).take len) =
      qBinomial (sigmaZWord z ((z.drop i).take len))
          (((List.finRange z.length).drop i).take len) *
        (qBinomial u ((z.drop i).take len)).comp (Polynomial.X ^ r) :=
  eq_extraProperty1 hz (fun a _ ↦ hr a) (fun a _ ↦ hr a)
    ((length_eq_card_mul_of_count_eq hr).symm ▸ hilen)

/-- Finite-alphabet specialization of `eq_extraProperty2`: when
$|z|_a = r$ for every $a \in \alpha$ on a finite alphabet $\alpha$, $|z| = |\alpha| \cdot r$ and
the second factorization identity holds for all $i + \mathrm{len} \le |\alpha| \cdot r$. -/
theorem eq_extraProperty2_fintype [Fintype α] {z u : List α} {r : ℕ}
    (hz : z.IsChain (· ≠ ·)) (hr : ∀ a : α, z.count a = r)
    {i len : ℕ} (hilen : i + len ≤ Fintype.card α * r) :
    qBinomial (sigmaZWord z u).reverse (((List.finRange z.length).drop i).take len) =
      qBinomial (sigmaZWord z ((z.drop i).take len)).reverse
          (((List.finRange z.length).drop i).take len).reverse *
        (qBinomial u.reverse ((z.drop i).take len)).comp (Polynomial.X ^ r) :=
  eq_extraProperty2 hz (fun a _ ↦ hr a) (fun a _ ↦ hr a)
    ((length_eq_card_mul_of_count_eq hr).symm ▸ hilen)

/-- Sharpness witness for `(hr_u : ∀ a ∈ u, z.count a = r)` in `eq_extraProperty1`: when $u$
contains a letter absent from $z$ (`z = [true]`, `u = [true, false]`, `r = 1`), `sigmaZWord`
drops that letter and the identity fails (`1 ≠ X`). -/
theorem not_eq_extraProperty1_without_mem :
    ([true] : List Bool).IsChain (· ≠ ·) ∧
      (∀ a ∈ ([true] : List Bool), ([true] : List Bool).count a = 1) ∧
      qBinomial (sigmaZWord [true] [true, false])
          (((List.finRange ([true] : List Bool).length).drop 0).take 1) ≠
        qBinomial (sigmaZWord [true] ((([true] : List Bool).drop 0).take 1))
            (((List.finRange ([true] : List Bool).length).drop 0).take 1) *
          (qBinomial [true, false] ((([true] : List Bool).drop 0).take 1)).comp
            (Polynomial.X ^ 1) := by
  refine ⟨List.isChain_singleton true, by simp, ?_⟩
  have h1 : sigmaZWord [true] [true, false] = [0] := by decide
  have h2 : sigmaZWord [true] [true] = [0] := by decide
  have h3 : (((List.finRange ([true] : List Bool).length).drop 0).take 1) = [0] := by decide
  have h4 : ((([true] : List Bool).drop 0).take 1) = [true] := by decide
  rw [h1, h3, h4, h2, pow_one, qBinomial_self, one_mul, Polynomial.comp_X]
  intro heq; have hc := congrArg (fun p : Polynomial ℕ ↦ p.coeff 0) heq
  simp [qBinomial_cons_cons] at hc

end ExtraProperty

/-! ### Monomial slice matrix and Hadamard expressions -/

section NewExpression

variable {α : Type*} [DecidableEq α]

/-- Upper-triangular monomial matrix $Z$ of size $(|z|+1) \times (|z|+1)$ over $\mathbb{N}[q]$,
with $1$ on the diagonal, $0$ below the diagonal, and
$\binom{\sigma_z(z_i \cdots z_{j-1})}{i \cdots (j-1)}_q$ for $i < j$. -/
noncomputable def zSliceMonomialMatrix (z : List α) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℕ) :=
  Matrix.of fun i j : Fin (z.length + 1) ↦ if j < i then 0 else if i = j then 1
    else qBinomial (sigmaZWord z ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))))
      (((List.finRange z.length).drop (i : ℕ)).take ((j : ℕ) - (i : ℕ)))

/-- Definitional unfolding of `zSliceMonomialMatrix`. -/
lemma zSliceMonomialMatrix_def (z : List α) :
    zSliceMonomialMatrix z = Matrix.of fun i j : Fin (z.length + 1) ↦
      if j < i then 0 else if i = j then 1
      else qBinomial (sigmaZWord z ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))))
        (((List.finRange z.length).drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by rfl

/-- Entrywise formula for `zSliceMonomialMatrix`. -/
lemma zSliceMonomialMatrix_apply (z : List α) (i j : Fin (z.length + 1)) :
    zSliceMonomialMatrix z i j = if j < i then 0 else if i = j then 1
      else qBinomial (sigmaZWord z ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))))
        (((List.finRange z.length).drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by rfl

@[simp, grind =] lemma zSliceMonomialMatrix_diag (z : List α) (i : Fin (z.length + 1)) :
    zSliceMonomialMatrix z i i = 1 := by simp [zSliceMonomialMatrix_apply]
@[simp, grind =] lemma zSliceMonomialMatrix_of_lt (z : List α) {i j : Fin (z.length + 1)}
    (hij : j < i) : zSliceMonomialMatrix z i j = 0 := by simp [zSliceMonomialMatrix_apply, hij]

@[simp, grind =] lemma zSliceMonomialMatrix_of_lt_idx (z : List α) {i j : Fin (z.length + 1)}
    (hij : i < j) : zSliceMonomialMatrix z i j =
      qBinomial (sigmaZWord z ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))))
        (((List.finRange z.length).drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by
  simp [zSliceMonomialMatrix_apply, not_lt.mpr hij.le, hij.ne]

/-- Integer-coefficient lift of `zSliceMonomialMatrix` over $\mathbb{Z}[q]$. -/
noncomputable def zSliceMonomialMatrixInt (z : List α) :
    Matrix (Fin (z.length + 1)) (Fin (z.length + 1)) (Polynomial ℤ) :=
  (zSliceMonomialMatrix z).map (Polynomial.mapRingHom (Nat.castRingHom ℤ))

/-- Definitional unfolding of `zSliceMonomialMatrixInt`. -/
lemma zSliceMonomialMatrixInt_def (z : List α) : zSliceMonomialMatrixInt z =
    (zSliceMonomialMatrix z).map (Polynomial.mapRingHom (Nat.castRingHom ℤ)) := by rfl

/-- Entrywise formula for `zSliceMonomialMatrixInt`. -/
lemma zSliceMonomialMatrixInt_apply (z : List α) (i j : Fin (z.length + 1)) :
    zSliceMonomialMatrixInt z i j = (zSliceMonomialMatrix z i j).map (Nat.castRingHom ℤ) := by rfl

@[simp, grind =] lemma zSliceMonomialMatrixInt_diag (z : List α) (i : Fin (z.length + 1)) :
    zSliceMonomialMatrixInt z i i = 1 := by simp [zSliceMonomialMatrixInt_apply]
@[simp, grind =] lemma zSliceMonomialMatrixInt_of_lt (z : List α) {i j : Fin (z.length + 1)}
    (hij : j < i) : zSliceMonomialMatrixInt z i j = 0 := by
  simp [zSliceMonomialMatrixInt_apply, hij]

@[simp, grind =] lemma zSliceMonomialMatrixInt_of_lt_idx (z : List α)
    {i j : Fin (z.length + 1)} (hij : i < j) : zSliceMonomialMatrixInt z i j =
      qBinomialInt (sigmaZWord z ((z.drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))))
        (((List.finRange z.length).drop (i : ℕ)).take ((j : ℕ) - (i : ℕ))) := by
  rw [zSliceMonomialMatrixInt_apply, zSliceMonomialMatrix_of_lt_idx z hij, ← qBinomialInt_def]

private lemma isChain_finRange (n : ℕ) : (List.finRange n).IsChain (· ≠ ·) := by
  rw [List.isChain_iff_getElem]; intro i hi h; have hv := congrArg Fin.val h; simp at hv

private noncomputable def polyCompRingHom {R : Type*} [CommSemiring R]
    (q : Polynomial R) : Polynomial R →+* Polynomial R where
  toFun p := p.comp q; map_one' := Polynomial.one_comp; map_mul' a b := Polynomial.mul_comp a b q
  map_zero' := Polynomial.zero_comp; map_add' _ _ := Polynomial.add_comp

private lemma inv_parikhMatrixInt_map_comp (z u : List α) (r : ℕ) :
    (((parikhMatrixInt z u).map fun p ↦ p.comp (Polynomial.X ^ r)))⁻¹ =
      ((parikhMatrixInt z u)⁻¹).map fun p ↦ p.comp (Polynomial.X ^ r) := by
  let φ := polyCompRingHom (Polynomial.X ^ r : Polynomial ℤ)
  change ((parikhMatrixInt z u).map φ)⁻¹ = ((parikhMatrixInt z u)⁻¹).map φ
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, parikhMatrixInt_mul_inv, Matrix.map_one φ (map_zero φ) (map_one φ)]

private noncomputable def tUnit (m : ℤ) : (LaurentPolynomial ℤ)ˣ where
  val := LaurentPolynomial.T m; inv := LaurentPolynomial.T (-m)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private lemma tUnit_zpow_val (m n : ℤ) :
    ((tUnit m ^ n : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (m * n) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    change LaurentPolynomial.T (m * k) * LaurentPolynomial.T m = _
    rw [← LaurentPolynomial.T_add]; congr 1; ring
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    change LaurentPolynomial.T (m * (-k : ℤ)) * LaurentPolynomial.T (-m) = _
    rw [← LaurentPolynomial.T_add]; congr 1; ring

private noncomputable def scaleLaurent (r : ℕ) : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C (tUnit (r : ℤ))

private lemma scaleLaurent_T (r : ℕ) (n : ℤ) :
    scaleLaurent r (LaurentPolynomial.T n) = LaurentPolynomial.T ((r : ℤ) * n) := by
  rw [scaleLaurent, LaurentPolynomial.eval₂_T, tUnit_zpow_val]

private lemma scaleLaurent_toLaurent (r : ℕ) (p : Polynomial ℤ) :
    scaleLaurent r (Polynomial.toLaurent p) = Polynomial.toLaurent (p.comp (.X ^ r)) := by
  have hhom : (scaleLaurent r).comp Polynomial.toLaurent =
      Polynomial.toLaurent.comp (polyCompRingHom (Polynomial.X ^ r)) := by
    apply Polynomial.ringHom_ext'
    · ext a; simp [scaleLaurent, polyCompRingHom]
    · simp [scaleLaurent, polyCompRingHom, Polynomial.toLaurent_X_pow, tUnit]
  exact congrArg (fun f : Polynomial ℤ →+* LaurentPolynomial ℤ ↦ f p) hhom

private lemma scaleLaurent_invEval (r : ℕ) (p : Polynomial ℤ) :
    scaleLaurent r (p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1))) =
      (p.comp (Polynomial.X ^ r)).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) := by
  let invHom : Polynomial ℤ →+* LaurentPolynomial ℤ :=
    Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))
  have hhom : (scaleLaurent r).comp invHom = invHom.comp (polyCompRingHom (.X ^ r)) := by
    apply Polynomial.ringHom_ext'
    · ext a; simp [scaleLaurent, invHom, polyCompRingHom]
    · simp only [RingHom.comp_apply, invHom, Polynomial.coe_eval₂RingHom, polyCompRingHom,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Polynomial.X_comp, Polynomial.eval₂_X,
        scaleLaurent_T, mul_neg_one, Polynomial.eval₂_X_pow, LaurentPolynomial.T_pow]
  simpa only [RingHom.comp_apply, invHom, Polynomial.coe_eval₂RingHom, polyCompRingHom,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] using
    congrArg (fun f : Polynomial ℤ →+* LaurentPolynomial ℤ ↦ f p) hhom

/-- First Hadamard identity expressing $\mathcal{P}_z(u)(q^r)$ via Eğecioğlu's matrix
$\mathcal{E}_{|z|}(\sigma_z(u))$ when adjacent letters of $z$ are distinct and every letter of
$z$ and of $u$ occurs $r$ times in $z$:
$C(q^{r-1}) \odot \mathcal{E}_{|z|}(\sigma_z(u)) = Z \odot \mathcal{P}_z(u)(q^r)$. -/
theorem cor_new_expression_fst {z u : List α} {r : ℕ}
    (hz : z.IsChain (· ≠ ·)) (hr_z : ∀ a ∈ z, z.count a = r) (hr_u : ∀ a ∈ u, z.count a = r) :
    ((qWeightMatrix (Polynomial.X : Polynomial ℕ) z.length).map
        fun p ↦ p.comp (Polynomial.X ^ (r - 1))) ⊙
      (egeciogluMatrix z.length (sigmaZWord z u)).reindex
        (finCongr (by simp)) (finCongr (by simp)) =
      zSliceMonomialMatrix z ⊙ ((parikhMatrix z u).map fun p ↦ p.comp (Polynomial.X ^ r)) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.hadamard_apply, Matrix.hadamard_apply, Matrix.map_apply, Matrix.map_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  let i' : Fin ((List.finRange z.length).length + 1) := (finCongr (by simp)).symm i
  let j' : Fin ((List.finRange z.length).length + 1) := (finCongr (by simp)).symm j
  have hi' : (i' : ℕ) = (i : ℕ) := rfl; have hj' : (j' : ℕ) = (j : ℕ) := rfl
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hij_nat : (i : ℕ) < (j : ℕ) := hij
    have hj_le : (j : ℕ) ≤ z.length := Nat.lt_succ_iff.mp j.isLt
    have hr_pos : 1 ≤ r := by
      have hz0 : z[0]'(by omega) ∈ z := List.getElem_mem (by omega)
      rw [← hr_z _ hz0]; exact List.count_pos_iff.mpr hz0
    have hij' : i' < j' := Fin.lt_def.mpr (by rw [hi', hj']; exact hij_nat)
    let len := (j : ℕ) - (i : ℕ); let s := triNat (len - 1)
    have hqW : qWeightMatrix (Polynomial.X : Polynomial ℕ) z.length i j = Polynomial.X ^ s := by
      simp [qWeightMatrix_apply, not_lt.mpr hij.le, hij.ne, s, len]
    rw [hqW, egeciogluMatrix_apply_of_lt _ _ hij', hi', hj', zSliceMonomialMatrix_of_lt_idx z hij,
      parikhMatrix_apply_of_lt z u hij,
      eq_extraProperty1 hz hr_z hr_u (i := (i : ℕ)) (len := len) (by dsimp [len]; omega)]
    simp only [Polynomial.pow_comp, Polynomial.X_comp, Polynomial.mul_comp, ← pow_mul]
    have hexp : (r - 1) * s + s = r * s := by
      calc (r - 1) * s + s = ((r - 1) + 1) * s := by ring
        _ = r * s := by rw [Nat.sub_add_cancel hr_pos]
    change Polynomial.X ^ ((r - 1) * s) * (Polynomial.X ^ s * _) =
      _ * (Polynomial.X ^ (r * s) * _)
    rw [← mul_assoc, ← pow_add, hexp]; ring
  · simp [egeciogluMatrix_def, parikhMatrix_def, parikhMatrixOver_apply_diag]
  · simp [hij]

/-- Finite-alphabet specialization of `cor_new_expression_fst`: when $|z|_a = r$ for every
$a \in \alpha$ on a finite alphabet $\alpha$, $|z| = |\alpha| \cdot r$ and the first Hadamard
identity holds for every word $u$. -/
theorem cor_new_expression_fst_fintype [Fintype α] {z u : List α} {r : ℕ}
    (hz : z.IsChain (· ≠ ·)) (hr : ∀ a : α, z.count a = r) :
    z.length = Fintype.card α * r ∧
      ((qWeightMatrix (Polynomial.X : Polynomial ℕ) z.length).map
          fun p ↦ p.comp (Polynomial.X ^ (r - 1))) ⊙
        (egeciogluMatrix z.length (sigmaZWord z u)).reindex
          (finCongr (by simp)) (finCongr (by simp)) =
        zSliceMonomialMatrix z ⊙ ((parikhMatrix z u).map fun p ↦ p.comp (Polynomial.X ^ r)) :=
  ⟨length_eq_card_mul_of_count_eq hr, cor_new_expression_fst hz (fun a _ ↦ hr a) (fun a _ ↦ hr a)⟩

/-- Second Hadamard identity expressing $(\mathcal{P}_z(u)(q^r))^{-1}$ via
$\mathcal{E}_{|z|}(\sigma_z(u))^{-1}$ when adjacent letters of $z$ are distinct and every letter
of $z$ and of $u$ occurs $r$ times in $z$:
$C(q^{r-1}) \odot \mathcal{E}_{|z|}(\sigma_z(u))^{-1} = Z \odot (\mathcal{P}_z(u)(q^r))^{-1}$. -/
theorem cor_new_expression_snd {z u : List α} {r : ℕ}
    (hz : z.IsChain (· ≠ ·)) (hr_z : ∀ a ∈ z, z.count a = r) (hr_u : ∀ a ∈ u, z.count a = r) :
    ((qWeightMatrix (Polynomial.X : Polynomial ℤ) z.length).map
        fun p ↦ p.comp (Polynomial.X ^ (r - 1))) ⊙
      ((egeciogluMatrixInt z.length (sigmaZWord z u))⁻¹).reindex
        (finCongr (by simp)) (finCongr (by simp)) =
      zSliceMonomialMatrixInt z ⊙
        (((parikhMatrixInt z u).map fun p ↦ p.comp (Polynomial.X ^ r)))⁻¹ := by
  rw [inv_parikhMatrixInt_map_comp]; refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.hadamard_apply, Matrix.hadamard_apply, Matrix.map_apply, Matrix.map_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  let i' : Fin ((List.finRange z.length).length + 1) := (finCongr (by simp)).symm i
  let j' : Fin ((List.finRange z.length).length + 1) := (finCongr (by simp)).symm j
  have hi' : (i' : ℕ) = (i : ℕ) := rfl; have hj' : (j' : ℕ) = (j : ℕ) := rfl
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hij_nat : (i : ℕ) < (j : ℕ) := hij
    have hj_le : (j : ℕ) ≤ z.length := Nat.lt_succ_iff.mp j.isLt
    have hr_pos : 1 ≤ r := by
      have hz0 : z[0]'(by omega) ∈ z := List.getElem_mem (by omega)
      rw [← hr_z _ hz0]; exact List.count_pos_iff.mpr hz0
    have hij' : i' < j' := Fin.lt_def.mpr (by rw [hi', hj']; exact hij_nat)
    let len := (j : ℕ) - (i : ℕ); let s := triNat (len - 1); let w := sigmaZWord z u
    let v := (z.drop (i : ℕ)).take len; let I := ((List.finRange z.length).drop (i : ℕ)).take len
    have hilen : (i : ℕ) + len ≤ z.length := by dsimp [len]; omega
    have hw_len : w.length = r * u.length := length_sigmaZWord_of_uniform hr_u
    have hqW : qWeightMatrix (Polynomial.X : Polynomial ℤ) z.length i j = Polynomial.X ^ s := by
      simp [qWeightMatrix_apply, not_lt.mpr hij.le, hij.ne, s, len]
    apply toLaurent_inj
    change Polynomial.toLaurent ((qWeightMatrix (Polynomial.X : Polynomial ℤ) z.length i j).comp
        (Polynomial.X ^ (r - 1)) * (egeciogluMatrixInt z.length w)⁻¹ i' j') =
      Polynomial.toLaurent (zSliceMonomialMatrixInt z i j *
        ((parikhMatrixInt z u)⁻¹ i j).comp (Polynomial.X ^ r))
    rw [hqW, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, egeciogluMatrixInt_def,
      zSliceMonomialMatrixInt_of_lt_idx z hij, map_mul, map_mul, Polynomial.toLaurent_X_pow,
      toLaurent_inv_parikhMatrixInt_apply_of_lt (isChain_finRange z.length) w hij',
      ← scaleLaurent_toLaurent r ((parikhMatrixInt z u)⁻¹ i j),
      toLaurent_inv_parikhMatrixInt_apply_of_lt hz u hij,
      parikhMatrixInt_apply_of_lt (List.finRange z.length) w.reverse hij',
      parikhMatrixInt_apply_of_lt z u.reverse hij]
    simp only [hi', hj', hw_len]
    have hlen_int : ((j : ℤ) - (i : ℤ)) = (len : ℤ) := by dsimp [len]; omega
    have heval_pow : ∀ p : Polynomial ℤ,
        (Polynomial.X ^ s * p).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) =
          LaurentPolynomial.T (-(s : ℤ)) *
            p.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) := fun p ↦ by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, LaurentPolynomial.T_pow, mul_neg_one]
    change _ = Polynomial.toLaurent (qBinomialInt (sigmaZWord z v) I) *
        scaleLaurent r (_ * (Polynomial.X ^ s * qBinomialInt u.reverse v).eval₂
          LaurentPolynomial.C (LaurentPolynomial.T (-1)))
    rw [heval_pow (qBinomialInt w.reverse I), heval_pow (qBinomialInt u.reverse v), map_mul,
      map_mul, map_mul, map_pow, map_neg, map_one, scaleLaurent_T, scaleLaurent_T,
      scaleLaurent_invEval, hlen_int]
    have hextra2_eval :
        (qBinomialInt w.reverse I).eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) =
          qBinomialInvEval (sigmaZWord z v).reverse I.reverse *
            ((qBinomialInt u.reverse v).comp (Polynomial.X ^ r)).eval₂
              LaurentPolynomial.C (LaurentPolynomial.T (-1)) := by
      have h2 := congrArg (Polynomial.map (Nat.castRingHom ℤ))
        (eq_extraProperty2 hz hr_z hr_u hilen)
      have hcm : ((qBinomial u.reverse v).comp (Polynomial.X ^ r)).map (Nat.castRingHom ℤ) =
          (qBinomialInt u.reverse v).comp (Polynomial.X ^ r) := by
        rw [qBinomialInt_def, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]
      have hint : qBinomialInt w.reverse I = qBinomialInt (sigmaZWord z v).reverse I.reverse *
          (qBinomialInt u.reverse v).comp (Polynomial.X ^ r) := by
        simpa only [Polynomial.map_mul, ← qBinomialInt_def, hcm, w, v, I] using h2
      rw [hint, Polynomial.eval₂_mul, ← qBinomialInvEval_def]
    have hrev_Z : qBinomialInvEval (sigmaZWord z v).reverse I.reverse =
        LaurentPolynomial.T (-(((r : ℤ) - 1) * (len : ℤ) ^ 2)) *
          Polynomial.toLaurent (qBinomialInt (sigmaZWord z v) I) := by
      have href := toLaurent_qBinomialInt_eq_mul_invEval_reverse (sigmaZWord z v) I
      have hv_Z_len : (sigmaZWord z v).length = r * len := by
        rw [length_sigmaZWord_of_uniform (r := r) fun b hb ↦
          hr_z b (List.mem_of_mem_drop (List.mem_of_mem_take hb))]
        simp [List.length_take, List.length_drop]; omega
      rw [finRange_drop_take_length hilen, hv_Z_len,
        show (len : ℤ) * (((r * len : ℕ) : ℤ) - (len : ℤ)) = ((r : ℤ) - 1) * (len : ℤ) ^ 2 by
          push_cast; ring] at href
      rw [← href, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
        LaurentPolynomial.T_zero, one_mul]
    rw [hextra2_eval, hrev_Z]
    have hT_eq : (LaurentPolynomial.T ((((r - 1) * s : ℕ) : ℤ)) : LaurentPolynomial ℤ) *
          LaurentPolynomial.T ((len : ℤ) * (((r * u.length : ℕ) : ℤ) - 1)) *
          LaurentPolynomial.T (-(s : ℤ)) *
          LaurentPolynomial.T (-(((r : ℤ) - 1) * (len : ℤ) ^ 2)) =
        LaurentPolynomial.T ((r : ℤ) * ((len : ℤ) * ((u.length : ℤ) - 1))) *
          LaurentPolynomial.T ((r : ℤ) * -(s : ℤ)) := by
      rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
        ← LaurentPolynomial.T_add]; congr 1
      have htri : (2 * (s : ℤ) + (len : ℤ)) = (len : ℤ) ^ 2 := by
        exact_mod_cast two_mul_triNat_sub_one_add len
      push_cast; rw [Nat.cast_sub hr_pos, ← htri]; ring
    let Sgn : LaurentPolynomial ℤ := (-1 : LaurentPolynomial ℤ) ^ ((i : ℕ) + (j : ℕ))
    let Zv : LaurentPolynomial ℤ := Polynomial.toLaurent (qBinomialInt (sigmaZWord z v) I)
    let Bu : LaurentPolynomial ℤ := ((qBinomialInt u.reverse v).comp (Polynomial.X ^ r)).eval₂
      LaurentPolynomial.C (LaurentPolynomial.T (-1))
    let TL : LaurentPolynomial ℤ := LaurentPolynomial.T ((((r - 1) * s : ℕ) : ℤ)) *
      LaurentPolynomial.T ((len : ℤ) * (((r * u.length : ℕ) : ℤ) - 1)) *
      LaurentPolynomial.T (-(s : ℤ)) * LaurentPolynomial.T (-(((r : ℤ) - 1) * (len : ℤ) ^ 2))
    let TR : LaurentPolynomial ℤ :=
      LaurentPolynomial.T ((r : ℤ) * ((len : ℤ) * ((u.length : ℤ) - 1))) *
        LaurentPolynomial.T ((r : ℤ) * -(s : ℤ))
    calc (LaurentPolynomial.T ((((r - 1) * s : ℕ) : ℤ)) : LaurentPolynomial ℤ) *
          (Sgn * LaurentPolynomial.T ((len : ℤ) * (((r * u.length : ℕ) : ℤ) - 1)) *
            (LaurentPolynomial.T (-(s : ℤ)) *
              (LaurentPolynomial.T (-(((r : ℤ) - 1) * (len : ℤ) ^ 2)) * Zv * Bu)))
        = TL * (Zv * Sgn * Bu) := by dsimp [TL]; ring
      _ = TR * (Zv * Sgn * Bu) := by rw [show TL = TR from hT_eq]
      _ = Zv * (Sgn * LaurentPolynomial.T ((r : ℤ) * ((len : ℤ) * ((u.length : ℤ) - 1))) *
            (LaurentPolynomial.T ((r : ℤ) * -(s : ℤ)) * Bu)) := by dsimp [TR]; ring
  · change (qWeightMatrix (Polynomial.X : Polynomial ℤ) z.length i i).comp
        (Polynomial.X ^ (r - 1)) * (egeciogluMatrixInt z.length (sigmaZWord z u))⁻¹ i' i' =
      zSliceMonomialMatrixInt z i i * ((parikhMatrixInt z u)⁻¹ i i).comp (Polynomial.X ^ r)
    simp [egeciogluMatrixInt_def, inv_parikhMatrixInt_apply_diag (isChain_finRange z.length),
      inv_parikhMatrixInt_apply_diag hz]
  · simp [hij]

/-- Finite-alphabet specialization of `cor_new_expression_snd`: when $|z|_a = r$ for every
$a \in \alpha$ on a finite alphabet $\alpha$, $|z| = |\alpha| \cdot r$ and the second Hadamard
identity for inverses holds for every word $u$. -/
theorem cor_new_expression_snd_fintype [Fintype α] {z u : List α} {r : ℕ}
    (hz : z.IsChain (· ≠ ·)) (hr : ∀ a : α, z.count a = r) :
    z.length = Fintype.card α * r ∧
      ((qWeightMatrix (Polynomial.X : Polynomial ℤ) z.length).map
          fun p ↦ p.comp (Polynomial.X ^ (r - 1))) ⊙
        ((egeciogluMatrixInt z.length (sigmaZWord z u))⁻¹).reindex
          (finCongr (by simp)) (finCongr (by simp)) =
        zSliceMonomialMatrixInt z ⊙
          (((parikhMatrixInt z u).map fun p ↦ p.comp (Polynomial.X ^ r)))⁻¹ :=
  ⟨length_eq_card_mul_of_count_eq hr, cor_new_expression_snd hz (fun a _ ↦ hr a) (fun a _ ↦ hr a)⟩

end NewExpression

/-! ### Worked $7 \times 7$ benchmark example -/

section BenchmarkExample

private abbrev benchZ : List ℕ := [1, 2, 1, 3, 2, 3]
private abbrev benchU : List ℕ := [1, 1, 2, 1, 3, 2, 3]
private lemma benchZ_isChain : benchZ.IsChain (· ≠ ·) := by decide
private lemma benchZ_count : ∀ a ∈ benchZ, benchZ.count a = 2 := by decide
private lemma benchU_count : ∀ a ∈ benchU, benchZ.count a = 2 := by decide
private lemma benchZ_single_qBinomial (k : Fin 6) :
    qBinomial (sigmaZ benchZ benchZ[(k : ℕ)]) [k] =
      Polynomial.X ^ (if (k : ℕ) = 0 ∨ (k : ℕ) = 1 ∨ (k : ℕ) = 3 then 1 else 0) := by
  have hs : ∀ i : Fin 6, (sigmaZ benchZ benchZ[(i : ℕ)]).map Fin.val =
      match (i : ℕ) with | 0 | 2 => [0, 2] | 1 | 4 => [1, 4] | _ => [3, 5] := by decide
  rw [← qBinomial_map Fin.val_injective, hs k]; fin_cases k <;> simp [qBinomial_cons_cons]
private def benchZExp : ℕ → ℕ → ℕ
  | _, 0 => 0
  | i, m + 1 => m + (if i = 0 ∨ i = 1 ∨ i = 3 then 1 else 0) + benchZExp (i + 1) m

private lemma qBinomial_benchZ_slice {i len : ℕ} (him : i + len ≤ benchZ.length) :
    qBinomial (sigmaZWord benchZ ((benchZ.drop i).take len))
        (((List.finRange benchZ.length).drop i).take len) = Polynomial.X ^ benchZExp i len := by
  have hz_len : benchZ.length = 6 := rfl; rw [sigmaZWord_def]; induction len generalizing i with
  | zero => simp [benchZExp]
  | succ m ih =>
    have h1 := qBinomial_flatMap_psi_slice_succ benchZ_isChain (fun _ _ ↦ mem_sigmaZ) him
    have hlen : (((benchZ.drop (i + 1)).take m).flatMap (sigmaZ benchZ)).length = 2 * m := by
      rw [length_flatMap_eq_mul_of_mem (r := 2) fun b hb ↦ by
        rw [length_sigmaZ]; exact benchZ_count b (List.mem_of_mem_drop (List.mem_of_mem_take hb))]
      simp [List.length_take, List.length_drop]; omega
    rw [h1, hlen, show 2 * m - m = m by omega, benchZ_single_qBinomial ⟨i, by omega⟩,
      ih (by omega), benchZExp, pow_add, pow_add]
/-- Concrete evaluation of $\sigma_z(z)$ and $\sigma_z(u)$ for $z = [1, 2, 1, 3, 2, 3]$ and
$u = [1, 1, 2, 1, 3, 2, 3]$. -/
theorem sigmaZWord_example_z_u :
    (sigmaZWord ([1, 2, 1, 3, 2, 3] : List ℕ) ([1, 2, 1, 3, 2, 3] : List ℕ)).map (·.val) =
        [0, 2, 1, 4, 0, 2, 3, 5, 1, 4, 3, 5] ∧
      (sigmaZWord ([1, 2, 1, 3, 2, 3] : List ℕ) ([1, 2, 1, 3, 2, 3] : List ℕ)).map
          (fun k ↦ k.val + 1) = [1, 3, 2, 5, 1, 3, 4, 6, 2, 5, 4, 6] ∧
      (sigmaZWord ([1, 2, 1, 3, 2, 3] : List ℕ) ([1, 1, 2, 1, 3, 2, 3] : List ℕ)).map (·.val) =
        [0, 2, 0, 2, 1, 4, 0, 2, 3, 5, 1, 4, 3, 5] := by decide
/-- Explicit $7 \times 7$ computation of `zSliceMonomialMatrix` ($Z$) for
$z = [1, 2, 1, 3, 2, 3]$. -/
theorem zSliceMonomialMatrix_example :
    zSliceMonomialMatrix ([1, 2, 1, 3, 2, 3] : List ℕ) =
      Matrix.of fun i j : Fin 7 ↦ match (i : ℕ), (j : ℕ) with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => 1
        | 0, 1 => Polynomial.X | 0, 2 => Polynomial.X ^ 3 | 0, 3 => Polynomial.X ^ 5
        | 0, 4 => Polynomial.X ^ 9 | 0, 5 => Polynomial.X ^ 13 | 0, 6 => Polynomial.X ^ 18
        | 1, 2 => Polynomial.X | 1, 3 => Polynomial.X ^ 2 | 1, 4 => Polynomial.X ^ 5
        | 1, 5 => Polynomial.X ^ 8 | 1, 6 => Polynomial.X ^ 12 | 2, 3 => 1
        | 2, 4 => Polynomial.X ^ 2 | 2, 5 => Polynomial.X ^ 4 | 2, 6 => Polynomial.X ^ 7
        | 3, 4 => Polynomial.X | 3, 5 => Polynomial.X ^ 2 | 3, 6 => Polynomial.X ^ 4
        | 4, 5 => 1 | 4, 6 => Polynomial.X | 5, 6 => 1 | _, _ => 0 := by
  refine Matrix.ext fun i j ↦ ?_; rcases lt_trichotomy i j with hij | rfl | hij
  · have hj_le : (j : ℕ) ≤ 6 := Nat.lt_succ_iff.mp j.isLt; have hij_nat : (i : ℕ) < (j : ℕ) := hij
    rw [zSliceMonomialMatrix_of_lt_idx _ hij, qBinomial_benchZ_slice (by simp [benchZ]; omega)]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [benchZExp]
  · rw [zSliceMonomialMatrix_diag]; fin_cases i <;> rfl
  · rw [zSliceMonomialMatrix_of_lt _ hij]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl

/-- Explicit $7 \times 7$ computation of the weight matrix $C = W_q$ of size $7 \times 7$. -/
theorem qWeightMatrix_example_six :
    qWeightMatrix (Polynomial.X : Polynomial ℕ) 6 =
      Matrix.of fun i j : Fin 7 ↦ match (i : ℕ), (j : ℕ) with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6
        | 0, 1 | 1, 2 | 2, 3 | 3, 4 | 4, 5 | 5, 6 => 1
        | 0, 2 | 1, 3 | 2, 4 | 3, 5 | 4, 6 => Polynomial.X
        | 0, 3 | 1, 4 | 2, 5 | 3, 6 => Polynomial.X ^ 3 | 0, 4 | 1, 5 | 2, 6 => Polynomial.X ^ 6
        | 0, 5 | 1, 6 => Polynomial.X ^ 10 | 0, 6 => Polynomial.X ^ 15 | _, _ => 0 := by
  refine Matrix.ext fun i j ↦ ?_; rw [qWeightMatrix_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [triNat_def]

/-- Explicit $7 \times 7$ computation of $\mathcal{P}_z(u)$ for $z = [1, 2, 1, 3, 2, 3]$ and
$u = [1, 1, 2, 1, 3, 2, 3]$. -/
theorem parikhMatrix_example_new_expression :
    parikhMatrix ([1, 2, 1, 3, 2, 3] : List ℕ) ([1, 1, 2, 1, 3, 2, 3] : List ℕ) =
      Matrix.of fun i j : Fin 7 ↦ match (i : ℕ), (j : ℕ) with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => 1
        | 0, 1 | 2, 3 => Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 3
        | 0, 2 => Polynomial.X ^ 10 + Polynomial.X ^ 9 + Polynomial.X ^ 7 +
            Polynomial.X ^ 6 + Polynomial.X ^ 4
        | 0, 3 => Polynomial.X ^ 13 + Polynomial.X ^ 12 | 1, 3 => Polynomial.X ^ 7
        | 0, 5 | 0, 6 => Polynomial.X ^ 16 + Polynomial.X ^ 15
        | 0, 4 => Polynomial.X ^ 15 + Polynomial.X ^ 14 + Polynomial.X ^ 13 + Polynomial.X ^ 12
        | 1, 2 | 4, 5 => Polynomial.X ^ 4 + Polynomial.X
        | 1, 4 => Polynomial.X ^ 9 + Polynomial.X ^ 7 | 1, 5 | 1, 6 => Polynomial.X ^ 10
        | 2, 4 => Polynomial.X ^ 8 + Polynomial.X ^ 7 + Polynomial.X ^ 6 +
            2 * Polynomial.X ^ 5 + Polynomial.X ^ 3
        | 2, 5 | 2, 6 => Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 6
        | 3, 4 | 5, 6 => Polynomial.X ^ 2 + 1 | 3, 5 | 3, 6 => Polynomial.X ^ 3
        | 4, 6 => Polynomial.X ^ 6 + Polynomial.X ^ 4 + Polynomial.X | _, _ => 0 := by
  refine Matrix.ext fun i j ↦ ?_; rcases lt_trichotomy i j with hij | rfl | hij
  · rw [parikhMatrix_apply_of_lt _ _ hij]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
      (simp only [Nat.reduceSub, Nat.reduceAdd, List.drop_zero, List.drop_succ_cons,
         List.take_zero, List.take_succ_cons, triNat_def, Nat.mul_one, Nat.reduceMul,
         Nat.reduceDiv, pow_zero, one_mul, qBinomial_cons_cons, qBinomial_nil_right,
         qBinomial_nil_cons]; norm_num [qBinomial_cons_cons]; first | done | ring)
  · rw [parikhMatrix_def, parikhMatrixOver_apply_diag]; fin_cases i <;> rfl
  · rw [parikhMatrix_def, parikhMatrixOver_apply_of_lt _ _ _ hij]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl

/-- Instantiation of both Hadamard identities (`r = 2`) on the benchmark pair
$z = [1, 2, 1, 3, 2, 3]$ and $u = [1, 1, 2, 1, 3, 2, 3]$:
$C(q) \odot \mathcal{E}_6(\sigma_z(u)) = Z \odot \mathcal{P}_z(u)(q^2)$ and
$C(q) \odot \mathcal{E}_6(\sigma_z(u))^{-1} = Z \odot (\mathcal{P}_z(u)(q^2))^{-1}$. -/
theorem cor_new_expression_example :
    qWeightMatrix (Polynomial.X : Polynomial ℕ) 6 ⊙
        egeciogluMatrix 6
          (sigmaZWord ([1, 2, 1, 3, 2, 3] : List ℕ) ([1, 1, 2, 1, 3, 2, 3] : List ℕ)) =
      zSliceMonomialMatrix ([1, 2, 1, 3, 2, 3] : List ℕ) ⊙
        ((parikhMatrix ([1, 2, 1, 3, 2, 3] : List ℕ) ([1, 1, 2, 1, 3, 2, 3] : List ℕ)).map
          fun p ↦ p.comp (Polynomial.X ^ 2)) ∧
    qWeightMatrix (Polynomial.X : Polynomial ℤ) 6 ⊙
        (egeciogluMatrixInt 6
          (sigmaZWord ([1, 2, 1, 3, 2, 3] : List ℕ) ([1, 1, 2, 1, 3, 2, 3] : List ℕ)))⁻¹ =
      zSliceMonomialMatrixInt ([1, 2, 1, 3, 2, 3] : List ℕ) ⊙
        (((parikhMatrixInt ([1, 2, 1, 3, 2, 3] : List ℕ) ([1, 1, 2, 1, 3, 2, 3] : List ℕ)).map
          fun p ↦ p.comp (Polynomial.X ^ 2)))⁻¹ := by
  have hfin (k : Fin (benchZ.length + 1)) :
      (finCongr (by simp : (List.finRange benchZ.length).length + 1 =
        benchZ.length + 1)).symm k = k := Fin.ext rfl
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · have h1 := congrArg (fun M ↦ M ⟨i, i.isLt⟩ ⟨j, j.isLt⟩)
      (cor_new_expression_fst benchZ_isChain benchZ_count benchU_count)
    simp only [Matrix.hadamard_apply, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Nat.reduceSub, pow_one, Polynomial.comp_X, hfin] at h1; exact h1
  · have h2 := congrArg (fun M ↦ M ⟨i, i.isLt⟩ ⟨j, j.isLt⟩)
      (cor_new_expression_snd benchZ_isChain benchZ_count benchU_count)
    simp only [Matrix.hadamard_apply, Matrix.map_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Nat.reduceSub, pow_one, Polynomial.comp_X, hfin] at h2; exact h2

/-- Explicit $7 \times 7$ computation of Eğecioğlu's matrix $\mathcal{E}_6(\sigma_z(u))$ for
$z = [1, 2, 1, 3, 2, 3]$ and $u = [1, 1, 2, 1, 3, 2, 3]$. -/
theorem egeciogluMatrix_example_new_expression :
    egeciogluMatrix 6
        (sigmaZWord ([1, 2, 1, 3, 2, 3] : List ℕ) ([1, 1, 2, 1, 3, 2, 3] : List ℕ)) =
      Matrix.of fun i j : Fin 7 ↦ match (i : ℕ), (j : ℕ) with
        | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 | 6, 6 => 1
        | 0, 1 => Polynomial.X ^ 13 + Polynomial.X ^ 11 + Polynomial.X ^ 7
        | 0, 2 => Polynomial.X ^ 22 + Polynomial.X ^ 20 + Polynomial.X ^ 16 +
            Polynomial.X ^ 14 + Polynomial.X ^ 10
        | 0, 3 => Polynomial.X ^ 28 + Polynomial.X ^ 26 | 1, 3 => Polynomial.X ^ 15
        | 0, 5 | 0, 6 => Polynomial.X ^ 35 + Polynomial.X ^ 33
        | 0, 4 => Polynomial.X ^ 33 + Polynomial.X ^ 31 + Polynomial.X ^ 29 + Polynomial.X ^ 27
        | 1, 2 => Polynomial.X ^ 9 + Polynomial.X ^ 3
        | 1, 4 => Polynomial.X ^ 20 + Polynomial.X ^ 16 | 1, 5 | 1, 6 => Polynomial.X ^ 22
        | 2, 3 => Polynomial.X ^ 12 + Polynomial.X ^ 10 + Polynomial.X ^ 6
        | 2, 4 => Polynomial.X ^ 17 + Polynomial.X ^ 15 + Polynomial.X ^ 13 +
            2 * Polynomial.X ^ 11 + Polynomial.X ^ 7
        | 2, 5 | 2, 6 => Polynomial.X ^ 19 + Polynomial.X ^ 17 + Polynomial.X ^ 13
        | 3, 4 => Polynomial.X ^ 5 + Polynomial.X | 3, 5 | 3, 6 => Polynomial.X ^ 7
        | 4, 5 => Polynomial.X ^ 8 + Polynomial.X ^ 2 | 5, 6 => Polynomial.X ^ 4 + 1
        | 4, 6 => Polynomial.X ^ 12 + Polynomial.X ^ 8 + Polynomial.X ^ 2 | _, _ => 0 := by
  refine Matrix.ext fun i j ↦ ?_; rcases lt_trichotomy i j with hij | rfl | hij
  · let i7 : Fin 7 := ⟨(i : ℕ), i.isLt⟩; let j7 : Fin 7 := ⟨(j : ℕ), j.isLt⟩
    have hij7 : i7 < j7 := hij
    have hqW : qWeightMatrix (Polynomial.X : Polynomial ℕ) 6 i7 j7 =
        Polynomial.X ^ triNat ((j : ℕ) - (i : ℕ) - 1) := by
      simp [qWeightMatrix_apply, not_lt.mpr hij7.le, hij7.ne, i7, j7]
    apply mul_left_cancel₀ (a := qWeightMatrix (Polynomial.X : Polynomial ℕ) 6 i7 j7)
      (by rw [hqW]; exact pow_ne_zero _ Polynomial.X_ne_zero)
    have hhad := congrArg (fun M : Matrix (Fin 7) (Fin 7) (Polynomial ℕ) ↦ M i7 j7)
      cor_new_expression_example.1
    simp only [Matrix.hadamard_apply, Matrix.map_apply] at hhad
    change qWeightMatrix Polynomial.X 6 i7 j7 * egeciogluMatrix 6 (sigmaZWord benchZ benchU) i j =
      _ at hhad
    have hrhs (f : Fin 7 → Fin 7 → Polynomial ℕ) :
        (Matrix.of f : Matrix (Fin 7) (Fin 7) (Polynomial ℕ)) i7 j7 = f i7 j7 := by rfl
    rw [hhad, zSliceMonomialMatrix_example, parikhMatrix_example_new_expression, hqW]
    change _ = Polynomial.X ^ triNat ((j : ℕ) - (i : ℕ) - 1) * (Matrix.of _ : Matrix _ _ _) i7 j7
    rw [hrhs]; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
      (dsimp [i7, j7]; simp only [triNat_def, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv];
       (repeat rw [two_mul]);
       (repeat rw [Polynomial.add_comp]); (repeat rw [Polynomial.pow_comp]);
       (repeat rw [Polynomial.X_comp]); (repeat rw [Polynomial.one_comp]);
       (repeat rw [← pow_mul]); ring)
  · rw [egeciogluMatrix_def, parikhMatrix_def, parikhMatrixOver_apply_diag]; fin_cases i <;> rfl
  · rw [egeciogluMatrix_def, parikhMatrix_def, parikhMatrixOver_apply_of_lt _ _ _ hij]
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
end BenchmarkExample

end Papers.arxiv_2402_05657
