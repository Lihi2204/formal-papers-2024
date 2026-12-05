module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Dhar, "Classification of Certain
   Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy", arXiv:2406.17833,
   https://arxiv.org/abs/2406.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17833.DimTwo
public import Papers.arxiv_2406_17833.CodimOne
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Conjugacy Classification of 2-Dimensional Standard Regular Subalgebras

This module completes the $\mathrm{SL}(n, \mathbb C)$-conjugacy classification of all
2-dimensional standard regular upper-triangular Lie subalgebras of $\mathfrak{sl}(n, \mathbb C)$
from Section 4.3 of `arXiv:2406.17833`.

Building on the enumeration of all 2-dimensional standard regular subalgebras into the 9 families
$A_1, A_2, A_3, B_1, B_2, B_3, B_4, C_1, C_2$ and the nilpotent-dimension separation between the
$A$-, $B$-, and $C$-types proved in `Papers.arxiv_2406_17833.DimTwo`, we:

1. compute exact column and row action ranks `(colRank, rowRank)` for all 9 families;
2. construct explicit signed-permutation matrices `signedPermSL σ` showing that each of the 9
   families forms a single $\mathrm{SL}(n, \mathbb C)$-conjugacy class;
3. separate the subfamilies within each type (`A_i`, `B_i`, `C_i`) using `(colRank, rowRank)`;
4. assemble the complete classification theorem showing that for $n \ge 4$ there are exactly 9
   distinct nonempty $\mathrm{SL}(n, \mathbb C)$-conjugacy classes of 2-dimensional standard
   regular subalgebras of $\mathfrak{sl}(n, \mathbb C)$.

## Main declarations

* `colRank_of_mem_classA1`–`rowRank_of_mem_classC2`: exact `(colRank, rowRank)` values for all 9
  families:
  `A1: (2, 2)`, `A2: (1, 2)`, `A3: (2, 1)`, `B1: (3, 3)`, `B2: (2, 3)`, `B3: (2, 2)`,
  `B4: (3, 2)`, `C1: (4, 4)`, `C2: (3, 3)`.
* `isSLConjugate_of_mem_classA1`–`isSLConjugate_of_mem_classA3`,
  `not_isSLConjugate_classA1_classA2`, `not_isSLConjugate_classA1_classA3`,
  `not_isSLConjugate_classA2_classA3`: internal conjugacy and pairwise separation of $A_1, A_2, A_3$
  (Lemma `A_i are not conjugate`).
* `isSLConjugate_of_mem_classB1`–`isSLConjugate_of_mem_classB4`,
  `not_isSLConjugate_classB1_classB2`–`not_isSLConjugate_classB3_classB4`: internal conjugacy and
  pairwise separation of $B_1, B_2, B_3, B_4$ (Lemma `B_i are not conjugate`).
* `isSLConjugate_of_mem_classC1`, `isSLConjugate_of_mem_classC2`,
  `not_isSLConjugate_classC1_classC2`: internal conjugacy and separation of $C_1, C_2$ (Lemma
  `C_i are not conjugate`).
* `finsetDimTwo`, `mem_finsetDimTwo_iff`, `dimTwo_conjugacy_classification`,
  `card_dimTwo_conjugacyClasses`, `dimTwo_complete_classification`: complete classification and
  exact conjugacy-class count 9 for $n \ge 4$ (Theorem
  `Classification of 2D subalgebras of sl(n, C)`).

## Source correspondence

Corresponds to Section 4.3 (Lemmas `A_i are not conjugate`, `B_i are not conjugate`,
`C_i are not conjugate`, and Theorem `Classification of 2D subalgebras of sl(n, C)`) of
`arXiv:2406.17833`.

## Formalization notes

* In Lemma `B_i are not conjugate`, the paper states that $B_1$ has a different nilpotent
  dimension from $B_2, B_3, B_4$; in fact all four $B$-families have nilpotent dimension 1. They
  are cleanly separated by `(colRank, rowRank)`: $B_1$ has `(3, 3)`, while $B_2, B_3, B_4$ have
  `(2, 3)`, `(2, 2)`, and `(3, 2)` respectively (and $B_1$ is abelian whereas $B_2, B_3, B_4$ are
  non-abelian).
* In the proofs of Lemmas `B_i are not conjugate` and `C_i are not conjugate`, the explicit
  transposition products written for $B_1$ ($\tau_{im}\tau_{jn}\tau_{kl}$) and $C_2$
  ($\tau_{lm}\tau_{l+1,m+1}$) omit the shifted indices $k + 1 \mapsto l + 1$ and
  $l + 2 \mapsto m + 2$, and the $B_4$ paragraph refers to $B_2$ by typo. Here every internal
  conjugacy is proved using a complete permutation `σ : Equiv.Perm (Fin n)` extending the
  corresponding bijection on active indices.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

/-! ### Part 1: Permutation-extension and signed-permutation conjugation helpers -/

private lemma exists_perm_list {n : ℕ} :
    ∀ (u v : List (Fin n)), u.Nodup → v.Nodup → (hlen : u.length = v.length) →
      ∃ σ : Equiv.Perm (Fin n), ∀ r (hr : r < u.length), σ (u[r]) = v[r]'(by omega)
  | [], [], _, _, _ => ⟨1, fun _ hr ↦ absurd hr (Nat.not_lt_zero _)⟩
  | a :: us, b :: vs, hu, hv, hlen => by
    rw [List.nodup_cons] at hu hv
    have hlen' : us.length = vs.length := by simpa using hlen
    obtain ⟨σ', hσ'⟩ := exists_perm_list us vs hu.2 hv.2 hlen'
    refine ⟨Equiv.swap (σ' a) b * σ', fun r hr ↦ ?_⟩
    cases r with
    | zero =>
      simp [Equiv.Perm.mul_apply]
    | succ r =>
      have hr' : r < us.length := by simpa using hr
      have hvr : r < vs.length := by omega
      simp only [List.getElem_cons_succ, Equiv.Perm.mul_apply, hσ' r hr']
      have hne1 : vs[r] ≠ σ' a := by
        intro heq
        have ha : us[r] = a := σ'.injective (by rw [hσ' r hr', heq])
        exact hu.1 (ha ▸ List.getElem_mem hr')
      have hne2 : vs[r] ≠ b := fun heq ↦ hv.1 (heq ▸ List.getElem_mem hvr)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, hlen => by simp at hlen

private lemma exists_perm_two {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ σ : Equiv.Perm (Fin n), σ a₁ = b₁ ∧ σ a₂ = b₂ := by
  have hu : ([a₁, a₂] : List (Fin n)).Nodup := by simp [ha]
  have hv : ([b₁, b₂] : List (Fin n)).Nodup := by simp [hb]
  obtain ⟨σ, hσ⟩ := exists_perm_list [a₁, a₂] [b₁, b₂] hu hv rfl
  exact ⟨σ, hσ 0 (by simp), hσ 1 (by simp)⟩

private lemma exists_perm_three {n : ℕ} {a₁ a₂ a₃ b₁ b₂ b₃ : Fin n}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃) :
    ∃ σ : Equiv.Perm (Fin n), σ a₁ = b₁ ∧ σ a₂ = b₂ ∧ σ a₃ = b₃ := by
  have hu : ([a₁, a₂, a₃] : List (Fin n)).Nodup := by simp [ha12, ha13, ha23]
  have hv : ([b₁, b₂, b₃] : List (Fin n)).Nodup := by simp [hb12, hb13, hb23]
  obtain ⟨σ, hσ⟩ := exists_perm_list [a₁, a₂, a₃] [b₁, b₂, b₃] hu hv rfl
  exact ⟨σ, hσ 0 (by simp), hσ 1 (by simp), hσ 2 (by simp)⟩

private lemma exists_perm_four {n : ℕ} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin n}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha14 : a₁ ≠ a₄)
    (ha23 : a₂ ≠ a₃) (ha24 : a₂ ≠ a₄) (ha34 : a₃ ≠ a₄)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb14 : b₁ ≠ b₄)
    (hb23 : b₂ ≠ b₃) (hb24 : b₂ ≠ b₄) (hb34 : b₃ ≠ b₄) :
    ∃ σ : Equiv.Perm (Fin n), σ a₁ = b₁ ∧ σ a₂ = b₂ ∧ σ a₃ = b₃ ∧ σ a₄ = b₄ := by
  have hu : ([a₁, a₂, a₃, a₄] : List (Fin n)).Nodup := by
    simp [ha12, ha13, ha14, ha23, ha24, ha34]
  have hv : ([b₁, b₂, b₃, b₄] : List (Fin n)).Nodup := by
    simp [hb12, hb13, hb14, hb23, hb24, hb34]
  obtain ⟨σ, hσ⟩ := exists_perm_list [a₁, a₂, a₃, a₄] [b₁, b₂, b₃, b₄] hu hv rfl
  exact ⟨σ, hσ 0 (by simp), hσ 1 (by simp), hσ 2 (by simp), hσ 3 (by simp)⟩

private lemma isSLConjugate_of_map_le_of_finrank_eq {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) ℂ) {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hle : ∀ X ∈ L, slConj g X ∈ M) (hfin : Module.finrank ℂ L = Module.finrank ℂ M) :
    IsSLConjugate L M := by
  rw [isSLConjugate_def]
  refine ⟨g, ?_⟩
  have hsub_le : (L.map (slConj g).toLieHom).toSubmodule ≤ M.toSubmodule := by
    rintro _ ⟨X, hX, rfl⟩
    exact hle X hX
  have heq_map : (L.map (slConj g).toLieHom).toSubmodule =
      L.toSubmodule.map (slConj g).toLinearEquiv.toLinearMap := by
    ext Y
    constructor <;> rintro ⟨X, hX, rfl⟩ <;> exact ⟨X, hX, rfl⟩
  have hfin_map : Module.finrank ℂ (L.map (slConj g).toLieHom).toSubmodule =
      Module.finrank ℂ M.toSubmodule := by
    rw [heq_map, (Submodule.equivMapOfInjective (slConj g).toLinearEquiv.toLinearMap
      (slConj g).injective L.toSubmodule).symm.finrank_eq]
    exact hfin
  have hsub_eq : (L.map (slConj g).toLieHom).toSubmodule = M.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hsub_le hfin_map
  ext Y
  change Y ∈ (L.map (slConj g).toLieHom).toSubmodule ↔ Y ∈ M.toSubmodule
  rw [hsub_eq]

private lemma isSLConjugate_mkStdRegular_of_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    {SE₁ SE₂ : Finset (Fin n × Fin n)} (hSE₁ : SE₁ ⊆ upperPairs n) (hSE₂ : SE₂ ⊆ upperPairs n)
    {hc₁ : IsTransClosed SE₁} {hc₂ : IsTransClosed SE₂}
    {SH₁ SH₂ : Finset (Fin (n - 1))}
    (hcard : SE₁.card + SH₁.card = SE₂.card + SH₂.card)
    (hE : ∀ p ∈ SE₁, (σ p.1, σ p.2) ∈ SE₂)
    (hH : ∀ k ∈ SH₁, hMat (σ (idxCast k)) (σ (idxSucc k)) ∈ mkStdRegular SE₂ hc₂ SH₂) :
    IsSLConjugate (mkStdRegular SE₁ hc₁ SH₁) (mkStdRegular SE₂ hc₂ SH₂) := by
  refine isSLConjugate_of_map_le_of_finrank_eq (signedPermSL σ) ?_ ?_
  · intro X hX
    have hXsub : X ∈ (mkStdRegular SE₁ hc₁ SH₁).toSubmodule := hX
    rw [mkStdRegular_toSubmodule_eq_span SE₁ hSE₁ hc₁ SH₁] at hXsub
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun c a _ ha ↦ by rw [map_smul]; exact SMulMemClass.smul_mem c ha) hXsub
    rintro _ (⟨p, hp, rfl⟩ | ⟨k, hk, rfl⟩)
    · have hp' : (σ p.1, σ p.2) ∈ SE₂ := hE p hp
      have hlt : σ p.1 < σ p.2 := mem_upperPairs_iff.mp (hSE₂ hp')
      obtain ⟨c, _, hc_eq⟩ :=
        slConj_signedPermSL_eMat σ (ne_of_lt (mem_upperPairs_iff.mp (hSE₁ hp)))
      rw [hc_eq]
      exact SMulMemClass.smul_mem c ((eMat_mem_mkStdRegular_iff hlt).mpr hp')
    · rw [hSimple_def, slConj_signedPermSL_hMat]
      exact hH k hk
  · rw [finrank_mkStdRegular SE₁ hSE₁ hc₁ SH₁, finrank_mkStdRegular SE₂ hSE₂ hc₂ SH₂, hcard]

private lemma card_pair_of_ne' {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ({a, b} : Finset α).card = 2 := by
  rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), card_pair_of_ne' hbc]

private lemma card_quad_of_ne {α : Type*} [DecidableEq α] {a b c d : α} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), card_triple_of_ne hbc hbd hcd]

/-! ### Part 2: Exact `(colRank, rowRank)` for all 9 families -/

/-- Every $A_1$-type subalgebra has column rank `2`. -/
theorem colRank_of_mem_classA1 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n) : colRank L = 2 := by
  obtain ⟨i, j, k, l, hij, hkl, hik, _, _, _, rfl⟩ := mem_classA1_iff.mp hL
  rw [algA1_def, colRank_mkStdRegular_nilpotent _ (algA1_subset hij hkl)]
  have heq : ({(i, j), (k, l)} : Finset (Fin n × Fin n)).image Prod.fst = {i, k} := by
    ext x; simp
  rw [heq, card_pair_of_ne' hik]

/-- Every $A_1$-type subalgebra has row rank `2`. -/
theorem rowRank_of_mem_classA1 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n) : rowRank L = 2 := by
  obtain ⟨i, j, k, l, hij, hkl, _, _, _, hjl, rfl⟩ := mem_classA1_iff.mp hL
  rw [algA1_def, rowRank_mkStdRegular_nilpotent _ (algA1_subset hij hkl)]
  have heq : ({(i, j), (k, l)} : Finset (Fin n × Fin n)).image Prod.snd = {j, l} := by
    ext x; simp
  rw [heq, card_pair_of_ne' hjl]

/-- Every $A_2$-type subalgebra has column rank `1`. -/
theorem colRank_of_mem_classA2 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA2 n) : colRank L = 1 := by
  obtain ⟨i, j, l, hij, hjl, rfl⟩ := mem_classA2_iff.mp hL
  rw [algA2_def, colRank_mkStdRegular_nilpotent _ (algA2_subset hij hjl)]
  have heq : ({(i, j), (i, l)} : Finset (Fin n × Fin n)).image Prod.fst = {i} := by
    ext x; simp
  rw [heq, Finset.card_singleton]

/-- Every $A_2$-type subalgebra has row rank `2`. -/
theorem rowRank_of_mem_classA2 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA2 n) : rowRank L = 2 := by
  obtain ⟨i, j, l, hij, hjl, rfl⟩ := mem_classA2_iff.mp hL
  rw [algA2_def, rowRank_mkStdRegular_nilpotent _ (algA2_subset hij hjl)]
  have heq : ({(i, j), (i, l)} : Finset (Fin n × Fin n)).image Prod.snd = {j, l} := by
    ext x; simp
  rw [heq, card_pair_of_ne' (ne_of_lt hjl)]

/-- Every $A_3$-type subalgebra has column rank `2`. -/
theorem colRank_of_mem_classA3 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA3 n) : colRank L = 2 := by
  obtain ⟨i, k, j, hik, hkj, rfl⟩ := mem_classA3_iff.mp hL
  rw [algA3_def, colRank_mkStdRegular_nilpotent _ (algA3_subset hik hkj)]
  have heq : ({(i, j), (k, j)} : Finset (Fin n × Fin n)).image Prod.fst = {i, k} := by
    ext x; simp
  rw [heq, card_pair_of_ne' (ne_of_lt hik)]

/-- Every $A_3$-type subalgebra has row rank `1`. -/
theorem rowRank_of_mem_classA3 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA3 n) : rowRank L = 1 := by
  obtain ⟨i, k, j, hik, hkj, rfl⟩ := mem_classA3_iff.mp hL
  rw [algA3_def, rowRank_mkStdRegular_nilpotent _ (algA3_subset hik hkj)]
  have heq : ({(i, j), (k, j)} : Finset (Fin n × Fin n)).image Prod.snd = {j} := by
    ext x; simp
  rw [heq, Finset.card_singleton]

private lemma rowSupport_singleton_singleton {n : ℕ} (i j : Fin n) (k : Fin (n - 1)) :
    rowSupport ({(i, j)} : Finset (Fin n × Fin n)) {k} = {i, idxCast k, idxSucc k} := by
  ext x
  simp only [mem_rowSupport_iff, Finset.mem_singleton, Prod.mk.injEq, exists_eq_right,
    exists_eq_left, Finset.mem_insert]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

private lemma colSupport_singleton_singleton {n : ℕ} (i j : Fin n) (k : Fin (n - 1)) :
    colSupport ({(i, j)} : Finset (Fin n × Fin n)) {k} = {j, idxCast k, idxSucc k} := by
  ext x
  simp only [mem_colSupport_iff, Finset.mem_singleton, Prod.mk.injEq,
    exists_eq_left, Finset.mem_insert]
  constructor
  · rintro (rfl | rfl | rfl) <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

/-- Every $B_1$-type subalgebra has column rank `3`. -/
theorem colRank_of_mem_classB1 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB1 n) : colRank L = 3 := by
  obtain ⟨i, j, hij, k, hic, his, _, _, rfl⟩ := mem_classB1_iff.mp hL
  rw [algB_def, colRank_mkStdRegular _ (algB_subset hij), rowSupport_singleton_singleton,
    card_triple_of_ne hic his (idxCast_ne_idxSucc k)]

/-- Every $B_1$-type subalgebra has row rank `3`. -/
theorem rowRank_of_mem_classB1 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB1 n) : rowRank L = 3 := by
  obtain ⟨i, j, hij, k, _, _, hjc, hjs, rfl⟩ := mem_classB1_iff.mp hL
  rw [algB_def, rowRank_mkStdRegular _ (algB_subset hij), colSupport_singleton_singleton,
    card_triple_of_ne hjc hjs (idxCast_ne_idxSucc k)]

/-- Every $B_2$-type subalgebra has column rank `2`. -/
theorem colRank_of_mem_classB2 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB2 n) : colRank L = 2 := by
  rcases mem_classB2_iff.mp hL with hL | hL
  · obtain ⟨k, j, hkj, rfl⟩ := mem_classB2a_iff.mp hL
    rw [algB_def, colRank_mkStdRegular _ (algB_subset (lt_trans (idxCast_lt_idxSucc k) hkj)),
      rowSupport_singleton_singleton]
    have heq : ({idxCast k, idxCast k, idxSucc k} : Finset (Fin n)) = {idxCast k, idxSucc k} := by
      ext x; simp
    rw [heq, card_pair_of_ne' (idxCast_ne_idxSucc k)]
  · obtain ⟨k, j, hkj, rfl⟩ := mem_classB2b_iff.mp hL
    rw [algB_def, colRank_mkStdRegular _ (algB_subset hkj), rowSupport_singleton_singleton]
    have heq : ({idxSucc k, idxCast k, idxSucc k} : Finset (Fin n)) = {idxCast k, idxSucc k} := by
      ext x; simp [or_comm]
    rw [heq, card_pair_of_ne' (idxCast_ne_idxSucc k)]

/-- Every $B_2$-type subalgebra has row rank `3`. -/
theorem rowRank_of_mem_classB2 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB2 n) : rowRank L = 3 := by
  rcases mem_classB2_iff.mp hL with hL | hL
  · obtain ⟨k, j, hkj, rfl⟩ := mem_classB2a_iff.mp hL
    rw [algB_def, rowRank_mkStdRegular _ (algB_subset (lt_trans (idxCast_lt_idxSucc k) hkj)),
      colSupport_singleton_singleton, card_triple_of_ne
        (ne_of_gt (lt_trans (idxCast_lt_idxSucc k) hkj)) (ne_of_gt hkj) (idxCast_ne_idxSucc k)]
  · obtain ⟨k, j, hkj, rfl⟩ := mem_classB2b_iff.mp hL
    rw [algB_def, rowRank_mkStdRegular _ (algB_subset hkj), colSupport_singleton_singleton,
      card_triple_of_ne (ne_of_gt (lt_trans (idxCast_lt_idxSucc k) hkj))
        (ne_of_gt hkj) (idxCast_ne_idxSucc k)]

/-- Every $B_3$-type subalgebra has column rank `2`. -/
theorem colRank_of_mem_classB3 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB3 n) : colRank L = 2 := by
  obtain ⟨k, rfl⟩ := mem_classB3_iff.mp hL
  rw [algB_def, colRank_mkStdRegular _ (algB_subset (idxCast_lt_idxSucc k)),
    rowSupport_singleton_singleton]
  have heq : ({idxCast k, idxCast k, idxSucc k} : Finset (Fin n)) = {idxCast k, idxSucc k} := by
    ext x; simp
  rw [heq, card_pair_of_ne' (idxCast_ne_idxSucc k)]

/-- Every $B_3$-type subalgebra has row rank `2`. -/
theorem rowRank_of_mem_classB3 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB3 n) : rowRank L = 2 := by
  obtain ⟨k, rfl⟩ := mem_classB3_iff.mp hL
  rw [algB_def, rowRank_mkStdRegular _ (algB_subset (idxCast_lt_idxSucc k)),
    colSupport_singleton_singleton]
  have heq : ({idxSucc k, idxCast k, idxSucc k} : Finset (Fin n)) = {idxCast k, idxSucc k} := by
    ext x; simp [or_comm]
  rw [heq, card_pair_of_ne' (idxCast_ne_idxSucc k)]

/-- Every $B_4$-type subalgebra has column rank `3`. -/
theorem colRank_of_mem_classB4 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB4 n) : colRank L = 3 := by
  rcases mem_classB4_iff.mp hL with hL | hL
  · obtain ⟨i, k, hik, rfl⟩ := mem_classB4a_iff.mp hL
    rw [algB_def, colRank_mkStdRegular _ (algB_subset hik), rowSupport_singleton_singleton,
      card_triple_of_ne (ne_of_lt hik)
        (ne_of_lt (lt_trans hik (idxCast_lt_idxSucc k))) (idxCast_ne_idxSucc k)]
  · obtain ⟨i, k, hik, rfl⟩ := mem_classB4b_iff.mp hL
    rw [algB_def, colRank_mkStdRegular _ (algB_subset (lt_trans hik (idxCast_lt_idxSucc k))),
      rowSupport_singleton_singleton, card_triple_of_ne (ne_of_lt hik)
        (ne_of_lt (lt_trans hik (idxCast_lt_idxSucc k))) (idxCast_ne_idxSucc k)]

/-- Every $B_4$-type subalgebra has row rank `2`. -/
theorem rowRank_of_mem_classB4 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB4 n) : rowRank L = 2 := by
  rcases mem_classB4_iff.mp hL with hL | hL
  · obtain ⟨i, k, hik, rfl⟩ := mem_classB4a_iff.mp hL
    rw [algB_def, rowRank_mkStdRegular _ (algB_subset hik), colSupport_singleton_singleton]
    have heq : ({idxCast k, idxCast k, idxSucc k} : Finset (Fin n)) = {idxCast k, idxSucc k} := by
      ext x; simp
    rw [heq, card_pair_of_ne' (idxCast_ne_idxSucc k)]
  · obtain ⟨i, k, hik, rfl⟩ := mem_classB4b_iff.mp hL
    rw [algB_def, rowRank_mkStdRegular _ (algB_subset (lt_trans hik (idxCast_lt_idxSucc k))),
      colSupport_singleton_singleton]
    have heq : ({idxSucc k, idxCast k, idxSucc k} : Finset (Fin n)) = {idxCast k, idxSucc k} := by
      ext x; simp [or_comm]
    rw [heq, card_pair_of_ne' (idxCast_ne_idxSucc k)]

private lemma idx_distinct_C1 {n : ℕ} {k l : Fin (n - 1)} (hkl : k.val + 1 < l.val) :
    idxCast k ≠ idxSucc k ∧ idxCast k ≠ idxCast l ∧ idxCast k ≠ idxSucc l ∧
    idxSucc k ≠ idxCast l ∧ idxSucc k ≠ idxSucc l ∧ idxCast l ≠ idxSucc l := by
  refine ⟨idxCast_ne_idxSucc k, ?_, ?_, ?_, ?_, idxCast_ne_idxSucc l⟩ <;>
    intro h <;> have hv := congrArg Fin.val h <;> simp only [idxCast_val, idxSucc_val] at hv <;>
    omega

/-- Every $C_1$-type subalgebra has column rank `4`. -/
theorem colRank_of_mem_classC1 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classC1 n) : colRank L = 4 := by
  obtain ⟨k, l, hkl, rfl⟩ := mem_classC1_iff.mp hL
  rw [algC_def, colRank_mkStdRegular ∅ (Finset.empty_subset _)]
  have heq : rowSupport (∅ : Finset (Fin n × Fin n)) {k, l} =
      {idxCast k, idxSucc k, idxCast l, idxSucc l} := by
    ext x
    simp only [mem_rowSupport_iff, Finset.notMem_empty, exists_false, false_or, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨m, rfl | rfl, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨k, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨k, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨l, Or.inr rfl, Or.inl rfl⟩
      · exact ⟨l, Or.inr rfl, Or.inr rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := idx_distinct_C1 hkl
  rw [heq, card_quad_of_ne h1 h2 h3 h4 h5 h6]

/-- Every $C_1$-type subalgebra has row rank `4`. -/
theorem rowRank_of_mem_classC1 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classC1 n) : rowRank L = 4 := by
  obtain ⟨k, l, hkl, rfl⟩ := mem_classC1_iff.mp hL
  rw [algC_def, rowRank_mkStdRegular ∅ (Finset.empty_subset _)]
  have heq : colSupport (∅ : Finset (Fin n × Fin n)) {k, l} =
      {idxCast k, idxSucc k, idxCast l, idxSucc l} := by
    ext x
    simp only [mem_colSupport_iff, Finset.notMem_empty, exists_false, false_or, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨m, rfl | rfl, rfl | rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨k, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨k, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨l, Or.inr rfl, Or.inl rfl⟩
      · exact ⟨l, Or.inr rfl, Or.inr rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := idx_distinct_C1 hkl
  rw [heq, card_quad_of_ne h1 h2 h3 h4 h5 h6]

private lemma idxCast_eq_idxSucc_of_adj {n : ℕ} {k l : Fin (n - 1)} (hkl : l.val = k.val + 1) :
    idxCast l = idxSucc k :=
  Fin.ext (by simp [idxCast_val, idxSucc_val, hkl])

private lemma idx_distinct_C2 {n : ℕ} {k l : Fin (n - 1)} (hkl : l.val = k.val + 1) :
    idxCast k ≠ idxSucc k ∧ idxCast k ≠ idxSucc l ∧ idxSucc k ≠ idxSucc l := by
  refine ⟨idxCast_ne_idxSucc k, ?_, ?_⟩ <;>
    intro h <;> have hv := congrArg Fin.val h <;> simp only [idxCast_val, idxSucc_val] at hv <;>
    omega

/-- Every $C_2$-type subalgebra has column rank `3`. -/
theorem colRank_of_mem_classC2 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classC2 n) : colRank L = 3 := by
  obtain ⟨k, l, hkl, rfl⟩ := mem_classC2_iff.mp hL
  rw [algC_def, colRank_mkStdRegular ∅ (Finset.empty_subset _)]
  have hadj := idxCast_eq_idxSucc_of_adj hkl
  have heq : rowSupport (∅ : Finset (Fin n × Fin n)) {k, l} =
      {idxCast k, idxSucc k, idxSucc l} := by
    ext x
    simp only [mem_rowSupport_iff, Finset.notMem_empty, exists_false, false_or, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨m, rfl | rfl, rfl | rfl⟩ <;> simp [hadj]
    · rintro (rfl | rfl | rfl)
      · exact ⟨k, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨k, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨l, Or.inr rfl, Or.inr rfl⟩
  obtain ⟨h1, h2, h3⟩ := idx_distinct_C2 hkl
  rw [heq, card_triple_of_ne h1 h2 h3]

/-- Every $C_2$-type subalgebra has row rank `3`. -/
theorem rowRank_of_mem_classC2 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classC2 n) : rowRank L = 3 := by
  obtain ⟨k, l, hkl, rfl⟩ := mem_classC2_iff.mp hL
  rw [algC_def, rowRank_mkStdRegular ∅ (Finset.empty_subset _)]
  have hadj := idxCast_eq_idxSucc_of_adj hkl
  have heq : colSupport (∅ : Finset (Fin n × Fin n)) {k, l} =
      {idxCast k, idxSucc k, idxSucc l} := by
    ext x
    simp only [mem_colSupport_iff, Finset.notMem_empty, exists_false, false_or, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨m, rfl | rfl, rfl | rfl⟩ <;> simp [hadj]
    · rintro (rfl | rfl | rfl)
      · exact ⟨k, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨k, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨l, Or.inr rfl, Or.inr rfl⟩
  obtain ⟨h1, h2, h3⟩ := idx_distinct_C2 hkl
  rw [heq, card_triple_of_ne h1 h2 h3]

/-! ### Part 3: Conjugacy and separation of $A_1, A_2, A_3$ -/

/-- Any two $A_1$-type subalgebras are $\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem isSLConjugate_of_mem_classA1 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n) (hM : M ∈ classA1 n) : IsSLConjugate L M := by
  obtain ⟨i, j, k, l, hij, hkl, hik, hil, hjk, hjl, rfl⟩ := mem_classA1_iff.mp hL
  obtain ⟨m, p, s, t, hmp, hst, hms, hmt, hps, hpt, rfl⟩ := mem_classA1_iff.mp hM
  obtain ⟨σ, hi, hj, hk, hl⟩ := exists_perm_four (ne_of_lt hij) hik hil hjk hjl (ne_of_lt hkl)
    (ne_of_lt hmp) hms hmt hps hpt (ne_of_lt hst)
  rw [algA1_def, algA1_def]
  refine isSLConjugate_mkStdRegular_of_perm σ (algA1_subset hij hkl) (algA1_subset hmp hst) ?_ ?_
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
  · rw [card_pair_of_ne' (fun h ↦ hik (congrArg Prod.fst h)),
      card_pair_of_ne' (fun h ↦ hms (congrArg Prod.fst h))]
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl
    · exact Or.inl (Prod.ext hi hj)
    · exact Or.inr (Prod.ext hk hl)

/-- Any two $A_2$-type subalgebras are $\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem isSLConjugate_of_mem_classA2 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA2 n) (hM : M ∈ classA2 n) : IsSLConjugate L M := by
  obtain ⟨i, j, l, hij, hjl, rfl⟩ := mem_classA2_iff.mp hL
  obtain ⟨i', j', l', hij', hjl', rfl⟩ := mem_classA2_iff.mp hM
  obtain ⟨σ, hi, hj, hl⟩ := exists_perm_three (ne_of_lt hij) (ne_of_lt (lt_trans hij hjl))
    (ne_of_lt hjl) (ne_of_lt hij') (ne_of_lt (lt_trans hij' hjl')) (ne_of_lt hjl')
  rw [algA2_def, algA2_def]
  refine isSLConjugate_mkStdRegular_of_perm σ (algA2_subset hij hjl) (algA2_subset hij' hjl') ?_ ?_
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
  · rw [card_pair_of_ne' (fun h ↦ hjl.ne (congrArg Prod.snd h)),
      card_pair_of_ne' (fun h ↦ hjl'.ne (congrArg Prod.snd h))]
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl
    · exact Or.inl (Prod.ext hi hj)
    · exact Or.inr (Prod.ext hi hl)

/-- Any two $A_3$-type subalgebras are $\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem isSLConjugate_of_mem_classA3 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA3 n) (hM : M ∈ classA3 n) : IsSLConjugate L M := by
  obtain ⟨i, k, j, hik, hkj, rfl⟩ := mem_classA3_iff.mp hL
  obtain ⟨i', k', j', hik', hkj', rfl⟩ := mem_classA3_iff.mp hM
  obtain ⟨σ, hi, hk, hj⟩ := exists_perm_three (ne_of_lt hik) (ne_of_lt (lt_trans hik hkj))
    (ne_of_lt hkj) (ne_of_lt hik') (ne_of_lt (lt_trans hik' hkj')) (ne_of_lt hkj')
  rw [algA3_def, algA3_def]
  refine isSLConjugate_mkStdRegular_of_perm σ (algA3_subset hik hkj) (algA3_subset hik' hkj') ?_ ?_
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
  · rw [card_pair_of_ne' (fun h ↦ hik.ne (congrArg Prod.fst h)),
      card_pair_of_ne' (fun h ↦ hik'.ne (congrArg Prod.fst h))]
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
    rcases hq with rfl | rfl
    · exact Or.inl (Prod.ext hi hj)
    · exact Or.inr (Prod.ext hk hj)

/-- No $A_1$-type subalgebra is $\mathrm{SL}(n, \mathbb C)$-conjugate to any $A_2$-type subalgebra
(column ranks `2` vs `1`). -/
theorem not_isSLConjugate_classA1_classA2 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n) (hM : M ∈ classA2 n) : ¬ IsSLConjugate L M := fun h ↦ by
  have hc := h.colRank_eq
  rw [colRank_of_mem_classA1 hL, colRank_of_mem_classA2 hM] at hc
  omega

/-- No $A_1$-type subalgebra is $\mathrm{SL}(n, \mathbb C)$-conjugate to any $A_3$-type subalgebra
(row ranks `2` vs `1`). -/
theorem not_isSLConjugate_classA1_classA3 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n) (hM : M ∈ classA3 n) : ¬ IsSLConjugate L M := fun h ↦ by
  have hr := h.rowRank_eq
  rw [rowRank_of_mem_classA1 hL, rowRank_of_mem_classA3 hM] at hr
  omega

/-- No $A_2$-type subalgebra is $\mathrm{SL}(n, \mathbb C)$-conjugate to any $A_3$-type subalgebra
(column ranks `1` vs `2`). -/
theorem not_isSLConjugate_classA2_classA3 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA2 n) (hM : M ∈ classA3 n) : ¬ IsSLConjugate L M := fun h ↦ by
  have hc := h.colRank_eq
  rw [colRank_of_mem_classA2 hL, colRank_of_mem_classA3 hM] at hc
  omega

/-! ### Part 4: Conjugacy and separation of $B_1, B_2, B_3, B_4$ -/

/-- Any two $B_1$-type subalgebras are $\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem isSLConjugate_of_mem_classB1 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB1 n) (hM : M ∈ classB1 n) : IsSLConjugate L M := by
  obtain ⟨i, j, hij, k, hic, his, hjc, hjs, rfl⟩ := mem_classB1_iff.mp hL
  obtain ⟨i', j', hij', k', hic', his', hjc', hjs', rfl⟩ := mem_classB1_iff.mp hM
  obtain ⟨σ, hi, hj, hc, hs⟩ := exists_perm_four (ne_of_lt hij) hic his hjc hjs
    (idxCast_ne_idxSucc k) (ne_of_lt hij') hic' his' hjc' hjs' (idxCast_ne_idxSucc k')
  rw [algB_def, algB_def]
  refine isSLConjugate_mkStdRegular_of_perm σ (algB_subset hij) (algB_subset hij') rfl ?_ ?_
  · intro q hq
    simp only [Finset.mem_singleton] at hq ⊢
    subst hq; exact Prod.ext hi hj
  · intro m hm
    simp only [Finset.mem_singleton] at hm
    subst m
    rw [hc, hs, ← hSimple_def]
    exact (hSimple_mem_mkStdRegular_iff k').mpr (Finset.mem_singleton_self k')

private lemma isSLConjugate_classB2a {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB2a n) (hM : M ∈ classB2a n) : IsSLConjugate L M := by
  obtain ⟨k, j, hkj, rfl⟩ := mem_classB2a_iff.mp hL
  obtain ⟨k', j', hkj', rfl⟩ := mem_classB2a_iff.mp hM
  have h1 := idxCast_lt_idxSucc k
  have h1' := idxCast_lt_idxSucc k'
  obtain ⟨σ, hc, hs, hj⟩ := exists_perm_three (ne_of_lt h1) (ne_of_lt (lt_trans h1 hkj))
    (ne_of_lt hkj) (ne_of_lt h1') (ne_of_lt (lt_trans h1' hkj')) (ne_of_lt hkj')
  rw [algB_def, algB_def]
  refine isSLConjugate_mkStdRegular_of_perm σ (algB_subset (lt_trans h1 hkj))
    (algB_subset (lt_trans h1' hkj')) rfl ?_ ?_
  · intro q hq
    simp only [Finset.mem_singleton] at hq ⊢
    subst hq; exact Prod.ext hc hj
  · intro m hm
    simp only [Finset.mem_singleton] at hm
    subst m
    rw [hc, hs, ← hSimple_def]
    exact (hSimple_mem_mkStdRegular_iff k').mpr (Finset.mem_singleton_self k')

private lemma isSLConjugate_B2b_to_B2a {n : ℕ} {k : Fin (n - 1)} {j : Fin n}
    (hkj : idxSucc k < j) :
    IsSLConjugate (algB (idxSucc k) j hkj k)
      (algB (idxCast k) j (lt_trans (idxCast_lt_idxSucc k) hkj) k) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap (idxCast k) (idxSucc k)
  have hσc : σ (idxCast k) = idxSucc k := Equiv.swap_apply_left _ _
  have hσs : σ (idxSucc k) = idxCast k := Equiv.swap_apply_right _ _
  have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne
    (ne_of_gt (lt_trans (idxCast_lt_idxSucc k) hkj)) (ne_of_gt hkj)
  rw [algB_def, algB_def]
  refine isSLConjugate_mkStdRegular_of_perm σ (algB_subset hkj)
    (algB_subset (lt_trans (idxCast_lt_idxSucc k) hkj)) rfl ?_ ?_
  · intro q hq
    simp only [Finset.mem_singleton] at hq ⊢
    subst hq; exact Prod.ext hσs hσj
  · intro m hm
    simp only [Finset.mem_singleton] at hm
    subst m
    rw [hσc, hσs, hMat_swap, ← hSimple_def]
    exact neg_mem ((hSimple_mem_mkStdRegular_iff k).mpr (Finset.mem_singleton_self k))

/-- Any two $B_2$-type subalgebras (across both subfamilies $B_{2a}$ and $B_{2b}$) are
$\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem isSLConjugate_of_mem_classB2 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB2 n) (hM : M ∈ classB2 n) : IsSLConjugate L M := by
  have toB2a : ∀ A ∈ classB2 n, ∃ A' ∈ classB2a n, IsSLConjugate A A' := by
    intro A hA
    rcases mem_classB2_iff.mp hA with hA | hA
    · exact ⟨A, hA, IsSLConjugate.refl _⟩
    · obtain ⟨k, j, hkj, rfl⟩ := mem_classB2b_iff.mp hA
      exact ⟨algB (idxCast k) j (lt_trans (idxCast_lt_idxSucc k) hkj) k,
        mem_classB2a_iff.mpr ⟨k, j, hkj, rfl⟩, isSLConjugate_B2b_to_B2a hkj⟩
  obtain ⟨L', hL', hLL'⟩ := toB2a L hL
  obtain ⟨M', hM', hMM'⟩ := toB2a M hM
  exact hLL'.trans ((isSLConjugate_classB2a hL' hM').trans hMM'.symm)

/-- Any two $B_3$-type subalgebras are $\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem isSLConjugate_of_mem_classB3 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB3 n) (hM : M ∈ classB3 n) : IsSLConjugate L M := by
  obtain ⟨k, rfl⟩ := mem_classB3_iff.mp hL
  obtain ⟨k', rfl⟩ := mem_classB3_iff.mp hM
  obtain ⟨σ, hc, hs⟩ := exists_perm_two (idxCast_ne_idxSucc k) (idxCast_ne_idxSucc k')
  rw [algB_def, algB_def]
  refine isSLConjugate_mkStdRegular_of_perm σ (algB_subset (idxCast_lt_idxSucc k))
    (algB_subset (idxCast_lt_idxSucc k')) rfl ?_ ?_
  · intro q hq
    simp only [Finset.mem_singleton] at hq ⊢
    subst hq; exact Prod.ext hc hs
  · intro m hm
    simp only [Finset.mem_singleton] at hm
    subst m
    rw [hc, hs, ← hSimple_def]
    exact (hSimple_mem_mkStdRegular_iff k').mpr (Finset.mem_singleton_self k')

private lemma isSLConjugate_classB4a {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB4a n) (hM : M ∈ classB4a n) : IsSLConjugate L M := by
  obtain ⟨i, k, hik, rfl⟩ := mem_classB4a_iff.mp hL
  obtain ⟨i', k', hik', rfl⟩ := mem_classB4a_iff.mp hM
  have h1 := idxCast_lt_idxSucc k
  have h1' := idxCast_lt_idxSucc k'
  obtain ⟨σ, hi, hc, hs⟩ := exists_perm_three (ne_of_lt hik) (ne_of_lt (lt_trans hik h1))
    (ne_of_lt h1) (ne_of_lt hik') (ne_of_lt (lt_trans hik' h1')) (ne_of_lt h1')
  rw [algB_def, algB_def]
  refine isSLConjugate_mkStdRegular_of_perm σ (algB_subset hik) (algB_subset hik') rfl ?_ ?_
  · intro q hq
    simp only [Finset.mem_singleton] at hq ⊢
    subst hq; exact Prod.ext hi hc
  · intro m hm
    simp only [Finset.mem_singleton] at hm
    subst m
    rw [hc, hs, ← hSimple_def]
    exact (hSimple_mem_mkStdRegular_iff k').mpr (Finset.mem_singleton_self k')

private lemma isSLConjugate_B4b_to_B4a {n : ℕ} {i : Fin n} {k : Fin (n - 1)}
    (hik : i < idxCast k) :
    IsSLConjugate (algB i (idxSucc k) (lt_trans hik (idxCast_lt_idxSucc k)) k)
      (algB i (idxCast k) hik k) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap (idxCast k) (idxSucc k)
  have hσc : σ (idxCast k) = idxSucc k := Equiv.swap_apply_left _ _
  have hσs : σ (idxSucc k) = idxCast k := Equiv.swap_apply_right _ _
  have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne (ne_of_lt hik)
    (ne_of_lt (lt_trans hik (idxCast_lt_idxSucc k)))
  rw [algB_def, algB_def]
  refine isSLConjugate_mkStdRegular_of_perm σ (algB_subset (lt_trans hik (idxCast_lt_idxSucc k)))
    (algB_subset hik) rfl ?_ ?_
  · intro q hq
    simp only [Finset.mem_singleton] at hq ⊢
    subst hq; exact Prod.ext hσi hσs
  · intro m hm
    simp only [Finset.mem_singleton] at hm
    subst m
    rw [hσc, hσs, hMat_swap, ← hSimple_def]
    exact neg_mem ((hSimple_mem_mkStdRegular_iff k).mpr (Finset.mem_singleton_self k))

/-- Any two $B_4$-type subalgebras (across both subfamilies $B_{4a}$ and $B_{4b}$) are
$\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem isSLConjugate_of_mem_classB4 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB4 n) (hM : M ∈ classB4 n) : IsSLConjugate L M := by
  have toB4a : ∀ A ∈ classB4 n, ∃ A' ∈ classB4a n, IsSLConjugate A A' := by
    intro A hA
    rcases mem_classB4_iff.mp hA with hA | hA
    · exact ⟨A, hA, IsSLConjugate.refl _⟩
    · obtain ⟨i, k, hik, rfl⟩ := mem_classB4b_iff.mp hA
      exact ⟨algB i (idxCast k) hik k, mem_classB4a_iff.mpr ⟨i, k, hik, rfl⟩,
        isSLConjugate_B4b_to_B4a hik⟩
  obtain ⟨L', hL', hLL'⟩ := toB4a L hL
  obtain ⟨M', hM', hMM'⟩ := toB4a M hM
  exact hLL'.trans ((isSLConjugate_classB4a hL' hM').trans hMM'.symm)

/-- No $B_1$-type subalgebra is $\mathrm{SL}(n, \mathbb C)$-conjugate to any $B_2$-type subalgebra
(column ranks `3` vs `2`). -/
theorem not_isSLConjugate_classB1_classB2 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB1 n) (hM : M ∈ classB2 n) : ¬ IsSLConjugate L M := fun h ↦ by
  have hc := h.colRank_eq
  rw [colRank_of_mem_classB1 hL, colRank_of_mem_classB2 hM] at hc
  omega

/-- No $B_1$-type subalgebra is $\mathrm{SL}(n, \mathbb C)$-conjugate to any $B_3$-type subalgebra
(column ranks `3` vs `2`). -/
theorem not_isSLConjugate_classB1_classB3 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB1 n) (hM : M ∈ classB3 n) : ¬ IsSLConjugate L M := fun h ↦ by
  have hc := h.colRank_eq
  rw [colRank_of_mem_classB1 hL, colRank_of_mem_classB3 hM] at hc
  omega

/-- No $B_1$-type subalgebra is $\mathrm{SL}(n, \mathbb C)$-conjugate to any $B_4$-type subalgebra
(row ranks `3` vs `2`). -/
theorem not_isSLConjugate_classB1_classB4 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB1 n) (hM : M ∈ classB4 n) : ¬ IsSLConjugate L M := fun h ↦ by
  have hr := h.rowRank_eq
  rw [rowRank_of_mem_classB1 hL, rowRank_of_mem_classB4 hM] at hr
  omega

/-- No $B_2$-type subalgebra is $\mathrm{SL}(n, \mathbb C)$-conjugate to any $B_3$-type subalgebra
(row ranks `3` vs `2`). -/
theorem not_isSLConjugate_classB2_classB3 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB2 n) (hM : M ∈ classB3 n) : ¬ IsSLConjugate L M := fun h ↦ by
  have hr := h.rowRank_eq
  rw [rowRank_of_mem_classB2 hL, rowRank_of_mem_classB3 hM] at hr
  omega

/-- No $B_2$-type subalgebra is $\mathrm{SL}(n, \mathbb C)$-conjugate to any $B_4$-type subalgebra
(column ranks `2` vs `3`). -/
theorem not_isSLConjugate_classB2_classB4 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB2 n) (hM : M ∈ classB4 n) : ¬ IsSLConjugate L M := fun h ↦ by
  have hc := h.colRank_eq
  rw [colRank_of_mem_classB2 hL, colRank_of_mem_classB4 hM] at hc
  omega

/-- No $B_3$-type subalgebra is $\mathrm{SL}(n, \mathbb C)$-conjugate to any $B_4$-type subalgebra
(column ranks `2` vs `3`). -/
theorem not_isSLConjugate_classB3_classB4 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB3 n) (hM : M ∈ classB4 n) : ¬ IsSLConjugate L M := fun h ↦ by
  have hc := h.colRank_eq
  rw [colRank_of_mem_classB3 hL, colRank_of_mem_classB4 hM] at hc
  omega

/-! ### Part 5: Conjugacy and separation of $C_1, C_2$ -/

/-- Any two $C_1$-type subalgebras are $\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem isSLConjugate_of_mem_classC1 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classC1 n) (hM : M ∈ classC1 n) : IsSLConjugate L M := by
  obtain ⟨k, l, hkl, rfl⟩ := mem_classC1_iff.mp hL
  obtain ⟨k', l', hkl', rfl⟩ := mem_classC1_iff.mp hM
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := idx_distinct_C1 hkl
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := idx_distinct_C1 hkl'
  obtain ⟨σ, hkc, hks, hlc, hls⟩ := exists_perm_four h1 h2 h3 h4 h5 h6 h1' h2' h3' h4' h5' h6'
  have hne : k ≠ l := fun h ↦ by rw [h] at hkl; omega
  have hne' : k' ≠ l' := fun h ↦ by rw [h] at hkl'; omega
  rw [algC_def, algC_def]
  refine isSLConjugate_mkStdRegular_of_perm σ (Finset.empty_subset _) (Finset.empty_subset _)
    ?_ (fun _ h ↦ absurd h (Finset.notMem_empty _)) ?_
  · rw [Finset.card_empty, card_pair_of_ne' hne, card_pair_of_ne' hne']
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [hkc, hks, ← hSimple_def]
      exact (hSimple_mem_mkStdRegular_iff k').mpr (Finset.mem_insert_self k' {l'})
    · rw [hlc, hls, ← hSimple_def]
      exact (hSimple_mem_mkStdRegular_iff l').mpr
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self l'))

/-- Any two $C_2$-type subalgebras are $\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem isSLConjugate_of_mem_classC2 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classC2 n) (hM : M ∈ classC2 n) : IsSLConjugate L M := by
  obtain ⟨k, l, hkl, rfl⟩ := mem_classC2_iff.mp hL
  obtain ⟨k', l', hkl', rfl⟩ := mem_classC2_iff.mp hM
  obtain ⟨h1, h2, h3⟩ := idx_distinct_C2 hkl
  obtain ⟨h1', h2', h3'⟩ := idx_distinct_C2 hkl'
  obtain ⟨σ, hkc, hks, hls⟩ := exists_perm_three h1 h2 h3 h1' h2' h3'
  have hadj := idxCast_eq_idxSucc_of_adj hkl
  have hadj' := idxCast_eq_idxSucc_of_adj hkl'
  have hne : k ≠ l := fun h ↦ by rw [h] at hkl; omega
  have hne' : k' ≠ l' := fun h ↦ by rw [h] at hkl'; omega
  rw [algC_def, algC_def]
  refine isSLConjugate_mkStdRegular_of_perm σ (Finset.empty_subset _) (Finset.empty_subset _)
    ?_ (fun _ h ↦ absurd h (Finset.notMem_empty _)) ?_
  · rw [Finset.card_empty, card_pair_of_ne' hne, card_pair_of_ne' hne']
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · rw [hkc, hks, ← hSimple_def]
      exact (hSimple_mem_mkStdRegular_iff k').mpr (Finset.mem_insert_self k' {l'})
    · rw [hadj, hks, hls, ← hadj', ← hSimple_def]
      exact (hSimple_mem_mkStdRegular_iff l').mpr
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self l'))

/-- No $C_1$-type subalgebra is $\mathrm{SL}(n, \mathbb C)$-conjugate to any $C_2$-type subalgebra
(column ranks `4` vs `3`). -/
theorem not_isSLConjugate_classC1_classC2 {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classC1 n) (hM : M ∈ classC2 n) : ¬ IsSLConjugate L M := fun h ↦ by
  have hc := h.colRank_eq
  rw [colRank_of_mem_classC1 hL, colRank_of_mem_classC2 hM] at hc
  omega

/-! ### Part 6: Complete classification of 2-dimensional standard regular subalgebras -/

/-- The finite set of all 2-dimensional standard regular upper-triangular subalgebras of
$\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetDimTwo (n : ℕ) : Finset (LieSubalgebra ℂ (sl (Fin n) ℂ)) := by
  classical
  exact finsetA1 n ∪ finsetA2 n ∪ finsetA3 n ∪ finsetB1 n ∪ finsetB2 n ∪ finsetB3 n ∪
    finsetB4 n ∪ finsetC1 n ∪ finsetC2 n

@[simp]
lemma mem_finsetDimTwo_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} :
    L ∈ finsetDimTwo n ↔ IsStdRegular L ∧ Module.finrank ℂ L = 2 := by
  classical
  rw [isStdRegular_dim_two_iff, finsetDimTwo]
  simp only [Finset.mem_union, Set.mem_union]
  simp only [← Finset.mem_coe, coe_finsetA1, coe_finsetA2, coe_finsetA3, coe_finsetB1,
    coe_finsetB2, coe_finsetB3, coe_finsetB4, coe_finsetC1, coe_finsetC2]

private noncomputable def dimTwoInvariants {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    ℕ × ℕ × ℕ :=
  (nilpotentDim L, colRank L, rowRank L)

private lemma dimTwoInvariants_eq_of_isSLConjugate {n : ℕ}
    {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)} (hL : IsStdRegular L) (hM : IsStdRegular M)
    (hconj : IsSLConjugate L M) : dimTwoInvariants L = dimTwoInvariants M :=
  Prod.ext (hconj.nilpotentDim_eq (le_upperSL_of_isStdRegular hL) (le_upperSL_of_isStdRegular hM))
    (Prod.ext hconj.colRank_eq hconj.rowRank_eq)

private lemma dimTwoInvariants_A1 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA1 n) : dimTwoInvariants L = (2, 2, 2) :=
  Prod.ext (nilpotentDim_of_mem_classA1 hL)
    (Prod.ext (colRank_of_mem_classA1 hL) (rowRank_of_mem_classA1 hL))

private lemma dimTwoInvariants_A2 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA2 n) : dimTwoInvariants L = (2, 1, 2) :=
  Prod.ext (nilpotentDim_of_mem_classA2 hL)
    (Prod.ext (colRank_of_mem_classA2 hL) (rowRank_of_mem_classA2 hL))

private lemma dimTwoInvariants_A3 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classA3 n) : dimTwoInvariants L = (2, 2, 1) :=
  Prod.ext (nilpotentDim_of_mem_classA3 hL)
    (Prod.ext (colRank_of_mem_classA3 hL) (rowRank_of_mem_classA3 hL))

private lemma dimTwoInvariants_B1 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB1 n) : dimTwoInvariants L = (1, 3, 3) :=
  Prod.ext (nilpotentDim_of_mem_typeB (Or.inl (Or.inl (Or.inl hL))))
    (Prod.ext (colRank_of_mem_classB1 hL) (rowRank_of_mem_classB1 hL))

private lemma dimTwoInvariants_B2 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB2 n) : dimTwoInvariants L = (1, 2, 3) :=
  Prod.ext (nilpotentDim_of_mem_typeB (Or.inl (Or.inl (Or.inr hL))))
    (Prod.ext (colRank_of_mem_classB2 hL) (rowRank_of_mem_classB2 hL))

private lemma dimTwoInvariants_B3 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB3 n) : dimTwoInvariants L = (1, 2, 2) :=
  Prod.ext (nilpotentDim_of_mem_typeB (Or.inl (Or.inr hL)))
    (Prod.ext (colRank_of_mem_classB3 hL) (rowRank_of_mem_classB3 hL))

private lemma dimTwoInvariants_B4 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classB4 n) : dimTwoInvariants L = (1, 3, 2) :=
  Prod.ext (nilpotentDim_of_mem_typeB (Or.inr hL))
    (Prod.ext (colRank_of_mem_classB4 hL) (rowRank_of_mem_classB4 hL))

private lemma dimTwoInvariants_C1 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classC1 n) : dimTwoInvariants L = (0, 4, 4) :=
  Prod.ext (nilpotentDim_of_mem_typeC (Or.inl hL))
    (Prod.ext (colRank_of_mem_classC1 hL) (rowRank_of_mem_classC1 hL))

private lemma dimTwoInvariants_C2 {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ∈ classC2 n) : dimTwoInvariants L = (0, 3, 3) :=
  Prod.ext (nilpotentDim_of_mem_typeC (Or.inr hL))
    (Prod.ext (colRank_of_mem_classC2 hL) (rowRank_of_mem_classC2 hL))

private lemma dimTwo_of_invariants {n : ℕ} {M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hM : IsStdRegular M ∧ Module.finrank ℂ M = 2) :
    (dimTwoInvariants M = (2, 2, 2) → M ∈ classA1 n) ∧
    (dimTwoInvariants M = (2, 1, 2) → M ∈ classA2 n) ∧
    (dimTwoInvariants M = (2, 2, 1) → M ∈ classA3 n) ∧
    (dimTwoInvariants M = (1, 3, 3) → M ∈ classB1 n) ∧
    (dimTwoInvariants M = (1, 2, 3) → M ∈ classB2 n) ∧
    (dimTwoInvariants M = (1, 2, 2) → M ∈ classB3 n) ∧
    (dimTwoInvariants M = (1, 3, 2) → M ∈ classB4 n) ∧
    (dimTwoInvariants M = (0, 4, 4) → M ∈ classC1 n) ∧
    (dimTwoInvariants M = (0, 3, 3) → M ∈ classC2 n) := by
  have hM9 := (isStdRegular_dim_two_iff M).mp hM
  rcases hM9 with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · rw [dimTwoInvariants_A1 h]
    exact ⟨fun _ ↦ h, fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide)⟩
  · rw [dimTwoInvariants_A2 h]
    exact ⟨fun e ↦ absurd e (by decide), fun _ ↦ h, fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide)⟩
  · rw [dimTwoInvariants_A3 h]
    exact ⟨fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun _ ↦ h,
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide)⟩
  · rw [dimTwoInvariants_B1 h]
    exact ⟨fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun _ ↦ h, fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide)⟩
  · rw [dimTwoInvariants_B2 h]
    exact ⟨fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun _ ↦ h, fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide)⟩
  · rw [dimTwoInvariants_B3 h]
    exact ⟨fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun _ ↦ h,
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide)⟩
  · rw [dimTwoInvariants_B4 h]
    exact ⟨fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun _ ↦ h, fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide)⟩
  · rw [dimTwoInvariants_C1 h]
    exact ⟨fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun _ ↦ h, fun e ↦ absurd e (by decide)⟩
  · rw [dimTwoInvariants_C2 h]
    exact ⟨fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide),
      fun e ↦ absurd e (by decide), fun e ↦ absurd e (by decide), fun _ ↦ h⟩

/-- Two 2-dimensional standard regular subalgebras of $\mathfrak{sl}(n, \mathbb C)$ are
$\mathrm{SL}(n, \mathbb C)$-conjugate if and only if they belong to the same one of the 9 families
$A_1, A_2, A_3, B_1, B_2, B_3, B_4, C_1, C_2$. -/
theorem dimTwo_conjugacy_classification {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : IsStdRegular L ∧ Module.finrank ℂ L = 2)
    (hM : IsStdRegular M ∧ Module.finrank ℂ M = 2) :
    IsSLConjugate L M ↔
      (L ∈ classA1 n ∧ M ∈ classA1 n) ∨
      (L ∈ classA2 n ∧ M ∈ classA2 n) ∨
      (L ∈ classA3 n ∧ M ∈ classA3 n) ∨
      (L ∈ classB1 n ∧ M ∈ classB1 n) ∨
      (L ∈ classB2 n ∧ M ∈ classB2 n) ∨
      (L ∈ classB3 n ∧ M ∈ classB3 n) ∨
      (L ∈ classB4 n ∧ M ∈ classB4 n) ∨
      (L ∈ classC1 n ∧ M ∈ classC1 n) ∨
      (L ∈ classC2 n ∧ M ∈ classC2 n) := by
  constructor
  · intro hconj
    have hinv := (dimTwoInvariants_eq_of_isSLConjugate hL.1 hM.1 hconj).symm
    obtain ⟨mA1, mA2, mA3, mB1, mB2, mB3, mB4, mC1, mC2⟩ := dimTwo_of_invariants hM
    rcases (isStdRegular_dim_two_iff L).mp hL with
      (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · exact Or.inl ⟨h, mA1 (hinv.trans (dimTwoInvariants_A1 h))⟩
    · exact Or.inr (Or.inl ⟨h, mA2 (hinv.trans (dimTwoInvariants_A2 h))⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, mA3 (hinv.trans (dimTwoInvariants_A3 h))⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, mB1 (hinv.trans (dimTwoInvariants_B1 h))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h, mB2 (hinv.trans (dimTwoInvariants_B2 h))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h, mB3 (hinv.trans (dimTwoInvariants_B3 h))⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h, mB4 (hinv.trans (dimTwoInvariants_B4 h))⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h, mC1 (hinv.trans (dimTwoInvariants_C1 h))⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨h, mC2 (hinv.trans (dimTwoInvariants_C2 h))⟩)))))))
  · rintro (⟨hL', hM'⟩ | ⟨hL', hM'⟩ | ⟨hL', hM'⟩ | ⟨hL', hM'⟩ | ⟨hL', hM'⟩ | ⟨hL', hM'⟩ |
      ⟨hL', hM'⟩ | ⟨hL', hM'⟩ | ⟨hL', hM'⟩)
    · exact isSLConjugate_of_mem_classA1 hL' hM'
    · exact isSLConjugate_of_mem_classA2 hL' hM'
    · exact isSLConjugate_of_mem_classA3 hL' hM'
    · exact isSLConjugate_of_mem_classB1 hL' hM'
    · exact isSLConjugate_of_mem_classB2 hL' hM'
    · exact isSLConjugate_of_mem_classB3 hL' hM'
    · exact isSLConjugate_of_mem_classB4 hL' hM'
    · exact isSLConjugate_of_mem_classC1 hL' hM'
    · exact isSLConjugate_of_mem_classC2 hL' hM'

private lemma classA1_nonempty {n : ℕ} (hn : 4 ≤ n) : (classA1 n).Nonempty := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have h01 : i0 < i1 := Fin.lt_def.mpr (by simp [i0, i1])
  have h23 : i2 < i3 := Fin.lt_def.mpr (by simp [i2, i3])
  have h02 : i0 ≠ i2 := Fin.ne_of_val_ne (by simp [i0, i2])
  have h03 : i0 ≠ i3 := Fin.ne_of_val_ne (by simp [i0, i3])
  have h12 : i1 ≠ i2 := Fin.ne_of_val_ne (by simp [i1, i2])
  have h13 : i1 ≠ i3 := Fin.ne_of_val_ne (by simp [i1, i3])
  exact ⟨algA1 i0 i1 i2 i3 h01 h23 h02 h03 h12 h13,
    mem_classA1_iff.mpr ⟨i0, i1, i2, i3, h01, h23, h02, h03, h12, h13, rfl⟩⟩

private lemma classA2_nonempty {n : ℕ} (hn : 4 ≤ n) : (classA2 n).Nonempty := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 < i1 := Fin.lt_def.mpr (by simp [i0, i1])
  have h12 : i1 < i2 := Fin.lt_def.mpr (by simp [i1, i2])
  exact ⟨algA2 i0 i1 i2 h01 h12, mem_classA2_iff.mpr ⟨i0, i1, i2, h01, h12, rfl⟩⟩

private lemma classA3_nonempty {n : ℕ} (hn : 4 ≤ n) : (classA3 n).Nonempty := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 < i1 := Fin.lt_def.mpr (by simp [i0, i1])
  have h12 : i1 < i2 := Fin.lt_def.mpr (by simp [i1, i2])
  exact ⟨algA3 i0 i1 i2 h01 h12, mem_classA3_iff.mpr ⟨i0, i1, i2, h01, h12, rfl⟩⟩

private lemma classB1_nonempty {n : ℕ} (hn : 4 ≤ n) : (classB1 n).Nonempty := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let k2 : Fin (n - 1) := ⟨2, by omega⟩
  have h01 : i0 < i1 := Fin.lt_def.mpr (by simp [i0, i1])
  have h0c : i0 ≠ idxCast k2 := Fin.ne_of_val_ne (by simp [i0, k2, idxCast_val])
  have h0s : i0 ≠ idxSucc k2 := Fin.ne_of_val_ne (by simp [i0, k2, idxSucc_val])
  have h1c : i1 ≠ idxCast k2 := Fin.ne_of_val_ne (by simp [i1, k2, idxCast_val])
  have h1s : i1 ≠ idxSucc k2 := Fin.ne_of_val_ne (by simp [i1, k2, idxSucc_val])
  exact ⟨algB i0 i1 h01 k2, mem_classB1_iff.mpr ⟨i0, i1, h01, k2, h0c, h0s, h1c, h1s, rfl⟩⟩

private lemma classB2_nonempty {n : ℕ} (hn : 4 ≤ n) : (classB2 n).Nonempty := by
  let k0 : Fin (n - 1) := ⟨0, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have hkj : idxSucc k0 < i2 := Fin.lt_def.mpr (by simp [k0, i2, idxSucc_val])
  exact ⟨algB (idxCast k0) i2 (lt_trans (idxCast_lt_idxSucc k0) hkj) k0,
    mem_classB2_iff.mpr (Or.inl (mem_classB2a_iff.mpr ⟨k0, i2, hkj, rfl⟩))⟩

private lemma classB3_nonempty {n : ℕ} (hn : 4 ≤ n) : (classB3 n).Nonempty := by
  let k0 : Fin (n - 1) := ⟨0, by omega⟩
  exact ⟨algB (idxCast k0) (idxSucc k0) (idxCast_lt_idxSucc k0) k0,
    mem_classB3_iff.mpr ⟨k0, rfl⟩⟩

private lemma classB4_nonempty {n : ℕ} (hn : 4 ≤ n) : (classB4 n).Nonempty := by
  let i0 : Fin n := ⟨0, by omega⟩
  let k1 : Fin (n - 1) := ⟨1, by omega⟩
  have hik : i0 < idxCast k1 := Fin.lt_def.mpr (by simp [i0, k1, idxCast_val])
  exact ⟨algB i0 (idxCast k1) hik k1,
    mem_classB4_iff.mpr (Or.inl (mem_classB4a_iff.mpr ⟨i0, k1, hik, rfl⟩))⟩

private lemma classC1_nonempty {n : ℕ} (hn : 4 ≤ n) : (classC1 n).Nonempty := by
  let k0 : Fin (n - 1) := ⟨0, by omega⟩
  let k2 : Fin (n - 1) := ⟨2, by omega⟩
  exact ⟨algC k0 k2, mem_classC1_iff.mpr ⟨k0, k2, by simp [k0, k2], rfl⟩⟩

private lemma classC2_nonempty {n : ℕ} (hn : 4 ≤ n) : (classC2 n).Nonempty := by
  let k0 : Fin (n - 1) := ⟨0, by omega⟩
  let k1 : Fin (n - 1) := ⟨1, by omega⟩
  exact ⟨algC k0 k1, mem_classC2_iff.mpr ⟨k0, k1, by simp [k0, k1], rfl⟩⟩

/-- The finite set of $\mathrm{SL}(n, \mathbb C)$-conjugacy classes of 2-dimensional standard
regular subalgebras of $\mathfrak{sl}(n, \mathbb C)$. -/
noncomputable def finsetDimTwoClasses (n : ℕ) : Finset (Quotient (slConjSetoid n)) := by
  classical
  exact (finsetDimTwo n).image (Quotient.mk (slConjSetoid n))

/-- For `4 ≤ n`, there are exactly `9` $\mathrm{SL}(n, \mathbb C)$-conjugacy classes of
2-dimensional standard regular subalgebras of $\mathfrak{sl}(n, \mathbb C)$. -/
theorem card_dimTwo_conjugacyClasses {n : ℕ} (hn : 4 ≤ n) :
    (finsetDimTwoClasses n).card = 9 := by
  classical
  obtain ⟨rA1, hrA1⟩ := classA1_nonempty hn
  obtain ⟨rA2, hrA2⟩ := classA2_nonempty hn
  obtain ⟨rA3, hrA3⟩ := classA3_nonempty hn
  obtain ⟨rB1, hrB1⟩ := classB1_nonempty hn
  obtain ⟨rB2, hrB2⟩ := classB2_nonempty hn
  obtain ⟨rB3, hrB3⟩ := classB3_nonempty hn
  obtain ⟨rB4, hrB4⟩ := classB4_nonempty hn
  obtain ⟨rC1, hrC1⟩ := classC1_nonempty hn
  obtain ⟨rC2, hrC2⟩ := classC2_nonempty hn
  let reps : List (LieSubalgebra ℂ (sl (Fin n) ℂ)) :=
    [rA1, rA2, rA3, rB1, rB2, rB3, rB4, rC1, rC2]
  have hmem_dimTwo : ∀ R ∈ reps, R ∈ finsetDimTwo n := by
    intro R hR
    rw [mem_finsetDimTwo_iff, isStdRegular_dim_two_iff]
    simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hrA1)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hrA2)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hrA3))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hrB1)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hrB2))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hrB3)))
    · exact Or.inl (Or.inl (Or.inr hrB4))
    · exact Or.inl (Or.inr hrC1)
    · exact Or.inr hrC2
  have himg : finsetDimTwoClasses n = (reps.map (Quotient.mk (slConjSetoid n))).toFinset := by
    rw [finsetDimTwoClasses]
    ext q
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨L, hL, rfl⟩
      have hL9 := (isStdRegular_dim_two_iff L).mp (mem_finsetDimTwo_iff.mp hL)
      rcases hL9 with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
      · exact ⟨rA1, by simp [reps],
          quotient_mk_slConjSetoid_eq_iff.mpr (isSLConjugate_of_mem_classA1 hrA1 h)⟩
      · exact ⟨rA2, by simp [reps],
          quotient_mk_slConjSetoid_eq_iff.mpr (isSLConjugate_of_mem_classA2 hrA2 h)⟩
      · exact ⟨rA3, by simp [reps],
          quotient_mk_slConjSetoid_eq_iff.mpr (isSLConjugate_of_mem_classA3 hrA3 h)⟩
      · exact ⟨rB1, by simp [reps],
          quotient_mk_slConjSetoid_eq_iff.mpr (isSLConjugate_of_mem_classB1 hrB1 h)⟩
      · exact ⟨rB2, by simp [reps],
          quotient_mk_slConjSetoid_eq_iff.mpr (isSLConjugate_of_mem_classB2 hrB2 h)⟩
      · exact ⟨rB3, by simp [reps],
          quotient_mk_slConjSetoid_eq_iff.mpr (isSLConjugate_of_mem_classB3 hrB3 h)⟩
      · exact ⟨rB4, by simp [reps],
          quotient_mk_slConjSetoid_eq_iff.mpr (isSLConjugate_of_mem_classB4 hrB4 h)⟩
      · exact ⟨rC1, by simp [reps],
          quotient_mk_slConjSetoid_eq_iff.mpr (isSLConjugate_of_mem_classC1 hrC1 h)⟩
      · exact ⟨rC2, by simp [reps],
          quotient_mk_slConjSetoid_eq_iff.mpr (isSLConjugate_of_mem_classC2 hrC2 h)⟩
    · rintro ⟨R, hR, rfl⟩
      exact ⟨R, hmem_dimTwo R hR, rfl⟩
  have hnodup_inv : (reps.map dimTwoInvariants).Nodup := by
    simp only [reps, List.map_cons, List.map_nil, dimTwoInvariants_A1 hrA1,
      dimTwoInvariants_A2 hrA2, dimTwoInvariants_A3 hrA3, dimTwoInvariants_B1 hrB1,
      dimTwoInvariants_B2 hrB2, dimTwoInvariants_B3 hrB3, dimTwoInvariants_B4 hrB4,
      dimTwoInvariants_C1 hrC1, dimTwoInvariants_C2 hrC2]
    decide
  have hnodup_q : (reps.map (Quotient.mk (slConjSetoid n))).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.Nodup.of_map dimTwoInvariants hnodup_inv)]
    intro R₁ hR₁ R₂ hR₂ heq
    have hconj : IsSLConjugate R₁ R₂ := quotient_mk_slConjSetoid_eq_iff.mp heq
    have hinv : dimTwoInvariants R₁ = dimTwoInvariants R₂ :=
      dimTwoInvariants_eq_of_isSLConjugate (mem_finsetDimTwo_iff.mp (hmem_dimTwo R₁ hR₁)).1
        (mem_finsetDimTwo_iff.mp (hmem_dimTwo R₂ hR₂)).1 hconj
    exact (List.nodup_map_iff_inj_on (List.Nodup.of_map dimTwoInvariants hnodup_inv)).mp
      hnodup_inv R₁ hR₁ R₂ hR₂ hinv
  rw [himg, List.toFinset_card_of_nodup hnodup_q, List.length_map]
  rfl

/-- Complete classification of 2-dimensional standard regular subalgebras of
$\mathfrak{sl}(n, \mathbb C)$ for `4 ≤ n`: all 9 families $A_1, A_2, A_3, B_1, B_2, B_3, B_4, C_1,
C_2$ are nonempty, two 2-dimensional standard regular subalgebras are conjugate if and only if they
lie in the same family, and there are exactly `9` conjugacy classes. -/
theorem dimTwo_complete_classification {n : ℕ} (hn : 4 ≤ n) :
    (classA1 n).Nonempty ∧ (classA2 n).Nonempty ∧ (classA3 n).Nonempty ∧
    (classB1 n).Nonempty ∧ (classB2 n).Nonempty ∧ (classB3 n).Nonempty ∧
    (classB4 n).Nonempty ∧ (classC1 n).Nonempty ∧ (classC2 n).Nonempty ∧
    (∀ L ∈ finsetDimTwo n, ∀ M ∈ finsetDimTwo n,
      IsSLConjugate L M ↔
        (L ∈ classA1 n ∧ M ∈ classA1 n) ∨
        (L ∈ classA2 n ∧ M ∈ classA2 n) ∨
        (L ∈ classA3 n ∧ M ∈ classA3 n) ∨
        (L ∈ classB1 n ∧ M ∈ classB1 n) ∨
        (L ∈ classB2 n ∧ M ∈ classB2 n) ∨
        (L ∈ classB3 n ∧ M ∈ classB3 n) ∨
        (L ∈ classB4 n ∧ M ∈ classB4 n) ∨
        (L ∈ classC1 n ∧ M ∈ classC1 n) ∨
        (L ∈ classC2 n ∧ M ∈ classC2 n)) ∧
    (finsetDimTwoClasses n).card = 9 :=
  ⟨classA1_nonempty hn, classA2_nonempty hn, classA3_nonempty hn,
   classB1_nonempty hn, classB2_nonempty hn, classB3_nonempty hn,
   classB4_nonempty hn, classC1_nonempty hn, classC2_nonempty hn,
   fun _ hL _ hM ↦
     dimTwo_conjugacy_classification (mem_finsetDimTwo_iff.mp hL) (mem_finsetDimTwo_iff.mp hM),
   card_dimTwo_conjugacyClasses hn⟩

end

end Papers.arxiv_2406_17833
