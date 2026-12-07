module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.Hermite

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic

/-!
# Hermite Matching Expansions

Formalizes the matching expansions of generalized Hermite polynomials from Section 2 (`prelims.tex`)
of Jones and Pesenti, *"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`).

## Main definitions

- `BlockPartialMatching`, `blockPartialMatchingSuccEquiv`

## Main results

- `eval_genHermitePoly_eq_sum_partialMatching` (Lemma `fact:hermite-matchings`)
- `sum_partialMatching_union_neg_one_pow`
- `prod_eval_genHermitePoly_eq_sum_blockPartialMatching` (Lemma `fact:hermite-product`)
-/

public section

noncomputable section

open Polynomial Finset Set
open scoped Nat BigOperators

namespace Papers.arxiv_2404_07881

section HermiteMatchings

/-- **Matching expansion of generalized Hermite polynomials** (`prelims.tex`,
Lemma `fact:hermite-matchings`):
$h_k(x; v) = \sum_{M \in \mathcal{M}(k)} (-1)^{|M|} v^{|M|} x^{k - 2|M|}$. -/
theorem eval_genHermitePoly_eq_sum_partialMatching (k : ℕ) (v x : ℝ) :
    (genHermitePoly k v).eval x =
      ∑ M : PartialMatching (Finset.univ : Finset (Fin k)),
        (-1 : ℝ) ^ M.edges.card * v ^ M.edges.card * x ^ (k - 2 * M.edges.card) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | k'
    · have hcard : Fintype.card (PartialMatching (Finset.univ : Finset (Fin 0))) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨PartialMatching.empty _, fun M ↦ ?_⟩
        ext e
        simp only [PartialMatching.edges_empty, Finset.notMem_empty, iff_false]
        intro he
        have hle : 2 * M.edges.card ≤ 0 := by simpa using M.two_mul_card_le
        have hpos : 0 < M.edges.card := Finset.card_pos.mpr ⟨e, he⟩
        omega
      have huniq : ∀ M : PartialMatching (Finset.univ : Finset (Fin 0)),
          M = PartialMatching.empty _ := fun M ↦
        (Fintype.card_eq_one_iff.mp hcard).choose_spec M |>.trans
          ((Fintype.card_eq_one_iff.mp hcard).choose_spec (PartialMatching.empty _)).symm
      rw [Finset.sum_eq_single (PartialMatching.empty _)
        (fun M _ hne ↦ False.elim (hne (huniq M))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp
    · have hcard : Fintype.card (PartialMatching (Finset.univ : Finset (Fin 1))) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨PartialMatching.empty _, fun M ↦ ?_⟩
        ext e
        simp only [PartialMatching.edges_empty, Finset.notMem_empty, iff_false]
        intro he
        have hle : 2 * M.edges.card ≤ 1 := by simpa using M.two_mul_card_le
        have hpos : 0 < M.edges.card := Finset.card_pos.mpr ⟨e, he⟩
        omega
      have huniq : ∀ M : PartialMatching (Finset.univ : Finset (Fin 1)),
          M = PartialMatching.empty _ := fun M ↦
        (Fintype.card_eq_one_iff.mp hcard).choose_spec M |>.trans
          ((Fintype.card_eq_one_iff.mp hcard).choose_spec (PartialMatching.empty _)).symm
      rw [genHermitePoly_one, eval_X,
        Finset.sum_eq_single (PartialMatching.empty _)
          (fun M _ hne ↦ False.elim (hne (huniq M))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp
    · rw [← (partialMatchingFinSuccEquiv (k' + 1)).symm.sum_comp, Fintype.sum_sum_type]
      have hleft : ∑ M' : PartialMatching (Finset.univ : Finset (Fin (k' + 1))),
          (-1 : ℝ) ^ ((partialMatchingFinSuccEquiv (k' + 1)).symm (Sum.inl M')).edges.card *
            v ^ ((partialMatchingFinSuccEquiv (k' + 1)).symm (Sum.inl M')).edges.card *
            x ^ (k' + 1 + 1 -
              2 * ((partialMatchingFinSuccEquiv (k' + 1)).symm (Sum.inl M')).edges.card) =
          x * (genHermitePoly (k' + 1) v).eval x := by
        rw [ih (k' + 1) (by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun M' _ ↦ ?_
        rw [partialMatchingFinSuccEquiv_symm_card_inl]
        have hle : 2 * M'.edges.card ≤ k' + 1 := by simpa using M'.two_mul_card_le
        have hexp : k' + 1 + 1 - 2 * M'.edges.card = (k' + 1 - 2 * M'.edges.card) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have hright : ∑ p : Σ i : Fin (k' + 1),
            PartialMatching ((Finset.univ : Finset (Fin (k' + 1))).erase i),
          (-1 : ℝ) ^ ((partialMatchingFinSuccEquiv (k' + 1)).symm (Sum.inr p)).edges.card *
            v ^ ((partialMatchingFinSuccEquiv (k' + 1)).symm (Sum.inr p)).edges.card *
            x ^ (k' + 1 + 1 -
              2 * ((partialMatchingFinSuccEquiv (k' + 1)).symm (Sum.inr p)).edges.card) =
          -(v * (derivative (genHermitePoly (k' + 1) v)).eval x) := by
        rw [Fintype.sum_sigma]
        have hsucc_emb : ∀ i : Fin (k' + 1),
            (Finset.univ : Finset (Fin k')).map (Fin.succAboveEmb i) =
              (Finset.univ : Finset (Fin (k' + 1))).erase i := by
          intro i
          ext y
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Fin.succAbove_ne i j,
            fun hy ↦ Fin.exists_succAbove_eq hy⟩
        have hterm : ∀ i : Fin (k' + 1),
            ∑ M' : PartialMatching ((Finset.univ : Finset (Fin (k' + 1))).erase i),
              (-1 : ℝ) ^
                  ((partialMatchingFinSuccEquiv (k' + 1)).symm (Sum.inr ⟨i, M'⟩)).edges.card *
                v ^ ((partialMatchingFinSuccEquiv (k' + 1)).symm (Sum.inr ⟨i, M'⟩)).edges.card *
                x ^ (k' + 1 + 1 -
                  2 * ((partialMatchingFinSuccEquiv (k' + 1)).symm (Sum.inr ⟨i, M'⟩)).edges.card) =
            -(v * (genHermitePoly k' v).eval x) := by
          intro i
          rw [← (partialMatchingEquivOfEmb (Fin.succAboveEmb i) (hsucc_emb i)).sum_comp]
          rw [ih k' (by omega), Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun M'' _ ↦ ?_
          rw [partialMatchingFinSuccEquiv_symm_card_inr, partialMatchingEquivOfEmb_card]
          have hexp : k' + 1 + 1 - 2 * (M''.edges.card + 1) = k' - 2 * M''.edges.card := by omega
          rw [hexp, pow_succ, pow_succ]
          ring
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          derivative_genHermitePoly_succ, eval_smul, smul_eq_mul]
        ring
      rw [hleft, hright, genHermitePoly_succ, eval_sub, eval_mul, eval_mul, eval_X, eval_C]
      ring

/-- Alternating sum over submatchings cancels every non-empty partial matching
(used in the proof of `lem:Ztau-hermite`). -/
theorem sum_partialMatching_union_neg_one_pow (d : ℕ)
    (f : PartialMatching (Finset.univ : Finset (Fin d)) → ℝ) :
    ∑ N : PartialMatching (Finset.univ : Finset (Fin d)),
      (-1 : ℝ) ^ N.edges.card *
        (∑ M : PartialMatching ((Finset.univ : Finset (Fin d)) \ N.covered),
          f { edges := N.edges ∪ M.edges
              subset_ground := fun e he ↦ (Finset.mem_union.mp he).elim
                (N.subset_ground e) (fun h ↦ (M.subset_ground e h).trans Finset.sdiff_subset)
              card_eq_two := fun e he ↦ (Finset.mem_union.mp he).elim
                (N.card_eq_two e) (M.card_eq_two e)
              disjoint_edges := by
                have hdisj_NM : ∀ e₁ ∈ N.edges, ∀ e₂ ∈ M.edges, Disjoint e₁ e₂ := by
                  intro e₁ he₁ e₂ he₂
                  rw [Finset.disjoint_left]
                  intro x hx₁ hx₂
                  have hx_cov : x ∈ N.covered := Finset.mem_biUnion.mpr ⟨e₁, he₁, hx₁⟩
                  exact (Finset.mem_sdiff.mp (M.subset_ground e₂ he₂ hx₂)).2 hx_cov
                intro e₁ he₁ e₂ he₂ hne
                rcases Finset.mem_union.mp he₁ with h₁ | h₁ <;>
                  rcases Finset.mem_union.mp he₂ with h₂ | h₂
                · exact N.disjoint_edges e₁ h₁ e₂ h₂ hne
                · exact hdisj_NM e₁ h₁ e₂ h₂
                · exact (hdisj_NM e₂ h₂ e₁ h₁).symm
                · exact M.disjoint_edges e₁ h₁ e₂ h₂ hne }) =
      f (PartialMatching.empty _) := by
  let S_pair := Σ N : PartialMatching (Finset.univ : Finset (Fin d)),
    PartialMatching ((Finset.univ : Finset (Fin d)) \ N.covered)
  let S_sub := Σ M' : PartialMatching (Finset.univ : Finset (Fin d)), ↥(M'.edges.powerset)
  let merge : S_pair → PartialMatching (Finset.univ : Finset (Fin d)) := fun p ↦
    { edges := p.1.edges ∪ p.2.edges
      subset_ground := fun e he ↦ (Finset.mem_union.mp he).elim
        (p.1.subset_ground e) (fun h ↦ (p.2.subset_ground e h).trans Finset.sdiff_subset)
      card_eq_two := fun e he ↦ (Finset.mem_union.mp he).elim
        (p.1.card_eq_two e) (p.2.card_eq_two e)
      disjoint_edges := by
        have hdisj_NM : ∀ e₁ ∈ p.1.edges, ∀ e₂ ∈ p.2.edges, Disjoint e₁ e₂ := by
          intro e₁ he₁ e₂ he₂
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          exact (Finset.mem_sdiff.mp (p.2.subset_ground e₂ he₂ hx₂)).2
            (Finset.mem_biUnion.mpr ⟨e₁, he₁, hx₁⟩)
        intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_union.mp he₁ with h₁ | h₁ <;>
          rcases Finset.mem_union.mp he₂ with h₂ | h₂
        · exact p.1.disjoint_edges e₁ h₁ e₂ h₂ hne
        · exact hdisj_NM e₁ h₁ e₂ h₂
        · exact (hdisj_NM e₂ h₂ e₁ h₁).symm
        · exact p.2.disjoint_edges e₁ h₁ e₂ h₂ hne }
  let eq_pair : S_pair ≃ S_sub :=
    { toFun := fun p ↦ ⟨merge p, ⟨p.1.edges, Finset.mem_powerset.mpr Finset.subset_union_left⟩⟩
      invFun := fun q ↦
        let N : PartialMatching (Finset.univ : Finset (Fin d)) :=
          { edges := q.2.1
            subset_ground := fun e he ↦ q.1.subset_ground e (Finset.mem_powerset.mp q.2.2 he)
            card_eq_two := fun e he ↦ q.1.card_eq_two e (Finset.mem_powerset.mp q.2.2 he)
            disjoint_edges := fun e₁ h₁ e₂ h₂ hne ↦ q.1.disjoint_edges e₁
              (Finset.mem_powerset.mp q.2.2 h₁) e₂ (Finset.mem_powerset.mp q.2.2 h₂) hne }
        ⟨N,
          { edges := q.1.edges \ q.2.1
            subset_ground := by
              intro e he
              have he_in := (Finset.mem_sdiff.mp he).1
              have he_not := (Finset.mem_sdiff.mp he).2
              intro x hx
              rw [Finset.mem_sdiff]
              refine ⟨Finset.mem_univ x, fun hcov ↦ ?_⟩
              obtain ⟨e₁, he₁, hx₁⟩ := Finset.mem_biUnion.mp hcov
              have he₁_in := Finset.mem_powerset.mp q.2.2 he₁
              have hne : e ≠ e₁ := fun h ↦ he_not (h ▸ he₁)
              exact Finset.disjoint_left.mp (q.1.disjoint_edges e he_in e₁ he₁_in hne) hx hx₁
            card_eq_two := fun e he ↦ q.1.card_eq_two e (Finset.mem_sdiff.mp he).1
            disjoint_edges := fun e₁ h₁ e₂ h₂ hne ↦ q.1.disjoint_edges e₁
              (Finset.mem_sdiff.mp h₁).1 e₂ (Finset.mem_sdiff.mp h₂).1 hne }⟩
      left_inv := fun ⟨N, M⟩ ↦ by
        have hdisj : Disjoint N.edges M.edges := by
          rw [Finset.disjoint_left]
          intro e heN heM
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [N.card_eq_two e heN]; norm_num)
          exact (Finset.mem_sdiff.mp (M.subset_ground e heM hx)).2
            (Finset.mem_biUnion.mpr ⟨e, heN, hx⟩)
        refine Sigma.ext (PartialMatching.ext rfl) (heq_of_eq (PartialMatching.ext ?_))
        exact Finset.union_sdiff_cancel_left hdisj
      right_inv := fun ⟨M', ⟨E, hE⟩⟩ ↦ by
        dsimp only
        have h1 : E ∪ (M'.edges \ E) = M'.edges :=
          Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hE)
        have hsig : ∀ (N' : PartialMatching (Finset.univ : Finset (Fin d)))
            (hN : N' = M') (F : ↥(N'.edges.powerset)), F.1 = E →
            (⟨N', F⟩ : S_sub) = ⟨M', ⟨E, hE⟩⟩ := by
          intro N' hN F hF
          subst hN
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext hF))
        exact hsig _ (PartialMatching.ext h1) _ rfl }
  have hrew : (∑ N : PartialMatching (Finset.univ : Finset (Fin d)),
      (-1 : ℝ) ^ N.edges.card *
        (∑ M : PartialMatching ((Finset.univ : Finset (Fin d)) \ N.covered),
          f (merge ⟨N, M⟩))) =
      ∑ p : S_pair, (-1 : ℝ) ^ p.1.edges.card * f (merge p) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hrew, ← eq_pair.symm.sum_comp, Fintype.sum_sigma]
  have hinner : ∀ M' : PartialMatching (Finset.univ : Finset (Fin d)),
      (∑ E : ↥(M'.edges.powerset), (-1 : ℝ) ^ (eq_pair.symm ⟨M', E⟩).1.edges.card *
        f (merge (eq_pair.symm ⟨M', E⟩))) =
      if M' = PartialMatching.empty _ then f (PartialMatching.empty _) else 0 := by
    intro M'
    have hmerge_eq : ∀ E : ↥(M'.edges.powerset), merge (eq_pair.symm ⟨M', E⟩) = M' := fun E ↦
      congrArg Sigma.fst (eq_pair.right_inv ⟨M', E⟩)
    simp_rw [hmerge_eq]
    have hcard_eq : ∀ E : ↥(M'.edges.powerset),
        (eq_pair.symm ⟨M', E⟩).1.edges.card = E.1.card := fun _ ↦ rfl
    simp_rw [hcard_eq, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort M'.edges.powerset (fun E ↦ (-1 : ℝ) ^ E.card)]
    have hpow_sum : ∀ s : Finset (Finset (Fin d)),
        (∑ E ∈ s.powerset, (-1 : ℝ) ^ E.card) = if s = ∅ then 1 else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union, ih,
          ite_eq_right (Finset.insert_ne_empty a s)]
        · have himg : (∑ E ∈ s.powerset.image (insert a), (-1 : ℝ) ^ E.card) =
              -(∑ E ∈ s.powerset, (-1 : ℝ) ^ E.card) := by
            rw [Finset.sum_image, ← Finset.sum_neg_distrib]
            · refine Finset.sum_congr rfl fun E hE ↦ ?_
              have haE : a ∉ E := fun h ↦ ha (Finset.mem_powerset.mp hE h)
              rw [Finset.card_insert_of_notMem haE, pow_succ]
              ring
            · intro E₁ h₁ E₂ h₂ heq
              have ha₁ : a ∉ E₁ := fun h ↦ ha (Finset.mem_powerset.mp h₁ h)
              have ha₂ : a ∉ E₂ := fun h ↦ ha (Finset.mem_powerset.mp h₂ h)
              exact (Finset.erase_insert ha₁).symm.trans ((congrArg (Finset.erase · a) heq).trans
                (Finset.erase_insert ha₂))
          rw [himg, ih]
          ring
        · rw [Finset.disjoint_left]
          intro E hE₁ hE₂
          obtain ⟨E', _, rfl⟩ := Finset.mem_image.mp hE₂
          exact ha (Finset.mem_powerset.mp hE₁ (Finset.mem_insert_self a E'))
    rw [hpow_sum]
    by_cases hM : M' = PartialMatching.empty _
    · subst hM; simp [PartialMatching.edges_empty]
    · have hne : M'.edges ≠ ∅ := fun h ↦
        hM (PartialMatching.ext (h.trans (PartialMatching.edges_empty _).symm))
      rw [ite_eq_right hne, ite_eq_right hM, zero_mul]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ (PartialMatching.empty _)]
  simp

private lemma X_mul_eval_genHermitePoly (k : ℕ) (v x : ℝ) :
    x * (genHermitePoly k v).eval x =
      (genHermitePoly (k + 1) v).eval x + (k : ℝ) * v * (genHermitePoly (k - 1) v).eval x := by
  simp only [genHermitePoly_succ, derivative_genHermitePoly, eval_sub, eval_mul, eval_X, eval_C,
    eval_smul, smul_eq_mul]
  ring

/-- Two-block product expansion for generalized Hermite polynomials (`prelims.tex`,
Lemma `fact:hermite-product` for $\ell = 2$). -/
theorem eval_genHermitePoly_mul_eval_genHermitePoly (m n : ℕ) (v x : ℝ) :
    (genHermitePoly m v).eval x * (genHermitePoly n v).eval x =
      ∑ r ∈ Finset.range (min m n + 1),
        (r.factorial : ℝ) * (Nat.choose m r : ℝ) * (Nat.choose n r : ℝ) *
          v ^ r * (genHermitePoly (m + n - 2 * r) v).eval x := by
  suffices h : ∀ m : ℕ, ∀ n : ℕ,
      (genHermitePoly m v).eval x * (genHermitePoly n v).eval x =
        ∑ r ∈ Finset.range (m + 1),
          (r.factorial : ℝ) * (Nat.choose m r : ℝ) * (Nat.choose n r : ℝ) *
            v ^ r * (genHermitePoly (m + n - 2 * r) v).eval x by
    rw [h m n]
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (min_le_left m n) 1)) ?_
    intro r hr hnot
    rw [Finset.mem_range] at hr hnot
    have hgt : min m n < r := by omega
    have hlt_n : n < r := by
      rcases lt_or_ge n m with hnm | hmn
      · rwa [min_eq_right hnm.le] at hgt
      · exfalso; rw [min_eq_left hmn] at hgt; omega
    simp [Nat.choose_eq_zero_of_lt hlt_n]
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n
    rcases m with _ | m
    · simp
    · rcases m with _ | m
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, Nat.choose_zero_right,
          Nat.choose_self, pow_zero, mul_one, Nat.factorial_one,
          Nat.choose_one_right, pow_one, genHermitePoly_one, eval_X, mul_zero, Nat.sub_zero]
        have hsub : 1 + n - 2 = n - 1 := by omega
        have hadd : 1 + n = n + 1 := Nat.add_comm 1 n
        rw [X_mul_eval_genHermitePoly, hsub, hadd]
        ring
      · have hrec : (genHermitePoly (m + 2) v).eval x * (genHermitePoly n v).eval x =
            x * ((genHermitePoly (m + 1) v).eval x * (genHermitePoly n v).eval x) -
              ((m + 1 : ℕ) : ℝ) * v *
                ((genHermitePoly m v).eval x * (genHermitePoly n v).eval x) := by
          rw [genHermitePoly_add_two, eval_sub, eval_mul, eval_X, eval_smul, eval_mul, eval_C,
            smul_eq_mul]
          ring
        rw [hrec, ih (m + 1) (by omega) n, ih m (by omega) n, Finset.mul_sum, Finset.mul_sum]
        have hx_term : ∀ r ∈ Finset.range (m + 2),
            x * ((r.factorial : ℝ) * (Nat.choose (m + 1) r : ℝ) * (Nat.choose n r : ℝ) *
              v ^ r * (genHermitePoly (m + 1 + n - 2 * r) v).eval x) =
            (r.factorial : ℝ) * (Nat.choose (m + 1) r : ℝ) * (Nat.choose n r : ℝ) *
              v ^ r * (genHermitePoly (m + 2 + n - 2 * r) v).eval x +
            ((m + 1 + n - 2 * r : ℕ) : ℝ) * (r.factorial : ℝ) * (Nat.choose (m + 1) r : ℝ) *
              (Nat.choose n r : ℝ) * v ^ (r + 1) *
              (genHermitePoly (m + 1 + n - 2 * r - 1) v).eval x := by
          intro r hr
          rw [Finset.mem_range] at hr
          have heq1 : x * ((r.factorial : ℝ) * (Nat.choose (m + 1) r : ℝ) * (Nat.choose n r : ℝ) *
              v ^ r * (genHermitePoly (m + 1 + n - 2 * r) v).eval x) =
              (r.factorial : ℝ) * (Nat.choose (m + 1) r : ℝ) * (Nat.choose n r : ℝ) *
                v ^ r * (x * (genHermitePoly (m + 1 + n - 2 * r) v).eval x) := by ring
          rw [heq1, X_mul_eval_genHermitePoly]
          rcases lt_or_ge (m + 1 + n) (2 * r) with hlt | hge
          · have hzero : m + 1 + n - 2 * r = 0 := Nat.sub_eq_zero_of_le hlt.le
            have hchoose : Nat.choose n r = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [hzero, hchoose]
          · have hexp : m + 1 + n - 2 * r + 1 = m + 2 + n - 2 * r := by omega
            rw [hexp, pow_succ]
            ring
        rw [Finset.sum_congr rfl hx_term, Finset.sum_add_distrib]
        let A : ℕ → ℝ := fun r ↦ (r.factorial : ℝ) * (Nat.choose (m + 1) r : ℝ) *
          (Nat.choose n r : ℝ) * v ^ r * (genHermitePoly (m + 2 + n - 2 * r) v).eval x
        let B : ℕ → ℝ := fun r ↦ ((m + 1 + n - 2 * r : ℕ) : ℝ) * (r.factorial : ℝ) *
          (Nat.choose (m + 1) r : ℝ) * (Nat.choose n r : ℝ) * v ^ (r + 1) *
          (genHermitePoly (m + 1 + n - 2 * r - 1) v).eval x
        let C : ℕ → ℝ := fun r ↦ ((m + 1 : ℕ) : ℝ) * v *
          ((r.factorial : ℝ) * (Nat.choose m r : ℝ) * (Nat.choose n r : ℝ) *
            v ^ r * (genHermitePoly (m + n - 2 * r) v).eval x)
        change (∑ r ∈ Finset.range (m + 2), A r) + (∑ r ∈ Finset.range (m + 2), B r) -
          (∑ r ∈ Finset.range (m + 1), C r) =
          ∑ r ∈ Finset.range (m + 3),
            (r.factorial : ℝ) * (Nat.choose (m + 2) r : ℝ) * (Nat.choose n r : ℝ) *
              v ^ r * (genHermitePoly (m + 2 + n - 2 * r) v).eval x
        have hBC : (∑ r ∈ Finset.range (m + 2), B r) - (∑ r ∈ Finset.range (m + 1), C r) =
            ∑ r ∈ Finset.range (m + 2),
              (((r + 1).factorial : ℝ) * (Nat.choose (m + 1) r : ℝ) *
                (Nat.choose n (r + 1) : ℝ) * v ^ (r + 1) *
                (genHermitePoly (m + 2 + n - 2 * (r + 1)) v).eval x) := by
          rw [Finset.sum_range_succ (f := B) (m + 1), add_sub_right_comm, ← Finset.sum_sub_distrib]
          have hlast : B (m + 1) = ((m + 2).factorial : ℝ) * (Nat.choose (m + 1) (m + 1) : ℝ) *
              (Nat.choose n (m + 2) : ℝ) * v ^ (m + 2) *
              (genHermitePoly (m + 2 + n - 2 * (m + 2)) v).eval x := by
            rcases lt_or_ge n (m + 2) with hnm | hmn
            · have hzero : m + 1 + n - 2 * (m + 1) = 0 := by omega
              have hc2 : Nat.choose n (m + 2) = 0 := Nat.choose_eq_zero_of_lt hnm
              simp [B, hzero, hc2]
            · have heq_exp : m + 1 + n - 2 * (m + 1) - 1 = m + 2 + n - 2 * (m + 2) := by omega
              have hdiff : m + 1 + n - 2 * (m + 1) = n - (m + 1) := by omega
              have hch : (n - (m + 1)) * Nat.choose n (m + 1) =
                  (m + 2) * Nat.choose n (m + 2) := by
                simpa [Nat.mul_comm] using (Nat.choose_succ_right_eq n (m + 1)).symm
              have hchR : ((m + 1 + n - 2 * (m + 1) : ℕ) : ℝ) * (Nat.choose n (m + 1) : ℝ) =
                  ((m + 2 : ℕ) : ℝ) * (Nat.choose n (m + 2) : ℝ) := by
                rw [hdiff]
                exact_mod_cast hch
              simp only [B, Nat.choose_self, Nat.cast_one, mul_one, heq_exp]
              calc ((m + 1 + n - 2 * (m + 1) : ℕ) : ℝ) * ((m + 1).factorial : ℝ) *
                    (Nat.choose n (m + 1) : ℝ) * v ^ (m + 1 + 1) *
                    (genHermitePoly (m + 2 + n - 2 * (m + 2)) v).eval x
                _ = ((m + 1).factorial : ℝ) *
                      (((m + 1 + n - 2 * (m + 1) : ℕ) : ℝ) * (Nat.choose n (m + 1) : ℝ)) *
                      v ^ (m + 2) * (genHermitePoly (m + 2 + n - 2 * (m + 2)) v).eval x := by ring
                _ = ((m + 1).factorial : ℝ) * (((m + 2 : ℕ) : ℝ) * (Nat.choose n (m + 2) : ℝ)) *
                      v ^ (m + 2) * (genHermitePoly (m + 2 + n - 2 * (m + 2)) v).eval x := by
                    rw [hchR]
                _ = ((m + 2).factorial : ℝ) * (Nat.choose n (m + 2) : ℝ) * v ^ (m + 2) *
                      (genHermitePoly (m + 2 + n - 2 * (m + 2)) v).eval x := by
                    rw [Nat.factorial_succ (m + 1)]; push_cast; ring
          rw [hlast, Finset.sum_range_succ _ (m + 1)]
          congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_range] at hr
          rcases lt_or_ge n (r + 1) with hnr | hnr
          · have hc : Nat.choose n (r + 1) = 0 := Nat.choose_eq_zero_of_lt hnr
            rcases lt_or_ge n r with hnr0 | hle
            · simp [B, C, hc, Nat.choose_eq_zero_of_lt hnr0]
            · have hrn : r = n := by omega
              subst hrn
              have hzero : m + 1 + r - 2 * r = m + 1 - r := by omega
              have hch1 : ((m + 1 - r) * Nat.choose (m + 1) r : ℕ) =
                  (m + 1) * Nat.choose m r := by
                rw [Nat.mul_comm, ← Nat.choose_succ_right_eq (m + 1) r,
                  ← Nat.add_one_mul_choose_eq m r]
              have hch1R : ((m + 1 + r - 2 * r : ℕ) : ℝ) * (Nat.choose (m + 1) r : ℝ) =
                  ((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ) := by
                rw [hzero]
                exact_mod_cast hch1
              have hexp : m + 1 + r - 2 * r - 1 = m + r - 2 * r := by omega
              simp only [B, C, hc, Nat.cast_zero, mul_zero, zero_mul, hexp]
              calc ((m + 1 + r - 2 * r : ℕ) : ℝ) * (r.factorial : ℝ) *
                    (Nat.choose (m + 1) r : ℝ) * (Nat.choose r r : ℝ) * v ^ (r + 1) *
                    (genHermitePoly (m + r - 2 * r) v).eval x -
                    ((m + 1 : ℕ) : ℝ) * v * ((r.factorial : ℝ) * (Nat.choose m r : ℝ) *
                      (Nat.choose r r : ℝ) * v ^ r * (genHermitePoly (m + r - 2 * r) v).eval x)
                _ = (r.factorial : ℝ) * (Nat.choose r r : ℝ) * v ^ (r + 1) *
                      (genHermitePoly (m + r - 2 * r) v).eval x *
                      (((m + 1 + r - 2 * r : ℕ) : ℝ) * (Nat.choose (m + 1) r : ℝ) -
                        ((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ)) := by
                    rw [pow_succ]; ring
                _ = 0 := by rw [hch1R]; ring
          · have hexp1 : m + 1 + n - 2 * r - 1 = m + 2 + n - 2 * (r + 1) := by omega
            have hexp2 : m + n - 2 * r = m + 2 + n - 2 * (r + 1) := by omega
            have hident : (m + 1 + n - 2 * r) * Nat.choose (m + 1) r * Nat.choose n r -
                (m + 1) * Nat.choose m r * Nat.choose n r =
                (r + 1) * Nat.choose (m + 1) r * Nat.choose n (r + 1) := by
              have hstep1 : (m + 1 + n - 2 * r) * Nat.choose (m + 1) r =
                  (m + 1 - r) * Nat.choose (m + 1) r + (n - r) * Nat.choose (m + 1) r := by
                rw [← Nat.add_mul]
                congr 1
                omega
              have hstep2 : (m + 1 - r) * Nat.choose (m + 1) r = (m + 1) * Nat.choose m r := by
                rw [Nat.mul_comm, ← Nat.choose_succ_right_eq (m + 1) r,
                  ← Nat.add_one_mul_choose_eq m r]
              rw [hstep1, hstep2, Nat.add_mul, Nat.add_sub_cancel_left]
              calc (n - r) * Nat.choose (m + 1) r * Nat.choose n r
                _ = Nat.choose (m + 1) r * (Nat.choose n r * (n - r)) := by ring
                _ = Nat.choose (m + 1) r * (Nat.choose n (r + 1) * (r + 1)) := by
                    rw [← Nat.choose_succ_right_eq n r]
                _ = (r + 1) * Nat.choose (m + 1) r * Nat.choose n (r + 1) := by ring
            have hidentR : ((m + 1 + n - 2 * r : ℕ) : ℝ) * (Nat.choose (m + 1) r : ℝ) *
                (Nat.choose n r : ℝ) -
                ((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ) * (Nat.choose n r : ℝ) =
                ((r + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) r : ℝ) * (Nat.choose n (r + 1) : ℝ) := by
              have hle_sub : (m + 1) * Nat.choose m r * Nat.choose n r ≤
                  (m + 1 + n - 2 * r) * Nat.choose (m + 1) r * Nat.choose n r := by
                have hle_coef : (m + 1) * Nat.choose m r ≤
                    (m + 1 + n - 2 * r) * Nat.choose (m + 1) r := by
                  rw [Nat.add_one_mul_choose_eq m r, Nat.choose_succ_right_eq (m + 1) r,
                    Nat.mul_comm]
                  exact Nat.mul_le_mul_right _ (by omega)
                exact Nat.mul_le_mul_right _ hle_coef
              have hcast := congrArg (Nat.cast (R := ℝ)) hident
              rw [Nat.cast_sub hle_sub] at hcast
              push_cast at hcast ⊢
              exact hcast
            simp only [B, C, hexp1, hexp2]
            calc ((m + 1 + n - 2 * r : ℕ) : ℝ) * (r.factorial : ℝ) *
                  (Nat.choose (m + 1) r : ℝ) * (Nat.choose n r : ℝ) * v ^ (r + 1) *
                  (genHermitePoly (m + 2 + n - 2 * (r + 1)) v).eval x -
                  ((m + 1 : ℕ) : ℝ) * v * ((r.factorial : ℝ) * (Nat.choose m r : ℝ) *
                    (Nat.choose n r : ℝ) * v ^ r *
                    (genHermitePoly (m + 2 + n - 2 * (r + 1)) v).eval x)
              _ = (r.factorial : ℝ) * v ^ (r + 1) *
                    (genHermitePoly (m + 2 + n - 2 * (r + 1)) v).eval x *
                    (((m + 1 + n - 2 * r : ℕ) : ℝ) * (Nat.choose (m + 1) r : ℝ) *
                      (Nat.choose n r : ℝ) -
                      ((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ) * (Nat.choose n r : ℝ)) := by
                  rw [pow_succ]; ring
              _ = (r.factorial : ℝ) * v ^ (r + 1) *
                    (genHermitePoly (m + 2 + n - 2 * (r + 1)) v).eval x *
                    (((r + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) r : ℝ) *
                      (Nat.choose n (r + 1) : ℝ)) := by rw [hidentR]
              _ = ((r + 1).factorial : ℝ) * (Nat.choose (m + 1) r : ℝ) *
                    (Nat.choose n (r + 1) : ℝ) * v ^ (r + 1) *
                    (genHermitePoly (m + 2 + n - 2 * (r + 1)) v).eval x := by
                  rw [Nat.factorial_succ]; push_cast; ring
        rw [add_sub_assoc, hBC]
        rw [Finset.sum_range_succ' (f := A) (m + 1)]
        let D : ℕ → ℝ := fun r ↦ (r.factorial : ℝ) * (Nat.choose (m + 2) r : ℝ) *
          (Nat.choose n r : ℝ) * v ^ r * (genHermitePoly (m + 2 + n - 2 * r) v).eval x
        change (∑ r ∈ Finset.range (m + 1), A (r + 1)) + A 0 +
          ∑ r ∈ Finset.range (m + 2),
            (((r + 1).factorial : ℝ) * (Nat.choose (m + 1) r : ℝ) *
              (Nat.choose n (r + 1) : ℝ) * v ^ (r + 1) *
              (genHermitePoly (m + 2 + n - 2 * (r + 1)) v).eval x) =
          ∑ r ∈ Finset.range (m + 3), D r
        have hA0 : A 0 = D 0 := by simp [A, D]
        have hAm : ((m + 2).factorial : ℝ) * (Nat.choose (m + 1) (m + 1) : ℝ) *
            (Nat.choose n (m + 2) : ℝ) * v ^ (m + 2) *
            (genHermitePoly (m + 2 + n - 2 * (m + 2)) v).eval x = D (m + 2) := by
          simp [D]
        rw [add_comm (∑ r ∈ Finset.range (m + 1), A (r + 1)) (A 0),
          Finset.sum_range_succ _ (m + 1), add_assoc (A 0),
          ← add_assoc (∑ r ∈ Finset.range (m + 1), A (r + 1)), ← Finset.sum_add_distrib,
          Finset.sum_range_succ D (m + 2), Finset.sum_range_succ' D (m + 1),
          add_comm _ (D 0), add_assoc (D 0), hA0, hAm]
        congr 2
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [A, D, Nat.choose_succ_succ]
        push_cast
        ring

/-- A block partial matching on $\ell$ blocks of sizes $k_1, \dots, k_\ell$: a partial matching
on $\bigsqcup_{i=1}^\ell [k_i]$ in which no edge connects two vertices from the same block
(`prelims.tex`, Lemma `fact:hermite-product`, $\mathcal{M}(k_1, \dots, k_\ell)$). -/
@[ext]
structure BlockPartialMatching {l : ℕ} (k : Fin l → ℕ) extends
    PartialMatching (Finset.univ : Finset (Σ i : Fin l, Fin (k i))) where
  /-- No matching edge connects two vertices from the same block. -/
  inter_block : ∀ e ∈ edges, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x.1 ≠ y.1

instance {l : ℕ} (k : Fin l → ℕ) : DecidableEq (BlockPartialMatching k) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.edges = M₂.edges) BlockPartialMatching.ext_iff.symm

instance {l : ℕ} (k : Fin l → ℕ) : Fintype (BlockPartialMatching k) :=
  Fintype.ofInjective (fun M : BlockPartialMatching k ↦ M.toPartialMatching)
    fun _ _ h ↦ BlockPartialMatching.ext (congrArg PartialMatching.edges h)

/-- Decomposition of a block partial matching on `Fin (l + 1)` blocks into:
(1) a block partial matching $M_1$ on the first $l$ blocks,
(2) a subset $A$ of vertices in the first $l$ blocks not covered by $M_1$, and
(3) an injective map $f : A \hookrightarrow \mathrm{Fin}(k_{\mathrm{last}})$ pairing $A$ with the
last block. -/
def blockPartialMatchingSuccEquiv {l : ℕ} (k : Fin (l + 1) → ℕ) :
    BlockPartialMatching k ≃
      Σ (M₁ : BlockPartialMatching (fun i : Fin l ↦ k i.castSucc)),
        Σ (A : ↥((Finset.univ \ M₁.covered).powerset)),
          (↥A.1 ↪ Fin (k (Fin.last l))) := by
  let k' : Fin l → ℕ := fun i ↦ k i.castSucc
  let m : ℕ := k (Fin.last l)
  have hemb₁_inj : Function.Injective
      (fun p : (Σ i : Fin l, Fin (k' i)) ↦
        (⟨p.1.castSucc, p.2⟩ : Σ i : Fin (l + 1), Fin (k i))) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have h1 : i₁ = i₂ := Fin.castSucc_inj.mp (congrArg Sigma.fst h)
    subst h1
    obtain rfl := eq_of_heq (Sigma.mk.inj h).2
    rfl
  let emb₁ : (Σ i : Fin l, Fin (k' i)) ↪ (Σ i : Fin (l + 1), Fin (k i)) :=
    ⟨fun p ↦ ⟨p.1.castSucc, p.2⟩, hemb₁_inj⟩
  have hemb₂_inj : Function.Injective
      (fun b : Fin m ↦ (⟨Fin.last l, b⟩ : Σ i : Fin (l + 1), Fin (k i))) := by
    intro b₁ b₂ h; cases h; rfl
  let emb₂ : Fin m ↪ (Σ i : Fin (l + 1), Fin (k i)) :=
    ⟨fun b ↦ ⟨Fin.last l, b⟩, hemb₂_inj⟩
  have hemb_disj : ∀ u b, emb₁ u ≠ emb₂ b := by
    intro u b h
    exact Fin.castSucc_ne_last u.1 (congrArg Sigma.fst h)
  have hpair_cases : ∀ (M : BlockPartialMatching k) {e}, e ∈ M.edges →
      (∃ u₁ u₂, u₁ ≠ u₂ ∧ e = {emb₁ u₁, emb₁ u₂}) ∨
      (∃ u b, e = {emb₁ u, emb₂ b}) := by
    intro M e he
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (M.card_eq_two e he)
    have hblk : x.1 ≠ y.1 := M.inter_block {x, y} he x (Finset.mem_insert_self _ _)
      y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hxy
    rcases x with ⟨ix, jx⟩
    rcases y with ⟨iy, jy⟩
    by_cases hix : ix = Fin.last l
    · subst hix
      have hiy_ne : iy ≠ Fin.last l := hblk.symm
      obtain ⟨iy', rfl⟩ := Fin.exists_castSucc_eq.mpr hiy_ne
      exact Or.inr ⟨⟨iy', jy⟩, jx, Finset.pair_comm _ _⟩
    · obtain ⟨ix', rfl⟩ := Fin.exists_castSucc_eq.mpr hix
      by_cases hiy : iy = Fin.last l
      · subst hiy
        exact Or.inr ⟨⟨ix', jx⟩, jy, rfl⟩
      · obtain ⟨iy', rfl⟩ := Fin.exists_castSucc_eq.mpr hiy
        refine Or.inl ⟨⟨ix', jx⟩, ⟨iy', jy⟩, ?_, rfl⟩
        intro heq
        exact hxy (congrArg emb₁ heq)
  let pull₁ : Finset (Σ i : Fin (l + 1), Fin (k i)) → Finset (Σ i : Fin l, Fin (k' i)) :=
    fun e ↦ Finset.univ.filter (fun u ↦ emb₁ u ∈ e)
  refine
    { toFun := fun M ↦
        let E₁ := M.edges.filter (fun e ↦ ∀ z ∈ e, z.1 ≠ Fin.last l)
        let M₁ : BlockPartialMatching k' :=
          { edges := E₁.image pull₁
            subset_ground := fun _ _ ↦ Finset.subset_univ _
            card_eq_two := by
              intro e' he'
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
              have heM : e ∈ M.edges := (Finset.mem_filter.mp he).1
              have hall : ∀ z ∈ e, z.1 ≠ Fin.last l := (Finset.mem_filter.mp he).2
              rcases hpair_cases M heM with ⟨u₁, u₂, hu12, rfl⟩ | ⟨u, b, rfl⟩
              · have hpull : pull₁ {emb₁ u₁, emb₁ u₂} = {u₁, u₂} := by
                  ext u
                  simp [pull₁, emb₁.injective.eq_iff]
                rw [hpull]
                exact Finset.card_pair hu12
              · exact False.elim (hall (emb₂ b) (by simp) rfl)
            disjoint_edges := by
              intro e₁' he₁' e₂' he₂' hne'
              obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp he₁'
              obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp he₂'
              have hne12 : e₁ ≠ e₂ := fun h ↦ hne' (by subst h; rfl)
              have hdisj := M.disjoint_edges e₁ (Finset.mem_filter.mp he₁).1
                e₂ (Finset.mem_filter.mp he₂).1 hne12
              rw [Finset.disjoint_left]
              intro u hu₁ hu₂
              exact Finset.disjoint_left.mp hdisj
                (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
            inter_block := by
              intro e' he' u₁ hu₁ u₂ hu₂ hu12
              obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
              have hblk := M.inter_block e (Finset.mem_filter.mp he).1
                (emb₁ u₁) (Finset.mem_filter.mp hu₁).2
                (emb₁ u₂) (Finset.mem_filter.mp hu₂).2 (fun h ↦ hu12 (emb₁.injective h))
              intro h1
              exact hblk (congrArg Fin.castSucc h1) }
        let A : Finset (Σ i : Fin l, Fin (k' i)) :=
          Finset.univ.filter (fun u ↦ ∃ b : Fin m, ({emb₁ u, emb₂ b} : Finset _) ∈ M.edges)
        have hA_sub : A ⊆ Finset.univ \ M₁.covered := by
          intro u hu
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ u, fun hcov ↦ ?_⟩
          obtain ⟨b, hbM⟩ := (Finset.mem_filter.mp hu).2
          obtain ⟨e', he', hu_in⟩ := Finset.mem_biUnion.mp hcov
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
          have heM := (Finset.mem_filter.mp he).1
          have hall := (Finset.mem_filter.mp he).2
          have hne : e ≠ {emb₁ u, emb₂ b} := fun h ↦ hall (emb₂ b) (h ▸ by simp) rfl
          exact Finset.disjoint_left.mp (M.disjoint_edges e heM {emb₁ u, emb₂ b} hbM hne)
            (Finset.mem_filter.mp hu_in).2 (by simp)
        let f : ↥A → Fin m := fun u ↦ Classical.choose (Finset.mem_filter.mp u.2).2
        have hf_inj : Function.Injective f := by
          intro u₁ u₂ hfeq
          have h1 : ({emb₁ u₁.1, emb₂ (f u₁)} : Finset _) ∈ M.edges :=
            Classical.choose_spec (Finset.mem_filter.mp u₁.2).2
          have h2 : ({emb₁ u₂.1, emb₂ (f u₂)} : Finset _) ∈ M.edges :=
            Classical.choose_spec (Finset.mem_filter.mp u₂.2).2
          rw [hfeq] at h1
          by_contra hne
          have hne_edge : ({emb₁ u₁.1, emb₂ (f u₂)} : Finset _) ≠ {emb₁ u₂.1, emb₂ (f u₂)} := by
            intro heq
            have hmem : emb₁ u₁.1 ∈ ({emb₁ u₂.1, emb₂ (f u₂)} : Finset _) := by
              rw [← heq]; simp
            rcases Finset.mem_insert.mp hmem with h | h
            · exact hne (Subtype.ext (emb₁.injective h))
            · exact hemb_disj u₁.1 (f u₂) (Finset.mem_singleton.mp h)
          exact Finset.disjoint_left.mp (M.disjoint_edges _ h1 _ h2 hne_edge)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        ⟨M₁, ⟨A, Finset.mem_powerset.mpr hA_sub⟩, ⟨f, hf_inj⟩⟩
      invFun := fun ⟨M₁, ⟨A, hA_pow⟩, f⟩ ↦
        have hA_sub : A ⊆ Finset.univ \ M₁.covered := Finset.mem_powerset.mp hA_pow
        let M₁_lift := M₁.toPartialMatching.mapEmb emb₁ (Finset.subset_univ _)
        let cross : Finset (Finset (Σ i : Fin (l + 1), Fin (k i))) :=
          A.attach.image (fun u ↦ {emb₁ u.1, emb₂ (f u)})
        have hcross_disj_M₁ : ∀ e₁ ∈ M₁_lift.edges, ∀ e₂ ∈ cross, Disjoint e₁ e₂ := by
          intro e₁ he₁ e₂ he₂
          obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_map.mp he₁
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he₂
          rw [Finset.disjoint_left]
          intro z hz₁ hz₂
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz₁
          rcases Finset.mem_insert.mp hz₂ with h | h
          · have hw_eq : w = u.1 := emb₁.injective h
            subst hw_eq
            exact (Finset.mem_sdiff.mp (hA_sub u.2)).2
              (Finset.mem_biUnion.mpr ⟨e₁', he₁', hw⟩)
          · exact hemb_disj w (f u) (Finset.mem_singleton.mp h)
        { edges := M₁_lift.edges ∪ cross
          subset_ground := fun _ _ ↦ Finset.subset_univ _
          card_eq_two := by
            intro e he
            rcases Finset.mem_union.mp he with he₁ | he₂
            · exact M₁_lift.card_eq_two e he₁
            · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he₂
              exact Finset.card_pair (hemb_disj u.1 (f u))
          disjoint_edges := by
            intro e₁ he₁ e₂ he₂ hne
            rcases Finset.mem_union.mp he₁ with h₁ | h₁ <;>
              rcases Finset.mem_union.mp he₂ with h₂ | h₂
            · exact M₁_lift.disjoint_edges e₁ h₁ e₂ h₂ hne
            · exact hcross_disj_M₁ e₁ h₁ e₂ h₂
            · exact (hcross_disj_M₁ e₂ h₂ e₁ h₁).symm
            · obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h₁
              obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp h₂
              have hu12 : u₁ ≠ u₂ := fun h ↦ hne (by subst h; rfl)
              rw [Finset.disjoint_left]
              intro z hz₁ hz₂
              rcases Finset.mem_insert.mp hz₁ with rfl | hz₁' <;>
                rcases Finset.mem_insert.mp hz₂ with h2 | hz₂'
              · exact hu12 (Subtype.ext (emb₁.injective h2))
              · exact hemb_disj u₁.1 (f u₂) (Finset.mem_singleton.mp hz₂')
              · rw [h2] at hz₁'
                exact hemb_disj u₂.1 (f u₁) (Finset.mem_singleton.mp hz₁')
              · have hf12 : f u₁ = f u₂ :=
                  emb₂.injective ((Finset.mem_singleton.mp hz₁').symm.trans
                    (Finset.mem_singleton.mp hz₂'))
                exact hu12 (f.injective hf12)
          inter_block := by
            intro e he x hx y hy hxy
            rcases Finset.mem_union.mp he with he₁ | he₂
            · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he₁
              obtain ⟨ux, hux, rfl⟩ := Finset.mem_map.mp hx
              obtain ⟨uy, huy, rfl⟩ := Finset.mem_map.mp hy
              have hblk := M₁.inter_block e' he' ux hux uy huy (fun h ↦ hxy (by subst h; rfl))
              intro h1
              exact hblk (Fin.castSucc_inj.mp h1)
            · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he₂
              rcases Finset.mem_insert.mp hx with rfl | hx' <;>
                rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact False.elim (hxy rfl)
              · rw [Finset.mem_singleton.mp hy']
                exact Fin.castSucc_ne_last u.1.1
              · rw [Finset.mem_singleton.mp hx']
                exact (Fin.castSucc_ne_last u.1.1).symm
              · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy'] at hxy
                exact False.elim (hxy rfl) }
      left_inv := fun M ↦ by
        ext e
        simp only [PartialMatching.mapEmb_edges, Finset.mem_union, Finset.mem_map, Finset.mem_image,
          Finset.mem_filter, Finset.mem_attach, true_and]
        constructor
        · rintro (⟨e', ⟨e₁, ⟨he₁M, hall⟩, rfl⟩, rfl⟩ | ⟨u, rfl⟩)
          · rcases hpair_cases M he₁M with ⟨u₁, u₂, _, rfl⟩ | ⟨u, b, rfl⟩
            · have hpull : pull₁ {emb₁ u₁, emb₁ u₂} = {u₁, u₂} := by
                ext w; simp [pull₁]
              simpa [hpull] using he₁M
            · exact False.elim (hall (emb₂ b) (by simp) rfl)
          · exact Classical.choose_spec (Finset.mem_filter.mp u.2).2
        · intro heM
          rcases hpair_cases M heM with ⟨u₁, u₂, _, rfl⟩ | ⟨u, b, rfl⟩
          · left
            have hpull : pull₁ {emb₁ u₁, emb₁ u₂} = {u₁, u₂} := by
              ext w; simp [pull₁]
            refine ⟨{u₁, u₂}, ⟨{emb₁ u₁, emb₁ u₂}, ⟨heM, ?_⟩, hpull⟩, ?_⟩
            · intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Fin.castSucc_ne_last u₁.1
              · rw [Finset.mem_singleton.mp hz']; exact Fin.castSucc_ne_last u₂.1
            · simp
          · right
            have huA : u ∈ Finset.univ.filter (fun w ↦
                ∃ b' : Fin m, ({emb₁ w, emb₂ b'} : Finset _) ∈ M.edges) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨b, heM⟩⟩
            let u' : ↥(Finset.univ.filter (fun w ↦
                ∃ b' : Fin m, ({emb₁ w, emb₂ b'} : Finset _) ∈ M.edges)) := ⟨u, huA⟩
            have hb_spec : ({emb₁ u, emb₂ (Classical.choose (Finset.mem_filter.mp u'.2).2)} :
                Finset _) ∈ M.edges := Classical.choose_spec (Finset.mem_filter.mp u'.2).2
            have hb_eq : Classical.choose (Finset.mem_filter.mp u'.2).2 = b := by
              by_contra hne
              have hne_e : ({emb₁ u, emb₂ (Classical.choose (Finset.mem_filter.mp u'.2).2)} :
                  Finset _) ≠ {emb₁ u, emb₂ b} := by
                intro heq
                have hmem : emb₂ b ∈ ({emb₁ u, emb₂ (Classical.choose
                    (Finset.mem_filter.mp u'.2).2)} : Finset _) := by rw [heq]; simp
                rcases Finset.mem_insert.mp hmem with h | h
                · exact hemb_disj u b h.symm
                · exact hne (emb₂.injective (Finset.mem_singleton.mp h).symm)
              exact Finset.disjoint_left.mp (M.disjoint_edges _ hb_spec _ heM hne_e)
                (Finset.mem_insert_self (emb₁ u) _) (Finset.mem_insert_self (emb₁ u) _)
            exact ⟨u', congrArg (fun b' ↦ ({emb₁ u, emb₂ b'} : Finset _)) hb_eq⟩
      right_inv := fun ⟨M₁, ⟨A, hA_pow⟩, f⟩ ↦ by
        dsimp only
        let E_tot : Finset (Finset (Σ i : Fin (l + 1), Fin (k i))) :=
          (M₁.toPartialMatching.mapEmb emb₁ (Finset.subset_univ _)).edges ∪
            A.attach.image (fun u ↦ {emb₁ u.1, emb₂ (f u)})
        have hA_eq : Finset.univ.filter (fun u ↦ ∃ b : Fin m,
            ({emb₁ u, emb₂ b} : Finset _) ∈ E_tot) = A := by
          ext u
          simp only [E_tot, PartialMatching.mapEmb_edges, finsetMapEmb_apply, Finset.mem_filter,
            Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map, Finset.mem_image,
            Finset.mem_attach]
          constructor
          · rintro ⟨b, ⟨e', _, heq⟩ | ⟨w, heq⟩⟩
            · change e'.map emb₁ = _ at heq
              have hlast : emb₂ b ∈ e'.map emb₁ := by rw [heq]; simp
              obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hlast
              exact False.elim (hemb_disj z b hz)
            · have hmem : emb₁ u ∈ ({emb₁ w.1, emb₂ (f w)} : Finset _) := by rw [heq]; simp
              rcases Finset.mem_insert.mp hmem with h | h
              · exact emb₁.injective h ▸ w.2
              · exact False.elim (hemb_disj u (f w) (Finset.mem_singleton.mp h))
          · intro hu
            exact ⟨f ⟨u, hu⟩, Or.inr ⟨⟨u, hu⟩, rfl⟩⟩
        have hsig_eq : ∀ (M₁' : BlockPartialMatching k') (hM : M₁' = M₁)
            (B : ↥((Finset.univ \ M₁'.covered).powerset))
            (g : ↥B.1 ↪ Fin m) (hBA : B.1 = A),
            (∀ (u : ↥A), g ⟨u.1, by rw [hBA]; exact u.2⟩ = f u) →
            (⟨M₁', ⟨B, g⟩⟩ : Σ (M : BlockPartialMatching k'),
              Σ (B : ↥((Finset.univ \ M.covered).powerset)), (↥B.1 ↪ Fin m)) =
              ⟨M₁, ⟨⟨A, hA_pow⟩, f⟩⟩ := by
          intro M₁' hM B g hBA hg
          subst hM
          have hB_eq : B = ⟨A, hA_pow⟩ := Subtype.ext hBA
          subst hB_eq
          refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
          exact DFunLike.ext _ _ fun u ↦ hg u
        refine hsig_eq _ ?_ _ _ hA_eq fun u ↦ ?_
        · ext e'
          simp only [PartialMatching.mapEmb_edges, finsetMapEmb_apply, Finset.mem_image,
            Finset.mem_filter,
            Finset.mem_union, Finset.mem_map, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨e, ⟨⟨e₁, he₁, rfl⟩ | ⟨u, rfl⟩, hall⟩, rfl⟩
            · convert he₁
              ext w
              simp only [pull₁, Finset.mem_filter, Finset.mem_univ, true_and]
              simp
            · exact False.elim (hall (emb₂ (f u)) (by simp) rfl)
          · intro he'
            refine ⟨e'.map emb₁, ⟨Or.inl ⟨e', he', rfl⟩, ?_⟩, ?_⟩
            · intro z hz
              obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
              exact Fin.castSucc_ne_last w.1
            · ext w; simp [pull₁]
        · dsimp only
          have hmem_u : u.1 ∈ Finset.univ.filter (fun u ↦ ∃ b : Fin m,
              ({emb₁ u, emb₂ b} : Finset _) ∈ E_tot) := by rw [hA_eq]; exact u.2
          have hex_u : ∃ b : Fin m, ({emb₁ u.1, emb₂ b} : Finset _) ∈ E_tot :=
            (Finset.mem_filter.mp hmem_u).2
          change Classical.choose hex_u = f u
          have hspec : ({emb₁ u.1, emb₂ (Classical.choose hex_u)} : Finset _) ∈ E_tot :=
            Classical.choose_spec hex_u
          rcases Finset.mem_union.mp hspec with h1' | h2'
          · obtain ⟨e', _, heq⟩ := Finset.mem_map.mp h1'
            change e'.map emb₁ = _ at heq
            have hlast : emb₂ (Classical.choose hex_u) ∈ e'.map emb₁ := by rw [heq]; simp
            obtain ⟨z, _, hz⟩ := Finset.mem_map.mp hlast
            exact False.elim (hemb_disj z _ hz)
          · obtain ⟨w, _, heq⟩ := Finset.mem_image.mp h2'
            have hmem1 : emb₁ w.1 ∈ ({emb₁ u.1, emb₂ (Classical.choose hex_u)} : Finset _) := by
              rw [← heq]; simp
            have hw_eq : w.1 = u.1 := by
              rcases Finset.mem_insert.mp hmem1 with h | h
              · exact emb₁.injective h
              · exact False.elim (hemb_disj w.1 _ (Finset.mem_singleton.mp h))
            have hw_u : w = u := Subtype.ext hw_eq
            subst hw_u
            have hmem2 : emb₂ (f w) ∈ ({emb₁ w.1, emb₂ (Classical.choose hex_u)} : Finset _) := by
              rw [← heq]; simp
            rcases Finset.mem_insert.mp hmem2 with h | h
            · exact False.elim (hemb_disj w.1 (f w) h.symm)
            · exact emb₂.injective (Finset.mem_singleton.mp h).symm }

theorem blockPartialMatchingSuccEquiv_card {l : ℕ} (k : Fin (l + 1) → ℕ)
    (M : BlockPartialMatching k) :
    M.edges.card = (blockPartialMatchingSuccEquiv k M).1.edges.card +
      (blockPartialMatchingSuccEquiv k M).2.1.1.card := by
  have hsym := (blockPartialMatchingSuccEquiv k).left_inv M
  have hcard : ((blockPartialMatchingSuccEquiv k).symm
      (blockPartialMatchingSuccEquiv k M)).edges.card = M.edges.card :=
    congrArg (fun N : BlockPartialMatching k ↦ N.edges.card) hsym
  rw [← hcard]
  dsimp only [blockPartialMatchingSuccEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  rw [Finset.card_union_of_disjoint, PartialMatching.card_mapEmb]
  · congr 1
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro u₁ u₂ heq
    have hmem := (Finset.ext_iff.mp heq ⟨u₁.1.1.castSucc, u₁.1.2⟩).mp
      (Finset.mem_insert_self _ _)
    rcases Finset.mem_insert.mp hmem with h | h
    · have h1 : u₁.1.1 = u₂.1.1 := Fin.castSucc_inj.mp (congrArg Sigma.fst h)
      refine Subtype.ext (Sigma.ext h1 ?_)
      exact (Sigma.mk.inj h).2
    · exact False.elim (Fin.castSucc_ne_last u₁.1.1
        (congrArg Sigma.fst (Finset.mem_singleton.mp h)))
  · rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_map.mp he₁
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp he₂
    change _ = e₁'.map _ at heq
    have hlast_in := (Finset.ext_iff.mp heq
      ⟨Fin.last l, Classical.choose (Finset.mem_filter.mp u.2).2⟩).mp
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hlast_in
    exact Fin.castSucc_ne_last w.1 (congrArg Sigma.fst hw)

/-- **Product of generalized Hermite polynomials via block partial matchings**
(`prelims.tex`, Lemma `fact:hermite-product`):
$\prod_{i=1}^\ell h_{k_i}(x; v) = \sum_{M \in \mathcal{M}(k_1,\dots,k_\ell)} v^{|M|}
  h_{k - 2|M|}(x; v)$
where $k = \sum_{i=1}^\ell k_i$. -/
theorem prod_eval_genHermitePoly_eq_sum_blockPartialMatching {l : ℕ} (k : Fin l → ℕ) (v x : ℝ) :
    ∏ i : Fin l, (genHermitePoly (k i) v).eval x =
      ∑ M : BlockPartialMatching k,
        v ^ M.edges.card * (genHermitePoly (∑ i : Fin l, k i - 2 * M.edges.card) v).eval x := by
  induction l with
  | zero =>
    have hcard : Fintype.card (BlockPartialMatching k) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨PartialMatching.empty _, by simp⟩, fun M ↦ ?_⟩
      ext e
      simp only [PartialMatching.edges_empty, Finset.notMem_empty, iff_false]
      intro he
      have hle : 2 * M.edges.card ≤ 0 := by simpa using M.two_mul_card_le
      have hpos : 0 < M.edges.card := Finset.card_pos.mpr ⟨e, he⟩
      omega
    have huniq : ∀ M : BlockPartialMatching k, M = ⟨PartialMatching.empty _, by simp⟩ := fun M ↦
      (Fintype.card_eq_one_iff.mp hcard).choose_spec M |>.trans
        ((Fintype.card_eq_one_iff.mp hcard).choose_spec ⟨PartialMatching.empty _, by simp⟩).symm
    rw [Finset.sum_eq_single ⟨PartialMatching.empty _, by simp⟩
      (fun M _ hne ↦ False.elim (hne (huniq M))) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp
  | succ l ih =>
    let k' : Fin l → ℕ := fun i ↦ k i.castSucc
    let m : ℕ := k (Fin.last l)
    let K' : ℕ := ∑ i : Fin l, k' i
    rw [Fin.prod_univ_castSucc, ih k', Finset.sum_mul]
    have hstep : ∀ M₁ : BlockPartialMatching k',
        (v ^ M₁.edges.card * (genHermitePoly (K' - 2 * M₁.edges.card) v).eval x) *
          (genHermitePoly m v).eval x =
        ∑ A : ↥((Finset.univ \ M₁.covered).powerset),
          ∑ _f : ↥A.1 ↪ Fin m,
            v ^ (M₁.edges.card + A.1.card) *
              (genHermitePoly
                (∑ i : Fin (l + 1), k i - 2 * (M₁.edges.card + A.1.card)) v).eval x := by
      intro M₁
      have hU_card : (Finset.univ \ M₁.covered).card = K' - 2 * M₁.edges.card := by
        rw [Finset.card_sdiff_of_subset M₁.covered_subset, Finset.card_univ, Fintype.card_sigma]
        simp only [Fintype.card_fin, M₁.card_covered, K']
      have hmul : (v ^ M₁.edges.card * (genHermitePoly (K' - 2 * M₁.edges.card) v).eval x) *
          (genHermitePoly m v).eval x =
          v ^ M₁.edges.card *
            ((genHermitePoly (K' - 2 * M₁.edges.card) v).eval x * (genHermitePoly m v).eval x) := by
        ring
      rw [hmul, eval_genHermitePoly_mul_eval_genHermitePoly, Finset.mul_sum]
      have hgroup : (∑ A : ↥((Finset.univ \ M₁.covered).powerset),
          ∑ _f : ↥A.1 ↪ Fin m,
            v ^ (M₁.edges.card + A.1.card) *
              (genHermitePoly
                (∑ i : Fin (l + 1), k i - 2 * (M₁.edges.card + A.1.card)) v).eval x) =
          ∑ r ∈ Finset.range (min (K' - 2 * M₁.edges.card) m + 1),
            v ^ M₁.edges.card *
              ((r.factorial : ℝ) * (Nat.choose (K' - 2 * M₁.edges.card) r : ℝ) *
                (Nat.choose m r : ℝ) * v ^ r *
                (genHermitePoly (K' - 2 * M₁.edges.card + m - 2 * r) v).eval x) := by
        let U : Finset (Σ i : Fin l, Fin (k' i)) := Finset.univ \ M₁.covered
        let term : Finset (Σ i : Fin l, Fin (k' i)) → ℝ := fun A ↦
          (Fintype.card (↥A ↪ Fin m) : ℝ) *
            (v ^ (M₁.edges.card + A.card) *
              (genHermitePoly (∑ i : Fin (l + 1), k i - 2 * (M₁.edges.card + A.card)) v).eval x)
        have hinner_const : (∑ A : ↥U.powerset,
            ∑ _f : ↥A.1 ↪ Fin m,
              v ^ (M₁.edges.card + A.1.card) *
                (genHermitePoly
                  (∑ i : Fin (l + 1), k i - 2 * (M₁.edges.card + A.1.card)) v).eval x) =
            ∑ A ∈ U.powerset, term A := by
          rw [← Finset.sum_coe_sort U.powerset term]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          simp [term]
        change (∑ A : ↥U.powerset, _) = _
        rw [hinner_const]
        let R : ℕ := min (K' - 2 * M₁.edges.card) m
        have hfilt : ∑ A ∈ U.powerset, term A =
            ∑ A ∈ U.powerset.filter (fun A ↦ A.card ≤ R), term A := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun A hA hnot ↦ ?_
          rw [Finset.mem_filter] at hnot
          have hgt : R < A.card := by
            have := not_and.mp hnot hA
            dsimp only [R] at this ⊢
            omega
          have hle_U : A.card ≤ K' - 2 * M₁.edges.card :=
            hU_card ▸ Finset.card_le_card (Finset.mem_powerset.mp hA)
          have hgt_m : m < A.card := by
            dsimp only [R] at hgt
            rcases lt_or_ge m (K' - 2 * M₁.edges.card) with hm | hm
            · rwa [min_eq_right hm.le] at hgt
            · exfalso; rw [min_eq_left hm] at hgt; omega
          have hcard0 : Fintype.card (↥A ↪ Fin m) = 0 := by
            rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
              Nat.descFactorial_eq_zero_iff_lt]
            exact hgt_m
          simp only [term, hcard0, Nat.cast_zero, zero_mul]
        rw [hfilt]
        have hmaps : ∀ A ∈ U.powerset.filter (fun A ↦ A.card ≤ R),
            A.card ∈ Finset.range (R + 1) := by
          intro A hA
          rw [Finset.mem_range]
          have := (Finset.mem_filter.mp hA).2
          omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps term]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        have hfib_eq : (U.powerset.filter (fun A ↦ A.card ≤ R)).filter (fun A ↦ A.card = r) =
            U.powersetCard r := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
          constructor
          · rintro ⟨⟨hsub, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
          · rintro ⟨hsub, hcard⟩; exact ⟨⟨hsub, by omega⟩, hcard⟩
        rw [hfib_eq]
        have hterm_r : ∀ A ∈ U.powersetCard r,
            term A = (r.factorial : ℝ) * (Nat.choose m r : ℝ) *
              (v ^ (M₁.edges.card + r) *
                (genHermitePoly (K' - 2 * M₁.edges.card + m - 2 * r) v).eval x) := by
          intro A hA
          have hAr : A.card = r := (Finset.mem_powersetCard.mp hA).2
          have hdesc : (Fintype.card (↥A ↪ Fin m) : ℝ) =
              (r.factorial : ℝ) * (Nat.choose m r : ℝ) := by
            rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hAr,
              Nat.descFactorial_eq_factorial_mul_choose]
            push_cast
            rfl
          have hsum_k : ∑ i : Fin (l + 1), k i = K' + m := by
            rw [Fin.sum_univ_castSucc]
          have hexp_eq : ∑ i : Fin (l + 1), k i - 2 * (M₁.edges.card + A.card) =
              K' - 2 * M₁.edges.card + m - 2 * r := by
            have hle2 : 2 * M₁.edges.card ≤ K' := by
              have := M₁.two_mul_card_le
              rw [Finset.card_univ, Fintype.card_sigma] at this
              simpa [K'] using this
            rw [hsum_k, hAr]
            omega
          simp only [term, hdesc]
          rw [hexp_eq, hAr]
        rw [Finset.sum_congr rfl hterm_r, Finset.sum_const, Finset.card_powersetCard, hU_card,
          nsmul_eq_mul, pow_add]
        ring
      rw [← hgroup]
    refine (Finset.sum_congr rfl fun M₁ _ ↦ hstep M₁).trans ?_
    have hsigma : (∑ M₁ : BlockPartialMatching k',
        ∑ A : ↥((Finset.univ \ M₁.covered).powerset),
          ∑ _f : ↥A.1 ↪ Fin m,
            v ^ (M₁.edges.card + A.1.card) *
              (genHermitePoly (∑ i : Fin (l + 1), k i - 2 * (M₁.edges.card + A.1.card)) v).eval x) =
        ∑ p : Σ (M₁ : BlockPartialMatching k'),
          Σ (A : ↥((Finset.univ \ M₁.covered).powerset)), (↥A.1 ↪ Fin m),
            v ^ (p.1.edges.card + p.2.1.1.card) *
              (genHermitePoly (∑ i : Fin (l + 1), k i -
                2 * (p.1.edges.card + p.2.1.1.card)) v).eval x := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun M₁ _ ↦ ?_
      rw [Fintype.sum_sigma]
    rw [hsigma]
    have hrhs : (∑ M : BlockPartialMatching k,
        v ^ M.edges.card * (genHermitePoly (∑ i : Fin (l + 1), k i - 2 * M.edges.card) v).eval x) =
        ∑ M : BlockPartialMatching k,
          v ^ ((blockPartialMatchingSuccEquiv k M).1.edges.card +
              (blockPartialMatchingSuccEquiv k M).2.1.1.card) *
            (genHermitePoly (∑ i : Fin (l + 1), k i -
              2 * ((blockPartialMatchingSuccEquiv k M).1.edges.card +
                (blockPartialMatchingSuccEquiv k M).2.1.1.card)) v).eval x := by
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [blockPartialMatchingSuccEquiv_card k M]
    rw [hrhs]
    exact ((blockPartialMatchingSuccEquiv k).sum_comp
      (fun p : Σ (M₁ : BlockPartialMatching k'),
          Σ (A : ↥((Finset.univ \ M₁.covered).powerset)), (↥A.1 ↪ Fin m) ↦
        v ^ (p.1.edges.card + p.2.1.1.card) *
          (genHermitePoly (∑ i : Fin (l + 1), k i -
            2 * (p.1.edges.card + p.2.1.1.card)) v).eval x)).symm

end HermiteMatchings

end Papers.arxiv_2404_07881
