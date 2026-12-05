module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv, "Nearly
   Orthogonal Sets over Finite Fields", arXiv:2402.08274, https://arxiv.org/abs/2402.08274.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dror Chawin, Ishay Haviv,
"Nearly Orthogonal Sets over Finite Fields", arXiv:2402.08274 (v1),
https://arxiv.org/abs/2402.08274. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2402_08274/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2402_08274.GeneralFieldBoxes
public import Papers.arxiv_2402_08274.KeyLemma

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log

/-!
# Nearly Orthogonal Sets over General Finite Fields

This module formalizes Section 4.3 (*Proof of Theorem 4.1*, lines 600–646) and Theorem 1.2 of Dror
Chawin and Ishay Haviv, *Nearly Orthogonal Sets over Finite Fields* (`arXiv:2402.08274v1`), building
on `Papers.arxiv_2402_08274.GeneralFieldBoxes` and `Papers.arxiv_2402_08274.KeyLemma` under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08274.exists_tensor_box_pair_collection_zmod`: instantiates the tensor
  box-pair collection `\calB` over `ZMod p` via `exists_pair_collection_zmod`
  with Equations (15)–(16).
- `Papers.arxiv_2402_08274.exists_bipartiteNearlyOrthogonalFinset_of_prob_lt`,
  `Papers.arxiv_2402_08274.exists_bipartiteNearlyOrthogonalFinset_charP_of_prob_lt`: the
  probabilistic / double-counting existence bound producing a bipartite
  `k`-nearly orthogonal finset `G` with `n ≤ (k - 1) * G.card`.
- `Papers.arxiv_2402_08274.standardBasisFinset`,
  `Papers.arxiv_2402_08274.card_standardBasisFinset`,
  `Papers.arxiv_2402_08274.isBipartiteNearlyOrthogonalFinset_standardBasis`: standard basis
  construction of size `d` handling bounded `k` in Theorem 4.1.
- `Papers.arxiv_2402_08274.exists_bipartiteNearlyOrthogonalFinset_card_ge`: Theorem 4.1.
- `Papers.arxiv_2402_08274.exists_nearlyOrthogonalFinset_card_ge_of_charP`: finset corollary of
  Theorem 4.1 for `IsNearlyOrthogonalFinset`.
- `Papers.arxiv_2402_08274.exists_const_nearlyOrthogonalMaxCard_char_p_ge`: Theorem 1.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_08274

/-! ### 1. Tensor Box-Pair Collection over `ZMod p` and Counting Bound -/

section BoxPairsAndProbabilisticBound

/-- **Equations (14)–(16)**:
for any prime `p`, integer `t ≥ 2`, and `m : ℕ`, there exists a collection
`B : Finset (Finset (Fin (t ^ m) → ZMod p) × Finset (Fin (t ^ m) → ZMod p))` of box pairs such
that:
1. `B.card ≤ p ^ (2 * m * t * (t ^ (p - 1) + (p - 1)))`,
2. `∀ b ∈ B, b.1.card * b.2.card ≤ p ^ (m * (t + 2))`, and
3. for every pair `G₁, G₂ ⊆ tensorPowerNonSelfOrthogonalFinset p t m` with
   `∀ v₁ ∈ G₁, ∀ v₂ ∈ G₂, v₁ ⬝ᵥ v₂ ≠ 0`, there exists `b ∈ B` with `G₁ ⊆ b.1` and `G₂ ⊆ b.2`. -/
theorem exists_tensor_box_pair_collection_zmod (p : ℕ) [Fact p.Prime] {t : ℕ} (ht : 2 ≤ t)
    (m : ℕ) :
    ∃ B : Finset (Finset (Fin (t ^ m) → ZMod p) × Finset (Fin (t ^ m) → ZMod p)),
      B.card ≤ p ^ (2 * m * t * (t ^ (p - 1) + (p - 1))) ∧
      (∀ b ∈ B, b.1.card * b.2.card ≤ p ^ (m * (t + 2))) ∧
      (∀ G₁ G₂ : Finset (Fin (t ^ m) → ZMod p),
        G₁ ⊆ tensorPowerNonSelfOrthogonalFinset p t m →
        G₂ ⊆ tensorPowerNonSelfOrthogonalFinset p t m →
        (∀ v₁ ∈ G₁, ∀ v₂ ∈ G₂, v₁ ⬝ᵥ v₂ ≠ 0) →
        ∃ b ∈ B, G₁ ⊆ b.1 ∧ G₂ ⊆ b.2) := by
  obtain ⟨C, hC_card, hC_prod, hC_cov⟩ := exists_pair_collection_zmod p ht
  refine ⟨tensorBoxPairCollection m C, ?_, ?_, ?_⟩
  · calc (tensorBoxPairCollection m C).card
        ≤ C.card ^ m := card_tensorBoxPairCollection_le m C
      _ ≤ (p ^ (2 * t * (t ^ (p - 1) + (p - 1)))) ^ m := Nat.pow_le_pow_left hC_card m
      _ = p ^ (2 * m * t * (t ^ (p - 1) + (p - 1))) := by
          rw [← pow_mul]
          congr 1
          ring
  · intro b hb
    calc b.1.card * b.2.card
        ≤ (p ^ (t + 2)) ^ m := card_mul_card_le_of_mem_tensorBoxPairCollection hC_prod hb
      _ = p ^ (m * (t + 2)) := by rw [← pow_mul, mul_comm]
  · intro G₁ G₂ hG₁ hG₂ hne
    rw [tensorPowerNonSelfOrthogonalFinset_def] at hG₁ hG₂
    exact exists_mem_tensorBoxPairCollection_subset_of_forall_dotProduct_ne_zero
      hC_cov hG₁ hG₂ hne

private lemma card_filter_forall_mem_le {α : Type*} [DecidableEq α] {n r : ℕ}
    (Q b : Finset α) {I : Finset (Fin n)} (hI : I.card = r) :
    ((Finset.univ : Finset (Fin n → Q)).filter (fun z ↦ ∀ i ∈ I, (z i).1 ∈ b)).card ≤
      b.card ^ r * Q.card ^ (n - r) := by
  classical
  let bQ : Finset Q := Finset.univ.filter (fun q : Q ↦ q.1 ∈ b)
  have hbQ_card : bQ.card ≤ b.card := by
    have hsub : bQ.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ b := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hq).2
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    exact Finset.card_le_card hsub
  let J : Finset (Fin n) := Iᶜ
  let e : (Fin n → Q) ≃ (↥I → Q) × (↥J → Q) :=
    { toFun := fun z ↦ (fun i ↦ z i.1, fun i ↦ z i.1)
      invFun := fun p i ↦
        if hi : i ∈ I then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := fun z ↦ by
        ext i
        dsimp only
        split_ifs <;> rfl
      right_inv := fun p ↦ by
        ext ⟨i, hi⟩
        · dsimp only
          split_ifs
          rfl
        · dsimp only
          split_ifs with h
          · exact False.elim ((Finset.mem_compl.mp hi) h)
          · rfl }
  let S : Finset (Fin n → Q) :=
    (Finset.univ : Finset (Fin n → Q)).filter (fun z ↦ ∀ i ∈ I, (z i).1 ∈ b)
  let P : Finset ((↥I → Q) × (↥J → Q)) :=
    Fintype.piFinset (fun _ : ↥I ↦ bQ) ×ˢ (Finset.univ : Finset (↥J → Q))
  have hmap_sub : S.map e.toEmbedding ⊆ P := by
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hp
    have hz' := (Finset.mem_filter.mp hz).2
    rw [Finset.mem_product]
    refine ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, Finset.mem_univ _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz' i.1 i.2⟩
  have hcardP : P.card = bQ.card ^ r * Q.card ^ (n - r) := by
    have hcardJ : J.card = n - r := by simp [J, Finset.card_compl, hI]
    simp only [P, Finset.card_product, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_coe, hI, Fintype.card_fun, hcardJ]
  calc S.card = (S.map e.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ P.card := Finset.card_le_card hmap_sub
    _ = bQ.card ^ r * Q.card ^ (n - r) := hcardP
    _ ≤ b.card ^ r * Q.card ^ (n - r) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbQ_card r)

private lemma choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n r)

/-- **Probabilistic / counting existence lemma** (`\label{eq:Prob[E]p}`, lines 621–641):
for a prime `p`, `2 ≤ t`, `1 ≤ k`, and `m n : ℕ`, if
`(p : ℝ) ^ (2 * m * t * (t ^ (p - 1) + (p - 1))) *
  ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k < 1`,
then there exists `G : Finset (Fin (t ^ m) → ZMod p)` such that
`IsBipartiteNearlyOrthogonalFinset k G` and `n ≤ (k - 1) * G.card`. -/
theorem exists_bipartiteNearlyOrthogonalFinset_of_prob_lt (p : ℕ) [Fact p.Prime]
    {t m k n : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k)
    (hprob :
      (p : ℝ) ^ (2 * m * t * (t ^ (p - 1) + (p - 1))) *
        ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k < 1) :
    ∃ G : Finset (Fin (t ^ m) → ZMod p),
      IsBipartiteNearlyOrthogonalFinset k G ∧ n ≤ (k - 1) * G.card := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := hp_pos.le
  let Q := tensorPowerNonSelfOrthogonalFinset p t m
  have hQ_pow : p ^ (m * (t - 2)) ≤ Q.card :=
    pow_le_card_tensorPowerNonSelfOrthogonalFinset p ht m
  have hQ_pos : 0 < Q.card := lt_of_lt_of_le (Nat.pow_pos hp.pos) hQ_pow
  obtain ⟨B, hB_card, hB_prod, hB_cov⟩ := exists_tensor_box_pair_collection_zmod p ht m
  let D : Finset (Fin (t ^ m) → ZMod p) × Finset (Fin (t ^ m) → ZMod p) →
      Finset (Fin (t ^ m) → ZMod p) :=
    fun b ↦ if b.1.card ≤ b.2.card then b.1 else b.2
  have hD_sq : ∀ b ∈ B, (D b).card * (D b).card ≤ p ^ (m * (t + 2)) := by
    intro b hb
    dsimp only [D]
    split_ifs with hle
    · exact (Nat.mul_le_mul_left _ hle).trans (hB_prod b hb)
    · exact (Nat.mul_le_mul_right _ (Nat.le_of_not_le hle)).trans (hB_prod b hb)
  have hD_rpow : ∀ b ∈ B, ((D b).card : ℝ) ≤ (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 + 1)) := by
    intro b hb
    have hsqR : ((D b).card : ℝ) ^ 2 ≤ ((p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 + 1))) ^ 2 := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ _) 2, ← Real.rpow_mul hp_nonneg]
      have hexp : (m : ℝ) * ((t : ℝ) / 2 + 1) * ((2 : ℕ) : ℝ) = ((m * (t + 2) : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_natCast, sq]
      exact_mod_cast hD_sq b hb
    exact le_of_sq_le_sq hsqR (Real.rpow_nonneg hp_nonneg _)
  have hQ_rpow : (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) - 2)) ≤ (Q.card : ℝ) := by
    have hexp : (m : ℝ) * ((t : ℝ) - 2) = ((m * (t - 2) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub ht]
      ring
    rw [hexp, Real.rpow_natCast]
    exact_mod_cast hQ_pow
  have hex_z : ∃ z : Fin n → Q,
      ∀ I₁ I₂ : Finset (Fin n), I₁.card = k → I₂.card = k →
        ∃ i₁ ∈ I₁, ∃ i₂ ∈ I₂, (z i₁).1 ⬝ᵥ (z i₂).1 = 0 := by
    by_cases hkn : k ≤ n
    · let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
      let badFor (b : Finset (Fin (t ^ m) → ZMod p)) (I : Finset (Fin n)) :
          Finset (Fin n → Q) :=
        (Finset.univ : Finset (Fin n → Q)).filter (fun z ↦ ∀ i ∈ I, (z i).1 ∈ b)
      let bad : Finset (Fin n → Q) :=
        B.biUnion (fun b ↦ K.biUnion (fun I ↦ badFor (D b) I))
      have hbad_le : bad.card ≤
          ∑ b ∈ B, n.choose k * (D b).card ^ k * Q.card ^ (n - k) := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ ↦ ?_)
        calc (K.biUnion (fun I ↦ badFor (D b) I)).card
            ≤ ∑ I ∈ K, (badFor (D b) I).card := Finset.card_biUnion_le
          _ ≤ ∑ _I ∈ K, ((D b).card ^ k * Q.card ^ (n - k)) :=
              Finset.sum_le_sum fun I hI ↦
                card_filter_forall_mem_le Q (D b) (Finset.mem_powersetCard.mp hI).2
          _ = n.choose k * (D b).card ^ k * Q.card ^ (n - k) := by
              simp only [Finset.sum_const, K, Finset.card_powersetCard, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
              ring
      have hbad_real : (bad.card : ℝ) < ((Q.card ^ n : ℕ) : ℝ) := by
        have hQ_posR : (0 : ℝ) < (Q.card : ℝ) := by exact_mod_cast hQ_pos
        have hterm : ∀ b ∈ B,
            ((n.choose k * (D b).card ^ k * Q.card ^ (n - k) : ℕ) : ℝ) ≤
              ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k *
                (Q.card : ℝ) ^ n := by
          intro b hb
          have hchooseR : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast choose_le_pow n k
          have hDb_le : ((D b).card : ℝ) / (Q.card : ℝ) ≤
              1 / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3)) := by
            calc ((D b).card : ℝ) / (Q.card : ℝ)
                ≤ (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 + 1)) /
                    (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) - 2)) :=
                  div_le_div₀ (by positivity) (hD_rpow b hb) (by positivity) hQ_rpow
              _ = (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 + 1) - (m : ℝ) * ((t : ℝ) - 2)) :=
                  (Real.rpow_sub hp_pos _ _).symm
              _ = (p : ℝ) ^ (-((m : ℝ) * ((t : ℝ) / 2 - 3))) := by congr 1; ring
              _ = 1 / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3)) := by
                  rw [Real.rpow_neg hp_nonneg, one_div]
          have hDb_pow : ((D b).card : ℝ) ^ k ≤
              (1 / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k * (Q.card : ℝ) ^ k := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hQ_posR).mp hDb_le) k
          push_cast
          calc (n.choose k : ℝ) * ((D b).card : ℝ) ^ k * (Q.card : ℝ) ^ (n - k)
              ≤ (n : ℝ) ^ k * ((1 / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k *
                  (Q.card : ℝ) ^ k) * (Q.card : ℝ) ^ (n - k) := by gcongr
            _ = ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k *
                  ((Q.card : ℝ) ^ k * (Q.card : ℝ) ^ (n - k)) := by
                rw [div_pow, one_pow]
                ring
            _ = ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k * (Q.card : ℝ) ^ n := by
                rw [← pow_add, Nat.add_sub_of_le hkn]
        have hB_cardR : (B.card : ℝ) ≤ (p : ℝ) ^ (2 * m * t * (t ^ (p - 1) + (p - 1))) := by
          exact_mod_cast hB_card
        calc (bad.card : ℝ)
            ≤ ∑ b ∈ B, ((n.choose k * (D b).card ^ k * Q.card ^ (n - k) : ℕ) : ℝ) := by
              exact_mod_cast hbad_le
          _ ≤ ∑ _b ∈ B,
                (((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k *
                  (Q.card : ℝ) ^ n) :=
              Finset.sum_le_sum hterm
          _ = (B.card : ℝ) * ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k *
                (Q.card : ℝ) ^ n := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ (p : ℝ) ^ (2 * m * t * (t ^ (p - 1) + (p - 1))) *
                ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k *
                (Q.card : ℝ) ^ n := by gcongr
          _ < 1 * (Q.card : ℝ) ^ n := mul_lt_mul_of_pos_right hprob (by positivity)
          _ = ((Q.card ^ n : ℕ) : ℝ) := by rw [one_mul, Nat.cast_pow]
      have hbad_lt : bad.card < (Finset.univ : Finset (Fin n → Q)).card := by
        simpa using (Nat.cast_lt.mp hbad_real)
      obtain ⟨z, -, hz_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
      refine ⟨z, fun I₁ I₂ hI₁ hI₂ ↦ ?_⟩
      by_contra hno
      push Not at hno
      let G₁ : Finset (Fin (t ^ m) → ZMod p) := I₁.image (fun i ↦ (z i).1)
      let G₂ : Finset (Fin (t ^ m) → ZMod p) := I₂.image (fun i ↦ (z i).1)
      have hG₁_sub : G₁ ⊆ Q := Finset.image_subset_iff.mpr fun i _ ↦ (z i).2
      have hG₂_sub : G₂ ⊆ Q := Finset.image_subset_iff.mpr fun i _ ↦ (z i).2
      have hG_nonorth : ∀ v₁ ∈ G₁, ∀ v₂ ∈ G₂, v₁ ⬝ᵥ v₂ ≠ 0 := by
        intro v₁ hv₁ v₂ hv₂
        obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hv₁
        obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hv₂
        exact hno i₁ hi₁ i₂ hi₂
      obtain ⟨b, hbB, hG₁_b, hG₂_b⟩ := hB_cov G₁ G₂ hG₁_sub hG₂_sub hG_nonorth
      apply hz_not_bad
      simp only [bad, badFor, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [D]
      by_cases hle : b.1.card ≤ b.2.card
      · refine ⟨b, hbB, I₁, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I₁, hI₁⟩, ?_⟩
        split_ifs
        intro i hi
        exact hG₁_b (Finset.mem_image_of_mem _ hi)
      · refine ⟨b, hbB, I₂, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I₂, hI₂⟩, ?_⟩
        split_ifs
        intro i hi
        exact hG₂_b (Finset.mem_image_of_mem _ hi)
    · have : Nonempty Q := (Finset.card_pos.mp hQ_pos).to_subtype
      refine ⟨fun _ ↦ Classical.arbitrary Q, fun I₁ _ hI₁ _ ↦ ?_⟩
      have hle : I₁.card ≤ n := by simpa using Finset.card_le_univ I₁
      omega
  obtain ⟨zQ, hzQ⟩ := hex_z
  let z : Fin n → Fin (t ^ m) → ZMod p := fun i ↦ (zQ i).1
  let G : Finset (Fin (t ^ m) → ZMod p) := Finset.univ.image z
  have hQns : ∀ v ∈ Q, IsNonSelfOrthogonalVec v :=
    fun _ hv ↦ isNonSelfOrthogonalVec_of_mem_tensorPowerNonSelfOrthogonalFinset hv
  refine ⟨G, ?_, ?_⟩
  · rw [isBipartiteNearlyOrthogonalFinset_iff]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact hQns (z i) (zQ i).2
    · intro G₁ G₂ hG₁ hG₂ hc₁ hc₂
      have hpre₁ : ∀ x : G₁, ∃ i : Fin n, z i = x.1 := fun x ↦ by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hG₁ x.2)
        exact ⟨i, hi⟩
      have hpre₂ : ∀ x : G₂, ∃ i : Fin n, z i = x.1 := fun x ↦ by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hG₂ x.2)
        exact ⟨i, hi⟩
      choose idx₁ hidx₁ using hpre₁
      choose idx₂ hidx₂ using hpre₂
      have hidx₁_inj : Function.Injective idx₁ := fun x y hxy ↦
        Subtype.ext (by rw [← hidx₁ x, ← hidx₁ y, hxy])
      have hidx₂_inj : Function.Injective idx₂ := fun x y hxy ↦
        Subtype.ext (by rw [← hidx₂ x, ← hidx₂ y, hxy])
      let I₁ : Finset (Fin n) := (Finset.univ : Finset G₁).map ⟨idx₁, hidx₁_inj⟩
      let I₂ : Finset (Fin n) := (Finset.univ : Finset G₂).map ⟨idx₂, hidx₂_inj⟩
      have hI₁card : I₁.card = k := by simp [I₁, hc₁]
      have hI₂card : I₂.card = k := by simp [I₂, hc₂]
      obtain ⟨i₁, hi₁, i₂, hi₂, hdot⟩ := hzQ I₁ I₂ hI₁card hI₂card
      obtain ⟨x₁, -, rfl⟩ := Finset.mem_map.mp hi₁
      obtain ⟨x₂, -, rfl⟩ := Finset.mem_map.mp hi₂
      change z (idx₁ x₁) ⬝ᵥ z (idx₂ x₂) = 0 at hdot
      rw [hidx₁ x₁, hidx₂ x₂] at hdot
      exact ⟨x₁.1, x₁.2, x₂.1, x₂.2, hdot⟩
  · have hfiber : ∀ x ∈ G,
        ((Finset.univ : Finset (Fin n)).filter (fun i ↦ z i = x)).card ≤ k - 1 := by
      intro x _hx
      by_contra hgt
      have hge : k ≤ ((Finset.univ : Finset (Fin n)).filter (fun i ↦ z i = x)).card := by omega
      obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hge
      obtain ⟨i₁, hi₁, i₂, hi₂, hdot⟩ := hzQ I I hIcard hIcard
      have hi₁_eq : z i₁ = x := (Finset.mem_filter.mp (hIsub hi₁)).2
      have hi₂_eq : z i₂ = x := (Finset.mem_filter.mp (hIsub hi₂)).2
      change z i₁ ⬝ᵥ z i₂ = 0 at hdot
      rw [hi₁_eq, hi₂_eq, ← hi₁_eq] at hdot
      exact (isNonSelfOrthogonalVec_iff (z i₁)).mp (hQns (z i₁) (zQ i₁).2) hdot
    simpa [G] using
      Finset.card_le_mul_card_image (Finset.univ : Finset (Fin n)) (k - 1) hfiber

/-- Transfer of `exists_bipartiteNearlyOrthogonalFinset_of_prob_lt` to any field `F` of
characteristic `p` and dimension `d ≥ t ^ m`, via `padZeroVec` and `ZMod.castHom`. -/
theorem exists_bipartiteNearlyOrthogonalFinset_charP_of_prob_lt (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharP F p]
    {t m k n d : ℕ} (ht : 2 ≤ t) (hk : 1 ≤ k) (hd : t ^ m ≤ d)
    (hprob :
      (p : ℝ) ^ (2 * m * t * (t ^ (p - 1) + (p - 1))) *
        ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k < 1) :
    ∃ G : Finset (Fin d → F),
      IsBipartiteNearlyOrthogonalFinset k G ∧ n ≤ (k - 1) * G.card := by
  obtain ⟨G₀, hG₀, hn⟩ := exists_bipartiteNearlyOrthogonalFinset_of_prob_lt p ht hk hprob
  let G₁ := G₀.map ⟨padZeroVec hd, padZeroVec_injective hd⟩
  have hG₁ : IsBipartiteNearlyOrthogonalFinset k G₁ := hG₀.map_padZeroVec hd
  let f : ZMod p →+* F := ZMod.castHom (dvd_refl p) F
  let G₂ := G₁.map ⟨fun v ↦ f ∘ v, fun _ _ h ↦ funext fun i ↦ f.injective (congrFun h i)⟩
  have hG₂ : IsBipartiteNearlyOrthogonalFinset k G₂ := hG₁.map_ringHom f f.injective
  refine ⟨G₂, hG₂, ?_⟩
  simpa [G₂, G₁] using hn

end BoxPairsAndProbabilisticBound

/-! ### 2. Theorem 4.1 and Theorem 1.2 -/

section MainTheorems

/-- The standard basis `{Pi.single i 1 | i : Fin d}` as a finset in `Fin d → F`. -/
noncomputable def standardBasisFinset (F : Type*) [Zero F] [One F] [NeZero (1 : F)] (d : ℕ) :
    Finset (Fin d → F) := by
  classical
  let e : Fin d ↪ (Fin d → F) :=
    ⟨fun i ↦ Pi.single i (1 : F), fun i j hij ↦ by
      by_contra hne
      have h := congrFun hij i
      change (Pi.single i (1 : F) : Fin d → F) i = (Pi.single j (1 : F) : Fin d → F) i at h
      rw [Pi.single_eq_same, Pi.single_eq_of_ne' (Ne.symm hne)] at h
      exact one_ne_zero h⟩
  exact Finset.univ.map e

/-- The standard basis `standardBasisFinset F d` has cardinality `d`. -/
@[simp, grind =]
theorem card_standardBasisFinset (F : Type*) [Zero F] [One F] [NeZero (1 : F)] (d : ℕ) :
    (standardBasisFinset F d).card = d := by
  simp [standardBasisFinset]

/-- For `2 ≤ k`, the standard basis `standardBasisFinset F d` is a bipartite `k`-nearly orthogonal
finset (Section 4.3, line 633). -/
theorem isBipartiteNearlyOrthogonalFinset_standardBasis (F : Type*) [Semiring F]
    [NeZero (1 : F)] (d : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    IsBipartiteNearlyOrthogonalFinset k (standardBasisFinset F d) := by
  classical
  rw [isBipartiteNearlyOrthogonalFinset_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [standardBasisFinset, Finset.mem_map, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [isNonSelfOrthogonalVec_iff]
    change (Pi.single i (1 : F) : Fin d → F) ⬝ᵥ (Pi.single i (1 : F) : Fin d → F) ≠ 0
    rw [single_dotProduct, Pi.single_eq_same, mul_one]
    exact one_ne_zero
  · intro G₁ G₂ hG₁ hG₂ hc₁ hc₂
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < G₁.card)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < G₂.card)
    have hu₁_mem := hG₁ hu₁
    have hu₂_mem := hG₁ hu₂
    have hw_mem := hG₂ hw
    simp only [standardBasisFinset, Finset.mem_map, Finset.mem_univ,
      true_and] at hu₁_mem hu₂_mem hw_mem
    obtain ⟨i₁, rfl⟩ := hu₁_mem
    obtain ⟨i₂, rfl⟩ := hu₂_mem
    obtain ⟨j, rfl⟩ := hw_mem
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hu_ne (by subst h; rfl)
    by_cases hij : i₁ = j
    · subst hij
      refine ⟨Pi.single i₂ (1 : F), hu₂, Pi.single i₁ (1 : F), hw, ?_⟩
      rw [single_dotProduct]
      change (1 : F) * (Pi.single i₁ (1 : F) : Fin d → F) i₂ = 0
      rw [Pi.single_eq_of_ne' hi_ne, mul_zero]
    · refine ⟨Pi.single i₁ (1 : F), hu₁, Pi.single j (1 : F), hw, ?_⟩
      rw [single_dotProduct]
      change (1 : F) * (Pi.single j (1 : F) : Fin d → F) i₁ = 0
      rw [Pi.single_eq_of_ne' (Ne.symm hij), mul_zero]

private lemma prob_lt_one_of_large_t (p : ℕ) [Fact p.Prime] {t m k : ℕ}
    (ht24 : 24 ≤ t) (hpt : p ≤ t) (hm1 : 1 ≤ m) (htk : 32 * t ^ (p - 1) < k) :
    let n := p ^ (m * (t / 4))
    (p : ℝ) ^ (2 * m * t * (t ^ (p - 1) + (p - 1))) *
      ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k < 1 := by
  intro n
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_lt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp1_le : (1 : ℝ) ≤ (p : ℝ) := hp1_lt.le
  have hexp1 : 2 * m * t * (t ^ (p - 1) + (p - 1)) ≤ 4 * m * t ^ p := by
    have hp_sub_le : p - 1 ≤ t ^ (p - 1) := by
      calc p - 1 ≤ t := by omega
        _ = t ^ 1 := (pow_one t).symm
        _ ≤ t ^ (p - 1) := Nat.pow_le_pow_right (by omega) (Nat.sub_pos_of_lt hp.one_lt)
    calc 2 * m * t * (t ^ (p - 1) + (p - 1))
        ≤ 2 * m * t * (t ^ (p - 1) + t ^ (p - 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * m * (t * t ^ (p - 1)) := by ring
      _ = 4 * m * t ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
  have h1 : (p : ℝ) ^ (2 * m * t * (t ^ (p - 1) + (p - 1))) ≤
      (p : ℝ) ^ ((4 * m * t ^ p : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_right₀ hp1_le hexp1
  have hn_le : (n : ℝ) ≤ (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 4)) := by
    dsimp only [n]
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hp1_le ?_
    have hdivR : (4 : ℝ) * ((t / 4 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.mul_div_le t 4
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    nlinarith
  have hratio_le : (n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3)) ≤
      (p : ℝ) ^ (-(m : ℝ) * ((t : ℝ) / 8)) := by
    calc (n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))
        ≤ (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 4)) /
            (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3)) :=
          div_le_div_of_nonneg_right hn_le (by positivity)
      _ = (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 4) - (m : ℝ) * ((t : ℝ) / 2 - 3)) :=
          (Real.rpow_sub hp_pos _ _).symm
      _ ≤ (p : ℝ) ^ (-(m : ℝ) * ((t : ℝ) / 8)) := by
          refine Real.rpow_le_rpow_of_exponent_le hp1_le ?_
          have htR : (24 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht24
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
  have hpow_le : ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k ≤
      (p : ℝ) ^ (-(k : ℝ) * (m : ℝ) * ((t : ℝ) / 8)) := by
    calc ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k
        ≤ ((p : ℝ) ^ (-(m : ℝ) * ((t : ℝ) / 8))) ^ k :=
          pow_le_pow_left₀ (by positivity) hratio_le k
      _ = (p : ℝ) ^ (-(k : ℝ) * (m : ℝ) * ((t : ℝ) / 8)) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ _) k, ← Real.rpow_mul hp_pos.le]
          congr 1
          ring
  have hlt_exp : ((4 * m * t ^ p : ℕ) : ℝ) - (k : ℝ) * (m : ℝ) * ((t : ℝ) / 8) < 0 := by
    have htkR : (32 : ℝ) * ((t : ℝ) ^ (p - 1)) < (k : ℝ) := by exact_mod_cast htk
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hmt_pos : (0 : ℝ) < (m : ℝ) * (t : ℝ) := mul_pos hm_pos ht_pos
    have htp : ((4 * m * t ^ p : ℕ) : ℝ) = (m : ℝ) * (t : ℝ) * (4 * (t : ℝ) ^ (p - 1)) := by
      have hpow_eq : t ^ p = t * t ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp.one_lt.le, pow_succ']
      push_cast [hpow_eq]
      ring
    rw [htp]
    nlinarith
  calc (p : ℝ) ^ (2 * m * t * (t ^ (p - 1) + (p - 1))) *
        ((n : ℝ) / (p : ℝ) ^ ((m : ℝ) * ((t : ℝ) / 2 - 3))) ^ k
      ≤ (p : ℝ) ^ ((4 * m * t ^ p : ℕ) : ℝ) *
          (p : ℝ) ^ (-(k : ℝ) * (m : ℝ) * ((t : ℝ) / 8)) :=
        mul_le_mul h1 hpow_le (by positivity) (by positivity)
    _ = (p : ℝ) ^ (((4 * m * t ^ p : ℕ) : ℝ) - (k : ℝ) * (m : ℝ) * ((t : ℝ) / 8)) := by
        rw [← Real.rpow_add hp_pos]
        congr 1
        ring
    _ < (p : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1_lt hlt_exp
    _ = 1 := Real.rpow_zero (p : ℝ)

private lemma pow_le_factorial_mul_two_pow (n k : ℕ) :
    n ^ k ≤ k.factorial * 2 ^ (n + k) := by
  have h1 : ∀ m : ℕ, n ^ m ≤ (n + 1).ascFactorial m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Nat.ascFactorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  calc n ^ k ≤ (n + 1).ascFactorial k := h1 k
    _ = k.factorial * (n + k).choose k := Nat.ascFactorial_eq_factorial_mul_choose n k
    _ ≤ k.factorial * 2 ^ (n + k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow (n + k) k)

private lemma poly_le_two_pow_div_eight (p : ℕ) {t : ℕ}
    (ht : 16 * (64 * 16 ^ (p - 1) * (p - 1).factorial * 2 ^ (p + 1)) ≤ t) :
    64 * (t + 1) ^ (p - 1) ≤ 2 ^ (t / 8) := by
  let C : ℕ := 64 * 16 ^ (p - 1) * (p - 1).factorial * 2 ^ (p + 1)
  let r : ℕ := t / 16
  have hCr : C ≤ r := (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm]; exact ht)
  have ht_le : t + 1 ≤ 16 * (r + 1) := by omega
  have h1 : 64 * (t + 1) ^ (p - 1) ≤ C * 2 ^ r := by
    calc 64 * (t + 1) ^ (p - 1)
        ≤ 64 * (16 * (r + 1)) ^ (p - 1) :=
          Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left ht_le (p - 1))
      _ = 64 * 16 ^ (p - 1) * (r + 1) ^ (p - 1) := by rw [Nat.mul_pow, ← mul_assoc]
      _ ≤ 64 * 16 ^ (p - 1) * ((p - 1).factorial * 2 ^ (r + 1 + (p - 1))) :=
          Nat.mul_le_mul_left _ (pow_le_factorial_mul_two_pow (r + 1) (p - 1))
      _ ≤ 64 * 16 ^ (p - 1) * ((p - 1).factorial * 2 ^ (r + (p + 1))) :=
          Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = C * 2 ^ r := by
          dsimp only [C]
          rw [pow_add 2 r (p + 1)]
          ring
  calc 64 * (t + 1) ^ (p - 1)
      ≤ C * 2 ^ r := h1
    _ ≤ 2 ^ C * 2 ^ r := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (C + r) := (pow_add 2 C r).symm
    _ ≤ 2 ^ (t / 8) := Nat.pow_le_pow_right (by decide) (by omega)

/-- **Theorem 4.1**: for every prime `p`, there exists a
constant `δ > 0` such that for every field `F` of characteristic `p` and all integers `k ≥ 2` and
`d ≥ k ^ (1 / (p - 1))`, there exists a bipartite `k`-nearly orthogonal finset
`G : Finset (Fin d → F)` of cardinality at least
`d ^ (δ * k ^ (1 / (p - 1)) / log₂ k)`. -/
theorem exists_bipartiteNearlyOrthogonalFinset_card_ge (p : ℕ) [Fact p.Prime] :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (F : Type*) [Field F] [CharP F p] (k d : ℕ),
        2 ≤ k → (k : ℝ) ^ (1 / ((p : ℝ) - 1)) ≤ (d : ℝ) →
        ∃ G : Finset (Fin d → F),
          IsBipartiteNearlyOrthogonalFinset k G ∧
          (d : ℝ) ^ (δ * (k : ℝ) ^ (1 / ((p : ℝ) - 1)) / Real.logb 2 (k : ℝ)) ≤
            (G.card : ℝ) := by
  classical
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  let α : ℝ := 1 / ((p : ℝ) - 1)
  have hα_pos : 0 < α := by positivity
  have hα_le_one : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_iff₀ hp_sub_pos]
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hα_mul : α * ((p - 1 : ℕ) : ℝ) = 1 := by
    dsimp only [α]
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, one_div_mul_cancel (ne_of_gt hp_sub_pos)]
  let C_p : ℕ := 64 * 16 ^ (p - 1) * (p - 1).factorial * 2 ^ (p + 1)
  let T₀ : ℕ := max (max 32 p) (16 * C_p)
  let δ : ℝ := 1 / (4096 * ((T₀ : ℝ) + 1))
  refine ⟨δ, by positivity, fun F _ _ k d hk hkd ↦ ?_⟩
  change (k : ℝ) ^ α ≤ (d : ℝ) at hkd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_ge_two : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) :=
    (Real.one_le_rpow (by linarith) hα_pos.le).trans hkd
  have hlog_ge_one : 1 ≤ Real.logb 2 (k : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (k : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hk_ge_two
  have hlog_pos : 0 < Real.logb 2 (k : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge_one
  have h64α : (64 : ℝ) ^ α ≤ 64 := by
    calc (64 : ℝ) ^ α ≤ (64 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_le_one
      _ = 64 := Real.rpow_one 64
  have hk_split : (k : ℝ) ^ α = (64 : ℝ) ^ α * ((k : ℝ) / 64) ^ α := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    ring
  let t : ℕ := ⌊((k : ℝ) / 64) ^ α⌋₊
  by_cases hlarge : T₀ ≤ t
  · have ht32 : 32 ≤ t := le_trans (le_trans (le_max_left 32 p) (le_max_left _ _)) hlarge
    have hpt : p ≤ t := le_trans (le_trans (le_max_right 32 p) (le_max_left _ _)) hlarge
    have htCp : 16 * C_p ≤ t := le_trans (le_max_right _ _) hlarge
    have ht_le_rpow : (t : ℝ) ≤ ((k : ℝ) / 64) ^ α := Nat.floor_le (by positivity)
    have hrpow_lt_t1 : ((k : ℝ) / 64) ^ α < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have h64_tp_le_k : 64 * t ^ (p - 1) ≤ k := by
      have hpowR : ((t : ℝ) ^ (p - 1)) ≤ (((k : ℝ) / 64) ^ α) ^ (p - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le_rpow (p - 1)
      rw [← Real.rpow_natCast (((k : ℝ) / 64) ^ α) (p - 1),
        ← Real.rpow_mul (by positivity), hα_mul, Real.rpow_one] at hpowR
      have hmulR : ((64 * t ^ (p - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_le.mp hmulR
    have h32_tp_lt_k : 32 * t ^ (p - 1) < k := by
      have htp_pos : 1 ≤ t ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hk_le_64_t1 : k ≤ 64 * (t + 1) ^ (p - 1) := by
      have hpowR : (((k : ℝ) / 64) ^ α) ^ (p - 1) ≤ ((t : ℝ) + 1) ^ (p - 1) :=
        pow_le_pow_left₀ (by positivity) hrpow_lt_t1.le (p - 1)
      rw [← Real.rpow_natCast (((k : ℝ) / 64) ^ α) (p - 1),
        ← Real.rpow_mul (by positivity), hα_mul, Real.rpow_one] at hpowR
      have hmulR : (k : ℝ) ≤ ((64 * (t + 1) ^ (p - 1) : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_le.mp hmulR
    have hk_le_two_pow : k ≤ 2 ^ (t / 8) :=
      hk_le_64_t1.trans (poly_le_two_pow_div_eight p htCp)
    have ht_le_kα : (t : ℝ) ≤ (k : ℝ) ^ α :=
      ht_le_rpow.trans (Real.rpow_le_rpow (by positivity) (by linarith) hα_pos.le)
    have ht_le_k : t ≤ k := Nat.cast_le.mp <| ht_le_kα.trans <|
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hα_le_one).trans_eq (Real.rpow_one _)
    have ht_le_d : t ≤ d := Nat.cast_le.mp (ht_le_kα.trans hkd)
    let m : ℕ := Nat.log t d
    have ht1 : 1 < t := by omega
    have hm1 : 1 ≤ m := Nat.le_log_of_pow_le ht1 (by simpa using ht_le_d)
    have htm_le_d : t ^ m ≤ d := Nat.pow_log_le_self t (by omega)
    have hd_lt_pow : d < t ^ (m + 1) := Nat.lt_pow_succ_log_self ht1 d
    have hprob := prob_lt_one_of_large_t p (by omega) hpt hm1 h32_tp_lt_k
    obtain ⟨G, hG, hn_le⟩ :=
      exists_bipartiteNearlyOrthogonalFinset_charP_of_prob_lt p F
        (by omega) (by omega) htm_le_d hprob
    refine ⟨G, hG, ?_⟩
    have htwo_pow_le_G : 2 ^ (m * (t / 8)) ≤ G.card := by
      have hk_mul : k * 2 ^ (m * (t / 8)) ≤ k * G.card := by
        have hk_pow : k ≤ p ^ (m * (t / 8)) := by
          calc k ≤ 2 ^ (t / 8) := hk_le_two_pow
            _ ≤ 2 ^ (m * (t / 8)) :=
                Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hm1)
            _ ≤ p ^ (m * (t / 8)) := Nat.pow_le_pow_left hp2 (m * (t / 8))
        have htwo_le_p : 2 ^ (m * (t / 8)) ≤ p ^ (m * (t / 8)) :=
          Nat.pow_le_pow_left hp2 (m * (t / 8))
        have hadd_le : m * (t / 8) + m * (t / 8) ≤ m * (t / 4) := by
          have : t / 8 + t / 8 ≤ t / 4 := by omega
          nlinarith
        calc k * 2 ^ (m * (t / 8))
            ≤ p ^ (m * (t / 8)) * p ^ (m * (t / 8)) := Nat.mul_le_mul hk_pow htwo_le_p
          _ = p ^ (m * (t / 8) + m * (t / 8)) := (pow_add p _ _).symm
          _ ≤ p ^ (m * (t / 4)) := Nat.pow_le_pow_right hp.pos hadd_le
          _ ≤ (k - 1) * G.card := hn_le
          _ ≤ k * G.card := Nat.mul_le_mul_right _ (Nat.sub_le k 1)
      exact Nat.le_of_mul_le_mul_left hk_mul (by omega)
    have hd_le_kpow : d ≤ k ^ (2 * m) := by
      calc d ≤ t ^ (m + 1) := hd_lt_pow.le
        _ ≤ t ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ k ^ (2 * m) := Nat.pow_le_pow_left ht_le_k (2 * m)
    have hd_le_rpow : (d : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (k : ℝ) * (2 * (m : ℝ))) := by
      have hdR : (d : ℝ) ≤ ((k ^ (2 * m) : ℕ) : ℝ) := by exact_mod_cast hd_le_kpow
      rw [Nat.cast_pow, ← Real.rpow_natCast] at hdR
      have hk_eq : (k : ℝ) = (2 : ℝ) ^ Real.logb 2 (k : ℝ) :=
        (Real.rpow_logb (by norm_num) (by norm_num) hk_pos).symm
      calc (d : ℝ) ≤ (k : ℝ) ^ ((2 * m : ℕ) : ℝ) := hdR
        _ = ((2 : ℝ) ^ Real.logb 2 (k : ℝ)) ^ ((2 * m : ℕ) : ℝ) := by rw [← hk_eq]
        _ = (2 : ℝ) ^ (Real.logb 2 (k : ℝ) * (2 * (m : ℝ))) := by
            rw [← Real.rpow_mul (by norm_num)]
            push_cast
            ring_nf
    have hstep1 :
        (d : ℝ) ^ (δ * (k : ℝ) ^ α / Real.logb 2 (k : ℝ)) ≤
          (2 : ℝ) ^ (2 * δ * (m : ℝ) * (k : ℝ) ^ α) := by
      calc (d : ℝ) ^ (δ * (k : ℝ) ^ α / Real.logb 2 (k : ℝ))
          ≤ ((2 : ℝ) ^ (Real.logb 2 (k : ℝ) * (2 * (m : ℝ)))) ^
              (δ * (k : ℝ) ^ α / Real.logb 2 (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hd_le_rpow (by positivity)
        _ = (2 : ℝ) ^ (2 * δ * (m : ℝ) * (k : ℝ) ^ α) := by
            rw [← Real.rpow_mul (by norm_num)]
            congr 1
            have hne : Real.logb 2 (k : ℝ) ≠ 0 := ne_of_gt hlog_pos
            field_simp [hne]
    have hkα_le_t : (k : ℝ) ^ α ≤ 2048 * ((t / 8 : ℕ) : ℝ) := by
      have ht_divR : (t : ℝ) + 1 ≤ 16 * ((t / 8 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : t + 1 ≤ 16 * (t / 8))
      calc (k : ℝ) ^ α
          = (64 : ℝ) ^ α * ((k : ℝ) / 64) ^ α := hk_split
        _ ≤ 64 * ((t : ℝ) + 1) :=
            mul_le_mul h64α hrpow_lt_t1.le (by positivity) (by norm_num)
        _ ≤ 64 * (16 * ((t / 8 : ℕ) : ℝ)) := by linarith
        _ ≤ 2048 * ((t / 8 : ℕ) : ℝ) := by linarith
    have hδ_le : 2 * δ ≤ 1 / 2048 := by
      dsimp only [δ]
      have hT₀_nn : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hstep2 :
        (2 : ℝ) ^ (2 * δ * (m : ℝ) * (k : ℝ) ^ α) ≤
          (2 : ℝ) ^ ((m * (t / 8) : ℕ) : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      push_cast
      calc 2 * δ * (m : ℝ) * (k : ℝ) ^ α
          ≤ (1 / 2048) * (m : ℝ) * (2048 * ((t / 8 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hδ_le hm_nn)
              hkα_le_t (by positivity) (by positivity)
        _ = (m : ℝ) * ((t / 8 : ℕ) : ℝ) := by ring
    refine hstep1.trans (hstep2.trans ?_)
    rw [Real.rpow_natCast]
    exact_mod_cast htwo_pow_le_G
  · have ht_lt : t < T₀ := lt_of_not_ge hlarge
    have hrpow_le_T₀ : ((k : ℝ) / 64) ^ α ≤ (T₀ : ℝ) + 1 :=
      (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast Nat.succ_le_succ ht_lt.le)
    have hkα_le_T₀ : (k : ℝ) ^ α ≤ 64 * ((T₀ : ℝ) + 1) := by
      calc (k : ℝ) ^ α
          = (64 : ℝ) ^ α * ((k : ℝ) / 64) ^ α := hk_split
        _ ≤ 64 * ((T₀ : ℝ) + 1) :=
            mul_le_mul h64α hrpow_le_T₀ (by positivity) (by norm_num)
    have hexp_le_one : δ * (k : ℝ) ^ α / Real.logb 2 (k : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hlog_pos]
      have h1 : δ * (k : ℝ) ^ α ≤ 1 := by
        dsimp only [δ]
        have hT₀_pos : (0 : ℝ) < 4096 * ((T₀ : ℝ) + 1) := by positivity
        rw [one_div_mul_eq_div, div_le_one hT₀_pos]
        have hT₀_nn : (0 : ℝ) ≤ (T₀ : ℝ) := Nat.cast_nonneg T₀
        linarith
      linarith
    refine ⟨standardBasisFinset F d,
      isBipartiteNearlyOrthogonalFinset_standardBasis F d hk, ?_⟩
    rw [card_standardBasisFinset]
    calc (d : ℝ) ^ (δ * (k : ℝ) ^ α / Real.logb 2 (k : ℝ))
        ≤ (d : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd_ge_one hexp_le_one
      _ = (d : ℝ) := Real.rpow_one (d : ℝ)

/-- Finset version of Theorem 4.1: for every prime `p`,
there exists `δ > 0` such that for every field `F` of characteristic `p` and all integers `k ≥ 2`
and `d ≥ k ^ (1 / (p - 1))`, there exists a `k`-nearly orthogonal finset
`G : Finset (Fin d → F)` of cardinality at least `d ^ (δ * k ^ (1 / (p - 1)) / log₂ k)`. -/
theorem exists_nearlyOrthogonalFinset_card_ge_of_charP (p : ℕ) [Fact p.Prime] :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (F : Type*) [Field F] [CharP F p] (k d : ℕ),
        2 ≤ k → (k : ℝ) ^ (1 / ((p : ℝ) - 1)) ≤ (d : ℝ) →
        ∃ G : Finset (Fin d → F),
          IsNearlyOrthogonalFinset k G ∧
          (d : ℝ) ^ (δ * (k : ℝ) ^ (1 / ((p : ℝ) - 1)) / Real.logb 2 (k : ℝ)) ≤
            (G.card : ℝ) := by
  obtain ⟨δ, hδ, hthm⟩ := exists_bipartiteNearlyOrthogonalFinset_card_ge p
  refine ⟨δ, hδ, fun F _ _ k d hk hkd ↦ ?_⟩
  obtain ⟨G, hG, hcard⟩ := hthm F k d hk hkd
  exact ⟨G, hG.isNearlyOrthogonalFinset, hcard⟩

/-- **Theorem 1.2**: for every prime `p`, there exists a constant
`δ > 0` such that for every field `F` of characteristic `p` and all integers `k ≥ 2` and
`d ≥ k ^ (1 / (p - 1))`,
`d ^ (δ * k ^ (1 / (p - 1)) / log₂ k) ≤ nearlyOrthogonalMaxCard F d k`. -/
theorem exists_const_nearlyOrthogonalMaxCard_char_p_ge (p : ℕ) [Fact p.Prime] :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (F : Type*) [Field F] [CharP F p] (k d : ℕ),
        2 ≤ k → (k : ℝ) ^ (1 / ((p : ℝ) - 1)) ≤ (d : ℝ) →
        (d : ℝ) ^ (δ * (k : ℝ) ^ (1 / ((p : ℝ) - 1)) / Real.logb 2 (k : ℝ)) ≤
          (nearlyOrthogonalMaxCard F d k : ℝ) := by
  obtain ⟨δ, hδ, hthm⟩ := exists_nearlyOrthogonalFinset_card_ge_of_charP p
  refine ⟨δ, hδ, fun F _ _ k d hk hkd ↦ ?_⟩
  obtain ⟨G, hG, hcard⟩ := hthm F k d hk hkd
  refine hcard.trans ?_
  exact_mod_cast le_nearlyOrthogonalMaxCard_of_isNearlyOrthogonalFinset hG

end MainTheorems

end Papers.arxiv_2402_08274
