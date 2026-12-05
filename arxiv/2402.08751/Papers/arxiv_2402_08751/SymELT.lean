module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kordag Mehmet Kilic, Jin Sima, Jehoshua
   Bruck, "Nearest Neighbor Representations of Neural Circuits", arXiv:2402.08751,
   https://arxiv.org/abs/2402.08751. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08751.Basic
public import Papers.arxiv_2402_08751.Polytope

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1): NN Representations of `SYM ∘ ELT` Circuits

This module formalizes Theorem 2 and Corollary 2.1 of `arXiv:2402.08751`:

* `theorem_sym_elt` (Theorem 2 / `th:sym_elt`): `SYM ∘ ELT` under regularity conditions with
  `≤ ∑_{t ∈ 𝒯} C(m, m - t) 2^{m - t}` anchors and resolution `O(log m + RES(diag(W Wᵀ)))`.
* `corollary_and_eq`, `corollary_or_eq`, `corollary_parity_eq` (Corollary 2.1 / `cor:sym_eq`):
  `AND_m ∘ EQ_{2n}` (`2m + 1`), `OR_m ∘ EQ_{2n}` (`(m + 2) 2^{m - 1}`), and
  `PARITY_m ∘ EQ_{2n}` (`3^m`), each with resolution `O(n)`.
-/

public section

namespace Papers.arxiv_2402_08751

open Cslib Finset

/-! ### Helper lemmas for orthogonal signed combinations -/

private def signInt (b : Bool) : ℤ := if b then 1 else -1

private lemma sq_signInt (b : Bool) : (signInt b) ^ 2 = 1 := by
  cases b <;> norm_num [signInt]

private lemma sqDist_ortho_combo {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (xStar x : BitString n) (S : ℤ)
    (hnorm : ∀ i : Fin m, ∑ r : Fin n, (W i r) ^ 2 = S)
    (horth : ∀ i j : Fin m, i ≠ j → ∑ r : Fin n, W i r * W j r = 0)
    (hfeas : ∀ i : Fin m, dotBit (W i) xStar = b i)
    (I : Finset (Fin m)) (σ : Fin m → ℤ) (hσ : ∀ i ∈ I, (σ i) ^ 2 = 1) (d : ℚ) :
    let a : Fin n → ℚ := fun r =>
      bitVal (xStar r) + d * ∑ i ∈ I, (σ i : ℚ) * (W i r : ℚ)
    sqDist (fun r => bitVal (R := ℚ) (x r)) a -
      sqDist (fun r => bitVal (R := ℚ) (x r)) (fun r => bitVal (xStar r)) =
      -2 * d * ∑ i ∈ I, (σ i : ℚ) * ((dotBit (W i) x - b i : ℤ) : ℚ) +
        d ^ 2 * (I.card : ℚ) * (S : ℚ) := by
  intro a
  set u : Fin n → ℚ := fun r => ∑ i ∈ I, (σ i : ℚ) * (W i r : ℚ)
  have hsq : sqDist (fun r => bitVal (R := ℚ) (x r)) a -
      sqDist (fun r => bitVal (R := ℚ) (x r)) (fun r => bitVal (xStar r)) =
      -2 * d * (∑ r : Fin n, u r * (bitVal (x r) - bitVal (xStar r))) +
        d ^ 2 * (∑ r : Fin n, (u r) ^ 2) := by
    simp only [sqDist_eq]
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ r : Fin n,
        (bitVal (R := ℚ) (x r) - a r) ^ 2 - (bitVal (R := ℚ) (x r) - bitVal (xStar r)) ^ 2 =
          (-2 * d) * (u r * (bitVal (x r) - bitVal (xStar r))) + d ^ 2 * (u r) ^ 2 := by
      intro r
      simp only [a, u]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdot : (∑ r : Fin n, u r * (bitVal (R := ℚ) (x r) - bitVal (xStar r))) =
      ∑ i ∈ I, (σ i : ℚ) * ((dotBit (W i) x - b i : ℤ) : ℚ) := by
    simp only [u, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [← hfeas i]
    simp only [dotBit_eq]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => by
      cases x r <;> cases xStar r <;> simp [bitVal_eq]
  have hu_norm : (∑ r : Fin n, (u r) ^ 2) = (I.card : ℚ) * (S : ℚ) := by
    have hsq_u : ∀ r : Fin n, (u r) ^ 2 =
        ∑ i ∈ I, ∑ j ∈ I, (σ i : ℚ) * (σ j : ℚ) * ((W i r : ℚ) * (W j r : ℚ)) := by
      intro r
      simp only [u, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hsq_u]
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ I,
        (∑ r : Fin n, ∑ j ∈ I, (σ i : ℚ) * (σ j : ℚ) * ((W i r : ℚ) * (W j r : ℚ))) =
          (S : ℚ) := by
      intro i hi
      rw [Finset.sum_comm]
      have hterm : ∀ j ∈ I,
          (∑ r : Fin n, (σ i : ℚ) * (σ j : ℚ) * ((W i r : ℚ) * (W j r : ℚ))) =
            if j = i then (S : ℚ) else 0 := by
        intro j _
        rw [← Finset.mul_sum]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
          have hσi : (σ j : ℚ) * (σ j : ℚ) = 1 := by
            have := hσ j hi
            exact_mod_cast (show σ j * σ j = 1 by simpa [sq] using this)
          have hSn : (∑ r : Fin n, (W j r : ℚ) * (W j r : ℚ)) = (S : ℚ) := by
            rw [← hnorm j]
            push_cast
            refine Finset.sum_congr rfl fun r _ => by ring
          rw [hσi, one_mul, hSn]
        · simp only [hji, ↓reduceIte]
          have horth' : (∑ r : Fin n, (W i r : ℚ) * (W j r : ℚ)) = 0 := by
            have h0 := horth i j (Ne.symm hji)
            exact_mod_cast h0
          rw [horth', mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [hi, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  rw [hsq, hdot, hu_norm]
  ring

private lemma card_sigma_powerset_sign {m : ℕ} (T : Finset ℕ) :
    Fintype.card (Σ t : {t // t ∈ T},
      Σ I : {I : Finset (Fin m) // I.card = m - t.1}, (I.1 → Bool)) =
      ∑ t ∈ T, m.choose (m - t) * 2 ^ (m - t) := by
  classical
  rw [Fintype.card_sigma]
  rw [← Finset.sum_attach T (fun t => m.choose (m - t) * 2 ^ (m - t))]
  rw [Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.card_sigma]
  have hinner : ∀ I : {I : Finset (Fin m) // I.card = m - t.1},
      Fintype.card (I.1 → Bool) = 2 ^ (m - t.1) := by
    intro I
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, I.2]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  have hbij : Fintype.card {I : Finset (Fin m) // I.card = m - t.1} =
      ((Finset.univ : Finset (Fin m)).powersetCard (m - t.1)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun I => ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
        invFun := fun I => ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Generalized Engine for Theorem 2 (`SYM ∘ ELT`) -/

private theorem sym_elt_construct {m n : ℕ} (g : BooleanFunction m) (hg : g.IsSymmetric)
    (W : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hreg : RegularityConditions W b)
    (S : ℤ) (hS_pos : 0 < S) (hnorm : ∀ i : Fin m, ∑ r : Fin n, (W i r) ^ 2 = S)
    (d : ℚ) (hd_pos : 0 < d)
    (hgap : ∀ w ≤ m, ∀ tStar ∈ leftBoundaries g, ∀ t ∈ leftBoundaries g,
      tStar ≤ w → (∀ u ∈ leftBoundaries g, tStar < u → w < u) → tStar < t →
      d * (S : ℚ) * ((t - tStar : ℕ) : ℚ) < 2 * ((t - w : ℕ) : ℚ)) :
    ∃ (xStar : BitString n),
      (∀ i : Fin m, dotBit (W i) xStar = b i) ∧
      ∃ r : RationalNNRep (symEltCircuit g W b),
        r.size = ∑ t ∈ leftBoundaries g, m.choose (m - t) * 2 ^ (m - t) ∧
        (∀ a ∈ r.pos ∪ r.neg, ∃ (I : Finset (Fin m)) (σ : Fin m → ℤ),
          (∀ i ∈ I, σ i = 1 ∨ σ i = -1) ∧
          a = fun j => bitVal (xStar j) + d * ∑ i ∈ I, (σ i : ℚ) * (W i j : ℚ)) := by
  classical
  obtain ⟨xStar, hxStar⟩ := hreg.feasible
  let T := leftBoundaries g
  let ι := Σ t : {t // t ∈ T}, Σ I : {I : Finset (Fin m) // I.card = m - t.1}, (I.1 → Bool)
  let σExt : ∀ {I : Finset (Fin m)}, (I → Bool) → Fin m → ℤ := fun {I} σ i =>
    if h : i ∈ I then signInt (σ ⟨i, h⟩) else 0
  let anchor : ι → Fin n → ℚ := fun idx r =>
    bitVal (xStar r) + d * ∑ i ∈ idx.2.1.1, (σExt idx.2.2 i : ℚ) * (W i r : ℚ)
  let label : ι → Bool := fun idx => symProfile g idx.1.1
  have hS_ne : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hinj : Function.Injective anchor := by
    intro idx₁ idx₂ hEq
    have hdiff : ∀ (idx : ι) (i : Fin m),
        ∑ r : Fin n, (W i r : ℚ) * (anchor idx r - bitVal (xStar r)) =
          d * (S : ℚ) * (if i ∈ idx.2.1.1 then (σExt idx.2.2 i : ℚ) else 0) := by
      intro idx i
      have h1 : ∀ r : Fin n, (W i r : ℚ) * (anchor idx r - bitVal (xStar r)) =
          d * ∑ j ∈ idx.2.1.1, (σExt idx.2.2 j : ℚ) * ((W i r : ℚ) * (W j r : ℚ)) := by
        intro r
        simp only [anchor, add_sub_cancel_left, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ j ∈ idx.2.1.1,
          (∑ r : Fin n, (σExt idx.2.2 j : ℚ) * ((W i r : ℚ) * (W j r : ℚ))) =
            if j = i then (σExt idx.2.2 i : ℚ) * (S : ℚ) else 0 := by
        intro j _
        rw [← Finset.mul_sum]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
          congr 1
          rw [← hnorm j]; push_cast
          refine Finset.sum_congr rfl fun r _ => by ring
        · simp only [hji, ↓reduceIte]
          have h0 : (∑ r : Fin n, (W i r : ℚ) * (W j r : ℚ)) = 0 := by
            exact_mod_cast hreg.orthogonal i j (Ne.symm hji)
          rw [h0, mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      split_ifs <;> ring
    have hcoeff : ∀ i : Fin m,
        (if i ∈ idx₁.2.1.1 then (σExt idx₁.2.2 i : ℚ) else 0) =
          (if i ∈ idx₂.2.1.1 then (σExt idx₂.2.2 i : ℚ) else 0) := by
      intro i
      have h1 := hdiff idx₁ i
      rw [hEq, hdiff idx₂ i] at h1
      exact mul_left_cancel₀ (mul_ne_zero hd_ne hS_ne) h1.symm
    have hI_eq : idx₁.2.1.1 = idx₂.2.1.1 := by
      ext i
      have hc := hcoeff i
      constructor
      · intro hi
        by_contra hnot
        simp only [hi, hnot, ↓reduceIte, σExt, ↓reduceDIte] at hc
        cases h : idx₁.2.2 ⟨i, hi⟩ <;> simp [h, signInt] at hc
      · intro hi
        by_contra hnot
        simp only [hi, hnot, ↓reduceIte, σExt, ↓reduceDIte] at hc
        cases h : idx₂.2.2 ⟨i, hi⟩ <;> simp [h, signInt] at hc
    have ht_eq : idx₁.1 = idx₂.1 := by
      apply Subtype.ext
      have h1 := idx₁.2.1.2
      have h2 := idx₂.2.1.2
      have hm1 := mem_leftBoundaries_le g idx₁.1.2
      have hm2 := mem_leftBoundaries_le g idx₂.1.2
      rw [hI_eq] at h1
      omega
    rcases idx₁ with ⟨t₁, I₁, σ₁⟩
    rcases idx₂ with ⟨t₂, I₂, σ₂⟩
    dsimp only at ht_eq hI_eq hcoeff
    subst ht_eq
    have hI_sub : I₁ = I₂ := Subtype.ext hI_eq
    subst hI_sub
    congr 1; congr 1
    funext ⟨i, hi⟩
    have hc := hcoeff i
    simp only [hi, ↓reduceIte, σExt, ↓reduceDIte] at hc
    cases h1 : σ₁ ⟨i, hi⟩ <;> cases h2 : σ₂ ⟨i, hi⟩ <;> simp [h1, h2, signInt] at hc ⊢ <;>
      norm_num at hc
  have hdisj : ∀ i j : ι, label i = true → label j = false → anchor i ≠ anchor j := by
    intro i j hi hj hEq
    have := hinj hEq
    subst this
    rw [hi] at hj
    exact Bool.noConfusion hj
  have hsep : ∀ x : BitString n, ∃ idx : ι, label idx = symEltCircuit g W b x ∧
      ∀ idx' : ι, label idx' ≠ symEltCircuit g W b x →
        sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor idx) <
          sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor idx') := by
    intro x
    let z : BitString m := fun i => exactThresholdFn (W i) (b i) x
    let w := BitString.weight z
    have hw_le : w ≤ m := BitString.weight_le_length z
    obtain ⟨tStar, htStar_mem, htStar_le, htStar_prof, htStar_max⟩ :=
      exists_leftBoundary_of_weight g hw_le
    let bad : Finset (Fin m) := Finset.univ.filter fun i => dotBit (W i) x ≠ b i
    have hbad_card : bad.card = m - w := by
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (fun i => dotBit (W i) x = b i)
      have hw_eq : w = (Finset.univ.filter fun i : Fin m => dotBit (W i) x = b i).card := by
        simp [w, BitString.weight, z, exactThresholdFn_eq]
      have hbad_eq : bad = Finset.univ.filter (fun i : Fin m => ¬ dotBit (W i) x = b i) := rfl
      have hcard_u : (Finset.univ : Finset (Fin m)).card = m := by simp
      rw [← hw_eq, ← hbad_eq, hcard_u] at hcomp
      omega
    have hbad_le : bad.card ≤ m - tStar := by omega
    have hex_I : ∃ I : Finset (Fin m), bad ⊆ I ∧ I.card = m - tStar := by
      have hex_extra : ∃ E ⊆ (Finset.univ \ bad), E.card = (m - tStar) - bad.card := by
        apply Finset.exists_subset_card_eq
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨E, hE_sub, hE_card⟩ := hex_extra
      have hdisj_bE : Disjoint bad E :=
        Finset.disjoint_of_subset_right hE_sub Finset.disjoint_sdiff
      refine ⟨bad ∪ E, Finset.subset_union_left, ?_⟩
      rw [Finset.card_union_of_disjoint hdisj_bE, hE_card]
      omega
    obtain ⟨IStar, hbad_sub, hIStar_card⟩ := hex_I
    let σStar : IStar → Bool := fun i => decide (0 ≤ dotBit (W i.1) x - b i.1)
    let idxStar : ι := ⟨⟨tStar, htStar_mem⟩, ⟨IStar, hIStar_card⟩, σStar⟩
    have hlabelStar : label idxStar = symEltCircuit g W b x := by
      change symProfile g tStar = g z
      rw [htStar_prof, symProfile_weight_eq hg z]
    refine ⟨idxStar, hlabelStar, fun idx' hne => ?_⟩
    have hdist : ∀ idx : ι,
        sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor idx) -
          sqDist (fun r => bitVal (R := ℚ) (x r)) (fun r => bitVal (xStar r)) =
          -2 * d * ∑ i ∈ idx.2.1.1, (σExt idx.2.2 i : ℚ) * ((dotBit (W i) x - b i : ℤ) : ℚ) +
            d ^ 2 * ((m - idx.1.1 : ℕ) : ℚ) * (S : ℚ) := by
      intro idx
      have hsq := sqDist_ortho_combo W b xStar x S hnorm hreg.orthogonal hxStar
        idx.2.1.1 (σExt idx.2.2) (fun i hi => by simp [σExt, hi, sq_signInt]) d
      rw [idx.2.1.2] at hsq
      exact hsq
    let M : ℤ := ∑ i ∈ bad, |dotBit (W i) x - b i|
    have hStar_sum : (∑ i ∈ IStar, (σExt σStar i : ℚ) * ((dotBit (W i) x - b i : ℤ) : ℚ)) =
        (M : ℚ) := by
      have h1 : ∀ i ∈ IStar,
          (σExt σStar i : ℚ) * ((dotBit (W i) x - b i : ℤ) : ℚ) =
            ((|dotBit (W i) x - b i| : ℤ) : ℚ) := by
        intro i hi
        simp only [σExt, hi, ↓reduceDIte, σStar, signInt]
        by_cases hnn : 0 ≤ dotBit (W i) x - b i
        · simp only [hnn, decide_true, ↓reduceIte, Int.cast_one, one_mul, abs_of_nonneg hnn]
        · have hneg : dotBit (W i) x - b i < 0 := not_le.mp hnn
          simp only [hnn, decide_false, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one,
            neg_mul, one_mul, abs_of_neg hneg]
      rw [Finset.sum_congr rfl h1]
      have h2 : ∑ i ∈ IStar, ((|dotBit (W i) x - b i| : ℤ) : ℚ) =
          ∑ i ∈ bad, ((|dotBit (W i) x - b i| : ℤ) : ℚ) := by
        symm
        apply Finset.sum_subset hbad_sub
        intro i _ hnot
        have hEq0 : dotBit (W i) x = b i := by simpa [bad] using hnot
        simp [hEq0]
      simp only [M, Int.cast_sum]
      exact h2
    have hprime_le : ∀ (I : Finset (Fin m)) (σ : Fin m → ℤ),
        (∀ i ∈ I, (σ i) ^ 2 = 1) →
        (∑ i ∈ I, (σ i : ℚ) * ((dotBit (W i) x - b i : ℤ) : ℚ)) ≤
          ((∑ i ∈ I ∩ bad, |dotBit (W i) x - b i| : ℤ) : ℚ) := by
      intro I σ hσ
      calc
        (∑ i ∈ I, (σ i : ℚ) * ((dotBit (W i) x - b i : ℤ) : ℚ))
          ≤ ∑ i ∈ I, ((|dotBit (W i) x - b i| : ℤ) : ℚ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hσ1 : σ i = 1 ∨ σ i = -1 := by
              have hsq1 := hσ i hi
              have : (σ i - 1) * (σ i + 1) = 0 := by linarith
              rcases mul_eq_zero.mp this with h | h <;> omega
            rcases hσ1 with h1 | h1 <;> rw [h1]
            · simp only [Int.cast_one, one_mul]; exact_mod_cast le_abs_self _
            · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
              exact_mod_cast neg_le_abs _
        _ = ((∑ i ∈ I ∩ bad, |dotBit (W i) x - b i| : ℤ) : ℚ) := by
            rw [Int.cast_sum]
            symm
            apply Finset.sum_subset Finset.inter_subset_left
            intro i hi hnot
            have hnot_bad : i ∉ bad := fun hb => hnot (Finset.mem_inter.mpr ⟨hi, hb⟩)
            have hEq0 : dotBit (W i) x = b i := by simpa [bad] using hnot_bad
            simp [hEq0]
    have ht_ne : idx'.1.1 ≠ tStar := by
      intro hEq
      apply hne
      change symProfile g idx'.1.1 = symEltCircuit g W b x
      rw [hEq]
      exact hlabelStar
    have hSq : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS_pos
    have h1 : sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor idxStar) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) (fun r => bitVal (xStar r)) =
        -2 * d * (M : ℚ) + d ^ 2 * ((m - tStar : ℕ) : ℚ) * (S : ℚ) := by
      have h0 := hdist idxStar
      dsimp only [idxStar] at h0
      rw [hStar_sum] at h0
      exact h0
    have h2 := hdist idx'
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have hle_M : (∑ i ∈ idx'.2.1.1, (σExt idx'.2.2 i : ℚ) * ((dotBit (W i) x - b i : ℤ) : ℚ)) ≤
          (M : ℚ) := by
        refine le_trans (hprime_le idx'.2.1.1 (σExt idx'.2.2)
          (fun i hi => by simp [σExt, hi, sq_signInt])) ?_
        exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun _ _ _ => abs_nonneg _)
      have hmt : ((m - tStar : ℕ) : ℚ) < ((m - idx'.1.1 : ℕ) : ℚ) := by
        have htStar_le_m := mem_leftBoundaries_le g htStar_mem
        exact_mod_cast (show m - tStar < m - idx'.1.1 by omega)
      have hpen : d ^ 2 * ((m - tStar : ℕ) : ℚ) * (S : ℚ) <
          d ^ 2 * ((m - idx'.1.1 : ℕ) : ℚ) * (S : ℚ) := by
        have hd2S : 0 < d ^ 2 * (S : ℚ) := mul_pos (sq_pos_of_pos hd_pos) hSq
        nlinarith
      nlinarith
    · have hw_lt : w < idx'.1.1 := htStar_max idx'.1.1 idx'.1.2 hgt
      have hmiss_card : idx'.1.1 - w ≤ (bad \ idx'.2.1.1).card := by
        have hsub : bad.card - idx'.2.1.1.card ≤ (bad \ idx'.2.1.1).card :=
          Finset.le_card_sdiff _ _
        rw [hbad_card, idx'.2.1.2] at hsub
        have ht'_le_m := mem_leftBoundaries_le g idx'.1.2
        omega
      have hmiss_sum :
          ((idx'.1.1 - w : ℕ) : ℤ) ≤ ∑ i ∈ bad \ idx'.2.1.1, |dotBit (W i) x - b i| := by
        calc
          ((idx'.1.1 - w : ℕ) : ℤ) ≤ ((bad \ idx'.2.1.1).card : ℤ) := by exact_mod_cast hmiss_card
          _ = ∑ _i ∈ bad \ idx'.2.1.1, (1 : ℤ) := by simp
          _ ≤ ∑ i ∈ bad \ idx'.2.1.1, |dotBit (W i) x - b i| := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hne0 : dotBit (W i) x - b i ≠ 0 := by
              have hb := (Finset.mem_sdiff.mp hi).1
              have : dotBit (W i) x ≠ b i := (Finset.mem_filter.mp hb).2
              omega
            exact Int.one_le_abs hne0
      have hsplit_M : M = (∑ i ∈ idx'.2.1.1 ∩ bad, |dotBit (W i) x - b i|) +
          (∑ i ∈ bad \ idx'.2.1.1, |dotBit (W i) x - b i|) := by
        have hunion : (idx'.2.1.1 ∩ bad) ∪ (bad \ idx'.2.1.1) = bad := by
          ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
        have hdisj_i : Disjoint (idx'.2.1.1 ∩ bad) (bad \ idx'.2.1.1) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
        rw [← Finset.sum_union hdisj_i, hunion]
      have hle_Msub :
          (∑ i ∈ idx'.2.1.1, (σExt idx'.2.2 i : ℚ) * ((dotBit (W i) x - b i : ℤ) : ℚ)) ≤
            (M : ℚ) - ((idx'.1.1 - w : ℕ) : ℚ) := by
        have hstep1 := hprime_le idx'.2.1.1 (σExt idx'.2.2)
          (fun i hi => by simp [σExt, hi, sq_signInt])
        have hstep2 : ((∑ i ∈ idx'.2.1.1 ∩ bad, |dotBit (W i) x - b i| : ℤ) : ℚ) ≤
            (M : ℚ) - ((idx'.1.1 - w : ℕ) : ℚ) := by
          have : (∑ i ∈ idx'.2.1.1 ∩ bad, |dotBit (W i) x - b i|) ≤
              M - ((idx'.1.1 - w : ℕ) : ℤ) := by
            linarith
          exact_mod_cast this
        exact le_trans hstep1 hstep2
      have hgap' := hgap w hw_le tStar htStar_mem idx'.1.1 idx'.1.2 htStar_le htStar_max hgt
      have ht'_le_m := mem_leftBoundaries_le g idx'.1.2
      have hsub_mt : ((m - tStar : ℕ) : ℚ) - ((m - idx'.1.1 : ℕ) : ℚ) =
          ((idx'.1.1 - tStar : ℕ) : ℚ) := by
        have : (m - tStar : ℕ) = (m - idx'.1.1) + (idx'.1.1 - tStar) := by omega
        have hq : ((m - tStar : ℕ) : ℚ) =
            ((m - idx'.1.1 : ℕ) : ℚ) + ((idx'.1.1 - tStar : ℕ) : ℚ) := by
          exact_mod_cast this
        linarith
      have hkey : d * (d * (S : ℚ) * ((idx'.1.1 - tStar : ℕ) : ℚ) -
          2 * ((idx'.1.1 - w : ℕ) : ℚ)) < 0 :=
        mul_neg_of_pos_of_neg hd_pos (by linarith)
      have hmul : -2 * d * (M : ℚ) +
          2 * d * (∑ i ∈ idx'.2.1.1, (σExt idx'.2.2 i : ℚ) * ((dotBit (W i) x - b i : ℤ) : ℚ)) ≤
          -2 * d * ((idx'.1.1 - w : ℕ) : ℚ) := by nlinarith
      have hpen : d ^ 2 * ((m - tStar : ℕ) : ℚ) * (S : ℚ) -
          d ^ 2 * ((m - idx'.1.1 : ℕ) : ℚ) * (S : ℚ) =
          d ^ 2 * (S : ℚ) * ((idx'.1.1 - tStar : ℕ) : ℚ) := by
        rw [← hsub_mt]; ring
      linarith
  let r := RationalNNRep.ofIndexed anchor label hdisj hsep
  refine ⟨xStar, hxStar, r, ?_, ?_⟩
  · rw [RationalNNRep.size_ofIndexed_eq anchor label hinj hdisj hsep]
    exact card_sigma_powerset_sign (leftBoundaries g)
  · intro a ha
    obtain ⟨idx, rfl⟩ := RationalNNRep.mem_pos_union_neg_ofIndexed anchor label hdisj hsep ha
    refine ⟨idx.2.1.1, σExt idx.2.2, fun i hi => ?_, rfl⟩
    simp only [σExt, hi, ↓reduceDIte, signInt]
    cases idx.2.2 ⟨i, hi⟩ <;> simp

/-- **Theorem 2 (`th:sym_elt`)**: Any `SYM ∘ ELT` circuit obeying the regularity conditions with
`m` bottom gates and symmetric top gate `g` admits a rational NN representation of size at most
`∑_{t ∈ 𝒯} C(m, m - t) 2^{m - t}` (where `𝒯 = leftBoundaries g`) and resolution
`O(log m + RES(diag(W Wᵀ)))`. -/
theorem theorem_sym_elt {m n : ℕ} (g : BooleanFunction m) (hg : g.IsSymmetric)
    (W : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hreg : RegularityConditions W b) :
    ∃ r : RationalNNRep (symEltCircuit g W b),
      r.size ≤ ∑ t ∈ leftBoundaries g, m.choose (m - t) * 2 ^ (m - t) ∧
      r.resolution ≤ 3 * Nat.clog 2 (m + 2) + 2 * vecResolution (diagGram W) + 4 := by
  have hsum_ge_one : 1 ≤ ∑ t ∈ leftBoundaries g, m.choose (m - t) * 2 ^ (m - t) := by
    have h0 : 0 ∈ leftBoundaries g := Finset.mem_insert_self _ _
    have hle : m.choose (m - 0) * 2 ^ (m - 0) ≤
        ∑ t ∈ leftBoundaries g, m.choose (m - t) * 2 ^ (m - t) :=
      Finset.single_le_sum (f := fun t => m.choose (m - t) * 2 ^ (m - t))
        (fun _ _ => Nat.zero_le _) h0
    have hpos : 1 ≤ m.choose (m - 0) * 2 ^ (m - 0) := by
      simp [Nat.one_le_two_pow]
    exact le_trans hpos hle
  by_cases hm0 : m = 0
  · subst hm0
    have hconst : ∀ x : BitString n, symEltCircuit g W b x = g (fun i => Fin.elim0 i) := by
      intro x; simp only [symEltCircuit_eq]; congr 1; funext i; exact Fin.elim0 i
    refine ⟨(RationalNNRep.const (g (fun i => Fin.elim0 i))).congr (fun x => (hconst x).symm),
      ?_, ?_⟩
    · simp only [RationalNNRep.size_congr, RationalNNRep.size_const]; exact hsum_ge_one
    · simp only [RationalNNRep.resolution_congr]
      exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    let i0 : Fin m := ⟨0, hm⟩
    let S : ℤ := ∑ r : Fin n, (W i0 r) ^ 2
    have hnorm : ∀ i : Fin m, ∑ r : Fin n, (W i r) ^ 2 = S := fun i => hreg.same_norm i i0
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hS0 : S = 0
    · obtain ⟨xStar, hxStar⟩ := hreg.feasible
      have hW0 : ∀ i : Fin m, ∀ r : Fin n, W i r = 0 := by
        intro i r
        have hsq : (W i r) ^ 2 ≤ S := by
          rw [← hnorm i]
          exact Finset.single_le_sum (fun k _ => sq_nonneg (W i k)) (Finset.mem_univ r)
        nlinarith
      have hb0 : ∀ i : Fin m, b i = 0 := by
        intro i; rw [← hxStar i]; simp [dotBit_eq, hW0]
      have hconst : ∀ x : BitString n, symEltCircuit g W b x = g (fun _ => true) := by
        intro x
        simp only [symEltCircuit_eq, exactThresholdFn_eq]
        congr 1; funext i
        simp [dotBit_eq, hW0, hb0]
      refine ⟨(RationalNNRep.const (g (fun _ => true))).congr (fun x => (hconst x).symm), ?_, ?_⟩
      · simp only [RationalNNRep.size_congr, RationalNNRep.size_const]; exact hsum_ge_one
      · simp only [RationalNNRep.resolution_congr]
        exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      let d : ℚ := 1 / ((m : ℚ) * (S : ℚ))
      have hd_pos : 0 < d := by
        have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
        have hSQ : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS_pos
        positivity
      have hgap : ∀ w ≤ m, ∀ tStar ∈ leftBoundaries g, ∀ t ∈ leftBoundaries g,
          tStar ≤ w → (∀ u ∈ leftBoundaries g, tStar < u → w < u) → tStar < t →
          d * (S : ℚ) * ((t - tStar : ℕ) : ℚ) < 2 * ((t - w : ℕ) : ℚ) := by
        intro w _ tStar _ t ht _ hmax hgt
        have hw_lt : w < t := hmax t ht hgt
        have ht_le : t ≤ m := mem_leftBoundaries_le g ht
        have hSq : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
        have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
        have hdS : d * (S : ℚ) = 1 / (m : ℚ) := by
          simp only [d]; field_simp [hSq, ne_of_gt hmQ]
        rw [hdS]
        have h1 : (1 / (m : ℚ)) * ((t - tStar : ℕ) : ℚ) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one hmQ]
          exact_mod_cast (show t - tStar ≤ m by omega)
        have h2 : (1 : ℚ) ≤ ((t - w : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ t - w by omega)
        linarith
      obtain ⟨xStar, _, r, hsize, hform⟩ :=
        sym_elt_construct g hg W b hreg S hS_pos hnorm d hd_pos hgap
      refine ⟨r, le_of_eq hsize, ?_⟩
      have hS_nat_pos : 0 < S.natAbs := by omega
      have hS_eq_nat : (S.natAbs : ℤ) = S := Int.natAbs_of_nonneg (le_of_lt hS_pos)
      have hS_pow : S.natAbs + 1 ≤ 2 ^ vecResolution (diagGram W) := by
        have h := row_sqNorm_add_one_le_two_pow_vecResolution W i0
        have heq : S.natAbs = ∑ j : Fin n, (W i0 j).natAbs ^ 2 := by
          have hcast : ((∑ j : Fin n, (W i0 j).natAbs ^ 2 : ℕ) : ℤ) = S := by
            push_cast
            refine Finset.sum_congr rfl fun j _ => sq_abs (W i0 j)
          exact_mod_cast hS_eq_nat.trans hcast.symm
        rw [heq]; exact h
      have hm_pow : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 2)
      have hbound_entry : ∀ a ∈ r.pos ∪ r.neg, ∀ j : Fin n,
          ratResolution (a j) ≤ 3 * Nat.clog 2 (m + 2) + 2 * vecResolution (diagGram W) + 4 := by
        intro a ha j
        obtain ⟨I, σ, hσ, rfl⟩ := hform a ha
        dsimp only
        let num : ℤ := (m : ℤ) * S * bitVal (xStar j) + ∑ i ∈ I, σ i * W i j
        have hden_pos : 0 < m * S.natAbs := Nat.mul_pos hm hS_nat_pos
        have ha_eq : bitVal (R := ℚ) (xStar j) + d * ∑ i ∈ I, (σ i : ℚ) * (W i j : ℚ) =
            (num : ℚ) / ((m * S.natAbs : ℕ) : ℚ) := by
          have hS_q : (S.natAbs : ℚ) = (S : ℚ) := by
            calc
              (S.natAbs : ℚ) = ((S.natAbs : ℤ) : ℚ) := by simp
              _ = (S : ℚ) := by rw [hS_eq_nat]
          have hSq : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
          have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hm
          simp only [d, num]
          cases xStar j <;> simp only [bitVal_eq, Bool.false_eq_true, ↓reduceIte, mul_zero,
            mul_one, zero_add, Nat.cast_mul, hS_q] <;> push_cast <;> field_simp [hmQ, hSq]
        rw [ha_eq]
        have hnum_le : num.natAbs ≤ 2 * m * S.natAbs := by
          have hW_le : ∀ i : Fin m, |W i j| ≤ S := by
            intro i
            have hsq : (W i j) ^ 2 ≤ S := by
              rw [← hnorm i]
              exact Finset.single_le_sum (fun k _ => sq_nonneg (W i k)) (Finset.mem_univ j)
            rcases eq_or_ne (W i j) 0 with h0 | h0
            · simp [h0, le_of_lt hS_pos]
            · have hge : 1 ≤ |W i j| := Int.one_le_abs h0
              have : |W i j| ≤ |W i j| * |W i j| := by nlinarith
              have : |W i j| ≤ (W i j) ^ 2 := by simpa [sq_abs, sq] using this
              exact le_trans this hsq
          have hsum_le : |∑ i ∈ I, σ i * W i j| ≤ (m : ℤ) * S := by
            calc
              |∑ i ∈ I, σ i * W i j| ≤ ∑ i ∈ I, |σ i * W i j| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i ∈ I, S := by
                refine Finset.sum_le_sum fun i hi => ?_
                rw [abs_mul]
                have hs : |σ i| = 1 := by rcases hσ i hi with h | h <;> simp [h]
                rw [hs, one_mul]; exact hW_le i
              _ = (I.card : ℤ) * S := by simp
              _ ≤ (m : ℤ) * S := by
                have hc : I.card ≤ m := le_trans (Finset.card_le_univ I) (by simp)
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (le_of_lt hS_pos)
          have htri := abs_add_le ((m : ℤ) * S * bitVal (xStar j)) (∑ i ∈ I, σ i * W i j)
          have h1 : |(m : ℤ) * S * bitVal (xStar j)| ≤ (m : ℤ) * S := by
            cases xStar j <;> simp [bitVal_eq, abs_of_pos hS_pos,
              mul_nonneg (Nat.cast_nonneg m) (le_of_lt hS_pos)]
          have habs : |num| ≤ 2 * (m : ℤ) * S := by linarith
          have hcast : (num.natAbs : ℤ) ≤ ((2 * m * S.natAbs : ℕ) : ℤ) := by
            zify; rw [abs_of_pos hS_pos]; exact habs
          exact_mod_cast hcast
        apply ratResolution_div_le num (m * S.natAbs) hden_pos
        · calc
            num.natAbs + 1 ≤ 2 * m * S.natAbs + 1 := by omega
            _ ≤ 4 * (m + 2) * (S.natAbs + 1) := by nlinarith
            _ ≤ 4 * 2 ^ Nat.clog 2 (m + 2) * 2 ^ vecResolution (diagGram W) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm_pow) hS_pow
            _ = 2 ^ (Nat.clog 2 (m + 2) + vecResolution (diagGram W) + 2) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; ring_nf
            _ ≤ 2 ^ (3 * Nat.clog 2 (m + 2) + 2 * vecResolution (diagGram W) + 4) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
        · calc
            m * S.natAbs + 1 ≤ (m + 2) * (S.natAbs + 1) := by nlinarith
            _ ≤ 2 ^ Nat.clog 2 (m + 2) * 2 ^ vecResolution (diagGram W) :=
              Nat.mul_le_mul hm_pow hS_pow
            _ = 2 ^ (Nat.clog 2 (m + 2) + vecResolution (diagGram W)) := by rw [← pow_add]
            _ ≤ 2 ^ (3 * Nat.clog 2 (m + 2) + 2 * vecResolution (diagGram W) + 4) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
      exact RationalNNRep.resolution_le r
        (fun p hp j => hbound_entry p (Finset.mem_union_left _ hp) j)
        (fun q hq j => hbound_entry q (Finset.mem_union_right _ hq) j)

/-! ### Corollary 2.1 (`cor:sym_eq`): `AND_m ∘ EQ_{2n}`, `OR_m ∘ EQ_{2n}`, `PARITY_m ∘ EQ_{2n}` -/

/-- Disjoint-block weight matrix placing `m` copies of `binaryWeight n` on disjoint blocks of
`Fin (m * (2 * n))`. -/
@[expose] def disjointBinaryMatrix (m n : ℕ) : Matrix (Fin m) (Fin (m * (2 * n))) ℤ :=
  fun i j =>
    if h : i.val * (2 * n) ≤ j.val ∧ j.val < (i.val + 1) * (2 * n) then
      binaryWeight n ⟨j.val - i.val * (2 * n), by
        have h2 := h.2; rw [add_mul, one_mul] at h2; omega⟩
    else 0

theorem disjointBinaryMatrix_eq (m n : ℕ) (i : Fin m) (j : Fin (m * (2 * n))) :
    disjointBinaryMatrix m n i j =
      if h : i.val * (2 * n) ≤ j.val ∧ j.val < (i.val + 1) * (2 * n) then
        binaryWeight n ⟨j.val - i.val * (2 * n), by
          have h2 := h.2; rw [add_mul, one_mul] at h2; omega⟩
      else 0 := rfl

lemma dotBit_disjointBinaryMatrix (m n : ℕ) (i : Fin m)
    (x : BitString (m * (2 * n))) :
    dotBit (disjointBinaryMatrix m n i) x =
      dotBit (binaryWeight n) (fun j : Fin (2 * n) => x ⟨i.val * (2 * n) + j.val, by
        calc i.val * (2 * n) + j.val < i.val * (2 * n) + 2 * n := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * (2 * n) := by ring
          _ ≤ m * (2 * n) := Nat.mul_le_mul_right (2 * n) i.isLt⟩) := by
  simp only [dotBit_eq, disjointBinaryMatrix]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (fun j : Fin (m * (2 * n)) => i.val * (2 * n) ≤ j.val ∧ j.val < (i.val + 1) * (2 * n))]
  have hzero : (∑ j ∈ Finset.univ.filter
      (fun j : Fin (m * (2 * n)) => ¬ (i.val * (2 * n) ≤ j.val ∧ j.val < (i.val + 1) * (2 * n))),
      (if h : i.val * (2 * n) ≤ j.val ∧ j.val < (i.val + 1) * (2 * n) then
        binaryWeight n ⟨j.val - i.val * (2 * n), by
          have h2 := h.2; rw [add_mul, one_mul] at h2; omega⟩ else 0) * bitVal (x j)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot := (Finset.mem_filter.mp hj).2
    simp [hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij
    (fun j hj => ⟨j.val - i.val * (2 * n), by
      have h1 := (Finset.mem_filter.mp hj).2.1
      have h2 := (Finset.mem_filter.mp hj).2.2; rw [add_mul, one_mul] at h2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb hEq => by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hval := Fin.mk.inj hEq
      exact Fin.ext (by omega))
    (fun k _ => by
      let j : Fin (m * (2 * n)) := ⟨i.val * (2 * n) + k.val, by
        calc i.val * (2 * n) + k.val < i.val * (2 * n) + 2 * n := Nat.add_lt_add_left k.isLt _
          _ = (i.val + 1) * (2 * n) := by ring
          _ ≤ m * (2 * n) := Nat.mul_le_mul_right (2 * n) i.isLt⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp [j])⟩
      simp only [j, add_mul, one_mul]
      omega)
    (fun j hj => by
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [hj'.1, hj'.2, and_self, ↓reduceDIte]
      congr 3; apply Fin.ext; simp; omega)

lemma sqNorm_disjointBinaryMatrix (m n : ℕ) (i : Fin m) :
    (∑ j : Fin (m * (2 * n)), (disjointBinaryMatrix m n i j) ^ 2) =
      ∑ k : Fin (2 * n), (binaryWeight n k) ^ 2 := by
  unfold disjointBinaryMatrix
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (fun j : Fin (m * (2 * n)) => i.val * (2 * n) ≤ j.val ∧ j.val < (i.val + 1) * (2 * n))]
  have hzero : (∑ j ∈ Finset.univ.filter
      (fun j : Fin (m * (2 * n)) => ¬ (i.val * (2 * n) ≤ j.val ∧ j.val < (i.val + 1) * (2 * n))),
      (if h : i.val * (2 * n) ≤ j.val ∧ j.val < (i.val + 1) * (2 * n) then
        binaryWeight n ⟨j.val - i.val * (2 * n), by
          have h2 := h.2; rw [add_mul, one_mul] at h2; omega⟩ else 0) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnot := (Finset.mem_filter.mp hj).2
    simp [hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij
    (fun j hj => ⟨j.val - i.val * (2 * n), by
      have h1 := (Finset.mem_filter.mp hj).2.1
      have h2 := (Finset.mem_filter.mp hj).2.2; rw [add_mul, one_mul] at h2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb hEq => by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hval := Fin.mk.inj hEq
      exact Fin.ext (by omega))
    (fun k _ => by
      let j : Fin (m * (2 * n)) := ⟨i.val * (2 * n) + k.val, by
        calc i.val * (2 * n) + k.val < i.val * (2 * n) + 2 * n := Nat.add_lt_add_left k.isLt _
          _ = (i.val + 1) * (2 * n) := by ring
          _ ≤ m * (2 * n) := Nat.mul_le_mul_right (2 * n) i.isLt⟩
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp [j])⟩
      simp only [j, add_mul, one_mul]; omega)
    (fun j hj => by
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [hj'.1, hj'.2, and_self, ↓reduceDIte])

lemma regularity_disjointBinaryMatrix (m n : ℕ) :
    RegularityConditions (disjointBinaryMatrix m n) (fun _ => 0) where
  same_norm i j := by rw [sqNorm_disjointBinaryMatrix, sqNorm_disjointBinaryMatrix]
  orthogonal i j hij := by
    refine Finset.sum_eq_zero fun r _ => ?_
    unfold disjointBinaryMatrix
    by_cases h1 : i.val * (2 * n) ≤ r.val ∧ r.val < (i.val + 1) * (2 * n)
    · have h2 : ¬ (j.val * (2 * n) ≤ r.val ∧ r.val < (j.val + 1) * (2 * n)) := by
        intro h2
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (i.val + 1) * (2 * n) ≤ j.val * (2 * n) := Nat.mul_le_mul_right _ hlt
          omega
        · have : (j.val + 1) * (2 * n) ≤ i.val * (2 * n) := Nat.mul_le_mul_right _ hgt
          omega
      simp [h1, h2]
    · simp [h1]
  feasible := ⟨fun _ => false, fun i => by simp [dotBit_eq, bitVal_eq]⟩

private lemma disjointBinaryMatrix_resolution_entry {m n : ℕ} (hn : 0 < n)
    (I : Finset (Fin m)) (σ : Fin m → ℤ) (hσ : ∀ i ∈ I, σ i = 1 ∨ σ i = -1)
    (xStar : BitString (m * (2 * n))) (S : ℤ)
    (hS_eq : S = ∑ k : Fin (2 * n), (binaryWeight n k) ^ 2)
    (j : Fin (m * (2 * n))) :
    ratResolution (bitVal (R := ℚ) (xStar j) +
      (1 / (S : ℚ)) * ∑ i ∈ I, (σ i : ℚ) * (disjointBinaryMatrix m n i j : ℚ)) ≤ 2 * n + 4 := by
  have hS_pos : 0 < S := by
    rw [hS_eq]
    have h0 : (0 : ℤ) < (binaryWeight n ⟨0, by omega⟩) ^ 2 := by
      simp [binaryWeight_eq, hn]
    have hle := Finset.single_le_sum (fun k _ => sq_nonneg (binaryWeight n k))
      (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
    linarith
  have hS_le : S ≤ (4 : ℤ) ^ n := by rw [hS_eq]; exact sqNorm_binaryWeight_le n
  have hS_nat_pos : 0 < S.natAbs := by omega
  have hS_eq_nat : (S.natAbs : ℤ) = S := Int.natAbs_of_nonneg (le_of_lt hS_pos)
  let q_idx : ℕ := j.val / (2 * n)
  have hq_lt : q_idx < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (mul_comm _ _))
  let i₀ : Fin m := ⟨q_idx, hq_lt⟩
  have hsum_single : (∑ i ∈ I, (σ i : ℚ) * (disjointBinaryMatrix m n i j : ℚ)) =
      if i₀ ∈ I then (σ i₀ : ℚ) * (disjointBinaryMatrix m n i₀ j : ℚ) else 0 := by
    have hpt : ∀ i ∈ I, (σ i : ℚ) * (disjointBinaryMatrix m n i j : ℚ) =
        if i = i₀ then (σ i₀ : ℚ) * (disjointBinaryMatrix m n i₀ j : ℚ) else 0 := by
      intro i _
      by_cases hi : i = i₀
      · subst hi; simp
      · simp only [hi, ↓reduceIte]
        have hzero : disjointBinaryMatrix m n i j = 0 := by
          unfold disjointBinaryMatrix
          have hnot : ¬ (i.val * (2 * n) ≤ j.val ∧ j.val < (i.val + 1) * (2 * n)) := by
            intro h
            have hdiv : j.val / (2 * n) = i.val := by
              have h2n : 0 < 2 * n := by omega
              apply le_antisymm
              · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h2n).mpr h.2)
              · exact (Nat.le_div_iff_mul_le h2n).mpr h.1
            exact hi (Fin.ext hdiv.symm)
          simp [hnot]
        simp [hzero]
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']
  rw [hsum_single]
  let wVal : ℤ := if i₀ ∈ I then σ i₀ * disjointBinaryMatrix m n i₀ j else 0
  let num : ℤ := S * bitVal (xStar j) + wVal
  have hval_eq : bitVal (R := ℚ) (xStar j) +
      (1 / (S : ℚ)) * (if i₀ ∈ I then (σ i₀ : ℚ) * (disjointBinaryMatrix m n i₀ j : ℚ) else 0) =
      (num : ℚ) / (S.natAbs : ℚ) := by
    have hS_q : (S.natAbs : ℚ) = (S : ℚ) := by
      calc
        (S.natAbs : ℚ) = ((S.natAbs : ℤ) : ℚ) := by simp
        _ = (S : ℚ) := by rw [hS_eq_nat]
    have hSq : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
    rw [hS_q]
    simp only [num, wVal]
    by_cases hi : i₀ ∈ I <;> cases xStar j <;>
      simp only [hi, ↓reduceIte, bitVal_eq, Bool.false_eq_true, mul_zero, mul_one, zero_add,
        add_zero] <;> push_cast <;> field_simp [hSq]; ring
  rw [hval_eq]
  have hwVal_le : |wVal| ≤ S := by
    by_cases hi : i₀ ∈ I
    · simp only [wVal, hi, ↓reduceIte, abs_mul]
      have hs : |σ i₀| = 1 := by rcases hσ i₀ hi with h | h <;> simp [h]
      rw [hs, one_mul]
      have hsq : (disjointBinaryMatrix m n i₀ j) ^ 2 ≤ S := by
        rw [hS_eq, ← sqNorm_disjointBinaryMatrix m n i₀]
        exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
      rcases eq_or_ne (disjointBinaryMatrix m n i₀ j) 0 with h0 | h0
      · simp [h0, le_of_lt hS_pos]
      · have hge : 1 ≤ |disjointBinaryMatrix m n i₀ j| := Int.one_le_abs h0
        have : |disjointBinaryMatrix m n i₀ j| ≤ (disjointBinaryMatrix m n i₀ j) ^ 2 := by
          have : |disjointBinaryMatrix m n i₀ j| ≤
              |disjointBinaryMatrix m n i₀ j| * |disjointBinaryMatrix m n i₀ j| := by nlinarith
          simpa [sq_abs, sq] using this
        exact le_trans this hsq
    · simp [wVal, hi, le_of_lt hS_pos]
  have hnum_le : num.natAbs ≤ 2 * S.natAbs := by
    have h1 : |S * bitVal (xStar j)| ≤ S := by
      cases xStar j <;> simp [bitVal_eq, abs_of_pos hS_pos, le_of_lt hS_pos]
    have habs : |num| ≤ 2 * S := by linarith [abs_add_le (S * bitVal (xStar j)) wVal]
    have hcast : (num.natAbs : ℤ) ≤ ((2 * S.natAbs : ℕ) : ℤ) := by
      zify; rw [abs_of_pos hS_pos]; exact habs
    exact_mod_cast hcast
  have hS_nat_le : S.natAbs ≤ 2 ^ (2 * n) := by
    have : (S.natAbs : ℤ) ≤ (2 : ℤ) ^ (2 * n) := by
      rw [hS_eq_nat]
      calc
        S ≤ (4 : ℤ) ^ n := hS_le
        _ = (2 : ℤ) ^ (2 * n) := by rw [pow_mul]; norm_num
    exact_mod_cast this
  apply ratResolution_div_le num S.natAbs hS_nat_pos
  · calc
      num.natAbs + 1 ≤ 2 * S.natAbs + 1 := by omega
      _ ≤ 4 * 2 ^ (2 * n) := by
        have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
        omega
      _ = 2 ^ (2 * n + 2) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; ring_nf
      _ ≤ 2 ^ (2 * n + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · calc
      S.natAbs + 1 ≤ 2 ^ (2 * n) + 1 := by omega
      _ ≤ 2 ^ (2 * n + 4) := by
        have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
        have h16 : 2 ^ (2 * n + 4) = 16 * 2 ^ (2 * n) := by
          rw [pow_add]; ring
        omega

/-- **Corollary 2.1(a) (`cor:sym_eq`)**: `AND_m ∘ EQ_{2n}` has a rational NN representation of
size at most `2m + 1` and resolution `O(n)` (explicitly `≤ 8n + 9`). -/
theorem corollary_and_eq (m n : ℕ) :
    ∃ r : RationalNNRep (composeDisjoint (andFn m) (fun _ => eqFn n)),
      r.size ≤ 2 * m + 1 ∧ r.resolution ≤ 8 * n + 9 := by
  let W := disjointBinaryMatrix m n
  have hfn : ∀ x : BitString (m * (2 * n)),
      linearSystemFn W (fun _ => 0) x = composeDisjoint (andFn m) (fun _ => eqFn n) x := by
    intro x
    simp only [linearSystemFn_eq, composeDisjoint_eq, andFn_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h i
      rw [eqFn_eq_exactThreshold, exactThresholdFn_eq, ← dotBit_disjointBinaryMatrix]
      simp [W, h i]
    · intro h i
      have hi := h i
      rw [eqFn_eq_exactThreshold, exactThresholdFn_eq, ← dotBit_disjointBinaryMatrix] at hi
      simpa [W] using hi
  obtain ⟨r, hsize, hres⟩ := corollary_polytope_eq W (fun _ => 0)
  refine ⟨r.congr hfn, by rw [RationalNNRep.size_congr]; exact hsize, ?_⟩
  rw [RationalNNRep.resolution_congr]
  have hvec : vecResolution (diagGram W) ≤ 2 * n + 2 := by
    rw [vecResolution_le_iff]
    intro i
    have hdiag : diagGram W i = ((∑ k : Fin (2 * n), (binaryWeight n k) ^ 2 : ℤ) : ℚ) := by
      simp [diagGram_eq, W, sqNorm_disjointBinaryMatrix]
    rw [hdiag, ratResolution_intCast]
    apply max_le _ (by omega)
    rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
    have hnn : (0 : ℤ) ≤ ∑ k : Fin (2 * n), (binaryWeight n k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : (∑ k : Fin (2 * n), (binaryWeight n k) ^ 2) ≤ (2 : ℤ) ^ (2 * n) := by
      calc
        _ ≤ (4 : ℤ) ^ n := sqNorm_binaryWeight_le n
        _ = (2 : ℤ) ^ (2 * n) := by rw [pow_mul]; norm_num
    have hnat : (∑ k : Fin (2 * n), (binaryWeight n k) ^ 2).natAbs ≤ 2 ^ (2 * n) := by
      exact_mod_cast (show ((∑ k : Fin (2 * n), (binaryWeight n k) ^ 2).natAbs : ℤ) ≤
        (2 : ℤ) ^ (2 * n) by rw [Int.natAbs_of_nonneg hnn]; exact hle)
    have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
    have h4 : 2 ^ (2 * n + 2) = 4 * 2 ^ (2 * n) := by rw [pow_add]; ring
    omega
  omega

/-- **Corollary 2.1(b) (`cor:sym_eq`)**: For `m ≥ 1`, `OR_m ∘ EQ_{2n}` has a rational NN
representation of size at most `(m + 2) 2^{m - 1}` and resolution `O(n)` (explicitly `≤ 2n + 4`). -/
theorem corollary_or_eq {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∃ r : RationalNNRep (composeDisjoint (orFn m) (fun _ => eqFn n)),
      r.size ≤ (m + 2) * 2 ^ (m - 1) ∧ r.resolution ≤ 2 * n + 4 := by
  have hfn : ∀ x : BitString (m * (2 * n)),
      symEltCircuit (orFn m) (disjointBinaryMatrix m n) (fun _ => 0) x =
        composeDisjoint (orFn m) (fun _ => eqFn n) x := by
    intro x
    simp only [symEltCircuit_eq, composeDisjoint_eq]
    congr 1; funext i
    rw [eqFn_eq_exactThreshold, exactThresholdFn_eq, exactThresholdFn_eq,
      dotBit_disjointBinaryMatrix]
  by_cases hn0 : n = 0
  · subst hn0
    have hconst : ∀ x : BitString (m * (2 * 0)),
        composeDisjoint (orFn m) (fun _ => eqFn 0) x = true := by
      intro x
      simp only [composeDisjoint_eq, orFn_eq, eqFn_eq, decide_eq_true_eq]
      exact ⟨⟨0, hm⟩, fun j => Fin.elim0 j⟩
    refine ⟨(RationalNNRep.const true).congr (fun x => (hconst x).symm), ?_, ?_⟩
    · simp only [RationalNNRep.size_congr, RationalNNRep.size_const]
      have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      nlinarith
    · simp only [RationalNNRep.resolution_congr]
      exact le_trans (RationalNNRep.resolution_const_le true) (by omega)
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let S : ℤ := ∑ k : Fin (2 * n), (binaryWeight n k) ^ 2
    have hS_pos : 0 < S := by
      have h0 : (0 : ℤ) < (binaryWeight n ⟨0, by omega⟩) ^ 2 := by simp [binaryWeight_eq, hn]
      have hle := Finset.single_le_sum (fun k _ => sq_nonneg (binaryWeight n k))
        (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
      linarith
    have hlb : leftBoundaries (orFn m) = {0, 1} := by
      have hrb : rightBoundaries (orFn m) = {0} := by
        ext k
        simp only [rightBoundaries_eq, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hk, hne⟩
          by_contra hk0
          have h1 : symProfile (orFn m) k = true := by
            simp only [symProfile_eq, orFn_eq, prefixBitString_eq, decide_eq_true_eq]
            exact ⟨⟨0, hm⟩, by change (0 : ℕ) < k; omega⟩
          have h2 : symProfile (orFn m) (k + 1) = true := by
            simp only [symProfile_eq, orFn_eq, prefixBitString_eq, decide_eq_true_eq]
            exact ⟨⟨0, hm⟩, by change (0 : ℕ) < k + 1; omega⟩
          rw [h1, h2] at hne
          exact hne rfl
        · rintro rfl
          refine ⟨hm, ?_⟩
          have h0 : symProfile (orFn m) 0 = false := by
            simp [symProfile_eq, orFn_eq, prefixBitString_eq]
          have h1 : symProfile (orFn m) 1 = true := by
            simp only [symProfile_eq, orFn_eq, prefixBitString_eq, decide_eq_true_eq]
            exact ⟨⟨0, hm⟩, by change (0 : ℕ) < 1; norm_num⟩
          rw [h0, h1]; decide
      simp [leftBoundaries_eq, hrb]
    have hgap : ∀ w ≤ m, ∀ tStar ∈ leftBoundaries (orFn m), ∀ t ∈ leftBoundaries (orFn m),
        tStar ≤ w → (∀ u ∈ leftBoundaries (orFn m), tStar < u → w < u) → tStar < t →
        (1 / (S : ℚ)) * (S : ℚ) * ((t - tStar : ℕ) : ℚ) < 2 * ((t - w : ℕ) : ℚ) := by
      intro w _ tStar htStar t ht htw hmax hgt
      rw [hlb, Finset.mem_insert, Finset.mem_singleton] at htStar ht
      have htStar0 : tStar = 0 := by omega
      have ht1 : t = 1 := by omega
      subst htStar0 ht1
      have hw0 : w = 0 := by
        have := hmax 1 (by rw [hlb]; simp) (by omega)
        omega
      subst hw0
      have hSq : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
      field_simp [hSq]
      norm_num
    obtain ⟨xStar, _, r, hsize, hform⟩ :=
      sym_elt_construct (orFn m) (isSymmetric_orFn m) (disjointBinaryMatrix m n) (fun _ => 0)
        (regularity_disjointBinaryMatrix m n) S hS_pos
        (sqNorm_disjointBinaryMatrix m n) (1 / (S : ℚ))
        (one_div_pos.mpr (by exact_mod_cast hS_pos)) hgap
    refine ⟨r.congr hfn, ?_, ?_⟩
    · rw [RationalNNRep.size_congr, hsize, hlb]
      have hne01 : (0 : ℕ) ∉ ({1} : Finset ℕ) := by simp
      rw [Finset.sum_insert hne01, Finset.sum_singleton]
      simp only [Nat.sub_zero, Nat.choose_self, one_mul]
      have hch : m.choose (m - 1) = m := by
        rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega,
          Nat.choose_one_right]
      rw [hch]
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        cases m with
        | zero => exact absurd hm (Nat.lt_irrefl 0)
        | succ k => simp [pow_succ']
      rw [hpow]
      linarith
    · rw [RationalNNRep.resolution_congr]
      apply RationalNNRep.resolution_le
      · intro p hp j
        obtain ⟨I, σ, hσ, rfl⟩ := hform p (Finset.mem_union_left _ hp)
        exact disjointBinaryMatrix_resolution_entry hn I σ hσ xStar S rfl j
      · intro q hq j
        obtain ⟨I, σ, hσ, rfl⟩ := hform q (Finset.mem_union_right _ hq)
        exact disjointBinaryMatrix_resolution_entry hn I σ hσ xStar S rfl j

/-- **Corollary 2.1(c) (`cor:sym_eq`)**: `PARITY_m ∘ EQ_{2n}` has a rational NN representation of
size at most `3^m` and resolution `O(n)` (explicitly `≤ 2n + 4`). -/
theorem corollary_parity_eq (m n : ℕ) :
    ∃ r : RationalNNRep (composeDisjoint (Cslib.parity m) (fun _ => eqFn n)),
      r.size ≤ 3 ^ m ∧ r.resolution ≤ 2 * n + 4 := by
  have hfn : ∀ x : BitString (m * (2 * n)),
      symEltCircuit (Cslib.parity m) (disjointBinaryMatrix m n) (fun _ => 0) x =
        composeDisjoint (Cslib.parity m) (fun _ => eqFn n) x := by
    intro x
    simp only [symEltCircuit_eq, composeDisjoint_eq]
    congr 1; funext i
    rw [eqFn_eq_exactThreshold, exactThresholdFn_eq, exactThresholdFn_eq,
      dotBit_disjointBinaryMatrix]
  by_cases hm0 : m = 0
  · subst hm0
    have hconst : ∀ x : BitString (0 * (2 * n)),
        composeDisjoint (Cslib.parity 0) (fun _ => eqFn n) x = false := by
      intro x; simp [composeDisjoint_eq, Cslib.parity, Cslib.parityOn]
    refine ⟨(RationalNNRep.const false).congr (fun x => (hconst x).symm), ?_, ?_⟩
    · simp only [RationalNNRep.size_congr, RationalNNRep.size_const, pow_zero, le_refl]
    · simp only [RationalNNRep.resolution_congr]
      exact le_trans (RationalNNRep.resolution_const_le false) (by omega)
  · by_cases hn0 : n = 0
    · subst hn0
      have hconst : ∀ x : BitString (m * (2 * 0)),
          composeDisjoint (Cslib.parity m) (fun _ => eqFn 0) x =
            Cslib.parity m (fun _ => true) := by
        intro x
        simp only [composeDisjoint_eq]
        exact congrArg (Cslib.parity m) (funext fun i => by simp [eqFn_eq])
      refine ⟨(RationalNNRep.const (Cslib.parity m (fun _ => true))).congr
        (fun x => (hconst x).symm), ?_, ?_⟩
      · simp only [RationalNNRep.size_congr, RationalNNRep.size_const]
        exact one_le_pow₀ (by norm_num)
      · simp only [RationalNNRep.resolution_congr]
        exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      let S : ℤ := ∑ k : Fin (2 * n), (binaryWeight n k) ^ 2
      have hS_pos : 0 < S := by
        have h0 : (0 : ℤ) < (binaryWeight n ⟨0, by omega⟩) ^ 2 := by simp [binaryWeight_eq, hn]
        have hle := Finset.single_le_sum (fun k _ => sq_nonneg (binaryWeight n k))
          (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
        linarith
      have hrb : rightBoundaries (Cslib.parity m) = Finset.range m := by
        ext k
        simp only [rightBoundaries_eq, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro hk
        have h1 : symProfile (Cslib.parity m) k = decide (k % 2 = 1) := by
          simp only [symProfile_eq, Cslib.parity, Cslib.parityOn]
          have hw := weight_prefixBitString (m := m) (k := k) (by omega)
          simp only [BitString.weight] at hw
          rw [hw]
        have h2 : symProfile (Cslib.parity m) (k + 1) = decide ((k + 1) % 2 = 1) := by
          simp only [symProfile_eq, Cslib.parity, Cslib.parityOn]
          have hw := weight_prefixBitString (m := m) (k := k + 1) (by omega)
          simp only [BitString.weight] at hw
          rw [hw]
        rw [h1, h2]
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [Nat.add_mod, h]
      have hlb : leftBoundaries (Cslib.parity m) = Finset.range (m + 1) := by
        ext t
        simp only [leftBoundaries_eq, hrb, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
        · intro ht
          cases t with
          | zero => left; rfl
          | succ k => right; exact ⟨k, by omega, rfl⟩
      have hgap : ∀ w ≤ m, ∀ tStar ∈ leftBoundaries (Cslib.parity m),
          ∀ t ∈ leftBoundaries (Cslib.parity m),
          tStar ≤ w → (∀ u ∈ leftBoundaries (Cslib.parity m), tStar < u → w < u) → tStar < t →
          (1 / (S : ℚ)) * (S : ℚ) * ((t - tStar : ℕ) : ℚ) < 2 * ((t - w : ℕ) : ℚ) := by
        intro w hw tStar _ t _ htw hmax hgt
        have htStar_eq : tStar = w := by
          by_contra hne
          have hlt : tStar < w := lt_of_le_of_ne htw hne
          have hw_mem : w ∈ leftBoundaries (Cslib.parity m) := by rw [hlb]; simp; omega
          have := hmax w hw_mem hlt
          omega
        subst htStar_eq
        have hSq : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
        have hpos : (0 : ℚ) < ((t - tStar : ℕ) : ℚ) := by
          exact_mod_cast (show 0 < t - tStar by omega)
        field_simp [hSq]
        linarith
      obtain ⟨xStar, _, r, hsize, hform⟩ :=
        sym_elt_construct (Cslib.parity m) (isSymmetric_parity m) (disjointBinaryMatrix m n)
          (fun _ => 0) (regularity_disjointBinaryMatrix m n) S hS_pos
          (sqNorm_disjointBinaryMatrix m n) (1 / (S : ℚ))
          (one_div_pos.mpr (by exact_mod_cast hS_pos)) hgap
      refine ⟨r.congr hfn, ?_, ?_⟩
      · rw [RationalNNRep.size_congr, hsize, hlb]
        have hbinom : ∑ t ∈ Finset.range (m + 1), m.choose (m - t) * 2 ^ (m - t) = 3 ^ m := by
          have hrev := Finset.sum_range_reflect (fun k => m.choose k * 2 ^ k) (m + 1)
          have hsimp :
              (∑ t ∈ Finset.range (m + 1), m.choose (m + 1 - 1 - t) * 2 ^ (m + 1 - 1 - t)) =
                ∑ t ∈ Finset.range (m + 1), m.choose (m - t) * 2 ^ (m - t) := by
            refine Finset.sum_congr rfl fun t _ => by simp
          rw [← hsimp, hrev]
          have hadd := add_pow (2 : ℕ) 1 m
          simp only [one_pow, mul_one] at hadd
          calc
            ∑ k ∈ Finset.range (m + 1), m.choose k * 2 ^ k
              = ∑ k ∈ Finset.range (m + 1), 2 ^ k * m.choose k :=
                Finset.sum_congr rfl fun k _ => mul_comm _ _
            _ = (2 + 1) ^ m := hadd.symm
            _ = 3 ^ m := by norm_num
        omega
      · rw [RationalNNRep.resolution_congr]
        apply RationalNNRep.resolution_le
        · intro p hp j
          obtain ⟨I, σ, hσ, rfl⟩ := hform p (Finset.mem_union_left _ hp)
          exact disjointBinaryMatrix_resolution_entry hn I σ hσ xStar S rfl j
        · intro q hq j
          obtain ⟨I, σ, hσ, rfl⟩ := hform q (Finset.mem_union_right _ hq)
          exact disjointBinaryMatrix_resolution_entry hn I σ hσ xStar S rfl j

end Papers.arxiv_2402_08751
