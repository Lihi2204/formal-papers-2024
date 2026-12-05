module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkat Murali, Sithembele Nkonkobe,
   "Extended Equivalence of Fuzzy Sets", arXiv:2406.16951 (v1),
   https://arxiv.org/abs/2406.16951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import «Papers».arxiv_2406_16951.Counting
public import «Papers».arxiv_2406_16951.Recurrences

import Mathlib.Data.Finset.Sort

/-!
# Tight Fuzzy Equivalence Cardinalities, Recurrences, and Table 1

Formalization of the cardinality identities on `tightCard₂`, `tightCard₁`, and `tightCard₀`
from Section 3 of Venkat Murali and Sithembele Nkonkobe, *Extended Equivalence of Fuzzy Sets*
(`arXiv:2406.16951v1`), proved under standard Lean axioms:

1. **One-boundary count** (`Section 3`, line 168): `tightCard₁_eq_sum_tightCard₀`, establishing
   $F_{n,1}(m) = \sum_{i=0}^{n} \binom{n}{i} F_{n-i,0}(m)$.
2. **Theorem 3.3** (`\label{theorem:t}`, lines 192–200):
   - `tightCard₂_eq_sum_tightCard₀`:
     $F_{n,2}(k) = \sum_{i=0}^{n} \binom{n}{i} F_{i,0}(k)\, 2^{n-i}$.
   - `tightCard₂_eq_f₂Formula`:
     $F_{n,2}(k) = \sum_{i=0}^{n} \binom{n}{i}
     \left[\sum_{l=0}^{i} l!\, S(i,l) \binom{k+l}{l}\right] 2^{n-i}$.
3. **Theorem 3.1 & Theorem 3.2 on tight equivalence classes** (`\label{theoreom:3}`,
   `\label{equation:5}`, `\label{equation:7}`, lines 160–189):
   `tightCard₂_add_eq_four_mul_tightCard₀`,
   `tightCard₂_eq_four_mul_tightCard₀_sub`, and `tightCard₂_succ`.
4. **Running example and Table 1** (`Section 3`, lines 243–267): `tightCard₂_one`
   ($F_{1,2}(k) = k + 3$) and `table1_values` ($n = 1, 2, 3$ for $k = 0$ and $k = 3$).
-/

public section

namespace Papers.arxiv_2406_16951

open unitInterval

section TightCardIdentities

private lemma orderIso_fin_ext {r : ℕ} {α : Type*} [Preorder α] (e₁ e₂ : Fin r ≃o α) :
    e₁ = e₂ := by
  ext j
  let φ : Fin r ≃o Fin r := e₁.trans e₂.symm
  have hφ : φ j = j :=
    le_antisymm (by simpa [φ] using φ.symm.strictMono.id_le (φ j)) (φ.strictMono.id_le j)
  simpa [φ] using congr_arg e₂ hφ

private def finsetOrderIsoOfEq {α : Type*} [Preorder α] {s t : Finset α} (h : s = t) :
    s ≃o t where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **One-boundary decomposition** (`Section 3`, line 168): splitting `Fin n` into elements with
membership degree `1` and elements in `(0, 1) \ {b_1, …, b_m}` yields
`F_{n,1}(m) = ∑_{i=0}^n \binom{n}{i} F_{n - i, 0}(m)`. -/
theorem tightCard₁_eq_sum_tightCard₀ {m : ℕ} (b : SpikeConfig m) (n : ℕ) :
    tightCard₁ b n =
      ∑ i ∈ Finset.range (n + 1), n.choose i * tightCard₀ b (n - i) := by
  classical
  let oneSet (μ : TightFuzzySet₁ b (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter (fun x : Fin n ↦ μ.1.toLFuzzySet x = 1)
  have hmem_one : ∀ (μ : TightFuzzySet₁ b (Fin n)) (x : Fin n),
      x ∈ oneSet μ ↔ μ.1.toLFuzzySet x = 1 := by
    intro μ x; simp [oneSet]
  have hnot_one : ∀ (μ : TightFuzzySet₁ b (Fin n)) (x : Fin n),
      x ∉ oneSet μ ↔ (0 : unitInterval) < μ.1.toLFuzzySet x ∧ μ.1.toLFuzzySet x < 1 := by
    intro μ x
    rw [hmem_one]
    refine ⟨fun hne ↦ ⟨μ.2 x, lt_of_le_of_ne unitInterval.le_one' hne⟩, fun hlt ↦ hlt.2.ne⟩
  have hmk_heq : ∀ {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂)
      (μ₁ : TightFuzzySet₀ b (Fin (n - S₁.card)))
      (μ₂ : TightFuzzySet₀ b (Fin (n - S₂.card))),
      (∀ j : Fin (n - S₁.card),
        μ₁.1.toLFuzzySet j = μ₂.1.toLFuzzySet ⟨j.1, hS ▸ j.2⟩) →
      (⟨S₁, Quotient.mk _ μ₁⟩ : Σ S : Finset (Fin n), TightFuzzyClass₀ b (Fin (n - S.card))) =
      ⟨S₂, Quotient.mk _ μ₂⟩ := by
    intro S₁ S₂ hS μ₁ μ₂ hμ
    subst hS
    have hμ' : μ₁ = μ₂ := by ext j; exact Subtype.ext_iff.mp (hμ j)
    subst hμ'; rfl
  have hcard_compl : ∀ S : Finset (Fin n), (Finset.univ \ S).card = n - S.card := by
    intro S
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega
  let toSigma : TightFuzzyClass₁ b (Fin n) →
      Σ S : Finset (Fin n), TightFuzzyClass₀ b (Fin (n - S.card)) :=
    Quotient.lift
      (fun μ : TightFuzzySet₁ b (Fin n) ↦
        let S := oneSet μ
        let T := Finset.univ \ S
        let e : Fin (n - S.card) ≃o T := T.orderIsoOfFin (hcard_compl S)
        let μ₀ : TightFuzzySet₀ b (Fin (n - S.card)) :=
          ⟨⟨⟨fun j ↦ μ.1.toLFuzzySet (e j).1⟩, fun j ↦ μ.1.avoid_spikes (e j).1⟩,
            fun j ↦ (hnot_one μ (e j).1).mp (Finset.mem_sdiff.mp (e j).2).2⟩
        ⟨S, Quotient.mk (extendedSetoid₀ b (Fin (n - S.card))) μ₀⟩)
      (fun μ ν (h : extendedEquiv b μ.1.toLFuzzySet ν.1.toLFuzzySet) ↦ by
        have hS_eq : oneSet μ = oneSet ν := by
          ext x; rw [hmem_one, hmem_one]
          have h1 := h.1 x; rw [b.last_eq] at h1; exact h1
        have hT_eq : Finset.univ \ oneSet μ = Finset.univ \ oneSet ν := by rw [hS_eq]
        have he_val : ∀ j : Fin (n - (oneSet μ).card),
            ((Finset.univ \ oneSet μ).orderIsoOfFin (hcard_compl (oneSet μ)) j).1 =
              ((Finset.univ \ oneSet ν).orderIsoOfFin (hcard_compl (oneSet ν))
                ⟨j.1, hS_eq ▸ j.2⟩).1 := by
          intro j
          let T₁ : Finset (Fin n) := Finset.univ \ oneSet μ
          let T₂ : Finset (Fin n) := Finset.univ \ oneSet ν
          let e₁ : Fin (n - (oneSet μ).card) ≃o T₁ :=
            T₁.orderIsoOfFin (hcard_compl (oneSet μ))
          let e₂ : Fin (n - (oneSet μ).card) ≃o T₁ :=
            (Fin.castOrderIso (congr_arg (fun S : Finset (Fin n) ↦ n - S.card) hS_eq)).trans
              ((T₂.orderIsoOfFin (hcard_compl (oneSet ν))).trans
                (finsetOrderIsoOfEq hT_eq.symm))
          have := congr_arg (fun φ ↦ (φ j).1) (orderIso_fin_ext e₁ e₂)
          exact this
        have hq_eq :
            Quotient.mk (extendedSetoid₀ b (Fin (n - (oneSet μ).card)))
              ⟨⟨⟨fun j ↦ μ.1.toLFuzzySet
                ((Finset.univ \ oneSet μ).orderIsoOfFin (hcard_compl (oneSet μ)) j).1⟩,
                fun j ↦ μ.1.avoid_spikes _⟩,
                fun j ↦ (hnot_one μ _).mp
                  (Finset.mem_sdiff.mp ((Finset.univ \ oneSet μ).orderIsoOfFin
                    (hcard_compl (oneSet μ)) j).2).2⟩ =
            Quotient.mk (extendedSetoid₀ b (Fin (n - (oneSet μ).card)))
              ⟨⟨⟨fun j ↦ ν.1.toLFuzzySet
                ((Finset.univ \ oneSet ν).orderIsoOfFin (hcard_compl (oneSet ν))
                  ⟨j.1, hS_eq ▸ j.2⟩).1⟩,
                fun j ↦ ν.1.avoid_spikes _⟩,
                fun j ↦ (hnot_one ν _).mp
                  (Finset.mem_sdiff.mp ((Finset.univ \ oneSet ν).orderIsoOfFin
                    (hcard_compl (oneSet ν)) ⟨j.1, hS_eq ▸ j.2⟩).2).2⟩ := by
          apply Quotient.sound; change extendedEquiv b _ _
          refine ⟨fun j ↦ ?_, fun i j₁ j₂ ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only
          · rw [← he_val j]; exact h.1 _
          · rw [← he_val j₁, ← he_val j₂]; exact h.2.1 i _ _
          · rw [← he_val j]; exact h.2.2 _
        dsimp only; rw [hq_eq]
        exact hmk_heq hS_eq _ _ (fun _ ↦ rfl))
  let fromSigma :
      (Σ S : Finset (Fin n), TightFuzzyClass₀ b (Fin (n - S.card))) →
        TightFuzzyClass₁ b (Fin n) :=
    fun ⟨S, q₀⟩ ↦
      Quotient.liftOn q₀
        (fun μ₀ : TightFuzzySet₀ b (Fin (n - S.card)) ↦
          let T := Finset.univ \ S
          let e : Fin (n - S.card) ≃o T := T.orderIsoOfFin (hcard_compl S)
          Quotient.mk (extendedSetoid₁ b (Fin n))
            ⟨⟨⟨fun x ↦ if hx : x ∈ T then μ₀.1.toLFuzzySet (e.symm ⟨x, hx⟩) else 1⟩,
              fun x ↦ by
                by_cases hx : x ∈ T
                · simp [hx, μ₀.1.avoid_spikes]
                · simp [hx, b.spikeAvoid_one]⟩,
              fun x ↦ by
                by_cases hx : x ∈ T
                · simp [hx, (μ₀.2 _).1]
                · simp [hx]⟩)
        (fun μ₀ ν₀ (h₀ : extendedEquiv b μ₀.1.toLFuzzySet ν₀.1.toLFuzzySet) ↦ by
          apply Quotient.sound; change extendedEquiv b _ _
          let T := Finset.univ \ S
          let e : Fin (n - S.card) ≃o T := T.orderIsoOfFin (hcard_compl S)
          refine ⟨fun x ↦ ?_, fun i x y ↦ ?_, fun x ↦ ?_⟩ <;> dsimp only
          · by_cases hx : x ∈ T
            · rw [dite_eq_left hx, dite_eq_left hx]; exact h₀.1 (e.symm ⟨x, hx⟩)
            · rw [dite_eq_right hx, dite_eq_right hx]
          · by_cases hx : x ∈ T
            · by_cases hy : y ∈ T
              · rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left hx, dite_eq_left hy]
                exact h₀.2.1 i (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩)
              · rw [dite_eq_left hx, dite_eq_right hy, dite_eq_left hx, dite_eq_right hy]
                exact iff_of_false
                  (fun h ↦ not_lt_of_ge unitInterval.le_one' (lt_of_le_of_lt h.2.1 h.1))
                  (fun h ↦ not_lt_of_ge unitInterval.le_one' (lt_of_le_of_lt h.2.1 h.1))
            · rw [dite_eq_right hx, dite_eq_right hx]
              exact iff_of_false (fun h ↦ not_lt_of_ge unitInterval.le_one' h.1)
                (fun h ↦ not_lt_of_ge unitInterval.le_one' h.1)
          · by_cases hx : x ∈ T
            · rw [dite_eq_left hx, dite_eq_left hx]; exact h₀.2.2 (e.symm ⟨x, hx⟩)
            · rw [dite_eq_right hx, dite_eq_right hx])
  have eBij : TightFuzzyClass₁ b (Fin n) ≃
      Σ S : Finset (Fin n), TightFuzzyClass₀ b (Fin (n - S.card)) :=
    { toFun := toSigma
      invFun := fromSigma
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | h μ =>
          apply Quotient.sound; change extendedEquiv b _ μ.1.toLFuzzySet
          let T := Finset.univ \ oneSet μ
          let e : Fin (n - (oneSet μ).card) ≃o T := T.orderIsoOfFin (hcard_compl (oneSet μ))
          have hval : ∀ x : Fin n,
              (if hx : x ∈ T then μ.1.toLFuzzySet (e (e.symm ⟨x, hx⟩)).1 else 1) =
                μ.1.toLFuzzySet x := by
            intro x; by_cases hx : x ∈ T
            · simp [hx]
            · rw [dite_eq_right hx]
              have hx' : x ∈ oneSet μ := by simpa [T] using hx
              exact ((hmem_one μ x).mp hx').symm
          refine ⟨fun x ↦ ?_, fun i x y ↦ ?_, fun x ↦ ?_⟩ <;> dsimp only
          · rw [hval x]
          · rw [hval x, hval y]
          · rw [hval x]
      right_inv := by
        rintro ⟨S, q₀⟩
        induction q₀ using Quotient.inductionOn with
        | h μ₀ =>
          dsimp only [toSigma, fromSigma, Quotient.lift_mk, Quotient.liftOn_mk]
          let T := Finset.univ \ S
          let e : Fin (n - S.card) ≃o T := T.orderIsoOfFin (hcard_compl S)
          let μ' : TightFuzzySet₁ b (Fin n) :=
            ⟨⟨⟨fun x ↦ if hx : x ∈ T then μ₀.1.toLFuzzySet (e.symm ⟨x, hx⟩) else 1⟩,
              fun x ↦ by
                by_cases hx : x ∈ T
                · simp [hx, μ₀.1.avoid_spikes]
                · simp [hx, b.spikeAvoid_one]⟩,
              fun x ↦ by
                by_cases hx : x ∈ T
                · simp [hx, (μ₀.2 _).1]
                · simp [hx]⟩
          have hS_eq : oneSet μ' = S := by
            ext x; rw [hmem_one]
            by_cases hx : x ∈ T
            · have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
              simp [μ', hx, hxS, (μ₀.2 _).2.ne]
            · have hxS : x ∈ S := by
                simpa [T] using hx
              simp [μ', hx, hxS]
          have hT_eq : Finset.univ \ oneSet μ' = T := by simp [T, hS_eq]
          have he_val : ∀ j : Fin (n - (oneSet μ').card),
              ((Finset.univ \ oneSet μ').orderIsoOfFin (hcard_compl (oneSet μ')) j).1 =
                (e ⟨j.1, hS_eq ▸ j.2⟩).1 := by
            intro j
            let T₁ : Finset (Fin n) := Finset.univ \ oneSet μ'
            let e₁ : Fin (n - (oneSet μ').card) ≃o T₁ :=
              T₁.orderIsoOfFin (hcard_compl (oneSet μ'))
            let e₂ : Fin (n - (oneSet μ').card) ≃o T₁ :=
              (Fin.castOrderIso (congr_arg (fun A : Finset (Fin n) ↦ n - A.card) hS_eq)).trans
                (e.trans (finsetOrderIsoOfEq hT_eq.symm))
            have := congr_arg (fun φ ↦ (φ j).1) (orderIso_fin_ext e₁ e₂)
            exact this
          refine hmk_heq hS_eq _ _ (fun j ↦ ?_)
          dsimp only
          have hmemT :
              ((Finset.univ \ oneSet μ').orderIsoOfFin (hcard_compl (oneSet μ')) j).1 ∈ T := by
            rw [he_val j]; exact (e ⟨j.1, hS_eq ▸ j.2⟩).2
          simp only [μ']
          rw [dite_eq_left hmemT]
          have hsub :
              (⟨((Finset.univ \ oneSet μ').orderIsoOfFin (hcard_compl (oneSet μ')) j).1, hmemT⟩ :
                T) = e ⟨j.1, hS_eq ▸ j.2⟩ := Subtype.ext (he_val j)
          rw [hsub, OrderIso.symm_apply_apply] }
  have hfin₀ : ∀ r : ℕ, Finite (TightFuzzyClass₀ b (Fin r)) := fun r ↦
    Nat.finite_of_card_ne_zero (by
      change tightCard₀ b r ≠ 0
      rw [tightCard₀_eq_f₀Formula, f₀Formula_def]
      cases r with
      | zero => simp
      | succ r =>
        have hst : Nat.stirlingSecond (r + 1) 1 = 1 := by
          induction r with
          | zero => decide
          | succ r ih => rw [Nat.stirlingSecond_succ_succ, ih]; simp
        have hpos : 0 < (m + 1).choose 1 * Nat.factorial 1 * Nat.stirlingSecond (r + 1) 1 := by
          simp [hst]
        have hle := Finset.single_le_sum
          (f := fun j ↦ (m + j).choose j * Nat.factorial j * Nat.stirlingSecond (r + 1) j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1 < r + 1 + 1))
        exact ne_of_gt (lt_of_lt_of_le hpos hle))
  let _ : ∀ S : Finset (Fin n), Fintype (TightFuzzyClass₀ b (Fin (n - S.card))) :=
    fun S ↦ @Fintype.ofFinite _ (hfin₀ (n - S.card))
  change Nat.card (TightFuzzyClass₁ b (Fin n)) = _
  rw [Nat.card_congr eBij, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ S : Finset (Fin n),
      Fintype.card (TightFuzzyClass₀ b (Fin (n - S.card))) =
        Nat.card (TightFuzzyClass₀ b (Fin (n - S.card))) := fun _ ↦
    (Nat.card_eq_fintype_card).symm
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun S : Finset (Fin n) ↦ S.card)
    (t := Finset.range (n + 1))
    (fun S _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_trans (Finset.card_le_univ S) (by simp))))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = i),
        Nat.card (TightFuzzyClass₀ b (Fin (n - S.card))) =
      ∑ _ ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = i),
        Nat.card (TightFuzzyClass₀ b (Fin (n - i))) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨_, hSi⟩ := Finset.mem_filter.mp hS; rw [hSi]
  rw [hsum, Finset.sum_const, smul_eq_mul, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rfl

/-- **Theorem 3.3, part 1** (`theorem:t`, lines 192–200): decomposing `Fin n` into `n - i`
boundary elements (assigned `0` or `1`) and `i` interior elements yields
`F_{n,2}(k) = ∑_{i=0}^n \binom{n}{i} F_{i,0}(k) 2^{n - i}`. -/
theorem tightCard₂_eq_sum_tightCard₀ {k : ℕ} (a : SpikeConfig k) (n : ℕ) :
    tightCard₂ a n =
      ∑ i ∈ Finset.range (n + 1), n.choose i * tightCard₀ a i * 2 ^ (n - i) := by
  classical
  let interiorSet (μ : TightFuzzySet a (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter (fun x : Fin n ↦ (0 : unitInterval) < μ.toLFuzzySet x ∧ μ.toLFuzzySet x < 1)
  have hmem_int : ∀ (μ : TightFuzzySet a (Fin n)) (x : Fin n),
      x ∈ interiorSet μ ↔ (0 : unitInterval) < μ.toLFuzzySet x ∧ μ.toLFuzzySet x < 1 := by
    intro μ x; simp [interiorSet]
  have hnot_int : ∀ (μ : TightFuzzySet a (Fin n)) (x : Fin n),
      x ∉ interiorSet μ ↔ μ.toLFuzzySet x = 0 ∨ μ.toLFuzzySet x = 1 := by
    intro μ x; rw [hmem_int, not_and_or, not_lt, not_lt]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ Or.inl (le_antisymm h0 unitInterval.nonneg'))
      (fun h1 ↦ Or.inr (le_antisymm unitInterval.le_one' h1)),
      fun h ↦ h.elim (fun h0 ↦ Or.inl (by rw [h0])) (fun h1 ↦ Or.inr (by rw [h1]))⟩
  have hmk_heq : ∀ {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂)
      (μ₁ : TightFuzzySet₀ a (Fin S₁.card)) (μ₂ : TightFuzzySet₀ a (Fin S₂.card))
      (b₁ : {x : Fin n // x ∉ S₁} → Bool) (b₂ : {x : Fin n // x ∉ S₂} → Bool),
      (∀ j : Fin S₁.card, μ₁.1.toLFuzzySet j = μ₂.1.toLFuzzySet ⟨j.1, hS ▸ j.2⟩) →
      (∀ (x : Fin n) (hx₁ : x ∉ S₁) (hx₂ : x ∉ S₂), b₁ ⟨x, hx₁⟩ = b₂ ⟨x, hx₂⟩) →
      (⟨S₁, (Quotient.mk _ μ₁, b₁)⟩ :
        Σ S : Finset (Fin n), TightFuzzyClass₀ a (Fin S.card) × ({x : Fin n // x ∉ S} → Bool)) =
      ⟨S₂, (Quotient.mk _ μ₂, b₂)⟩ := by
    intro S₁ S₂ hS μ₁ μ₂ b₁ b₂ hμ hb
    subst hS
    have hμ' : μ₁ = μ₂ := by ext j; exact Subtype.ext_iff.mp (hμ j)
    have hb' : b₁ = b₂ := funext fun x ↦ hb x.1 x.2 x.2
    subst hμ'; subst hb'; rfl
  let toSigma : TightFuzzyClass₂ a (Fin n) →
      Σ S : Finset (Fin n), TightFuzzyClass₀ a (Fin S.card) × ({x : Fin n // x ∉ S} → Bool) :=
    Quotient.lift
      (fun μ : TightFuzzySet a (Fin n) ↦
        let S := interiorSet μ
        let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
        let μ₀ : TightFuzzySet₀ a (Fin S.card) :=
          ⟨⟨⟨fun j ↦ μ.toLFuzzySet (e j).1⟩, fun j ↦ μ.avoid_spikes (e j).1⟩,
            fun j ↦ (hmem_int μ (e j).1).mp (e j).2⟩
        ⟨S, Quotient.mk (extendedSetoid₀ a (Fin S.card)) μ₀,
          fun x ↦ decide (μ.toLFuzzySet x.1 = 1)⟩)
      (fun μ ν (h : extendedEquiv a μ.toLFuzzySet ν.toLFuzzySet) ↦ by
        have hS_eq : interiorSet μ = interiorSet ν := by
          ext x; rw [← not_iff_not, hnot_int, hnot_int]
          have h1 := h.1 x; have h0 := h.2.2 x
          rw [a.last_eq] at h1; rw [a.zero_eq] at h0
          exact or_congr h0 h1
        have he_val : ∀ j : Fin (interiorSet μ).card,
            ((interiorSet μ).orderIsoOfFin rfl j).1 =
              ((interiorSet ν).orderIsoOfFin rfl ⟨j.1, hS_eq ▸ j.2⟩).1 := by
          intro j
          let e₁ : Fin (interiorSet μ).card ≃o interiorSet μ :=
            (interiorSet μ).orderIsoOfFin rfl
          let e₂ : Fin (interiorSet μ).card ≃o interiorSet μ :=
            (Fin.castOrderIso (congr_arg Finset.card hS_eq)).trans
              ((interiorSet ν).orderIsoOfFin rfl |>.trans
                (finsetOrderIsoOfEq hS_eq.symm))
          have := congr_arg (fun φ ↦ (φ j).1) (orderIso_fin_ext e₁ e₂)
          exact this
        have hq_eq :
            Quotient.mk (extendedSetoid₀ a (Fin (interiorSet μ).card))
              ⟨⟨⟨fun j ↦ μ.toLFuzzySet ((interiorSet μ).orderIsoOfFin rfl j).1⟩,
                fun j ↦ μ.avoid_spikes _⟩,
                fun j ↦ (hmem_int μ _).mp ((interiorSet μ).orderIsoOfFin rfl j).2⟩ =
            Quotient.mk (extendedSetoid₀ a (Fin (interiorSet μ).card))
              ⟨⟨⟨fun j ↦ ν.toLFuzzySet
                ((interiorSet ν).orderIsoOfFin rfl ⟨j.1, hS_eq ▸ j.2⟩).1⟩,
                fun j ↦ ν.avoid_spikes _⟩,
                fun j ↦ (hmem_int ν _).mp
                  ((interiorSet ν).orderIsoOfFin rfl ⟨j.1, hS_eq ▸ j.2⟩).2⟩ := by
          apply Quotient.sound; change extendedEquiv a _ _
          refine ⟨fun j ↦ ?_, fun i j₁ j₂ ↦ ?_, fun j ↦ ?_⟩ <;> dsimp only
          · rw [← he_val j]; exact h.1 _
          · rw [← he_val j₁, ← he_val j₂]; exact h.2.1 i _ _
          · rw [← he_val j]; exact h.2.2 _
        dsimp only; rw [hq_eq]
        exact hmk_heq hS_eq _ _ _ _ (fun _ ↦ rfl) fun x _ _ ↦ by
          have h1 := h.1 x; rw [a.last_eq] at h1; simp [h1])
  let fromSigma :
      (Σ S : Finset (Fin n), TightFuzzyClass₀ a (Fin S.card) × ({x : Fin n // x ∉ S} → Bool)) →
        TightFuzzyClass₂ a (Fin n) :=
    fun ⟨S, q₀, b⟩ ↦
      Quotient.liftOn q₀
        (fun μ₀ : TightFuzzySet₀ a (Fin S.card) ↦
          let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
          Quotient.mk (extendedSetoid a (Fin n))
            ⟨⟨fun x ↦ if hx : x ∈ S then μ₀.1.toLFuzzySet (e.symm ⟨x, hx⟩)
                else if b ⟨x, hx⟩ then 1 else 0⟩,
              fun x ↦ by
                by_cases hx : x ∈ S
                · simp [hx, μ₀.1.avoid_spikes]
                · simp only [hx, ↓reduceDIte]; split_ifs
                  · exact a.spikeAvoid_one
                  · exact a.spikeAvoid_zero⟩)
        (fun μ₀ ν₀ (h₀ : extendedEquiv a μ₀.1.toLFuzzySet ν₀.1.toLFuzzySet) ↦ by
          apply Quotient.sound; change extendedEquiv a _ _
          let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
          refine ⟨fun x ↦ ?_, fun i x y ↦ ?_, fun x ↦ ?_⟩
          · by_cases hx : x ∈ S
            · simp only [hx, ↓reduceDIte]; exact h₀.1 (e.symm ⟨x, hx⟩)
            · simp [hx]
          · by_cases hx : x ∈ S
            · by_cases hy : y ∈ S
              · simp only [hx, hy, ↓reduceDIte]; exact h₀.2.1 i (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩)
              · simp only [hx, hy, ↓reduceDIte]
                have hy01 : (if b ⟨y, hy⟩ then (1 : unitInterval) else 0) = 1 ∨
                    (if b ⟨y, hy⟩ then (1 : unitInterval) else 0) = 0 := by split_ifs <;> simp
                rcases hy01 with hy1 | hy0
                · rw [hy1]
                  exact iff_of_false
                    (fun h ↦ not_lt_of_ge unitInterval.le_one' (lt_of_le_of_lt h.2.1 h.1))
                    (fun h ↦ not_lt_of_ge unitInterval.le_one' (lt_of_le_of_lt h.2.1 h.1))
                · rw [hy0]
                  exact iff_of_false (fun h ↦ not_lt_of_ge unitInterval.nonneg' h.2.2)
                    (fun h ↦ not_lt_of_ge unitInterval.nonneg' h.2.2)
            · simp only [hx, ↓reduceDIte]
              have hx01 : (if b ⟨x, hx⟩ then (1 : unitInterval) else 0) = 1 ∨
                  (if b ⟨x, hx⟩ then (1 : unitInterval) else 0) = 0 := by split_ifs <;> simp
              rcases hx01 with hx1 | hx0
              · rw [hx1]
                exact iff_of_false (fun h ↦ not_lt_of_ge unitInterval.le_one' h.1)
                  (fun h ↦ not_lt_of_ge unitInterval.le_one' h.1)
              · rw [hx0]
                exact iff_of_false
                  (fun h ↦ not_lt_of_ge unitInterval.nonneg' (lt_of_lt_of_le h.2.2 h.2.1))
                  (fun h ↦ not_lt_of_ge unitInterval.nonneg' (lt_of_lt_of_le h.2.2 h.2.1))
          · by_cases hx : x ∈ S
            · simp only [hx, ↓reduceDIte]; exact h₀.2.2 (e.symm ⟨x, hx⟩)
            · simp [hx])
  have eBij : TightFuzzyClass₂ a (Fin n) ≃
      Σ S : Finset (Fin n), TightFuzzyClass₀ a (Fin S.card) × ({x : Fin n // x ∉ S} → Bool) :=
    { toFun := toSigma
      invFun := fromSigma
      left_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | h μ =>
          apply Quotient.sound; change extendedEquiv a _ μ.toLFuzzySet
          have hval : ∀ x : Fin n,
              (if hx : x ∈ interiorSet μ then
                μ.toLFuzzySet (((interiorSet μ).orderIsoOfFin rfl)
                  (((interiorSet μ).orderIsoOfFin rfl).symm ⟨x, hx⟩)).1
              else if decide (μ.toLFuzzySet x = 1) then (1 : unitInterval) else 0) =
                μ.toLFuzzySet x := by
            intro x; by_cases hx : x ∈ interiorSet μ
            · simp [hx]
            · simp only [hx, ↓reduceDIte]
              rcases (hnot_int μ x).mp hx with h0 | h1
              · simp [h0]
              · simp [h1]
          refine ⟨fun x ↦ ?_, fun i x y ↦ ?_, fun x ↦ ?_⟩ <;> dsimp only
          · rw [hval x]
          · rw [hval x, hval y]
          · rw [hval x]
      right_inv := by
        rintro ⟨S, q₀, b⟩
        induction q₀ using Quotient.inductionOn with
        | h μ₀ =>
          dsimp only [toSigma, fromSigma, Quotient.lift_mk, Quotient.liftOn_mk]
          let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
          let μ' : TightFuzzySet a (Fin n) :=
            ⟨⟨fun x ↦ if hx : x ∈ S then μ₀.1.toLFuzzySet (e.symm ⟨x, hx⟩)
                else if b ⟨x, hx⟩ then 1 else 0⟩,
              fun x ↦ by
                by_cases hx : x ∈ S
                · simp [hx, μ₀.1.avoid_spikes]
                · simp only [hx, ↓reduceDIte]; split_ifs
                  · exact a.spikeAvoid_one
                  · exact a.spikeAvoid_zero⟩
          have hS_eq : interiorSet μ' = S := by
            ext x; rw [hmem_int]
            by_cases hx : x ∈ S
            · simp [μ', hx, (μ₀.2 _).1, (μ₀.2 _).2]
            · simp only [μ', hx, ↓reduceDIte, iff_false]; split_ifs <;> simp
          have he_val : ∀ j : Fin (interiorSet μ').card,
              ((interiorSet μ').orderIsoOfFin rfl j).1 = (e ⟨j.1, hS_eq ▸ j.2⟩).1 := by
            intro j
            let e₁ : Fin (interiorSet μ').card ≃o interiorSet μ' :=
              (interiorSet μ').orderIsoOfFin rfl
            let e₂ : Fin (interiorSet μ').card ≃o interiorSet μ' :=
              (Fin.castOrderIso (congr_arg Finset.card hS_eq)).trans
                (e.trans (finsetOrderIsoOfEq hS_eq.symm))
            have := congr_arg (fun φ ↦ (φ j).1) (orderIso_fin_ext e₁ e₂)
            exact this
          refine hmk_heq hS_eq _ _ _ _ (fun j ↦ ?_) (fun x _ hx ↦ by simp [hx])
          dsimp only
          have hmemS : ((interiorSet μ').orderIsoOfFin rfl j).1 ∈ S := by
            rw [he_val j]; exact (e ⟨j.1, hS_eq ▸ j.2⟩).2
          simp only [μ']
          rw [dite_eq_left hmemS]
          have hsub : (⟨((interiorSet μ').orderIsoOfFin rfl j).1, hmemS⟩ : S) =
              e ⟨j.1, hS_eq ▸ j.2⟩ := Subtype.ext (he_val j)
          rw [hsub, OrderIso.symm_apply_apply] }
  have hfin₀ : ∀ r : ℕ, Finite (TightFuzzyClass₀ a (Fin r)) := fun r ↦
    Nat.finite_of_card_ne_zero (by
      change tightCard₀ a r ≠ 0
      rw [tightCard₀_eq_f₀Formula, f₀Formula_def]
      cases r with
      | zero => simp
      | succ r =>
        have hst : Nat.stirlingSecond (r + 1) 1 = 1 := by
          induction r with
          | zero => decide
          | succ r ih => rw [Nat.stirlingSecond_succ_succ, ih]; simp
        have hpos : 0 < (k + 1).choose 1 * Nat.factorial 1 * Nat.stirlingSecond (r + 1) 1 := by
          simp [hst]
        have hle := Finset.single_le_sum
          (f := fun j ↦ (k + j).choose j * Nat.factorial j * Nat.stirlingSecond (r + 1) j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1 < r + 1 + 1))
        exact ne_of_gt (lt_of_lt_of_le hpos hle))
  let _ : ∀ S : Finset (Fin n), Fintype (TightFuzzyClass₀ a (Fin S.card)) :=
    fun S ↦ @Fintype.ofFinite _ (hfin₀ S.card)
  change Nat.card (TightFuzzyClass₂ a (Fin n)) = _
  rw [Nat.card_congr eBij, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ S : Finset (Fin n),
      Fintype.card (TightFuzzyClass₀ a (Fin S.card) × ({x : Fin n // x ∉ S} → Bool)) =
        Nat.card (TightFuzzyClass₀ a (Fin S.card)) * 2 ^ (n - S.card) := by
    intro S
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_coe, Fintype.card_fin, ← Nat.card_eq_fintype_card]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun S : Finset (Fin n) ↦ S.card)
    (t := Finset.range (n + 1))
    (fun S _ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_trans (Finset.card_le_univ S) (by simp))))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = i),
        Nat.card (TightFuzzyClass₀ a (Fin S.card)) * 2 ^ (n - S.card) =
      ∑ _ ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card = i),
        Nat.card (TightFuzzyClass₀ a (Fin i)) * 2 ^ (n - i) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨_, hSi⟩ := Finset.mem_filter.mp hS; rw [hSi]
  rw [hsum, Finset.sum_const, smul_eq_mul, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]
  rfl

/-- **Theorem 3.3, part 2** (`theorem:t`, lines 192–200): closed-form formula for `F_{n,2}(k)`:
`tightCard₂ a n = f₂Formula k n`. -/
theorem tightCard₂_eq_f₂Formula {k : ℕ} (a : SpikeConfig k) (n : ℕ) :
    tightCard₂ a n = f₂Formula k n := by
  rw [tightCard₂_eq_sum_tightCard₀, f₂Formula_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tightCard₀_eq_f₀Formula, f₀Formula_def]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- **Theorem 3.1** (`theoreom:3` / `equation:5`, lines 160–173), natural-number form on
`tightCard₂` and `tightCard₀`: for `1 ≤ k` and all `n : ℕ`,
`F_{n,2}(k) + 3 F_{n,0}(k - 1) + ∑_{i=1}^n \binom{n}{i} F_{n - i, 0}(k - 1) = 4 F_{n,0}(k)`. -/
theorem tightCard₂_add_eq_four_mul_tightCard₀ {k n : ℕ} (hk : 1 ≤ k)
    (a : SpikeConfig k) (b : SpikeConfig (k - 1)) :
    tightCard₂ a n + 3 * tightCard₀ b n +
      ∑ i ∈ Finset.Icc 1 n, n.choose i * tightCard₀ b (n - i) = 4 * tightCard₀ a n := by
  rw [tightCard₂_eq_f₂Formula, tightCard₀_eq_f₀Formula, tightCard₀_eq_f₀Formula]
  simp_rw [tightCard₀_eq_f₀Formula]
  exact f₂Formula_add_eq_four_mul_f₀Formula hk

/-- **Theorem 3.1** (`theoreom:3` / `equation:5`, lines 160–173), integer subtraction form on
`tightCard₂` and `tightCard₀`. -/
theorem tightCard₂_eq_four_mul_tightCard₀_sub {k n : ℕ} (hk : 1 ≤ k)
    (a : SpikeConfig k) (b : SpikeConfig (k - 1)) :
    (tightCard₂ a n : ℤ) =
      4 * tightCard₀ a n - 3 * tightCard₀ b n -
        ∑ i ∈ Finset.Icc 1 n, (n.choose i : ℤ) * tightCard₀ b (n - i) := by
  rw [tightCard₂_eq_f₂Formula, tightCard₀_eq_f₀Formula, tightCard₀_eq_f₀Formula]
  simp_rw [tightCard₀_eq_f₀Formula]
  exact f₂Formula_eq_four_mul_f₀Formula_sub hk

/-- **Theorem 3.2** (`equation:7`, lines 176–189) on `tightCard₂`:
`F_{n+1,2}(k) = 2 F_{n,2}(k) + (k + 1) ∑_{i=0}^n \binom{n}{i} F_{n - i, 2}(k + 1)`. -/
theorem tightCard₂_succ {k : ℕ} (a : SpikeConfig k) (b : SpikeConfig (k + 1)) (n : ℕ) :
    tightCard₂ a (n + 1) =
      2 * tightCard₂ a n +
        (k + 1) * ∑ i ∈ Finset.range (n + 1), n.choose i * tightCard₂ b (n - i) := by
  rw [tightCard₂_eq_f₂Formula, tightCard₂_eq_f₂Formula]
  simp_rw [tightCard₂_eq_f₂Formula]
  exact f₂Formula_succ k n

end TightCardIdentities

section RunningExampleAndTable1

/-- **Running example ($n = 1$)** (`Section 3`, line 243): a singleton set `Fin 1` has
`F_{1,2}(k) = k + 3` inequivalent tight fuzzy subsets under `extendedEquiv a`. -/
theorem tightCard₂_one {k : ℕ} (a : SpikeConfig k) :
    tightCard₂ a 1 = k + 3 := by
  rw [tightCard₂_eq_f₂Formula, f₂Formula_def]
  simp [Finset.sum_range_succ, Nat.stirlingSecond]
  omega

/-- **Table 1 verification** (`Section 3`, lines 247–267): exact counts of inequivalent fuzzy
subsets of `X_1, X_2, X_3` for `k = 0` (`3, 11, 51`) and `k = 3` (`6, 44, 384`). -/
theorem table1_values {a₀ : SpikeConfig 0} {a₃ : SpikeConfig 3} :
    tightCard₂ a₀ 1 = 3 ∧
    tightCard₂ a₀ 2 = 11 ∧
    tightCard₂ a₀ 3 = 51 ∧
    tightCard₂ a₃ 1 = 6 ∧
    tightCard₂ a₃ 2 = 44 ∧
    tightCard₂ a₃ 3 = 384 := by
  simp only [tightCard₂_eq_f₂Formula, f₂Formula_def, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, Nat.stirlingSecond, Nat.factorial, Nat.choose_succ_succ,
    Nat.choose_zero_right, Nat.choose_self]
  norm_num

end RunningExampleAndTable1

end Papers.arxiv_2406_16951
