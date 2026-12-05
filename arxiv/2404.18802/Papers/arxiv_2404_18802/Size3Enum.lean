module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.ArcContraction
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact enumeration of patterns `321` and `123`

This module formalizes Theorem 2.20 and Table 2 from Section 2.5 of Biane, Hampikian, Kirgizov,
and Nurligareev (`arXiv:2404.18802`).

Every perfect matching `μ` of size `n` is decomposed uniquely via `expandMatching` into a
`pattern21`-avoiding base matching `β` of size `m = n - occurrenceCount μ pattern21` together with
per-arc extra weights `w : Fin m → ℕ` such that `m + ∑ r, w r = n` and
`occurrenceCount μ pattern321 = ∑ r, (w r - 1)`. Counting valid weight tuples via
stars-and-bars gives the closed-form sums for `c_{n, k} = a_{n, k}(321) = a_{n, k}(123)`.

## Main declarations

* `Papers.arxiv_2404_18802.patternDist_pattern321_zero`,
  `Papers.arxiv_2404_18802.patternDist_pattern321_succ`,
  `Papers.arxiv_2404_18802.patternDist_pattern123_zero`,
  `Papers.arxiv_2404_18802.patternDist_pattern123_succ`:
  Theorem 2.20.
* `Papers.arxiv_2404_18802.table2_values`:
  exact verification of Table 2 (`\label{table:321}`, `1 ≤ n ≤ 9`, `0 ≤ k ≤ 7`).

## Source correspondence

* Section 2.5

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2404_18802

section Pattern321Enumeration

private def weightZeroFinset (m r : ℕ) : Finset (Fin m → Fin (r + 1)) :=
  Finset.univ.filter fun w ↦
    (∑ i : Fin m, (w i).1) = r ∧ (∑ i : Fin m, ((w i).1 - 1)) = 0

private theorem card_weightZeroFinset (m r : ℕ) :
    (weightZeroFinset m r).card = Nat.choose m r := by
  have hiff : ∀ w : Fin m → Fin (r + 1), w ∈ weightZeroFinset m r ↔
      (∀ i : Fin m, (w i).1 = 0 ∨ (w i).1 = 1) ∧
        (Finset.univ.filter fun i : Fin m ↦ (w i).1 = 1).card = r := by
    intro w
    simp only [weightZeroFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨htot, h3⟩
      have hle1 : ∀ i : Fin m, (w i).1 ≤ 1 := by
        intro i
        have hi0 : (w i).1 - 1 = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j : Fin m ↦ (w j).1 - 1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h3.le)
        omega
      refine ⟨fun i ↦ by have := hle1 i; omega, ?_⟩
      have hsum_card : ∑ i : Fin m, (w i).1 =
          (Finset.univ.filter fun i : Fin m ↦ (w i).1 = 1).card := by
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin m ↦ (w i).1 = 1)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (w i).1 = 1), (w i).1 =
            (Finset.univ.filter fun i : Fin m ↦ (w i).1 = 1).card := by
          rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
            smul_eq_mul, mul_one]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ (w i).1 = 1), (w i).1 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have := hle1 i; have := (Finset.mem_filter.mp hi).2; omega
        omega
      omega
    · rintro ⟨h01, hcard⟩
      refine ⟨?_, ?_⟩
      · rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin m ↦ (w i).1 = 1)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (w i).1 = 1), (w i).1 =
            (Finset.univ.filter fun i : Fin m ↦ (w i).1 = 1).card := by
          rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
            smul_eq_mul, mul_one]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ (w i).1 = 1), (w i).1 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by rcases h01 i with h | h <;> simp_all
        omega
      · exact Finset.sum_eq_zero fun i _ ↦ by rcases h01 i with h | h <;> simp [h]
  refine (Finset.card_bij (t := (Finset.univ : Finset (Fin m)).powersetCard r)
    (fun w _ ↦ Finset.univ.filter fun i : Fin m ↦ (w i).1 = 1) ?_ ?_ ?_).trans ?_
  · intro w hw
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ((hiff w).mp hw).2⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    have h01₁ := ((hiff w₁).mp hw₁).1
    have h01₂ := ((hiff w₂).mp hw₂).1
    funext i
    have hmem : (i ∈ Finset.univ.filter fun j ↦ (w₁ j).1 = 1) ↔
        (i ∈ Finset.univ.filter fun j ↦ (w₂ j).1 = 1) := by rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    apply Fin.ext
    rcases h01₁ i with h1 | h1 <;> rcases h01₂ i with h2 | h2
    · exact h1.trans h2.symm
    · exact absurd (hmem.mpr h2) (by omega)
    · exact absurd (hmem.mp h1) (by omega)
    · exact h1.trans h2.symm
  · intro S hS
    rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
    by_cases hr0 : r = 0
    · subst hr0
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hScard
      subst hS0
      let w : Fin m → Fin (0 + 1) := fun _ ↦ 0
      refine ⟨w, (hiff w).mpr ⟨fun _ ↦ Or.inl rfl, ?_⟩, ?_⟩
      · simp [w]
      · ext i; simp [w]
    · let w : Fin m → Fin (r + 1) := fun i ↦ if i ∈ S then ⟨1, by omega⟩ else ⟨0, by omega⟩
      refine ⟨w, (hiff w).mpr ⟨?_, ?_⟩, ?_⟩
      · intro i; dsimp [w]; split_ifs <;> simp
      · convert hScard using 2
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
        split_ifs <;> simp [*]
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
        split_ifs <;> simp [*]
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma sum_nat_eq_sum_sub_one_add_card {m : ℕ} (f : Fin m → ℕ) :
    ∑ i : Fin m, f i =
      (∑ i : Fin m, (f i - 1)) + (Finset.univ.filter fun i : Fin m ↦ 1 ≤ f i).card := by
  let S := Finset.univ.filter fun i : Fin m ↦ 1 ≤ f i
  have h1 : ∑ i : Fin m, f i = ∑ i ∈ S, f i := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin m ↦ 1 ≤ f i) f]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ 1 ≤ f i), f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
    change (∑ i ∈ S, f i) + _ = _
    rw [h0, add_zero]
  have h2 : ∑ i : Fin m, (f i - 1) = ∑ i ∈ S, (f i - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin m ↦ 1 ≤ f i) (fun i ↦ f i - 1)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ 1 ≤ f i), (f i - 1) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
    change (∑ i ∈ S, (f i - 1)) + _ = _
    rw [h0, add_zero]
  have h3 : ∑ i ∈ S, f i = ∑ i ∈ S, ((f i - 1) + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
  rw [h1, h2, h3, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]

private def weightPosFinset (m k r : ℕ) : Finset (Fin m → Fin (r + 1)) :=
  Finset.univ.filter fun w ↦
    (∑ i : Fin m, (w i).1) = r ∧ (∑ i : Fin m, ((w i).1 - 1)) = k

private theorem card_antidiag_fin_eq_choose (s k : ℕ) :
    (Finset.univ.filter fun f : Fin s → Fin (k + 1) ↦ ∑ i : Fin s, (f i).1 = k).card =
      (s + k - 1).choose k := by
  let S : Finset (Fin s) := Finset.univ
  have hbij :
      (Finset.univ.filter fun f : Fin s → Fin (k + 1) ↦ ∑ i : Fin s, (f i).1 = k).card =
      (S.finsuppAntidiag k).card := by
    refine Finset.card_bij
      (fun f _ ↦ Finsupp.onFinset Finset.univ (fun i ↦ (f i).1) (fun _ _ ↦ Finset.mem_univ _))
      ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_finsuppAntidiag']
      have hsum_f : ∑ i : Fin s, (f i).1 = k := (Finset.mem_filter.mp hf).2
      refine ⟨?_, Finset.subset_univ _⟩
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simpa using hsum_f
    · intro f₁ _ f₂ _ heq
      funext i
      exact Fin.ext (by simpa using DFunLike.congr_fun heq i)
    · intro g hg
      rw [Finset.mem_finsuppAntidiag'] at hg
      have hsum_g : ∑ i : Fin s, g i = k := by
        rw [← Finsupp.sum_fintype g (fun _ x ↦ x) (fun _ ↦ rfl)]
        exact hg.1
      have hle_g : ∀ i : Fin s, g i ≤ k := fun i ↦
        (Finset.single_le_sum (f := fun j : Fin s ↦ g j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)).trans hsum_g.le
      refine ⟨fun i ↦ ⟨g i, Nat.lt_succ_of_le (hle_g i)⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_g⟩
      · ext i
        simp
  rw [hbij, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]

private theorem card_antidiag_coe_eq_choose {m s : ℕ} (S : Finset (Fin m)) (hS : S.card = s)
    (k : ℕ) :
    (Finset.univ.filter fun f : {i : Fin m // i ∈ S} → Fin (k + 1) ↦
      ∑ i, (f i).1 = k).card = (s + k - 1).choose k := by
  let e : {i : Fin m // i ∈ S} ≃ Fin s :=
    (S.orderIsoOfFin hS).toEquiv.symm
  have hbij :
      (Finset.univ.filter fun f : {i : Fin m // i ∈ S} → Fin (k + 1) ↦
        ∑ i, (f i).1 = k).card =
      (Finset.univ.filter fun g : Fin s → Fin (k + 1) ↦ ∑ i : Fin s, (g i).1 = k).card := by
    refine Finset.card_bij (fun f _ ↦ fun j ↦ f (e.symm j)) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      rw [Equiv.sum_comp e.symm (fun i ↦ (f i).1)]
      exact hf
    · intro f₁ _ f₂ _ heq
      funext i
      have h := congrFun heq (e i)
      simpa using h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨fun i ↦ g (e i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Equiv.sum_comp e (fun j ↦ (g j).1)]
        exact hg
      · funext j
        simp
  rw [hbij, card_antidiag_fin_eq_choose]

private theorem card_weightPosFinset (m k r : ℕ) (hk : 0 < k) :
    (weightPosFinset m k r).card =
      if k < r then Nat.choose (r - 1) k * Nat.choose m (r - k) else 0 := by
  by_cases hkr : k < r
  · simp only [hkr, ↓reduceIte]
    let s := r - k
    let suppFin : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard s
    let coeffFin : Finset (Fin s → Fin (k + 1)) :=
      Finset.univ.filter fun f : Fin s → Fin (k + 1) ↦ ∑ j : Fin s, (f j).1 = k
    let mapFun : Finset (Fin m) × (Fin s → Fin (k + 1)) → Fin m → Fin (r + 1) :=
      fun ⟨S, f⟩ i ↦
        if hS : S.card = s then
          if hi : i ∈ S then
            ⟨(f ((S.orderIsoOfFin hS).symm ⟨i, hi⟩)).1 + 1, by
              have hlt := (f ((S.orderIsoOfFin hS).symm ⟨i, hi⟩)).2
              omega⟩
          else ⟨0, by omega⟩
        else ⟨0, by omega⟩
    have hmap_val : ∀ (S : Finset (Fin m)) (hS : S.card = s) (f : Fin s → Fin (k + 1))
        (i : Fin m), (mapFun (S, f) i).1 =
        if hi : i ∈ S then (f ((S.orderIsoOfFin hS).symm ⟨i, hi⟩)).1 + 1 else 0 := by
      intro S hS f i
      dsimp only [mapFun]
      simp only [hS, ↓reduceDIte]
      split_ifs <;> rfl
    have hsplit : (weightPosFinset m k r).card = (suppFin ×ˢ coeffFin).card := by
      refine (Finset.card_bij (fun p _ ↦ mapFun p) ?_ ?_ ?_).symm
      · rintro ⟨S, f⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hS_mem, hf_mem⟩
        have hScard : S.card = s := (Finset.mem_powersetCard.mp hS_mem).2
        have hf_sum : ∑ j : Fin s, (f j).1 = k := (Finset.mem_filter.mp hf_mem).2
        simp only [weightPosFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : ∑ i : Fin m, ((mapFun (S, f) i).1 - 1) = k := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun i : Fin m ↦ i ∈ S) (fun i ↦ (mapFun (S, f) i).1 - 1)]
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ i ∈ S),
              ((mapFun (S, f) i).1 - 1) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hni : i ∉ S := (Finset.mem_filter.mp hi).2
              rw [hmap_val S hScard f i]
              simp only [hni, ↓reduceDIte, Nat.zero_sub]
          have hS_eq : Finset.univ.filter (fun i : Fin m ↦ i ∈ S) = S := by ext i; simp
          have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∈ S),
              ((mapFun (S, f) i).1 - 1) = ∑ j : Fin s, (f j).1 := by
            rw [hS_eq, ← Finset.sum_coe_sort S (fun i ↦ (mapFun (S, f) i).1 - 1)]
            rw [← Equiv.sum_comp (S.orderIsoOfFin hScard).toEquiv.symm (fun j : Fin s ↦ (f j).1)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hmap_val S hScard f i.1]
            simp only [i.2, ↓reduceDIte, Nat.add_sub_cancel, Subtype.coe_eta]
            rfl
          rw [h0, add_zero, h1, hf_sum]
        have hsupp_eq : (Finset.univ.filter fun i : Fin m ↦ 1 ≤ (mapFun (S, f) i).1) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmap_val S hScard f i]
          by_cases hi : i ∈ S <;> simp [hi]
        have htot : ∑ i : Fin m, (mapFun (S, f) i).1 = r := by
          rw [sum_nat_eq_sum_sub_one_add_card, hsub, hsupp_eq, hScard]
          omega
        exact ⟨htot, hsub⟩
      · rintro ⟨S₁, f₁⟩ hp₁ ⟨S₂, f₂⟩ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hS₁_mem, _⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hS₂_mem, _⟩
        have hS₁ : S₁.card = s := (Finset.mem_powersetCard.mp hS₁_mem).2
        have hS₂ : S₂.card = s := (Finset.mem_powersetCard.mp hS₂_mem).2
        have hS_eq : S₁ = S₂ := by
          ext i
          have hvi : (mapFun (S₁, f₁) i).1 = (mapFun (S₂, f₂) i).1 :=
            congrArg (fun g : Fin m → Fin (r + 1) ↦ (g i).1) heq
          rw [hmap_val S₁ hS₁ f₁ i, hmap_val S₂ hS₂ f₂ i] at hvi
          by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
          · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
          · simp only [h1, ↓reduceDIte, h2] at hvi; omega
          · simp only [h1, ↓reduceDIte, h2] at hvi; omega
          · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
        subst hS_eq
        refine Prod.ext rfl (funext fun j ↦ Fin.ext ?_)
        let x := S₁.orderIsoOfFin hS₁ j
        have hx : x.1 ∈ S₁ := x.2
        have hvx : (mapFun (S₁, f₁) x.1).1 = (mapFun (S₁, f₂) x.1).1 :=
          congrArg (fun g : Fin m → Fin (r + 1) ↦ (g x.1).1) heq
        rw [hmap_val S₁ hS₁ f₁ x.1, hmap_val S₁ hS₁ f₂ x.1] at hvx
        simp only [hx, ↓reduceDIte] at hvx
        have hsymm : (S₁.orderIsoOfFin hS₁).symm ⟨x.1, hx⟩ = j :=
          (S₁.orderIsoOfFin hS₁).symm_apply_apply j
        rw [hsymm] at hvx
        exact Nat.succ.inj hvx
      · intro w hw
        simp only [weightPosFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨hsum, hsub⟩ := hw
        let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 1 ≤ (w i).1
        have hcard := sum_nat_eq_sum_sub_one_add_card (fun i ↦ (w i).1)
        have hScard : S.card = s := by change (Finset.univ.filter _).card = _; omega
        have hf_sum_S : ∑ i : {i : Fin m // i ∈ S}, ((w i.1).1 - 1) = k := by
          rw [Finset.sum_coe_sort S (fun i ↦ (w i).1 - 1)]
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun i : Fin m ↦ 1 ≤ (w i).1) (fun i ↦ (w i).1 - 1)] at hsub
          have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬ 1 ≤ (w i).1), ((w i).1 - 1) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega
          change (∑ i ∈ S, ((w i).1 - 1)) + _ = k at hsub
          omega
        let f : Fin s → Fin (k + 1) := fun j ↦
          ⟨(w ((S.orderIsoOfFin hScard) j).1).1 - 1, by
            have hs1 : (w ((S.orderIsoOfFin hScard) j).1).1 - 1 ≤
                ∑ i : {i : Fin m // i ∈ S}, ((w i.1).1 - 1) :=
              Finset.single_le_sum (f := fun i : {i : Fin m // i ∈ S} ↦ (w i.1).1 - 1)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ((S.orderIsoOfFin hScard) j))
            omega⟩
        have hf_sum : ∑ j : Fin s, (f j).1 = k := by
          have hsum_comp : ∑ j : Fin s, ((w ((S.orderIsoOfFin hScard) j).1).1 - 1) =
              ∑ i : {i : Fin m // i ∈ S}, ((w i.1).1 - 1) :=
            Equiv.sum_comp (S.orderIsoOfFin hScard).toEquiv
              (fun i : {i : Fin m // i ∈ S} ↦ (w i.1).1 - 1)
          exact hsum_comp.trans hf_sum_S
        refine ⟨(S, f), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, hScard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_sum⟩⟩,
          funext fun i ↦ Fin.ext ?_⟩
        rw [hmap_val S hScard f i]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte]
          have happ := congrArg Subtype.val ((S.orderIsoOfFin hScard).apply_symm_apply ⟨i, hi⟩)
          have hf_eq : (f ((S.orderIsoOfFin hScard).symm ⟨i, hi⟩)).1 = (w i).1 - 1 := by
            dsimp only [f]
            rw [happ]
          have hi1 : 1 ≤ (w i).1 := (Finset.mem_filter.mp hi).2
          rw [hf_eq]
          omega
        · simp only [hi, ↓reduceDIte]
          have hni : ¬ 1 ≤ (w i).1 := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
    rw [hsplit, Finset.card_product]
    have hsupp : suppFin.card = Nat.choose m (r - k) := by
      simp [suppFin, s]
    have hcoeff : coeffFin.card = Nat.choose (r - 1) k := by
      have h := card_antidiag_fin_eq_choose s k
      have heq : s + k - 1 = r - 1 := by omega
      rwa [heq] at h
    rw [hsupp, hcoeff, mul_comm]
  · simp only [hkr, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    simp only [weightPosFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨hsum, hsub⟩ := hw
    have hcard := sum_nat_eq_sum_sub_one_add_card (fun i ↦ (w i).1)
    have hne : (Finset.univ.filter fun i : Fin m ↦ 1 ≤ (w i).1).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hz : ∑ i : Fin m, ((w i).1 - 1) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hni : i ∉ Finset.univ.filter fun j : Fin m ↦ 1 ≤ (w j).1 := by
          rw [hempty]; exact Finset.notMem_empty _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hni
        omega
      omega
    have hpos_card : 0 < (Finset.univ.filter fun i : Fin m ↦ 1 ≤ (w i).1).card :=
      Finset.Nonempty.card_pos hne
    omega

private lemma congr_occurrenceCount_eq {a b p : ℕ} (h : a = b)
    (ν : TauCeti.PerfectMatching (Fin (2 * a))) (π : Equiv.Perm (Fin p)) :
    occurrenceCount (TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) h)) ν) π =
      occurrenceCount ν π := by
  subst h
  simp

private theorem patternDist_pattern321_eq_sum_weight {n : ℕ} (hn : 0 < n) (k : ℕ) :
    patternDist pattern321 n k =
      ∑ r ∈ Finset.range n,
        patternDist pattern21 (n - r) 0 * (Finset.univ.filter fun w : Fin (n - r) → Fin (r + 1) ↦
          (∑ i : Fin (n - r), (w i).1) = r ∧ (∑ i : Fin (n - r), ((w i).1 - 1)) = k).card := by
  rw [patternDist_def]
  let S (r : ℕ) : Finset (TauCeti.PerfectMatching (Fin (2 * n))) :=
    Finset.univ.filter fun μ ↦ occurrenceCount μ pattern21 = r ∧ occurrenceCount μ pattern321 = k
  have hsplit : (Finset.univ.filter fun μ : TauCeti.PerfectMatching (Fin (2 * n)) ↦
      occurrenceCount μ pattern321 = k) = (Finset.range n).biUnion S := by
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, S]
    constructor
    · intro h321
      exact ⟨occurrenceCount μ pattern21, occurrenceCount_pattern21_lt hn μ, rfl, h321⟩
    · rintro ⟨r, _, _, h321⟩
      exact h321
  have hdisj : ((Finset.range n) : Set ℕ).PairwiseDisjoint S := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_filter]
    intro μ _ h1 h2
    exact hne (h1.1.symm.trans h2.1)
  rw [hsplit, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < n := Finset.mem_range.mp hr
  let m := n - r
  let A : Finset (TauCeti.PerfectMatching (Fin (2 * m))) :=
    Finset.univ.filter fun β ↦ occurrenceCount β pattern21 = 0
  let W : Finset (Fin m → Fin (r + 1)) :=
    Finset.univ.filter fun w : Fin m → Fin (r + 1) ↦
      (∑ i : Fin m, (w i).1) = r ∧ (∑ i : Fin m, ((w i).1 - 1)) = k
  have hprod_card : (A ×ˢ W).card = patternDist pattern21 m 0 * W.card := by
    rw [Finset.card_product, patternDist_def]
  rw [← hprod_card]
  have hsum_mn : ∀ w ∈ W, m + totalExtra (fun i ↦ (w i).1) = n := by
    intro w hw
    rw [totalExtra_def, (Finset.mem_filter.mp hw).2.1]
    omega
  refine (Finset.card_bij (fun p hp ↦
    TauCeti.PerfectMatching.congr
      (finCongr (congrArg (2 * ·) (hsum_mn p.2 (Finset.mem_product.mp hp).2)))
      (expandMatching p.1 (fun i ↦ (p.2 i).1))) ?_ ?_ ?_).symm
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hβ, hw⟩
    have hβ0 : occurrenceCount p.1 pattern21 = 0 := (Finset.mem_filter.mp hβ).2
    have hw_tot : ∑ i : Fin m, (p.2 i).1 = r := (Finset.mem_filter.mp hw).2.1
    have hw_k : ∑ i : Fin m, ((p.2 i).1 - 1) = k := (Finset.mem_filter.mp hw).2.2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [congr_occurrenceCount_eq (hsum_mn p.2 hw),
        expandMatching_occurrenceCount_pattern21 p.1 hβ0 (fun i ↦ (p.2 i).1),
        totalExtra_def, hw_tot]
    · rw [congr_occurrenceCount_eq (hsum_mn p.2 hw),
        expandMatching_occurrenceCount_pattern321 p.1 hβ0 (fun i ↦ (p.2 i).1)]
      exact hw_k
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hβ₁, hw₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hβ₂, hw₂⟩
    have hβ₁0 : occurrenceCount p₁.1 pattern21 = 0 := (Finset.mem_filter.mp hβ₁).2
    have hβ₂0 : occurrenceCount p₂.1 pattern21 = 0 := (Finset.mem_filter.mp hβ₂).2
    have hw₁_tot : totalExtra (fun i ↦ (p₁.2 i).1) = r := by
      rw [totalExtra_def]; exact (Finset.mem_filter.mp hw₁).2.1
    have hw₂_tot : totalExtra (fun i ↦ (p₂.2 i).1) = r := by
      rw [totalExtra_def]; exact (Finset.mem_filter.mp hw₂).2.1
    have hinj := @expandMatching_inj m r (⟨p₁.1, hβ₁0⟩, ⟨fun i ↦ (p₁.2 i).1, hw₁_tot⟩)
      (Set.mem_univ _) (⟨p₂.1, hβ₂0⟩, ⟨fun i ↦ (p₂.2 i).1, hw₂_tot⟩) (Set.mem_univ _)
    have heq' : TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·)
        (congrArg (m + ·) hw₁_tot))) (expandMatching p₁.1 (fun i ↦ (p₁.2 i).1)) =
        TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·)
        (congrArg (m + ·) hw₂_tot))) (expandMatching p₂.1 (fun i ↦ (p₂.2 i).1)) := by
      have htrans : ∀ (a b : ℕ) (ha : a = n) (hb : b = n) (ha' : a = m + r) (hb' : b = m + r)
          (μ₁ : TauCeti.PerfectMatching (Fin (2 * a)))
          (μ₂ : TauCeti.PerfectMatching (Fin (2 * b))),
          TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) ha)) μ₁ =
            TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) hb)) μ₂ →
          TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) ha')) μ₁ =
            TauCeti.PerfectMatching.congr (finCongr (congrArg (2 * ·) hb')) μ₂ := by
        intro a b ha hb ha' hb' μ₁ μ₂ h
        subst ha hb
        have heq_ab : ha' = hb' := Subsingleton.elim _ _
        simpa [heq_ab] using h
      exact htrans _ _ (hsum_mn p₁.2 hw₁) (hsum_mn p₂.2 hw₂)
        (congrArg (m + ·) hw₁_tot) (congrArg (m + ·) hw₂_tot) _ _ heq
    have hp_eq := hinj heq'
    have h1 : p₁.1 = p₂.1 := congrArg (fun x ↦ x.1.1) hp_eq
    have h2 : (fun i ↦ (p₁.2 i).1) = (fun i ↦ (p₂.2 i).1) := congrArg (fun x ↦ x.2.1) hp_eq
    exact Prod.ext h1 (funext fun i ↦ Fin.ext (congrFun h2 i))
  · intro μ hμ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hμ
    obtain ⟨h21, h321⟩ := hμ
    obtain ⟨m', hm'_le, β', hβ'_no21, w', hm'n, hcongr⟩ := expandMatching_surj μ
    have hr_eq_tot : totalExtra w' = r := by
      have h21' := expandMatching_occurrenceCount_pattern21 β' hβ'_no21 w'
      rw [← hcongr, congr_occurrenceCount_eq hm'n, h21'] at h21
      exact h21
    have hm'_eq : m' = m := by omega
    subst hm'_eq
    have hw_le : ∀ i : Fin m, w' i ≤ r := fun i ↦ by
      have hs := Finset.single_le_sum (f := w') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [← totalExtra_def, hr_eq_tot] at hs
      exact hs
    let w : Fin m → Fin (r + 1) := fun i ↦ ⟨w' i, Nat.lt_succ_of_le (hw_le i)⟩
    have hw_tot : ∑ i : Fin m, (w i).1 = r := by
      have htot := hr_eq_tot
      rwa [totalExtra_def] at htot
    have hw_k : ∑ i : Fin m, ((w i).1 - 1) = k := by
      have h321' := expandMatching_occurrenceCount_pattern321 β' hβ'_no21 w'
      rw [← hcongr, congr_occurrenceCount_eq hm'n, h321'] at h321
      exact h321
    have hw_mem : w ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_tot, hw_k⟩
    refine ⟨(β', w), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ'_no21⟩,
      hw_mem⟩, ?_⟩
    have hw_eq : (fun i ↦ (w i).1) = w' := rfl
    simpa [hw_eq] using hcongr

/-- Explicit formula for `pattern321`-avoiding matchings: for `n > 0`,
`a_{n, 0}(321) = ∑_{s = 0}^{⌊n / 2⌋} C(n - s, s) * a_{n - s, 0}(21)`, where
`a_{m, k}(π) = patternDist π m k`. -/
theorem patternDist_pattern321_zero {n : ℕ} (hn : 0 < n) :
    patternDist pattern321 n 0 =
      ∑ s ∈ Finset.range (n / 2 + 1),
        Nat.choose (n - s) s * patternDist pattern21 (n - s) 0 := by
  rw [patternDist_pattern321_eq_sum_weight hn 0]
  have hterm : ∀ r ∈ Finset.range n,
      patternDist pattern21 (n - r) 0 * (Finset.univ.filter fun w : Fin (n - r) → Fin (r + 1) ↦
        (∑ i : Fin (n - r), (w i).1) = r ∧ (∑ i : Fin (n - r), ((w i).1 - 1)) = 0).card =
      patternDist pattern21 (n - r) 0 * Nat.choose (n - r) r := by
    intro r _
    rw [show (Finset.univ.filter fun w : Fin (n - r) → Fin (r + 1) ↦
      (∑ i : Fin (n - r), (w i).1) = r ∧ (∑ i : Fin (n - r), ((w i).1 - 1)) = 0) =
      weightZeroFinset (n - r) r from rfl, card_weightZeroFinset]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : Finset.range n = Finset.range (n / 2 + 1) ∪ Finset.Ico (n / 2 + 1) n := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (n / 2 + 1)) (Finset.Ico (n / 2 + 1) n) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have h1 := Finset.mem_range.mp hr1
    have h2 := (Finset.mem_Ico.mp hr2).1
    omega
  by_cases hn_ge : n / 2 + 1 ≤ n
  · rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ r ∈ Finset.Ico (n / 2 + 1) n,
        patternDist pattern21 (n - r) 0 * Nat.choose (n - r) r = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have h1 := (Finset.mem_Ico.mp hr).1
      rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  · have hn1 : n = 1 := by omega
    subst hn1
    simp [Nat.mul_comm]

/-- Explicit formula for `patternDist pattern321 n k` when `n > 0` and `k > 0`:
`a_{n, k}(321) = ∑_{s = 1}^{⌊(n - k) / 2⌋} C(k + s - 1, k) * C(n - k - s, s) *`
`a_{n - k - s, 0}(21)`, where `a_{m, j}(π) = patternDist π m j`. -/
theorem patternDist_pattern321_succ {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    patternDist pattern321 n k =
      ∑ s ∈ Finset.Icc 1 ((n - k) / 2),
        Nat.choose (k + s - 1) k * Nat.choose (n - k - s) s *
          patternDist pattern21 (n - k - s) 0 := by
  rw [patternDist_pattern321_eq_sum_weight hn k]
  have hterm : ∀ r ∈ Finset.range n,
      patternDist pattern21 (n - r) 0 * (Finset.univ.filter fun w : Fin (n - r) → Fin (r + 1) ↦
        (∑ i : Fin (n - r), (w i).1) = r ∧ (∑ i : Fin (n - r), ((w i).1 - 1)) = k).card =
      if k < r then
        Nat.choose (r - 1) k * Nat.choose (n - r) (r - k) * patternDist pattern21 (n - r) 0
      else 0 := by
    intro r _
    rw [show (Finset.univ.filter fun w : Fin (n - r) → Fin (r + 1) ↦
      (∑ i : Fin (n - r), (w i).1) = r ∧ (∑ i : Fin (n - r), ((w i).1 - 1)) = k) =
      weightPosFinset (n - r) k r from rfl, card_weightPosFinset (n - r) k r hk]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  have hzero_le : ∀ r ∈ Finset.range n,
      (¬ (k < r ∧ r ≤ (n + k) / 2)) →
      (if k < r then
        Nat.choose (r - 1) k * Nat.choose (n - r) (r - k) * patternDist pattern21 (n - r) 0
      else 0) = 0 := by
    intro r _ hnot
    split_ifs with hkr
    · have hgt : (n + k) / 2 < r := by omega
      have hch : Nat.choose (n - r) (r - k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch, mul_zero, zero_mul]
    · rfl
  by_cases hkn : k + 2 ≤ n
  · have hsum_filt : ∑ r ∈ Finset.range n,
        (if k < r then
          Nat.choose (r - 1) k * Nat.choose (n - r) (r - k) * patternDist pattern21 (n - r) 0
        else 0) =
        ∑ r ∈ Finset.Ico (k + 1) ((n + k) / 2 + 1),
          Nat.choose (r - 1) k * Nat.choose (n - r) (r - k) * patternDist pattern21 (n - r) 0 := by
      have hsub_ico : Finset.Ico (k + 1) ((n + k) / 2 + 1) ⊆ Finset.range n := by
        intro r hr
        have := Finset.mem_Ico.mp hr
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub_ico]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have := Finset.mem_Ico.mp hr
        have hkr : k < r := by omega
        simp only [hkr, ↓reduceIte]
      · intro r hr hni
        exact hzero_le r hr (fun ⟨h1, h2⟩ ↦ hni (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    rw [hsum_filt]
    refine Finset.sum_bij (fun r _ ↦ r - k) ?_ ?_ ?_ ?_
    · intro r hr
      have := Finset.mem_Ico.mp hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have := Finset.mem_Ico.mp hr₁
      have := Finset.mem_Ico.mp hr₂
      omega
    · intro s hs
      have := Finset.mem_Icc.mp hs
      exact ⟨k + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      have := Finset.mem_Ico.mp hr
      have h1 : k + (r - k) - 1 = r - 1 := by omega
      have h2 : n - k - (r - k) = n - r := by omega
      rw [h1, h2]
  · have h_empty_icc : Finset.Icc 1 ((n - k) / 2) = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [h_empty_icc, Finset.sum_empty]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr_lt := Finset.mem_range.mp hr
    split_ifs with hkr
    · have hlt_ch : n - r < r - k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt_ch, mul_zero, zero_mul]
    · rfl

/-- Explicit formula for `pattern123`-avoiding matchings: for `n > 0`,
`a_{n, 0}(123) = ∑_{s = 0}^{⌊n / 2⌋} C(n - s, s) * a_{n - s, 0}(21)`, where
`a_{m, k}(π) = patternDist π m k`. -/
theorem patternDist_pattern123_zero {n : ℕ} (hn : 0 < n) :
    patternDist pattern123 n 0 =
      ∑ s ∈ Finset.range (n / 2 + 1),
        Nat.choose (n - s) s * patternDist pattern21 (n - s) 0 := by
  rw [← patternDist_size3_class1]
  exact patternDist_pattern321_zero hn

/-- Explicit formula for `patternDist pattern123 n k` when `n > 0` and `k > 0`:
`a_{n, k}(123) = ∑_{s = 1}^{⌊(n - k) / 2⌋} C(k + s - 1, k) * C(n - k - s, s) *`
`a_{n - k - s, 0}(21)`, where `a_{m, j}(π) = patternDist π m j`. -/
theorem patternDist_pattern123_succ {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    patternDist pattern123 n k =
      ∑ s ∈ Finset.Icc 1 ((n - k) / 2),
        Nat.choose (k + s - 1) k * Nat.choose (n - k - s) s *
          patternDist pattern21 (n - k - s) 0 := by
  rw [← patternDist_size3_class1]
  exact patternDist_pattern321_succ hn hk

private theorem table1_a0_vals :
    patternDist pattern21 1 0 = 1 ∧ patternDist pattern21 2 0 = 2 ∧
    patternDist pattern21 3 0 = 10 ∧ patternDist pattern21 4 0 = 68 ∧
    patternDist pattern21 5 0 = 604 ∧ patternDist pattern21 6 0 = 6584 ∧
    patternDist pattern21 7 0 = 85048 ∧ patternDist pattern21 8 0 = 1269680 ∧
    patternDist pattern21 9 0 = 21505552 := by
  have h1 := table1_values.1
  have h2 := table1_extended_values.1
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2,
    h2.1, h2.2.1, h2.2.2⟩

private lemma sum_Icc_one_eq_sum_range (m : ℕ) (f : ℕ → ℕ) :
    ∑ s ∈ Finset.Icc 1 m, f s = ∑ s ∈ Finset.range m, f (s + 1) := by
  refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
  · intro s hs; have := Finset.mem_Icc.mp hs; exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb h; have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega
  · intro r hr
    have := Finset.mem_range.mp hr
    exact ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s hs; have := Finset.mem_Icc.mp hs; congr 1; omega

/-- Exact values of `patternDist pattern321 n k` for `1 ≤ n ≤ 9` and `0 ≤ k ≤ 7`. -/
theorem table2_values :
    (patternDist pattern321 1 0 = 1 ∧ patternDist pattern321 2 0 = 3 ∧
     patternDist pattern321 3 0 = 14 ∧ patternDist pattern321 4 0 = 100 ∧
     patternDist pattern321 5 0 = 906 ∧ patternDist pattern321 6 0 = 10022 ∧
     patternDist pattern321 7 0 = 130864 ∧ patternDist pattern321 8 0 = 1969884 ∧
     patternDist pattern321 9 0 = 33583700) ∧
    (patternDist pattern321 1 1 = 0 ∧ patternDist pattern321 2 1 = 0 ∧
     patternDist pattern321 3 1 = 1 ∧ patternDist pattern321 4 1 = 4 ∧
     patternDist pattern321 5 1 = 34 ∧ patternDist pattern321 6 1 = 332 ∧
     patternDist pattern321 7 1 = 3866 ∧ patternDist pattern321 8 1 = 52400 ∧
     patternDist pattern321 9 1 = 811248) ∧
    (patternDist pattern321 1 2 = 0 ∧ patternDist pattern321 2 2 = 0 ∧
     patternDist pattern321 3 2 = 0 ∧ patternDist pattern321 4 2 = 1 ∧
     patternDist pattern321 5 2 = 4 ∧ patternDist pattern321 6 2 = 36 ∧
     patternDist pattern321 7 2 = 362 ∧ patternDist pattern321 8 2 = 4304 ∧
     patternDist pattern321 9 2 = 59256) ∧
    (patternDist pattern321 1 3 = 0 ∧ patternDist pattern321 2 3 = 0 ∧
     patternDist pattern321 3 3 = 0 ∧ patternDist pattern321 4 3 = 0 ∧
     patternDist pattern321 5 3 = 1 ∧ patternDist pattern321 6 3 = 4 ∧
     patternDist pattern321 7 3 = 38 ∧ patternDist pattern321 8 3 = 392 ∧
     patternDist pattern321 9 3 = 4752) ∧
    (patternDist pattern321 1 4 = 0 ∧ patternDist pattern321 2 4 = 0 ∧
     patternDist pattern321 3 4 = 0 ∧ patternDist pattern321 4 4 = 0 ∧
     patternDist pattern321 5 4 = 0 ∧ patternDist pattern321 6 4 = 1 ∧
     patternDist pattern321 7 4 = 4 ∧ patternDist pattern321 8 4 = 40 ∧
     patternDist pattern321 9 4 = 422) ∧
    (patternDist pattern321 1 5 = 0 ∧ patternDist pattern321 2 5 = 0 ∧
     patternDist pattern321 3 5 = 0 ∧ patternDist pattern321 4 5 = 0 ∧
     patternDist pattern321 5 5 = 0 ∧ patternDist pattern321 6 5 = 0 ∧
     patternDist pattern321 7 5 = 1 ∧ patternDist pattern321 8 5 = 4 ∧
     patternDist pattern321 9 5 = 42) ∧
    (patternDist pattern321 1 6 = 0 ∧ patternDist pattern321 2 6 = 0 ∧
     patternDist pattern321 3 6 = 0 ∧ patternDist pattern321 4 6 = 0 ∧
     patternDist pattern321 5 6 = 0 ∧ patternDist pattern321 6 6 = 0 ∧
     patternDist pattern321 7 6 = 0 ∧ patternDist pattern321 8 6 = 1 ∧
     patternDist pattern321 9 6 = 4) ∧
    (patternDist pattern321 1 7 = 0 ∧ patternDist pattern321 2 7 = 0 ∧
     patternDist pattern321 3 7 = 0 ∧ patternDist pattern321 4 7 = 0 ∧
     patternDist pattern321 5 7 = 0 ∧ patternDist pattern321 6 7 = 0 ∧
     patternDist pattern321 7 7 = 0 ∧ patternDist pattern321 8 7 = 0 ∧
     patternDist pattern321 9 7 = 1) := by
  obtain ⟨h10, h20, h30, h40, h50, h60, h70, h80, h90⟩ := table1_a0_vals
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    first
    | (rw [patternDist_pattern321_zero (by omega)];
       simp only [Nat.reduceDiv, Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
         zero_add, Nat.sub_zero, Nat.reduceSub, h10, h20, h30, h40, h50, h60, h70, h80, h90])
    | (rw [patternDist_pattern321_succ (by omega) (by omega), sum_Icc_one_eq_sum_range];
       simp only [Nat.reduceSub, Nat.reduceDiv, Finset.sum_range_succ, Finset.sum_range_zero,
         zero_add, Nat.reduceAdd, h10, h20, h30, h40, h50, h60, h70])
  all_goals decide

end Pattern321Enumeration

end Papers.arxiv_2404_18802
